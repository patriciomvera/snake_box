import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2553222 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094009357) (lf 972895731106496662) (lf 3440975)) (node (lf 96216999387271) (lf 7852236853) (lf 1876195) (lf 16107307024)) (node (lf 119307817394327) (lf 35738221912093) (lf 16040911023) (lf 1966115)) (node (lf 1417379) (lf 13758980237) (lf 3293443) (lf 16107962464))) (node (node (lf 10134560903) (lf 1360112928808026126) (lf 123709622509769) (lf 3440993)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 8781695141208057757862) (lf 16107372568)) (node (lf 10537361555) (lf 811075) (lf 134706483716307) (lf 133052584837166)) (node (lf 127005338443943) (lf 132505178579089) (lf 3326235) (lf 127005338443943))) (node (node (lf 1138699) (lf 132503030833297) (lf 14967005387) (lf 3482023)) (node (lf 14161436819) (lf 66524816023577) (lf 8855486620552901755048) (lf 133051376877596)) (node (lf 103914386186381) (lf 127007083520135) (lf 16712114389) (lf 123157785346106)) (node (lf 7046832169) (lf 133605092925651) (lf 3457327) (lf 7046832169))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 1585320401323098192) (lf 3383707)) (node (lf 47832447049751) (lf 3959775259) (lf 129757540335786) (lf 16643981342)) (node (lf 123705863905425) (lf 14027399305) (lf 136905573990584) (lf 14362001475)) (node (lf 32438747488267) (lf 16443416787) (lf 3375425) (lf 32438747488267)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 53332287348821) (lf 3162451)) (node (lf 10035389090457605750796) (lf 12148170901) (lf 1892455) (lf 10200793112)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 132506789224625) (lf 16643981347)) (node (lf 1876137) (lf 5436432455) (lf 3482023) (lf 1966181))) (node (node (lf 13355835527) (lf 1071953480082866318) (lf 119311441666201) (lf 3162467)) (node (lf 1812127763) (lf 101167352135846) (lf 13282128667113555558440) (lf 10469269532)) (node (lf 12550627475) (lf 1745097) (lf 134156727894194) (lf 12214362166)) (node (lf 100617059360903) (lf 132506252353681) (lf 3440927) (lf 100617059360903))) (node (node (lf 5033287691) (lf 1080961229026328720) (lf 14899888330) (lf 3252619)) (node (lf 117108525703317) (lf 101717107875993) (lf 16040960203) (lf 11677319198)) (node (lf 846764701413228684) (lf 126458200121478) (lf 2039929) (lf 16107651130)) (node (lf 12416524455) (lf 16309215443) (lf 3326259) (lf 12416524455))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 123710025179345) (lf 9663963152)) (node (lf 118207768879239) (lf 103916399583387) (lf 16175177901) (lf 12215148598)) (node (lf 1335331) (lf 8560262142083443769480) (lf 16443613373) (lf 1966147)) (node (lf 102815948431499) (lf 1098997070630109332) (lf 3522881) (lf 102815948431499)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 66526426882073) (lf 3473751)) (node (lf 97317584773261) (lf 12685058197) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 1269787) (lf 35738222010417) (lf 1085498367650955440) (lf 11677466670)) (node (lf 1026919682631073954) (lf 183623811121166) (lf 3260681) (lf 16643981413))) (node (node (lf 9740205152083657170950) (lf 35737416622125) (lf 136903762026649) (lf 3424615)) (node (lf 10134659219) (lf 1515577) (lf 132506789404841) (lf 10469507100)) (node (lf 33537051025429) (lf 1876181) (lf 66528306159701) (lf 15369420854)) (node (lf 6715398561535624495238) (lf 1080987069898653840) (lf 3178789) (lf 6715398561535624495238))) (node (node (lf 11476770955) (lf 32439284441139) (lf 122059885199514) (lf 3473785)) (node (lf 17044108140563) (lf 136901614182553) (lf 15906463915) (lf 548894)) (node (lf 1288046537603203086) (lf 5436416009) (lf 1693419988130267192) (lf 14362001472)) (node (lf 11879653513) (lf 1089988771796639890) (lf 3506487) (lf 11879653513))) (node (node (lf 2080514063) (lf 8929043885775664726162) (lf 1859683) (lf 102264245534736)) (node (lf 963853893275631750) (lf 103366643826842) (lf 16175177901) (lf 1335360)) (node (lf 811043) (lf 13758980235) (lf 1933500) (lf 14362124374)) (node (lf 12550791339) (lf 1540279456911474758) (lf 3227973) (lf 12550791339)))) (node (node (node (lf 1543626759) (lf 11142049619144025096206) (lf 103972048106303450790821912) (lf 3244381)) (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 131407143526567) (lf 117657945423896)) (node (lf 32437673615379) (lf 175926222979120) (lf 7852679219) (lf 11677769774)) (node (lf 88858040197222780681601030) (lf 6510223433) (lf 3424537) (lf 136354877866086))) (node (node (lf 110511187370119) (lf 132503030849709) (lf 136903761928345) (lf 3178857)) (node (lf 12013723795) (lf 66524279136281) (lf 136905372803241) (lf 10469810204)) (node (lf 51131384569869) (lf 6912925767) (lf 136905641320629) (lf 136351656640566)) (node (lf 3825541159) (lf 47834460741651) (lf 3326245) (lf 3825541159))) (node (node (lf 13624270987) (lf 92487031319405306755432466) (lf 1843423) (lf 3219847)) (node (lf 47832447000599) (lf 4094124075) (lf 15235375275) (lf 1875998)) (node (lf 1288046537603203086) (lf 14564270279) (lf 136905641238713) (lf 15435874368)) (node (lf 15637749897) (lf 7852499029) (lf 3277113) (lf 15637749897))) (node (node (lf 25840603750407) (lf 7852171315) (lf 1876069) (lf 123154966773776)) (node (lf 10330573028832560988168) (lf 1548349) (lf 16175194343) (lf 15033720928)) (node (lf 1859747) (lf 6241787981) (lf 3162371) (lf 133055269191766)) (node (lf 1417261) (lf 119311441748167) (lf 3162439) (lf 1417261))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 999917878962077846) (lf 3457359)) (node (lf 79174434898054) (lf 93091568025198314593337364) (lf 1908965) (lf 133050571571216)) (node (lf 119307280490633) (lf 11658617006051033448476) (lf 132507057856721) (lf 1966243)) (node (lf 1482915) (lf 15906513101) (lf 3326211) (lf 133055940280416))) (node (node (lf 11208302727) (lf 96218744414351) (lf 136904298930391) (lf 3490145)) (node (lf 1204243) (lf 101717107957911) (lf 1071984270166769830) (lf 133051108442136)) (node (lf 102814874558603) (lf 696397) (lf 134706483716275) (lf 136351119769646)) (node (lf 100616656707719) (lf 132506252353737) (lf 3391773) (lf 100616656707719))) (node (node (lf 1812045835) (lf 132503030800529) (lf 14967005339) (lf 3277173)) (node (lf 29139004497941) (lf 94300641405253634983526424) (lf 9150634525732254580904) (lf 136349911810076)) (node (lf 103914654638229) (lf 127008023044231) (lf 16712114357) (lf 12483076154)) (node (lf 3825541129) (lf 118211795902611) (lf 3506479) (lf 3825541129))) (node (node (lf 112710479093899) (lf 133603213615283) (lf 193520556802136) (lf 83572547584016)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 130857051963562) (lf 11677319203)) (node (lf 88521156264080) (lf 15638143177) (lf 136904768684216) (lf 15033172035)) (node (lf 102816082665643) (lf 16443449557) (lf 3440961) (lf 102816082665643)))) (node (node (node (lf 1335435) (lf 11879686285) (lf 53332287348809) (lf 3342675)) (node (lf 10035389090457605750792) (lf 16443154611) (lf 57731273252903) (lf 10200834072)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 1085498367919587536) (lf 16644333688)) (node (lf 1482925) (lf 5436399631) (lf 3514795) (lf 1966309))) (node (node (lf 11208417415) (lf 1071953480082833550) (lf 136903762043033) (lf 3260771)) (node (lf 5570224147) (lf 101167352135830) (lf 13282196222757233557544) (lf 10940022812)) (node (lf 12550627467) (lf 1876169) (lf 134156727763122) (lf 117659958689846)) (node (lf 127005875364007) (lf 1080987069898653896) (lf 3473695) (lf 127005875364007))) (node (node (lf 2885902347) (lf 1080961229026295952) (lf 14899888282) (lf 3375481)) (node (lf 954862087250813074) (lf 136901614297257) (lf 16040960171) (lf 12214255646)) (node (lf 846763051944411276) (lf 1646665) (lf 66528306077753) (lf 133053390143546)) (node (lf 11342766217) (lf 14430134419) (lf 3375413) (lf 11342766217))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 123709958062288) (lf 10939924496)) (node (lf 118209782161559) (lf 102816351084699) (lf 1941709) (lf 12482723875)) (node (lf 319523) (lf 1663051) (lf 1999084) (lf 16241279043)) (node (lf 12550774955) (lf 1761367) (lf 3547567) (lf 12550774955)))) (node (node (node (lf 1006706695) (lf 15906218125) (lf 66526963769429) (lf 3490135)) (node (lf 114909770817677) (lf 16443220149) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 17044376608787) (lf 1441187618913452080) (lf 1085497268139327664) (lf 11677491246)) (node (lf 1368103) (lf 183623408467982) (lf 3326217) (lf 16644874360))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 136904298930377) (lf 3457383)) (node (lf 12013707411) (lf 35737953558581) (lf 136904835915977) (lf 10469531676)) (node (lf 51129237069837) (lf 125358554317000) (lf 13724904574675183108148) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 1080987069898621072) (lf 3195173) (lf 8486285992611741450374))) (node (node (lf 13624254603) (lf 32439284424723) (lf 53332555767837) (lf 3506553)) (node (lf 17044108140551) (lf 1116994424494424216) (lf 16040878283) (lf 14362001438)) (node (lf 157232243359766) (lf 7047159881) (lf 1693419988130136120) (lf 15033172032)) (node (lf 15637815465) (lf 1744981) (lf 3522871) (lf 15637815465))) (node (node (lf 3154255887) (lf 8929061900174174208146) (lf 13060808269526108487714) (lf 9664200720)) (node (lf 963870385950048390) (lf 103366643761306) (lf 132507057627309) (lf 1335363)) (node (lf 1368227) (lf 13758980235) (lf 16376496316) (lf 15369683030)) (node (lf 11745452171) (lf 1540279456911474710) (lf 3260741) (lf 11745452171)))) (node (node (node (lf 2617368583) (lf 1360113478899417126) (lf 123709622509781) (lf 3293533)) (node (lf 7674638247921714299016) (lf 1396146674501828630) (lf 127008828350631) (lf 123155503644696)) (node (lf 32437673615371) (lf 581699) (lf 64329148424243) (lf 15369355310)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 3490073) (lf 16242311282))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 9150593986187843240136) (lf 3211625)) (node (lf 14161207443) (lf 35737953542169) (lf 132506789159081) (lf 15369207836)) (node (lf 10478164998020038606860) (lf 5839052807) (lf 16443662549) (lf 12482773050)) (node (lf 7046766631) (lf 63227757748243) (lf 3309863) (lf 7046766631))) (node (node (lf 11476885643) (lf 102816619602099) (lf 15101321431) (lf 3277179)) (node (lf 47830836371475) (lf 4094124059) (lf 130857723248842) (lf 15435874334)) (node (lf 88521223381137) (lf 15638012103) (lf 136904835801273) (lf 1966144)) (node (lf 8560118009301034123400) (lf 6241820693) (lf 3391803) (lf 8560118009301034123400))) (node (node (lf 2080497671) (lf 4094107701) (lf 827491) (lf 9664503824)) (node (lf 119307280507029) (lf 35738222026805) (lf 16175194287) (lf 1876003)) (node (lf 434217) (lf 6241755149) (lf 3187075) (lf 136353804124246)) (node (lf 3288703019) (lf 122609976533143) (lf 3162443) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 999917328870719638) (lf 3490127)) (node (lf 95667109314694) (lf 12416622771) (lf 1941733) (lf 136349106503696)) (node (lf 119309428072601) (lf 12685107381) (lf 132507057856689) (lf 16241279011)) (node (lf 1417385) (lf 15906480269) (lf 3350935) (lf 136354475212896))) (node (node (lf 10134610055) (lf 792729753094504590) (lf 123709622509721) (lf 3514795)) (node (lf 1812111379) (lf 101717107859607) (lf 1071983720075411622) (lf 136349643374616)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 134706483585203) (lf 102266795671606)) (node (lf 127005875314855) (lf 123709085524113) (lf 3359007) (lf 127005875314855))) (node (node (lf 2885787659) (lf 797232803100295312) (lf 14966939803) (lf 3309941)) (node (lf 86321931657363) (lf 101717107974297) (lf 9150666052578913616040) (lf 286750)) (node (lf 720662262378037388) (lf 117661167575174) (lf 16443416757) (lf 15369453626)) (node (lf 7046897705) (lf 16309199059) (lf 3522863) (lf 7046897705))) (node (node (lf 95118293082253) (lf 133602810945683) (lf 193520556802128) (lf 85771570872336)) (node (lf 118207768879251) (lf 103916399648939) (lf 1974509) (lf 11678277678)) (node (lf 123156108116120) (lf 14564270217) (lf 942139) (lf 1876035)) (node (lf 96218878664843) (lf 14564368533) (lf 3473729) (lf 96218878664843)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 66526963769431) (lf 3359063)) (node (lf 114909770817679) (lf 12685090997) (lf 1612345848116297798) (lf 10939990040)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 1085498367919587504) (lf 100067235512366)) (node (lf 1876141) (lf 183623811153990) (lf 3547567) (lf 16241279077))) (node (node (lf 13355901063) (lf 1071952929991475342) (lf 136904298930389) (lf 3342691)) (node (lf 5570256915) (lf 101167352037526) (lf 136905372803303) (lf 100066027552796)) (node (lf 837755303000948874) (lf 1745101) (lf 133605831098546) (lf 123157516910646)) (node (lf 127005338427527) (lf 1008921229187940496) (lf 3490079) (lf 127005338427527))) (node (node (lf 5033385995) (lf 1080961228892078224) (lf 14899822746) (lf 3424633)) (node (lf 954862087519248530) (lf 136901614297241) (lf 15906660555) (lf 12482723870)) (node (lf 846764701413179532) (lf 5436416071) (lf 66527500640313) (lf 136351925076026)) (node (lf 15637749927) (lf 133605092909203) (lf 3359031) (lf 15637749927))) (node (node (lf 1171471) (lf 133603213598867) (lf 123709958062240) (lf 95667175669776)) (node (lf 118209782145171) (lf 846779546229620890) (lf 1941677) (lf 12483584058)) (node (lf 352291) (lf 1486229663507824650) (lf 16376496316) (lf 16643981379)) (node (lf 11611234443) (lf 48934106587159) (lf 3178821) (lf 11611234443)))) (node (node (node (lf 2617319431) (lf 8707709976289488486540) (lf 66526963769417) (lf 3539287)) (node (lf 114910844559501) (lf 1499191) (lf 128108608643239) (lf 10201071640)) (node (lf 17044376608779) (lf 175926223011896) (lf 1990771) (lf 117659421818926)) (node (lf 30239724216359) (lf 1712209) (lf 3457297) (lf 16108011622))) (node (node (lf 92918464454791) (lf 35737416622097) (lf 123709622395033) (lf 3506535)) (node (lf 14161191059) (lf 35737953558553) (lf 136904835915945) (lf 117658213859356)) (node (lf 51131384569883) (lf 1630279) (lf 16712114419) (lf 16107618358)) (node (lf 8486322021408760414342) (lf 1728595) (lf 3260709) (lf 8486322021408760414342))) (node (node (lf 10403045515) (lf 63225878470707) (lf 53332555702301) (lf 3539321)) (node (lf 30238650343447) (lf 1531963) (lf 16040878251) (lf 15033171998)) (node (lf 157232243359758) (lf 5973286921) (lf 1693419987324829752) (lf 827456)) (node (lf 12416524425) (lf 5973385299) (lf 3178809) (lf 12416524425))) (node (node (lf 25840603750411) (lf 1482805) (lf 16309346531) (lf 9664225296)) (node (lf 1253401) (lf 846779546229620890) (lf 15906480301) (lf 14362001443)) (node (lf 1400995) (lf 1663115) (lf 1958111) (lf 126458199326806)) (node (lf 12550758539) (lf 1540279456911376406) (lf 3293509) (lf 12550758539)))) (node (node (node (lf 4764852231) (lf 1360113478899417102) (lf 136903762043093) (lf 3318163)) (node (lf 7674638256168252850316) (lf 1396146674501730326) (lf 1071984270166999238) (lf 15369175064)) (node (lf 10404224881745549475850) (lf 614467) (lf 7718330419) (lf 126455514972206)) (node (lf 100617059377319) (lf 132506252353741) (lf 3522841) (lf 16644964472))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 8265118743802991411352) (lf 3309929)) (node (lf 12013756563) (lf 66524816023605) (lf 136904835670185) (lf 126454307012636)) (node (lf 103914654638235) (lf 98531217821732469624815622) (lf 16443662517) (lf 12482797626)) (node (lf 3825606697) (lf 12470512450370236071954) (lf 3359023) (lf 3825606697))) (node (node (lf 13624369291) (lf 100617462112403) (lf 1827031) (lf 3342715)) (node (lf 30238650327047) (lf 3959840811) (lf 130857723248810) (lf 1966110)) (node (lf 123705863938201) (lf 14564335817) (lf 136905574121688) (lf 16241279040)) (node (lf 1400875) (lf 7852433429) (lf 3277117) (lf 1400875))) (node (node (lf 3154370575) (lf 7852204085) (lf 860261) (lf 15369109520)) (node (lf 88520954929289) (lf 35738222026781) (lf 1958119) (lf 1335397)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 3227907) (lf 15369764960)) (node (lf 4094009387) (lf 999917878962176198) (lf 3342667) (lf 4094009387))))) (node (node (node (node (lf 1335431) (lf 15906218155) (lf 1777753) (lf 3539279)) (node (lf 1187857) (lf 12685058227) (lf 2007269) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 132507057660081) (lf 16241680498)) (node (lf 1482921) (lf 1062963875027697804) (lf 3449251) (lf 15436914790))) (node (node (lf 11208351879) (lf 1071953480082866342) (lf 136903762043081) (lf 3539297)) (node (lf 3422724115) (lf 100617327796375) (lf 1908841) (lf 10469228572)) (node (lf 12550643867) (lf 1679561) (lf 134156727894226) (lf 12214337590)) (node (lf 127004935774343) (lf 132505178546321) (lf 3408159) (lf 127004935774343))) (node (node (lf 1812062219) (lf 1080961229026328744) (lf 14161633435) (lf 3342709)) (node (lf 99516339658901) (lf 136901614297269) (lf 16040960227) (lf 1335326)) (node (lf 846764701413228692) (lf 126457260597382) (lf 9150688575524852891828) (lf 126456320278586)) (node (lf 11879653543) (lf 14295916691) (lf 3277107) (lf 11879653543))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 193520556769360) (lf 9663922192)) (node (lf 100615582834823) (lf 103916399648923) (lf 16175177933) (lf 12214255651)) (node (lf 123156108116112) (lf 15638012041) (lf 25368084538) (lf 15435874371)) (node (lf 11745468587) (lf 16443416725) (lf 3506497) (lf 11745468587)))) (node (node (node (lf 89070240874630) (lf 12684992653) (lf 53332287348761) (lf 3424599)) (node (lf 97316510998665) (lf 16443187381) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 1085498367919390896) (lf 102266258800686)) (node (lf 1876149) (lf 183623811153934) (lf 3383707) (lf 16242221170))) (node (node (lf 13356032135) (lf 1450033) (lf 123709622493337) (lf 3359079)) (node (lf 5570453523) (lf 100617260679318) (lf 132506789404873) (lf 102265050841116)) (node (lf 1286173) (lf 1876173) (lf 2007157) (lf 12214640694)) (node (lf 127005875298439) (lf 1080978823225868432) (lf 3522847) (lf 127005875298439))) (node (node (lf 9597722763) (lf 1466419) (lf 14094516378) (lf 3449251)) (node (lf 1237015) (lf 136901614280857) (lf 15906660523) (lf 524318)) (node (lf 17044242358287) (lf 5973286983) (lf 1693419988130267224) (lf 548928)) (node (lf 12416589993) (lf 16309182611) (lf 3424567) (lf 12416589993))) (node (node (lf 25840603766799) (lf 6863008549520194945170) (lf 123709957996704) (lf 100065222246416)) (node (lf 118209782145159) (lf 103366643826858) (lf 16175177933) (lf 524323)) (node (lf 417827) (lf 1679563) (lf 1999036) (lf 123159664394326)) (node (lf 102816082649227) (lf 48934106488855) (lf 3195205) (lf 102816082649227)))) (node (node (node (lf 4764803079) (lf 1433647) (lf 66526963769369) (lf 3211609)) (node (lf 6493974569610265067656) (lf 31339772698647) (lf 128108608413863) (lf 10201096216)) (node (lf 32437673631771) (lf 175926223011888) (lf 7852679251) (lf 123156980039726)) (node (lf 56628540203047) (lf 6510223437) (lf 3490065) (lf 133056342933606))) (node (node (lf 110510650499207) (lf 97318524526737) (lf 136904298930329) (lf 3539303)) (node (lf 10403111059) (lf 66524816023607) (lf 136905372803273) (lf 123155772080156)) (node (lf 51131384569877) (lf 5839069255) (lf 136905641320661) (lf 133053121708086)) (node (lf 1384489) (lf 63227757764691) (lf 3309861) (lf 1384489))) (node (node (lf 11476787339) (lf 63225610002451) (lf 1567303803253391388) (lf 3187075)) (node (lf 47830836387863) (lf 4094124083) (lf 16040681643) (lf 827422)) (node (lf 157232243326990) (lf 14027399367) (lf 136905641238745) (lf 1876032)) (node (lf 15637881001) (lf 6241820755) (lf 3211577) (lf 15637881001))) (node (node (lf 2080497675) (lf 3825639475) (lf 1089997568963535010) (lf 117657408552976)) (node (lf 10330573028832560988180) (lf 102816283967642) (lf 1974511) (lf 14362632278)) (node (lf 1466531) (lf 6241755211) (lf 1949918) (lf 16107880534)) (node (lf 6862972516324592599178) (lf 1540278906820018198) (lf 3342661) (lf 6862972516324592599178)))) (node (node (node (lf 2617434119) (lf 1360113478899384334) (lf 119311441764505) (lf 3375457)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 1071984270166999206) (lf 126454038577176)) (node (lf 102814874558611) (lf 680003) (lf 7718199347) (lf 16107552814)) (node (lf 96218610196615) (lf 123709085556881) (lf 3244315) (lf 136355683172466))) (node (node (lf 110512261243017) (lf 132503030849681) (lf 9150593986187708924056) (lf 3285391)) (node (lf 14161240211) (lf 66524816023593) (lf 9150666052579048063144) (lf 16107405340)) (node (lf 103914386186389) (lf 118210990497927) (lf 134706483601589) (lf 117660227125306)) (node (lf 3288670217) (lf 14430150867) (lf 3440943) (lf 3288670217))) (node (node (lf 13624500363) (lf 133602945179827) (lf 1843297) (lf 3416479)) (node (lf 47830836371463) (lf 3959840795) (lf 130857723052202) (lf 16241279006)) (node (lf 123705863938193) (lf 15638077641) (lf 136905574121656) (lf 16643981376)) (node (lf 32438747504683) (lf 14564368595) (lf 3350935) (lf 32438747504683))) (node (node (lf 96216999387275) (lf 4094074901) (lf 958565) (lf 126453501706256)) (node (lf 101715631349911) (lf 35738221977629) (lf 1958063) (lf 15436374118)) (node (lf 1384611) (lf 15906480331) (lf 3285391) (lf 126458870415456)) (node (lf 4094042157) (lf 999917878962176150) (lf 3359055) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca3d0c3c907f9 0x198431747a386ba 0x1e9633085a48c5f 0x1ea60a987a78bc2) (w 0x17822dfc64f0b7d 0x2dc17847ab8cc2 0x17a62c685e88f5b 0x1ebe318864f0b51)) (q (w 0x16b418c858b0bcd 0x1ece08882f08f63 0x178c3dac64f0c99 0x1ee618c85510f6f) (w 0x195221fc35d087d 0x1eee2d785530b1a 0xcca3dec4750939 0x19842de44298852))) (q (q (w 0x193432786208f7f 0x1f0e2a984670f83 0x55c3e2c7a50c3d 0x1f26330864a8f8f) (w 0x19362c3864d0aa5 0x192a3e5c6610c3d 0x18742db47cd8c5e 0x1f3e192817d0bea)) (q (w 0xaaa319c5890c65 0x16f23e8c2af0392 0x1f242e647ab8f56 0x1f4e1e484488f93) (w 0x16ba3d1c37d0f45 0x18942cb45af8b1a 0x1f560f8822c8b2f 0x4443ebc1dd05e5)))) (q (q (q (w 0x16942de8155043a 0x6a415645a58b1e 0x148426d47d981ce 0x1f7608882f28fb7) (w 0x1f7e2e086410b55 0x100a3f0c2fd0d7d 0x9b400747e381d2 0xadc14c47e582ee)) (q (w 0xd5c1ae84028fcf 0x8a402c84de8fd3 0x1fb63ef81548fd7 0xbe43d947ef8442) (w 0x16ac18a81550f67 0x17042c785890bc2 0x3540ab458f8b7a 0x1fc6142826e8b7b))) (q (q (w 0x1e8a3f9c4e50a15 0x112c236846f07be 0x127a3d1c459089a 0x1fd627c84ad0356) (w 0x14aa3fbc42b0ac5 0x139426d47f98a6a 0x1ff63d381568ff7 0xc2439d47ff862e)) (q (w 0x200e37b800e9003 0x179c311c6250c45 0x201e3208602900b 0x170c302c6250c09) (w 0x161e2c385ce9013 0x202e0908125001d 0x202a2edc65f0bb5 0x3a405c1270dda))))) (q (q (q (q (w 0x1be400746f18de2 0x1bb6376800e8df3 0x89a214c41f0851 0x16242e0480d8356) (w 0x203e2f2821f0b83 0x154a408c6610b99 0x20442f048138f6e 0x205e2c585d0902b)) (q (w 0x15aa40cc5ad053a 0x183a40dc485090e 0x207e2d4881d8c9e 0x1984306482187ea) (w 0x16a2411c64b0c1b 0x205c14f48258b0e 0x2dc07948278b5a 0x1ba6374800e9053))) (q (q (w 0x18022c6c58d0b89 0xe441fa85c5903a 0x1cac15b877a9057 0x6ac157482d8ea2) (w 0x1cac2068738905f 0x183430f48318e5a 0x162e2c585ac9067 0x1cb43a982b70f09)) (q (w 0x175c32c85b28b5b 0x20840a845d782fa 0x9642bf85c682a3 0x1bdc0c8457f8b6a) (w 0x17b419245c78ee6 0x1214243856c8def 0x5f42c285b8906b 0x16e602a822c8b0b)))) (q (q (q (w 0xbca41bc5350ac1 0x121c29448398256 0xbc402d82ee9077 0x20fe4028316907b) (w 0x137a420c1f1044d 0x14d4294484383e2 0x211e23a84dc908b 0x187c2ffc6610bfd)) (q (w 0x16aa424c3910cc3 0x13bc287484b900e 0x16fe2df85ce909b 0x1dcc2e7c82102ad) (w 0x20ac369484f8db2 0x6ac28084a290a3 0x21560d5822c90a7 0x215e36082fd0e95))) (q (q (w 0xe4242cc7b102ad 0x55c2d585890c06 0x175c161458990a2 0xbca428c7910baf) (w 0x16e62ba81ef0b72 0x1d4242dc6e5001d 0xa24066482b9056 0x21760f782288513)) (q (w 0x217e10f87df02ad 0xf0e20f83c307fd 0x14420d9c1730365 0xd7c261441f839a) (w 0x1af2430c50f0a1a 0x218e3a386db022e 0x219624184870abd 0x219e07182670555)))))) (q (q (q (q (q (w 0x21a638a840d0e45 0x21ae102821109bd 0xbc2436c2350631 0xc52437c285051a) (w 0x16fc11048718bc2 0x21ce32b85788b7f 0x21d60be80010b62 0x154a43bc4a70aa1)) (q (w 0x105c2a945318a62 0x8743d5831690f3 0x15ec2bc800090f7 0xa743e485548af3) (w 0xad415b86a48af7 0x1f5e17c87d690fb 0x21e243fc2b90aa5 0x65c24948798572))) (q (q (w 0x5e424084769103 0x15c02c84e288ef 0x221615b83189107 0x15aa443c4e509b9) (w 0xbe42b748898a5e 0x13942b5488b8a5e 0x223e15b86ce911b 0x224609483cb08a1)) (q (w 0xa6a449c3e30a8d 0x112a40ac315102a 0xa4c2b548958252 0x82411448978ae2) (w 0x71c1144899840a 0x22761f083d09137 0x182244fc4af0a15 0x129c24646098cae)))) (q (q (q (w 0x17ee32b85fa9143 0x1a02451c5110eb5 0x229e38f88a5846a 0xd1a454c2b90ebd) (w 0x10141ff88ab86b2 0x22be1e48450915b 0x1012318c64f0c61 0x130a458c02b005e)) (q (w 0x130e285850f03a6 0x22ce20d84210665 0xcca45ac209061d 0x61416944338866) (w 0x22e627e8476916f 0x10442a948bb89c2 0x92c0c28248917b 0x92e12782f68493))) (q (q (w 0x15742b081d70981 0x23062e0821c917f 0x230e15581c90365 0x1a3400748c5855e) (w 0x231e2c3829a8d1b 0xc9400088730bd9 0x5fe0bf800e8bdb 0xaba439c3a30665)) (q (w 0x9a417b48c984d2 0x233617c85709197 0xccc467c3e30ad5 0x234e1ac834491a3) (w 0xffa41fc83f08c5 0xdbc22648d58792 0x1f8e21487e291af 0x158246cc3c50895))))) (q (q (q (q (w 0xffa46dc55d03ae 0x5f246ec40506b2 0x15fe13c85190afe 0x237e2b283c90f35) (w 0xfca423c4fd108d 0x4b2470c153103e 0x54a471c0bd05ce 0x9a429648e581ae)) (q (w 0x23a612e82aa91cf 0x23ae1af83570945 0x55a476c4750a4d 0x151a477c29b104a) (w 0xc52478c28b0a4a 0x12b428848139026 0x119a47ac57511e7 0x23de1fa88339066))) (q (q (w 0x23e621a842f0665 0x21ca219c42d0865 0xa4c1774873873a 0x1f1423348fb8516) (w 0xe6c47ec1550f8b 0x45c0a948ff80e2 0x35c20788209203 0x226c116490391ca)) (q (w 0x241627584da9137 0x15d4483c37509c5 0x14fc137490988ea 0x2424293852d03ea) (w 0x242600486e508ea 0x242e23386610719 0x205e14d88170c25 0x642412c8250535)))) (q (q (q (w 0x236c45f828509d2 0xac414d490d8ac2 0x18d424684a70abe 0xfd430986250ba2) (w 0xfcc40f8156921f 0x244e3e281529223 0x14dc20e890d0a55 0x1a3c06c890e922b)) (q (w 0x93c48684070862 0x1c6c37285370a56 0x54a487c70d0e3a 0x246607089179042) (w 0x1c5443481110d92 0x247622c87169237 0x1c5419c890f1236 0x138c238870d08ba))) (q (q (w 0x1c742ba844f00b6 0x23b448a49099212 0x7d4465490f8a6e 0x246e29d8526922b) (w 0xe64233491f88ea 0x1a3c48186c89243 0x243421984310e2e 0x1c6c37285370a56)) (q (w 0x1c7419c8111065a 0x6ec0cc4923923e 0x189431a8493091a 0x182c1de83f10c26) (w 0x160c30e85df0b76 0x37c06d80010b02 0x1b2448b86e30e26 0x1c5419c81110082))))))) (q (q (q (q (q (q (w 0xf4c28a891d10d2 0x16c2718471052a 0x248c48f871d0aea 0x242422e8715089e) (w 0x14ec29541bb86ea 0x3c22780bd1213 0x246a0ddc6e50376 0x6ee0dd8923899a)) (q (w 0x113c36481111205 0x1a3c38a83390e2e 0x14ac48684330862 0x1c6c3728537121e) (w 0xab2486c71d065a 0xc92487c1a30592 0x24961cb85f78bee 0x532484c2691211))) (q (q (w 0x56c0c8886b0426 0x19b4073890f0192 0x4b448188ff0d1e 0x1c6c372844f0222) (w 0x1b2400280030aea 0x242429d852b04be 0x32638a83390e1a 0x16a4227811102a5)) (q (w 0x3841fa860f0c9e 0xce443480c90d92 0x243422e891d0e2a 0x247c491871d0376) (w 0x53623884e28193 0x23da0ddc7cb0b99 0x189430945cd81b2 0x32606484488c1f)))) (q (q (q (w 0xffa2e9c5eb0ba5 0x322309c3fd005a 0xd1c1fe40c99246 0x101c23143478c26) (w 0xaac01581b28dcb 0x13ac19947cb8552 0x32638d80c91213 0x2422486c0e102a5)) (q (w 0x32638d80c9078a 0xab248fc3c50665 0x7242b14923839e 0x127a493c4b5093e) (w 0x14a2494c4b5034a 0xc92495c53904be 0xbc1a245f18be2 0x1572496c49d093e))) (q (q (w 0x14d42b5492f895a 0x7741b584de9263 0x24d61b784489267 0x24de29c825f0a55) (w 0xc9249cc0c91261 0x24d419945f58bea 0x1f042a7493b8e36 0x19042d58154927b)) (q (w 0x1c41c886038c06 0x1c44248466927f 0xe8420683390cda 0x1c5438b86c9072a) (w 0x24ec22e84590986 0x1c7c27b89310e46 0x1c74064871b0666 0x250618b87109277))))) (q (q (q (q (w 0xa6a4a1c0d711ed 0x13dc261494581c2 0x25261ca890a928f 0x15aa4a5c53b0ad5) (w 0xdac485494d8192 0x14ec4a6494f89b6 0x8140fb493b9276 0xdbc199494d85ca)) (q (w 0x136c38d891b12a3 0x32449d847509fa 0x254e256850a9277 0x204a4aac5210ad5) (w 0x1c40aa49578582 0x256e19a839092b3 0x2576155802b0551 0x1c7a4afc2050ae1))) (q (q (w 0x1c4336496189ee 0x2ce059828892c7 0x6c2139c17704e5 0x121c2a341b182e6) (w 0x9c60bb82708513 0x6d20fbc17503ed 0x5dc13741b582e6 0x12fe24184be84df)) (q (w 0x1312260c4830981 0x5dc3f844c58906 0x1fc622e88ae8a8f 0x23c2449c4871125) (w 0x5dc4a648af890e 0x12a623e84a891e3 0xcf2299c47f0a65 0xc741b6433d8636)))) (q (q (q (w 0x12ae23e84aa86db 0x66212cc16f04b1 0xc7c1de419982d6 0x66e0b5819a877b) (w 0xf0a0b8c17108e5 0x39c48740e581ca 0x11ce38488508787 0x17322bfc47f0afd)) (q (w 0x160400045cd881e 0x160e2c180008b03 0x5f2000c57d0001 0x16cc0be457d8b62) (w 0x16ce2da817c8b63 0xa0a0bec5b702f9 0x17bc19242838b96 0xc962f983248b6b))) (q (q (w 0x159a2dbc65b0acd 0x197c2d145678cba 0x166632785988b47 0x166a2cac6410b29) (w 0x17ac2ce459b8c4a 0x172e32b86288b3b 0x16c22f5c6570bf1 0x19642da45b18cb2)) (q (w 0x632480008b6b 0x18aa2f7c6490be1 0x18fc2c845f18c7e 0x16ce31f85b28b23) (w 0x186a192c63f0649 0x18742c045f38c3a 0x17d630e85f48b03 0x16822c9c5df0b25)))))) (q (q (q (q (q (w 0x177c2e445a18bbe 0x160e2ef85828b93 0x3a0b9c173001d 0x5e400741838306) (w 0x5a60b4800e82f3 0x3a0bac175001d 0x604007417782ee 0x177e379800e8303)) (q (w 0x3a2fcc6fd001d 0x1bfc007461b8d8e 0x1896383800e8c3b 0x3a314c703001d) (w 0x1c2c007462b8d56 0x3e335800e8c7f 0x642003c0070321 0x340c8400b8016))) (q (q (w 0x11ec1908170801b 0x6461f088ae82e3 0x247a23dc16f0afd 0x136a2bfc93b0e36) (w 0x3244b0836f12aa 0x136a064c57f1276 0xf1448d464186de 0x5da327c3330c93)) (q (w 0xc5232bc00b000e 0x8bc4a0465985fa 0x1405d88c48cb7 0x197e2f483168cbb) (w 0x19ae2a9882307e5 0x1aae2d487b50aa9 0x130a363c5c50725 0xf8429646f389de)))) (q (q (q (w 0x180c1c946fd8a52 0x1c0e27c85768dff 0x55c06f80db0b05 0x1c2e29b892e8e0f) (w 0xe541d48963071d 0xc643db85549047 0x143c285822f094e 0x34003885a8f6f)) (q (w 0x180c1c748518016 0x157c24a82a88c07 0x243e1da83f2915f 0x15c429782f91025) (w 0x247e1da844a9237 0x1c2a4a0c0d711c1 0x17a418a494d885a 0x19ae06c866a92ab))) (q (q (w 0x100a4b0c7a70629 0x9c0b94963819e 0x19ae15c866a92cb 0x24424b3c5f50c79) (w 0x154a4b4c41101ae 0x192c4b5c3151116 0x25b630a860d0bd2 0x25be2d8863b0951)) (q (w 0x54619c807102a1 0x10443478161075d 0x184c05b885a92e3 0x1124225805d07fe) (w 0xccc4b9c3bf10b7 0x19324bac4590e36 0x23944a085a90a2e 0x25de4b683f28c9b))))) (q (q (q (q (w 0x1934088844b076a 0x1c4434780d70582 0xebc0b089798d92 0x1c544b880c90e42) (w 0x1164236846b12ea 0x201c41143af8e46 0x19b403881550b56 0xdac08886c90752)) (q (w 0x116423584490896 0x25c61f0888c9047 0xebc38d83331046 0xb0432686c8875f) (w 0x116422587110222 0x10bc38a868f080e 0xccc1d7841b07be 0x32439087230e36))) (q (q (w 0x13b41468850875f 0x236c2b0856b0ade 0x1132326c71b0a82 0x1932411c36b0222) (w 0x1c6c19983af085a 0x19362a0856a875f 0xed44bac36b0891 0x25f6274850c92f7)) (q (w 0x15c232ec0c10cb9 0xa4c144497f8526 0x260e01484049303 0x26062b589810ae1) (w 0x824428c71b10a1 0x7600e833c930b 0x12a219ec07b0bd9 0x9044284987838a)))) (q (q (q (w 0x233c4c049898486 0x2636257849c9317 0x263e1ad83570a15 0x2646287835f0a19) (w 0x761c7801d0719 0xe4a3dec4fd0f79 0x264e19d83f50032 0x13f44cac47509b5)) (q (w 0x155413e8532932f 0x14f4294427d8a9e 0x14344c483ac9333 0xca419684f70a16) (w 0xa4c2a784a71302 0x1c8c2b8856b0a5e 0x12400c85829313 0x5f200cc391071a))) (q (q (w 0xc6413a8301057e 0x90c3888851062e 0x266e3718719045e 0xfc41fa80ab0779) (w 0xef400c860a933b 0x2ae1f883f50156 0xccc258898f0f79 0xa4c29d836f10a2)) (q (w 0x15ac4238995040a 0x13e438d84e50ae2 0x19b4120899a932b 0x119c1ca839b0a1e) (w 0x17bc2fa861908ae 0x119a4cdc7130e32 0x188c490899b06f2 0x262432a86530bd2)))))))) (q (q (q (q (q (q (q (w 0x21a422f872309ca 0x153c4c385529337 0x267e266844e930f 0x26862f7861908ad) (w 0x25ca320c4e70c81 0x1394446898107c6 0x1241b649a388ba 0x1fca024c391071a)) (q (w 0xf2442d47f389ee 0x2014231485b88ba 0x255431349a5862a 0x1060208578934f) (w 0xfca4d4c1250fe1 0x15da4d5c29b0a3e 0xdd422649ad89fa 0x15da4d8c12b135f))) (q (q (w 0x26d638f89b389ee 0x90442885451301 0x1fcc287866d0962 0x15d41ca839b111a) (w 0xf4c4c049b789ca 0x266e27285751336 0x118431087b51311 0x117c27289b71336)) (q (w 0x113a230c9b510d2 0x17f24c4c12b06ea 0x1c7a024c0490032 0xca44c0446188c2) (w 0xe5438f84e50986 0x253a261c5750e36 0xce4261871f09ca 0x15d4230871d08ee)))) (q (q (q (w 0x11864348715136a 0x1292261c51707e5 0x1c7a4a7c1af0682 0x127a4cac461132a) (w 0x26124cdc4a506b6 0x15c44c8853d0976 0x1c7c272888d0fe6 0xc8c1b64985872a)) (q (w 0x55405585fd00ee 0x17fc30680190222 0x187c06d844f0b5e 0x119c47b836b0c4e) (w 0x15d436489851216 0x1b8c389893b136a 0x265438e83390a2a 0x6638a886908c2))) (q (q (w 0x1fca4dbc12705e1 0x13dc4c248a19142 0xdac2bf838d0e3e 0x15fe19c844d11ae) (w 0x13dc27287db1119 0x111c4c2c71f0fb7 0xfc430888070afe 0x15fe38e8339076a)) (q (w 0x26124dcc0770bd9 0x64230857f0882 0x6638a899510d2 0x118600c89a30e3d) (w 0xbcc2bfc28704e1 0xcfc201486985ee 0xd8c3f9871e930b 0xf2442d893b06ba))))) (q (q (q (q (w 0xff200cc01908c2 0xd8c3f94461931e 0x11742bb485b86ba 0x11824d1c4f7132b) (w 0x118627b84e510b6 0x26ee29e82630a51 0x26f60fa812305e5 0x26fe22680bf07a1)) (q (w 0x1164196836f126a 0x270e439846e9383 0xfc24e2c33907e1 0x11644d949c7876a) (w 0x272e22c85769393 0xeba4e6c1eb05e5 0xe8e23583a3073a 0xcb44e7c4eb1301))) (q (q (w 0xebe00c8717075e 0x1c5c4e8c3a30e3d 0x10d44bc49d38032 0x101c00c8717075e) (w 0x1c54390872313a6 0x1c8c21089d08e47 0x116400c8717075e 0xaa21d7c0190e2e)) (q (w 0x2c4066472384d2 0x2472058c10d021e 0x222c18a491d8032 0x247442d83a29117) (w 0x6438b83af0192 0x196c4c840198e3e 0x150417c836f0666 0x13dc446857109b6)))) (q (q (q (w 0x1bda064c71b09ca 0x12dc3f943a38bf6 0x6c21d7c3950e3e 0x17ee24f849d005e) (w 0xfda32dc2b10abd 0xcca1ddc3bb01b6 0xe5c4dc46f7896e 0xe341c983b70732)) (q (w 0xce44c983bb07e2 0x109c20e8332923b 0x264e02d81f692f3 0x26e624e83591259) (w 0x10c621c84310665 0xe4c20480770679 0xe6419c83bb123a 0x139c285433d872e))) (q (q (w 0x8240e788508777 0x15c428685430ac6 0x13f4272888d095a 0x26fe4df8448923b) (w 0x15c24e9c28d10a1 0x1c424eac4ed10d6 0xe5423386270cbe 0x143428582f9045e)) (q (w 0x13f427284ad0ae2 0xcf41c6465f880e 0xcf619c860f0c0a 0x275e2a182c70abd) (w 0x15c2482c36f1209 0x276e27689d9860e 0x150c4eec3050add 0x6448e871e93bf)))))) (q (q (q (q (q (w 0x179c1b5833c923b 0x139427b80c909b6 0x6437187130e32 0x1a3c2e6870c8193) (w 0x1c7a19ec2d10596 0x1c84064c4770192 0x1c5c38a891d0e3a 0x15c417484e08b9b)) (q (w 0x1b8e1b788d709d6 0x1c6617980bd04e1 0x132c2b489e185de 0x1c404b866c8997) (w 0x1ff418a409780da 0xc240358165012e 0x2654265857105f2 0x1c44347870d01aa))) (q (q (w 0xb4416581cf03aa 0xccc25e85630562 0x25cc46d89b10dc6 0x277c42885cd08ba) (w 0x11dc00c871b13b6 0x1c842b2870f123a 0x75619e8850812f 0x1c7a04bc0970d91)) (q (w 0x1b8a19ec0190cbe 0x1c72265c9050aea 0x1c8438a833d0192 0x132c45c85768193) (w 0x32422e8979067b 0x1c3c04b80190e36 0x1c8438b86c90aca 0x25c22c89d0812f)))) (q (q (q (w 0x10cc21189c08193 0x6438d80970192 0x32613382ae812f 0x10022e6c39511e9) (w 0x158415683e1092e 0x197e16680eb0ac6 0x15c2336c2c70ac1 0x1b8e276868f861a)) (q (w 0x158a387c2cb0ac5 0x12e4286871b839e 0x1fca38fc4e509ee 0x21cc3f947fd894e) (w 0x22e61ca851090a3 0xeea469c02d11a5 0xfe449d43bb90e6 0x11d427e83591372))) (q (q (w 0x14e433643f98f7a 0x24ee49385fa923b 0x15ba4b9c3cf0a59 0x3540a949c18422) (w 0x25e41bf844893a3 0xbc24f1c3c908ba 0x98c29549e584d2 0x109c49c49e78a72)) (q (w 0x7524f4c0970032 0x24c42b784ed051a 0x157c1fc871d0672 0x1c5449c8363075e) (w 0x6429a871713d2 0x278c49841d5812e 0xccc2778930875f 0x8444e943f9878a))))) (q (q (q (q (w 0x236c2b089310ade 0x6404b81d50a6a 0x25e2e5857c8033 0x664da84590031) (w 0x7561948541117d 0x24ea2e5c5410665 0xcca38bc563059a 0x454383464d8c9a)) (q (w 0x273c199470782aa 0x216c467843a8e3b 0x33c0ab443b89ca 0x1f063e08462917f) (w 0x55a28dc51b0535 0xe543f948cf81c2 0x245609589149273 0x2346272885b11a1))) (q (q (w 0x1f9249dc26d05ed 0x17d432249b5937a 0x273e2068466937b 0x260249ec93d08cd) (w 0x158a4e9c32d09de 0x23ba4f1c4b505a2 0x14f42b749e981aa 0x15ac2ab850a93d7)) (q (w 0x11c424749ed89de 0xac05d817293df 0x27ce0f782f293e3 0x11924fac2c10e71) (w 0x7c417b49f78c4e 0x27ee23a84e293f3 0x269620b82c11349 0x27f608c811b0b05)))) (q (q (q (w 0x27fe11882330af9 0x2132500c4d90459 0x8cc0be484d8742 0xa1c17b4a038462) (w 0x2c3744a0585e6 0xbca503c731001a 0x1c5034a09824e 0x113c08888fe940f)) (q (w 0xf8c1ef85269417 0x283e040822a941b 0x2832508c1f105e5 0x8e41144a1388ea) (w 0x285e143856e942b 0x286622680bf0891 0x127a2e7c0d70b9d 0x19841c74a1b8342))) (q (q (w 0x9f64de827c943b 0x12424dec731140d 0xcca3e6c5550f9a 0x13f450989b906c6) (w 0x6841134a0788ea 0xbcc05e82ee943f 0x288e104850e9443 0x5140a3820f00d1)) (q (w 0x9e43228532944b 0x289e0c9821e8c8b 0x64c2bd4a298b1a 0x15ee24e84a5094e) (w 0x28ae0c2823910c1 0xbda516c37d0759 0x2e40bb4a2f854e 0x149c145826e9463))))))) (q (q (q (q (q (q (w 0xa2c2964a338a5a 0x21d251ac3c90a4e 0x9bc2964a3783fa 0x21a251ac3c9146a) (w 0x6ac1564a3983de 0x5d40b9822c9477 0x12940e681b0947b 0xbf418b41b1893a)) (q (w 0xa7c0ee824a947f 0x290643287928497 0x100a3d5c7ab0435 0xa62521c36306b6) (w 0x101214cc5e11022 0xa44554a45888e 0x1292455c40507fe 0x21ea523c0270052))) (q (q (w 0x78443a4a4985f2 0x65c3bf41df83be 0x236646c833283c3 0x15c2525c4ad093d) (w 0x125c0d94a4d89ea 0x293e275856a892f 0x294627185750899 0x294e26484410aed)) (q (w 0x29462b782e714a1 0x294c52882e50add 0xd8c2af85470ad6 0x149c0608a4f0666) (w 0x293e50685350a52 0x14d452784850ad5 0x13b4183856c949f 0xa14241865714a3)))) (q (q (q (w 0x158446d855d0a8e 0x14a429380c1149e 0xdfc2714a4f8a6a 0x1f4333437f89ba) (w 0xce41c84a5380e6 0x7860f0872c94ab 0x173a50eca1d08cd 0x3841f94a578672)) (q (w 0x1b7408b86be94b3 0x13a426e4a5b8e92 0x3844774a5d89ee 0x1e5419c839294bf) (w 0x298e03e86ce94c3 0x1e3c00580070c49 0x2c00386ec94cb 0x5cc1134a678e8a))) (q (q (w 0x29a6005800702ea 0x8a4113805512c9 0x299e0068a6692cb 0x29a2535ca2112c9) (w 0x29ac1794a69801a 0x186a536c1e314d7 0x3436c80070016 0x343784a6f8db2)) (q (w 0x29c63ab80070016 0x29ce0d480e7055d 0x154a53ac4fb044d 0x81417847c18f82) (w 0x266c1a24a7785ee 0x29ee23a84a494f3 0x29f63ac83390ea1 0xbba53fc475093d))))) (q (q (q (q (w 0x7241134a81851a 0xcd42524a83839e 0x2a1e18389e0950b 0x28aa4e0c9c10ad5) (w 0x1372515c4f109f6 0x13fc0f38a8989da 0x78c44c82f29517 0x2a3e27e84a2951b)) (q (w 0x1442142c2851501 0x13942864a8190e6 0xf361e688ac9523 0x119a549c1a9055d) (w 0xc141774a958736 0x1f5627f87d4952f 0x24b254cc1f109c5 0x2a0a54dc32b0906))) (q (q (w 0x6b41154a9d83e2 0x67c5074a9f948e 0x67c0408224941f 0xa641894aa18476) (w 0xe7c1d283328533 0xd7c28183aa873f 0xac11543a58706 0x28c42ba8503804a)) (q (w 0x29ba551c2ad0552 0x2972552c23d0472 0x974006847703ce 0x494226425d84d6) (w 0xc9c1d94a5d86ea 0x16c17843b18762 0xece145829311f6 0x2a9e120824314dd)))) (q (q (q (w 0x2822291c52308ed 0x5c0184a098612 0x22c233839106aa 0x25fc44640318736) (w 0x13e444f497f89ca 0x12b427c850c913f 0x2aae27b89909553 0x2aaa556c4f10ae1)) (q (w 0x2abe2788aad0412 0x2abc51684f713a9 0x2ace2b286de9563 0x2ac4439856b0a76) (w 0x13c42b883070d9a 0x1740964ab18db2 0x117407284490896 0x103420b86d30d12))) (q (q (w 0x1b8428684a7127a 0x13dc2b583e10a5e 0xe8436a83330c9a 0xc341048ab10752) (w 0xe545578571060e 0x15b2072c4f10db2 0x1394557c543060a 0x2ad6439846a9563)) (q (w 0x188c55bc93908cd 0x13dc2864ab98bce 0x15c417c8317045e 0x12e420384e51572) (w 0x58c2374ab98d9e 0x15c455385750612 0xe74277851313da 0x2ae436a8433086e)))))) (q (q (q (q (q (w 0x29bc38f84b90db2 0x14d455941639562 0x144e46d81630d9a 0x150c558c28d0add) (w 0x2aee272856c9573 0x150c55ccab90ac1 0x144e2898a6f157b 0x2afe28985571119)) (q (w 0x1b3428389311565 0x196c18a45078fe6 0x1b3c23386270bd2 0x1b542a0856f05f2) (w 0x143427784330666 0xe5420386d90a0e 0x58c27b87f306ba 0xcca0b1cabf0a26))) (q (q (w 0x49c2254507874e 0x196e185856e8a27 0x2afe1b183590f79 0x2b061a2845d0895) (w 0x29bc0fb81a11336 0x2b0e02f847509fa 0x79c2fd835b1581 0x9ac05e8ac3030a)) (q (w 0x13f400280c104ca 0xdbc3274ac188ea 0x1b64560861b0682 0x1b72560c05f08ea) (w 0xd04537892d0962 0x98c3f281eb0686 0x17c23a84fd1582 0xd041e7861a9583)))) (q (q (q (w 0x2b0429686fd12a2 0x1bf623a86d900be 0x87a560c3750c35 0x139436e48099012) (w 0x1bf4562c4dd1587 0x242237ec47509fa 0x1bf44cb86d90c92 0x144436e464988ea)) (q (w 0x266612f89989213 0x24240e38a6f0bf6 0x138c4cb820703e6 0x266c1ad83570dfa) (w 0x242623a84fd0c92 0x14b4563c0bd089d 0x10443354ac9879e 0x2424564861a8cd7))) (q (q (w 0x11d437e86490682 0x6c44cc8a6e8683 0x73400181f303da 0x1ef423a84fd094a) (w 0x6b40fb46498682 0x14a406082630c36 0x29bc37ec53d0a4e 0x13f425281cd040e)) (q (w 0x19241a087bd08ea 0x12940c586fc9213 0x13f4324834108ea 0x396072850e8c93) (w 0x192453782030dba 0x13f425281cd1212 0x2b141a087bd08ea 0x1a4a1a0c4fd08ea))))) (q (q (q (q (w 0x2902324c74d0822 0x1a6a37ec77d081a 0x1e12484c40d0822 0x2b1648486a5081e) (w 0x2b263b784170d31 0xa2c29280c104e5 0x2b14564877a8a4b 0xff41ad8346958b)) (q (w 0x1a8c207878286b7 0x2b3602b82269597 0xab415480b904e5 0x2b4627f8576959f) (w 0x1faa569c40d0ebd 0x2b3411547eb83e6 0x1a61c28068959b 0xe6c10e8933071d))) (q (q (w 0x1b26364866714a6 0x8aa499c3410dbd 0x23da56ac1d3039a 0x7bc5184ad78672) (w 0x15da56cc2f105e6 0x7c447d4adb8a02 0x14e029806a95bb 0x2b7e193832d0879)) (q (w 0x19023d0c45d0f41 0x13fc421464189ee 0x254e27c89529087 0x195a484c9091591) (w 0x14643224657801a 0x287e2808a1e8c8b 0x2a42515c18d1455 0x3bc5494a9189ee)))) (q (q (q (w 0x1fae27f87ea9527 0x250a0eac33103a9 0x107432f4331881e 0xeee27b83ba883b) (w 0x28e232fc4591269 0x1cc1c849438012 0x299a51cc3390736 0x944c14a678e8a)) (q (w 0xc002812c9307 0x21562808854825b 0x1242564c39b0cc9 0x121428644918672) (w 0x6744304ae18906 0x602571c4fb0356 0x97c1358a7103ca 0x127c4cd84c483cb))) (q (q (w 0x136c02f81f6898b 0x7da573c4dd15cb 0x211c4cb805f0406 0x2bae149855e95d3) (w 0x18fa576c00d1479 0x1e4c003800b001a 0x29e653c84a495df 0xffa072c4f101c9)) (q (w 0x79c53a4af187c2 0x2bd61c2806a95e7 0x143257bc0eb0555 0x81c1774af9899e) (w 0x2c006817895f7 0x195a57ec481000e 0x340b94aff84b6 0x17762d985dc9603))))))))) (q (q (q (q (q (q (q (q (w 0x2c0e0f884ff14d5 0x160a582c3c90c25 0x160a089c1150226 0x49c22640d381a6) (w 0x2c2630783f6960f 0x2c2e27d823f0451 0x137a586c0810459 0x9a417748bb9176)) (q (w 0x2c4601682ac961f 0x9a4391802b0555 0x68c57f82aa9627 0x6442b74b158056) (w 0x2c6619c83f6962f 0x2c6e01380250559 0xd7e1af835d0ac5 0x2c76211843701e1))) (q (q (w 0xaa258fc1a90459 0x69457f4b218356 0x29e2591c2ab055a 0xe541c84b25834a) (w 0x2ae19c80aa964f 0xa6a372c6e50ac5 0x2a0c57e4b2984aa 0xb2c57e4b2b850a)) (q (w 0xc141784b2d858e 0x2c006868c965f 0x1a7634e80070d3a 0x1f3a598c575153d) (w 0x11941bd82010386 0x22404583170632 0x10242ca85e10c3e 0x23fc2d587a50816)))) (q (q (q (w 0x2cce038839b12b2 0x70c1aa84090f9d 0x119c232837b0402 0x22404583170632) (w 0x1e942ca85e10c3e 0x674156408b8b56 0x1c0ba41c38592 0xa340e48201801a)) (q (w 0xeb21aac2af0556 0xeb6286851109de 0x150419984ef0ae1 0x17ee25685fa966b) (w 0x12aa59bc5350abd 0xe8419944ab92ce 0x2ce627b888692cf 0x2cee07080d50d31))) (q (q (w 0x2c00680070df1 0x1b3406b873e967b 0x35c3954b3f8d26 0x3a59dcb3b0d22) (w 0x1df459e4b418016 0x34003861c967b 0x29925a1c7870016 0xf242254b45801a)) (q (w 0xd743d04b4788ba 0x1f41c9435d86ae 0xa725a5c3391693 0x1eac1894b4d81c2) (w 0x2a260f58a888f57 0xc525a7c1eb161d 0x1eb40b94b51856a 0xaac01582930766))))) (q (q (q (q (w 0x1eb6145828f0552 0x1e0a5a9c07d10bd 0x174c5a64b558aca 0x2d664bf878096af) (w 0x2d6e11a806f10b1 0x117436a80e10edd 0x17262e4864696bb 0x120e24384830ab9)) (q (w 0x91a323c8a50eb5 0x74412348a5839e 0x264a0e8c09d0132 0x136c27084cb09fe) (w 0x1386134852a848f 0xc5245bc18b116d 0x105449049938582 0x6bc07382ac9243))) (q (q (w 0x2d8628a8ace96bf 0x2d8e24f8ad50989 0x8a241cc1f51071 0x15943bc4b6583e6) (w 0x217603f885c96cf 0x14aa5b4ca4714f1 0x46c2bc4b6b879e 0x2dbe256855e96db)) (q (w 0x171a5b8c4370ac1 0x137a5b9c23d0472 0xa7a5bac4e706de 0x25344394b778326) (w 0x10c4385833296f3 0x1c2e47a83a1074e 0x23d6185830d0b8d 0x20b459b84b90eed)))) (q (q (q (w 0x2dee3a883150562 0x1dda5bec4b11521 0x171a5bfc8f5047a 0x27ae11c823d13d6) (w 0x1dda5c0c5350add 0x21da4f5cb7f13d6 0x1dec4168b7f8a5e 0x1394498856b0a1a)) (q (w 0x178c3da877709f6 0x2dee17c88f516f6 0x2dec5c1c4e50ae1 0x10c24f5c77713d6) (w 0x104c2fb4b7b89d6 0x2e1e5c18776970b 0x20b45c4c5351119 0x2e364bf830e9717))) (q (q (w 0x1e940aa806d1132 0x13ec5c583150bc2 0x1cfc35a811705fa 0x55244cc7770ea2) (w 0x27ac44c4b8b8f4a 0x54a44ccb870da6 0x231a4f5c7a505be 0x231e0a985a905ae)) (q (w 0x17845a84b8f85b6 0x27ac14d4b918f4a 0x2e564f585e09727 0x2aa25cbc5430b8d) (w 0x2d9c39f4b9989ca 0x12e421885629737 0x171a5cec2d109de 0x22645b34b9f89e2)))))) (q (q (q (q (q (w 0x116422548998e7e 0x2e8e06281469743 0xe7a5d2c52f1119 0x2e9e236846f085e) (w 0x2a425d4c4fb0aed 0x2e7e5cf8bab83ae 0x21da5d6c4b30ac5 0xa5c0ab48778f6a)) (q (w 0x5c40e0848e852f 0x160c2bc862d0afa 0x86c110807500f2 0x4645b6448f832e) (w 0x123c118821a8af3 0x1f9c128825305ba 0x17843df88110c5e 0x1b4c0cb83150aca))) (q (q (w 0x1dc43b0877b105a 0x86e39587510dea 0x1c54369807d0fdd 0x94616f82dd1132) (w 0x24c2129cb890eed 0x1de2247c43109d6 0x1cfc10d856504a6 0x1cfa10dc8990e2a)) (q (w 0x204439587e704a2 0x20b43bd83150bc2 0x266c32742518ea2 0x11d448282510326) (w 0x1dcc2b2877909fa 0x94610d87750e7e 0x1de4129c475149d 0x86c3ba82510aca)))) (q (q (q (w 0xbe45c3421b8e7e 0x23ac44f421b8436 0x252c4b3425189f2 0x13dc2bec50f1322) (w 0x8bc10f464f89ca 0x1e403a85808fcf 0x139427b850e80f3 0x226659d86d28fdf)) (q (w 0x29e244fc7df0439 0xb2c2e348eb88ea 0x79c26f4967858e 0x16d430b84189337) (w 0x80c10684de8833 0x144427986f68c2f 0xe8428344f38a1e 0xab2279c4f30a0f))) (q (q (w 0x178406787bf144e 0x1f2a37bc3170ffe 0x28b426f4a2784be 0x28c25b6c50f1322) (w 0x28ec1548acd0a06 0x1fac55145038356 0xa342b64baf95c6 0x2eae11e8baa9763)) (q (w 0x8e40f38ae314e9 0x2ec61478bb09767 0x1dcc2728bb30b8e 0x2ac61478ab0976b) (w 0x2ed610d8bab1769 0x2ecc11e897f0b8d 0x1dcc4d984e5175e 0x2b345514baf8436))))) (q (q (q (q (w 0x1ddc5da8bae9767 0x14342ac89c0975f 0xb1c4b38b73173e 0x25fc5b94b9f8436) (w 0x2ede320864c976b 0x244c203883708ee 0x97408b82ab019e 0x6a447a88030d6a)) (q (w 0xe5425c8aa30ae2 0x1fbc54887eb1322 0x26cc2728bb50a06 0x2e7c10d873f0ee6) (w 0x1dbc5d786d30eee 0xb1416485c684bb 0x23d607188028fd7 0x1582551c4ed1261))) (q (q (w 0x275c2a184c106c6 0x97612e8714973f 0x2ab25d7c2090ae1 0x2ec40e785c70412) (w 0x2e942a84bb589ca 0xbe418a85e30f6a 0x2ed454884a70ae2 0x1ddc158877b09ca)) (q (w 0x61c513821a976b 0x11dc5728886944f 0x2ed410b818b144e 0x289e12e84e50ea2) (w 0x26841bb8073071d 0x119423384150826 0x17842f385ff0c46 0xbe41878317025e)))) (q (q (q (w 0x1d443b787710ec2 0x1fcc2b88413872a 0x171c12181d30cee 0x13945d7822f09ca) (w 0x8d4209441584ba 0x14ec19983a10cee 0x26440c28571111a 0x1dcc20a87ef10c2)) (q (w 0x97427287510ef6 0x8145564413944e 0x136c02f81f7082b 0x85c2098477110e) (w 0x266202fc4e504ba 0x1cfc5b3841388ea 0x257c2e34a278436 0x1394574884716fa))) (q (q (w 0x1cfc02f8a2716ce 0x17e3bb825d042e 0x144212ec4ed175d 0x2d9a257c4af074e) (w 0x19324afc73f1712 0x257c3bb4a278742 0x10e42b1405f80be 0x1dda4afc2cd0966)) (q (w 0x17e02f8ae589ee 0x25ca574c4bb0665 0x272c02f497384d6 0x272e0ce8ace80bf) (w 0x2e9a02fcae500bd 0x13244df4ae582c2 0xadc18a4ba78a82 0x2ed611a883e975f))))))) (q (q (q (q (q (q (w 0x1aaa5dcc2b70d59 0x8d444246ab894e 0xc5c3eb821c910b 0x179c3118a948faf) (w 0x7740c982189777 0x44406782f3055a 0xc5c0aa815705f2 0x8662f4858d0b5e)) (q (w 0xaba5dec1a91765 0x34003800b02e6 0x1fc3744bbf95fe 0x36c08a85809783) (w 0x2f0e0ab815501be 0x6000859f0239 0xbda2cfc07d119d 0x1f7c1104bc58256))) (q (q (w 0x2f260ee8bc782ae 0xaac17b8193019e 0xed42704bcb8552 0x84410382f289c3) (w 0x24841cc8848979b 0x1e9c0aa4849866e 0x26f425c8734979f 0x4742d0860a97a3)) (q (w 0x19ba056c0ad077a 0xc7c1fb411d8736 0x271c22745a18636 0x242c30f836b0c1a) (w 0x177418149c788ce 0x177603787fe8607 0x23025e9c3391101 0x25eac5ab0622)))) (q (q (q (w 0x2c325ebc07700f6 0x10c42b04b0d83e2 0x2f6e25e856297b3 0x64c3ea4bdd8666) (w 0x23bc5ea88ce97bf 0x283a5eac0e100fa 0xe6447b4be18476 0x88219bc3370816)) (q (w 0x2dda5f1c1930096 0x8d42ee4b778b0e 0x2dde5bb85a88bbb 0x2f963618ac9139d) (w 0x2f9e39984ad0e69 0x2a125f4c39b0d01 0xecc0054a8588ea 0x2fae1f783908767))) (q (q (w 0x124c1b581dd0299 0x65c19c8b4b0442 0x2fb625a84a2829b 0x20520ddc1bb0535) (w 0xcca5f7c2b501b2 0x8dc1144bf1897a 0x2fd603e8a5e97e7 0x27d643e89f50d21)) (q (w 0x21f643e88a90d29 0xfac59d80d90d11 0x2fde03e81569153 0x6741154bf981ae) (w 0x248c1154bfb8476 0x2c1004bfd833a 0x150c16785608403 0x314034814a97ff))))) (q (q (q (q (w 0x15c413882070012 0x2e408540699702 0x20dc2a082710166 0x2ffc01d82d111b6) (w 0x120c5ff86571803 0x3016168810a9807 0xc1459e4c078076 0xac44364c09860e)) (q (w 0x302e11a85e90432 0x1a606c4e50f39 0xb145df4c0f8786 0xc1c57d4c118592) (w 0xc143d6856c95f7 0x304660882aa9827 0x49c4ef806905e1 0x1a60b38a090612))) (q (q (w 0x1c660c582070e31 0x305627584311805 0x56c2428c1789da 0x306e18389cc9833) (w 0x10c460ec36f089d 0x306c601810510ca 0x24c413881290182 0x1a40ad8c19155e)) (q (w 0xe940e9809a820b 0x301c2b18829004a 0x33421882d10076 0x277c2b782010a82) (w 0xbc441e812915ea 0x2bec24283eb05de 0xac45ec482989d6 0x233c3d285e1062a)))) (q (q (q (w 0xbe42b4873500fa 0x121427284eb1052 0x41400c806902b6 0x12e4121850c820b) (w 0x1e3c5a2483d8aea 0x2bf410084dc968b 0x147c14f4c038aea 0x101c0ed8a590326)) (q (w 0x300c01d89e3096a 0x53418a87950562 0x18c42e088070bc2 0x1e941178587103a) (w 0x233c3ff85a90b56 0x1e2c39a879b01c2 0x300a603c07d0aea 0x301c41e8c199036))) (q (q (w 0x15c417c83071262 0x640348105155e 0x301e3ab8c16820b 0xc143ac89e314e1) (w 0x13ac414814d0862 0x56c2ba8c0715f6 0x17042d486310eae 0x1c9c46785ab100e)) (q (w 0x20f43ad4c0794c6 0x2abc2b8830714e2 0x640348105180e 0x301e0b186dc820b) (w 0x1c6260bc5351382 0x56c60b8c15060e 0x306c6034c158db2 0x2abc49882710252)))))) (q (q (q (q (q (w 0x2bec6034c15982a 0x15c41838c06983f 0x1a40828c15183e 0x8d4039887a820b) (w 0x307e1ca87ee982b 0x20f2610c3071559 0xbe45da4c23973a 0x3096268844e976b)) (q (w 0x15bc17885710322 0x28240c8c309024e 0x1ce42cf86e0984f 0x243415b87ba9853) (w 0x30ae20686dd0e6a 0x17843d2890d0db9 0xbe439a82b7062a 0x444615852f0ade))) (q (q (w 0xadc5fa86dc9857 0x2fd6178824f0e6a 0x17843d2859f0db9 0x1cd4616c2b7062a) (w 0x1e746158bf505f2 0x22e625388b897eb 0xe54288859f154d 0x188c2aa8467094e)) (q (w 0x178c2f387a50f6a 0x15d415b83150bc2 0x13945fa459f881a 0x1e62617c019154f) (w 0x14341ca84b114aa 0x1ffc577822f0a1e 0x15c417c8307060a 0x1f407085ab100e)))) (q (q (q (w 0x15d439c86e11852 0xbe4182859e9853 0x17fc52a4c318ae2 0x12c423387330c3e) (w 0x30ce287850d072a 0xc1c18289bd0486 0x30c4365807d0ae2 0x30bc5fa8c29081a)) (q (w 0x12a261ac0190aea 0x145c299827d02f6 0x16d4321863b130e 0xf5c19c8397064a) (w 0x29641fa846708c6 0x1e943da881d0c3e 0x233c424840d0b52 0x298c3af872701c2))) (q (q (w 0x30d43aa874f0d9e 0xbe45c1417b8032 0x1e042f08315064b 0x16b403e88cf0f4a) (w 0x5ec36a87530e5a 0x640828c2702ce 0x15c444e8c24820b 0xc24093856f1702)) (q (w 0x303c314417b9412 0x219c432812b13be 0x7d431445b5859a 0x96c32b83c30c87) (w 0x21942da82f305e2 0x16d627682cd10ce 0x303e12d8c230cad 0x2efa612c4e50b69))))) (q (q (q (q (w 0x157c08082ad039a 0xc1c18285690ac2 0x30961668865184a 0x18a261ac37509bd) (w 0x30de09582e712ba 0x18a461cc5751869 0x2f2c17286570786 0x219436e807d186e)) (q (w 0xaa261bc2cd10ce 0x1c0058c3b82e6 0x30dc41e8aff187b 0x30945578571060e) (w 0x64166886710ca 0x309641c86f8907b 0x59a61fc4ed0ae1 0xb34433817b107a))) (q (q (w 0x143241ec3eb020a 0x273432b4b9d973a 0xc1c4e6c83505e2 0xcc58d809a9883) (w 0xa2419483ab02ee 0x84c27a820d161e 0x62c1038c2115f6 0x84e2b8856f10ce)) (q (w 0x96c32b8b1502fd 0x18a2621c2ab055a 0x84c62180e709ca 0x20d4433812b0ae2) (w 0x190e27286429887 0x96c2b889cd0786 0x219c62182f305e2 0x25740bc84e29887)))) (q (q (q (w 0x4ac22282e905ce 0x1f45e54c458aea 0x1b6c1ca8ad6988f 0x15c0e381a50136) (w 0x186c537840d00a2 0x33c07e8c470dc2 0x1c8c58982ab05ee 0x1372028c86704d2)) (q (w 0x15d45df8afd090a 0x138c1ba817680af 0x15c1e181a508ee 0xc1c4338575055a) (w 0x1e1a02bc2e5060a 0x1bf44278a790672 0x29bc57f8afd00fa 0x1e5a37ec3eb0aea))) (q (q (w 0xfd41f983390a2e 0x1e723c3c40d0a9e 0x1e1e23b8787110e 0x1e7420684c30a9d) (w 0x129c3c384b10f36 0x8bc3da881d03b6 0x1f40ab87ff0b52 0x186c5618c388f0f)) (q (w 0x39c15386fd0f0e 0xb9402b80cf01fa 0x15d4182830705f2 0x7d430d40fd90ce) (w 0x3f44ae82f7188e 0xc1c1828c4500a2 0x14643380191886 0xf0c4ae8c3f15fd)))))))) (q (q (q (q (q (q (q (w 0x1d5c43388390de2 0x30e4272875a81fb 0x311c1e182e50de2 0xc1c1828c4514e2) (w 0x6402886cf01fa 0x219c41e8c2702ce 0x4ac1094051820a 0x3f60c58185139a)) (q (w 0x2d6459e83c31849 0x30e207ec86701fa 0x84e172878109ca 0x31141e18c470df2) (w 0x14436a80fd1812 0x59c082801910ce 0x2efa028c83d184e 0x2efa07ec83513b6))) (q (q (w 0x3f418388399036 0x14407f82c9058a 0x6146204051820a 0x4161f380b281ff) (w 0xf9e32b820105ed 0x16bc4368297043d 0xa5e11a85e90b1a 0x280a1a7c34f0831)) (q (w 0xa5c4fb44198bea 0x7f4181483d8736 0xc5c10e82bf057a 0x7f62f4858d10da) (w 0x1a4427cc2702cd 0x16962d285e080d3 0x277c6118c210b8d 0x11744fbc7770ee6)))) (q (q (q (w 0x16962d2831895af 0x44c5acc3971709 0x554490846508c6 0x17842f387a50c46) (w 0x115422985f6970b 0x11945ac8462984b 0x3740898c2516b3 0x188c0ab81551242)) (q (w 0xc542f085e70f4a 0x1ad403e8b8705f2 0x1cac3bd882d0da6 0x1dc437a876f0ea2) (w 0xc5206ec0190ec2 0x117406e4c3985fe 0x144034815b15ae 0x219c0bd816680d3))) (q (q (w 0x2b5e034845d059a 0x117456b805113ed 0x189c51482ac95af 0x213e56b884e9453) (w 0x1614313892116b1 0x169415882bf0432 0x1f417c82ff0602 0x1efc00f821e96b3)) (q (w 0xc5c3ff85e1170a 0x1825acc07d16b2 0x1fbc049808d06ea 0x200c0958bcb05ca) (w 0x171c16483c310ce 0x1ddc6108b87060a 0x1d845ac808d845e 0x56c35a86f50ee2))))) (q (q (q (q (w 0x24e00c86d300fa 0x161430f89211849 0x16940aa82bf0f4a 0xbe417f8301026a) (w 0x160c6124b8580fa 0x24840548115003e 0x1efc3118155043e 0x1ffc2f085e70f4a)) (q (w 0x1efe03e8b85062e 0x17d43d2861f1241 0xbfc09a8a0302aa 0x2e16229845500fa) (w 0x1f4049808d0f7d 0x213c0ad86b50da6 0x1bd43b787510ef6 0x6403487610ee2))) (q (q (w 0x7f2028cad700a2 0x107c1564069846a 0x2362ba82c90486 0x142049caff1821) (w 0x3842ee405188ba 0x22e159808a83fb 0x107e2d582d91181 0xe6c11a808b16b5)) (q (w 0x1d0c33880e1119e 0x1c943a086eb0e7a 0xb6410e408b94a6 0x19fa427c2350bba) (w 0x213c341814d04a6 0x159431885c1100e 0x38446785a90b56 0x1cd2460ca530aea)))) (q (q (q (w 0x159439b8535111a 0x17c56bc08b1182 0x59c3718c0696b7 0x2d6e028801916b6) (w 0x20260cb880914a9 0x1d1c61284ad0dc9 0x6540cb82b10b0a 0x1cf4375885f10b2)) (q (w 0x17343a346e58e86 0x2d34612819708ca 0x8bc11983110b0a 0xbfc18087490dca) (w 0xcdc3a1873d0dd6 0x187c2d4858701c2 0x173603e88cf0f4a 0x118c23284091249))) (q (q (w 0x8cc1598585184a 0x17343ff83150462 0xcdc3d285e10c3e 0x1abc03e80e1119e) (w 0x1b34375873d0e86 0xb5c5ea45cd8e4a 0x15d40a642d785b2 0x201c2e085a90c62)) (q (w 0x1b9603e88cf0b56 0x1fbc41b83a10861 0x217e3ca87970743 0x217c1298b990f35) (w 0xac443286e510bf 0xb5c3ff8315045e 0x233c2b287a50bc2 0x58a372c0e100fa)))))) (q (q (q (q (q (w 0x15d411786dd01ca 0x1b6c2388bd29733 0x1b7c3178253149e 0x2e6418b85650bc2) (w 0x18be37286a705fa 0x1fbc372c39514a9 0x1cd4398856510be 0x217e18a822f0562)) (q (w 0x1e9440385e1062e 0xbf408b81550b56 0x18bc36586ad00fa 0x2f2e0ad80190b9a) (w 0x2f2c396862f0e81 0x17c5ad815b0032 0xb5c5d74b5b80a2 0x17042f0884f0d0a))) (q (q (w 0x38446785ab0f4a 0xb6c60a484f94a6 0x19bc41888ff05c2 0x17c045884f0e5a) (w 0x10345dd88848117 0x2eee37086670daa 0x17c00c808b0d96 0x11ea045cb5b00a2)) (q (w 0x20742a98a59015e 0x16a411882330f6a 0xadc467885914be 0x3843a6807d081a) (w 0x30342be879e815f 0xadc520847b8f3a 0x178411783150562 0x159416b87a50ffe)))) (q (q (q (w 0x15d4057807d119e 0x27ac4384a4181c2 0x1d0403e8a5f171e 0x21c60708a410b5a) (w 0xaf411885851849 0xc5418b8463057e 0x5543d285e10c3e 0x1f417e81171092)) (q (w 0x1c9439c88310d5a 0x1cbc37387290e5a 0x30b2438c05f10e2 0xadc409852f111a) (w 0x1b2c36682fd081a 0x21c435386e10daa 0x645ad808b02b6 0x1d62045c05100be))) (q (q (w 0x201c4f5c253029a 0x16ac3ae86310b82 0x15d446785650b52 0x290603986cf0e4e) (w 0x189c2d788cf0d9d 0x10341cd807308ce 0x1c9c00c8a410ebe 0x1d4c02f86730e76)) (q (w 0x1d72520c0510116 0x15d4531856513d6 0x201c2e085a90c62 0x1c9c08b890d0b56) (w 0x2e943ad49eb8d9e 0x17d431e8339130e 0x118c1bc834d08a6 0x1d7c20689191226))))) (q (q (q (q (w 0x3843a7875513d6 0x1e9430f85a90f6a 0x1c9c3588117121a 0x1cec520815b0d9e) (w 0x17c00c808b0ea6 0x28a4233408b80a2 0x299a1a6c4070202 0x2ffc56781cd0dc6)) (q (w 0xd342b185610a6a 0xe6c11a82cd02ce 0x64338808b00e6 0x1c1c492434d80a2) (w 0xfbc2c586050722 0x1f410f8b530b86 0x1d22492c4090816 0x299c492822f09e6))) (q (q (w 0x15045678193039a 0x158c2b0883717fe 0x219400c8575080e 0x1d0c39e86eb059a) (w 0x118c1cc8c2489e7 0x162c311870708ce 0xc040dc85d6924b 0xc5c18c821f05fe)) (q (w 0x12422ebc5c30bce 0x12b456787470326 0x158c41b8bff094e 0x27bc3a349eb859a) (w 0xfe45b784a70a4e 0xfe64328535166e 0x2a4444384ad08ed 0x64c11081dd07f2)))) (q (q (q (w 0x27ac0808439055a 0x18d42eb822f0e92 0x15d427989250b86 0xb342a4829501ea) (w 0x1abc3a1873d0dd6 0x64366807d02b6 0x22c028805f069a 0x2cd41868656869b)) (q (w 0x12dc25c84ad0f96 0x21942b1856117fe 0xb6c59943f9859a 0x1a0c382876b0f1a) (w 0x159417c82fb1702 0x195a17dca530dee 0x155c2b789c10616 0x10e415583ad0972))) (q (q (w 0x8bc45383f90202 0x21942ba816705f6 0x22c1a68019059a 0x215a17dc05100be) (w 0x1bdc2b282f91702 0x195a1fcc2cd00fa 0xaac0e6825f1382 0x14d459b8101055a)) (q (w 0xb34432879b106e 0xe544f68bd88203 0x20dc29a840708ce 0x10e616688650aea) (w 0x2aa41ca8a550f2d 0x187c21c84e50fde 0x10e62d587a5100e 0x55408b8b890d81))))))) (q (q (q (q (q (q (w 0x1f42b281010872 0xbec0ad83f9045e 0x22c028805f0032 0x305c36f4101869a) (w 0x4061a681010aca 0x159417c8b810f05 0xbee33c82350dee 0x1e042b283a10f05)) (q (w 0x1adc17e86f7045e 0x6403e82fb02b6 0x1d0404582cd10ca 0x40436a80510202) (w 0x17841708b8a8203 0x2f0a17dc31710f6 0x1a4313434d8b5e 0x59c1cd812f08ce))) (q (q (w 0x1f43a186eb0ce2 0x33c3e3846280d3 0x64c2c282ad184a 0xbfc18082b1057e) (w 0xc0618b8319043e 0x144419c85ff164d 0x18ec25384a90c3e 0x2e142d8855508c6)) (q (w 0x21242ba82ff0622 0x103403e89250ca6 0xe861198231045e 0x3094231834d0c4d) (w 0xc5415e8a030b0a 0x8c411987490742 0x24942f385c30602 0x2124034815b0d5e)))) (q (q (q (w 0x1cf43a1840d00fa 0x1a602f874d0dd6 0xc0620f82db02a9 0xd3652982fb14a6) (w 0x14bc25383951279 0x10344468a910fde 0x8bc11a88a70d0a 0x404034805f069a)) (q (w 0xd3602880190116 0xbea180c07d0601 0x2a42180c30100fa 0x1f416d81550d56) (w 0xc4436186bf081a 0x15f220fc22f05fa 0x252c4a8443989ca 0x1e7c60684df1322))) (q (q (w 0x9dc171856503ba 0x176c2f0831508e6 0x45c0aa85a70f4a 0x15d43c986c30f3a) (w 0x11ce3f786be84ef 0x18242fa831b1339 0x153a25bc9ff1406 0xb8a2abc47f08fa)) (q (w 0x12dc0b6816f022e 0x212423984530aae 0x119c15e839506f2 0x178430f831508c6) (w 0x1e942ed87b5103a 0x103411785a70b52 0x119c15e89a685c7 0x11cc2bc839513fe))))) (q (q (q (q (w 0x45c35986b90d52 0xb8c0ab815501be 0x1f413b840d0aca 0x8bc1188233083e) (w 0x1a41a6815b0602 0x14402f801901ea 0x1a6080808b052a 0xb6c10e87df12b1)) (q (w 0x1adc0ad867905b2 0x1f417d807d05fa 0x159421c878284ef 0x8bc11a87810cf2) (w 0x1a43be874104ee 0x1a602880190aea 0x16342ff84e50d91 0x119c313861f0dba))) (q (q (w 0x1b84333840d0736 0x17c08080690aea 0xe543fe427780a2 0x119c36e827d05c7) (w 0x114c3da86231242 0x15942f185e708aa 0xbf42068317107e 0x1a9c37086d10dae)) (q (w 0x1a4366827702b6 0x406028805f0202 0x1b7a13bc94b0665 0x1b6436e85650c9e) (w 0x40411782350cce 0x1a402880190d9a 0x20da034c0690daa 0x15943ae8101891e)))) (q (q (q (w 0x1cec3ab808b059a 0x1d62045c05100d2 0x28e41c88193150a 0x1d742c685ff0442) (w 0xb842b286270c3e 0x15d41cd88ff08ce 0x1ff43ad42fb881a 0x114c1ca827d069b)) (q (w 0x187c231846708aa 0x15942d487a50f6a 0x56c358811702aa 0x298c42482fb0ce6) (w 0x64045875f081a 0x1d4c3a7875500be 0x1b3c02880690e76 0x13945b6405180d2))) (q (q (w 0xac415640698aea 0x178410f83190326 0x22e2d587a50b82 0x158a028c45d00a1) (w 0x8d437b427d895a 0x2bec10042fb80de 0x1c6432b441f85de 0x2bf2239c835083e)) (q (w 0x904601448f859e 0x27822abc4e50fde 0x94c2398c0303d6 0x15f615888588af3) (w 0x11ce5c084730ae1 0x49c1848ba302f5 0x15c4138882882f7 0xe0c0e845db9702)))))) (q (q (q (q (q (w 0x24c427a838509de 0xbca0e8c8370862 0x5221c2c30703d2 0xf94059406580ca) (w 0x2cba059c10d020e 0x119a0a4c00b15fe 0x1a121a7c391069e 0x1e520fec73903fa)) (q (w 0x65c0ed84b50972 0x92c11043e58326 0x17843eb822f07ca 0x16ac3d285870b82) (w 0x92e07088cf0b52 0x1e940aa804b0001 0xc5c06f80db0bc2 0xbc227ac87b0ffe))) (q (q (w 0x5ec6134609936a 0x104007417b80a2 0x2a406f86750cd2 0x16440aa81570062) (w 0x17542ec85970b16 0x189c13d82c30b86 0x169443d821d0c0e 0x10614a807d0432)) (q (w 0x11ca10cc07d0ded 0x8d400742c393be 0xbe41838317000e 0x1e942f089df0586) (w 0x444095812902aa 0x1192239c86500fa 0x19bc08e80890272 0x2f542cb86230d5a)))) (q (q (q (w 0x1f410e887b0b86 0xa1c18389bc8273 0x1ffc0ee80e105ee 0x2d022c8c2f910f6) (w 0xc1c2eac007001a 0xb0c2c88235060a 0x64432807d08e6 0x774323821c88e7)) (q (w 0x15c413882ef09ca 0x229a2ecc0191702 0xc5c034c22f00d2 0x17842ec82f905d2) (w 0x5542d587a50b82 0x6403e81110252 0xd941d645d9830e 0x19bc25c824b0ac6))) (q (q (w 0x15d41178235114e 0x93c0ee8138875b 0x249209cc2f105e6 0x1ca4356811d17d6) (w 0x5b407085ff0e5e 0x21ec3ff85e10bce 0xeb409c82f9062e 0x6403e84730bb2)) (q (w 0xc5417c82c2875b 0x4440aa87a50bc2 0x19ba2ecc07d08e7 0x1694127823514be) (w 0x1e9446745a585e2 0xc5411a85e10cde 0x17642d282f90b22 0x1f41d682b105a2))))) (q (q (q (w 0x114c1a743ad8032 0x20f4303862708aa 0x1cac35a839b052e 0xeb43b087710cee) (w 0x5ec00c807d01ea 0x2bf427142978a92 0xba42ba8305060e 0x176a1a7c4450586)) (q (w 0xeb61a781870252 0x115635f84e51175 0x160461280450275 0x1e6c0be858504ae) (w 0x6dc0088c230f12 0x1da419b829f02da 0xacc1f282211846 0x5fc611873501c2))) (q (w 0x8bc11887f908aa 0xb9c1748317062a 0xd3c01d83ad05f2 0x168c2c385c10bc2) (w 0x169c2d485ab0f4a 0x4ac222812902aa 0x6403e81110886 0x116432829702f6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1425454),(14,100957333674372041076719688),(24,58492806812863092119915089178528981006),(32,77348105866346490728220082662812407483618411383139925467418845208),(34,186344384249789186293491842649197482332344298372603935),(36,826968127563246703680042491922),(40,1008928923755749529),(41,918845935957803149),(43,4908895302469870410035584461643926),(47,14362820694),(50,6936754982421794078865),(52,67708073929995911558602801),(60,122406174417886809864421391),(69,86747179741256302436147214),(70,596754504224666594391851450513),(73,68915671624570731414888598),(75,13097638680886774136866),(85,56831271426894235268499945912483201058),(86,34457485285851971472023562),(87,5030498124719889578490629049409567),(88,534854176828936409132123234440),(89,55617192357313042611093640),(100,842273746773524627),(105,1012654900665982928595003260938),(110,74961665921322418204541014),(114,1085498363892572190),(126,6936818045462504603798),(127,102816418209946),(128,1121529913180356761),(130,134702188167317),(137,123615100178952994481725446),(142,819734303528853558),(150,102265051635847),(156,2096524610115436778609090899446501860566229023),(164,68915671624570731414896779),(166,59489727883970323585424843395913998350),(168,31133086873863885886242833),(177,136905372303390),(180,80273610948643),(184,23757471843),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,67708074110149244516278425),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,136351992602781),(204,10846928735012546469894),(205,10847144907794660253702),(216,71939609680754869359984774),(217,1035923583082487942),(218,1035927981128999046),(221,1589801458478759958),(225,824254950418882710),(232,5050921699083919533943760979370126),(234,1121528264047395029),(239,16616688732437931827063051094646210566),(240,8486511180284925698087),(242,601694174053664785228046057536),(251,837765199746654346),(254,5030488235405671260112227918012447),(256,1026919682631098536),(265,67708073997559254167412832),(268,55617339503370884081901599),(269,117660227911766),(291,8707881129020193341595),(292,131953275027600),(293,2776697339003191454694588526030544543867461646),(296,1085497268072161446),(297,136905507004598),(300,11289920815357093109778),(302,1450157),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(315,1094504467125600456),(318,1121528813870317752),(321,124523639335178673135697940),(322,102816753819818),(324,1117027414004367540),(331,2776747707274395023188758760938082393882370079),(332,19647258430258388293517350),(353,1121499673859113128),(363,26296534928099783345561631),(369,16174096465),(381,55617339503370884014661649),(384,292766414593712159),(385,247606446115881701997610811420),(402,1974333),(408,3579060207452397232153),(411,53332153016342),(414,133055806808251),(416,16309346334),(419,8486502191785355919560),(422,13959503936),(426,564557786411420262863350186122),(429,8597218688323234226386),(430,133605092892873),(431,136903225057464),(438,181424519471114),(447,130857051988138),(450,102815948292235),(463,1026944424327389329),(464,180357981061936285918936800139535018142127103945203741),(465,12212194982943049449538),(466,130307766091985),(471,1121529913180627159),(472,131956429430928),(473,9039931519648602062987),(477,8892375604000980631757),(478,1522279351851835410),(481,100616656593031),(486,73450730043779953600913542),(499,8412557569709464420506),(508,41375994350124993885240453060574437407),(521,133606166421685),(522,16174653611),(524,16617053857906804223007045228454862882),(526,9187518998433074962585),(527,71637267374243936520781992),(532,1026940026482163865),(536,1121521666105114777),(537,1121521666642092236),(540,8966203118190224343185),(541,1117025213773193430),(543,9150593986187708997784),(560,1085489570417098953),(569,5050783035896282264353751829831694),(571,16242229475),(573,74962182493203576373837938),(577,16711983320),(583,9187500967539139477657),(584,1612345848116207654),(587,8597079050343285055622),(596,1621353597059530792),(597,297137347420983308888509530152),(599,8892402627246401388689),(603,31240868776551936163229482711746342708850547089442),(607,1117024664621465768),(608,1080992019110232232),(609,12618099930801560543254),(610,74962256325246109491724454),(613,15168282811),(624,1099011912292032595),(633,22747106017252303438125047723629947681190405464093),(634,118429231137957005414474126515137293811726),(641,8781690611767021273263),(643,1085492868750647441),(649,122059885076637),(653,93696068076206599713513494),(657,134705611301043),(658,134704335896755),(664,13872496542212319518776),(665,1675403390463148084),(675,837771247731761298),(683,72846193351496097525465233),(691,27381350458),(700,5050891988524415593920152882020520),(701,4827785482278861670450123736801302),(702,6825588067638672801806),(703,1089975025887764626),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,3449143),(708,7895602824300059607054),(709,3514655),(710,3547439),(711,91583030719768198914498574),(713,3350793),(714,3481873),(715,3514641),(716,3449113),(717,3514649),(718,3547417),(719,328069257593359951150928855317993771950127),(720,188022327369750),(726,1117015865104793657),(727,3547423),(728,14499591230488700059682),(729,14794739135668052885538),(730,75264487775622525040910489),(731,26844479546),(732,8228094636420488282251),(734,1288059732078305294),(735,1400645325454360590),(736,3481903),(738,2810191),(739,963869287847886934),(740,3055923),(741,1121531012692148424),(742,41376744806715827361410510872539250735),(743,3247018808625449869326),(745,3547447),(746,8412526040113757683728),(747,582583352616985332079934690775999503859726),(750,2398346971400487747601),(751,80273610948675),(756,3547457),(757,3187015),(758,2028448957264014187361744988487686),(759,14647165200672710262850),(760,3285347),(761,3318109),(762,14942313105852063088706),(763,15052993570294320398402),(764,80273610948709),(765,616566986126441793164238241960),(767,3383631),(769,360328654200455182),(770,3514703),(772,8965964399367662289030),(774,3383639),(775,3514711),(777,999917878962176135),(779,130855441146029),(781,80273610948638),(782,1035908187906162790),(785,3514721),(786,1089951383434608754),(788,131951194357894),(789,702641815480746012),(791,338958293375422045543101906317862085517359),(792,3449191),(793,3481959),(799,1116972981198831736),(800,16175087821),(801,1067455927500816518),(802,222109201236019),(803,131951059410991),(804,9150422813659485626426),(806,1121526064889823432),(811,1026919683100868776),(812,1441187618846343197),(813,16376045725),(814,1035943925054292115),(815,15101214925),(816,2892111),(821,4464634531228745654297),(822,1121530462130856117),(838,684627416971264024),(839,15839109277),(846,810742502202212376),(867,188571210792974),(881,1417373),(882,1504317181419773966),(884,819735405792378934),(886,837749804301860922),(888,80273610948672),(889,614091106047866530116069335240),(892,1008886590141939808),(894,167637071546647047636775424937751718970722083475415062),(895,333304857412976654),(897,16175128798),(899,1012721393541574235948121825294),(901,5050921703014662684863250532868241),(903,1121523865061089449),(907,616566079210716153310124294297),(909,1121523865061040297),(910,1117025763797401800),(911,136905372663977),(913,1094477526137757862),(963,1520416684179722350962195900773307480650741902826797260822),(976,133605160050886),(977,125359426371738),(978,3383583),(979,2629919),(980,176473696845846),(981,19647258430254539801444390),(982,134702725259445),(983,2941215),(984,157784281120816),(985,102816283074587),(986,3449209),(987,596759038729620380977033912376),(988,4464634540573453647920),(989,1292599621294161976),(990,133606233923782),(991,2085284389345520569269705536528630631283023901),(992,4464634536726975152184),(993,4464634536726706651192),(994,157786428866640),(996,3088695),(997,8486331036855090659496),(998,36573843430029008950460454),(999,2028448957264014187371642338213922),(1000,100617260703894),(1001,133605562704074),(1002,102816082608270),(1003,792372905941800154085466693646),(1004,828762948495417479),(1005,133606837739722),(1006,103366643761179),(1008,1080949676838461499),(1009,68916963040788673358667911),(1010,1094477525801844870),(1011,1360184397399375886),(1012,999917328803635350),(1013,7896039730095609552982),(1014,166578092195854),(1015,16174940336),(1016,133605092835482),(1017,16175136976),(1018,9187564043226314105007),(1019,1121523864993988761),(1020,136905506832562),(1021,132507124908234),(1023,2398346971950243561486),(1024,103914385440826),(1025,963850593868234838),(1026,2892097),(1027,3481935),(1028,31133049948863736691679246),(1029,86322065752122),(1030,8781690611216795689130),(1031,1445681871819423758),(1032,3383607),(1033,4464634531777360658488),(1034,2398346976349900914710),(1035,1544765462205054998),(1036,1292563883072208918),(1037,229),(1038,3449175),(1039,2810143),(1040,1292581477405999126),(1041,14898782235),(1042,1292563883072307222),(1043,1292563332980850710),(1045,64680778336666091119624206),(1046,1117010367546572857),(1047,1040432131183337622),(1048,9150593984536427307062),(1049,188572754444368),(1050,1876156),(1051,136905506881720),(1052,6899906541266771706006),(1053,133606032556210),(1056,1071959527463968934),(1057,129755929600175),(1058,136905506963634),(1059,133606502359210),(1060,544988887064846350),(1061,2744607),(1062,1085498365838753937),(1063,614061784025080978240780492831),(1064,1085495068847775956),(1065,1044962120432017583),(1066,1040432130981970062),(1067,8929061886975671803965),(1068,2398328957551734079502),(1069,16175014089),(1070,8781492448984833335435),(1071,30512415137465843810931081310138961125654909034510),(1072,614091106047893552814687125672),(1073,1035930179346415643),(1074,16711983288),(1075,842274297670213779),(1076,8929066404872709161106),(1077,130855441244333),(1078,1441187618644942865),(1079,102816753819802),(1080,337597330892960169573011494032243503259679),(1081,1085492869623087313),(1082,2028404384168011861222355525255174),(1083,1896143544348737592),(1084,13872496542762679066649),(1085,2398346971951317467150),(1086,136349642858551),(1087,13872496542762075086873),(1088,13208332681418425950255),(1089,130857051480203),(1090,11806461178466844139537),(1091,132507124908202),(1092,1933429),(1093,175929712713784),(1094,1999089),(1095,66524279136286),(1096,999917328333758611),(1097,1117027414004408500),(1098,122059885076627),(1099,1933493),(1100,963870386016665623),(1101,1071952929991499918),(1102,1103514963975757970),(1103,1292559484488859662),(1104,13208954238642357551174),(1105,1071984268623085632),(1106,1080965627274182828),(1107,1080959577744744497),(1108,819738700904062999),(1109,8486502191235264069775),(1110,8486502191235264069766),(1111,75264635322574957228515506),(1112,999917328870465671),(1113,1026944424662982860),(1114,851282596235452572),(1115,136351858401432),(1116,1085498363892015185),(1117,133056746307754),(1118,13872496542762007986201),(1119,157240296464398),(1120,41376744796800819706046316942358601759),(1121,69519986937908557633470598),(1122,8486326530506415587462),(1123,18438295717155610424459286),(1124,1094477526070509718),(1125,1094477526070542490),(1126,1933373),(1127,1288077325875011598),(1128,132506453745868),(1129,119311374540951),(1130,1094496769738989718),(1131,14899847322),(1132,8966144562597365088410),(1133,136905573990569),(1134,999917328870744214),(1135,131955825467451),(1136,3247018815222519644182),(1137,851278746333962378),(1138,1288077324264357913),(1139,1094498968359362743),(1140,828762948898046099),(1141,8966189603542111928454),(1142,134156727935186),(1143,2066283061724846407694),(1144,851278747542053002),(1145,9187564047074940551344),(1146,64684283546847403920375894),(1147,3579064714900986707990),(1148,1026944424662892697),(1149,134702725243050),(1150,3579064711049407315982),(1151,436897544447148049),(1152,1288061931101593622),(1153,3579060201952221806617),(1154,15973761229),(1155,130857051701387),(1156,1008923974476701785),(1157,436897547735875654),(1158,1288077325875011610),(1159,1540347076943732758),(1160,3247018815222519611406),(1161,3579064711049407315990),(1162,133603213631627),(1163,3247018808625449877526),(1164,3247018808627060531226),(1165,9039967512156099321912),(1166,1121529912375042229),(1167,14899429459),(1168,193522167455817),(1169,824256049930616982),(1170,71281879755113446050935068599582433294),(1171,9187550532427432263849),(1172,9187550532427431993513),(1173,1121529913046130869),(1174,8781695141208057888968),(1175,1121530463808970968),(1176,16712098028),(1177,15503081502),(1178,14899888333),(1179,1121529911972389045),(1180,16175136849),(1181,1094477525197996179),(1182,4464634540575601393744),(1183,360326455177199633),(1184,3247018815222519644185),(1185,8929066404873044705419),(1186,11437373169657520209951),(1187,74962293209726508034818248),(1188,941305654340567110),(1189,16309387477),(1190,9187573055923462873301),(1191,8781690634857973473415),(1192,125358554308808),(1193,1121528814205984976),(1194,238048629981240),(1195,4464634531777360658457),(1196,157232243359761),(1197,183631797157902),(1198,101167352135815),(1199,1121523314298642585),(1200,157784281153592),(1201,999917878962077719),(1202,8781442908838840983698),(1203,9187442420744721891414),(1204,4464503924087350042638),(1205,13873392761836700966968),(1206,1544801198547673144),(1207,259998239548003133278107533346),(1208,16174981331),(1209,133605830877331),(1210,14899888203),(1211,36573253062157757336453142),(1212,1121521666105204940),(1213,14898847819),(1214,1085498367650693293),(1215,1974453),(1216,136355684122836),(1217,999917328870269063),(1218,8191327264457543041159),(1219,113652309244507546731610184),(1220,14094393483),(1221,136355684122841),(1222,8892402627248079315142),(1223,1085498367919333575),(1224,1085498367919333552),(1225,1441218405574606873),(1226,1949911),(1227,133606502359242),(1228,133605830877365),(1229,1071986467243679917),(1231,130307363324058),(1232,30226576963107594317611036),(1233,1974487),(1234,4464548965583463874585),(1236,1094492920508293259),(1237,846844682865367743344960528406),(1238,1892574),(1239,14899429515),(1240,14899699851),(1241,1974494),(1243,103366643826845),(1244,8781695141208057913558),(1245,133605830910133),(1246,819754099772031030),(1247,1089993169977376970),(1248,1999021),(1249,8892357587953002381472),(1250,1540287703315832914),(1251,5682034072250747584582),(1252,1974497),(1253,73146875104243433854066857),(1254,846779546363822234),(1255,1585333595798167632),(1256,1288059732078313497),(1257,136355684163789),(1258,15973564589),(1259,136904768413877),(1260,15839223981),(1261,1532077),(1262,16376094901),(1263,16711639221),(1264,8929070911221921120426),(1265,1121523315305160857),(1266,1094478076094898330),(1267,1121529911972421813),(1268,2066283061724846432270),(1270,9187564047074001027277),(1272,116009685147786),(1273,846779546028163211),(1274,1116992773347090489),(1275,75263860482740675448807510),(1276,102816284008602),(1277,1094505566838538410),(1278,123615100291544634567647238),(1280,8781672607813335302286),(1281,122105197422654854925770786),(1282,102816485294234),(1283,8966158076695654613196),(1284,12550750365),(1285,7748542291414960300049),(1286,133605831155925),(1287,8781442908838773792903),(1288,103366643802266),(1289,133606166700245),(1290,8892402596458196713614),(1291,16376045747),(1292,14899822739),(1293,8781695141208057569449),(1294,436897547735875598),(1295,1040428282691272873),(1296,103366643761299),(1297,8892402629995650326701),(1298,61661120465599488792330378),(1299,75264524664629064541733009),(1301,1117025214175502509),(1302,1008921229120831632),(1303,6899906535768877908119),(1304,98416425255046),(1305,8966135548799832473746),(1306,8966135551548611543186),(1307,16616688737389691836617105506075492358),(1308,12322888965331752443921),(1309,1040432681274695830),(1310,8781438389294415822982),(1311,1441187618846277661),(1313,1049460773398061206),(1314,8191322754260644618390),(1315,1071983720074961031),(1316,6973162020229423120398),(1317,9187564047074940698790),(1318,13758857389),(1319,136905506963638),(1320,16376094893),(1321,9664061455),(1322,1504258906229702670),(1323,3800425643782212624398),(1324,12617969311018801094687),(1325,131953878859803),(1326,14899454091),(1327,3209985700644520189966),(1328,12323506031598225670158),(1329,4295352335),(1330,8929034874177625145458),(1331,837768498281513018),(1332,71939498793112749145948328),(1333,8781496958631842013354),(1334,8781496958631842013357),(1335,98967590600734),(1336,98967590600768),(1337,824256600088977543),(1338,1085464278964977830),(1339,102816283992218),(1340,8781690634858845749382),(1341,1094505566838505638),(1342,126458199072832),(1343,1094505566905884838),(1344,72846562326920966499369136),(1345,1071958427885191337),(1347,8929066404873380405418),(1348,130857051840685),(1349,15168037037),(1350,8781492448434943377550),(1351,127558852591782),(1352,16175136944),(1353,968374537145409671),(1354,193520556769297),(1355,102816485359786),(1356,1071980969685639343),(1357,1071983720276967638),(1358,1071959528067948713),(1359,8781690634856295686279),(1360,788223404620783751),(1361,16712097965),(1362,1085466478122491934),(1363,614089895240262775160273641519),(1364,1121528814205984944),(1365,132506990485680),(1366,16174776493),(1367,136905036882101),(1368,1515701),(1369,16240828446),(1370,8892357587953002414292),(1371,1585399575555612760),(1372,136905573990581),(1373,16376537276),(1374,16711876789),(1375,133606166700233),(1376,111610229211166),(1377,1941534),(1378,1117015867252736089),(1379,115462278373523),(1380,702640713217220636),(1381,8929233021562488823895),(1382,1071953480082833547),(1383,8929061902373466046630),(1384,1818799),(1385,1116946039875231808),(1386,1071984816164249742),(1387,41376765180734203805461050806883442719),(1388,6936818041062713122950),(1389,15503966383),(1390,134702725243055),(1391,1008925627905581208),(1392,132507124932784),(1393,614091105974070521880817033383),(1394,1026944424998019217),(1395,8781713152855103619244),(1396,8892380107599735521449),(1397,1121523863249158325),(1398,4827778040735130712100415426609286),(1399,1116991675178483832),(1400,9039904513996642492566),(1401,1085464278965002406),(1402,1067447680156934282),(1403,968375087236792473),(1404,8892402627797902033067),(1406,124806650757288),(1407,8412557571359201657000),(1408,68915413320611904489603206),(1409,103366643810479),(1410,1094496769738989703),(1411,122059348205725),(1412,1932092074401251350),(1413,1085463728873414798),(1414,8781492448434473541767),(1415,1094478076094898346),(1416,896317493198766215),(1417,1094477526137757831),(1418,68915671629080378624761991),(1419,136353603354803),(1420,1540287703248683030),(1421,101167351849095),(1422,9187491977930661314694),(1423,8781474434036232470663),(1424,1040432681274720431),(1425,69823878640316744065187990),(1426,71939609680763665520074886),(1428,11437499272096421175318),(1429,71939461931154746920763562),(1430,1121521114201645228),(1431,102816485359770),(1432,8523413698176957669511),(1433,136129065422557340740153045025876504428561),(1435,136905507012792),(1436,16175087786),(1437,963870386016215063),(1438,1008905284121591904),(1439,963872585039691799),(1441,1035926881885814886),(1442,1089970077414260850),(1443,16309215386),(1444,1504242962169978911),(1445,12322888959833321889823),(1446,11437373169657520111647),(1447,1094478076094898349),(1448,1441187618913443865),(1449,216198623187427350),(1450,133055940132923),(1451,15975272211790069809183),(1452,17083341069203876315826077236392970365587184410653),(1454,1008928918520389655),(1455,1040432681274515591),(1456,6863017558368784269427),(1457,614090803816416128956676489358),(1458,1071953480082636939),(1459,133055268962363),(1460,8781690634858845749391),(1461,134156727500947),(1463,1121530463808970936),(1464,1121530462734844057),(1465,8892294512816187367510),(1466,132507124736170),(1467,1292624905967648790),(1468,75264598474125008059506897),(1469,1121526614645743769),(1470,132506654736553),(1471,1693488165703065656),(1472,16712097980),(1473,1974460),(1475,14362837078),(1478,1085471426528772252),(1479,2250768520160596975638),(1480,1292568831210217497),(1481,124833028122279330242093078),(1482,1445687919401754646),(1483,9187582048275350749270),(1484,136904163336222),(1485,133055269781590),(1486,616566986126446297862974546073),(1487,75264487744095128357609640),(1488,15101214874),(1490,1974389),(1491,75264672265609301175550166),(1492,16175055023),(1493,132503567720617),(1494,1121523315305423032),(1495,1441218405574606903),(1496,15839207605),(1497,71939314343690258917744806),(1498,57125324059521076750049297),(1499,9187564045975227744456),(1500,6715317470896962609180),(1501,614085964644501177717500534814),(1502,71939314343690258917744775),(1503,68915671624575129729958038),(1504,55012581810496695578968118),(1506,102816283967627),(1507,1734183115005848895502),(1508,6308998163283954548750),(1510,130304678666394),(1511,176473696845838),(1512,9187527987488173162550),(1513,13208332681419566800943),(1515,163425615864572832405390508047),(1517,1121515067961442473),(1518,75264044959202359117283497),(1519,102816082411559),(1520,1071952929924194439),(1521,11142585547498675355659),(1522,106394622413788640529014812),(1523,1121524412534538294),(1524,131951059804241),(1526,9187550532425552830630),(1527,3210026235790281293849),(1528,9187528012779088347305),(1529,8781438404139701903502),(1530,614090801934627486132154671151),(1531,157233317142550),(1532,1288077325338140697),(1533,8781474434036165386382),(1534,8781474434036165427342),(1535,136903694655641),(1536,616559428273799646957976887441),(1538,75263602025642968384438408),(1539,16711516190),(1540,1008910232930549856),(1541,1072112598055007392770637832206),(1542,16644939896),(1543,41377109994088049025186627686291939473),(1545,129754922934453),(1546,292766964282376209),(1548,1062972119686938792),(1549,12550774938),(1550,14094540954),(1551,16174678097),(1552,16174768301),(1553,75264524628597516058960017),(1554,123314123386407213708361757),(1555,16644530333),(1556,41210956514421975169635200161217519663),(1557,72542264489845049965338689),(1559,614089895240262817492142579777),(1560,328071418461100708813984530628694403113007),(1561,328071751031758609860977607734028201803790),(1562,130857722790027),(1563,338961119080329101933668606200501138300975),(1564,1441187618644992029),(1565,6789226075723257692294),(1566,564556275254154755074738684050),(1569,614085966268265081596210782353),(1570,67404588155049736370610322),(1571,56524071293059637711331359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2553222,get4 s2553222 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2553222 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ee17981eb1379 0x8bc0c98bd103b5 0x24942e185d70442 0x1ca43568c01080e) (w 0xec125872f0dce 0x1f407a8187030a 0xbcc0ee82f10a92 0xc1c1f3417d8586)) (q (w 0x90c54842c3860a 0xec125873517a2 0x5f418283070586 0x6403e8865008a) (w 0x4ea022c29702f6 0x1f4178824f14be 0x233c39882c28277 0xbe418a85e10f4a))) (q (q (w 0xb3c16884730276 0x6403e80450562 0x195a022c29713ee 0x2a9c2b8413b8516) (w 0x2ebc0fe417d8032 0x7f417c817c83fb 0x4440aa87a50bc2 0x23fa0bec01900fa)) (q (w 0x4440be866f1062 0x2fd46188c2882fb 0x143a125c019185e 0x1efc1ca8c2f045e) (w 0x1ce423184671856 0x1b9c39486ad1062 0x187c0be824b0e5e 0x15d408881550f4a)))) (q (q (q (w 0x1140bd801900fa 0x19ec1d0868482fb 0x2f9411a88a70cd2 0x187c2d087d703fa) (w 0x1e9440e85c10bc2 0x38446785a90b56 0x2ed20fec01900fa 0x1ce411a81390f7e)) (q (w 0x1ca4356866f1062 0x640fe872f0dce 0x8bc61982c28273 0x30bc3eb8bf50ae2) (w 0x20c449285e70b86 0x1cbc37387290d5a 0x5f409c824b0e62 0x5ec00c807d0aea))) (q (q (w 0x5ec02280dd008a 0x17e411a85d6808b 0x376315800f02d2 0x257415680230165) (w 0x162c06e40b381ce 0x376088812b02aa 0x8bc45384b91739 0x15d40db80410273)) (q (w 0x219c2a4801901ea 0xbcc0ee82cd10ca 0x646238c1b15fe 0x862020c2cd10ca) (w 0x2bfc02082f90272 0x15d406e8c471836 0xa5400c807d01ea 0x2cc43288670a92))))) (q (q (q (q (w 0x1440bd8045059a 0x5e43fd86288083 0x219c2ba812b088a 0x16d45e68c0e81bb) (w 0xb3462388650ae2 0x2dec2b041398032 0xb0c6118c370ad2 0x311c12d8139060e)) (q (w 0x2194059804101ba 0x5ec00c8051059a 0x23fc0074041808a 0x311431f8c43081a) (w 0x4a409581110166 0x3f4151841e801f 0xb1418a82f90ae2 0x206c00782b10592))) (q (q (w 0x4440aa87a50bc2 0x3e00c807d00a2 0x219c17986430ae1 0x1a410c40dd8166) (w 0x311c06e82f905ca 0xec3c340698032 0x15c06782a70dfa 0x1a462182f905ca)) (q (w 0x311c134825b01fe 0x15e00c85750166 0x1034034c9250bcd 0x11e437d87650d76) (w 0xbe41618aef062a 0xb2416289cd01fe 0x10400780570562 0x5ec00c807d00a2)))) (q (q (q (w 0x4cc0aa400f808a 0x165c2c584650112 0xe6c60585d70c4e 0x10614a807d046a) (w 0x10433b8c230eed 0x311c12d83850b8e 0x219c05988030256 0x1dc407a8549059a)) (q (w 0x10635a86f50ee6 0xf0c0498c210eed 0x4ac094880301ce 0x1efc5ac40578ee6) (w 0x262c082810e81bb 0x171c01d84e50ad6 0x200c134825b070a 0x15c43380b3188e))) (q (q (w 0x37411a86770eee 0x1bd435a80410ef6 0x1faa020c7610ee2 0x3c3bb80411842) (w 0x64028817b008a 0x10617c8214801f 0x2bf400585fb0c39 0x1162ba8007001a)) (q (w 0x3ca02bc5430cb5 0xf425e810d000e 0x158c2b085410666 0x15042b0403d8862) (w 0x196186806481bb 0x137a079c4b90ac5 0x159453240fd8aea 0x13ac01e82d114ce)))))) (q (q (q (q (q (w 0x1fe437181f701fa 0x484221844504de 0x3f640d8057024a 0x40c57e81d30141) (w 0x20dc4228931074a 0xf4460e40ff966e 0xcb4033814501fe 0x206c02b826f007a)) (q (w 0x10c4087403d80ca 0x340a2803b00ce 0x206c02b803d018a 0x954312403d80ca) (w 0x1c07088ef108a 0x2bf400686570016 0xac41688a67137a 0x15c07e8065007a))) (q (q (w 0x14403e881b15ae 0xf6007805f0032 0x257c25e86570f95 0x41a032c2cd10ca) (w 0xa9c0864067818e 0xccc4af83670f96 0x10c42b185610a82 0x293207ec2cd10ca)) (q (w 0x3f456740ff861a 0x61418680ff1702 0x172a081c2cd0316 0x2ffc2b1856100ca) (w 0x19616688650862 0x158c41b81cd159d 0x2c0038172820b 0x219441b8105159e)))) (q (q (q (w 0x4e632b8c3c8267 0xab413981cd166d 0x18c0a280fb0556 0x4cc09c83c302fe) (w 0x41a031c2cd10ca 0x38c00682ad0396 0x19a031c063018a 0xf0c15680070046)) (q (w 0x5dc61d406781ce 0x3ee0928121018b 0x15c166886500c5 0x40c032806701f6) (w 0x14401e82cd10ca 0xfbc49f403d801e 0xbf408b85dd11fe 0x2304356866f023a))) (q (q (w 0x178442f85d680af 0x16ac3d2858b100e 0x1ab417e811702aa 0x15c317872f0dce) (w 0x6407a807d0b9a 0xf42a4800f00be 0x2ccc09a846480af 0xbec2eb82ff0c46)) (q (w 0x19c435782350736 0xa54375873d0e86 0x6cc567406394a6 0x6142788aa91262) (w 0xa4c18740678316 0x19427785710ad6 0x229c033c2cd00ce 0x3d403183f9045e))))) (q (q (q (q (w 0x18e16685490032 0x175c11780670e91 0x1abc03e84f3124a 0x3d4375873d0e86) (w 0x6403182950a92 0x270413a830e80c7 0xe6422984b70ade 0x187c2338463072e)) (q (w 0x16a43d28407103a 0x1c040aa8535106e 0x296c35f879b0f12 0x8bc03e856500ce) (w 0xb34059806307f2 0x64028803d00ae 0x1c9201ec00f00be 0x2e5440a4057815e))) (q (q (w 0x1f416b87fe80c7 0x15d423d406781c2 0x2e3c0318314815f 0x8bc2b280af056e) (w 0x18e42780e100ce 0xaf406f80db03bd 0x204c0db87ff10f6 0x15c429789bd05f2)) (q (w 0x1b8c272888d12fe 0x1ca4373872f0e6a 0x19e03e87391062 0x19bc2b284390e6d) (w 0x19c11782350e6a 0x15d402b881b00c6 0x19ba031c05f0032 0x15c180884f046a)))) (q (q (q (w 0x17c00c806310e2 0x18e272874880af 0xc5a033c2f90ae2 0x103403384f500d2) (w 0x1bac39e874300fa 0x16bc45f808c80cf 0x13c432a839514ce 0xa042b885530f86)) (q (w 0xe84188830304ea 0x1d0c39e86eb05f2 0x8cc118840d00fa 0x1a611a86710e92) (w 0x36c1568be30b01 0x5540ab80cf01be 0x153a046c58d0b5e 0x14442fa84a707b2))) (q (q (w 0x118c2338395072e 0x280c04686270caa 0x10342ba82b1057a 0x2ce117807d1092) (w 0x188c2aa88b908cd 0xc542f185e70f6a 0x8bc3a480690166 0x1d0c3a6840d00ce)) (q (w 0x19e2ba86eb0e7a 0x2ba034c3010031 0x1a1411787930aca 0x19c0348019046a) (w 0xf644d040af8032 0x1eec0aa40b3872e 0xc442b782db0a5e 0x37e03e840d05f2))))))) (q (q (q (q (q (q (w 0xf641f88339130d 0xe5c612845707ae 0x189c32a846708c6 0x17cc046863b0c2a) (w 0xaf450185b10b0a 0x8cc118840d0562 0x118a046c07d1092 0x188c49284670166)) (q (w 0x23418a88130bce 0x23603e8849081a 0x19a438084390e09 0x242a059c5750df6) (w 0xc6c18e8769183e 0x1e2460f893c81eb 0x3d4046847f08fa 0x8d406f85650166))) (q (q (w 0x2bc2068069045e 0x17c01e805700ce 0x1002007c019001e 0x14940e68023092e) (w 0x2bdc2b082ad021a 0x3ac21582cd0fee 0x15e2ba884c807b 0x22c43d82e102a9)) (q (w 0x3e22e800e80cf 0x61c12d82c50f95 0x1dfc38585ac80d3 0x17843c0814d062a) (w 0x8bc31885c1100e 0x16a42d587a50cf2 0x38446785dd0ffe 0x1f43be85750e5a)))) (q (q (q (w 0x2365c187808117 0x308c60440af801e 0x17843c083150b5a 0x233c2ee87a50cf2) (w 0x1f43be872d01c2 0x84c62340b385f2 0xf0c43386f9188a 0x2bc0598c090592)) (q (w 0x2be007876f0032 0x22a059c5bf053d 0x1cb42b2878305ae 0x13944c882768117) (w 0xbe404640df80ae 0x19c06787fe811b 0x1e0406f867880cf 0x1df42ba822f046a))) (q (q (w 0x1f4046806681bf 0x19e2b2878301be 0x2362ba84751649 0x2bc3a080670115) (w 0x117400780190ede 0x19e2ba8b68801f 0x3c045cac30ae1 0x37e16880f2815f)) (q (w 0x3ce16785390ac1 0x2ae2ff860d0155 0x155207ac1970921 0x2022081c2b7081a) (w 0x4763338a530736 0x58a099cbb90d85 0x167c5dd4145860e 0x51436986cb0dc2))))) (q (q (q (q (w 0xbe400780190dba 0x13c57a4145860a 0x58e28780a1013e 0x2bc00781450d99) (w 0xec0b1414588ba 0xe6c33386dd0486 0x179c3118467072a 0x1b6a0b4c575062e)) (q (w 0x31144e3833916fa 0x199c01d8163072a 0x5a411782350dba 0x219c60386e1081a) (w 0x15d43698a6f0592 0xc1c184830505f2 0x2bc028800f0032 0xc2c533403b828a))) (q (q (w 0xec3664145861a 0x18a201dc45d001e 0x5a60058007001a 0x1c043c487690f9d) (w 0xac403681d082f7 0x17a42c68313043e 0x65c08e8bd30c6e 0xd0452786db08e2)) (q (w 0xbe436585650dbe 0xb5402f80af0db2 0x3c00c8b990076 0x40436f411d80a2) (w 0x1b6408e82cd0aca 0xa6208ec00f0076 0x2a4411787ab05ba 0xce43e684a70dba)))) (q (q (q (w 0x1b7c1a086db032e 0x103436582b70aca 0x38c560417d8dc2 0x148407d82ab089e) (w 0x223416483c30a46 0xc341858ae714de 0x3ee27283410aea 0x25fc187820901c9)) (q (w 0xb542ba86dd01f6 0x4740be85650dbe 0xb5402f800f0032 0xee05782f90076) (w 0x15d426e820515cd 0xee22e803a815f 0x1b5204ec3950139 0x15e2007c03b001e))) (q (q (w 0xee2448045060e 0x532022cb090ba1 0x396367857514c6 0x1d6a07dc5751511) (w 0x2f7208ec575110e 0x29c406f82d103aa 0x2ffc2b2873b01f6 0x1d5c52784310eba)) (q (w 0x201c31980e481bf 0x39630a86110b1a 0x37e2ba890501bd 0x20dc31b82b116ad) (w 0x37c238847717a6 0xfd4203840d0ebe 0x65c3a98a7d01ca 0x1b3c07083eb0eb2)))))) (q (q (q (q (q (w 0x11743a840df8e4e 0x3c38880df01cb 0x143c120867281bf 0x5362ba83950736) (w 0x8c0c987e7013d 0x15d40d884a5148e 0xcd41ca839b0ce6 0x5f63888393071e)) (q (w 0x6c62ba89b90e2d 0x1cec4ef80fb14e1 0x94c3ae41cb8aca 0x11740d884b50396) (w 0x113a0d8c00f01be 0xcd42c441cb876a 0x71c1ca84070946 0xec54887f313c6))) (q (q (w 0x1d6c4ef8575095a 0x1cec22e875101c2 0x6c423a875d0aca 0x37c36787270eae) (w 0xee007871114c6 0x145c1ca834d0a9d 0x207430f83f308ce 0x233c2d487a50f6a)) (q (w 0x11743a880e1081a 0x2bc2b841b18ebe 0x1d6c23a84e5015f 0x298c0d8875d05aa) (w 0x1d4c39386cf0e22 0x5f41c4846683a3 0x1704403861f07ea 0x16a42d587a5103a)))) (q (q (q (w 0x159c61386b10e0e 0x38420681d10e76 0x1d7423a845d0ea2 0x1d4c3a786ef0362) (w 0x1c4453186cf0e4e 0x3c028803b0ebe 0x7d4483403b81be 0xb241e188670de2)) (q (w 0x1cec03489db14e2 0x11dc3ae85750aca 0x402034c00f0076 0xec00782cd0eae) (w 0xdd43fd875a81bf 0x15d407380e30de2 0x8840ee811c8203 0xd84086411d8b82))) (q (q (w 0x1d6c253885b0fe6 0x14bc29d854f0666 0x18441f883b50a4e 0xab40c9811d0ca2) (w 0x1d5c2ba89050202 0x40620687590672 0xe5431988a10eb5 0xfac1fa882b0c22)) (q (w 0x1d6a086c7590672 0x295411783950fde 0x18d42c68605043e 0xab40c984930c6e) (w 0x404238810d019e 0x40620687590672 0x201c52a814d0eb5 0x19444448552821b))))) (q (q (q (q (w 0x10343ac84ed021a 0x47622282f6821b 0xb24162810d14e1 0x1d4c02881010562) (w 0x1a406f8a630ebe 0x39400787110076 0x3fc0664069801e 0x2ffc0848b2310ce)) (q (w 0x10ac075803d0666 0xf64af82cd083a 0x29e2066c22f16a5 0x15d4482892901fa) (w 0x15c206fc2cd16be 0x19453884eb050e 0x12d4518837513aa 0x15d425182ad0552))) (q (q (w 0x29c2032c2cd16be 0x12541b789d713aa 0x37c03281a501fa 0x1d5c01e83450aea) (w 0x3c1668b5f12be 0xf601d806900a2 0x1463ad84f10299 0x16a44c4881d121d)) (q (w 0x1bc459180cf02ae 0x159439d886713b6 0x1a401d875716be 0x1d7c3a8840d0eba) (w 0x298c3678753007a 0x1cea01ec00f0e22 0x29c44ed80658aca 0xec01e82c9058a)))) (q (q (q (w 0xf622e800f0eba 0x29c407d84ed015d 0x2c94057c4750826 0xec007857516be) (w 0x37e034803d08ea 0xec06f82c9015d 0x1174034803d001e 0xee1018200801f)) (q (w 0xf641a841f0ae1 0x1a614382930a51 0x1b32057c00d0271 0x164c01840df80fa) (w 0x38c0b94031984a 0x3ee15582a912ba 0x2b3a07ec37502fd 0x3fe0d284b5166e))) (q (q (w 0x1e52080c78b02d1 0x2fe4072410d8672 0x189c0a6c5af0273 0x15d41ca88a282d3) (w 0x6c64bf875a82fb 0x12ec19983d31341 0x19cc121817d00ae 0xe5c1cd83990eb6)) (q (w 0x1d3c3ab846708c6 0x103c07241d18eaa 0x53431381d101cb 0x4bc37181b114e2) (w 0x85c00786cf0d2a 0x394233414d88be 0x1a54028816901cb 0x14622f8217001e)))))))) (q (q (q (q (q (q (q (w 0x90c0be81d902c5 0xe541cd875b0ce6 0x6c453880e50aea 0x14409c87a50c3e) (w 0x1b3c34a814d02ca 0x14622f8217001e 0x2112072c67d0ba9 0x12f421e41398cae)) (q (w 0x53659b8837141a 0x58e27b84e515cd 0x1a0a0b4c07d14ad 0x7d4271417d8736) (w 0x2c0038b008363 0x77e46f874883a3 0x7f64498af10511 0x872101c0e311d1))) (q (q (w 0x103c3bb42138fda 0x117458242158d42 0x8ce22c8b5c8433 0x22a2125c4fd13f5) (w 0xc240a24255852a 0x9d627c84ae828b 0x2ff213bc4870765 0x15d45de42938aea)) (q (w 0xa6619783ba852f 0x140a16bc4ff1655 0x15d45d942dd8a02 0xbee570886085c3) (w 0x412181c20506a9 0xb2c07f41058596 0xc4627f8b0c81ff 0x3fa082c1870209)))) (q (q (q (w 0x13ac12340ff830e 0xc4e1cd8a54848f 0xbda1a0c0590899 0x81c100434f82ee) (w 0xd5619c86da840f 0x1a0c1b0c5650ce1 0xe862b28692870b 0x35c48043ad8d46)) (q (w 0xeee4038a548767 0xf66236842f1385 0x1d821f2c98b08d9 0x5cc53c43e78b42) (w 0xfbe003800b001a 0xfe60ce84ff1081 0x1d02200c26702ed 0x137220ec73f081a))) (q (q (w 0xecc36d441f89fe 0x1dd43a3869f0d7a 0x10e619a89628857 0xd1a22ac1e70451) (w 0x11ce1e4865f1166 0x1b3223cc1871395 0x15945a2447b9566 0x15943a3447f94ce)) (q (w 0x1d0224bc7970923 0x15943a444af96aa 0x1e02279c79b096f 0x13d63ce8777081a) (w 0x1e7c281c5650e99 0x10345b3841c8a47 0x2b622a7c4af0a46 0x8022bcc0f1016e))))) (q (q (q (q (w 0xdd4224458583c6 0x1fc5b245918792 0x1bc4160868c8b27 0x9a446188c88b2f) (w 0xbcc18381488b3f 0x16960f78bc48b47 0x5262d181e90291 0xbdc17881dd1491)) (q (w 0xbc4133817483d3 0x3ac47a45a385e6 0x18a432e844a8b4f 0x4a431445b19362) (w 0x16c42dfc12b0b6b 0x170e2b2875c8b63 0x17a2e5c3cf0895 0x1736203840d07fe))) (q (q (w 0x5522eac3b50891 0xc5c2f087a500fa 0x3ac2c883ac8baf 0xe5c22984188b23) (w 0x1c042eb846708c6 0x187c17e87890ed2 0x106603e81550f4a 0x13d42c881df1159)) (q (w 0x264c49082bd0832 0x1e942f0861f062a 0x1afc17e807d02aa 0x26bc08881250dba) (w 0x1d243ad801908be 0x134c2bb41258b62 0x9ac1e7852d08a2 0x18a43a485650f36)))) (q (q (q (w 0x204c15882aa8833 0x14ac35f852f05fa 0x17342b2879b0242 0x106405e80b7017e) (w 0x1d243ad81250c52 0x7cc48341258b62 0x2b44092441989fe 0x134e1e0852a824b)) (q (w 0xbda064c0ed0191 0x164a2c8c1f104ce 0x4943ce45b189fe 0x16440f8834e824b) (w 0x16463798332869f 0x10560b184151671 0x13ec11e819d044d 0x2ce410281628b9b))) (q (q (w 0x175e4f985a282c7 0x285a2ecc12f061d 0x2fc29645db8516 0x26cc09245dd817a) (w 0x170e2e1873a824b 0x8ac11681cf0b09 0x52e093814a8b0b 0x1132269c53b09a5)) (q (w 0x22521b8c3710256 0x95444c45f38796 0x22cc1e4865e84ab 0x17e620d881b0e3a) (w 0x27c105c20b00d5 0xd5c1fe409f8132 0x91c10288ba87fb 0x187643e87268bf7)))))) (q (q (q (q (q (w 0x18ae01480250805 0x15ea317c0710b79 0x3543d446378572 0x14e4497463b96a2) (w 0x193e19f87e28c87 0x54a328c23f0455 0x8fc13a46539032 0x19762728aaa84eb)) (q (w 0x26122c8c4f70b21 0x2584480467d81de 0x1f843ad42fd85fa 0x1aae0ee82128d53) (w 0x906120824314cd 0x2fb235cc84b0b79 0xbba35dc5010342 0x48c3f2811f02ea))) (q (q (w 0x48e06a8bf6823f 0xc5411782f914d5 0x1b26529821c8d7b 0x1b5e3ca81970e69) (w 0x35436cc81917ed 0x1af635e83188de7 0x4e237bc3ab0135 0x12e4285413995fa)) (q (w 0xbe43ff46fb89ee 0x1c2e1838b4e8dfb 0xabc54980ed02e9 0x2bfc14282aa8e2f) (w 0x2a0c1564719977e 0x1c662ba8719033a 0x9de13b866d0015 0x67438781d31599)))) (q (q (q (w 0x8b213bc57504ee 0x99c1538177004a 0x1cfe0128b1e8cdb 0x623b2c5850031) (w 0x95436547758452 0xbc58842559676 0x1e1e40f83f68efb 0x55a3d5c0270369)) (q (w 0x10e41c847bb80e2 0x45c5e78a3e8873 0x1f1e5e783148f7f 0x8923e5c07d0721) (w 0x1f360f7812b145e 0x28523e7c11702a9 0x73c23c47d789f6 0x1f8644f81568fbf))) (q (q (w 0x1f9e001800901e1 0xf6e1ed80a50bd9 0x12c00f81b9146d 0x55410f821d0152) (w 0x9ec2d7858d02ae 0x12e27c88f2803f 0x12a054c4f11445 0x2aa210ec953041a)) (q (w 0x7c18b427b89d2 0x54a00fc5e90632 0x29606880f7014a 0x226a2f6c2c51689) (w 0x643f5c4ff03e2 0x222c45e47ed80da 0x16a43d287b50bc2 0x17844b547fd8582))))) (q (q (q (q (w 0x20262d487a50f6a 0xccc27585fb0ae1 0x1174224844d077e 0x15142b545fb8f1e) (w 0x14cc2e482588a8b 0x14ce0f8874a84b3 0x2b2c2068bff0f3d 0xab22e4c783080e)) (q (w 0x7c40ce82a90cda 0x2bfc54b481989fe 0x1b7a414c78f168a 0x1b417c80cf0ffe) (w 0x8bc3ea85b90eba 0xfe40ce8a831032 0x15d43c787191052 0x1e6a2dcc9db03e2))) (q (q (w 0x1ff40ab481992fe 0x1b4351879f01ae 0x11e411582c90596 0x1d7440c8b45033a) (w 0x11743bc85750dc6 0x1f1a414c5b90dbe 0x11e411582b100da 0x1a8a23cc575033a)) (q (w 0x1e5c10183391206 0x2ac414b82dd0c4a 0x172447f86830b26 0x1d7442b8479168a) (w 0x1e0c22e87790aea 0x20a4360811708b2 0xa5e2dc86df0e96 0x89c20f81ab08ed)))) (q (q (q (w 0x15d414b81e709da 0x97440c8b44852f 0xa5e2dc82970fbe 0xbda23cc60d07e5) (w 0xaac2c9c267016e 0x14bc27045b984ce 0x172616582aa89c3 0xaaa028c0510ea5)) (q (w 0x47c30447c7858a 0x158c1af843c823f 0x143411e81cf001e 0x289a304c5750972) (w 0x1f43b243a7874e 0x16423b2c57500da 0xcb41ce82990962 0x2ba44284299864e))) (q (q (w 0x1434234871a8b23 0x11a62ba84b90a16 0x2e005800715d9 0x1c6e00581e70fad) (w 0x1f5e16882cf0401 0x157a3efcbad08ed 0x27d430e481986c6 0x20a653e882a8c3b)) (q (w 0x180a1adc35b0ab9 0x1124225836b0222 0xfdc4bd83928abb 0x16a42d5881d100e) (w 0x2eda415c8cf01c2 0x13c4347483589ca 0x1d0432c86b68d1f 0xa142b0483d8ea6))))))) (q (q (q (q (q (q (w 0x21060ce82e0907f 0xd5c24e48458596 0x35c1f9449d925a 0x2b5424f48498822) (w 0x19e2ba84c500ce 0x239224fc1e717e5 0x17a42d783150f66 0x1a1c06b87ba8f67)) (q (w 0xab44698562909b 0x142424a8226909f 0x12544be85c68a13 0x7c45b98227143e) (w 0x214617c82f2892b 0x14423d8c7b102a9 0x7a42bc4b109f2 0xa34575485f80fa))) (q (q (w 0x21c6014834490c3 0x128a43ec00f0879 0x8b40e9806d12b6 0x221e0d08501143e) (w 0x1a417884430a59 0x834581426384c6 0x1eac11348898422 0x30413847ab8452)) (q (w 0x7c427f86bc84e3 0x13ac1b788428d7b 0x107c3ef864c9087 0x222e22c8ae48fbf) (w 0x15b618288fb0ad9 0x25ba449c1f11671 0xd5c43841c18382 0x68442b822b0942)))) (q (q (q (w 0x86a1abc4fb0962 0x15b2250c7771126 0x11dc24a81f109ca 0x1ddc10d84fb0942) (w 0x18e42f5801c892b 0x154c2a883530952 0x1dec4168ba506d6 0x178c38f85ff0f6a)) (q (w 0xdf418b88d10bc2 0x1fcc1178751072a 0x6dc2588b7d05f2 0x15b454385c713c2) (w 0x22ec23b84890ee6 0x763bb84e50436 0x142c11784a70f71 0xbe460a44a18a1e))) (q (q (w 0x1d4412186771706 0x171c1828b868487 0x90c5be44a98436 0x1ddc24a87150952) (w 0x740f581dd08ee 0x21dc2f1401d8436 0x3c56288128487 0xf84225877b105a)) (q (w 0x19dc1d48507074e 0x1d4417c82e9182a 0x86c44685710a5e 0x1ddc27287150ee6) (w 0x12543bb8b3903ba 0x74c25443a7803a 0x2ce43f787f303d6 0xe9c10d801d0eee))))) (q (q (q (q (w 0xe9e2728bb0803b 0x14f45b981f114d5 0x86c00e856f09f6 0x22343bb44958eee) (w 0x143412183148a17 0x14d42b4877b105a 0xc145b9850b0a5e 0x86c27d849505f2)) (q (w 0x90e3a8801d0eee 0x8d423288790061 0x19dc3b780731242 0x17fc3da85950c46) (w 0x179c1ca850710e6 0x12842f085e30bca 0xc242b483150d6a 0x1dcc3b0877105f2))) (q (q (w 0x3c56240318a5e 0x1ed42a9857708b2 0x14d43bd852f0bc6 0x8bc283851080e7) (w 0x1cc44283190cee 0x15c427783330976 0x14ec3bd882d0062 0x1ddc3b9872b0a6a)) (q (w 0x1c543a8821b003a 0x15da018c1b70486 0x16f434c4073801e 0x1164369800f00fa) (w 0x17843d287150aee 0x1cac2b782f9062a 0x12e459b44958ea2 0xc424a82b1105a)))) (q (q (q (w 0x90c00e87770b8e 0x740c384a8803b 0x1ddc610877709ee 0x159439b401d8436) (w 0x102420585f68063 0x90e20784668437 0x122205c5650e49 0x2ac1f883230772)) (q (w 0x119c30f85ff0c1a 0x9fc43a40498672 0x3dc0df801303fe 0x55c07c8319014a) (w 0x6fe21085f88157 0x28840ffc12b0c51 0x16d213fc1a90bae 0x6a42eb827f03de))) (q (q (w 0xc14183810084ff 0x9fe0ce827f0647 0x82408043b9855a 0x125614682271506) (w 0xee40f7827f09fe 0x8b402a85d68943 0x7bc250800309fe 0x1f744ac44a184fe)) (q (w 0x8bc18c85e10f4a 0x1b741588227092a 0x9fc2c280810d02 0x18a43c583b904b6) (w 0x7c43ad84a104ce 0x9fe13f82af09fe 0xee616282c90201 0xfe2055c0ab0629)))))) (q (q (q (q (q (w 0x9321fcc101039e 0x1256566822d00fe 0x9fc01280c90af1 0x7bc02a82ec8193) (w 0xa9401280c90306 0x1f54146827f0546 0xee413f82a507f2 0x60e3d483148193)) (q (w 0x3240f1830705dd 0x326154827f0546 0xbdc06481a903fd 0x1b72064c27f0b26) (w 0x1b4117875b0ffe 0xa9c27f822d044e 0x9fc06782f90192 0x8b402a866c8193))) (q (q (w 0xbcc27f81e3854e 0x7c413f80c905de 0x3b407786288193 0x61427882fa83ff) (w 0xa9611e8a1e84ff 0xfd41fb83d50779 0xee608b86c085db 0x84e10982db10f5)) (q (w 0x11fa1decbcf062d 0x7c458543d5897a 0xe601c810a87ef 0x119a1fcc9b30f35) (w 0x9043f744a18cc2 0x1fbc0e987f28483 0xfe42b280628953 0x13ac2b844b98ae2)))) (q (q (q (w 0xf861f0856a8977 0xac4160810f0759 0x43e1f4852f1026 0x43c1f4c8d10e91) (w 0x1d1447f8385006a 0x184c2a74035865a 0x148c22f8035080e 0xd41f284ae806b)) (q (w 0x4fc09e847b07c2 0x200417c81111016 0x1d14031864d028a 0xf842254035865a) (w 0x159425c8063006a 0x3a4083403587f2 0x2a3c1d681d903ae 0x1c9423b863b0686))) (q (q (w 0x13fc549819f120a 0x22ec23d827303ee 0x48409f813d137e 0x235c1b781111016) (w 0x51401a833309d6 0xbe4185830d1002 0xfe42b287450972 0x7dc22388ba806b)) (q (w 0x1c940778a93080a 0x193c19f83ad0c76 0x41e08883270e8a 0x37c30189390e91) (w 0xd0e5688018821f 0xca44c084bd021e 0x41c4df836b08f6 0x41e23d81110652))))) (q (q (q (q (w 0xf86392863b0759 0x202c0908273020d 0xc2c17c80350dc6 0xfe42b281451002) (w 0x193c54983e0820f 0xc9c3a2800507a2 0x19743a442738652 0x5fc05a8a250476)) (q (w 0x12f4087801904e6 0xc9c2b589810a4a 0x112c0a282f90652 0xd4083844d06d6) (w 0xf861fc85651002 0x1c940ce82cb0559 0x10c460243e58c76 0x2ec1f283ad007e))) (q (q (w 0x43c00c827302fe 0x15ac4c08525097a 0xc9c3a283e10286 0x200417c80350652) (w 0x11341b5844b028a 0x43e1fc8565020e 0xf4405d80b50215 0xfc21882d10fee)) (q (w 0xfe25e8329064e 0x1e9412b8bd702ad 0x35415a85e1102a 0x1d2205ac56516a2) (w 0x2d4392870f10b6 0x260425e803f075a 0x1594375873d0e8a 0xd4097810f0652)))) (q (q (q (w 0x112c0a2880105f2 0x11ec1fc8565020e 0xfe42b280630ae2 0x18e193864e806b) (w 0x169a05ac7a70d79 0xad44f4410781ce 0x43e1178b7c8217 0x4be21784350e39)) (q (w 0x19aa0a1c4c31179 0x21b20a2c5190a3e 0x9ce11a806f101e 0x233a1f0c2e50ae5) (w 0x3c21f2c0e10f0e 0x195a1fcc42316e2 0x173453a842f8472 0x13fc54c443584b6))) (q (q (w 0x2c6c15387d4888f 0x51a25cc2a30802 0x2641058309024e 0x244184814a8133) (w 0x922048c09902ca 0x2c6c0ed80910fe6 0x2461b1835f064e 0x11dc0488a89000d)) (q (w 0xa9c1348363151e 0x21942ba802d0042 0xca406582a30972 0x96c133840101ce) (w 0x1c23b8a888043 0x842b184bd0966 0xa8c432857504d2 0x8622c825b0802))))))))) (q (q (q (q (q (q (q (q (w 0x1dda048c6470d91 0x1b74350879502d2 0x241419981d5080e 0x12e400c88350aea) (w 0xa8c07388650042 0x9a420080ef08ee 0x12d44ed8afc8043 0x15d401084a5151e)) (q (w 0x100401682a704b6 0x26620786628043 0x113444e84c90ad5 0x2e9c2b740cb8896) (w 0x15dc06582e70ae2 0x84077826704d2 0xe0402940218802 0x32e0f7843480a7))) (q (q (w 0x9f20a5c4f91495 0x22ec23b837311a2 0x9a40fa8b3909ca 0x76e15188650042) (w 0x82e4bc843101e1 0xd0210ac2150f01 0x926010812b08ba 0x74c2b183710415)) (q (w 0x9243e682090cae 0x99c095845d0bae 0x2194010800304b6 0x8400180f10546) (w 0x175a124c01904ce 0x6401080030256 0x8b42ba844a8653 0xa9c01082e703de)))) (q (q (q (w 0x164027838686bf 0x82c44e856906be 0x8ec2b1855f0762 0xc133826903a6) (w 0x52412480eb03b6 0x84151886505ce 0x892027c0190652 0x52402788450682)) (q (w 0x2194153832905ce 0x6401081ef0546 0xc1c13b844a809f 0x64432802105ce) (w 0x99c0758b71113a 0x924027843704d2 0x82a027c3290546 0x3c20edc0030976))) (q (q (w 0x195a0f7c00f08ba 0x15c44ed84eb17e2 0x76c2b085410ac6 0x99c010886504b6) (w 0x7bc4d841db8546 0x8402782170006 0xdcc45d404f84ce 0x37621680dc8417)) (q (w 0xcca124c3f90ac1 0x2c742b184bd0416 0x52406e82490ad2 0x76c17282e7009e) (w 0xa8c133826910ca 0x2d22010c0210006 0x1e02027cbf71096 0x44442840dd97d2))))) (q (q (q (q (w 0x82e0f8841e83b7 0x55a124c25f0f8d 0x2de410e427781ae 0x21bc10042a3831a) (w 0x3641fa42a78392 0x9da1afc40f0653 0x199434386b500de 0x55c59f87cf0d4e)) (q (w 0x8601082ac84ef 0x8141538afd1075 0xa340e482691196 0x2ec26a88e6854f) (w 0xa9c4f243718b26 0xa9e13482ab055e 0x177427f84990b3d 0x141b882af054e))) (q (q (w 0x25043a8437184d2 0x2a1a1b9c6cf0d2a 0x59405043818316 0xe1e1838b448143) (w 0xaa21d8c23f0a21 0xefc22540218042 0x107e11787fe87f3 0x19f2216c3391055)) (q (w 0x8224cc33312f2 0x7ba252c1a30596 0x121410341ef88b2 0x1bac39e8000840f) (w 0xb6c02380130262 0x55c05280f901ee 0x17a42d7859d062a 0x35c47083f30c2a)))) (q (q (q (w 0x14ec1e2852a8027 0x55441183928263 0x185430885af100e 0xc244db448587e2) (w 0x12e622e87d28967 0x17ca25dc4fd14fd 0xb1410144c388ba 0x135622c846e8407)) (q (w 0x286a277c4f716e9 0x222410544f18a02 0x91e1b782468a17 0x1642292c4a90aad) (w 0xcbc14c45518312 0x70623e81c08533 0xfa0f1c2eb03c5 0x13e4284403f8312))) (q (q (w 0x4be21b812e85d7 0x1822197c4f70e35 0x8f41ab446988d2 0x11ce22d847286af) (w 0x14260f884ff0451 0x18a092c5490249 0x11741fc40638656 0xfe61638b9e8657)) (q (w 0x233a0dfc423037d 0x62000c001008e 0x29c12c454980fa 0x3dc14d827907ba) (w 0x104406c82b910fe 0x192c30a85d30b3a 0x101c23c40a78c1a 0x104400942598bc2)))))) (q (q (q (q (q (w 0x9e644786ca8027 0x2ad21eec0e11631 0xe74468447988b2 0x621cec4d51036) (w 0x1156036807d08aa 0x1356072807114dd 0x6022abc339009d 0x195a076c0ef01da)) (q (w 0xb043a641818bb6 0x74c50f45798d26 0x79c3d544f189e2 0x16460e389228b0b) (w 0x164e00280090105 0x1e7213cc2790dc1 0x1cd42d3c75b056e 0x115411b86708b6b))) (q (q (w 0x175e2ba81570f76 0x283a2f2c2370b61 0x1b722f5c23b0aea 0x1fb40ab45f380fa) (w 0x17e63dd86788bef 0x10ba304c53d0cb5 0x9b45b5442f847a 0x18e615b881484db)) (q (w 0x81e26d820709c5 0x312022c045053d 0x193e16282030fb2 0x196e39980e10db5) (w 0x11fa018c0310e49 0x6260c78189031a 0x225c4ea86bb08fd 0xcb41b784eb10fa)))) (q (q (q (w 0x63622c84fd064e 0x109c23b836f0bf5 0x63e22e89ad12f2 0x79c4f6846908fd) (w 0xcb4277889710fa 0x234442d84e508b2 0x6240c789b309ee 0xd4187418f8f36)) (q (w 0x15c444b805b040a 0xdbc27588d71176 0x15940c483e900b7 0x297401a4427831e) (w 0x15940c483e8806b 0x282c1c243e9831e 0xd1400285eb07a2 0x225c23b847f031a))) (q (q (w 0x13ac482887d13aa 0xfa4193832d06de 0x117422c86cd095e 0x63c2b284270aea) (w 0x8ac0fb418d880e 0x2a3c1a280030052 0x12d42b181c9039e 0x15d422e890508ee)) (q (w 0x225c102847f00b6 0xdbc27585711176 0x125a02dc18d064e 0x173c19a83390d76) (w 0xeb4115840f00da 0x158c3eb81c9039e 0x236c2a08333097a 0x6340c481e708fe))))) (q (q (q (q (w 0x2e6c23d857500b6 0x63e22c84af08ba 0xe6c1c2852509e5 0x1e9430f8467072a) (w 0x3c1d6840f17f2 0x2e6c23d81890032 0x73e22c84af08ba 0xb6c2f48b510eb9)) (q (w 0x1e6a0fbc9130c4e 0xf462b283458a4a 0xe140be87c50c5d 0xfa622c84af08f6) (w 0xf441ca81f708cd 0x159414b803107d2 0x73c22c84af0312 0x11745cd847b01ae))) (q (q (w 0x221c2eb847e83ef 0x187c24b85af0bfe 0x23dc23383390c4e 0x12bc22e8b9b08f6) (w 0xe121e8c1cf08b2 0x9061cd87490482 0x35c0fb83d1072a 0x12bc22e8b9b08f6)) (q (w 0x90425741f788b2 0x13b43ef424188b2 0xe161668105015e 0x9061e883950481) (w 0x66a1a2c34502f9 0x251414f85bb0372 0xce419d85d30b02 0x189c08d82df0232)))) (q (q (q (w 0x384233891311ee 0x66e2b287050ed6 0x15940cd83950689 0xe1401880e10482) (w 0x6340c481f7075a 0x11745cd847b00b6 0x73c10b8459095e 0x13b41ea83328337)) (q (w 0x158c2b087df0a82 0x6e602d818d0312 0x23bc3a482df0ca5 0x89c54884550326) (w 0x11fc4e0825d0ab2 0x3840dc82b11506 0x103c1d683850062 0x15d402d81890336))) (q (q (w 0x12bc22e8b9b08f6 0x63455e81cf08b2 0x63455e81cf031e 0x150c0c68ab88063) (w 0x264445a8570831b 0x13cc27b84e50c9a 0x16c0188035031a 0x104c12940318312)) (q (w 0x61c43084c100b7 0x6361b188368313 0x81a0c7c3751351 0x1bea0cdc475124e) (w 0x5e429641b989ce 0xffc2258a31016e 0x12e41e4861306ea 0x13940c441cf88ba))))))) (q (q (q (q (q (q (w 0x24c455e886106c6 0x2b1c13741f79702 0x294c08685888483 0x504012809b01ba) (w 0x33c22781ef074a 0x90413582ad061e 0x133c3fc82270032 0x10f40a683df099a)) (q (w 0x74c25a81cd03b2 0x15d45c083630ab6 0x1394203845d00be 0x24c427584330862) (w 0x2a8c0fb813911b6 0x26e01885351036 0x13343fc8ac70a8d 0x2cdc49882cb149e))) (q (q (w 0x2a8c0fb81390136 0x1d6a0a0c0311036 0xfcc30a85e9062a 0xb2c0a083b504aa) (w 0x10c404d8b370562 0xbe449884e509d6 0x101c22e805f1702 0x2a8c0fb813911b6)) (q (w 0x26e01885351036 0xfcc1b989550c29 0x112412a8111076a 0xb2c52784cd089a) (w 0x26c5c082f90562 0x25e402f8431080e 0x14d449884eb11b6 0x11220a0c81b0062)))) (q (q (q (w 0xd8c266833307be 0x10cc0a08b37029a 0x206c46d843112f2 0x24c4275809b0a6a) (w 0x6340c4409b8062 0x26c09c828d10c2 0x24c45c0881b09ca 0x196a018c0311546)) (q (w 0x26e1f983f10672 0x21020a0c1f30929 0x86402f414d847a 0x1e8a0c4c407081a) (w 0x14d446d418d824e 0x7be208816883b3 0x1dd20fbcbf90bed 0x9062ba806d00fa))) (q (q (w 0x62137c1a100cd 0x1c9c531867317f6 0x252c2a8433b80da 0x694010434589ca) (w 0xe1611e8b7c86e7 0x143428782eb09b9 0x92457743a58aea 0x1a943428523093e)) (q (w 0x11743bd83b312b2 0x45c0a980cf0526 0x1b0c3a687cf00da 0x117402f43ad8aea) (w 0x45c1d68739121a 0x1f3c2a486c30e9a 0xf321d6c6c30e9a 0x24a1e6c00508ba))))) (q (q (q (q (w 0x1efc3a040938386 0xf4635b86d50ea6 0x764241828d0271 0x177209ccb81106e) (w 0xeec2d541d988ea 0xeee3dd839b00e2 0x1cea1eac9d311a1 0x2ada1f4c06d17be)) (q (w 0x2ca41f443ff882e 0x16bc2e985bd053a 0xffc3ad43e981aa 0x189c32a8555094e) (w 0x1c9c3af841707d2 0x1d6a1f4c6950c3a 0xd342aa43ff8fe6 0xd361ca84170caa))) (q (q (w 0x1d41a8c35107b5 0x3e407b829d0036 0x16742e985bd02a6 0x118c1bc834d0b5e) (w 0x1bbc3a7875508ce 0x191200dc0d5082e 0xa6c43c853100f2 0x174c3da85bd014a)) (q (w 0x189c31085af0b3a 0x3541f480190036 0x1a5420b86ef0e9e 0x6e30e87270ebe) (w 0x1d63f784a90489 0x1bc203cc4fd14f5 0x1e843a8434d8b96 0x201c47e8a55080e)))) (q (q (q (w 0x260a1edc1550b56 0xc21f4c45d0792 0x1034393875f1192 0x11241da89c507ca) (w 0x240c1b58695001e 0x19cc04080191696 0x207440383db0736 0x1b40aa85a90b56)) (q (w 0x1d643a886cf004a 0xa403c83e914fa 0x2712213c45f004e 0x17f410d836d0d8e) (w 0x27140188ad28437 0xe5c52a8601103a 0x1cec4fe811b0436 0x1d541f287271192))) (q (q (w 0x19ca10dc6ef0e9e 0xeec018800f0622 0x103c1f6875f0d2a 0x2952188c45f081a) (w 0x204339839b0942 0xc442e78695001e 0x109c088821b123e 0x94008806d08be)) (q (w 0x29f43ac87510d9e 0x9c014807907d2 0xc465d087528437 0xfb63a984590909) (w 0xc4408889750dfd 0x1b41f683b50623 0x11641f487510d9e 0x1b418843ed8ea6)))))) (q (q (q (q (q (w 0xc463a984590d9e 0xf143ab84790eb5 0x1d4c1f684070622 0x1e41f48a7d0436) (w 0xd32014c0270052 0x286210dc0290682 0x1b453e86ff06d6 0x1bc424483eb0d9e)) (q (w 0xa410d811100aa 0x19cc11f87ee8437 0xe541cd875b001e 0x45c48183db0d2a) (w 0x122453e84590ea6 0xe541ff431187d6 0x201c2468a55094e 0x16a42d581710c62))) (q (q (w 0x159c2db87070be2 0x122453e86ef0e9e 0x1b4358831107d6 0x86c1a486cf0a2a) (w 0xc461f584890052 0xa439d8801023d 0xe540248828823f 0x1824538875b0952)) (q (w 0xc43af86e3081a 0x1454036811f05aa 0x11643a986ef0e9e 0xc441f584890436) (w 0x211c2768a70823f 0x21414582230342 0xf3c476852d14f2 0x13f423a88830de2)))) (q (q (q (w 0xa41f5811f0eb2 0x1bc40ec8b46823f 0xa427e84751106 0x22aa10dc11f0ea2) (w 0xa402a86f1016e 0x47c3a883c908ba 0x47c3a88b470436 0x47e55181388053)) (q (w 0x4e65098abf0665 0x86e11a806f003d 0x102145c40d07e1 0x10618c8315045e) (w 0xd7a188c90912ad 0x13a445d4341866a 0x291c0d68b62869b 0x74457e814a87b7))) (q (q (w 0xd1e1fe83468297 0x3544e882b91049 0xfb622c800e87d3 0xf621fec0e10ef1) (w 0x246c44643d988b2 0xb0420b879b09ca 0x109e3ae86a307ff 0xe540c980cd0095)) (q (w 0xcd42568467151e 0x1e942e787970c3e 0x35c5fc807d02d2 0x26543bc86df081e) (w 0x1a8c390879b09ee 0x1e0a066c4270f3e 0x3363cd80cd1392 0x11241df889d1119))))) (q (q (q (q (w 0xe541c7836b1432 0x1bc097846b156a 0x1e3436f821b0c0e 0x1a0c3ae87050ed6) (w 0x3343c783d902c2 0x1be3cd872108b2 0x2ce411781dd0fc1 0x10341fa412f8fde)) (q (w 0x1bc03943d98672 0x1be3cd84f7019a 0x1ce03a80a91559 0x7141a9854d0955) (w 0x2a6508874a80eb 0xae01580250fa9 0xca2066c2b90539 0xc141c341c58822))) (q (q (w 0xdac30186de8653 0x12c4036847709b6 0xd4e03784fb15aa 0x2d14545820505d5) (w 0x2e0c4bf835305f6 0x13ec54887ef072a 0xbae01884e500de 0x8e411e897f1689)) (q (w 0xbae16a806f05d6 0x1cda1a9c2cd0555 0x1bc14b845d07fa 0x1d2c175879a870f) (w 0xff622e877885d7 0x104603781f105d5 0x8441d2c3a50f35 0x142c4f084770412)))) (q (q (q (w 0xca2213c06f0316 0xbba194c06f054a 0x1e6c15283290302 0x2d120c0c06f0f1e) (w 0x15d403782851506 0x904282879a8653 0xdac20386ff0ac6 0x138c105879f1232)) (q (w 0x1e5c23b83d90672 0x207421383290302 0xe1c39b81530b52 0x1e0c2ba806f052e) (w 0xbac1fe841108b2 0xb7c4fc874a8303 0x1cdc2c3829f049e 0xe1c0ab82970b52))) (q (q (w 0x8a4113806d0326 0x604088857500de 0xb6c5d7879e8417 0x7c42f0874b0062) (w 0x55c17087a50e6e 0x604037806d0446 0xb7c31c879e8447 0x1cdc3a5803105b6)) (q (w 0x88c03782970a12 0xe1c0c0875d0416 0x88e16485ec8417 0x44414680c7028d) (w 0x23bc16f8532818f 0x724541822b00da 0x88c39b80c7168a 0x56c10582b1070e)))))))) (q (q (q (q (q (q (w 0x1a0c0c0857500de 0x1bc0f88328818f 0x51e0c081170e96 0x89c1278b7702ad) (w 0x14240f889f900da 0x82e39b80e102b7 0x4442f5862510ce 0x1de42ba806f10ba)) (q (w 0x60408b874b08ba 0x2d14327820a8447 0x21743bc81470446 0x1b0408b874b08ba) (w 0x15d40378683018e 0xe8a063c1810222 0xddc0a3c36d0812 0xe3c2328467009a))) (q (q (w 0x16ac3d288070c3e 0x5f419b80710f76 0x21c22e83870ef2 0x6043c6876b018e) (w 0x51a026c4590f06 0x1194233804306f6 0x201c30f8089071e 0x1eec2d587a50b2a)) (q (w 0x2842021c39b00e2 0x1e6a043c9f9050e 0xcdc0218683047e 0x1dac22e83870ef2) (w 0x1e0c0c0806f0f1a 0x134021c22f08b2 0x1bc16d80a8809b 0x2b2044c2f90222)))) (q (q (q (w 0x2240c04047808e 0xc2c1dc874a8153 0x2fbc3ae40ad860a 0x1de4508874b05be) (w 0x1bc14b845d0e6e 0x31e35181810222 0x1340c080a9015a 0x22402680c68153)) (q (w 0x93c4fc40898302 0x35415a88150062 0x44403788450e6e 0x10c02686a30302) (w 0x1e7a021c0a9168a 0x11643c1804307fe 0x22417c804d0d46 0xe943d540438eba))) (q (q (w 0x8141048185052e 0x1bc02185750422 0x45c37186c0809b 0x15d40378a6d0e96) (w 0x97402680430302 0x12c457c40438086 0x8f42ba8357054a 0x15dc02186de809b)) (q (w 0xbb2021c06f09fe 0xa14538406f8c16 0x10d415282391642 0x14040d582270eae) (w 0x1f9a044c1f10eb6 0xb144298ba907f6 0x185c1268a710a0a 0x6ac113882f09be))))) (q (q (q (q (w 0x1fc2808b211506 0x2a6378885500b2 0x2b600482370105 0x29c4147852b0b85) (w 0x2a0c05480bb015a 0x14040d58855044e 0x2a64178b210112 0x29e4056c4d9089d)) (q (w 0x2ec0d587170a02 0x2a40f986f1016e 0x1e42e140a9905e 0x6ac41780a9005a) (w 0x75c0f2402d8112 0x6ac16e8227153e 0x83442340a98a02 0x2a40e9803b14e2))) (q (q (w 0x1d5c25d847504be 0x2242e1802d0356 0x97c217402d8e22 0x23aa01dcb2105ba) (w 0x40a9408989fa 0x2ad41e083468003 0xd0a054c45b08d6 0x10e43dd40c780fa)) (q (w 0x1904503414780e2 0x1e4021417d88ea 0x606527804280f3 0x1a120ebc0710cdd) (w 0x17fc3e541e580e2 0xce41cd88f68417 0x2d340de821e841b 0x17042d48587032a)))) (q (q (q (w 0xe7423641958b56 0x121c09d41bd88b2 0x84629680428277 0x10a0bfc1a702fd) (w 0x91c46b41a78ff2 0x1e4c065879c8447 0x1fc43bd40cb8356 0x10bc3ce424781c2)) (q (w 0x1e4c50282f7044e 0x91c41387ba849b 0x1ce437082f7049e 0x1a1411480590326) (w 0xc0da81c710ba 0x16627f824d1196 0x8a61178a750f39 0x67c123c30715dd))) (q (q (w 0xa165a3877a849b 0x8a403687ff01c2 0x1ce4502824d044a 0x89617982f91196) (w 0x1e940f288cf0509 0xc5c57785e11542 0xbe4112822f0412 0x281417987390dc2)) (q (w 0x1643f2875f1196 0x10d43ce405985ee 0x1643c9857f0352 0x56a104c2f3000a) (w 0x20c3bd80e10476 0x2bbc26187eb0dc2 0x98402c84ff0702 0x82431f82670e72)))))) (q (q (q (q (q (w 0xbdc02c84770832 0x281412382f280b3 0x1fac5468aee82b7 0x8260f88a0509fe) (w 0x15fa0adc1f102b5 0x20c2c9802b1476 0x2a0c10482f305ee 0x6840e984bb09fe)) (q (w 0x56c02c8a1f0476 0x32c4a1420983e2 0x6840e984bb0412 0x16417b815b143e) (w 0x2b7455d405983e2 0xb9c5818793085e 0x1d7a065c79d00b2 0x164c4b2822f077a))) (q (q (w 0x44427f806d0dc2 0x32c17782f900b2 0x4a431f40cb83e2 0x16402a80cb0102) (w 0x32e49d804280ab 0x52a0adc3cd0085 0x30920e9c21d0c86 0x1ec0a78113066e)) (q (w 0x826197875a829f 0x35c14986950492 0x11743a88757019e 0x1d6c1fb873a843b) (w 0x245c1dd81170ce6 0x1ac453e8029043a 0x1b3c22e87530ea2 0x14401687590032)))) (q (q (q (w 0x2c424f8166843b 0x12f41b3802914e2 0x15842b185370666 0x1d7c34a891d059a) (w 0x874203840d081e 0x1d5c2ba80510032 0x116422e87530ea2 0xeec12987588163)) (q (w 0x11743a8872701c2 0xb4456a856282cf 0x59c339849f14e2 0x59e07985750052) (w 0x103c3af8695001e 0x11643a98407081a 0x1b3c22e87510162 0xcd43de8a7c844b))) (q (q (w 0x1fac39d8117122e 0x11743a8857515aa 0x8263ab82088453 0x44408b80870e75) (w 0x23b429f8332810f 0x29f43ad83b504ea 0x23fc48b88e10ce6 0x1d5c1148209010e)) (q (w 0x91e22e87510052 0x119c23a8395025d 0x1d6c0b4861f0eb2 0x298c5fb86950f4a) (w 0x8941238019001e 0x1d4c058872701c2 0x1d4435886cf08b2 0x265c3ac40b188ba))))) (q (q (w 0x1a543ad816909ce 0x1d443678019001e 0x8fc02b412f88ba 0x21c47f86730eb6) (w 0xdbc09782290412 0x87439380e10052 0x1d4c05887510d62 0x130202bc6cf08ba)) (q (w 0xb342b18ad5065e 0xa41b781670336 0x3cc19387570aea 0x103c3af8695001e) (w 0x1d4c02b8407081a 0x2c422e87510d9e 0x5788b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,389297484450790414671770269821276755476486),(3,1026919682631073927),(5,71939498793112199188775054),(6,1026919682631073939),(7,123160269013145),(9,460550267830307604527801688089),(12,1425454),(13,74960116115560210897567775),(14,14362787926),(15,8782530966338704686193726175043598),(16,1121499123901980838),(20,16308625472),(21,102816082485383),(22,127005874454574),(24,2039994),(26,133055806652573),(28,65289410679054060817121415),(29,73451135912689120964960431),(30,846779546363904168),(31,9187568535829147361433),(32,96722773211589328304087096),(33,1982578),(34,26297162157928486757777430),(35,34457485285851971472023567),(36,2312449739784081361135498709712919),(37,1121528813870252208),(38,8892371097651835691177),(39,333304858486759446),(40,123160268111919),(41,111611974221965),(42,1116995523670302840),(43,133605629329472),(44,1116995523670392952),(45,136905507004597),(47,14362820694),(49,999917328266371207),(50,12483190848),(51,614090803558139192279955792038),(52,133605830926517),(55,123323051687096784127180818),(57,1085498366040064144),(58,31737992514565309171515449),(60,127006881923186),(68,1094501717406695558),(69,1540126),(70,73450766941771153106346118),(72,1360219038525284394),(73,68915671624572380950765718),(75,13097638680886774136866),(76,5608458770086332391440),(77,12618608874393092939858),(78,6493974569610265067601),(79,515044717463179285298995609736),(80,554660008236426882932139982984),(82,86448526675474818955157523),(83,103669853657478479611355161),(84,73451135908185524089323735),(85,29233222134314316329596799643072931737703702249482),(86,124808664015002),(87,8412544060560386654376),(89,16624574905800796888285198),(90,1292635909137113144),(98,828762946549137542),(99,14898421775),(100,131953946189999),(101,842266599142613106),(102,11437526291493953937430),(105,1012654900665982928595003260938),(110,131956428898385),(111,102258474082319),(114,810742502202146832),(118,968374536809668746),(122,13208337187767973240879),(125,828762948696744074),(126,111611772813446),(127,1121523313292009641),(128,131953476337832),(129,113643491624268673533354039),(130,1121515066954801321),(131,824242854582894678),(133,2398324455051618361358),(134,131956831084615),(135,132506654679089),(137,123615100178952994481725446),(142,1004414329884655786),(143,16712098008),(145,1288059733152096281),(146,8486502173637977514081),(150,102265051635847),(152,16309199026),(153,9150404801458388541468),(156,1094501718346637516),(157,134702188298408),(160,72544330615281340294414475),(161,7627032798534148470356282938957846),(162,4464630027627306311705),(163,827030392630063734068028366865),(164,8412557571358463312011),(165,75264524642111064458494120),(166,8892335047412259610793),(167,16617317571326146502109417614034034703),(168,31133086873863885886242833),(173,1035946121862733938),(177,1085491767695327406),(180,3800425643783286415385),(184,23757471843),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,72538648572195291275821096),(190,8966203114341933981910),(191,1040424433863508106),(192,136904365752434),(193,2398346976348290105366),(196,8965955363578688839769),(198,1026944422649266333),(199,133605092466827),(200,136351992602781),(202,86743637538542289527496718),(204,10846928735012546469894),(211,136903291977842),(216,1071980969685639307),(217,1035923583082487942),(218,1035927981128999046),(220,1121528812326723753),(221,1589801458478759958),(222,16175079584),(223,15101272279),(224,31738066224962816346259490),(225,824254950418882710),(226,12618117929805699014681),(229,13557252179),(231,16309223639),(232,1026919682631073959),(233,616567590700032066022876512424),(234,1121528264047395029),(235,819734300642762767),(236,133606166192275),(237,102815746203675),(239,131955825467578),(240,8486511180284925698087),(241,71937986173611153112129687),(242,1116971880478400527),(244,56523849801464234482458638),(247,4464575984431240831001),(251,86445095945885721225797654),(254,74962440810696296556298390),(255,1080982120351064202),(256,1026919682631098536),(257,100617461899411),(259,1071980969685581992),(261,1860030631267131423),(262,3800466176732372844561),(264,124258908258418),(265,19647221500737045271928846),(266,1080987070233772121),(268,133605160050823),(269,1072086299601892661338254336017),(273,124259713786028),(281,122601989398551),(288,1004399485335625743),(289,1585320400987488281),(292,1094475326912929942),(293,133606166577322),(296,1085497268072161446),(297,136905507004598),(298,117659959230487),(300,1445774783236685846),(302,1450157),(305,1094498969231777973),(310,134156727574675),(311,614090803558139192279955792041),(312,1089987120515678387),(313,2398328957002448101393),(315,5801299041201998564864136048795662),(316,136351656124446),(317,1121528813869990061),(318,1121528813870317752),(319,9150670558927454077101),(321,124523639335178673135697940),(324,1117027414004367540),(325,12618117935304398225478),(332,1117025213840203945),(337,9187573055923462873261),(339,1094477526070411414),(353,1026924631440031898),(363,8375664084311025746090),(366,1040432681274704047),(369,16174096465),(381,74962293218737005958398120),(382,2398342472748662759446),(384,292766414593712159),(385,68915745411550324989280394),(392,554661820739554943554306932761),(393,12322888965331752198158),(401,131954080440488),(402,1974333),(405,14430150810),(407,8892357563210836279438),(408,3579060207452397232153),(411,53332153016342),(413,8781411322610768281615),(414,133055806808251),(416,12618469216075332902937),(418,1094507215703343273),(422,1090003614532214954),(423,6899906538516784431238),(424,136128400686889749762659555718424179056646),(425,1121496924475826326),(426,126449676247070),(429,75264635318068610969821394),(430,133605092892873),(431,12618009843414642122777),(432,102264246001680),(440,1094506113641406611),(441,9187518983037966016681),(447,130857051988138),(448,1089973926376087722),(450,132506654728361),(463,1026944424327389329),(464,102264782872600),(467,16174751925),(470,86447346691911527884062751),(471,1121529913180627159),(472,8892402627796626956433),(473,10551929455767118389273),(477,3800466176178858934289),(481,100616656593031),(488,8264979100320919846926),(490,1117025764669948121),(492,12618117938603604238358),(493,74962256325246109491781767),(494,12618036865013211652127),(496,1099008064001302699),(498,3210102802481504575502),(499,188030850195478),(500,4464359791307088150553),(502,14966702233),(503,589329282578656984473988858024),(508,9187559539074045223080),(512,842273747645841542),(517,102266796138550),(521,133606166421685),(522,132506319274158),(524,15168037003),(526,8265105217604838694970),(527,6530440169056389742606),(532,1026940026482163865),(533,86446682568592477694132326),(534,8190818287321107128334),(536,1121521666105114777),(537,1121521666642092236),(541,1117025213773193430),(543,9150593986187708997784),(547,124258371461295),(560,1085489570417098953),(564,616566986052618781477324857513),(569,8966153573096564121800),(571,16242229475),(572,1085492869623120084),(573,16241868830),(575,1089973376486047912),(583,9187500967539139477657),(584,126456320385126),(588,616563056527160169971571941511),(590,8781695141208057888977),(591,1071952930192629902),(594,1121499123834757255),(596,16174940329),(599,133055940870240),(601,12550815901),(603,16107651187),(604,16309215434),(605,133606233923750),(607,1117024664621465768),(609,14429937811),(610,74962256325246109491724454),(613,15168282811),(617,133605092925618),(618,810742502202146831),(624,1094477526070108243),(632,1040455770481967273),(634,1117024664017354841),(641,136351925076083),(643,1085492868750647441),(644,102816149790862),(645,124257364730029),(649,122059885076637),(653,93696068076206599713513494),(658,8892357586852550967441),(674,15839436981),(676,11677196303),(679,9150675054829426393177),(683,3800421133036833464342),(686,999914571366129678),(691,27381350458),(694,129754922918058),(700,9150422813657874776121),(701,4827785482278861670450123736801302),(702,6825588067638672801806),(704,14942159955973048975366),(705,15089733908562725388294),(706,71939572589096243238903976),(707,3449143),(709,3514655),(710,3547439),(711,91583030719768198914498574),(712,100617193595030),(713,9866182799),(715,5608467799828595679289),(716,3449113),(717,3514649),(718,3547417),(719,73450729886136376067539078),(720,188022327369750),(721,6936818045460759527558),(722,102816284008587),(723,136355548438583),(726,1117015865104793657),(727,3547423),(728,96768768483467),(729,14794739135668052885538),(730,136355549462585),(731,26844479546),(732,842274297670353043),(735,131953945960582),(736,3481903),(738,2810191),(739,963869287847886934),(740,1121496924475957398),(742,1085468127255675049),(743,3247018808625449869326),(745,3547447),(746,14899822675),(748,851282596235411485),(749,1482931),(750,133605830647955),(751,80273610948675),(754,96218878451851),(756,3547457),(757,1004398935513636999),(759,14647165200672710262850),(761,16106512399),(762,14942313105852063088706),(764,10552546495649674420246),(767,3383631),(769,360328654200455182),(770,3514703),(772,16308936861),(774,3383639),(775,3514711),(781,80273610948638),(782,136351656902713),(785,3514721),(788,131951194357894),(789,999917878961627271),(792,3449191),(793,3481959),(795,4827785482278861670450123669446678),(796,4464404832802530803734),(797,2398346975798534291481),(799,1116972981198831736),(800,16175087821),(803,131951059410991),(804,9150422813659485626426),(806,1121526064889823432),(807,824258249356419210),(808,8892402596457726746766),(811,1026919683100868776),(812,1441187618846343197),(814,16174882992),(815,15101214925),(830,8191327264457543311495),(838,684627416971264024),(839,16174653597),(846,810742502202212376),(852,131951864815675),(853,6309002671831384277006),(860,1508736113819459598),(862,1441254696840339512),(875,1080990366620311591),(876,2066283060076048801814),(881,1417373),(882,1504317181419773966),(884,819735405792378934),(886,837749804301860922),(889,2066283060076048801817),(891,4868332963676597042799325387784328),(892,1008886590141939808),(893,1121528814205796521),(894,6973162020228349214734),(895,333304857412976654),(897,16175128798),(901,133603213631661),(903,1121523865061089449),(908,564568062428483459448483168406),(911,136905372663977),(913,1094477526137757862),(927,8781474434036232544391),(946,564568062428492469396113186831),(958,109413756493959),(978,3383583),(979,2629919),(981,71939572589096243238879400),(982,134702725259445),(983,2941215),(984,2398328957551734112270),(985,1072112597870639041122626953241),(986,3449209),(987,596759038729620380977033912376),(989,157232243326993),(991,2398342468350616248334),(992,4464634536726975152184),(993,4464634536726706651192),(994,157786428866640),(996,3088695),(997,1504246260704862239),(999,1288061931101593614),(1000,100617260703894),(1002,102816082608270),(1004,828762948495417479),(1005,133606837739722),(1009,68916963040788673358667911),(1010,1094477525801844870),(1011,117657945956491),(1012,999917328803635350),(1013,102816082632846),(1015,16174940336),(1017,16175136976),(1018,9187564043226314105007),(1021,132507124908234),(1022,1292599619347816473),(1023,2398346971950243561486),(1025,963850593868234838),(1026,2892097),(1027,3481935),(1028,1292599619414925368),(1030,8781690611216795689130),(1032,3383607),(1033,4464634531777360658488),(1034,2398346976349900914710),(1035,1544765462205054998),(1036,1121530462198112440),(1037,229),(1038,3449175),(1039,2810143),(1040,1292581477405999126),(1043,1292563332980850710),(1048,9150593984536427307062),(1049,188572754444368),(1051,136905506881720),(1052,6899906541266771706006),(1054,11806925115755695177784),(1055,9187577545776241746090),(1057,13758849199),(1058,9187482952041386860713),(1059,133606502359210),(1060,12618117929806504124441),(1062,86443952171191957568323601),(1063,75264192524140601371189414),(1064,102815746965565),(1065,1044962120432017583),(1066,1040432130981970062),(1067,1085494517749383337),(1068,2398328957551734079502),(1071,1072086299601892661888882589727),(1073,1035930179346415643),(1076,8929066404872709161106),(1077,130855441244333),(1078,1441187618644942865),(1079,102816753819802),(1081,1085492869623087313),(1087,13872496542762075086873),(1088,13208332681418425950255),(1093,125359426314385),(1094,1999089),(1096,999917328333758611),(1097,132506319282351),(1099,1933493),(1106,1080965627274182828),(1107,1080959577744744497),(1110,8486502191235264069766),(1111,75264635322574957228515506),(1112,999917328870465671),(1113,1026944424662982860),(1114,851282596235452572),(1115,136351858401432),(1117,133056746307754),(1118,13872496542762007986201),(1122,8486326530506415587462),(1123,18438295717155610424459286),(1124,1094477526070509718),(1125,1094477526070542490),(1126,1933373),(1127,1288077325875011598),(1128,132506453745868),(1130,1094496769738989718),(1131,14899847322),(1132,8966144562597365088410),(1133,136905573990569),(1134,999917328870744214),(1137,851278746333962378),(1138,1288077324264357913),(1139,1094498968359362743),(1142,134156727935186),(1143,2066283061724846407694),(1144,851278747542053002),(1147,3579064714900986707990),(1148,1026944424662892697),(1150,3579064711049407315982),(1151,436897544447148049),(1152,1288061931101593622),(1154,15973761229),(1157,436897547735875654),(1158,1288077325875011610),(1160,3247018815222519611406),(1161,3579064711049407315990),(1162,133603213631627),(1163,3247018808625449877526),(1164,3247018808627060531226),(1166,1121529912375042229),(1171,9187550532427432263849),(1173,1121529913046130869),(1175,1121530463808970968),(1176,16712098028),(1177,15503081502),(1178,14899888333),(1179,1121529911972389045),(1186,11437373169657520209951),(1187,74962293209726508034818248),(1188,941305654340567110),(1189,16309387477),(1190,9187573055923462873301),(1191,8781690634857973473415),(1192,125358554308808),(1196,157232243359761),(1203,9187442420744721891414),(1204,4464503924087350042638),(1206,1544801198547673144),(1208,16174981331),(1209,133605830877331),(1211,36573253062157757336453142),(1212,1121521666105204940),(1215,1974453),(1219,113652309244507546731610184),(1220,14094393483),(1222,8892402627248079315142),(1223,1085498367919333575),(1225,1441218405574606873),(1226,1949911),(1227,133606502359242),(1228,133605830877365),(1229,1071986467243679917),(1231,130307363324058),(1232,30226576963107594317611036),(1233,1974487),(1234,4464548965583463874585),(1237,846844682865367743344960528406),(1238,1892574),(1240,14899699851),(1241,1974494),(1244,8781695141208057913558),(1245,133605830910133),(1246,819754099772031030),(1247,1089993169977376970),(1248,1999021),(1250,1540287703315832914),(1252,1974497),(1255,1585333595798167632),(1256,1288059732078313497),(1257,136355684163789),(1260,15839223981),(1261,1532077),(1262,16376094901),(1263,16711639221),(1264,8929070911221921120426),(1265,1121523315305160857),(1267,1121529911972421813),(1272,116009685147786),(1274,1116992773347090489),(1276,102816284008602),(1278,123615100291544634567647238),(1280,8781672607813335302286),(1281,122105197422654854925770786),(1282,102816485294234),(1284,12550750365),(1286,133605831155925),(1288,103366643802266),(1294,436897547735875598),(1301,1117025214175502509),(1302,1008921229120831632),(1304,98416425255046),(1305,8966135548799832473746),(1306,8966135551548611543186),(1308,12322888965331752443921),(1309,1040432681274695830),(1310,8781438389294415822982),(1313,1049460773398061206),(1314,8191322754260644618390),(1320,16376094893),(1321,9664061455),(1322,1504258906229702670),(1324,12617969311018801094687),(1325,131953878859803),(1327,3209985700644520189966),(1328,12323506031598225670158),(1331,837768498281513018),(1332,71939498793112749145948328),(1336,98967590600768),(1337,824256600088977543),(1339,102816283992218),(1340,8781690634858845749382),(1342,126458199072832),(1344,72846562326920966499369136),(1348,130857051840685),(1349,15168037037),(1350,8781492448434943377550),(1352,16175136944),(1354,193520556769297),(1357,1071983720276967638),(1358,1071959528067948713),(1362,1085466478122491934),(1367,136905036882101),(1368,1515701),(1370,8892357587953002414292),(1373,16376537276),(1374,16711876789),(1378,1117015867252736089),(1380,702640713217220636),(1384,1818799),(1386,1071984816164249742),(1388,6936818041062713122950),(1389,15503966383),(1390,134702725243055),(1391,1008925627905581208),(1393,614091105974070521880817033383),(1394,1026944424998019217),(1401,1085464278965002406),(1406,124806650757288),(1407,8412557571359201657000),(1411,122059348205725),(1415,1094478076094898346),(1417,1094477526137757831),(1418,68915671629080378624761991),(1419,136353603354803),(1424,1040432681274720431),(1425,69823878640316744065187990),(1430,1121521114201645228),(1431,102816485359770),(1432,8523413698176957669511),(1435,136905507012792),(1436,16175087786),(1438,1008905284121591904),(1439,963872585039691799),(1441,1035926881885814886),(1443,16309215386),(1444,1504242962169978911),(1445,12322888959833321889823),(1447,1094478076094898349),(1449,216198623187427350),(1455,1040432681274515591),(1456,6863017558368784269427),(1460,8781690634858845749391),(1463,1121530463808970936),(1470,132506654736553),(1471,1693488165703065656),(1473,1974460),(1478,1085471426528772252),(1480,1292568831210217497),(1481,124833028122279330242093078),(1483,9187582048275350749270),(1488,15101214874),(1490,1974389),(1492,16175055023),(1493,132503567720617),(1495,1441218405574606903),(1504,55012581810496695578968118),(1507,1734183115005848895502),(1508,6308998163283954548750),(1513,13208332681419566800943),(1517,1121515067961442473),(1520,1071952929924194439),(1523,1121524412534538294),(1524,131951059804241),(1531,157233317142550),(1532,1288077325338140697),(1533,8781474434036165386382),(1539,16711516190),(1540,1008910232930549856),(1542,16644939896),(1545,129754922934453),(1548,1062972119686938792),(1552,16174768301),(1554,123314123386407213708361757),(1562,130857722790027),(1564,1441187618644992029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2553222 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d411d82370015 0x2c62ba880c810f 0x5b40b7816b0165 0x212427088bc8167) (w 0x9a43d986150caa 0x8e457940f38086 0x536164814c825f 0x10a0b3c8470085)) (q (w 0x97c021416f8792 0x82613280428337 0x10a10ec5390085 0x14a402142258a7a) (w 0x8de29380428453 0x10a123c52b0085 0x1454144424d88ea 0x9863f2804284bf))) (q (q (w 0x10a132c5210085 0x14ec02142758a6a 0xa1e1e28042850b 0x10a144c3cf0085) (w 0x9ac021426984d2 0xa3628a847684d7 0x10a149c8e70085 0x232402142979262)) (q (w 0xa9649b8042853f 0x10a170c94b0085 0x265c02142e7929a 0xbb61d7804285d7) (w 0x10a193c515137d 0x145419e43298fb6 0xd0e48e8042867b 0x10a1a3c51513a5)))) (q (q (q (w 0x28d40214357941a 0xdb646c804286cf 0x10a10cc2190085 0x2c3c02143779626) (w 0xe1e391804286f7 0x10a1c7cb370085 0x28cc021439d93ce 0xe965a780428747)) (q (w 0x10a1aec35d0085 0x26ec02143af968e 0xef628a88ba8773 0x10a1e0c8370085) (w 0x266402143c58826 0xf3649580428793 0x10a129c2530085 0x14544f0424b8496))) (q (q (w 0x1a60348042879f 0x7f2046c08d0085 0x23b402141fd8a2a 0xfee239804287ef) (w 0x10a1fec515095d 0x25cc02143ff8b3e 0x104e26980428823 0x11ea213c51508fd)) (q (w 0x14542a7442f8a2a 0x10e62ee8042886b 0x10a22ac4b90085 0x232c02144658e16) (w 0x98e131804288e7 0xfa23ac4bb0085 0xa8c021403f8a2a 0xa9e15380428547))))) (q (q (q (q (w 0x10a23bc51510d1 0x4c4021437186e2 0xe0628a83808263 0x10a0e7c1cf0085) (w 0x18240214345868a 0xd628a803488f7 0x10a0c4c1890085 0x9b4021418f831e)) (q (w 0x7660ec804284db 0x10a09cc1390085 0x47c02140298052 0x11fe48a8042823f) (w 0xd32241c8d50085 0x1454138434d8a2a 0xf5628a83d484e3 0x10a01dc03b0085))) (q (q (w 0x2a402140898112 0x5f60be80428153 0x10a0e9c1d30085 0x15c02142498492) (w 0x10e02d804280af 0x56202dc6a90e91 0x61c1fc4159904e 0x1cc41ea873487f3)) (q (w 0x25e422e833c87ab 0x1cd2242c3d50e62 0x1214205448791a2 0x117c21d8734890b) (w 0xdbc23483268913 0x23440dc84e7065a 0x277c4ed89bd0e6a 0x1cc42b287250912)))) (q (q (q (w 0xdbc19341b9890a 0xf7c193432d865a 0xcb421943278892 0x6e4396845907aa) (w 0x1f120dcc4850e62 0xeaa1eacbf9081e 0xccc0e7841b11a2 0xd7622a835d06fa)) (q (w 0x116423783a90e69 0x6fc0e7415f82be 0x742e786ca86fb 0x1ccc32f81388753) (w 0xea44b48339076a 0x6e42038731003a 0xdbc22a43a98d96 0x1cc41d488b30757))) (q (q (w 0xea639c86910372 0x19bc1d480710d95 0x25c428943a982be 0x1cc4205845908f2) (w 0x51a0dcc7350372 0x1c9a0a3c7a50bfe 0x87412a8b6f0afa 0x71c0e989bd086e)) (q (w 0x128c4398a81045e 0x2f9c27c82e70546 0x1cc419a83390e66 0x2a20e3c01d0d96) (w 0x116c2118ab505ce 0x994186822283a7 0xe0c2b585710aba 0x11bc1d488f9072a)))))) (q (q (q (q (q (w 0x6e422c873108da 0xc4365815f03ae 0x9543fe87ba8447 0x88c0ae86910547) (w 0x57c337873907d6 0x88e01887270d96 0x11641d4835d08d5 0x7439880310372)) (q (w 0x109423642e78446 0x88c00e82e702ba 0x1cc40c6422388b2 0x51c2f0418d8446) (w 0x11ac386839510da 0x1cc422d80a915b6 0x2a4151801c8153 0x1b2c39c83a90c3a))) (q (q (w 0x1c9c0af866f0372 0x2a60c6815d0d22 0xe4c1b58459160d 0x1eec2d588070446) (w 0x75c0e981c704aa 0x57c33786cb0e62 0x6e4054818d02ba 0x4440e540a98e6a)) (q (w 0x5764c7898c828f 0x57e1b38439075d 0x86439883ab090d 0xd641f18950831b) (w 0x2f42028483048e 0x1740c686e9016e 0x117439884550896 0x13dc39a405d82de)))) (q (q (q (w 0xb840ae8332831b 0x576126864109ca 0x139414b41b98e62 0x1c9c180870c838f) (w 0x1fbc337822f047e 0x20c402483950736 0x1cd40dc8733038e 0x1c9439486e708be)) (q (w 0x6e602e801d031a 0x5740e3827f1719 0x1efc11784e50ae2 0x1cc457281d70e4e) (w 0x116402e8255031a 0x1cd439280a90d5a 0x1cca0dcc1b90e5a 0x74398833902ba))) (q (q (w 0x2a0c6c05d031a 0x120454d41cb95aa 0x88e028802c83a7 0x52a04cc0990cf1) (w 0x8e413e892f051e 0x2cb41f74239847a 0x74e0e982cb058e 0xfca151c81b1115)) (q (w 0x6c36742e79066 0x11412782288037 0x1160c983350936 0x10a2186c81b0665) (w 0x206c3f143339036 0xd9e40d88b286b3 0x321c1c81b10e5 0x206c003400d9036))))) (q (q (q (q (w 0xea640d864c800f 0x23421d5c81b12f1 0x206c17643eb9036 0xfbe40d843085db) (w 0xdb220dc81b0cad 0x206c1cf436d9036 0x108e40d8a68873f 0x2b8a212c81b15fd)) (q (w 0x206c58a44299036 0xc0e40d83028863 0xb0a219c81b1645 0x206c29242c39036) (w 0x80640d8200886f 0xfea057c81b015d 0x206c0a443fb9036 0x10e640d89468293))) (q (q (w 0x1d92197c81b065d 0x206c28344559036 0x117e40d871888b7 0x742005c81b0015) (w 0x206c24c41d19036 0x24e40d809288db 0x52a09cc81b0271 0x206c043414b9036)) (q (w 0xee40d803a810f 0xd720bec81b02f9 0x206c0ae435d9036 0x72e40d81ca82bb) (w 0x33211cc81b0471 0x38417e40cd81b2 0x11be15a86f285fb 0x1a6c3a986d503c2)))) (q (q (q (w 0xd4407c44798e5a 0x1fba1a8c37901ee 0xe5436e897f154a 0x82240c40d08ce) (w 0x12160c582c70862 0xcba243c45d0ec1 0x1341f2806d0616 0xc6c5c1845d0ec2)) (q (w 0x142439e432f863e 0x19d42d7823f1202 0x168403680710c2a 0xc7c18d80e107ca) (w 0xcbe19786b3090e 0x1f45a486b90d2d 0xc6c1978713001e 0x2eba197c459063a))) (q (q (w 0xcbc4d64325864a 0xc643a7432f8da2 0xe542538511045e 0x187c32584670aaa) (w 0xfc430a860d0bd2 0xf9618f831b081a 0xe5425383b10ce9 0xe4c1c6848d00e2)) (q (w 0xf9c30888070c66 0xc8418e831b01c2 0xec619787670ec2 0x18cc1c682e30919) (w 0xf9c171c611100e 0x121e190831d0636 0xc8418e831b05c5 0x13dc1d886d085c7))))))) (q (q (q (q (q (q (w 0x1b421d8c4f7132a 0x181418e831b1692 0xc6c19084930c6a 0x1d9c1d88713032e) (w 0xa2a190c769065e 0x2652145c31f0636 0x744262432f89fe 0x94c1dc8a8909e2)) (q (w 0x94e126850103e2 0x1da21d8c45908d5 0x122622c83b99366 0x266a24ac9a30ed1) (w 0x173457e449789d2 0x211224cc49709c6 0x125c24c8201047a 0x125e2ba83210e52))) (q (q (w 0xfb434b80d7009d 0x13e18e831b0e26 0x101c3b382e31389 0x1ca418f83430086) (w 0x1da424a87610642 0x126612687f48087 0xd4c3ec826b0bbd 0x103c0678697059a)) (q (w 0xdd417183f107ce 0x10c24c84970ece 0xee4027831f0636 0x12243b183210e52) (w 0x12543b086d10ed2 0xc7e27d83e48087 0xac401d82e30ecd 0x1d841458769063e)))) (q (q (q (w 0x1ca42448763092a 0x2d24389403b8642 0xa2c30888070076 0x12543b0831d0636) (w 0xee24487630da2 0xee01d80430ed9 0x1da43b3845d090d 0x7c4285845e8087)) (q (w 0xc8439485650e7a 0xa3402180cf0076 0x13c3b040438076 0x10c027c6d108ba) (w 0x194433a40438772 0xe4c1cd806d0ed2 0xa2e18e831b071a 0x17a437f81db062d))) (q (q (w 0x89c303806d045e 0x6ac0f8828b0faa 0x1d3c368831d0636 0x1cf402184fd0ec6) (w 0xc84394803b0aca 0x13c38187688077 0x1da44e480430076 0xd3c09481728077)) (q (w 0x1ba021c1a90832 0x19443ad404f8b06 0x1be3ac820d0ce6 0x34601d80d101a5) (w 0x1b41208a05010d 0x6a622d850e81a7 0x1a0edc3e30ae5 0x3243a44241894a))))) (q (q (q (q (w 0xc5c0f188508517 0xac42f082a9055a 0x8bc0aa87b10f4a 0x7c43ea822700da) (w 0x13fc0d58217005a 0x78e2b2828a805b 0xe5430142a99126 0x10a4115850f00da)) (q (w 0xd8403886fe8457 0x8ac02f823f0672 0x1fec272836b065e 0xaa4018849103c6) (w 0x3062115c4ff051a 0xcbc026830d0a8a 0x13941a3870304a2 0x78c097c1ab025e))) (q (q (w 0x8ae115802d0062 0xd32128c8cd062d 0x180c213836b040a 0x2df4287839512fe) (w 0x1394128822f0ae2 0x5543d285e10e92 0x642b2806501be 0x3062102c4fd0456)) (q (w 0x2df45c189d9060a 0x30c141422b89ca 0x5ec4d082bb05fe 0x244428b851f07ae) (w 0x118c06b83970732 0x1ddc350878108ce 0x187c1158789042a 0xec22c821707da)))) (q (q (q (w 0x7ac21881748187 0x2e44091417b83ea 0x118c28c81ba8247 0x6ee15c80d50f82) (w 0xcbc2b280df0031 0xa0e03e861a81bf 0xeac1d48403067e 0x130c2b6856b03fa)) (q (w 0x15dc00c84d70992 0xdbc06f845d15a2 0x27e0b2809e8553 0xa3215dc06d14a6) (w 0x1f5451e8447035a 0x10fc04f42e389fe 0xefc224409f86b2 0xd9c15d42ff861a))) (q (q (w 0x18c19f803706d2 0xbfc52987e91486 0x22441718019067a 0x37c1548b0700da) (w 0xb8c00c828308ba 0x117406f82a91122 0x1f542a4403780da 0xa0e036861b02e6)) (q (w 0x112a0ddc4170375 0x159437683cb016e 0x135c17b42a988ba 0x186c09488910172) (w 0x265427f801900fa 0x2e601b845d0552 0xac00c84f70be5 0xef2154c0370172)))))) (q (q (q (q (q (w 0x265215dc4eb06de 0xe7c23542a98552 0x160c12b83e885c7 0x6ea089c03b0226) (w 0xb8a12bc03b184a 0x44c12b8741037e 0x1dc18686710696 0x1abc19588d700e2)) (q (w 0x4b420586cd0742 0x140c3758743006a 0x3bc07482a90062 0x159401b80b90022) (w 0x26c406f403588ba 0x2a01ac45d006a 0x7c43f58a8d140a 0x29141de403789fe))) (q (q (w 0xe0427680ed0efa 0x2e60f5812b08ba 0x2a7206fc1850b09 0xab412a40e98aea) (w 0x213c25140ed819e 0x12d42ba82cb034a 0x4b612689268227 0x93423a8b7f0451)) (q (w 0xa6c14e824f0326 0x4e20c2c5870f6a 0x93422e8483120a 0x7d459c413989fa) (w 0x7d62428240834b 0xfda114c30705e5 0x28e43334241844a 0x294c21582770daa)))) (q (q (q (w 0x17c22c801907da 0x8bc1e8425788ba 0x116433c86d500e2 0x12a4372877e84ef) (w 0x201c0388781009a 0xa6e33c89590b56 0x15d4272815d05f5 0x9dc14d87810553)) (q (w 0x1adc018811707fa 0x117402f86d50e82 0x4ea13bc459001e 0xa2411b82111516) (w 0xf6c20c84c502e6 0x23f209dc575049a 0xa6e3cc8863081a 0x16bc30f89cf0759))) (q (q (w 0xa6a171c6070bfe 0x12448b429b94aa 0x19942068339022e 0x79433f86710cd2) (w 0xbfe01d829b00e2 0x37422e805f05c6 0x124106431b88b2 0x1b14333840d063b)) (q (w 0x17c18d86db0dc2 0xec22c80dd08ba 0x934137813a8637 0x1164007845d0636) (w 0x23fc340413b84ee 0x1174217843514b6 0x4ee09d845904ee 0xdac28184e505d5))))) (q (q (q (q (w 0xe6c171829b0c06 0x1b0c34281e5022e 0x117402f874d0dc2 0x1e2137c13b04ee) (w 0x1e619a818d0356 0xe4403c812f0815 0x189c2d788cf0536 0x1034233861f0bfe)) (q (w 0xd840ae82fe80f3 0x187c2ff807900e2 0x1b6a03cc40d08ce 0x1b143338933063a) (w 0xec2068079085e 0x1164007857500f3 0x17c13782770276 0xd840ae418d88ba))) (q (q (w 0x28ac60c429b8aea 0x70c1b0824909ca 0x246448b866f019e 0x45c14d867f0672) (w 0x2b241cd86710cce 0x17c137840d031a 0x9dc22c800f08ba 0x1a9a09dc0310276)) (q (w 0x1f3c59f418d909a 0x90a038c0710f76 0x9be36a86890736 0x17843a982c11079) (w 0x90c2fc87850f4a 0x4ec13780d70062 0x9de22e805f08b2 0x5443bf83fd02b9)))) (q (q (q (w 0x35c3a086b7022e 0x9dc1cd80dd00be 0x2b1402f857504de 0x117422c813b0062) (w 0x9be2b2893282a3 0x9bc18d807904ad 0x1b34370839b0aca 0x17fc0c680710daa)) (q (w 0x15d4313861f0b5e 0x116409d803100be 0x2a5434d407188ba 0xc4562807102a2) (w 0x1c609d845908ba 0x1a141ec8ba5130d 0xc4489839900be 0x118c22985f50c7a))) (q (q (w 0xe5c3da881d0c3e 0x16a43d280dd0732 0x45c06b83b31226 0x19c4333867b0cca) (w 0x1c433c80990cc6 0x117402f84590276 0x73401040718076 0xda03cc2cb0e1e)) (q (w 0x243404cc06d0222 0x276c0034151919e 0xf820c6c4a5090a 0x296c0c1425789a2) (w 0x1e740c782c100b6 0x16e3ad86dd0062 0x16a0c7c9b1096d 0x33c22e818f08fe)))))))) (q (q (q (q (q (q (q (w 0x16e07586a103fe 0xa7c462816f1161 0x4e422e82690192 0x176422b40eb80b6) (w 0xab44d28619116e 0xe641cb82f90bde 0x13340cd890b0ae6 0xd5c1f184130d42)) (q (w 0xdbc186833307a6 0xcd4017878106d6 0x22b420383fb0892 0x1e7424188dd080a) (w 0x4e4075803103be 0x16c3ad845d0f12 0xdac37f40eb8076 0x112419a86dd0222))) (q (q (w 0x28209cc4050896 0x28745048be900d6 0xd943c08257114a 0x10840fe88b7080e) (w 0x11b43f4867d00c6 0x16c1b5836f061a 0x63c20080c9006a 0x3ac25b825b08ba)) (q (w 0x238c0c68b168143 0x10040508b07089a 0xd409c83bf031e 0x3ac22e805b096e) (w 0x8a2050c05b055a 0xa8420d817b0172 0x100412d80a10346 0x12dc22e818f04ce)))) (q (q (q (w 0x11b404f40a181d6 0x88434081dd0576 0x6fc36e858f04e6 0xbc01383bf0806) (w 0xd43ad80231162 0x32400c845d031e 0xac415781930966 0x3ac25b80a10556)) (q (w 0x130c0b9402380b6 0x63c05082af0046 0x117402d80eb096e 0x8c414081c08047) (w 0x16e0f583ce804f 0x76204fc129096d 0x28609487490aca 0x2dc00282171189))) (q (q (w 0x256434040b9817a 0x1e943e7806d093e 0x7240e886590bc2 0xaac15782b1051e) (w 0x62064c75b09fe 0x44412380c90172 0x1b7405f80bd016e 0x48435f81290e92)) (q (w 0x56a05cc129096e 0x1ec02740bd816e 0x16a440e810d00ee 0x2f43bb80e1121a) (w 0x1b7408887010146 0xec04f80b90e6a 0x10b422c8780809f 0x1dda03dc0e107b2))))) (q (q (q (q (w 0xc43ce807b02b6 0x13c0aa85a9103a 0x1b7409480b70222 0x27c05c87350f2a) (w 0x1ee225804f8142 0x2b4065409f8512 0x2400282610422 0x154a050c289009e)) (q (w 0x1cd42da89450f92 0x1b743bb824f04d6 0x117401884f50f3a 0x284297809f08b2) (w 0x192c2da85528147 0xa5407083d90c1a 0x3ec35040ad8f3a 0x1d6c00482b10582))) (q (q (w 0xbe44cf85708173 0x1cd43ad80b91026 0x8441268795015a 0xa24027852f0146) (w 0x1e7436e87810eee 0x1174050803109ea 0x1232051c09f08b2 0x174c31989450a96)) (q (w 0x2b41ec86150c22 0x1e54086873501c2 0xfdc127826b08e2 0x13d40518247046e) (w 0x1b7405080310f3a 0x117422c87770f02 0x154a04fc289013e 0x183c3258a590a2e)))) (q (q (q (w 0x169c4a285d11022 0x93c04f879d09ea 0x11743bb86dd08b2 0x6428484b68143) (w 0x297c5fb822f00da 0x162c070809f0632 0x251440885e10ba2 0x1d6c22e87770dba)) (q (w 0xfb40f882ba8147 0x27c3ad82b50d42 0xfbc25b824f0146 0x15843ad82b50d42) (w 0x27c05080a30562 0x100425b40ad849e 0x2404f80ad0e6a 0xbe45d740ad800a))) (q (q (w 0x304056807a8173 0x2b626b857680f7 0x13c22684d10ad5 0x2f6027807b05ee) (w 0x8c43d280c30219 0x6dc5fc85cf045e 0x1a8410a875b03d2 0x17cc3bb86dd0202)) (q (w 0x116453b83ed165e 0x27e400c80bd08ba 0x2f603d809f009e 0x30402780ad08a1) (w 0x1a84085875a815b 0x1cd41f686dd0be6 0x93c00280090b46 0xbcc056804f0032)))))) (q (q (q (q (q (w 0xbc40278a11009e 0x2741ea40ad809e 0x7a4350822f0c8e 0x2142f9816500a6) (w 0x113c1f687770dba 0x1e043ad844b0986 0x2e8418483070032 0x2b4004800513f2)) (q (w 0x48c39a4053809e 0x641f687d10d42 0x155c4d68794810b 0xdac01f86a101ae) (w 0x214196844d061a 0x1b744fc80190eee 0xc1412f875b0202 0x27c02780bd060e))) (q (q (w 0xf2c05d80ad05f2 0x1a8201fc053078e 0x12f415a856307de 0xc8c2b483a90eb6) (w 0x28405182b10576 0x100417287350896 0xfc12780c100f6 0x13c0048005015a)) (q (w 0x27c25b8009813e 0x2ebc3d388ce807f 0x14e1b88576809f 0x268203dc03b0b01) (w 0xec4fe40858076 0x7e01d801e813b 0x12204fc03b0155 0xec42f40498076)))) (q (q (q (w 0x1d601d80748143 0x2051c03b0435 0xec0a740018076 0xee01d83508157) (w 0x118a056c5bf075d 0x166430f80f7026e 0x18ec4e885a90f4a 0xaba05dc2b501aa)) (q (w 0xcca05ec26901de 0x1afc05d86a1126a 0x1d6c1d78111024e 0x1cd410c84070f02) (w 0x11740b788b1017a 0x2b61be80ad0dba 0x120a05dc2d500bd 0x13fc24f40bd88ba))) (q (q (w 0x1d623e8074817f 0x232060c4ff01bd 0x103c0b4408d88ba 0x32628083da8187) (w 0x50206fc0d703ed 0x71c15440eb89fe 0x18542d7815081df 0x112a07bc0e107ea)) (q (w 0xae401d410b82de 0x48607083ba8077 0x48e15b851b0aa5 0x4de3668bf90d25) (w 0x552015c02b1475 0xe4c1aa833910c6 0xfd400b80008273 0x162c30780f9014a))))) (q (q (q (q (w 0x3544a285d10b36 0x5e57e82068003 0x29619c840f0b9d 0x71206ac40d0f89) (w 0x30d20a0c6a1021a 0xe5447e414f83e6 0x5964bf89bc82b7 0x3fe07f82cb06e5)) (q (w 0xa2c256823f0d09 0x4120bdc85305ba 0x215c211410580f2 0x8f4072418f8aea) (w 0xc32072c18f047e 0x620c7c45d11ba 0x13ac14b41a3847e 0xe543118242836f))) (q (q (w 0x17a405c856e837f 0x119c3e186270a5e 0xb1c3d685608173 0x117400e805f0383) (w 0x7264ed8030838f 0xc320ecc45d158a 0x3a642180e917b6 0x76434e871f0429)) (q (w 0x117456284070a86 0x2af44e0869c83b3 0xc456241df91b6 0x7640ef41e988ba) (w 0x76622e8ac5080e 0x29dc222886b0749 0x110c437856083bf 0x5220f5c39d043a)))) (q (q (q (w 0x63440141498256 0xc1c01e82670292 0x17c03c81c70b8e 0x2b140ec840f003a) (w 0x5da0e3c40708ba 0x52401e8267031a 0x2b140f481c11812 0xf60e3840708ba)) (q (w 0x302455e805b1679 0x2b1401e8031080e 0x1e0201ec45d038e 0x101c0e3803d0e3e) (w 0x2b1408f845d158a 0x4b201ec40708ba 0x2b7441f405b8aea 0x116401e411f83e2))) (q (q (w 0x4b65fb8018807b 0x19dc08881f101a5 0x1eec0a981570032 0x1b4c02f880917ee) (w 0x1dda0bbc2c108ba 0x2ac441c859116fa 0x5dc067805f0866 0x63622e877b0ea2)) (q (w 0x224c2b888f10605 0x69627281a51672 0x33c0c6828d0eee 0x17c3a889db02ee) (w 0x10da0c6c45d0ef6 0x1e740bd8073112e 0xcd41ca839b181a 0x207430f83f50486))))))) (q (q (q (q (q (q (w 0x15942ba85a90f4a 0x64088805880e7 0x1e720bdcbf911ca 0x2ac418c82d3021e) (w 0x1e9403985e10562 0x1e14370874d02f6 0x1ce1118565007a 0x1f0c1bc81350109)) (q (w 0xedc28b83110f82 0x1d0c19b82050026 0xb042b283fd085e 0x145c1c587c2810b) (w 0x25b44bb815707ea 0x22a087c2c10ffa 0x25dc28b831105f2 0xb0401e845d021e))) (q (q (w 0x1ed440e81428117 0x1af45fc8018821f 0x16a42f1808b0daa 0x22e01e82c1021e) (w 0xf41118073010a 0xce4410407388ba 0x1b843a6879902f6 0x15e44b683d8810b)) (q (w 0xf41fe80650922 0x22c042410f8aca 0x1d6a0a1c03d0aca 0x50c02880191126) (w 0x1cc1468085021e 0x1b72039c565007a 0x2ac416985910456 0x1b72087c9db0866)))) (q (q (q (w 0x2cfc087828d034a 0x159403980cf01ae 0x1ce01e845d031a 0x43e2c3881d1355) (w 0x1ce40bd85a90c3a 0x95400e86e10e9a 0x2ac47741438aca 0x6ec15c800107d2)) (q (w 0x10bc3758743028a 0x62b283fd0816 0x4045801b0ea5 0x1cc00e82550286) (w 0x27a000c45d007a 0x46c2f485af0b3a 0x6e12189130c4e 0x179a039c3950f6d))) (q (q (w 0x139419287b7037e 0x7b40b3408b8aea 0x22404681d109da 0x236001845d078a) (w 0xbe431385e91325 0xb04079409f8486 0x3ce0ae879c8157 0x8fc07741438aea)) (q (w 0x79400c8bfb0f3a 0x1e6405280c300da 0x1dec37085750286 0x56a061c00108ba) (w 0x3443db8077022a 0x1ad42b3817709ca 0x2ec02f85750966 0xb0422e86d30dea))))) (q (q (q (q (w 0x17c134803d0eee 0x30c22e87510002 0xb6c09a804680ef 0xf5c2d788e502ae) (w 0x154c18887c10caa 0x4c1da83f70a5e 0x24cc023c0d70582 0x2ee01e845d0446)) (q (w 0x1edc1ca8ba50f85 0xfd2068c57509ca 0xb0408680ef92da 0x34405d813581ae) (w 0x406180770582 0xb0406886dd007a 0x7420a1c0c3007a 0x1bc1dd847b0676))) (q (q (w 0x6437180d70b9e 0x1b3c53e80290eb2 0x15d40a1805100ae 0x2ec14a803d08ba) (w 0x1be00080c300ee 0x1edc2b88395013d 0xb0405586dd09ca 0x49c01b409f8aea)) (q (w 0x14402b80290032 0x401e806f013e 0xc32028c0770186 0x241414286f9129e) (w 0x93404683f70822 0x3bc3b7406f8aea 0x1bc3bf407788ba 0x4c1da80770672)))) (q (q (q (w 0xf436a80d70156 0xb0422e876f0002 0x4e02887530f0a 0x24341af82df102d) (w 0x61431b85a9066a 0xae406c8575049a 0x192c2e98b9280a3 0x9342bd406f8caa)) (q (w 0x118c00a803a813f 0x174c30f80f9053a 0x1854306811b0b3a 0x561af89190662) (w 0x4d201dc575013d 0xf44fa804701a2 0x1ce422e801d0002 0x4c39380130d96))) (q (q (w 0x1a1421b879c813f 0x1b0c1ca839b08f6 0x1d3437082fd0036 0x4d200dc7910e12) (w 0xf4045845d008e 0x27d400d808b0dba 0x95400e8001007a 0x6e04f801308ba)) (q (w 0x14401d80a70681 0x29f400a40478572 0xae437787550e76 0x1d7c367845d008e) (w 0x95400e803d0036 0x27c009800108ba 0x641618a10802b 0x23945fc80df0222)))))) (q (q (q (q (q (w 0x117400e87fd0037 0x5439386cb0e72 0x21c28440518026 0x15d402380f2810f) (w 0x29c0458140808f 0xf44fa8047010a 0x117412a801d0002 0x14400a82d50026)) (q (w 0x401e8046810b 0x4c22e8255003a 0xdc00c404780a2 0x15c3ac812702d2) (w 0x11c22e801d0052 0x4c000803d010a 0x29c1af4047802a 0x11c370893306aa))) (q (q (w 0x4c22e801d0002 0x56028801505aa 0xfdc23a83b50089 0x1dc3a9403b8076) (w 0x129c01d877f0672 0x1bc43f85550a5e 0x1e1415c86d50e82 0x1160a8812c8077)) (q (w 0x3340e2848b0efd 0x161c40e81850aaa 0xea023c2b90f6a 0x11c2d486d5008a) (w 0x95400a872d0f0a 0x4c00e8001007a 0x28c2000c45908ba 0x942009cb210056)))) (q (q (q (w 0x178411584e5045e 0x645fb87a50d42 0x117421987e70026 0x10da009c3a10d12) (w 0x198c27283951826 0xce410686a111ee 0x117434c803d0d3e 0x19a00ac0010742)) (q (w 0x4bc0d581f105ae 0x2fda015c9db08ba 0xac401580191012 0xe844ed80150026) (w 0x1a6c34486a5007a 0xfca009c00108b2 0x1ed42c3881d0246 0xe8402285a9002b))) (q (q (w 0xec00986908077 0x1a9422e8699007a 0x1fba009c0010d12 0x16bc3508bf70346) (w 0x23dc30a8663072a 0xee19c83d9041a 0xec34f815d0d41 0x1a9401e85750026)) (q (w 0x1a6c344845d0d32 0x4e000869508b2 0xa3420080fd0361 0x10cc218842504ce) (w 0x33c2ba80ed0556 0xb4a01dc45d04aa 0x1a8411583a70b22 0xec22e8255019e))))) (q (q (q (q (w 0x400983a113b6 0xa340d286a08077 0x33c00083a10076 0xee22e801304aa) (w 0x11e04681af0b2d 0xe6c33184370d41 0x11c34f8049072a 0x3b4155819b04d6)) (q (w 0x1a64345803d0562 0x422c869b0d4a 0x11740098255019e 0xf406840138076) (w 0x1a5422c869b0d4a 0x435080130002 0x30845cb888c8003 0x117400e811300be))) (q (q (w 0x4e22e80010eee 0x224c1f580790365 0x259c0fa80210996 0x17c00e80011842) (w 0x4c3bb828d08ba 0xc4000401388ba 0x31405b8b2e8077 0x74c05784250866)) (q (w 0x3fc22e857503ea 0x3062023c0ff0292 0x11540524049955e 0xfe405781d11686) (w 0xfd2028c04909ca 0xfac2d4881d021a 0x132c028810501be 0x401e8047051a)))) (q (q (q (w 0x4c00081c901ae 0x26400c40518076 0xce40b485cf122e 0x1440e480470efe) (w 0x401e84590076 0x402023c01301ae 0x1464ef814b13be 0x12a4251803f02fd)) (q (w 0x7242ba8051096a 0x1e9430f8243072a 0x1bea028c0010036 0xce45308b4309ca) (w 0xe244ef898900a2 0xed419a83950716 0x187c1f983f50486 0x16ac3d2881d100e))) (q (q (w 0x35c01e801b0b52 0x200dc0010392 0x43c2d4405193be 0x1d4c39680df056a) (w 0x724028801b167a 0x11c22c803b0002 0x4e01e801301ae 0x270415381f501e1)) (q (w 0x9d40d384430512 0x7402f82690002 0x22ba023c01308ba 0x2bc10e83cd0336) (w 0x1be22e857503a6 0x157c14383630619 0x87415282c715be 0x11740378b430686))))))))) (q (q (q (q (q (q (q (q (w 0x5e2037c4590002 0x11fc10e83cd04da 0xa0c0528b3c80ef 0x11fc0fa8077001a) (w 0x1164000806f0062 0x840e6838e801b 0x400682cb0062 0x77a006c013008e)) (q (w 0x3401d806f84d2 0x2942006c0130aea 0x206203bc00104ea 0xf7c221843d10de) (w 0x117410e81eb073a 0x81a03cc4590002 0x2bf420d8201023a 0xc2042c0790aea))) (q (q (w 0x6e00080470036 0x12d412689b900b5 0x3da02dc45d0aea 0x11e43bf80190672) (w 0x21402d801b0e5a 0x3422c80310026 0x1dc01e8001008e 0x3600980010062)) (q (w 0x4e010819d015d 0x200dc0510075 0x340008c070392 0x1a742a08468801b) (w 0x72444687f309ca 0x4256800d08ba 0x6e006801b0d42 0x13941f5871f0091)))) (q (q (q (w 0x1a8400080310c82 0x400d828d0392 0x1e40184021801a 0x1f45e4403b8002) (w 0x640c985b9019e 0x7d41c3868d0b92 0xc423f82690026 0x1a24000869d0596)) (q (w 0xc2009c00d0076 0x42ba801300de 0x16bc02240138042 0x9541fa80310c2a) (w 0x1a7c19c80130d22 0x401e86890036 0x6006845d0d32 0x117400e812f09e9))) (q (q (w 0x1bf2006c001001e 0x1b40678ad9045e 0x117c058811116be 0x88c016802b10aa) (w 0x276c000800f03e2 0x4ac0d681728027 0x15402c87d50252 0x17842d686bc8037)) (q (w 0x4c41881510f4a 0x117421a8001001e 0x6c20686d50ea6 0x3c22e8435001a) (w 0x4c369400d8002 0x4e22e801d00be 0x4007812f0515 0xc943a4401b8aca))))) (q (q (q (q (w 0x140c03280150bc6 0x392010c5650816 0xae1ca839b12fe 0x187c35e84670b6a) (w 0x34c0eb402d8bc2 0x54c0ab80450222 0xac3ad403b83e2 0x1e9430f802d08ce)) (q (w 0x8601089db0076 0x134272856d1379 0xae20581f108ba 0x1cd2016cadd13b9) (w 0x38420589db0056 0x542f140218042 0x1cb43a086bd01c2 0x843c287530b5a))) (q (q (w 0x34000800f0036 0x1b72006c0130aca 0x188c2404015825e 0x5413c86bd0bce) (w 0x1b8436786d5085e 0x40078013001a 0x8e424e804a801b 0x4e22e8575095a)) (q (w 0x9f4009827b091d 0x4e00089e30472 0x2c57e81d116d1 0x210c1f789e3023e) (w 0x15d400680310392 0x2e000800f08ba 0x117400e80b50075 0x244c0a382e6801b)))) (q (q (q (w 0x6e2758896802b 0x117402f81070125 0xb2453340218002 0x72015c00116c2) (w 0xaa010c45d0042 0x1f52015ca67033a 0x10c049873f0106 0x15d4327802b03e2)) (q (w 0x19c2015c4190002 0xf63a387250242 0x111401b859308ed 0xf401bc1f1088e) (w 0x1064010802b051a 0x40078a8b051a 0xf60058565051a 0x3c3a0802b006d))) (q (q (w 0x3c51585650002 0x2c01e828d0002 0x2522015c03d0f02 0xce43fd87ef06d6) (w 0x15d43a3874d083a 0x117420c8a2b0042 0x1d04000800f051a 0xa3411f88930aca)) (q (w 0xac000800f0016 0x40f1800e8043 0x111400484768057 0x3c3a481f1088e) (w 0x84015828d0002 0xfc31440098016 0x262b280088043 0xc4a015c28d1125)))))) (q (q (q (q (q (w 0xc201bc66f03ae 0x400780090056 0x2f84314402b8016 0xf62ba803f0202) (w 0x106a021c0310011 0xfbc4fc81d501d2 0x111c1bf844513be 0xac02181f10a16)) (q (w 0x400785750012 0x10bc004c00b051a 0xa34000800f1126 0x2600486dd0016) (w 0x2e0b6816b0441 0x29e2004c4590011 0x11742ba800703a2 0x10e0a680008057))) (q (q (w 0x2403482250add 0x8941858aba808b 0x15d411f81a8808f 0x32411f8b308093) (w 0x1104144824b02ea 0x2412682410832 0x409d8001001e 0x2a2c015404b8062)) (q (w 0x40078009049a 0x1261708048809b 0x11740d085eb0111 0x134000800f0012) (w 0x12e02580010276 0x134025800908f5 0x9341c280668097 0x3c0d0800908ba)))) (q (q (q (w 0xc4025804d8002 0x139411f82fa8097 0x96418b40518aea 0x25404782f906d2) (w 0x8bc030856f061a 0x7cc1da844309d6 0xdd40a7807f0b62 0x33c09882470692)) (q (w 0xf2411287d902f2 0xb1410182490336 0x3c004845d0aea 0x110410840598002) (w 0x15d457e841b002e 0x17fc09c40178012 0xac402085e10f4a 0x9ac2b880fb041e))) (q (q (w 0x1b4040817906d6 0x13b405f85e509be 0x16400b81e71516 0x4ec02b8051097e) (w 0x400780090aea 0x106025845d00be 0x10423d86e3002d 0x5d411340418012)) (q (w 0x3c2ba823b0b62 0xeec34240518002 0x5420680598f32 0x1e0400ac0dd0dba) (w 0x33c07180fd00a2 0x70c1e18043033a 0x17c000800f0082 0x422020c04b08ba))))) (q (q (q (q (w 0x113c012813d027e 0x28b40e583290106 0x19745488b83029e 0x8f45d584e50952) (w 0x3c22e85750876 0x11ec37180170002 0x6e2012c00900e2 0xfc07e404381c2)) (q (w 0x17c0048043002a 0xfe020804b08ba 0x1b2c13c840d0171 0xa2028c6cf0dc2) (w 0x89c17c806d083e 0x133426c8571045a 0x140cf84410746 0x144021803f002a))) (q (q (w 0x17c000800f0aea 0x5c020804b08ba 0x24038847b0dc6 0x943c0802501ba) (w 0x242728048800b 0x91a00ac001001e 0x3ac0bc82890412 0x240c58225008a)) (q (w 0x302012c001001e 0xfe000800f04ba 0xfc00b81b50049 0x1784306809a804b) (w 0x8bc01c8317080e 0x8b418683b513e2 0x91c17c82910f56 0x176c2b784cf0262)))) (q (q (q (w 0x15d444b801b1562 0x241128001001e 0xc01f8017008a 0x20422e805f00ae) (w 0x1040048015004a 0x14000800f0096 0xfc004801708f6 0xf2001c04b0082)) (q (w 0xc0c3823b0b62 0x3c0028015007e 0xe020804b0002 0x41e081b707dd) (w 0xb3c00b40058012 0x401f800505a2 0xe0188002800b 0x5d4149844308e5))) (q (q (w 0xa9a00ac00902f2 0x29cc00a80e30252 0x3c00482690b4a 0x98c01540158002) (w 0x24126804d0a16 0x1eea00bc001001e 0x2f0200dc39b01aa 0x21a012c0870102)) (q (w 0x1fc130402b80aa 0xe600480870102 0x4a00bc0170005 0x2422e825302fa) (w 0x5c00a8001001e 0x207c01d40138006 0x74000800f07b2 0x273a00bc45d002a))))))) (q (q (q (q (q (q (w 0x19bc2ff839b0c3e 0xb40074037806e 0x4a4065402d8002 0x240f8802d004a) (w 0x1ccc01b8001001e 0x5422e801d0e72 0x19fa012c0130006 0x7402c801b002e)) (q (w 0x13a00bc45d002a 0xbbc036802905f2 0x5c01c80870056 0x3c00481f1005a) (w 0x9407080130002 0x11740018015003a 0xe543f986dc8013 0x188c2aa89cf094e))) (q (q (w 0x1af42f185e70f6a 0x742068001001e 0x1b8413c845d002a 0xc00a80090d9e) (w 0x16b4119800c8013 0x243a986d50e5a 0xc00a8001001e 0xc00a8013000a)) (q (w 0x1a3c538400188b2 0x160008ad08007 0x44d640098032 0x3e0008576801b) (w 0x1a82009c3af00bd 0x202200ac8a70546 0x5e09b86490af2 0x3414680050829)))) (q (q (q (w 0xc3a00dc5650e92 0x13dc5c188b504fe 0x8f4538402592fe 0xae14c83448053) (w 0x112a016c0011751 0x4441d740378002 0x27142e28b488073 0x112c22683b506d6)) (q (w 0x17c19c8111081a 0xb400c87470072 0x28c303403b8002 0x5841b586711692) (w 0x1d040de844d002e 0x44401680190076 0x17c19c86eb0e86 0x1d1c00d874d0072))) (q (q (w 0x5e3a48001001a 0x446b865d06d9 0x15c413281628073 0xdc01dc4e5111a) (w 0x66201ec111005a 0xc545a58493057e 0x5c42f488070c66 0x18b42dd86150c22)) (q (w 0x43404e807b138a 0x46408d87010f2a 0x112c22683b506d6 0xebc0c4801100be) (w 0x414a8111024a 0x1e0406b8014807f 0x1400c83010aae 0x113402f836b0f2a))))) (q (q (q (q (w 0x1e7401f803702de 0xf400082db0222 0xf600b801b001a 0x1ab440a80e10025) (w 0x13543ff40138266 0x10c117823d047e 0x1a3c02f80390076 0x4225847b0216)) (q (w 0x17a45d78734807f 0x106206809b0c2a 0x10c31c80a90e59 0xed402f879d0082) (w 0x4c225803f0216 0x45c16f82db007a 0x6c0068111002e 0x231c0c140138002))) (q (q (w 0x13942308438802f 0xe542ae403d8002 0x63a01fc001007a 0xbe41b784cd03b6) (w 0x57c05e8baf0892 0x106000816f00ba 0xb400c807d007d 0x1aaa022c74902de)) (q (w 0x13dc3f784df045e 0x201c3e5839509ca 0x55437f85ab06d6 0xce4016801900fa) (w 0x1d243a3804500be 0x28b401d8448808b 0x19743f781a90706 0x427282e109ee)))) (q (q (q (w 0x84c16c83168093 0x12c11780488097 0x640aa87a50bc2 0x6403e801b005a) (w 0x6c0098045005a 0x5427a4049801a 0x11241da884907e2 0x12c0868a6106d6)) (q (w 0x17c3ce80050032 0x201c2d4881d0046 0x5543d285e10b56 0x406340058002) (w 0x340248045000a 0x2712002c01b0026 0x409281890baa 0xfe0b7803e808b))) (q (q (w 0xf60b7835d0079 0xf601e804300bd 0x33c00bc0170e91 0x1e7415b80418082) (w 0x1740aa87a50bc2 0xadc2f080408097 0xbc500404180ba 0x33c20288ad0892)) (q (w 0x1e7402087a502a6 0x1b403e801909fe 0x40b7815f0096 0x106024879c805f) (w 0x10439a82b7002d 0x34017805f0086 0x12400d80050026 0xe4c1b58044800b)))))) (q (q (q (q (q (w 0x16a42d5881d100e 0xec34780288027 0x402380390896 0x1cec08881170d62) (w 0x17c53e8012802f 0x6403e803f02aa 0x343ac875f005a 0x4e00d8005002e)) (q (w 0x20741ec899500bd 0x4c01e81530b52 0x1d643af84f7002e 0x143a9801b001a) (w 0x92009c0050eb6 0x34015897f0006 0x1d6c009801b000a 0x2c00f4003800a))) (q (q (w 0xc400140058b1a 0x9d4176835a8007 0x1132005c00102de 0x422440138002) (w 0x6600089b0802f 0x49200dc0011365 0x4315401f8002 0xa60008062804b)) (q (w 0xc9a016c0010ab9 0x4029402f8002 0xc610b82448003 0x5201cc21707fd) (w 0x1cc4e74015842e 0xed400b403b881a 0xfe2048074807b 0x10619288050075)))) (q (q (q (w 0x1be2001c0030db9 0x6c001401f803e 0xa021c2d50007 0xc1400140458322) (w 0x1260958002808f 0xa025c1290005 0xbd4001404d824e 0x14e17b800280a3)) (q (w 0xa02ac2690005 0xa7c001405785d2 0x6600c800280b3 0xa021c0430b6d) (w 0x276c001405b8996 0x17e504800280bb 0xa030c37b0005 0xa9c00140398072))) (q (q (w 0x1961c0800280c7 0xa033c47f0005 0xddc001406988ca 0x1be0fa800280db) (w 0xa000c0010005 0xdac01e4003815a 0x1b841ee8798807b 0x7404d8831081a)) (q (w 0x7e00f863e80e3 0x1ce00784d70025 0x1cc01b827100a5 0x225c2688050806f) (w 0xdc00980470bb6 0x139402b85708027 0x4c3ca80379672 0x14745e94047851a))))) (q (q (q (q (w 0x24023819702b2 0x24342d4863101c2 0x2403e80130222 0xa401286f680a3) (w 0x1a8400a83330066 0x8bc3ad862908de 0x19403580090c8e 0x65c10f822103ba)) (q (w 0x5542d585c1008e 0x16c028801d006a 0x1340258049006e 0x4c088828d0012) (w 0x9401b86dc804b 0xda012c013051a 0x4c0128735051a 0x12a40b24013801a))) (q (q (w 0x17a012c9cf072a 0x8c0094029808a 0x17403780208047 0x2712009c0130032) (w 0x181c30a8b4b007a 0xd615e8c388067 0x1ec01a8a030141 0x2fdc0aa80db022a)) (q (w 0x4401985e90b5e 0x13d43ca86bf0042 0x1c042f9879d0eee 0xa400c875b0f12) (w 0x4c011800d0012 0xe5401783b08023 0x4e5a58a5506d6 0x16bc0028bf90029)))) (q (q (q (w 0x1ddc3ca80130c0e 0x243c485f30eb6 0x1b740088023001a 0x2fdc40f83d8800b) (w 0x1600d80048023 0x60400784c7052d 0x3c401c400f800a 0x1a4000800b00de)) (q (w 0x3c0028009001a 0x4e03e88588017 0x1a843bb80a50f29 0xc36e85f30f02) (w 0x18a001c0050012 0x2fdc0aa80cf0222 0x2403e80050012 0x341be8002802b))) (q (q (w 0x1e52001c0050036 0x1e74350877703de 0x3400186dd0012 0x1b82001c00b0036) (w 0x139436586d50082 0x233c3d788808017 0x1b742f9810d0f2a 0x7ec15980968033)) (q (w 0x2f1c5a986d902e2 0x6407088cf032a 0x17cc38086d70f12 0x2400286dd0eb6) (w 0x407380c48033 0x1541a982cd00ce 0x6e00780050006 0x5a010c005039d)))))))) (q (q (q (q (w 0x5bc010833306de 0x7200bc003000a 0x1cd400680170032 0x1d7c0088758802f) (w 0x4c01385528023 0xadc206804f0206 0x1f405983370f32 0x3845fb85a90f6a)) (q (w 0x1b6401f83f48027 0x4c0cb833901ea 0x1c41da802d072e 0x2fdc2d4881d0c62) (w 0x74070800900fa 0x7407080090022 0x3400d80171346 0x16b40f086d88023))) (q (q (w 0x7400480e10022 0x3400d80171346 0x1b3c13c800a8023 0x268c00e84f70022) (w 0x82a005c01b002e 0xec3db861f072a 0x8d40d4866e8023 0x92009c009045e)) (q (w 0x10c31385b303f2 0xafc15e80130142 0x2427282e10022 0x1cbc37384f7000a) (w 0x1ce441887330672 0x2c36587270e5a 0x6c00689a3003a 0x1a4003400b802e)))) (q (q (q (w 0x7c03683c3058a 0x6c00580670002 0x60018005001a 0x1394015803105f5) (w 0xa8c002800909ee 0x1cd2003c00d0006 0x17400680070032 0x4002837d003a)) (q (w 0x1ffc3ad4007801e 0x18402c82f9019e 0x24410f81dd0326 0x294c00a85ab0b82) (w 0x1b740048647000a 0x44e480030546 0xe 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h56 h59 h61 h79 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2553222 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1093 18),(R Z2220 u123 123),Z3683⟩,⟨Z332,(R u18 Z1306 18),(R u98 (R u82 Z2577 82) 98),(R Z3914 u56 56)⟩,⟨Z598,Z1514,(R u127 Z2850 127),(R Z4009 u56 56)⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3325,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),Z2254,Z3760⟩,⟨Z405,Z1369,Z2643,(R Z3936 u56 56)⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1669 1) 34),Z2946,Z4031⟩,⟨Z950,Z2053,Z3449,Z950⟩⟩,⟨⟨Z194,Z1224,(R u109 Z2313 109),Z3830⟩,⟨(R u65 Z452 65),Z1413,Z2696,Z3958⟩,⟨Z705,Z1782,(R u126 Z3003 126),Z4056⟩,⟨(R u18 Z983 18),Z2093,Z3540,(R u18 Z983 18)⟩⟩,⟨⟨Z244,Z1267,(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨Z531,(R u61 Z1467 61),(R (R u117 Z2751 117) u125 125),(R Z3979 u79 79)⟩,⟨Z821,(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),Z4081⟩,⟨Z1037,(R u98 Z2151 98),Z3614,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2224,Z3697⟩,⟨(R Z377 u16 16),(R u82 Z1322 82),Z2594,(R Z3919 u79 79)⟩,⟨Z614,(R u126 Z1536 126),Z2904,Z4013⟩,⟨(R u82 Z909 82),(R u39 Z1959 39),Z3335,(R Z4145 u56 56)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1179 u95 95),Z2258,Z3765⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),(R Z2670 u56 56),Z3941⟩,⟨(R u109 Z663 109),(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z960,Z2057,Z3463,Z960⟩⟩,⟨⟨(R u1 Z207 1),(R Z1232 u96 96),(R (R (R u109 Z2323 109) u110 110) u125 125),Z3854⟩,⟨Z498,Z1428,(R u117 Z2729 117),(R Z3963 u79 79)⟩,⟨(R Z721 u110 110),(R (R Z1798 u97 97) u103 103),Z3071,(R Z4061 u56 56)⟩,⟨(R u82 Z998 82),(R u109 Z2102 109),Z3561,(R u82 Z998 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1274,Z2466,Z3898⟩,⟨Z547,Z1481,(R u117 Z2783 117),Z3984⟩,⟨Z830,Z1850,(R u126 Z3221 126),(R Z4095 u56 56)⟩,⟨Z1057,(R Z2166 u110 110),Z3619,Z1057⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),Z2233,Z3721⟩,⟨Z393,(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z618,Z1617,(R Z2910 u128 128),(R Z4019 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3355,Z4149⟩⟩,⟨⟨(R Z165 u2 2),Z1184,Z2265,Z3787⟩,⟨(R u65 Z434 65),Z1394,Z2680,(R Z3946 u96 96)⟩,⟨Z677,(R u98 Z1742 98),Z2968,Z4043⟩,⟨Z964,(R Z2061 u103 103),Z3488,Z964⟩⟩,⟨⟨(R u65 Z226 65),Z1236,(R (R u109 Z2328 109) u125 125),Z3862⟩,⟨Z513,Z1440,(R u117 Z2736 117),(R Z3967 u79 79)⟩,⟨(R (R Z746 u16 16) u47 47),(R u34 Z1812 34),(R (R Z3093 u59 59) u64 64),(R Z4068 u96 96)⟩,⟨(R u82 Z1008 82),(R Z2114 u97 97),Z3578,(R u82 Z1008 82)⟩⟩,⟨⟨(R u39 Z309 39),Z1285,Z2488,Z3902⟩,⟨(R Z560 u79 79),(R (R Z1496 u95 95) u125 125),(R u126 Z2794 126),(R Z3988 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1887 109),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4116⟩,⟨(R u117 Z1064 117),(R (R Z2191 u47 47) u59 59),Z3635,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1150 u31 31),Z2247,Z3745⟩,⟨Z401,(R (R Z1363 u31 31) u59 59),Z2633,Z3929⟩,⟨Z630,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2919 61),Z4026⟩,⟨Z938,(R u39 Z2016 39),Z3434,Z4156⟩⟩,⟨⟨Z176,Z1212,Z2269,Z3793⟩,⟨(R u65 Z446 65),Z1404,Z2691,Z3953⟩,⟨Z691,(R u39 Z1763 39),Z2995,Z4048⟩,⟨(R u18 Z972 18),Z2068,Z3496,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1260,(R u127 (R u109 Z2411 109) 127),Z3868⟩,⟨Z522,(R u61 Z1456 61),(R u117 Z2745 117),(R Z3974 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),Z3112,(R Z4073 u96 96)⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),Z3585,(R u82 Z1012 82)⟩⟩,⟨⟨Z317,(R u18 Z1297 18),Z2541,Z3909⟩,⟨(R Z590 u16 16),Z1500,(R u127 Z2837 127),Z4000⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z3317,Z4121⟩,⟨Z1076,Z2198,Z3642,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),(R Z2221 u123 123),Z3684⟩,⟨(R (R Z348 u79 79) u103 103),Z1311,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨Z606,(R Z1525 u62 62),Z2897,(R Z4010 u56 56)⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3327,Z4138⟩⟩,⟨⟨(R u65 Z117 65),Z1167,Z2255,Z3762⟩,⟨Z406,Z1370,(R Z2645 u123 123),Z3937⟩,⟨Z652,(R u34 Z1723 34),Z2947,Z4032⟩,⟨Z951,Z2054,Z3452,Z951⟩⟩,⟨⟨(R u1 Z199 1),Z1227,(R u109 Z2315 109),Z3847⟩,⟨Z471,Z1418,Z2697,Z3959⟩,⟨Z709,Z1792,(R u126 Z3004 126),Z4057⟩,⟨(R u18 Z984 18),Z2094,Z3542,(R u18 Z984 18)⟩⟩,⟨⟨Z282,Z1268,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3895⟩,⟨Z541,(R Z1468 u31 31),(R (R u117 Z2752 117) u125 125),Z3981⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4085⟩,⟨Z1051,(R u98 Z2157 98),Z3616,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1114 82),Z2228,Z3706⟩,⟨(R Z378 u16 16),(R u82 Z1323 82),Z2604,Z3920⟩,⟨Z615,(R u126 Z1545 126),(R Z2906 u128 128),Z4014⟩,⟨(R u82 Z910 82),(R u39 Z1965 39),Z3337,(R Z4146 u56 56)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1180 u95 95),Z2259,Z3771⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R Z2673 u56 56),Z3942⟩,⟨(R u109 Z664 109),(R u98 Z1737 98),(R (R Z2961 u123 123) u125 125),Z4039⟩,⟨Z961,(R Z2058 u103 103),Z3464,Z961⟩⟩,⟨⟨(R u1 Z211 1),(R Z1233 u96 96),(R (R (R u109 Z2325 109) u110 110) u125 125),Z3858⟩,⟨(R Z509 u66 66),Z1429,(R u117 Z2730 117),(R Z3964 u79 79)⟩,⟨(R Z722 u110 110),Z1799,Z3086,Z4062⟩,⟨(R u82 Z999 82),(R u109 Z2103 109),Z3563,(R u82 Z999 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1277,(R (R Z2482 u110 110) u128 128),Z3899⟩,⟨Z548,Z1490,(R u126 (R u117 Z2787 117) 126),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4097⟩,⟨(R u117 Z1058 117),Z2170,Z3620,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1121 82),Z2235,Z3722⟩,⟨Z394,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨Z619,(R (R Z1628 u31 31) u64 64),(R Z2911 u128 128),Z4020⟩,⟨Z917,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3359,Z4150⟩⟩,⟨⟨Z172,Z1187,Z2266,Z3789⟩,⟨(R u65 Z440 65),Z1395,Z2681,Z3947⟩,⟨Z680,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2990 u62 62),Z4044⟩,⟨Z966,(R Z2062 u103 103),Z3489,Z966⟩⟩,⟨⟨(R u65 Z227 65),Z1247,Z2342,Z3863⟩,⟨Z517,(R Z1446 u96 96),(R u117 Z2738 117),(R Z3970 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1813 34),(R (R Z3094 u59 59) u64 64),(R Z4070 u96 96)⟩,⟨(R u82 Z1009 82),Z2117,Z3579,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1286,(R Z2513 u53 53),(R Z3903 u96 96)⟩,⟨(R Z564 u79 79),(R (R Z1497 u95 95) u125 125),Z2795,Z3991⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1888 117),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4117⟩,⟨(R u117 Z1065 117),(R (R Z2193 u47 47) u59 59),Z3637,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1151 u31 31) u55 55),Z2250,Z3747⟩,⟨Z402,(R (R Z1364 u31 31) u59 59),Z2636,Z3931⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),Z2922,Z4027⟩,⟨Z940,(R u39 Z2020 39),Z3437,(R Z4162 u56 56)⟩⟩,⟨⟨Z184,Z1214,Z2270,Z3794⟩,⟨(R u65 Z447 65),Z1406,Z2692,Z3954⟩,⟨(R Z695 u16 16),(R u39 Z1764 39),(R u126 Z2997 126),(R Z4050 u96 96)⟩,⟨(R u18 Z974 18),Z2080,Z3505,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1262,(R u127 Z2414 127),Z3870⟩,⟨Z525,(R u61 Z1457 61),(R (R u117 Z2747 117) u125 125),(R Z3975 u79 79)⟩,⟨Z814,(R u98 Z1828 98),Z3117,(R (R Z4075 u56 56) u96 96)⟩,⟨Z1021,(R u34 Z2135 34),Z3591,Z1021⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3910⟩,⟨Z595,Z1501,(R u127 Z2841 127),Z4002⟩,⟨(R u18 Z891 18),(R u34 Z1923 34),Z3318,Z4122⟩,⟨(R u18 Z1077 18),Z2214,Z3661,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R Z2222 u123 123),Z3686⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨Z610,(R u126 Z1533 126),Z2898,Z4011⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3328,Z4139⟩⟩,⟨⟨(R u65 Z125 65),(R Z1176 u95 95),Z2256,Z3763⟩,⟨(R u1 Z411 1),Z1375,(R Z2646 u123 123),Z3938⟩,⟨(R u109 Z653 109),(R u34 (R Z1729 u2 2) 34),Z2948,Z4034⟩,⟨Z952,Z2055,Z3460,Z952⟩⟩,⟨⟨(R u1 Z200 1),(R Z1229 u96 96),(R u109 Z2317 109),Z3848⟩,⟨Z486,Z1423,Z2699,(R Z3961 u79 79)⟩,⟨(R Z719 u110 110),(R (R Z1794 u97 97) u103 103),(R u126 Z3010 126),Z4058⟩,⟨(R u18 Z985 18),(R u109 Z2096 109),Z3543,(R u18 Z985 18)⟩⟩,⟨⟨Z287,Z1271,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3896⟩,⟨Z542,Z1478,(R u126 (R u117 Z2781 117) 126),Z3982⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1840 98),(R u63 (R u61 Z3137 61) 63),Z4088⟩,⟨Z1052,(R u98 Z2158 98),Z3617,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1115 82),Z2229,Z3716⟩,⟨Z388,(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨Z616,(R u126 Z1546 126),(R Z2907 u128 128),Z4017⟩,⟨(R u82 Z912 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3339,Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R Z1181 u95 95),Z2261,Z3774⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2678,Z3944⟩,⟨(R Z665 u79 79),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨Z962,(R Z2059 u103 103),Z3465,Z962⟩⟩,⟨⟨(R u1 Z212 1),(R Z1234 u96 96),(R (R (R u109 Z2326 109) u110 110) u125 125),Z3860⟩,⟨(R Z510 u66 66),Z1430,(R u117 Z2732 117),(R Z3965 u79 79)⟩,⟨(R Z723 u110 110),(R u34 Z1800 34),Z3091,Z4063⟩,⟨(R u82 Z1000 82),Z2106,Z3572,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,Z1280,(R (R Z2484 u110 110) u128 128),Z3900⟩,⟨Z554,(R Z1494 u95 95),(R u126 (R u117 Z2788 117) 126),Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1877 u45 45) u53 53),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4099⟩,⟨(R u117 Z1059 117),Z2174,Z3632,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1126,Z2240,Z3724⟩,⟨Z395,Z1341,Z2624,(R Z3925 u96 96)⟩,⟨Z620,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2912,Z4023⟩,⟨Z922,Z2011,Z3395,(R Z4154 u56 56)⟩⟩,⟨⟨Z173,Z1190,Z2267,Z3791⟩,⟨(R u65 Z441 65),Z1400,Z2682,Z3950⟩,⟨Z681,Z1746,(R u126 Z2992 126),(R Z4046 u56 56)⟩,⟨Z967,Z2064,Z3493,Z967⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2344,Z3864⟩,⟨Z518,Z1447,(R u117 Z2739 117),(R Z3972 u79 79)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1814 34),(R (R Z3096 u59 59) u64 64),(R Z4071 u96 96)⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3581,(R u82 Z1010 82)⟩⟩,⟨⟨Z314,Z1288,(R u117 Z2525 117),Z3904⟩,⟨Z565,(R Z1498 u125 125),(R u126 Z2799 126),Z3995⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u109 Z1898 109) 117),(R u127 Z3260 127),Z4118⟩,⟨(R u117 Z1069 117),(R (R Z2195 u47 47) u59 59),Z3639,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1153 u31 31) u55 55),Z2252,Z3756⟩,⟨Z403,(R (R Z1366 u31 31) u59 59),(R Z2641 u123 123),Z3933⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z4028⟩,⟨Z948,Z2051,Z3439,(R Z4163 u56 56)⟩⟩,⟨⟨Z185,Z1215,Z2271,Z3799⟩,⟨(R u65 Z449 65),Z1407,Z2693,Z3955⟩,⟨Z700,Z1770,(R u126 Z2998 126),Z4051⟩,⟨(R u18 Z981 18),(R Z2089 u45 45),Z3536,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1264,(R u127 (R u109 Z2420 109) 127),Z3872⟩,⟨Z529,(R u61 Z1465 61),(R (R u117 Z2748 117) u125 125),(R (R Z3977 u56 56) u79 79)⟩,⟨Z816,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),(R Z4076 u96 96)⟩,⟨Z1023,(R u34 Z2137 34),Z3602,Z1023⟩⟩,⟨⟨(R u39 Z320 39),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨Z596,Z1503,(R u127 (R u117 Z2843 117) 127),Z4003⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3321,Z4134⟩,⟨(R u18 Z1081 18),(R Z2217 u123 123),Z3670,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1109 82),Z2223,Z3688⟩,⟨Z353,(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨Z612,(R u126 Z1535 126),Z2901,Z4012⟩,⟨(R u82 Z907 82),(R Z1955 u110 110),Z3333,Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R Z1177 u95 95),Z2257,Z3764⟩,⟨(R u1 Z414 1),Z1381,Z2647,(R Z3940 u79 79)⟩,⟨(R u109 Z654 109),(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨Z953,Z2056,Z3462,Z953⟩⟩,⟨⟨(R u1 Z205 1),(R Z1230 u96 96),(R u109 Z2320 109),Z3849⟩,⟨Z497,Z1424,(R u117 Z2727 117),(R Z3962 u79 79)⟩,⟨(R Z720 u110 110),(R (R Z1795 u97 97) u103 103),Z3015,Z4059⟩,⟨(R u82 Z997 82),(R u109 Z2097 109),Z3559,(R u82 Z997 82)⟩⟩,⟨⟨Z288,Z1273,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3897 u79 79)⟩,⟨Z546,Z1479,(R u117 Z2782 117),Z3983⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1841 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4091⟩,⟨(R u117 Z1053 117),(R u98 Z2163 98),Z3618,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1119 82),Z2230,Z3719⟩,⟨Z391,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨Z617,(R Z1547 u96 96),(R Z2909 u128 128),Z4018⟩,⟨(R u82 Z914 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3341,Z4148⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2262,Z3784⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2679,Z3945⟩,⟨Z671,(R u98 Z1740 98),Z2965,Z4042⟩,⟨Z963,(R Z2060 u103 103),Z3467,Z963⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3861⟩,⟨Z512,Z1436,(R u117 Z2733 117),(R (R Z3966 u79 79) u96 96)⟩,⟨Z735,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),(R Z4065 u96 96)⟩,⟨(R u82 Z1007 82),(R u109 Z2109 109),Z3575,(R u82 Z1007 82)⟩⟩,⟨⟨Z308,Z1282,(R (R Z2485 u110 110) u128 128),Z3901⟩,⟨Z558,(R (R Z1495 u95 95) u125 125),(R u126 Z2793 126),(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 (R u109 Z1886 109) 117),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4115⟩,⟨Z1063,Z2179,Z3633,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1129,Z2242,Z3726⟩,⟨Z400,Z1349,Z2630,Z3926⟩,⟨Z621,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2918 61),Z4025⟩,⟨Z935,(R u39 Z2013 39),Z3397,Z4155⟩⟩,⟨⟨Z174,Z1211,Z2268,Z3792⟩,⟨(R u65 Z443 65),Z1401,Z2690,Z3952⟩,⟨Z690,(R u39 Z1751 39),Z2994,Z4047⟩,⟨Z970,Z2067,Z3495,Z970⟩⟩,⟨⟨(R u65 Z232 65),Z1251,(R (R Z2354 u45 45) u62 62),Z3866⟩,⟨Z519,(R u61 Z1454 61),(R u117 Z2742 117),(R Z3973 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1826 98),Z3111,(R Z4072 u96 96)⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3582,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1290 18),(R Z2538 u97 97),Z3907⟩,⟨(R Z588 u16 16),(R (R Z1499 u95 95) u125 125),(R u127 (R u117 Z2834 117) 127),Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4120 u56 56)⟩,⟨Z1070,(R (R Z2196 u47 47) u59 59),Z3641,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1154 u31 31) u55 55),Z2253,Z3758⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),(R Z2642 u123 123),Z3934⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),(R Z4030 u56 56)⟩,⟨Z949,Z2052,Z3445,Z4165⟩⟩,⟨⟨Z187,Z1218,Z2275,Z3823⟩,⟨(R u65 Z450 65),Z1412,Z2695,(R Z3957 u56 56)⟩,⟨Z703,Z1781,Z3001,Z4054⟩,⟨(R u18 Z982 18),(R u109 Z2091 109),Z3539,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2435,Z3875⟩,⟨Z530,(R u61 Z1466 61),(R (R u117 Z2750 117) u125 125),(R Z3978 u79 79)⟩,⟨Z818,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),(R Z4077 u96 96)⟩,⟨Z1025,(R u98 Z2145 98),Z3613,Z1025⟩⟩,⟨⟨Z329,(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z597,Z1512,(R u127 (R u117 Z2847 117) 127),Z4006⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3324,Z4135⟩,⟨(R u18 Z1087 18),(R Z2219 u123 123),Z3680,(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

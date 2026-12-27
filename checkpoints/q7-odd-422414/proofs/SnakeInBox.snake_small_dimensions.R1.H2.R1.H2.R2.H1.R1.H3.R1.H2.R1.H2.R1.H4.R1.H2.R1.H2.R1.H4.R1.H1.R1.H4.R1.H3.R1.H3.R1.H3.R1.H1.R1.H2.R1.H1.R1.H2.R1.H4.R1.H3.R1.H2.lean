import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2518805 : Store4 := (node (node (node (node (node (lf 90119) (lf 7583703057) (lf 50033349713947) (lf 3440993)) (node (lf 1269911) (lf 811075) (lf 15436906723) (lf 15369109520)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 62129722499121) (lf 117659421818926)) (node (lf 126455515512999) (lf 6107603027) (lf 3244331) (lf 128658296356966))) (node (node (lf 5033287691) (lf 12685058227) (lf 53332555816989) (lf 3260777)) (node (lf 152837887811590) (lf 47834057990151) (lf 1612345848116068390) (lf 1876120)) (node (lf 720663361889681550) (lf 52232238784583) (lf 25502253148) (lf 15436529766)) (node (lf 90067113590792198824411146) (lf 16443482325) (lf 3522875) (lf 90067113590792198824411146))) (node (node (lf 43433863536651) (lf 1414163272302936090) (lf 123709890863261) (lf 3359091)) (node (lf 972865490711134344) (lf 7047094345) (lf 132506789159081) (lf 126454307012636)) (node (lf 88521357631641) (lf 62127843434573) (lf 3482023) (lf 117661569302606)) (node (lf 3288702989) (lf 118211661586583) (lf 3211591) (lf 3288702989))) (node (node (lf 82209907429036952849072136) (lf 499757) (lf 53332555735073) (lf 3383707)) (node (lf 120409073885339) (lf 50033081278475) (lf 129758144315562) (lf 131951999451166)) (node (lf 1417385) (lf 114912858316945) (lf 3490079) (lf 14630559834)) (node (lf 1360113478899417102) (lf 123709622509781) (lf 3277139) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 12765570287405265141786) (lf 3162467)) (node (lf 1728667) (lf 827477) (lf 860261) (lf 10470227996)) (node (lf 18144022454295) (lf 14832738507) (lf 1657386792259289136) (lf 15369355310)) (node (lf 11342766217) (lf 14430150867) (lf 3408175) (lf 11342766217))) (node (node (lf 95118293082253) (lf 12282380454) (lf 6510321749) (lf 3457387)) (node (lf 100615985504407) (lf 98531217821732469624815622) (lf 127558852821190) (lf 86871887822876)) (node (lf 87421510402190) (lf 12322848423588720590862) (lf 3129438) (lf 117660227125306)) (node (lf 129204361732267) (lf 52232775721043) (lf 3440961) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 6510338135) (lf 3375481)) (node (lf 50029859676187) (lf 14564270279) (lf 59930565173323) (lf 95668115193886)) (node (lf 123705863954585) (lf 53331750412305) (lf 3293449) (lf 15369617486)) (node (lf 12684992683) (lf 972895731106496662) (lf 3244363) (lf 12684992683))) (node (node (lf 114908697059465) (lf 103916332548268) (lf 12986944728738332016672) (lf 3506559)) (node (lf 14698373275) (lf 99740291233316286277107722) (lf 7584194667) (lf 13825064995)) (node (lf 1876141) (lf 132506252353743) (lf 3293473) (lf 131956025983066)) (node (lf 96218744414351) (lf 119311441666201) (lf 3424599) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 132503030800529) (lf 990912328639266970) (lf 3342691)) (node (lf 10537345173) (lf 1876169) (lf 1941733) (lf 1491096)) (node (lf 17044242358287) (lf 15906513101) (lf 24831082578) (lf 12483739706)) (node (lf 1044931881915957384) (lf 1744981) (lf 3162419) (lf 1044931881915957384))) (node (node (lf 1171471) (lf 100617260679318) (lf 6241755165) (lf 3285391)) (node (lf 14429708439) (lf 127008023109831) (lf 1908841) (lf 102265050841116)) (node (lf 2214846481) (lf 113813078204559) (lf 3187075) (lf 15369453626)) (node (lf 128654538801323) (lf 52232641470535) (lf 3547567) (lf 128654538801323))) (node (node (lf 113811198828687) (lf 102816283967642) (lf 6376087631) (lf 3219847)) (node (lf 50031738740763) (lf 15638077641) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 123705863938193) (lf 62128917192777) (lf 3277079) (lf 119861129461846)) (node (lf 15906250925) (lf 53332287348821) (lf 3457359) (lf 15906250925))) (node (node (lf 7674638247921714299016) (lf 499761) (lf 15101304993) (lf 86871082516496)) (node (lf 85837127663781805736280076) (lf 129207314800843) (lf 7584194605) (lf 1876003)) (node (lf 56628003266567) (lf 123709085556881) (lf 3227941) (lf 128657893703776)) (node (lf 96218677297294) (lf 1008925627905638552) (lf 3391835) (lf 96218677297294)))) (node (node (node (lf 109962438246537) (lf 102816619602099) (lf 1810525) (lf 3457383)) (node (lf 117108525703317) (lf 1630279) (lf 57731273482279) (lf 14362542166)) (node (lf 10551960965571011592206) (lf 8707854109071898132620) (lf 16443539636) (lf 14631223386)) (node (lf 32438747488267) (lf 14564368595) (lf 3359035) (lf 32438747488267))) (node (node (lf 43432789811215) (lf 33539064422427) (lf 123709890977949) (lf 3457393)) (node (lf 720660063086346376) (lf 5436416071) (lf 7584161865) (lf 119857237147676)) (node (lf 53328528777233) (lf 114363102445710) (lf 3293443) (lf 14362001475)) (node (lf 4094009387) (lf 12617996333166656798742) (lf 3260741) (lf 4094009387))) (node (node (lf 927837191354318991) (lf 499771) (lf 6375989279) (lf 3441021)) (node (lf 102815008792731) (lf 1663051) (lf 129207851638955) (lf 10604027934)) (node (lf 352291) (lf 101553901283135817486237712) (lf 3490077) (lf 126458199326806)) (node (lf 1433647) (lf 5973401673) (lf 3244369) (lf 1433647))) (node (node (lf 1237141) (lf 175925887369248) (lf 1013430876934635680) (lf 113259361976336)) (node (lf 121506572181645) (lf 1679437) (lf 1067481769849749676) (lf 12215238702)) (node (lf 127005338443943) (lf 132506252353681) (lf 3162407) (lf 15704342629)) (node (lf 7583703087) (lf 1794139) (lf 3293533) (lf 7583703087))))) (node (node (node (node (lf 1161964990027087878) (lf 11216124826914795126800) (lf 12765570287955625001034) (lf 3490145)) (node (lf 1466519) (lf 630857) (lf 15705342179) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 1657386792527921232) (lf 119858445107246)) (node (lf 126456052383911) (lf 6107619411) (lf 3309867) (lf 131956831289446))) (node (node (lf 2885902347) (lf 12685058197) (lf 6241869909) (lf 3309929)) (node (lf 10671562903) (lf 56630151012359) (lf 1612345298024710182) (lf 15436284006)) (node (lf 87971601793174) (lf 44535523106831) (lf 25502253116) (lf 15704965226)) (node (lf 90068884478223274941366282) (lf 14832803989) (lf 3350935) (lf 90068884478223274941366282))) (node (node (lf 25840603750407) (lf 1414162721943142426) (lf 995415378645057692) (lf 3391859)) (node (lf 972865490711117960) (lf 7047159881) (lf 1049465172316979368) (lf 128653330300956)) (node (lf 88521357631633) (lf 53331750412361) (lf 3514795) (lf 119860592590926)) (node (lf 7315267629) (lf 118761685926086) (lf 3293511) (lf 7315267629))) (node (node (lf 79724190736521) (lf 499741) (lf 12986944728738600517712) (lf 3408255)) (node (lf 12550660251) (lf 58829979607051) (lf 1062978719843958954) (lf 11677319203)) (node (lf 1482921) (lf 123709085573321) (lf 3522847) (lf 15369715802)) (node (lf 1360113478899384334) (lf 119311441764505) (lf 3293523) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 132503030849705) (lf 121510733439179) (lf 3228003)) (node (lf 1728691) (lf 11953940565911115726914) (lf 893029) (lf 10604445726)) (node (lf 18144022454287) (lf 15906480331) (lf 16175177937) (lf 126455514972206)) (node (lf 15637749927) (lf 14698586323) (lf 3457327) (lf 15637749927))) (node (node (lf 112710479126669) (lf 12282380438) (lf 6510321741) (lf 3539307)) (node (lf 118208171548823) (lf 118211393167559) (lf 127558852821158) (lf 10469269532)) (node (lf 1318945) (lf 12322848423038629232654) (lf 1974497) (lf 119859250413626)) (node (lf 129205167038635) (lf 48934106587207) (lf 3473729) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 103366643826858) (lf 6510338127) (lf 3424633)) (node (lf 50031738724379) (lf 15638012103) (lf 59930565173291) (lf 12215107614)) (node (lf 123705863954577) (lf 62127843434513) (lf 3490065) (lf 126457662455886)) (node (lf 15906218155) (lf 118761685827734) (lf 3293515) (lf 15906218155))) (node (node (lf 114908697043081) (lf 103916332548252) (lf 123709890961617) (lf 3539327)) (node (lf 981886983952629915) (lf 120410416455883) (lf 7315742797) (lf 14362001443)) (node (lf 1876149) (lf 123709085573265) (lf 3326241) (lf 15033213024)) (node (lf 96768768688294) (lf 123709622493337) (lf 3490135) (lf 96768768688294)))) (node (node (node (lf 145140366778374) (lf 1080961229026328744) (lf 120960977617050) (lf 3359079)) (node (lf 12147957909) (lf 1745101) (lf 2007269) (lf 12483493946)) (node (lf 10551960966121102983190) (lf 14027432077) (lf 24831082546) (lf 1491011)) (node (lf 1400875) (lf 6241820755) (lf 3277107) (lf 1400875))) (node (node (lf 17043571204107) (lf 1531963) (lf 105180088500219139439820828) (lf 3375473)) (node (lf 14429905047) (lf 117661570236615) (lf 7584161895) (lf 10469531676)) (node (lf 53328528793617) (lf 114363102478534) (lf 3195139) (lf 126456320278586)) (node (lf 128655344107691) (lf 47834326425623) (lf 3178821) (lf 128655344107691))) (node (node (lf 95668115996815) (lf 1548349) (lf 6376087583) (lf 3375485)) (node (lf 10404368998033204142090) (lf 14027399305) (lf 1630362445917470762) (lf 117658348077086)) (node (lf 123705863905425) (lf 53331750363153) (lf 3293463) (lf 123159664394326)) (node (lf 12684992653) (lf 5973401685) (lf 3490127) (lf 12684992653))) (node (node (lf 7674638256168252850316) (lf 499745) (lf 15101272273) (lf 95667175669776)) (node (lf 103914386186389) (lf 119860593524939) (lf 110016382146554406048989228) (lf 15435874339)) (node (lf 1324083581831888902) (lf 132505178579089) (lf 3260709) (lf 131956428636256)) (node (lf 1450033) (lf 977398781112287384) (lf 3440987) (lf 1450033)))) (node (node (node (lf 109962438312073) (lf 12282405043) (lf 53332555817045) (lf 3539303)) (node (lf 1237015) (lf 47834058006599) (lf 56631493189671) (lf 14630977626)) (node (lf 88521357615255) (lf 1695823) (lf 860249) (lf 15033876576)) (node (lf 58827831894059) (lf 14832804051) (lf 3391803) (lf 58827831894059))) (node (node (lf 43433863553039) (lf 32439015923739) (lf 121510733455517) (lf 3482023)) (node (lf 7969714099905612644488) (lf 5973286983) (lf 13282160193960349040712) (lf 123155772080156)) (node (lf 6509830173) (lf 113813011087502) (lf 3326211) (lf 14630469699)) (node (lf 3020251149) (lf 12617996332616565440534) (lf 3293509) (lf 3020251149))) (node (node (lf 1187857) (lf 4094124077) (lf 1843297) (lf 3473789)) (node (lf 120407194837147) (lf 50033081294923) (lf 129758144512202) (lf 15369224222)) (node (lf 417827) (lf 101553901350691461164236816) (lf 3522845) (lf 128657222615126)) (node (lf 26941189349391) (lf 6510288981) (lf 3260753) (lf 26941189349391))) (node (node (lf 1269909) (lf 581699) (lf 1859683) (lf 117657408552976)) (node (lf 121508719730829) (lf 5436448843) (lf 1080994217999302828) (lf 102266258800686)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 3211559) (lf 15705350250)) (node (lf 62125695688721) (lf 51133398278219) (lf 3318163) (lf 62125695688721))))) (node (node (node (node (lf 2617319431) (lf 97318524526737) (lf 12765570287955625000986) (lf 3514795)) (node (lf 1728663) (lf 696393) (lf 1876069) (lf 128652524994576)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 1657386792527921200) (lf 123156980039726)) (node (lf 126456052433063) (lf 12470404365078758056002) (lf 3326251) (lf 131957099724906))) (node (node (lf 5033385995) (lf 1098981675319574676) (lf 6241869901) (lf 3359083)) (node (lf 12282175639) (lf 98530627489893313900199942) (lf 128108608413863) (lf 15704719466)) (node (lf 87971601793166) (lf 12322848423588720623686) (lf 25502122044) (lf 16107618416)) (node (lf 90068884532266470469812234) (lf 9003002018649834406036) (lf 3375425) (lf 90068884532266470469812234))) (node (node (lf 43432789794823) (lf 103916399648939) (lf 1008927826794610844) (lf 3424627)) (node (lf 1269787) (lf 5973286921) (lf 1080992018976014504) (lf 131951865233436)) (node (lf 123705863954589) (lf 62127843434569) (lf 3547567) (lf 123159127523406)) (node (lf 7315365933) (lf 972895731106496662) (lf 3342663) (lf 7315365933))) (node (node (lf 97316511015053) (lf 103916399665309) (lf 12986944728738600517664) (lf 3441023)) (node (lf 14698143899) (lf 99739700883462732043010058) (lf 129207784521898) (lf 1490979)) (node (lf 1876137) (lf 132505178595529) (lf 3178785) (lf 126458467762266)) (node (lf 1360112928808026126) (lf 123709622509769) (lf 3359063) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 121510733373595) (lf 3260771)) (node (lf 945853788618670228) (lf 1679561) (lf 1876195) (lf 1245219)) (node (lf 52229017165851) (lf 13758980237) (lf 16175145169) (lf 128654538260526)) (node (lf 11879653513) (lf 14698602707) (lf 3522863) (lf 11879653513))) (node (node (lf 112161729937549) (lf 100617260679318) (lf 6510321693) (lf 3244397)) (node (lf 118209782161559) (lf 127007486189767) (lf 127558852591782) (lf 95667980976156)) (node (lf 2214846493) (lf 114912858300615) (lf 1966304) (lf 123157785346106)) (node (lf 129205167055019) (lf 48934106587159) (lf 3506497) (lf 129205167055019))) (node (node (lf 113810124972175) (lf 103366643826842) (lf 6510338079) (lf 3449251)) (node (lf 32437673615371) (lf 13490512009) (lf 59930564976683) (lf 102265185058846)) (node (lf 88521223381137) (lf 62128917192781) (lf 3277077) (lf 128656685744206)) (node (lf 12685025453) (lf 118211594469526) (lf 3342667) (lf 12685025453))) (node (node (lf 114910844559497) (lf 103916332482716) (lf 15101305049) (lf 10201726992)) (node (lf 1286173) (lf 129206509478091) (lf 7315742765) (lf 14630469667)) (node (lf 125356406571176) (lf 132505178595473) (lf 3178789) (lf 15369764960)) (node (lf 96768768688270) (lf 123709622395033) (lf 3342681) (lf 96768768688270)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 120960977551514) (lf 3408231)) (node (lf 14295441557) (lf 1876181) (lf 1892455) (lf 1245251)) (node (lf 10551960966121102983182) (lf 15906611405) (lf 24830951474) (lf 13825917006)) (node (lf 58827026571307) (lf 6241853525) (lf 3309875) (lf 58827026571307))) (node (node (lf 43431850270727) (lf 33539064487979) (lf 123709890978005) (lf 3408241)) (node (lf 118209782210711) (lf 126457663258823) (lf 62129454243913) (lf 113260167282716)) (node (lf 6509830175) (lf 936862535504150670) (lf 3227907) (lf 128655343566906)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3195205) (lf 1417261))) (node (node (lf 113260302041231) (lf 4094124077) (lf 6376054863) (lf 3391869)) (node (lf 10404369013426366930954) (lf 15638143177) (lf 1630362445917274154) (lf 119857371365406)) (node (lf 1008894837687255184) (lf 62128917192721) (lf 3293467) (lf 14362124374)) (node (lf 15906349229) (lf 53332287348809) (lf 3539279) (lf 15906349229))) (node (node (lf 7674638256168252850312) (lf 4094042145) (lf 15101272225) (lf 12214992912)) (node (lf 121506572230797) (lf 128656686547147) (lf 132507057873101) (lf 15704342563)) (node (lf 1324114368157466630) (lf 123709085524113) (lf 3309861) (lf 15435874405)) (node (lf 3288719405) (lf 1008925627905540248) (lf 3490139) (lf 3288719405)))) (node (node (node (lf 1812062219) (lf 12550840499) (lf 53332555817037) (lf 3178857)) (node (lf 47830836371463) (lf 56630687899719) (lf 1612345848116297798) (lf 15033630816)) (node (lf 88521357615247) (lf 52232238784587) (lf 25233784920) (lf 1491045)) (node (lf 58827026554891) (lf 14295916693) (lf 3473723) (lf 58827026554891))) (node (node (lf 25840603750411) (lf 1414163272303001642) (lf 121510733389981) (lf 3506545)) (node (lf 972865490711134356) (lf 7047028807) (lf 132506789404873) (lf 10469810204)) (node (lf 6509830161) (lf 1712209) (lf 3350935) (lf 1876035)) (node (lf 7315234859) (lf 119311441748167) (lf 3342661) (lf 7315234859))) (node (node (lf 44532435656719) (lf 4094124061) (lf 53332555800657) (lf 3539325)) (node (lf 12550643867) (lf 58829174317131) (lf 129758144512170) (lf 126454441230366)) (node (lf 811043) (lf 123709085573325) (lf 3359007) (lf 131955757547606)) (node (lf 26941189316623) (lf 6510288969) (lf 3293521) (lf 26941189316623))) (node (node (lf 1466517) (lf 614467) (lf 7181492323) (lf 119856431841296)) (node (lf 6936696433977169445004) (lf 6241755211) (lf 1974385) (lf 11677491246)) (node (lf 127005875364007) (lf 1728595) (lf 3309863) (lf 16107044965)) (node (lf 3288702993) (lf 51133398212635) (lf 3375457) (lf 3288702993))))) (node (node (node (node (lf 1543626759) (lf 132503030849709) (lf 12765570287955624935450) (lf 3539297)) (node (lf 1466523) (lf 696397) (lf 827491) (lf 131951059927056)) (node (lf 1302559) (lf 14027432139) (lf 1657386792527724592) (lf 11677769774)) (node (lf 11879653543) (lf 120410953392339) (lf 3359023) (lf 11879653543))) (node (node (lf 5033517067) (lf 100617260679318) (lf 6241869853) (lf 3391851)) (node (lf 14429659287) (lf 98531217785703672605851654) (lf 127008828350631) (lf 16107372656)) (node (lf 87971601760398) (lf 12322848423588720623630) (lf 208914457788476) (lf 113262180548666)) (node (lf 102816082665643) (lf 1761367) (lf 3408193) (lf 102816082665643))) (node (node (lf 43433863536647) (lf 102816351084699) (lf 6510338139) (lf 3252619)) (node (lf 32437673631771) (lf 14027399367) (lf 1925227) (lf 10603487262)) (node (lf 88521357598865) (lf 62128917192783) (lf 3383707) (lf 13825253454)) (node (lf 11879686315) (lf 118761685926038) (lf 3162443) (lf 11879686315))) (node (node (lf 97316511015049) (lf 103916399599773) (lf 12986944728738600452128) (lf 3473791)) (node (lf 120409073901723) (lf 99740291179273090748661770) (lf 1941613) (lf 12482723875)) (node (lf 1482925) (lf 114912858284177) (lf 3244321) (lf 128657491050586)) (node (lf 97318524510375) (lf 123709622509721) (lf 3408215) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 120960977617098) (lf 3309923)) (node (lf 18522734613) (lf 1745097) (lf 1908965) (lf 11678187566)) (node (lf 18144022421519) (lf 14832771277) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 15637815465) (lf 119861130461395) (lf 3211569) (lf 15637815465))) (node (node (lf 112161730035853) (lf 12282282134) (lf 6241820701) (lf 3309933)) (node (lf 12282224791) (lf 127008023060679) (lf 127008761233574) (lf 12215091228)) (node (lf 53328528793629) (lf 114912858300559) (lf 3162371) (lf 12483076154)) (node (lf 102266259734699) (lf 52232775721031) (lf 3522881) (lf 102266259734699))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 6376087639) (lf 3187075)) (node (lf 50029859659787) (lf 14564335817) (lf 58830516477995) (lf 10603749406)) (node (lf 123705863938201) (lf 53331750395921) (lf 3211543) (lf 131955220676686)) (node (lf 11879686285) (lf 1777753) (lf 3359055) (lf 11879686285))) (node (node (lf 7674566190327676371080) (lf 103915929829532) (lf 15101305041) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 129207314784459) (lf 7584194637) (lf 15033172003)) (node (lf 1368103) (lf 132506252353741) (lf 3195173) (lf 126458870415456)) (node (lf 96768768655502) (lf 1008925627905638600) (lf 3359067) (lf 96768768655502)))) (node (node (node (lf 110511187435657) (lf 168229171781666) (lf 120410617757850) (lf 3424615)) (node (lf 99516339658901) (lf 125358554317000) (lf 57731273482311) (lf 13825671246)) (node (lf 10551960966121102950414) (lf 14832738445) (lf 203416228479026) (lf 14362787926)) (node (lf 58827831877675) (lf 5973385237) (lf 3326259) (lf 58827831877675))) (node (node (lf 25840603766799) (lf 33539064487963) (lf 123709890977997) (lf 3441009)) (node (lf 119307280490633) (lf 126458200129735) (lf 7047274569) (lf 117658213859356)) (node (lf 2214830097) (lf 114363102478478) (lf 3260675) (lf 131953878499386)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 3227973) (lf 3288703019))) (node (node (lf 113261375783055) (lf 4094124061) (lf 6376054815) (lf 3416479)) (node (lf 10671595675) (lf 14564270217) (lf 1630361895557480490) (lf 123155906297886)) (node (lf 319523) (lf 101553310987325458780586000) (lf 3375389) (lf 15369683030)) (node (lf 8707709976289488486540) (lf 6510288983) (lf 3211601) (lf 8707709976289488486540))) (node (node (lf 7674638256168252833928) (lf 401441) (lf 15101206689) (lf 102264245534736)) (node (lf 121508719763613) (lf 128657491853515) (lf 132507057873069) (lf 16107044899)) (node (lf 100617059377319) (lf 132505178546321) (lf 3326245) (lf 15436914790)) (node (lf 3288719377) (lf 1008925627771322520) (lf 3244381) (lf 3288719377)))) (node (node (node (lf 2885804043) (lf 12550856883) (lf 6510321755) (lf 3211625)) (node (lf 152834129715206) (lf 56630687948871) (lf 1612345848116297766) (lf 1245285)) (node (lf 88521357582479) (lf 44535523139599) (lf 7315628093) (lf 1876150)) (node (lf 58827831861259) (lf 14832836821) (lf 3506491) (lf 58827831861259))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 123709890928797) (lf 3539313)) (node (lf 972861642219094152) (lf 5973352521) (lf 132506789404841) (lf 15369207836)) (node (lf 10625756950164884652048) (lf 53331750412365) (lf 3416479) (lf 16107044931)) (node (lf 4094042157) (lf 119311441649815) (lf 3162439) (lf 4094042157))) (node (node (lf 82209907429036952849072140) (lf 4094009373) (lf 53332555800609) (lf 3359103)) (node (lf 14698127515) (lf 58829979639883) (lf 1062978719843958954) (lf 128653464518686)) (node (lf 160535408902178) (lf 132505178595533) (lf 3408159) (lf 123159932829786)) (node (lf 1360113478899417126) (lf 12691792317210438565960) (lf 3162451) (lf 1360113478899417126))) (node (node (lf 1728661) (lf 680003) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 62129722695729) (lf 113261375242286)) (node (lf 100067236446375) (lf 5839167571) (lf 3162411) (lf 16108003440)) (node (lf 7583703085) (lf 52232909905995) (lf 3408225) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1e10081f90ce5 0x1e260ab815d093d 0xcda3c5c2cf052d 0xb1c19b478d867a) (w 0x1e1c284478f8676 0x1e4e01b81e08f23 0x15723cac6610c25 0x1e5e2d2855d8cc2)) (q (w 0x16923ccc4b30edd 0x344089479b8cc2 0x1e7e1b083368f3b 0x15142d747a1809e) (w 0x1e8e062824c8b5f 0x18da3d2c64d0c95 0x1cb231bc64b0c9a 0xfa414b47a781a2))) (q (q (w 0x1eae33085868f53 0x1806325864d0c01 0x1134234464b88d2 0x12cc28e47ad826a) (w 0x1d9406887328f5f 0x1ece2ae85fc8f63 0x1ed62a3865f0a51 0x197a3dbc6610bf9)) (q (w 0x14a42fe87b98cc2 0x19223dec4690f77 0x12cc3d7849d0f2a 0x166633085988f7f) (w 0x128c30cc5410c31 0x14a43dc86488f83 0x161e3cd85868f73 0x13123e1c2f1081d)))) (q (q (q (w 0xc1c3c547c58316 0x18ca3e4c3390f8f 0x1f3632f87cb8cc2 0x1f3e1b08367052d) (w 0x13723e8c5450ac5 0x18142a547d38326 0x1f560d681f08a97 0x1b123ebc7ab0c65)) (q (w 0x14a23ecc7690842 0x151433547db8cd2 0x1b122b1c5630a52 0xa641da47dd84ae) (w 0x49c04081248fbf 0x1f8e04d822a8fc3 0x1f9622384490ea1 0x1d7a3f3c0e50825))) (q (q (w 0x1f963f28753089e 0xcea3f4c0d10229 0x5ec11447c98f92 0x1e4625987908fd7) (w 0x1fb6223844d0da9 0x1fb43af84530dad 0x1fbe0cd81e08fdb 0x1fc609a81310cfd)) (q (w 0x1ca439683d70f79 0x1fd628d85088fe7 0x1fde2fe863308d2 0x49a3fcc36b0671) (w 0x193c2c847fb8296 0x1ff605a81288b23 0x130e16584a50985 0x1ffe16382cf0795))))) (q (q (q (q (w 0xa5a309c7cb0c25 0x200616382b506be 0x16923d1c2530f45 0x162c0f148038b32) (w 0xe643e348058a82 0x201e32385b68f8f 0x17de219828b0bee 0x45a404c17d0955)) (q (w 0x17fa3cbc2790f2e 0x48a405c6550cae 0x203636487010156 0x48c05480ab0e2d) (w 0x20460288124901f 0x204e37c80510e29 0x16b440ac6050c05 0x174631d85d0902f))) (q (q (w 0x169a2e9c6050ba5 0x9e440cc6550cae 0x207622786d49037 0x166a40fc6610bdd) (w 0x37c39548218cae 0x207c329482381ba 0x15343188572904b 0xa5a047c08f02be)) (q (w 0xac4199454d86c6 0x153621b854c904f 0x1ea2414c6650a51 0x1443a147a987c6) (w 0x11543a8482b8e06 0x15042c5482d88a2 0x201640285aa8b17 0x20be22584550ea5)))) (q (q (q (w 0x20c63a280510e09 0x11243a080510e01 0x112438248319062 0xd7414b48338e02) (w 0x1b4422b8740906b 0x116422a86d2906f 0x113c38c4837906e 0x111c3b148398e2e)) (q (w 0x19342f4483b8eda 0x179633085e4907b 0x8c22c6c5450b19 0xf5c38b483f82fa) (w 0x195c32a48418e36 0x15862a185609087 0xa2a422c75702d9 0x14f42bb48478b66))) (q (q (w 0xa2c2de853d82be 0x14fc32185148aef 0x93c043824a9093 0x150e2a187da9097) (w 0x38c426c0a30245 0x115c22486d6909f 0x214e3dd846690a3 0x1ca240bc81704f1)) (q (w 0xf1a42ac72d0892 0x173c1944857871a 0x216e2d288598a8e 0x17f242ec1ad09c1) (w 0x144094485990b2 0x218610a824c90bf 0x48a402c80504f1 0x2196057886381ca)))))) (q (q (q (q (q (w 0x219e2fe86610b9d 0x179c434c6570be1 0x1b2422b870090d7 0x14e029833890db) (w 0x1d5e36d84570ead 0x1d4240ec81d0da5 0x207640e845708a6 0x1d92437c17d0959)) (q (w 0x1e6c32f48718706 0x98c3cdc52904f2 0x1ccc12b86c090e7 0x21de13186ac90eb) (w 0x1b4a43cc4b30941 0x21464288753089a 0x1dc243dc47d0dbd 0x11343b6487d88fa))) (q (q (w 0xe241e3487f8db6 0x1b02441c3e31103 0x221639986dd018e 0x45a334c6050cd1) (w 0x87c11548878ac6 0x18e2445c0a51113 0xf5c38045418a82 0x1aec213875e8c73)) (q (w 0x18963308624911b 0x66c120488f8c92 0x1f5c282489184ba 0x191632686448faf) (w 0x1902449c30705ed 0x50409146418cc2 0x105c18482f4912b 0x87c12648978826)))) (q (q (q (w 0x14fc32a85249133 0x226e31286528a7f 0x1904319489d89a2 0x228606b8122913f) (w 0x1d7a27cc49109f1 0x14ba451c74508a2 0xc2b688a58c9e 0x6540ce88a782be)) (q (w 0x22ae32b86429153 0x1852456c19b03c9 0x6230ac6430cae 0x161c13c48af85ae) (w 0x7dc12c858783c2 0x5bc10a82269163 0x14c42978002844f 0x14c616382b68a5f))) (q (q (w 0xcda459c8430c69 0x6ca298c33b0a62 0xe6c22248b5838e 0x200e4018240888b) (w 0x22de38d844b0e29 0x228c223844b0e85 0x22e61b282969147 0x48a2a2c5450b41)) (q (w 0x123424045a1810a 0x22ee2cc86528903 0x22f63a284490e81 0x22fe41787e505e2) (w 0x1b422e7c7cb0b9d 0x1b5a3e5c44b089a 0x1f2e3e5874508b2 0x1a72460c1ad03d9))))) (q (q (q (q (w 0x1b2a461c68b089a 0x22f2462c71b089a 0x1f5c0f048bd905e 0x3a41c684168faf) (w 0x177c327856c918f 0x3a420948c982be 0x18a631d86289197 0x7340f6459d8b3a)) (q (w 0x61c0f6463b8392 0x13542ce8240919b 0x189e32b86268b3b 0x1cb2467c5450479) (w 0x38c468c72b088e 0x111c3b248d381ca 0x111c3b348d58ede 0x193c2ef48d78ee2))) (q (q (w 0x171a46cc5b30bbf 0xb942d985c78c9e 0x10d42a642e58516 0x236e17884168a9b) (w 0x237638781f70d0d 0x237246fc1d903f2 0x13a429348dd8f0e 0xaac1f0829691c3)) (q (w 0xad2471c3cd078e 0x23961e683c70592 0x239e1f282ab0795 0x185a474c4e90a0d) (w 0x11d409146178c9a 0x23b6158833a91d7 0xa5a477c4370829 0x10dc20748f1886e)))) (q (q (q (w 0x23d61cf829691e7 0x1ffe18787ff078e 0x4a247bc3090825 0x20420948f981ca) (w 0x1f1e3e383ca91f7 0x23f61f083e5052d 0xf0a478c43511e1 0x184c25048ff865a)) (q (w 0x227429344a18a12 0x20d61b188348c27 0x48c44ec0870455 0x149a481c0af1203) (w 0x16ca2a3c5470ca6 0x16ce1458003114a 0x229638c84510e29 0x20b43a1844f0e81))) (q (q (w 0x1bfc22a8700920b 0x1ca4227872a920f 0x1c0422787029213 0x1a64227869a9217) (w 0x1bfc2258704921b 0x205e40b8464921f 0x18f2488c35508d1 0xbc4199463d8c0a)) (q (w 0x23de47b84169227 0x8aa48ac4a70901 0x1eec23249178436 0x246e43486629233) (w 0x16ca48ec5290806 0x12b248fc2db05c2 0x103a490c2d1058e 0x151c2f7492385ea))))))) (q (q (q (q (q (q (w 0xe0c38b45478806 0x249627484d08bdf 0x1762493c2cd0035 0x201e1ab828b100e) (w 0x24a61f683eb052d 0x24ae16f80c9080d 0x11a2496c27308c9 0xe41a481150f66)) (q (w 0x24be06381128f67 0x1da498c1430fc1 0xac41e649338036 0x233646681f0926b) (w 0x13dc26e81c70a1d 0x24e63318528926f 0x66c27384e30ee1 0x96412085230326))) (q (q (w 0x374288872d08f6 0x107c0628705111a 0x1954204840505b2 0x195c2cd85f10c86) (w 0x3141c1852b1272 0x7e43fa44e387f2 0x147c13c459b8ee6 0xdac34387870a0e)) (q (w 0xcf414c83b50b36 0x101416c83370676 0x138c2f885e90812 0x195c32685a50c66) (w 0x197c33186650cc2 0x45401880370a52 0x138e2b180c50706 0x2f228fc5430be9)))) (q (q (q (w 0x20d423984770132 0xb6421383370d5a 0x26c28f8409080a 0x45408980310d1e) (w 0x138c38487050ac6 0x1732271c0c50706 0xc173853b0b46 0x150e0a381268a3f)) (q (w 0x1e7a2b1c63d0c05 0x2bc094459b85d6 0x39405881288bd3 0x12d41a885028be3) (w 0x5ec25f84aa896b 0x18f61a184688c07 0x190e29486690bd5 0x2462326c42d1231))) (q (q (w 0x195c3314661883e 0x195e29486558caa 0x16f414546638a42 0x199605e868e8b7b) (w 0x1482334c6530a45 0x1edc231479f9016 0x18142f5465f8cbe 0x14a432a85268bd7)) (q (w 0x24ee2a2866a8f6f 0x140a121c5290486 0x1b2231bc7af0c6e 0x4ac092493d8246) (w 0x14a432a8522927f 0x140c2b184628cab 0x250e12586fa9283 0x1b224a2c2b50785))))) (q (q (q (q (w 0xf0a4a3c673009a 0xadc1994949879e 0x25361a385069297 0x250a3dcc7b90f5d) (w 0x14a24a1c25304b2 0x54c34747cd8f9a 0x2546259849c929f 0x13924a9c1530ce5)) (q (w 0x16dc145495585b2 0x255e15984a88b6f 0x1f1425749598962 0xbbc47947c58952) (w 0x256e068840691e7 0xf0c1e680ad07ed 0x16ee2dd828a87ef 0x1192300c6010a39))) (q (q (w 0x4f44a3412f825e 0x29c3474947826a 0xf3c4afc3c712bb 0x197e32f852892c3) (w 0x203436480d70d59 0xe9c09581350276 0x236646c828a901b 0x17d242cc85908d1)) (q (w 0x24ec29445f58c0a 0x1c2c3dc870e9277 0xe9604c83a492c7 0x243c48383e11289) (w 0x251617984da921f 0x259627784250a41 0x11e249dc93b047d 0x254e19e834b12a6)))) (q (q (q (w 0x11243e184350e09 0x10124b3c7011216 0xf0a48dc5291236 0xe408a49698562) (w 0x6e0c4801a92d7 0x1462261c48f0985 0x123c26244938926 0x13ee24884fa898b)) (q (w 0x12ea0d1c1590345 0x9ec15444bb8912 0xba613e82e88553 0x692173c27d05cd) (w 0x56c10b41a582b2 0x5ce0ab8172842f 0xe12279c48b09e5 0x5640d0438584fe))) (q (q (w 0x5d60ab81748343 0xa92153c27b054d 0x57423f42a584f6 0x1466418885088ff) (w 0x1e72418c0a71105 0x9f428f479d88a6 0x220e0ac88a88a3f 0x1eca454c27d123d)) (q (w 0x111c33047b388b2 0x14e629c80028cc3 0xa29dc53b0005 0x14d400145338a66) (w 0xe29b80028a6b 0x57a29bc56d02bd 0x15c40af456d8ade 0x15c62b9815e8adf)))))) (q (q (q (q (q (w 0xa2a0afc57502bd 0x16e414545738b6a 0x15d633585288517 0x1562294c6670a51) (w 0x16c42ad45598c0a 0x16c632786088ab7 0x15e22dac64f0b7d 0x193c2bf45798c9e)) (q (w 0x14ce32885328aff 0x15ca2b6c6510ad9 0x191c30545738ca2 0x14d632385348b73) (w 0x16da2b7c6470add 0x18c430645b78c8e 0x176e31885da8b7f 0xa302c6310c41))) (q (q (w 0x18c42b840038c62 0xa2e318828a8ae3 0x154a2a4c5fb0a91 0x17ec2aa45538bf6) (w 0x15a62fd85688aab 0x172a2e1c5fb0b85 0x17ec2ee45cb8bf6 0x178e2fd85e28bbb)) (q (w 0x14e22fcc5fb0bf1 0x17ec2dd45398bf6 0x15ae2d1856a8b77 0x165a2c2c5a30b09) (w 0x168c29d45978b46 0x121c140847e8a77 0x120e246848288ff 0x1462261c18b0985)))) (q (q (q (w 0x4cc3d94519905e 0x17ee42a87f28b47 0x18261ec83d30b75 0xdc43c8460b876a) (w 0xa64199460d867a 0xeec088832a8c43 0x21a441e85d10812 0x18c649c88290a52)) (q (w 0x210c28282710a45 0x191e29489390a82 0x15da327c2bf0aed 0x2141154651896e) (w 0x9340e481b08ccf 0x1ece044866b84a2 0x10123f9c7b50b49 0x194c43485250f46))) (q (q (w 0x141a3d1c7b51272 0xbac4a5482f8f9a 0x25b608a86c8923f 0x1bfa4b7c2f70665) (w 0x18a4294497192d2 0x25ce386870f124a 0xdac4bac7870a0d 0x27429d4977867a)) (q (w 0x25ee130853c92f3 0x25f63c3887704f1 0x11ec19282990f89 0x1c243ed89730ba6) (w 0xa8414d85b292ff 0x24ae213892a9303 0x1ab443b84270f6d 0x260e0a7868e8f6f))))) (q (q (q (q (w 0x11ec4ac47b78f6e 0x22ce459852292b3 0xb6416f88270dfd 0x12c40b784ac930b) (w 0x26c09049878532 0xcc12f88a69313 0x4540898279000e 0x1f6c3da85610b4a)) (q (w 0x854115403391ba 0x20be274882e84bf 0x44a4c5c37d0825 0x101a4c6c7db0ac2) (w 0x2f24c7c4511152 0x195c29249918152 0x10644cac8771327 0x265e3848297087e))) (q (q (w 0x114c47180b10d91 0xe6c4cb890f1216 0x1c2414b84350e06 0x26664128404921f) (w 0x48c14c809b0775 0x32423d86c90f8a 0xe0c2028511018a 0x11444b8499b8e12)) (q (w 0x25124b8c7031216 0x25c44cb499d89ce 0x10d41cd839f121e 0x1492487c709052e) (w 0x25c612e80cb1332 0x179440f86411335 0x132429049978ca6 0x266642184030a22)))) (q (q (q (w 0x173e28185cf0649 0x22ac4cdc2150a29 0x173a3d1c9390f46 0x139c27d81cb12aa) (w 0x1204259829f128a 0x173e37f870f0e16 0x1f1430782990c15 0x17ac288847b08fe)) (q (w 0x125449c87db1156 0x98c4cb85248c17 0x2bc0914955884e 0x182c3298964932f) (w 0x1c1c38485cf0f6a 0x131c38783f90dfa 0x1e422e7c33d0706 0x1494385865b0a82))) (q (q (w 0x1c3c213826312aa 0x1a3c04c810092ab 0x136a4b2c27904a6 0xb6423d899f89ce) (w 0x210c20185110a42 0x16942d3881f0c82 0x4c427189649343 0x2644c886f889c7)) (q (w 0x116c27186c90d1e 0x1fcc23c836b0ce6 0xdac3c389550d5a 0xa5c23c833d0b9e) (w 0x138e387890f0e12 0x253c4d0878704f1 0x260c3568877084e 0x1c3c1c184e30256)))))))) (q (q (q (q (q (q (q (w 0x98c40d852489c7 0x98c4c945cf884e 0x72c4a185229037 0x11ec4a284e709f6) (w 0xfe428a8511042a 0x250c1be895e9287 0x1ed449c86531156 0x257e09b85ce92ab)) (q (w 0x13944b2c1cb09f5 0xcb4240899189b6 0x19924b4c3c312d2 0x25544b4839d12ba) (w 0x243c384829708f2 0x1e1a271c4e30e02 0x199609585cf129e 0x138c33289830d59))) (q (q (w 0x26c1e544e38e1e 0x25564ab870a8ccb 0x1bfc4b4c2df12fd 0x18cc25989770e16) (w 0x11e419e87b50c8e 0x1c3438784e9121e 0x1c3427487b709c6 0x1f8a271c70f09c6)) (q (w 0xfac34747b7842a 0x1c2414b84e312ff 0x268614d88a889c7 0x256428e49a38542) (w 0x16ec31749598a22 0x26960e2862f89e6 0x2492271c52b09c5 0x223e23e87af111e)))) (q (q (q (w 0x1ab24d3c081078d 0x5240a786c90066 0x4ac37186fd0e0e 0x20411540338ce6) (w 0x11ec28982150df2 0xa6414f870b0f8a 0x103c20982d9064a 0x174c41486450e12)) (q (w 0xa5c37f838b0fb6 0x1c2a4d4c33d0e12 0x120c4b987c508fa 0x1f0c16c832d0e1a) (w 0x26a41c58709081e 0x243c23c8709052e 0xf1a4d4c4e30e06 0x26ae1c388fb91f6))) (q (q (w 0x31434781530065 0x13a432a40338826 0xe2c01946558e1a 0xa5c4d587011352) (w 0x138c381890f0e12 0x1c2414b897f0a56 0x242c05883c68067 0xe2438184530d92)) (q (w 0x52423c44e39216 0x196c2a089770d1e 0x1c3443b84e90a46 0x21b4209896701b6) (w 0x26ac387838b120e 0x21b2271c4e30a56 0xf841cc890b0fce 0x1c2414b803309c6))))) (q (q (q (q (w 0x109c4b84033921e 0x13c4277857689c7 0x242e24187c4920f 0xa9a487c7cd0a05) (w 0x10522e2c53b0b8a 0x26424b3c2d9018a 0x9643cd497185e2 0x25fe213852492ef)) (q (w 0x264606484270809 0x2182333c08b0ccd 0x19142f949a9818a 0x19143d289588be7) (w 0x205a4acc9631052 0xb7c48e49ab8276 0xaa600582a8923b 0x197a4d6c16f0955))) (q (q (w 0x12ec28e49af868e 0x26ce05583c69363 0x119c4d9810b0d91 0x20541be8407064e) (w 0x1f6c48e88690ba6 0x100a4dac2df1272 0x170415449b786fa 0x11742b98327064a)) (q (w 0x13a429049b987ba 0x26f6406868e9377 0xd1c4d784670c72 0xedc04d88a0935f) (w 0x1a3c40687010706 0x26fe23487ad0d92 0x16ec3fb81ff02bd 0x1ab44df83dd08be)))) (q (q (q (w 0x26bc20e841b0842 0x20542f587b5068e 0x1c1c37e86e30fb6 0x5343c387f6935f) (w 0x119c21086ad0d1e 0x1f6c40a89af0256 0xf0a4d7c3470f6a 0x27061e589bf810a)) (q (w 0x26924e1c62d09e5 0x119c2908525067e 0x210c37e8707101a 0xf6c1ee86391272) (w 0x12f4254480d8d1e 0x11429d49c5855e 0x1b2414c80cf0656 0x1b8c37e89b30786))) (q (q (w 0xdf44da833f0b7a 0x203416f891d080e 0x18e41ee83db0d1e 0x26bc37e8707079e) (w 0x1f6c40a85f50ba6 0x24b64968524901b 0x24e440a8843101a 0x11ec289480d8fb6)) (q (w 0x26d623f8512935f 0x20324e3c4830951 0x9840af480d883e 0xc9c15483249393) (w 0x272e05683ca8553 0x12dc4e6c5bb1391 0x139c215851d0a46 0x1e9437186fd0e0e)))))) (q (q (q (q (q (w 0xed41c989391086 0x273e14f8829107a 0x274617f82fd0649 0xc9401080070a75) (w 0x272413c49d38652 0xcf4230850f03e6 0x12dc2dd85bd13a6 0x273c4e8851d0962)) (q (w 0x174c1da83b90726 0x1f6c2d7883d0f4a 0x1c1c14f85751052 0x18e438086e30dfa) (w 0x1b2406d81209393 0x1e944d84121821e 0xc409049cf9052 0x273a090c09b0256))) (q (q (w 0xca24e7c5730c3e 0xa6c23483b90242 0x10ac35689cf0686 0x1c0c37e8707085a) (w 0x13f431c8701101a 0x174c414883d1392 0x48621487db102a 0x27262b9861f1361)) (q (w 0x13c428381bf0a45 0x147425c85bb02be 0x24e442188290f4a 0x1c1c4e9c5290a82) (w 0x10a438786e30dfa 0x275638783470856 0xdf44ebc0df0825 0x18e409089d493b3)))) (q (q (q (w 0x85411586f88243 0x27561db809b0a2a 0x269a4edc3850a21 0x103c20982ef0f52) (w 0xbbc26d49dd8e12 0x26f423449df89ea 0x278e1c6840e93c3 0x1c1c4e7834313c1)) (q (w 0x13f43ed88150dfa 0x10a42158121092a 0x148c0e1827893c3 0x1c1c230815f04c2) (w 0x8417449e58dc6 0x11f44f3c329064a 0x177c4f289db092e 0x16dc2dd88470b92))) (q (q (w 0x1bf4383851d096e 0x1e9432285750b5e 0x174c49c88431052 0x2796214842b0fb6) (w 0x1c1c1a18347139e 0x273e214842b0dfa 0xe9c4f089e50e15 0x1c3a4f0c80d0242)) (q (w 0x10a44e789e113a6 0x1b8c37e87070856 0x273e09083a7101a 0x1c1c4dc82d913c5) (w 0x10641ed83a70dfa 0x1c341c689dc9373 0x106434789b908fa 0x174c4ed842b0e06))))) (q (q (q (q (w 0x177c41487db0c8a 0x1bf4383842b108e 0x177e1ed83dd074e 0x26e618282fd09a1) (w 0x273c40685df0241 0x210c40a892c8243 0x4842efc9390fb6 0x149440584648243)) (q (w 0x25861c689609017 0x1c0a4e7c8d913b5 0x484406863912c2 0x64600a81908243) (w 0x203625782cb0955 0x4ba4b0c2571355 0x39c35686c9085a 0x22420a412f81c2))) (q (q (w 0x10dc17788f31357 0x1be4040889c93bb 0x96c29149e18826 0x1844304853d09de) (w 0xeac288847f0c1e 0x1a3c4a98325053e 0x1b8c37e8707079e 0x1ab412e899293c7)) (q (w 0x48438284190872 0x484295870493cb 0x174c4f189d493d3 0x1f6c41e86451086) (w 0x27a438788291272 0xdf4044841505b2 0x48438289e513c2 0x11e24f0c4c70e02)))) (q (q (q (w 0x182c1e7870b0c1a 0x260c294854112b2 0xcc17c89e90e1e 0xc6c37e87070e12) (w 0xe0c26381210e0a 0x250a305c7010e06 0x20a449c86451086 0xc6c305828d0a56)) (q (w 0x1c1438087030706 0x138c305c6ad0242 0x256638087030706 0x145420282370a49) (w 0x24e432288691086 0x256420c89e39052 0x1c044f087030706 0x278612c852292b3))) (q (q (w 0x27a438789e589d2 0x256438689391086 0xa7c1da49598df6 0x27b61be83b493d7) (w 0x25523d9c08b0f65 0x13a432384b10966 0x182a4aac70d0906 0xe0c3d18419084e)) (q (w 0xcc4aa89dd0e06 0x1c3c4ac87010636 0x182e090870513d2 0xc924aac3ed0d1d) (w 0x103c4e982d90756 0x11ec288837d06fe 0x1c2c28384a909de 0xb4416387910f0e))))))) (q (q (q (q (q (q (w 0x1bf4383833d06ea 0x1c0409087050dc6 0x1f6c2e988290c8a 0x21ca1d5c5290a82) (w 0x53c0a986ad0f0e 0xeac23c49d38256 0x1c1434789d312aa 0x21dc29243ab8242)) (q (w 0x210c1d584190872 0x1c144f4870f1272 0x25d21d5c60b0242 0x254c23c84e906ea) (w 0x1e8c4a184190e1a 0x274c1d587030706 0x182c14689550d1e 0x1c0409087050636))) (q (q (w 0x210c414864512b2 0x1c3c29485411272 0x4dc4be43ab93d2 0x260c4a786730d5a) (w 0x1e8e1c187a28c17 0x250e16a82d108f1 0x140a4a7c5e513d9 0x11e24a9c34109de)) (q (w 0x11ec1f384db0622 0x23cc1be85110d1e 0x2556414864505de 0xdf4254847b0a21) (w 0xb1c3c883c30e16 0x250c23c833d06ea 0x182c4aa803311fa 0x14a42d786450a82)))) (q (q (q (w 0x14ac38785751052 0x48438283ab0e12 0x250e1f3868e8f23 0x170c20a82d90551) (w 0xcf437d815f01c2 0x21dc13084b30972 0x148c323847904b2 0x14ac38784e90c16)) (q (w 0x16bc42185d31286 0x1c342ba89390fb6 0xe9c37187070f22 0xaa609087050756) (w 0xaa420c84391329 0x263a154c1210e0a 0xd41c0840107f6 0xca419284b90a22))) (q (q (w 0x136c14c850908f6 0xc1c4e086730f0e 0x1b8c38383710622 0x270201ac33d0e06) (w 0x25a438643fb858e 0xcc30680350e16 0x182c23c833d07f6 0x191443485d30a82)) (q (w 0x1f6c29489430b5e 0x1c3c2ba88291272 0x48438283ab13d2 0x270201ac2a90e06) (w 0x12044a243fb855e 0x139c220803307f6 0x1494290870d10ee 0x24e44a188431376))))) (q (q (q (q (w 0xd420c89e90e1e 0x1c141d5831b0552 0x11fc28840358242 0x22417a84148243) (w 0x1e406142a99246 0x10ac2de40798182 0x10f421d829685eb 0x139418a89648757)) (q (w 0x16040d145c389b6 0xe3420945818ade 0x1442306c0db0c17 0x36c209879186fa) (w 0x12aa491c42d0d5a 0x13d426d495582fe 0xe7c187878a89eb 0x25664d5840e8f17))) (q (q (w 0x6824b2c25904f1 0x14424b4c5370afe 0x267a4bac8290c8a 0x87c118497d85b2) (w 0x265600a80c0931f 0x267e14782930065 0x27aa4e9c48109b5 0xa5a4f4c6430706)) (q (w 0xb6431049eb861e 0x25fe12e897e8c43 0x207c1da86210805 0x170c4ac49ed8bca) (w 0x424062893c93df 0x17d41db84050136 0x12a249ec12b0bd6 0x13409249f18562)))) (q (q (q (w 0xb9601382e493e7 0x27d619982c91295 0x24624fbc3990f85 0x256249ec7db127a) (w 0xe0c49e49f985d6 0x314072896c927b 0xc41da837d082e 0x25b619983370532)) (q (w 0xa5a4fdc1cb035d 0x15b42c749fd9062 0x171c17342038406 0xac44e042e7908e) (w 0x171e041824c8b1f 0x1ab436489310ce5 0x251c09d8135027a 0x27be17889ee9263))) (q (q (w 0x1a3a4ffc3ab0829 0x1c2441382ed0f52 0xa9a500c0350dfe 0x280e1db83b5001e) (w 0x27da502c2ab1381 0xab419949f7873e 0x1bfc500858e940f 0xf3c32f4a01806a)) (q (w 0xcf401a86ff0b1e 0x28263828a019402 0x25761e7895d0795 0x14841ee83db120d) (w 0x1b8c37e870712c6 0x28243da86530e1e 0xbb427a4a098e0a 0xf3c502868f13fa)))))) (q (q (q (q (q (w 0x26f450084811232 0xd437f87091412 0xe343e144f58e0a 0xbc44d587c2937b) (w 0x251c43b880a9357 0xcdc15689ab0756 0x24f438182f10666 0x1c0401a86ff0e12)) (q (w 0x251c19e865e928f 0x17f4329892c8cbf 0x3a420b894f125b 0x1c0419981af0532) (w 0xbc426d84e50396 0x1c3c25989408397 0x139c0e5833d0a16 0x24f438182f109b6))) (q (q (w 0x18e432f870b0902 0xd437f84f50e02 0x2cc49a41cb8e0a 0xbac14b817f070e) (w 0x1c242c7882705aa 0x25404644f58316 0xfdc40f89b6812b 0xbdc0bf892d0526)) (q (w 0x163c413898505aa 0x27c40c5895d0e1a 0x1c0c38282b1095e 0x143416887c482ff) (w 0xfdc27a817e87ef 0x1c2415889f1095e 0x1bfc498891882ff 0x1bfc0bf8639006a)))) (q (q (q (w 0x72c2418705006a 0xfde2b985c082ff 0xdf42e0c0a7078d 0x177c1e7868f0a22) (w 0x24b22efc8290c8a 0x11f43da85df0c72 0x72c386817f0e16 0x7fc29e417f8e0a)) (q (w 0x177e1c189ec8397 0x23d232fc00b054d 0x17d4203492d8612 0xbb4199493d8fb6) (w 0x22e61af88b89283 0xa4e146829307dd 0x8aa4a3c4e70a1d 0x278c37d494f8152))) (q (q (w 0x164c10b47a38f46 0x140c2b18468930b 0x12bc25884f5067a 0xb922b1c2b113e2) (w 0x189c2a084d3096a 0x11f449c852912e6 0x13a401a86fd0e0e 0x221a172c70d0e1e)) (q (w 0x20a441e83b90cbe 0x13540108114896b 0x12d232fc19f019a 0x16f442385b512f2) (w 0x10ac214845d06a2 0x12d61eb846888bb 0x192e28e833d0c95 0x26aa4aec2b112b9))))) (q (q (q (q (w 0x107c38189738832 0xd437f870502fe 0x13a42b1870a92f3 0x25e4386848305ca) (w 0x10ac21480350dfe 0x1c140bf841f0e06 0x163c38545638e1e 0x158c1e789bd05ca)) (q (w 0x1c0c21584290832 0x1bfc382817f083e 0x4bc4c54563806a 0x16d415386fb076a) (w 0x117442380010cbe 0x1bf4383846906a2 0x10ac21484190dc6 0x1c140bf841f0e06))) (q (q (w 0x1ed42fe84e9006a 0x189c3ed85eb0ac2 0x1c3417286391272 0x1c3c2b187011356) (w 0x10a420c80350dfe 0x5fc20f87030856 0x192c27a412f8e0a 0xac44f884af0962)) (q (w 0x276c16088d885cb 0x192445584690a3a 0x11f43da89390bfa 0x1bf438382e50e16) (w 0x107c381842b0852 0x1c04386870502fe 0x273a172c0350dfe 0x11f449c88ab07ba)))) (q (q (q (w 0x1c04172895d0e16 0x10ac21486fd0e0e 0x1bfc382817f083e 0x2722172c70d006a) (w 0x11a422ec51d0582 0x275227ac5fd0c92 0x10b4356841913b2 0x19042f2841f0e06)) (q (w 0x10ac27e849509ea 0x1bf4382817f0852 0x25e424182e50e0e 0xb04423412f825e) (w 0xecc00f849d0a5e 0x3144c68115013a 0x135c288837d0826 0x11a419e896d05b2))) (q (q (w 0x17ac31388ab0c2e 0x24e441485fd0ac2 0x1c2c23e87b50fb6 0x1b8c37e8707025e) (w 0x1c0c21584290832 0x1bfc382817f083e 0x120c172870d006a 0xb941d3863912f2)) (q (w 0x4be38289790906 0x1ed42fe83d71221 0x183436442e58e1e 0x106421686ad025e) (w 0x1c140bf841f0e06 0x50c4c483b68ac7 0x1f6c33985eb009a 0x36c01a86ff05ca))))))))) (q (q (q (q (q (q (q (q (w 0x50434742e58e06 0x17941db809b0246 0x1bf4383849509ea 0x158c38082e509fa) (w 0x106406d841306fa 0x1ab409786c90e06 0x107c214842b085a 0x248a172c70502fe)) (q (w 0x1c3423e89391156 0x1ab406d841505e2 0x107c3818419085a 0xd437f870502fe) (w 0x1c2c1eb82e482ff 0x1b242b1870102fe 0x24d2097c705025e 0x163a0bfc0890102))) (q (q (w 0xb543e242e5879e 0x180423444f58952 0x1c14498812e8ac7 0xeda097c0350dfe) (w 0x190c1da46018706 0xed2306c3830532 0x21c07f46398706 0x24a4048822b0056)) (q (w 0x1c2437c868f014a 0x267c41a847902a2 0x54438480350dfe 0x5c0614643825e) (w 0x544347864b8122 0x1104019846d025e 0xeea321c12f0c86 0x197e1c1840310d6)))) (q (q (q (w 0x120a339c943025d 0xa343e2833305da 0x24a4347460d8c1a 0x258c33987010c1a) (w 0x1bfc4cf8835079e 0x4bc2958709006a 0x1c041c187a28c1b 0x10642208033140a)) (q (w 0x267c41a860d08f2 0x4bc38480350dfe 0x183609789830e06 0xf3c1c987df0e01) (w 0xbfc2fb86730952 0x141c4dd870b08f2 0x12c425984b91306 0x191c31986530bd6))) (q (q (w 0x1c1c24187b50fb6 0x267c41a845b0dfa 0x3b438480350dfe 0x14ac387870d09d2) (w 0xfe421c89ab025e 0x190c29588dd0c1a 0x183601a86ff025e 0x1ab438184271325)) (q (w 0x1c3a321c60d10ee 0xab424046558caa 0x10dc19985c30066 0x190c32a89ab05e2) (w 0x267c41a852b10ee 0x1c2401a86ff025e 0x85411440338c1a 0x85c2cb85bc806b))))) (q (q (q (q (w 0x170e2a28240825f 0x183616a818f0989 0x1b2c321c0a30d21 0x93c3884655826a) (w 0xe5c047467384a6 0x9e407880ef0382 0x95c30385af0ab6 0xdf44d985ee811f)) (q (w 0x156e1e7881f080a 0x70418183970aed 0x9e4077c0f101de 0x32c2ad85a50aae) (w 0xafc38e86e50e26 0x1b2c32a88a081e3 0x4ac09d81350d5e 0x9e44b286728383))) (q (q (w 0xe5e06b884c8607 0x64c0f045578282 0x16bc2c683030ab7 0x76418d80568607) (w 0x190c09145ef80b6 0x16944b246558256 0x20e43da8711026e 0x35c07280e30d5e)) (q (w 0x105c23885a08ce7 0x12a4390468f882a 0x141423d84b10966 0xcc439184e909a2) (w 0x20e434782d905e2 0xc0c315863f0aea 0x14ac39286730caa 0x1c540fb83a70062)))) (q (q (q (w 0xc0c2ba45ef8bde 0x11240fb80310607 0x18ae2f7871b0382 0x1c4431fc2570f35) (w 0x18ac06b80e30d5e 0x17bc38d84490382 0x194c4bf45ef83ee 0x1c6438884550f6a)) (q (w 0x35c07280e30d5e 0x19560a386908c57 0x1c5431586430246 0x17be2f78675009a) (w 0x18ae131842d102d 0x1a3e1a481c10f79 0x1c9409182010ce5 0x19ce051852b0292))) (q (q (w 0x1a42347c4550d1d 0x1a3c38d86738ce6 0x19cc420468f874e 0x98c3574673874e) (w 0x204c339868e8dc7 0x17bc37c804b0cea 0x1c6407283028bdf 0x19ce0fb80310cc2)) (q (w 0x4e409180d70d5d 0xcc420b41398256 0x394347c38d079a 0x4e433984470e32) (w 0x2c40ec805b00ae 0x1aba339c5ef0e2e 0x195409180d70c9a 0x19d402688b70382)))))) (q (q (q (q (q (w 0x17bc38b80b10ce6 0x7dc181467388b6 0x111c09580310cea 0x224091838d0e32) (w 0x1c5c05883cf078e 0x48c32a86730bde 0x19cc1e783c70112 0xc0e2f787170162)) (q (w 0x1abc1c6895f0e31 0x52c0a283c70cea 0x19ce058812311d6 0x2241e383e70d21) (w 0x14ac39281f90ce6 0x1c5c05883030e36 0xa6442c43038bde 0x112c1e383cd079e))) (q (q (w 0x1bf60d682508df7 0xc0c409844b0f75 0x1bfc20f84668dff 0x4e437d838d0e32) (w 0x204c018844b0692 0x1be4058804b0cea 0x4e62f787170606 0x8042f786730e2d)) (q (w 0x4e438d852b0e4a 0xc0c37c804b0cea 0x259414c885a8ce7 0x229438883cd026e) (w 0x39407180890d5e 0x8041a5867301ae 0x4e438d852b0e4a 0x12c02886750162)))) (q (q (q (w 0x1c5c18186f91026 0x7b209cc0310bde 0xc0e37c82410326 0x4e40408655024d) (w 0x39438c45ef8cea 0x15141814655888e 0x258430381f303ee 0x119a181c25708ca)) (q (w 0x95c18180f1011e 0x55438c8711084e 0x35c07280e30d5e 0x31409c871d0dca) (w 0x195422d85ef00b6 0x241a047c1390fc2 0x257c35740f18972 0x14ac392820101ae))) (q (q (w 0x1c64047871b0bde 0x4dc357408f81ca 0x23e2f7808f01ae 0x23c09281490d21) (w 0x190c09443038272 0x14da047c139011e 0x200c4b245ef83ea 0x14e232ac2590c87)) (q (w 0x10fc14b4673819e 0x7d40af443f8882 0x1bfe17687a08df7 0x1c1e127822104a1) (w 0x1c6a384c71f02d9 0x964292470b8a56 0x1c3e10681ec8e1b 0x7c23d0c1ad049d))))) (q (q (q (q (w 0x1b2a3d1c8cd0306 0x22d40f847bb811e 0x5e425547df83de 0x102443583b49007) (w 0x137418582f29027 0xa3c1fa483989ca 0x63449343f187e2 0x4121fac06f00e6)) (q (w 0x60a42cc10300f6 0x5e40f5485b8316 0x324229811490d7 0x2286156829690ef) (w 0x105a452c483095d 0x22ec47048b58102 0x143a448c25d1122 0x231245dc1f30962))) (q (q (w 0x230a46cc0870456 0xaac17582971062 0xa5c1cf84129187 0xf3405988c4873f) (w 0x24460b781e2918b 0x105a462c8c510a1 0x23143f683bf11b2 0x22d41e348d990a2)) (q (w 0x22d642887ed11b2 0x1fb445a887f1185 0x1f2e3e58851118a 0xcca43fc89f0a05) (w 0x1854288489f86ca 0x21441c687ca8c2b 0x39420b47cb8fda 0x146402888a3071a)))) (q (q (q (w 0x1f9a3f6c7cb03b2 0xf34164839f0612 0xe3407280b1078e 0x14445181d90a32) (w 0x14663f6876d0f96 0x7cc0c982570c85 0x190e09581ef03e2 0x22f23f3c22104dd)) (q (w 0x14643e588a30be2 0x4a4057808e8fdb 0x1f2c396851901ce 0x22d605887ca90a3) (w 0x1f9445a88d30251 0x21463e5851910a2 0x27aa461c5c70251 0xe6e20b84150736))) (q (q (w 0x5840d948c5858e 0x1f7c3d181830367 0x1f2c057871a91b3 0x23e628c87cb11f2) (w 0x8cc0bf889d11b1 0x1f943e5812910a2 0x236628c87ed11f2 0x1e8a449c8930671)) (q (w 0x1fb40bf80870456 0x1f2c09488f90fca 0x1f1c19c49238a32 0x249e418869c8f8f) (w 0x19fc10087990941 0x200414b87730dfe 0x5bc46c833d124e 0xaac14c817f11aa))))))) (q (q (q (q (q (q (w 0x4a43b68089079a 0x1f943f685190f96 0x1c40aa44a191f2 0xbb43d4802f0036) (w 0xf1c15584a1066e 0x2240f381a9079a 0x49c094892301ae 0x1fb447c87e511b2)) (q (w 0x6e3e5876d0a32 0x6c06b86430d75 0x1f2c0948127018a 0x148a00dc8510a32) (w 0x2c400d407189da 0x6e3e588f90fca 0x23920aac0b110c5 0x6e445341e7871a))) (q (q (w 0x23dc164839e8943 0x14661c683cd078e 0x228c321c0e50f95 0xe7e47b839e8fdb) (w 0x228c3a487ed0a31 0x1d043e588b7016a 0x146600d84490896 0x1ca23f6c17d045d)) (q (w 0x20061298259049a 0x14409480a30d31 0x6c22487cb0a32 0x1f2c28c80510be2) (w 0x1c622f8c7cb01ca 0x14409480870456 0x111c2f887cb0a32 0x17c43a880b10036)))) (q (q (q (w 0x1f2c00d8449088e 0x146604483cc8037 0x1f943e580b51201 0x21460cd81de8be3) (w 0x1c6a2f8c5f10e31 0x1eac0f1816f0462 0x4dc12b82790b4a 0x21c33f86bb03ee)) (q (w 0xc402688d301ae 0x1f2c05881270246 0x111c38287e51146 0x19fa2f8c01b0be2) (w 0x7dc3b9886386da 0x265c3e548b783f2 0x1c6c2f887cb01ca 0x236623d84d691a7))) (q (q (w 0x48a2f8c6430be1 0x27ec26d46438162 0x48c3e548f989ca 0x2c434c45f18be2) (w 0x248e15884ae9203 0x234c22480a31201 0xcda2f8c5f10f96 0x1382462c33b118a)) (q (w 0x5c4453450b8a16 0x46c115871a91a7 0x1c62493c5f10f96 0x8ac4938931888e) (w 0x1f2c08d80e5010e 0x11f4288411b8be2 0x250e0fd8676924f 0xa924aec48109bd))))) (q (q (q (q (w 0x77a152c27b07ee 0x111c33e43f78b1a 0x111c381495f8cfe 0x22d409447058e0a) (w 0x1dda08dc11b0f96 0x22d6246848f13e2 0x1c12498c9310e35 0x1f1c49a47058036)) (q (w 0x229a3e3c2b111da 0x1db2476c281090e 0xf2a4b0c7490896 0x1a72165c2d50596) (w 0x258e0fb867f028e 0x79a4b6c48111f1 0x46c2f887cb023e 0xdf44cd49799146))) (q (q (w 0xf1c157839e92ff 0x260e1c6839f879a 0x474451896112f2 0x17c43e5811b023e) (w 0x47c08e868e9147 0x1f2c08d88a30be2 0x25e60fb870492c3 0x12041e6833111f1)) (q (w 0x4e4115821f0116 0x228c2f8811f0036 0x14b24c4c11b0f96 0xb2c14b89410a1a) (w 0x24d42c784ad0732 0x1f2c08f89890562 0x46c41d88a30be2 0x66c45842cb92c2)))) (q (q (q (w 0x4e4115821f11a2 0x1c144af82cb11ae 0x47c018812b12c2 0x46c451804d0be2) (w 0x7dc4b241398f96 0x22c11589308597 0x228c2f8811f126a 0x235a286c7cb0236)) (q (w 0x5bc251847d11f2 0xa64240821f11aa 0x8ac04583cd0662 0x4e400d850d030a) (w 0x228c2f887cb023e 0x25e40f141858236 0x257c0c2861b0b1a 0x5bc02680310e0a))) (q (q (w 0x1f2c08d88a30272 0x47408f88a30d1e 0x46e2f887cb0236 0x6e08d801b1065) (w 0xd208fc4fd0a59 0x77c11e813982de 0x8a20c2c58d0a8a 0x186e117850d8106)) (q (w 0x46c3ae84490ee5 0x112438d411f823e 0x1a3e3e58129015e 0x1c6a382c4490d39) (w 0x161c0c98251043e 0x1c140a086bb04c6 0x13433f81f70062 0x22f422487cb0d1e)))))) (q (q (q (q (q (w 0x17c4095801b0236 0x105c18a84449067 0x1dc445f84e1082a 0x64c41988550336) (w 0x50435d82630b0e 0x13433f81f70e0a 0x4ac3e5868f0062 0x1f94224801b0be2)) (q (w 0xcda18ac11b117a 0x22f408f88bf0a16 0x258c32a411f8236 0x6c2f8812b0336) (w 0x1f940738855018a 0x1952222c7cb0236 0x47c19b8193116e 0x21542228771117e))) (q (q (w 0xc54062811d01ce 0x17c409587cb0892 0x46c45e87e50036 0x47e0a38698823b) (w 0xc5635b81410d31 0x4743e585f104c6 0x10b418a44458236 0x9e42d388430a4a)) (q (w 0x47c33d81f7088a 0x4ac3e5811d0ea6 0x6e08d801b0be2 0x201208dc081024d) (w 0x19f435c825703ee 0xc4026812b028a 0x21c48481290246 0x6c057822b043e)))) (q (q (q (w 0x186c0b7881d120a 0x6a08ec44f0e32 0xb2415b411f8a56 0x113c41587e0862b) (w 0x47608e881d105a 0x6c08e81491219 0xc2c272411d903a 0x7e43eb444589ba)) (q (w 0xec02486708a17 0x1b4401b86788b0f 0xa7c19445878b0e 0x19561a585088be3) (w 0x23ba347c049110d 0x364091470585de 0x1b8406386c48f97 0x10b423247d78e6e))) (q (q (w 0x201627b84dc8fcb 0x964415c8cf0ae9 0x20ce072884c905b 0x4a241dc6db02d9) (w 0xaca426c0a301c6 0x6a43ef4855901a 0x18ec12748a383e2 0xd543a7463b834e)) (q (w 0x38c39648b18692 0x22f60a48126916f 0x1ac245fc17d00ad 0xc92467c72d0842) (w 0x38c32148d185be 0x23561c482968c87 0x1ae246bc0570251 0x1c52477c41f085a))))) (q (q (q (q (w 0x20c1244905853e 0x242623e87208493 0x139241cc1ad1071 0x123c4ab490d835a) (w 0x110a148c48d0522 0x2232147c28d051e 0x22c126488d91de 0x24c6074841711df)) (q (w 0xa5a4abc4e90dbd 0x20124afc37106ea 0xbfc32748058352 0x148c2908503037e) (w 0x1400941bf8a0a 0x15240af4005858a 0x17c03081bb000a 0x4e1a38466800b))) (q (q (w 0x7e402fc4b30a09 0x6ee00b80ba80c3 0xa5a162c2df080d 0x384209437786ee) (w 0x185630a849c8a93 0x243a327c2b51381 0x66c269490f89d2 0x258e20f86d492c3)) (q (w 0xcda4bcc5910a6d 0x13c19b498985e2 0x59c136498b86d6 0x1f04294426b84d6) (w 0x32c49e426d88fa 0x1a641eb869c8f83 0x63c0c581ee927b 0xa3417b878e8317)))) (q (q (q (w 0xee414f8870831f 0x104c446478f876e 0x4f436b499f8832 0x14fa3f8c7f10ce2) (w 0x107c330893904e6 0x26de04b80c28a7f 0x4724dec0490e29 0x114c4ad411d874e)) (q (w 0x1806227860092b7 0x25aa4c8c4531321 0x1144495496b88b2 0x1fa622987e89257) (w 0x23b2226c44d0fb5 0x9f417348ed82ba 0xb9e22889e884fb 0x247a315c13b0c55))) (q (q (w 0x122c483491f851a 0x204e2278812920f 0x234a078c48901e1 0x122432848d382ae) (w 0x18c622c86308ca3 0x4a31cc44f0c71 0x114448e40138896 0x197e227865e923b)) (q (w 0xbda227c44f0bbd 0xbc44c545df881a 0x273e20c84129393 0x127a4eac4b30e49) (w 0xbc446249d988fa 0x1296252885a93c7 0x27a633783490d69 0x229415984831019)))))))) (q (q (q (q (q (q (q (w 0x27ae110822a914b 0x17fe2ff884311c1 0xada4f6c0d7132d 0xb64409418f831e) (w 0x131215bc3370532 0x14924fdc4ab101a 0x2a40914825904a 0x28060bd861a93fb)) (q (w 0x5ca502c1af09b9 0x16c44da41738af6 0x19fc1a587449413 0x204e1c188129417) (w 0x13ea3fdc04b0ff5 0x12ba506c4dd088a 0x2bc44e485590aa 0x2846057885f141f))) (q (q (w 0x212a509c2df09ad 0x6a40f54a15835a 0x286618584f8942f 0x8aa412c8251321) (w 0xe0c2884991815a 0x287622088fc9437 0x5b250fc48d02d9 0x17fc00942198432)) (q (w 0x105607084148bff 0xbd2510c1cb0b79 0xb2447a42f58a7a 0x92a511c3c7079a) (w 0x2b43454a25843e 0x28a629586d6944f 0x8a2515c0b30455 0xdf44e74a2d82fa)))) (q (q (q (w 0x8bc0bd8218939f 0xa7c36842198456 0x3c41ec851c945f 0xc842814a31920e) (w 0x196c3ca854112a2 0xc8625985230ca6 0x140e3ed85d30655 0xcca519c8fd0b1d)) (q (w 0x24021e1c3c30816 0x1d240b64901874e 0x28de06386b8946b 0x28da2cec19b0b39) (w 0xb40824a3781a2 0x32c06886a8805b 0x114422986d09473 0x28f63b6816c9477))) (q (q (w 0x135251fc77702d9 0xfdc2ba4a4185b2 0xa7c024832a87ef 0x77c00f84a09487) (w 0x222c34e4a4583c6 0x93c0c981de948f 0x292e0fc82789493 0x1c8a526c0490e89)) (q (w 0x13a44b04a4f8fde 0x1bc0c6821294a3 0x109c4124a5380e6 0x20c1e3482584c6) (w 0x1843ae4a558116 0x136c3ad4a578a56 0xb6423d84e70992 0x16ec18086628993))))) (q (q (q (q (w 0x1f6c40a846702be 0x1b4a52cc3dd07b6 0x296e09581351206 0x296252ec52b0ea6) (w 0xf6c1ee8a5d05ea 0x1d4c37587550e72 0x246252fc11f0a56 0x14ac3a9811f14ba)) (q (w 0x298e328851c94c3 0x297c530842b0852 0x7d438b88290f4a 0x1d4c08f86eb0e72) (w 0x28543944a5f8a56 0x148a530c25304b2 0x16ec0af8a658386 0x24e442185250856))) (q (q (w 0x1d5439c83dd07b6 0x29843a9811f0dd6 0x14ac3ad8a5f0e02 0x10a42dd4a678eba) (w 0x298e5328a6294d3 0x1e94292842b0852 0x1ce449c88291086 0x14ac3a9811f0dd6)) (q (w 0x1d6c52f870114c2 0x149252fc75d14ce 0x1c5a22fc27908be 0x16bc13c8a5b94b6) (w 0x1d4c08f8a610aea 0x297c3ae875b0a56 0x10ac1398a5894cf 0x117c130815f0b76)))) (q (q (q (w 0x15d449c85af1086 0x47c37587550e72 0x1d4c1ee83db14be 0x1c5a22fc75d0a56) (w 0x292252cc27914ba 0x14743a8849901c2 0x94c12c87290a7e 0x117c31586b714b2)) (q (w 0x20a42c585af0f4a 0x299c38085290aea 0x1d742958753023e 0x10644c9445f94be) (w 0x9e419e812b08f2 0x15d42a085af0a12 0x241a29fc3cf0a52 0x148c2848395057e))) (q (q (w 0x16ac42185410a4a 0xdc448f4a498b4e 0x20dc09889710cf6 0x1eba52cc6d3103a) (w 0x1ce452485a90f4a 0x292622f84b30dd6 0x14fc52cc90314b1 0x14fe09584fd0a5a)) (q (w 0x13f43dc8a590a59 0x9e438b853f0256 0x1d6c22f84b31492 0x1a62524c47b092a) (w 0x297638b8a599116 0x1ca22e3c5c70245 0x292412c8a5f94ba 0x20744f788369493)))))) (q (q (q (q (q (w 0xaec192874094cf 0x140423c890706d6 0x10641e783950992 0x264c3dc86470ba2) (w 0x54c4818a670a52 0x1d6c23d87390a5a 0x80433d86990e2e 0x117c37584fd0966)) (q (w 0x1c043ad8a611492 0x117e22f8a4903f2 0x137450681d51095 0x203c36941d5835a) (w 0x2902086c0c5021a 0x13c0f683370326 0x290621586508993 0x117a524c84f0da5))) (q (q (w 0x6c3f9445f88fa 0x10ac21485bc94d7 0x5f428687ec94db 0x1d64537c7170a1b) (w 0x139c2914a7188be 0x6d40d78a0c94e7 0x1bac3aa8a710a7a 0x11fc308875b08f6)) (q (w 0x6be52e852b08be 0x29a231ec3dd0c79 0x20cc3a84a0d8856 0x1ed43298525083e) (w 0x1b4c12c87530036 0x259409581350d32 0x29a60d7875314d6 0x1ca2535c9ed0e2d)))) (q (q (q (w 0x6c3da4a6994d2 0x1a62538c5a5035e 0x292609581351492 0x1bac3aa897b04f1) (w 0x1d4c5348a711492 0x117c23f8611035e 0x1fce08f87f2835f 0x117c3ac8a6f0e01)) (q (w 0x16c437587550bde 0x6be0d7845f08fe 0x148a534c17d0e2d 0x47c3ae8a6f89d2) (w 0x210c12c8a718f6a 0x29d60d785a50b4e 0x16942d3884314e1 0x218428a4a71835e))) (q (q (w 0x16f421183931046 0x12e429e89bb05fe 0x9c427488e90a0a 0x98435b87f30eba) (w 0x1ca4538825304c6 0x1904421854114ea 0x1ce42d285a70b56 0x16ae0d786eb0eaa)) (q (w 0x1c023f9c9e5035d 0x12ac404816f10a2 0x16342a085050962 0x1c5c3f9865d0cb6) (w 0x13a422f875908f6 0x6cc0f547f3835e 0x7e43808a6913f6 0x11ec3ae87f303e6))))) (q (q (q (q (w 0x6bc263845f0eb2 0x296c4b241b38e52 0x214651687168fe7 0x1eb4430c2c10a39) (w 0x203c50686d307ba 0x1bac3aa87390df6 0x1adc0fb867b029a 0x3144288701085a)) (q (w 0x19242a282150482 0x1ed42ba882d0bfa 0x1d6429185250996 0x1fcc08f81af08be) (w 0x6cc29587530d32 0x195c2d5872904b2 0x6be52e81b3023e 0x77c0f0800902e9))) (q (q (w 0x6ce25f88028013 0x117e06e821d0499 0x62e255818b13f5 0x299a2d5c02712d1) (w 0x8540b78231015e 0x1e543da823d093e 0x13740c981af0b32 0x259429f87ae8b33)) (q (w 0x12cc2cc85a50c92 0x1ca4530850d0eb2 0x141229fc4fd03aa 0x298429f84e71166) (w 0x14fe28687590966 0xb6420c840f0ea1 0x24944dd837d07fe 0x18943208843124e)))) (q (q (q (w 0x141431986350c8e 0x6bc29f875b09d2 0xffe28687590966 0x93c06c80e11039) (w 0x18943da84d30326 0x24942d584d28a7f 0xffc38b459989d2 0x16ae0b7861a87ff)) (q (w 0x253c533463583be 0x1a6428987b5042a 0x195e27e81af0c82 0x13740c986350e01) (w 0x208408682408c6b 0x6142ba86350b12 0x137444581930e52 0x1a64539812b0e02))) (q (q (w 0x195c2d2865304f2 0x96452c8728821b 0x5142e3410d821a 0xffc08640d981b2) (w 0x2442086c75b0e2e 0x1d641ab84ab00ba 0xbec18e84b10972 0x9e4474850514ae)) (q (w 0x57c2d785410bba 0x1d54291865d0cb6 0x17622d84e90dd6 0x94c131853f0d6d) (w 0x134c394819500ba 0x18943da892514a2 0x17627481af0f56 0x108c411821f1001))))))) (q (q (q (q (q (q (w 0x1adc29082ff0b76 0x98c130815f0e52 0x141425c8a6f04b2 0x174319865311d2) (w 0x1bac3aa87390a5a 0x13a41ff870109fa 0x262202ec717021a 0x15e4004410d8062)) (q (w 0x25e410b40098a6e 0x8ac0528698830b 0x19040d78513042a 0x131c24141958e2e) (w 0x25641788836863b 0x1d444ba8a6b07ff 0x10bc21183930d6e 0x147229fc419035e))) (q (q (w 0x3c42de8509057e 0xc14278853d0a7e 0x1d5439c85250a46 0x194c32486330dd6) (w 0x16944b2812b04b2 0xc743ad8a5f032a 0xaec4a8405d80ba 0x1ee430c839307be)) (q (w 0x299c294899312ea 0x72c0a985ed1206 0x1c5c28687590d32 0x1c040d786eb0eaa) (w 0x174100867b03f2 0x96427e852d08b6 0x72e0258124832b 0x65639481950eb5)))) (q (q (q (w 0x9044ac80d10ea1 0x15d44c985450832 0x13c02586d3106e 0x7ac0f7819309b2) (w 0x1c040f9848102fa 0x174100867b03f2 0x65439482590eb6 0x29a438041958e2e)) (q (w 0x6b40f5848103f2 0x7cc27e819503aa 0x1d6c02e81f90e02 0x18941b584c8832b) (w 0x148c19086530e82 0x13a412c852d0c8e 0x1c040f984fd035e 0x174100867b03f2))) (q (q (w 0x14343ac81950966 0xc7602e81f90e02 0x148c32986250b31 0x1bac3aa827109d2) (w 0xc740fc81ff035e 0x17638b819500ba 0x241a0cac62909a5 0x25da18ec3db07ba)) (q (w 0x9840c2432194b6 0x169445582790a26 0x1bac3aa87b51272 0xc820c2c11f035e) (w 0x1d742958753023e 0x612190c72900ba 0x1d4c1908a490466 0x61602e875d0a56))))) (q (q (q (q (w 0x232201ac17d0069 0x10a429189db0386 0x264c32988ab083e 0x1bac3aa87b51272) (w 0x14ac3a9811f035e 0x9c402e875d030a 0x2bc4c7405d830a 0x87c128418582fa)) (q (w 0xc86066852e835f 0x1ada1efc56f1385 0x170c2ba44c9818e 0x15be44d85228a7f) (w 0x162641b82f11039 0x28822ccc2010ca9 0x7e44bb45c3869a 0x17760cd882a8b8f))) (q (q (w 0x1b4a2f6c5b108fd 0x183c4da4625826a 0x10c01e85388c6b 0xdce1b983768cab) (w 0x8b21bbc02900e5 0xb6419a422d82de 0x24e431384d6866b 0x5dc30d465788fa)) (q (w 0x19ee32a86fa8cb7 0x2ea34cc0a91179 0x99c38442d385a6 0xa6425646eb84ca) (w 0x1eae1eb84648e03 0x93412881c904dd 0x7740f780328393 0x7760f9803102de)))) (q (q (q (w 0x1e5a3f9c41f0a49 0x98c35a4801806e 0x2fe00a80be9007 0x12d2400c1f71001) (w 0x12d63d5842d13d2 0x22c433c83470d0d 0x203e1a487428f57 0x7b2415c41f1325)) (q (w 0x226e0d38851840a 0x1c02458c9bd0d95 0x5dc0f7470182de 0x7e43cd48b38412) (w 0x1f363e685089193 0x26324a6c1f91299 0x76c3f4494f81a2 0x1f6c4bb853f0ac2))) (q (q (w 0x14724b4c0d104b2 0x5bc11749798912 0x158443b498983c6 0x149418089a490ef) (w 0x83c1bb49a58a42 0x21a417d840686ef 0x26d620e893910a6 0x1c424dec97b14d9)) (q (w 0xac07f49c381a2 0x2862a780a093cb 0x153e2f7857902e9 0xa40d584f703ad) (w 0x4ec09e866e83af 0x13de14f84a2827b 0x1d3a4fdc01f0a71 0x18fa510c74d09d2)))))) (q (q (q (q (q (w 0x1cec2bb4a498276 0x15da528c7610dda 0x15de37b877d0e7e 0x3fa52bc41f0ecd) (w 0x16ca0e9c26903a6 0xb8c2044a5986fe 0x66c3c242e3819e 0x1243664a5b8e6e)) (q (w 0x250c39b4a5d8e4e 0x132626487289287 0x5b252fc1350d15 0xa7c3c14a618efe) (w 0x29a61a387bc94cf 0x19b2535c76302d9 0x29be23386970692 0x1ad2538c68102d9))) (q (q (w 0x107c5374a73885a 0x1a5c1a386a694eb 0x4cc3454a7788ce 0x223448c41338cda) (w 0x29ee500848094f3 0x29e253aca750d35 0x1ebc3604a7988b6 0x13d41fd87c494fb)) (q (w 0x29fe24a82b1116a 0x1d0a540c48f0951 0x44c0248a5d01a2 0x233c3954a83822e) (w 0x2a160528916919f 0x2b44c8807d0179 0x2a2617888f8950f 0x186a3e6c4b30f99)))) (q (q (q (w 0x13a43314a8b8302 0x2a3e2c58910951b 0x177a548c42d13d1 0x2ac48045df8612) (w 0x117e132845e8157 0x23422f8c4550be1 0x114c17148d188a2 0x115622a8a4285c7)) (q (w 0x75a225c44b0c79 0x122c31741d7841e 0xf7e24583de8c5f 0x1a3a31ec1311001) (w 0x1144281468f88b2 0x112622484b48a07 0x75a002c1590009 0x114416241d784ce))) (q (q (w 0x111e223882a858b 0x1dc20d8c1c70361 0x22ac4cc445189d2 0xdfc32844b590d2) (w 0x25844ba84eb09da 0x2006294862908fa 0x1a12415ca2f0db9 0x24060cd8a5b03f6)) (q (w 0x258639584270d61 0x22424ccc88d1325 0xf5c39648918196 0xc4c24a2f8e52) (w 0x1cb432686b0930b 0x127c00882a49487 0x127e14c8664854b 0x8fa0dfc907037d))))) (q (q (q (w 0x2242332c25d018e 0x1b7c35486d5084e 0x128a448c6e10d9a 0xdf414c8517044e) (w 0x28aa251c3c70796 0x2cc42b4a93843e 0x77e0fc81de952b 0x14b254bc143132d)) (q (w 0x51c4274a9988b6 0x25ec37d879a9537 0x2a7648c8a6d141a 0x8c22a1c04b0a85) (w 0x199c2094a9f8116 0x2440a680b89543 0xf5c1e3805c9547 0x1e7434d4aa5879e))) (q (w 0x26c056868b0d26 0x6be0d681ae954f 0x2aa609d81350d51 0x1b72555c1350da1) (w 0xaad826a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(2,45195780318025012126042923592916803598),(4,747746615026334872448526532642),(9,12987016787981905813536),(13,1835103),(22,544755279439118145865691332752),(25,11677712430),(26,127005875363891),(41,7674777888649368551568),(46,1753174),(47,1657386792527913008),(48,1657386792527913007),(56,208914390417453),(60,118757994471560),(71,1491103),(74,7859258829188887683222),(80,215510050594822),(85,14429708439),(95,7969754632302258978961),(108,1013413282802032797),(119,25942769225122153660684405521167819130019365756954),(120,4169455110747740192802),(134,1058466322915647503),(141,87971601801358),(142,14630510679),(143,1974367),(144,1666526482799575122),(151,30226244885683271100743731),(153,711652313672720417),(156,12281339943),(158,85771571437601),(170,120410952958111),(175,222108060057634),(185,215507366371334),(186,161635054706694),(191,127008023109787),(194,1040434330542137503),(197,8855477611151066710158),(199,70730646931632093518160014),(200,8560081976655523029137),(202,1914089222441812010),(208,10994520702001000833034),(209,10994736874783114616842),(210,10994736881380184383498),(215,1058448729051619482),(216,128654740144299),(217,1085494518957334697),(221,65289410570967669760229521),(223,63145794006323532417202451730601099298),(224,12214607905),(228,842272098311438490),(229,788217906391629969),(233,544750745893543643508466991252),(234,1080993118353318063),(235,8892389092256384262289),(238,51680335159311),(239,1360149213027319846),(243,1035948325248549014),(257,33853612518726032263757840),(267,20535787571),(268,8523422685585472848022),(275,100615380688935),(278,100617260548135),(289,423370803921633306),(292,846779545692618903),(303,12282150963),(309,12685099164),(310,481941791286280230),(318,262473514573395310948597170186),(325,14794739153262386675778),(327,121510666248348),(328,127008962691278),(329,123159866687693),(338,487301631484064890391735115939970007236679),(339,12027736546106405347334),(340,1053963273782280396),(347,4219253764885110406635521900691482),(354,12765628834750780792858),(357,1441184319505956881),(361,65289705903524282327285908),(369,12765628834200420605963),(370,127008023109721),(371,463920795304517711),(372,12175328519691929477130),(378,247617327739674449402835337250),(385,15100985503),(394,126458401571015),(398,4169455106350029226018),(400,117570471193471488694116358),(410,936862535235256395),(441,1085492868750647441),(443,72845455256526777952116878),(450,1522266157846528083),(459,87971601817753),(461,8412701700842472407194),(463,69823878784448976383066262),(466,73752592536779443454320793),(469,1026942225773822109),(481,66801232180508277658476742),(495,4132561623149539852322),(504,123159866687640),(506,62871485144761566481203340),(507,423364756406353958),(509,127008090284233),(511,8670960626972396601439),(522,990912328102273181),(543,1026944424931295389),(546,129207784546474),(547,6510305340),(548,106393072887286448926679072),(549,1585320400450560032),(550,28723388447),(551,124829265653040831970082903),(552,1053965465691201632),(554,100949106358957323512569887),(558,7626463340373126149936481886109762),(559,12550840477),(575,194620672491619),(576,1884387),(577,1917155),(585,2007220),(591,118761684787223),(592,30225580735326678079848454),(593,916183835901998727114280198242),(594,128106460790951),(602,15385066494317115957330),(605,1621357445551800392),(609,15637995687),(610,131957033337000),(612,7896044218846057586715),(625,423388398255300637),(633,13429734148749316948012),(634,8855477612254001307846),(635,13208332681419566997542),(636,130307833036972),(637,131957301805228),(641,409871001766641678),(645,4169450606595873783822),(646,15503646895),(652,118210788810902),(655,32039412254177977467748358),(660,3473502),(663,1751936541212622854),(664,1035945575932575886),(665,1769950939722104838),(666,1787965338231586822),(667,213311967035426),(668,1823994135250550790),(669,1842008533760032774),(670,224856839127074),(671,423371354281426970),(672,3481969),(673,788217356233130129),(674,3547451),(675,32644465531862044113453116),(676,990912328639144093),(677,3514641),(678,8412728729038447321295),(679,30831297969690008747261958),(681,3318039),(682,3318043),(683,10671595673),(684,3514653),(685,1360181098931675150),(686,3383583),(688,3514655),(689,3837359668178394415136),(692,3318049),(693,3350817),(694,216060746104866),(695,24361402428),(696,220458792615970),(697,14499591248083033849922),(698,3539038),(699,8854941604723439501356),(700,3186983),(703,3186987),(704,32040223775792190040850442),(706,3350827),(707,927828394320977935),(708,1058463573800632415),(709,3481903),(710,3547439),(711,127008090284239),(712,3186995),(715,3350835),(716,1657386792259280913),(717,986402131606118542),(718,32644945066126123295170586),(720,116009215451290),(721,3579064710499651502097),(725,1499175),(727,3547457),(728,3187043),(729,247613398103517356855681695750),(730,3187015),(731,14647165200672710262850),(732,3252579),(733,14942313105852063088706),(734,15052993570294320398402),(735,3285347),(736,118761685926041),(737,2292159902540046377451316576657442),(738,252563344724350999822212349958),(739,508958438899179552),(741,3318091),(743,50031000551453),(744,3481935),(745,3514703),(749,3285329),(750,3948026603128125538351),(751,128657693171867),(753,3318099),(754,3383639),(756,100615985512590),(757,3514711),(758,213862125977699),(759,1747451634289860642),(760,12322888959833724805134),(761,3039579),(762,3514715),(763,2028478672963555933725056765018140),(764,3318109),(765,8265105217602086977568),(767,34156102444244794721402912),(768,1540281106246066198),(769,1085494518957400233),(770,3285353),(772,14942313108601580388418),(773,120960977658010),(774,131957033476273),(777,3984978658963636174908),(778,468430992672702534),(779,3449191),(780,3481959),(781,1499302),(784,114363101438023),(786,963857188186144801),(787,3416427),(788,3481963),(789,436900846807416861),(791,277331515939597768003812868140),(792,27506272499040244306853919),(794,1819657666223194162),(795,4169450606599632257104),(796,1540281106246066246),(797,842269349196808334),(798,3468258127675641741329),(799,423370803787333661),(800,3383667),(801,118210050654367),(802,3449203),(803,62129655578718),(805,7969898751339095335057),(806,436900846807285789),(807,1035946675981107400),(808,31738103172507354574192674),(810,14942159963120948469775),(811,481941791286313002),(813,12282355881),(815,3394610784962370650134),(816,53332421574688),(817,7248527452),(818,1414162721943052317),(819,1728695),(820,27649736764),(821,1053945129088696474),(825,122407096840658888262115334),(829,30225580681285681574830095),(839,355810211233259542),(844,1013410532143865998),(881,12215091261),(885,851283146125410461),(893,1819509228327788578),(894,1058448728716075162),(895,1058459725644292241),(896,127558851551271),(898,1058469622188712090),(899,102816485294234),(900,100067639132328),(901,16174727264),(902,25502122043),(903,1085463728873414798),(939,125908443971679),(963,95667176218673),(964,196819561537571),(965,125359158403281),(966,113813010628689),(967,846820508149031752095234646038),(968,24832008290),(969,11142049619144025038865),(970,3383655),(971,28411970586423007132172302),(972,1035951067181686880),(973,51681073430560),(974,10551947470165694996502),(975,23690313820),(976,1058449279075868826),(977,1035927981598785678),(978,3449209),(979,8264979067335235330075),(980,1026940026482163865),(981,1080977169931051089),(982,1585320401054597151),(983,206715770167384),(984,8486484160886587252763),(985,128657021952174),(986,3383390),(987,12281339927),(988,62129319952472),(989,1490974),(990,436900846807679008),(991,508963389319086150),(992,3468402267055859392541),(993,1058466873409683663),(994,8855477612254001168582),(995,8523422700980246069390),(996,8412692695292820635790),(997,842261101920100502),(998,508963389050585136),(999,1026937277300465809),(1000,3547423),(1001,129758144512043),(1002,1058448728514674830),(1003,8855274911783164182555),(1004,8855419025868775497821),(1005,3506270),(1006,1080949679992578107),(1007,1053944579131490446),(1008,10738720910),(1009,12282380311),(1010,12986944728738331623453),(1011,103915862720668),(1012,10551947470165694996494),(1013,127005875388585),(1014,127005875363990),(1015,11142315338119512449038),(1016,123155906691105),(1017,208913719582780),(1018,1657386791252656176),(1019,124523528821368309623947296),(1020,1013423728900579470),(1021,1013406134097330321),(1022,968374535870169230),(1023,8412710711340798976150),(1024,2170477826132286900032098772836386),(1025,113260167282749),(1026,1085496717980590253),(1027,2028478670243140771177216585777168),(1028,1044962122311065775),(1029,3579091739248066789408),(1030,127008761258150),(1031,8043708210992957235217),(1032,932341340871843994),(1033,3357703786016069435418),(1034,3514721),(1035,29319919527920163138961440),(1036,3121473),(1037,6308986909),(1038,119861130018911),(1039,3383643),(1040,3416379),(1041,86322065391674),(1042,50033282244637),(1043,1040449725382910154),(1044,3440734),(1045,8486430102296889712670),(1046,51681006338090),(1047,508965588073840688),(1048,14430150809),(1049,120407261962393),(1050,1026944424327389391),(1051,117661569892447),(1052,8670987648019868377263),(1053,810742502202261534),(1054,3449175),(1055,1040432131183337622),(1056,123159665098841),(1057,3416445),(1058,963869287847886934),(1059,14315123807345938333762),(1060,27985068082),(1061,12617998506),(1062,102815008759950),(1063,102815075917977),(1064,788225053955334286),(1065,436900847076114464),(1066,1040455773099507878),(1067,120411020517526),(1068,990895282853224588),(1069,128108541165735),(1070,1062978718233223343),(1071,932341340804694166),(1072,206714092265545),(1073,8892339564757392293904),(1074,120408805474463),(1075,2892111),(1076,3416411),(1077,1040428282691272873),(1078,963865988372881454),(1079,1044962120432017583),(1080,1035947767908458579),(1081,51680267993117),(1082,1035930179346415677),(1083,15827716260403152658446),(1084,1612350795918393382),(1085,1053929181136314398),(1086,1053965465020031072),(1087,1670897591410032720),(1088,118761685950614),(1089,3948053628023619280902),(1090,8486340030308973068315),(1091,423355959239426062),(1092,12550856854),(1093,12550856857),(1094,123159933321309),(1095,508965588677886026),(1096,594281949061048160298243317790),(1097,8634058125027915120782),(1098,716158662750707862),(1099,1053962723422486682),(1100,103366643867802),(1101,842269349196734606),(1102,12282192022),(1103,1085481323207401670),(1104,8523422699330979070151),(1105,837765749569536142),(1106,1053969320760688806),(1107,3689646076508854370310),(1108,247615514018881117783834509318),(1109,3416435),(1110,11142315338119445266446),(1111,119308287082633),(1112,927841589400035343),(1113,824254950418817166),(1114,125908511481958),(1115,1008893738108059706),(1116,1085492868750647503),(1117,1085497266527871025),(1118,1013397337601654926),(1119,8523323604193573470351),(1120,1058448728581857422),(1121,846779544954421390),(1122,8412701699742960402574),(1123,120410953302203),(1124,508958438966288416),(1125,120960977617083),(1126,96218677321870),(1127,8265123232005697019962),(1128,12322906976431257542726),(1129,31133529501154860041822218),(1130,1026938926702100680),(1131,7600842272125008134288),(1132,1630427866859126826),(1133,1058466323049865370),(1134,131953073455153),(1135,131951059410991),(1136,1711429987989159996),(1137,68917073721256414755258518),(1138,1035946125889749142),(1139,1013428127551529110),(1140,1657386792460615728),(1141,1013429223841546390),(1142,54428778446854),(1143,116011094728858),(1144,1026944424931451080),(1145,1058469622188753101),(1146,1026942225639637192),(1147,120410617782426),(1148,1058470170803519662),(1149,990912329042026706),(1150,1026944424662982860),(1151,7969961829225159319755),(1152,594281947880267333963476230187),(1153,12282232991),(1154,927841585709375559),(1155,4169455099202062794786),(1156,126456051884131),(1157,8855491124702284939462),(1158,1058470170803527855),(1159,508965588745044048),(1160,1360178899908419598),(1161,1058466322915647686),(1162,15235342503),(1163,12282405014),(1164,436900847076180000),(1165,423388948615282714),(1166,481935743771099215),(1167,8486488679886492393677),(1168,127007620407462),(1169,1040455773166624934),(1170,1630365194696540234),(1171,203416832630866),(1172,1026944424662892697),(1173,12765628834200219279389),(1174,1026942225639629000),(1175,86441664356061815668711446),(1176,120410080772283),(1177,515043509127709532471063355532),(1178,1040449725517127830),(1179,8892389116998953074861),(1180,3407966),(1181,423371354281492506),(1182,123159664853081),(1183,87421510336545),(1184,1058460275534569670),(1185,8855274904080005603375),(1186,8707921672962785788108),(1187,1085495067505197165),(1188,118211594469465),(1189,8486466158589753508040),(1190,13577312604388260962351),(1191,3468397745861227175958),(1192,1612350795918622790),(1193,1657386792259280973),(1194,8560329705972183711912),(1195,1053929181807484958),(1196,14765744330),(1197,12765561280205473407007),(1198,1062978720112394410),(1199,1026944424327389329),(1200,981886983817895994),(1201,981871586695684126),(1202,175925820260384),(1203,120960976511003),(1204,3468397745862233817119),(1205,10551893412126692425745),(1206,1058472369826775214),(1207,8634058125577939419334),(1208,8855495625552529318092),(1209,129207314800733),(1210,6577438802),(1211,51681006321696),(1212,25233760344),(1213,224856839266338),(1214,129207783759947),(1215,24832008371),(1216,2028456387322359838346025126608906),(1217,8523422703179806228630),(1218,2435231454547876593670),(1219,127000640020519),(1220,11142657661718971670542),(1221,1013423729169260689),(1222,423355959239458838),(1223,102816619479190),(1224,118209782366361),(1225,6308986940),(1226,7969754636150751019153),(1227,100616052662426),(1228,1008926173768171580),(1229,24831746130),(1230,8670987648019868516461),(1231,1008921775722152029),(1232,2028466291749552967052931537059846),(1233,247615514129584102423453556770),(1234,7707592979996658669261298575409218),(1235,118761685926043),(1236,103366642786331),(1237,129207382008015),(1238,127558852821031),(1239,24832139314),(1240,13873572900874933174344),(1241,972895731106177177),(1242,3579091738697572548634),(1243,7969808679346547925128),(1244,1630361895557636173),(1245,208914793455708),(1246,30226724577590381214408738),(1247,118761685827735),(1248,14497276102),(1249,837769592356200475),(1250,1085494518957662409),(1251,128658431598790),(1252,8670983144970063831185),(1253,972895730301067417),(1254,30226244885683271100768290),(1255,120406858768467),(1256,12322848430735546228806),(1257,129758144544970),(1258,131953610006631),(1259,120960977617053),(1260,1612347497450889254),(1261,13652112885101229686868),(1262,129207717552333),(1263,1085496717980950733),(1264,25502253115),(1265,8670996655768945770638),(1266,66498483964537087903039633),(1267,6775141880085588885621298107613254),(1268,7600761199081552486428),(1269,103916131229846),(1270,100616052662429),(1271,1080993118353580239),(1272,1044962122311327951),(1273,932333094467485841),(1274,8486479672687237652682),(1275,1058466323519676623),(1276,120960977592525),(1277,14942159960921925083142),(1278,824246703410593945),(1279,8412701696994047139994),(1280,15503646889),(1281,6937391252185562137352696987500616),(1282,8707921672960638042284),(1283,1040445877025063113),(1284,1752103671812636722),(1285,8265069165717538734161),(1286,14942313113000029519938),(1287,12282224795),(1288,113811735830687),(1289,13355924648408021327914),(1290,129205234262191),(1291,1058442681200779430),(1292,130307833028780),(1293,203416228552791),(1294,8412728729038313152669),(1295,124806650757288),(1296,1080992567254687822),(1297,8412710711340798935190),(1298,103366643867818),(1299,968374535803035678),(1300,132501755133982),(1301,14429905074),(1302,127005875388591),(1303,1008923976758140986),(1304,113643196498875994557923362),(1305,8523422706478341546188),(1306,927840490828922958),(1307,981870484633411611),(1308,711654509138894875),(1309,113260301639771),(1310,1008905284121591904),(1311,1035926881885814886),(1312,259998541668872165678981152802),(1313,67706708789827878559105056),(1314,6125535308260188286704046848622598),(1315,123157853167712),(1316,436900844861259805),(1317,1441214007192444960),(1318,8265069139324829949967),(1319,91282533276818569756532750),(1320,8043185786288417079340),(1321,594274089419844137426158207116),(1322,14497276083),(1323,1053962166686457949),(1324,2028456387020017684960776139390982),(1325,8855491099955487432747),(1326,7600896314764337471503),(1327,86871619936289),(1328,1080962878159519856),(1329,63145956240836724551225412243658514466),(1330,208911236210733),(1331,8855473044873370263623),(1332,4169401061505166336032),(1333,981883686357368922),(1334,15052993577442286829634),(1335,871572052945076637018148798496),(1336,810742502202146832),(1337,927827291655610446),(1338,871575681714819895502048051232),(1339,871582330806827750123784339488),(1340,8043483031011857203232),(1341,15235211433),(1342,13872987457113369018396),(1343,1080990919330291919),(1344,127008962789574),(1345,47524322924691855586246767918727815190),(1346,12282405017),(1347,972895729294246041),(1348,8670987648569691291822),(1349,126456119541928),(1350,62129588387932),(1351,1914121654074990606),(1352,7600761199081552584785),(1353,14429937847),(1354,120411020517559),(1355,824246153520562321),(1356,1966177),(1357,102815008759953),(1358,2028481149145792118364274254168096),(1359,116010759012502),(1360,120960977395866),(1361,707149264204210312),(1362,115458788040793),(1363,708167596861344236374037028896),(1364,86871888371745),(1365,927828391167115297),(1366,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518805,get4 s2518805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2557ca9f1549 0x2aa2457c0bd115e 0x5c0374ab181ba 0x57c00389fa9567) (w 0x56c0ae851693f7 0x144c180812e956b 0x1ce441486450cc6 0x223440d4ab78eaa)) (q (w 0x2adc429481b8d72 0x1d643ad841f08fa 0x19841eb83db07ba 0x2ae65498233156f) (w 0x2aee20f89a510a5 0xf6c1ee87390eaa 0x1ed4329866107ae 0x2a6427e8ab9098e))) (q (q (w 0x12dc54e4ab99526 0xf5c41487a50a3a 0x1cec3818a930ea2 0x2ae43b286ed0ec2) (w 0x144c25b812e953b 0x24644dc84290a3a 0x11f43b0873b0466 0x189c41486450f4a)) (q (w 0x128a097c7651272 0xf5c34d8751014a 0x185c322812f079e 0x6bc3b3847d1052) (w 0x4be55c8765153a 0x1b9a251c0b5154d 0x2a760ac815b0486 0x1a9433681f70fdd)))) (q (q (q (w 0x128c3338aa4954f 0x2ae61eb86608947 0x1743ed85610945 0x128e09786611572) (w 0x2aee3da86531575 0x25da0cfc19f0481 0x1924214825914c6 0x246417f87b50ca6)) (q (w 0x10ac5284a638f7a 0x148c0e183db07ba 0x9644bb8a631326 0x1ed432986ed0e76) (w 0x4bc251872b0eca 0x148c2588946825f 0x251e0f984a38a3a 0x172305c4190c15))) (q (q (w 0x29461e783d7152a 0x25ec29e8a650f35 0x25d40ae828114da 0x25e420982c106fa) (w 0x192432984190a3a 0x4bc3da89190f7a 0xcca097c12f14a2 0x208c40d4a659172)) (q (w 0x206e119845b156e 0x4bc53cc0dd14f1 0x4bc4d3881a956f 0x4bc0448ab7079e) (w 0x1d94531872a9037 0x206c330873b0dda 0x2040448aa49037 0x206e097881b134f))))) (q (q (q (q (w 0xcf412c89470f35 0x290c3de86490ca6 0x3a406f845b0f6a 0x4bc54c881b14a2) (w 0x1ce43aa8aba9037 0xf5c1ed83dd0ea2 0x131c27e8a9314f2 0x3a4097881b1532)) (q (w 0x298c4114739825e 0x2234330873b0eca 0x31422d8a9d1232 0x4bc4d3812f0e72) (w 0x251e1ef85228e77 0x96429f879b036e 0x1ef4521865305fe 0x116c54e87b51232))) (q (q (w 0x294406280df098e 0x13f440d87390e76 0x19f2097c12f1532 0x27f43124739901e) (w 0x4ac22d83d7127a 0x1b7417386d08e77 0xe0c4ba480f8daa 0x4d436a86dd10f6)) (q (w 0x4bc09589970c4a 0x206e09589968c4b 0xa541cc899502d9 0x22640468265071e) (w 0x24405281d7043e 0x1b3412c8446932b 0x26544cbc1350daa 0x297c0958a990c4a)))) (q (q (q (w 0x206c554845b0fe2 0x2a4c4cb4625825e 0x1896097881b0c4a 0x2ac44cb481b941e) (w 0x189609786251036 0x297a40dc12b10c9 0x28124cac81b1116 0x10ac273862f036a)) (q (w 0x264c29186df0852 0x147412c84b71002 0x192436386cf09fa 0x1b3401987b50ca6) (w 0xbac208480187ae 0x2a543d4841911ca 0x96402e8993071a 0x4d436d86cd1002))) (q (q (w 0x2a6424080a5132a 0x189440d8aad14be 0x206c55480df025e 0x284a400c12f0c4a) (w 0x21ec4ba499588fa 0x87c046837d026a 0x2440528aad035e 0x1c3a4cbcaa914be)) (q (w 0x206c4cb470f809e 0x265e09788010c4a 0x269e027836d0671 0x264c29181bd1481) (w 0x145412c882d06fe 0x192436386cf0a3a 0x20a432287b50ca6 0x128c1b688e48d9f)))))) (q (q (q (q (q (w 0x854367825900ba 0x244052820d011a 0x1b343da86530c92 0x116c3f88aa9026a) (w 0x265c54c880114be 0x4bc312881b155a 0xa7c4d386d08947 0xe3402e83b50532)) (q (w 0x20a441e84a306fa 0x116c3f88aad026a 0x189440d8a991002 0x2a5439d44a3825e) (w 0x4bc31284a3079e 0x189440d8aa901be 0x97c11f412f825e 0x51409344a38b3e))) (q (q (w 0x1b7c22b875a8b3f 0xbc41cd89128c4b 0x1b5422c87428737 0xebc30a46cf9476) (w 0x11643a443a98752 0x116434b43af8db6 0x47402e46158d16 0x1d9422986dc823b)) (q (w 0x1b6c22987628e77 0x1da422986e09003 0x1c0c22986c8932f 0x1a6c229868a8d93) (w 0x1d6422b86dc8e07 0x1d7422b86e08eb3 0xec43208926934f 0xea43d787bf0c92)))) (q (q (q (w 0x17422b84b310f6 0x27bc31289a70eb2 0xea641b881d0902 0xec647388d511c5) (w 0x147414c837d1291 0x19043d28951124e 0x11f432986590f2a 0x23fc20746598966)) (q (w 0x1dfc447877a8eb3 0xb6417583b10eee 0x1e5423689588f2b 0xe3454a88e5079e) (w 0x1e561d4801b0166 0x1c0a46ac47d12a1 0x8aa381c01b07ce 0x2cc38188e394aa))) (q (q (w 0x2392381c7950752 0x2cc1c688f312e2 0x1c0c1d484810036 0x1b240f4822e8f2b) (w 0xc427384b30a16 0x111419b84db0326 0x2cc1d8835d05da 0x1cec36789971002)) (q (w 0x120400d87030f2a 0x19644dd43a98752 0xec63bb877f0ef6 0x11f444786210f7d) (w 0x13a431b450b8ef6 0x249a31bc4b30ef6 0x2a8232cc4e910fe 0x1c0e1d486c981ca))))) (q (q (q (q (w 0xea4238c47110c9 0x1c0e08e801b0e06 0x227405a88eb11c5 0xea439dc0b50036) (w 0x199c47243a98e06 0xea23cac0b50e07 0x79a1d4c01b0a56 0x9742ce41e78166)) (q (w 0x115c26487290d6e 0x9742b784d48993 0x132436686a90336 0x120c15684f48993) (w 0x21b226ac399052e 0x964118859d02fa 0x1b340628081010e 0xb641d488cb0826))) (q (q (w 0x20744ac85890c4a 0x14c0a884c88adf 0x1434156886d0f66 0xe2c26a829708f2) (w 0xbac31284e90ade 0x115c4ac82d90b12 0x1d5c40e801b00ba 0x13264d383a9106e)) (q (w 0x5bc26ac1f903c5 0x1434406858d10da 0x184c293847b0cba 0x17422b86a904c6) (w 0x189416c803109d2 0xab448983330672 0x10dc21a8439052e 0x6c4d384c90832)))) (q (q (q (w 0xea441b8757103a 0x13d2264c01b0a56 0x1b2426444f59502 0x149c238801a8a4f) (w 0x1f12238c11d0992 0x23f44a084830a56 0x22d4158858f07ca 0x11c41d484950036)) (q (w 0x149e1c688ca8993 0x2a522b7c3bd1215 0x162600d847108ea 0x162423c83e70c29) (w 0x162600d84c908e2 0xabc1e580ad0c29 0x10dc21a88fd052e 0xea400d83af0b12))) (q (q (w 0x2a522c4c4c908e2 0x39405a801b11d6 0x8c22c4c58908e2 0x22452a87fd117e) (w 0x52c23a83c7016a 0x1b3c05a83a90036 0x240c23884c90b12 0x11c626485890d9e)) (q (w 0x13261e380890245 0xebc36788fd1529 0x6c1b4836f106e 0x11cc54a43af88e2) (w 0x1b3c41b84710036 0x125445a8a328b13 0x162400d847106ba 0xcb44ac459d8752))))))) (q (q (q (q (q (q (w 0xd8c1d484830f8a 0x11c42c48757103a 0x20741ff801b075e 0x163c1d4432d8b3a) (w 0xea6238801b08d6 0xea440e87570a99 0xcb42c484710036 0x21921d4c73b065b)) (q (w 0x11c400d832d08ee 0x1c5208ec3a9023a 0xcb608e86cb08b2 0x1dfa1d4c2eb11f9) (w 0x1dfa1d7c7770c6e 0xf3c1d487770a16 0xea62418a7f0036 0xea420783bd0665))) (q (q (w 0x1f0a08fc32d023e 0xcb408f8913077a 0x47c1c688fa823f 0x1b2c22b8716823f) (w 0x47e08f83a9823a 0x12344b88a7f075d 0xebe00d83cf11fa 0x1dec3bb84b30cb1)) (q (w 0xdf41c388350efe 0xe1c246883487ff 0xd741b487c312e2 0x29fc1ff8758870f) (w 0xcf41d783870906 0xcb408f835d06d2 0x1c6208fc3a90036 0xe1e08e86cb08a6)))) (q (q (q (w 0x25c41d8411f823e 0x163c1558481052e 0x1064295846d0786 0xcb400d8435086e) (w 0x11bc08f432d823e 0xe1c1d4832d0036 0x47e09b866c8037 0x6e00d811d011d)) (q (w 0x1a2208ec47f13b5 0x5a4384411f823e 0xba196c16b02ca 0x14ac3bf41cf839e) (w 0xea60a48832870f 0x19ba1d7c01b0f69 0x1a721d8c131025a 0x2aac3a241338266))) (q (q (w 0xffe09a87708787 0x1b7a207c1350da9 0x4b435c443587fe 0x6c4c944378daa) (w 0x103e207875e88a7 0x1a2222bc9570dc1 0x194c3f94459825a 0x1146228877288d7)) (q (w 0x1662237c2df1249 0x4c433c44718966 0x4b436b450b8da2 0x2ea2c4caa90d76) (w 0x1b822cec091014e 0x1ae2309c6d1068e 0x11ec23746158276 0x116622c868a8c4b))))) (q (q (q (q (w 0x18de35481370ce1 0x1b2a2dcc5b90c59 0x246a316c71b026a 0xec431b46598036) (w 0x10fc50e83fa8763 0x44e00d81128c6f 0xed208bc01b022d 0x6c23443b58036)) (q (w 0x119600d846488d3 0x46208ac01b0229 0x6c20341198036 0x101600d8404880f) (w 0x119a201c01b0805 0x6c23144678036 0xee600d83b888c7 0xeda1ddc01b0775))) (q (q (w 0x6c20443b78036 0x1b2600d87f68813 0xca2193c01b064d 0x6c19243298036) (w 0xcae00d832a864b 0x221a367c01b0f2d 0x6c43947178036 0x151e00d85468e53)) (q (w 0x205a39dc01b1231 0x6c49747578036 0x138e00d84e28eb3 0x15d2323c01b0c8d) (w 0x6c41445758036 0x1ed600d89388f2f 0x14a23dfc01b0fb5 0x6c4f345298036)))) (q (q (q (w 0x90e00d82428f87 0x27423edc01b1319 0x6c01947f78036 0x200600d8a028067) (w 0x1ef240bc01b12ed 0x6c41647bd8036 0x18ae00d862a903b 0x243a3e0c01b0f81)) (q (w 0x6c13648298036 0x20b600d897484db 0x18fa2b1c01b0ac5 0x6c429463f8036) (w 0x1ee600d87b89067 0x24ea331c01b0cc5 0x6c2ee48378036 0x20be00d882e8bbb))) (q (q (w 0x1e6a2e3c01b0b8d 0x6c32b479b8036 0xfde00d83f68caf 0x26d20eec01b03b9) (w 0x6c29f48538036 0x18f600d863c8a7f 0x29da436c01b14dd 0x6c52448738036)) (q (w 0x221e00d896890ff 0x2a32447c01b1191 0x6c4cc48b58036 0x1e3e00d878e917f) (w 0x29d23f2c01b0fc9 0x6c54148c98036 0x193600d864c91d7 0x202a25ac01b0969)))))) (q (q (q (q (q (w 0x6c097480b8036 0x23ee00d8a68825f 0x253a3e6c01b0f99 0x21dc3df401b8036) (w 0x23fe2fa87be90ef 0xee2485c1ed0065 0xdf41dd490f8bd6 0x246e0f780329233)) (q (w 0x45a42dc85b03d5 0x127c19449258072 0x249e14c8328893f 0x292c497c50d0065) (w 0x24ee10d8a2a9273 0xca2440c0b31101 0x107423349498092 0x31c08a494f867e))) (q (q (w 0x8c00684a092af 0x45c08a81e303c2 0x24d2250c7d10b1a 0x12fc0c84969871a) (w 0x219c233419182f6 0x16bc2508278897f 0x219e2c689888943 0xf5c3df881508c5)) (q (w 0x25c63e8857488c7 0x114a2b4c56902bd 0x210c3da497584b2 0x94c0f9879a92ef) (w 0x90a4c4c10500e6 0x98c52542438336 0x137448a8338931b 0x264e0d6804f03e2)))) (q (q (q (w 0xb3e16782c91225 0x1f2a0fdc1fb0f25 0x224c19d4793828a 0x224e0be84ae8f97) (w 0x18e232cc3830cb1 0xe0c20449978bd6 0xbce18482f29333 0x26624d3c1e30065)) (q (w 0x6f412049b585b2 0xe0c1dd49d1838a 0x10162f9840493cf 0x17ce20481110775) (w 0x1caa501ca4f0e21 0xc1c4a2465f8cbe 0xebc3194a1d89b6 0xa7424e4a338a12))) (q (q (w 0x20061c18800853b 0x15043fa4a3b8b6a 0x6a442847f58a52 0x212642487b490a3) (w 0xb8c2d94a418706 0xa6c43484250846 0x18c43da891d0542 0x121c416429b85be)) (q (w 0x5640ae84d6923b 0x247413d829a9487 0x189c52183830c62 0x46213dc2df0f6a) (w 0x25dc470429b8092 0x238622089e48c63 0x3fa48ec41f08c9 0x59c10949778122))))) (q (q (q (q (w 0x18a4294416782c6 0x19a61d786689487 0x249c2564a4989d2 0x60e0c181ea895b) (w 0xcdc19c82eb1141 0x174c3df48a18f9e 0x292e20f8832924f 0x293e133826502d9)) (q (w 0x280a528c2df0811 0x24044a14a038b1a 0x229a480c1e303ca 0x90400f8007032e) (w 0x1efc2b087db022a 0x16f2120c7b51042 0x16f2453c3d107aa 0x18fa1a0c3450682))) (q (q (w 0x243c3df4943826e 0x14da531c29f121f 0x24b2534c27903fa 0xb2619b83390592) (w 0x29be44480a50d4d 0x26da53ac12d0e51 0x11e44dbc43f002e 0x5b404b88e11252)) (q (w 0xbc0374a7786d6 0x892017c309002e 0x264c13580bd0106 0xe8c0b6822585ee) (w 0x13ec47882970742 0x262c18482c9005e 0x9ae53b836b009e 0xed417bc5eb0f7d)))) (q (q (q (w 0x1742cd84370706 0x11e41e783e71252 0xa644088a7704d6 0x9ae1b5804f0672) (w 0x2f22cdca4309ad 0x17237fc6ff1252 0x11e41e783e71026 0x20403d86ff0bbe)) (q (w 0xa644c582d9086e 0xdac062804f0672 0x264e05181269027 0xbac521c92908f1) (w 0x18e438c440d881a 0x2a1453cc2f714ef 0xa641e783e700ba 0x262c206804f0672))) (q (q (w 0x2acc21f4a8186d6 0x5b4540847901ea 0x9ac4c9840d1026 0x3d6027898b06d6) (w 0x177c040807b0dfd 0x1ee1b5898b08f2 0x2a143cd89890dc5 0xc3403780b702da)) (q (w 0x262c03d89290592 0x1ee07a836b009e 0x2a1447087290d5d 0xc3403780b702da) (w 0xdac027898b1252 0x89203dc07b01ea 0xc2422183a10746 0xc240b684fb136e)))))))) (q (q (q (q (q (q (q (w 0xdac4c5807b08f2 0x7cc1048205041a 0x10e401788f080f7 0xdac175892908f2) (w 0x262c027820500f6 0x1ee02687e0805f 0x17ac53a86390d71 0x41442588910f7e)) (q (w 0xa640e381cd016e 0x7cc19c8a5300de 0xf9c1b5805d079e 0x280c2ba406f8066) (w 0xc40f980a501eb 0x3d2112c0b9040b 0x814112807d0456 0x3d601881f31096))) (q (q (w 0x9bc04880dd11c1 0x24a407a81cd04d2 0xcc03781b100ce 0x14ac176830d02ce) (w 0xbc1f68929125a 0x256c358406f80f6 0x1e6a07ac6a90d72 0x197c12b87c1086e)) (q (w 0x17d407a80bd0136 0x71c0e6884b0f7e 0x20c402e81cf14a6 0x7cc21f82970746) (w 0x11e4184841905b2 0x192c14740f58532 0x1ec017833101ea 0xdac03784790a56)))) (q (q (q (w 0xe8c048844280f7 0x1ec19c80670186 0xdac03784790612 0x1ee2c6857480df) (w 0x1e207ac16f03c6 0x24a423c88f1002e 0x1be1b5806f05d6 0x256403cc46d00f1)) (q (w 0x1bc1b5833700ce 0x29ec1e78a7882cf 0x74410981870956 0x183402e83150632) (w 0x1e423c83e71252 0xccc03380650532 0xbc1b5852b066e 0x1cda017c16700de))) (q (q (w 0x1c6a032c76901a2 0xc141ef4067948e 0x1cb203cc52300df 0x64c40e406780ce) (w 0x6c6105886a82cf 0x6ea0e3c1c300dd 0x61c3ea41bb829a 0x23d20c3c1ad03da)) (q (w 0x73e05c80bd05ae 0x1661b988b900b1 0xcaa0e8c0dd01f9 0x81c0b641ed8092) (w 0x89652f869c840b 0x1fca135c87d0edd 0xeda164c2791032 0x1e5c41e873b139e))))) (q (q (q (q (w 0xe860fc88e88613 0xe8e37084570a09 0x20ca206c29f13cd 0x7e43a744438842) (w 0x177e4b186d688af 0x18363d58a0b0ee5 0x1fa2325c1ad09b9 0x1d2414b465f92e2)) (q (w 0xca2371c37506d6 0x46c40846ff8696 0x5ec4c7411b80a2 0xcec18383388f57) (w 0x1f6c3db88368677 0x1f061be83b48f6f 0x11a23f0c3d708c9 0xa7c3e0481187ae))) (q (q (w 0x20660fc8a5a9027 0x2a5a371c3710dc5 0x8440c8487d81ae 0x8460a888e08323) (w 0x23aa017c153005d 0x5642c04891820e 0x22e613f8a588b03 0x1c244ac0db1129)) (q (w 0x20ac43c407184b6 0x96e36986e10dba 0x1cea470c1f70cfd 0x402474c7bd1522) (w 0x34439341d383a6 0x2942475c6d10e86 0x80433848f581a2 0x29c551495b8dc2)))) (q (q (q (w 0x264e3d4859c9313 0x1d3a4dbca4d0dad 0x232501c6e10092 0x98c3584a0b814e) (w 0x82c1024a4784b2 0x293605287ec840b 0xbce23c82f309b5 0x19fa528ca670e9d)) (q (w 0x4f609e86bb026e 0x1c82529c0310655 0x1e6a482c3b5120a 0xd0c53648dd91ba) (w 0x16021a1c46508d2 0x8fc11e8023036e 0x264405a868a847b 0x2d45134a598456))) (q (q (w 0x3be15f80ee944f 0x1b7a533c001013d 0xc142fb4a799492 0x1a2c44586ca94f7) (w 0x2a0e29586e09503 0x2a363da88ab0a25 0x114a0e8c09103a1 0x10fc354841904c6)) (q (w 0x23fc1624a918db6 0x23fe16f8326858b 0x1ac246ac29f11a9 0x28dc39580c91472) (w 0x28e60cd874c946f 0x14fa54bc1f71285 0x4c433a4a9d8336 0x2aa6098867c9543)))))) (q (q (q (q (q (w 0x2aae043807d01fd 0x279a4e1c9c30e31 0x1282415c6d51056 0x1cfc46f86870262) (w 0x1d0a39fc6f70efa 0x1b024f3c7411482 0x1b12520c6c50f72 0x141a558c6e1025a)) (q (w 0x23543b24ab383f2 0x21223a8c7670ea2 0x26a61c186591352 0x14fa152c2a50939) (w 0x1ce255bc0cb04ae 0x1cec3de89e90842 0x1fc4494866c8e73 0x4ec34e49e98d02))) (q (q (w 0x11f43994abb8d12 0x24243914abd8e6a 0x2afe1eb87bc9213 0x2b064fb82cf052d) (w 0xcaa1afc35f1281 0x4c43704ac38ba6 0x2a843654ac58d0e 0xfb41b184789543)) (q (w 0xe2c1d589d6958f 0x168606b85a09593 0x90a565c25d08a5 0x452121c0c5042a) (w 0xdc250497192e2 0x286c3aa4acd83ee 0x1b523aac4870ec2 0x4d43b94a1b9552)))) (q (q (q (w 0x2b342ba4aa98dc2 0x1cb42e38772959b 0x2b462d782ca959f 0x236a3d5c7ab0901) (w 0x1afa569c0850102 0x2a1a36dc6db025a 0x1624095845907ce 0xfb400b80c0950f)) (q (w 0xec422c85890256 0x145451b840495ab 0x8ac202c215043e 0x1064543805d0706) (w 0x4ac23c88f1086e 0x2b5e36d858915aa 0x1014046888b01d5 0x10dc03b8383016e))) (q (q (w 0xfac4788317071e 0x4ac56b8ad51252 0x2941b58a8700ba 0x116436d8589005e) (w 0x8aa075c4190762 0x18e42f388ab1336 0x1744fc84370706 0xc5e22c80a50532)) (q (w 0x5426289c71515 0x2504186804f00ee 0x14ac18b83330ff2 0x2b5407583cf1252) (w 0x4ac052802f15ae 0xdac54386db08b2 0x21e2075c3b10b12 0x8a4360816f053e))))) (q (q (q (q (w 0x28c42914317945a 0x12cc1ec81be87d7 0xdfc28686c114fa 0x1acc35586bd0a2a) (w 0x85418b44058d8a 0x150430c87a5080a 0x14a43cb88ab1086 0x3ac02e86b50f6a)) (q (w 0x162429586c5150e 0x10162e386c4862f 0x131637e87e70f41 0x7222f3c2f70775) (w 0x1fd43de46bd843e 0x93c52346c183f2 0x199c35747e784a6 0x1740538aa50feb))) (q (q (w 0x28aa4cdc3d70d12 0x148a4e3c6af14aa 0x1aac5238a55920e 0xebc329888b0d66) (w 0xf4c1ec86c50d5e 0x14ac4e386b70d12 0x1aae1e7899b0d76 0x722359c07f0179)) (q (w 0x24e359808d0126 0x22220dfc51b037d 0x1fb4097451b815e 0x283c09181490d76) (w 0x1d5a359c0af0d12 0x1fd40fb899f148e 0x51c0a4866f0d76 0x1aac091812b0d12)))) (q (q (q (w 0x1acc3568a0f015e 0x290228dc6af0a36 0x1fb409786bb0a56 0x1aac34486af014a) (w 0x101629584048d67 0x1aac523899f1015 0x29411580870d76 0x101435786890fea)) (q (w 0x1abc44586ad0d62 0x186a202c6b30d12 0x1ad4356804901ea 0x1abc13b80eb062e) (w 0x3d628d84050d52 0x20b218bc8290dc1 0xb7c29c860f08fe 0x5f442a440585c2))) (q (q (w 0x5260a489fc8a37 0x1bd2355c52b0e59 0x1ab60ac815d1426 0x1ace3b882c50e89) (w 0x13fc280831d0ac5 0x14061eb87e4863b 0xb6420c84bf064d 0x110a25fc4170826)) (q (w 0x25ec52444438276 0x16ec1ed873a8ac7 0xd4c1a7815f141a 0x5f4097435383fa) (w 0x7bc25283388d6f 0x1296156889e83df 0x3842a487050add 0x34408c456f87ca))))))) (q (q (q (q (q (q (w 0x1d5e46f87ee8e0b 0xbb441387b90d45 0x1a5c35088fd079e 0x14ac3dc86a68fcb) (w 0x29fa3fac3cf0d46 0x1a5c3fa84830a56 0x14ac3f286a69053 0x1a8434b88351052)) (q (w 0xf3c3dc47e587c2 0xe042d881209053 0x227e0e280f10a6e 0x227c33184231399) (w 0x191434f86950d1a 0x3c244fc4b90f2e 0x227c29285230846 0xebc32986950d1a))) (q (q (w 0x144423d84f481e3 0x1a6c479837d077a 0x1924322851d01e2 0xbe41e783af0f2e) (w 0x125426386a111fa 0x1fd629586a70fea 0x14a414c85d111a1 0x227e27e834b0f8a)) (q (w 0x14a444f86290c49 0x227e12c8a488c4b 0x294c1fa48f38d26 0x11bc23d84f50532) (w 0x14a416f85d10c52 0x198a237c6a70056 0x19b24cdc4e9084e 0x266c344846f0c4a)))) (q (q (q (w 0x1f9435088fd07ca 0x14ac353847508e6 0x23ca1f2c7f50d4a 0x11b435088fd0ade) (w 0x1fd4352852b0d4e 0x29221f2c3e50d36 0x1a9c1f280f504c6 0xf963fa86a50a56)) (q (w 0xf9435188290d4d 0x249c46843e58a56 0x11d6549869088df 0x2ac1f288e30d21) (w 0x80409888168157 0x1a4410a8a2a8adf 0x1a7c447879b047a 0x9dc284462584b2))) (q (q (w 0x12e407885f68a13 0x257c1c885090966 0x4ac0968479067a 0x106429184ef0c4a) (w 0x150433686531042 0x15bc1d787b508a6 0x1a5412c8a490a52 0xf9422d86a10d3e)) (q (w 0x2ac345852b0d4e 0x80433640ab8d26 0xf9620c845281e3 0x2492055c4750155) (w 0x101a23ac039093e 0xfda230c32508c2 0x211a13ac53f04ea 0xfd220dc41b083a))))) (q (q (q (q (w 0xcee1b0833b0056 0x2aec09589ed0d21 0x1c521b0c69d14be 0xca21fac6750072) (w 0xe0c34d441d8baa 0xa6419a449f8776 0x175615088ec866b 0x172312c0490e09)) (q (w 0x12c09443cb8796 0x1f74558879a8d2b 0xd1428447058e6e 0xd161d786330972) (w 0x1c9a3f2c04912e1 0x1fd63f28743110e 0x1da2414c1310d05 0x2346370878504f6))) (q (q (w 0x1a2a471c1c307bd 0x212a336c66d0262 0xe0c41648ed8356 0x34412c823e91e7) (w 0x10942778662847f 0x33c170840892e3 0x266e4d1832685c3 0x269a4cfc207142d)) (q (w 0xc448d47878f0e 0xb412986cf0c7a 0x640b08189031a 0x26405e80c30136) (w 0x1f7439b40198262 0x18f63cc8598805b 0x48c02680d70279 0xb12367c12b024e)))) (q (q (q (w 0x2a4c04742c5884e 0x1f7607289828f33 0x656294847d0329 0x1d7a48dc74b0e9a) (w 0x12cc4ec498387ae 0x269e54f83c69347 0x1cea2e1c3510b85 0x462467c72d119e)) (q (w 0x32c32c49c7808a 0xf3c09d864c939b 0x10b45654a138d5e 0x1c941b7850e942f) (w 0x148c0f984ff09ce 0x24a4258826314ea 0x1c6c04786cb0d22 0x1924329851d1426))) (q (q (w 0xf3c38f86af075e 0xc840cf847e86df 0x26c20cfc5b10a5e 0x67c30e853709e2) (w 0x29220cfc2590a46 0x15c423f89b104c2 0x85c2c985bf0c0a 0x14544168497033e)) (q (w 0x1b9438e83b3057a 0x1e5c32286530e26 0x192428e85750a8a 0x67e04e83cf075e) (w 0x1c8c392889f0e21 0x27741be852b0a92 0xece02e8a77076a 0x16f42fb897b08a5)))))) (q (q (q (q (q (w 0x67c30083b706fe 0x10fc17c83b3057a 0xf9c1f6892900ba 0x1c7c38986e50e3a) (w 0x1b2c22d836f01da 0x192428e87bf0bd6 0x148a0cfc3cf075e 0x1a4215ec52514f6)) (q (w 0xbdc300419f833e 0x67e047819e85ef 0x1e6c28e88bb0e49 0x19241298a49026a) (w 0xc341d787230206 0x27fc18382ef0616 0x1c7c3d483e9087a 0x3840cf871b079e))) (q (q (w 0x2e2081c69106de 0xe641f7809105ae 0xc2420c809b0a92 0x67c38d83cf0e76) (w 0x4d402e836f01c2 0x40c348819f0e36 0x8601089988207 0x106c29780cf022a)) (q (w 0x2743de873b0572 0x1efc2fa856105ee 0x67c09a871a85af 0x67c38d83cf0cc2) (w 0x1b2c08187190d96 0x148c0e1853c8207 0x1c7412c881714da 0x194c38887130dca)))) (q (q (q (w 0x67c38d873b075e 0x192428e82c1079e 0x4d43d683cf075e 0x1c6c1e783af0bfa) (w 0x40e08186cb033e 0xbbe357812d0f75 0xc1e31680d7127d 0x20431682111251)) (q (w 0x30c177871f0146 0xbbc048812b0172 0x8464af84788187 0x1c6a07cc09901f2) (w 0x40c23c41c18382 0x70421f808f0617 0xbbc095871f00d2 0x2f2034c0c3002e))) (q (q (w 0x4ac03984730102 0x704036830a8383 0x10fc095806901e6 0xbbc04780c3002e) (w 0x2dc108406d8e3e 0x26600b843f0132 0x10fc015806b1485 0x1b407f406b802e)) (q (w 0x10fc04c806b020a 0x5c177812b0e3e 0xc1c177406d8186 0x2a82034c06d00d2) (w 0x2ea034c069011e 0x1b6015892901f2 0x1e82034c0690d21 0x1c8a05bc1870dd6))))) (q (q (q (q (w 0x1c4427384e90c96 0x2b342b786470df2 0x1a438986e50e3a 0x1c9404784b30d96) (w 0x2f404c80c08187 0x57c304805d014e 0x1a4432384ef09e2 0x12cc3d780c30cea)) (q (w 0x1c7c38986e50e3a 0xebc3248481033e 0x1a4204cc7210e4a 0x14ac04c80c1829e) (w 0x19cc30781208133 0x23fc193800f0802 0xfd4492896b0dfe 0x1a438986e50cea))) (q (q (w 0x1efc2e985610e2a 0x1452061c7970c8a 0x33c0078401130a 0x197c08a8329064e) (w 0x1a438986e50e2e 0x1efc2e985610e32 0x14fa079c7970c8a 0x21740c9871104b2)) (q (w 0x1c8c42884fb09c2 0xf2a07cc2d905be 0x3e419289990532 0x3e6018809b0222) (w 0x57c39181ff105d 0x1c440628673016e 0x1be407c801b0fb6 0x3cc01888b1008a)))) (q (q (q (w 0x1c7419e80c306e2 0x1b2c03487130dca 0x1c5404c8495033e 0x1efc2fa85d30e32) (w 0x2de2958725011e 0x964079c9a90e21 0x18dc229805d04a6 0x1c7c0a884790832)) (q (w 0x3e638c8099033e 0x1c5433a834b0185 0x30c05b80f88187 0x1b2c38c852b0e4a) (w 0x2de04c8495011e 0x67c060c0c108f1 0xc9a061c0b70872 0x19d41fa896b12ce))) (q (q (w 0x1c5404786cb00d2 0x3e62e985610872 0x3e44af83751591 0xcf405b871f0f7e) (w 0x6434840b78186 0x23c36584770402 0x19d41ae8835033e 0x10fc1b4872506d6)) (q (w 0x6638f80b706c6 0x25d438c825301e5 0x2b1c20c843908a6 0x163c02e8691029e) (w 0x26605b8099033e 0x6404c843f0181 0x143a00cc19f0e3e 0xdb419b81ef1432))))))))) (q (q (q (q (q (q (q (q (w 0x4ec3964099809e 0x28bc46740b78d62 0x5840d381828183 0x1c7c3d486908187) (w 0x3e631189b081e7 0xbfc21487a508b9 0x125439d87970f7a 0xf3c03487130e3a)) (q (w 0x20b2082c19f0e36 0xb0414e412186fe 0x194403882168307 0x16ec2ca85130a3a) (w 0x1c8448481210306 0xbfc38986e50e3a 0xf3c03487bd0e76 0x185c3d2819f0e36))) (q (q (w 0x1ed442187970c8a 0x26f452441838e46 0xb042dd86231362 0x1b9438e84290a3a) (w 0x67c38d83cf0e26 0x23ec08241c185fe 0xf3c0cf871b00d2 0x1c7450680f8820b)) (q (w 0x70439140f98e26 0x125433087191582 0x1ef439d87150e3e 0x67c38d83cf00d2) (w 0x4140f7c7970f4a 0xf3c3308718820b 0x8460cf871b00d2 0x60e0f78ac10305)))) (q (q (q (w 0x53433a83490e2a 0x3cc02e83f10206 0x1ef4108836f0e3e 0x67c38d83cf00d2) (w 0x1c7c18d818281e7 0x204c20941038422 0x40c38a81050e42 0x106438f87a900ba)) (q (w 0xf3c0cf871b0e76 0x36c3cb883d00d2 0x1a4410880f306de 0x276c23e81c081e7) (w 0x1474160828b0bc2 0xbe438e87bd0f4a 0x10a43cb86450e26 0xf3c38d86610e76))) (q (q (w 0x3cc14983a700d2 0x277c4ea4103833e 0x11ec081872308fe 0xa2c30785e113b6) (w 0x191428e82c1141a 0x1ef438c84290f4a 0xe9c330873b0f2e 0x1c4c38e83cf0526)) (q (w 0xbe40cf871b00d2 0xe641c740f381e6 0x4163ea84828207 0x1c1a0c1c09b10cd) (w 0x2134348419f81c6 0x6160c280510383 0x14b20f7c1ad1149 0x20c1028123028a))))) (q (q (q (q (w 0x38c37e8707098a 0x61414888550906 0x7be0c281ef03d6 0x7a4148819f02d9) (w 0x67e0c281ef02f2 0x7be23f85b909e5 0x146a0e0c19f0381 0x67c0e0817d020a)) (q (w 0x652082c033030a 0x11f4479418589d2 0x1dec4228a3f032b 0x5ac32587991012) (w 0x1244247816902ca 0x3d20cfc48d0ec6 0x366129826301b2 0x1e6c0e0c12b1205))) (q (q (w 0x1dfc0fc80d90423 0x7e410840d98a56 0x67c06c80328423 0x210c21183ea81b3) (w 0x1e5c3da84530f4a 0x14ac3bf873d0de2 0x1cc412c8763108a 0x5a40b5816501b2)) (q (w 0x1afc09589ec833f 0x1a0410089430f36 0x96410880330ff6 0xde45384211816a) (w 0x5ac0f981f70a1e 0x1244247816902ca 0x1cc410883868523 0x36606c819f0423)))) (q (q (q (w 0x67e0fc82910efd 0x192c148c1950ef5 0x8ba14ec48d0922 0x211417b809b0302) (w 0x6060b5816502d2 0x123401e855b09b9 0x6f40d2422f8922 0x7840248356837b)) (q (w 0x176411781bd03f6 0xc042de85b70b0a 0x14ac3bf805f0f9a 0x116c39e84850ef6) (w 0xf4c1ec81950466 0xa74019819f0302 0x1d8c29485410b16 0x211451f80d91076))) (q (q (w 0x6060b2816b02d2 0x266416c895d0521 0x1ed429f88690326 0x34412c8a3f0922) (w 0x5ac0b488450e62 0x20ec3b1818102ca 0x5ac0b2816901b2 0x6f6524877a8303)) (q (w 0x64c29584dd0efe 0x1cc412c80d10a7e 0x20ec3b18491091a 0x5ac0b2816901b2) (w 0x7ec549818083f7 0x1a040988acc8303 0x7ee39e86f1090a 0x1240f187011291)))))) (q (q (q (q (q (w 0xa5419e81fb0dc6 0x123c4048033033e 0x26b40f141fb891a 0x8be247848d0092) (w 0xcdc16c83830be5 0x5bc14c81e30062 0x27c425584a9108a 0x17440fd822f0e92)) (q (w 0x14a441e88690b16 0xcc0cf87970f6a 0x36441d81811012 0x5ac0b2848f091a) (w 0x366196876302d2 0x1af20c0c3e71365 0x3640b580e70f26 0x7ee38f8211016a))) (q (q (w 0x1cc412c860b08a5 0x3143db421181b2 0x9640fd883b0422 0x5a40b581650e62) (w 0x1dfc32581bc83f7 0x1e6c0cf852b0066 0x6f624681fb0922 0x10e407088ef0a91)) (q (w 0x6f412982630d7e 0x6f638f80d903f6 0x232a0fdc4390a91 0x67c39442118cce) (w 0x1c7c33381fb0d7e 0x18c41c3419f81b2 0x67c019864b0ef6 0x1afc13182110832)))) (q (q (q (w 0x1244246866703f6 0x1d220cfc71f01b2 0x21e43bd829f1392 0x5bc1008a711346) (w 0x185c295861b0efe 0x202451f87970f36 0x1c7c06c848f091a 0x6f4422873104b2)) (q (w 0x67c0b2816b02d2 0xcc4478386837b 0x67c3988259037a 0x6f6404871e833f) (w 0x4ac06c88650db5 0x222c0e941fb833e 0x4ac35080df0122 0x7ec21c816b033e))) (q (q (w 0x211206cc0d90e3e 0x1a8404d80ad0772 0x5a40b581650456 0x1a820cfc797107a) (w 0x5ac0b287091116 0x4bc38f416b82d2 0x7ee06c876d092a 0x114c1ed83dd05e9)) (q (w 0xfdc10a81f5033e 0x1cf437884850bba 0x66c12c80d90eda 0xcc50289550ef6) (w 0x5940b587310922 0xa64255816f02d2 0x123c0fd87770952 0x7ec3bb81bd091a))))) (q (q (q (q (w 0x11e206cc48f091a 0x1f220b2c36b02a6 0x5a606c83bf07c6 0x1f220b5c0d9052d) (w 0x3643d4419f81b2 0x7ee06c87fe837b 0x23f2108c0d91069 0x3643e2422f81b2)) (q (w 0xa5606c89288523 0x1e2a0b6c0d902d9 0x3641d5429781b2 0xb7e06c87c6853b) (w 0xe7a177c0d91189 0x3644af42f581b2 0xc1e06c854c85f3 0x288a185c0d91259))) (q (q (w 0x36410c430d81b2 0xcb606c8a648433 0x23c21abc0d90735 0x36421f435d81b2) (w 0xda606c837286c7 0xba1b7c0d9149d 0x3640e7402f81b2 0xdce06c87ce839f)) (q (w 0x81202cc0d900b1 0x364450420581b2 0xe1e06c89e286f3 0x2b021c7c0d91591) (w 0x3643ee439b81b2 0x1ae06c806a873f 0x264a036c0d900d9 0x266c19440d981b2)))) (q (q (q (w 0xece4ad82788757 0x163c15889f70659 0xa04416432d85e2 0x50c0e5427f84fe) (w 0x44c06288da8287 0x209a042c09b010a 0x67a0e5c58f052e 0x67e158858f07c2)) (q (w 0x452140c0e9035d 0x84a14bc03f019e 0x11e20e6c933039a 0x7d429e42138872) (w 0xc36205830c877f 0x61c31d870702d9 0xe2404a4187835a 0x107c3cf891c812b))) (q (q (w 0x163c16a89f08797 0x2ce059896885ab 0x2bc06b887d11ad 0x55c38e84a087c3) (w 0x162c2ba804903c6 0xb7a1f5c27f0a52 0x2c2e243ed8136 0x1f6c2f383d5003a)) (q (w 0x9fc1c182f70e2e 0x127415d851c87ab 0x2bc09343ef896e 0x743fb85b287e3) (w 0x22a428184030812 0x9fc1c183d907a6 0x57427b86f2803b 0x974405440182ae))))))) (q (q (q (q (q (q (w 0x9fc4c0425d885a 0x82c27c850e8817 0x249c4a4420b82c2 0xf9c0a780bc887f) (w 0x99c476445d8122 0x6dc4fd895688e7 0x1f6c29f87050ac2 0x1b843be86f70f7e)) (q (w 0x2ac401686c50e6e 0x394062847784fe 0x1ef2242c0df01d2 0x20da191c90f0646) (w 0x123639b802d0fae 0x10e4247ca990ee5 0x86c03e814d03a6 0x53c3064491890a))) (q (q (w 0x1efc2e985f1115e 0x228a24bc74f0f06 0x1f40b0849702fa 0x59c0f844978106) (w 0xe424b8a6102ee 0x1234248868700aa 0x1d743a78737042a 0xf9201cc6e10436)) (q (w 0x5340e9816784b2 0x208439f86650d8a 0xcc50187b50aea 0x85424286e10072) (w 0xe610d873700fa 0xc43b9860d097d 0x4a40a4812b028e 0x20c242803910ca)))) (q (q (q (w 0x1a9c392874f0116 0xe417a88e48073 0xe60458083090a 0x8543c1847d1519) (w 0x121404588db0f0a 0xcc52d881c8437 0x1c9446d87370fda 0xe404182150436)) (q (w 0x1c9201cc08b090a 0x11da01cc039043e 0xcc43ef421b8fae 0x1c9223bc89302fa) (w 0x1ec3f7448d94de 0x124601888ac80f7 0x162c456867b07ed 0x1e1224bc27f0a52))) (q (q (w 0x199c04644ab88fa 0x1234242821b0122 0x1b201cc0a50072 0xe4353406d80d6) (w 0x52424740398e4a 0xe4242848d8e4a 0x205425140398d4e 0x1f6409d8aa508ca)) (q (w 0xb601686c50e6e 0x1da40c089cd0eb9 0xb43b986c50e6e 0x31404480e301ae) (w 0x109c0518039091a 0x35c36280390ed2 0x20da016c725091a 0xb435340a384be))))) (q (q (q (q (w 0x1d40358072805b 0x1eda035c36b005e 0xe401686e100ca 0x29bc39b82590e6e) (w 0x60644e80fe80eb 0x4ac052806d0122 0xb403a8ac50d4e 0xd8c23681ba84bf)) (q (w 0x2940488ac504be 0x1d601680750d4e 0x1c9212fc0a708b9 0xb410d407580ea) (w 0x86e03a87251526 0x1d74236c3831049 0x1b8436287690436 0x1d601680750072))) (q (q (w 0x182210dc27f1105 0x9fc29a448584fe 0xe13f8002891b 0x14ea247c27f0a71) (w 0x9fc2db44a384fe 0xa2e13f828a896f 0x211a25fc27f0b75 0x9fc2de44e184fe)) (q (w 0x13de13f857289e7 0x14ca27cc27f0a5d 0x9fc2fb451b84fe 0x14ce13f89068a5f) (w 0x234a29ac27f0ce5 0x9fc328453984fe 0x152613f862e8a77 0x28322a6c27f1461)))) (q (q (q (w 0x9fc522455b84fe 0x15c613f8a6c8adf 0xc822b9c27f0ca9 0x9fc4d2432184fe) (w 0x128613f84a08b63 0x201a120c27f0481 0x9fc45345b384fe 0xd0613f83408b6f)) (q (w 0x3ba2dcc27f0b85 0x9fc1a140ef84fe 0x16ee13f8acc8687 0x10120dfc27f037d) (w 0x9fc18e440584fe 0x16f613f8984863b 0x26f21a9c27f06a5 0x9fc20d45bf84fe))) (q (q (w 0x170e13f8a548837 0xb5a15ec27f0579 0x41c51b427f84fe 0x3ae08380ea85af) (w 0x7822e2c1f7102d 0x45411cc2790472 0x15d42b085af0b1a 0x14ac3f845d98f7e)) (q (w 0x17de063853e8be7 0x18063cd82010ce9 0xe661cc839d0179 0x2321cec4f909c1) (w 0xec0f04605842a 0x98429b460983ee 0x20ac369460b8f36 0x15ee28d857a8c1b)))))) (q (q (q (q (q (w 0x119230ec4f90a6d 0x179440a83b7139e 0x2322f2c5a50b5a 0x4d4366408d8206) (w 0x18b620c86588207 0xd6e27b85d706b5 0x13de14f8ac30f7d 0xca058c0b1073d)) (q (w 0xf3c39d439f8fda 0xc9c17e88328baf 0x18be3df85d3067e 0x2c15d84f90835) (w 0xa5c1fe8325064e 0x28628d80a0864b 0xca1fec41f0cc5 0x12842ba451b8fca))) (q (q (w 0x174c25884ac8c63 0x3d2256c7bf1466 0x163a31bc453084e 0x1cb20b4c2df02d2) (w 0xca03dc77100f6 0x2ab43b7463b8fbe 0x40e081872c8c97 0x10f414e801701b1)) (q (w 0x40411081d2887b 0x2441c68a0b087a 0x1fc42c482250256 0x17020e9c58901be) (w 0x8861c6845907ce 0x88421ec43913ad 0x4ac0aa81d3071a 0x4ac481806882ab)))) (q (q (q (w 0xbe4117888083a7 0xec2110c06906e2 0x884336825f84be 0xc4c4bb422183a6) (w 0x22040b5430f861e 0x8942c4812b061e 0x74c11082c70112 0xcf42374371877a)) (q (w 0xa641e18155081e 0x8c21dec1d30442 0x10d450e84a71556 0x6f41898311077a) (w 0x2b41b883c703f6 0x5542c482250256 0xb1c15a81d30442 0x8c6044830e83f7))) (q (q (w 0xf320fdc1fb00d1 0x6f42c4812b0462 0x8940fd80a7044a 0x5aa15ac1d30442) (w 0xf1400b83890462 0x7ec15a80a70b3a 0x1fc42c482250256 0x8920fdc1d30442)) (q (w 0x74c3f883731062 0x26fa0fdc22103f6 0xd8c110c8e70556 0xec41f3823188f2) (w 0xaae095866d0fe2 0xd8c15ac12d01e9 0x4ac23c82211522 0xca110c1d303f6))))) (q (q (q (q (w 0x264438d430f8e1e 0xc4e02780328623 0x4d411f82150621 0x25d21b8c7b51042) (w 0x40c1b886d712c6 0x74c1108155081e 0x10d412c8a9c8443 0x25b21c4c0d106e3)) (q (w 0x4bc36b838905da 0x5ac0aa840f0206 0xf9c01983e907c6 0xbb603481d30442) (w 0x13c039820d0a59 0x5ac015812b05da 0x7ec15583e907c6 0x74c11083e70b12))) (q (q (w 0x58c0b0826880e7 0xcec42c804f039a 0x58614684410056 0x14ac0b0822f0461) (w 0xaac039822508b2 0x1ce0fd81d30256 0x74c0b0c0ab0449 0x270416680d882c7)) (q (w 0x11e4327828d051e 0x7ec0aa812b07ce 0x193a0e6c16300e6 0x139c2408945051a) (w 0x1cc1d7865313c2 0x7340e9810302aa 0x8d422383108443 0x11f44ca8513042a)))) (q (q (q (w 0x1ed44558627086a 0x8341078a04845f 0x1474258852d0a1e 0x12040fd8221079e) (w 0x278411784e70fe2 0x192c1d786490ca6 0x55420780730786 0x74c0b181cd0206)) (q (w 0x58e29e84f280e7 0xf1c0b5808913c9 0x73605380911062 0xd8c107c9750205) (w 0x6ea110c41903a6 0x210c4f0422f87d2 0x26da118c4e70f6a 0x140c2e985f508c2))) (q (q (w 0x20fc03442358f7e 0xc6416c82350066 0xf341e182990462 0x21c0bf8103081e) (w 0x3fc1f380c50112 0x5ac110802b039a 0x74c0aa812b045e 0x1cc41880a703f6)) (q (w 0x11743f841558122 0x55605381d302aa 0x3d423c812d1521 0x5542c483e707f6) (w 0x1cc0fd81d30256 0x556106803280e7 0x1ce0e9807302c1 0x25e04b826501f9)))))))) (q (q (q (q (q (q (q (w 0x4ac014826703a1 0x1fc42c4822500e6 0x5b400a89888053 0x1cc09580dd012e) (w 0xa43f88589044a 0x5b410e8094812f 0x2440dd801502d6 0x6f406c80dd014e)) (q (w 0x1fc401480970056 0x1cc09582250b12 0x24c00b8362802b 0x22c03f84790176) (w 0x20c41e382f90112 0xf9c039812b014e 0x58400a825f002a 0x5609580730c86))) (q (q (w 0x1b0a014c1f90c61 0x10d4352813b072e 0xca039c12b08b6 0x172417440938236) (w 0xae42344095891a 0x10ac2b885b70772 0x13842da82a6812f 0x2ee067827c814f)) (q (w 0x36625f86230975 0x3f601180250b35 0xca08dc5350df5 0xc8c38b413b834e) (w 0x2612a800882c3 0x265a0c3c1870065 0x24e20d3c44d04fe 0x16d420d41cd84b2)))) (q (q (q (w 0x17ac31c82b91002 0x7ee3df873b0f7a 0x1cea110c80f0da5 0x2434019422f8832) (w 0x8d63d3875e8463 0x13e40af825514d1 0x1f4408b809d091e 0x11a406686070b5e)) (q (w 0xfd433a83490b46 0x97e38a86e50e3a 0x1cac134ca2f0cc1 0x9fe1eb891c84fb) (w 0x214c2db809d0945 0x30a147c1fb07aa 0xd443de40c3840e 0x21ec47986d4840f))) (q (q (w 0x9ec38c42a78da6 0x18b423c42ab8e46 0x18e42f383cf0212 0xe0c3df85eb0256) (w 0x5640ab81e48573 0xbb600c86ae859b 0x270c14780210cbd 0x1efc2fa871b0e22)) (q (w 0xe0c3da88ab156a 0x1743da88ab0eaa 0xc461c184e28043 0x174388884104bd) (w 0x79440c81e284bf 0x20cc18f84068633 0xc8e04d87ec863f 0x2b44d3433b8fb6))))) (q (q (q (q (w 0x9f43308693079e 0xcec11a817d01a2 0x45420f831e8713 0x1c6c18fc7bf0ac2) (w 0x14343da88691386 0xee61e78474872f 0xe5e28683970e31 0x278447989d103dd)) (q (w 0x34447a840905b6 0x17420781030706 0x13f424a8397002a 0x1ed442188691042) (w 0xf6c27941ef820e 0x112c330844712f6 0x1fa411a872f129e 0x1efc40a85610fca))) (q (q (w 0x7bc0198049059a 0x23ca16dc5750b1a 0xe5e251861108fe 0x189447a82e1013a) (w 0x5402e81030706 0x1ed4434849505b6 0xb343df8561020e 0x16340f780330092)) (q (w 0x13e42f742db8aea 0x3c0f643bd801a 0x18d42e5848f05d2 0xef445681e50476) (w 0x1f944488239019a 0x1d7c207872b0c5e 0x12416682db0ec2 0x16bc2c681ef0066)))) (q (q (q (w 0x15d445585610ba6 0x125408387b50f7e 0x8fa0f7c52b0636 0x1e742af8821006a) (w 0x14ac20740358646 0xc41f6423b820e 0xa3c4318336847f 0xe0c4cc8ab505b2)) (q (w 0xdc16f805d0eaa 0x22ac04d8031007a 0x1ed400d865f10d2 0xca01bc0d1092a) (w 0x41c475833b0fea 0x7142a442db83de 0x1fcc15f830107b6 0x1cb4525866107fa))) (q (q (w 0x210c1c48033006e 0xb6c0f784fd0f6a 0x8d20e2c52b098e 0xcec49180d104d2) (w 0xb9402e426982fa 0x9fc20f873b05cb 0x9a401980370e5a 0xb6c0f787bf102a)) (q (w 0xde29581c50906 0x1c4400d823f0cbd 0x7142958020838b 0x7bc24a80370e2a) (w 0x8fe15b8338806f 0x9a644380350065 0x12bc19c816f0921 0xf8c02c894084ff)))))) (q (q (q (q (q (w 0xac434d8169037a 0x18c55540598b1e 0x294551814d0456 0x29aa029c33900a6) (w 0x24542618a85126e 0x1a6c0298a010c36 0x202c20c825d0d72 0x16402e89830ebe)) (q (w 0x181a029c72b04b2 0xdb4408867d15a2 0xcc3af8053067a 0x14ac395805900ba) (w 0x3408b4053820e 0x17bc24b85730642 0x205c54e87d10df6 0x14c3b3819b0aea))) (q (q (w 0x1d84376850d0066 0x7bc3a1872b04b2 0xde01b8719006e 0x14e083852b0785) (w 0x2f202cc52b0205 0x6020a6c0a5079e 0x2f40318293039e 0x8fc04880a50172)) (q (w 0xdb40958091029a 0x89400a805d0706 0x8ec02c80d10a56 0x14c07581070be6) (w 0xca031c03703de 0x18c03440bd86e2 0xddc04c4037806e 0x18e1b6804f041a)))) (q (q (q (w 0x174c01983250675 0x1efc36088330ac2 0x1cb439b834711f6 0x1cac39786e70e4e) (w 0x34401a851a829b 0x73e19d80328303 0xf4021828f0141 0xd401980290036)) (q (w 0x6043a787470dd2 0x73a00dc0d1092a 0x6c3a280358fca 0x5f4557401b81a2) (w 0x1a6c019805d015a 0xd1c47d86c1157e 0x6c3a187690ebe 0x292a00dc037029a))) (q (q (w 0x1c9c3968737068e 0x1efc2fa831e8143 0x6c050871501a2 0x1c6400d871b006e) (w 0x1a3c497401b8036 0x444014892e8143 0x1cdc01a80a1029b 0xdc39786e70e4e)) (q (w 0x6431b40a184d2 0x6c050871104b2 0x1da40e6872a8037 0x6c38c85750b5e) (w 0xd54364401b806e 0x5a434940a18402 0x1c5c1ea803100ba 0x534373831b092a))))) (q (q (q (q (w 0x1720a6c6e70e5e 0xc401e82df051e 0x1f6c08a80330136 0x1efc2b0814d0676) (w 0x1b9c397831b092a 0xf3c2c78a2e829b 0x1cdc0a6872c82d3 0x19dc2dd892e829b)) (q (w 0x291a0c0c6e70e5e 0xc4349815300d6 0x60428680330052 0x1cbc2ba85af1272) (w 0x1cac0a687370dce 0x1720a6c01b006e 0x54e1e783d70b1e 0x7320e7c2690299))) (q (q (w 0x1da40f7c5750b5e 0x53601b814d039e 0x73e0a680370e49 0xc6c24a81c50041) (w 0x53438c814d0036 0x7160a687108043 0x836300825705d9 0x67c19b89b500b9)) (q (w 0x1efc32f85f50062 0x714106836b01a2 0x840a6801b039e 0x267200dc14d0e32) (w 0x11ec0c98523088a 0xebc479853f0ca6 0x1da4468802184b2 0x41c3a7873700ca)))) (q (q (q (w 0x6c00a805d006e 0x78c04d822c80cb 0x28b401989b70536 0x9cc13b8837042a) (w 0x1f442c68135020e 0xa8431c414d8aea 0x11fc3078485091e 0x9ec479897105c2)) (q (w 0x1c9c3df85eb0bea 0x67e1c1872f0dce 0xaec00583d3014d 0xa6c2f382f70232) (w 0x102417e85750fa2 0x19641c187bf0bea 0x1fbc01383968017 0x2c087809d03c2))) (q (q (w 0x2ad4286803303f2 0x17d445584090eaa 0x15d43df87b50b1a 0x1940cf80d10706) (w 0x125400d801500ba 0x186c0248910814f 0x1634286803303f2 0x19405387430aea)) (q (w 0x147a032c01b00d2 0x2743f781e1004e 0xcc0fc800b021e 0x17d4204850d05fa) (w 0x15d43df86590b1a 0x5402e8383092a 0x41c081831b004f 0x4d43b9876b0dde))))))) (q (q (q (q (w 0x41c207823500d2 0x19400d8135006e 0x1dc00b8290814f 0xae423d806d0532) (w 0xdac01788f3014a 0x17409586770d26 0x9a00bc0eb002a 0x1ed44558755156a)) (q (w 0x5402e83830636 0x29c03a801701a2 0xdc00d813100ca 0x78a00bc01b00d2) (w 0x15d42c680690b56 0xc4027803303f2 0x10dc50d869b00d6 0x19405380170ed2))) (q (q (w 0xdc083801b0256 0x12242458504802f 0x13c0be87de8037 0xf641e985b2804f) (w 0x1a4c027806a805f 0x10ac23340378cee 0x156c3314065867e 0x18bc0fa86fb07be)) (q (w 0x14340198a5d0942 0x1b9c393872d0896 0x13f426381070e5e 0x1ae1d785fd0aea) (w 0x205a036c1db0a7d 0x1d1c37483210bde 0x114a053c0490086 0x7d412c807980f2)))) (q (q (q (w 0x16bc05382cd0472 0xebc32985750b1a 0x9640368816833f 0x1434019819f022a) (w 0x131c2ba87d100d6 0x2a54517406b89fa 0x210c03c406d879e 0x1ac38840798abe)) (q (w 0x68c2478582838b 0x1f442e983b88347 0x73e2ba87bf0f7a 0x249404d885704bd) (w 0x3cc33a81fd00f2 0x13f426380170dca 0x205c0e2825900d6 0x8360358715038a))) (q (q (w 0x1c6a0cfc19f0fc9 0x472106c06b041a 0xa2c1eb860f0bc2 0x112c21480f90ab6) (w 0x1e9440a852500ca 0x16a42d686411086 0x47638e85a50b4e 0x259410181c30cd1)) (q (w 0x1c743728259023a 0x67c26383f9092a 0x83402d81c5098e 0x1c5400b84fd00d6) (w 0x1ae035871b00d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220454363152390),(2,45195780318025012126042923592916803598),(4,6125540270296214944489640691056674),(5,252569994517407202232112463894),(9,12987016787981905813536),(10,1761313),(11,127008224264223),(12,15100985501),(13,202317723639856),(14,57495885390120745364395843255892459526),(16,71032435610567158234832922),(19,70730683775565250262589585),(20,34155843964615892427595790),(22,16107430000),(23,247617025360659108903355252752),(25,1425454),(26,8523219964218478682138),(27,557135586452563194090606772240),(28,16107921520),(41,1085480765128712223),(44,1085469775381348385),(46,1753174),(47,1657386792527913008),(48,1657386792527913007),(49,596757828733772546174040121489),(50,1585320400450592800),(51,15033172026),(52,1490977),(53,596758131850860333597915873311),(54,8265127735607136297018),(55,4132561623150680703010),(56,208914390409261),(57,128649974784033),(58,16107970672),(60,10588935559745691287586),(61,70730425426523139070091278),(66,86446867058562757462065183),(70,65894464019793467095040148),(71,1491103),(73,113810192195630),(74,32039854976035746496987142),(75,8276094731444385803449840840212502),(76,596757828733772546724802691217),(80,1855545175393435665),(81,824241199207899162),(83,62261856637640876977512463),(85,15101255832),(88,127008291610783),(89,1040451924875927735),(91,1008908581581832225),(93,17614299410440977953203345825040949275),(94,70730425372514029140189210),(95,7969754632302258978961),(96,67707889642707956456177696),(97,8892366574258851537069),(108,33853797224887239108558920),(117,932345738648887327),(119,386577386038335467288713005502982875488282),(120,83572548313137),(121,1777846),(122,1277980),(124,930985919799928525357077692488),(126,58830448975883),(129,1008908581716049953),(130,8523359635189951356974),(134,1058466322915647503),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,1288046537603203086),(141,247615512727464894893350150150),(143,85772108693537),(144,6577381461),(151,15436537953),(153,1008893188151312417),(156,12281339943),(157,102815948431406),(158,123155772473377),(161,788217356501598353),(164,1013410532143874201),(166,4685791277847567292596158418116634),(169,127007485337689),(170,132503030603822),(175,222108060057634),(176,29319698144468330805977110),(177,3689727158896883499042),(178,8302025743848468324497),(179,1810491),(180,8523404682182280290362),(181,14228750536),(182,12081004712),(185,215507366371334),(186,161635054706694),(191,127008023109787),(192,69822329095778155331059743),(193,15975704552955713871886),(194,62129588461610),(195,1058448727105191982),(197,8855477611151066710158),(199,70730646931632093518160014),(200,8892371075658583056529),(202,58830785044567),(207,510065150019591443311065563167),(208,10994520702001000833034),(209,32038231518424479794544646),(210,10994736881380184383498),(211,247617327665905495750696239135),(215,1058448729051619482),(216,1085494515534741673),(217,1085494518957334697),(221,65289410557456870878118033),(222,119311441690777),(223,940945655201708124362408263714),(224,12282224673),(227,4132561623150680743970),(228,842272098311438490),(229,1040453024387555530),(230,11806956639300933345312),(231,64983341832968020840144913),(232,6936818032816577257612),(233,1302561),(234,1080993118353318063),(235,8892389092256384262289),(238,3288653839),(239,1360149213027319846),(243,1035948325248549047),(246,12322780866295170981919),(247,1040432126820311072),(253,252569994738786168058883457056),(257,33853612518726032263757840),(258,132503232192687),(259,508960090112991264),(261,72846414752957380297089193),(263,1008908581716328481),(264,123709286916303),(265,8302021240248908120221),(267,20535787571),(268,1040434330542112918),(269,481940138864500742),(272,69521278372140895468978206),(274,123155906756641),(275,100615380688935),(279,121502545149984),(280,1058470170803527726),(282,8265123232001669980187),(284,792372901218956279758641651726),(285,1085487363003785247),(286,777458384895057663468281143342),(288,264949393766436764474786701338),(289,806229552631603247),(292,846779545692618903),(301,886437612163975312065207517214),(302,436897546326245405),(309,1053968771675086944),(310,58830784872486),(314,2176927492972508094490),(317,481935193746825247),(318,67707889642707952496754720),(319,6125859696912937899834266526113839),(320,1058466321506164911),(325,1805998431794724936),(328,1080990919330169030),(330,123709622419609),(331,10551947481160811274251),(333,10551893420373029634070),(334,121510733349021),(338,59485062437019639940397353020015870024),(339,8634058128873185140766),(340,1053963273782280396),(341,8634058111276234170399),(346,10469253151),(348,68009751608732953795108895),(350,940864656544559606955720015900),(354,481935193209544730),(356,436899195660927008),(357,1441184319505956881),(358,166029410197518),(359,1058466323519627465),(361,65289705903524282327285908),(362,1040455773166624969),(363,981886983817388059),(368,12765556771658379026443),(369,12765628834200420605963),(370,127007485272150),(371,463920795304517711),(374,15100985372),(375,986402131404865678),(377,4787230566592869173743951543910560),(378,8523382168583801094294),(379,50033685356566),(380,123709286916241),(385,15100985503),(387,1013431426891784399),(388,66194370657973198062354454),(389,121510599155912),(390,8154447287109207810198),(391,1085481321059459118),(392,50033618018333),(393,113809185431598),(394,126458401571015),(395,8855148782952561377310),(396,91282754872004453815599118),(398,4169455106347344609312),(400,14351832620417824284678),(403,1504246261309063182),(404,1504246261309030414),(405,1504245711217672206),(406,8892389116448727556303),(410,936862531476611143),(413,8523220016995036815386),(416,15053052125886106181711),(417,123323420558933362301591584),(418,62127709167649),(425,30226724523534539154522129),(427,8670956116774760267930),(429,277328795487568756363026300944),(430,123709890977992),(431,1085496716705767622),(432,15033630753),(433,123709890822301),(436,132505379938449),(439,103916399558813),(441,116562259992721),(444,8523382166934332252302),(450,1522266157846528083),(451,1058466322848104590),(455,120410819068061),(460,959382729845317782),(461,1058466323519627468),(462,30226244885683268952866822),(463,127005875159086),(464,1657386792460615727),(465,111230030895630445860749342),(466,73752592536779443454320793),(468,123709756268697),(469,6774572423133787505701355407032334),(471,413),(472,86871888756769),(473,96722920717973624549802014),(474,1540279456911474758),(475,1540279456911474710),(477,1540278906820018198),(478,30224953482975578148757514),(479,1842027226464641058),(481,1008919576832491553),(485,486442092177588256),(495,4132561623149539852322),(496,927842140230508701),(498,1810492),(501,6714970653592272502815),(503,1693550279385694281),(504,100616052662414),(507,26391433527334),(510,7248552027),(511,1053965465220816927),(512,1612415116274950179),(513,1558296054712647754),(514,30830966076933064280522758),(515,1558296054712582170),(516,1558295504352788506),(517,247614305093061503704348508170),(518,12618036867212570648598),(519,1008926173902356513),(522,990912328102273181),(526,1945599024791339022),(538,1053965468711075873),(539,981871590655082529),(542,123709756686493),(543,360331405596942367),(545,53332421509149),(547,6510305340),(548,106393072887286448926679072),(549,1585320400450560032),(550,28723388447),(551,124829265653040831970082903),(552,1080992568462647392),(553,753724),(554,100949106358957323512569887),(555,1080977165501472815),(559,12550840477),(561,53332488675408),(562,1585320401323098144),(563,1585320401323032608),(565,226505905627196),(566,50033617788957),(568,1657386792192172049),(569,129205167038621),(571,579425762190501391540126408879),(576,1884387),(577,1917155),(578,1824012830639841356),(583,222653386407942),(585,2007220),(587,264949393729489237530288341023),(591,12618554814704822829078),(592,1072086298937728802744458010638),(594,1085494517682487497),(597,1080992560946405475),(598,69821590910728050070388750),(602,1878059874660343890),(603,1787984033285242952),(607,1824012830304206920),(610,8670811983992618975386),(612,972895727750733974),(618,1360149213027287054),(624,1747451636638908488),(633,1837523629186318408),(634,1080990919330308294),(635,463918595677175822),(636,213857293385734),(637,131957301805228),(640,1585320400987095069),(644,1657386792259289121),(645,927828394321231905),(646,15503646895),(652,118210788810902),(659,120960977658043),(660,424),(663,247617025508246573941046968348),(664,1035945575932575886),(665,508966686914314274),(666,14942272545964605792262),(667,213311967035426),(668,3800479664988381044746),(669,3874280172425214001186),(670,224856839127074),(671,32989308600346),(672,3481969),(673,788217356233130129),(674,3547451),(675,3984911101120263831612),(676,33853944816845430664527916),(677,3514641),(678,13872460510116698554402),(679,30831297969690008747261958),(681,3318039),(682,3318043),(683,10671595673),(684,3514653),(685,1824012831176761416),(686,3383583),(688,3514655),(689,1842034377182969890),(692,158886141460514),(693,3350817),(694,216060746104866),(695,747746009124579027384191434758),(696,1837523630058872904),(697,1823983689890258959),(698,432),(699,8854941604723439501356),(700,3186983),(701,162180246880262),(703,3186987),(704,3911160128880882573322),(706,3350827),(707,927828394320977935),(708,123155906789409),(709,3481903),(710,3547439),(711,127008090284239),(712,3186995),(715,3350835),(716,1657386792259280913),(719,1013397337870090382),(720,116009215451293),(725,1499175),(727,3547457),(728,940868283690998372712560861256),(732,34155844189823364875296802),(734,261236818215780358),(735,3689785715037888290850),(737,14020034448961472790562),(738,32438747398161),(739,62126366777376),(743,50031000551453),(744,3481935),(745,3514703),(746,3652847183197546840074),(747,119303521927200),(748,2176931999320511864846),(749,3285329),(750,481918149437308975),(751,1008926173902381086),(753,3318099),(754,794823699591872109683300106262),(755,47834259308566),(756,100615985512590),(757,3514711),(758,213862125977699),(759,1747451634289860642),(760,12322888959833724805134),(761,132501755527201),(762,3514715),(763,270248416054075421),(764,3318109),(765,8265105217602086977568),(767,34156102444244794721402912),(769,1085494518957400233),(770,945840594210684979),(772,1360130521329647633),(773,1747451634222645280),(774,846820508149572248926469472278),(777,8855364983771751915550),(778,981870487184031777),(779,3449191),(780,3481959),(781,1499302),(782,450384154274643974),(784,114363101438023),(787,3416427),(788,3481963),(789,53332219920413),(792,30224916589484681816432654),(795,10469728316),(796,1540281106246066246),(797,1053944578527313966),(798,111229661915688235847770129),(799,32438814507037),(800,3383667),(802,3449203),(803,7584186472),(805,1035951070201561121),(806,53332219789341),(811,58830784905258),(812,50583642497050),(813,12282355881),(816,53332421574688),(817,884828),(819,1728695),(821,1053945129088696474),(822,86871620321313),(839,355810211233259542),(842,788217356300238993),(844,1013410532143865998),(853,132503634182202),(854,1630431714076123171),(857,70730425516595134570651674),(859,100617059360865),(864,508960089575907360),(871,1008920126656004129),(893,1819509228327788578),(894,1058448728716075162),(896,127558851551271),(897,1035946125621125270),(899,102816485294234),(901,16174727264),(902,25502122043),(903,1085481321395208337),(907,17594266599438),(916,3221487645),(924,65894057930196371574030368),(925,53332488683552),(936,886435798775263908914981978191),(938,203424282624101),(939,91282754466637057448337422),(940,10551803340134145040406),(963,11142617126028152455182),(964,196819561537571),(966,113813010628689),(967,103371644061157803948630038),(968,24832008290),(970,1035946125621125279),(971,420),(972,14429937823),(973,4026925088),(976,1058449279075868826),(977,1035927981598785678),(981,1022419932032606358),(983,206715770167384),(984,8486484160886587252763),(985,128657021952174),(986,416),(988,7584145496),(989,1490974),(990,53332220182560),(991,428),(992,1540347076943732806),(993,827043686533867342118183862342),(997,1053962173465280654),(998,62129319837744),(1000,3547423),(1001,129758144512043),(1005,17594266632214),(1007,1053944579131490446),(1008,1585320401323089952),(1009,12282380311),(1010,355810211233259546),(1011,93468958605373),(1013,127005875388585),(1015,11142315338119512449038),(1016,123155906691105),(1020,1013423728900579470),(1021,1013406134097330321),(1022,968374535870169230),(1025,113260167282749),(1026,1085496717980590253),(1028,1044962122311065775),(1029,436899747295887392),(1030,127008761258150),(1034,3514721),(1035,3959816224),(1037,120408805466145),(1038,3959832618),(1039,3383643),(1041,86322065391674),(1043,1040449725382910154),(1044,1035907085977788447),(1046,802898),(1049,53332488618016),(1052,8670987648019868377263),(1055,1040432131183337622),(1056,123159665098841),(1057,3416445),(1060,671794),(1061,12617998506),(1062,102815008759950),(1063,102815075917977),(1064,1058442131310518414),(1066,1040455773099507878),(1069,8597218666330316988586),(1071,932341340804694166),(1072,206714092265545),(1074,120408805474463),(1075,15975704609030874193934),(1076,3416411),(1077,1040428282691272873),(1078,106393072869272050417238048),(1079,1044962120432017583),(1080,1035947767908458579),(1081,106394327491067840591265824),(1082,1035930179346415677),(1083,409845160357371918),(1084,1612350795918393382),(1085,1053929181136314398),(1086,100615985537169),(1087,53330273763357),(1090,8486340030308973068315),(1092,12550856854),(1093,12550856857),(1094,123159933321309),(1095,62126433886240),(1097,1040455772025577647),(1098,986375740105891990),(1099,1053962723422486682),(1100,103366643867802),(1101,842269349196734606),(1103,7584178235),(1110,11142315338119445266446),(1111,6198826668829495689360),(1112,927841589400035343),(1113,824254950418817166),(1114,7584178268),(1115,1008893738108059706),(1116,247614305056154502556540813318),(1118,1013397337601654926),(1119,123159933321276),(1120,1058448728581857422),(1121,846779544954421390),(1123,120410953302203),(1124,106393515834328600525152288),(1125,120960977617083),(1126,96218677321870),(1127,67707889516590669651984416),(1130,13208377722364716834895),(1132,1630427866859126826),(1133,1058466323049865370),(1134,1080959577744703520),(1135,131951059410991),(1136,1008885487811043375),(1137,4132561623149539893282),(1140,7600761199081552543776),(1141,8043708259925788049435),(1145,6577414231),(1146,104576031409769848825667615),(1147,120410617782426),(1148,1058470170803519662),(1149,508960090113040416),(1152,747788327911460538984306098190),(1153,12282232991),(1154,103371644007166285533864018),(1156,128658296979555),(1157,96768432914478),(1159,48384350666774),(1161,1058466322915647686),(1162,15235342503),(1163,12282405014),(1164,1540347076876484630),(1165,8634112167667311427626),(1166,1585320401255989280),(1167,8486488679886492393677),(1168,127007620407462),(1169,1040455773166624934),(1173,12765628834200219279389),(1175,15503646766),(1176,120410080772283),(1178,1040449725517127830),(1181,14429905077),(1182,123159664853081),(1187,114852085411485628506669090),(1189,8486466158589753508040),(1190,13577312604388260962351),(1192,1612350795918622790),(1193,1657386792259280973),(1195,10551803340134145040398),(1196,14765744330),(1197,1080950781651591198),(1200,981886983817895994),(1201,981871586695684126),(1202,175925820260384),(1207,8634058125577939419334),(1208,7584047181),(1209,129207314800733),(1210,753723),(1212,25233760344),(1214,129207783759947),(1215,24832008371),(1219,127000640020519),(1221,1013423729169260689),(1222,1441214006319906845),(1223,102816619479190),(1224,118209782366361),(1226,13355924651156800397354),(1228,1558295504688332826),(1231,1085496714558021798),(1232,2028466291749552967052931537059846),(1233,1612350796187099174),(1237,129207382008015),(1239,24832139314),(1240,13873572900874933174344),(1243,8265069173412978876431),(1244,1630361895557636173),(1245,208914793455708),(1250,1085494518957662409),(1251,10551893411576601034759),(1253,972895730301067417),(1256,1414190210337841178),(1257,129758144544970),(1259,120960977617053),(1260,1612347497450889254),(1261,13652112885101229686868),(1262,129207717552333),(1264,25502253115),(1267,981902380336005170),(1268,8006805749185011523600),(1269,103916131229846),(1270,100616052662429),(1271,1080993118353580239),(1273,932333094467485841),(1274,8486479672687237652682),(1276,120960977592525),(1278,824246703410593945),(1281,8855364983772758269967),(1282,8707921672960638042284),(1283,1040445877025063113),(1284,1752103671812636722),(1285,7933045805483725889684),(1287,12282224795),(1288,113811735830687),(1290,129205234262191),(1291,6510043165),(1295,124806650757288),(1296,1080992567254687822),(1298,103366643867818),(1299,118209782145054),(1300,132501755133982),(1301,14429905074),(1305,62129386946608),(1306,927840490828922958),(1308,8634004010904221769771),(1309,963220717485148571653146001480),(1310,1008905284121591904),(1315,12483526717),(1316,7584178236),(1317,53332421509152),(1318,127005875363993),(1320,8855473096552094556231),(1321,1504280895925338182),(1323,1053962166686457949),(1324,118209782366238),(1326,7600896314764337471503),(1329,463919145969901590),(1331,152834129715211),(1335,131953946189936),(1337,927827291655610446),(1338,3221479453),(1340,1053929181807083550),(1343,1080990919330291919),(1344,12550651934),(1345,123705662242846),(1346,12282405017),(1348,8670987648569691291822),(1351,1914121654074990606),(1353,14429937847),(1355,32438747373585),(1356,1966177),(1357,102815008759953),(1358,481918149437284378),(1359,116010759012502),(1362,115458788040793),(1363,91282533141757310917795854),(1364,1080987066475348001),(1366,1035914782559707169),(1369,1657386792527724591),(1371,50031738830877),(1372,53332421566496),(1373,123155772538913),(1374,1053968769124950074),(1375,53332153073696),(1378,1080950781652107297),(1379,8302025738900263403673),(1381,6174498845),(1383,8855446063958139985952),(1385,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187208ec049125d 0x223c021803d04aa 0xd1c36041c58052 0x1c7437281be841b) (w 0x1ae035852c845b 0x8fe0ba802303c9 0x25e416683210a6d 0x2740fa86490b1a)) (q (w 0x1f942ec83af0aea 0x5861eb804902c2 0x20fc54f808711b5 0xa744d5408782fa) (w 0xf5c117895884ab 0x8be178832d00ba 0x2562043cad3010d 0x8bc396825907ca))) (q (q (w 0x8be035801705e2 0xa436080310f19 0x97e39786e70e6e 0x1b042ec833d0219) (w 0xbc412f803903f2 0x1ac11780870066 0x37c35d410d802e 0x223c018825705de)) (q (w 0x1bbc3b587730052 0x21c019810d0e5a 0x5c03582f1045e 0x1f841d785fc810f) (w 0x10640e5805d021b 0x21c38d89ab05e2 0x114a035c01700d6 0x106421c8087948e)))) (q (q (q (w 0x8be295806a8397 0x3140be8a9f0825 0x1c5c01a80330136 0x1cdc08e81cb0052) (w 0x8bc39786e70e4e 0xe20e5c01700d6 0x143401985d903f2 0x72c00b822f023a)) (q (w 0x97c0f7874e84bf 0x1c440e5c22f0396 0x160401f895684bf 0x1efc29f81ff0ac2) (w 0x1f9438e8725102e 0x6407a8a47018e 0x97c38a806b098e 0x281a0e5c1cb045e))) (q (q (w 0x2564117c35d060e 0x1ac0e5825f85e2 0x1064386406b802e 0xedc1e9840a8397) (w 0x334209837d0bce 0x17ac2b0829b018a 0x4240a642698f7e 0x114c291830504d2)) (q (w 0xebc32981cb04b2 0x17400b850d0066 0x1dac37780150206 0x1ac08383c3026a) (w 0x9520a6c06b00d2 0xcca134c2f1094a 0x2562147c2ad06ce 0xbc4149c28f053a))))) (q (q (q (q (w 0x1fc42c48017029a 0x1e1a0a6c10700d6 0x2484437816f023a 0x162c1bd82d1058e) (w 0x2b144f4852908f2 0x14ac098812b0a16 0x41c09680f50872 0x53400b806b13ba)) (q (w 0xdd41c782f88537 0x1a4c15bc29508f2 0x4842a642c78872 0x782168c3af0c92) (w 0xcc08e819303f2 0xb4423d850d09ba 0x194c2c6852309ce 0x1a3412c83af0aea))) (q (q (w 0x534295805d0d4e 0xada08ec06b002a 0x47434b42b78872 0x4ac14d82c7056e) (w 0x1ac4ee812d01ea 0x1ac034814d002e 0x4b407a84391356 0x1ae00b806b029a)) (q (w 0xebc23186530b61 0x47614182870856 0x1cb2043c419010d 0x26dc456414d8fc2) (w 0x16340a687e10ee2 0xcc1d785750bfa 0x203402e880902de 0x120c08389c5097a)))) (q (q (q (w 0x17f43f0871a8507 0x2714141805d075e 0x272a141c06b0906 0xcc567887307d2) (w 0x1dca14dc2af1126 0x1743f087711376 0xebc2fe86530536 0x26ec391429b8906)) (q (w 0xa6c1d786530e4a 0x5c043829d0506 0x1064107841900d6 0x1b439d4087820e) (w 0x1b44d8420f8e5a 0x1254107855b0c46 0xebc324872d0e5e 0x1cb422688150896))) (q (q (w 0x2a7a036c4fd0e4e 0x314209820f8782 0x120c19d88930d6e 0x342bd81748507) (w 0x1a3c45680cd059a 0x12540cf80350092 0x1c5a0cfc5750b1a 0x29c1908497001a)) (q (w 0x96440b853f0bde 0x1d1c374874d0336 0x294c3ef419f833e 0x83c3a2841105b2) (w 0x5f414180c50532 0x67c019833b1126 0x5c043848309fa 0x5f603587bf0ba6)))))) (q (q (q (q (q (w 0x67c01982b31125 0x1b424184fd02fa 0xaa2036c01700d6 0x1ac00b806d051a) (w 0xd240e7406d810e 0x1c743728202810f 0xa244ed417d80e2 0xc1de85e1090e)) (q (w 0x1f94166800d019a 0x5f4024868f115a 0x19141d78653010e 0xe9c2ba858d0f2e) (w 0x1c8c388871b102e 0x13f400b83f90e2a 0x5f2043c06b00da 0x194c0b08abf0692))) (q (q (w 0x1c4438d8817075e 0x21c02e87150e46 0x1b603584fd00da 0x1c9c396820d0e6d) (w 0x1e141de88ac810f 0xb3406681f90efa 0x12401a868f0bb2 0x1d3a0b0c5750b1a)) (q (w 0x5843a386e9038a 0x1ac2868033010e 0xe54116408780da 0x17f4225801311f6) (w 0x1c941d786530c66 0x1b4043871b0e2a 0x1b60e185488027 0xcc024827700f5)))) (q (q (q (w 0xf0c03481350a1a 0x4e03581070026 0x112c27983db0685 0x15f40ba408780ca) (w 0x58602185730ade 0x10a428e82c101b1 0x5a439d87bd05fe 0x13f424a872f0e5a)) (q (w 0x1e6a06cc3af0c92 0x1b20b0c5d902c2 0x10a428e85230582 0x194c3248259102e) (w 0x1042036c2ff075e 0x11dc14c80c50f82 0x1efc2f588930676 0x5842a7849682fb))) (q (q (w 0x56c40e41618336 0xa64487809d02c2 0x5f4019827f0336 0x25e419e841900da) (w 0x12541eb8abf0fc2 0x17f42ba858d09fa 0x17406c83af0c92 0x1ac24180130166)) (q (w 0xa144d8406d802e 0x121430f80c70866 0x57c2b682410bf2 0x114c0388523060a) (w 0x1dc4377876b04b2 0x364059805d00da 0x13f400b83f9092a 0x4c1d786530c92))))) (q (q (q (q (w 0x3cc2c7406d80d6 0x36643080f88167 0x125455f87e107ae 0xebc32485fd09fa) (w 0x1b438d80b300ba 0xd442df406d8026 0x1b9c39685fb029a 0xebc2fe805d0e5e)) (q (w 0x29fc00b8039111e 0x1b428680330026 0xcc2e3806b0906 0x1b400b850d0072) (w 0xe442dc89648167 0xf5c4bc85a506f2 0x3e655f83af0c92 0xc402780290065))) (q (q (w 0x1c94050867501f2 0x19241eb89790dca 0x2cc388871b075e 0x5c0368a7f00ba) (w 0x1b6009806b0906 0x5ac2ee838b0c09 0x3fc15682530056 0x16340e5827f0202)) (q (w 0xcc1d785750ca6 0x4ac2418027014a 0x89404884350206 0x16243f8836d01be) (w 0x4c00b80690143 0x2ce036806b020e 0x1fbc129810b1539 0x24406f81f90202)))) (q (q (q (w 0x59c2c680270066 0x2cc3b9857500d2 0x16243f88435026a 0x1b409582250206) (w 0x5c009806b020e 0x55c0ef86f68027 0x1b62958012804f 0xa2059c0490051)) (q (w 0x1cbc373873714ba 0x29c3ed40f9820e 0x29e3df8561022e 0x3fe08385c71405) (w 0x1e140b0800d1159 0x8e416681f90efa 0x3e405380ff022a 0x1634036850d0066))) (q (q (w 0x1efc2ba85a50ac2 0x29e0358495075e 0x3e639b8a5d09a9 0x42c0248a3904e9) (w 0x163408380f90632 0x143401985ab0aea 0x29c009806b0a56 0xab41c783f2814f)) (q (w 0x27e423c84f5052a 0x60207cc43914fe 0x54407c40ff8b8e 0x223c52380ff06d6) (w 0xcc00b80390026 0x1ac05384830a1a 0x4ac07c40ff80da 0x2acc274868481f3))))))) (q (q (q (q (q (q (w 0x4c407c833d06d6 0x120c295803901d6 0x143401983af0c66 0x5c009806b01fe) (w 0x291c5244017814e 0x1b439287230032 0x4e00b801300d6 0x5e39a8a490e6d)) (q (w 0x17da035c6b30ebd 0xa7c00e406d84ae 0x3e60978710814f 0x79c02e40ff8026) (w 0x40e47185228203 0x96429186e511c5 0x4bc38a881700ca 0x194c2fe84fd01fe))) (q (q (w 0x19600984c7075e 0x205c29281c70a45 0x3fe39686ef04b2 0x131c1d7865300ca) (w 0x1bb41ef406589fa 0x148c223842b0386 0x194c12c881708a6 0x139c4f0414d875e)) (q (w 0x3e40a682f109b6 0xebc32984c70902 0xebc32980ff0026 0x19603284fd098e) (w 0x194c1ed83dd037d 0x1ccc1d787b90c66 0x3e639786e70e6e 0x17207fc0651531)))) (q (q (q (w 0x1a7410a814d9322 0x15141ca823d0a9a 0x205c229871b0c92 0x96432383af0aea) (w 0x1dcc56787b90966 0x1cb4377876b0ede 0x4c263806501fe 0x13ac1a9835880cb)) (q (w 0x21c30586631066 0x165c2c885db0ab6 0x144c10b85930b2a 0x192430b864507de) (w 0xebc3cb84fd102a 0x1ccc55e80f90f7e 0x3e639786e70e6a 0x3fe0cb84ed09a5))) (q (q (w 0x114c329842b0205 0x1bd412c83af102e 0x1b941f781628207 0x1c448487210e3a) (w 0x194c30b842b0852 0x1e5c22981030c92 0x13f40978259075e 0x40e009806501f2)) (q (w 0x5463c286f50639 0x1e0c2bb847d07dd 0x10a40e181511492 0x205c22985230856) (w 0x1924329861704b2 0x3e408183af0f2e 0x58a07cc0650026 0xfbc03889b90726))))) (q (q (q (q (w 0x194c30b862708a6 0x1ed412c882d0c92 0x1dac3b783af0f2e 0x9ac3b8872d0dde) (w 0x196009806501f2 0x1c60cb81c309a5 0x68a07cc52b00c9 0x76c0db801f000e)) (q (w 0x1b43ac895702b2 0x5ca00fc7bf0ac2 0x7e42b689510022 0x1a8c23e89a300e2) (w 0x1a94353869f0d1a 0x1b621c89aa8023 0xdf443c82270a29 0x2b44e583c70532))) (q (q (w 0x13c40af848500ba 0x191c388869309de 0x12cc1e786170c8a 0x1ccc39b87b90f2e) (w 0x172038c72f0dce 0x2ac3d7815f090a 0x2b6353868d0d46 0x147410a84850299)) (q (w 0x171c27f815f047a 0x122c12c87830de6 0x1bdc1ef41038386 0x8542a6814c82a3) (w 0x1ebc11e8789072a 0x40c0a885c70966 0x192400f80f50032 0x15d42a287970c2e)))) (q (q (q (w 0x70c22983050916 0x9641d786530a46 0xe4c2bb4103902e 0x1e0c23e882d07de) (w 0x70c056810309d2 0x185c291848b060a 0x205c22986490ca6 0x1c412c83af0f2e)) (q (w 0x19600980f900ca 0x8dc038c3e50825 0x1914416851306fa 0xaf2056c0c50f2e) (w 0x31c11b84530726 0xafc2d840c781a2 0x1dba07cc46708ca 0x1bec30541038a56))) (q (q (w 0x53601e857309f2 0xcac17d80250129 0x148a04ac09d0be2 0x27400e41518916) (w 0x174c173829f081a 0x55e3df85f50bd6 0x54298804f11f1 0x9ac479404f8fe2)) (q (w 0x55c1e1804f02c3 0x1efc2fa899905b2 0x41c009864b0902 0x17409a876b0dde) (w 0x103c11a8065002a 0x13e0328135020e 0x103439582590579 0x1e3c1ec83d30f62)))))) (q (q (q (q (q (w 0x174083810911d6 0xebc3298135025a 0x19143aa87bf0bd6 0x1e020b9c0150f2e) (w 0x1d9443888f50042 0x1efc2fa805d0e66 0x4c0328173002a 0x5f61e981be8043)) (q (w 0x1da40c0c7b907b2 0x100401081570a56 0xebc329863300ba 0x1e5c32287550c2e) (w 0x4c032804f002a 0x12cc2a686468043 0x14c32c874f0846 0x843a1874b0dd2))) (q (q (w 0xebc324805d02e6 0x860098065002a 0xae40f1849b11e5 0x1cdc019836b03f2) (w 0x16401b86770e56 0x4c400a805d0256 0xde16b810b020e 0x1ee428484ef005d)) (q (w 0x1da425982590a46 0xdc068802f8a56 0x4d4098805d0f62 0xebc3298633009e) (w 0x19143aa85750b1a 0x19400a80130f2e 0xae201bc0210636 0x1d941b589990c42)))) (q (q (q (w 0x16600a805d1052 0x19b41b589f508f1 0x34600a812b020e 0xdac56284b30a11) (w 0x2b1c295894b067a 0x54095810701a2 0x19644cc841905b2 0xebc319801500ba)) (q (w 0x1caa068c7bf0bea 0xdc02c80d1005e 0x19143aa80210636 0x1e5c31986530bea) (w 0x5402e83af0f7e 0x19409a81310026 0xe543d74021809e 0xd144a989750a5e))) (q (q (w 0x12cc1d786490c66 0xf4c17d835a805f 0x298c2f884f707b2 0x174c00a805d005e) (w 0xfbc06340378f7e 0x26ac135882d0a26 0xebc32986490396 0xf0c3cb86450c2e)) (q (w 0x1dac084810b006e 0x4b409a83f90c96 0x22e201bc1070262 0x271c1dd803f07b2) (w 0xfe14f811914c6 0xb6426684df0869 0x139c01f810f09ee 0x12042298523060a))))) (q (q (q (q (w 0xebc329801500ba 0x192c3df85eb0ac2 0x1dac3778193020e 0x13e12c853f026a) (w 0x26ac05e870f08a1 0x194c22985230832 0x14fc0c987f1075e 0xdc02783c304b2)) (q (w 0x19400981350e5a 0x104a01bc021020e 0x17406281091232 0x13c42ea404f802a) (w 0x10e4291804f015a 0x1d2c3c18259019a 0x41c399852b110a 0xebc329802100ba))) (q (q (w 0x19400a87bf0bd6 0x84a027c0370026 0x298c2f883cf067a 0x16600a805d0256) (w 0x9641ec83d30579 0x1d1c3a787270f72 0x424085804f00b2 0x194c1fc813500ba)) (q (w 0x543df85d3075e 0xdc09680f50a56 0x1e02027c02100ca 0x292429f84e70fa6) (w 0x1ccc3c182590a46 0xdc29583af0ca6 0x16602780130902 0xd1405ec17d0f71)))) (q (q (q (w 0x194c319872f0e6e 0x1e5c30b8401075e 0x1e12063c01500ba 0x43c26e84f7099a) (w 0xc142738193007e 0x114c291853f005e 0x1004063825902a2 0x194c1fc813500ba)) (q (w 0x1efc2f58561075e 0x14ac00a87970c2e 0x840328037025a 0x16402780130902) (w 0xf641e98532805f 0x1ba425987b90c8e 0x17402c802f0e9e 0x19401b852b002a))) (q (q (w 0x59448f8294805f 0x5441486a306d6 0xfe09680f50872 0x2b1433b889f0d09) (w 0xa543d786a6809f 0xdac109891f079e 0x4ac24089ef009e 0x3d400a83af0c92)) (q (w 0xdc295802f007e 0x4b40988013020e 0x1282009c02100ca 0x5b2010c58d059a) (w 0xb4a017c8511166 0x236c489813300fe 0x37c15682cf051e 0x2b4c178812b053a)))))))) (q (q (q (q (q (q (q (w 0xfe0398770806f 0x81a027c2d90cad 0x5a4330405987ba 0xb92032c72d0e56) (w 0x1efc40a873b0fc2 0x1fe1ed80f880e7 0x21b2063c4c102d5 0xca066c689085a)) (q (w 0x6a401940d182ee 0x3e60d6803281bf 0xca02bc1d900ad 0x7c4019411983d6) (w 0x12e02580328263 0xca099c1e90065 0x5e4019405180a2 0x5961048032826b))) (q (q (w 0x1eca0b4c8cd0065 0x1e8c019417383b2 0x5e6435803282ef 0xca0bec8390065) (w 0x262c0194197900a 0x68e42f8032833f 0xca0d4ca110065 0x6cc01941ad8ff6)) (q (w 0x6de0ec8a048367 0xca0e1c8b30065 0x196c01941c59136 0x72e0ec8a88838f) (w 0x19aa0d7c1af0065 0x216c01941cf83b2 0x7a650a803283b7 0xca0f5c7a10065)))) (q (q (q (w 0x6c401941f18dfa 0x80e46080328363 0xca103c5430065 0x76446e4209949a) (w 0x8161028032841b 0xca0eac1d50065 0x1a54019420f898a 0x8b64cf8032844f)) (q (w 0xca0c5c18b0065 0x26401940c38186 0x8d614080328133 0xca0ecc1d907c1) (w 0x50c019420b8416 0xbe01780328287 0x172019c0630065 0xf641ce4063802a))) (q (q (w 0x8e60958092846f 0x50a11ec4870a25 0x139c2a340d781ae 0x50e27284dd05b2) (w 0x104a120c3d703f5 0x51421c80db0b42 0xde01b89aa81b7 0x68a13ac0130d99)) (q (w 0xaec3e1428181ca 0xca2141c5cd09e6 0x1e0a142c1e3130e 0x9641d942898956) (w 0xa3e2e38784851b 0x9a14ac2c30ae1 0x514049402782b2 0x1a1409b86c28127))))) (q (q (q (q (w 0x4c54c86d6828b 0x5640d4808e82b3 0xa6e09786d682b3 0xe7a104c2090d15) (w 0x2bc14042a9815e 0x95c00f879a8503 0x6435784c70e22 0x1a2a00fc7bb02b2)) (q (w 0x16bc146802f150a 0x7c00986cd0aea 0xa36189828c805f 0x1b342ba85af005e) (w 0x266434d402f8026 0x2ac02e853105b2 0x31414087bf0bea 0x56405788bd0346))) (q (q (w 0x7e00f802f00a2 0x1ebc21183d9037d 0xbc436a83830806 0x1b64363806305b2) (w 0xebc32986490c66 0x1efc2fa80130dba 0x2440e388ae805f 0x67c1d8866d014a)) (q (w 0x4ac00986e1005e 0x2ae0ac801f00d2 0x1a4055805107e1 0x127200fc01f0256) (w 0xb6414c84d109fe 0x19d40cf83130ff2 0x18fc30b86270402 0x1c8423e87970f6a)))) (q (q (q (w 0x1c9439180190d5e 0x2ae00f81590e22 0x27640b7828d0c75 0x1e5c25985af0c2e) (w 0x1b7c36e86e10aea 0x67e00f80130d9a 0x5c3cd86990021 0x1ed430b8627148e)) (q (w 0x67c02880930f2e 0x4600f80ab02b2 0xe8a00bc18f0f95 0x14637084b312b6) (w 0x1fe418a816708f1 0x18cc028836b0626 0x9d400986dd075e 0x4409580150472))) (q (q (w 0x1b2a008c159003e 0x24bc00fc08f0026 0x1a2008c01100a3 0x4bc00f4093925e) (w 0x56600980ab9452 0x9f439640118022 0x1d7c18886ba82cf 0x7c0d48010831f)) (q (w 0x4400982088023 0x4400f82a9003e 0x67e295829a8023 0x1a40d1c5c70e49) (w 0x1b320d4c0110e22 0x4c37081bf8b8e 0x8e654c8ace8413 0x2634344427d8022)))))) (q (q (q (q (q (w 0x2bc03a859f117a 0x9f400883af0b4a 0xa3600881a90412 0x13446f80af10cd) (w 0x8242ba828d0062 0x274a146c0110352 0x7e402f84e7005e 0x18cc00986e10dba)) (q (w 0xbe008828d075e 0xa3401781c10351 0x7061048010805f 0x66c32b833d0669) (w 0x1dc40fc87cd12a2 0x1cb43b9876f04d6 0x443cb8617005e 0xa3e14787348553))) (q (q (w 0x1a4c46f863f0d11 0x49c2cf88bd0296 0x6a454c82a9015e 0x1cca093c1c10022) (w 0x1fbc0ce872f0a72 0x784106828f0372 0xc4026890111be 0x16340e0802f024e)) (q (w 0x8aa093c0110aea 0x67605a87fd0486 0x706018804d0ead 0x1b740fc84b30745) (w 0x8361d786330dc2 0x512121c12b07e1 0x4ac121804d13da 0x4c121820c828b)))) (q (q (q (w 0xbc0d481270022 0x4dc4f686b08487 0x90c02681c10cee 0x15d42c6812b028a) (w 0xbc0d48127041a 0x564017c0110026 0x110c0778464824f 0x95c43f84210196)) (q (w 0x3be3df88150ab2 0x1aaa09bc08f024d 0x51609b802f025e 0x278422981f500dd) (w 0x13f4037c25912ca 0x169400886ef098e 0xbc09783af0ca6 0xbc2958137028a))) (q (q (w 0x674027853082b3 0x14ac3b8876f0336 0x5640a2812f005e 0x13e0088127026e) (w 0x13429588e100f5 0xbc097804f0062 0x440ac8137024e 0x1ee05786ce809f)) (q (w 0x13c03481270a56 0x964405402f805e 0x202c4b986d4809f 0x1b5c0a982590cc2) (w 0x49e009802f0d9a 0x4436685c71505 0x22093c1270026 0x7e42ba888f0b1a))))) (q (q (q (q (w 0x1b6436384950dc2 0x2362004c6df0336 0xac4413827f05b2 0x299c06941378336) (w 0x14f42a98555012e 0x193454e81f50df6 0x17412c8817123a 0x1634313833d026e)) (q (w 0x1cc3de85eb102a 0x1b1c3df85750f6a 0x1b3409386df0db2 0x4c01781530022) (w 0x4409380091452 0x2600986cd005e 0x12e436a8a3b09c1 0x28cc12a8391060a))) (q (q (w 0xd9c1b98ab308c6 0x7e436c831b067a 0xebc31987bf0bd6 0x7840cc8002812f) (w 0xce404f80310aa2 0xbdc31c8299001e 0x54c04b80370daa 0x12542c487f10dae)) (q (w 0xbc03186c70d9a 0x16343df85eb03f2 0x4c00480110aea 0x25e211854c8007) (w 0x1b5412c852308a6 0x1924329800304be 0x18c36386cd075e 0xe009802f0012)))) (q (q (q (w 0x258c12c844f08d5 0xdb413481530daa 0x1b342c487f10dae 0x1b84017800900c6) (w 0x1b8429580130006 0x1b82001c0130006 0xc36f86cd113e 0xa6413f409f8026)) (q (w 0x28436a84830c72 0x1efc2f580630d9a 0xc36f85750b1a 0x1fc41b686cb0022) (w 0x1b5c0a9809f0012 0x27c2958013005e 0x24d2004c08f0007 0x129c54f409f8cce))) (q (q (w 0x1294072835711b6 0x440e582f1015e 0x27a050c003005e 0x34e001802f016a) (w 0x1ae4093c1411205 0x17412e8ab90d36 0x28400180d302ce 0x9f4004802f02a6)) (q (w 0x516093869c8283 0x59c02e8141031e 0x9f4050800301a6 0x155c55340a18012) (w 0x7dc33b825d0cde 0x17a4018804d10ce 0x15d42c680af01ca 0xbc050801102a6))))))) (q (q (q (q (q (q (w 0x13a069c0090006 0x34c0a9873514ae 0x1a6a027c02f0142 0x4dc02e81fb0aae) (w 0xcf44bc888d00ca 0x1ef42c686490c4e 0x15d403983af0f6a 0x4418d8153009e)) (q (w 0x34c001802f092a 0xb2c026867e805f 0x1aea027c0e50bd2 0x13c3af8ab7028a) (w 0x1dc42ba819b0b5e 0x284008802f0e5a 0x182a004c0090006 0x1a22008c8f30bda))) (q (q (w 0xa32017c69b0622 0xa004c0090a56 0x13e00480691036 0x196523896108a5) (w 0xbc039ca0f0291 0x27b4027806300ca 0x1a4001807b0256 0x68c38840038012)) (q (w 0xbe0b783f68013 0x10ac0ff853d0505 0x205c52585d1072a 0xd1c29487bd1066) (w 0x1b6436886e10dae 0xc13a80130d8e 0x1c04194404f898e 0x158c14a406583c6)))) (q (q (q (w 0x1b6436388fb062e 0x9642ff86e1068e 0x1b5c36886df04ea 0xc02780130dc2) (w 0x1a740548206809f 0x1c6c0e6863d0cfe 0x18cc2d287450e5a 0xc0278773075e)) (q (w 0x219c20e404f9532 0x13e11c804e80f7 0x37c16c84fb09b5 0x7cc0ee811909ee) (w 0x96c4ee881702de 0x120402781e700ba 0x4c36686dd0da2 0xc00f85290c32))) (q (q (w 0x1b7c46a81008143 0x1b8436e86d10142 0x7c29486190026 0x3405340a18006) (w 0x183402e825b0442 0x1b1c05086d50e06 0x17443da88690db2 0x1efc2f585290c32)) (q (w 0xc36e86d1003e 0x289c30640a78026 0x17ac053809b0142 0x7c00980030f7e) (w 0x29e00181e68143 0xea452380f10f35 0x28402780db009e 0x34c05781ac81a7))))) (q (q (q (q (w 0x34e050801f009e 0xc0508795003d 0x1ccc238867681b7 0x7206fc0030e4e) (w 0x10341738879001a 0x80433c867d053e 0x17d42f585d1102e 0x186425987890f7e)) (q (w 0x760d680030a52 0x1e6c43a85570d45 0x37c00e86830402 0x762948541035a) (w 0x127c34b829f0d45 0x1d5400e809b0152 0x17ac32280db00ba 0x13c06987bf0f2e))) (q (q (w 0xb4050801f0006 0x32c051401d8142 0x28633e866f04ae 0x72051c0090039) (w 0x240c05140cb8412 0x28e065804f0296 0x150406f85c70039 0x205c39b40cb8a52)) (q (w 0x7405188df0196 0x1b840f786cc803b 0x28e00e80130d96 0x28c047892f0039) (w 0x6fa004c009003b 0x171c34940a38026 0x24051804f00e6 0xb43704009803a)))) (q (q (q (w 0x260098009003b 0xd1431986530179 0x1b1c0048063075e 0x1b7400186d10db2) (w 0x24c004404f8026 0x12a423d82d080e7 0x11c45c83b50532 0xc1425880650082)) (q (w 0x1cc0fc894d1466 0x18cc2c585d10bd6 0x14a43df834508c6 0x1b4436c86c7075e) (w 0x1b5c1eb80030c26 0x13c009800900c6 0x24049804e8083 0x4fc2788568808f))) (q (q (w 0x25d42e18523085e 0xebc1a2865304b2 0x1b6436386cd0012 0x16c00180130da2) (w 0x12b2020c04108b6 0x11c2c38529151e 0x19c41a5895b009e 0xc00986d10082)) (q (w 0x4c00e800903a6 0x762ad86fa8013 0x10640b82590a4a 0x11e00980ab0011) (w 0x13e009892f0d95 0x2054329844b0081 0x13c020c7bf075e 0x1b4436c86c70d9a)))))) (q (q (q (q (q (w 0x11c29586d70006 0x22027c0090026 0xf6c0b1405b8a56 0x24bc023406587ba) (w 0x2152039c0130d96 0x10d4241819b005e 0x2b2017c0150006 0x6d44e881b708f6)) (q (w 0x148c2ef83df09ce 0xbc2638453023a 0x1b1c36684fd04ee 0xebc32980630db2) (w 0x4c36b85750a8a 0x2429582730012 0x4e0238073009e 0x4c07280af044d))) (q (q (w 0x23c06b8a47117e 0x7f44a3402f8026 0x19fc13c8acb0862 0x112439686ef0d76) (w 0xebc2d285fd0ca6 0x291c00484fd0006 0x2a4053889500ba 0x291c45f4047811e)) (q (w 0x23c023804f824e 0x23c097869c808f 0x1a72023c4c7008e 0x1ce00185fd1192) (w 0x11e009802f008d 0x1272049c12f011d 0x3fc4dc81210a76 0x1dc412c829f0a4a)))) (q (q (q (w 0x1bbc3a2876f04d6 0x29c02e80930e5a 0x18641d78653011e 0x24e00185290c52) (w 0xebc049804f00e5 0x4c017808f008e 0x1c6c0208714805f 0xc38886e50e3a)) (q (w 0x1cb4377806e8083 0x194c2d2800909fa 0x104263812f075e 0x7640664047805e) (w 0x1bec1c984be809f 0x964292851107de 0x66c26b82dd102e 0x1d143b7826b0ee2))) (q (q (w 0x1924396876b0dde 0x18a430c83af0ca6 0xc3cb86450a52 0x78c00287bc80df) (w 0xec0fb83490c12 0xc39787270cee 0x15d42c687bf0a96 0x19e454b86b4800b)) (q (w 0x11c097806e80e7 0x144017c02f0082 0x11e0a388648083 0x2c449e864d0d39) (w 0xbc023887d01ea 0x19d2017c013003e 0x2962028c7110b8a 0x23a402e8aa512fe))))) (q (q (q (q (w 0xc05488950892 0x19141d785fd020e 0xebc2fe804f0f2e 0xbc00980510006) (w 0x171433f404f8082 0xbc02780518e5a 0xf3c264402f8082 0x1a4c46780b5028e)) (q (w 0x1a7c077404f8182 0x1be34d86890d1a 0x21f40278a1701e9 0x13e009802f003e) (w 0x1cb435d8257117d 0x7c017887d009e 0xc0ec404f8026 0x24e009801f0082))) (q (q (w 0xec0fb834900f5 0x2a44e580a10532 0xf3c1eb806f00ba 0xc39c800500e6) (w 0xbc02080130126 0x13c028804f003e 0xe004852b0082 0x4ac00989ed00d1)) (q (w 0x196430a40058006 0x18c023888d031e 0x2aec4fe80c5027a 0x2dc034812b0026) (w 0xe02d80050006 0xa002c667082d 0x120411840098466 0x225a009c00305e2)))) (q (q (q (w 0x7e00182510116 0xa017c1850e41 0x9940014041843a 0x13e0d58002808f) (w 0xa028c0f90005 0x384001405b81d2 0x1ce073800280df 0xa03dc2470005)) (q (w 0x374001409381c6 0x28e12580028143 0xa053c24f0005 0x94400140a9849a) (w 0x2b600481a48157 0x682058c009042d 0x2406a40b58012 0x2f609d8002816f))) (q (q (w 0xa060c21f0005 0x99c00140cb848a 0x34e4278002819b 0xa06ac0091045) (w 0x5cc00140d79116 0x376465800281b7 0xa06fc84b0005 0x2445b40e1931e)) (q (w 0x396426800281c7 0xa073c2490005 0x24c400140e982fa 0x3c610c800281df) (w 0xa07cca250005 0x71400140ff88be 0x41e0eb80028203 0xa08eca930005))))))))) (q (q (q (q (q (q (q (q (w 0x6bc00141219132 0x4de54d8002824f 0xa09dc1c90005 0x1054001413d839e) (w 0x51644480028283 0xa0a3c1e90005 0x7c4001414983d6 0x5661b7800282a7)) (q (w 0xa033c00900cd 0x149c001416394de 0x5ce101800282cf 0xa0bec8c30005) (w 0x1eac001418f9502 0x2600485bc8333 0xa0cdc1d50005 0x1c1c001419d841e))) (q (q (w 0x30e06180028343 0xa0d1c7990005 0x8d40014105820a 0x6a64638002834b) (w 0xa0c3c1870005 0x74400141ab88e6 0x5a60b4816c8007 0x2aa0d6c5010d5d)) (q (w 0x130410541af80b6 0x59c47b829d06ca 0xe2c06341b5871a 0xcf406e89f90416) (w 0x1743f08abf0832 0x30c023816d036a 0x31e1d785fd00a2 0x6d61c68a0b0d21)))) (q (q (q (w 0x88c0da81ad00b9 0xebc2fe80c70276 0x2412063c52d0152 0x17ac1c6805d07ae) (w 0x31c44b837d0f7e 0x31e02d80510e36 0x22c06e84190219 0x23dc186871b00ba)) (q (w 0x20c04580ef01ba 0x1ee06380cb00f6 0x9bc07d80f700ed 0xda421d819c80ef) (w 0x37408c818900ee 0x154045820502da 0x1de0c381490342 0x14b406181af00b6))) (q (q (w 0x82a063c01300f6 0x105c47b81db065e 0x22c102816d02d2 0x30c00f81a10156) (w 0x31c03d852d00b6 0x1bc03b815280f7 0x30c02880130b12 0x1e4444b40138a5a)) (q (w 0x11f43cb86450066 0x192c3f8858900de 0x26203bc03f0256 0x4c03b409982aa) (w 0x19a009c52d00f6 0x51449e809b0612 0x4c08e805d01ae 0x56418981c280cf))))) (q (q (q (q (w 0x48403385890fe2 0x199c44b40678026 0x4c0338077834a 0x2924392401380b6) (w 0x1ee12980a680cf 0x1c8438c89950e29 0x32e0508588818f 0x246a06ec48101d1)) (q (w 0xc40c340ef9442 0x3de0898117018a 0x3141e48331030d 0xb64201840706fa) (w 0x1f4440f80f70136 0xf5c32e865300ba 0x107c1e58521079e 0x137427284e70e32))) (q (q (w 0x1b2c00980510902 0xc3c3f840f78e36 0x374028852d01ee 0x13b403240f78026) (w 0xff43308a4b069e 0x1c7439187190cea 0x14b406180990dca 0x1fc438d801301ee)) (q (w 0x3dc29680c30132 0x6e42c280b480cb 0x31c14b8087088e 0x1c6438e87230e2a) (w 0xebc2fe85750fa2 0x4c36585290c52 0x1a438d80f700ca 0x50c1c1875280cb)))) (q (q (q (w 0x28c129888d1456 0x19409380c10142 0x4c3af848100a2 0x198a04cc065025e) (w 0x164c145842509d6 0x144c1f783810162 0x18641d78649105a 0x1dbc3cb86450a52)) (q (w 0x9ac3b8875f0ed6 0x1940098099025e 0x1961eb81a68027 0x1da04cc08f0025) (w 0x26400980730502 0x1d7c0ca877080e7 0x49a03bc7530ede 0x1cc097807701c6))) (q (q (w 0x4e04c80130346 0x66a039c2530241 0x1b7a04cc4810a56 0x1c8a051c6dd030a) (w 0x6143b340b580ce 0xc443b40c38eca 0x1d40178722818f 0x14ac00980990326)) (q (w 0x30c3b4402f8026 0x1c8c03d80668187 0x4c04c802f00cf 0x9e203dc0130a56) (w 0x38e00c86af04c6 0x45438c80c905d9 0x1c5207bc7bf0ac2 0x6439186af1256)))))) (q (q (q (q (q (w 0x28c37040fb8e32 0x43602d807a8147 0xa9204cc0990025 0x25c41f788f30846) (w 0x1b5443d84b31376 0x1b6436e86df0dc2 0x194c2b08619022a 0xebc3df85290c92)) (q (w 0x14ac0bb80310636 0x1ec06280130132 0x4a017c10d005e 0x3743df85f501f6) (w 0xbe365810d005e 0x1ee0c681890231 0x3762ba85af01c5 0x1b72017c069005d))) (q (q (w 0x9ec3c040e3854e 0x3ee06180ef081a 0x1c2017c08f005d 0xbc09082530cce) (w 0x3340e3816c821b 0xbc093c121008e 0x28c06380168287 0x4ec0c9893b0186)) (q (w 0x26407a80c10156 0x5e0a1802f021a 0x3aa051c0c10155 0xbc00b818f024e) (w 0xba00bc0130a56 0x5c04c88970cce 0x3ae08e802e818f 0x57c43b8045091d)))) (q (q (q (w 0x3440ff815901ea 0x58c14b82290f36 0x18a435687bf0ac2 0x64c06180ef0a52) (w 0x55c202404584a6 0xe0c084809d0812 0x17d42f5806301f6 0x14a431486ad0f7e)) (q (w 0x19143aa80c301de 0x1d540c980450f2e 0xbc05487970c8a 0x5c06380eb01c6) (w 0x28c01780c10132 0x4e009852b005e 0x158408a80070fb5 0x16c00940078f7e))) (q (q (w 0x3d41318636802f 0x30e52c80e2808b 0x31406187e30fb5 0xbc04c80170026) (w 0x3d40508012802f 0x30400b818f025a 0x4cc0704013805e 0x4c01780af0252)) (q (w 0x24c01780c10156 0x54c05a40138026 0x104a00bc0a904a6 0x3dc365402f86ba) (w 0x2034018802f0133 0x22c02884830316 0x1040b681350a5a 0xbe0098017017a))))) (q (q (q (q (w 0xba05cc0b90cd9 0x1c404c402f80d2 0x94c0c380310a5a 0x1c600b808b0292) (w 0x19e038802f00cd 0x5b406682b5031d 0x19c01780a70342 0x1f404180b880e3)) (q (w 0x1c40bc807b02ca 0x5c00980670256 0xc2c0b34017805e 0xbe2c782d50352) (w 0x210438d842d1015 0x5b407f80678d5e 0x14424180718366 0x1ee2958253017a))) (q (q (w 0x5c0288483005e 0x4cc3e5407d8026 0x26602882b11246 0x26412980bd00e1) (w 0x1f429580510906 0x10400b80130152 0x5c00981b302da 0x1c60288483017a)) (q (w 0x4c44b838d00f5 0x1c60288071002e 0x1c5203dc52b117d 0x11c03d407d8556) (w 0x5b4054825300e2 0x5c02884830366 0x5b2038c0bd0026 0x5c24181b30082)))) (q (q (q (w 0x14403880bd0026 0x1c613d823a8083 0x16240d980ff02d9 0x2f424180410a56) (w 0x10600b801300a2 0x129c1e6858900cd 0x6ac11681970a56 0x22c041825302da)) (q (w 0x6c40a981490342 0x22e0208013002e 0x334054c52b00cd 0x684129816d005e) (w 0x120c0d8801f014e 0x5b4066807a805f 0x6c405381a104a6 0x19438d402f805e))) (q (q (w 0x19638e86e500ba 0x104009802f002d 0x7c038402f8116 0x1fc40c7803300a6) (w 0x18c295803f0b12 0x104045802f0256 0x109c32c4017802e 0x3d413180b4803f)) (q (w 0x5c028802f8142 0xfe02d80168067 0x28407a801f086d 0x7e03180c500b6) (w 0x14ac36580650e31 0x14424180130132 0x1aa020c03f0066 0x22444683c70bae))))))) (q (q (q (q (q (q (w 0x31429580810142 0xfc0198051002e 0x1f436540658082 0xfc020806500ba) (w 0x14ac065404180a2 0xce00b80330082 0x1462020c17f0025 0xc407b40518102)) (q (w 0x5cc0f980dc80cb 0xfc365852d00ca 0x194017801680cb 0x28453a80f4805f) (w 0x454018890b03e6 0x15840198017018a 0x28435440658f7e 0x1b7c36a86d1058a))) (q (q (w 0x94c054406580ca 0x1c6050814700d7 0x10601780170082 0x4c408c815500a9) (w 0x1c40748051122a 0xcc0178041007e 0x1ac06f4041802e 0xcc0bf80a1005e)) (q (w 0x192017c0170026 0x314020802f007e 0x7c00b402f802e 0x5e009892f005e) (w 0x12c080401f8126 0x94c0668066805f 0x41405e8303014e 0x33408f40338346)))) (q (q (q (w 0x4ac09180d301ce 0x2f400f802f0066 0x5c0d18013020a 0x2aa009c013125e) (w 0x1c5200bc2150326 0x9438c81ed11b6 0x5c429c849b0a6a 0x2b200fc71d0dca)) (q (w 0xdf400f81e50046 0x164405888490a26 0x7d437d85ef0afe 0x1b9426381150042) (w 0x174c2b085750e3a 0x1914294858b0f7e 0x10c0a6401f8f2e 0x1c84365801f0043))) (q (q (w 0x7e00986e50e3a 0x240b8800f04d9 0x158438b811501fa 0x1e5c32285130f7e) (w 0x10c01e8008804b 0x24243918513004a 0x191437287210d96 0x7e009801f0f2e)) (q (w 0x7a017caad0205 0x162c0f0401f80d2 0xe1c45840338a52 0x247201ec0130062) (w 0x157c421841f00fe 0x53201fc55d0bfa 0x1c08a871d0dca 0x3142ba87d10d96))))) (q (q (q (q (w 0xa2003c013003e 0x1c94009871d0dca 0x10610d81e4803f 0x1b9404383bf07d5) (w 0x1efc40a86cb0e3a 0x22c400f870b0e2a 0x1aba00fc6cb0026 0xa44c6803d00de)) (q (w 0x16bc38e86e50d96 0x100a014c0130aea 0xd3432c83d10176 0x107c3308383057e) (w 0x1b2c01487191496 0x1efc2fa831b0e3a 0x1c00f858f00ba 0x1aba014c4c701e6))) (q (q (w 0x1c6c00cc019131a 0x4c2ba85af0052 0xd442df87e08053 0x1efc40a83a1111e) (w 0x1b9438d83af0c66 0x163c02e87250e3a 0xa400c872301e6 0x4c39285750b5e)) (q (w 0x1f8200cc007003e 0x1c6c4208abf01b2 0x17f4324852b00ba 0x163c00c84fd075e) (w 0x1c24a80f3003e 0x660508120800f 0x1a3a00fc06f0241 0xa602485750306)))) (q (q (q (w 0xa4129801f1005 0xe400981f9111e 0x7e4014401f800e 0xf608e80068073) (w 0x2cc04e811b0ed1 0x9c014868f006a 0x1d0a01ac5750b1a 0x1d5401a84570022)) (q (w 0x1e5c2c68645004e 0x7c01e805d0aea 0x1c24a84c70026 0x7e06b868a8023) (w 0x21a008c0070022 0x6c0594043877e 0x6e1d7863303f2 0x1e0c0ab8a510129))) (q (q (w 0x1f9400d877d0eba 0x1efc2e980490d1e 0x13c4242815e8037 0x1d0403087af09de) (w 0x6c3a587470e9e 0x16343198649004e 0x4c01e8575075e 0x16fa00dc011098e)) (q (w 0x23ec51988330586 0x1b643638613111e 0x6c37081f90da2 0x84c179404b8026) (w 0x53c19e84e7079e 0x1a2c3e680610f5e 0xebc35486330c92 0x7e402586d70e52)))))) (q (q (q (q (q (w 0x120400d86dd0dc2 0x1a5a008c0130022 0x22d200dc03901ae 0x1d3444780590b7e) (w 0xe43a386e90e8a 0xe60088013000e 0x1efc31888150085 0x1bdc501874f0ee6)) (q (w 0xe600980390efa 0x6e009801b000d 0x10e1e383e70d4d 0x10c3ae88970069) (w 0x1644058851506fa 0x191404d80c50bde 0x1e5c31887170fca 0x1d3c37b877d0026))) (q (q (w 0xa240128782806b 0x1bdc5018785006a 0x4c00380390036 0x7c00340118022) (w 0x5d402040118022 0xbd200dc5ef0af2 0x8ac10a851506fa 0x8f450485ee803f)) (q (w 0x26c166822b042a 0x1a3c014858d0c8a 0x12424a85750f2e 0x15e411f4035898e) (w 0xb3437d85ef091e 0xd601a80128073 0x9c422981510039 0x194c3df88150896)))) (q (q (q (w 0x133c289401d875e 0x3405881ed03ca 0x17bc00d8591001e 0x743b58771001f) (w 0x19143df85d3092a 0x1634166868f0f2e 0xd401480490aea 0x79200ec0070026)) (q (w 0x40068035815a 0x7d42f780390afe 0x107c21680b68083 0x44295801c8087) (w 0x1efc2e9800e803b 0x163416687970c8a 0x1e2007c0490aea 0x8408b404b84e2))) (q (q (w 0x9e2028c1f50096 0x1d041eb85e500e6 0x1cc1644055823a 0x14406280550e86) (w 0x13f43a386e9098e 0x16c02a40598026 0x164089803f0e86 0x1d1c27e801300a2)) (q (w 0x44263801d0dd2 0x41c539403f800e 0x194c13880f10a4a 0x7dc33c801f0c82) (w 0x29cc405401f8026 0x28d402781070fce 0xf5c34b8191122e 0x41c07840518136))))) (q (q (q (q (w 0x7c3a180c901ea 0x26c062805100ba 0x7e00981f70cf2 0x12c00f80210229) (w 0x1d1c27e801303ea 0x48200fc4c70dd2 0x3d403780f1019a 0x4743a083d70c56)) (q (w 0x3d412980188097 0x12c3a185cf0592 0x7401f809b003e 0x1c5a00cc0070022) (w 0x132c331401f8042 0x34289804303ca 0x44400d80b10002 0x1bec2aa87970c8a))) (q (q (w 0x452000c5ef0b22 0x7c37d80010ae6 0x401086308003 0x15d42c687d10003) (w 0x125400980190e9a 0x3600e86e90e8e 0x74006852b0e89 0x104250400d8022)) (q (w 0x662c682cd0eea 0x198a00dc29f0129 0xe14143839307be 0x178c2c880b10a2a) (w 0x12840fa86fb0bde 0xa200ec58d059a 0x6c00e815104e2 0xebc32987bf0ba6)))) (q (q (q (w 0x12416687970c8a 0x1a3c3f285750b1a 0x14e42bf80348037 0xb3425081f50bde) (w 0xa8c00440298b1a 0x1224243823d093a 0x6400d82970052 0x12434787e5059a)) (q (w 0x16343df856109fa 0x1e5c32286170aea 0x147200cc4c70026 0x145428983ad0932) (w 0x164400e81e50162 0xa42f780cf0046 0x1efc2b081150942 0x19141d786490b1a))) (q (q (w 0x6e00f85750f2e 0x1d2c3a386e90042 0x4c27e84c70032 0x1e0400784a08033) (w 0x163402482cd0eea 0x92007c68f0aea 0x1634166801b08fa 0x5c4004401b8aea)) (q (w 0x1de411e89d901fa 0x3c00d8489090e 0x163402487e5059a 0x1e5c32286170aea) (w 0x1ba4010801a8013 0x64004874b0e8e 0x13f40038013001a 0x21c51440098022)))))))) (q (q (q (q (q (w 0x1b1c0fa800d8a7a 0x984006400f8db2 0x1efc40a800f0f36 0x1b4436c86c70022) (w 0x3e2004c0090026 0x186c0b781df0326 0x36009888f04a6 0xbc44ac822f0a59)) (q (w 0x46060813c801f 0x7602d80198026 0x2a6400680750ee5 0x8600385750b1a) (w 0x4c00f809b013d 0x56c0ae85128047 0xf3c4bc8023004b 0x19141d786490b1e))) (q (q (w 0x2140a240238f2e 0x45401c86308053 0x158400f809d029a 0xd62ba858d0f7e) (w 0x1740148755004a 0x1e5c2b086450046 0xe624a80130f7e 0xd43ad80010ea5)) (q (w 0x15d42c687bf0ac2 0x1e5c32280250eaa 0x4c011801d0a56 0x840038039092a) (w 0x53400d40018012 0x7c3b78753013a 0x19143aa812f004a 0x1584014852b0f2e)))) (q (q (q (w 0x13f4000811d0f7e 0x8400980070012 0x14ac09780768037 0x400d803d003a) (w 0x8aa000c0070042 0x1a2a00dc0c115a6 0xac42c7835f037a 0x2ae400d86d4803f)) (q (w 0x14ac36b801f0da6 0x2400380010042 0x340cf86e08037 0x6c006c5750b1a) (w 0x28a200dc0070002 0x1b4c00e86d50482 0xc6c24a8021007a 0x6c00386d90012))) (q (q (w 0x1c000800d0002 0x1e00587428003 0x26841d582ff0805 0x2004c2a10816) (w 0x1bc07a400b80d2 0x144423d8290801b 0xc9a00dc50b06ea 0x84c19e801b0092)) (q (w 0x179c1db8299079e 0xb6421e837d0256 0x17ac2e984390282 0x18c3cb86450f7e) (w 0x120c26c80a28037 0xa6419e847909ea 0xb6409581ed064e 0xcc00b8848803b))))) (q (q (q (q (w 0x6c087801d08ae 0xdf40a087bf0ba6 0x14b407a843d0872 0x2c000812d001a) (w 0xad4000400d8026 0x8544d78854802f 0x5bc06a80150156 0x7e401981e30326)) (q (w 0x19142ba858d0ed2 0xe54201401b8f2e 0x179c1508009080a 0x1efc2fa85d305ee) (w 0x101420440098706 0x760048109013a 0x125400d838305c2 0x163401387bf0bea))) (q (q (w 0x1e5c32287550aea 0x3400b801500c6 0x279a00dc0010026 0x6c22b81e30272) (w 0x342ba858d002a 0x6e000800b0026 0x124087810b000d 0x1e5c32287550036)) (q (w 0x18c00a8013001a 0x482003c4950002 0x894037819102b2 0x5b2006c52b0b12) (w 0xffc04d8107122e 0x8940c8827b0012 0xe0c17084950b12 0x1efc2fa823b00a6)))) (q (q (q (w 0x18c3cb86450eaa 0x14ac00a85f3001a 0x1242ba858d059a 0x4009800700a6) (w 0xb6400240078016 0xf0c037804909ee 0x16031864b0b12 0x1400b86670879)) (q (w 0x4c003800b0002 0xf0c0ab840e800b 0x1e5c32287550c96 0x182004c01500c6) (w 0x1da43a8845512fa 0x120403180150eca 0xb840ab801c8037 0x174c024801b0706))) (q (w 0xebc31987bf0bea 0x1e5c32287550c2e 0x15d42c68027002a 0x4003800500c6) (w 0x1b8026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294368),(1,846764701413220492),(2,120410348961823),(3,127007418728479),(4,569520125960881590211684081695),(5,1491102),(6,72846304013932395901362209),(7,1080993118689124559),(8,128655142633519),(9,46),(10,1761313),(11,10604478495),(12,15704973466),(13,1080977170870427679),(19,166042362306595),(22,16107430000),(23,1085493964637519905),(25,26391433527310),(27,581901642195339221187758891041),(34,1278043),(35,12685058205),(39,15772000427),(41,1085480765128712223),(43,113259362508847),(47,1657386792527913008),(49,704545),(54,1058469622188728477),(58,16107970672),(70,65894464019793467095040148),(71,1491103),(73,1302683),(75,113643196498879293562740770),(80,1286299),(83,12617859226),(85,11946770586),(88,2506803),(95,7969754632302258978961),(96,1499315),(102,12684992669),(105,10738720921),(107,1499289),(109,15705202735),(114,10671562894),(122,1277980),(131,1085496714423672977),(144,12617965722),(151,15436537953),(155,10671562897),(157,98967993155738),(160,120960977551517),(172,12684951709),(176,8634112177562110877783),(181,14228750536),(182,12081004712),(190,103364764582030),(192,114861530175991411280371746),(200,8892371075658583056529),(204,124806852059286),(221,65289410557456870878118033),(236,927842139223859247),(264,123709286916303),(274,123155906756641),(283,247614909666674293456846798854),(285,1085487363003785247),(322,6775072593222726550616138966229006),(329,8523382164185217736849),(333,1035951071879741470),(334,121510733349021),(348,68009751608732953795108895),(358,166029410197518),(369,12765628834200420605963),(416,15053052125886106181711),(418,62127709167649),(432,15033630753),(433,123709890822301),(460,959382729845317782),(461,1058466323519627468),(466,73752592536779443454320793),(471,413),(474,1540279456911474758),(511,1053965465220816927),(539,981871590655082529),(542,123709756686493),(543,360331405596942367),(547,6510305340),(553,753724),(566,50033617788957),(577,1917155),(585,2007220),(602,1878059874660343890),(603,1787984033285242952),(678,13872460510116698554402),(693,3350817),(698,432),(708,123155906789409),(710,3547439),(712,3186995),(716,1657386792259280913),(737,14020034448961472790562),(745,3514703),(755,47834259308566),(757,3514711),(761,132501755527201),(762,3514715),(769,1085494518957400233),(802,3449203),(805,1035951070201561121),(822,86871620321313),(938,203424282624101),(971,420),(973,4026925088),(986,416),(991,428),(1013,127005875388585),(1016,123155906691105),(1020,1013423728900579470),(1044,1035907085977788447),(1060,671794),(1095,62126433886240),(1135,131951059410991),(1136,1008885487811043375),(1145,6577414231),(1167,8486488679886492393677),(1207,8634058125577939419334),(1259,120960977617053),(1269,103916131229846),(1273,932333094467485841),(1295,124806650757288),(1310,1008905284121591904),(1340,1053929181807083550),(1346,12282405017),(1364,1080987066475348001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x6c3a781810e95 0x194c32280270eaa 0xebc3cb858d0c66 0x18c00a80050aea) (w 0x6e00980070002 0xcf416682b90011 0x8ec2ba843f0b1a 0x14c14f8049000a)) (q (w 0x4c003801b005e 0x275a002c00100c6 0x162414e816b0716 0x50417880da800f) (w 0x4c00b843d0872 0x2004c52d000a 0x11b407a4017806e 0x40048063086e))) (q (q (w 0x7606b869a8037 0x84433683990749 0xd8c04d83cf06d6 0xab42f383b50572) (w 0x17ac002812b0532 0x403183830f7e 0x145c10a87ea803f 0x5b2010c47b143e)) (q (w 0x7c01084af02f6 0x48406680470926 0x741c187970c8a 0x24296801b0016) (w 0x6c050800100c6 0x192c0c08aa8803f 0x1d541d786530c66 0x9c00a87970c8a)))) (q (q (q (w 0x18c00f85750b1a 0x8600980090002 0xc4011c1f90065 0xdac15c82990ff2) (w 0x25c292402580c6 0x9446f882900be 0x2ac090819304a6 0x18cc03a80c10142)) (q (w 0x9c1d786530c92 0x7403185750b1a 0x8400d800b0026 0x24000801f000a) (w 0x12f415684a88013 0x5c1758483000e 0x2400285f30526 0x5b200bc0010b12))) (q (q (w 0x8942c48107150a 0xed404e82368037 0x763df85eb0bce 0x25bc0ac802b0005) (w 0x108c212801d0532 0x57424382e3096a 0x1efc3da88f30bea 0xe0c11285890256)) (q (w 0x64400d83ff00c6 0xdb400b823b0016 0x89400480050be6 0x2440dd40038002) (w 0x64003839b014a 0x2841b68015123e 0xc00485f3044a 0x4002800b0b12))))) (q (q (q (q (w 0x28f404680be800b 0x30402380a50122 0x4bc05081070242 0x4bc002823b02c2) (w 0x162411280030016 0x242f98063002a 0xe004852b0002 0x9cc00684470da9)) (q (w 0x429687f10d96 0x1b2a002c0030dae 0x1600180050536 0x98c292842f0b85) (w 0xebc32986c70d52 0x13bc28340078006 0x15ac2b384b70682 0xdfc05888488013))) (q (q (w 0x18cc2b285910012 0xa142cc4009875e 0x2409f803b0696 0x1b441a2800701da) (w 0x7e4002845b0db2 0x15d42c687bf0ba6 0xc37083af0c66 0x1e00080630026)) (q (w 0x98c21b800f14f1 0x1b8400386a9008a 0x1b52004c0010006 0x29e42a6842300da) (w 0x24139852308a6 0x192400286c7000e 0xc37083af0ca6 0x1b72003c00100c6)))) (q (q (q (w 0x18cc32980070302 0x403186e1075e 0x14ac00186d90d8e 0xc40194001800a) (w 0x94c053817d0326 0xb40fc888f0007 0x1e6a002c0010026 0x24c00240038006)) (q (w 0x34c1b040058002 0x1600280010256 0x1a4409b805701c9 0x4ea003c0010026) (w 0x48405781d913d6 0x1c00080130182 0x260578000800f 0x2382005c08f0001))) (q (q (w 0x6643018033025e 0x2ac0c9804f02da 0x304018804d13d6 0x4c00481290242) (w 0x4c00880050002 0x404980070016 0x260a589f2800b 0x4c001852b11bd)) (q (w 0x1c00080050012 0x14ac01180748007 0xc400980ab0326 0x48c09280050106) (w 0x24c00080030256 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h28 h31 h32 h55 h57 h59 h60 h61 h62 h73 h95 h96 h97 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518805 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1202 32),Z2294,Z3760⟩,⟨(R u73 (R u65 Z443 65) 73),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3911⟩,⟨Z720,(R u34 Z1917 34),Z2875,Z4023⟩,⟨(R (R Z966 u67 67) u81 81),(R u57 Z2070 57),Z3521,Z4153⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2333,Z3797⟩,⟨(R (R (R Z536 u9 9) u12 12) u27 27),Z1764,(R (R Z2619 u55 55) u59 59),(R Z3933 u12 12)⟩,⟨(R Z772 u111 111),Z1963,(R (R u62 (R (R Z3198 u58 58) u61 61) 62) u64 64),(R Z4044 u27 27)⟩,⟨Z1044,(R u98 Z2160 98),Z3596,Z1044⟩⟩,⟨⟨Z316,(R (R Z1471 u31 31) u61 61),Z2370,Z3833⟩,⟨(R Z616 u92 92),(R u34 Z1811 34),Z2692,Z3955⟩,⟨Z804,Z2014,Z3335,Z4103⟩,⟨(R u18 Z1088 18),Z2211,Z3644,(R u18 Z1088 18)⟩⟩,⟨⟨Z378,(R u62 (R u32 Z1515 32) 62),Z2450,Z3881⟩,⟨Z654,Z1867,(R (R Z2750 u119 119) u125 125),Z3977⟩,⟨(R u82 Z906 82),Z2041,Z3465,Z4125⟩,⟨(R (R Z1153 u31 31) u55 55),Z2250,Z3703,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,(R Z2302 u61 61),Z3765⟩,⟨(R u73 (R u65 Z450 65) 73),(R u34 Z1726 34),(R u34 (R u18 Z2557 18) 34),(R Z3918 u12 12)⟩,⟨Z725,(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z4027⟩,⟨(R u82 Z999 82),(R u73 Z2094 73),Z3538,(R u82 Z999 82)⟩⟩,⟨⟨Z287,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u62 Z2341 62),Z3806⟩,⟨Z544,Z1770,(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1983 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩,⟨Z1053,Z2171,Z3616,Z1053⟩⟩,⟨⟨Z320,(R Z1494 u95 95),(R u63 Z2388 63),Z3858⟩,⟨Z622,(R u98 Z1827 98),Z2706,Z3963⟩,⟨Z810,Z2020,Z3357,Z4107⟩,⟨(R u82 Z1107 82),(R Z2220 u123 123),Z3665,(R u82 Z1107 82)⟩⟩,⟨⟨Z386,(R (R Z1548 u96 96) u126 126),(R Z2460 u64 64),Z3885⟩,⟨(R u73 Z663 73),Z1877,(R u62 Z2755 62),Z3993⟩,⟨(R u82 Z912 82),Z2045,Z3473,Z4129⟩,⟨Z1167,Z2258,Z3719,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1227,(R Z2324 u111 111),Z3774⟩,⟨(R u73 Z486 73),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),(R (R Z3923 u12 12) u27 27)⟩,⟨Z735,(R u98 Z1943 98),(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61),(R Z4034 u27 27)⟩,⟨(R Z1021 u92 92),Z2117,Z3553,(R Z1021 u92 92)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R u62 Z2349 62),Z3823⟩,⟨(R u73 Z551 73),Z1789,Z2647,Z3945⟩,⟨(R u32 Z785 32),Z1997,Z3318,Z4058⟩,⟨(R (R Z1072 u69 69) u81 81),Z2181,Z3620,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z346,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3868⟩,⟨Z634,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨Z818,Z2028,Z3427,Z4114⟩,⟨(R u82 Z1115 82),Z2224,Z3684,(R u82 Z1115 82)⟩⟩,⟨⟨Z402,(R u32 (R u28 Z1617 28) 32),(R u128 Z2477 128),Z3897⟩,⟨Z695,Z1892,(R u62 Z2768 62),Z4002⟩,⟨Z936,Z2052,Z3491,Z4136⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2272 u124 124),Z3735,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1262,Z2329,Z3789⟩,⟨Z498,Z1746,Z2598,(R Z3929 u12 12)⟩,⟨(R Z750 u31 31),Z1955,(R (R (R Z3013 u121 121) u124 124) u126 126),(R Z4040 u27 27)⟩,⟨Z1037,(R u98 Z2145 98),Z3589,Z1037⟩⟩,⟨⟨Z309,Z1455,Z2359,Z3829⟩,⟨(R Z612 u92 92),(R u34 Z1800 34),(R u60 Z2664 60),Z3951⟩,⟨Z792,(R (R Z2009 u111 111) u119 119),Z3325,Z4081⟩,⟨(R u18 Z1081 18),(R Z2195 u59 59),Z3637,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z350 u69 69),(R u62 (R u32 Z1504 32) 62),(R u63 Z2402 63),Z3876⟩,⟨Z647,Z1852,Z2745,Z3973⟩,⟨(R u18 (R u1 Z836 1) 18),Z2034,Z3456,Z4118⟩,⟨Z1129,(R u60 Z2231 60),Z3691,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2483 u111 111),Z3906⟩,⟨Z715,Z1905,(R Z2804 u126 126),(R Z4017 u27 27)⟩,⟨Z950,Z2057,Z3498,Z4143⟩,⟨(R u32 Z1191 32),Z2276,Z3747,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1205 u20 20),(R Z2297 u61 61),Z3762⟩,⟨(R u73 (R u65 Z446 65) 73),(R u34 Z1719 34),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3912⟩,⟨Z721,(R u34 Z1918 34),(R (R Z2880 u55 55) u64 64),Z4024⟩,⟨(R (R Z967 u67 67) u81 81),(R u57 Z2076 57),Z3524,Z4154⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),(R u62 Z2335 62),Z3799⟩,⟨(R u73 Z539 73),Z1765,(R (R Z2620 u55 55) u59 59),(R Z3934 u12 12)⟩,⟨(R (R Z773 u95 95) u111 111),Z1965,(R (R u62 (R (R Z3199 u58 58) u61 61) 62) u64 64),(R Z4045 u27 27)⟩,⟨Z1046,(R u98 Z2161 98),Z3613,Z1046⟩⟩,⟨⟨Z317,(R (R Z1473 u31 31) u61 61),(R Z2380 u126 126),Z3835⟩,⟨(R Z617 u92 92),(R u34 Z1813 34),(R Z2697 u124 124),Z3956⟩,⟨Z805,Z2016,Z3337,Z4104⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3649,(R u18 Z1089 18)⟩⟩,⟨⟨Z380,(R u62 (R u32 Z1516 32) 62),(R Z2456 u64 64),Z3882⟩,⟨(R u73 Z656 73),Z1872,(R Z2751 u125 125),Z3981⟩,⟨(R u82 Z907 82),Z2042,Z3467,Z4126⟩,⟨(R (R Z1154 u31 31) u55 55),Z2253,Z3704,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1215,Z2307,Z3769⟩,⟨(R u73 (R u65 Z452 65) 73),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),(R Z3919 u12 12)⟩,⟨Z726,(R u98 Z1937 98),(R u128 Z2899 128),Z4028⟩,⟨(R u82 Z1000 82),(R u73 Z2097 73),Z3540,(R u82 Z1000 82)⟩⟩,⟨⟨Z288,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u62 Z2343 62),Z3809⟩,⟨Z545,Z1777,(R (R Z2642 u119 119) u123 123),Z3941⟩,⟨Z777,(R Z1984 u55 55),(R u128 (R u127 Z3298 127) 128),Z4055⟩,⟨Z1058,Z2172,Z3617,Z1058⟩⟩,⟨⟨Z334,(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3860⟩,⟨Z628,(R u98 Z1828 98),Z2707,(R Z3964 u27 27)⟩,⟨Z812,Z2021,Z3397,Z4108⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3668,(R u82 Z1109 82)⟩⟩,⟨⟨Z392,(R (R Z1549 u96 96) u126 126),Z2472,Z3886⟩,⟨(R Z668 u69 69),Z1880,(R u62 Z2761 62),Z3995⟩,⟨(R u82 Z914 82),Z2046,Z3475,Z4133⟩,⟨(R (R Z1177 u95 95) u119 119),Z2262,Z3722,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),(R Z1230 u96 96),(R (R Z2325 u111 111) u125 125),Z3784⟩,⟨(R u73 Z488 73),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),(R Z3924 u12 12)⟩,⟨(R Z747 u31 31),(R u98 Z1944 98),(R (R (R (R u57 Z2934 57) u58 58) u59 59) u61 61),(R Z4036 u27 27)⟩,⟨Z1023,(R u34 Z2122 34),Z3559,Z1023⟩⟩,⟨⟨Z302,Z1447,Z2351,Z3826⟩,⟨(R u73 Z554 73),(R (R Z1794 u67 67) u97 97),(R u60 Z2652 60),Z3947⟩,⟨Z786,(R (R Z2005 u111 111) u119 119),Z3319,Z4059⟩,⟨(R (R Z1074 u69 69) u81 81),Z2185,Z3632,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1500,(R u63 Z2398 63),Z3873⟩,⟨(R Z640 u9 9),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3970⟩,⟨Z821,Z2029,Z3428,Z4115⟩,⟨(R u82 Z1119 82),(R u60 Z2226 60),Z3686,(R u82 Z1119 82)⟩⟩,⟨⟨Z403,(R u32 (R u28 Z1618 28) 32),(R u128 Z2478 128),Z3900⟩,⟨Z703,(R (R Z1900 u69 69) u97 97),Z2776,Z4005⟩,⟨(R (R Z938 u20 20) u27 27),Z2053,Z3493,Z4137⟩,⟨Z1182,(R Z2273 u124 124),Z3737,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u73 Z1264 73),Z2330,Z3792⟩,⟨Z512,Z1751,Z2610,(R Z3930 u12 12)⟩,⟨Z751,Z1958,(R u60 (R u28 Z3091 28) 60),(R Z4041 u27 27)⟩,⟨Z1038,(R u98 Z2148 98),Z3591,Z1038⟩⟩,⟨⟨Z310,Z1464,Z2362,Z3830⟩,⟨Z613,(R u34 Z1801 34),(R Z2670 u20 20),Z3952⟩,⟨(R u32 Z793 32),(R (R Z2010 u111 111) u119 119),Z3327,Z4083⟩,⟨(R u18 Z1082 18),(R Z2196 u59 59),Z3639,(R u18 Z1082 18)⟩⟩,⟨⟨Z353,(R u62 Z1509 62),Z2435,Z3877⟩,⟨Z648,Z1854,(R (R Z2747 u119 119) u125 125),Z3974⟩,⟨(R u18 (R u1 Z838 1) 18),Z2037,Z3458,Z4119⟩,⟨Z1132,(R u60 Z2235 60),Z3692,Z1132⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 (R u1 Z1663 1) 34),Z2488,Z3907⟩,⟨Z717,(R u34 Z1906 34),(R Z2805 u126 126),Z4018⟩,⟨Z952,Z2060,Z3500,Z4144⟩,⟨Z1192,Z2281,Z3756,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1211,(R Z2299 u61 61),Z3763⟩,⟨(R u73 (R u65 Z447 65) 73),(R u34 Z1720 34),Z2541,Z3913⟩,⟨Z723,(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z4025⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2086 u9 9),Z3525,Z4158⟩⟩,⟨⟨(R u1 Z212 1),(R Z1337 u92 92),(R u62 Z2337 62),Z3801⟩,⟨(R u73 Z541 73),Z1768,Z2630,(R Z3935 u12 12)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1979 u55 55),(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64),(R Z4046 u27 27)⟩,⟨Z1048,Z2166,Z3614,Z1048⟩⟩,⟨⟨Z318,Z1478,(R Z2381 u126 126),Z3837⟩,⟨Z618,(R u34 Z1814 34),(R Z2699 u124 124),Z3957⟩,⟨Z807,Z2017,Z3339,Z4105⟩,⟨(R u18 Z1094 18),(R Z2218 u111 111),Z3651,(R u18 Z1094 18)⟩⟩,⟨⟨Z382,Z1532,(R Z2458 u64 64),Z3883⟩,⟨(R u73 Z657 73),Z1874,(R (R Z2752 u119 119) u125 125),(R Z3983 u27 27)⟩,⟨(R u82 Z909 82),Z2043,Z3469,Z4127⟩,⟨(R (R Z1155 u31 31) u55 55),Z2254,Z3716,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,Z2311,Z3771⟩,⟨(R u73 Z455 73),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),(R Z3920 u12 12)⟩,⟨Z728,(R u98 Z1938 98),(R u128 Z2902 128),Z4029⟩,⟨(R u82 Z1008 82),(R u73 Z2103 73),Z3543,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1391 u92 92) u123 123),(R u62 Z2345 62),Z3813⟩,⟨Z548,Z1778,(R (R Z2645 u119 119) u123 123),Z3943⟩,⟨(R u32 Z780 32),Z1985,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z4056⟩,⟨Z1064,Z2174,Z3618,Z1064⟩⟩,⟨⟨Z335,(R (R Z1496 u95 95) u125 125),(R u63 Z2392 63),Z3861⟩,⟨Z632,(R u98 Z1829 98),Z2710,Z3965⟩,⟨Z814,Z2025,Z3417,Z4109⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3670,(R u82 Z1113 82)⟩⟩,⟨⟨Z398,(R (R Z1550 u96 96) u126 126),(R u128 Z2473 128),(R Z3895 u12 12)⟩,⟨Z671,Z1881,(R u62 Z2762 62),Z3997⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2047,Z3488,Z4134⟩,⟨(R (R Z1179 u95 95) u119 119),Z2267,Z3732,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1235,(R (R Z2326 u111 111) u125 125),Z3786⟩,⟨(R u73 Z489 73),(R u98 Z1742 98),Z2594,(R Z3926 u12 12)⟩,⟨(R Z748 u31 31),(R u98 Z1948 98),(R (R (R (R u57 Z2935 57) u58 58) u59 59) u61 61),(R Z4038 u27 27)⟩,⟨Z1027,(R u34 Z2128 34),Z3560,Z1027⟩⟩,⟨⟨Z307,Z1452,Z2356,Z3827⟩,⟨Z557,(R (R Z1795 u67 67) u97 97),Z2653,Z3949⟩,⟨(R u32 Z787 32),(R Z2006 u111 111),Z3321,Z4060⟩,⟨Z1076,(R Z2191 u59 59),Z3633,Z1076⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u32 Z1502 32),(R u63 Z2399 63),Z3874⟩,⟨(R Z643 u9 9),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3971⟩,⟨(R Z829 u96 96),Z2031,Z3447,Z4116⟩,⟨(R u82 Z1120 82),Z2228,Z3688,(R u82 Z1120 82)⟩⟩,⟨⟨Z404,(R u32 Z1620 32),(R u128 Z2480 128),(R Z3901 u27 27)⟩,⟨Z706,(R (R Z1901 u69 69) u97 97),Z2782,Z4007⟩,⟨(R (R Z941 u20 20) u27 27),Z2055,Z3495,Z4141⟩,⟨(R u32 Z1184 32),(R Z2274 u124 124),Z3739,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1267 73),Z2331,Z3793⟩,⟨Z530,Z1754,(R (R Z2615 u55 55) u59 59),(R Z3931 u12 12)⟩,⟨Z752,Z1960,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64),(R Z4042 u27 27)⟩,⟨Z1039,(R u98 Z2152 98),Z3594,Z1039⟩⟩,⟨⟨Z314,(R (R Z1469 u31 31) u61 61),Z2364,Z3831⟩,⟨(R Z614 u92 92),(R u34 Z1802 34),Z2679,Z3953⟩,⟨(R u32 Z797 32),Z2011,Z3328,Z4088⟩,⟨(R u18 Z1083 18),Z2198,Z3641,(R u18 Z1083 18)⟩⟩,⟨⟨Z362,(R u62 Z1510 62),Z2446,Z3879⟩,⟨(R u73 Z650 73),Z1855,(R (R Z2748 u119 119) u125 125),Z3975⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,Z3460,Z4120⟩,⟨Z1135,(R u60 Z2240 60),Z3694,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 (R u1 Z1666 1) 34),(R u57 Z2499 57),Z3908⟩,⟨Z718,(R u34 Z1910 34),Z2859,Z4020⟩,⟨Z961,Z2064,Z3505,Z4145⟩,⟨(R u32 Z1196 32),Z2285,Z3758,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1212,(R Z2300 u61 61),Z3764⟩,⟨(R u73 (R u65 Z449 65) 73),(R u34 Z1723 34),(R u34 (R u18 Z2551 18) 34),Z3914⟩,⟨Z724,(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z4026⟩,⟨(R u82 Z997 82),Z2091,Z3536,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1388 u92 92) u95 95),(R u62 Z2339 62),Z3803⟩,⟨(R u73 Z542 73),Z1769,Z2636,(R Z3936 u12 12)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1982 u55 55),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4053⟩,⟨Z1051,Z2170,Z3615,Z1051⟩⟩,⟨⟨Z319,Z1490,(R u63 Z2385 63),Z3854⟩,⟨Z621,(R u98 Z1826 98),Z2700,Z3961⟩,⟨Z808,Z2019,Z3341,Z4106⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3661,(R u82 Z1103 82)⟩⟩,⟨⟨Z385,Z1534,(R Z2459 u64 64),Z3884⟩,⟨Z660,Z1875,Z2753,Z3985⟩,⟨(R u82 Z910 82),Z2044,Z3471,Z4128⟩,⟨Z1156,Z2256,Z3718,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨(R (R (R (R Z483 u2 2) u9 9) u12 12) u26 26),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),(R Z3922 u12 12)⟩,⟨Z729,(R u98 Z1942 98),(R Z2908 u119 119),Z4030⟩,⟨(R u82 Z1009 82),(R (R Z2111 u97 97) u121 121),Z3546,(R u82 Z1009 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u62 Z2348 62),Z3816⟩,⟨(R u73 Z550 73),Z1780,(R (R Z2646 u119 119) u123 123),(R Z3944 u27 27)⟩,⟨Z781,Z1988,Z3317,Z4057⟩,⟨(R (R Z1070 u69 69) u81 81),Z2175,Z3619,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3866⟩,⟨Z633,(R u98 Z1836 98),Z2719,Z3967⟩,⟨Z816,Z2026,Z3424,Z4110⟩,⟨(R u82 Z1114 82),Z2223,Z3680,(R u82 Z1114 82)⟩⟩,⟨⟨Z401,(R (R Z1552 u96 96) u126 126),(R u128 Z2475 128),Z3896⟩,⟨Z694,Z1886,(R u62 Z2767 62),Z3999⟩,⟨Z917,Z2051,Z3489,Z4135⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2270 u124 124),Z3733,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z1256 u9 9) u26 26) u27 27),(R (R Z2328 u111 111) u125 125),Z3787⟩,⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2597,(R Z3928 u12 12)⟩,⟨(R Z749 u31 31),(R u98 Z1949 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4039 u27 27)⟩,⟨Z1032,(R u34 Z2132 34),Z3561,Z1032⟩⟩,⟨⟨Z308,Z1453,Z2357,Z3828⟩,⟨Z606,(R (R Z1796 u67 67) u97 97),(R u60 Z2655 60),Z3950⟩,⟨(R u32 Z791 32),(R (R Z2008 u111 111) u119 119),Z3323,Z4061⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3635,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1503 32),(R u63 Z2401 63),Z3875⟩,⟨(R u73 Z645 73),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3972⟩,⟨(R u18 (R u1 Z833 1) 18),Z2033,Z3451,Z4117⟩,⟨Z1126,(R u60 Z2229 60),Z3690,Z1126⟩⟩,⟨⟨Z405,(R u32 (R u28 Z1623 28) 32),(R u128 Z2481 128),Z3902⟩,⟨Z713,(R (R Z1903 u69 69) u97 97),Z2783,Z4009⟩,⟨Z948,Z2056,Z3496,Z4142⟩,⟨(R u32 Z1190 32),(R Z2275 u124 124),Z3745,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u73 Z1273 73),(R u62 Z2332 62),Z3794⟩,⟨(R (R (R Z533 u9 9) u12 12) u27 27),Z1763,(R (R Z2616 u55 55) u59 59),(R Z3932 u12 12)⟩,⟨Z755,Z1962,(R u62 Z3197 62),(R Z4043 u27 27)⟩,⟨Z1043,(R u98 Z2154 98),Z3595,Z1043⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),Z2368,Z3832⟩,⟨(R Z615 u92 92),(R u34 Z1810 34),Z2680,Z3954⟩,⟨(R Z799 u12 12),Z2013,Z3331,Z4095⟩,⟨(R u18 Z1087 18),Z2205,Z3642,(R u18 Z1087 18)⟩⟩,⟨⟨Z377,(R u32 Z1514 32),Z2448,Z3880⟩,⟨(R u73 Z651 73),Z1866,(R Z2749 u119 119),Z3976⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2040,Z3462,Z4124⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2245 u12 12),Z3697,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 (R u1 Z1668 1) 34),Z2511,Z3909⟩,⟨Z719,(R u34 Z1916 34),Z2872,Z4022⟩,⟨(R (R Z964 u67 67) u81 81),(R u57 Z2067 57),Z3517,Z4146⟩,⟨(R u32 Z1197 32),Z2287,Z3759,(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

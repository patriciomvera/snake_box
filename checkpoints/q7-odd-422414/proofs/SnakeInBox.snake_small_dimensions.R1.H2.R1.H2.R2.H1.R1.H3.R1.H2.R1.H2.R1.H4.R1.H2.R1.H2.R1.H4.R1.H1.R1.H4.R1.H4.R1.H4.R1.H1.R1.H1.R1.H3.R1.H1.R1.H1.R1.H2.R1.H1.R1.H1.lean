import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362894422) (lf 155655) (lf 155655)) (lf 8633913990596238000266) (lf 14832836821) (lf 3416479)) (node (node (lf 96216999387271) (lf 133057014022256) (lf 96216999387271) (lf 96216999387271)) (lf 3825655831) (lf 53332555817045) (lf 3162439)) (node (lf 119307280490633) (lf 1441187618913452080) (lf 58830516477995) (lf 105562780467216)) (node (lf 352291) (lf 981896882577490058) (lf 68727597867123) (lf 16107462768))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 122609976631447) (lf 3391773)) (node (lf 1812127763) (lf 1531963) (lf 139103053717661) (lf 3539291)) (node (lf 3959644171) (lf 1859779) (lf 1941613) (lf 13087473688)) (node (lf 1876149) (lf 15906513101) (lf 9298262528114529304756) (lf 128654538260526))) (node (node (node (lf 92919001391241) (lf 131956025983066) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 66526963769369) (lf 3309863)) (node (lf 954862087519248530) (lf 33539064504349) (lf 63229100089443) (lf 3457387)) (node (lf 1286173) (lf 6912794631) (lf 132507057627309) (lf 117658213859356)) (node (lf 1384489) (lf 62128917192781) (lf 8121032761) (lf 131953610063926))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 1558296054712582170) (lf 3522875)) (node (lf 118209782161559) (lf 103916399599773) (lf 6912794663) (lf 3424633)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 132507124990160) (lf 12886237248)) (node (lf 32438747488267) (lf 133605092909203) (lf 139104664395965) (lf 136351925076026)))) (node (node (node (node (lf 1138823) (lf 1597536) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 16443416725) (lf 3383707)) (node (node (lf 95667109314694) (lf 138554706460786) (lf 95667109314694) (lf 95667109314694)) (lf 12282282134) (lf 68725718605853) (lf 3457359)) (node (lf 972865490711134356) (lf 1581244) (lf 1630361895557480490) (lf 9664462864)) (node (lf 1400995) (lf 6241755211) (lf 112434676543674628493180980) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417126) (lf 999917878962077846) (lf 3440927)) (node (lf 5570453523) (lf 1414163272302936090) (lf 1135028616763703452) (lf 3408225)) (node (lf 102814874558611) (lf 1745091) (lf 68727060930605) (lf 15369175064)) (node (lf 30239724199943) (lf 15906480269) (lf 991319) (lf 138550143057966))) (node (node (node (lf 1138699) (lf 827488) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 136903762043081) (lf 3359023)) (node (lf 3691192343) (lf 35738221977629) (lf 860261) (lf 3309933)) (node (lf 88521223397525) (lf 117661100425350) (lf 16175194347) (lf 10469818396)) (node (lf 7046766631) (lf 132505178546321) (lf 136905641238745) (lf 105565599039546))) (node (node (node (lf 24740957921293) (lf 16644874360) (lf 24740957921293) (lf 24740957921293)) (lf 3825639445) (lf 122610379350171) (lf 3375425)) (node (lf 963853893275631750) (lf 139101174472885) (lf 62129454243913) (lf 3375485)) (node (lf 2342934) (lf 8560262142083443769480) (lf 7852679251) (lf 14362632278)) (node (lf 102816082665643) (lf 8929188018558074372242) (lf 139104597278908) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 1597542) (lf 1204363) (lf 1204363)) (lf 4094009357) (lf 48934106488855) (lf 3244301)) (node (lf 114909770817679) (lf 35737953558553) (lf 53332555702301) (lf 3277139)) (node (lf 1269787) (lf 1597507) (lf 131407411962059) (lf 133050571571216)) (node (lf 1384611) (lf 7315628109) (lf 139104664576213) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 53332287348809) (lf 3178789)) (node (lf 14161207443) (lf 12617998490) (lf 14967062742) (lf 3514795)) (node (lf 120409073885339) (lf 1745101) (lf 139104396091627) (lf 133051108442136)) (node (lf 88859811120682653817520134) (lf 22415016006) (lf 942135) (lf 13087719478))) (node (node (node (lf 9597722763) (lf 16107044960) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 136903761928345) (lf 3522863)) (node (lf 3691175943) (lf 68723839311901) (lf 1908965) (lf 3457393)) (node (lf 121508719730843) (lf 7047159881) (lf 1974385) (lf 136349911810076)) (node (lf 11342766217) (lf 131955422724240) (lf 16712007896) (lf 119859250413626))) (node (node (node (lf 95118293049483) (lf 16107044966) (lf 95118293049483) (lf 95118293049483)) (lf 93091568025198314593337364) (lf 122610245066907) (lf 3522881)) (node (lf 48932092846103) (lf 139100905971869) (lf 136905372803273) (lf 3539325)) (node (lf 106113677893777) (lf 6107521035) (lf 7718199347) (lf 1335392)) (node (lf 129205167038635) (lf 7852433491) (lf 1949918) (lf 15369502784)))) (node (node (node (node (lf 1597587) (lf 16241279043) (lf 1597587) (lf 1597587)) (lf 11611234445) (lf 12617969311018801217558) (lf 3211543)) (node (lf 936828446616682632) (lf 35737953443865) (lf 121510733455517) (lf 3277145)) (node (lf 6107144219) (lf 811075) (lf 1071986469458690218) (lf 10939990040)) (node (lf 1482921) (lf 14832738507) (lf 136905641074869) (lf 119858445107246))) (node (node (node (lf 13356032135) (lf 14630518874) (lf 13356032135) (lf 13356032135)) (lf 130853629149326) (lf 66526963769429) (lf 3309861)) (node (lf 86321931657363) (lf 35738222026805) (lf 193520556802136) (lf 3211625)) (node (lf 981870491076804746) (lf 1630279) (lf 139104127639725) (lf 100066027552796)) (node (lf 100617059360903) (lf 6510223433) (lf 2039929) (lf 12214640694))) (node (node (node (lf 10403045515) (lf 835685) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 51133398212635) (lf 3473717)) (node (lf 100615582834835) (lf 106115557187741) (lf 7047274567) (lf 3178869)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 1657386792259289136) (lf 12215148598)) (node (lf 1400875) (lf 133605092925651) (lf 1711436585662906428) (lf 12483084346))) (node (node (node (lf 112711552966797) (lf 131957099724906) (lf 112711552966797) (lf 112711552966797)) (lf 1499191) (lf 999920078253801626) (lf 3227973)) (node (lf 119307280507029) (lf 9298010295745849426076) (lf 1080992018976014504) (lf 10939924496)) (node (lf 105563922071696) (lf 129207314784459) (lf 16376553682) (lf 1335398)) (node (lf 129204361715851) (lf 7852433429) (lf 3227907) (lf 133053792796736))))) (node (node (node (node (node (lf 286727) (lf 14630469699) (lf 286727) (lf 286727)) (lf 1417261) (lf 16443449557) (lf 3482023)) (node (node (lf 79174434898054) (lf 136355548954736) (lf 79174434898054) (lf 79174434898054)) (lf 3691307031) (lf 53332555817037) (lf 3342667)) (node (lf 119307817394313) (lf 175926223011896) (lf 1630362445917470794) (lf 13087408144)) (node (lf 417827) (lf 1053954476615417994) (lf 68727329415221) (lf 16241279011))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 1062952877763674252) (lf 999917878962176198) (lf 3522845)) (node (lf 3422740499) (lf 33539064422427) (lf 139103053652125) (lf 3244381)) (node (lf 6107127819) (lf 11953940565911115726914) (lf 68727060930667) (lf 117657945423896)) (node (lf 1026919682631073954) (lf 14027432077) (lf 9298276040562678857908) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 133055537627226) (lf 110511187435657) (lf 110511187435657)) (lf 26941189333009) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 1237015) (lf 68723570860085) (lf 1053967672365564066) (lf 3506539)) (node (lf 51131384569883) (lf 98531217821732469624815622) (lf 8855504637150434525356) (lf 119857237147676)) (node (lf 3288670247) (lf 62128917192777) (lf 8120901689) (lf 133053121708086))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 3557187605) (lf 1558295504352788506) (lf 3277117)) (node (lf 118209782145171) (lf 139100906021037) (lf 13208337187768711561254) (lf 3449251)) (node (lf 19193348118) (lf 15638143177) (lf 132507124957392) (lf 1597475)) (node (lf 58827831894059) (lf 133605361344659) (lf 139104127525053) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 1597541) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 1761367) (lf 3227913)) (node (node (lf 1225023082331250700) (lf 138555109113976) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 12282282134) (lf 68725987057749) (lf 3490127)) (node (lf 972861642219094152) (lf 12953551008) (lf 131407546245347) (lf 9664512016)) (node (lf 1859747) (lf 6241787981) (lf 139104933028083) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 166029477404714) (lf 999917328870719638) (lf 3473695)) (node (lf 10403094675) (lf 1414162721943142426) (lf 1135028616763637916) (lf 3440993)) (node (lf 120407060603027) (lf 1679561) (lf 110016382146554406048989228) (lf 10201382936)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 991287) (lf 102266795671606))) (node (node (node (lf 2885902347) (lf 1876064) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 119311441666201) (lf 3408175)) (node (lf 5838675991) (lf 68723839311925) (lf 893029) (lf 3285391)) (node (lf 103914654638235) (lf 1646665) (lf 16175194287) (lf 128653330300956)) (node (lf 3825606697) (lf 131955422757064) (lf 136905574121688) (lf 12482797626))) (node (node (node (lf 9887797121271134789642) (lf 16912449637) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852204085) (lf 121510733439131) (lf 3408193)) (node (lf 963870385950048390) (lf 106115557073053) (lf 62129454243881) (lf 3391869)) (node (lf 19193348118) (lf 1663051) (lf 64329148424243) (lf 14630469667)) (node (lf 96218878664843) (lf 8929206032956583854226) (lf 139104060407996) (lf 119859653066816)))) (node (node (node (node (lf 1335435) (lf 15705071722) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 5973401623) (lf 3457297)) (node (lf 114909770817673) (lf 66524816023607) (lf 68725987057693) (lf 3539287)) (node (lf 1946378259) (lf 581699) (lf 131407411962027) (lf 136349106503696)) (node (lf 1417379) (lf 6241755149) (lf 139104664576181) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 133055269191766) (lf 13355835527) (lf 13355835527)) (lf 131403384971431) (lf 66526963769431) (lf 3195173)) (node (lf 14161240211) (lf 103366643761306) (lf 53332555800657) (lf 3539297)) (node (lf 120409073868947) (lf 1876173) (lf 132507057873101) (lf 136349643374616)) (node (lf 100617059377319) (lf 22414966854) (lf 843863) (lf 117659958689846))) (node (node (node (lf 10403029131) (lf 16241279072) (lf 10403029131) (lf 10403029131)) (lf 62126769446929) (lf 977398781112287384) (lf 3162419)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 1941733) (lf 3482023)) (node (lf 103914654638221) (lf 5973286921) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 15637749927) (lf 1728595) (lf 2072701) (lf 12483035194))) (node (node (node (lf 112710479093899) (lf 16241279078) (lf 112710479093899) (lf 112710479093899)) (lf 16443220149) (lf 122610245001371) (lf 3547567)) (node (lf 48932092846089) (lf 139100905906333) (lf 136905372803241) (lf 3383707)) (node (lf 106113677861009) (lf 7181262859) (lf 134706483716307) (lf 1335397)) (node (lf 129204227498123) (lf 6241853525) (lf 3162371) (lf 12885737536)))) (node (node (node (node (lf 873787397950750854) (lf 16241942642) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218155) (lf 122610110882003) (lf 3424537)) (node (lf 936836693155233932) (lf 66524816023593) (lf 139103053766861) (lf 3359067)) (node (lf 50031738724379) (lf 1630403) (lf 1071986469458493610) (lf 100065759117336)) (node (lf 1876137) (lf 15906480331) (lf 139104664330421) (lf 11677728814))) (node (node (node (lf 9740205152083657170950) (lf 14630559834) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 130853629116558) (lf 53332287332377) (lf 3326245)) (node (lf 99516339658901) (lf 35738222026797) (lf 193520556802128) (lf 3342697)) (node (lf 981886983818403986) (lf 6912811079) (lf 130307900154029) (lf 102265050841116)) (node (lf 819750800968704162) (lf 7584096337) (lf 8121131097) (lf 15369420854))) (node (node (node (lf 11476787339) (lf 1876070) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3211577)) (node (lf 118207768879251) (lf 139101174472891) (lf 7047274535) (lf 3309941)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 132507057856721) (lf 12482723875)) (node (lf 32438747504683) (lf 133605361361107) (lf 1711436585126035516) (lf 128655343566906))) (node (node (node (lf 918828891648401546) (lf 133056611369066) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825655859) (lf 990912328639266970) (lf 3260741)) (node (lf 88520954929289) (lf 9298023808193998979228) (lf 1117020815994978472) (lf 95667175669776)) (node (lf 105563922038928) (lf 120410282221707) (lf 134156727894226) (lf 15704342563)) (node (lf 129205167022219) (lf 14564368595) (lf 3293443) (lf 136352327729216))))) (node (node (node (node (node (lf 155659) (lf 14631329882) (lf 155659) (lf 155659)) (lf 3288703019) (lf 16443482325) (lf 3514795)) (node (node (lf 95667176464522) (lf 138554572243056) (lf 95667176464522) (lf 95667176464522)) (lf 1499302) (lf 68725987057755) (lf 3359055)) (node (lf 720660063086346376) (lf 175926223011888) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 811043) (lf 1679437) (lf 68727597867061) (lf 16241680498))) (node (node (node (lf 4764917767) (lf 119861129461846) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 999917878962176150) (lf 3359007)) (node (lf 5570224147) (lf 1414163272303001642) (lf 1135028616763703500) (lf 3318163)) (node (lf 6107389979) (lf 1646787) (lf 68726792478797) (lf 119856968712216)) (node (lf 1368103) (lf 15906611405) (lf 991347) (lf 133052584837166))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 136903762043093) (lf 3244331)) (node (lf 1677910035) (lf 68723570860077) (lf 1089996469384528034) (lf 3178861)) (node (lf 10478164998020038606868) (lf 118210990497927) (lf 9298226494919463764140) (lf 10469769244)) (node (lf 3825541159) (lf 62128917192721) (lf 66527500640313) (lf 136351656640566))) (node (node (node (lf 7453250302387237781643) (lf 16242221170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171315) (lf 122610379350227) (lf 3326269)) (node (lf 118209782145159) (lf 139100906021021) (lf 1908841) (lf 3187075)) (node (lf 19193348118) (lf 14564270217) (lf 132506990739664) (lf 1597603)) (node (lf 58827026554891) (lf 8929206034056162730178) (lf 139104597410012) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 1876163) (lf 1335431) (lf 1335431)) (lf 3288702989) (lf 5973401683) (lf 3326217)) (node (lf 1225023082331250696) (lf 35737953558581) (lf 53332555767837) (lf 3539279)) (node (lf 972865490711134344) (lf 12953551008) (lf 130307900334251) (lf 128652524994576)) (node (lf 434211) (lf 7315529805) (lf 136905641320661) (lf 16912769148))) (node (node (node (lf 13355786375) (lf 14362132566) (lf 13355786375) (lf 13355786375)) (lf 166029477404710) (lf 1777753) (lf 3490079)) (node (lf 14161191059) (lf 103916399583387) (lf 1135028616360984732) (lf 3473761)) (node (lf 102814874558603) (lf 1745097) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 56628003266567) (lf 183623811153990) (lf 942183) (lf 105565330604086))) (node (node (node (lf 5033385995) (lf 835680) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 136903762043033) (lf 3457327)) (node (lf 3691175955) (lf 35738221912093) (lf 958565) (lf 3375473)) (node (lf 121506840682651) (lf 5973286983) (lf 16040943791) (lf 131951865233436)) (node (lf 3825541129) (lf 114912656949392) (lf 16712106216) (lf 13087752250))) (node (node (node (lf 86321394720907) (lf 16913309820) (lf 86321394720907) (lf 86321394720907)) (lf 4094074901) (lf 121510733373595) (lf 3473729)) (node (lf 1253401) (lf 139101174472877) (lf 66528037642313) (lf 3416479)) (node (lf 88521223381137) (lf 6107537483) (lf 7718330451) (lf 14631067738)) (node (lf 129204361732267) (lf 1744981) (lf 1139544861982818492) (lf 12885688384)))) (node (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (lf 7315234829) (lf 5839151127) (lf 3490065)) (node (lf 720655664502898824) (lf 35737953542169) (lf 105181121517887267174711324) (lf 3178841)) (node (lf 1946378251) (lf 614467) (lf 129207851638955) (lf 138548129792016)) (node (lf 1482915) (lf 7315496973) (lf 139104933028053) (lf 13087653934))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 53332287348761) (lf 3227941)) (node (lf 945840594210685075) (lf 12550750362) (lf 1585320401323098192) (lf 3359079)) (node (lf 120409073868939) (lf 1876181) (lf 132507057873069) (lf 138548666662936)) (node (lf 96218610196615) (lf 1712209) (lf 843831) (lf 119858981978166))) (node (node (node (lf 11476770955) (lf 16643981408) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 1117012018828214424) (lf 3309875)) (node (lf 5838921751) (lf 106115557187765) (lf 2007269) (lf 3506545)) (node (lf 121508719763613) (lf 14027399367) (lf 1657386792527921200) (lf 11678277678)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 1711436585663037532) (lf 12483076154))) (node (node (node (lf 95118293082253) (lf 16643981414) (lf 95118293082253) (lf 95118293082253)) (lf 16443154581) (lf 999920078253867210) (lf 3178821)) (node (lf 10330573028832560988180) (lf 7084401006900703232156) (lf 132506789159081) (lf 83572547584016)) (node (lf 88521156264080) (lf 58829979607051) (lf 134156727894226) (lf 1876131)) (node (lf 102816082649227) (lf 7852466261) (lf 3187075) (lf 128655746220096)))) (node (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 119311441748119) (lf 3244315)) (node (lf 936836693155233928) (lf 66524816023577) (lf 121510733389981) (lf 3391835)) (node (lf 3959644179) (lf 1663171) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 1482925) (lf 13758980237) (lf 9298276040563618513076) (lf 15369355310))) (node (node (node (lf 84122371432583) (lf 14630568026) (lf 84122371432583) (lf 84122371432583)) (lf 1071952929991475342) (lf 66526963769417) (lf 3162407)) (node (lf 117108525703317) (lf 35738222026781) (lf 193520556769360) (lf 3359083)) (node (lf 981886983818403978) (lf 6912925767) (lf 139104396091597) (lf 105563585773596)) (node (lf 783718705347707014) (lf 6510223377) (lf 8121131065) (lf 12214648886))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 1482805) (lf 12765561280206010400794) (lf 3359035)) (node (lf 100615582834823) (lf 103916399665309) (lf 6913024071) (lf 3342709)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 1085498367919587536) (lf 12483584058)) (node (lf 58827026571307) (lf 133605361377491) (lf 139104664527069) (lf 131953878499386))) (node (node (node (lf 918828892453707914) (lf 136355146301546) (lf 918828892453707914) (lf 918828892453707914)) (lf 31339772698647) (lf 999919527894007962) (lf 3293509)) (node (lf 119307817394327) (lf 1581121) (lf 1925227) (lf 100065222246416)) (node (lf 1335331) (lf 129206375243915) (lf 16309305554) (lf 15704809578)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 3326211) (lf 138551351017536))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 786499) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 14832803989) (lf 3547567)) (node (node (lf 95667176464518) (lf 136355683172466) (lf 95667176464518) (lf 95667176464518)) (lf 1499286) (lf 53332555816989) (lf 3408207)) (node (lf 7969714099905612644488) (lf 175926222979120) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 1368227) (lf 5436448843) (lf 112434528969722038816768052) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 14362083414) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417126) (lf 972895731106496662) (lf 3408159)) (node (lf 3422773267) (lf 1414163272303001626) (lf 995415378645057692) (lf 3375457)) (node (lf 85232590957988797898440714) (lf 1679555) (lf 68726792478765) (lf 10201333784)) (node (lf 56628003282983) (lf 14832738445) (lf 991335) (lf 136351119769646))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446959) (lf 119311441764505) (lf 3309867)) (node (lf 1677910023) (lf 68723570860061) (lf 827491) (lf 3244397)) (node (lf 10478164998020038606860) (lf 109964519030918) (lf 9298240007367613317292) (lf 15369207836)) (node (lf 2751782921) (lf 132505178579089) (lf 13872496542763149099064) (lf 138550679928886))) (node (node (node (lf 15944059559947) (lf 16643981413) (lf 15944059559947) (lf 15944059559947)) (lf 4094107701) (lf 122610379350219) (lf 3350935)) (node (lf 819738705199775878) (lf 106115557138589) (lf 66528037642343) (lf 3219847)) (node (lf 2342938) (lf 15638012041) (lf 1990771) (lf 14362001443)) (node (lf 90068884478223274941366282) (lf 8043744303020015894674) (lf 139104597409980) (lf 13087801408)))) (node (node (node (node (lf 1597575) (lf 835651) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 5973401671) (lf 3457291)) (node (lf 114908697059465) (lf 35737953558569) (lf 68725987057741) (lf 3162451)) (node (lf 972865490711117960) (lf 1581216) (lf 130307900137643) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 136905641320629) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 166029410254886) (lf 53332287348821) (lf 3522847)) (node (lf 10403111059) (lf 12617998506) (lf 14967070935) (lf 3490145)) (node (lf 120407060603019) (lf 1876169) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 88858040197222780681601030) (lf 22415016010) (lf 942167) (lf 12214362166))) (node (node (node (lf 9814001136677395988491) (lf 15704342624) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 35737416572945) (lf 136903762026649) (lf 3506479)) (node (lf 5838659603) (lf 68723839311917) (lf 1876195) (lf 3408241)) (node (lf 86322065875085) (lf 5973352521) (lf 131957436268718) (lf 133051376877596)) (node (lf 7046897705) (lf 131955422757008) (lf 16712106200) (lf 117660227125306))) (node (node (node (lf 95117487743115) (lf 15704342630) (lf 95117487743115) (lf 95117487743115)) (lf 7852236853) (lf 122610245066955) (lf 3506497)) (node (lf 48929945346069) (lf 139101174472861) (lf 108807751456828358694338600) (lf 3506557)) (node (lf 106113677893785) (lf 7181393995) (lf 7718330419) (lf 786467)) (node (lf 102815948431499) (lf 5973385299) (lf 1958111) (lf 12885729344)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 5839052823) (lf 3162391)) (node (lf 7674566190327676371080) (lf 66524816023605) (lf 139103053766869) (lf 3211609)) (node (lf 3959660571) (lf 680003) (lf 1071986469458690250) (lf 85772107743256)) (node (lf 1417385) (lf 14027432139) (lf 139104933028021) (lf 117659421818926))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 130853629149350) (lf 66526426882073) (lf 3260709)) (node (lf 1220629) (lf 1548349) (lf 1585320401323098192) (lf 3178857)) (node (lf 837755303000948874) (lf 1026937276964864194) (lf 139104127639757) (lf 10940022812)) (node (lf 100616656707719) (lf 6510223437) (lf 712759) (lf 12214599734))) (node (node (node (lf 13624254603) (lf 16912449632) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 1794139) (lf 3326259)) (node (lf 84023517546404981246148614) (lf 106115557187757) (lf 7047274595) (lf 3539313)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 1657386792527724592) (lf 12214255651)) (node (lf 127554691580040) (lf 120410953392339) (lf 1711436585663037500) (lf 15369453626))) (node (node (node (lf 112710479126669) (lf 16912449638) (lf 112710479126669) (lf 112710479126669)) (lf 134153036538004) (lf 999920078253867162) (lf 3195205)) (node (lf 88520954929301) (lf 9298023808194401697964) (lf 136904835670185) (lf 85771570872336)) (node (lf 105563922071704) (lf 99740291233316286277107722) (lf 16376553698) (lf 835619)) (node (lf 129205167055019) (lf 5973385237) (lf 3195139) (lf 131954281152576)))) (node (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 122610110881943) (lf 3375389)) (node (lf 936836693155217544) (lf 94300641405253634983526424) (lf 139103053766813) (lf 3473755)) (node (lf 6107127827) (lf 1728707) (lf 1071985919098699946) (lf 105563317338136)) (node (lf 1876141) (lf 14832771277) (lf 9150688575524852891828) (lf 11677777966))) (node (node (node (lf 110511187370119) (lf 128657491050586) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622125) (lf 53332287234073) (lf 3211559)) (node (lf 954862087250813074) (lf 68723839311931) (lf 1859683) (lf 3391851)) (node (lf 981886983751221386) (lf 5839052807) (lf 139104396091565) (lf 13087506460)) (node (lf 819747502366670982) (lf 7583965201) (lf 8121032793) (lf 128655075131446))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 3825639475) (lf 1558296054712647706) (lf 3391803)) (node (lf 118207768879239) (lf 139100906021045) (lf 6913024039) (lf 3252619)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 132507124990184) (lf 12885426211)) (node (lf 58827831877675) (lf 120410953375891) (lf 139104664527037) (lf 133053390143546))) (node (node (node (lf 96216999387275) (lf 138554169589866) (lf 96216999387275) (lf 96216999387275)) (lf 3825655847) (lf 1810525) (lf 3342661)) (node (lf 119307817394325) (lf 35738222010417) (lf 59930564976683) (lf 102264245534736)) (node (lf 319523) (lf 129207314768011) (lf 2007157) (lf 16107044899)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 3350935) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6a446c3dd0845 0x1e4a447c7090492 0x1c023c9c24904a6 0x1bee3c986fb048e) (w 0xcda3c9c3bb0759 0x1bcc35a489186ba 0x224e37986248d6b 0x225e0b288958cd2)) (q (w 0x19a244cc4410e55 0x1104397489b8de6 0x59244ec88310a2 0x21143f0889f824a) (w 0x19c630386709143 0x226442648a3860e 0x1814337489990ea 0xac2452c62d060e))) (q (q (w 0x1b8c37048a78222 0x22a609287d28dc3 0x1922225c44b066d 0x224c35348ab8de6) (w 0x1972457c169115b 0xf14385465d8de6 0x226c32448b190e2 0x22ce1ee84749137)) (q (w 0x1b3245ac3971121 0xeac19b48b78de6 0x22ee35384bc9173 0x1b1a45ec6070c5d) (w 0xc8c29686790dbe 0x185635886148a5b 0x44445fc1d90565 0x189432481670456)))) (q (q (q (w 0x6e414446498c12 0x145a461c0dd1183 0x22ac36648c58ae6 0x23261238306918f) (w 0x232e42084870e99 0x233632686d30c55 0xa2a467c0c3050d 0xc8428b48d1834a)) (q (w 0xf1425e48d3863a 0x169c2d4882c91ab 0x21d42d9883491af 0x4940b348d991ae) (w 0x16a42db87c491b7 0x20d42d587b291bb 0x16ac3de48df91ba 0x16d443a48e18b4e))) (q (q (w 0x8aa471c8e10f8a 0x17142ac48e583c6 0x1a9c3668307097a 0x169c41e45c58cd2) (w 0x18c4372865291cf 0x11a329c18f04b6 0xd7421448e98056 0xe40de48eb86aa)) (q (w 0x23be1aa834691db 0x14d411c805d0a35 0x23340b348f183da 0x23d615b88a691e7) (w 0xc0c152865d0cd1 0x5bc3f648f7857e 0x23ee298855c91f3 0x15e247ec44d0ba1))))) (q (q (q (q (w 0x14c428b48ff8b16 0xc1444a81689203 0x1ff416c87e29207 0xbbc17287c8920b) (w 0x1bb43544905920a 0x242625d89078dd6 0x6a485c4f10b95 0x1ba2486c8010ed2)) (q (w 0x1ac4357490f8c12 0x12ec489c66f1223 0x1a263698688922b 0x193c345c6b10d15) (w 0x246611683b1122f 0x12ea312c90f0c49 0x58e0b1890f915a 0x246e37586ed0cd5))) (q (q (w 0x2476095812f0035 0x1a9c48fc6f30d35 0x248e376865e9243 0x24743e849258c4e) (w 0x6a48ec7cd0eba 0x4b43b6c8050eda 0x247648e81310252 0x6a493c91f0dd1)) (q (w 0x6a411c78d1046 0x6a3b0c7e70ec2 0x6a3b8c7711012 0x19fa3aec7cd0eba) (w 0x24a631d83230bfe 0xc12223c4470895 0x180c326444b9226 0x24ae336822d0c9b)))) (q (q (q (w 0x4ee09e80110275 0x4f600a8019026d 0x1dd619b87750035 0x24b618e831f08e9) (w 0x24be26984d50bc9 0x1eb2498c0af01d5 0x1d6400d49338b6e 0x181c32847598f62)) (q (w 0x24d60f582388ca3 0xcda49bc5b70f8d 0x1bb437549398936 0x1816302862c9277) (w 0x68a316c44d0b9d 0xa4c42a493d83a6 0x18ca49fc7b70fda 0x196e0c7865b0dce))) (q (q (w 0x250641385a910a9 0x1da641587690345 0x179a4a1c6750645 0x68a4a2c4d309aa) (w 0x1f823c6c86d0f1a 0x18ea436c7cf0b52 0x19fc2ffc18f0bfe 0x173a31dc32304d2)) (q (w 0xb5c18449478b16 0x13542c7893c9293 0x24f60c385cf0ba2 0x252e158805f055d) (w 0x8b44a6c8ab0d4d 0x1e6c0fa8770929f 0x254e0c3828a92a3 0x255618d831f0855)))))) (q (q (q (q (q (w 0x1fe24abc1f70a35 0x1fea4acc7fb0b4a 0x21524adc7ad0b56 0x1eda4aec7b70b56) (w 0x2586413895f8b6e 0xc124b1c58b0aed 0x1bcc34249659256 0xec44b4c6a712cf)) (q (w 0x1a724b6c4bb12d7 0x162c2e5496f8dda 0x25ce344862a92e3 0x14f42b049758762) (w 0x25e64ba816892ef 0x1d4a4bdc13b00c9 0x1d224bec2bf057a 0x1f7a4bfc7d9057a))) (q (q (w 0x5a24c0c74f057a 0x196c14f48a5914a 0x6a32dc867053f 0x6a4c1c7550f2a) (w 0x12740ac495392a6 0x1d1408c8838930b 0x133c26a8574930f 0x8b446681689313)) (q (w 0x6f60c381bc9317 0x15842af835f09f5 0x26360d9823a89f7 0x16cc4c7c5ad1065) (w 0x1f6408b87489323 0x265616a82ae9327 0x265e26884d50b99 0x158a4ccc0d9050d)))) (q (q (q (w 0x1b424cdc35d06c6 0x267e2ac899d8c06 0x1d1442b84891071 0x85c10f851a9343) (w 0x134c1d085469347 0x1bce37986bc934b 0xb1c4d3c1e30551 0x26ae12283069353)) (q (w 0x2524d6c92b060d 0xc0a4d7c05500b6 0x6ac41e491b9236 0x134c2a249b18f6a) (w 0x26ce37285f28a8b 0x26d60c780070c62 0x8ba0eec1dd03ca 0x226c18249b783c6))) (q (q (w 0x91415f889b8456 0x17d42f980069373 0x17d635e85068be7 0x17d235ec93b0d9d) (w 0x15fc2eb45f58c12 0x6ee0c381ba9377 0x1e9a4dec2f90611 0x19824dfc7e103c6)) (q (w 0x133c26246078c0e 0x197437444c58316 0x17c030851e8cc3 0x16c02e851e9383) (w 0x271629885189387 0x19b2342c8b70d09 0x101425346038c06 0x180e30186d0916f))))) (q (q (q (q (w 0x24e2368c5310bc9 0x24e623a8497892e 0x8e2360c6d30d81 0x1bb435f49c7842e) (w 0xfa61ff83e88d7f 0x180415b865f0551 0x197e463822a8c03 0x11f2463c4050bd5)) (q (w 0x1a3a4e4c31d063e 0x1fda347c6750dca 0x91438749cb8ac6 0x89412389cd8f46) (w 0x273637d89cc939f 0x11f24e8c5230bb5 0x148c2ab49d387ba 0xd401c842a93ab))) (q (q (w 0x2766200833693af 0x172a4edc5210ac1 0x17424eec4e50afe 0x1c6400d49df89ca) (w 0x1ba42ed47198e42 0x26cc33a46098c12 0x130a33ac323000e 0x9644da47218a9a)) (q (w 0x9cc2d149b384aa 0x64400d49e18bc2 0x24a6494818e8323 0x20b24f1c4030bc9) (w 0x133c26149e58356 0x112e22584b88987 0x12a625483310955 0x1092255c6b10da9)))) (q (q (q (w 0xde423c46b187ba 0x10142ba49e78936 0x27ae1ed847713d3 0x27b627b84490b95) (w 0x27be21583570849 0x27c607180e50035 0xfe41ca82151251 0x17642ed82970536)) (q (w 0x1ba41818145028e 0x12e21cac6690c3e 0x27d60b289f3915a 0x274c23a811108fe) (w 0x11da4fbc3dd095e 0x5924fcc47d0732 0x1bb431349fb8196 0x27fe492816693fb))) (q (q (w 0x280e15f8a01854e 0x19d61b683710ce9 0xe5616881190729 0x27ec502c9250551) (w 0x1841c14a07822e 0xc0a504c47708ea 0x182434d4a0b85a2 0x148c281460988b6)) (q (w 0xb41ad80468d37 0x28360b7830a86b7 0x1a72507c2bf0f8d 0x118444f869d93fa) (w 0x46423049fd824a 0x150419b4a1186de 0x285613982ae9427 0x59c50bc8ad0979))))))) (q (q (q (q (q (q (w 0x59250dc3bd1433 0x9c0234a1d822e 0x1182013c09f0136 0x248425c4a1f890a) (w 0x145a511c45f1443 0x12ac3574a258a6e 0x13a41e185528957 0x289e1dd85568d5f)) (q (w 0xeb2514c3bb0975 0x28b625e8a2b92d2 0x173a517ca1702c9 0x154a518c58d088a) (w 0x16d43c74a338776 0x28de0fd82b4946b 0x28e63d385a70f3d 0x1e5a51dc3b90979))) (q (q (w 0x169c3d34a3d8b66 0x290635484b8947f 0x290e3cf8a311479 0x2832522c1b70511) (w 0x19fc1914a4785b2 0x28fa524c3b70cff 0x12ea521c79f1486 0xd1c2114a4b876a)) (q (w 0x293e4568164949b 0x1092528c173061d 0xa9a01bc423006e 0x16cc3cf4a53858e) (w 0x12ac25a4a558f2e 0x139421685d094af 0x293601b8a4c94b3 0x28ba52dca350f3d)))) (q (q (q (w 0x10ac21680c3024a 0x1e9a52ec7910846 0x10b427284e70ba2 0x1b3c1dd84b50aa6) (w 0x175437586ed0d52 0x148424285790afe 0x1ea4299879f0f46 0x1e5452183370a6e)) (q (w 0xd40de44e78f3a 0x2986142828714bf 0xa14143819914bd 0x139e273879a94bf) (w 0x11d4531c4af1479 0xe941cd84e70f32 0x1e5452183370f3e 0x10b425a44e78f3a))) (q (q (w 0x1bb4142893d0d52 0x15dc2bf85d50dd6 0x1e8c290850b0776 0x290e49084ba8a17) (w 0x121452d850b0be1 0x142e29b853b0f52 0x296e19b83d91479 0x139c3ca879d0a16)) (q (w 0x1e6c3cf8a3f0f3e 0x142c2998a5a8a17 0x1e7c27387950f3a 0x1e641ee8a3c8a17) (w 0x142e3cf84e70a16 0xa1a52dc5490be1 0x1e5c3c78a658842 0x1e7c27385b30b6a))))) (q (q (q (q (w 0x2c414344e78a16 0x299e2c785768a17 0xc8a534c3bb0969 0x1aa453446798cf2) (w 0xac2375c6eb0dda 0x4445174a6984e6 0x29742158a370186 0x10b43aa83470036)) (q (w 0xa2252ec795149a 0x275e4eb8a6b81ca 0x1e7c2da878f14ba 0x1e4252ec7a30776) (w 0xad45178a6d824a 0xd1c21580c3015e 0xeec2168a5d0016 0x15f43d18513149a))) (q (q (w 0x162c2f24a5d8f2a 0x297652e85f094df 0xd1c21580c313ed 0x275c3ca8a4d085a) (w 0xde43cf85b50f1e 0x1e5419b8a5d0f32 0xaaa4ebc79b0f3a 0xa1c3c749f7824a)) (q (w 0xa1252ec79f0b6a 0x27c40f98a71927a 0x146c52e841f14e7 0x17bc27387950eaa) (w 0x29d63cf85b50f1e 0x29d41be89f1050d 0x16d43c787950eaa 0x1e5419b89d70f3e)))) (q (q (q (w 0xdf63cf8a3d0f3a 0x17624ebc1d309f1 0x163c2bc4a758afe 0x29e64eb828894ef) (w 0x115253dc12508c1 0x29f6211842b01c2 0x28fa33ec67d0645 0x15821bec79f06fa)) (q (w 0x18bc0b44a7f878e 0x12ea317c6730186 0xef4540c3af12d2 0x2a162a485609507) (w 0x27c40b181fb14d9 0xe5c28d8a5d0186 0x16d43c78a85076a 0x23fc3d484850a92))) (q (q (w 0x139c3ca833706fa 0x28f43cf87550f3a 0x1e7c51f879f0f36 0x152453185f093e3) (w 0x1a3e347832294bb 0xdf44f88a5d0f31 0x25ac25e437d8f3e 0x27c622785ce92d7)) (q (w 0xdf252ec13508f9 0x28fc3cf8a3d1462 0x19842ec437d8f3e 0x1e3c53982868cc3) (w 0x1d542d385b50f4e 0xa123aac79f0f2a 0x59a51fc287006a 0x30c4684a6392ea)))))) (q (q (q (q (q (w 0x131619084c494e7 0x130a474c1d111d1 0xc7c1f344c38316 0x167e26a859e87cf) (w 0xd222d0c4d50b41 0xc7c1f543498636 0x7f60c481fc87d7 0x7fa100c1890401)) (q (w 0xc741c041ff8312 0xf9618f83e48703 0xd1a0dfc187037d 0x13542ce43478636) (w 0x168e26a85a28b3b 0xe0a2a1c4d30a85 0xc7445a4383863a 0x13e626884f8916b))) (q (q (w 0x274a2a3c4d30a8d 0xbf44e649d3895e 0xfa618f83e8939b 0x2782390c18b0e41) (w 0x6040f349e1880a 0x23b60c388ec83cf 0xd0a2c4c4cd0b11 0xc541bb43438626)) (q (w 0x13be26484ee86ef 0x96a2c3c4cd0b0d 0x5fc0d7425b8306 0x14be265852e835f) (w 0xf52295c4cb0a55 0x5fc0d843d5862e 0x291606e8a448363 0x23ba478c54b11e1)))) (q (q (q (w 0x60c32948ef8636 0x196e3c3865a8ca7 0x19d20eec18103b9 0x17ec0034675862a) (w 0x17f62fe80068bf7 0x1a2fbc5f7000d 0x183c02740078bf2 0x17e6318818e809f)) (q (w 0x63a307c633031d 0x18dc0c746318c6a 0x63e31c818e8c67 0xc8a138c65904e1) (w 0x19ec19146358cee 0x188637686208647 0x184a30dc6e30c35 0x1b4c02746138da6))) (q (q (w 0x188e3398622809f 0x185a31bc6e50d01 0x1b9431e46178dca 0x17de37385f68c73) (w 0x18d2307c6e70c1d 0x1b7c30546358dce 0x1e36f80068c17 0x19e2318c6df0c61)) (q (w 0x1b2c319463d8dbe 0xc8e36583228c67 0x19f22fdc6a50bf5 0x199c30646598d4a) (w 0x190e33386428c1b 0x199232bc6670cad 0x199c2fe46658cce 0x61e0c3801a8bfb))))) (q (q (q (q (w 0x6a0cac1950035 0x5f400d418b8316 0x6260c4801a82fb 0x6a0c9c1930035) (w 0x1de400d46678ee6 0x19de3c2801a8ce7 0x6a33cc7810035 0x1e2400d467b8e6e)) (q (w 0x1a063be801a8cfb 0x68a00dc6f90035 0x4c0d1400d801a 0x5e00b81a28027) (w 0x130a0d1c7650345 0x133c39046a58642 0x1b4e26a89e08d97 0x5f20c5c3210315))) (q (q (w 0x202c333417d8ec6 0x68e40681a28ccf 0x19da339c8110ce5 0x205c33c46779036) (w 0x19ee39f867a8cf3 0x1a0233ec81f0cf9 0x1c0c00d46819026 0x1a1e4b786868037)) (q (w 0x6f236fc11b14a5 0xdbc23146e38056 0x1b9e15e83028dcb 0x27f2376c3a50ac1) (w 0x17c0ff46f986de 0xac410b81fe8e07 0x440598721856a 0x176447a845e8e6f)))) (q (q (q (w 0x1d8e15185068e7f 0x1d9618286030aad 0x27a23b9c69d02cd 0xffc2be477987fa) (w 0x25cc0b3477d8aee 0x118a3c2c3b30f03 0x87c2a147898d3a 0x33c2fe45438bd2)) (q (w 0x17fa405c16901a6 0x249c230480d859e 0xb1c244811b0bb6 0x27862448a1091eb) (w 0xf9a4f4c99d0aad 0x12fc2be4a538162 0x27fe4ff82a8897f 0x4c00b800d1305))) (q (q (w 0x2a261e98578950f 0xefc3c0c781075d 0x12fe1e984be9517 0x23d6291836f11e9) (w 0x260a546c2db0bd5 0x1762547c0e301ca 0xd041d84a919276 0x2a5629085d49527)) (q (w 0x189a312c6250ba9 0xdbc3044a919522 0x1a7422f46098a46 0x276e4ed85da952f) (w 0x2a663d285ad0f3d 0x116a54dc6890765 0x22541814a9d86de 0xeb2550c165153f)))))))) (q (q (q (q (q (q (q (w 0x10a2551c5530d0a 0xc40c34aa58186 0x14ac32c86c8954f 0x260a554c2130d93) (w 0x11d423b80af00c2 0x59a4c1c425006e 0x24ec2eb4aab822e 0x2abe16b830c955b)) (q (w 0x1b7a558c5230aa5 0x12242b885690cc2 0x2ace08881648dbf 0x16542a1c5430bc9) (w 0x2ade2ca85e4956b 0x156255cc57f0b9d 0x117a55dc3070c06 0x17aa55ec1190912))) (q (q (w 0x9cc2cf4abf84e6 0x14ba560c5e50bd6 0x2a1a297c5030412 0x1a3c1ea4a878f3a) (w 0x2b0e1e98a9c8d1f 0x2b1625084a3066d 0x17c24f1c40113c5 0x24ec2ea4ac78836)) (q (w 0x108c05883ea9593 0x1b1c2954acb8852 0x2b3e1e9845e959b 0x2b461ac83550ab9) (w 0x2b4e2b0835f0abd 0x2b562c883d90ae9 0x15da56bc0e10851 0xe241d64ad98b26)))) (q (q (q (w 0xa6c0c74adb8716 0xe0e1cd838295bb 0x125256fc3b90cb1 0x145a24ac63d0d46) (w 0xc3a351c53306f2 0x152447d4ae182e2 0xe441c4850291f7 0x12bc1ee898295c7)) (q (w 0x1aee2ff86ba9307 0x2b964e9812f0959 0x1764573c9070971 0xc0c48984b895d3) (w 0xcac1968ae495d7 0x2b961ee837d06fe 0x11e2576c12f13a5 0xeba577c13506fe))) (q (q (w 0xb8c0ff4af186d6 0x297c2d14af3856a 0x2bde13985a295eb 0x152429888c50da1) (w 0x2be65688422918b 0x2bee1ae836311f5 0x2be62a4853115f2 0xe5257ec12d0565)) (q (w 0x7c42a343958912 0xaca57fc51f0a2e 0x2a5c0b24b0183e2 0x2c0e2ff86dc952f) (w 0x2c1624e8499066d 0x79a583c57f0b99 0x10a2584c6310c8a 0x1a142ab4345868a))))) (q (q (q (q (w 0x241c2ed4685875e 0x2c2e24982c70976 0x173a586c53d0bc9 0x13c419b4b0f885a) (w 0x112422283369623 0x114422783369627 0x10041cf8890962b 0x2c5e27885d09123)) (q (w 0x2c6629c89a30bd5 0xc0a58dc537066d 0xafc1824b1d857e 0x2c862cb85cc963f) (w 0x17a2512c3791449 0x1472591c59705be 0x279c29b85eb055a 0x279e51285ef06f2))) (q (q (w 0x26742ea89dd0aa5 0x2776354893b0d5a 0xac2512c5990b9d 0x9cc2d04b2585ba) (w 0x14e417985ea964f 0x2cae27985d09653 0x2a1a596c0410219 0xafc2254a8789ee)) (q (w 0x2b1c2a48a78965f 0x16d43cb878f083a 0xdf43ce879f0b66 0x1074143479d86c6) (w 0x1e3c224837d14f3 0x1e7c2d987970b6a 0x2a1a563ca991472 0x2a3c1be8a7703e6)))) (q (q (q (w 0xd642134a878842 0x2a1c1434b3186fa 0xed42b04a878be2 0x1e4451b8a8e9667) (w 0xf4c08881251662 0x1e46521845b08c2 0x2cc61be83590845 0x173a3c8c3bb0f21)) (q (w 0x2a1c28d4b358b1e 0x1e463c88a8786d6 0x2a1c59bca4308b5 0x13c41be83d31666) (w 0x12ea1bec7910f46 0x1e8c1dd879193ba 0xdf429084e709e2 0x16d43c787a9090a))) (q (q (w 0x1d5415a437d8f3e 0x290c22f811114da 0x1e8c1dd8b3107a6 0x2b1c1be85ef0a92) (w 0x28e454c87a9090a 0x17621bec79f147a 0x7c415744e79236 0x28e41be85d08eab)) (q (w 0x2a3c51a437d958e 0x12bc57284250f3e 0x15f248dc98307ba 0x246c52a498387c6) (w 0x1e6c563837d0f32 0x1e742e6437d9532 0x1e762c585cf0b16 0xdf248dc49714dd)))))) (q (q (q (q (q (w 0xdf651c8a990f3a 0xf4c3ceca2108b5 0x2a6453c857c93bb 0x130c3cf85b50f1e) (w 0x28d61be8a550f2a 0x1e4251ec54f0be1 0x12143c8c3bb0a46 0xa1407281bc94db)) (q (w 0x1e7c2da878f050e 0x28e453687a309e6 0x12ac25d478f8f42 0x1e3c2e88a388f3f) (w 0x2a644a38a550f52 0xdf43cd8a351472 0xe941cd84748f1f 0x1e54261857c8f37))) (q (q (w 0x29ba261ca9907ba 0x130c52a47958936 0xdf63c7879906fa 0x2c4a261c9110d85) (w 0x1e3e1ee84af0f36 0x29323cdc9110979 0xeec55847a186b2 0x2c4c3c787948f47)) (q (w 0x1e5629f85e68f1f 0x7f23d4c533066d 0x16542e74a358436 0x29561ff83369473) (w 0xcda536c4f30379 0x93c2ff4a798b2a 0x2a1e29a8560849f 0xcda547cab5066d)))) (q (q (q (w 0x202a54cc497156e 0x11e2405c167022a 0x30c0b44ab1960a 0x2ade0ba830e956b) (w 0x129a2c0c5810bb1 0x9442ff4ac7865a 0x2cc61838ae5849a 0x5a259cc11102cd)) (q (w 0x97c3294b3b81aa 0xc2e0b8830a967b 0x1b6e32c86db0b0d 0x161a59fc39913b1) (w 0xfd436d4b039606 0x4d451b426f84de 0xf8407184249683 0xf642c685749687))) (q (q (w 0x176c13785d4968b 0x2bec4f1833684df 0x228c35949e38a62 0x154c25584bc9147) (w 0x2d2621984bc968f 0x2b025a5c3fb07d5 0x1562560c3310a7a 0xf1446a8b4d8956)) (q (w 0x2d462cb85ce969f 0x27f25a9c5970bd1 0x1a2c36149fd8192 0x2d5e3b989e096ab) (w 0x16825acc7731421 0x2d762e68b5b8806 0x117a5a6cb4d0979 0x24445144b5f8236))))) (q (q (q (q (w 0xd4058818696c3 0x2d962498a2896c7 0x18ea597c485165d 0x72c106838f07ee) (w 0x12f2106c147028a 0x112a31dc3b1081e 0x12ea5b3c2d10926 0x245458f4b698d66)) (q (w 0xb1c2ed4b6b890a 0x2dbe1b7846096db 0x1ef25b8c3bd0975 0x83c2ed4b738b66) (w 0x110414e8aea96eb 0x2de621c892896ef 0x2dee08e81210bf9 0x17625bec2cb0605))) (q (q (w 0x2dfe165830304d6 0x2e0611f82410bf1 0x17ea5c1c0c70885 0x11725c2c11f0246) (w 0xc0a22ec4bb1242 0x25da5c3c2b9052a 0x9040c74977878e 0x7542e84b89847e)) (q (w 0x4c3ac435b86b6 0x1bf25c5c7bb002e 0x4c41594b8d877a 0x19fc125824e971f) (w 0x93e2438a228497 0x15d25c5c00d1715 0x8ea5c8c40307f6 0x49450d4b938102)))) (q (q (q (w 0x2e5e0fb82b2972b 0x11d25ccc0a90ca5 0x175a5cdc4790166 0x294a5cec4bd120e) (w 0xdbc2844a5387f6 0x14641cd8380973f 0x25a41d74ba18a3e 0x2e2e3dd8b8a92d3)) (q (w 0x2e8e172812902b5 0x2e960ae80ab02c1 0x27c0ea8367004d 0xb5c16a8b8a974f) (w 0x2eae35384b89753 0x1c9a5d6c11902cd 0x24fe148893f089a 0x11da5d7c2b70609))) (q (q (w 0x65c27d4bb1892e 0x27540f1865e9767 0x2ed61cb83cc8cbf 0x10945dbc357068d) (w 0xf7e1ef8bb98856 0x26d25ddc3dd0af9 0x152c11c4bbd840e 0x6240c3823c977f)) (q (w 0x24fe49f87b6847b 0x145a5e0c3a50a8d 0x26d251ac51f146a 0x27520d3c1ad034e) (w 0xe942534a5794ae 0x21a25e1c5e90bce 0x10b42e54bc5932e 0xc6426389b4978f))))))) (q (q (q (q (q (q (w 0xd8c1ac84288633 0x2f2e2a48a349793 0x2eda5e6c5e1164d 0xce21584250066) (w 0x2c7a5e7c21f0a8d 0x2bcc1584bd1848a 0x2f4e0d2828495e7 0x20fa5eac1ab1099)) (q (w 0x266c3d44bd78a36 0x19c03489b48f53 0x14641cd851e80cf 0xe6e2d987f280d3) (w 0x16cc43849b58fd2 0x1eb25edc83117b3 0x21325eec7f30b6a 0xec25efc7b70b6a))) (q (q (w 0xefc2ac4be1867a 0x1f042da887097c7 0x2d1e1dd8b4697cb 0x12f25f3c3bf0e11) (w 0x22924b4c3bb12d2 0x1d125f4c0c9048e 0x16d43d94beb85a2 0x16dc3de4bed8b66)) (q (w 0x12f25f7cbed105a 0x45c3a64bf18776 0x124c25c4bf38fba 0x2fde06488a497eb) (w 0x2fe62a485350a31 0x2fee3da85b71049 0x2ff643b85b50f8d 0xaca5ffc3bb075d)))) (q (q (q (w 0x2f3e0348519179e 0x2194009800d0ced 0x4c006875c9803 0x61c11b4c038fae) (w 0x68c009800d0312 0x8dc02c8aa6980b 0x5c6014aa78472 0x301e0d181889807)) (q (w 0xaba602c0171809 0x5c3b04c0983d2 0x302e3f8800d0026 0x1512606c54b046d) (w 0x303e2af85630742 0x304615a82170561 0x167a609c3fd07cd 0x152c5d9459f918e))) (q (q (w 0x167c2ce48c78a7e 0x121424387528b3b 0x1e7e3cf85588b3f 0x1c5a5d9c3310799) (w 0x1c9260ac7510882 0x1cea60bc8450882 0x157a60cc7d3090e 0xdbc1d64c1b8a62)) (q (w 0x307e1b783ae983b 0x1a7a610c3e11771 0x2a6e22d83391536 0x2e82611c3bd0979) (w 0x124c4234c258a9a 0x1a92613c59f0e86 0x162c2f34c298a92 0x30b602e89d29857))))) (q (q (q (q (w 0x2a22612c1f71849 0x309c4d04c2f8afe 0x6d60da8b929343 0xe841af855b0795) (w 0xe7c24b84a68743 0x2fe25c9c405158a 0xd8c4eb4bf983da 0x1742618c5cd0b9e)) (q (w 0x1684201832d13ae 0x7c01d4c339862 0xcb45d9401f86a6 0xf3c19583d09767) (w 0x285402f82b0879f 0x86c11b43d184e6 0xb945c74c358bde 0x30de16d8308971f))) (q (q (w 0xec41a980210075 0x861de808d097a 0xee2988abf0da1 0x2afe2f38b930bd5) (w 0x179a5c9c061026d 0x173261cc59705be 0xf2419b4c3b89e6 0x14160f18504987b)) (q (w 0x176261fc47f0bd5 0x10dc39349099212 0x10d442a44378866 0x1c8a21bc4370e66) (w 0x13e2620c8270882 0x20d2621c35f177e 0x21fa21bc4371882 0xd9c04c4c4186de)))) (q (q (q (w 0x1e863d08422988b 0xc22623c6a50af9 0x16c11b4c4985da 0x312e2a685f080b7) (w 0x109a626c3470851 0x16c11d4c4f868e 0x14c1d4807a80b7 0x1ee0ad81610bd6)) (q (w 0x303c2e684030f51 0x13cc60747a98ba2 0x108c1ac85d098a3 0x10b42e8843698a7) (w 0x315e1dd87c098ab 0xcda62cc05700f9 0x2ec0874c5b8b32 0x2dc2bf827698bb))) (q (q (w 0x188449d81450bb2 0xeec50c40b7858e 0x166e2cd833684ef 0x114a62ecb1518b9) (w 0x1b2a62fc32b0662 0xc7c5b146cb8642 0x294e20e8a5296c7 0x275a5e6c4051799)) (q (w 0x12bc44649d789a2 0x1a8e2a486a2911b 0x2cfa4abc54d12ad 0x71c00f4b3f863a) (w 0x71e0cf88c6803f 0x2302463c5491835 0xbf449f4c1b81ca 0x6160c28318927f)))))) (q (q (q (q (q (w 0x282218cc44918a5 0xc5c3474a09925a 0x1b6e26686da8d1f 0xa22618c9971861) (w 0x65c6284c5383a6 0x31760d08c5c98a3 0x21a0d3c17f034d 0xe02042c0850012)) (q (w 0x21e28b851900c6 0x1b7a4f3c49b13cd 0xef41d846df858e 0x1f5c601433d867a) (w 0x1df42d185768faf 0x2400581369807 0x318e2d987d898c3 0x24a2632c5310f81))) (q (q (w 0x244425c4c678426 0x31ae174830898d3 0x1bda636c3bd0e29 0x86c1004c6f877a) (w 0xe02100c23700b6 0x134c0434c71872e 0x133c63ac33318e7 0x209c585883698ef)) (q (w 0xf4c5dc4c798e82 0x1344269855e98f7 0x152c0d984fa98fb 0x3206017828898ff) (w 0x320e354893b13a1 0x2ffa642c05f154d 0x148428b8c8786d6 0x145c03181fc9913)))) (q (q (q (w 0x1aec2774c8b8a32 0x323620480be8d77 0x1732647c1b9030d 0x30c41424c9184e6) (w 0x151a64ac58f1927 0x8f2034c51900d2 0x5c33e423d802e 0x21a464bc00d0026)) (q (w 0x326e05781389933 0x1f264ec367008d 0x643ae4c9f8752 0x328e05782b09943) (w 0x2654381c7030561 0xa1a652c2d5033a 0x14fc2f54ca781c2 0x32ae3528c029953))) (q (q (w 0xaba656c4af0be1 0x5c0c54caf8436 0x32c6267800d0026 0x32ce3a884891089) (w 0x198a65ac2d50611 0xc9c57f46638c66 0x15d257fc321063a 0xf7401b4cb787ba)) (q (w 0x45408985fc9973 0x320e6418a288227 0x11e265dc0c70bf9 0x188c0a24cbd8262) (w 0x29761bf8a5c8c47 0x275265fca750b9d 0x147235ec9d10d7a 0xd414349d5898a))))) (q (q (q (q (w 0x330e572867e9983 0x10ac4aa835713b1 0xadc1574955884a 0x33164888bf093b3) (w 0x1742640c0311901 0x271a663c35f06ba 0x332615782b500b2 0x147a665c0af050d)) (q (w 0x38c1434ccd8a9a 0x334620e857c999f 0x30be22f8c2f0bb1 0x334e25c89070b01) (w 0x13cc5aecb5d0ba1 0x16162c2818e99ab 0x15da66bc2df0561 0x18c4e94cd994d2))) (q (q (w 0x24ac1804cdb80be 0x4c00b87188603 0x1c66394800d0e52 0x24a2394c41702d1) (w 0x12ec1c98211039a 0x22c0468305060e 0x10bc30986690d4e 0x286c31588930862)) (q (w 0x24a2495c3bd02ce 0x8440e68353085e 0xc1c25e84bb0726 0x1a9c045808d060a) (w 0x18ac44986130cd2 0x4c0068680839b 0xa22108c85d002e 0x13645f143538366)))) (q (q (q (w 0x4943158a63133a 0x6221dfc3bf11b6 0x19ca42ec017001a 0x337e33b8cdd8b5a) (w 0x1f0c670c5ad0f79 0x33962d6883c99c7 0x236c673c1170e85 0x16b43ec4ce982ce)) (q (w 0x2c1a676c7df19d7 0x16c46004b0789ca 0x2f1400b8cb112c6 0xc2417482ed0b72) (w 0x33bc1428b8a99df 0x4c00b800d030e 0xbb40d185b9178a 0x20b2677c30905d2))) (q (q (w 0x2d2678c8330b5a 0x3f407f813b07ca 0xcdc1e38175089a 0x22d42f78cc71736) (w 0x162c2ca855f0aca 0x17342e885e10bbe 0x66c17782db0032 0x33bc18484f3061e)) (q (w 0x3fe2c585cc816b 0x21bc427833d105d 0x1a2411781e30e1a 0x33b4674862b0c9a) (w 0xdf422688c701fe 0x75c0d282db0a96 0x177c2af85d10206 0xc3c17781750b9a))))))))) (q (q (q (q (q (q (q (q (w 0xcf667784f30612 0xcf41f485ef1271 0x17441e6844d064e 0x157c2b28cc7176a) (w 0x2d40cd85cd0bbe 0x13cc187817501fe 0xcf618482ef19de 0x46c42184c11079)) (q (w 0x181c37982a90a12 0x12da1f2c6b30d4e 0x20e21f2c3e5090e 0x13841d844b786de) (w 0x24e62d6886e8983 0xf1c19b4b9b90f6 0x177c2ca8565198e 0x33bc279819b0612))) (q (q (w 0x231c40985cd19db 0x33ce67784f3067a 0x33ba673c12519cd 0x78c1f24c3b9876) (w 0x17441be836f085a 0x1db43ae867b0ee2 0x17bc2a583b51412 0x3c18f8015064e)) (q (w 0x177c676855f0aca 0xcf46798c3b0bc2 0x231c17782db056e 0x13cc07f80b50612) (w 0xb6c15740b599de 0xcf62a489c4864f 0x179a1f2c5b51715 0x152c1be49c585b6)))) (q (q (q (w 0x16bc2d988729877 0x16c42da887299db 0x20b2679cce319df 0x16d43954cf58b6a) (w 0x33e62da883c99ef 0x4c00b800d0ee1 0x33f660f87be99f7 0x236a67fc96f1421)) (q (w 0x33ea680c22b119a 0x25341154cfb9096 0x5c00686729a07 0x341e42d8d058026) (w 0x262a600c0171801 0x1c743ec80c90356 0x8ac48b83ae9a13 0x342e0f18d00922f))) (q (q (w 0xf744fc895508ed 0xd8c4464955895e 0xd744464d0d86b2 0x2cfc3d04d0f86aa) (w 0x11dc4e489d31a1a 0x28a259fc3dd095e 0x91c1824d0d915e 0x344e14883029a23)) (q (w 0x79a660ccc10511 0x79e15282a70096 0x13ba68ac3a90a8d 0x6220e4c4db0392) (w 0x215268bc0db01be 0x16c42d588530b1e 0x55c03b84a49a33 0x34643db4d1b82b6))))) (q (q (q (q (w 0x195c36e4d1994be 0x195e132825b0b0e 0x176425c857f161d 0x135426885ca961f) (w 0x273c37d87f69a3b 0x273e18f857c8df7 0x144c0ff4d1f8642 0x14a42fc46cb8d96)) (q (w 0x348e14e83029a43 0x1b72406c2cb1019 0x9ac36d46dd95ca 0x175c181848f0916) (w 0x19fa692c52313a2 0x161a693c48f0916 0x175c245826b0dba 0x1b3c488893b0976))) (q (q (w 0x15da2c3c5530daa 0xdfc28f46dd8afe 0x10f621e8a3a9a53 0x12f251dc1351219) (w 0x154e1e1855306a2 0x1da2695c4390cb1 0x7d46644d2d8366 0x34be1ed83369993)) (q (w 0x14b2698c0dd0211 0x7e411c452d8722 0x34d6285857c9a67 0x28ca69bc4850975) (w 0x124c3a04c899912 0x1bbc2e18c689a73 0x1b22634c5d909ce 0x24ec48885d7087a)))) (q (q (q (w 0x2baa69dc66b0cde 0x16f663485bd0b76 0x17ca575ccf50f65 0x18c45664c698242) (w 0x33d608b8740959b 0x34f629983790a35 0x18c6318864503cd 0xf9a322c25317c5)) (q (w 0x30ba69fc57d0efa 0x17c2617c93b12de 0xb9c5064d418a96 0x350e0b7830e941b) (w 0x224c6a2c6a71451 0x352645e81669a8f 0x5ae154892502d5 0x17ca492c3c51a6d))) (q (q (w 0x45c5004d3781a2 0x12140b14a01858e 0xbcc3b44d4b824a 0x24541834d4d85e2) (w 0x17ac5698ac4922b 0x148461f4d4f8a7e 0x267448885570976 0x19fa61fc66d0cde)) (q (w 0x1a745084d518872 0x173c1b184f89aa7 0x355e44981669aab 0x94c6acc3050cd2) (w 0x357656984969ab7 0x6fa6afc4650af1 0x20926b0c2370062 0x358e088812508f2)))))) (q (q (q (q (q (w 0x17425afc48716bd 0x359629e84f3162a 0xa9a6b3c58b0bd1 0x172a6b4c30304f6) (w 0x292c2b045dd8bba 0x12ec6a486b29497 0x35b617687689ad7 0xcda4ddc5211375)) (q (w 0x35be2b0899b074a 0x1c126b8c27d02d1 0x4746344d7382e2 0x34de0668d3698d3) (w 0x17626bac2490d79 0xba46b64d77890a 0x35e624b85e89adb 0x35ba6bdc5311509))) (q (q (w 0x9141804d6f8802 0x35f6466822a8603 0x35fe2428125185d 0x20d26c0c5a51065) (w 0x29ea6c1c8330b4a 0x13945e34d8586de 0x175c51984bd0afe 0x19bc49d899d1222)) (q (w 0x2f1e1dd866b0cda 0x3494216879b0ddd 0x161c27284e90ba2 0x148c5e38303163e) (w 0x20b4418882f0776 0x1ffc2f8854b0a9a 0x20dc15f87671052 0x159c46c85b90f9e)))) (q (q (q (w 0x321c28d479b904e 0x34940f68a709a4b 0x31c5bd4a718bde 0x361e21f8d2702d2) (w 0x2bac55acab5050d 0xc0c6c4c6691126 0x362e3e78837057e 0xcdc3b483db14ed)) (q (w 0x14d429984f309e2 0x200441585610ac6 0x363e0f6851a9b1b 0x156c19b876906f2) (w 0x173c2e8858d09e6 0x331c400882b166a 0x83c32986308ab7 0x2c7c15f85db16fe))) (q (q (w 0x364619d83b08c63 0x1b6a6c9c20f0d92 0x364c2eb826b1b22 0x474318848f0916) (w 0x181c6a489671276 0x12f435986a70d52 0x36341da855b085a 0x1d9c41487ff09fa)) (q (w 0x8942b385b904f2 0x20b40e585ef15d6 0x362458f8d8b0aa2 0x209c41b82bf0f36) (w 0x284a2adc8d90f9e 0x18c62e7893d0b1a 0x13c431885c90aed 0x20ac2b085630402))))) (q (q (q (q (w 0x97c50146319002 0xcec69385ff16f6 0x2ad2501ca930762 0x36463468a13917a) (w 0x2cd43b482031406 0x1ffc25d84bd085a 0xed40e587671052 0x314441686a50c62)) (q (w 0x20dc6c48b1f0ab6 0x1e6c2f787cf104e 0x364e46c8d8b15d6 0x149c0c78a930bf5) (w 0x173a549c5db16fe 0x280a6cac58d1722 0x2a4c53387690406 0x259c49d8121023a))) (q (q (w 0x1acc35386a91a92 0x1a9431883b51b26 0x20b42ad882f18a2 0x17bc3b388290ffe) (w 0x1e6c6c48b1f0396 0x209c41b82bf11b2 0x110a2adcd8b0f9e 0x361c318c6350d2e)) (q (w 0x275c45e8d490696 0x148453882850d1a 0x10b42e884e50b0e 0x12ec25e848f0916) (w 0x16e43b388290ffe 0x2c7c6c58aeb0ace 0xafc46c879b1b12 0x20c41dd87cf106e)))) (q (q (q (w 0x34b234bc8270ab6 0x17bc692828503da 0x28cc58385d69407 0x267449d8a030a42) (w 0x1a9c35686a912ce 0x20dc15f879b0d2e 0x325441887cf104e 0x1a5e57588d90ab6)) (q (w 0x1734216857f1739 0x148c2c384e50ba2 0x20c41dd8697105e 0x362c6c48b1f0ab6) (w 0x1d9c414879b0962 0x16e43e78837057e 0x156e413856711b2 0x194c0d382410451))) (q (q (w 0xaa412f8121023a 0xafc455865d054a 0x2a432b458783c6 0xa9c22f85d907e2) (w 0x189c491896f1276 0x1a5e242812511b6 0x15842b185411621 0x1e6e1e38c3c8a83)) (q (w 0x1da46ca8a038a82 0x8ba538c6a514ce 0x224c455816914e6 0x2a4e15f83030cd2) (w 0x26ee2e689bb0ac9 0x26ec583c4f314c1 0x4444f5879b15d6 0x1ba44ff88011056))))))) (q (q (q (q (q (q (w 0x30a44168a930b0e 0x26e411f87050be2 0x296c41781e31136 0x1a5c41288290ffe) (w 0x16e42b3855b0f2e 0x209c41b82bf11b2 0x161e3e78aeb04f2 0x321c514847f1ac5)) (q (w 0x224c4b3891102ce 0x91c18286690cde 0x156c3cb85871062 0x1f3c4138837057e) (w 0x2346468822c8b0f 0x240c33480c31156 0x31c2fd49bb860a 0x5a40c78121023a))) (q (q (w 0x19c445e8b8702ce 0x113c25e87230d66 0xcdc2c685cf085a 0x90411f8705078e) (w 0xed466389bb048a 0x20ac41487ff1b1a 0x1a5c41288010ece 0x16e42b3855b0f2e)) (q (w 0x209c41b82bf11b2 0x17bc3e78aeb04f2 0x29c4382444f8b0e 0x20bc62881e31372) (w 0x1e5c400882b089e 0x1f3c41b88d90ab6 0x3492227c5870bde 0x76441789670a42)))) (q (q (q (w 0x226c32f8669178e 0x20c412383bb060a 0x1e5c2c385ef089e 0x20dc15f88270ab6) (w 0x292a227c8d90f9e 0x24ec48885db0a42 0x2cf22adc66b0cde 0x29e15482a5014e)) (q (w 0x33c22c3ca751861 0xee41d6444f889e 0x1a0c33f83770676 0x113e22787e8875b) (w 0x224c34bc8cf113d 0xa124f5c3050cd2 0x2b741834a4b98fe 0x20ac2988a4a94e3))) (q (q (w 0x1a9456c4a4b95d6 0x2a4e0d9828494eb 0x360453a81c70ed2 0x20c441a8aeb1496) (w 0x292e5698abe838f 0x2a620e3c1c7089d 0x251c41284c50d46 0x28bc0b1842d090e)) (q (w 0x1d0408b82870186 0xed42798abf1a9a 0x14c46bd88c715a6 0x2bac3e788011056) (w 0x1a944b189908d47 0x1a8c54cc82d14eb 0x113c41381c71062 0x359c1b18ac4838f))))) (q (q (q (q (w 0x3552351c94701fe 0x324a56ecb210b2e 0x2bac6788b118b16 0x1e5c0e388d90aa2) (w 0x10b44a341c7889e 0x29bc15b847f0896 0x20b44c885311856 0x278c51c8336973b)) (q (w 0x35ec5698705078e 0x20ac2988b9d048a 0x209c4168a751002 0x11fc2908a6e94eb) (w 0x10b4272844b0aaa 0x28a25cec94701fe 0x2e744194bc788fe 0x20c441685ad173b))) (q (q (w 0xadc182866d133a 0x29d44188247104e 0x113c0e387e911b2 0x16b44ce8b9c987b) (w 0x263a5cec3050cda 0x263e15e87410d46 0x1f3c400882b173a 0x20c4123882d104e)) (q (w 0x113c46c8c3d14ea 0x2d1a0e3c1c70fd2 0xadc4c74a758a42 0x20b412388d9173a) (w 0x15342a487971062 0x1e5e3e788011056 0x71c3cb8a9911b1 0x71e3f48827089e)))) (q (q (q (w 0x236a227caf10a35 0x97c5cc4797917a 0x29ce5398168931f 0xbda54cc4db0459) (w 0x1ea42af4af18176 0x16a42d788868f53 0x222c2428844968f 0x22ee1de88ba9733)) (q (w 0x22ea5cec40b0961 0x22bc25e48bb9126 0x31fe5c2818e987b 0xa240ec81a5044d) (w 0xadc08880c30566 0x22f4182816702d2 0xad2113c6710ca2 0x22ec55a4c8783ea))) (q (q (w 0x324e12282269177 0x2bf2678c1b90509 0x16a43fd4afd83ea 0x7d409682b49a4b) (w 0xec2696ccf10cfa 0x89c34683bd081e 0x10cc696837d048a 0x266445d84330ff6)) (q (w 0x1c4a45dc17911ba 0x22ee45d8d2d8b52 0x5c006801312a5 0x8640af49538346) (w 0xbea6a4c2e1056a 0x353615882b5042e 0x49a1c7c38f1251 0x176a003c0070c3a)))))) (q (q (q (q (q (w 0xa345c48659071a 0x7d403f8238824f 0x266446185a90cfa 0x5a4466822e8c3b) (w 0x30c6aac1d9119b 0xa1414382b5034a 0x36062fd8b889ac7 0x87c6c3c21b0565)) (q (w 0x18746b1837c9b13 0x211461786268c3b 0x61c061813502ca 0x207c1428a3f050e) (w 0x16b443a4d8b8222 0x18746c58b469b1b 0x222c3a8849305a2 0x34944cc816d0b52))) (q (q (w 0x22ee45d88dd0c3b 0x30c0d282451315 0x2664143828512a2 0xb741708cfb148a) (w 0x254246ec2b50562 0xa1c06e89519ac6 0x214a692c999056a 0x268441c8581185e)) (q (w 0x1dc431381351276 0xa1c06180dd02ca 0x16064cc811110ae 0x22ee20588bb1281) (w 0x362e5c584f30f81 0x1a9c313893b161d 0x13cc2b14b0f9126 0x36562168baa9b27)))) (q (q (q (w 0x288c25c8415149d 0x10342098a969447 0x1ca41d84a239446 0x1acc35388bd12ce) (w 0x104c20789788e53 0x2e344bcc729097a 0x2a5e0b68a4f8b6e 0x33b2331c66305a5)) (q (w 0x2d8c5c6c18b0afa 0x4b4143828501ba 0x4c6034d979332 0x3f406e85d103a6) (w 0xa1c14282dd05c2 0x265c6cb82b50562 0x2a5e54b88bb1332 0x1f0a29dc53b0a35))) (q (q (w 0x1ea2603c5b70b5e 0x365e12387c11b16 0xe3a6ccc4f30f51 0x51c10182690396) (w 0xbec0a283050606 0x91c442438f856e 0xc145538a0306fa 0x366e15782b705f6)) (q (w 0x2dca6cec385066d 0x2c542e74b738b6e 0xcdc27b85d09b3f 0x266451f867a9b43) (w 0x2c3c46781649b47 0x368c16884930222 0x368e20584b1026a 0x353414380fd1669))))) (q (q (q (q (w 0x9cc07e85ce9b4b 0x369e6a682b1050e 0x368e6d18da519d9 0x208a6d4c5af1111) (w 0xa1c15780dd00be 0x10c41c74dab9332 0x268425d84b907da 0x188433486a71b36)) (q (w 0x224c50a8015026a 0x5942e788230c4e 0x30c07e80dd055a 0x26644cb82871b56) (w 0x1d4c3c5886b1042 0xab66d181790222 0x368c1568da51b51 0xab645d8a9716e6))) (q (q (w 0x24ca1c7c1f10a75 0x352460543ed855a 0x1d840e9812d07a2 0x3dc06e85d10b9e) (w 0x2664143828501fa 0xab41f688bb02f2 0x17c4ec8b0e81ef 0x374088876102ca)) (q (w 0x26641438da70186 0x1ff40b6873d0926 0x22ec15683ed01ee 0xab6122890281ef) (w 0x1dc21f6c0f712bd 0x2374143812d01ba 0xfb407b87ed1332 0x14ee07b870902f2)))) (q (q (q (w 0x4d449d89a10bb1 0x173c3b886270afe 0x3f406e811102ca 0x26641438da70186) (w 0x1fb40b6874505a2 0x22ec07b853b10ae 0x5cc52740f787da 0x12e4219871287db)) (q (w 0x31bc5a4453b96e2 0x31b45a448bb8ea2 0x14ec45d84931116 0xef41dd870e8a77) (w 0xf461e880128e1f 0x252407e893d19d9 0x3dc1f68287050a 0x30c457853a9177))) (q (q (w 0x4644fa453b850e 0x5bc45d853a91bb 0x22ee07b83ed02e6 0x74c1e8493392be) (w 0xad24ecc5d10b9e 0x252c15b858112a2 0x266414380dd0ee2 0x3743b889d910aa)) (q (w 0xa1c142894901fa 0x22ec42589331332 0xac207bc0f702de 0x18722c0c155029a) (w 0x12a40bc84691b4e 0x18765b980f70b02 0x173a45dc9d70511 0x3f429d893d179a)))))))) (q (q (q (q (q (q (q (w 0x252414382850562 0x5cc1f684a908d2 0xfb607b861d02de 0x12a42348d2512bd) (w 0x3de07b83ed0b02 0x114a1f6c3a90a2d 0x173c2e6840106c6 0x16066638c448a77)) (q (w 0xa2230ec76b000d 0x32c0b4493381d2 0x68c009885c92a3 0x257e020810a90bb) (w 0x276600b80130271 0x17aa54bc2470f81 0x2d2656283370a7a 0x2dc617182df19f5))) (q (q (w 0x26ac622c27f0459 0x35c2fb86189a4b 0x220c298887c9a93 0x368e5c28b889b37) (w 0x32ba6d3ca450019 0x121c46e4da985c6 0x36ae123885091bb 0x36b617281310561)) (q (w 0xc8458a4daf82f2 0x1c0c1574db18aea 0x162c6af8a6e8e07 0x17bc279855e9abf) (w 0x30064328c009b67 0x361a580c2e31601 0x340c25d4d8785c6 0xacc23f81d91a07)))) (q (q (q (w 0x91444d4db58bd6 0x165452585409b6f 0x17bc1718d870f2a 0x361e1718ca89497) (w 0x361a6b2cd651b65 0x125a6dcca4b08d2 0x11465918b5108a2 0x23224f4c9e90c55)) (q (w 0x36ee12383bb187e 0xe0a6dec4f50ac5 0x11ec1c1c0630a1e 0x17a46b385eb07d2) (w 0x2e3c24f82e50262 0x143e1238a2687d3 0x26742878da70cf1 0x4d40b38b230c56))) (q (q (w 0x26644cb811108d2 0x143c11386d6944f 0x289c1584da7848e 0x1c0a513ccaf0a42) (w 0xdf451385310a7e 0xa240e98952944f 0x177c2e785cd01fa 0x265c51382e305be)) (q (w 0x289e6158cec92a7 0x12f2657c37f0a35 0x2674488855914b2 0xeec182866d0cde) (w 0x28fc33c4a59848e 0x17bc6574dbf826a 0x26646df8d62995f 0x37060c382849b7f))))) (q (q (q (q (w 0x68c6e1c00d0026 0xb8c52c8dbf1b66 0x254c61c8a27056e 0x254e1be8999132e) (w 0x1fda513c0dd1981 0x4d46b14c398776 0x254c51387611983 0x1dc24a9c37d1332)) (q (w 0x289e4cc8a271296 0x359442882471375 0x1fb451382b716e2 0x2dcc4cb89531012) (w 0x3dc1be840b0962 0x129c49749538bde 0x17aa513c333066a 0x16a433e4db39b52))) (q (q (w 0xdf46b18135147e 0x2dcc5ce89531332 0x2e762d6884c92a7 0xdbc22e4dbf90a6) (w 0x1ed43df845d890a 0x11744374dc58f8e 0x37142da8877107a 0x13e42a083b517be)) (q (w 0xf4c1ff82af03e2 0x114007802d084e 0x65c2f7810b06ce 0x11342e788fd033e) (w 0xef40b1445d8962 0x24743b8801b090a 0x117406180df1046 0x4b409481490962)))) (q (q (q (w 0xa840bc813105c2 0x16041a341498222 0x2c39b8089084e 0xabc02f82190272) (w 0x117647e844d02da 0x1cde28784ab1451 0x12ae51484ab1465 0x10c08580ab0181)) (q (w 0x1024060491d865a 0x158427c4dc58156 0x24e48e810b0126 0x65c2f7845d043e) (w 0x11342e78dc511fa 0x1e7a22ec19d02da 0xed40b1491d8776 0x4e403780590132))) (q (q (w 0x117406180db01f6 0x24a22ec16d0222 0x5b40cb819d0bde 0x87c030813901b6) (w 0x17bc0f882af1346 0x24e0ce816d1b8a 0x20e43a28b59109d 0x23f42e7809308ba)) (q (w 0x44425889a1089a 0x59a049c14902da 0x1d041688493161e 0x12bc41387e9106e) (w 0x4440a4816d0126 0x1214420409392a6 0x1b3425d8559110a 0x8ac32788ab1222)))))) (q (q (q (q (q (w 0x5261be870f0df6 0x117638a84850e0d 0xac25acc4af15d5 0x37160bc809305c2) (w 0x2c3a6e3c2471239 0x2eb44428dc985a2 0x372e6e388410e9a 0x2eb26e6c62f0d65)) (q (w 0x1fac39e87f71a8e 0x2a445d64d479b96 0x37140b68d4c9523 0x340a049c19d0126) (w 0x340e1be870f0df6 0x19a445582830459 0x20c46c485609b8b 0x12ec5148111076a))) (q (q (w 0x19bc449891102ce 0x1d042498a0b0cd2 0x372e2f787e9106e 0x373e3a682d11109) (w 0x37463a681191081 0x244e51489131191 0x1bf46e9c5b50e15 0x1a9c25d83bd1bab)) (q (w 0xa043e04dd79126 0xed454a85609bb3 0x1a9c3748a958976 0xa0437e4ddb8bde) (w 0x17cc3624ddd877a 0xa04167852b0eae 0x18741b785d90baa 0xc7c1ff8337070a)))) (q (q (q (w 0xce4012893b084e 0xec43548315009a 0x259c6ee84bb075e 0x284061857f1bb6) (w 0x376427984f10f1a 0x59c2728dc71a3a 0x14ae1be8dd702d2 0xdf438786fb1229)) (q (w 0x1b1642e82b48c3b 0x2c94295861d09e6 0xa846eb81670222 0xaba295cd1d0282) (w 0x2c9230ec2b50296 0x181442e81670222 0x8ac0a4864f09e6 0x1174122861d03b2))) (q (q (w 0x11342e78d1d0a56 0x5261be88fd09ca 0x2f72295c5b50fe5 0x52604984b10292) (w 0x22f44d58d710459 0x187612286710ca2 0xe24245834d0c61 0xebc1d884bb097a)) (q (w 0xef430e868d0d66 0x24563d988370e0a 0x12bc3ff88290fd2 0x16e44a980ed0292) (w 0x5260bc8bdf06fa 0x2c06d80b3189d 0x29a46a64c4f8272 0x13cc27883d1189e))))) (q (q (q (q (w 0x23f42e784e51a8e 0x12c44d0844d1a3a 0x5b45ef83d196b2 0xdf44a980930292) (w 0xacc45e8b388127 0x340c25d81d90d66 0x16ac38941498e1e 0x29a25acc3bd14d3)) (q (w 0x2d6425d86b30c3a 0x313e2d587b496b3 0xedc5bc4d03908a 0x24c4714b798592) (w 0x351e6d784b08127 0x18745b44d4d8126 0x35c66e98b69877a 0x99c10381c50cc5))) (q (q (w 0x26ac182822b045a 0x12ec35986710ca2 0x1d5c37e83bd048a 0x35c41be4daf8f72) (w 0x198e10386629ae3 0x174c1508d711b5d 0x2cac6054d7186fa 0x22f40b381111496)) (q (w 0x5241de84bb0d66 0x34746b887010fce 0xc8c2d888628293 0xfcc1a684430d32) (w 0xec425e83150712 0x187434686b3075e 0xb941584a4b877a 0x23ce479822a9ae3)))) (q (q (q (w 0x1c0c0ec85310df6 0x35c40888da9055e 0xb940a4847f0bd6 0x11345a881790282) (w 0x526049837d1a9a 0x174c1508b591b5d 0x2d661be895b0282 0x366a6a6c83b0929)) (q (w 0xd346a6836f0b56 0x143c18a838907e6 0x1b5c1d783b1097a 0xef430e868d0d66) (w 0x17ac53485210ba6 0x143c6324d7188fe 0x148434686d719fa 0xa6c14b866298cb))) (q (q (w 0x19444d583050456 0x91463282978ce2 0x1bf43da87c5077a 0x174c6b887b90eae) (w 0x2d644ad847f0bd6 0x5e40a082e51b5a 0x24c0a4837d0542 0x1924334414997be)) (q (w 0x35946dc87688c93 0x1146415880108a2 0x1acc13e86510459 0x9f61dd84bb1a1a) (w 0x17ac0b3852113d1 0xc1413e847f0286 0x91c1dd8dbb187e 0x22ac4f2822c84fb))))))) (q (q (q (q (q (q (w 0x9f415b83050cd2 0x1d042288831048e 0x198e3f487b30962 0x217406d80ab12bd) (w 0x252c15782b10272 0x2ae2268b51095e 0x13946e3847f1b65 0x121c6a9495f91fa)) (q (w 0x3744420887902ce 0xf1c25349ab8e9a 0x1e5429f85950ac2 0x2eb23cac5ef1b0e) (w 0x27a624389e59aa6 0x257c39e87eb0fea 0x2ac3aa87951356 0x15623aac4af144e))) (q (q (w 0x19b44ce895f93be 0x2d661dd8247060a 0x30fe3e085b11101 0x354e42e89d90569) (w 0x2d643d685b10ff1 0x354c47e84f3187e 0x1d5415b82e3128e 0x12bc2268a2716a2)) (q (w 0x23223aac16d0cc6 0x1e544288247188a 0x19343db884b0156 0x59c44986690c56) (w 0x36aa055c4af130e 0xadc5b883051aca 0x19a4404884b0156 0x12bc4c381671126)))) (q (q (q (w 0x5b43aa88270fda 0x14fc6ae8d868157 0x192418347558bde 0x1e561db8d508c93) (w 0x10f425d84b90226 0x19bc449891102ce 0x35742f541138cd2 0x123433f4b598bde)) (q (w 0x1e5425c44918922 0x9f43a847958976 0x171213ecdbb0526 0x1ce43e28bad1126) (w 0xeec123827d0f6a 0x12ec5bc84b884fb 0x8fc1208303087a 0x224c32486690d4e))) (q (q (w 0x220c0b384870526 0x3744420877f10be 0xa4e3a687c1102a 0x17ac2f383c7116d) (w 0x1d422e2c5311af6 0x171443e47c58b56 0x2eb4313896f1422 0x1f142d58845090e)) (q (w 0x17143df48b7895e 0x2eb4313896f1422 0x22dc3da8739090e 0xdf4257827d0526) (w 0x13fc5eb427d92b6 0x28a41b584590a42 0x24440b38bff0a1e 0x7644498967133a))))) (q (q (q (q (w 0x226c334866d0cde 0xa4e2f78247060a 0xee427fc3b71251 0x12e413483f7047e) (w 0x51418183050976 0x224c31086690d4e 0x4645d681c10c4e 0x1d444228c99090e)) (q (w 0x171640e88670f0e 0x9a41fb823f09fd 0xc1421e84bb0972 0x19a435381450606) (w 0x70431388930c42 0x2e2c2438bad0232 0x1d5c3d787b50e72 0x256c2e285ab0f72))) (q (q (w 0x9f415b82e305be 0x237c4ae837d095e 0x24c0a4816d0156 0x12ea049c95306fa) (w 0x4c46b140ab88fe 0x24c65381790962 0x28fc51d414986fa 0x266441689911b4a)) (q (w 0x11a46da426982da 0x91c15b85210bd6 0x20c41dd8a591b4e 0x1fa4258826908a2) (w 0x24c4a9837d104e 0x5260498ca70292 0xa6c0ec880d1b6d 0x9a612286490566)))) (q (q (q (w 0x19b40e086130041 0xb7417083050ed2 0x349c3068269056e 0x1a34359843d0976) (w 0x3b425881311926 0xef43b388290ffe 0x1fa40bc8245104e 0x351c41b40218e0a)) (q (w 0x52441a80930042 0x16f2010c95306fa 0x20d441b82d10926 0x1acc21e879484d3) (w 0x192414d82270bfe 0x89e15b82c9059a 0x44c45580230459 0x89c18289030cd2))) (q (q (w 0x89e29887028227 0x20c4400882b16b2 0x243213ec37d048e 0x29144cc84519982) (w 0x9f427fc2df0ed2 0x44c12388310eaa 0x1d9c41588290ffe 0xdf40b687411002)) (q (w 0x1a9c21e84908227 0x59c14d88930bfe 0xb2416681430c92 0x17f4248427d856e) (w 0x10f405081150046 0x22ac4888167045a 0x240c334866f1126 0x17aa13ec27d060a)))))) (q (q (q (q (q (w 0x20c43aa84ff044e 0x44c23f827d048e 0x5b43a084b104d2 0x209c3f488350042) (w 0x20a441587671002 0x254c1be80930ffe 0x169c42640218292 0xa5a0a4c8550227)) (q (w 0x329c0494227848a 0x169c3f940218042 0x2eb2134c7fb0127 0x4446ab427d917a) (w 0x35415642978cd2 0x1edc38487d3057e 0x494511429b90ae 0x71c527829a89ff))) (q (q (w 0x17165b981c68537 0x202c524460d8042 0x1044302868b0762 0x10c4116898b0c9e) (w 0x3c5014411885e 0x104412387dd14da 0xa140d281d30fae 0x17442e78b510b2a)) (q (w 0x265c1be85ef085a 0x10463ea87cb0eb6 0x12f425c83b90921 0x1d5630289111016) (w 0xb2416681c5053d 0x19bc1828307045a 0x318c0e342cd8c9e 0x2c1c2e847958042)))) (q (q (q (w 0x20ae2d9870a9017 0x21da45bc8cf1439 0x26ec15f89538b66 0x2576122882a92b7) (w 0x2c3c43b495b92b6 0x28ee24988769447 0x29264be8a230e92 0x59a394c7290979)) (q (w 0x16cc5248b079326 0xdf44ad816d1493 0x5a4209872892b7 0x218c0e6c3bd039a) (w 0x359c38887831032 0x26ec2d782b70572 0x2dc607e828696b3 0x2d644e68b799016))) (q (q (w 0xdf42588179093e 0x71c306879512b6 0x126c6d84b598042 0x359c4a3858b08ca) (w 0x26ec2d782b71302 0x29b44634465932e 0x78c4378285147e 0x248c3a481170552)) (q (w 0x25fc58389818c4e 0x91c1be8bd90b66 0x2d640b68b0788ca 0x71c1be84b112b6) (w 0x1e563ca860d0042 0xa7a4adc2f31951 0x19a4153830304be 0x59c31388931246))))) (q (q (q (q (w 0x1c240b68745022e 0x26ec11f82450482 0x212413c80ed057e 0x1a8c4294b598ede) (w 0x9144dd85af056e 0x20244cb870902f2 0x21442d9898097af 0x45c4dd8167048e)) (q (w 0x2f5c0b68745057a 0x71c1be8b5910ae 0x1e543e9860d0b72 0x29cc11647958042) (w 0x1acc4c0c651117a 0x1bfc1de84bd14e7 0x2d665b3873b02da 0x50425e82270d65))) (q (q (w 0x1d6c37f8179077a 0x7343894b678faa 0xae440e88670f0e 0x34b20e6c9bb0b52) (w 0x21b40e381cd048a 0x841be860d0f2a 0x2f5e2d48750839b 0x45c5eb4c3f857a)) (q (w 0xc14334889302ce 0x97c1534bd7987e 0x19a4622c3030cb6 0x59c31388931246) (w 0x30fc2d48751022e 0x5b45eb823f0482 0xdf4076886d039a 0x183413c8021038e)))) (q (q (q (w 0x7363ca89410f2a 0x71a306c3bd12f1 0x73601081cd0736 0x146c6bd8ad31769) (w 0x1f8a3cac5ef0a62 0x2da42428a4b128e 0x25062dc87d101da 0x11344a08ca70f55)) (q (w 0x228a4a0c4af0816 0x12145ac84bb0b86 0x23142ac87dc9147 0x11fc21387db0b7e) (w 0x1f7c19c836b06de 0x16941d883af0976 0x10b434686b30dae 0x228c3f18b67044e))) (q (q (w 0x1f842d587ab01c2 0x1bfc12283bd1282 0x12bc3ad87d50fa2 0xa4a113c1790282) (w 0xa4e4238841057e 0xab414082830601 0xa0e3da8847057e 0x1f1c32686691a49)) (q (w 0x236c5b5862b1126 0xa0e1de82450506 0x16e45b489471495 0x1a24632844e855b) (w 0x18ac45e87bf03b2 0x1ed446d8d0b1a02 0x9141de8283055a 0x102c6ea80ed0bde)))))))))) (q (q (q (q (w 0xdf4653844d095e 0xc0621c8d4c855b 0xebc21e84bd0712 0x2da430e868d0d66) (w 0xef442287b51006 0x7c30586108873 0x8b425d839300d6 0x1934353808d0116)) (q (w 0x224c0f081db0c26 0x236c6808a1b0c56 0xa0c2e98439024a 0x1bf200fc245077a) (w 0x12bc00f806b94d2 0x18ac32688d0803f 0x34ec2dd84bc83c3 0x78c245848f1222))) (q (q (w 0x15442de866f03b6 0xa4c15f8bd11372 0x200c41d83bd108e 0x12f41c983008507) (w 0x22e045843d0976 0x18ac44986130d4e 0x22a149c803077a 0x200c1de86151222)) (q (w 0xc14151822a8117 0x59c045866f0c9e 0x211414185d30526 0x78446d408b848a) (w 0x35fa045c2450116 0x169c3854283857e 0x7c070808b0e26 0x12bc0768227055a)))) (q (q (w 0x5e40a0802106fa 0x2f543db401f839a 0x22c07082888117 0x18ac326822d034a) (w 0x20e438488db048a 0x841be801f0fa6 0x1f6200fc1cd095e 0x35ec3f1408b8b6a)) (q (w 0x12ec1da8dc902f3 0x89e5d688930d4e 0x89c3f0839502f1 0x1f6c1da83b90fba) (w 0x1a9c50884bb1452 0x2eb4313889312de 0x1f543e8873b1832 0xbcc75b0f96)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1825580289944514897476308764278790),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,67404698776954737075028033),(16,8228112650818930614425),(19,62871522074282909435568268),(25,999917328870326415),(27,999917878962176135),(29,1139543212648267957),(39,15680065752117033402379),(45,130853629116555),(51,16616688715103144019930474951534026758),(52,76171182144862937689718954),(53,136351656837136),(61,626464157735231702525732356240),(66,11678122127),(67,8781713157805590659276),(69,12482723895),(73,12885893184),(83,52174511276858908223245567086349860904),(85,193528878342224),(90,139104932995265),(91,1032498818955813392054854328346),(123,76171108290306255799656535),(127,139104933011688),(137,991328),(147,2329486767356351424437063343924869841002446768916767563810),(157,119859250954395),(158,107214867234971),(164,2031712),(177,436899746758737942),(181,270248416054034454),(188,8043618171436472475706),(190,80273610948643),(194,29922832695026112912244742),(195,873790146729820294),(196,873792345753075846),(197,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,107214464712872),(211,2089335797133173826439968242941962),(215,10846928735012546469894),(216,10847144912192706764806),(218,1071952929924194439),(221,100067236446375),(222,95668787273862),(223,100066833784966),(227,117660630597718),(228,1621361843598065703),(230,8228211732759511834777),(238,2170465435547780508135207559380998),(240,1292633708435996719),(243,777516413555760094553181634604),(254,837765199746654346),(255,1053937981860438154),(256,8781717660852777509030),(262,25942769225122153660684405521167855167062856146970),(264,1053941280395296874),(286,39549157744366023161490262293113553030),(293,16617053857906804223007045228454756369),(295,3579078226249758515226),(301,11289920813158069854226),(308,16644571200),(311,517249969341432039186687935647780430217282),(312,128150416794022560659816468),(315,62128917250074),(318,29058883613),(321,126039482375448200147902523),(331,2629787),(333,623986464415568535110386458671),(335,2434136757675242939008448914014232),(358,71116131911253092294913902682617126936),(389,106115489833105),(396,1121518367436062921),(401,14794739153262386675778),(403,139101174456490),(414,1139543212648317098),(417,12027736550504451858438),(418,8191327264457543041159),(419,13423403142),(420,14362927238),(425,100617059377302),(429,1121515067826962569),(443,12175328519691929477130),(446,1425454),(448,119860459298954),(449,15906463915),(455,8781708637711678005421),(461,12885614656),(464,15906709713),(470,555396320233986056471815510634630354583562),(479,4169428081451716706321),(487,16107839632),(488,2810232853308436838736128265285010725280596015),(490,12470512451469814947858),(495,8191340775253002576006),(498,819754099772031079),(499,981902380739747986),(500,76473745555579981345824914),(501,1089990970819895442),(502,8781708649256751546509),(520,23112771386634899013167800746693363479424761544733),(539,136353804386393),(542,193522167455817),(547,8412692696941886718105),(549,3579082729848245289008),(552,542282421638252465639186415663),(558,9298140877039728304144),(562,2821383225908249772890616282097567145694461999),(584,123314123386407213708361757),(586,2515266406971510306941989988876316),(587,9335079443522806939842),(596,138553297944732),(597,508966138500882524),(603,119853948862539),(607,16308265043),(608,183625354706983),(609,2974049),(610,1982691),(627,4612208486566060326968),(631,13282196222757367775272),(636,131957033337000),(637,9150670558927857156264),(639,436899747497435195),(642,13355929156955920621615),(645,14161469587),(647,13577312604388260847663),(661,12885426231),(662,2515288693821595332952751874785324),(663,7383693401798483610300883088785451),(669,1121530462466654360),(672,616566986126428274670519730349),(673,9335151511563212128460),(674,1135037413930401964),(675,1135039063399170220),(681,13578388967448719925321),(685,97025189426642956575277116),(704,9187527997931184570508),(706,1000293335139089261252850286626),(707,114857140422894207132991548),(708,13724936101522781667380),(717,76473598022154291630325941),(718,9150688575525389566132),(719,1134992874514653275),(720,1135041812513849524),(721,1135043461982617780),(734,4612231007314788229180),(738,117660630597814),(750,9335174027911947329752),(761,14351864145614343323654),(762,1860046026913169450),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,1878104952422088730),(769,3023169),(770,3514655),(771,3547451),(772,37783101309053563839332412),(774,6510272529),(775,14499591230488700059682),(777,3481873),(779,3186967),(781,3449113),(784,3416349),(785,15975294731985484988436),(786,1292601820317581404),(790,136905573982361),(791,3547287),(792,2434136767347830231678982132613144),(793,14794739135668052885538),(794,14499591248083033849922),(795,3187015),(796,3186983),(797,1585450693786525776),(798,14647165200672710262850),(801,3350823),(802,1657386792259166225),(804,6936817980582996082735),(806,3481903),(808,3547439),(809,282280554095039643588122443794),(811,36272091640008663909163026),(812,14942313105852063088706),(813,614054529363309102598229131288),(814,3383611),(815,37783101309046964621803567),(816,1418702609883824188),(817,2821383225908148375699088380233864255212535855),(818,3350845),(819,80273610948709),(824,3547457),(825,80273610948710),(826,247615514018863101733507317766),(827,1089951383434608754),(828,1080944184179867760),(829,702641815480746012),(830,1116972981198831736),(831,15052993570294320398402),(832,1053922586415644778),(834,508966136890081328),(835,2842959),(836,3481935),(837,3514703),(839,282280555275775397087943393298),(843,157242444439611),(845,13356005721448725102666),(846,2842911),(849,76473745663674069454127261),(850,1917155),(855,13577312604388663763017),(856,8966117539351138853014),(858,3383655),(861,2434149150677748454006948261855266),(862,37783101309053563100954672),(863,3416427),(864,3481963),(866,8412557569709464420506),(868,2271899778577775247328590166507564),(869,1076485117055426698),(872,1139544862318485724),(873,136355885326525),(877,297140974714950986839901093940),(878,16309305461),(879,4612203982417885093917),(880,3449209),(881,95668787273865),(882,1558304301049856026),(883,1441187618846343197),(885,1715933586945441880),(886,1085498366912757965),(889,3383659),(892,481935743770910742),(893,8855301942176215605295),(897,1053945679448490156),(903,131951059804241),(908,810742502202212376),(912,1053945128820097162),(916,53332220239952),(923,4169450602750603173935),(927,940939008839930971645589282898),(938,1062182780431411356492863127581),(940,819735405792378934),(942,837749804301860922),(944,864771402066083904),(945,109411771653769707727052827),(946,4169450593402942357552),(948,963869287847886934),(950,981864992377716826),(952,80273610948704),(953,2842650),(954,64080595611984007657504902),(956,133605831188693),(958,16309305557),(960,5369315354),(962,4966629402),(964,1292583126337929242),(966,1135006073687965820),(967,626472924476817990714052501698),(968,75263601827462591661482076),(969,1504264404458881094),(970,9335137998014812340368),(971,29058883643),(973,8892357580805304238225),(974,3579082731499056414794),(975,4169432588352093814832),(976,8597182656227613229250),(977,13577366650333239771233),(980,623997044324505297013253357740),(994,136349911277596),(1003,837768498281513018),(1029,1121528812863414446),(1030,123617277192009961460531234),(1041,1134987379708313724),(1045,9664389136),(1070,1026919682631098536),(1078,136353804664890),(1094,1094495120471548102),(1095,783705507583754289),(1096,1026942225639678146),(1097,3383583),(1098,2629919),(1099,21542158358),(1100,136349643227225),(1101,292766964349526058),(1102,1117024659184681049),(1103,157236270161942),(1104,10552654622728702066710),(1106,35737886392342),(1107,12617998363),(1108,102261024579611),(1109,3383599),(1110,2892063),(1111,2891798),(1112,1080943082252017745),(1113,8966117539901095993546),(1114,1026940026280878283),(1115,157242444177437),(1116,4787213233618450788608549353701516),(1117,1080992017096827030),(1118,3547423),(1119,103366643630123),(1120,100617059221639),(1121,100617059246215),(1123,139104396075240),(1124,1441214007528063023),(1125,8855419025868775497821),(1126,25841342136342),(1127,1499159),(1129,130857723322563),(1130,1585329197751664657),(1131,1753209),(1132,2031830),(1133,19193880635),(1134,436899197539819542),(1135,16644751542),(1136,1491065),(1137,2031798),(1138,1360145915297792047),(1139,14630723674),(1140,109962371203209),(1141,999917328803635350),(1142,109413085282471),(1143,14027382918),(1144,1085496714558021771),(1145,26391433527322),(1146,4612194984015260246045),(1147,4611978784842518511658),(1148,725165861937872960),(1149,1139543212648366288),(1150,136904768675993),(1151,139104933011666),(1152,9335137999664885547210),(1153,35738154827798),(1154,851266649557827642),(1155,3121505),(1156,4612208489316651499580),(1157,1121530463808848073),(1158,963850593868234838),(1159,157786428899408),(1160,3514721),(1161,4169401060404111015983),(1162,2810185206963800707383823253157642029916086296),(1163,360328655341477930),(1164,360326456318222374),(1165,626472924476854024459007885506),(1166,508963939007823920),(1167,3383643),(1168,2892123),(1169,3416379),(1170,12987070839973862924305),(1171,3121499),(1172,2028448957264014187371642338213922),(1173,16617317556464519133319463504135274513),(1174,122060556427459),(1175,16980418780),(1176,963870386218524806),(1177,7896030713549163741318),(1178,1071952930192605323),(1179,138550679928919),(1180,15704416362),(1181,3416445),(1182,1121529912374952103),(1183,8006855301971831169081),(1185,14315123807345938333762),(1186,16980418748),(1187,139104933011672),(1188,12953542829),(1189,12617998475),(1190,2892079),(1191,194067023912998),(1192,19193847833),(1193,16912449623),(1194,8966144560948835467414),(1195,1062978718233223343),(1196,136355683762240),(1197,1139543211641249949),(1198,648566179459637295),(1199,13577925153312284999728),(1200,14362787936),(1201,139104933011682),(1202,292766964349526054),(1203,3383631),(1204,62128917250122),(1205,53332220182598),(1206,53332488618054),(1207,3416411),(1208,1139547611231748312),(1209,2744607),(1210,19260899398),(1211,1139543212849471633),(1212,6510272592),(1213,539802914745270831757384581259),(1214,1134992872366907451),(1215,837755299443515453),(1216,238056548728879),(1217,133605831172243),(1218,66196252509633430609363084),(1219,119857237196827),(1220,16309330130),(1221,26391433494550),(1222,1071957328373555342),(1223,282280555164973319511150526504),(1224,16242098279),(1225,102265051201563),(1226,106115422920874),(1227,2040037),(1228,12282175635),(1229,132507124834505),(1230,3481969),(1231,1914091971019407408),(1232,138553096110173),(1233,1071985917487980717),(1234,1135039063399211180),(1235,11585037196439035699226),(1236,94905289007684416478355482),(1237,8855491117550626799713),(1238,292764765326270502),(1239,770203506942501000),(1240,981884780365078567),(1241,16616688732438838669006218255830958086),(1242,14362869824),(1243,1360145915297783846),(1245,824194469963628591),(1246,9298028310144358908060),(1247,9150422825756194070571),(1248,1071985919098314891),(1249,1071985919098216587),(1250,1139544861982597307),(1251,1071960626908471438),(1252,122060489121946),(1253,8781695128561391632448),(1254,1080959577744744497),(1255,16309305539),(1256,14020088508102268911676),(1257,1094495120404332698),(1258,1090000867967975594),(1259,131957033336999),(1260,68916815309192502525001883),(1261,114856845266004368513794108),(1262,7784962898852928225354),(1263,16711876713),(1264,1558314197728321565),(1265,76473450479740094625972418),(1266,58830046847005),(1267,9335110971468977643707),(1268,58830382391325),(1269,6751918194281941524528),(1270,1121530462063894697),(1271,999917328870744214),(1272,136905573965977),(1273,157786428899416),(1274,436899747295608854),(1275,1414180314733232170),(1276,999919527894032538),(1277,157236001456153),(1278,3394610777814538313753),(1279,32989308600346),(1280,68723436568605),(1281,616566986126428274669580034193),(1282,1292566082363932698),(1283,3210003717241516040217),(1284,8634076146574324023500),(1285,1441220604597829661),(1286,106115020071065),(1287,9297978704020017471542),(1289,3547319),(1290,134702725243050),(1291,157786428866640),(1292,53332220182554),(1293,53332219740177),(1294,157234122432534),(1295,12765709902292852490266),(1296,190771777732696),(1297,86749725837815181717766204),(1298,136903694917813),(1299,139103590629532),(1300,193521630584924),(1301,194069171617862),(1302,436897547735875654),(1303,436897547735482390),(1304,136905506873557),(1305,1657386792527921249),(1306,71939757254709658328088714),(1307,129205166882955),(1308,139104932790485),(1309,1134963187700703261),(1310,131957100626094),(1311,1499271),(1312,228704928890968),(1313,190771777732688),(1314,100616656593031),(1315,106115422724249),(1316,623997042294994079509260017723),(1318,8191327264458147430594),(1319,100065222598743),(1320,12953264273),(1321,119861331779735),(1322,9039931532844889342146),(1323,309519165923789313520106602544),(1324,9186987508795926085679),(1325,16175161566),(1326,8670969634171383144587),(1327,12282405038),(1328,12282347688),(1329,5369282586),(1330,122609976631479),(1331,136905506963637),(1333,118209782268039),(1334,9187564044322335940742),(1335,1139547611231781084),(1336,8194885798074113179570465707229218),(1337,194076083617839),(1338,1067415241073893464),(1339,136905506832565),(1340,76473745672681269380055234),(1341,1558296054712582203),(1342,614085362801592058547415859383),(1343,1085498367919366289),(1344,53332488618058),(1345,53332488568849),(1346,132506990764240),(1347,1085498367852282029),(1348,16376553555),(1349,62127373238289),(1350,1139540462862344379),(1351,5132066196407620016681475903127746),(1352,4612208486567805157405),(1353,12282355881),(1354,940940824221417665257288769628),(1355,8855256846250518388783),(1356,1360144818738954287),(1357,896266909489184842),(1358,1558304301117038674),(1359,157784281153592),(1360,292766964886224918),(1361,4169450606598088638534),(1362,999917878962077719),(1363,8781523973632133652626),(1364,2271899778577775247328590166507581),(1365,19193618461),(1366,1878069771875745852),(1367,106115422855328),(1368,564567761377705758646892470426),(1369,19194404886),(1370,2343095),(1371,106113342308496),(1372,16711876725),(1373,4169432579004432842800),(1374,1558314196654506013),(1375,76473265980763713637466300),(1376,9335169527061703000269),(1377,1558361476728324187),(1378,9335079443521531822237),(1379,995415378108162204),(1380,1878069771875745884),(1381,73148203422957272563351750),(1382,2271899778577775211286597128749090),(1383,1558361475721682970),(1384,1085498367919333575),(1385,132507124990153),(1386,1139544311555875029),(1387,8191327264457341984921),(1388,139104530219189),(1389,183624683593798),(1390,1139547611030003880),(1391,122407429021691294629068866),(1392,12953297041),(1393,1630361895557636173),(1394,123616834470152191827386402),(1395,209463475404888),(1396,4612208489316651565116),(1397,14362787926),(1398,8966104026352293486731),(1399,8670969634721742938251),(1400,623979815212880184710983262357),(1401,9335106446425853214858),(1402,9298276040561604878510),(1403,1135043461982617789),(1404,76473450479736795956920521),(1405,1139543212648243401),(1406,846779546028187787),(1407,9298240007917838819515),(1408,1139539910891774106),(1409,2434178864865468816020628893401122),(1410,8412710713539151020189),(1411,23112771386640382139519934023220436037473751490607),(1412,2150183021712667094620374800023562),(1413,4612172460518827057181),(1414,1139544862318362829),(1415,10589552563342484930620),(1416,1139547611231813815),(1417,9187505488733838868674),(1418,9187505488733100589209),(1419,136905372664009),(1420,9335124487215729164461),(1421,76473302905787504613982402),(1422,1441220604597854264),(1423,1441220604597854256),(1424,139104932921525),(1425,1139547609687875765),(1426,102816485187738),(1427,1135041812513849533),(1428,1139539913106366621),(1429,136905372663977),(1430,7969754636150751019153),(1431,37782510941183410327478320),(1432,1012731670370424791560442249250),(1433,132507124990033),(1434,136905506881717),(1435,3579082731498653745226),(1436,2343067),(1437,19193847863),(1438,282280554205729115229634494482),(1439,8966167083895043580058),(1440,129207314636939),(1441,8966117537701804040339),(1442,1121529913046393045),(1443,16644980823),(1444,626470506071704371203474423965),(1445,1089990971155439762),(1446,4169432588351825379376),(1447,4169432588351825117201),(1448,139104932790453),(1449,1139547609687883957),(1450,2974031),(1451,563008783400542234),(1453,1135041812513890484),(1454,1135044011537268916),(1455,12765583798204147130397),(1456,235852828254300),(1457,116009685147786),(1458,1585335795895246877),(1462,14020088505352482938909),(1463,1558304301117038618),(1464,119309293854873),(1465,1491031),(1466,14020088496554242351149),(1467,4464548965583463874585),(1468,9187564016834545197209),(1469,15089733922307694616582),(1470,1441220604597829685),(1471,14020966716625669070901),(1472,117269494144196338226946082),(1473,851739018086837868878413094919),(1474,14942272563556993163270),(1475,1441187618846318617),(1476,122105197422654854925770786),(1477,819754099772031030),(1478,945836195358752855),(1479,1139531114798727325),(1480,133605831155925),(1481,914332989407846546),(1482,436899197540065297),(1483,1058449279075868826),(1484,9298276025712023183453),(1485,16242262122),(1486,942176),(1487,1630361895557619754),(1488,8781708649257623699594),(1489,76472675500278829288685715),(1490,8117414157133615882380),(1491,8597119575042276073612),(1492,7121294495598012334134),(1493,226505905635416),(1494,19193880605),(1495,175934544551984),(1496,626466576841461225469494444186),(1497,14295900304),(1498,114912589840528),(1499,14564253830),(1500,999917328870326406),(1501,133605831172311),(1502,16616688737389691836617105506075492358),(1503,132502896590990),(1504,1135039063399309484),(1505,9335151499467107565724),(1506,1876088),(1507,193528878473313),(1508,1049460773398061206),(1509,72846451619420630209118346),(1510,134706416558269),(1511,623994324130717185555184304282),(1513,1499175),(1516,16107044951),(1517,16107880560),(1518,12886392896),(1519,1491040),(1520,183625354764368),(1521,1657386792259026961),(1522,16107618416),(1523,79172421288017),(1524,4169256925424154697753),(1525,702630267789516861),(1526,14362787943),(1527,1753270),(1528,193521630584920),(1529,1080966175620202523),(1530,1585335794821431325),(1531,292764765796040729),(1532,1085496717980590253),(1533,119861130215514),(1534,16912924796),(1535,183626025934922),(1536,1089970077414260850),(1537,1135043461848514740),(1538,8781677098768579002536),(1539,16241836119),(1540,103366643802285),(1541,864790096045736000),(1542,132502896591014),(1543,9298244511517399384236),(1544,12550774938),(1545,995415378779332754),(1546,9150287705671201398812),(1547,9150566928848098377817),(1548,837755298839748666),(1549,118209782341767),(1550,1504261105521393734),(1551,183625623232592),(1552,8966117537147685855366),(1553,193520556769297),(1554,8670987648018593210506),(1555,1135026963334570077),(1556,16175194339),(1557,1139547611231781052),(1558,8966104026349072146571),(1559,126039482375445451368792090),(1560,136905574187175),(1561,76171514204273411884482727),(1562,1067475718978773158),(1563,16980123835),(1564,1080969470195408960),(1565,16175194158),(1566,53332220182550),(1568,1135035757280059467),(1569,8597124086889448800398),(1570,3568546667626254320790996353952239124727676952),(1571,16309371090),(1572,16980123821),(1573,15772401839),(1574,8191327264457475932294),(1575,119858982232154),(1576,9298280541963954241705),(1577,128105386942614),(1578,127557711364185),(1579,1080963972637270070),(1580,918845935957803149),(1581,75264672202539662455619765),(1582,616555801939071663091001532552),(1583,119311374590104),(1584,102265051635847),(1585,12482961466),(1587,18112759891526742782501747786997104674),(1588,14351864159359312551942),(1589,16980123829),(1590,1134986279256858705),(1591,702640713217220636),(1592,119860794843274),(1593,8781708650907428405452),(1594,1071985919300223194),(1595,130857656164570),(1596,76170222544806106964295739),(1597,999917324843663443),(1598,16175186149),(1599,2028466285401511664810180064010246),(1600,12282093703),(1601,4612194984015663169596),(1602,8781523973631126945931),(1603,102816082509963),(1604,911224823001686353112420122721),(1605,71939794188743396533059756),(1606,1103480874954039442),(1607,7158160955549590634634),(1608,136904768463029),(1610,1121529913985654965),(1611,9150611980242568675448),(1612,1116991675178483832),(1613,981870491076845706),(1614,1049431082355728518),(1615,1067447680156934282),(1616,878304191180750906),(1617,103366643605651),(1618,1053948428227616942),(1619,14429905049),(1621,1135043461848580276),(1622,15973703895),(1623,8707921671313585160331),(1624,124806650757288),(1625,9150566931049000927325),(1626,12953542837),(1627,1099011914909573335),(1628,8966117539351138852999),(1629,123615100178949695544115210),(1630,8191345281055143190685),(1631,14020647011082119643196),(1633,18777373889419200718953653516160606242),(1634,235852828254296),(1635,16711819465),(1636,1071959527396843659),(1637,12282192019),(1638,1058470170803429546),(1639,14429905043),(1640,1094498968829354135),(1641,37783396492990289057349692),(1642,9298280542513910939817),(1643,139100771754138),(1644,1094498966815809690),(1645,1094495120404078731),(1646,80273610948723),(1647,133050705985670),(1648,12214755382),(1649,16241836086),(1650,14630674522),(1651,119857236893723),(1652,157244793782331),(1653,12483190842),(1654,1982551),(1655,1982519),(1656,12282355847),(1657,1982646),(1658,963856087936098331),(1659,10200997912),(1660,14630469687),(1661,98967590600800),(1662,12323478983612450865206),(1663,1878059874660343837),(1664,409860004905345066),(1665,136354073067610),(1666,1026919682631073894),(1667,98967590600806),(1668,6862873374452842102831),(1670,62128917282838),(1671,1094495120404390089),(1672,1441214007528095791),(1673,1441187618913443865),(1674,1135039063398908045),(1675,7932973744041330139274),(1676,134702322532448),(1677,5111707026057354508643886771110033),(1678,16711983320),(1679,1990851),(1680,960679253586773158480243392546),(1681,1441218405574606873),(1683,123315045737123898500644930),(1684,8781708649257690808459),(1685,1002768005516987078039959044162),(1687,73450656243290664481652930),(1688,7969817686545534189703),(1689,1071985915675656331),(1690,133605830877331),(1691,14351864157160289263626),(1692,7895909093815544946774),(1694,8892402629446632841386),(1695,1094498968896454802),(1696,16175055023),(1697,12953297049),(1698,226506979418204),(1700,1744450650320982378149293051691014),(1701,4612122917624391098390),(1703,626470506440711306972765724829),(1705,68916815340722098231640220),(1706,94011398602774),(1708,35738154827802),(1709,508942496047513617),(1711,9335174031210750664923),(1712,8781469930436605313167),(1713,102816619380783),(1715,1139547611231649980),(1716,96725650417215588662698010),(1717,53332488618010),(1718,9335016377732847435862),(1719,72846562308902719162286274),(1721,7896075746796993429520),(1722,309519165923766788923020664849),(1723,14020088509750865256508),(1724,76473561128674390548431036),(1725,139104396075216),(1726,157783140196394),(1727,126039482375448200147861563),(1728,16616688747293212372292601787174699014),(1729,136355683942486),(1730,1558304301117038651),(1731,1139543211641364653),(1732,130304678666394),(1733,75264229273503114548084790),(1734,16643981427),(1735,8781713157803979694253),(1736,2744503),(1737,1121528814340014249),(1738,226513958740060),(1739,2810232855801469514909737832330149304933425199),(1740,623997044324505294811948220585),(1741,9335169524304802873450),(1742,1026937276696379469),(1743,9187577552374452469913),(1744,75264044959202359117365417),(1745,16617195810013112862227187352484405254),(1748,139104127246509),(1750,139102919286941),(1753,1139531664621789357),(1755,292766964282376209),(1758,1085498366040285353),(1759,1982560),(1760,873798942822842502),(1761,68915929878992161663680658),(1762,1445685720177303575),(1763,4169432588352093691951),(1765,41875205374462836472320214564403331128),(1766,2891927),(1767,9298239962829606625341),(1768,1080983767806246939),(1770,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f42da8ca70f69 0x16d43a44227895e 0x1ee432942938e72 0x904131857104f6) (w 0xa9c0a280a9047e 0x121c5af83050606 0x248c3108293057a 0x224c334862712de)) (q (w 0x33a41138125194e 0x1ce2113c4af06fa 0xdb469542638f8a 0xa8e21e8a7b0972) (w 0xa8c24184810cb1 0x89c0bc42a3887a 0x5b40e684af0042 0x329c3db4179803e))) (q (q (w 0x19a4153830304f6 0xaf431388931246 0x20e43a2898711b6 0x7c0b681790fa6) (w 0x7e0e684af0042 0xc8c34c80930885 0x12ec1a6848102f3 0x298c3f287ef1436)) (q (w 0xef41d7836d077a 0x1fb420580ed0e02 0x5e2113c4af0fd6 0x12ec25c83b907de) (w 0xdb424387e50fde 0x1cf42438b5f14f6 0x1a24353822702da 0x189c315889312de)))) (q (q (q (w 0x1f243f588db024a 0x102c257801f0fda 0x7e0768021039a 0x26ea010c7b9053d) (w 0xe345544179848a 0x21720e6c5d50bb2 0x89e4a282af1b52 0xa7e21684b312bd)) (q (w 0x25a113c2270bd5 0x7bc15942ad80ee 0xd3603a815c8603 0x4e21c6cb8914e1) (w 0x4a1c9c0090016 0x20a448a439599ae 0x8640ab44398ffe 0x10e221ec2e10566))) (q (q (w 0x3b41be85b9149e 0xc0617083008873 0x12c46d6843911bd 0x113e663809e8873) (w 0xb8403a815d160a 0x4c4007803d001a 0x16dc3ac4571932e 0x10f418080b90c17)) (q (w 0x265c09885710d8a 0x75c27988708c23 0x365a0d5c1a50356 0x8230ac9970bde) (w 0x192444d8267059e 0x18763ab82b303b2 0x224c0b3804b000d 0x33e06780078cd2))))) (q (q (q (q (w 0xadc44d8903060a 0x3c00e86150c3a 0x1ebc3ab85b90542 0x643ac46c58f8e) (w 0x187430a89af0f8b 0x18763e385b90566 0x240c18280d3019d 0x543e240cf9136)) (q (w 0x187415b80cf0c2a 0x16dc3ab87af0d8a 0x18440cb81c10082 0x115c15080ed164a) (w 0x64a067c1310282 0x15c421e83010172 0x4c44008b250ed2 0x181414081688603))) (q (q (w 0x15c6324822b0c9e 0x17bc1238d991061 0x18460cb8801132e 0xdf415981d90ae1) (w 0xc1406680068ae3 0x15c415b889b1206 0x761be82a1003a 0x41402480b91219)) (q (w 0x18140b480c31a6e 0x8ac167864f0bf2 0x19240ec828d1136 0x1d9c41487ff0566) (w 0x33406880068ae3 0xadc44d8903060a 0x104308801d0ae2 0x1ecc41b83010382)))) (q (q (q (w 0xa8406787ff0ece 0x4c40a0845706fa 0xfa405c8ba2800f 0x10e446f8007093e) (w 0x4c46b184b1003e 0x89a003c4b106fa 0x23fc603401d9646 0xfdc1dc8126819f)) (q (w 0x51418284b90976 0x188449d86690d4e 0xb440b386271126 0x2c3c0b441278926) (w 0x17e409381151a6e 0xb44249828f051a 0xf4441b82031b96 0x1d9c3d987410cc6))) (q (q (w 0xdf45b987ff1052 0xb32003c8df000e 0x6c0be8667048a 0x4d45c641158cf6) (w 0x28fc6b1899908e2 0x49e003837d0962 0x5064cc8a3f08a1 0x5020bec42d0219)) (q (w 0xdf42588007024e 0xf41568c5c800f 0x316c2e74127832a 0x50662e8b150086) (w 0x502113c1250f55 0x55c68d80770652 0x128c2f4428d8176 0xa3e2cb82f10282)))))) (q (q (q (q (q (w 0x43404b802f01d5 0x43400680ea812f 0x165419b804309ee 0xab658a85d10b9e) (w 0x27a180c2f30699 0xed44bc43d1807a 0xf4603a819307a2 0x24c21f4c00f0c15)) (q (w 0x2c54084810f0052 0x25e2014c077029e 0x16820a7c5b718ae 0x53c0e343f7988e) (w 0x2c5c19b4439800e 0xfdc2e74451962a 0x406080809e87ef 0x11441d5853307ee))) (q (q (w 0xfde17b8161017a 0x65401e802f0209 0x49e1fb80bb024e 0x50458a8b2b1a09) (w 0x49c1da83c717c2 0x1a2423880290872 0x59c31583e907a2 0x4ac23484730222)) (q (w 0x71c14d84b1025e 0xa600f837d000e 0x2a5a093c5b70f75 0x19c445e83051676) (w 0xbc0be84bc832b 0xf404f8095076a 0x10c02e88b882fb 0x4321e8c09f0136)))) (q (q (q (w 0xe5c2168065011e 0xed466383cb097a 0x5f4075819307a2 0x85c05e81950d66) (w 0x5740ac82b7043e 0x331c04b408f80ea 0x12745828b150086 0x23c05e8a02812f)) (q (w 0x12c42f7809702b2 0x16042e8408f80ea 0x26140ac8b15160a 0x2c00880b90112) (w 0x49c03a84b1011e 0x15f466f408f86fa 0x3c18f80150032 0x2bc40ac40978642))) (q (q (w 0x11440a740eb82ba 0xbdc0ad80bd029f 0x5f607580770282 0x5f424e8499029d) (w 0xa6c0938029011e 0x25c258837d003e 0x33a014c007038e 0xe84080408f88e2)) (q (w 0x301c07f89471abe 0xa3c1568077130a 0x12c424f8301125e 0x1dc58a810e819f) (w 0x2e400b81590082 0xc04497828f019e 0x293c04784b1093e 0x7c25880970052))))) (q (q (q (q (w 0x43a014c007038e 0x114419680bd008a 0x2cac022c997162a 0x34c2047c997162a) (w 0x2c542288045017a 0x1160478a45132e 0x2982047c5ef0ac1 0x10140ad40cf89ee)) (q (w 0x173c0678337017a 0x50458a82f70ba2 0x2f40ac4101932e 0x2ec08240bd8932) (w 0x173c0678a78821f 0x33e4cb8b150ba2 0x1744093c1d30509 0x2ec178807a8283))) (q (q (w 0x265c0a08dc280f7 0x56407c8286829f 0x370c522819100e6 0x3e62518997029e) (w 0x5c14481d10209 0x3e607c80b901b2 0x782082c19714c1 0x4ac0b3819301ba)) (q (w 0x25e20a7c111025e 0x53a022c0450e1e 0x5e4415414f92ba 0x5720bec37d056e) (w 0x1140a7849d00f2 0x5e203cc17d06fa 0x6c3ae8823057e 0x1e400780150032)))) (q (q (q (w 0x320404a401b86fa 0x4bc0958193007a 0x10c227403d80ea 0x10e03a8997066e) (w 0xadc52c8a0317b1 0x2f4021849d02ba 0xdf44cb85ef007a 0x16cc339403d80ea)) (q (w 0x10e00780150032 0x6e021803d0035 0xa24006802b021d 0x11201ec0dd148a) (w 0x4ac6e040458086 0x6446e14079825e 0xadc0ad80bb0172 0xe8c04786fb1376))) (q (q (w 0x127407580730752 0xf403c837d008a 0x11602189970036 0x40403b849d01d5) (w 0x6c01e8079008a 0x3e200dc9970086 0xa3c03d4043932e 0x33c01e80790086)) (q (w 0xf624f8997020a 0xf4190896319d9 0x7c01484b10036 0x171200dc007038e) (w 0x29246314029800e 0x24ac0a184ba807b 0x5e416682c91222 0x1bfc39d8245077a))))))) (q (q (q (q (q (q (w 0x9e43ad87cb0faa 0x65c0de82848087 0x179413982f4808b 0x33c24d853d0bd6) (w 0x6408a4045808a 0x59c3028045002a 0x9144e686f7022e 0xdf4076804308ca)) (q (w 0x3282021c2790b72 0x91c3ee8045002a 0x1cec2088755059a 0x3b43ad87cb0faa) (w 0xdf402182790b72 0x28fc01e84b1160e 0x71c1be801b0052 0x121427f4007800e))) (q (q (w 0xa64df887c8037 0x262a003c00711b1 0x229201ec27f0502 0xf418380439b8a) (w 0x24ec4888a94808b 0x371c325864f0f82 0x173c0e7822d0afe 0xb3c3248021038a)) (q (w 0x3b42f782b70596 0xeca03cc0450eae 0x47c1fa83b90cea 0x176425d84e1035a) (w 0x24443de8167045a 0x224c45589671276 0x112c334866b0cde 0x1ed42428079060a)))) (q (q (q (w 0xdf402287b90eae 0x1ee4a38ce280f3 0x113402280bd8f8e 0xdf422684af00f2) (w 0x33e67c87b480f3 0x3e600380eb895e 0x40642c880f1b01 0x9bc1f78a9d1599)) (q (w 0x12ec1db83b90cfe 0x25bc49d86a70972 0x43e24286271126 0x5a40b381231a6d) (w 0x20544068b81021e 0x8fc123885f0efe 0x9ba08ac2cb0482 0x15842908859101e))) (q (q (w 0x12ec1da83b70772 0x224c49d86a70972 0x4020a7c5ef0c4e 0x33406881230eee) (w 0x4540a7816902ce 0xb2c24285b50b62 0x1ee4670810e819b 0x362a068c7af0eae)) (q (w 0xed43df856303e2 0x1a2c1d983b106de 0x940ec822f0c9e 0x2e14159828d0046) (w 0x3440b481670222 0x1f0437e880d1712 0x1ee43ab87af0e72 0xadc16882cb019a))))) (q (q (q (q (w 0x91411f82470bde 0x139a066c5d30482 0x288c0b482811572 0x109a068c5d30b6a) (w 0x280c061831f0636 0x1f0c6c5858d02d2 0x23f42e78b0f04ba 0xc0c3de80210b5a)) (q (w 0x1d5c3e086fd0ab6 0x17bc24280cd01a2 0x113468e84af01da 0x904122823f048e) (w 0x21dc5a88d04819b 0x15842b18d8909e6 0x21da068cd1d0bde 0xed41b7886f1af6))) (q (q (w 0x189c4b784bb08c2 0x72080c8930d4e 0x7647e887709e6 0x4041da811101a1) (w 0x21c400e847f0976 0x224c353844d0b6a 0x59a00ec44d017a 0x21ca00ec01d114e)) (q (w 0x16d42d88877128e 0x1f1c1718d8a817b 0x23f42e78273017a 0x3e4066801d089a) (w 0x7c0038079048e 0x74c371401d86fa 0x1e614488fd021a 0x113400e80bd81c2)))) (q (q (q (w 0x764718007003e 0x3522066cd8d110d 0x329c00e40d18046 0x12bc627401d800e) (w 0x76470801c81f3 0x342087c61901ad 0x59c1168123023e 0x240c33488931156)) (q (w 0x12142de40d1860a 0x16942d38872822b 0x6040bf822e829f 0x1c653801c82f3) (w 0x113405e80ea803b 0x21da05ec4af108a 0x3ae2da87d9057e 0x3ae0758a0f0f55))) (q (q (w 0x359c23f810110e1 0x49446d88730ba6 0x16d42d882470fb2 0x3ac15b837d008a) (w 0x2f422680eb00f6 0x238c00f8007003a 0x248c3348d6880f7 0x236c075c6271126)) (q (w 0x4062da87d9024a 0xa9c181825f0041 0x189c44989230cd2 0x49446d823f0482) (w 0x1d5c3d787ab01a2 0x102c076807b0202 0x7c003801d017a 0x113403c402186fa)))))) (q (q (q (q (q (w 0x2ec084407981c2 0x1ee4348b2d192e 0x353c03d8977088d 0xaf415f87511116) (w 0x21a407085ef056e 0x220c3898c45103e 0x91c11f82450482 0x224c0f089230cd2)) (q (w 0x1f8409288db0c4e 0x8413c80e100f2 0xdf400f80ed017a 0x1eaa010c01d000e) (w 0xa8c1c6407b8b56 0x16ac3dc87570f5e 0x224c4b786690d4e 0x236c15d82b90c4e))) (q (q (w 0x2e2203dc0f900f6 0xa9c18182a304be 0x248c4b786690d4e 0x49446d86271126) (w 0x1d5c3d787ab01a2 0x3e403d85ab0f72 0x1ee1be80ed0816 0x1e1205dc5a70fb1)) (q (w 0x25da05ec313062a 0x329c03d40d18bde 0x1e003801d0042 0x1c00ec5b31099) (w 0x622010c007104e 0x1ee157894b147e 0x8ba07cc5ef150d 0x1c5ef410197a6)))) (q (q (q (w 0x42403c81488213 0x1e0038021003e 0x2e82010c937106d 0x33b441641098bde) (w 0x2d1c6c1417d9322 0x17bc2998a7e832b 0x9fe242887683c3 0x27c04e8051193d)) (q (w 0x5c33c409f8ac2 0x19fa140c013001a 0x744371428d8902 0x21fc242883e83a3) (w 0xbdc10e8158851f 0x177c29b8d9e8537 0x85c64542a3932e 0x1314156c5ef0a32))) (q (q (w 0xa8e22689470546 0xc8400a831d1795 0xb2e2c58c308593 0xb3623f85210e6d) (w 0xab428b83990bd5 0x87c28c42cf8bde 0x17bc167808685eb 0xc0651c8da0859f)) (q (w 0x2cca1c6c00717b9 0x12bc3f543a18bde 0x169c3fd43a38fd2 0x1fcc2d687f88797) (w 0x16cc03c87e887a3 0x7e1c68007003e 0x145c15684670bd5 0x7c1e540798bde))))) (q (q (q (q (w 0x27da003c0070fe6 0x121c39e401f83c6 0xf2e30b8942871b 0xeec3fb853f0741) (w 0xb3e03c82ce8743 0x33821f4c9270ba9 0x12bc41343f78b62 0x9f613e86a08823)) (q (w 0x1a9421cc96311c5 0x1d2a228ccf3089f 0x1f42232c7db1556 0xba4658446999d2) (w 0xf84213447385da 0x121c4878bac8933 0x98c2578d030937 0x293c575455b91be))) (q (q (w 0xbb41748c988ae3 0x168661b80068b03 0x1a2d5c2730aed 0x1a942d545c5861e) (w 0x17960b7830905f2 0x259c2348c1f08c9 0x12ec35986a7117a 0xed45f784af1342)) (q (w 0x1794184821f0ac2 0x5bc2288cf30bde 0x11a22f2c0070b8a 0x236c3f145f9975a) (w 0x126c674873a8c17 0x12ec35988bd08d2 0x1c3c2b884af1342 0x17140b781730c23)))) (q (q (q (w 0x179622880070bca 0xccc26883cd0ac5 0x12bc3b4432f865e 0x31444a486159aa6) (w 0x238c30cc5ef18fa 0x32d42f780f702de 0x179422880070b8a 0x247412487148c3b)) (q (w 0x1aa449d89ab0bb2 0x23f425d857f09ca 0x1c3c25889a10c5a 0x20bc2498d748c93) (w 0x8441887410e0a 0xc2415b8649095e 0x3dc387855b0e1e 0x18742e2816f02e6))) (q (q (w 0x1c2f784510bca 0xdcc027455b86fa 0x90c0d480671366 0x8bc10582c104b2) (w 0x193415482ab0456 0x59c313862b1246 0x5cc3a28709022e 0x201c3b7884902de)) (q (w 0x1c3e9830f03c6 0x156c3db884f06fa 0x19e13e89e0809f 0x3dc41384af1072) (w 0x5bc3a2845110ae 0x156c427804f0b8a 0x286a027c0070bde 0x20bc3a58433022e)))))))) (q (q (q (q (q (q (q (w 0x6a63ed887d0e1a 0x126c0d484af107d 0x6a6386874b077a 0x90e0d180171b85) (w 0x2d412ccca711b1 0x90c5b8814084fb 0xbb417488d9132e 0x329c0278007061e)) (q (w 0xdce0038309009e 0x11940d48493161d 0x1f3a0d4c87f0e96 0x2de4187445192f2) (w 0x13c12c8007009e 0xcbe2f7832e8ab7 0x21fc3a582c70351 0x294400341a98fb6))) (q (q (w 0x19340f181008bcb 0x5a4228861d8c56 0x1c3c14380c301c2 0x192615b830888a3) (w 0x17946a184510351 0x13c1be83730ab6 0x3840ca41a9800e 0x90c65581d30512)) (q (w 0x3dc60782d50c32 0x17bc18789490612 0x30dc528832f148e 0x6560d48007009e) (w 0x3432197c5a10351 0x20dc3a083738926 0x114606180e11062 0xa1a2adc4af1079)))) (q (q (q (w 0x17bc18780f708a2 0x6a40ca832f148e 0x1d120cac007009e 0x1874187816f1556) (w 0x33ec0708c528353 0x3dc60782d5104e 0x17bc18789490612 0xdf40d487d3186e)) (q (w 0x1f4a197c84f000e 0x13c42780070352 0x26820d4c19506fa 0x2f9c44786bd095e) (w 0x3dc0b982b7104e 0x30dc187830910ae 0x6a40038a470bde 0x654427832f10a2))) (q (q (w 0x3541b9404f809e 0x6561dd849a81ab 0x2b0402f857308f5 0x125c1e681fd0da2) (w 0xc245698515042e 0xb242f787951af6 0x14c416784cf016a 0xb3e05a88e28353)) (q (w 0x1c197c1730ae1 0xb1c587806a86e7 0x12ec6378c6d077a 0x114667488930d4e) (w 0x1cec3e883bd0935 0x12bc4d084510dfe 0x5bc0b982cf06e6 0x1712167c0070b8a))))) (q (q (q (q (w 0xa7a197c007065e 0xa7e37b82630492 0x126c40282a31a05 0x12ec25e88cb053e) (w 0x18ac449899d0d4e 0x1cea14fc4af06fa 0xdce67482a38bf2 0x1c3c0b7804f053e)) (q (w 0x12bc00385c502e6 0x1c18482cf065e 0x5cc0b782cf0c22 0xa7e5ef80070b8a) (w 0x3664595844d1001 0x185447182cf8bde 0x3dc523830905aa 0x17bc63e8949061e))) (q (q (w 0x31d46a9432f986e 0x1aa228ccb10bde 0x98c681849b077a 0x1c197829e80d7) (w 0x42463a885c84c7 0x1d1a197ccb10bde 0x21743b4886101aa 0x1e342288069095e)) (q (w 0xb5c5d48cb119f6 0xc242f782db05aa 0xa7c003804f148e 0x1c3c4b640d584c6) (w 0x30424c8b2688a3 0x42c22884090672 0x18b447e844d03aa 0x5a4061806b0332)))) (q (q (q (w 0x1c3c25d86b3117a 0x2f7c16d8a51148e 0x291c13184b11342 0xa7c00382db01aa) (w 0x40c0d281d680d7 0x139432885d1045a 0x92425d891d0d66 0x1d0441b87050926)) (q (w 0x17bc18780f71062 0x237c5288a470e1e 0x1ac257896105b6 0x35414f826306fa) (w 0x1ae0038309000e 0x134c12140d594c2 0xbb4174847300f2 0x28fc06c818680f3))) (q (q (w 0x1bda081c287050a 0x2fcc12486ff022e 0x98e67a87ce83af 0xa7e37b849b0e0d) (w 0x10263a6849b1081 0x11a46748c190975 0x8b432786051222 0x1c3c14f84090492)) (q (w 0x102644783be853f 0x21443848839109a 0xbe4463829f0fa6 0x6940e9830f02de) (w 0x13c25880e10512 0x35452881970332 0xa7e003806b06fa 0x177c29b8d2f0af1)))))) (q (q (q (q (q (w 0x147c28d8321098a 0xdfc0c844518bde 0x35542284473863a 0x74c1a4836908e6) (w 0x36407e80fb034a 0x66c14382850186 0x6a41e784af148a 0x350c17c8a51061e)) (q (w 0x13c035837d053e 0x3540cc8197000e 0x236206cc0070612 0x17bc18780f7059e) (w 0xb6c653819b032e 0x32bc68a806481ef 0x2bfc0c8813503f6 0x65c2f782db01ee))) (q (q (w 0x266465384b108e6 0x21406c8309148a 0x13c03580d514a2 0xba41214007800e) (w 0x252c09c404f85da 0x3f4144406b8562 0x1c9446d871c810b 0x36667b871a81ab)) (q (w 0x5f207bc5b31325 0x35b207dc0b51622 0xa0209cc5810b52 0xeec50b41a990c2) (w 0x16a4399428192a2 0xa042d48882853f 0xeec08b8a18859f 0xd2638b872f0e3a)))) (q (q (q (w 0x8940038437059e 0x20c41318276859f 0x8940038437059e 0x254430e886c84ef) (w 0xa7e1128007053e 0x17bc167c1270ac5 0x13142c886d086d3 0xb241568497066e)) (q (w 0x59a156c19b0a62 0xab4232829f04c6 0xf2425e86b3117a 0x5d40688369076a) (w 0x10dc2588277061e 0x34616d8225000e 0x1c64108861d12a1 0x3446b680790fae))) (q (q (w 0x1c16d82ed05d2 0x3ec18484b1044a 0x3461dd88ca80f3 0x224c35384b9097a) (w 0xeec16788ca81f7 0x1a9c25c84bd076a 0xb6c2f783731126 0x12bc5138309009e)) (q (w 0x1104396421180f2 0x22742b08d7b1b36 0x27a424d83b50776 0x17bc1088c15182e) (w 0x1e42578225000e 0x50420f82868423 0x289c1088309009e 0x1f82027c079095e))))) (q (q (q (q (w 0x110437a40798882 0x12e425d83bd0e26 0x9de17783088423 0x2c043fa404f809e) (w 0x1fac46d836f0f92 0xebc3f48111095e 0x22f44b3895102ce 0x1fca14fc6b30d4e)) (q (w 0xeec4e542ad8b5a 0x1fa2167c5ef076a 0x236c3e44369895e 0x1fec2c583d0879f) (w 0x12f423f84410bd2 0xe84179829f0976 0x894003804f0e3e 0xf3e1e787ea88a3))) (q (q (w 0x1fa408884af164a 0x2562232c95102ce 0x11fc2f485970b26 0x2d443fd447b8972) (w 0x11ec24cc42d0882 0xbc423288930d4e 0x894003804f0e3e 0x1f2448288be88cb)) (q (w 0x1fac0d288db045e 0x30c08884af0512 0x25440b481670fd2 0x9a228ac651117a) (w 0xeec3fb82cf09e6 0x251c1e84571897a 0x15c421684410ff6 0x119460585150d66)))) (q (q (q (w 0x13c38f85d308a2 0xda21e8c225000e 0xda625e87eb086a 0x1c7c1d0849b053e) (w 0xe8a14fc225000e 0x269a1d0c951175a 0xec3e487f5022e 0x11fc15b82df0fee)) (q (w 0x12f425c847b0776 0x224c35386271246 0x1c7c1e8873d0742 0x12640278225000e) (w 0x894003804f0e3e 0xb3c0ea809e8077 0xeec1de87f70e02 0xda204fc5ef076a))) (q (q (w 0xec605809f0936 0xa7c1d088930d4e 0x1c7c1e8873d02ee 0xee1128007009e) (w 0x222a027c70f0979 0x1aca04fc7350882 0x1e438e429f8f2e 0x10dc2578c1680f3)) (q (w 0x12bc69c8836859f 0x3e444243699342 0x121463643a190fe 0x29cc1d1c4bd0972) (w 0x29cc242821087a3 0x89400383d1013e 0x2214249874c87a3 0x844242809e88a3))))))) (q (q (q (q (q (q (w 0x1cd421a883688cb 0xe8e23283a288f7 0x119638b8b650e5d 0x10d441883691451) (w 0xda2232c47b08ca 0x11ee25d83b1081e 0x236a24cc22514c1 0x1694600451593e6)) (q (w 0x16862f78d928ae3 0x12f402783b51b25 0x284c359404f8bde 0x1264570804f0b8b) (w 0x17962168140809f 0x314a027c499009e 0x17e62e785cd083e 0x22f449d8d770c15))) (q (q (w 0x2362308c6b30d52 0x18660278615895e 0x186430ec8e71089 0x2e142c24619809e) (w 0x31c3ad87cb0fc2 0x13340b4816711b6 0x35424285db041e 0x184445e893b0c16)) (q (w 0xf441d186b30d52 0x1c027861908ae 0xb640e082b7044a 0x13e24c8ae10612) (w 0xeec1da85a108a1 0x358a06ac4b9097a 0x22f41e8c1670222 0xbe406a85858d66)))) (q (q (q (w 0x12640cb8199009e 0x373414440d58612 0x31540e984f308ca 0x89400384af01aa) (w 0x343206ac499009e 0x20146cc8841119e 0x66c2f780d51342 0x35624c8197009e)) (q (w 0x13c2cf85e50971 0x1d4a232c49901aa 0x22f449d85d9175a 0x15fc23286b30d52) (w 0x115c2cf84b10bf2 0x126402782b701aa 0x119630a80d58612 0x12ec04f83b513b5))) (q (q (w 0x224c49d86a70972 0xbe22cfc5ef0c4e 0x167c0cb819907a2 0x13c23289a10932) (w 0x1c18482b701aa 0xeec44e43d1844a 0x179625c84bb0b3f 0x11944d083d10b0a)) (q (w 0x13c17c8225000e 0xc2424c81970332 0x16cc41e404f81aa 0x254c41b40d5904a) (w 0x119621a872a87a3 0x16160b3869d16dd 0x55c0ae8407017d 0xec027839a82af))))) (q (q (q (q (w 0x12142e284b88737 0x3432203c7fd0fd6 0x13cc14487f70186 0x11043fd85d103a6) (w 0x1fac2428407085a 0x1ff41cd87e9095e 0x1c01d804f0e3e 0xc2201dc499044a)) (q (w 0x1834385404f85d6 0xc2417c8ae10737 0x101e0cb81990b66 0x12622e2c70f1879) (w 0xc2a203c5d3080e 0xa0443845f985de 0x23642d98435016a 0xa0620389530816))) (q (q (w 0x251c5c884f708a5 0x144c390440781fe 0x142c05782b50afa 0x17c414380e90022) (w 0xa040be84f7947e 0x3b417e803b044a 0x14c464542818816 0x2bc23e460d8a92)) (q (w 0x6dc074850b0c23 0x3a230ac285050e 0xa1c2be81b707c6 0xe45dc4619850a) (w 0x179201cc2890856 0x44423f8165115a 0x28f2316c47d08ea 0xf7430c4663844a)))) (q (q (q (w 0xbe40a5815508ee 0x296c18783090d4a 0x1852333c1970332 0x3b424c86190a22) (w 0x185617e803b0be2 0x31e41248d73061d 0x185441785230cbe 0x20dc3e788310776)) (q (w 0x3b414084990cce 0x223230ac2fd0076 0x5941a388931b2a 0x18b4088847f0632) (w 0x38c23989d308ea 0xf7401c80c301ca 0xbf401d86630c33 0xec24c86670c2a))) (q (q (w 0x197a30ac0ed05fa 0x26f2316c3c50492 0x20c232fc1970332 0x2dbc514882f14b6) (w 0x189c449896f0d4e 0x1f3c092848511b6 0x11a2331c825106e 0x22f4151c2a3113e)) (q (w 0x169c42d46758d66 0x117460b8c228d17 0x211a108c2110746 0x22bc10843a38c16) (w 0xbae175830a8c17 0xc2e32f8ae10c15 0x10742e28c290af9 0x65c142893d085a)))))) (q (q (q (q (q (w 0x30c17e803b0be2 0x182e32f8ae1050e 0xc2a35ecae10cbd 0x1264143860b0186) (w 0x3b417e803b0cc6 0x211a185c6150502 0x1c4a305c7e3024a 0x110460b889d124a)) (q (w 0x1f8230ac0ed013e 0x32aa331c7d90b4e 0x2acc15a46c58332 0x15f43598513117a) (w 0x30c216841d0972 0x22f455946e38be2 0x17940c386b3146e 0x268437185d11a3e))) (q (q (w 0xc240e980e305b2 0x296c53084f70c32 0xa1c0618a3f050a 0x38c072818a8dc7) (w 0x13dc1ee8a528def 0xa1c35285d10afa 0x298414281d31956 0x89418586e3194a)) (q (w 0xc2e07682fd0076 0x2202380c2e70611 0xef438847178776 0x222c50087508e33) (w 0x78c43f47218fc2 0x53c06647478fc6 0x1d561dd8c3c819b 0x66466a47679062)))) (q (q (q (w 0x21c23cac0cd0edf 0xc2c3ca47b38b5a 0x30cc14247958932 0x3340cd81990f8b) (w 0xc2e18584990f2a 0xa43a881170551 0x78c0b547958fc2 0x169c3ec886f1326)) (q (w 0x5a431389230f2a 0xbbc14382250186 0x296c05a8309056e 0xe4a3cac2fd0076) (w 0x14fc546814d08d6 0x17c0c481ff155e 0xc9c158831f0a16 0x30a43ca82db0afa))) (q (q (w 0xec52d82250be2 0x2d406641ff85fa 0x29820ffc30b03fe 0xc9e2f8854f0c32) (w 0x1a9c25c84bd01a2 0x17142fc81691126 0xbf401d82250ece 0x237441e40d18186)) (q (w 0x3b4068446b8e92 0x34618581ff0502 0x220c42281950ea1 0x3460688286832b) (w 0x1094215835708a9 0xc9c13b81948503 0xec1128947086e 0x344220842d05fa))))) (q (q (q (q (w 0x3460ff830b01da 0x17140b485f901f5 0x74c20e85d081f7 0x2984239828508ea) (w 0x224c35384b908fe 0x39407180fb02d2 0xbf401d82250186 0xec1128a3d050e)) (q (w 0x3ee0be80cd05fa 0x174414281d314c1 0x3ec21680cd064f 0x3440ff830b044a) (w 0x3ee60c87d081a3 0x7fe2ac84d90761 0x253a185c76f14c1 0x1f421abc8d50492))) (q (q (w 0x180418444738232 0x4940f188db0c4e 0x180613983088bf3 0x1cbc396862d0de9) (w 0x1cc230cc71d0e6a 0x136c5a7462d8b5a 0x8b21abc24906ae 0x1b3432889670982)) (q (w 0x9245f187678dae 0xd5c21685d109ca 0x1cac52d872f078a 0x34417e803b0dea) (w 0x6940eb822c86af 0x194445e828902ce 0x12f42e286b30186 0x26f20ebc70f1a86)))) (q (q (q (w 0x2cd46a18499032e 0xd5c52d81d7085a 0x1f120ebc2fd0076 0x75c52f8357932e) (w 0xbf401d822514b6 0x171635e8a6083af 0x1caa0ebc22503ae 0x1e5639986f58b4e)) (q (w 0x75e0eb8d4301a2 0x75c32fc65f0931 0x10a4476828883af 0x1c9433384988f8b) (w 0xbf401d86190bf2 0x3440eb872d0e3a 0x1cac31682250b8a 0x75e32f8d4301a2))) (q (q (w 0x75c06880b50f29 0x17e613b81d68b8b 0x75c4a3842d0691 0x1e542e285f901a2) (w 0x16b4395434981a2 0x3441a487310b8b 0xb2c042830e8693 0x21613e8259128e)) (q (w 0xce441a842d1119 0x1a9c1d88be1097a 0x59c31588930d12 0x220c43a81950776) (w 0x75c042834884fb 0x75e65388d6810b 0x3340be844d064d 0x2160428349044a))))))))) (q (q (q (q (q (q (q (q (w 0x13dc3528cd11279 0xa143718949050e 0x894399872b0c5a 0x21406882fd0076) (w 0x28dc09a8194864f 0x1744362867d0a92 0xa1c0e9830f01fa 0x28fc53085f11332)) (q (w 0xbf401d8225050a 0xd260428327148e 0x30cc14480e102f9 0x265c1858a610332) (w 0xc9c1a480cd044a 0xc9e0ec82b48617 0x34606886f50615 0x3421a4c1fb1b81))) (q (q (w 0x212068c30b03ae 0x2102042c0d1186e 0x16cc3a040d193a2 0x148c585430b8e92) (w 0x17e62d3886e89ef 0x222c30cc5a710ed 0x197e2d388708c5b 0xd8402346679106)) (q (w 0x8421b0c0950136 0x75464e46c58d4e 0x1bd61108d148dc7 0x1bea396c4af1971) (w 0x134459f46fb844a 0x1dbe05a876e89a3 0x1aea27dcc7d09f5 0x132c36446bb8992)))) (q (q (q (w 0x1fa62658acc8d93 0x2ac2296c4cb0a59 0x67c2a048259392 0x20a60cf8a028a83) (w 0x3662436c9971865 0x31f43d448a3816a 0x229e63e8d6e8f53 0xeba451c19b1145)) (q (w 0x2bfc1a448b9877a 0x22fe2d386728693 0x93a462c21b10b9 0x8942a7424f8236) (w 0x2346291884e9197 0x15d246ec0cb1439 0x7dc15748df863e 0x24162a6851891c3))) (q (q (w 0x1f6439588dd0e91 0x121425c490d905a 0x24560428148921f 0xca453e492b86fa) (w 0xce455249318636 0x8cc4ca8c02926f 0x1a9406685f1050a 0x24a24a0c92b1896)) (q (w 0x32da275c4eb09d2 0x121441e49298afe 0x175c2bf8cb7109a 0x22624a7c52313a2) (w 0x2c2c5fa88b102e6 0x254e3ec8749109a 0x226438588d51099 0x24444a9816f02e2))))) (q (q (q (q (w 0xc2415b894f0dde 0x21dc4378523061e 0x250435288d90b4e 0x32ca4a7c65f019a) (w 0xb1c5b685d71252 0x22dc3a849298ea2 0x24a437888bd0fc2 0x1f84441887d0a46)) (q (w 0x211245bc8d91116 0x175c242857f196e 0x11da494c52313a2 0x235430a895387ba) (w 0x52c49486ef1222 0x1ccc18482b702aa 0x5c40b788550e26 0xc3c441888b11b2))) (q (q (w 0x3344a7887d116e 0x44a0a5c9410d4a 0x52c625837d010a 0xdf404288548c2b) (w 0x52e30a814b1896 0x30ba30ac0b70c4d 0x122467f48b78912 0x40d848d58c4e)) (q (w 0x60c30786530c7e 0x131c26585048003 0x82c13081c30002 0x239400f82a9045e) (w 0x248c35f864d03c6 0x609286270c56 0x52c00fcd411255 0x341a0c1cc370297)))) (q (q (q (w 0x1a9456c8a931892 0x52c4958c4b019a 0x30c4aa88448387 0x59c0b488db0222) (w 0xeec25e86b3117a 0x3340e185a710d2 0x5240c1866311b2 0x329c44c41c38cce)) (q (w 0x28a44908b6e84c3 0x2a2a263c11b090e 0x1d440b88713024a 0x2154422836f098e) (w 0x2eec33185a710fa 0x1a940c180cd04c2 0x70c49588d91896 0x6a456c88808307))) (q (q (w 0x312414481b30b5a 0x1a94438889d01c2 0x131c0c1830e898f 0x24ac46c8c4b0386) (w 0x28743a4414b8296 0x7e00f814a8307 0x24c2000c00111b5 0x16a0a5c325063e)) (q (w 0x2a9c61641c38366 0x34ca192ccdb0472 0x100c14044c780fe 0xf845a180e30af2) (w 0x1c409781568a0b 0x1b40bb40718326 0x2620abc09d0132 0x300a0a9c09d02a6)))))) (q (q (q (q (q (w 0x183e51b86a519b2 0x4d40968c2713e9 0x18fe45f860f0222 0x18fc44ec5a71131) (w 0x33428282870186 0x3314337463f91b2 0x21c439582bf1a46 0x198c2d388770fe6)) (q (w 0x18fe44e863f003e 0x18fa45fcd1f1b81 0x2b9c6bb463f84b2 0x178423c4921890a) (w 0x1a9403185771a7e 0x178651b82b1056a 0x24a615982e30729 0xb8c09a8a9313b1))) (q (q (w 0x7d415782b505be 0x24a40f783949263 0xe5600885e083df 0x23222f0c5210bd9) (w 0xf0c14645ed8ce2 0x31425e84b90bfa 0x17042f6428d8882 0x91c25e8b4d0d66)) (q (w 0x23222f6c37d0776 0x16fc2e185590c06 0x17b4494c3bb048e 0x197c1be801f0126) (w 0x19fc5c38b308bdb 0x28bc44983c30cd2 0x16242e3494182ca 0x19c437084ed170e)))) (q (q (q (w 0x1acc35586d91286 0x314063828d0be6 0xa36092829d1282 0x120414681d70e55) (w 0x174c41e85150906 0x203c3bb85a50092 0x2dda0ebc5a710b2 0x11fc24f872b12fe)) (q (w 0xf744aa847701c2 0x247c6a2428d90b6 0x1626092845f09db 0x169c146826103ad) (w 0x24c46b814f0cc6 0x34a20ebcc87003e 0x75c31f426183f2 0x216c49841d78bda))) (q (q (w 0x15622e3c12d0b4e 0x28622e0c3070b82 0x23ac04d46ab8222 0x94c385816d068e) (w 0x170c1ee8abb0276 0x1094214814f0b7e 0x10cc44c81c701c2 0x169c1dd86ab085a)) (q (w 0x18fc00f85c70126 0x75c02c80530bda 0x75e1ec85788127 0x19cc1eccccf11b1) (w 0x3702049c0930b4e 0xe343f5414b8296 0x2bc5dc88d8871b 0x127c23b45bf8166))))) (q (q (q (q (w 0x1fd437287ea8b8f 0x24e049865e8bdb 0x65231fc60f0199 0xac403182e513a6) (w 0x18fc46c80cd056a 0x6561ec867c80c7 0x136c48c406380c6 0x1a240ff43d989b2)) (q (w 0xeec46d862b133a 0x21d43d387e1048e 0x7c3fd8063108a 0x245a0ffc0931106) (w 0xdac1bf80290776 0x236406681ff13a6 0x18c44187a7048e 0x654049801f0ff6))) (q (q (w 0x65464380638126 0xae427541ff8126 0x267418285590576 0x247c5678bb88573) (w 0x28a40b186a70186 0x7e443e44db8776 0x118c1b5836f00ca 0x247c5dc806d07a6)) (q (w 0x286c35380c30e26 0x18aa032c4bd145e 0xae644986690572 0x13ae21f8b871985) (w 0x5b421488ef0135 0x1b4275873301c2 0x19a415c82530e26 0x219c40e87871126)))) (q (q (q (w 0x13ae21683bb10ea 0x7c3fd806511b6 0x1d4424084830776 0x18c09284db090e) (w 0x220c0ff87e111b2 0xae2032c093108a 0x1fc46d871304a6 0x136c241848100ca)) (q (w 0x1e1c42283bb024a 0x21d44418867103a 0x7fc3f0801f0ff6 0x18e049806311b2) (w 0x274c1bf86a51775 0x65446c80cd00c6 0x153426340638126 0x121c26d88d880cb))) (q (q (w 0x4b409a8751108a 0x18c08880931106 0x236426d8844832b 0x24c44180630222) (w 0x131e3438c1c83ff 0x1f8445084eb145d 0x16408888cf0776 0x7c3fd819511b2)) (q (w 0x1d4424184811106 0x21140ff8063090e 0x9f406641958126 0x4440498195025e) (w 0x16fc33e419580c6 0x18e0498063032a 0xfac19683fb1899 0x6560618c7a8127))))))) (q (q (q (q (q (q (w 0x11aa0ffc07f177d 0x30c07085a71132 0x183c15882e5050e 0x52a13ec8d9019a) (w 0x9f613e88d9199e 0x16f2049c0931771 0x9e4000446b857e 0x198c2d3886f0ace)) (q (w 0x33413e84db86fa 0x18c52d80631a82 0x85c306427d91ce 0x183c45f433d867a) (w 0x11dc1ee88d889d7 0x15e22dfc27d019a 0x13ac15883e30da6 0x1fcc235887687c7))) (q (q (w 0xf8c235c6630b4e 0x33400f85bf08fe 0x336c1ca43e384fa 0xe5615a8a5b15e6) (w 0x235c2d3828d0fe5 0x3341f18063072a 0x18c6a0801f04fa 0xcdc27a856484fb)) (q (w 0x2274517428d8756 0x30c070828d076a 0xb8c2ef828713b2 0xabc50a86d31806) (w 0x184029805f025a 0x2cc26a83e70296 0x15f42bb877d063e 0x33413e811100c6)))) (q (q (q (w 0x136c473427d8d4a 0x20f213ec27d019a 0xa362d3846b04fe 0x9f60318d4104f9) (w 0x2362059c0b30af9 0x334352827d1776 0x9f452d806284fb 0xe562008a4c84fb)) (q (w 0x1e121d5c3fb066d 0x38c4aa43e386d6 0x75e2c881d689b7 0x57a275c9350025) (w 0xf842be45bf817e 0xf7e07183de8c1b 0x108a307c37b08e9 0xd1a31fc31f0636))) (q (q (w 0x183c504465f86b2 0x1a1e12385548c1f 0x2b222fac1d90be9 0xf6c50446ab8a46) (w 0x19143e046d98662 0xd5421146458dfa 0x218440b833686ab 0x2b605680be8847)) (q (w 0x21a370c1fb0311 0x131c5b746fd8a62 0x21fc5b78846898f 0x22e04587aa8f4f) (w 0x117c068c0d1107d 0x218649d896f0f4e 0x18ca100c2010ac1 0x81426686910396))))) (q (q (q (q (w 0xfc41ea8b1f16fe 0x1ff21eac3030bb2 0x1cf43f587f511ea 0x2a41ea46338fee) (w 0x2266092845e8d23 0x27f234ec89f0d3a 0x1edc4278727096e 0x1efc2da886e9143)) (q (w 0x131e09284c6917f 0xafc53d892713a1 0x214441c884f096e 0x1e5c35048eb8fda) (w 0x213c25b8a7b0f2f 0xeec52b48f59072 0x2c0a48ccb2f0fee 0x1dfc42f83f10a4e))) (q (q (w 0x27446bb85db0396 0x249e15f8b7f163a 0x1fdc4e885230ec5 0xdbc22d8919124e) (w 0x247c359867116de 0x1aa449d86a70de6 0xafc06847638972 0x210437589198fd6)) (q (w 0x1a9c48f8d848dd7 0x2941ea49278972 0x227c44c82bf0552 0x249c3bd87f5024a) (w 0x22f4303891f1276 0x1acc35386a90ce2 0x2102052c6eb0972 0x55418443d59b0a)))) (q (q (q (w 0x17e62fc887c82ab 0x225a375cc3b0be1 0x31ca44bcd130192 0xcb42524927899e) (w 0x12fc22d49418656 0x247c1b781e30a12 0x16d443b44bf8de6 0x253e1cf86ec8a13)) (q (w 0x25663528779094a 0x29a4aec7971131 0x25724afcb1d0c0e 0x25642f78a4d07a6) (w 0x23da4aec94108fe 0xfd436d826b04ca 0x12ec25c85d90772 0x99615f86b30de2))) (q (q (w 0x16d4132867112bd 0x78c44d8241047e 0xe942b0854b06fa 0x1de42528385073e) (w 0x20fc2de86a5107a 0x257441c88031076 0x9962b3847f057e 0x16f6092879716dd)) (q (w 0x11fc13287eb0fea 0xff4202857884cb 0xe944afc4a512bb 0x25b6617866a92c3) (w 0x12944bbc4050b9d 0x15841cf895e930b 0x996132854912c2 0x26124b0c3bd1ad5)))))) (q (q (q (q (q (w 0xe945424985929e 0x5541874991873e 0x9944d3c4a9132b 0x26ae2a4898484cb) (w 0x25624d9c5b50f69 0x1e5c3d349598a96 0x1e5e23f8847024a 0x29341d08b2b0f19)) (q (w 0x226425d83d3076a 0x189c449896f0d4e 0x169c4458b3511b6 0x11fc3cb84fd10ee) (w 0x211c42b89410aa2 0x1b742ec426584ca 0x169c146884c8743 0x1aa4514428d8542))) (q (q (w 0x220c3fd82830f1b 0x99423f828d10aa 0x5c44b0870a851b 0x1c4a3cbc84d061e) (w 0x2154187817112c2 0x12a409287970b4e 0xa3630e847f051a 0x21841548691054d)) (q (w 0x28a435986a90c0e 0x1a3a348ca29120e 0x116c25d87978772 0x19a4337891f1222) (w 0x2dfc0e58b029373 0xfd44dc8b1d163e 0x1494293836f0ec6 0x1e5a292c5db0bb2)))) (q (q (q (w 0x116c25d83ef076e 0x1ba4377891f1222 0x14961b787630a4a 0x149430380a3054d) (w 0xa0c3508627113e 0x1dfc42f83d5024a 0x25b434843d58ace 0x1dec43c87f5024a)) (q (w 0xf4c44c45258ace 0x148c1f48b6e8a4f 0x14943c883d487d3 0xf562dc840b11d6) (w 0xaa2292c47f0a4d 0x17bc28d81d9024a 0x181c48f8525149a 0x1bc437483a50732))) (q (q (w 0x15fc20285d9094a 0x99414683d51282 0xf5614685cf08fe 0x15fc2ec8b610ddd) (w 0x1fdc3f685cf08fe 0xf56132828d07aa 0x129419d83850db5 0x1de426383e907ea)) (q (w 0x11fc35287f5014a 0xeec3f987e50ace 0xfd609287ed0fee 0x131e23f83d30b11) (w 0x7e41a386f7084d 0x146c28b837d1836 0x131c52685ef0076 0x101425283a50732))))) (q (q (q (q (w 0x1fb413287f71282 0x16d43d683f50b9e 0xf5415f82c30fe6 0xa342dc82650816) (w 0xfd66bf862687ab 0x1c32202c0c91a19 0x247c092896116de 0x23d438784bb0d4e)) (q (w 0xf52263c30f02e2 0x15fc48443d5934e 0xafc41c83bb0b9e 0x2104146847f0fd6) (w 0xdf2146c26507aa 0x269c14643d58a9a 0x14965218a7a851b 0xefa293cc1b06f9))) (q (q (w 0xa7c25d469184a6 0x215c3b1c3bb0e1b 0x994442884708fe 0x312c1be4265851a) (w 0x21a23bdc247051b 0x294475468b8d16 0x21541418a40814b 0x234442842838ff6)) (q (w 0x1e5e0fe851a8f23 0xa0c08982a108d5 0x11ae36e8ae88507 0xafc25f86e90741) (w 0x145437587ed109e 0x11aa25fc47f085a 0x12fc3f58839057e 0x11fc20586a5014a)))) (q (q (q (w 0x11ae132842d0ace 0x29a25fc549114d 0xf5213dc2a504f6 0x7643f4851b048e) (w 0x72c107827b0302 0x24ec58e8b7f0bb6 0x1aa426686710c0e 0x12e42258ae90d66)) (q (w 0x2142107c2bf09fa 0x25b458f84bf0ef6 0x20e43f682bf024a 0x1004252839f08fe) (w 0xe941c2820e84f7 0x83e23f842d0732 0x22f410788db0fd5 0x11ac13d84b90d66))) (q (q (w 0x1294216856708fe 0x341a107c2650802 0x269c107427b87ca 0xa961dd8840841f) (w 0xf560b884090e11 0x1872146c0850519 0x11fc22a8d430506 0x10044a084a9085a)) (q (w 0x17242ba428384ca 0x2921f2c55d0d4a 0xdbc34d40a58ace 0xc3415b80d08813) (w 0x12e435481551276 0x12a4263847f1072 0x12941d283e5014a 0x106c4c488910802)))))))) (q (q (q (q (q (q (w 0x102c23f842d0bde 0x296132820f0506 0x12d2068c8db1071 0x2f941dd80cf053e) (w 0x29425f828717be 0x106c20f89891122 0x994216847f041e 0x5565108a7a814b)) (q (w 0x12e435988bd0745 0x215c216847f0542 0x1d42052c0a504ca 0x83e4bf82bd0b4e) (w 0x30c132c28711c5 0x17e214fc69d0507 0xf9630e847f0b7a 0x2e605c80db020d))) (q (q (w 0xf4c21480c30d39 0x83e150820e820f 0x1156298854915a5 0x1872235c32b158d) (w 0x11ac52683d3053e 0x2b44083429f88fe 0x41e298854915f2 0x21121a2c0e50689)) (q (w 0xd14031827d020e 0xa7c471868b158a 0x5241f280a508fe 0x26440eb84a6820f) (w 0x1cac0708264853f 0x83c47185a716ee 0xeec1418162841f 0x339c14f820f1106)))) (q (q (q (w 0x83e052847f04d2 0x11fc22a87630ccd 0x17bc49384a1066e 0x524083820f0946) (w 0x83e30e80a507ca 0x1fb44288be71575 0x2944a3820e84cb 0xa0e06488cc841f)) (q (w 0x253c25386a50ef1 0xa7e052829f0bde 0x179435988bd19d1 0xa7c23f8ca70292) (w 0x83c13b810711c6 0x41e0528947014a 0x524216847f0a29 0x249c4f1420f820e))) (q (q (w 0x83c30e42778a92 0xa7e3528962841f 0x1a9445f8ac30ae9 0x494544845e87cb) (w 0x12fe353891f0943 0xa7e052829f041d 0x1acc45e82a108d1 0x20e423f842d0972)) (q (w 0x91c2254469820e 0x12fe25f84b8898f 0x344313896f0941 0x162c21684bf0b16) (w 0x83c23f80a508d2 0x131c3f84469820e 0x153415b82ef06fa 0x212c49389450846))))) (q (q (q (q (w 0x11a42518ac504ee 0x10041078449053e 0x11fc0528107085a 0x2bd42bb40a59a3e) (w 0x198a107c8e3020f 0x294c1434277814a 0x21e46e88b56853f 0x1f040d582828803)) (q (w 0x2a4414941ab8e5e 0x108e5bf8b808507 0x4b40948189154d 0x10a41e98a9a88d3) (w 0x4a40c444a1884a 0x12fe15782b100be 0x131e1cf854b0dd9 0x1a943bc8959041d))) (q (q (w 0x10b431784a0899b 0x145622d879d0d42 0x29342ba85c90ac9 0x22fc1b7851507a6) (w 0x11fc0478bdf0d4a 0x12941d2839f1282 0x14563528779099a 0x18be2be829f1015)) (q (w 0x1a9426689590a2a 0x16d431787b4899b 0x20f430e84a5098e 0x131e3528779099a) (w 0x21e2266c1290315 0x2d8436145158776 0x1fb449f82648c5f 0x4a40c482ae84cb)))) (q (q (q (w 0x133234dcafd0562 0xdbc28a44cd825a 0x215a28ac3b30762 0x2fa439346c38f22) (w 0x1fb43db8851127e 0x1d8e123822a8ddb 0x238a3bdc29f0af9 0x12a4331869b147e)) (q (w 0x1b4c2bb4791814a 0x1e4410747e58d4a 0x83e35287790fca 0x1bcc3c984dd0811) (w 0x11fc51486a712ce 0x1f8c3ee87db06de 0x6223bcc7d90fa6 0x17d4159479183ea))) (q (q (w 0xfa42ea81110dd2 0x2fc22fac52306de 0xf9448f8bdf0d4e 0xc9c28343e5885a) (w 0x175408886e90de6 0x148c1f2857f07d2 0x22fc5fe836f17ca 0x116c2768be487cb)) (q (w 0xf4c5ef88bf06de 0x1de44a083e5149a 0xf9623f84c7014a 0x141c0ec893d046d) (w 0x175417086e90de6 0xdbc5f285230bea 0x13b62e7857f117e 0x24843f6893f09cd)))))) (q (q (q (q (q (w 0x2f942bf85f5056e 0x10b420d88bf0aea 0xf942f78bfd09da 0x83c05287790d4a) (w 0xf9623f84a9098e 0x1fb2273c6ab0d51 0x19c44888a291a22 0x175415b86f10dde)) (q (w 0x173a276c5230bea 0x13b42bf85750836 0x28f45fe88bf17ca 0x1de423f83e506fa) (w 0x131c35280a5041e 0x5443c882b4841f 0x28f41f2cc1b097e 0x15f453286a50c1a))) (q (q (w 0x12a42638779041e 0xc22107c6a5014a 0x2943bc820f05b2 0xf92107c4c70952) (w 0x20f425489b30c1a 0x1a94052820f0fa2 0x1fac39b883887cb 0x13b6423852308fe)) (q (w 0x20e404284050f69 0x1e642768a470e4a 0x1f4441f884107ca 0x29423f84c7041e) (w 0xe644ab420f8952 0x83c4af83e5874a 0xff41ca44c784ee 0xb742898c02872b)))) (q (q (q (w 0x1eda16ec2b1056a 0x12921fec7c11452 0xa1a199c333066a 0x13b628d81fb0dee) (w 0xb742898151055d 0x41c1d2839909da 0x25042548395094a 0x2bd42bc8a65041e)) (q (w 0x9dc26388e312ba 0xb76052808a820f 0x131e4b7893b0e7d 0x131c325876317c9) (w 0x14740ec8bdd17fa 0x173c1e9857f0ae6 0x28a45ef44c7949a 0x2dfc14c8d208a0f))) (q (q (w 0x24ec2f989130e6e 0x1d5c3dc87ad0ce2 0x31c062831506e2 0x25a420286b30d52) (w 0x2f9406c84b91a1a 0x10b422686ed17fa 0xdc61be847f098e 0x131e52685730b9d)) (q (w 0xe940838a5b06e1 0x129416e83e50732 0xdc61078941072a 0xb64158814d061d) (w 0x12a41b8814d85ba 0x1294589897686e3 0x22441d2808e8beb 0x17bc19989851626))))) (q (q (q (w 0x17d2355c10706e2 0x277c48e45f58666 0x2f745f28bdf048e 0xc543ab8c7e8ddf) (w 0x704265852911e6 0x25a42028295018e 0x217468687371226 0x2f9453b824701b2)) (q (w 0x10b420d86ed17fa 0xdf40ec8bdd0dde 0xf941c7851b000e 0x1aac2fa83a50732) (w 0x41c052847f0116 0xdc42f78333041e 0x2c4a0a6c4a9029a 0x83c08389ab1322))) (w 0x1c18666 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458333921665899053891631),(3,14966702233),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,563003285842878523),(14,786519),(15,136354341593271),(16,138552827887740),(19,62871522074282909435568268),(20,9150639005139001606187),(25,999917328870326415),(27,999917878962176135),(28,999917328870596758),(29,1004403328727646255),(30,31339772772399),(33,11843102460087328178223),(34,35737819283503),(39,12953428125),(45,130853629116555),(49,9150666046528579223649),(50,129204361502859),(51,68726658129949),(52,76171182144862937689718954),(53,981888085410414738),(56,36391551637595043261283717482605068422),(60,9150422813660022513722),(61,873801694353744018),(66,106115153797167),(67,8781713157805590659276),(69,12483739706),(71,132506990665936),(73,73148203422956718444920966),(75,195),(79,9298275989428407902297),(82,1094496220117393467),(83,52174511276858908223245567086349860904),(85,193528878342224),(86,954879131560116373),(89,133605830647955),(90,139104932995265),(91,1032498818955813392054854328346),(92,65289927079803932852248712),(93,12483239994),(94,548890),(102,2031858),(103,14631223386),(104,157244793290811),(106,14631485530),(108,12215058456),(117,10588723865274370416666),(123,102265051078683),(124,1085496717779533997),(125,981886983817895994),(127,139104933011688),(128,166038537101354),(129,106664910069898),(130,12282347693),(131,76171477315278418061484226),(132,8670987650769452613770),(135,118477903405421912725274630),(137,991328),(138,4612231007314721120316),(147,15637864617),(156,9335169511665318731944),(157,119859250954395),(158,107214867234971),(160,136903694672041),(164,2031712),(165,74961592138850270870323334),(166,623995230197816030780431188059),(167,1982585),(169,7674696801314141225096),(170,3579082731499056349243),(171,62871226854311889036468360),(177,436899746758737942),(181,270248416054034454),(188,20267261987),(190,1982678),(193,1288115262180515862),(194,29922832695026112912244742),(195,873790146729820294),(196,873792345753075846),(197,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873793445264703622),(202,999917323769503767),(209,107214464712872),(211,2089335797133173826439968242941962),(212,1080962878159519856),(213,5050914257540483394679276095004714),(215,10846928735012546469894),(216,10847144912192706764806),(218,1071952929924194439),(221,100067236446375),(222,95668787273862),(223,100066833784966),(224,76171292838830481711227074),(225,1071957328373555339),(227,117660630597718),(228,1621361843598065703),(230,517249969260297448407461202620828797698114),(232,11678310537),(235,139104530129109),(238,2170465435547780508135207559380998),(240,1085496717779509393),(243,777516413555760094553181634604),(247,9335079424827686338699),(254,837765199746654346),(255,1085463728873414795),(256,72846562335917168020283558),(262,25942769225122153660684405521167855167062856146970),(263,76171292807305284319633602),(264,106394770402113081545195617),(275,837769592356388891),(286,39549157744366023161490262293113553030),(289,1026921332435419304),(293,16617053857906804223007045228454756369),(295,3579078226249758760989),(300,16644497561),(301,11289920813158069854226),(304,8781708649257690849419),(305,963872585308356635),(306,4868315635840297930531573135573040),(308,16644571200),(311,517249969341432039186687935647780430217282),(312,128150416794022560659816468),(315,9150679556780054995130),(317,100067639132328),(318,9150584960291521372257),(319,1134963187700703323),(320,74961592138866218084008086),(321,55011880739630356099719228),(326,1058467971176259681),(327,9298212975316300472413),(329,12215091228),(331,2629787),(333,41875144472763757057525538908229812372),(335,119861331779767),(337,1288149352678916118),(338,1080983763846643793),(342,12885844032),(348,3200310760734831579685125968665060945470816290),(356,1085496715900305582),(357,1139547611231813799),(358,8744752048584893407279),(359,9150589446846235230297),(366,8966113035201688322230),(373,106114483200145),(378,8781708649255677567146),(384,76473745596113478644940969),(389,14362574876),(396,1121518367436062921),(401,14794739153262386675778),(402,601710798259604168905910796427),(403,12550619179),(407,71032620132100024831377546),(414,76473450479738993235148974),(417,12027736550504451858438),(418,8191327264457543311495),(419,13423403142),(420,5111761503278835008425485397016710),(422,66497856833787026402918545),(425,100617059377302),(426,8191327264458147504329),(427,9298280542513843855540),(429,1121515067826962569),(432,50780788066544879878111366),(436,9298163401634934923350),(441,157244794028188),(443,12175328519691929477130),(446,1425454),(448,119860459298954),(449,15906463915),(454,8043645193034236928064),(457,119857237680263),(458,8191349782456485609666),(461,79171683098711),(464,14020619994981913559100),(465,1288168046524317820),(469,8412692694742863511746),(470,555396320233986056471815510634630354583562),(479,4169428081451716706321),(485,10293733599277256081474),(487,1288149353081815104),(488,16913186940),(490,3914935905303500730248842659455035),(492,472934591091834927),(495,8191340775255217168518),(497,13623672858),(498,1058467422225785007),(499,981902380739747986),(500,37783212016547850265255962),(501,1089990970819895442),(502,8781708649256751546509),(506,86749393237972751969910843),(507,1491059),(510,1585399022444314678),(512,594281949060913034164527915037),(514,508960090381279257),(515,76473745663672971284521112),(516,13356005721448725102683),(520,122610244124758),(529,64475265903537215234865257121279500322),(539,136353804386393),(540,139104530219190),(542,6899861494274374975636),(547,8412692696941886718105),(549,3579082729848245289008),(551,139104530284726),(552,9298239962829606887517),(554,139104396075209),(558,9298140877039728304144),(562,684603224963620951),(564,71938244446040383324119174),(565,121510666248348),(569,981886977240703003),(573,871610742261008936700006309968),(584,123314123386407213708361757),(586,2515266406971510306941989988876316),(587,9335079443522806939842),(588,12282298415),(589,53332421509149),(592,67103352950408151153991754),(596,138553297944732),(597,508966138500882524),(603,119853948862539),(607,873801694353531014),(608,183625354706983),(609,2974049),(610,1982691),(611,616567590183482692965225791682),(614,1022419930287661190),(616,1094502817254269082),(621,73450656243292862095245459),(627,13023964329771623342172),(629,71939498793112198920126603),(630,589330793994190423943250665655),(631,13282196222757367775272),(635,37783101309056311880015901),(636,131957033337000),(637,1117025214712873128),(639,436899747497435195),(642,74962366933644158732271763),(643,193526261227612),(644,16912449591),(645,14161469587),(647,13577312604388260847663),(650,12323506033797920153670),(658,3579082731498519478331),(659,118209782013998),(661,12885426231),(662,307042076882487431396084695084),(663,7383693401798483610300883088785451),(669,1121530462466654360),(672,75264524673627467636293805),(673,9335151511563212128460),(674,1135037413930401964),(675,1135039063399170220),(681,13578388967448719925321),(685,122609975738458),(696,1089970077414260857),(704,9335169500120178032760),(706,58830046847002),(707,114857140422894207132991548),(708,4169401060405856059451),(717,76473598022154291630325941),(718,9150688575525389566132),(719,9150666008039900520529),(720,1121528813333381289),(721,1135043461982617780),(725,133605830926517),(734,58830046847035),(735,4462655056206179551408873255616652),(736,111232981865750740874043440),(738,10201489432),(739,9335052420824926757018),(750,9335174027911947329752),(752,1139544860908814445),(754,12987624852550708895836),(758,104580717454782197068726298),(761,14351864145614343323654),(762,76171514109685724209578178),(763,14499438098204019736582),(764,16644915306),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,16443252917),(769,3023169),(770,3514655),(771,3547451),(772,37783101309053563839332412),(773,1135026965348057115),(774,133605831139475),(775,8634076146574324023435),(776,8191340772507713200275),(777,3481873),(778,710634408741614520581082030106),(779,3186967),(780,16912449657),(781,3449113),(782,16644784218),(784,3416349),(785,15975294731985484988436),(786,1292601820317581404),(790,16913465468),(791,199568944537692),(792,2434136767347830231678982132613144),(793,623994323983066653078063677499),(794,14499591248083033849922),(795,3187015),(796,3186983),(797,1585450693786525776),(798,14647165200672710262850),(799,122060287959235),(801,3350823),(802,111230030661435568656228406),(804,1581117),(806,3481903),(808,3547439),(809,282280554095039643588122443794),(811,36272091640008663909163026),(812,14942313105852063088706),(813,614054529363309102598229131288),(814,3383611),(815,15637995654),(816,1418702609883824188),(817,16644522042),(818,3350845),(819,16644964464),(824,3547457),(825,80273610948710),(826,1589890527712739350),(827,1089951383434608754),(828,1080944184179867760),(829,702641815480746012),(830,1116972981198831736),(831,15052993570294320398402),(832,1053922586415644778),(834,508966136890081328),(835,13577312604388730609711),(836,3481935),(837,2031845),(839,282280555275775397087943393298),(840,4169428081452119449617),(843,157242444439611),(845,7158183480145334214790),(846,414381199000559638),(849,76473745663674069454127261),(850,1917155),(855,13577312604388663763017),(856,8966117539351138853014),(858,3383655),(861,297137347494716228791800496162),(862,1135013221453078673),(863,3416427),(864,3481963),(865,1135039063197065312),(866,124528657696332519165788257),(868,277331515939597768003812868140),(869,1076485117055426698),(872,1139544862318485724),(873,136355885326525),(876,8966171584196203208917),(877,297140974714950986839901093940),(878,16309305461),(879,4612203982417885093917),(880,8670843515787013144710),(881,128103306305670),(882,1558304301049856026),(883,1441187618846343197),(885,16175054894),(890,138554573168781),(891,1022435325195247754),(892,481935743770910742),(893,1080969473349263407),(894,76473450493254742402875596),(896,12953493661),(897,1053945679448490156),(902,436899747497377851),(903,131951059804241),(907,1090003058870198353),(908,1089950282312065105),(912,9298276008122253246514),(916,53332220239952),(918,1094495120471548039),(923,4169450602750603173935),(931,9298212957725321977899),(938,62128917250070),(940,819735405792378934),(942,837749804301860922),(944,864771402066083904),(945,1360149214235320362),(946,4169450593402942357552),(947,1661884892717645871),(948,963869287847886934),(950,981864992377716826),(951,1121529364297031849),(952,80273610948704),(953,2842650),(954,64080595611984007657504902),(957,1094498968896479415),(958,16309305557),(960,5369315354),(962,4966629402),(964,1292583126337929242),(966,228706002673756),(967,626472924476817990714052501698),(968,7158178969948368552070),(970,16644243480),(971,589330793994077818007768629386),(973,8892357580805304238225),(974,3579082731499056414794),(975,4169432588352093814832),(976,8597182656227613229250),(977,13577366650333239771233),(979,104581381609640741120475162),(980,76171514199768713014034604),(985,16107069552),(994,67103352950426298599407766),(1003,837768498281513018),(1029,1121528812863414446),(1030,123617277192009961460531234),(1041,1134987379708313724),(1042,68916963058801972490772634),(1044,75264524673627466696597649),(1045,9664389136),(1070,1026919682631098536),(1072,8458388799046729633384101302468634),(1078,9298280542513843830951),(1094,1094495120471548102),(1095,783705507583754289),(1096,1026942225639678146),(1097,3383583),(1098,2629919),(1099,292766964819116057),(1100,1558296054712647739),(1101,292766964349526058),(1102,136349643382873),(1103,157236270161942),(1104,579421831558026408699181621307),(1105,75264524673617571024830633),(1106,35737886392342),(1108,102261024579611),(1109,3383599),(1110,2892063),(1111,2891798),(1112,1080943082252017745),(1113,8966117539901095993546),(1114,1026940026280878283),(1115,126039482375444899532349466),(1116,183624952004625),(1117,1080992017096827030),(1118,3547423),(1119,15704965226),(1120,100617059221639),(1121,100617059246215),(1122,1067478468093370536),(1123,139104396075240),(1124,1441214007528063023),(1125,131957436268591),(1126,25841342136342),(1127,1499159),(1129,130857723322563),(1130,1292601819713462301),(1131,1753209),(1132,2031830),(1133,19193880635),(1134,1288077326143430681),(1135,134156727894211),(1136,129205234262191),(1137,2031798),(1138,1360145915297792047),(1139,14630723674),(1140,109962371203209),(1142,109413085282471),(1143,14027382918),(1144,1085496714558021771),(1145,26391433527322),(1147,4611978784842518511658),(1148,725165861937872960),(1149,1139543212648366288),(1150,136904768675993),(1151,139104933011666),(1152,9335137999664885547210),(1153,35738154827798),(1154,1062978719843737770),(1155,3121505),(1157,1121530463808848073),(1158,10552501482747172421734),(1159,1585335794821455960),(1160,3514721),(1162,136352395354159),(1163,360328655341477930),(1164,7707909931336695836263705259753531),(1165,626472924476854024459007885506),(1166,508963939007823920),(1167,3383643),(1169,3416379),(1170,12987070839973862924305),(1172,4464621025927891525679),(1173,136352395354286),(1174,122060556427459),(1175,16980418780),(1176,76472970648196654233256075),(1177,7896030713549163741318),(1178,1071952930192605323),(1179,999917878961037335),(1180,15704416362),(1181,3416445),(1182,1121529912374952103),(1184,138553297944777),(1185,14315123807345938333762),(1186,16980418748),(1187,139104933011672),(1188,12953542829),(1189,12617998475),(1190,2892079),(1191,132507124867277),(1192,19193847833),(1193,8966117539901095993498),(1194,8966144560948835467414),(1197,1139543211641249949),(1198,16309264597),(1200,53332488175633),(1201,139104933011682),(1202,292766964349526054),(1203,3383631),(1205,53332220182598),(1207,3416411),(1208,1139547611231748312),(1209,2744607),(1210,19260899398),(1212,6510272592),(1213,539802914745270831757384581259),(1214,1134992872366907451),(1215,837755299443515453),(1216,238056548728879),(1217,133605831172243),(1219,119857237196827),(1221,26391433494550),(1222,1071957328373555342),(1223,282280555164973319511150526504),(1224,132506923540685),(1225,102265051201563),(1226,14832640157),(1227,2040037),(1228,12282175635),(1229,132507124834505),(1230,3481969),(1231,1914091971019407408),(1232,138553096110173),(1233,1071985917487980717),(1234,1135039063399211180),(1236,94905289007684416478355482),(1238,292764765326270502),(1239,770203506942501000),(1240,981884780365078567),(1242,14362869824),(1243,1360145915297783846),(1248,1071985919098314891),(1249,1071985919098216587),(1250,1139544861982597307),(1251,1071960626908471438),(1252,122060489121946),(1255,16309305539),(1257,1094495120404332698),(1258,1090000867967975594),(1259,131957033336999),(1262,7784962898852928225354),(1263,16711876713),(1266,58830046847005),(1267,9335110971468977643707),(1268,58830382391325),(1269,6751918194281941524528),(1270,1121530462063894697),(1271,999917328870744214),(1272,136905573965977),(1276,999919527894032538),(1277,157236001456153),(1279,32989308600346),(1280,68723436568605),(1282,1292566082363932698),(1283,3210003717241516040217),(1285,1441220604597829661),(1286,106115020071065),(1292,53332220182554),(1294,157234122432534),(1295,12765709902292852490266),(1298,136903694917813),(1299,139103590629532),(1300,193521630584924),(1301,194069171617862),(1302,436897547735875654),(1304,136905506873557),(1305,1657386792527921249),(1306,71939757254709658328088714),(1307,129205166882955),(1308,139104932790485),(1309,1134963187700703261),(1311,1499271),(1318,8191327264458147430594),(1320,12953264273),(1321,119861331779735),(1322,9039931532844889342146),(1325,16175161566),(1326,8670969634171383144587),(1327,12282405038),(1328,12282347688),(1329,5369282586),(1330,122609976631479),(1331,136905506963637),(1333,118209782268039),(1334,9187564044322335940742),(1335,1139547611231781084),(1337,194076083617839),(1338,1067415241073893464),(1339,136905506832565),(1341,1558296054712582203),(1342,614085362801592058547415859383),(1344,53332488618058),(1345,53332488568849),(1346,132506990764240),(1347,1085498367852282029),(1349,62127373238289),(1351,5132066196407620016681475903127746),(1353,12282355881),(1356,1360144818738954287),(1359,157784281153592),(1360,292766964886224918),(1361,4169450606598088638534),(1363,8781523973632133652626),(1365,19193618461),(1366,1878069771875745852),(1367,106115422855328),(1370,2343095),(1371,106113342308496),(1373,4169432579004432842800),(1374,1558314196654506013),(1375,76473265980763713637466300),(1378,9335079443521531822237),(1381,73148203422957272563351750),(1385,132507124990153),(1386,1139544311555875029),(1387,8191327264457341984921),(1389,183624683593798),(1390,1139547611030003880),(1391,122407429021691294629068866),(1392,12953297041),(1393,1630361895557636173),(1394,123616834470152191827386402),(1396,4612208489316651565116),(1397,14362787926),(1398,8966104026352293486731),(1399,8670969634721742938251),(1403,1135043461982617789),(1404,76473450479736795956920521),(1405,1139543212648243401),(1407,9298240007917838819515),(1409,2434178864865468816020628893401122),(1410,8412710713539151020189),(1412,2150183021712667094620374800023562),(1414,1139544862318362829),(1415,10589552563342484930620),(1417,9187505488733838868674),(1418,9187505488733100589209),(1419,136905372664009),(1420,9335124487215729164461),(1421,76473302905787504613982402),(1422,1441220604597854264),(1423,1441220604597854256),(1424,139104932921525),(1426,102816485187738),(1427,1135041812513849533),(1428,1139539913106366621),(1429,136905372663977),(1434,136905506881717),(1435,3579082731498653745226),(1436,2343067),(1438,282280554205729115229634494482),(1440,129207314636939),(1441,8966117537701804040339),(1442,1121529913046393045),(1444,626470506071704371203474423965),(1445,1089990971155439762),(1448,139104932790453),(1449,1139547609687883957),(1450,2974031),(1453,1135041812513890484),(1454,1135044011537268916),(1455,12765583798204147130397),(1457,116009685147786),(1462,14020088505352482938909),(1463,1558304301117038618),(1465,1491031),(1466,14020088496554242351149),(1469,15089733922307694616582),(1470,1441220604597829685),(1471,14020966716625669070901),(1472,117269494144196338226946082),(1473,851739018086837868878413094919),(1474,14942272563556993163270),(1475,1441187618846318617),(1476,122105197422654854925770786),(1477,819754099772031030),(1479,1139531114798727325),(1481,914332989407846546),(1482,436899197540065297),(1483,1058449279075868826),(1484,9298276025712023183453),(1485,16242262122),(1486,942176),(1487,1630361895557619754),(1490,8117414157133615882380),(1491,8597119575042276073612),(1493,226505905635416),(1494,19193880605),(1495,175934544551984),(1496,626466576841461225469494444186),(1497,14295900304),(1498,114912589840528),(1499,14564253830),(1500,999917328870326406),(1501,133605831172311),(1502,16616688737389691836617105506075492358),(1503,132502896590990),(1504,1135039063399309484),(1505,9335151499467107565724),(1506,1876088),(1507,193528878473313),(1508,1049460773398061206),(1509,72846451619420630209118346),(1510,134706416558269),(1511,623994324130717185555184304282),(1513,1499175),(1517,16107880560),(1518,12886392896),(1519,1491040),(1520,183625354764368),(1522,16107618416),(1523,79172421288017),(1525,702630267789516861),(1526,14362787943),(1527,1753270),(1528,193521630584920),(1529,1080966175620202523),(1530,1585335794821431325),(1531,292764765796040729),(1532,1085496717980590253),(1533,119861130215514),(1534,16912924796),(1535,183626025934922),(1536,1089970077414260850),(1538,8781677098768579002536),(1540,103366643802285),(1542,132502896591014),(1544,12550774938),(1545,995415378779332754),(1546,9150287705671201398812),(1549,118209782341767),(1551,183625623232592),(1552,8966117537147685855366),(1554,8670987648018593210506),(1555,1135026963334570077),(1556,16175194339),(1557,1139547611231781052),(1559,126039482375445451368792090),(1560,136905574187175),(1562,1067475718978773158),(1563,16980123835),(1564,1080969470195408960),(1566,53332220182550),(1568,1135035757280059467),(1569,8597124086889448800398),(1571,16309371090),(1572,16980123821),(1573,15772401839),(1576,9298280541963954241705),(1579,1080963972637270070),(1580,918845935957803149),(1583,119311374590104),(1584,102265051635847),(1585,12482961466),(1587,18112759891526742782501747786997104674),(1588,14351864159359312551942),(1589,16980123829),(1592,119860794843274),(1595,130857656164570),(1600,12282093703),(1601,4612194984015663169596),(1602,8781523973631126945931),(1604,911224823001686353112420122721),(1605,71939794188743396533059756),(1606,1103480874954039442),(1607,7158160955549590634634),(1608,136904768463029),(1610,1121529913985654965),(1613,981870491076845706),(1617,103366643605651),(1619,14429905049),(1622,15973703895),(1624,124806650757288),(1626,12953542837),(1629,123615100178949695544115210),(1630,8191345281055143190685),(1631,14020647011082119643196),(1633,18777373889419200718953653516160606242),(1635,16711819465),(1636,1071959527396843659),(1637,12282192019),(1638,1058470170803429546),(1639,14429905043),(1640,1094498968829354135),(1641,37783396492990289057349692),(1645,1094495120404078731),(1646,80273610948723),(1647,133050705985670),(1650,14630674522),(1651,119857236893723),(1652,157244793782331),(1653,12483190842),(1654,1982551),(1655,1982519),(1656,12282355847),(1661,98967590600800),(1662,12323478983612450865206),(1664,409860004905345066),(1667,98967590600806),(1668,6862873374452842102831),(1670,62128917282838),(1671,1094495120404390089),(1672,1441214007528095791),(1673,1441187618913443865),(1675,7932973744041330139274),(1676,134702322532448),(1679,1990851),(1683,123315045737123898500644930),(1690,133605830877331),(1694,8892402629446632841386),(1695,1094498968896454802),(1696,16175055023),(1697,12953297049),(1701,4612122917624391098390),(1705,68916815340722098231640220),(1706,94011398602774),(1708,35738154827802),(1709,508942496047513617),(1712,8781469930436605313167),(1715,1139547611231649980),(1723,14020088509750865256508),(1724,76473561128674390548431036),(1725,139104396075216),(1726,157783140196394),(1727,126039482375448200147861563),(1731,1139543211641364653),(1732,130304678666394),(1735,8781713157803979694253),(1736,2744503),(1742,1026937276696379469),(1745,16617195810013112862227187352484405254),(1753,1139531664621789357),(1755,292766964282376209),(1758,1085498366040285353),(1759,1982560),(1760,873798942822842502),(1767,9298239962829606625341),(1770,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x764115894d1451 0x91c23f84c70a3a 0xcce3ee8c4b06fa 0x1acc48e86511531) (w 0x91c199842d096a 0x1f6423f8c4b06fa 0xcce3ee83bb0f92 0x1bdc6678c8f0511)) (q (w 0x19443b1837d03f2 0x146c0ec8a290d66 0xe6419985ef0a2e 0x7043ee85f5074a) (w 0x29423f87c90fa6 0x5341078941020e 0x394370851c8383 0xcce14384c71686))) (q (q (w 0x144c15781510569 0x12a42f883330ef6 0x12941cc83a51282 0x83c083814d12ba) (w 0x28fc6678348820f 0x264408385ef0a36 0x257425283a50732 0x26540a6820f0382)) (q (w 0x53606781078952 0x5461238a731451 0x1fac0a889911081 0xf943cc883908fe) (w 0x1f440a6895d094a 0x214083820f014a 0x20e425283e50f32 0x41c3e8814d12ba)))) (q (q (q (w 0x1fd2052c0a5041e 0x2292083c73d13ca 0xe9428b414d84a6 0x54656a84a70732) (w 0x258a0e0c44f0149 0x24743fb420f9962 0x10b437d82650896 0x1524279855c84cb)) (q (w 0x13945d382648667 0x11340bb833301fe 0xe7c1d38cb10b9e 0xadc2f182df05c6) (w 0x11ac1ca8bc3094e 0xb7423f8c4b06fa 0x238c0e089630b16 0x106c47f41c1814a))) (q (q (w 0x238c0e0858b0b9e 0x2c4c4a341c1814a 0xb6c4e28945074a 0x238c2c582dd0382) (w 0x251435141c1814a 0xb7447181c105ca 0x1b4c03541c1814a 0x9dc352860d0aee)) (q (w 0xb9451f84be80d7 0x29413b806b04cb 0xadc481406b8382 0x21444a5824705b7) (w 0x394031814b0fda 0xdf428282870186 0x257425383e5194e 0x70413b806b14b6))))) (q (q (q (q (w 0x2940e0827704ca 0xe941cc84ec8297 0x7044ae8151094e 0x52c13285ef014a) (w 0x704052806b04ee 0x1ac61b827680d7 0xa7c4a3406b814a 0x704035858b0af2)) (q (w 0x20f2035cd1f014a 0x237a052c74913d2 0x14f419b814b8642 0x5464978a6f0b16) (w 0x1eaa0e0c29f0af5 0x16342e742659a12 0x1d2416387d884ef 0x1f6c4f2873a853f))) (q (q (w 0x4f44e442dd8fa2 0xb7e6568842827b 0x23221a4c1a51315 0x91c01e82470086) (w 0xb7e24382de8087 0xec21b8c2d10bb1 0x57c3a7438f926e 0x10ec21f867e8733)) (q (w 0x236c44a8b1c874b 0xe3e1c78168874f 0x173a1f2c89312ce 0x113e212844b87fe) (w 0x19dc4058a2509d5 0xcdc22780e501c6 0x1f0c40d88651626 0x158c27984f119de)))) (q (q (q (w 0xa1465388e8889f 0x1f0c22783a90132 0x158c278856119de 0x21412387f8889f) (w 0x11ae4298cef0f86 0x14c1848bcd08f1 0x38404c815700ae 0x2f241ff83671596)) (q (w 0x173c3d084f906b2 0x33bc3e1881b0ba2 0x129667787c31526 0x10361f7840d0d1d) (w 0x1b3425d83910aad 0x35a253c3c10d4e 0x8b40b380230142 0x224c45584a982d2))) (q (q (w 0x1a6430b8323094e 0x218c07684430d2a 0x214c6778ced1032 0x5dc04a44bf8b72) (w 0x84c4ef8554812b 0x196414a8299031e 0x1b3425388c91a22 0x1e0c40c88630cd2)) (q (w 0x33bc3e180850ff2 0xf044cf44c790a6 0x1adc4a1866d0392 0x3c402585f3060e) (w 0x59c11580c5018e 0x224c4558169045a 0x16e425f8731098e 0x10b43c1881910c6)))))) (q (q (q (q (q (w 0x33bc3e180850ff2 0x24a444341c990a6 0x1f0c04287f90392 0xf2a0e4c85319de) (w 0xecc25483e5070e 0x224c45589670672 0x38400386690852 0x11042e18731060e)) (q (w 0x10b440c8863110e 0x1fe41128ced1066 0x214c67787c3010a 0xffc6ce8322870f) (w 0x173c21284f10d32 0x38400388fd0886 0xf2e2dc842d01da 0x17442e784f114a9))) (q (q (w 0x165c1018c0087cb 0x20342e785ff1112 0xc1c18282950532 0x1f12254c78310c6) (w 0x22041c3842d1656 0x33b441982250392 0x1e8225fccef0f86 0x12a433f838507ca)) (q (w 0x21940b488930cd2 0x1fe440c88631036 0x1f0c5958853010a 0x30c2e8873119de) (w 0xe1c1e5842d097e 0x20cc11281c91102 0x206467787c319da 0x12fe432881b10c6)))) (q (q (q (w 0x8ac3ef8111064d 0x224c45588db02ce 0xedc24184ba864f 0x1a9c254867f098f) (w 0x12bc42183270cd2 0x2cac1e58731097e 0x1fe40e48881070e 0x206c4328225010a)) (q (w 0x33bc3e1881910c6 0x33b4419842d10a6 0x1a6425484428393 0x206443183230cfe) (w 0xac2193c5b9085a 0x1d3c2a58cf108d2 0x222458f82d10fbe 0xc9c1c283370b2a))) (q (q (w 0xadc2e885cf09e2 0x10b440d8865060a 0x17ca193ccef0f86 0xc8c4a186991706) (w 0x12bc42184c70246 0x5a40b380a11a82 0x19a433788931222 0x1e0c40c8863064e)) (q (w 0xdf4676883310a6 0x5d2193c5b90392 0x87c2b08091194e 0xc3c60089c7009e) (w 0x1fe42e7830904e6 0x33b4419842d064e 0xdf42a58cef0f86 0x2032193c0cd0392))))) (q (q (q (q (w 0x1c5c42943878532 0x129c63385568797 0x224c14a8299133a 0x5a445289030c56) (w 0x3c44ef8aba88d3 0x1e0c40c886308d2 0x22040668853085a 0xf2e19383cb064e)) (q (w 0x28406b80250761 0x224c4b3816902ce 0x185c19183c1094e 0xf2c22186950d32) (w 0x214c677881910c6 0x3342dc888119da 0x31246004025864e 0xc8e30087f881af))) (q (q (w 0x173419180d716b5 0x15440be844909f2 0x2a4c60040d78ff2 0x1f0c042837d1892) (w 0x1f0c1ab885319de 0x173c2a8860119de 0x2a4c06b43238ff2 0x1fe4042837d0646)) (q (w 0x3344298cef0f86 0x5d41e3844e81af 0xa1c6538b13083e 0x300413982e70b9e) (w 0x152c4328231042e 0xa1440d817d061e 0x35c44083090ede 0x334429808506fa)))) (q (q (q (w 0x8c667787c30ff2 0x333c0ba81ff030d 0x6e418782e7194e 0x173c22681748647) (w 0x1aa449d85d90afe 0xb7c1da80910976 0x13c10f874f0ac2 0x8c411c83231802)) (q (w 0x222415b817d050a 0x2d43b78309061e 0x35c440854b019a 0x206c3fc808506fa) (w 0x35e4298cef0f86 0x8c667782870f85 0x173c3a78c8d02b1 0x12ec216847f05be))) (q (q (w 0x1a9c38c817b097a 0x2a9c44981ff00a2 0x3840718169030e 0xbf442982310186) (w 0x6e440d817d01ae 0x33bc3e1854b0472 0xe24125832680a3 0x12f425d833b0876)) (q (w 0x1a2435388b90762 0x5a4398862b1126 0x206443180c301c2 0x214c67787c30f06) (w 0xa1c0be887301ae 0x61c0ff87110e32 0x6e40d9881b10a6 0x14412e8cef0f86))))))) (q (q (q (q (q (q (w 0x33bc3e1817d199e 0x92e20f8d4080a3 0x2ba44a782df0731 0x16644448337057e) (w 0x15fc139859704ea 0x92c2e885cf09e2 0x152c40d817d10ca 0x92e42980d70fbe)) (q (w 0xb7c08b86151439 0xcdc4a7815f0e9e 0x165c13a85991112 0x17442e784f104e6) (w 0xa1c061824b085a 0x7d402a805f0fbe 0x214c4328ccf030e 0x6e42a5881b02fa))) (q (q (w 0x1560288cef0f86 0x30040f58ccf030d 0x6cc0dc805100aa 0x206c67787c302fa) (w 0x156071867680a3 0x8ec02d82891902 0x1f0c0be854b00a2 0x3cc25e405199de)) (q (w 0x53430986a7011a 0x1c64315889304a6 0x214c03f81690e22 0x94c012405f81ae) (w 0x1374571402581ae 0x2b9415c408d95b6 0x1a9c25d808d074a 0x18ac44986bf0d12)))) (q (q (q (w 0x5a41dd843b0c4e 0x214c3c1881910c6 0x974440887301ae 0x1f7c43d8c010eaa) (w 0x8e40fa81f903d6 0x19dc02f805b0366 0x1cc442980e501c6 0x33bc3e1817d01c2)) (q (w 0x23602888810186 0x30c02887551101 0x4d415a40f390a6 0x331c252414d83ea) (w 0x2a4c01284f90e22 0x10b421f843b0ba2 0x17c04685ef01e6 0x39407187310cee))) (q (q (w 0x5f442980c301c2 0x1444408cef0f86 0x1464b98bfe804b 0x33bc3e18025050d) (w 0x1560728054804b 0x17f202fc7190979 0x1342fe408d818a 0x13625d83af1a4e)) (q (w 0xad2079c4af07bd 0x30c45241878262 0x94066424b81ae 0xae66be8168804b) (w 0xb7e67782850f85 0x1e9416f81a51199 0xb7e0ec80c3004a 0xc8e004801101d1))))) (q (q (q (q (w 0x722193cced1065 0x1e94429843f0876 0x9b45c441c9804a 0xf9444040f581ea) (w 0x11e420e837b0eaa 0x2224257812f0b8e 0x123424588430e9e 0x15440d88650902)) (q (w 0x33467787c3064e 0x224c35384b908fe 0x9b642980c302d2 0x63c48182070571) (w 0x81e14a82991712 0x81c12580f50605 0x1e9406b878310c6 0xc9c0708731004a))) (q (q (w 0x18a430d8cef0f86 0x30c0b488930cd2 0x12e41c5826d15be 0x214c40c8863097a) (w 0x30c0b488930d4e 0x222469385d881eb 0x15fc1c283370b2a 0x173c2ff865909e2)) (q (w 0xa5410382ff0ba2 0x2064431881b10ca 0x5a4313893b0f06 0x10ec21f842d0186) (w 0x35c11f824110a6 0x3d40e4846b1102 0x1f0c19380e10e62 0x33401287a519de)))) (q (q (q (w 0x92e1db8852840f 0x92c25d8389075d 0x1a9c315868910a6 0x92e06181691126) (w 0x300429f806f0445 0x17fc406825d1112 0xc0c15b824b074a 0x8fc4408b2b040e)) (q (w 0x10b40e4846b0482 0x224c33480cd01ea 0x154070873102d2 0x1e0c40c8863064e) (w 0x35c4298cef0f86 0xb7c06180250f4a 0x1cc40e4805e80ab 0x214c67787c301c2))) (q (q (w 0x224c35380d7048a 0x1e9402a871102d2 0x9619380c3004a 0x12c01181c51779) (w 0x59c116822b0142 0x99c45e865102d2 0x8c202ac307060a 0x12c2fe4025804a)) (q (w 0x8b411580a10046 0x224c455816902ce 0x12e00387c48047 0x15202fc1cf0d75) (w 0xd6445d40558ce2 0x4464240d78ba2 0x15340fb823881eb 0x11e1b28046838b)))))) (q (q (q (q (q (w 0x25aa0e4c2050bfd 0xadc2f041cf8776 0x19c44ce83050a1e 0x91c25e86b30d5a) (w 0xe741c042078776 0x8c6242845a8447 0xa1c125c0af0569 0xee01d87ec84bb)) (q (w 0x8f2136c4c30811 0xaa211ec013001a 0x172a104c2130412 0x4443c042df8f42) (w 0x11d45d8836b05ff 0xd662788562864f 0x236a1b2c5dd0ac9 0x225a1c5c1250f12))) (q (q (w 0x1fb43db8727130e 0x14c44698abe8733 0x145c1cb8086878f 0x8ee2f7823a8797) (w 0x15e21efc41502c9 0x7b417a43e584e6 0x350c0e342f58bde 0x10761b78a82882b)) (q (w 0x3ec16e4443890a 0x113e6b0823881f7 0x1c0a1e2c3c50975 0x6742a48c290b56) (w 0x11ae32287ac88d3 0x10c621784310cfd 0x11da246c4350979 0x1e02252c4751726)))) (q (q (q (w 0x21e438784a986de 0x130e15b8a9e897f 0x7dc1428b63188d 0x92c33c44ed83ea) (w 0x14161438a3f09da 0x144e07180e50cf1 0xa1c28985af1061 0xad2282c5051102)) (q (w 0x147628281f500b2 0xb8c0b288d51109 0x2104139874d0352 0x30c443c8111025a) (w 0x8e42a682b5029a 0x14140fa86670186 0x147414281b3050e 0x6a628281f5055e))) (q (q (w 0x7d63a18a7b0e75 0x141642081250fb9 0x14760cb853f09f5 0x92114c2470451) (w 0xf4c23145298b5a 0x3444301850e88c7 0xfe01f810a8a1f 0x10a22aec29117ed)) (q (w 0x310c04c4429800e 0x1fc66f457b8dc6 0x16660428dbe8b2f 0xbc07e859702f5) (w 0x8ae37d822a805f 0x165e2f789a50795 0x1c52200c4011081 0x31622d5c8851516))))) (q (q (q (q (w 0x2c5407445c3873a 0xffc1f545cb9626 0x14a40528b9a87ff 0x1fdc6e78304814b) (w 0x224c4ce86690aaa 0x91c3fe45dd8c56 0xffc2e745e1910a 0x29442643ff9696)) (q (w 0x34443f940a58a52 0x5a444985290cd2 0x5a44b983b28bc7 0x17f65f587ec8beb) (w 0x180e3878be710a1 0x184e09a812d1341 0x17bc0fd89c1179d 0x32d40d982428c2b))) (q (q (w 0x16e45e281bd0c2f 0x3a46aa825c8c37 0x186c0e985d1083e 0x30c0d28a3f06fa) (w 0x252430b8007050e 0x186e14285b9178a 0x252430d86171255 0x15dc2b84617850a)) (q (w 0x66c0d084d5099e 0x186c30b894910d2 0x179c2c9814e8337 0x17bc656806a829f) (w 0x53c2ce88d709ab 0x4e20a7c5e70bd6 0x2a4c1218a27095e 0x53c17682ef05d2)))) (q (q (q (w 0xba454982428273 0x4e418484d305da 0xc2454985808273 0x22b45fa41398272) (w 0x20d439982cf11ba 0x1c4c5288845095e 0x53e249811712c2 0xb3c1de80cb1879)) (q (w 0x5c40b787130e66 0x20d40a78751061e 0x25820a7c845095e 0xc3c0b88713024a) (w 0x66c3f0814f090a 0x2582174c1391116 0xba43a8811b090a 0x1f8409c888b029e))) (q (q (w 0x195a177c7130336 0x2ba405483f10ad6 0x93e1638485049e 0x103461786a9098d) (w 0x219c05486df110e 0xfc608d82c7090a 0x1a7435080ef0c45 0x93c21f83f116be)) (q (w 0xbbc0b987210e66 0x46c163848504f2 0x222c0a782e90ea2 0xc3c0cd87e10272) (w 0x2a4c34582428237 0x1acc45e8696829f 0x96408d889d0972 0x2e5438a424f86fa)))))))) (q (q (q (q (q (q (q (w 0xc3c5068171013e 0x115c12784851342 0x93e1be8139029e 0x53e1be8701029d) (w 0x66c14380c30545 0x1acc45e8457029e 0x93c3f184850972 0x53e0cd837d0272)) (q (w 0x93c0a7825900f1 0x2ec08d414f8336 0x21da05dc19b06fa 0x16ec2b085210baa) (w 0x1a9c25d84b9076a 0x236c31388931276 0x1caa127c5a70bde 0x12e422088b102e6))) (q (q (w 0x236c44986a70976 0x4e408d824f0b4e 0x5bc44986c4849f 0x12144d083a305d6) (w 0x115c09c819b049e 0xdf40a780bb061e 0x169c2ad88d68177 0x1c3a0a7c11b0273)) (q (w 0x53a127c3b50ac2 0x22120a7c2250176 0x176412cc4bb0776 0x16cc51d830a85d3) (w 0xba46138369095e 0x12f2177cc310afe 0x17bc2b083b508f6 0x189c49d82ef043e)))) (q (q (q (w 0x224c353862b0d12 0x8dc62482b7009e 0x53c2f78309042e 0x12bc2d9826285df) (w 0x1f645d681670fa2 0xc2a131c04f1556 0x98c39d8ce9095e 0x98e177819b009e)) (q (w 0x5d45f08ca7104d 0x1042048c3b50122 0x161c4d082ef8b66 0x24ec34480910ac2) (w 0x213455586270c56 0x87c4e388570e8a 0x13c1878285056e 0x1f4c2f783091892))) (q (q (w 0x2e7a048c19b04c6 0x5221d1c6270d7e 0x2132048c2630122 0xbbc41c426385de) (w 0x1c0467d42ef877e 0x1dc404885ef0386 0x38c07080e502ea 0x36fa0bac2630962)) (q (w 0x8e403f8b6307ca 0x189c49182a903b2 0x1d1415b8117143a 0x5d40b88309050a) (w 0x33ec0cd87d30bde 0xa1c06180911526 0x53e0a78175861e 0x1a9c08d843317e9))))) (q (q (q (q (w 0x20b42498893161e 0x1f6443b87490306 0x14a20c1c1750336 0x3f422983fb07ca) (w 0x324461885cf09e2 0xa1c061818311b2 0xa1417382b718d6 0x334a0c1c30904e6)) (q (w 0x2ec4238843059e 0xda41f285cf0236 0x12bc210841f01c2 0xb9c13981830816) (w 0x8946358309056e 0x2ee187828702ea 0x24408dc9970485 0x2460a78a930176))) (q (q (w 0x2144426824905dd 0x228c04287d30e12 0xa1c07480190177 0x2b84003837d0bde) (w 0xbe42dc8bc50486 0x53e18480910336 0x2b840a7800f0175 0xdf42f7830905f2)) (q (w 0x2f1412180910336 0xbbc38440bb8b72 0x21444268ae1111e 0xc2404282f90fa6) (w 0x2441be841f1656 0x2ec2dc8bc50486 0x166205dc2870336 0x2d40a7c2850596)))) (q (q (q (w 0x2ee048837d0176 0x2ee05d80910209 0x5d6048837d122a 0x5d20c1c0851a31) (w 0xdf20e1c09114be 0x60e0ba80910306 0x90e44284010e99 0x224c08c83df1579)) (q (w 0xb9e3348263923e 0x176c10a83f91605 0x51c0a2837116fe 0x464131861f0dd2) (w 0xc140e5877710b2 0x16cc2d782d11416 0xb9c3f984890b52 0x142c69f41458b66))) (q (q (w 0x133418541478afa 0x33b40a3840b147e 0x23341be42158816 0xa1c27680c304c7) (w 0xad40ec8285034a 0x115c6768b73042a 0x70459a4145828a 0x5143ec41c18b1e)) (q (w 0x6c42642158b66 0x16cc06a88770b66 0x2144447898a85a3 0x22642b58d7685cf) (w 0x248c4b7893b054e 0x121446d81250c4e 0x92c10b8ca285df 0x6240c589ce86d3)))))) (q (q (q (q (q (w 0xefe1578ca306e3 0x2c41b486cb0af9 0xda614380110496 0x35e21efc54b0ac5) (w 0xf7a1f8c32d0b2a 0x2c4c1a243df89e6 0x6dc1424345866e 0x100626988c487f3)) (q (w 0x22ca130c54d04c1 0x162c2ba440d895e 0x10ce2a584688823 0x3d2079c00b01e5) (w 0x152469e40f5802a 0xefe4a583be88d3 0x2a1a19ac33507e1 0x18fc52643f18a92))) (q (q (w 0x122631f87a088f7 0x8f21cac32d0729 0x604584423d8346 0x1c60ce807089a7) (w 0x802192c0150649 0x228441c42018a96 0xc9e24b83268ab7 0x9f219ac3290669)) (q (w 0x65c451427d8b72 0xca619483948ad7 0xc921cac5490df9 0x9146ac43258022) (w 0x14602881688ae3 0xd2200fc1c3003d 0xd2614382850186 0x17bc1978c770025)))) (q (q (q (w 0x11ce6738472865f 0x1caa08dc11b003d 0xb5408d45818b66 0xda42f842d58612) (w 0x7c0a7837c8b0f 0x31ac176811b1526 0xf5417c414f8612 0xc3c3b885870fa6)) (q (w 0x6dc43680bb0612 0x7c0828a610332 0xdf4042884d10a2 0x144430840bb829e) (w 0x260c2f882870d4a 0x6dc43687710a16 0x30c40a781830332 0x2ec41c8a61003e))) (q (q (w 0x2ee142837d010a 0x1d7433d83bb09ed 0x1dc441186790d02 0x46c02789491a6a) (w 0x6cc0a7801f192a 0x2ec35282850372 0xbe6667817c8307 0x53c0c1860110d9)) (q (w 0x312c142801f1862 0xd2205dc0bb0122 0x2144625837d111e 0x12dc09287808307) (w 0x213c5dd83d59072 0x209c29481830d4a 0x1f4c4268be70b66 0x127455b418390a2))))) (q (q (q (q (w 0xc6430780e1066e 0x2f141ee8b451772 0x54004801f0b72 0x1d22288c6a50176) (w 0x14a443b84f70e02 0x1c3c00f851106ae 0x24ca2c3c14f0306 0x46c18781b302de)) (q (w 0x1d24027817d192a 0x2400f887709ee 0x2141be80bb0022 0x3a41434595829e) (w 0x20dc27b8741082a 0x242c385950b66 0x60c38780bb0022 0x14442944415829e))) (q (q (w 0x105443785b3105e 0x60c042837d1896 0x13943d18846882b 0x10b414785d106de) (w 0x26743538bf1078a 0x30c0b4862b1126 0xa346c88bff050e 0x53c0c1801f082a)) (q (w 0x141414684be878b 0x10561e281831082 0x2f6c294828d0a21 0x60c1e28871082a) (w 0x16cc2888704878b 0xdf4625870b0a52 0x352a20ac183010a 0x105438384bf919e)))) (q (q (q (w 0x60c38783c50e2a 0xdbc3e843c5829e 0xa342888bff0fb6 0x16cc3e785291b22) (w 0xf143ec87dd0306 0x173c20f83228307 0x2440038601050e 0x2ec00f818302ea)) (q (w 0x21446782e68123 0x5d614281a506fa 0x60e4a481b305a9 0x246048828502ea) (w 0x4d431388b71071 0x30c51b81690222 0x21b42f882870a9e 0x66415b88570e8a))) (q (q (w 0xdf40de8309010a 0xa1405d8009029e 0x7c18781710336 0x21614281830122) (w 0x22d4229840d12f5 0x11c04c835d1122 0x8cc037857b0ba2 0xd5c275811b0b1a)) (q (w 0x2f1461881b304e6 0x54004814f0b72 0xc2405d807f010a 0x7c187817302e2) (w 0x6f2023c2850122 0x21402382850d7a 0x2ec004814f0122 0x331c2a28564808f))))))) (q (q (q (q (q (q (w 0x7c02380b50656 0x21652d804680df 0x1bc3528cd108a5 0x3f45308b5d032e) (w 0x17342e88c910806 0x2d4143803514da 0x7c1878309008e 0xa140e18085044a)) (q (w 0x1d242498960803f 0x1be43b89930e16 0x11c0e1801f0dd5 0x11e1688c62803f) (w 0x2132042c4af02f9 0x71c048c5b30e52 0x146c35285750836 0x85c0cf801f116a))) (q (q (w 0x157c2e4842d076a 0x87c2a585611a82 0x2ec1fd85788177 0x87c2a5855f0b92) (w 0x1e6c04140bb820a 0xc7c62340fd8032 0x3f46e0831d0a36 0x6e42e7858d0a96)) (q (w 0x46e532857c81fb 0x103c4ba414f9a82 0xa1c06181690122 0x23c4352814f038e) (w 0x67c00f80bb01fa 0xed410b8bbf181a 0x87c082854b0ac2 0x62c5b1857c8123)))) (q (q (q (w 0x24412e82871992 0x85c60681b90a96 0xbe466f4091820a 0x2fc0ac80a48177) (w 0xbc0be8bb3194e 0x440ff80f51122 0x67400f80bb002a 0x30340dc821d033e)) (q (w 0x15842628905050e 0x4145df80910a96 0x292017c217043e 0x173c5d98b2705e6) (w 0x2442628905005e 0x85c10f854b0ac2 0x1fc05d402f820a 0x2efc60681b9005e))) (q (q (w 0xbe0828091042e 0x41404880851a81 0xe34083402f805e 0xe82042c7eb0fda) (w 0x25bc49d87a70d4a 0x25f46738ce90c4e 0x1b6c2ec409185ba 0x10ec50082c704aa)) (q (w 0x1d0c3da83b70882 0x2961a788030e4a 0x35fc16385850e95 0x1e9c25d84b9014a) (w 0x156c4b7893b0d4e 0x33a400f86271126 0x339c4d08567010a 0x268404880a585ba))))) (q (q (q (q (w 0x1584638851a8123 0x2ee29a81ed11e2 0x236a07ac77308bd 0x309207ec2bf07ea) (w 0x151c04341078c2a 0x5664e18238829f 0x5ce29983cb0ac1 0x1ed20baca9306f9)) (q (w 0x1e9a0c1c7250192 0x14c0b0419b8c16 0x56a09dc13f0276 0x12bc05241618536) (w 0x172421340a585fa 0xb840af419d8aea 0xb8c6d9407580ea 0x87609286e48387))) (q (q (w 0x1f7439d811907d1 0x8ce3e887e30fb6 0x1bec13285dd19d1 0x270c0ab80bf02be) (w 0x42400886151382 0x87c20082210612 0x331c1b380870a42 0x17bc0cb84f90656)) (q (w 0x9561be800709ca 0x23cc0d5891d130d 0xfb403e42658df6 0x9945d389af0b86) (w 0x7540ec84e502ee 0x1d0c141875280fb 0x4640c18d0c84cb 0x28a442b4273930e)))) (q (q (q (w 0x1a9c11789b1185e 0x189c31588930c9a 0x6ac132827302ce 0x268403e8309056e) (w 0x7642cb837d000e 0xcbc0ea85ef00d2 0x12bc26a877d04aa 0x259c4ce8c8880fb)) (q (w 0x17bc51486a70d5a 0x9ce5ef81ab04cb 0xa0e03b86f5010d 0x1c3c22e8249122d) (w 0x60c24285e0851b 0xa345708051122e 0x11644d8428d8776 0x194445e822f02ce))) (q (q (w 0x145c2908a330dae 0x6ac139828d06d6 0x7640ea807d17be 0xdf412a8069065e) (w 0x135425785ef000e 0x60a03ec4e50efa 0x22f40b3816908b2 0x145c2908a330dae)) (q (w 0x121430541ab86d6 0x6ac02887810306 0x60e5f28bdf0776 0x60c5ef826517c9) (w 0x113a0c1c4af0bde 0x60a0d5c32f03da 0x6aa0c1c4af020e 0x183406041ab8bde)))))) (q (q (q (q (q (w 0xafc0928d5a84ab 0x214447c87d30e12 0x9ce0b6883910ae 0x21dc3f186910ff9) (w 0x1174067828d890a 0x3f43fb426584ca 0xa6e44288410fba 0x5b40b7827304ca)) (q (w 0x345c085810d04aa 0x41c68f877d0306 0x754034805b095e 0x1f40d5819703a6) (w 0x17bc25784e50b92 0xe7428b405b8aee 0x2f9203ec5ef0752 0x106c2be41838776))) (q (q (w 0x2c4c2e841ab8ba2 0x238c02d81aa84cb 0x7c41fc885c80b7 0x185457f81090312) (w 0x182a168c5ef18ee 0x192c479893b0baa 0x5dc04d822b0df6 0x27044e1815f1342)) (q (w 0x7f417b807d0a42 0x17bc2cb814f1916 0x2fc00f837d09aa 0x16c30682d1000e) (w 0x1f60ec84af0efa 0x23cc4b7847303e9 0x9c11586fb0c96 0xdac4d081770656)))) (q (q (q (w 0x4fc0af83cb010e 0x7cc10c821b146a 0x76403e8197042e 0x7c1be84d50bde) (w 0x18341688007017e 0x1f6257877d00b6 0x26e4c387370a09 0x26c0b386250b55)) (q (w 0x57c4d0817706c2 0xdac02b8521043e 0x65c00489c11386 0x1a4084851f0a32) (w 0x2fc01d82d100fa 0x12bc2f7800706fa 0x7c306877d09aa 0x96442b406980b6))) (q (q (w 0x224c49d86a70baa 0x4e4422407d8c4e 0x6240d98a6a8137 0x234c0f681f9065e) (w 0x17bc03e85210a32 0x16c3068373095e 0x4e62578069020e 0x4e20a7c9c1027d)) (q (w 0xbda09cc4af1342 0xa0c0af418985ea 0x2fc09c816102f6 0x18340a7877d09aa) (w 0x12bc08381890bde 0x41e02d801f00d2 0xcbc0f681590211 0x1a408380e106a6))))) (q (q (q (q (w 0x1b7425785ef00b6 0x13d44cd85d080b7 0x347c2bb83370b46 0x21c29a832f0efa) (w 0x12bc02d8c7702e6 0xa6c428405b8bde 0x21e02c813e80d3 0x1f8c43f836f0715)) (q (w 0x7ac09f4107908e 0x4264e3823902be 0x1db43b080fd0eb9 0x4e603f87711046) (w 0x4fe2f789c71811 0x339c319897d10c1 0x268425d82330d52 0x2fc5ef81090e1e))) (q (q (w 0x2644e3830909aa 0xd7c2f7844f0432 0xf4c20d85d113ae 0x15fc2d1800b0afa) (w 0x6ec257813f0aee 0xac018877d00b6 0x4260cb811b037e 0x247c4ce87a30335)) (q (w 0x2f9445f86a70d5a 0x1e8c284414f8976 0x1ab44ce8be508d6 0x200c41d863082b3) (w 0xa6c083828d091e 0xa3c0ac84bd07e6 0x9cc387814f08ba 0x3b401f810d04aa)))) (q (q (q (w 0x113c10c80990212 0xc2427285b90816 0xd7c1a585ef138e 0xf4c20d85d113ae) (w 0x4fc2bb85a30afa 0xac01884af006a 0x46c0cb81bb037e 0x33a015c77d00b6)) (q (w 0xd645f8dd5083a 0x41c01fc485019d 0xf543e94035806a 0x15041da8035109e) (w 0x168c1e9802b1052 0xc409f85770afa 0x17bc0dd81bf001e 0x46c257805b0efa))) (q (q (w 0x20a401a402b832e 0x2ff2018cbdf0bde 0x2f7c018814f007e 0x168c68f805b095e) (w 0x13943be811b0aee 0xc41e9857c8063 0xd605980868063 0x24ec35382e90d85)) (q (w 0xdcc313889300fa 0x2684119863312fa 0x157c1da803080fb 0x2440038c350402) (w 0x16c25785ef00fa 0x1f62bb857f0056 0x1c11b82170611 0x268403e80a50bde))))))))) (q (q (q (q (q (q (q (q (w 0x1f6015805b095e 0x44041404f809e 0x5ec0b080bf0016 0x20430681388107) (w 0x1c3c1394081895e 0x23f401883b50402 0x8dc10b821902ba 0x8ec01a80810106)) (q (w 0x16c26a84af0bde 0x1df42bb85a30056 0x2fa015c04f00fa 0x93c01840358c1a) (w 0x4ec20d821f0ba2 0x2f7c0b080b30afa 0x135425785ef02f6 0x1f408d85770b46))) (q (q (w 0xac0038035009e 0xc40d5402b8efa 0x20a45ef8be50776 0x347c2bb85a30056) (w 0xae08d877d0bde 0xc60bd807502ed 0xc2027ccfd0f69 0xd401584d51292)) (q (w 0x344c02740318efa 0x1a9c3388967010a 0xe6425d80d90d66 0x15841dd8242809f) (w 0xadc1cc804f076a 0x10f44d08aaf0562 0x16c2f78d890062 0xd4015811b095e)))) (q (q (q (w 0xdbc06740318efa 0xd62578781117e 0x672027cc41108d 0xc7c18d856301ce) (w 0x238c6ea8829001e 0x17bc1de83bb17ca 0xd45ef83b50c1a 0x16c3be80310222)) (q (w 0x7a422740318236 0x65c0158031000e 0x28a2015c11b0bde 0x22fc067848509ce) (w 0x2f7c2578be517fa 0x17bc628827a8063 0x15dc2bf85a30062 0x1df402d811b0056))) (q (q (w 0xc6092809a8057 0x17bc19b879b1b79 0x1c0708352806b 0xac08d843880b7) (w 0x1d60b983948057 0x155c5c384c71985 0x224c4ce86690d4e 0x146a03ec3bb0c56)) (q (w 0x20611080530446 0x1e02041c6a50055 0x5dc1cc80270e1e 0x168c213844d050e) (w 0xcac1988579068e 0xe0464d83e10ac2 0xdac030818b18e2 0xb8410f89a30726))))) (q (q (q (q (w 0xabc04082b705ae 0x70c25785ef03e2 0x32c4608811109aa 0x9e01586a50056) (w 0x375416382eb0525 0x7c2428961185e 0x236c3138bfd024a 0x33c00f8bdf0116)) (q (w 0xac65884af003e 0x14e43524081804e 0x135404082ed0bd6 0x29ba040c02b1962) (w 0xd32042cd67043e 0x1c9a043c11102da 0x2d541d740918aba 0x3246a540998a06))) (q (q (w 0x22c07e8bdc814b 0x12bc5ef8bfd019e 0x238a059c081004e 0xac65884d5010a) (w 0x2140a440b38166 0x1d24243815481cf 0x1a9458c8b2906d6 0x39c2f784410b4e)) (q (w 0x14742cf40ed89aa 0x1d4424381550a4a 0x1a9458c8b2906d6 0x39c04285ef01da) (w 0x1354042866309aa 0x135404284af0136 0x26e26a80850f2a 0x1c9438e80fd0e69)))) (q (q (q (w 0xa6a073c7270e3e 0xdf424280bb1452 0x17bc01d87ed0ffa 0x10ec296807c81db) (w 0x1a9c5f88a29087e 0x2e24116407d9126 0x10fc21d84e10cb2 0xdf41da84bd0762)) (q (w 0x1a405d8535150a 0x1e2c435887700fa 0x13f410184c701fa 0x1a243268125017a) (w 0x19a45c386a70c56 0x134a034c8db1126 0x1bdc0248a61044a 0xa1c154807d8396))) (q (q (w 0x215c15f8b1f074e 0x3b45c380691092 0x224c49186690d4e 0x13f410188db0c4e) (w 0x12bc04d86a501ce 0x1f72034c1250bde 0x12ec51483b501f2 0x59c6d18054817b)) (q (w 0x3b645e8169018e 0x63c26c82510ab1 0x59c0638b850762 0x2ec3ee83bb02d2) (w 0x24ec5bf80ed06fa 0x19c445e8967133a 0x1acc35386ad0d52 0x1f243ec8485017a)))))) (q (q (q (q (q (w 0x1d6c3e587d50fc6 0x39c10180690fa6 0x17bc257809b0d4a 0x2e1c03e8b1e80d3) (w 0x19a414382a9163a 0x59c31388931246 0x20ec35284fd0406 0xeb203ec2bf095e)) (q (w 0x2c3c2ff848f0916 0x2c745c38b1f0396 0x18ac44986890cd2 0x31c0b440bd857e) (w 0x2c7c0e5818f0bf6 0x79a076c203163a 0x2e04323865504b6 0x5a406385f30bf6))) (q (q (w 0x259207cc4fd0406 0x195412d81e7034e 0x5a406385fb0c8e 0x3b4334865d01f2) (w 0x3b615f84fd0406 0x2fc4026c43f0099 0x200c3b58841054a 0x13425e40f99076)) (q (w 0x3e429a8561076a 0x19a433789671222 0x5a406380ed170e 0x1f408e8121017a) (w 0x1fac473883d108a 0x200c41d88470fa2 0x159c03488390ed6 0x39c27e82790406)))) (q (q (q (w 0x17bc257809b0d4a 0x9c04080b3194e 0xa2a013c02b1962 0x9c01581b30dee) (w 0x1a62f781b4809b 0x8dc2868a6f11c5 0xac02684d50bde 0x3fc471407d80ca)) (q (w 0x194026807d03a6 0x1a9c283407d804e 0xbec47083731126 0x133415a40819342) (w 0x3243d6409b83ee 0x33c06c80fd1a96 0x12bc0c1808b17fa 0x2e403b84468167))) (q (q (w 0x2cc020816d174a 0x20404d82f717be 0x65c26784d5095e 0xc840348191009a) (w 0x1f401380650056 0x106032804d17ca 0x78401a8a3111c5 0xc8402684cf0082)) (q (w 0xd601380650056 0x29bc51889ed1635 0x133c19084d50b16 0x238c020c0270056) (w 0x19c45d78b96809b 0x2584359808b0222 0x94c242892501fa 0x33c5f28dd517be))))) (q (q (q (q (w 0x12bc0268bdd17fa 0xd60138a93006a 0x1a60138a9311c5 0x17bc27980410f51) (w 0x9c0cb802b0642 0xd601a806900fb 0x1334034c1b714d5 0xbec17b850d056a)) (q (w 0x17bc09388c70abe 0x20601381970056 0x26e16780fd013d 0x198c04d80311431) (w 0x157c28682af0292 0xc601d85ef118e 0x224c353809b0979 0xc2059c1690cc6))) (q (q (w 0x12bc4718081024e 0x1c1be802b004e 0x992018c07d006a 0x1f627983330a66) (w 0x169c47380fd10ed 0x198c04d84b91732 0x30c0b488930d4e 0x74c15782890292)) (q (w 0x17bc28685630102 0xec6bd8007095e 0xed403e803506fa 0xc8426780270062) (w 0x13cc471407d8056 0xc41da808f00fa 0x9944714081804e 0x23c299807d0102)))) (q (q (q (w 0x133c1908031076a 0x91c5f240318056 0xfc39b407d97ba 0x157439a403f97ca) (w 0x2443db40818f8e 0x15435983fc811f 0x1ed43d78757090a 0x23c01f84cb008a)) (q (w 0x12bc5ee807d0102 0xd4003837d009a 0x91c1a4403f8062 0xfc018803b0cce) (w 0x106020803506fa 0xa1c142841f1279 0x199a022c027032e 0xec0a480b30776))) (q (q (w 0x7ec030851a8077 0xcc42a3803b146e 0x108437b85790b46 0x1040cb85ef0186) (w 0x9c01a837d000e 0xac018803f008a 0xc6041803f050e 0xc842f7856b11c5)) (q (w 0xc400f80270056 0xc400f804c804f 0x15e2015c02b0d4a 0x35dc2bf85cf0836) (w 0x1aa449d8309056e 0x9c4718be51452 0x9e2428031003e 0x2ff201ac01f019d))))))) (q (q (q (q (q (q (w 0x7c2578035004e 0x7c5ef802b0062 0x106c59a40278062 0xae013858f0af2) (w 0xac47140318292 0xd609d815a8057 0x2e642d3827f11cd 0xfe532802a8077)) (q (w 0x5ec10880350ce9 0x27c08c80b6806b 0x12e460a82cf00f2 0xa8c31388930d4e) (w 0xb1436440419342 0x1be42ea831707de 0x154422f8d77098e 0xd3c1678079013e))) (q (q (w 0x25bc0b184b90bca 0x224c35386271276 0x57c088803b02ca 0x1bdc01a804100da) (w 0x333c143807b0186 0x15fc13a85931a3e 0xf942bc8a770afa 0xac00f8ca7007e)) (q (w 0x12bc26a80270062 0x2baa015cd41004f 0x2bb2018c1c7003e 0x268c615403586fe) (w 0xeec3ee403b8a72 0x10612f85fe807f 0x11dc057818b0af9 0xf7401b837f084a)))) (q (q (q (w 0x15e201bc027081a 0x1162c9814b0756 0x5c0d1877d0ee9 0x114009800d1962) (w 0x12f41dc8d26801b 0x1bdc47140138972 0x111c58984030502 0x2eec352803706f2)) (q (w 0x103423b857900c2 0xf74257881110b6 0x17642bf8578808b 0x24ec1ee804508fe) (w 0x194c00284d2808b 0x1361a7820c800b 0xc2036c5ad1021 0x89c3da40798b66))) (q (q (w 0x12ec02684b880f7 0x19a435383050606 0xaf431388930c42 0x1f64e9806a809b) (w 0x2e00580271841 0xaa2040c0270be1 0x259c60f40838cc2 0x2ed41cf84748123)) (q (w 0x26e68783dd079a 0x227a023c0470061 0x1e5a04fcb1d112a 0x23b421440b39346) (w 0x2e629184aa816f 0x2062d880810049 0x3aa015c02b0049 0xc6458240bd857e))))) (q (q (q (q (w 0xf74408885b004e 0xcb457c84ac81cf 0x15f4352847b0656 0x3ae07383dd004e) (w 0x11614f80450d51 0x1e3c42688770972 0xa8407380eb085a 0x238c2da881110b6)) (q (w 0x9e42db8aeb08fe 0x2bac03585b1004a 0x9e42d880250b6e 0x2cac59a8d0681cf) (w 0x9e447185b1004a 0xdbc3ce40eb8b6a 0xf4c1ee80cf090a 0x11140a88877085a))) (q (q (w 0x112407385b1004a 0x16d447185b715d6 0x15f413c8549117e 0x3b62d880251852) (w 0x16dc575884d0102 0x3ac040c5b504f2 0x29440b7806e81d7 0x59a037c5b5061e)) (q (w 0xa8403787f3017a 0x94075808510ee 0x238c073884d0b62 0x33a037c5b504f2) (w 0x1bc088812512a6 0x9e42db8aeb004e 0x1be07385b1004a 0x2042be80370d49)))) (q (q (q (w 0x942db8aeb07ba 0x20607382790b62 0x32437c83f1117d 0x36404080cf090a) (w 0x3ac042887700de 0x238c2d88025109a 0x1be2da80e704f2 0x22fa040c35508f5)) (q (w 0x247c22d836f14b6 0x2041e984bb0d4e 0x9c4a38877090a 0x94471884d076a) (w 0x1bc2db8aeb0b62 0x17c205ec5b504f2 0x213401380bd01da 0x2bac2d880250b6a))) (q (q (w 0x33a05ec2790b6e 0x28c43cd80bd0136 0x238c42d881100de 0x16dc57580270b6a) (w 0x1be2d8802504f2 0x11fc24e80450969 0x1e3c1bc8877081a 0x204442d842d1626)) (q (w 0x1bc5f285b50776 0x238c1ee857d0d4a 0x2bac2d880250542 0x28aa022c2790b6e) (w 0x4ac03e8a2906d6 0x25c425680350ce6 0x122419c847f0656 0x2234396803708f6)))))) (q (q (q (q (q (w 0x15f41dd86a5008a 0x238c0378be5004e 0x9e42db8aeb07ba 0x16d442685b1004a) (w 0x16dc57588e31462 0x1162d8802504f2 0x2f9442684850b11 0x251c43b80cf00de)) (q (w 0x16c401285b5008a 0x352a04dc27911c6 0x26c1e984250186 0x251c43b80cf004e) (w 0x942db8aeb008a 0x21341dd88e30b62 0x16d413c806f17ca 0x113405280d88137))) (q (q (w 0x2f941dd8045019e 0x238c04d884d00de 0x16d413c85b715d6 0x14dc352857680df) (w 0x1bc5fe8a6f0b16 0x2bac035809b1626 0x238c2d880250b6e 0x16d4408885b04f2)) (q (w 0x11944264045808a 0x26e24f8cbc80df 0x11dc1b5847f1501 0x2ac23a40a588fa) (w 0x1e04449836b0d4e 0x296052811102ce 0xf1a055c3830bd5 0x2341d240bd88aa)))) (q (q (q (w 0x2f605e8d7a811b 0x7c07280e30ec1 0x39e15f8cbe81c7 0x250a075c5810e45) (w 0xcda076c4810906 0x9207ccb1304ee 0x35fc01241079776 0x43600f8bee8213)) (q (w 0x1a2418983150765 0x49e2be80248237 0x4ae1608257054d 0xc0209cc8ff0049) (w 0x2d4209dc9971626 0x2c012413f9626 0x49415f82a68017 0x5661ee8024829f))) (q (q (w 0x920adc58f0049 0x15e4012415d8aea 0x58e2b9802482c3 0x920b6c56707d5) (w 0x1644012416f8b16 0x60e1ed802482e7 0x920c4c58d0049 0x159c262419193a6)) (q (w 0x67653780248337 0x2b2a0d1ca770049 0x1df401241ab8ace 0x6d644680248367) (w 0x920dbc78f0049 0x258c01241bb966a 0x70e5338024837f 0x920e3c72d0049))))) (q (q (q (q (w 0x30ac01241e18aee 0x7b668f802483cf 0x9207fc0ff0049 0x246c01241f199b6) (w 0x7d6268802483e7 0x27520fbc9550049 0x359c01241f98ace 0x8064a3802483fb)) (q (w 0x3320bec56702f9 0x101c01240cd8ace 0x83616580248407 0x92108c9830049) (w 0x159c04941d783ae 0x85e19280248127 0x9210cc4db0049 0x1b64012406b80d6))) (q (q (w 0x88620680248437 0x92111c4110049 0x544012414b8296 0x89e276802482a3) (w 0x2d72115c4330049 0x159c1ff42338ace 0x8e61b88024846f 0x9211dc3bf0049)) (q (w 0x159c2f1424386d2 0x7060e08024849f 0x92042c0850049 0x83c012403b8076) (w 0xde01b8024841f 0x9203ec07d0049 0xd40124027804e 0x360068024806b)))) (q (q (q (w 0x9207ec0fd0049 0x28c401242538d62 0x51e0a3802484ab 0x2f2012c0f90049) (w 0x9c46c40bd8a92 0x14f42cd40f9819a 0x6860d085eb0bd2 0x2b720e0c6a50381)) (q (w 0x7c1fb42578332 0x96e556866a84b3 0x13c4132c3c90ac9 0x9cc562895a84e7) (w 0x1dc20cfc53f033e 0x2c4c47140df81be 0x1eec3d886a506f2 0x71c1108273820e))) (q (q (w 0x10ac5db825284eb 0x18413a8759015e 0x564013822108ee 0x9cc59c807c80c3) (w 0x1edc25c86b3117a 0x1f6030847f085a 0x2db43e388fb07f9 0x189c449893b0d4e)) (q (w 0x1ce428d8a1d0a42 0x297401a81f10f56 0x11fc23680af0eb2 0x94c06181c700c2) (w 0x9c03e80810912 0xce42fa408182b2 0x6441b581b50186 0x1f401382530102)))))))) (q (q (q (q (q (q (w 0x1eda040c1070d4a 0x20461487c11a1a 0x11fc03e82530186 0x186013810700c2) (w 0x242a03ec7bd17da 0x14c40f9816f15f6 0x2be37480e68103 0x1e22073c9970d15)) (q (w 0x22a0e3c89f024a 0x112c1f341f3808a 0xdf2058c0b114a6 0x5b40354235846a) (w 0x9ce27988fc82db 0x125a13ac0e7066d 0x39c00b427781ce 0x9ee0738b12802f))) (q (q (w 0x6da13fc0e7151d 0x39c58241b781ce 0xa0e0738ac48503 0x7da145c0e71809) (w 0x39c41241f781ce 0x7be07381ee851b 0x1e6a10cc0e70431 0x39c11e428f81ce)) (q (w 0xa4e0738d52847b 0x172a14dc0e7064d 0x39c1a2429f81ce 0xac60738b488547) (w 0x92006c0e70019 0x39c498402581ce 0x2f607380bc8583 0x20209fc0e7027d)))) (q (q (q (w 0x7c5ef408181ce 0xb1e406830281cf 0x8c618b83150461 0x203a0f9c27903e5) (w 0x16cc40742cb8b4e 0xb2c40e42cf8ffe 0xc4c08887848597 0x30c2fa42d1862a)) (q (w 0xc5418982d103ee 0x14d46c742d1859e 0xc5c18a8b3685ab 0x804586827a85af) (w 0x207416ec06b02de 0x203c16883110b4e 0x46c34f42cf859e 0x208416888030462))) (q (q (w 0x208208dc807059e 0xb5c21684850402 0xc4c40383bb145a 0x46c40a8803062a) (w 0x203a08dc2cb05a2 0x9a08dc11b0b5a 0x59a118c9b5055a 0x31465d42cb8246)) (q (w 0x13745cf40c58236 0x1a7c34486c10766 0x287c3f642cf86de 0xf4c13482230ffa) (w 0x115c09282cf0bda 0xab427e86a50fe6 0x12c2167c36f03c6 0xc7c6e042d1804e))))) (q (q (q (q (w 0x4b409484cd024e 0xf5c13a4129947e 0x215c34d85fc85af 0x5aa173c2b71012) (w 0x1a9410142e9824a 0xbae17182b28407 0x2ea037c06f1059 0x6240b040bb8bde)) (q (w 0x13ec569819b04ea 0x2fe405d837908de 0x14d4469819705aa 0x1a3431d40bb8bde) (w 0xb562d9890c82c3 0x72618282990391 0xaf43738b87140e 0x1ddc42c87f30922))) (q (q (w 0xa6643b811b016a 0x7263738b870391 0xeec2d9829910e1 0x2fd425c86690772) (w 0x12bc01888930d4e 0xa66257803118c6 0xa6401880f713f5 0x16cc3a440f7895e)) (q (w 0x1604257803101ee 0xb5207bc4af0062 0x3dc25e86b3117a 0x1a9a07bc4af0062) (w 0x304468340918122 0x1cc2df4299964a 0x9ec22284a305ca 0x19cc0e985d10466)))) (q (q (q (w 0x16c1fc8285199e 0x1d2414c8b251022 0x20f409281190fb2 0x5f406683f7095e) (w 0x1ecc013405b8222 0x1ce6658be4804f 0x2f6c5f287b30431 0x72c053407380e6)) (q (w 0x19c430383050606 0x46612185f0814f 0x7c03981451081 0xdbc2978b9e828b) (w 0x59416580c48467 0x77608d81dc8533 0x125215ec11b0bf5 0x46c31e42d58236))) (q (q (w 0xbce08d865885db 0x19fa17ac11b1285 0x46c31a42f78236 0xbf608d85f285f3) (w 0x9ba180c11b0bed 0x46c36d426f8236 0xc3e08d8b848613 0x69a188c11b16f5)) (q (w 0x46c36441a78236 0xc5608d8d268627 0x14b218bc11b18d1 0x46c0e643198236) (w 0x15608d8054839b 0x8a18dc11b0749 0x46c31840238236 0xc9608d84308647)))))) (q (q (q (q (w 0x132009c11b0025 0x46c076404d8236 0x23608d808c81db 0x76408dc1290569) (w 0x8ec094c8cd05f6 0x8340cc81970186 0x29841438883034a 0xdf414e8a3f050a)) (q (w 0x83600f87f70352 0x39411d84c302d1 0x1fdc10682870186 0x2f92106cbe5003e) (w 0x836106872f194e 0x304a129c4af04a5 0x15c4384416d82da 0x41c5f7429d8fda))) (q (q (w 0xf42196c3f7064f 0x56423b432f895e 0xcce2d688768663 0xcde027860b0f09) (w 0x21dc2d9802b106d 0x1d9c1ec85588057 0x30c0cc8128868b 0x28fc14381a5037a)) (q (w 0xdf400f8105050a 0x28fc11d8286820b 0x49a082c1050253 0x714352804f08c6) (w 0x164313884712de 0x4444118165029a 0x30c11382b50496 0x4160828a3f050e)))) (q (q (w 0x6f60e582051679 0x71616282090bb5 0x8e2104c3bb0149 0x1c3211dc6730b5a) (w 0x127c09e424b890a 0x128c09f413d925a 0x17a09fc2f116a6 0xc1c5f8826706a2)) (w 0x17e33486a7060a 0x682133c0c305b5 0xd0c2f10506 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34458333921665899053891631),(2,18943649122957368540276134029824450600),(3,14966702233),(5,118207567519858),(6,76472564896397571936026738),(9,15054128499942016950360),(11,98967590600851),(13,563003285842878523),(14,786519),(15,1581239),(16,138552827887740),(17,1860211499453505570),(18,9187446934790850756722),(19,131956362371184),(20,9150639005139001606187),(21,1135039608993579122),(23,1121528811051475117),(24,14362820694),(25,999917328870326415),(26,8670956121169920614514),(27,8670960626972531286130),(28,999917328870596758),(29,76473745641159920144719986),(30,31339772772399),(31,1080966171660525626),(32,123616354661143794283773986),(33,62126769496111),(34,483383),(35,138553096585402),(37,65289927183396071137288342),(38,5821299173575732107058574642094106),(39,1135035763588563019),(40,62128917135382),(42,15975330763532558262306),(45,122603264851995),(47,68457675951881792599830439355583135778),(48,986406528108871734),(49,9150666046528579223649),(50,129204361502859),(51,68726658129949),(52,118209782292615),(53,121510666362994),(54,1597555),(55,117657945555033),(56,4442328080760855366390445851689094),(57,131956093378672),(58,9335137999664885547226),(60,14362820711),(61,981886985562406939),(62,120408737988662),(64,76473745654670720167854194),(65,37783211921946417352228890),(66,1139547609687761010),(67,66497856833785376866967579),(69,12483739706),(70,2028481147634191950828891317288966),(71,819738701508124720),(72,194070983696464),(73,67103426737384449616429171),(74,58034195410280065249935496),(75,195),(76,486447590205423690),(77,9335052420824390131869),(79,4612095881731566403606),(82,999919527893147728),(83,8782565638935674197615565276020778),(85,1139531665628430507),(86,954879131560116373),(87,124528546871701757514752059),(88,1121516168345706647),(89,589330793994077819657841393802),(90,139104932995265),(91,65289927142860375888961686),(92,4612194984016132972636),(93,1085496717779263661),(94,139104396075196),(98,1841990940970115082),(102,2031731),(103,14631223386),(104,157244793290811),(106,14631485530),(107,9187559531378537586838),(108,12215058456),(111,7932789085461021802592),(113,968374535333167168),(115,1581152),(117,14362542104),(118,14315123814493904920648),(121,120410953146515),(122,50583642456090),(123,616561545259074552063836561496),(124,2031839),(125,1053962172055650362),(126,4612199482117329526843),(127,139104932921458),(128,166038537101354),(129,106664910069898),(130,1135009922716500082),(131,124259512541298),(132,126035128894307208792604731),(134,1753281),(135,118477903405421912725274630),(137,991328),(138,4612231007314721120316),(140,999901933895573618),(141,842273747042017394),(147,15168323698),(148,103366643867762),(149,11585073224685896048666),(156,139104932741234),(157,9335174015815440154793),(158,1139532766213857466),(159,9335174015814768959645),(160,136903694672041),(162,72542449083400872157642839),(163,1017933376915955826),(164,2031712),(165,16376160370),(166,120409074032779),(167,11585118278275161350194),(168,76473745654662473360932978),(169,7674696801314141225096),(170,3579082731499056349243),(171,62871226854311889036468360),(172,120410953375858),(173,136905640812658),(174,134155586912370),(176,1945748559580815440),(177,134705409843314),(181,270248416054034454),(182,995415378645115026),(183,139104933027954),(185,139104664330354),(186,12282306606),(188,20267261987),(190,1753203),(193,120410819158130),(194,29922832695026112912244742),(195,120409073991837),(196,136905641074802),(197,124804368777350),(199,14905419600110310195234),(200,986406529451376754),(201,873793445264703622),(202,999917323769503767),(205,1859699),(206,1139547610761887858),(207,76473745654648177092173969),(208,9335137978771412787357),(209,136903292002418),(211,255045873156951779398740230154),(212,1080966727188471920),(213,67103426741923787801411699),(215,10846928735012546469894),(216,10847144912192706764806),(217,15168348274),(218,986407080079966322),(219,76473745555581632492617842),(221,136903694655602),(222,282280554205729115229970063378),(223,139104932872306),(224,9187532510879211233394),(225,136904365744242),(226,114859537981668596111482906),(227,409872651033993238),(228,67963271903184647652262616646100951065),(230,63140865388219903370051416335550390344),(231,62128917250118),(232,11678310537),(235,139102651064434),(238,264949393471234821048244518918),(240,16376414322),(243,1139547610761625714),(246,1597554),(247,1139513521337483403),(248,986406527370879090),(249,1523767),(250,1049459124130234482),(251,986406526230118514),(252,1062978718233084019),(254,1139547609687883890),(255,1085463728873414795),(256,139104932790386),(257,76473745623133974548381810),(259,626471412470475264000929570863),(260,999919527893278817),(262,1080982120619196528),(263,9335173996571838972018),(264,124259511984242),(266,864759854039490618),(267,8781636585613385883762),(268,8080642278820318175346),(269,8634076146574324047986),(270,1558304301049856059),(272,990912328974811250),(273,1139547610090717298),(275,6899906538517925388402),(276,11142342363015744405542),(277,1085498914386649202),(280,14966849600),(281,901329760961728956335557140556),(282,93469629595694),(283,1121516168143847539),(284,770195809891303538),(285,94018043199622),(286,8781460923237484789902),(289,1076463127560872050),(293,563003285842821179),(295,7084067700388049313814),(297,986407080079573106),(298,136903627808882),(299,139104932987061),(300,1581171),(301,1445724207648178236),(302,102816619511955),(304,1058470171944280203),(305,95660330500118),(306,1085497268139270289),(307,103913982795824),(308,16644571200),(310,13023964328121953173595),(311,63140865398124028221031242144504447048),(312,128150416794022560659816468),(313,1121528812796190873),(314,116561924391106),(315,1139532216458084546),(317,1121515618656944322),(318,999899731583770721),(319,626472924366164548418442690754),(320,995415927595483293),(325,1071955679106138280),(326,8191340768109532520602),(327,1085484072456175761),(329,8043622688235273388188),(331,2629787),(332,15090724731817902161945),(333,76472749431397802879500368),(334,7084198295431394222106),(335,75263639076779642816970886),(337,616561242880162815798276448391),(338,1080983763846643793),(342,12885844032),(344,76473450376141908490027165),(348,26391433527318),(350,1823976541990764550),(352,9334894775044410671243),(355,1012731670813146649329471389730),(356,1085496715900305582),(357,19193880587),(358,8744752048584893407279),(359,7084031659496670978095),(360,14967062642),(362,307039356319764441765379637276),(363,8080642294216836841666),(366,76473745654661374050582642),(367,75264635282036515348824258),(371,76169411027715289053397053),(372,409860555399315478),(373,1139513521673158810),(374,1787984033285242952),(375,4612203985716956856379),(377,1824012830304206920),(378,1747451636638908488),(379,1837523629186318408),(380,1769969634775760968),(382,1751918947952836614),(383,10402529354),(384,1769933346462318598),(388,36272091640008665385730100),(389,14362574876),(391,1824007879146037254),(392,1842004685469474822),(393,33853944816845430664527916),(394,15053106169082507141192),(395,1751932692922064902),(396,37480722275694266527842348),(397,15052993577442018426905),(401,297135835857889432578000748568),(402,15052993577442018517068),(403,124259512270962),(404,122060623503573),(406,15168397494),(407,138553432170620),(408,8191345281056015335538),(409,16912449651),(410,1139547609620979900),(411,9298212975321669402694),(414,76473450479738993235148974),(417,12027736550504451858438),(418,508963388110798895),(419,13423403142),(428,1121528814340014281),(429,1121515067826962569),(434,76473745654669071034810576),(443,12175328519691929477130),(446,1425454),(451,1012672734756945604285812719641),(455,12323713192791696400464),(461,79171683098711),(465,1292591923504832554),(487,1288149353081815104),(488,16913186940),(495,1121528812326477993),(497,13623672858),(507,1491059),(514,508960090381279257),(516,13356005721448725102683),(529,64475265903537215234865257121279500322),(539,136353804386393),(545,563008783803703313),(552,9298239962829606887517),(564,1085496717511073962),(582,1585320400987488281),(588,12282298415),(589,53332421509149),(592,67103352950408151153991754),(594,67103500542408130997485714),(595,1855545175393804336),(596,58829979648026),(603,119853948862539),(607,6752071334263538712635),(608,183625354706983),(611,193520556793933),(631,13282196222757367775272),(636,131957033337000),(639,436899747497435195),(645,14161469587),(647,4169450602748791193647),(649,8855405529915917942896),(650,12323506033797920153670),(658,3579082731498519478331),(659,118209782013998),(661,12885426231),(669,1121530462466654360),(673,9335151511563212128460),(681,13578388967448719925321),(696,292766964282245137),(706,58830046847002),(720,1121528813333381289),(734,58830046847035),(736,111232981865750740874043440),(738,10201489432),(739,9335052420824926757018),(762,4966629398),(764,16644915306),(767,15089887040847405711394),(769,16107307089),(770,3514655),(772,37783101309053563839332412),(777,1135009920837574749),(780,16912449657),(782,16644784218),(790,16913465468),(791,199568944537692),(795,3187015),(796,3186983),(801,3350823),(804,1581117),(806,3481903),(808,3547439),(813,614054529363309102598229131288),(815,15637995654),(817,16644522042),(818,3350845),(819,16644964464),(824,3547457),(825,80273610948710),(828,1080944184179867760),(830,1116972981198831736),(832,1053922586415644778),(834,508966136890081328),(835,13577312604388730609711),(836,3481935),(850,1917155),(855,13577312604388663763017),(858,3383655),(863,3416427),(872,1139544862318485724),(892,481935743770910742),(897,1053945679448490156),(931,9298212957725321977899),(938,62128917250070),(944,864771402066083904),(946,4169450593402942357552),(948,963869287847886934),(952,80273610948704),(960,5369315354),(962,4966629402),(966,228706002673756),(968,7158178969948368552070),(974,3579082731499056414794),(975,4169432588352093814832),(980,76171514199768713014034604),(985,16107069552),(1003,837768498281513018),(1030,123617277192009961460531234),(1041,1134987379708313724),(1044,75264524673627466696597649),(1045,9664389136),(1072,8458388799046729633384101302468634),(1095,783705507583754289),(1097,3383583),(1101,292766964349526058),(1103,157236270161942),(1106,35737886392342),(1108,102261024579611),(1109,3383599),(1111,2891798),(1118,3547423),(1119,15704965226),(1120,100617059221639),(1121,100617059246215),(1124,1441214007528063023),(1125,131957436268591),(1127,1499159),(1131,1753209),(1132,2031830),(1133,19193880635),(1137,2031798),(1138,1360145915297792047),(1139,14630723674),(1143,14027382918),(1147,4611978784842518511658),(1150,136904768675993),(1152,9335137999664885547210),(1153,35738154827798),(1155,3121505),(1159,1585335794821455960),(1160,3514721),(1164,7707909931336695836263705259753531),(1167,3383643),(1169,3416379),(1174,122060556427459),(1178,1071952930192605323),(1180,15704416362),(1181,3416445),(1188,12953542829),(1189,12617998475),(1192,19193847833),(1197,1139543211641249949),(1202,292766964349526054),(1203,3383631),(1207,3416411),(1212,6510272592),(1215,837755299443515453),(1216,238056548728879),(1221,26391433494550),(1222,1071957328373555342),(1223,282280555164973319511150526504),(1225,102265051201563),(1228,12282175635),(1230,3481969),(1232,138553096110173),(1236,94905289007684416478355482),(1238,292764765326270502),(1242,14362869824),(1243,1360145915297783846),(1252,122060489121946),(1262,7784962898852928225354),(1267,9335110971468977643707),(1268,58830382391325),(1269,6751918194281941524528),(1271,999917328870744214),(1272,136905573965977),(1276,999919527894032538),(1277,157236001456153),(1279,32989308600346),(1282,1292566082363932698),(1292,53332220182554),(1295,12765709902292852490266),(1300,193521630584924),(1305,1657386792527921249),(1308,139104932790485),(1311,1499271),(1320,12953264273),(1325,16175161566),(1326,8670969634171383144587),(1329,5369282586),(1338,1067415241073893464),(1342,614085362801592058547415859383),(1346,132506990764240),(1356,1360144818738954287),(1360,292766964886224918),(1361,4169450606598088638534),(1365,19193618461),(1370,2343095),(1387,8191327264457341984921),(1392,12953297041),(1394,123616834470152191827386402),(1396,4612208489316651565116),(1397,14362787926),(1399,8670969634721742938251),(1403,1135043461982617789),(1404,76473450479736795956920521),(1419,136905372664009),(1422,1441220604597854264),(1423,1441220604597854256),(1424,139104932921525),(1429,136905372663977),(1440,129207314636939),(1448,139104932790453),(1463,1558304301117038618),(1466,14020088496554242351149),(1470,1441220604597829685),(1471,14020966716625669070901),(1472,117269494144196338226946082),(1475,1441187618846318617),(1476,122105197422654854925770786),(1477,819754099772031030),(1479,1139531114798727325),(1486,942176),(1487,1630361895557619754),(1493,226505905635416),(1500,999917328870326406),(1504,1135039063399309484),(1507,193528878473313),(1509,72846451619420630209118346),(1513,1499175),(1517,16107880560),(1518,12886392896),(1519,1491040),(1522,16107618416),(1527,1753270),(1528,193521630584920),(1529,1080966175620202523),(1530,1585335794821431325),(1533,119861130215514),(1534,16912924796),(1535,183626025934922),(1540,103366643802285),(1544,12550774938),(1549,118209782341767),(1551,183625623232592),(1556,16175194339),(1563,16980123835),(1564,1080969470195408960),(1573,15772401839),(1579,1080963972637270070),(1583,119311374590104),(1584,102265051635847),(1585,12482961466),(1600,12282093703),(1601,4612194984015663169596),(1619,14429905049),(1638,1058470170803429546),(1639,14429905043),(1646,80273610948723),(1650,14630674522),(1653,12483190842),(1656,12282355847),(1661,98967590600800),(1664,409860004905345066),(1667,98967590600806),(1670,62128917282838),(1672,1441214007528095791),(1696,16175055023),(1697,12953297049),(1725,139104396075216),(1731,1139543211641364653),(1755,292766964282376209),(1760,873798942822842502),(1770,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x341a141c11f05f9 0x1d244ad85a1027e 0xb442d680cd1022 0xb442d68877095e) (w 0x11fc2438027095e 0x59a013c4b9121e 0x22f42d6813f80b6 0xb441da80270d66)) (q (w 0x16b402d4027895e 0x9c50c84af05a2 0xeec02d8a18804f 0x12bc16885ad004e) (w 0x19940c682d2804f 0x1214241831b011a 0x18dc17a418d818e 0xec41d7834306da))) (q (q (w 0x63425d86a712ce 0x3c41838303049a 0xb2c46d8169018e 0x10fc21d8671117a) (w 0x28ca0c6c3bb0936 0x94412684ef0632 0x155c109805e858b 0x19a416283050ab2)) (q (w 0x59c1a188930006 0x121422c86370d72 0x131c25d82f505f2 0x1b5c1d883af183e) (w 0x10ec0c6868d0d66 0x16b4001c3bb087e 0x2404437418d8b4a 0x84e0cd887110ee)))) (q (q (q (w 0x48c14142c586d6 0x3b431b834314c6 0x307c16240ed887e 0x5a43158689075e) (w 0x16b42f780ed018e 0xb4400f8231031a 0x9c242840b095e 0x12bc16885ad0eee)) (q (w 0x1acc45e813e81db 0xb442d680ed0976 0x73410940ed895e 0x2dbc230856906d6) (w 0x189c4b7893b08be 0x16b42f7805b0532 0x63c5ba890280b7 0x224c3348b7f101a))) (q (q (w 0x4fe0b486271276 0x7c118818d00b5 0x12cc20584af05a2 0xedc18d843f0876) (w 0x16b43bb802701da 0xb441fb84af05a2 0xb442d6883d095e 0xb442d68859095e)) (q (w 0x142c11b4027895e 0x23f4226865f084e 0x171400380e11186 0x9e01384af05a2) (w 0x16e28a82a50761 0x3b63f581250f91 0x43a013c02701f1 0x9c1fb410f8602))))) (q (q (q (q (w 0xb42013c4af05a2 0x9e01384af173a 0xa3206fc0db01bd 0x1a94093418d86f6) (w 0x736013842a831f 0x2a109c02715ad 0x35c10940db81b6 0x14dc0ce40d781c2)) (q (w 0xa0e00f88be8427 0x12c2146c30f1711 0x16cc0374299804e 0xb16013872300df) (w 0x5f20f4c1e906f9 0x4d40f742cb804e 0x4cc09a819283df 0xa64168ca3f1822))) (q (q (w 0x20040dd81410ed2 0x10b421a8aeb0062 0xb2c1628027086e 0x50403788268283) (w 0x2024168406f804e 0xaee15d83048283 0x1a9c5c385ff0025 0x224c11f82410cd2)) (q (w 0xafc06589511206 0xa1c51f80e8858b 0x764113826285a3 0xa1c0d280e904ba) (w 0x2bac0188a3f050a 0x9c57588cf004e 0xd8c00642278596 0x83c0dd8b2118be)))) (q (q (q (w 0x2f6a006c0f9004e 0x204272819d14ea 0x80c42680ff0a76 0x5bc0a5806f004e) (w 0xec352420381f2 0x34042846703c2 0x3e42f7816f0406 0x60c1b18274801b)) (q (w 0x56c0d18c5f0b9a 0x9c68388110376 0xb140ba403b81f2 0x21343ec88590eee) (w 0x1232042c5b300de 0x7fa0adc0cb115e 0x1c4339817b03d6 0x204407c802f19e2))) (q (q (w 0xb2c05d86a50422 0xb141be80f901ee 0x89c42c87770fb2 0x56a017c06f109a) (w 0x21340178bdb0776 0x8c401380850076 0x89c2d9800d065e 0x512017c2990596)) (q (w 0x3a40e987a90eaa 0xa1c4268811050a 0x9c2f78a3f0076 0x3419780f900de) (w 0x2fd4185403b8b66 0x4c44fd88930d4e 0xec0a08c110222 0xa64006832f005e)))))) (q (q (q (q (q (w 0x32c165806f004e 0x9c5f782270b66 0x3aa006c027021a 0x20e2006c00d004e) (w 0x8ec28f402f9152 0x19e201dc019063a 0x3c01d406f80e6 0x1a9c0b0403b8bde)) (q (w 0xef40b48893117a 0x1c601380311056 0x1c00680650205 0x5401d4065801a) (w 0x1c400e403b8642 0xc403282870186 0x9c5f7803b004e 0x263449a823c8077))) (q (q (w 0x19cc1cd85ef00fe 0x70c01380310b66 0xb2c01d86a50422 0x1c07c88c30532) (w 0x9c018801d001a 0xad200ec02717de 0x62c11c812708e2 0x53446189990596)) (q (w 0x2fbc14c800d000e 0x3504003c027003a 0x760038c4a801b 0x9e3fd80fd1115) (w 0x156201dc00714b5 0x12ea02fc3bb00be 0x4a032c3b7091e 0xa542ff80718636)))) (q (q (q (w 0x234009408580ca 0x2ee042865a811b 0x17c202fc6cd00bd 0xaec02f40cb800e) (w 0x741be405f8cd2 0x3ae4db887c81d3 0x4bc23b818d05ad 0xc9400940f7800e)) (q (w 0xc94179813e8027 0x3e6209842f0966 0x1294555847f0099 0x217c039874d17e6) (w 0x1c05283bb0efe 0x5fc114877e80e7 0x3ae07587e08207 0xc0a03ac54900e9))) (q (q (w 0x49430e410d84b6 0xcc446c41318cc6 0x4444458751093e 0x264a09fc007022e) (w 0x169c0ac88770b8e 0x4fc003811111ae 0x4c606681310cc6 0x4fe00380e504f9)) (q (w 0x58c19e414183ee 0x51629886d10bd6 0x15c40adc28f0e25 0x17ac0b982b7150a) (w 0xdf440f85310da2 0x3ac26f8b9e82c3 0x19340b085f90052 0x236c313862b0d7e))))) (q (q (q (q (w 0xdf4422887500d6 0xa646c80071a82 0x220c075c2470689 0x21d403183bb0a4e) (w 0x18e42a80071106 0x222c47188d90052 0xa63318131019a 0x29f4059800911dd)) (q (w 0x5cc2b08275072e 0x51436885eb15f2 0x35042a485310592 0x20f2059c00700d6) (w 0x62d385f90002 0x9e400080b311b1 0x238c0038d4106fa 0x306c13e4001819a))) (q (q (w 0x2132059c007109a 0x169c12385c10776 0x2cc1be41458cce 0x267433485a7028a) (w 0x2ce0b3862b1126 0x4c433180290002 0xa430c88e311b2 0x35ec1da829a8003)) (q (w 0x41a014c00715f2 0x56401481458d4a 0x18a014c1ed11b2 0x18b401488d90166) (w 0x238c0008131019a 0xa600382088003 0xa0419c83e30441 0x18e63089ef0856)))) (q (q (q (w 0x56413e8141027e 0x9c42a40b3800e 0x12013c8450ba6 0x344412f824d04a2) (w 0x248c334814f163e 0x227c0b586271126 0x1609282bf013e 0x3343f080270001)) (q (w 0x2c7c05181bc804f 0x19a40a782a9163a 0xafc31388931246 0x4540894131824a) (w 0x9c33188e7057e 0x4c446d40278002 0x19f41bf818e822b 0x5840a0811282c3))) (q (q (w 0x8640fb819101ca 0x33446c811102b2 0x81405d4113804e 0xa9c58f825f0396) (w 0x224c49186690d4e 0x594550816b0c4e 0x2ee3c38867057e 0x30c0fb80631771)) (q (w 0x5640f682790176 0x1c01c4063800e 0x18e03188548073 0x169c42681ed0165) (w 0x198c08988d900c6 0x238c0138001019a 0x9e02681668003 0x129423483290959))))))) (q (q (q (q (q (q (w 0x56400881f1006a 0x41344011800e 0x19440bc80548003 0x12ec4838918806b) (w 0x8742b68232809b 0x236a031c96f0d7e 0xbb436380630c4e 0x24e442c85bd0902)) (q (w 0xedc1dc85510b5a 0x494254893880c7 0x174c03a8ceb00c6 0xafc17740638336) (w 0x18e0318ceb0666 0x1b4403ac6a5037d 0xc463184ff08fe 0x2ce0b7814b05ba))) (q (q (w 0x2ee59581bb0fad 0x2ec13d85331509 0xed43e685491052 0xa2a05dc3bd0dfe) (w 0x44e2a583df1052 0x19a44c582fd0845 0x224c27083411276 0x5060b485f50c4e)) (q (w 0xcc215802d02a5 0x1dc1e9815f1772 0x113413d879d017e 0x30c00584a1085a) (w 0x444091811f0282 0x44c1be80fb0b0a 0x2ec0e087db06de 0x1f341da83bd0dfe)))) (q (q (q (w 0x12143ec875b0faa 0x11c12a806b0fc6 0xa32005c0070166 0xec402a81670682) (w 0xb645e875b0faa 0x110c37f828f0225 0xdf462581c10fb6 0x259c49d8b7f005a)) (q (w 0x1acc35386a90ce2 0x11c12a800b0976 0x1f8c24287d90f9a 0xe8a005c0070166) (w 0x1d1c19b88db09ba 0x21dc43f802b06fa 0x3f4059803b0057 0x2e00080630016))) (q (q (w 0xb7406a402d99ca 0x13c40124033900a 0x152454285630a66 0x15640283b5004b) (w 0xd44b2868d0981 0x94147870680c7 0x1540318805048a 0xafc41d883d04aa)) (q (w 0xdf43e88033108e 0xcc02380071896 0x9cc226804a80ab 0x1dac042872501c2) (w 0xc44046404b9076 0x28c09081ad021e 0x22ac0b48167136e 0x2c7447b86691126))))) (q (q (q (q (w 0x29c35980650096 0x78c44d8241047e 0x9e4205800d06fa 0xafc41d876b107a) (w 0x20fc3e88033108e 0x2c000802d00aa 0x2c0168033008e 0x91c02f400b8002)) (q (w 0x224c2d687b30eee 0xeec25f402d91b6 0x16e401680e88067 0x65410e404799d6) (w 0x1c449891f113e 0xd1c51c81aa8097 0x10b400183230696 0x120c02586a717e2))) (q (q (w 0xeec1b785250902 0x16b43d9893910b2 0xe003840b0b72 0x12e1b784850a49) (w 0x24e400188770776 0x467585ad0f66 0xb41be40039836 0x16e40238ceb0006)) (q (w 0x33940be800b0002 0x1acc45e838e8007 0xb600386a712ce 0xfc07480eb0fb9) (w 0x9ec10040478fb2 0x205c44280558426 0x91c1a2805e80c7 0x19340bc80630776)))) (q (q (q (w 0x236c315889301fa 0x1ac00e837d0b72 0x6e00d83d080c7 0xdf4216820717b5) (w 0x6c0b7801d0402 0x18c01884ff08fe 0xc0058001008e 0x12ec26b826c8037)) (q (w 0x6fc3f184850172 0x1f643ee803f0fb6 0xeec3c0403f8d4a 0x11e092804f110a) (w 0xcc43c88cf0df1 0x1a940df8047090a 0x2c000801b007e 0x3ac074401b8006))) (q (q (w 0xce41e82a51082 0x154c58e826b0611 0x24ec4ce86690bae 0xb4313862b1126) (w 0x138a01fc2bf02d2 0x1b3405386b50a02 0x1abc0d78aa30dae 0xbd432084e90676)) (q (w 0x9440758317057a 0x4740908765049a 0x31c2a98322808f 0x259c01f802d0d9a) (w 0xd0402d81cf085a 0x214392403f8816 0x224c14386a701c2 0x20ec3b581651542)))))) (q (q (q (q (q (w 0xfc02388cf057e 0x122c3b28251049a 0xafc0268523091e 0x9e42dc81bf108e) (w 0x20ec15288410fa2 0x1a9441f883d0ed6 0x6c06a80010066 0x92001c00b0006)) (q (w 0x215c15f829d051e 0x16cc018825505ba 0x45ce8c4b06fa 0xbc42688090fa6) (w 0x12005c0070006 0x1ac02a8857022a 0x21442d685b30062 0x9e400084fd0016))) (q (q (w 0x212442688090fa6 0xba2002c0031072 0xdf406881e30262 0xb7442b82bf001a) (w 0x212440487d304f2 0x403c884f1072 0x9444c7400b909a 0x77c49189eb029e)) (q (w 0x27c0b581c70c4e 0x45415f8279113e 0x212413c81bf10ae 0x2c42884b71072) (w 0x14352884f173a 0x400187d3005e 0x1e32002c3f70007 0x2ff415f84850212)))) (q (q (q (w 0x2fbc035805517ca 0xec067808b03da 0x2e0018001000a 0x55448f842d015d) (w 0xac1b78485143e 0x6fc0458125117e 0x12a00dc0cf0d4a 0x11445f8bfd18ae)) (q (w 0x6c04586a5037e 0x40058005019e 0xe0018bdf0006 0x2fcc22880270e99) (w 0xd92002c85f0efe 0x2e13b844909e2 0x9a00dc33d0179 0x21643bb87491326))) (q (q (w 0x11fc24f85ad004f 0x25fc19a82b08057 0x1a4339402f856e 0x6840cf80f71a0e) (w 0x264c5028aaa8067 0x36dc38580330e92 0x24e40f185ad005e 0x35041be819b0036)) (q (w 0x36dc385402f800e 0x14fc4ad826512fe 0x13c45958b511a0e 0x24e40f1802f0892) (w 0x66c00d837d0b5a 0x3cc01580071a82 0x6e0be800119d6 0xae01384930e91))))) (q (q (q (q (w 0xa1a017c449162d 0xa0407b867301ca 0x3cc2d688770056 0x6c6758001005e) (w 0x4c43b401b8006 0x6c0be401390b2 0x11fc24f80268037 0xb422480f6805f)) (q (w 0xbc1dd8a29004e 0xc6c33481c8804f 0x2aac4ff8a191126 0xe144bf87491326) (w 0x1ddc42c827f01ee 0x9c40c24033805e 0xadc128824d0ade 0x1a2406380f101de))) (q (q (w 0x1440af86850132 0xdac02b839117fe 0x4744c9847905aa 0x216422b8111022e) (w 0xfcc02483bb0b5a 0x4ac572403f800e 0x248c02f82f705aa 0x1e0431388930712)) (q (w 0x2fc41f9803f02ce 0x11242a1802d0afe 0x9c019832b0696 0x329c39580ad005e) (w 0x174c12b80a507ae 0x1ddc42c84570b72 0x98449c87b30776 0x66c2d68c1b0ce6)))) (q (q (q (w 0x11240164027800e 0xeec23f82811452 0x160c14a810c805b 0xc5406b8ae50e56) (w 0x320c07b834b0892 0x148c0158765005a 0x21640138877057e 0x24e43d983bb0eee)) (q (w 0x16b460d867304c2 0x33ac000819b01e6 0xdda013c01b0006 0x1a0c51481210712) (w 0x1acc0b388e517fe 0x224c45589670046 0xdf4123805f006a 0x1ecc42c8777004e))) (q (q (w 0x115c00085b90b5a 0x5f4001801b19d6 0x74352401b80da 0x564014401d8446) (w 0x16cc016c031004f 0xce00687d90fba 0x1fc0ab835b0369 0x3940708513053e)) (q (w 0x56400681f713f2 0x144c4604035800e 0x180c01a812f00de 0xa40528005076a) (w 0x56400e8ccf001a 0x1c000801b0006 0x16001801b0066 0xc45ed83bb12f1)))))))) (q (q (q (q (q (q (q (w 0x204a002c00d000a 0x333423f82bf1906 0x4f440b88230476 0x6418e87cd125a) (w 0x14190800f002a 0x160038003001a 0x27e4072829f0ba1 0x1c0ac81f703ea)) (q (w 0xed4012818e803b 0x56401480a50fba 0xce3ec8079000e 0x5640b781b705bd) (w 0xec0c74035800e 0xdac1d9403f82b2 0x11624e83390442 0x1bc28982a30856))) (q (q (w 0x1a2401f8073025e 0x7408881670c56 0x56466782550052 0x3fa01fc0070066) (w 0xbc10d815109e2 0x3e2017c0070102 0x15fc44d8ae90482 0x30a4437815d03c6)) (q (w 0xa0427885630a92 0x16cc3bb885908fe 0x4a023c2bf076a 0x76c0e582a70082) (w 0x2a8448189230d4e 0x105c313889302d6 0xdac088878502ce 0x2164023847508ee)))) (q (q (q (w 0x25e41dc83b70eee 0x11e00382bf0b66 0x9d2024c3590501 0x12423c837906b2) (w 0x1062024c0070a92 0x4c188833f01a6 0x3e405386930d66 0x78c44d8241047e)) (q (w 0x2164088804910de 0xee41db83b50eee 0x12615f85b312f2 0x4c0ed82410081) (w 0xa9c15483050606 0x224c49186690d4e 0x60c02481670c4e 0xafc015804707a6))) (q (q (w 0xedc5ed802f07a2 0x25e442c87770776 0xc401982790b66 0xafc0414013807e) (w 0x15fc088847f03c6 0x1bc5e586811046 0x2724496813d0052 0x6418e87cd0296)) (q (w 0xc84007831f002a 0x4002837d0026 0x1600380030036 0xd403c400f973a) (w 0x9442740139012 0xa3c49182a903c6 0x4440b3829d0c4e 0x20246678255003a))))) (q (q (q (q (w 0xdf40098857057e 0xc007884d001a 0x1e400287d30002 0x1dc2009c005109a) (w 0x51460d854d042e 0xa5c6884015999e 0xafc00a837d003a 0x1f4c667803510ae)) (q (w 0x4c03c88511012 0x4002800f109a 0x66c196400f8006 0x27c2009c00f0006) (w 0x7c19640158312 0x192464140198d4a 0x643da80e7090a 0x7c3e082830f8e))) (q (q (w 0x1ef42d688e3037e 0x660f986a5003e 0x1ac125805517f9 0x238c3da87b118ae) (w 0x1edc12c8bef00c2 0x6600c801f03e6 0xcb403d401b801a 0x960f986a5003e)) (q (w 0x26dc0548375034d 0x25bc32682ab143e 0x18ac10582c31246 0x340407a89ff0c4e) (w 0x1ed43e3848511b6 0x94471832d016a 0x78c0f987bd0f72 0x1a94141801b06fa)))) (q (q (q (w 0x6452d8019003e 0x6600f8bdf000e 0x6600c801f0115 0x2bba00dc00708f1) (w 0x1c52e4025800e 0xbe003827c8057 0x1282019c0070125 0x1c151403f800e)) (q (w 0x11e003809a8083 0xdf2003c0070231 0x89404440498372 0x136112888e8097) (w 0xdf2027cc0906f9 0x8940e8400d801a 0x15e0d4837c80a3 0x1c0a02dc14d06f9))) (q (q (w 0x89405b405f844a 0x1a6160837c80c7 0xdf2036c79106f9 0xd4035406f85ce) (w 0xc4c137405580aa 0x24445e3819c80e7 0x3444287866f0a42 0x7f416681e680ef)) (q (w 0xb7203bc077056e 0x640004035806a 0x1fe13784b880f7 0xf0c1e089111276) (w 0x15543cf86d50d9e 0x1ba4253807e8103 0x4c3d6407f8d4e 0xa041c1f30032)))))) (q (q (q (q (q (w 0x7cc00c87ad00fa 0x22e00c82ac8113 0x20c0458019001d 0x643f380548107) (w 0x92c01387ea8117 0x25e4018808b0ffa 0x1fdc3f68c390002 0x3c04180190f92)) (q (w 0x600c80830112 0x6407684a90fd5 0x1fd461c8979005a 0x6400787f70fda) (w 0x604180890002 0xf3a013c8cb0195 0x34000402d8032 0xc009807c8107))) (q (q (w 0xe0f98019001e 0x113413980630511 0x16cc01880e1001f 0x6400187ad0fe6) (w 0x1ec041800103e6 0x10402281cc8027 0x564097876101c6 0x26a400887f48063)) (q (w 0x1a24018873d026e 0x59c313862b1246 0x9543e4801d0222 0x1ff40f987ad199e) (w 0x43f985ad006a 0x1ec04180030032 0xee421d80728023 0x1a9c25c81c5076e)))) (q (q (q (w 0x121412589231276 0x1fac3138893059e 0x1ff4008802d01da 0x42a885ad006a) (w 0x1fb43f787c90b72 0xc3f980130e3e 0x1e400c807b0106 0x600c80030fe6)) (q (w 0x1dc2001c06500e1 0x143d84011805e 0x202400c87e703e6 0x1615080018002) (w 0x2009cc370001 0x4d4000401983f6 0xb60998000803b 0x2017c12d0001))) (q (q (w 0xabc000403185b2 0x18e1598000808b 0x2032c2e50001 0x7a40004071856a) (w 0x1e6171800080e7 0x203dc2e10001 0x279c0004025804a 0x2265c780008107)) (q (w 0x2015c02b0001 0x2524000404f809e 0x2364a580008117 0x2049c2930001) (w 0x15c0004099830e 0x26e115800080af 0x2002c0050429 0x184c000405b80b6))))) (q (q (q (q (w 0x28e1218000813f 0x202fc05f0001 0x361c00040a59682 0x1a60348000814f) (w 0x2036c06d0001 0x11c00040a98236 0x1be0378000808f 0x2056c2eb0001)) (q (w 0x4140004007800e 0x2ce1068000815f 0x205ac1290001 0x127c055400183de) (w 0xc9a023c065008e 0x2ae1fb80e90d4a 0x1a94066810711b1 0x333c0be40b781d2))) (q (q (w 0x1a9451f806d0422 0x19ca05cc0ab01d2 0xb40be85ad0a4e 0x2ac05c807100b6) (w 0x12464082348177 0x70c02d82fb0326 0x2ec0df8211008a 0x1a9405b80b90132)) (q (w 0x126055801f01d2 0x6fa008c0110cf9 0x238c07486a507ee 0x121404884ba80b7) (w 0x22fc5fe80cf0776 0x12402d80e917ca 0x2bda02dc00d17be 0x1b404680a900d2)))) (q (q (q (w 0x6cc2938ccf0022 0x1a94066814703c2 0x1a602d804901d2 0x13a036ca3f00d9) (w 0x2b200bc01700f2 0x341c1dd836f05fe 0x3a42d68939107a 0x95c00b806d00ae)) (q (w 0x15b422d401782ea 0x18bc3538409123e 0x21dc1b784851452 0x5c2d68939107a) (w 0x1a4074804900ae 0x5e5ce800d00b6 0xadc4d088610f19 0x1c402280a90222))) (q (q (w 0x49c66783d300da 0x3a435281bf028e 0x5c00680570092 0x1822027c05b00d2) (w 0x64c0378071013e 0x333c29383d300e6 0x51c0938cfb015e 0x1a9442781c3037e)) (q (w 0x124027883901d2 0x3402b8175003e 0x3602d8069002e 0x13e200bc0470111) (w 0x74339404783aa 0x12145d5402d805a 0x840028bfa8093 0x40c3af400595d6))))))) (q (q (q (q (q (q (w 0x640fc40218302 0x774117404f86fe 0x18c10f8bc080af 0x9400e8019009e) (w 0x9600f82ac803b 0x10466e813b0001 0x66c041827b1472 0x28fc66e4001999e)) (q (w 0x93a027cccf0083 0xcc0618045056e 0x402780090032 0x1ecc0068ccf003e) (w 0x74020400187ee 0x34345ce4009999e 0x30c00c8071013e 0x2451f803319ba))) (q (q (w 0x1ecc1fb8001199e 0x34013817d019a 0x1c40ec81008003 0x28fc02e804a8013) (w 0x5dc005809d0036 0x8dc1eb8017051e 0x26004800c8017 0x30c007800b0071)) (q (w 0x24327860502d2 0x1440be8ccf003e 0x16b4122870b050a 0x341fb8001004a) (w 0x16402980948013 0x3940708673005e 0x28fc016400b803e 0x240058039046e)))) (q (q (q (w 0x914385828500a2 0x940be8ccf0b5a 0x112004c00d07ee 0x240c15c82b703b2) (w 0x50c0b3400b8186 0x3c43a486050972 0x26b44b280170c9e 0x69411b898b045a)) (q (w 0x3c39582850072 0x244c086b30016 0x5f42d68ccf109a 0x341fb8001004a) (w 0x90404282c68013 0xc12005c003047e 0x2c00bc307070e 0x224c33486a70006))) (q (q (w 0x30c07081690e56 0x2a00cc8590eee 0x8ba00dc6690d4e 0x190c06281b103ca) (w 0x6c402b401d818e 0x9e1208b810c72 0x19c4013829516f9 0x90400e80030d66)) (q (w 0x59c0b480a1018e 0x6c455801b1126 0x8c3348016803b 0x744c086b30006) (w 0x213400c800f0e56 0x16b43bb885910ee 0xec13c817d1272 0xfdc0068009004a))))) (q (q (q (q (w 0x10b402440018002 0xdbc1d9803f12ce 0x600080cc8013 0x1324265868710bd) (w 0x402a8bee801f 0x1c02a82d0802f 0x238c00cc0170002 0xa1c13380b4803b)) (q (w 0x96000800d048e 0xec013c2690cce 0xa00cc019003a 0x2ff45ef80d90046) (w 0x19bc4888669048e 0x2674010800f1192 0x2324334866d1156 0x2cc006801917ba))) (q (q (w 0x315c1a240038002 0x91c01e8bdf0f7a 0x2f7400680010166 0x2c3e340038006) (w 0x2e3dc87b70e36 0x2f7c06c88590035 0x5e400585b517fa 0x224c32686690d4e)) (q (w 0x2e45281690c56 0xe5f7803b0005 0xbec11781d90151 0x2d40cc8197034a) (w 0x340008499050a 0x2ad4315864d001f 0xe00c8003003b 0xce421681b50fd5)))) (q (q (q (w 0x41d884bd183e 0x91c03b808e8033 0x3400080350166 0x2a010cbdd11c6) (w 0x262a005c2910192 0x17d444984e10036 0x27740e6401b82d2 0x2401f8339085a)) (q (w 0x12141b7801b0186 0x1ee403087bd019e 0x2f7c06c800b0eae 0x400688bf17fa) (w 0x2fbc5ee80030042 0x30e401a82688013 0x18ac34480010032 0x26d455a88930d4e))) (q (q (w 0xc005c7ed0fea 0x403a40198012 0x91c5e9822c8037 0x56c2b24021801a) (w 0xa1414381d3027e 0x177c1828093048a 0x29c02f82b700ca 0x49c0f0810702da)) (q (w 0x28c614809b0292 0x75c00d80b30196 0x2362011c001001a 0x64010802300ea) (w 0x18ac449864d0cd2 0x40048003156a 0x2ad4315864d001e 0xa442640038012)))))) (q (q (q (q (q (w 0x3e00980028013 0xec05985b50011 0x1012004c00102b2 0x2ff40678bdf090a) (w 0xec059800f003e 0x36400480010006 0x3752004c003003e 0x924018830d02e2)) (q (w 0x315c24d83450e72 0x1ef403087b70f6a 0x2cc006801f0012 0x2fbc00080030076) (w 0x1d22004c003003e 0x110c0338dd515c2 0x2ff40678bdf0b6a 0x40078107003e))) (q (q (w 0xc00482830d4a 0x66001801f17de 0x19c6ea8ae10e71 0x1ed2010c01f0886) (w 0x1edc00f802100fa 0x7c00c87c70f7e 0x240008003001e 0x37c23f8d0c8007)) (q (w 0x2cc01b802b0186 0xc226815904a6 0xd9c02340098002 0x260048bee801f) (w 0x29400380dd1b81 0x660008003050e 0x2600c803b0011 0x28fc008401991c6)))) (q (q (q (w 0x2400c80a5000e 0x10c29540078002 0x2600080b3001a 0x1eb43de8c5701d5) (w 0x40598bdf0012 0x5c0038005001a 0x2c409c400991c6 0x40018287194e)) (q (w 0x740048007004e 0x2ca004c03b0012 0x4600680010086 0x5e5f78001020d) (w 0x245f780010289 0x8600081be8033 0x84002801117b9 0x4600480190d4a))) (q (q (w 0x3752013c9e90e91 0x1ac2218585010e 0x33c24280030002 0x341c013802980f6) (w 0x2f7c0678bfd0b6a 0x70c0018273117e 0x1a9400880210002 0x8400280190012)) (q (w 0x1600c80090d4a 0x13a403f88ab1531 0x1f1c24285230102 0x43e08021048e) (w 0x343da87b90b72 0x27a439c40118f7a 0x2e2c5f787b50052 0x843e38bef04e6))))) (q (q (q (w 0x1efc35281c30022 0x6400287ad0f6e 0x238c00080090006 0x9401188d8800b) (w 0x224c334801b0016 0x740048005156a 0x260098005800a 0x1c352801f002d)) (q (w 0x29440024007800a 0x12ec026400b8006 0x224c4ce86a70ab2 0x42c06181690c56) (w 0x6ec06084e5001e 0x113406d80b311fa 0x546a18603001a 0x2fbc00080050006))) (q (q (w 0x7c0018d431342 0x238c0038009000a 0x260058005003e 0x9cc5f7400b8076) (w 0x350c0e1808b0126 0x1a94003801f0006 0x2c00080050012 0x25c002801f11c6)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h7 h15 h16 h39 h59 h79 h88 h89 h92 h95 h112 h115 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1074,(R u98 Z2154 98),Z3331⟩,⟨⟨Z332,Z4162,Z332,Z332⟩,(R u59 Z1351 59),Z2330,Z3642⟩,⟨Z606,(R (R Z1628 u31 31) u64 64),Z2719,Z3903⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u103 103),Z2966,Z4010⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4101,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1121 82),Z2209,Z3452⟩,⟨(R u1 Z417 1),Z1447,Z2374,Z3741⟩,⟨(R u15 Z632 15),(R u98 (R u65 Z1695 65) 98),Z2753,Z3927⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),Z3016,Z4029⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,Z1187,Z2242,Z3505⟩,⟨(R Z510 u66 66),Z1506,Z2499,Z3806⟩,⟨Z671,(R u39 Z1765 39),Z2795,Z3950⟩,⟨Z970,Z2025,(R u59 Z3080 59),Z4046⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z548,Z1534,(R u59 Z2614 59),Z3860⟩,⟨Z723,(R u98 Z1838 98),(R (R Z2909 u88 88) u128 128),Z3988⟩,⟨Z1037,Z2106,Z3222,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4086 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R u98 Z2163 98),Z3341⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4166,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2339,Z3684⟩,⟨(R Z614 u92 92),(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2990,Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2221 u123 123),Z3463⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R Z2378 u112 112),Z3759⟩,⟨Z650,(R u98 Z1732 98),Z2768,Z3933⟩,⟨Z934,(R u98 Z1950 98),(R u63 (R u59 Z3024 59) 63),Z4033⟩⟩,⟨⟨⟨Z194,(R Z4133 u112 112),Z194,Z194⟩,Z1192,Z2257,Z3536⟩,⟨(R u15 Z518 15),Z1512,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨Z698,(R (R Z1798 u103 103) u115 115),(R u127 Z2834 127),(R Z3955 u115 115)⟩,⟨(R u18 Z974 18),Z2056,Z3111,Z4050⟩⟩,⟨⟨⟨Z261,Z4150,Z261,Z261⟩,(R u18 Z1302 18),Z2306,Z3614⟩,⟨(R Z560 u79 79),Z1539,Z2653,Z3873⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z1850,(R u59 Z2915 59),Z3996⟩,⟨Z1051,Z2114,(R (R Z3226 u125 125) u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4092 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1093 18),Z2179,Z3375⟩,⟨Z388,Z1400,Z2344,Z3703⟩,⟨Z618,Z1659,Z2738,Z3915⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z2997,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,Z2228,Z3488⟩,⟨(R u65 Z447 65),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3763⟩,⟨Z654,(R u98 Z1739 98),Z2781,Z3937⟩,⟨Z941,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3031 59) 63),Z4037⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4137 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,Z2269,Z3543⟩,⟨(R u15 Z529 15),Z1516,(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z707,(R u34 Z1813 34),Z2859,Z3959⟩,⟨(R u82 Z999 82),(R (R Z2062 u103 103) u112 112),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4055⟩⟩,⟨⟨⟨Z281,(R Z4154 u115 115),Z281,Z281⟩,Z1311,Z2315,Z3619⟩,⟨Z575,Z1545,Z2690,Z3879⟩,⟨Z817,(R u39 Z1867 39),(R u59 Z2928 59),(R Z4000 u112 112)⟩,⟨Z1058,(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4097,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1108 82),(R Z2192 u47 47),Z3424⟩,⟨(R Z402 u88 88),Z1411,Z2362,Z3729⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),Z3921⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3007,Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1179 u88 88) u95 95),Z2235,Z3495⟩,⟨Z486,Z1501,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3794⟩,⟨(R Z666 u79 79),Z1746,Z2788,Z3944⟩,⟨Z960,(R u39 Z2016 39),Z3071,Z4042⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4141 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,Z2285,Z3568⟩,⟨Z541,Z1529,(R u59 Z2602 59),Z3842⟩,⟨Z719,(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨Z1023,Z2093,(R (R Z3200 u61 61) u64 64),(R Z4059 u115 115)⟩⟩,⟨⟨⟨Z293,Z4158,Z293,Z293⟩,Z1341,(R Z2326 u125 125),Z3635⟩,⟨Z595,Z1551,(R Z2696 u115 115),Z3899⟩,⟨(R (R Z827 u79 79) u112 112),Z1886,(R (R (R Z2961 u89 89) u123 123) u125 125),(R Z4006 u115 115)⟩,⟨Z1065,(R u34 Z2137 34),Z3321,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u98 Z2157 98),Z3335⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4163,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u59 Z1361 59),Z2331,Z3670⟩,⟨Z609,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3905⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u103 103),Z2972,Z4011⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1126 u88 88),(R Z2217 u123 123),Z3458⟩,⟨(R u1 Z420 1),Z1455,Z2375,Z3745⟩,⟨(R u15 Z633 15),(R u34 (R Z1729 u2 2) 34),Z2755,Z3929⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),Z3017,Z4030⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,Z1188,Z2247,Z3506⟩,⟨Z512,Z1507,(R Z2537 u115 115),Z3808⟩,⟨Z681,Z1770,Z2802,Z3951⟩,⟨(R u18 Z971 18),Z2028,(R u59 Z3081 59),Z4047⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1296 18),(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨Z554,Z1535,(R Z2617 u55 55),Z3861⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1839 98),(R (R Z2910 u88 88) u128 128),Z3990⟩,⟨Z1038,Z2109,Z3223,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2170,Z3353⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z4167,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2341,Z3686⟩,⟨(R Z615 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2727,(R Z3912 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2992,Z4015⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2222 u123 123),Z3464⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R Z2379 u112 112),Z3760⟩,⟨Z651,(R u98 Z1735 98),Z2776,(R Z3934 u115 115)⟩,⟨Z935,Z1955,(R u63 (R u59 Z3025 59) 63),Z4034⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4134 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,Z2258,Z3538⟩,⟨(R u15 Z519 15),Z1513,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z700,Z1799,(R u127 Z2841 127),Z3956⟩,⟨(R u18 Z981 18),(R (R Z2058 u103 103) u112 112),(R (R Z3118 u123 123) u128 128),Z4051⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4151,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1303 18),Z2309,Z3615⟩,⟨(R Z564 u79 79),Z1540,Z2654,Z3874⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1852,Z2922,Z3997⟩,⟨Z1052,Z2115,(R (R Z3227 u125 125) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u59 Z2180 59),Z3395⟩,⟨Z397,Z1401,Z2345,Z3724⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1663 1) 34),Z2739,Z3916⟩,⟨(R u82 Z902 82),(R u34 Z1923 34),Z2998,Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4121,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1168,Z2229,Z3489⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2446,Z3764⟩,⟨Z663,(R u98 Z1740 98),Z2782,Z3938⟩,⟨Z948,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3035 59) 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4138 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1202,(R Z2271 u112 112),Z3553⟩,⟨(R u15 Z530 15),Z1525,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z711,(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨(R u82 Z1000 82),Z2064,Z3177,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z282,(R Z4155 u115 115),Z282,Z282⟩,(R u82 Z1332 82),Z2317,Z3620⟩,⟨Z585,Z1546,Z2691,Z3881⟩,⟨Z820,(R u39 Z1868 39),Z2946,Z4003⟩,⟨Z1059,(R u34 Z2128 34),Z3317,(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4098,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1109 82),Z2197,Z3434⟩,⟨(R Z403 u88 88),Z1412,Z2363,Z3733⟩,⟨Z628,(R u98 (R u65 Z1689 65) 98),(R Z2750 u125 125),Z3923⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z3010,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4125,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1180 u88 88) u95 95),Z2236,Z3496⟩,⟨Z497,Z1502,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800⟩,⟨(R Z667 u79 79),(R u39 Z1752 39),Z2789,Z3945⟩,⟨(R Z965 u115 115),(R u39 Z2019 39),(R u59 Z3074 59),Z4043⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4142 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨Z542,Z1530,(R u59 Z2603 59),Z3848⟩,⟨Z720,(R u98 Z1829 98),Z2897,Z3985⟩,⟨Z1025,Z2096,(R (R Z3201 u61 61) u64 64),Z4060⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4159,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u59 Z1345 59),(R Z2327 u125 125),Z3637⟩,⟨Z596,Z1552,(R Z2697 u115 115),Z3900⟩,⟨(R (R Z828 u79 79) u112 112),Z1887,(R (R Z2962 u89 89) u123 123),Z4007⟩,⟨Z1069,(R u98 Z2145 98),Z3325,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4084,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1077 18),(R u98 Z2160 98),Z3337⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4164,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2332,Z3680⟩,⟨(R Z612 u92 92),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2978,Z4012⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R Z2219 u123 123),Z3460⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R Z2376 u112 112),Z3756⟩,⟨(R u15 Z634 15),(R u98 Z1730 98),Z2761,Z3930⟩,⟨Z917,(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63),Z4031⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,Z2252,Z3521⟩,⟨(R u15 Z513 15),Z1509,(R Z2538 u115 115),Z3810⟩,⟨(R Z694 u16 16),Z1781,Z2804,(R Z3952 u112 112)⟩,⟨(R u18 Z972 18),Z2031,Z3091,Z4048⟩⟩,⟨⟨⟨Z244,Z4148,Z244,Z244⟩,(R u18 Z1297 18),Z2303,Z3604⟩,⟨Z558,Z1536,Z2647,Z3866⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1840 98),(R (R Z2911 u88 88) u128 128),Z3992⟩,⟨Z1039,Z2111,(R (R Z3224 u125 125) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1088 18),(R u59 Z2173 59),Z3359⟩,⟨(R (R Z378 u7 7) u16 16),Z1395,Z2342,Z3688⟩,⟨(R Z616 u92 92),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2733,Z3913⟩,⟨(R u18 Z887 18),(R u34 Z1917 34),Z2994,Z4016⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4118 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2223,Z3465⟩,⟨(R u65 Z441 65),Z1481,(R Z2381 u112 112),Z3761⟩,⟨Z652,(R u98 Z1736 98),Z2778,Z3935⟩,⟨Z936,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u59 Z3029 59) 63),Z4035⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4135 u112 112) u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,Z2259,Z3540⟩,⟨(R u15 Z524 15),Z1514,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z701,(R u34 Z1801 34),(R u127 Z2847 127),Z3957⟩,⟨(R u18 Z984 18),(R (R Z2059 u103 103) u112 112),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4052⟩⟩,⟨⟨⟨Z275,Z4152,Z275,Z275⟩,(R u18 Z1305 18),Z2311,Z3617⟩,⟨Z565,Z1541,Z2664,Z3875⟩,⟨Z814,(R u39 Z1854 39),(R u59 Z2926 59),Z3998⟩,⟨Z1053,Z2117,(R Z3228 u125 125),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4095,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1095 18),(R u59 Z2186 59),Z3397⟩,⟨(R Z400 u88 88),Z1406,Z2354,Z3725⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1666 1) 34),Z2745,Z3917⟩,⟨(R u82 Z903 82),(R u34 Z1924 34),Z3003,Z4021⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4122,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1176 u88 88) u95 95),Z2230,Z3491⟩,⟨(R Z455 u89 89),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨Z664,(R u98 Z1742 98),Z2783,Z3939⟩,⟨Z949,Z2011,(R u63 (R u59 Z3036 59) 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4139 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,(R Z2275 u112 112),Z3560⟩,⟨(R u15 Z531 15),Z1527,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z713,(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R u82 Z1012 82),Z2088,(R (R Z3198 u61 61) u64 64),Z4057⟩⟩,⟨⟨⟨Z287,(R Z4156 u115 115),Z287,Z287⟩,(R u82 Z1334 82),(R Z2323 u125 125),Z3632⟩,⟨(R Z588 u16 16),Z1547,Z2692,Z3895⟩,⟨(R (R Z825 u79 79) u112 112),Z1872,(R (R Z2959 u123 123) u125 125),Z4004⟩,⟨Z1063,(R u34 Z2131 34),Z3318,Z4074⟩⟩⟩,⟨⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u82 Z1119 82),Z2200,Z3445⟩,⟨(R Z404 u88 88),Z1413,Z2364,Z3735⟩,⟨(R u15 Z630 15),(R u98 (R u65 Z1692 65) 98),(R Z2751 u125 125),Z3924⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3013,Z4027⟩⟩,⟨⟨⟨Z172,(R Z4127 u115 115),Z172,Z172⟩,(R Z1181 u95 95),Z2240,Z3498⟩,⟨Z498,Z1503,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3801⟩,⟨(R Z668 u79 79),(R u39 Z1763 39),Z2793,Z3946⟩,⟨(R Z966 u115 115),(R u39 Z2020 39),(R u59 Z3075 59),(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1288,(R Z2298 u47 47),Z3589⟩,⟨Z546,Z1532,(R u59 Z2608 59),Z3849⟩,⟨Z721,(R u98 Z1836 98),(R Z2906 u128 128),Z3986⟩,⟨Z1027,Z2102,Z3220,Z4061⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1349,(R Z2328 u125 125),Z3639⟩,⟨Z598,Z1606,Z2700,Z3901⟩,⟨Z830,Z1888,(R (R (R Z2964 u89 89) u123 123) u125 125),Z4008⟩,⟨Z1070,(R u98 Z2148 98),Z3327,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4085 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u98 Z2161 98),Z3339⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4165,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2333,Z3682⟩,⟨Z613,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2989,Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4115 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1150 u7 7) u31 31),(R Z2220 u123 123),Z3462⟩,⟨(R u1 Z423 1),(R (R Z1470 u31 31) u61 61),(R Z2377 u112 112),Z3758⟩,⟨Z643,(R u98 Z1731 98),Z2762,(R Z3931 u112 112)⟩,⟨Z924,(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63),Z4032⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1191,Z2253,Z3524⟩,⟨(R u15 Z517 15),Z1510,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R Z695 u16 16),(R (R Z1795 u103 103) u115 115),Z2805,Z3954⟩,⟨(R u18 Z973 18),Z2053,(R Z3097 u64 64),Z4049⟩⟩,⟨⟨⟨Z249,Z4149,Z249,Z249⟩,(R u18 Z1299 18),Z2304,Z3613⟩,⟨(R Z559 u79 79),Z1538,Z2652,Z3868⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1841 98),Z2912,Z3995⟩,⟨Z1046,Z2112,(R (R Z3225 u125 125) u128 128),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4091 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1089 18),(R u59 Z2178 59),Z3366⟩,⟨Z386,Z1399,Z2343,Z3697⟩,⟨(R Z617 u92 92),(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2736,Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z2995,Z4017⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2224,Z3467⟩,⟨(R u65 Z443 65),(R (R (R Z1495 u89 89) u95 95) u125 125),(R u127 Z2420 127),Z3762⟩,⟨Z653,(R u98 Z1737 98),Z2779,Z3936⟩,⟨Z938,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u63 (R u59 Z3030 59) 63),Z4036⟩⟩,⟨⟨⟨(R Z218 u7 7),(R Z4136 u112 112),(R Z218 u7 7),(R Z218 u7 7)⟩,Z1199,Z2265,Z3542⟩,⟨(R u15 Z525 15),Z1515,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨Z702,(R u34 Z1810 34),(R (R Z2855 u103 103) u115 115),Z3958⟩,⟨(R u18 Z985 18),(R (R Z2061 u103 103) u112 112),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4054⟩⟩,⟨⟨⟨Z276,(R Z4153 u115 115),Z276,Z276⟩,(R u18 Z1306 18),Z2313,Z3618⟩,⟨Z569,Z1542,Z2671,Z3878⟩,⟨Z815,(R u39 Z1866 39),(R u59 Z2927 59),(R Z3999 u112 112)⟩,⟨Z1057,(R u34 Z2119 34),(R u127 Z3260 127),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),(R u59 Z2190 59),Z3422⟩,⟨Z401,Z1407,Z2361,Z3726⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),Z3918⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3004,Z4023⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u88 88) u95 95),Z2233,Z3493⟩,⟨Z459,Z1500,(R (R Z2457 u16 16) u47 47),Z3793⟩,⟨(R Z665 u79 79),(R u98 (R Z1745 u66 66) 98),Z2787,Z3942⟩,⟨Z951,(R u39 Z2013 39),(R u63 (R u59 Z3037 59) 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4140 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,Z2276,Z3561⟩,⟨Z536,Z1528,(R u59 Z2596 59),Z3832⟩,⟨Z718,(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R (R Z1021 u88 88) u92 92),Z2091,(R (R Z3199 u61 61) u64 64),Z4058⟩⟩,⟨⟨⟨Z288,(R Z4157 u115 115),Z288,Z288⟩,(R (R Z1337 u89 89) u92 92),(R Z2325 u125 125),Z3633⟩,⟨Z592,Z1548,Z2693,Z3896⟩,⟨(R (R Z826 u79 79) u112 112),Z1877,(R (R (R Z2960 u89 89) u123 123) u125 125),(R Z4005 u115 115)⟩,⟨Z1064,(R u34 Z2132 34),Z3319,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1120 82),Z2203,Z3451⟩,⟨(R Z405 u88 88),Z1418,Z2365,Z3738⟩,⟨(R u15 Z631 15),(R u98 (R u65 Z1694 65) 98),(R Z2752 u125 125),Z3925⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z3015,(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z176,Z4128,Z176,Z176⟩,Z1184,Z2241,Z3500⟩,⟨(R Z509 u66 66),Z1504,Z2488,Z3803⟩,⟨(R Z670 u79 79),(R u39 Z1764 39),Z2794,Z3948⟩,⟨(R Z967 u115 115),(R u39 Z2021 39),(R u59 Z3079 59),Z4045⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z547,Z1533,(R u59 Z2609 59),Z3854⟩,⟨Z722,(R u98 Z1837 98),(R (R Z2907 u88 88) u128 128),Z3987⟩,⟨Z1032,Z2103,Z3221,Z4062⟩⟩,⟨⟨⟨Z329,Z4161,Z329,Z329⟩,(R u59 Z1350 59),Z2329,Z3641⟩,⟨Z604,Z1617,Z2710,Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2965,Z4009⟩,⟨Z1072,(R u98 Z2151 98),Z3328,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

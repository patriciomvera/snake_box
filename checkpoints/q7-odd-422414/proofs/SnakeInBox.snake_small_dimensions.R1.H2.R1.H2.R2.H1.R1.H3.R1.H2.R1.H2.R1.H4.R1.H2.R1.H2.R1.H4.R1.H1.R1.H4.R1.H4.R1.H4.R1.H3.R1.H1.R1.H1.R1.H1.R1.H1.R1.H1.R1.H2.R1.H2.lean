import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128655746220096) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446959) (lf 114912858284177) (lf 16712106216)) (node (lf 113811198697611) (lf 9002857885867424759956) (lf 104575551798932480008470554) (lf 3277107)) (node (lf 50031738707979) (lf 846779546229620890) (lf 62129454243913) (lf 3457387)) (node (lf 15637749927) (lf 5436416071) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 106114751733905) (lf 63227757748243) (lf 139104127525053)) (node (lf 82814444134824463330082835) (lf 1515577) (lf 68725718605853) (lf 3522875)) (node (lf 10478164998020038557708) (lf 106115557187765) (lf 1117024664621465768) (lf 3539315)) (node (lf 96218878664843) (lf 12175256455500821782538) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 5973385299) (lf 3285391)) (node (lf 1237015) (lf 106115288719541) (lf 6376087639) (lf 3408207)) (node (lf 1482921) (lf 1581121) (lf 1941613) (lf 3441021)) (node (lf 11879686315) (lf 5167996941) (lf 133605831098546) (lf 100067235512366))) (node (node (lf 24740957921293) (lf 1482805) (lf 12617996333166656798742) (lf 3178789)) (node (lf 963870386017198226) (lf 9150449853405299277976) (lf 57731273482279) (lf 3490139)) (node (lf 100617059360903) (lf 47834058006599) (lf 1080994218401956012) (lf 113259361976336)) (node (lf 1360113478899417102) (lf 12322848423588720623686) (lf 139104664576181) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 138551351017536) (lf 9799024774) (lf 9799024774)) (lf 62126769446953) (lf 14027432081) (lf 16712007864)) (node (lf 927837190414786694) (lf 1396146674501828630) (lf 12765570287405265141786) (lf 3359031)) (node (lf 120407060603019) (lf 35738222026797) (lf 66528037642313) (lf 3285391)) (node (lf 15637881001) (lf 14027399367) (lf 13577380161132188991568) (lf 136349643374616))) (node (node (node (lf 22541666230281) (lf 128657491050586) (lf 22541666230281) (lf 22541666230281)) (lf 7084346957107568115856) (lf 133605092925651) (lf 139104060407996)) (node (lf 10403111059) (lf 35737953558569) (lf 14832853197) (lf 3440961)) (node (lf 14832607389) (lf 103916399665309) (lf 59930564976683) (lf 3252619)) (node (lf 102816082649227) (lf 120410282221707) (lf 1666395641519816786) (lf 1490998))) (node (node (node (lf 9597722763) (lf 138554572243056) (lf 9597722763) (lf 9597722763)) (lf 11289920815357093109778) (lf 7852499029) (lf 3416479)) (node (lf 47832447000599) (lf 136902151184567) (lf 1802448) (lf 3539279)) (node (lf 30239724216359) (lf 1441222253865304112) (lf 68727060930637) (lf 3383707)) (node (lf 12685025453) (lf 14027432139) (lf 66528306159669) (lf 119858445107246))) (node (node (lf 918828892453707914) (lf 4094107701) (lf 14430126230) (lf 3309861)) (node (lf 48932092846089) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3162467)) (node (lf 1035923583082487942) (lf 56630151012359) (lf 1974503) (lf 131951059927056)) (node (lf 11879702699) (lf 114912858300615) (lf 139104664330421) (lf 117660227125306)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 132503030849709) (lf 132505178546321) (lf 68727329366077)) (node (lf 10035389090457605734408) (lf 101717107957911) (lf 120410684874907) (lf 3506487)) (node (lf 837755303000948874) (lf 68723570860061) (lf 136905372803303) (lf 3457393)) (node (lf 58827831877675) (lf 15638012041) (lf 16175177961) (lf 102265050841116))) (node (node (node (lf 110510650499207) (lf 138553095848026) (lf 110510650499207) (lf 110510650499207)) (lf 8855301943827497287824) (lf 120410953375891) (lf 8658067569)) (node (lf 14161240211) (lf 35737953542169) (lf 139103053766861) (lf 3178821)) (node (lf 1286289) (lf 139100906021021) (lf 1630362445917274154) (lf 3449251)) (node (lf 1053937981860438154) (lf 129207314768011) (lf 134706483716307) (lf 1753174))) (node (node (lf 10403045515) (lf 102816619585683) (lf 14832803989) (lf 3547567)) (node (lf 118207768879251) (lf 136902151184565) (lf 194621209362531) (lf 3408215)) (node (lf 56628540203047) (lf 12953526449) (lf 139104396091627) (lf 3506559)) (node (lf 15906218125) (lf 14832771277) (lf 68727597867093) (lf 102266795671606))) (node (node (lf 25839664226311) (lf 12416622771) (lf 66526426882133) (lf 3309867)) (node (lf 12416393367) (lf 103916399648939) (lf 128108608643271) (lf 3424615)) (node (lf 3825541159) (lf 127008023060679) (lf 1925327) (lf 85772107743256)) (node (lf 792729753094504590) (lf 936862535504150670) (lf 1135043461982617780) (lf 131953878499386)))) (node (node (node (node (lf 11208302727) (lf 138552290541646) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 63227757764691) (lf 14020102025498287898684)) (node (lf 3422740499) (lf 101167352135846) (lf 120960977551514) (lf 3391803)) (node (lf 981886983751221386) (lf 68723839311917) (lf 136905372803273) (lf 3391859)) (node (lf 58827831861259) (lf 58829979639883) (lf 16175145137) (lf 119857237147676))) (node (node (node (lf 756688309946753158) (lf 136354877866086) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225878454323) (lf 981902380739747986) (lf 8657969217)) (node (lf 46731190542357) (lf 66524816023593) (lf 16980353229) (lf 3162439)) (node (lf 1581201) (lf 139100905906333) (lf 130307900334251) (lf 3219847)) (node (lf 4094009387) (lf 1053962173263995018) (lf 134156727894226) (lf 1966192))) (node (node (lf 13624369291) (lf 837769598330101906) (lf 52232775721031) (lf 3391763)) (node (lf 118209782145171) (lf 136902151184537) (lf 16242229475) (lf 3359067)) (node (lf 100617059377319) (lf 1745097) (lf 139104396091565) (lf 95667175669776)) (node (lf 26941189349391) (lf 1695823) (lf 139104933028083) (lf 126456051843126))) (node (node (lf 96216999387275) (lf 12685090997) (lf 66526426767385) (lf 3457327)) (node (lf 50029725442067) (lf 846779546229620890) (lf 15504007335) (lf 3309929)) (node (lf 7046897705) (lf 118211393151111) (lf 1695919) (lf 105563317338136)) (node (lf 35737416622121) (lf 12396576851988690042896) (lf 13872528070710125199416) (lf 113262583201856))))) (node (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 16174948559) (lf 136905574121656)) (node (lf 783705509597364358) (lf 1499191) (lf 12765570287955625000986) (lf 3309875)) (node (lf 10404224881745549475850) (lf 102816283967642) (lf 62129454243881) (lf 3178861)) (node (lf 12416589993) (lf 5973286983) (lf 70926084153425) (lf 128653061865496))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 132504104607913) (lf 63228026183699) (lf 139104597410012)) (node (lf 10403094675) (lf 35737953558581) (lf 68725718556701) (lf 3350935)) (node (lf 12684861595) (lf 106115557187757) (lf 1080992019110232232) (lf 3277173)) (node (lf 102815948431499) (lf 12175328513094859710474) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 138554169589866) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 6241820755) (lf 3293443)) (node (lf 30238247673875) (lf 136901614297269) (lf 6376087631) (lf 3440975)) (node (lf 1482925) (lf 35738222010417) (lf 68727060930667) (lf 3473789)) (node (lf 12684992683) (lf 6241787981) (lf 2007157) (lf 105564793733166))) (node (node (lf 42333143965709) (lf 3825639475) (lf 12617996332616565440534) (lf 3195173)) (node (lf 963870386017198214) (lf 1531963) (lf 57731273252903) (lf 3539291)) (node (lf 127005875364007) (lf 56630687899719) (lf 1135037413930401964) (lf 119856431841296)) (node (lf 1360113478899384334) (lf 12322848423588720623630) (lf 139104933028053) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 117661569302606) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 132505178579089) (lf 136905574121656)) (node (lf 1187857) (lf 1396146674501730326) (lf 121510733439179) (lf 3408183)) (node (lf 120409073885339) (lf 35738222026781) (lf 66528037642281) (lf 3375473)) (node (lf 15637749897) (lf 15638012103) (lf 13577380161132188991536) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 131956025983066) (lf 40133852274697) (lf 40133852274697)) (lf 8855301943827497320616) (lf 133605361361107) (lf 1056863)) (node (lf 12013723795) (lf 35737953558553) (lf 16980353243) (lf 3473729)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 58830516477995) (lf 3375481)) (node (lf 129205167055019) (lf 129206375243915) (lf 1666395641519816754) (lf 1523770))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 102816619602099) (lf 14832804051) (lf 3449251)) (node (lf 47832446984211) (lf 136901614297257) (lf 1859683) (lf 3244369)) (node (lf 56628003282983) (lf 1441222253865271344) (lf 68727060930605) (lf 3408255)) (node (lf 15906250925) (lf 14832738507) (lf 68727329415253) (lf 131953073193006))) (node (node (lf 918828892453732493) (lf 7852204085) (lf 118211594469526) (lf 3326245)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3342691)) (node (lf 1035927981128999046) (lf 56630687883271) (lf 1974479) (lf 133050571571216)) (node (lf 11879702695) (lf 14027448523) (lf 1135043461982863540) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 106114751783081) (lf 16174948497) (lf 14020102025498824900700)) (node (lf 11879456905) (lf 101717107859607) (lf 120960977617098) (lf 3522871)) (node (lf 981870491076804746) (lf 35738221977629) (lf 136904835915977) (lf 3482023)) (node (lf 32438747488267) (lf 1044949476249747592) (lf 16175177937) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 133605092909203) (lf 8658067521)) (node (lf 14161436819) (lf 66524816023605) (lf 139103053766813) (lf 3227973)) (node (lf 1581213) (lf 139101174472885) (lf 1630361895557480490) (lf 3473785)) (node (lf 1053944578930204810) (lf 1053962173398221003) (lf 134706483716275) (lf 1785946))) (node (node (lf 11476787339) (lf 133603213631667) (lf 16443416725) (lf 3383707)) (node (lf 100615582834823) (lf 136901614280857) (lf 194621209395299) (lf 3424599)) (node (lf 56628003266567) (lf 106115490054320) (lf 139104127639757) (lf 3539327)) (node (lf 8707709976289488486540) (lf 15906513101) (lf 68727597867061) (lf 105565330604086))) (node (node (lf 43433863553039) (lf 12685058227) (lf 66526426882121) (lf 3359023)) (node (lf 828746454143238280) (lf 103916399648923) (lf 15638257831) (lf 3457383)) (node (lf 3825606697) (lf 118210990497927) (lf 1925295) (lf 1245208)) (node (lf 1450033) (lf 1712209) (lf 2039929) (lf 133053390143546)))) (node (node (node (node (lf 10134610055) (lf 119861129461846) (lf 10134610055) (lf 10134610055)) (lf 106114751766673) (lf 63228026200147) (lf 139104664527069)) (node (lf 5570224147) (lf 101167352135830) (lf 990912328639266970) (lf 3440955)) (node (lf 1286173) (lf 68723839311901) (lf 136905372803241) (lf 3424627)) (node (lf 10994520702001000833034) (lf 50033081278475) (lf 132507057856721) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225475784723) (lf 1089988771796639890) (lf 3162371)) (node (lf 954848893111279762) (lf 66524816023577) (lf 14832738461) (lf 3244363)) (node (lf 105563586494608) (lf 7084401006900703232156) (lf 130307900137643) (lf 3375485)) (node (lf 4094042157) (lf 5436448843) (lf 134156727894194) (lf 1982578))) (node (node (lf 13624500363) (lf 1089973376620331187) (lf 52232641470535) (lf 3490073)) (node (lf 118209782145159) (lf 136901614182553) (lf 16242262243) (lf 3391835)) (node (lf 96218610196615) (lf 1745101) (lf 132507057627309) (lf 100065222246416)) (node (lf 26941189316623) (lf 44535523139655) (lf 136905641320661) (lf 128655075131446))) (node (node (lf 113809185431691) (lf 16443187381) (lf 1794139) (lf 3506479)) (node (lf 32437539397643) (lf 103366643826858) (lf 1044962122311188646) (lf 3342697)) (node (lf 11879653543) (lf 127008023044231) (lf 1080992568866095278) (lf 113259898847256)) (node (lf 26941189333009) (lf 14027448525) (lf 13872528070710125068344) (lf 117660629778496))))) (node (node (node (node (node (lf 1204359) (lf 133053792796736) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 14027448465) (lf 16712106168)) (node (lf 927820697673220230) (lf 31339772796967) (lf 12765570287955624935450) (lf 3391797)) (node (lf 102814874558611) (lf 1548349) (lf 66527500755017) (lf 3244397)) (node (lf 15637815465) (lf 7047028807) (lf 70926084153393) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 12470512453668838203410) (lf 139104597409980)) (node (lf 12013707411) (lf 31339772813337) (lf 68725718491165) (lf 3375425)) (node (lf 14832345243) (lf 106115557187741) (lf 1925227) (lf 3309941)) (node (lf 129205167038635) (lf 120410416455883) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 11289668611578937106450) (lf 7852433491) (lf 3326211)) (node (lf 47830433718291) (lf 106115288719529) (lf 6376054863) (lf 3457359)) (node (lf 12081004712) (lf 11806492703664571351088) (lf 68726792478797) (lf 3539325)) (node (lf 11611234445) (lf 7315529805) (lf 68727597867123) (lf 113261375242286))) (node (node (lf 95117487743115) (lf 4094074931) (lf 118211661586583) (lf 3227941)) (node (lf 963870385950048390) (lf 33539064487979) (lf 56631493189671) (lf 3318163)) (node (lf 127005875298439) (lf 56630687948871) (lf 1135039063399170220) (lf 126453501706256)) (node (lf 1360112928808026126) (lf 12322848423588720590862) (lf 139104933028021) (lf 105565599039546)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 106114751783085) (lf 16174948553) (lf 2072701)) (node (lf 10035389090457605750796) (lf 1396146124410372118) (lf 121510733439131) (lf 3424567)) (node (lf 120409073868947) (lf 68723839311931) (lf 13282196222757367775272) (lf 3408241)) (node (lf 1400875) (lf 13490512009) (lf 13577380161132188794928) (lf 1277980))) (node (node (node (lf 84122371432583) (lf 133055537627226) (lf 84122371432583) (lf 84122371432583)) (lf 8855234388183685070992) (lf 120410819158163) (lf 25636634718)) (node (lf 14161207443) (lf 66524816023607) (lf 14832853149) (lf 3522881)) (node (lf 10537345169) (lf 103916399599773) (lf 1630362445917470794) (lf 3408249)) (node (lf 129205167022219) (lf 129207314800843) (lf 1666395641519685682) (lf 1572928))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 133602945179827) (lf 16443416787) (lf 3482023)) (node (lf 47832446984199) (lf 136901614297241) (lf 63229100089443) (lf 3162451)) (node (lf 56628540153895) (lf 12953559225) (lf 13429788191944845393964) (lf 3441023)) (node (lf 12684992653) (lf 15906480331) (lf 68727329415221) (lf 133052584837166))) (node (node (lf 1171471) (lf 7852236853) (lf 14430027926) (lf 3162407)) (node (lf 10330573028832560988168) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3359079)) (node (lf 1384489) (lf 12027664488512367419398) (lf 1974447) (lf 136349106503696)) (node (lf 11745452199) (lf 14027448519) (lf 1117027414004367540) (lf 126456320278586)))) (node (node (node (node (lf 4764917767) (lf 133054732320846) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 8855378520966094717072) (lf 14020102025498824900668)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 990912328639266970) (lf 3211577)) (node (lf 981886983818403986) (lf 68723839311925) (lf 136904835915945) (lf 3539313)) (node (lf 58827831894059) (lf 1663051) (lf 16175177905) (lf 113260167282716))) (node (node (node (lf 110512261111943) (lf 131956831289446) (lf 110512261111943) (lf 110512261111943)) (lf 32439284441139) (lf 133605361344659) (lf 8658034801)) (node (lf 15944596496403) (lf 66524279119897) (lf 16980353237) (lf 3293509)) (node (lf 1253521) (lf 139101174472877) (lf 15906726091) (lf 3539321)) (node (lf 1417261) (lf 981897982156300426) (lf 134706483585203) (lf 1884262))) (node (node (lf 13624270987) (lf 133602945163411) (lf 1761367) (lf 3490065)) (node (lf 118207768879239) (lf 106115288604825) (lf 133606435250403) (lf 3490135)) (node (lf 10847144907794660253702) (lf 178126521466952) (lf 139104127639725) (lf 85771570872336)) (node (lf 1433647) (lf 15906611405) (lf 13724918087124272185396) (lf 113261912113206))) (node (node (lf 43433863536651) (lf 12148170901) (lf 66526426882073) (lf 3408175)) (node (lf 1269787) (lf 103916399583387) (lf 128108608413863) (lf 3539303)) (node (lf 7046832169) (lf 127007083520135) (lf 1892559) (lf 100065759117336)) (node (lf 35737416622125) (lf 62127843434513) (lf 66528306077753) (lf 136351925076026)))) (node (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 63227623530515) (lf 139104664527037)) (node (lf 3422773267) (lf 101167352037526) (lf 120410617757850) (lf 3473723)) (node (lf 10478164998020038606868) (lf 68723570810909) (lf 132506789159081) (lf 3473779)) (node (lf 10994736881380184383498) (lf 58829174300683) (lf 132507057856689) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284424723) (lf 1089990970819895442) (lf 3187075)) (node (lf 954862087250813074) (lf 66524279021593) (lf 16980353181) (lf 3342667)) (node (lf 160532187676712) (lf 9298010295745849426076) (lf 15772442795) (lf 3391869)) (node (lf 7315267629) (lf 6241755211) (lf 134156727763122) (lf 2031736))) (node (node (lf 7453250302387237781643) (lf 1089971177462849682) (lf 12617996333166656897094) (lf 3244315)) (node (lf 819738705199775878) (lf 7084382990303170461848) (lf 1892455) (lf 3440987)) (node (lf 100616656707719) (lf 14228750536) (lf 139104127393965) (lf 102264245534736)) (node (lf 25841409253391) (lf 52232104534087) (lf 136905641320629) (lf 131953610063926))) (node (node (lf 96216999387271) (lf 16443220149) (lf 51133398278171) (lf 3522863)) (node (lf 50031738724379) (lf 103366643826842) (lf 1908841) (lf 3359083)) (node (lf 12416524455) (lf 1035941177416278150) (lf 1974385) (lf 117657945423896)) (node (lf 62125695688745) (lf 114912858316945) (lf 13872528070709319761976) (lf 119859653066816))))) (node (node (node (node (node (lf 1204363) (lf 136352327729216) (lf 1204363) (lf 1204363)) (lf 62125695672337) (lf 16174948557) (lf 136905574121656)) (node (lf 927837190414786698) (lf 1396146674501828646) (lf 12765561280206010400794) (lf 3522869)) (node (lf 102814874558603) (lf 35738222026805) (lf 66527500754985) (lf 3342701)) (node (lf 12416524425) (lf 7047094345) (lf 62129454063665) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 126458467762266) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607889) (lf 120410953392339) (lf 139104597278908)) (node (lf 14161191059) (lf 66524279136309) (lf 14832853205) (lf 3408193)) (node (lf 121508719730843) (lf 139101174472891) (lf 59930565173291) (lf 3342709)) (node (lf 129204227498123) (lf 129207314784459) (lf 63228563054643) (lf 1425454))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 11289920813158069854226) (lf 7852466261) (lf 3350935)) (node (lf 47830433718279) (lf 106115288719513) (lf 1810641) (lf 3490127)) (node (lf 1368103) (lf 1441222253865304120) (lf 68726792478765) (lf 3359103)) (node (lf 15906218155) (lf 7315628109) (lf 66528306159701) (lf 117659421818926))) (node (node (lf 95118293049483) (lf 3557187605) (lf 14430126278) (lf 3260709)) (node (lf 1253401) (lf 33539064422427) (lf 1612345848116297798) (lf 3514795)) (node (lf 819750800968704134) (lf 47834057990151) (lf 1974507) (lf 128652524994576)) (node (lf 97318524510375) (lf 12322848423038629232654) (lf 136905641074869) (lf 113262180548666)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 97318524526737) (lf 14027399313) (lf 68727329366109)) (node (lf 10035389090457605750792) (lf 101717107957927) (lf 121510733373595) (lf 3473719)) (node (lf 120409073868939) (lf 33539064504349) (lf 13282196226605859799080) (lf 3441009)) (node (lf 58827026571307) (lf 15638077641) (lf 13577380161131920359472) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 136354072559706) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827497320592) (lf 133605361377491) (lf 8658067577)) (node (lf 12013756563) (lf 66524279136281) (lf 139103053766869) (lf 3547567)) (node (lf 1286297) (lf 139100906021037) (lf 1630362445917470762) (lf 3424633)) (node (lf 837765199746654346) (lf 120410416439435) (lf 1666395090623021106) (lf 1687630))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 16443482325) (lf 3514795)) (node (lf 100615582834835) (lf 106115288703129) (lf 194620672491619) (lf 3359063)) (node (lf 30239724199943) (lf 12953559217) (lf 13429788193594314162220) (lf 3473791)) (node (lf 15906349229) (lf 13758980237) (lf 64329148440629) (lf 136351119769646))) (node (node (lf 25839664226315) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3162411)) (node (lf 10268893321) (lf 1414162721943142426) (lf 15638257891) (lf 3408231)) (node (lf 3288670247) (lf 118211393167559) (lf 1925351) (lf 138548129792016)) (node (lf 11745452175) (lf 14027448463) (lf 1135041812513849524) (lf 128655343566906)))) (node (node (node (node (lf 10134560903) (lf 136353267253326) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 1728595) (lf 14020102025498824769596)) (node (lf 1204243) (lf 828762948696850582) (lf 120960977617050) (lf 3359035)) (node (lf 981886983818403978) (lf 35738221912093) (lf 128108608430249) (lf 3359091)) (node (lf 58827026554891) (lf 58829174317131) (lf 16175145169) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 133056342933606) (lf 110512261177481) (lf 110512261177481)) (lf 63225610018867) (lf 1089990970954121427) (lf 8658034753)) (node (lf 29139004497941) (lf 35737953443865) (lf 14832803997) (lf 3342661)) (node (lf 1581209) (lf 139101174472861) (lf 15906726059) (lf 3187075)) (node (lf 3288703019) (lf 1053955576194228362) (lf 133605898215603) (lf 1917034))) (node (node (lf 11476885643) (lf 133603213598867) (lf 52232775721043) (lf 3522833)) (node (lf 118209782161559) (lf 136902151184553) (lf 15705358563) (lf 3539287)) (node (lf 10847144912192706764806) (lf 1679561) (lf 139104396091597) (lf 1179664)) (node (lf 26941189349415) (lf 14832738445) (lf 13724936103172250435636) (lf 119858981978166))) (node (node (lf 43433863536647) (lf 16443154611) (lf 66526426865689) (lf 3440943)) (node (lf 32437539397651) (lf 102816351084699) (lf 15504007367) (lf 3211625)) (node (lf 3825541129) (lf 127008023109831) (lf 1892527) (lf 102264782405656)) (node (lf 26941189365777) (lf 62127843385361) (lf 13872528070710125199448) (lf 138550948364346)))) (node (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 63228026216531) (lf 139104664395965)) (node (lf 5570453523) (lf 100617260679318) (lf 1810525) (lf 3506491)) (node (lf 10478164998020038606860) (lf 68723570745373) (lf 136904835670185) (lf 3506547)) (node (lf 102816082665643) (lf 58829979607051) (lf 132507057660081) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 1089990970954113170) (lf 3227907)) (node (lf 954862087519248530) (lf 94300641405253634983526424) (lf 9298154428528259072156) (lf 3359055)) (node (lf 1417385) (lf 9298023808193998979228) (lf 1062978719843958954) (lf 3416479)) (node (lf 7315365933) (lf 7315497035) (lf 1099011914909499570) (lf 2064508))) (node (node (lf 15944059559947) (lf 1089973376486105234) (lf 12617996333166656897046) (lf 3522845)) (node (lf 963853893275631750) (lf 9150418326558640242840) (lf 57731273482311) (lf 3473755)) (node (lf 127005875314855) (lf 1630279) (lf 1135039063399416012) (lf 105562780467216)) (node (lf 1360113478899417126) (lf 43435743043599) (lf 139104664576213) (lf 133053121708086))) (node (node (lf 113809185431687) (lf 16443154581) (lf 12765570287955625001034) (lf 3162419)) (node (lf 50031738707987) (lf 103366643761306) (lf 66528037642343) (lf 3391851)) (node (lf 11342766217) (lf 1646665) (lf 70926084186217) (lf 119856968712216)) (node (lf 35737416622097) (lf 14027448521) (lf 136905641238713) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0a428c42f08cd 0x1d7a429c2030416 0x1d6642987590402 0x163a429c35f08cd) (w 0x1d2437648558eb2 0x215e39886768ddb 0x20a42cc7490d49 0x2a417e485b80a6)) (q (w 0x217e32886ac90bb 0x1cba430c0f505f9 0x219635488638e62 0x1cbe39787310e1d) (w 0x19ca433c20b0695 0x13fc2fb48698e92 0x21b63a8862c90d7 0x21be32987470c59))) (q (q (w 0x1d2439548718e56 0x21d615d85fa90e7 0x21ac27386ed0e55 0x1d2434b487789fe) (w 0x1ad437286688d2f 0x17ea43cc355027a 0x1934379487b90e2 0xa6a43fc4ed10fb)) (q (w 0x21c4435488182fa 0x216642c86729107 0x124a439c8730d11 0x21c42fc4885875a) (w 0x22262178492910f 0x1d1c445c7490e15 0x1d1e27f862d0b1e 0xff61fe840106b9)))) (q (q (q (w 0x153433287290e09 0x1b9c32a4401827a 0x19560a881de8a9b 0x223607a818d05fd) (w 0x1c2a447c2530535 0x94c17d489190d2 0x2256100834a9127 0x11b244bc30b0f3d)) (q (w 0x8c40e9489981aa 0x14c040807b0092 0x13fc42a489b828a 0x22760ca81e090ab) (w 0x2244fc7a70f56 0x1cdc33f48a184ae 0x4f412386610cff 0x229615682869147))) (q (q (w 0x17c2453c30d0689 0x6401e48a984f6 0x22b61c4846c9157 0x13fc2fe872f0b15) (w 0x2182457c62f0a86 0x9c412c4861860a 0x70c0e386249163 0x22d634b86a49167)) (q (w 0x19e40f148b785d2 0x1ca435948b98c9a 0x22f62ec85bc9177 0x1cea167c2cf0289) (w 0x1c4c36248bf8ca6 0x18b41f2874f0d8b 0x1b1e37386c69183 0x192c34648c38cf6))))) (q (q (q (q (w 0x1cf439f86a6918b 0x232626087b2918f 0x1a7a465c7490db1 0x1cfc34c469f8c9e) (w 0x1a7e34f86e0919b 0x233e08281070011 0x1eb2468c8cb0e75 0xffc1ae48d3826e)) (q (w 0x1d3431648d58952 0x12e425a835c8e9b 0xb3e16a82ce91af 0x19e216ac23f0f51) (w 0x22e435548d98c9a 0x194c33981e29173 0x45c00381148ce7 0x1fe42bc87c2822b))) (q (q (w 0x1f0e1fd835c822f 0x236e3d784c50f61 0x17ea46ec7490d11 0x237435248df90ca) (w 0x193c34848e18516 0x1b4e39886d28c9f 0x1b3e39587490d9d 0x238e2c786510e29)) (q (w 0x21bc35246ad8d5a 0x1d3a473c34911cb 0x19e631686790e26 0x194433e48e983c6) (w 0xd72476c1e311d7 0x1cfc39e48ef8962 0x23ce0c0814491e3 0x4f434a87390cc5)))) (q (q (q (w 0x23d6166829a8d2b 0x1a0247bc20d0289 0x92633382490c82 0x190609e86470cd5) (w 0x23da323c5d90c09 0x70417d466b8426 0x23ca340c32306a6 0x23ce30286090bba)) (q (w 0xbea47bc32705f9 0x2247cc2fd00ae 0x10c423448fb8352 0x23fe2ec85ba91fb) (w 0xd22480c23305f9 0x103446b48b99172 0x241639f86da9207 0x18bc3df46d18da2))) (q (q (w 0x1efc48187b8920f 0x18cc31788069207 0x1eb431b87bc9213 0xd7420384c89217) (w 0x18242f1851911ae 0x1764300490d8c0a 0x18d431c8806921f 0x215e42b868c9223)) (q (w 0x124a464c8c90f61 0x107c4134913875e 0xc2c3d24915906e 0xc6c4734917861a) (w 0x1fb4185879a9233 0x247627f84ea9237 0x1eda15fc695057d 0x247e3dd8695899a)))))) (q (q (q (q (q (w 0x1d4213ac275017d 0x92c17d47518dce 0x193438849218642 0x24961e985649247) (w 0x1cac493c7490df9 0xc440ca82ec9253 0x4fc0a182de9257 0x24be0ff834a925b)) (q (w 0x1c6a498c8910b15 0x24ce34d871b8e62 0x1c5a37ec88b0df9 0x194439047498e92) (w 0x8a60c18228926b 0x24de30b88c7068d 0x24e63eb8151104d 0x1c2a49dc8c70c2d))) (q (q (w 0x1cfc345493d8e92 0xbea4a0c719127f 0x250e182818d0466 0x185c38bc8bf0e2d) (w 0x9c413c82fc917f 0x184c478872c928b 0x7040a249478bf2 0x79442b82869293)) (q (w 0x253642b81e49297 0xbf418181c30361 0x254639b863a929f 0x254e09e80010cc2) (w 0x1ef24aac18f032e 0x1cfc38c49578b8a 0x256e0ca81e492b3 0x1bbe38c873f0ddd)))) (q (q (q (w 0x1c6642082ad1001 0xd224abc9570f7d 0xc344aec1e110b2 0x24afc62b03fe) (w 0x1c3231dc63d0c76 0x17142d6463d91e2 0xa2c43985fc92c3 0x258e39f867490e7)) (q (w 0xab43c449658d32 0x22d417647898556 0x88c19e8352916b 0x1fd40ca87ce92cf) (w 0x25ae11f82ee92d3 0x185a328c6510d41 0x54427646a18b8a 0x25be34b873a92db))) (q (q (w 0x16b24b8c64d0d1d 0xab41a549419282 0x25d627f85fc92e7 0x1aaa35fc88b0d7d) (w 0x170c311488b8c9a 0x222e445871092ef 0xc1431349798696 0xab43d6497b8b86)) (q (w 0x12be25788ee92fb 0x125a477c5c30c4d 0x1c4c380497f821a 0x25c64b886f29303) (w 0x18a4311827d0bd9 0x261611f82ea9307 0x1bfa4c3c1950a61 0x262e34589898e7e))))) (q (q (q (q (w 0x10ea4c6c5c30c49 0xb141a9498f889a 0x167e2cf85609323 0x7824c9c65105d1) (w 0x258c37f48919122 0x26560a8828692c7 0x1b324cbc44f0c51 0x170c2fd46cd8e6e)) (q (w 0x266e09b87729333 0x132246ac4a711a9 0x18ac433499d8806 0x267e193862690cf) (w 0x26863e581ff0ed1 0x26824d1c1d50402 0x18ac4ba49a18eb2 0x26962a1861892eb))) (q (q (w 0x11b24d3c2af100d 0xf7427649a986de 0x192c37f86f10a66 0x79433a86770c92) (w 0x12721eec4cd032a 0x150c2c64649885e 0x1bc639886f08dff 0x5a2398c93103c5)) (q (w 0x12a424c48819102 0x26ae254835c9263 0x124a4d6c4a70925 0xc443c949af8952) (w 0x84012846e9363 0x7401283f09367 0x1a4c49a85ae936b 0x26de0548468926b)))) (q (q (q (w 0x162a4dcc3cb092d 0x149e0ef84e90a4e 0x11b41e4838906b9 0x24fc36d49bb8992) (w 0x24fe09f82e08db7 0x17ba4dec44b06b9 0x26fe300860904f6 0x1cd24d5c4a71355)) (q (w 0x11d42fd48ed91da 0x8c409f822e9383 0x1ffc2668800845f 0xc4445f85ac8463) (w 0x119a4e1c62b047e 0x237438543e987d2 0x13f42e18600938b 0x1cec2c58613138f))) (q (q (w 0x18224e4c62b0e16 0x1bcc29349cb89fa 0x192c326870b0cee 0x1a24346868f0ca6) (w 0x18ac15784ff0516 0x9c416e452782a2 0x18140c485228c97 0x35409d464d8c02)) (q (w 0x260429846898216 0x1bce1ff87c28d1b 0x19f23e1c8d903c1 0x220414f467d91c6) (w 0x27361f6846691c7 0x194e329873b0c31 0xd5400089510d61 0x15dc2b984d68d63))))))) (q (q (q (q (q (q (w 0x8d411e895292a3 0x273e13e85f0846b 0x10341ae49d18c3e 0x275626585ba93a7) (w 0xc0a4ebc253053d 0xc8c17f49d984a6 0x27760c2822c93b7 0x1f124efc65105d5)) (q (w 0x26842b5876103fe 0x278628f86008f8b 0x12624f1c42f08d1 0x16e24f2c4b1074e) (w 0x10ac24b89e7889e 0x27ae255862693d3 0x27b630081890c09 0x252124c2490279))) (q (q (w 0x224f7c3d107ae 0x27ce06c89f181b6 0x4424dcc9b90939 0x17024fac0af05e6) (w 0x171443d49f784a6 0x27ee482874a93f3 0xa224fec62d08fe 0x107c11f84830db6)) (q (w 0x124c02c83b68db7 0xc6c1a349ff892e 0x16d42f64a018c66 0x237c1a34a0384ee) (w 0x4c420a48df8c6e 0x28161ad83590992 0x1b622b1c3d50ac5 0x14b2329c47f0ca6)))) (q (q (q (w 0x22ec36546d98a86 0x18b21fcc3f906aa 0x1d3e38986cb8e9e 0x1b7a45dc40713a5) (w 0x14cc23f87010e26 0x9f417d47018732 0x1a8c35e471384ee 0xe8e00083a30c8a)) (q (w 0x16ea4e9c2090b15 0x142c4e94a0784a6 0x274e11985bc8a17 0x274a327c64f0da9) (w 0xc1417f49d38b86 0x282e16b81449413 0x2762506c2a10511 0x5ec0b44a0f835a))) (q (q (w 0x284e3a5862c9423 0x285e39e8a158e7e 0x1d4631687510da9 0x1cf639e873f0e95) (w 0xd523a5ca170c25 0xfcc26446b78d6e 0x166e2cd86009433 0x186236ac6e70da9)) (q (w 0x1d4a39ec62d0e7a 0x286e31682ef0ca2 0x280250ec72f0b11 0x1abc3494a1f90be) (w 0x18b414487530d27 0x288e09a80829443 0x2896233802308d1 0x252513c31105d5))))) (q (q (q (q (w 0x235c313402f805e 0x28ae11183529453 0x28b6512837d08cd 0x28be01280230539) (w 0x1624388c74f0e21 0x28c601081688e9f 0x28c2519c2990536 0x28c614c829b0282)) (q (w 0xf5451ac3d30991 0x17f251cc35d146f 0x13fc273487190e2 0x28f60c1829c9477) (w 0xa6a51fc2c50531 0x9342dd4a41815a 0x1acc1aa4a438bba 0x291631e86128d67))) (q (q (w 0x285434c4a478b12 0xbf250ac2ed0d33 0x14443004a4984fa 0x293622686009497) (w 0x11aa527c5d90c45 0xe9c4d74a5186be 0x294e0c08522935f 0x1ad41aa4a558c12)) (q (w 0x1ad626585b886ab 0x16e42e082770be1 0x1b8637386e094af 0xbaa52cc10f0939) (w 0x51c14c46998d32 0x297625a862294b7 0x8740a24a5f8bbe 0x89410f814494c3)))) (q (q (q (w 0x299607a848294c7 0x27ee31689fb0905 0x22533c36507c1 0xddc2334a698156) (w 0x29ae0a384e886ef 0xa62536c2ab0695 0x1812537c29b0042 0x5fc4554a718592)) (q (w 0x9d605282749157 0x27424d0c3411341 0x18d443549d1889e 0x1f161a087c490d7) (w 0x281243bc63510ed 0x18cc48c4a05896e 0x190e32180009233 0x2322c6450001))) (q (q (w 0x196405040018c7e 0x18fe330813c8143 0x4f232cc6630279 0x199c09e46618cca) (w 0x4f6334813c8cc7 0x9ba332c68504dd 0x1d4c316426f8d0e 0x28639f80a08c5b)) (q (w 0x196a332c73f0cc9 0x1abc32b465b8dce 0x197e357865e8caf 0x1ba2137c6af04dd) (w 0x1cdc35c46678e6e 0x19b639b866c8cd3 0x1962337c7370cdd 0x1ca400046598e72)))))) (q (q (q (q (q (w 0x198639486608003 0x198a342c7290d65 0x1b9432146638e12 0xd5637283548c87) (w 0x280a322c6a30c89 0xf4c2cf4687889a 0x1a8e31988a68b3f 0x2152357c4271359)) (q (w 0x130436d46b38c6a 0x1b6e1e584c88d73 0x1802372c39914cd 0x241436046e78b2e) (w 0x1c2607e8a268dd3 0x17e2394c4d70b71 0xc2c1a347378686 0x1cfe1cc89fc8e73))) (q (q (w 0x1d4e21c80b30b75 0x1416282850710f1 0x238a42ac0570361 0x44a453c005015a) (w 0x253a4d6c2fd00ae 0x16324fec0070162 0x222c2c64a038e22 0x17ec367845e944f)) (q (w 0x299e11181448d9f 0x112c4f34a73843a 0x16ec22685c093cf 0x189c0e7856094eb) (w 0x292a52eca5d14ef 0x105c35a4a798bb6 0x29ee472834a8d6b 0x1852513ca270691)))) (q (q (q (w 0x7cc1a44a7d8c7a 0xd2c43285fc94ff 0x2a0e20b85bc9503 0x1cf24eac23313a9) (w 0xc9c314473d8a86 0x280e2a18a02950b 0xa62543c3cd0c51 0x94c4a74a8982f6)) (q (w 0x2a361e484929517 0x2a3e25484c9085e 0x185a548c8f10c2d 0x217c1a34a93942e) (w 0x23464688482952b 0x194a367c0c90d9d 0x282a329c5430732 0x23941a34a0b85a2))) (q (q (w 0x23464688616952f 0x120a54cc6c507cd 0x169630b87090b4a 0x189a54dc44d0c4d) (w 0x3042364a9d8662 0x1b3e15786ce953f 0x1be2550c5c30b51 0x128449d46f986aa)) (q (w 0x21ac49486d89277 0x28b2494c5c5099a 0x2a40044aa3884e 0x2a9e2348a25154b) (w 0x15262a5854910f1 0x29322a5c3651181 0x29364ff88c18b2e 0x178c53bca770c45))))) (q (q (q (q (w 0x2aae07a84969553 0x124a556c5e30c45 0x1812557c417072a 0xc344734ab18b86) (w 0x128407e85a49567 0x1ab6356834a8b4b 0x2402453c0b3114d 0x1c6c36e490181ea)) (q (w 0x11be00f846e956b 0xf9a1e9c3d31305 0xe6423f4ab780da 0x2aee32087069573) (w 0x184a55bc35f156d 0x150c3094abd91e2 0x2b0620b8466957f 0x2b421e4ac386be))) (q (q (w 0x16e2562c46d08ce 0x16ea563c5df0852 0xf341db4ac98bc2 0x2b360bd81449597) (w 0x14b2567c35f08d9 0x1bea1dec3c7077a 0xdc423343c78c82 0x2b4e4f38a5695a3)) (q (w 0x126255fc5c5157d 0x126a56ac10f0762 0x3ca56bc10f0762 0xcbc0d8427584ea) (w 0xc9c17f4ad98606 0x17c44548a3095b7 0xdee1bd846c9463 0xbfc56ec27304b9)))) (q (q (q (w 0xdcc1ae4adf8606 0x2b8e119828895c3 0x2b962f0824f0b75 0xbfa573c6a50695) (w 0x2bae0d68ae9820e 0x10ea576c0d10011 0x1a8a577c4990162 0x1172351c2090572)) (q (w 0x105c22e4af186ca 0x27f605989fc95e7 0x2bd617e81c110a9 0x152415c82090689) (w 0x186430b85d30ba2 0xc8c0d282fe95ef 0xd641c48ac495f3 0xd641b88ac495f7))) (q (q (w 0x2bfe20b85ac95fb 0x12622abc5571305 0x1c0588b01876e 0xa62581c9ff0876) (w 0x25ec1a34b0584a6 0xdcc2364b0790f6 0x2c2e16483529613 0x1812558c2a11561)) (q (w 0x9c412f4b0d81e2 0x6ba587c29f053a 0x36c1bd41af80ae 0x2c4e22789be9623) (w 0x2c561ac8519137d 0x124a58bc5ef0c09 0xb6c0a24aef95de 0x2c6e16c86089633)))))))) (q (q (q (q (q (q (q (w 0xa7258ec30d068d 0xd2258fc46d09ea 0xa4c0b34b21861a 0x11b427d802102fa) (w 0x1794161860282cf 0xdc40b386089647 0x15541978628964b 0x17941958626964f)) (q (w 0x18a417a853e9653 0x27961d389e50aa6 0xbec17f80af04b9 0x2cb629b861d1657) (w 0x2794597c56f09b1 0xd641c789be9663 0x18fc337819a9667 0x1d3438d85a88337))) (q (q (w 0x2cde128829e966b 0x17ba59cc2c30c09 0xb2c0a24b3b84fa 0x2cfe1658608967b) (w 0x17940a24b418a2a 0x2d161e486da9687 0x2d1e29181410bdd 0x1d463a8841f15e1)) (q (w 0xbea578c5dd1671 0x170259cc253034a 0x87c2d04b49886a 0x2d360e786269697) (w 0x2d3e1ea83cd0925 0x16e25a8c25305f9 0x93c2de4af395e6 0xc541a34b538bba)))) (q (q (q (w 0x2d5e2ac862496ab 0xd4a3a9c7530b71 0x94c5194b598646 0x169618885a496b7) (w 0x19321d2c3a515dd 0x225aec3590bc6 0x5a25afc07f00f6 0x18925b0c51b0a22)) (q (w 0x11344424b638aaa 0x2aa41ae4885889e 0x2d961c786009553 0x2ab62578aad06b9) (w 0x2d9e2e682370b55 0x2da61ae85531305 0x2dae1ac836f1589 0x2db619a83330289))) (q (q (w 0x2dbe10282090c81 0x536283814d09d1 0xbea283c2850bf1 0x98c4514b71864e) (w 0x13f40f9858a9147 0x17525b9c60306a6 0x9b422383550e4a 0x10cc06c846884db)) (q (w 0x1c962ed85b8888f 0x9b630c826d0c25 0xc0a5bac27304b1 0xf2c4de4b7784ae) (w 0x2de611985ae937b 0x14ca4ccc2a11331 0x170c2d641998332 0x155e1ad855696f7))))) (q (q (q (q (w 0x117a5bec35b0ac1 0x107c22e4b7f883e 0xdbc21984669703 0x2e1645082fc9707) (w 0xe9234fc69f05d9 0x235c5b443a58952 0x2e1e119829896d3 0x18125c4c61b0c01)) (q (w 0x17843134b8b8bca 0x2e3e2f08624971b 0x282a5c8c6930515 0x8fc4ef4b938ab2) (w 0x2e5616b860893bf 0x10342f1859b1559 0x72c3124b97880e 0x2e6e0f983529733))) (q (q (w 0x120a5cec31f10f1 0x16cc29f4b9f81fa 0x8405680089743 0x2e961bc846c9747) (w 0x2e9e31f866f0339 0x1f825d4c1a905fd 0x6ac1814bab8576 0x2ebe1858348975b)) (q (w 0x1f8a5d8c0570011 0xc4430c4bb38636 0x222e44586fe976b 0x18fa5aac2b316a9) (w 0x2c825dbc1f503f2 0xd7245ac30d116a 0x13245dcc4bb096e 0xc1c15883469777)))) (q (q (q (w 0x7d40fc813c8563 0xbfc1398302977b 0x2f0625a8628977f 0x12ec25c8bb30f1d) (w 0x126405884929767 0x2f1612782fa9787 0x2a025e3c25705f9 0x18a2540c20109fe)) (q (w 0x16ea5e4c1c90396 0x11b25e5c24f0bba 0x1ad436c4bcd803e 0x2f3e19081448d6b) (w 0x2bc17d4bd18646 0x3f44954bd385fe 0x2f5e2bc87a697ab 0x1eda5ecc5750f69))) (q (q (w 0xc443c64bdb8ae2 0x24ac4b789a497bb 0x12bc24b4bdf8622 0x2f8e2e087ba97c3) (w 0x1932589cb130c01 0x16225a3c9bf168e 0x1bbc2d4493d927a 0x2f962e186068ddf)) (q (w 0x1aea5f3c27704b9 0x15042c646618cc2 0x2e8c2364be98e16 0x25c42764beb88ce) (w 0x75c29749718516 0x21f44c0858b09d2 0x7825f6c62b1246 0x19f40f14bef91d6)))))) (q (q (q (q (q (w 0x1bfc0ca88908cfb 0x257e0ca895e9123 0xcfa5f8cbed0e85 0x2fd60e48bf384e6) (w 0xd2a5fbc2950605 0x9dc12c48e191c2 0x17025fcc5c10b72 0x9dc2e04bfb885e)) (q (w 0x254a5fec42f0b72 0x9642e04bff8372 0x2b7a600c42f17fa 0x222c5904c038352) (w 0xedc24a488b8416 0x238615588e0980b 0xba2603c96505d9 0x30260f0896592ca))) (q (q (w 0x7844b1c9630a61 0x30361b8835c9817 0x5040be825f0535 0x254a607cb0f02d2) (w 0x16a2608c1530296 0x24cc2d64c13899a 0x305e11f85ac982b 0x13f42e18a7d0b15)) (q (w 0x18fa53ec6090c0a 0x25642d6466f8cde 0x306e47581de9833 0x29b260ec23f050d) (w 0x21640ef4a6d8402 0x308610e8b58983f 0xb72611c38b08d9 0x18144f68279069a)))) (q (q (q (w 0x309e30f8b3a984b 0x30a60e381d100b9 0x1c6c1448ab10b59 0xf5429f4ab1918a) (w 0x1592615c3a70932 0x25940f24c2d839e 0x2c860ff8b20985f 0x1f2c41e895f1091)) (q (w 0x16e23b4c7f10ed2 0x2b6417e495f8bb2 0x10ec225849895b3 0x11d443a4c3194b2) (w 0x30ce0e5856090eb 0x2e1a61ac3530c4a 0x19440ef82e9028e 0x112c21d4b8791d6))) (q (q (w 0x30e60c68b76986f 0x18a261dc8dd0515 0x13344144c3d8aba 0x31060e98144987f) (w 0x25d2621c5430c29 0xaec23a834b10ca 0x1844a948658c56 0x2d408e406180be)) (q (w 0x13342d540f981f2 0x31162ec8a0692eb 0x5142aa832f0c49 0x18144f688b104e2) (w 0x17642dd85b90166 0x31260398756988f 0x8043d64c4b8f5e 0x313e1b283e4989b))))) (q (q (q (q (w 0x792628c3f50b1d 0x5444744c538cf2 0x29b631c8a6c91d3 0x1e9a62ac3a71261) (w 0x162c3dc4995932a 0x316631c884898af 0x162262dc0590769 0x49425f4c5d8c62)) (q (w 0x73c17f8c5f8992 0x12fc2644c619162 0x311c63081d3065a 0x10bc1c7835906ae) (w 0x6942b3856f0c9a 0x181413881451162 0x16ec2dc80b313da 0x316c17f4c618c02))) (q (q (w 0x6940e581c90a7e 0x14fc02783b498b7 0x10bc62d8c6103a2 0x15bc32683570ae2) (w 0x51445881a50ace 0x2cc4f6860504e2 0x13220e8c5bb0b72 0x28043c64c5b8916)) (q (w 0x1322630c7bf0f5a 0x14fc0e782ff091a 0xe3c0e8875318b6 0x159c2b7864d06b2) (w 0x22c41388145034a 0x2cc30289ed0c02 0xbfa0e8c5bb0b72 0x264c3164c2d985a)))) (q (q (q (w 0x19c262dc30d1327 0x15dc0b546718c86 0x1ba41f1416b83e2 0x1234225843c8dd3) (w 0x319635f83e298c7 0x319e312844f0bd9 0x67c0a24c698c52 0x16ec53a88a898d7)) (q (w 0x1ffc1b287fa98db 0x31c613c82fa98df 0xcbc2aa8c67164d 0x31ce1978b2a98cf) (w 0x17b263ac44b0871 0x15b42b04997932e 0x189c31281b107aa 0x2d343114c779166))) (q (q (w 0x31c61388c70969b 0x31e60c1817d03e1 0x16ea2f5c9970bd5 0x243c25f499792a2) (w 0xa40304c7b8992 0x190437584d098fb 0x1bae1cc83e089a3 0x31fe24e89b9076d)) (q (w 0x11fc1af8a990dbd 0x32060b0829e9533 0x320e4a2825d05f9 0x135a642c5950c49) (w 0x1892643c5670ad2 0x13343ec4c898bb2 0x32361ea85609917 0x323e31386250356))))))) (q (q (q (q (q (q (w 0x12fa541c5c31505 0x1ec2648c35706b2 0x150c3db4c9388ea 0x18946468626992b) (w 0x11a451280dc991b 0x326603e81f0992f 0xd720adc21502b6 0x51210ac409081e)) (q (w 0xd6452a4409838e 0xbf252ac6050bde 0x13fc2c54c9b80ae 0xd4a64fc201193b) (w 0x19a431f4ca1864e 0x328e28c85a08cd3 0x1eda652c8d70c51 0x25740ca8ca78ace))) (q (q (w 0x22ec31185e31216 0xc1462581ff11ae 0x1eb43ab832f0f56 0x15642068ca5066a) (w 0x32ae2b687a69953 0x442654c56b1952 0x104c6544cad80b2 0x179419586249953)) (q (w 0x32c628c88d6995f 0x182430d81830b41 0x183446b890313c2 0x3282481c51b0afa) (w 0x22ec2644cb385ae 0x32de0ff8756996b 0x27b465cc5e31969 0x179430049039206)))) (q (q (q (w 0x179413c8a289977 0x179465d86050a32 0x32ee48181451453 0x1ed265ec3990f65) (w 0xe642424cbf923e 0x330e208835c9983 0xdf2377c6ef09cd 0x331621e8ac5000a)) (q (w 0x1d3e31885430e9d 0x1b3a663c1950a5d 0x127c31446cf88ea 0x332e289835c9993) (w 0xae015802910f1 0x148a666c2c916b1 0x1b2a667c56b0aea 0x1dda43fc4cd10fe))) (q (q (w 0x18223bbc7f508ea 0x2cc12f4cd18592 0x1052669c2770b6a 0x132466ac35906b6) (w 0x336658989bf19af 0xa6266dc4170b81 0xe2c1ae4cdd84ee 0x1abc24684a908ce)) (q (w 0x36400446af8992 0x338638b861499bf 0x338e233838b1459 0x3396106833506a5) (w 0xa7414c80ab04bd 0x33a60f5829899cf 0xf84675cac30911 0x33be06b87b099db))))) (q (q (q (q (w 0x33c620184131895 0x33ce233838b0c11 0xbf417f81a914d1 0x33de0d5871299eb) (w 0x309a2cfc1cb0b3d 0x2c46314c27889e 0x1bfe31886fe98c7 0x2692350c62f0d41)) (q (w 0x13045bf49a58c62 0x320606d8c8096ff 0x2d52372c4c30dc9 0x50c6334b558c5e) (w 0x327e31a8c9e98cf 0x2f7a3a8c4c30ea1 0x18e44454bdf8c62 0x220e31a88829117))) (q (q (w 0x1c024fcc62f13f1 0x18c452347018986 0x24de3198936948f 0x22253ec63114f9) (w 0x38a043c0870006 0x2e02044c0e1000a 0x18d455f40e18982 0x130625889e481c7)) (q (w 0x2c8245ac6331169 0x1c60149e58c66 0x1cfe261873e957f 0x316a559c6331565) (w 0x12c45984b218c66 0x2a0631c8a809663 0x1582448c6311121 0xc842f84b81838e)))) (q (q (q (w 0x24b45ac4c03864e 0x16424783b898b7 0x29d42f885ba99f3 0x11be00d846e99f7) (w 0x44267ec161161d 0x24da67fc003000a 0x340e3fb8d018636 0xd4a682c4cd09d1)) (q (w 0xccc1a94d07925a 0xb041a94d098582 0x34361b284ea9a17 0x343e12f800502d1) (w 0x344640c83651075 0xa72689c37d08d9 0x4e43ab4d158036 0x213a68cc3f51a2f))) (q (q (w 0x1d4a68dc83b09fe 0x10542644d1d93ce 0x347e1ac835b0896 0x1432690c5c70d6d) (w 0x13e42dd450d878e 0x34962cc86029a47 0x1ef2522ca450b15 0x349e27e84ff0c06)) (q (w 0x33a2694c3110d41 0x13fc4254ce9849a 0x13fc4204d2b906e 0xcec3134d2d9066) (w 0x208c2e288249a5f 0x34ce1cc85329a63 0x11a269ac5c30b7d 0x14417f4d37889a)))))) (q (q (q (q (q (w 0x34ee14782fa9a73 0xbf269ec21d1999 0x50c490885590aa 0x5a414b4d3f8642) (w 0x2a126a0c0050152 0x35162a88d438956 0x26426a3c5511509 0x35c14d49918446)) (q (w 0x33be67787729a93 0x18a26a5c25318d9 0x57c26b4d4d8ab2 0x2dc1374d4f99f6) (w 0x15642f58b5684df 0x354e25586289aa3 0x8b250eca1d0bf1 0x159429f4d558272))) (q (q (w 0x15222b2c3b118aa 0x34ec0f84d5787ee 0x356612581449a77 0x17ba6adc20d16b1) (w 0x1c5c2d74d5d889a 0x20526afc9a5099a 0x21126b0c76b07ea 0xd4a6b1c8490b8a)) (q (w 0x3596190892103ce 0xd4a6b3c5c50fc1 0x35ae16b8d698426 0x2f4c17f80590225) (w 0x35be2278b469adb 0x17e26b8c5b5192d 0x2c42e04d7389fe 0x2d405b80609aeb)))) (q (q (q (w 0x16e26bbc11f023a 0x10bc5124d79885e 0x35f62e18d789af7 0x1bfa6bfc3b114b1) (w 0x36064d2863d8c7a 0x3562597cb2f0a7d 0xc0a6c1c21b0442 0x8414d4d858152)) (q (w 0xa6a6c3c253160a 0x3626010815d1ab2 0x6c05480510011 0x363613d85ba9b17) (w 0x189a6c7c4a10f19 0x31426c8c68718c6 0x224c6334d9389fa 0x337a633c323034a))) (q (q (w 0x123421c4cdf9902 0x31a45be85ec9b2b 0x365e13d8b7d991a 0x16aa247c48f1ad9) (w 0x7468a4cbf997e 0x36661c786089a2b 0x366e129824b0bdd 0x31a26cec0d70ee5)) (q (w 0x1d5a6cfcb7d0396 0xe5424e4da18406 0x369606c829a9b47 0xa6c14e815f1ab1) (w 0x36a617883529b4f 0x1a826d5c7170d41 0x185a6d6c62f142e 0x1cec541c4831506))))) (q (q (q (q (w 0x36be436886f0dc2 0x36c648f84ff09d1 0x36ce3db83990f5d 0x1eba6dac51b19a1) (w 0x15bc3db4db786ca 0x13fc5f886149b73 0x2fc62a186310b8a 0xabc23a80c910e5)) (q (w 0x36ee11f828890e7 0x2cf2670cce10b55 0xcac17e4b3d8586 0x29265248a069b7b) (w 0x3d420b8c1505dd 0x2f4a60ac4990926 0xb140a24dbf833e 0x203c0a887d49b83))) (q (q (w 0x18942ce86029b87 0x6544b1889c8b3b 0x2d0c2ce835292c7 0x16761a9821d1456) (w 0x16762ce83351975 0x209a515c5d90c05 0x2e4c2ce4b43899a 0x331c4c582869727)) (q (w 0x262e11f84cd02a2 0x143c1df84450df1 0x16bc2d5838502ea 0x77c27484ed0a66) (w 0x236426681951316 0x2564347898110fa 0x54411f82870d16 0x3716505859c8df3)))) (q (q (q (w 0x16826e3c3270c49 0xcd431285ff1952 0x2e4c6e2821d0b3a 0x2e4e07e878c8b3b) (w 0x30726e2c4c30f5d 0x1eec0a881df10ae 0x230c1f148578f6a 0x6543db48c383c2)) (q (w 0x306e60d862c9b93 0x372e3f081511071 0x21426e6c38b10a1 0xebc6714dcf8712) (w 0x16f427880ab0012 0x113c4f38d7b10a2 0x278c3248dcd06ba 0x374621784971372))) (q (q (w 0x2ffa6e9c6310d95 0x2ffe0f181df0082 0x25e61008979193d 0x229427485c313a9) (w 0x218c46286f10bf2 0x375615d8a8093ab 0xa326ebc2010691 0xb2414c4dd9847a)) (q (w 0x377628a8b949bb7 0xc16982c301b9 0x107c60b4ddf800e 0x14c0248c40982f) (w 0x268c3ac88028093 0x37860c1822a9347 0x378e31c8637108d 0x224a53dc2ad14f5))))))))) (q (q (q (q (q (q (q (q (w 0x2c626f2c3230346 0x15cc0d74b1985a6 0x16f20d7c53f0982 0x2ac23444c184a6) (w 0x254429e81b09bcf 0x24fe0a1893e9bd3 0x37ae31883f51405 0x1c9a34fc69f0909)) (q (w 0x1040ce4b6f96de 0x37be45384389bdb 0x17561358b6f0ba9 0x2dbe0ef8ded03c5) (w 0x33ec5d181ad0e25 0x94c4fb888f160a 0x339a447cd4b140e 0x174c2684ba38b46))) (q (q (w 0x3c0ab44d18b8a 0x5520abc1df03c2 0x5640a240138026 0x416082800882ab) (w 0x55e31f866d02ad 0x5126f6c15109d1 0x14ba6f8c32f0656 0x150c6e98df39302)) (q (w 0x37de28284e89beb 0x10e26fcc20b18a1 0x12126fdc5c114ea 0x23426fec6190a52) (w 0x2a0a468c4170b86 0xe92541c8f1120a 0x51c0f843a586b6 0x177416886049bff)))) (q (q (q (w 0x33262a08cc89c03 0x1322443c4ff110d 0x11142eb4e038de6 0x175e336863e888b) (w 0x2322336c5c315fd 0x17643134aff8956 0x381e11f86989c0b 0x38261a9827b0c4d)) (q (w 0x2aca705c6351ae5 0xe142874e0d8402 0x162a707c4e909da 0x6544c94e118a86) (w 0x384e26984ec9327 0x133a506c0c11419 0x16ba70ac63f0cce 0x133c222c5ab088a))) (q (q (w 0x18fc32086670e4e 0x385e26a8c46899f 0x96270cc4af0c4d 0x136c27d4e1b8166) (w 0x102c6614e1d8ade 0x330e0ca82e88817 0xbb4174809d1145 0x37d62668df49147)) (q (w 0x387e302827714a9 0x388613d82790c49 0x22711c4cd0b5d 0x9cc6464e25819e) (w 0x2252713c1430bca 0x93456448e591ca 0x2aee55d854e9c53 0x239a715c3bf0a9d))))) (q (q (q (q (w 0x1c9c2224e2d8402 0x38be60886410486 0x514718c5e51919 0x284c4c485329c67) (w 0x1bec7074e35899a 0x9e414c4e378c82 0x271c30a4e3984e6 0x2d2612a8b48938f)) (q (w 0x18dc27f87371939 0x261e1cc89868e6f 0x380a71dc15919cd 0x2d747014e3d8bc6) (w 0x390625e86289c7f 0x18a42f1853515dd 0x38f44f54e4393d6 0x654603889c9c7b))) (q (q (w 0x1e842e287a4980f 0x7fc03981e08f4b 0x391e20f89609c8b 0x2ba24b9c1ff12e5) (w 0x16f43dd4ae98352 0xc0c0e1833e9c93 0x29fc04a4e4b85fa 0xbfc026812a94ff)) (q (w 0x393e1b2896c9c9b 0x742548c5c31521 0x1822728c5b50b6e 0x39561ae8e538a3e) (w 0xea709c6671c25 0x7044ed403b8722 0x113c6cd4e5796b2 0x396e61386049cb3)))) (q (q (q (w 0x24be43786a5125d 0x1dd63c48bab0ee9 0x1e263c489a70ef1 0x1d4a4d3c0c90ee5) (w 0x27b40a24bab8bb2 0x23e40044e5d8bb2 0x127c47785ac9cbf 0x39861b2887e91df)) (q (w 0x257242ac85505f5 0x35324aec1ff00e6 0xab43ad4d4d865e 0xab454b4e638eda) (w 0x16c29d8aca9ccb 0x2b2e6ac88548a77 0x399e3fc80730ebd 0x1eec3da8e610f6d))) (q (q (w 0x28c22980be9cc3 0x1e7c18d8848817f 0xbfc5e981129cd3 0x1ea473287bc9cd7) (w 0x39b66548cba9ccb 0x305a737c5d90f75 0x1a62738c9851266 0x3f43ca4e738466)) (q (w 0x57c6734e75901a 0x51c150829c9cef 0x182273cc1e30696 0x361c0044e7b8a22) (w 0x39fe6ac8a329cfb 0x3a0600180050225 0x3a0e1a388951cd1 0x3a160a28d591b79)))))) (q (q (q (q (q (w 0x213a743c2770289 0x462744c7a30636 0x181208cc003000a 0x25a44204e8b8bc6) (w 0x18dc1008a7a92d3 0x25364a6828c9d1b 0x1812716c6391c59 0x19740814e8f9b36)) (q (w 0x5443da41038002 0x3a462ee86048cbb 0x54468642d385a6 0x3a4e12782fc9a1b) (w 0x3a5640885431025 0x22c2259c4b30c51 0x22c62dc85bb0166 0x3fe07f81010c85))) (q (q (w 0xbf2080cb5d1ca9 0x1b41f84e558162 0x106620c86b09d2f 0x24ce2d7893305dd) (w 0x2df274cc1511a09 0x1eaa533c32714ce 0xcd46a84e9b983a 0x8fc4ab85aa9d3b)) (q (w 0x3a861508dba9d3f 0x3a8e0a183331919 0x11aa6d0cda10f71 0x36840f1446b8b62) (w 0x16ea753c8eb1d4b 0x65441e4ea984fa 0x9d46a44eab8fe2 0xe5424d427581ae)))) (q (q (q (w 0x5040a1822c8937 0x1efc44887b89d5b 0x6546174eaf8f56 0x356469f8144985f) (w 0x3ace5c98a149d63 0x20d275ac21d06a5 0xb0c5c54eb786ca 0x3aee0c28cd09d73)) (q (w 0x186275ece3919cd 0x51275fc8191d2a 0x2d6c34084f91486 0x3b061648253160a) (w 0x2ddc4fb853d1515 0x37c00388a70152 0x2c146c3829b02be 0x50c74e4ec384a6))) (q (q (w 0x135626a888e9d3b 0x275a447c3231671 0x360c5194ec58036 0x57421a80de9d8f) (w 0xb1451f829b0b82 0xd6c22789fe9d93 0x72c1a94ecb9152 0x3b360d3853f039e)) (q (w 0x28fa033c0670255 0x135a095c1411a9e 0xb246a58d4f89f2 0x3b3e129829b13ae) (w 0x3b4642489f91089 0x21044b48df5108d 0x37d6427884b1072 0x229c5878025181d))))) (q (q (q (q (w 0x50473b4ed388da 0xb2469e8e7e9cef 0x34fe1258d3e9dab 0x2c5a768ced1108d) (w 0x92c668852306b2 0x3ad258bc2c91466 0x170c5ab4eb5866a 0x4942468e809daf)) (q (w 0x2e665cc8c8c9db3 0x21c25b1c33516c5 0x5ec1a94edb89fe 0x27fa76ec2991466) (w 0x18a42f6855d089a 0x9dc12f455d8c4e 0x2d8a76fca3314e2 0x17ae19a85550bd6))) (q (q (w 0x39f269bcd370bd9 0x27dc0a288a7058a 0x15ec447853d1c52 0x224c12982fd00ae) (w 0x3b64004488f864e 0x8847634e7d950a 0xa740bd8d588443 0x512763cca10536)) (q (w 0x227a76cca33049a 0x3b860ea8da11896 0x3b22771c5750f5d 0x2e4c11987b317f6) (w 0xc1419b8a151326 0x1edc111819506a6 0x3ad42b38c871db2 0x3b52764c7ab03aa)))) (q (q (q (w 0x2c473e4ed59b6a 0x224c4fb82fd038e 0x379619382531bca 0x334273ec1cb0459) (w 0x9f45854ed98a22 0x1c446284ee59d5a 0xcf45854ee78406 0x339a774c13f030a)) (q (w 0x940b44eeb94aa 0x28cc6878ce69ddb 0x20f46b189749a1f 0x17146214eef908a) (w 0x20d441d88371066 0x35c58f86089887 0x3bc62b587ae963f 0x94c2b786811d61))) (q (q (w 0x1d2a758cb0502be 0x308473f4ef38a86 0x259e09f89669cff 0x20aa77acb870c59) (w 0x13e46364ef7934a 0x1cc40b4c6d853e 0xf2c67c4ef98eda 0x2fe13f80be99f3)) (q (w 0x313a13fc1d51345 0x130c37549a3898a 0x313e31c8df88dd7 0x17aa6fcc59d1d39) (w 0x2ac42e45eb8286 0x29261258a4890bb 0x327244ac6391129 0x12d452e4c9d8c6a))))))) (q (q (q (q (q (q (w 0x35460a18d5094bb 0x2c7a6a0c0af1a81 0x18e44bc4b1f859a 0x123e24782fe92f3) (w 0x39825f8c4cd17e1 0x18e457b44c5898a 0x130e2618cc095ef 0x25ca52ec5df14b9)) (q (w 0xb046b249738c6e 0x29ee31b8a7a9983 0x6ba501c6311405 0x3bbc41a41af8aa6) (w 0xd6c5804d65908e 0x10ee63f843b0896 0x211c4108d631381 0x72c5334b018f0a))) (q (q (w 0x39861938d3f18d2 0x306a74ecc9d1055 0x3ab46854eef832a 0x7040d84efb8666) (w 0x174415e8d569dfb 0x17f42c5858f0ba6 0xb1465045fd8bee 0xfcc27e85a09aaf)) (q (w 0x22744d184e703e6 0x268a77fc07306ca 0x128c5ce46bf8d7e 0x38c15a8615094a) (w 0x1dcc3df878d0a86 0x5e43dc85090f6e 0x1cec4ab887b0bee 0x1ed2284c86f0e56)))) (q (q (q (w 0x255c3dc88830ade 0x14263de87bb0a12 0x1ec45cec4750ee5 0x14263de85091e03) (w 0xa643d781470989 0x247c2d582330ad6 0x15a43a6871b0f6a 0x255c2b3887b0542)) (q (w 0x1ec45ce87bb0a12 0x131609981370f7a 0x37ac64e8bd90f5d 0x1d5c3dc8da10a86) (w 0x2f666db87b48a13 0x14242b48db78ad6 0x15bc2b88bd88a13 0x22a2284c5090f6e))) (q (q (w 0x125c14d85bd094e 0xba407a87b30466 0x6544958bd50622 0x1efc3db8ecf0f56) (w 0x368427f85fc9153 0x15bc2b387b50f72 0x117406084171152 0x1c2c395850908c2)) (q (w 0x18b443786d50ca2 0x11d43ab87bf10da 0x1ec43c687bd0ee6 0x22a623a878a8a13) (w 0x4e409985090989 0x26646504509826e 0x26661938e6113d6 0x65450d85a70a65))))) (q (q (q (q (w 0x3d41ca89990f56 0x105c25584970926 0x7545bf845f0f66 0x1b54437872b0f7a) (w 0x1edc365898110da 0x27ac3d949998f76 0x16bc2d5841f0b86 0x14bc0c68b710466)) (q (w 0x34642c64b7f864e 0x15d46d087b90f5e 0x2dfc48f87b50ad2 0xc9c69f8c690a82) (w 0x1edc3dd813903aa 0x15ac77f87ae9cc3 0x3482767c7571b42 0x107c0708b3506c6))) (q (q (w 0x1bc32286bd0742 0xefc76781e100e6 0x247c71a8cc70a82 0x1ec43b984750eae) (w 0x23ac43686d50d8e 0x1b2c4c0887d0c5a 0x1be3db81950f76 0x34862b485751dc1)) (q (w 0x39843d5806f0f6a 0x23ac437870b0272 0x1c6c36589810c5a 0x31c06287b70e9a) (w 0x14243de84751332 0x1be3d881370ee6 0x1ee463485411939 0x1ef40ea8efb1b42)))) (q (q (q (w 0x1ed42b38711064e 0x1eba063c1390ade 0x13fc62889998ae2 0x1c2c1628e770f6a) (w 0x36843dc886f028a 0x17ac06385671df6 0x1d5c28481d500de 0x2fba037c7bd0272)) (q (w 0x36842ba87351896 0xa8464384d71382 0x6c42e186811bca 0xbf40c6805718ee) (w 0x75419382531126 0x188c2558752818f 0x220c2a085c314be 0x27066d087b9193a))) (q (q (w 0xd3443d8ed70289 0x270476482a1058a 0x11d426b87b51c52 0x1bc063886f0e16) (w 0x1ef409c81370ee6 0x23ac69085090f62 0x1ec43db80c70c5a 0x4dc3b981390f7a)) (q (w 0x3142037c50900de 0x312c27f8d190d7e 0x1ed46d087b90f5e 0x1bc2b785670ae2) (w 0x1ec43de81390eae 0x71c5338d5680df 0xc9c6348adb0812 0x124c1f589fe818f)))))) (q (q (q (q (q (w 0x27ac4c78a370992 0xc9c63484ab021a 0x3352284cd3f018e 0x27ac2f684c9110a) (w 0x353c14f46bf8956 0x12ac08980a91bca 0x15c0d881c7150a 0xc9c129889305fa)) (q (w 0x124c12a8cac910b 0x2f6a4e0c5c1092e 0x31442c587af0a86 0x299e3df87571b42) (w 0x1ee25edc49f1431 0x13f4365892314ce 0x4e40ea8ed519a2 0x15047674d2180de))) (q (q (w 0x247c0ca8cc7170e 0x3b947754d4f8f6e 0x353c2b38d5794e2 0x1b1443e89810622) (w 0x1eac3da878d11b2 0x3484365862d0f7e 0x4e409982c903aa 0x13f47084d2180de)) (q (w 0x1efc6688da10f72 0x1b2c49187b70ad2 0x348403781390ade 0x15046a14d218f62) (w 0x1c6c20f8b7f0f66 0x1b2c3a68b351302 0x1edc48f8b990b86 0x152a5bfc3270f76)))) (q (q (q (w 0x15c43d78c4b1a32 0x4e43dc8ca116fe 0x78c2b88c4a8a97 0x1b2c0ca88d90f6e) (w 0x339c3d581471836 0x1ec43da8da10a96 0x152e0ea81391df6 0x12ac1d28c331509)) (q (w 0x1674164854a96ff 0xf8a2a5cd2100de 0x16343628bef0a52 0x3464365862d0e16) (w 0x1ee43db87af10de 0x32842ba81f31896 0x15bc2ce81390592 0x353e690806f0a96))) (q (q (w 0x36843db8eef0f55 0x15bc6a78ce7028e 0x167477d82c90a96 0x754690813900de) (w 0xb247618ec08a97 0x36844b38a329a43 0xba45c38a430466 0x1edc3d581950622)) (q (w 0x18b432887bf0f1a 0x259e16481d509ae 0x374c68c86c51345 0x1efc3da87b90f5e) (w 0x159c2b88c4b0f62 0x348409c813312ce 0x75403781370a96 0x2e1c2b48da092cf))))) (q (q (q (q (w 0x1edc3d581950622 0x15bc31687bf0f1a 0x4e409982c912ce 0x1bc09b854b1a42) (w 0x65477a496783aa 0x290e3db87ab1b42 0xb242a5864712cd 0x1c4464e406f80de)) (q (w 0x18f4071454b8a86 0x2cbc2b883b48c7b 0x259e2508dac8e23 0x27e643889f91a35) (w 0x7241908ebb0289 0x353e1fa89a29a43 0x1db441c8ef9102e 0x398607e8bde9c23))) (q (q (w 0x3b0640f84750f05 0x3b0e3cd80fd104d 0x21aa767c5770f4d 0x1e9a397cc9d0e5e) (w 0x9440044ed78ae6 0x44c05482969ddf 0xbec17e81e70352 0x21c44fc8d2a9deb)) (q (w 0x1efc2e287ba90e3 0x20ec1888c4293f3 0x22a645488249df3 0x1ddc23a83110ee1) (w 0x1e5c18887e88ee3 0x1bc65547718ee2 0x1e5e4388ed08eef 0x1fa667d8cc11609)))) (q (q (q (w 0x94c3d389511a96 0x3b4633587a690e3 0x1e9c1a88ce90cd5 0x2692674c06f098a) (w 0x1dc477fc74f17b6 0x13fc76088a90ee3 0x1ed43dc87bd1db6 0xb1c099886f0e76)) (q (w 0x1e9c2b983530542 0x1314674806f10e2 0xf0c1fb83549153 0x1d3c2fe8207027a) (w 0xaf43db8757134a 0x21bc39d872b0e16 0x9ac27f85d10ee6 0x3b02135cedb1106))) (q (q (w 0x1ef427f826b0ee2 0x4e43da87b90f7e 0x15cc437873b0266 0x131403788710f4e) (w 0x15dc09b88a9060a 0x28ca135c06f0f4e 0x94c6a5856d0256 0x9aa095c56709ae)) (q (w 0x1c2c533426b8eee 0x1efc2a587b6857b 0xd563de87b90f6a 0x36821e1ca6b0531) (w 0xaf21aac3550272 0x1ed43de886f09fe 0x299a15ec1390f72 0x1ee43de87b509fe)))))))) (q (q (q (q (q (q (q (w 0x17e407485f687ef 0x1c3c32b8863011e 0x3a61fa8c510e2a 0x33ea262c2bd0f4d) (w 0x152e12984d71a7e 0xa6c14e824b02a9 0x13fc07445fd9ab6 0x17142668ce081d3)) (q (w 0x13fc2c48d610ee3 0x36c43da47778a86 0xa64438c1470f72 0x1bc4335824b1153) (w 0x1ddc3db4a6b8e9a 0xa642bc82331aca 0x310c50989590e16 0x554437873b060a))) (q (q (w 0x29ac1a983210272 0x13143df87bd1ab6 0xa445e680848eef 0x15e44ed82fb00a2) (w 0x34ec09c819f0646 0x67c191826b0cd6 0x1ddc16082c5028a 0xd7c54f4777898a)) (q (w 0x352c12987e894d7 0x13142b984d70eee 0xd561aa87a6898b 0x1dde673817b1a1d) (w 0x1fa63f68ef90f35 0x4cc3f48c951939 0x1efc437873b0e16 0x8cc50989591aca)))) (q (q (q (w 0x1bc445484c503e6 0x13344214a9f8e9a 0x35862bc881699d3 0x211c420876d1bd6) (w 0x7cc10b8a9f109e 0x2944275421786aa 0x97c0a382950166 0x22a41aac27319ce)) (q (w 0x22a63a686f109fe 0xa6422181471bed 0x13341198239166a 0x36b430a85450a8e) (w 0x358c41e8d650fe2 0x1bc462188a9108a 0x284c3a6873b12b2 0xf0a221c30510de))) (q (q (w 0x13343a686f106aa 0x2124421883b1a36 0x140443c43c3909a 0x3af40a384e90a06) (w 0x17342e583bd0322 0x260430a86190a5e 0x150c266873b10fa 0x1fd4420886f1ba6)) (q (w 0x110c42588471072 0x13141a983050786 0x1e920c8c21704d6 0x1fcc0998eff0622) (w 0x17e439d85c5107e 0x213210bc86f0e56 0x13fc2fc821712ae 0xa84262886f0e56))))) (q (q (q (q (w 0x4cc3f442178322 0x1d2a1e1c86f0e76 0x14143cf8545094a 0x17e423b82390266) (w 0x20f43c28d650fe2 0x85c42288491ac6 0x25640a281b50786 0x21bc50987970e56)) (q (w 0xb1c16082a1098a 0x21e210bc191058a 0x18541de84490b9a 0x1e8a1dec311176a) (w 0x140c28083bd0266 0x1cec0da84cd0a86 0xf0e6e9898110de 0x1d3c27383db1ac1))) (q (q (w 0x21f44c0852d0786 0x5146e98543099a 0x20e43fa88411bea 0x85c425884f108e) (w 0x13140c882c1058a 0x85e09c876e8323 0xd4c18284ff1dfd 0x1edc2a18c9d03e6)) (q (w 0x21bc385873b0f7e 0x35f441343c38f6a 0xc445da84a10c2a 0x14160ca8b868887) (w 0x184a1e1c3c30f71 0x1eaa251c5d10946 0x4cc5ee4545898a 0x1514437873b1dfe)))) (q (q (q (w 0x15163df87b709fe 0x1cec22181330f35 0x1fb4419854310de 0x135c13585451076) (w 0x3b2a221c191098a 0x15166bc842f0af2 0x2f541198bfb1055 0x28522e5c3111326)) (q (w 0x20ac25080fd1bfa 0xc442e587cb0a8a 0x18b4328883d1092 0x284c482886f0e76) (w 0x1514099879e8a8b 0x9ac1e184430fe2 0x1ef40c884c509ae 0xf0e75687768323))) (q (q (w 0x28cc0a0813f0679 0xd561e1835306aa 0x374c491813907ed 0x6442b987a70f72) (w 0x127c6d641918f7e 0x13160a08e3a8887 0x151606b8acd0539 0x36843ab8deb0f5d)) (q (w 0x395c0a245cb8f6e 0x15d409c85ca8f2f 0x1efc3d381910ade 0x6460c885770f72) (w 0x39da2e5cea70c59 0xfd475747a5858a 0x1edc6d087570f5e 0x128473047cb9896)))))) (q (q (q (q (q (w 0x1eac3db878d0f66 0x1e344b387b28fd3 0xc443f9c7bf0f76 0x21363df87ab0f1a) (w 0xd723e5c7cb0f71 0x43c24b487995a2 0xc146d687f3093e 0x369406d89910012)) (q (w 0x22a63dd829b1466 0xbe4132810f0fe5 0x21fc01f81a31822 0x289406c835f0012) (w 0x5140da846908ce 0x22a416082c5069a 0x16a4119809f082e 0x1eec4ab891f0b56))) (q (q (w 0x284c4ac87b50f6e 0x64413585670f4e 0x126a17cc1330f7e 0x14cc24dc0f5082e) (w 0x13340ca892b166a 0x284c4c4862d0ca2 0x1edc42683110886 0x17143d587b50f1a)) (q (w 0x1efc09987bb0f4e 0x1ef417c81910ace 0x110e2508d2885f3 0xbe60c8856905f1) (w 0x1ecc18881951d65 0x1eac3c687bf0f6e 0x10bc56989c08fe7 0x159c26b87f3109b)))) (q (q (q (w 0x64409587a704d6 0x6442b4813305f2 0x1e9a095c1910ada 0x3644234419180de) (w 0x9ae2048b710522 0x31a46cf813f16b2 0xc9c69f80c716fa 0x1ebc6938ee685f3)) (q (w 0x1fce3dc87b50eae 0x22a64138e9d105d 0xd642f687f30f4d 0x2dc456d8d91145a) (w 0x88477d8c690a6e 0xbe42b8832706a2 0x3702110c12b0322 0x88465087f39a16))) (q (q (w 0xc9c0c882f90bd6 0x37940d842218256 0x15c2b884d712cf 0x94c449888f05fa) (w 0x88609583270442 0x35440a282c11cfd 0x259a54fc3271322 0x224c26b82fd00ae)) (q (w 0x88454f856704a6 0x2482110c12b064e 0x259e1938d9f03d2 0x12ac5818b4f0c51) (w 0x263c0998ef516fe 0x33042f482970152 0x367c5cc8d591b7a 0xc9c1a8820d0426))))) (q (q (q (q (w 0x157214bc12b0442 0x15e409981130956 0x10246df8d3b00a2 0xb146348145018e) (w 0xc9c14b8ca11a16 0x31a14bc2210256 0x342c1628c6904d6 0x15cc19389671942)) (q (w 0x4ac1108573052e 0x67c51f8144818f 0x224c26b8ac903da 0x15b4063857304a6) (w 0x31e09583270442 0x8861a881390785 0x882135c89f0f6d 0xfb42644297818e))) (q (q (w 0x113425a83c388ce 0x2dac46b45e98bda 0x15ec2f489eb0c4e 0x1bc0958d0b12cf) (w 0x290a14bc2970f4e 0xa5c182834d0272 0xd4a14bc0c70f4e 0xa5c2f582210fe6)) (q (w 0x172a110c12b018e 0x3af40a381391896 0x1e9c14b8571069a 0x3292110c221018e) (w 0x3274233854106de 0x1ee43de87b51246 0xd4c0f9857b0d96 0xa5e3d3812b00de)))) (q (q (q (w 0x28ca2e5c4ab1381 0x16d414b45eb9512 0x8841a98b990bd6 0x26a446b42978256) (w 0x1fce2dd86270522 0x1ee43de88870f69 0x172e21785ca910f 0x1fcc2e182a1110d)) (q (w 0x1bc26b857b052e 0xa5e09582210f4e 0x1ac14e805d13e1 0x12e429b853502f6) (w 0x189c312822d022a 0x1ae1a98b6313d6 0x1dcc3ab80e90f5d 0x3a63dc87bd0f6a))) (q (q (w 0x21c03585c31896 0x95409981370272 0x4ac1a981f30bd6 0x1e9c03782970ae2) (w 0x512035c221018e 0x3684074422196c6 0x8842e180e99896 0xb0416382c50272)) (q (w 0x1e9c14b857100d6 0x290c3d3406b8256 0x13fc77342218272 0x1ee43de87570f5e) (w 0x88409c85710f6a 0x1e9c0358305069a 0x3374646406b818e 0x514199835303d6))))))) (q (q (q (q (q (q (w 0x1ac0958ce5098a 0x3b6c3da4221818e 0x1ef478087b90f7a 0x15cc11082a1058e) (w 0x170c579422180d6 0x1ed43d7888306ca 0x1ec443686d50f7a 0x15cc2bc84d70f72)) (q (w 0x1ef2110c06b0442 0x13163d88297973a 0x1eca110c1370442 0x31c3d547f39726) (w 0xe646758a3a9107 0x1ecc48f87af1726 0x15044c148878f6e 0x13241f98cd50b12))) (q (q (w 0x248c2bc88870956 0x1d3436586e10de2 0x4cc27f888310da 0x1ac11085730272) (w 0x220e3da87bd0256 0x2e4c1cc83f519d9 0x1edc3ab87b30f5e 0x1eac43686c70dc2)) (q (w 0x220c2e585730af2 0x135c06381330272 0x4ac03582210ae6 0x2dc332406b8f72) (w 0x172411c830f056a 0x331c29983bf1576 0x247c0fb81fb032a 0x1eec3db87730eae)))) (q (q (q (w 0x15ac625826b0f1a 0x4cc3d3857d0c1a 0x26242b38139026e 0x23ac3d587b50f7a) (w 0x130a0fbc62d1426 0xd344c380fd1992 0x1eac764878d0f66 0x1b844c487b70f5e)) (q (w 0x4dc099886d1426 0x4cc0fb85cb0ad6 0x4ac037856709ae 0x15b406387a700d6) (w 0xbe40c8406b80d6 0x4ac035856f110a 0x19e4770406f8266 0x15bc2ba87b70f4e))) (q (q (w 0x1be037813900d6 0x1ecc1fa83991185 0x1ee43d787571b42 0x15dc03740c79896) (w 0x1ae035856900d6 0x1be06f80a919e9 0x4ae14c81e705f5 0x36447e41919ab2)) (q (w 0x5fe0bf816883cf 0x1c4a0fbcc4d03bd 0x352c67d8b0503da 0x7ee1298951132e) (w 0x283c26b8a4919f5 0x22044eb422184a6 0xebc2bd42b584a6 0x30ac61642f98762))))) (q (q (q (q (w 0x43c17c81ad165e 0x2cc58742f989b2 0x220459b430f853e 0x187c24c466584a2) (w 0x135c02d8a071bf6 0x220650782fd0606 0x220e17f832f1d09 0x5140ac8c791609)) (q (w 0xc0c195832f00a2 0x221e12981a91126 0x3a12440c2531101 0x2202441c8830346) (w 0x3bbc17e4881800e 0x23f660f83489187 0x2524e0c85f1129 0xf9a0bfca1102fe))) (q (q (w 0x16f24f8c1e509ca 0x22b41be4a3f8852 0x29261c4837c9487 0x2a2621e83591a25) (w 0x11a254fc41f1c45 0x1cfc3db4a899512 0x229c2e04ac98f5e 0x1a945834acd84aa)) (q (w 0x159c4004ad190de 0x16c0038c3095e7 0x2cde5d488c2960f 0x230e4618b0705fd) (w 0x303a520c0b31481 0x8840044b07914e 0x2dfe63787f88443 0x35d25cec56d181d)))) (q (q (q (w 0x130c3d74ba9815e 0x13346994c1f8f6e 0x1062616c7f91857 0x8e460844198842) (w 0x33061198cda9887 0x2c44664c57511b5 0x22d471e87be99b7 0x7fc2b887b7032a)) (q (w 0x1eb425681310eae 0x33fc3d381230266 0x26d245ac0f50f56 0xa7c53a84910de6) (w 0x336c2b884d70b82 0x33b65a68d2e99d7 0x22d646d85791169 0x8c67ac6f307e1))) (q (q (w 0x33ac53a84910036 0x15c426b825313ee 0x33ae66d88b511b6 0x1aac47889c717d9) (w 0xc6c2a183490d4e 0x38fa4e3c2010c56 0x271a685c8db15fe 0x1e343db87b9123e)) (q (w 0x13344e34d138f6a 0xa641798352938f 0x34fc58b8a551d76 0x1efc68987ad0592) (w 0x1e9c2b58ceb1a16 0x42c46d85790ae2 0x329245accdb116a 0x32d41ae8b47146e)))))) (q (q (q (q (q (w 0x33ae0028b0e994b 0x329467582f3053d 0x1234213802506e6 0x36c2348d7b08da) (w 0x232445accdb116a 0x1134373864c99d7 0x275c631843d0992 0x11b401283730232)) (q (w 0x22d467580db08d2 0x330a08cc00519b6 0x1a9414f86970466 0x18ac47e8349028e) (w 0xf040904697832a 0x14c412383a104ce 0x249c34186bb1986 0x190c000865f0ca2))) (q (q (w 0x3dc07d87450e76 0x2f7c0ca8543134a 0x1e343d587b90622 0x127c25584ad0f7e) (w 0x168c4f486f30992 0x236c1ec847b0016 0xb2409c8d568003 0x12641f584c881f7)) (q (w 0x1eb468984ad0243 0x468587bf01f6 0x15c426b856b0f6e 0x15e43d381190506) (w 0x646d857511b6 0x13243ab83f31115 0x12b409887ab0f72 0x1e9c07d87ad1a26)))) (q (q (q (w 0x1eb2123c7bf0f6e 0xd74689851f162e 0x48425384ad1626 0x2a2c1d28d0b0f7e) (w 0x15e42b8856b0f4e 0xc00088db0aea 0x2d1449840018232 0x11b4213837306ba)) (q (w 0x46400080db08d2 0x1eca08cc8c90003 0x11b41bc82679b8a 0x6000811901b6) (w 0x46609788650ee5 0x1a5c43280d30ee5 0xc2c2b887b70402 0x1e9c00087bd0f1a))) (q (q (w 0x15ac3dc87ab0f5a 0x4643d887b511b6 0x80400087bd0f6a 0x1ec446d856b0f72) (w 0x236c2ba87ad0f4e 0x1c541508b868233 0x1efc1fb8311115e 0x1ed43dc87bd0c56)) (q (w 0x4821fbcda1032a 0x1dcc23a83f715fe 0x43de81370272 0x15d43db87a70ad6) (w 0x33fc3c688db0ae2 0x4cc3d887ab0232 0x46646d85790232 0x48622b84590ddd))))) (q (q (q (q (w 0x150c5f687330bee 0x247c28487bf12ae 0x1e9c3db862b0f76 0x236c2ba87b509fe) (w 0x221222bc7b90f7a 0x15e4000854b0266 0x116608c88db0aea 0x25d415082331db9)) (q (w 0x2fb4399871d0bf2 0x150c27f84cd060a 0x2074411882117e2 0x142422b87bf1a62) (w 0x15e42ba87a708b2 0x1edc00087bd0c56 0x115e46d81190ad6 0x2a2c53a848d1c05))) (q (q (w 0x236c001825313ee 0x21c414e41198232 0x1ab438582a10dda 0x4d426483f30d66) (w 0x18ac432877301a6 0x1ee43da84ff0f5a 0x80400087bd15fe 0x1e9c46d856b0f72)) (q (w 0x1cba22cc4570f5a 0x1efc4ab85430242 0x13fc3dd891f08b2 0x1ef43dc87b50402) (w 0x236c2b587b70002 0x1ec43d384570f5a 0x361a08cc4d70232 0x15e408c44579a96)))) (q (q (q (w 0x48208cc8db0aea 0x15c408c445992ae 0x14266bd811991b6 0x4642a5c0db1749) (w 0x11b42138ae08bef 0x3b4c5124683944a 0x36c0028cfd01b6 0x260a284c5090232)) (q (w 0x1ab43d64697946e 0xbdc0f881f306a2 0x26ec264849907e6 0xa843dc84ff0af6) (w 0x9400f829f053a 0x1a0c1ad84a908da 0x14242fb87bd0f6a 0x46406d80010c56))) (q (q (w 0xd6c2548cb48003 0x408c80db0d06 0x1a0a000c1191622 0x26ba00fc42f135e) (w 0x400f86831da6 0x2cba284c11901b6 0x17de14f82f7146e 0xe9c2fb802508d9)) (q (w 0x7c284868318aa 0x15cc08c80db0002 0x6000856f0002 0x4133854b1192) (w 0x7e2b882668003 0x99a08cc56b04cd 0x22dc5d745098aea 0x1eac3c681950616)))))))))) (q (q (q (q (q (w 0x4dc09a87ad04fe 0xa64119862b025e 0x17de00080df160a 0x182426484ab19f5) (w 0x5040c08a750de6 0x3c42fb8169052a 0x1e9c0008acd01be 0x17de26b87b70af2)) (q (w 0x380a35dcd030f21 0xba2377c9130856 0x6541888bb512de 0x1ee43d5878d0a86) (w 0x127c25584ad0f7e 0x238c11980090dde 0x18ac3d382b5159a 0x135c3db85790002))) (q (q (w 0x6a418145f78bee 0x15c42fb88da8ddf 0x33cc1ae45f791b6 0x12ac3048a568e5f) (w 0x10bc6e8849713d2 0x129c397884c8e67 0x42424985cb0952 0xa44004873300b2)) (q (w 0x2d242e089f708d2 0x24da2e5c42f0002 0x1eb435dc6bb122e 0x1cbe6798cd10542) (w 0x170c39785731461 0x19240848d7f0b7a 0xd743df8dcd093e 0xec424984ab094e)))) (q (q (q (w 0x26bc00084470012 0x17dc21785cb09ae 0x1ee43158a668e5f 0x1eb448b82ea8e67) (w 0x3d439981390f56 0x10bc24984ab0c92 0x3b5c3da87b909fe 0x1bd437686510e16)) (q (w 0xa4430387bd1476 0x132c39782330b66 0x19240848d7f06be 0xd743dc87b51b9a) (w 0x241d88493094e 0x11a44288001088e 0x10bc2e584d7135e 0xb1462045b38bee))) (q (q (w 0x13c02d8edd06a2 0x37840c380948bef 0x5fc14c893f05c2 0x15402785f70276) (w 0xd44162804882ff 0xfc403d813b1dba 0x274425e861b02fe 0x35c47f8e290992)) (q (w 0x232406c800904ce 0x294a024c0010b66 0x4cc6688ddb1922 0x17de28f8b3e82ff) (w 0x4c411781d3028a 0x26f42af84bf0252 0x13e5a2805b009e 0x2eec2af85f71135))))) (q (q (q (q (w 0x1ec09d84bb0252 0x2bc40bf804f07e2 0x1bcc0248a310992 0x16ec2e08a7508ca) (w 0x364004826701ae 0x135c00085b31192 0x13e5638e028093 0x2e4c28286e3090d)) (q (w 0x1edc3d587a71b42 0x3a5c603417f8f66 0x36840bf8b93072a 0x1ecc3db87ab0f4e) (w 0x15c409c8c35060a 0x99c37982670af2 0x121e1e283f882ff 0x2a044bc86ad08ee))) (q (q (w 0x4ec15d82010116 0x105c2da817f0f5a 0x235c1bf836f08ce 0x127c25e84b90ee6) (w 0x191c3de84ff009e 0x1e9c56382530522 0x15c42bc84d70092 0xf643da80d70c56)) (q (w 0x16cc46487b904ce 0x5fe2ef8a3e809f 0x1efa23bc4291c05 0x11dc1e145058fd2) (w 0x11de2d988c904ce 0x17de27f82bb0d59 0x1fa2303c01f09ad 0x25e2397c7a70266)))) (q (q (q (w 0x1cbc3d682bb192a 0xa442da86050f7a 0x15e43d3804904a6 0x35c3b987b90f6a) (w 0x99c2b8804f0f7e 0x1e9a024c5b31192 0x2eec2bc85058a0a 0x1244fb846706de)) (q (w 0x99c4f386f30ae2 0x16cc464804f0f72 0x1262d9860708ee 0x1932027c62b0bed) (w 0x235c26444778bb6 0x15e415a85048bef 0x17dc3dc8bbb0002 0x16cc46480491352))) (w 0x10a423445058ae2 0x12428286078de6 0x24c5b31192 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12282028127),(9,10847144907794660253719),(15,15772368991),(21,25390246351217788077613065),(23,62870636635062723996123271),(29,1049431081818857606),(36,8966198610191141232735),(39,299615645461923304933368922137),(48,15717511525130361974661126),(51,66497856833785376934101131),(53,1116998822741934174),(55,64684468167423723425685638),(67,113261375783055),(68,117659959230615),(80,126033542186047456325828627),(95,134700644655253),(99,594277112914858664786458435626),(112,12618090910408166268998),(113,114852565094406983399596124),(116,5030631862445306618696732567830575),(124,85837127803408787347546131),(125,5111783787408652625986082393481390),(127,1824007880823758854),(128,76473745650164370754699433),(129,2139948428184489377798),(130,842259452384067718),(138,119859250954395),(139,105558351282222),(140,16175022175),(144,287236849568908836341021352023),(149,56826413432934087280435375),(158,222104838832168),(166,13208413748962376736809),(170,824257699600760999),(171,6125540256393235927987932551790632),(173,788223404620783751),(179,70126220951342272520593582),(181,55012618834602977764950150),(191,1139544310817661106),(200,465521978842596042451436535976),(204,13355924648406880313355),(205,17531343052985563827470346),(215,626468692609219500911581560987),(232,9187577560622870315190),(243,120410953146515),(251,11142698173774585741350),(253,9298276039460415529135),(266,14228791441),(267,138551418126352),(272,5111781311830436381587432015020166),(276,7084382987553988771984),(279,1080969475564880016),(280,8634112159971199967296),(282,17833685210871661313736710),(291,343046002986612182710833896533458345640031),(292,34456525915544702910005266),(307,14631419999),(309,11142887365099632590862),(310,63140926257734053179022696360545189960),(311,1072091135083769661873400815641),(314,64987585052536518210691208),(319,1080969473349263407),(331,136349643120727),(344,11806492703664504217625),(346,73450729886136376067539078),(350,623996742056120854964333166639),(351,36269877760486248263516184),(359,106115288629401),(361,136905506594969),(362,100063276130355),(380,5111766455643455253428475841069195),(391,8929174493463661822102),(426,2194722205415096494736506052334545334784337237764268163175),(443,127008023134415),(445,127008022642823),(465,32039412254177976394006534),(466,1089991520709894349),(478,34714700495735221733825297156590293775344506044445),(481,120960709181647),(483,198465338834984),(489,76473708765677925569274061),(494,2332742054721694262400277683683342),(500,968389382633021643),(507,2810231495004349367675151897262414924309979165),(508,3099417838839076028432),(510,116562259992721),(512,37480722275684918531293224),(516,130304208887976),(517,132505379938449),(524,34759827421229969580310534),(541,599233709255209296722970951818),(545,114852565094406981922807837),(546,921139219441970303187357696050),(547,133605092679827),(555,76171477315281164759916679),(556,5111781273140161196063621714223191),(565,9039999095636131102870),(567,118211594018951),(571,9187573055373639852232),(579,4021768554972837380112),(583,8154375214670621786268),(589,990912320115400731),(593,114852675792889122365546525),(599,139103053766856),(601,1139540462795194525),(608,1099011913835569335),(609,12765628834750780792858),(610,136353804386393),(615,61479310120983581885907971940762877992),(616,37783396502000237560561704),(618,76171477315286115515064503),(643,930969599633468175430514532391),(644,15503933535),(645,111225898316026438285271081),(646,36271648864101102147436584),(659,20106865613482366968483541731550371862),(669,130305953980587),(674,64986552030363142990430361),(676,37783101318056363772248104),(677,118211393020039),(678,3514641),(683,9335169527061703000269),(686,42041866003513379386973340070493716653),(689,1135037413930541228),(690,5111761502371808746430327438917771),(717,1121530463809020113),(718,139104932995265),(719,130307833077937),(722,63145348290971402350547985950191345693),(729,8966198610191946539103),(741,8966135553749580963935),(746,297140974715081595626671513649),(747,162181455118376),(756,76473708779200819280601268),(757,8486331036855090684078),(763,16980246728),(766,7121285486749557317782),(771,1094492920978464918),(790,28992077918),(797,213856219643910),(798,309521584070648513798452412464),(799,213308745809960),(800,224853617901608),(801,222652312666118),(802,224851335921670),(803,139104933011640),(804,1094495120404332698),(805,7084382990303103352984),(806,1121530463741853896),(807,2810167),(808,3547451),(809,21270183513565901537836806884918157372),(810,11142297321521979711530),(811,3547409),(812,216057524879400),(813,3514649),(814,126447528566823),(815,3547421),(816,181972664418344),(817,220455571390504),(818,69520134534379144305860742),(819,3187043),(820,179773641162792),(821,106114953126063),(822,1666466566462398514),(823,164380478373928),(824,164378196393990),(825,1860013037537509390),(828,20335034462),(830,316946806048744545341571121166),(831,3186995),(832,869297544769192109),(833,986406529585561735),(834,218258695880776),(835,136355885244595),(836,542282724054192829381028741255),(838,1914089222441615402),(841,3547447),(842,128650578813027),(843,9335169527060293648589),(844,4722789854223926706202),(847,232760536037143348928926007322),(848,14020088512500852293692),(849,96718677800186443045756969),(854,38689795660247138023440432),(855,8597169144878505476251),(856,3099395317538511470598),(857,911181903773496907051444265040),(858,896342341883292443312474710090),(859,224306009833544),(860,2332704912893443004169322554933270),(861,623978000606390903534432821304),(863,5132063721132225748181771768725648),(866,3481935),(867,3514703),(869,28455207006),(870,3187027),(871,316949224343168704206558650393),(872,2842967),(873,3449175),(874,3514711),(876,13356005721448725102666),(877,13960323275),(880,3514715),(882,100949254004974105169363023),(883,136905574195409),(884,12802463769505168965646),(885,12322906976431257542726),(886,3383655),(887,842270998598467723),(888,3449191),(889,14228791503),(892,2434173912501107104681488659439663),(894,3023211),(895,13577366650333239574576),(896,32342381650910976496230442),(900,11585118278274758623261),(904,73148720008353628869181578),(905,134702725243050),(907,3121523),(908,9150639008432972570679),(909,3449203),(914,1121529913046376658),(916,1099011915446534354),(919,70730204097168938426671217),(920,316946806196426584322304425998),(923,7627097171416228316220263823319101),(924,11806492703664504242205),(926,38690238422652149052440636),(927,4722848418613416312911),(931,38690090848697360352673840),(932,3383667),(933,4722929496601989464156),(934,28186771550),(935,4612194984016132948048),(936,38689869442725882091987023),(937,9003105606939157643476),(940,864786795631353905),(948,41875550224941886253657236224845815822),(952,2596457950851484440261049218203698),(954,1116992773347090489),(955,599232499111769452597506089134),(964,1116998270905163831),(971,7121285486749355933850),(978,8929264569304701395113),(993,1914056233065988110),(994,783705505234690097),(997,76171182126832593577050159),(1017,119857236893723),(1064,133605361377478),(1065,14430126151),(1066,8633923006042299809964),(1067,599232494425719926745372942378),(1068,2629935),(1069,783720353071489158),(1070,103366643605651),(1071,3547457),(1072,102816283074587),(1073,3449209),(1075,11806425166163170754577),(1076,3383599),(1077,13872496542763753201752),(1078,28723642462),(1079,27717009502),(1081,38690090808156164995727385),(1082,113643749955257344492838937),(1083,36574286196931022469922886),(1084,1040449725651370188),(1085,4722911482202540408888),(1086,3481959),(1087,38689869460746878073749542),(1088,626471110608410154864590667915),(1089,9334894775043940892811),(1091,9335146978823103701131),(1092,1094495670428688586),(1093,37783101309046965024546833),(1094,103366642720795),(1095,5132051341127000919071551087108270),(1096,309519165923712734181814820878),(1097,1094478076094898346),(1098,1441214007528063023),(1099,8855139778499468304443),(1100,118210788794503),(1102,11142315338119512449038),(1103,11142671185715952746510),(1104,1094477525801844870),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1107,1035943925054292115),(1108,911198831170329092483483123760),(1109,109962371203209),(1110,118211527385238),(1112,9003105606937009922230),(1113,139104596893867),(1116,38688024574640084908032014),(1117,16174973137),(1118,1139547611231568050),(1119,13688060632172052840508),(1120,1121528812662317265),(1121,599229175598801197092744413318),(1122,3449143),(1123,3121473),(1124,14631485535),(1125,3383643),(1126,3416379),(1127,102814874558598),(1128,4969712802281476021418593589100570),(1129,1253440),(1130,121510733422799),(1131,16980353224),(1132,3481903),(1133,14362984543),(1134,3383607),(1135,4464634531777360658488),(1136,38688024552122086167093270),(1137,8486326530506415587462),(1138,4722875441308947120175),(1139,576512433712496688),(1140,38689426680315922522431502),(1141,3547439),(1142,1697883450952171534),(1143,111834973213594453799485490),(1144,3416445),(1145,1121529910227468455),(1146,1121496924475826326),(1147,1139516821147631770),(1148,103366643826827),(1149,842269349062525062),(1150,38688024574640084908064806),(1151,1139547611231699122),(1152,103366642786331),(1153,139104932995241),(1154,3416411),(1155,16912490617),(1156,136352327803005),(1157,16644571265),(1158,139104932995256),(1159,139104933011688),(1160,136352327802993),(1161,990912328639307915),(1162,8929260079443331440723),(1163,1134992872366907451),(1164,563001634830286877),(1165,8486340029205837258813),(1166,13208413754460270542886),(1167,133056611278947),(1168,869297544702107818),(1169,3481969),(1170,1135039063399211180),(1171,3383659),(1172,309521584070648513799190675530),(1173,94905289007684416478355482),(1174,1116994424628682904),(1175,4722789856972504424465),(1177,34760233245086644238106650),(1178,1400682712608161842),(1180,8486484158686758821927),(1181,97021019953570592118505501),(1182,13688060625574446301264),(1183,1116998273120706712),(1184,1400683263504826418),(1185,102808431255595),(1186,102816753819802),(1187,316950433453554850310979813432),(1188,98967926169768),(1189,16926990841658739207225358),(1190,16624574905800796888285198),(1191,8633918497494601515146),(1192,1859759),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,138555109056627),(1196,3416435),(1197,11142315338119445266446),(1198,38688541105998743982129169),(1199,1139547611231699154),(1200,13651153631026661179442),(1201,32644945066125572801159182),(1202,1364623676401926186),(1203,42041866003515193292261140621826621614),(1204,9150639005139001606187),(1205,11585073224686030372890),(1206,13208332681418425950255),(1207,3121467),(1208,31133455732197912253612054),(1209,11806461178466844139537),(1210,13651113095330943262770),(1211,139104060407925),(1212,36574175493948579860906031),(1213,139102985822269),(1214,105561236906039),(1215,990912328639144083),(1216,3481963),(1217,9335169527061367455956),(1218,11585073225236054728730),(1219,109411771653779054783848495),(1220,3416427),(1221,284758853980834193189330411567),(1222,139104060145781),(1223,1103514963975757970),(1224,1085473625686335657),(1225,38689574254271261716135983),(1226,11437765008663691845682),(1227,134156727500975),(1228,1925198),(1229,1581080),(1230,16175038671),(1231,1139544860908855483),(1232,1080959577744744497),(1233,12322888959833724805134),(1234,14020088508102268911676),(1235,83568722632727),(1236,118211393167510),(1237,14832853192),(1238,65893393987040003142942866),(1239,129207314825421),(1240,7084252354570109820987),(1241,118211594215559),(1242,936862535503896711),(1243,118211594117267),(1244,120410617782426),(1246,121510196502728),(1247,1135044011537268948),(1248,1950120765420929071),(1249,2535588437305695620888026249879581),(1250,3023159),(1251,41374756954766328141042719425248485405),(1252,1020137852615619341748288585776),(1253,16711614569),(1254,118211594559695),(1255,1135043461982617789),(1256,136355885326525),(1257,133604756594739),(1258,69955552220664109067963232467118645286),(1259,1094477526070509718),(1260,1094477526070542490),(1261,869297544030929050),(1262,8855486591412219510928),(1263,15975398314778928013338),(1264,136905573867689),(1265,133605361377430),(1266,11806479192865622056977),(1267,133605831188693),(1269,139104597270716),(1270,16712106153),(1271,8154384215269987958920),(1272,55501394366766112973369486450928992270),(1273,118209782145162),(1274,851278746333962378),(1275,1094498968359362743),(1276,138554706436213),(1277,4722789871818260496410),(1278,1053958323832209555),(1279,8634067138824709456076),(1280,1441220604597829661),(1281,4612194984015461744688),(1282,131955691208861),(1283,1099011914909311159),(1284,102815746965565),(1285,136902151184556),(1286,1396217599444312114),(1287,8966176068551893532811),(1288,1035925232752582790),(1289,27918336094),(1290,4722789854223926640666),(1291,25569525854),(1292,1802321),(1293,4722789853673566847002),(1294,316949224343254284145827381304),(1295,1950127362490695709),(1296,4722789852024635015190),(1297,783710457399689350),(1298,14430126215),(1299,38689795678261536532955184),(1300,139104932995253),(1301,1139547611231748280),(1302,1035946125889749192),(1303,109413756493959),(1304,623996742240588306150480822446),(1305,8486331036855090659496),(1306,15906603213),(1307,1941709),(1308,15906537672),(1309,13208413754460270772294),(1310,824256049930616982),(1312,116010826260627),(1313,69521167669158457826787462),(1314,316950433269073898775002185776),(1315,37783212016548400826384464),(1316,1035942827086372998),(1317,136905574195431),(1318,5050916749138479490109036281053388),(1319,1139547611231781084),(1320,118211594076231),(1321,1080992019110232231),(1322,623997044361407791257462669479),(1323,9298276039463033012434),(1324,986403780672577675),(1325,101167352135719),(1326,9335147007963584700620),(1327,139104530301141),(1328,1085473625149415592),(1329,132503232192657),(1330,12765845008632473411666),(1332,98416425255046),(1333,14428987415),(1334,11806425149669825175577),(1335,101167352135815),(1336,136905573802167),(1337,132504104632497),(1338,133605831123122),(1339,9335151511563212128460),(1340,1121529914053157077),(1341,544987236320862256),(1342,75262421235841874316984368),(1343,6490886100053677720783442755985468),(1344,36574175471422335386845231),(1345,69290938346567771454956415572857290778),(1346,1139540462862344379),(1347,1139531665762771132),(1348,599232500292500697545736077446),(1349,73450877460088965743984778),(1350,990912328639324365),(1351,133605361377485),(1352,15385688009759605358652),(1353,4722929496601049923644),(1354,1950129011758170168),(1355,576512433712496696),(1356,492728548786953075409384194062),(1357,1139531666299707580),(1358,1139544860908806301),(1359,111829881547431942942285874),(1360,1666466560019808338),(1361,8486488680436583743688),(1362,85222285721734),(1363,118211594117258),(1364,76473745650166570851860680),(1365,120960977616923),(1366,9335174027361318961352),(1367,120960976576587),(1368,127248629510947468810272790),(1369,563001634830377008),(1370,3039579),(1371,12323321336185217474634),(1372,104576031423286146071412815),(1373,37480832969660159670714408),(1374,15385161086953331720284),(1375,8929066404873044705419),(1376,14430027859),(1377,14429085767),(1378,1089990971021230278),(1379,1139544311555875029),(1380,8634004038394227417170),(1381,70729097265501268822294696),(1382,8966153571994233585811),(1383,14429634631),(1384,626464155521392693811075358776),(1385,9298276039463033086162),(1386,1058466873409495179),(1387,8670960626972128403595),(1388,76473192009122789901680778),(1389,1139516821147566234),(1390,1089975025887764626),(1391,8929066404872709161106),(1393,1396214294534086678),(1394,1139544311555645621),(1395,1855553419583356976),(1396,846779546028187787),(1397,1058449279075721355),(1398,968358042658750598),(1399,8929215044004330766538),(1400,136905506611381),(1401,132504036917312),(1402,70729097265498520244568235),(1403,7708107968796173888456230609363004),(1404,1058452027854921882),(1405,1089990971021205705),(1406,1089998118048161993),(1407,139103053725791),(1408,62478827583202574600462077227852234808),(1409,599233709292125307270466224332),(1410,1094477526137757862),(1411,599232500034115663481835536518),(1412,118210990096519),(1413,1121502422705299632),(1414,136905573474455),(1415,8929061901822569136274),(1416,127008022913159),(1417,1135044011537268957),(1418,1135044011537342665),(1419,41875732786451682312077987517155360936),(1420,136901614207129),(1421,136904768495769),(1422,11806492736650255753272),(1423,1121523315238166681),(1424,4612109392530448465962),(1425,1139547610493149365),(1426,75264192600716640523985070),(1427,1139539913106481325),(1428,1139547609687875765),(1429,8929070911221921120426),(1430,626471715514145429128184512692),(1431,1090000867967975594),(1432,9335142501614171562171),(1433,1135044011537080521),(1434,4722888963654916227154),(1435,6936818045462168944774),(1436,8966176069101918019757),(1437,1135041812513849533),(1438,136901614297260),(1439,136904768413865),(1440,136904701305001),(1441,8486484121854260568154),(1443,76171514204273412018962632),(1445,8892393620597372199057),(1446,139104597278893),(1447,130306826453197),(1448,1094478076094898330),(1449,1121529911972421813),(1450,1441220608355999797),(1451,1139544862318100653),(1452,869297544769175725),(1453,73450729886136926427529384),(1454,1139547611030405333),(1455,113809252556943),(1456,9187564044322335940742),(1457,1139544861915488429),(1458,136905573933257),(1459,13651153627726985224245),(1460,9335169527061300281544),(1461,1089990971021189321),(1462,139101174472872),(1463,747805852612901954708832616486),(1464,1139516821147631786),(1465,7464543302034975121872213387386988),(1466,851282596369686674),(1467,1094477525197996179),(1468,1666430276136091730),(1469,1666466560019677234),(1470,626472622208523650349258932396),(1471,8486466157489234174016),(1472,1080994218401956011),(1473,1094492920844198035),(1474,8965964399367460831366),(1476,1139547610829095133),(1477,139104932528309),(1478,1139544311153000629),(1479,1139544312226742453),(1480,1950089428668301334),(1481,85768014356507),(1482,136904768495785),(1483,9335174030110098104529),(1484,9335151511563211866289),(1485,106115490054193),(1486,599235825281095878511418294406),(1487,104575551798932480008347677),(1488,74055672631994578025996458),(1489,6863017558368784269427),(1491,32038674276311596202786826),(1492,133605830647955),(1493,76473745663672971553325268),(1494,1058448728716075162),(1496,94018647244934),(1497,8154384218563153469494),(1498,114852675792881974466011165),(1499,1747432393037717551),(1500,14832697501),(1502,1819489987075645487),(1503,102816485294234),(1504,139104060350652),(1505,120960977551507),(1506,1094478076094881962),(1507,1094478076094660755),(1508,139102986313901),(1509,1121529913046163637),(1510,118207567487111),(1511,869298644482097320),(1512,106115557187752),(1513,103366643761299),(1514,94905289007702009469853725),(1515,1695790),(1516,126457662332999),(1517,761937),(1518,85770296074299),(1520,1139531116342476954),(1521,124258908258418),(1522,136904768422005),(1523,1103514961828012178),(1524,15201184540224685473840),(1525,118210788909194),(1527,1950085030084952078),(1529,9298023808193931870364),(1530,9298023808193931911324),(1531,6899906535768877908119),(1532,8966135548799832473746),(1533,1094498968963571890),(1534,1094498968963571893),(1535,6125438744705404038538038238920710),(1536,73450582456316567458594962),(1537,9150688559029829476539),(1538,579422437386256546727319519370),(1540,18136064235226508149735438),(1541,32644945066119525420056590),(1542,1040449725651321031),(1543,599232499111764944048062873734),(1544,31131758528153741401669642),(1545,13651113095330943262802),(1546,544759813427198308464242081834),(1547,111829918476942290041921591),(1548,1878064824006098994),(1549,4722789847626051567654),(1550,11437499272096421175334),(1551,12766200854575686836250),(1552,1085473625619234989),(1553,128107534688406),(1554,1121530460318908568),(1555,134706416558269),(1556,8744666513181148037259),(1557,109412029908202684592807978),(1558,7342742365850772844723108072390698),(1559,32340979549720044529565710),(1560,599229175598864247485581377675),(1561,1080994218401956017),(1562,626471413208890021335142990008),(1563,1089992620221554834),(1564,1094477524124196907),(1565,1860017436120891414),(1566,1139531665762648237),(1567,8634058074443668545626),(1569,2332732137901572505995236178280458),(1570,9335174031210079281335),(1571,9335174031210683580598),(1572,79170139185167),(1573,113259361722383),(1574,105560699969583),(1575,13577312602188029632529),(1576,111225898279992691517685777),(1577,4722789847075960176654),(1578,129207314784410),(1579,13577884572536791695408),(1580,1135039056150757441),(1581,74960522101592658407694488),(1582,13577366650333306880080),(1583,9298140914430573641883),(1584,1441290432109838392),(1585,133055739748507),(1586,13614120508748389236750),(1587,76473708734137883092770989),(1588,9335169527061367193780),(1589,842272098110234792),(1590,623996742166805818611863011478),(1591,8486466149785069477952),(1592,102816753819818),(1593,76473487157030168680571050),(1594,995415378779332754),(1595,9335151508261589835914),(1596,833262149740863630),(1597,616567590367932117104318840988),(1598,128754529720290032476517113862),(1599,8634062630277010899082),(1600,968374537145409671),(1601,73146948904731627220058258),(1602,1139544862318100657),(1603,1974499),(1604,1139547611231781052),(1605,8486321992267675230262),(1606,9335151511563211866284),(1607,626471413208682846405227020459),(1608,1135028616763613340),(1609,117655865073689),(1610,128651249983597),(1611,968389380820631698),(1612,6494042137350181625991),(1613,846779546229629067),(1614,13577348635934797389872),(1615,111225640025577860217970735),(1616,1139516821147680944),(1617,9187564045973885362352),(1618,75264561531091216351428796),(1619,1974378),(1620,139104395862189),(1621,1974318),(1622,914332989407846546),(1623,1139547610761617589),(1624,1139547611097538781),(1625,9335174003719671251113),(1626,16175038676),(1627,79169199677487),(1628,1139547611366039772),(1629,139104932995244),(1630,119853948723275),(1631,111834567592453638510764082),(1632,133605830058035),(1633,11585037196439035723823),(1634,599232500292500700848365093064),(1635,13355929156955920621615),(1636,15503900767),(1637,1121524415823773900),(1638,9187347846252058771629),(1639,128106997809320),(1640,136904768495799),(1641,134704335896755),(1642,1080981022584717456),(1643,1080984871143850128),(1644,76171514204273412153131152),(1646,1103483076057931942),(1647,7932924208295196156042),(1648,316950433269082905973854011442),(1649,1049465171444646094),(1650,1139516820946280621),(1651,8929061902373466046630),(1652,9298212923639857995875),(1654,76473561092630749182853276),(1655,100615448084504),(1656,132505177284623),(1657,1121514518809747640),(1658,954876934013632654),(1659,1103511113872875695),(1660,128657693171867),(1661,9298276039463032750258),(1663,102265051635847),(1664,4612208486566060294173),(1666,13208386729564038815782),(1667,74960522106096258035064984),(1668,1139516820879220912),(1670,108202698242195238399959087),(1671,599232499111769452597506064552),(1672,9298194954321929101383),(1673,41377130306211539752008481918453030959),(1674,101167351849095),(1675,1581072),(1676,106110456045647),(1677,9298276032309361516649),(1678,9003105606939359002838),(1679,1080981022718935184),(1680,9187347847351838892209),(1681,1099011915244781735),(1682,1121530463808585905),(1685,9150675058121249792105),(1686,9150639029324163661929),(1689,13355924648408021327914),(1690,1094498968359288949),(1691,9150688575523980214422),(1692,846779545692528779),(1693,465521978879489530049099808910),(1694,9187564022332975931565),(1695,8633945524040772264110),(1696,69520023853914703256576147),(1697,1139540462795235515),(1698,9335137998014544093371),(1699,9335137998014611202235),(1700,968375087236792473),(1702,1139543211641364653),(1703,100949475365900790123339790),(1704,9335169527061702738093),(1705,139104060399804),(1706,8855306447427124691112),(1708,842273747646120104),(1709,869297544769167533),(1710,1135041812513841332),(1711,2535585960821596911723025896276018),(1713,9298249016208954138736),(1714,7505115550093248009750285254524978),(1715,9150404784419448447030),(1716,869298094524981417),(1717,1121502422705234089),(1718,8043694750228364476572),(1719,623997044472097268399620202696),(1720,74055672537389847249354898),(1721,113643749955257346237980728),(1723,5760432126539666074735619711574022),(1724,1099011914909573335),(1725,133605361377415),(1727,1058466323049701515),(1728,37783101309053563100954672),(1729,7121285486199533084817),(1730,842270998262898835),(1731,1094477526137757831),(1732,6899911046515666509959),(1733,10403111055),(1734,1094498966681591986),(1735,85770296336475),(1737,111229772163807112736407569),(1738,8154424767462272884882),(1739,5132063722038993922395282962063532),(1740,136903225057464),(1741,9298262511619103187123),(1742,118209782145048),(1744,131951059410991),(1745,120410617364555),(1747,8523238036351483216022),(1748,7121285486749288890539),(1749,13688047119174080364604),(1750,4612231017210527318076),(1751,4929066279031579845472555744329754),(1753,128656685621323),(1754,1121528811319910569),(1755,132506586898503),(1756,1892458),(1757,11437499272096421175318),(1758,1139513522210095258),(1759,846779546028318867),(1761,8486430115490425069607),(1763,1139544861982597307),(1764,128646820257835),(1765,9150620988537844391975),(1766,1094502817254269129),(1767,1094495120404390089),(1769,233104854622302),(1770,36574175471422335386771481),(1771,11806492730053185994799),(1772,11437247068317056942099),(1773,1121502422369714342),(1774,136904701386921),(1775,1121498024188764299),(1777,136355549028417),(1779,118211594313875),(1780,124806113878154),(1781,37783101309054662545375249),(1782,13208337187768711438383),(1783,69521278372144197561409710),(1784,139100906021032),(1785,1914089222441812010),(1788,1139543762806513837),(1789,8966135553199758000274),(1790,517286689427102108695301729244003095109658),(1791,792729753094307879),(1792,136905506693301),(1793,14765686991),(1794,1139547611231649980),(1795,38689869402176441069002778),(1796,9335043399330544656560),(1797,13872496542763753201720),(1798,4612194976866689835055),(1799,891425031574052344718489354278),(1800,6774938895399978805198602399047727),(1801,117581244339748101828427814),(1802,3911169165217732329512),(1803,9335174031210683621558),(1804,1139544860841803964),(1805,950361788171845811),(1806,1089998668676251814),(1807,623997044361407791257462661287),(1808,139104060121269),(1810,824242854582894726),(1811,9335174029561348661427),(1812,1139544311555612853),(1813,13429788193594314154028),(1814,508958439301939247),(1815,33798608172834084745915700856586253414964740284426),(1816,76473745650166568704188588),(1817,76473745650166568704114856),(1818,38689869460746878073782314),(1819,7261399777570449922909246547361830),(1820,103916131229862),(1824,139104060145821),(1825,626472924439956028313915015356),(1826,11142189240628413808657),(1827,111830250545370408986271794),(1828,134154512908402),(1829,76169411027718040785748122),(1830,66497856896835771717288075),(1831,108202661326189092844003375),(1832,9187573052623585460403),(1833,136902688047273),(1834,950362888019001491),(1836,9298262516566905512115),(1837,1121529362954821816),(1838,1139547611231322284),(1839,846779546229424262),(1841,9150404794861318774800),(1842,9150404786067171975228),(1843,7600923328665922953231),(1844,9298239962829606625341),(1845,8043627195683057139850),(1846,139104932995281),(1847,139104933027954),(1848,287236849089221411937397956634),(1849,6604510890821396422682),(1850,8043708243427744768027),(1852,6491118844266153752437046743785486),(1853,136905372786872),(1854,8855504605810728960144),(1856,119857237680263),(1857,792357796324418884869007278127),(1859,134702188298408),(1860,9298275991627162460221),(1861,139104932765880),(1862,4464621024277013389359),(1863,76171514069136283052466355),(1864,136905506619573),(1865,1094478076094881946),(1866,8855491110951476633678),(1867,936862535504150543),(1868,108203104088588605979025455),(1869,11437819058456290058278),(1871,111834936590322284357967927),(1872,11437814554856864014358),(1873,9335151511563211907253),(1874,11142914363599129722894),(1875,15975961310911032246286),(1876,1094498966950027442),(1877,8855491099955487432747),(1878,1080963428250927248),(1880,73450766806648320945479854),(1882,1139543209829400749),(1883,8855473044873370263623),(1884,139104932520117),(1885,1121502422369706153),(1886,8929075414271926919334),(1887,7707939643711617773674649356976188),(1889,8486484144393913065499),(1890,8965959893569615552647),(1891,76471679376112044857458838),(1894,71032730740514020681687179),(1895,1892398),(1896,106114953125934),(1898,75264524637588223847489710),(1899,1925166),(1900,1121528813870129335),(1901,38690090848697360352739384),(1902,69520355917831526730317998),(1903,41377130281440345853462480665695289490),(1905,1892430),(1906,616568195125877223662843969680),(1907,38689795660254835544285201),(1908,5111783784686835339746356487331996),(1909,5111783787408652625982233968566452),(1910,1035937327380496551),(1911,842273747645841542),(1912,1974350),(1913,38690238436166247341867100),(1915,940906973449409311594649436220),(1917,76473413397076021429518480),(1918,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141612a84330b81 0x1262d9804904cd 0xfde3d583f70f19 0x230c18183230361) (w 0x1eec49487b88b67 0x324c1fb47338f6a 0x12b453481390b66 0x125c25580cf0ee6)) (q (w 0x232400480a9015a 0x1e9c00080490f6e 0xfde3de88db0af2 0xaec3f4c54312f1) (w 0x1ed43de83f70f5a 0x1efc06787730f72 0x2a405684970956 0x43db88c90012))) (q (q (w 0x344c2d987ac819f 0x12453480cf048e 0x125c25587bf095a 0x400480a9015a) (w 0x236c2bc87a71192 0x1ccc27f8458819f 0x1ef43d887bb123e 0x12ac1ca87bf048e)) (q (w 0x19940578497093a 0x12400088e3114e 0x1edc3dc87b51192 0x116c3a48c1287ef) (w 0x48443588770e56 0x13fc3dd891f12ae 0x15e41fb41218f7a 0x94456c43f791b6)))) (q (q (q (w 0x2406783f688b3 0x33e46d85710002 0x2bfc489898f14ed 0x1c46488db074a) (w 0x1c0878c30874b 0x48609087b687ef 0x1ed41d287b1048e 0xebc2bc83f70f72)) (q (w 0x236c06780491192 0x22067c8db0ae2 0x91e06781e70002 0x3642bc88a708d1) (w 0x91c00480cf04ce 0x109c70142478002 0x2b0c60943a58926 0x1cec37687491476))) (q (q (w 0xfa4249445b899a 0x12ac1d783a487d3 0x50c0e7855c8b67 0x27fc21389830ac2) (w 0xd6c1e9455d8956 0xf4e25584c90aba 0x514084833900cd 0x2c8c59f813b017a)) (q (w 0x4ea033c00719a2 0x43c084825f1bb6 0x294c1d485e50932 0x19c1c78aa90c9a) (w 0xf4c5ae84c9042a 0x16cc255800701ae 0x2f602480cf048e 0x11b212fc6970ab9))))) (q (q (q (q (w 0x16cc05e84c91486 0x91c06780010956 0xebc1d280ce817b 0xe41c943a5848e) (w 0x1ddc1a943d38a42 0x80c64e45b3867a 0x258441b87cd0ed6 0x1cec3a187491246)) (q (w 0x1a5e3df8543134a 0x20e44278d5f1095 0x36ac4b046978d2e 0x1cce41f88411086) (w 0x358c42488bf1ac9 0x8cc3998697108e 0x16cc17f8303060a 0xf4c0a0813f058a))) (q (q (w 0x204029807b0276 0x119c1f8841718c6 0x18ac379835d06de 0x127c12380490002) (w 0x38a34bc0cf01ae 0x2c5c07d445b88b6 0xfc4040807b0276 0xd744df836f0a3e)) (q (w 0x2f402486970de6 0x129c2548247075e 0x33c06b83a5095a 0x3ec4d4835c81f7) (w 0x33c1d284a9094e 0xe961d4849281f7 0x1c2c493891f0db1 0x1a5e31585430b12)))) (q (q (q (w 0x1d24399c4171825 0x16241ca870b0926 0x18ac27f85c50d2e 0x1a5e3dd87b70a86) (w 0x1ef45998aa3168d 0x1ed426483f30d2e 0x33c34bc7bf0f72 0x1dae07d8049017a)) (q (w 0x304a22dc5c508b5 0x1c5e31586130e2e 0x51403281a100b9 0x181409d8ddf00f2) (w 0x15ec38b85c314e2 0x105c631848b01ae 0x2c4c6718c230a3e 0x12a41ae84ad0a86))) (q (q (w 0x116c3de84a7048e 0x1243dd876b093e 0x1ee405e87bf0f6e 0x17607d80cf0f6a) (w 0x3af447581471d49 0x1afc2c482c50e2a 0x1ef477d84ff028a 0xe3c033813b1896)) (q (w 0x35c26483f3042a 0x154c3d38b0706ba 0x2cbc2b985410aaa 0x1264213810900ae) (w 0x18ac2558ad50926 0x1ed41d880490002 0x91c02e85710f72 0x171450e4065819e)))))) (q (q (q (q (q (w 0x3b343de82a109fe 0x24941ae813b1666 0x132451b83f3042a 0x15cc2a08b0701ae) (w 0x109c0848057165e 0x18ac56a84930932 0x1ed41d884d90002 0x1efc02487bb0f72)) (q (w 0x33c123805d00ca 0xa8409c8354817b 0x218c64f85f90f5a 0x1d0c3a086ed1246) (w 0x12431586130e76 0xb142d940fb89fe 0x6861e9813b0282 0x6821aac2bb0d75))) (q (q (w 0x1eb424e813908ca 0x2cbc0d3835500ae 0x1ee43da80fb0a82 0x12a41ae84ad093e) (w 0x35c3b987a7094e 0x15cc00382f9181e 0x171400083b1017a 0x1efc02487bb0f7a)) (q (w 0x33c123805d00ca 0x3ec10a80e881f7 0x1eec31587bd0b8a 0x15c43d384a70f7e) (w 0x1c17c8c0f01ae 0x19412380bd0ae6 0x33c000805d0092 0x6861648ede81f7)))) (q (q (q (w 0x2522d9c62b1489 0x13402981a70456 0x1c5415089c0809b 0x15040a1858b1a1e) (w 0x8040268b2f0aca 0x1abc0d087ad0276 0x2ccc27e851f0722 0x303c06b80fb1626)) (q (w 0xd742b987a705f2 0x2f425484a7095a 0x1741d887b900ca 0x12426c80010c56) (w 0x1361238007019e 0x17a419a85610c45 0x15e40248efb12ce 0x11a41828a9a80bb))) (q (q (w 0x1dcc42f80d70692 0x1d64359804f0e2a 0xfec379805d0f5a 0x18ac26483f3080a) (w 0x99c2bc87b90f6a 0x235c02687bd019e 0x33c026826716d6 0x1ccc233404f8092)) (q (w 0x99c3dd83ed0b8a 0x196097878c80bb 0x1d2402e40bd8636 0x13241f985890e16) (w 0x33c2a184ff0c56 0x1efc3da87bd0092 0x1343db87b9009e 0x1efc24f845a80bb))))) (q (q (q (q (w 0x33c3de804f00ba 0x1243dd87b90f6a 0x1bcc2fb404f8f6e 0x11341e1405d96ba) (w 0x193402e8b47089e 0x33c1338b6b009e 0x99c2b88049009a 0x1bf42c44049809a)) (q (w 0x304a026c62b0a5a 0x13e3158543127a 0x122067cb330829 0x68646d80fb8ad6) (w 0x12620d3c2930c11 0x310a115c3a9021e 0x330c66381bd01ee 0x1944493889f1aee))) (q (q (w 0x1d1439d88eb0cbe 0xf7430b81530296 0x1e343d587570622 0x1eb409c8c4b0f5e) (w 0x2e7406b877306aa 0x79c004803f0c56 0x13342b687a70002 0x17142b387b70f6a)) (q (w 0x321c2e587bb0f7e 0x3ec0d082670092 0xc1445f897482a7 0x18ac18182ff0466) (w 0x8a42a2813a848f 0x14744c885a1044a 0xc1417e824b028a 0x304c3a4873b0d42)))) (q (q (q (w 0x68c24e8563082e 0x54c087824700b6 0xd7458a87bd0b8a 0x12a425384ad0f7e) (w 0x1eec264849f0956 0x15b464387b70b96 0x243da80490ace 0x3ec0d0826703ce)) (q (w 0x2a8c45d41538002 0x10340d080fb04ce 0x15d4024c04902a6 0x25fa0a9c8db01f7) (w 0x68611580090862 0x6341a68a5b03c9 0x312c3e5830305fa 0xaec44a42258272))) (q (q (w 0x8cc11287ad0453 0x217c475874912c2 0x1dcc07187450e76 0x35c3dd841718c6) (w 0xdc4236885108ce 0x1ee40a9804906ba 0x129c254849f0f6e 0x89607d84ab0f7e)) (q (w 0x1e9a123c3a513fd 0x1242bb856f044a 0x2c4a112c7bd0992 0xd741b8851310a2) (w 0x132425584a9094e 0x99c0a98049044a 0x15a4024415381f6 0x124a0a9c153044b))))))) (q (q (q (q (q (q (w 0x13ea149c9ff0762 0x10540a38371071e 0x1eac475822b03c6 0x80c2c688910e2a) (w 0x109c10a87571896 0x1edc26d82470a86 0x15dc004856f0f4e 0xfcc024862b03ce)) (q (w 0x413388db02a6 0xbe63df82250f72 0x15044c18b1f00cd 0x18ac2c7858d09fa) (w 0x8543ab820307e6 0x79c0048247084e 0x1ee400081530ade 0xbe42bb87a7044a))) (q (q (w 0x19e02488db04ce 0x43c2ae8b411105 0x23ac44e87ab0456 0x312c10180670e2a) (w 0x91c21382150eae 0x40a981e70012 0x15bc3db82250f72 0x99c17c85770f4e)) (q (w 0x22033c04911b6 0x125c249805903ce 0x99c46d8067085e 0x18f46dc40018002) (w 0x1eec3de87a70406 0x1d5c6e78b330aee 0x129c3df821506ba 0x424f84ab0952)))) (q (q (q (w 0x12446d82670f72 0x6112815307e6 0x2024c4270de5 0x19e3d4800181f6) (w 0x3ee00380a91809 0x2a407d83c90929 0x236c0008469192e 0x14041de878c81f7)) (q (w 0x1bfc2c48175040e 0x1d2449189810e76 0x3ec20b85af0e3a 0x4cc09c81370eae) (w 0x1eac033823f0c56 0x1edc266854307e6 0x170c207864c81f7 0x1dc467087570f7a))) (q (q (w 0x3ec3d6830d1116 0x1eac033823f0c56 0x13343dc854307e6 0x13ea07dc7b70f6a) (w 0x1eb20a9c4fd028e 0x2a344ff42258272 0x3ec3e58ece85f3 0x109c10a88bb0c1a)) (q (w 0x3ee17188db05f2 0xc144ac8b7b13d5 0x80c44e8c090cea 0x8fc3ab81951896) (w 0x3d44c2435580ce 0xf246528499060a 0x304750439186ae 0xe441ae88ad1b32))))) (q (q (q (q (w 0x16bc39086930ca2 0x1e9c2bb87b5099a 0x3ec3df825f06aa 0x1edc03387bb047e) (w 0x22ec3dc8215082e 0x132446d82f9084e 0x16b44a1861481f7 0x23ac3a488f103c2)) (q (w 0x1bfc38a870b0e1a 0x15dc3d38c4b0406 0xfcc31587bd0b8a 0x1ee42a182150eae) (w 0x31f43c643559176 0x312c101808f011a 0x195c11b82410f4e 0x1c543878ab10aee))) (q (q (w 0x162408580c10ee6 0x1264005837b01aa 0x33641e481a109fa 0x150c34b8355019e) (w 0x19c3dd862b0c1a 0x1ee420b87b707e6 0x109c10a87571176 0x1eac26488db05f2)) (q (w 0x1a241bd435581f6 0x28dc0d08499150a 0x36621bdc8db0792 0xd741b8838f02ce) (w 0x85446d857706f6 0xb6c01980f286f7 0x2fc09d814501aa 0x12645428331065e)))) (q (q (q (w 0x28dc0d08ca50c9a 0x85445d83570792 0xce59488db0992 0x1eb45428b8116e1) (w 0x304c390885f10ce 0x366430082a10b86 0x1ed4019835d071e 0x97c594825d06f6)) (q (w 0x3ec3d583550f7e 0x136c3db87bb0002 0x22ec3dc8431082e 0xbe421382150eae) (w 0x2a92019c4c911b6 0x11a405fc4970526 0x101c45d8427144a 0x26bc05f40fb91b6))) (q (q (w 0x2fe46d8a2508d2 0x28dc60a818d165d 0x234c3b941a18792 0x97e03382af055a) (w 0x17e2149c0c10511 0x80c27f815111da 0x15bc3d387b51896 0x1ef42e2825f0ae6)) (q (w 0x1ee403387bb0c56 0x109c10a875701f6 0x132446d8033017e 0x2ccc2b78b4685b7) (w 0x3ec05f842705b6 0x183401984c911b6 0x13fc2e48e1485b7 0x16b42d78175040e)))))) (q (q (q (q (q (w 0x248c4ac858d0b12 0x3046dd868f0d16 0x2da412f8541115a 0xfcc31587bd1306) (w 0x8543ab88db0a4a 0xd563dd8067047e 0x68651b89770341 0xa846dd85c31281)) (q (w 0xe3c6cc80c10c02 0xd540d0835d115a 0x1ee403387bb047e 0x2fc213841701f6) (w 0xcc26482db0f7e 0x2fa454241a191b6 0x23840f187ad10d2 0x1ed4625820302a2))) (q (q (w 0x15cc2b787730f4e 0x2434180c101aa 0x6843d58ad51662 0x10c421382150eae) (w 0x1efc07d80bf0f72 0x13241f9803305b6 0xce03388db0c56 0x125c23480a9192d)) (q (w 0x133402640bf8002 0xfa4264404d8a86 0xcc26480490066 0x3562ba80328093) (w 0x13a07dc3af07ed 0x13fc411804d155e 0x100c3dc83f30242 0x27e43df80330992)))) (q (q (q (w 0x13602487b70f7a 0x13602680d50f69 0x13602685710065 0x13e3d38d130f59) (w 0x1324090c3eb0925 0x263c32641a18066 0xffc06a81a1085a 0xcc26486f30806)) (q (w 0x482024c04d0092 0x1bcc1fd8a77089a 0xcc02484c90806 0x25d2019c0330ae2) (w 0x1d2443184e90a0e 0x1624385870f0dda 0x150c3da84ff099a 0xfcc20187b90aea))) (q (q (w 0x99c31587b70992 0x1eec3de85c500ce 0xcc3df801f0066 0x193422689cc8093) (w 0x23243798b330a12 0x124264899d04ce 0x28ea024c03304ce 0x1cac376804d90a6)) (q (w 0x29dc2e1844d0bf2 0xfec12f86f30c56 0x1eec3db84cd0092 0x23242ba87b509fe) (w 0x132420187b90f7a 0x17206ac03304ce 0x100c1ff80d50a12 0xcc02482670992))))) (q (q (q (q (w 0xce01982670ae2 0x35ec05f8aed08d1 0x10bc24b849300b2 0xfa417c40498066) (w 0x36844bc8224817f 0x48206ac7b904be 0xcc26486f30856 0x1e32024c04911b6)) (q (w 0x15ac46d41218262 0xb6e4d387b08343 0x34d205fc0bf0991 0x18ac14485f90466) (w 0x1c3c349886304be 0x1ef427f85890e2a 0x1ed426b84770a86 0x297406083770f7e))) (q (q (w 0x1bcc30387b90852 0xfcc20183ff07f6 0x99c31587b70992 0xcc02488c900ce) (w 0xce02482670ae2 0x144c2a187170f69 0x18243dc84170b86 0x1ef458a8cf30c0a)) (q (w 0x1eec019849f04be 0x17e2024c2a10f7e 0x1a4c431828b02a6 0x38c06087450e82) (w 0x15a41b887b908da 0x19c019849f0c56 0x38e3df85c50f6e 0x15b40a9c1510f4d)))) (q (q (q (w 0x119c060835f12e2 0xbe63da806708d2 0x1eb41aac1391895 0x1e9c1a5815103c6) (w 0x13f42d0856d03e6 0x217c475872b0bf2 0x1c5c39087490a82 0x1ee417c84171826)) (q (w 0x19c24f862b08b6 0xcc25587bf0b8a 0x38c3db87b5099a 0x12a4253835d0956) (w 0x24d46dd40e38066 0x309464187ab047e 0x1c5c2e1860501e2 0x10c424680c1099a))) (q (q (w 0x308c2a187b5082e 0x26fc3dc851319c6 0x407187bd162a 0x1efc03387bb093e) (w 0xd743db804909b6 0xcc25584a9094e 0x8fc4a0828c8093 0xbf43d387ab02a2)) (q (w 0x9dc3da80c10ae6 0x2cec2f785131846 0x182420b848d0b86 0x97c3de8cf30c0a) (w 0xd7403387bb0956 0x12401984a70952 0x29ac48e40e38542 0x15cc3d381510516)))))))) (q (q (q (q (q (q (q (w 0x1cd439586930dda 0x159c3dc84ff0bf2 0x19c315856f0f6a 0x1efc2e280e30092) (w 0xbe63dd80330956 0x5440f2835503ed 0x80c4e441f780ce 0x14fc09c85410eae)) (q (w 0x7dc44a818d0f5a 0x1a3c46e88d90d4a 0x15cc3d381510516 0x1ed426c848b0182) (w 0x1ee42898ce31846 0xbe43de8b15137e 0x12ac3df8067093e 0xcc25384a906ba))) (q (q (w 0x1f6a024c0e30092 0x1f8c3ef87d908b6 0x4dc3d682ad0fba 0x122c1f8801b01ba) (w 0xdbc4d484670862 0x15ac2ba857106ba 0x12a4255849f0002 0x38e0248033094e)) (q (w 0x1f643ed89c70f81 0x1f8c3ef87e10f1e 0x22e20fbc0010fba 0x1e8c3e7831b1b96) (w 0xbe6000862b109e 0x20fc3ce89c30fdd 0x1da43df85b30a86 0x18142e18b3b05fe)))) (q (q (q (w 0x1f1427e81f705f2 0x3bc42d87ad0726 0x6c06e8135026e 0x15d42bc83f100da) (w 0x105c218848b091a 0xdbc4d4857108ce 0x127c000856b06ba 0x1241ec84ad0956)) (q (w 0x7de01984a9094e 0x9aa071c2a101c6 0x1a9412e88690606 0x17cc290834b0282) (w 0x1eb40fb83930f8a 0x4dc07880ef10b6 0x1b400d80dd026a 0x122c246857907e2))) (q (q (w 0xdbc4d484670862 0x15ac2ba857106ba 0x129c25480010c56 0xcc02480e307b2) (w 0x33cc0788c968093 0x45fd8a570156 0x12a41ae84ab08d2 0x38e019842f094e)) (q (w 0x17e2077c049190e 0x1a4c395828913a6 0x13fc51d86f50dda 0x7de033862b04be) (w 0x54417cc9510f4d 0x1ef467982a112e2 0x132c07787b903ee 0x19c23480c101c6))))) (q (q (q (q (w 0x21441b887b506be 0xcc25384a906ba 0xcc2638049085e 0xcc256878c8093) (w 0x3be02481a081c7 0x1edc39685431579 0x1ed427f85710bf2 0x1efc46d849f0c56)) (q (w 0x1ee401984ab13f2 0x3bc12f85750092 0x13a0d0c04911b6 0x16cc0f9857906a6) (w 0x127c30285c31676 0x150c28984fd095a 0x236c4df85710f6e 0x6843de8b150f72))) (q (q (w 0x1efc25384a906ba 0x13e01984ab0092 0x368416d8c3b1391 0x5443d68139026e) (w 0xa842bc87a71a26 0x15c43db8543009e 0x26fc3dc85130f6a 0x127c0d087bd162a)) (q (w 0x12ac3df8067095a 0x129c254835d11b6 0x3322027c0490066 0x35464e41a18092) (w 0x54448e86ed0e16 0x19c1af85790f4e 0x1243dc87b511b6 0x3540a8873083ef)))) (q (q (q (w 0xfc42bc806d0f4e 0x13fc52b848b03ee 0x150c0d087b509ae 0x19c253862b0f6e) (w 0xcc46a84ab0f7e 0x1ee43de804f11b6 0x236c2b8804901de 0x54c14540d58092)) (q (w 0x1eb458d82db0af2 0x1d1442f86931402 0x180415085c30c26 0x19c24f862b0c12) (w 0x1ed407184ab0f7e 0x236c01980d50aea 0x19cc4e440e38092 0x3684100822481df))) (q (q (w 0x1e9c2b587b902a7 0x68602488db0af2 0x16e40fbc48b07e1 0x16cc07785c300da) (w 0x15e43d381510342 0x135c07184fd0716 0x1edc2b587b90a86 0x12ac3df8067093e)) (q (w 0x13c06a85750f6a 0x235425384a906ba 0x15c402488db0066 0x464024c04911b6) (w 0x15d422d87b4809f 0x127c3db804f0f72 0x235c3df87bb0f7a 0xcc464826716d6)))))) (q (q (q (q (q (w 0x12400f40d58092 0xdbc46b401f81aa 0x38e315894681ab 0x8cc2c589c5050d) (w 0x170c09c85bb1b42 0x97c3f480e30f5a 0x7c019849f0c56 0x19c0a887bd09fe)) (q (w 0x149a00fc7b90a86 0x4dc09c87731b42 0x237435288950f5a 0x26a4060825f0516) (w 0x54400f87bf11ae 0x15e43da84d70f4e 0xcc02787b90aea 0x23243de806704ce))) (q (q (w 0x99c2b880490f6e 0x35bc326401f8092 0x5440a981e2809f 0x2ec2071c7b900ce) (w 0x11a417e82fb13fa 0x304119872f069a 0x225414582870f5a 0x13ac27e86090542)) (q (w 0x1b41f8835f06f2 0x23ac34986ed01c6 0x1d1439d83cb10be 0x113c0a8861306ba) (w 0x1ed43d385430b86 0x15d42bc87b90c9a 0x127c31587b70ad6 0x7c464806704ce)))) (q (q (q (w 0x12401988d70f7e 0x19e02482670ae2 0x4bc07886471921 0xfc42b883b881c7) (w 0x38c06e80030036 0xdbc5b58b831352 0xcc000806706ae 0x124464801f04ce)) (q (w 0x113c1bb864c8003 0x100c1ff86f30896 0x2324133801f0002 0x2292000c0330092) (w 0x10ac4ff401f82a2 0xc6c4d2403386b6 0x19e60688508093 0x3ac07680b70055))) (q (q (w 0x27b432585ba8057 0x313c3ee40b78c0a 0x1fda075c7d50eb6 0x1e443f787f10092) (w 0x3be2148a2c81db 0x3094702411994f2 0x113c2df41538bb2 0xe2423341a18896)) (q (w 0x97e2da81d0844b 0x2122133c7890fa5 0xeca1bbc6350c5e 0x3bdc41443798796) (w 0xe460008e6486f7 0x211a1d2cc4b0f4d 0x1eca1d9c62f0c62 0xf0e20b83bd9592))))) (q (q (q (q (w 0xf761fa8c650dfd 0x1a7a1f4c00110d9 0xfae00083991726 0x14c426182e71349) (w 0x21bc4c086e10e76 0x150c3188dd310da 0x39cc6d742e78002 0x101e07e83f78002)) (q (w 0x116e31682ad143d 0xfde1868b9307ed 0x1e321f5c19507d5 0x1b8c32887b71256) (w 0x15a451684170906 0x1e9c24f8c911726 0x1efc3d980010ada 0x25743ab448b8ace))) (q (q (w 0x1eb40ca830d0c66 0x4c43d787bf0f6e 0x159c2b687a70266 0x4559448b8916) (w 0x13ee1e18a2c892b 0x314a283c49f0ad2 0x2c72284c00102a2 0x14c630285278542)) (q (w 0x8745398a0b1d21 0x157628d8b3e8a8b 0x1ee43db839905cd 0x1596000865285cf) (w 0x1eba203c311080d 0x122c3dc42e785ce 0x101c1fb87928b67 0xfde24583b3093e)))) (q (q (q (w 0x1a8c5dc837f0a91 0x185c2e985d10f5a 0x18b442f849f0c32 0x15260008a1311e2) (w 0x15242dfc30d0f59 0x122c1d985b307ee 0x101c3c643f78f7a 0x152624583b3093e)) (q (w 0x15222e4c43304b1 0xfde3d983f70266 0x12dc25d8ccb0c01 0x181429387ac8a93) (w 0x18b442f86170b86 0x16fc0008a1311e2 0x59a293c3f7093e 0xdc42d886090aee))) (q (q (w 0x15245dc88790a26 0x185c2e185308a93 0x28b4468864c8a63 0x424f8c911726) (w 0x172e1668d488b7f 0x174631886331005 0x16e2293c48b0a4e 0x11fa2e9c60109e2)) (q (w 0x32543dc45e99b66 0x127c2b782e68bdf 0xb442e442e78916 0x29c430285b90b76) (w 0xb9c5ee85be8b93 0x149c099848b07ee 0xb9c31885b285cf 0xfde2e9846685cf))))))) (q (q (q (q (q (q (w 0x1eca245c44b089e 0x15bc42142e785ce 0xb9c3df45278e7e 0xdde1bb884e85cf) (w 0x1e9a2d9cab90f6d 0xe6436c45bf9c5a 0x24e04983928bef 0x24145c984c30f6d)) (q (w 0x1ebc3d980011426 0x18ae17384bd093e 0x18f63fc8637102d 0x192e4888de31005) (w 0x21ba315c90b0c55 0x28843e946538002 0x170232bc00104ce 0x19ce2348bf90156))) (q (q (w 0x33ba2d9c0010b65 0xc2c73283470576 0x11a43d6878d0f7a 0x241442f8483082e) (w 0x2e4c22a8a130c5a 0x12f4485849f0002 0x16fc415468385ce 0x1e6418585670ae6)) (q (w 0x1ff400082e7097a 0x2c222dfc62b0d06 0x8041a2462b81b6 0x16ec14880b6868b) (w 0x144c61184d701c6 0x1764300864711ae 0x1a2617385bf0d07 0x1b8c18586391529)))) (q (q (q (w 0x120c3c687ad0f72 0x14643d980011726 0x1764300849f11ae 0x12f420b86470542) (w 0x1804344856f19c6 0x16fe17385bf0bb2 0x19443db819505dd 0x2e4c24186898dc6)) (q (w 0x8cc20b87b30002 0x15a426b85bb0b72 0x1a2e24f856d0f4e 0x11a42de80d104b1) (w 0x1a5e46b82e681a3 0x204a350c1950e01 0x20f2351c8170c6a 0x20aa357c8410c6a))) (q (q (w 0x372359c82f0c6a 0x28942de80d10156 0x2e4c4fd40d188d2 0x1ef235dc7b30002) (w 0x34420b86bb0c6a 0x34675182e30f72 0x16e435fc87909ad 0xf4a37ec35906ae)) (q (w 0x30a42638139156e 0x189464682c7058a 0x1b141758305186a 0xe6437186df0ca2) (w 0xd5c24f8b930b66 0x1a843d342c78002 0x1c062dd89970996 0x6543d38577058d))))) (q (q (q (q (w 0x1c04119800905de 0x2e4c2d986e30ca2 0x1abc37e84170d66 0x1ac223862b0d46) (w 0x1a2c34b811501a2 0x16fc1bc82e7093e 0xb9a068c00105c6 0x1ed2068c0d1097a)) (q (w 0x6541cc86a113e2 0x23ac36287b70f5e 0x2e4c24186e30dbe 0x105c3d980011896) (w 0x4e426b8673022b 0x15b43d3849f0ad2 0x338a163c2e30b7e 0x51410e85a1022a))) (q (q (w 0x15a44c888bb0272 0x127c2b687a7058e 0x274430d85df0b7e 0x45617380d10bc2) (w 0x1ee2163c6bf0ce5 0x1aec1bcc7bd0c6a 0xd5c17182c7082e 0xb1c1bc806a858f)) (q (w 0x16fc24f81150d2e 0x417380d10bbe 0x45610e85a081a3 0x34617384bd01a1) (w 0x325c2e180ab0b79 0x21e409c813701d2 0x105c35d40e988d2 0x12e425a837901d2)))) (q (q (q (w 0x159c2b987a7093e 0x3a617385bf01a2 0x1ee4163ca3b0f69 0x12f407445b38f7a) (w 0x159c1bc40e985ce 0x344074806b0bbf 0x119a068c0010b7e 0x144c278835d0896)) (q (w 0x2d8c64484d707aa 0x1724168814516da 0x1764323860113da 0xb9c17185bf01a2) (w 0x3a644b880281a3 0x239a173c7750695 0x18dc40444f18002 0x28c22dfc909109e))) (q (q (w 0x141a2e4ca0704a6 0x17da345cc910b7e 0x249c52b86978996 0x3b42b2873b082e) (w 0x1e443f287f10636 0x16fc3f387ef0fee 0x1abe0008a9681db 0x1ace0008775152d)) (q (w 0x2024401873d1001 0x1ace00085bf0d66 0x39a45d98e8d1d11 0x1acc3d686bb8002) (w 0x17bc30c46b3893e 0x8041a486a711e2 0x1efc2df87ad0f72 0xc1464d88928c33)))))) (q (q (q (q (q (w 0x2c4412980090c32 0x1e9c25f86b3088e 0x127c06880ed0aee 0x7ec2e446198d16) (w 0x1ace1e18a5683f7 0x127c2df861909ae 0x1eb435d84f08c33 0x31b46a446bf8b7e)) (q (w 0x9fc35f825301ae 0x13ec09a85770f4e 0x186425f85bf1922 0x127c34580d101da) (w 0x450b8ebe81db 0x26242e186b489f7 0xe645098ef30e7e 0x119c27b8a2c8c33))) (q (q (w 0x3244076844b13ce 0x1a2e06887aa81db 0xd1a35ac44b1459 0x16fc3d686bb0eea) (w 0x14fc2db83028d77 0x312c13f81e1031a 0x120c07a86bb026a 0x18b4482885f11d6)) (q (w 0x105c2df849f1426 0x1aee00083d50796 0x14f44ec80f513f5 0x16fc24f86bb0b92) (w 0x105c25f85730f4e 0x1a2c2b38a2d0002 0x3244076856f0d6a 0x7ec22d87d681db)))) (q (q (q (w 0x32442b484d70d6a 0x3443f588310b7e 0x3b43fe8799105e 0x16fc50941fb8002) (w 0x7ec1bd88f10002 0x20c43cc831b093e 0x38b20fdc0ed0ffa 0x15cc3d3837b8002)) (q (w 0xc6c0fd85671056 0x3b441887990ffa 0x105c34b85b881db 0x116e000861883f7) (w 0x1efc1de862f0f79 0x321c35a8a57082e 0x1726648849f0ad2 0xf0c23384f715a5))) (q (q (w 0xf0e24f87bf0766 0x1aca1bbc3b306ed 0xddc1e184d70d6a 0xece648849f0b92) (w 0x1e9c00083770579 0x15bc07685670ae6 0x324428340ed8766 0x1efc31987ac857b)) (q (w 0x20c431987fc8767 0xaf61d982bc8787 0x74a283c0010bd1 0x7940a2818d0646) (w 0x1ea42d081510a36 0x1b8c47585450f6a 0x1ecc26b8bcb0a0e 0x1e9c62587ab1daa))))) (q (q (q (q (w 0x105c15e856d0272 0x15a41ea83d7145a 0x127c08c88bb097e 0x4660768c9101a2) (w 0x1d9c41e8d930c01 0x11fc30b83990b86 0x1aac46588f11246 0xc6c1a486a50d4e)) (q (w 0x2a4435342bd8002 0xc6c20b834907ee 0xe641ee42bd857a 0x43ce879f0eaa) (w 0xf5c15e87ac87af 0x174413f8c4b0f5e 0xaac3ee42bd8f7e 0xc6c6eb8a010f0a))) (q (q (w 0x105c2e183f687af 0x232c47885070c2e 0xc6c1eb86a50d4e 0x1efc2e887ad0f1a) (w 0x27bc0e4889287af 0x44c0a2805100ae 0x111c5888e4b007a 0xf5c5a08af104a6)) (q (w 0x1e9c3d582bd026a 0x3244068849f0aee 0x3b424584bf0232 0x1e9c4638dd6807b) (w 0xf0c2bb831b0092 0x1e643fe88291056 0x46424f803d1062 0x42e88a12807b)))) (q (q (q (w 0x148c0d3816a857b 0xcfc0e4813f03e2 0x14402b846d05f6 0x392c740811306fa) (w 0x16d42ee857b0f56 0xf451684330c9a 0x4640768c9101a2 0x31c61c8c96807b)) (q (w 0x141c261841701ea 0x34641f140c78002 0xe6406386df0d8a 0x1edc0008c4b0f72) (w 0xb2475840c78f5e 0x1e9c3d987ab018e 0x31e09b81390aee 0xef40d3c6310f71))) (q (q (w 0x31c51684170f7e 0x34424f8119007a 0x159c01ec0ed1922 0x1d940a8875a818f) (w 0x18c40008a928233 0xbf418287b90f7e 0x14fc3d581ad0226 0x19342e185b50b62)) (q (w 0x26f425f83d5018e 0x15bc51686b50866 0x127c64880ed007a 0x93c635403d81a2) (w 0x3b66f38c96818f 0x19e21e1cae91709 0x31c17e43d78002 0x105c52840c785fe))))))))) (q (q (q (q (q (q (q (q (w 0x11b420b8a9887bb 0x275a1fbc00108d2 0x412245c16501b6 0x141e4498b5100ae) (w 0x16fc26b89e70d65 0xbf22a2c49f0ad2 0x4bc5a88bc71ae2 0x146462f86010252)) (q (w 0x1a2c25d8bb91176 0x135c4f3803d0a8a 0x151601e81330ad2 0x17dc309850b09a1) (w 0x232c49189810e76 0x159423f83190dbe 0x134600085430732 0x142e25b84bb10f1))) (q (q (w 0x1fc43fa84d1082e 0x1f9c3f787f70fca 0x13462df84dd093e 0x284c17e890514c9) (w 0x13ee00084fb060a 0x1a94241886115ed 0x284c437890511e2 0x1cfc4208801107a)) (q (w 0x2ee41bf84fb0a4e 0x105c2df849f0b6e 0xb9a1bfc50b0002 0x63432b81e110b2) (w 0xbfc13f8c4b0466 0x494097813105fa 0x15dc3d385bf0252 0x2ee41b8846d0182)))) (q (q (q (w 0x281c4e8850689f7 0xdfe1bf84fb0916 0x41657481050785 0xf42a2837f09a1) (w 0x12ec2a4437f81a2 0x17dc3dc43c3896e 0xdfa25bc7bf0f6e 0xa621bfc03d0786)) (q (w 0x12ee1298b3d02be 0x18ac268ce8d0fad 0x141c26844fb8002 0xe4a268c001105e) (w 0xfd428b8763006e 0xcb46c0814507e6 0x13ec26883050652 0xdc42bb87c90402))) (q (q (w 0x1ff4418849f1772 0x1fac417882b1052 0x3441bf880d0786 0xf40998545007a) (w 0xddc24f83bc806f 0x135c4f38a57082e 0x116a1bfc545006e 0x18c43f387ef093e)) (q (w 0x308a1e1c7f70fe2 0x180411982a10526 0x170c46285bb0c0a 0x43ea874b0e9a) (w 0x15ec0d489d88527 0x18ac2828009119e 0x206474a85d10526 0x241415e429389ae))))) (q (q (q (q (w 0x16d417e80f50906 0x289444c8417016e 0x426b810506e6 0x2de5dc849f0252) (w 0x11a467982331419 0x1d3420b88c50b82 0x2dc42187e30e7e 0x45dc84d7093e)) (q (w 0xf0c5dc82930af6 0x151401b837f01a2 0x202205bc49f007a 0x2762082c5d118b2) (w 0x141c2bd812711f6 0xa4e26b862b0a0a 0x2ee41498105016d 0x151401b80d10786))) (q (q (w 0x1ecc01e8133007a 0xda05bc573006f 0x13fc07541058ace 0x3a3417387d9025a) (w 0x804437870b0d4a 0x1ef41bb87b90002 0x4b615689d481d7 0xa341cd809d0205)) (q (w 0x105c060847f0906 0xd7c1b4846708da 0x201c3e98151123a 0x3ac3fc88030ffe) (w 0x1d3448288c50de2 0xddc08d849f1426 0x15bc06887a70002 0xf401b80b7020a)))) (q (q (q (w 0x88204ec03d0266 0x2ee4223862b119e 0xdc01e809d09aa 0x1974143409d8d16) (w 0x43a680b7918a 0x3ae00088e481a3 0x40e225844f0981 0xbf429e825f192d)) (q (w 0x49409782ff178e 0xdc04e868b0252 0x283c004409d807a 0x18ac3458507024e) (w 0xf45dc809d088e 0x5443ee4037806e 0xdc3d9403d906a 0x276000874c806f))) (q (q (w 0x135c1de8cc101a1 0xab42b687a7093e 0x242c2b487ad0f7a 0x192c1de40d18f52) (w 0x12e424f8879082e 0x41601b80d1096a 0x170434980c115c5 0x1cfc20b862d08d2)) (q (w 0xab43db8001093e 0x192c3de87ad09ae 0x8860008a7a824f 0x1eca12fc0ed0b81) (w 0x4143d780d1024e 0x13fc09640d18f52 0x225435487b502a2 0x192c3dc87bd055a)))))) (q (q (q (q (q (w 0x15bc2b385730f4e 0x3463d487ad01a2 0xbf40d48e810011 0xc9c21985b516e2) (w 0x32345cc8c5a820b 0x235c01b4127864e 0xa4e74082fc825b 0xc9c09380dd0b6a)) (q (w 0x21e42368433026e 0xd5c1ac83710ad2 0x11941cc83f6857b 0x32840c383930f6e) (w 0x2d5c2c88595028a 0x135c57283271b8e 0xc9c4d68b7085cf 0x135c173825e86e7))) (q (q (w 0x1ebc1b985b50f66 0x4dc625825f0866 0xd642b688bb0f4e 0xb9e15e84d70272) (w 0x4dc093810504bd 0xaf426b82e70af6 0x344345849f025a 0x44fd4105806e)) (q (w 0x13fc68c867c825b 0x1ed43dc8da102a2 0x1ebc3d483790f7a 0x15cc3d38c4b0ace) (w 0x344082856f0272 0x1eda068c037097a 0x60c3234105997a 0xdc34180d0857b)))) (q (q (q (w 0x14e4740830085cf 0x38c6128c8901ba 0x338c61184331ca2 0x176434588d70c02) (w 0x3441738c470ade 0x37461142e7806e 0x2b6c5e988d71d02 0x27b416882d90812)) (q (w 0xc9c6e386470c02 0x3442ec868b05ce 0x34601b84bd006e 0x2d44449862b1761) (w 0x141450389d111ae 0xe64374847e85cf 0x1ebc3db87b30002 0xe4c1f982151896))) (q (q (w 0x32341958145030e 0x2c143d380d7127e 0x13bc23684170b62 0x235c1b8887909f2) (w 0xb9c26b8951190e 0x40c01b849f0972 0x224a1b8c68b01a2 0x163a02bcb5100ae)) (q (w 0x16cc27f848107b6 0x248c3de87b50f66 0x1a9435588cb0dda 0x43dc82011bae) (w 0x1e9c20b87af0f5a 0xc1430f80f50982 0x132c29e889313b2 0x127c173856f0ae6))))) (q (q (q (q (w 0xdc401b85670c96 0x2ce21b8c0d10d16 0x27cc235437f865e 0x31dc17384d709ee) (w 0xc9c02b825316e2 0xdc4068868b006e 0x159c2b7888e85cf 0xb9c1298b710356)) (q (w 0x34401b83710d16 0xcbc25d814485cf 0x122c00480570656 0xdc62ec84c10866) (w 0x135c1bf8b3d0c8d 0xb9c3458c4506e2 0x331201bc03701a2 0x34601b8a2d0d6a))) (q (q (w 0xb9e221896f0e11 0x11721b8ccdf053d 0x4242439b8002 0xf6e00084828787) (w 0x1182221c00108fd 0x423144478002 0x1176000845e88b7 0xf8a22fc0010911)) (q (w 0x41f243e38002 0xf8600083e087cb 0x24621f3c00107cd 0x451044618002) (w 0x11ae000887a88c7 0x284a23fc0010c59 0x436544818002 0x121600086ce8907)))) (q (q (q (w 0x1692244c0011435 0x459044bb8002 0x13560008b9e89a3 0x21fa27bc0010e9d) (w 0x459a44fb8002 0x141e0008dac8a0b 0x1a7a285c0010d31 0x46f545178002)) (q (w 0x14f60008dd28a4f 0x264a2a2c0011bf9 0x450145498002 0x16460008e0c8acb) (w 0x38d22d2c0011505 0x460d45b18002 0x16de00088e88b67 0x3a322dfc0011429))) (q (q (w 0x470345c98002 0x17a60008eda8ba3 0x3b9a309c0011de5 0x403546198002) (w 0x18b6000892e80d7 0x2b42325c0010e8d 0x1b841f440018002 0x19764d580d08caf)) (q (w 0x111a33cc51b1729 0xb6c3d4467d8daa 0xf9c2958e4e85b7 0x452341c6c510fa) (w 0x17740a241158ab6 0x87c1d2455b8ea6 0x1a2e13c8e5c874b 0x176c34bc6e70991))))))) (q (q (q (q (q (q (w 0x330a34cc7bb196a 0x20043c987e50622 0x158c2d0469f9012 0x1802359c13f0306) (w 0x97a35dc5d91962 0x4cc63d842f190e 0x2c6c206835906ae 0x1a3a12fc51919a2)) (q (w 0x544144894d0d06 0x1ec45ec87b70f52 0x8cc3da8c4b0f5e 0x1b5a341c2db0b82) (w 0x1ea422d81511722 0x1ec4347c7b517b2 0x15a416d8683082e 0x1e9c2b58567190e))) (q (q (w 0x334458d81390ada 0x97c28c86090542 0x1eec34c86bb0766 0x1edc1f587aa84bf) (w 0xc1461087af0f66 0xf4408a85ff06a6 0x156c10e8133097e 0x1e9c4d580370ea6)) (q (w 0x159c643856d13ce 0x127c33c825f0ad6 0x1eec34c86bb0766 0x167458a89aa822b) (w 0x293212fc1150b46 0x15ac65a84c906b6 0x261212fc25f0ace 0x1ea43d584171556)))) (q (q (q (w 0x1b0c32886d308b6 0xf461b289a30d92 0x1ec43d9841f0d1d 0x156e72d84c887d7) (w 0x1adc3da836b0c89 0x117422d83831db2 0x1ea4164829b0182 0x17c03180b90466)) (q (w 0x3e408e82eb130a 0x197c32886d3023e 0xc4426a86e30dba 0x1eac20f8b930942) (w 0x1d5c3c687bf0ee6 0x4dc099859d0f66 0x2e612f81150272 0x15ac06840f98f62))) (q (q (w 0x1444226811d996a 0x167458a86090c0a 0x112c2cb84c88707 0x35745258601023a) (w 0x11a458a838305a2 0x168c12f859d01f2 0x113434b40f9822a 0x97c056843d0896)) (q (w 0x3e607c81150b46 0x119c58a856906f9 0x4542d1859d144a 0x15ac07c80b90f62) (w 0x13244608cb48173 0x15ac51680d101f3 0x168c58a825f0ad2 0x2172068c59d022a))))) (q (q (q (q (w 0x362406f81450642 0x36d46ac829b1bb6 0x1c4a08ec2c91a7a 0x166430185670362) (w 0x308433c814506a6 0x2e472f80070172 0x2e412f81330526 0x51413b8d248527)) (q (w 0x2e461083530526 0x2e433c8bd10cf2 0x15a42b583ea8527 0xa4c15082db022a) (w 0x34408e825f0f4e 0x2e62b681370172 0x2caa068c1a70f7d 0x69e650832705a2))) (q (q (w 0x383a12fca0b1941 0x67c12f4293828e 0x18c43df41a7834e 0xe0e00d8bcc84bf) (w 0x18121f5c2031d9d 0x7c2288c2c319ba 0x16660d4810f17ee 0x148a301c49f1349)) (q (w 0x1c06f46799846 0x5c40ef46838006 0x14360bc850c8d2f 0x39e20abc69702ad) (w 0xa7234bc85f11d6 0x11b4304838b14a6 0x1afe668806a8d33 0x194c42f873b15ed)))) (q (q (q (w 0x1b2e319830d08fe 0x11fa367c8f10901 0x65424446d790be 0x631b80008dbb) (w 0x1f32371c31b1bad 0x123c59746e786f6 0x1bb61288d848dd3 0x1bf608680ad18fd)) (q (w 0x2022301c3050c05 0x4a424c47018b8a 0x135c4408dfb067e 0x33e2094cb5104a6) (w 0x131c384c3f10ae2 0x2fd409f816a8e1b 0x107c096416b97e6 0x1eb431c87b88e1f))) (q (q (w 0x1c5e65d87bc8e2b 0xed2396c4cd1081 0x78c3d3472f8796 0x28b432e80f88e63) (w 0x8ba07cc56b0ad2 0x2caa117c5790ad6 0x2ad426a473398e2 0x15ac38a44d5982e)) (q (w 0x1cf637084c28e6b 0x2c0a133c77504cd 0x13bc26b47418956 0x1fe431c881289df) (w 0x2ad460b47438e6a 0x1d1e67186008e8b 0x164c26447499496 0x10de66284368e97)))))) (q (q (q (q (q (w 0x15b41d2474d8bc6 0x235c2ac85190b42 0x1cd41d984c70e2e 0xe9648585f30e2a) (w 0xecc1d28e6d0991 0x16821d2c7151216 0x12ac1d9474f9712 0x13245cb8cb48eab)) (q (w 0x242c38a83b30eaa 0x242c48187148eab 0x107c350475b8766 0x1ed43d887ab099a) (w 0x3c416683f718e6 0x84409d87a70c12 0x127c25e821f0382 0x103465a874f0ad2))) (q (q (w 0x168c1d283590a32 0xecc0a1890b022a 0x13221d2c3990e2a 0x1c541d988d71952) (w 0x32e431143a5874a 0x1c541d28ca687ef 0x1c5448583b31976 0x1c54514890a874b)) (q (w 0x1be43f546a18766 0xa8416687d718e6 0x70448687a70276 0x1d3c414856d14c6) (w 0x235c26385670a32 0x168c2f9857d097a 0x5142b48827022a 0x1c54485875b0d42)))) (q (q (q (w 0xfdc3aa83a50766 0x1d6c35081450ab2 0xe961d987151216 0x1cd431e83f70765) (w 0x178c2cd83a50e86 0x1cd431e84c9196a 0xfde1d983a50e86 0x166e1d2856d0e85)) (q (w 0x5143f381c118e5 0xa840c185e50df2 0x166c3d3890d0c02 0x1fe431c86370faa) (w 0x235c28c84c70e9e 0x168c1fb85671022 0xecc3a1863d022a 0x166e39a83a5101e))) (q (q (w 0x514166821f0275 0x166c2ae8b230c12 0x1464263874f097a 0x1cd431e83f711ae) (w 0x15a41d983a50e86 0x2b9a1d2c3a50e86 0x107c22d43b38ca6 0x16ac38d809c87ef)) (q (w 0x18de1d987ac8b37 0x148231ec9230905 0x82c2c64521830a 0x101e25084068d43) (w 0x116a2d2c4a10b49 0x1b3c30a46f98daa 0x1c561978c3c8d9f 0xe9239ac3a507d1))))) (q (q (q (q (w 0x23bc1de47438272 0x1eec240841f12b2 0x12023a7c3a50f62 0x1d6e20f87559832) (w 0xd4a3b4c2c51ad1 0xc846ad87690322 0x1da61d284f08323 0x120a3b5c6c50905)) (q (w 0x2254410468d8d1a 0x1dd619282fe8ee3 0x1b3a3bbc9810905 0x972367c5430c62) (w 0x18e407547898166 0x1e6604c82488f1f 0x1bca124c2650491 0x1e7e26486270bc6))) (q (q (w 0x38c23d1cd6b0289 0x150439b47c18286 0x1c4c31247378b86 0x388463447138656) (w 0x1f2e1428e0e8f93 0x1a323e7c2af08d5 0x2ea46ca468d8732 0x16823f4c2fd0b82)) (q (w 0x2c421c480f8816 0xb6a40ec44b091a 0x3aa442a4823826e 0x93c0a18567190e) (w 0x212e48387bc9063 0x1eec20f839908bd 0x21363d787b30f6e 0x1ffa428c3bb0741)))) (q (q (q (w 0x1dac37248539476 0x216610584f08dcb 0x216e263839311ad 0x1da61a0830b0ed1) (w 0x19f61b2867d07d1 0x21862498cad092d 0x21962aa8ba116c5 0x18fa433cead06a5)) (q (w 0x132218fc31d063e 0x144181486d8cba 0x139a437c1a918f2 0x133404e86f11396) (w 0xe94240487186ca 0x1dde3bb853290ef 0x1fd63fa82ad0fc9 0x78a31bc3a50c6d))) (q (q (w 0x21ee0a3887987ae 0x64243fc20103bd 0x110421241918582 0x2c72212c44708b6) (w 0x27f463f44418dae 0x389236bc007021a 0x15e466b488181a6 0xfbc264488580f2)) (q (w 0x29a44428139010e 0x147c650804f168e 0x94c6da8b41030a 0x21e66882910036) (w 0x7046c18d390105 0x5145ac8d5b0646 0xa4400d824b010e 0x2d1c66a855a8107)))))))) (q (q (q (q (q (w 0x94c304851f166e 0x1e4028801b0522 0x3a3a043c56d0af2 0xc8e304852306b2) (w 0xfbe2bb856d0522 0x21e1f78577010d 0x32fa1f7c4cd0b35 0x1eda2cdc87712b2)) (q (w 0x1eec3d887b510e2 0x31443ab4871874a 0x357430248858f72 0x21c643887ae911f) (w 0x21c237fc2010dfd 0x225e2bc88918aee 0x170c44cc59b0f75 0x36a40f8489b8c0a))) (q (q (w 0x14d42b0466b8cd6 0x18a424983cd0396 0x12842f78a46913b 0x1ecc3dc87bf0f1a) (w 0x170c1f98cd50ae2 0xc943028b470ab6 0x26ac24b43258272 0x145427e851f064a)) (q (w 0x514668888f05e6 0x4746668ca106a6 0x92c14880d301b6 0x1eba192c2531dde) (w 0x1efc3ab87b70a4e 0xc8c2ba856f0f72 0x34c06d811d1d76 0xa446c181f31dde)))) (q (q (q (w 0x263c44e488f864a 0x94444789eb0956 0x34c06d8253023a 0x4761928d211dde) (w 0x4740898ebb0f2d 0x92c12883250266 0x17bc2c5411d8522 0x6c2192c7b90f7e)) (q (w 0x1e9a0e2c095038a 0x248c2c58201112e 0x1eb43df84830bde 0x4741d280db0f72) (w 0x94c30484fd1dde 0x2d7437947978522 0x12ac25c83b8911f 0x223c1f888978992))) (q (q (w 0x1c54554489d8af6 0x1454289814511ae 0x12e438a489f9c3a 0x22742bc88708e2b) (w 0x92c1298797113e 0x8c06d8d15052a 0x1e5e777811d0522 0x186c39781a5165d)) (q (w 0x147c26481450956 0x18245ae835d1b32 0x29fc09d472f8c0a 0x2cbc1e483cf0f5a) (w 0xc14178833110be 0x12e42a9862908fe 0x1ee21e7c3a50e5e 0x1e5c2b987a7189a))))) (q (q (q (q (w 0x18f42c7472f823a 0x13241f9872f0f72 0xc8c27e851f009e 0x15bc2b883cf0c12) (w 0x345412582530f2e 0xe94148801701a6 0x21c21e7ceef023a 0xf3c2b38e7b0ad6)) (q (w 0x94c77780db023a 0xdf4560411d8522 0x247c2b585af10e2 0x308443b89590ace) (w 0x146428d87b5028a 0x92c11986091cf6 0x1eec148811d0006 0x25d43ce43cf84a6))) (q (q (w 0x211437388048c7b 0x1cbe4d084f08dcf 0x220c257861f13c1 0x2cdc02a80870932) (w 0x21e08e810f0006 0x5143cbc1850c11 0x2cdc04385990392 0x474001824b021e)) (q (w 0x113421e40878522 0x16642bb8ce28b33 0x94c04386050c12 0x47400180df0522) (w 0x1e9a043c7a704a2 0xa5412580830cd6 0x94c44840838522 0x15cc04380d70522)))) (q (q (w 0x1ba2041c0830f4e 0x68c0e94087835a 0x200c734834883a7 0x212410088088cd7) (w 0x33e06784c88dd3 0x39641e783531b06 0x94c3028d9b06b6 0x35b459748498522)) (q (w 0x15042f781ad15ae 0x1efc18d820114fa 0x20c3dc87ad0f1a 0x181472c8d5d079e) (w 0xa44129824b023a 0x8499092 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335043359741414219832),(9,10847144907794660253719),(15,93696215596106098189680687),(21,46524764912514075155380629188968103953),(23,62870636635062723996123271),(25,8966171583096624423118),(27,1094496220117393614),(29,1049431081818857606),(30,8855473083357954695207),(36,114852565058373786924490781),(38,108206793901283456028827746),(39,76171514204273412019036360),(43,1094478076094898315),(46,9335174029561080438984),(48,15717511525130361974661126),(50,1253404),(51,8966158071747718054092),(53,136352395354240),(55,64684468167423723425685638),(65,75263233171842782106673198),(67,599234314308446429700265574539),(68,117659959230615),(73,8560226109437932609681),(78,3440768),(80,126033542186047456325828627),(91,15533194368767754649647),(92,136905372475521),(94,84121028665405),(95,1053963273782354130),(99,8965964399368870363290),(103,623997044361407785761381122192),(104,16913399937),(106,1139532216189706439),(112,12618090910408166268998),(113,75264598384045866873987223),(116,8855301932278463569979),(117,576522879072927791),(118,968389380820852888),(119,8966153565948933161160),(124,136905372655816),(125,8929210537655454359691),(127,1824007880823758854),(128,76473745650164370754699433),(129,1094496219781619895),(130,128657490829387),(138,136905371951218),(139,105558351282222),(140,8486322008206566809616),(142,9187320822455002652810),(144,1187868),(147,5132063721736688653471193010454680),(148,22199165617246654666798821398578661615708828483723),(149,56826413432934087280435375),(150,576511335945879578),(158,222104838832168),(166,13208413748962376736809),(169,9335174031209676587160),(170,824257699600760999),(171,6125540257300004097690147737665578),(173,788223404620783751),(179,70126220951342272520593582),(181,41874576557865098696580131602163679366),(191,1139544310817661106),(200,869297544702107823),(204,13355924648406880313355),(205,17531343052985563827470346),(208,1094498969097773234),(211,626472924439766858985140256943),(215,626468692609219500911581560987),(226,4746598883509989897574609851596936),(232,9187577560622870315190),(233,71333560175304735051579531),(243,120410953146515),(251,66801232157986431163744398),(253,7342836464707931695615793362001999),(266,14228791441),(267,138551418126352),(272,66524816007216),(274,118211594559689),(276,11806461204855794294809),(277,990912328303599755),(279,113812339826832),(280,8634112159971199967296),(282,17833685210871661313736710),(291,8634067138824709456011),(292,34456636623030742931537938),(303,16912490609),(307,1116998272919207993),(309,11142887365099632590862),(310,63140926257734053179022696360545189960),(311,1072091135083769661873400815641),(314,64987585052536518210691208),(319,1080969473349263407),(329,891425033308082321392344514600),(331,136349643120727),(344,11806492703664504217625),(346,73450729886136376067539078),(350,1139547611231297705),(351,36269877760486248263516184),(355,13208904651218371756102),(359,106115288629401),(361,136905506594969),(362,100063276130355),(365,117659959230487),(371,37783396492986988307562525),(380,1859630),(391,8929174493463661822102),(399,1747465378990456861),(401,5111783786803820587637561634480296),(402,111230473644551595707138096),(418,96718788444595699669467183),(426,113262650056719),(440,7932924208295196278922),(441,76472601740338977031028882),(443,138555110064257),(444,16644964481),(445,62126769537071),(447,9335147005211651268781),(449,14429577351),(456,1116992771736477756),(461,1540279456911474758),(465,32039412254177976394006534),(466,1572993),(473,70373106712624),(478,8634058124473125273682),(481,1558296054712582170),(483,198465338834984),(487,9187564019034172579991),(488,2453380090100033872967423660764442704298033166),(489,41210936217152558091297576106318758022),(491,2482304),(493,1558296054712647706),(494,118207566995527),(496,1504246261309063238),(497,1504246261309063182),(498,1504246261309030414),(499,1504245711217672206),(500,3506304),(501,127001176711185),(503,4722888963655520280626),(507,12618090910408099020822),(508,3099417838839076028432),(510,116562259992721),(512,37480722275684918531293224),(515,8965694149300729634845),(516,130304208887976),(517,132505379938449),(524,34759827421229969580310534),(530,846853145309220564801958363154),(539,73148498570860252624437448),(541,599233709255209296722970951818),(544,576529476142719032),(545,1558296054712647754),(546,921139219441970303187357696050),(547,1540279456911376406),(555,76171477315281164759916679),(556,626468388938756412872705859722),(557,1540278906820018198),(558,1540279456911474710),(559,1558295504352788506),(560,68723839205405),(561,576491542320398358),(565,576527280542253112),(567,118211594018951),(571,9187573055373639852232),(575,3539072),(576,3408000),(577,3473536),(578,38690090862199362336251929),(579,4021768554972837380112),(580,576493191252230170),(581,8966158069546815512711),(583,8154375214670621786268),(586,68723839295536),(589,990912320115400731),(593,114852675792889122365546525),(599,139103053766856),(601,1139540462795194525),(603,109417084915129649931706447),(605,7708172398800220013494626989596701),(608,1099011913835569335),(609,12765628834750780792858),(610,136353804386393),(615,61479310120983581885907971940762877992),(616,562985691509047338),(618,2353044268041280957057245622231069),(631,15705383139),(632,70373106745392),(635,563012083009781840),(637,4722884455657577693222),(642,576524531696156754),(643,563016481593065532),(644,4722830383870988599310),(645,576493741612089370),(646,36271648864101102483046444),(648,136901480063142),(651,27808651491857247890653210),(656,1117024664621465777),(659,4612194984014454849553),(664,7708108006273132604969962017620027),(669,130305953980587),(670,28455182449),(674,63145347830456800377835441619514777626),(676,4722848401019082522671),(677,118211393020039),(678,3514641),(683,9335169527061703000269),(685,1121529362082406584),(686,136905372393641),(689,1135037413930541228),(690,563012083009585200),(712,563012080190840879),(716,1103514964244193426),(717,73148646198845036336930866),(718,139104932995265),(719,130307833077937),(722,8458366497383761163933457907425306),(728,4722884455657577725994),(729,576487143736950822),(731,4722830383871055749134),(735,576493741612023834),(740,544997681681326127),(741,1121514516997619865),(744,4722884429816101527578),(745,9187577560622601748679),(746,297140974715081595626671513649),(747,162181455118376),(751,16644923521),(756,4722911480553876947000),(757,8486331036855090684078),(759,131957099831405),(763,109412398870107956041179215),(766,7121285486749557317782),(769,14020520895449146466411),(771,1094492920978464918),(777,4722929496602325114972),(780,4722875446807444709393),(789,118210990366855),(790,576496490189807633),(795,12885360688),(797,213856219643910),(798,916146356987535491015058538524),(799,213308745809960),(800,224853617901608),(801,222652312666118),(802,224851335921670),(803,139104933011640),(804,1094495120404332698),(805,4722911480553876881456),(806,1121530463741853896),(807,2810167),(808,3547451),(809,3383424),(810,11142297321521979711530),(811,2842752),(812,216057524879400),(813,3514649),(814,1035949424760176840),(815,3547421),(816,181972664418344),(817,220455571390504),(818,69520134534379144305860742),(819,3187043),(820,179773641162792),(821,792357796324581029852983722032),(822,1666466566462398514),(823,164380478373928),(824,164378196393990),(825,8966135551550222188726),(828,8855486620552029077654),(830,4722830402015615115286),(831,3186995),(832,869297544769192109),(833,117657945956491),(834,218258695880776),(835,136355885244595),(836,12803094261906182365210),(837,9335174031207596236972),(838,4722852930459380867114),(839,569514684465991780937687752726),(841,3547447),(842,128650578813027),(843,1072111387911986405949902807054),(844,75264487744112170854965398),(847,6369300608055669179713394143805487),(848,111225898279994890608189457),(849,1117024662808698958),(854,38689795660247138023440432),(855,70373106745400),(856,3099395317538511470598),(857,623994626214584623076549796009),(858,8486497687635838484680),(859,224306009833544),(860,2332704912893443004169322554933270),(861,1139547611231822045),(863,127556302332032),(866,3481935),(867,3514703),(869,37783396483980339681173563),(870,3187027),(871,563013732679901244),(872,2842967),(873,3449175),(874,3514711),(875,8634062628076712738963),(876,13356005721448725102666),(877,13960323275),(878,4722848400468722704410),(880,3514715),(881,96718788498665283812450333),(882,38689574294820702671994959),(883,8929305101150786043964),(884,9298239982621621100591),(885,12322906976431257542726),(886,842273747041968275),(887,842270998598467723),(888,3449191),(889,14228791503),(892,1932092074401251350),(894,70730241049204429214081162),(895,111225787599529898595065903),(896,9298023770806375309376),(900,8154397743114857177230),(902,995409330391179406),(903,4722884447410435317786),(904,73148720008353628869181578),(905,1139540460647653546),(906,139101979762861),(907,139104395559032),(908,9150639008432972570679),(909,3449203),(914,1121529913046376658),(916,1099011915446534354),(918,9150638968851158327395),(919,8855220860889174908988),(920,1360182748199043086),(921,8929070911222122463402),(922,3506368),(923,7627097208897392872371151748735037),(924,11806492703664504242205),(926,15827788350986566361114),(927,4722848418613416312911),(928,626470808524551736640463814860),(929,1187969),(930,104878595014158172287361079),(931,9187577553474702426318),(932,9187577559522016379086),(933,16175177948),(934,5132066197919072448111041937260744),(935,42041744289243880923686770095648628786),(936,38689869442725882091987023),(937,9003105606939157643476),(938,576524531696025650),(940,864786795631353905),(941,4722888963654446407730),(948,35738087718941),(949,2744448),(952,96722920970143318181085231),(954,869297543829495962),(955,576519582752784426),(964,1089987120515678387),(967,62126769504303),(971,136901547139241),(972,34456525915544702910005271),(975,1139547609688039612),(977,9187347846801613250732),(978,8929264569304701395113),(992,9335174029561348718773),(993,1914056233065988110),(994,783705505234690097),(996,9335169527061367193785),(997,59822521210098784730594229708680224808),(999,4722911482202137485337),(1012,601707171555927807610074914994),(1017,119857236893723),(1018,9150449853946866901047),(1031,8892393620597640659089),(1038,121510397894811),(1041,117660697673751),(1048,1094507213153018030),(1060,5111783776526401594410472022704279),(1061,16913465473),(1062,104581012674759272432328730),(1064,12175256457150223441930),(1065,886434588447054839993682411584),(1066,8633923006042299809964),(1067,599232494425719926745372942378),(1068,576522879072960529),(1069,1139538263906238600),(1070,103366643605651),(1071,3547457),(1072,8117553796211801292946),(1073,3449209),(1074,626471110792823555704424341674),(1075,72542670466868099532832912),(1076,3383599),(1077,13872496542763753201752),(1078,1035946125755531464),(1079,6899915547366716153995),(1081,38690090808156164995727385),(1082,113643749955257344492838937),(1083,3408064),(1084,576487143736918030),(1085,752171509736661006),(1086,3481959),(1087,11142342363015744405542),(1088,100615582834826),(1089,9334894775043940892811),(1090,111230030490289986723242032),(1091,9335146978823103701131),(1092,1094495670428688586),(1093,37783101309046965024546833),(1094,103366642720795),(1095,9335174029561080455375),(1097,1094478076094898346),(1098,1441214007528063023),(1099,1139539362545492106),(1100,8929278100444950724658),(1101,75264561549111111076741170),(1103,42041886285924796943936058822789333158),(1104,1094477525801844870),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1108,911198831170329092483483123760),(1109,109962371203209),(1110,118211527385238),(1112,9003105606937009922230),(1113,139104596893867),(1117,16174973137),(1118,1139547611231568050),(1122,3449143),(1126,3416379),(1130,121510733422799),(1131,16980353224),(1132,3481903),(1135,4464634531777360658488),(1137,8486326530506415587462),(1141,3547439),(1144,3416445),(1145,1121529910227468455),(1146,1121496924475826326),(1147,1139516821147631770),(1148,103366643826827),(1149,842269349062525062),(1150,38688024574640084908064806),(1151,1139547611231699122),(1152,103366642786331),(1154,3416411),(1159,139104933011688),(1161,990912328639307915),(1162,8929260079443331440723),(1163,1134992872366907451),(1165,8486340029205837258813),(1166,13208413754460270542886),(1168,869297544702107818),(1169,3481969),(1174,1116994424628682904),(1177,34760233245086644238106650),(1180,8486484158686758821927),(1181,97021019953570592118505501),(1183,1116998273120706712),(1186,102816753819802),(1188,98967926169768),(1189,16926990841658739207225358),(1191,8633918497494601515146),(1192,1859759),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,138555109056627),(1196,3416435),(1197,11142315338119445266446),(1199,1139547611231699154),(1200,13651153631026661179442),(1201,32644945066125572801159182),(1202,1364623676401926186),(1204,9150639005139001606187),(1205,11585073224686030372890),(1206,13208332681418425950255),(1209,11806461178466844139537),(1213,139102985822269),(1214,105561236906039),(1215,990912328639144083),(1216,3481963),(1217,9335169527061367455956),(1218,11585073225236054728730),(1219,109411771653779054783848495),(1220,3416427),(1221,284758853980834193189330411567),(1222,139104060145781),(1224,1085473625686335657),(1226,11437765008663691845682),(1227,134156727500975),(1228,1925198),(1229,1581080),(1230,16175038671),(1231,1139544860908855483),(1232,1080959577744744497),(1233,12322888959833724805134),(1234,14020088508102268911676),(1236,118211393167510),(1237,14832853192),(1240,7084252354570109820987),(1241,118211594215559),(1242,936862535503896711),(1243,118211594117267),(1244,120410617782426),(1246,121510196502728),(1247,1135044011537268948),(1254,118211594559695),(1255,1135043461982617789),(1259,1094477526070509718),(1260,1094477526070542490),(1261,869297544030929050),(1262,8855486591412219510928),(1263,15975398314778928013338),(1265,133605361377430),(1266,11806479192865622056977),(1267,133605831188693),(1269,139104597270716),(1270,16712106153),(1274,851278746333962378),(1275,1094498968359362743),(1278,1053958323832209555),(1279,8634067138824709456076),(1280,1441220604597829661),(1282,131955691208861),(1283,1099011914909311159),(1284,102815746965565),(1285,136902151184556),(1287,8966176068551893532811),(1288,1035925232752582790),(1292,1802321),(1297,783710457399689350),(1298,14430126215),(1299,38689795678261536532955184),(1300,139104932995253),(1301,1139547611231748280),(1302,1035946125889749192),(1303,109413756493959),(1305,8486331036855090659496),(1306,15906603213),(1307,1941709),(1308,15906537672),(1309,13208413754460270772294),(1310,824256049930616982),(1312,116010826260627),(1315,37783212016548400826384464),(1316,1035942827086372998),(1319,1139547611231781084),(1321,1080992019110232231),(1322,623997044361407791257462669479),(1323,9298276039463033012434),(1324,986403780672577675),(1326,9335147007963584700620),(1327,139104530301141),(1328,1085473625149415592),(1329,132503232192657),(1332,98416425255046),(1334,11806425149669825175577),(1335,101167352135815),(1336,136905573802167),(1337,132504104632497),(1338,133605831123122),(1339,9335151511563212128460),(1342,75262421235841874316984368),(1344,36574175471422335386845231),(1346,1139540462862344379),(1347,1139531665762771132),(1348,599232500292500697545736077446),(1349,73450877460088965743984778),(1351,133605361377485),(1358,1139544860908806301),(1359,111829881547431942942285874),(1360,1666466560019808338),(1362,85222285721734),(1363,118211594117258),(1364,76473745650166570851860680),(1366,9335174027361318961352),(1370,3039579),(1373,37480832969660159670714408),(1375,8929066404873044705419),(1378,1089990971021230278),(1379,1139544311555875029),(1381,70729097265501268822294696),(1382,8966153571994233585811),(1383,14429634631),(1389,1139516821147566234),(1390,1089975025887764626),(1391,8929066404872709161106),(1397,1058449279075721355),(1399,8929215044004330766538),(1400,136905506611381),(1401,132504036917312),(1402,70729097265498520244568235),(1404,1058452027854921882),(1405,1089990971021205705),(1406,1089998118048161993),(1408,62478827583202574600462077227852234808),(1409,599233709292125307270466224332),(1410,1094477526137757862),(1413,1121502422705299632),(1414,136905573474455),(1415,8929061901822569136274),(1417,1135044011537268957),(1418,1135044011537342665),(1419,41875732786451682312077987517155360936),(1420,136901614207129),(1422,11806492736650255753272),(1426,75264192600716640523985070),(1427,1139539913106481325),(1428,1139547609687875765),(1429,8929070911221921120426),(1430,626471715514145429128184512692),(1431,1090000867967975594),(1433,1135044011537080521),(1436,8966176069101918019757),(1439,136904768413865),(1440,136904701305001),(1441,8486484121854260568154),(1443,76171514204273412018962632),(1445,8892393620597372199057),(1446,139104597278893),(1447,130306826453197),(1448,1094478076094898330),(1449,1121529911972421813),(1450,1441220608355999797),(1452,869297544769175725),(1453,73450729886136926427529384),(1454,1139547611030405333),(1455,113809252556943),(1456,9187564044322335940742),(1457,1139544861915488429),(1458,136905573933257),(1459,13651153627726985224245),(1461,1089990971021189321),(1462,139101174472872),(1463,747805852612901954708832616486),(1464,1139516821147631786),(1465,7464543302034975121872213387386988),(1466,851282596369686674),(1467,1094477525197996179),(1468,1666430276136091730),(1470,626472622208523650349258932396),(1471,8486466157489234174016),(1472,1080994218401956011),(1473,1094492920844198035),(1477,139104932528309),(1478,1139544311153000629),(1479,1139544312226742453),(1481,85768014356507),(1484,9335151511563211866289),(1485,106115490054193),(1489,6863017558368784269427),(1491,32038674276311596202786826),(1492,133605830647955),(1493,76473745663672971553325268),(1494,1058448728716075162),(1498,114852675792881974466011165),(1499,1747432393037717551),(1500,14832697501),(1502,1819489987075645487),(1503,102816485294234),(1504,139104060350652),(1505,120960977551507),(1506,1094478076094881962),(1507,1094478076094660755),(1508,139102986313901),(1509,1121529913046163637),(1511,869298644482097320),(1513,103366643761299),(1514,94905289007702009469853725),(1515,1695790),(1516,126457662332999),(1517,761937),(1520,1139531116342476954),(1521,124258908258418),(1522,136904768422005),(1523,1103514961828012178),(1525,118210788909194),(1527,1950085030084952078),(1530,9298023808193931911324),(1533,1094498968963571890),(1534,1094498968963571893),(1535,6125438744705404038538038238920710),(1536,73450582456316567458594962),(1537,9150688559029829476539),(1541,32644945066119525420056590),(1543,599232499111764944048062873734),(1544,31131758528153741401669642),(1547,111829918476942290041921591),(1550,11437499272096421175334),(1551,12766200854575686836250),(1552,1085473625619234989),(1554,1121530460318908568),(1555,134706416558269),(1557,109412029908202684592807978),(1558,7342742365850772844723108072390698),(1559,32340979549720044529565710),(1561,1080994218401956017),(1563,1089992620221554834),(1567,8634058074443668545626),(1570,9335174031210079281335),(1571,9335174031210683580598),(1572,79170139185167),(1573,113259361722383),(1575,13577312602188029632529),(1576,111225898279992691517685777),(1578,129207314784410),(1579,13577884572536791695408),(1582,13577366650333306880080),(1584,1441290432109838392),(1587,76473708734137883092770989),(1588,9335169527061367193780),(1591,8486466149785069477952),(1593,76473487157030168680571050),(1594,995415378779332754),(1599,8634062630277010899082),(1600,968374537145409671),(1601,73146948904731627220058258),(1602,1139544862318100657),(1603,1974499),(1604,1139547611231781052),(1605,8486321992267675230262),(1606,9335151511563211866284),(1607,626471413208682846405227020459),(1609,117655865073689),(1611,968389380820631698),(1612,6494042137350181625991),(1614,13577348635934797389872),(1615,111225640025577860217970735),(1616,1139516821147680944),(1617,9187564045973885362352),(1619,1974378),(1621,1974318),(1623,1139547610761617589),(1625,9335174003719671251113),(1626,16175038676),(1627,79169199677487),(1629,139104932995244),(1633,11585037196439035723823),(1635,13355929156955920621615),(1638,9187347846252058771629),(1639,128106997809320),(1640,136904768495799),(1641,134704335896755),(1642,1080981022584717456),(1649,1049465171444646094),(1650,1139516820946280621),(1651,8929061902373466046630),(1652,9298212923639857995875),(1654,76473561092630749182853276),(1656,132505177284623),(1657,1121514518809747640),(1658,954876934013632654),(1659,1103511113872875695),(1661,9298276039463032750258),(1663,102265051635847),(1664,4612208486566060294173),(1666,13208386729564038815782),(1667,74960522106096258035064984),(1668,1139516820879220912),(1670,108202698242195238399959087),(1671,599232499111769452597506064552),(1672,9298194954321929101383),(1674,101167351849095),(1675,1581072),(1676,106110456045647),(1677,9298276032309361516649),(1678,9003105606939359002838),(1679,1080981022718935184),(1681,1099011915244781735),(1685,9150675058121249792105),(1686,9150639029324163661929),(1689,13355924648408021327914),(1691,9150688575523980214422),(1693,465521978879489530049099808910),(1694,9187564022332975931565),(1695,8633945524040772264110),(1696,69520023853914703256576147),(1697,1139540462795235515),(1698,9335137998014544093371),(1699,9335137998014611202235),(1700,968375087236792473),(1702,1139543211641364653),(1703,100949475365900790123339790),(1704,9335169527061702738093),(1705,139104060399804),(1706,8855306447427124691112),(1708,842273747646120104),(1709,869297544769167533),(1710,1135041812513841332),(1714,7505115550093248009750285254524978),(1715,9150404784419448447030),(1717,1121502422705234089),(1721,113643749955257346237980728),(1724,1099011914909573335),(1725,133605361377415),(1727,1058466323049701515),(1731,1094477526137757831),(1732,6899911046515666509959),(1733,10403111055),(1734,1094498966681591986),(1735,85770296336475),(1739,5132063722038993922395282962063532),(1740,136903225057464),(1741,9298262511619103187123),(1742,118209782145048),(1744,131951059410991),(1745,120410617364555),(1747,8523238036351483216022),(1754,1121528811319910569),(1755,132506586898503),(1756,1892458),(1757,11437499272096421175318),(1758,1139513522210095258),(1759,846779546028318867),(1761,8486430115490425069607),(1763,1139544861982597307),(1764,128646820257835),(1766,1094502817254269129),(1770,36574175471422335386771481),(1771,11806492730053185994799),(1772,11437247068317056942099),(1773,1121502422369714342),(1774,136904701386921),(1779,118211594313875),(1780,124806113878154),(1782,13208337187768711438383),(1783,69521278372144197561409710),(1784,139100906021032),(1785,1914089222441812010),(1788,1139543762806513837),(1789,8966135553199758000274),(1791,792729753094307879),(1792,136905506693301),(1793,14765686991),(1794,1139547611231649980),(1796,9335043399330544656560),(1797,13872496542763753201720),(1799,891425031574052344718489354278),(1800,6774938895399978805198602399047727),(1801,117581244339748101828427814),(1803,9335174031210683621558),(1804,1139544860841803964),(1805,950361788171845811),(1807,623997044361407791257462661287),(1808,139104060121269),(1811,9335174029561348661427),(1812,1139544311555612853),(1813,13429788193594314154028),(1815,33798608172834084745915700856586253414964740284426),(1817,76473745650166568704114856),(1819,7261399777570449922909246547361830),(1820,103916131229862),(1824,139104060145821),(1825,626472924439956028313915015356),(1826,11142189240628413808657),(1827,111830250545370408986271794),(1828,134154512908402),(1829,76169411027718040785748122),(1830,66497856896835771717288075),(1831,108202661326189092844003375),(1833,136902688047273),(1834,950362888019001491),(1836,9298262516566905512115),(1837,1121529362954821816),(1838,1139547611231322284),(1841,9150404794861318774800),(1843,7600923328665922953231),(1845,8043627195683057139850),(1847,139104933027954),(1848,287236849089221411937397956634),(1850,8043708243427744768027),(1854,8855504605810728960144),(1856,119857237680263),(1857,792357796324418884869007278127),(1859,134702188298408),(1861,139104932765880),(1865,1094478076094881946),(1867,936862535504150543),(1868,108203104088588605979025455),(1869,11437819058456290058278),(1871,111834936590322284357967927),(1873,9335151511563211907253),(1875,15975961310911032246286),(1877,8855491099955487432747),(1878,1080963428250927248),(1882,1139543209829400749),(1883,8855473044873370263623),(1884,139104932520117),(1885,1121502422369706153),(1886,8929075414271926919334),(1889,8486484144393913065499),(1890,8965959893569615552647),(1891,76471679376112044857458838),(1895,1892398),(1896,106114953125934),(1899,1925166),(1902,69520355917831526730317998),(1905,1892430),(1906,616568195125877223662843969680),(1908,5111783784686835339746356487331996),(1909,5111783787408652625982233968566452),(1910,1035937327380496551),(1911,842273747645841542),(1912,1974350),(1917,76473413397076021429518480),(1918,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212422981071c99 0xa443028d9b1cb2 0x28d45c04453823a 0x114c31483cf035a) (w 0x1c2c62b4849823a 0x9fc1d284fd0ca6 0x21c609a81370c12 0x21c406f8cf31471)) (q (w 0x212417f810f0b32 0x189c31485e30a82 0x474001825104a6 0x114c1e780830522) (w 0x144c043857a9093 0x235c30286090c36 0x94c2298849097a 0x75414883cf023a))) (q (q (w 0x166430244538106 0xd741d58b2e9093 0xeae5a0851f0af6 0x375a438c37b0f71) (w 0x1e343df87b31276 0x18142e187b90f5a 0x366c1828a05074a 0x92c3028d5d092e)) (q (w 0xa441e780831cb6 0x224622982f304a6 0xd6c4488139019d 0x114c72d86051b36) (w 0x33e1298291079e 0x181430e83ab0c11 0xbcc06788831d16 0x20c0ea845305e2)))) (q (q (q (w 0xf3c08e829104a6 0x35744e680de8107 0xc30281370ab6 0x94c128811d0106) (w 0xc8a067c24b0522 0x33c1a981850aea 0xa4404183cf0c12 0x235c2558b6a819f)) (q (w 0xc9c09b879f01be 0xc1288253019e 0x220a067c083023a 0x366428f838b0e12) (w 0x15c4119889a823b 0x94c14880cf0aea 0x1c2c19240838106 0x9fc1d940cf8ca6))) (q (q (w 0xc9628d86088523 0x387a1d5c1f30765 0xb2c2ae829d1b4e 0x20c1258253028a) (w 0x114e4c88144879f 0x220aac19102a9 0x34fc0d6819190ba 0x5540a289210642)) (q (w 0x5ec15e8ce6835b 0x217c44a87b88ab7 0x226e1fa83e49123 0x5121c3c3870a19) (w 0x1822286c17d128a 0x26d414e489d859a 0x2a1468a870c914f 0x276c58b8a111dda))))) (q (q (q (q (w 0xb245ac813f0aea 0x22be2bc87ae8e1b 0x15d451981810d7d 0x1afe14a806b0592) (w 0x29f245ac5d91731 0x1ee42f7878d0622 0x1ac16487ab116f 0x22d445cc7bf0266)) (q (w 0x7cc7568ce70ae2 0x4e403582c91616 0x368445c48bf8d7e 0x15c403582c90c8e) (w 0x1ac16488bf1d7a 0x1afe3d386bf0272 0x1eda0efcdc903bd 0x77c33a88cd1986))) (q (q (w 0xf5c0ef48b99b42 0x22e41828b0b03e6 0xa6c11981470f4e 0x1ac16486bf053a) (w 0x1ebc2b881390f56 0x86c58541df915e 0x22c68b43d7866a 0x22e60c08b3e8d7f)) (q (w 0x22e445fc64719cd 0x1fc2460c2c50282 0x26643df8631116e 0x4cc19e8b0b03e6) (w 0x23040ef8141027e 0x22de0ef8379058a 0x343a460c37903bd 0xb2477d85750c8e)))) (q (q (q (w 0x230445b86bf0f5e 0x5142f28ea28d7f 0x15cc1648ce51187 0x1efc46088b70d7e) (w 0x15ac0ef87b90c62 0x1afe4b187b683bf 0x1a265c986890785 0x205a0efc1df0f5d)) (q (w 0x17aa45bc06b0c5e 0x92c1608d3f0ade 0x3aec19148c19a12 0xc8e1648b0b1dba) (w 0x17f404181550531 0x1a8a0aac2c91ab6 0x77c0aa806b0af2 0x1a8e25581128bfb))) (q (q (w 0x1f243148b51159a 0x1aa3e4c1a3038e 0x13d452948c786f2 0x2326041829c89eb) (w 0x3342465c2c91bb6 0x233e1648e1f09e6 0x72c0e0870d0f5d 0x20c4678ec71942)) (q (w 0x231c46582c90bfa 0xc9c52a470d83be 0x15c42ba8d3f10aa 0x17f438686810f5e) (w 0x77c46388cb0592 0x94c34088f28bfb 0x231c16488cb0bfa 0x36d40d645fd83be)))))) (q (q (q (q (q (w 0x34f41e78d890536 0x77c164859d1196 0x350408941ad8bfa 0x5140438d591b7a) (w 0x35146a385511322 0x1ac4258c21064e 0x15a40ef8133035a 0x15ac45b470d8bfa)) (q (w 0x2062467c5fd035a 0x233e2fe88cf0ad6 0x233c19389911595 0x17f40ef8c210e1a) (w 0x86465088ce8e1b 0x1c362fe81df0e1a 0xb042fe8df90289 0x2062160c70d058a))) (q (q (w 0x17f4160856b116e 0x1f2442a42c1835a 0x4cc6018b711dba 0x34fc2dd8a7519f6) (w 0x159c2b4856d190e 0x17f40d682c104a6 0x4bc3e441ad83be 0x16842ff893f19f6)) (q (w 0x16ec44981c71292 0x77e129813f1466 0x7242d085ff19f5 0x28cc0ef81cf065e) (w 0x77e12985bb027e 0x62467d861d0b41 0xb062dd81830596 0x168430e85631969)))) (q (q (q (w 0xb0458285eb0302 0x6b40ef8855028a 0x15b42b488310ace 0x321c53a88bb0b76) (w 0x123401b41df84a6 0x15643148b510fd2 0x94c53a89f7065e 0x9401189d68583)) (q (w 0x7600e8ec4804b 0xb1637681c310b9 0x1efa2b1c47511bd 0x70c28645fd8aca) (w 0x16943df41c393b2 0x169635387b30f1a 0xe942d283470f59 0xb146f489f68b4b))) (q (q (w 0xb1600386ed015a 0xa6c14f81c316a1 0x13e415a41c384a6 0xa7c0e18ba912a2) (w 0xb161298005058a 0x13e4376c99909ad 0x18da386c253053e 0x1f261f883fd04fe)) (q (w 0x37ec248853f0af6 0xb1417a81cf08da 0x27dc53a81c30542 0x59400e80250f4e) (w 0x5f42dd827b028a 0x22de129829f0536 0xa846fd84910f91 0x9412989f714ea))))) (q (q (q (q (w 0x2ce42bd854b003a 0xb140b28145116e 0x9ec14f817d0386 0x1e9c129829b0b76) (w 0x5f477182b482fb 0x22bc38681df035a 0x12462488cf482fb 0x29d4012801d1d02)) (q (w 0x1c3626b89f704a6 0x1c34004810f0b49 0x15c42ba8a330542 0xc1416287af0af2) (w 0xcb472580f5027e 0x6b40a1832f04a6 0x265c69181688b4b 0x5a60a0827d1c72))) (q (q (w 0x37ea13ec2c50011 0xb1413e810f0dda 0x33d42bd427d84a6 0x119430e88870a7e) (w 0x5fc37689f70b76 0x41c02c8051067e 0x5a40ef85a5035a 0x5f413e82f504a6)) (q (w 0x33d202cc2c50012 0x4a2083c0df08ca 0x27dc53a810701ae 0x283c0d484d70af6) (w 0x2764004805300b6 0x169416281ad00b2 0x94c0b481df02fa 0x12446fd40539dc6)))) (q (q (q (w 0x135c54589f714ea 0x94c3d785710aea 0x740128003058a 0xb2c2b18816804b) (w 0x5143bd880b0b86 0x7542bc8997022e 0x36c1508279004a 0x16940298d8701a6)) (q (w 0x5f412981ad060a 0x29d43f48628804b 0x21546f48cfb0a6e 0x94c0a0813f0596) (w 0x3632029c89300ae 0x16649f82e11bd2 0x1c3426b810b1bf5 0x36c16282530aea))) (q (q (w 0xb0c0a28b390f5e 0x36c457805300b2 0x224c0c88d8701a6 0x5f40128b5100ae) (w 0x1eb2012c1ad04a6 0x224423f40539122 0xe943d6856b00b3 0x1ebc2ba8a330542)) (q (w 0x36e09f87a7035a 0x1fec4028a9f0ff9 0x162083c8010ffe 0xfbc4024059874a) (w 0x45e1d288010ffe 0x4a6255879f0e81 0x155c4ff844d1605 0x5f60a18c7282d3))))))) (q (q (q (q (q (q (w 0x32d20efc4b10aad 0x5f42b042798956 0x178c70c427d9702 0x232414c42e186b2) (w 0x20f4407876687df 0xfba248c20103fe 0x64229fc15d0596 0x10bc06f419180ae)) (q (w 0x8047554557886a 0x169625584c88ac7 0x20c205cc0b90749 0xd6c52e46ed8ada) (w 0x18ce3198b1c86b7 0x128a386c6391bad 0x1433244a38c5e 0x91e48982468c5f))) (q (q (w 0x1bf2332c6390dc5 0x1c22c46e3800e 0x6be1d381ae88b3 0x1ad21d3c35908ed) (w 0x624359447786b2 0x9f613e855e8d67 0x184a1bbc3771601 0x18e4356455f8c62)) (q (w 0x18e631a864a8c27 0x19aa0d0c1a10fd1 0x2bac043464b874a 0x12460f98490810f) (w 0xd061a083a50691 0x1d322f4c6350bd1 0x1ba43d346358bb2 0x1ab61af845a8cd7)))) (q (q (q (w 0x21ca35ac51509ad 0x3a02374c15109fe 0x43c37746fd8956 0x189c1ea8c888ddf) (w 0x14542898df106ba 0x25f43d4474d8bb2 0x1f2649686808ef7 0x188a3f4c1391891)) (q (w 0x17cc25581690e96 0x9e20b4c1ad07b2 0x27fc0b4874b884e 0x77c0d683d90956) (w 0x135c16041698be6 0x6b41ec8d5118ce 0x212c03542c1864e 0x1ac255884a901f))) (q (q (w 0x5a40198cb49063 0x203c3de83790ace 0x6b41ec806b1062 0x11342c986228067) (w 0x1ac4258cb50992 0x117c2d38d3282d3 0x1944482898905de 0x6541f186c90d82)) (q (w 0x1eec50c839900e6 0xf9c2728d328b27 0x2364362898103ca 0x170411982ef0d3a) (w 0x1e9c03981950b26 0xe643da80fd0ada 0x135c0d680330f66 0x3422272c5690a4a))))) (q (q (q (q (w 0x35640a288550432 0x1eac19382c11322 0x1ac425852509ca 0x345c0b48ca70ad2) (w 0x1eaa0b4c1330f1a 0x1edc69f83990d7e 0x1ecc0d685410aa2 0x9dc2f544e58f4e)) (q (w 0xcc2b484e50c4a 0xd3c0f9806b1096 0x1e9c0398a7306a2 0x139668b81ad0432) (w 0xdc56682331bf5 0xb046a887ab0d12 0x14743d38145066a 0x4cc1ec85a10ada))) (q (q (w 0x135c68488d7093e 0x159c3db83990ad2 0x6b401987b3098e 0x5a4035884b09ca) (w 0x18842ac84528067 0x212c2728d090066 0xce463816900d6 0x1ef2035c3331719)) (q (w 0x209a0b4c7b31c8e 0x206c3b1882b1a9e 0x343c0a383ee8583 0x1e9c0f9864703c6) (w 0xb2419a8ce506a6 0x1efc09f81430066 0x85a229c63111d6 0x51c4658ce70c8e)))) (q (q (q (w 0x268c6a7858309d6 0x18c422986c90dea 0x50c0d6836509ba 0x6b210bc0330592) (w 0x1bc11644539a32 0xc9c7638d8902f6 0xcc16483ef1942 0xcc75c814480df)) (q (w 0xcc164855a89cb 0xb2445f451d8282 0x78a2adc0330aa3 0x56427587a70b0a) (w 0x13940a0855b028e 0x1b0c47586f100de 0x4e422989a30d92 0x6b41b28455026e))) (q (q (w 0x5ec0f5822c88a7 0xcc16483ef1942 0x85c229825e83d7 0x5660ac87a6842f) (w 0x114e28a8a2b0f49 0xb2403781450f6a 0xb2422945158066 0x115428a44538066)) (q (w 0xcc75c8139026e 0x213210bc21704be 0xf8c1ca8b2f0956 0x19ec48286c71a32) (w 0x51c07a81e30cea 0xf641f78a8515b6 0x97e01982c9035a 0x1adc11c85cf0b59)))))) (q (q (q (q (q (w 0x17c031864500c2 0x2d412180a080c3 0x106403080c501ee 0xd84014806300be) (w 0xf94047808d06ce 0x1dcc68c8d170f76 0x153436381370f56 0x78c33a867b12b2)) (q (w 0x322412f8ce7028e 0x1e9c73e81f30382 0xf5c19a8ce506a6 0x85c09f8143035a) (w 0x18c43df80330592 0x144c7408a108053 0xd7456d84ab0c12 0x3a2c0e581c10c52))) (q (q (w 0xcd46728ca10e2a 0xb241f7882500de 0xe2c27a405f8066 0x68c5b887be80c3) (w 0x11b45f58145052a 0x1824772818100c2 0x22c02f815514e2 0xcc16483ef0c62)) (q (w 0x13cc041869880c3 0x1dbc0f586090d02 0xb241f7813900be 0x4dc31880610066) (w 0x33942798d0e80bf 0x191c0c28ce7028a 0xcc16486091d72 0x18608d802900be)))) (q (q (q (w 0x1be0198d090aa1 0x23619a81451172 0x17c0308b0b1a12 0x1efc019811b0052) (w 0x31243d340298c62 0xb240d68ce507ae 0x312c0ac405f8066 0x6b41ec813900de)) (q (w 0x2e2c0a240618a3a 0x17c01982c900c2 0x2302030c6310f7e 0x5ec6ac81450256) (w 0x1efc650832700be 0x18c4014806107de 0xa63dc80330592 0xa402fc1330f19))) (q (q (w 0xd4c73e8c888053 0xcd467283d719ce 0x232c1648143027e 0x380477440618066) (w 0x33541c78b470a46 0xb2430481ad07b2 0x15cc2f7406f8066 0x13243d3849f148e)) (q (w 0x345c68c87bf0c32 0x1bc164860909fa 0x4e40998a710b86 0x1ee40d680330052) (w 0x15bc2b287b680df 0xfd403787bf07d6 0x1be68b81ad0f72 0x1ee2047ccd10065))))) (q (q (q (q (w 0x78c434870b18a2 0x13f468b81470052 0x58c3d38c4b011e 0xcc164806f07de) (w 0x2860d683d90272 0xcc6668bcf1615 0x2d40f980a0816b 0xb2403783ef02be)) (q (w 0x55419140a18066 0x286050806f0066 0x2841a788b90169 0xcc164806f07de) (w 0x3424650808c80df 0xcc03782c91616 0x5146728d0e811b 0xb24323851d1d72))) (q (q (w 0x1bf431440a18066 0x33940e58adb1422 0x5ec2f281451292 0x2841f783270c0a) (w 0x1bc09982c9011a 0x13cc304408d8066 0xcc16483ef0143 0x312c43c40b5811a)) (q (w 0x7cc01483d90272 0x3160a381ad0f4e 0x147406280611aa9 0x1392030c06f016a) (w 0x2d428e806119ca 0x18603780330592 0x328419a84530289 0x2340308b0b1a12)))) (q (q (q (w 0x18601982c900de 0x17aa037c76b1a9d 0x18401982c90ad2 0x2d62b68060811b) (w 0x23603082190119 0x51401982950a21 0x2340308223043a 0x23443d829c811b)) (q (w 0x7cc10c87a71896 0xb2409c81ad07b2 0x23603080330172 0x1842ce8d3d079d) (w 0x2f543db40c58066 0x19443df87ab0f1a 0x1e9c05c847f0f66 0x4cc06280b50ace))) (q (q (w 0x2d601980610b3a 0x146405a89ab0991 0x31419e81cf0b42 0x2c2c2ce82730266) (w 0x2360198061011a 0xb2404685970c11 0x2d82046c0610066 0x84030808f0ada)) (q (w 0xb24046829b0532 0x2f641cd40338066 0x2362ed85d280c3 0x1eb4047c0330f51) (w 0x31629f8144816b 0x3de21982570b81 0x21208dc17b1479 0x1ef2042c005000e)))))))) (q (q (q (q (q (q (q (w 0x1fd43e8412b8ef6 0x1ed46b987bc82ab 0x1ee404e886302bf 0x5ee42f8e8282c7) (w 0x60670281cf149d 0x1d5a0d1c2ad0c65 0x1eb40d6c7b90416 0x1e4418d87f6839f)) (q (w 0xd941cd41eb922e 0x35606a8466842f 0x8e624c8c370939 0x161c1f8835f09d5) (w 0x142432a815100da 0x193c22d425f87e6 0x3adc40942c9851a 0xcf631580088647))) (q (q (w 0xec42348aa5092d 0xd86444842f144a 0xd9e3b982bb0f79 0x19f21cdc2a11a92) (w 0x1dcc3d882db08ea 0xf3e25e87be8763 0x212a1ebc1ad09e1 0x34043d64115822a)) (q (w 0x124478887687cb 0x235c3df849f0f72 0x15a43d68bb90f1a 0x1eaa1f5c0331b72) (w 0x7ec1de4419880e 0x170c4c485750f5e 0x1ee4318855f0902 0x127c6dc856f0ad2)))) (q (q (q (w 0x235c3df89ab0f66 0x1ebc0c6868c83f7 0x1eb45b985750e66 0x269402487ab060a) (w 0x1cec32889050976 0x12042e189570e16 0x17bc2af865308fe 0x26ac3d9849f0f6e)) (q (w 0x7ec3dd8bb90f1a 0x1efc3dc863107d6 0x2e4c35c404991ae 0xb9e11f82e683f7) (w 0xfae3d6831b0a0d 0x266a024c56f0091 0x1ea40958453855e 0x107c24244e58f7a))) (q (q (w 0x1262b48048890b 0x1972279c56b1895 0x1ec402484f58ad6 0x212c4ab8773090a) (w 0x1ea43dd87bd11ae 0xabc0b189ab0f66 0x212c3de80490ee6 0x1ea43dd88d712ae)) (q (w 0x139409b83e482c7 0x1e343df849f02c6 0x1eec46b89571772 0x58c01983ea82c7) (w 0x235c3df849f0f7a 0x58e3dd8bb90f1a 0x58c02488d7009d 0x107c2b583bc809f))))) (q (q (q (q (w 0x127c27a87b30f62 0x13c02487bb1356 0x58c05c804f0ace 0x2d6c3d4404f809e) (w 0x101c43e87ab1a1a 0x1ebc3d887a70906 0x146c2b580f90ada 0x26ac3d9860909fa)) (q (w 0x1ed45dc878d0f7e 0x1242d188d7022a 0x8743d64163809e 0x177468085a1028a) (w 0xef615085c30bfe 0x1acc1de80f90ea5 0x279c1ae83d502c6 0x127c263856709ae))) (q (q (w 0x1e3446b87bf1356 0x3e602780491772 0x15ac01b8c871a39 0x10620b1c04f1356) (w 0x58c22785f10dda 0x26ac3d9811501f2 0x2ee43c688d70f7e 0xc7a07cc04f0b46)) (q (w 0x343426985030cce 0x1ebc01b87b11c9e 0x1eb401987a90b46 0x15cc3d385710636) (w 0x170c2af86170f6e 0x2ee43c689ab093e 0x194c39d80490f6a 0x1ee4318848310fa)))) (q (q (q (w 0x13c07c88d70f7e 0x1ef426581d0822b 0xa0c0a8891d09da 0x13040818dee82c7) (w 0x7540b187a90832 0x2ee43c689ab0f66 0x120c43e80490f6a 0x235c3df87b90c62)) (q (w 0x40e027811501f2 0xbfc27b818d04bd 0x1ef43d380f509fe 0xdc3268579025a) (w 0x1d4c20b89bd0f52 0x279c2dc8a07060a 0x127c3db84d7134a 0x194c39d80490f6a))) (q (q (w 0x120c43e847f11d6 0x1ecc20387ab022a 0x18c45dc878d1356 0x3e446b87bf0f72) (w 0x2f640814115809e 0x15cc01b87a70f62 0x1244d581150ae2 0xec43de4049809e)) (q (w 0x235c5e4404f86f2 0x263428241038a26 0xb544994115883e 0x5f43d58b93032a) (w 0xe94014820d0f4e 0x7040e481cb022a 0x13343da4029883e 0x2f2425e8029022b)))))) (q (q (q (q (q (w 0x2f2408188d70a32 0x1edc0e481cb1912 0xa65e484ab0f66 0x72c081cc890f75) (w 0x1ec2014c0290392 0xe2c0148163958a 0x72c64484b511ae 0xa65e484ab0392)) (q (w 0x1e543ea841f09a9 0xe920e8c80d0fce 0x120c0f1825f8fd2 0x343437a887d11d6) (w 0x1d1422142d582a2 0xb5441389150fda 0x1f7a0e8c1d10f52 0x74441b881505aa))) (q (q (w 0x21c68787b10f4e 0x15cc3888571158a 0x17fc46b85130716 0x2cbc31283950b86) (w 0x50c0f984fd0052 0x12f424f81c1027e 0x72c64484b9096a 0xa65e484ab0392)) (q (w 0x7463d981fb0f51 0x18da0fdc6d108b5 0xa430482a106a2 0xdc634402983e6) (w 0x5c1e942d58286 0xdbc4d485210726 0x4fc46b82d50aea 0x131c10d84ab0396)))) (q (q (q (w 0x2f24014821d026e 0x17b4312421b8392 0x7245e484b50052 0x8ba16ac1430396) (w 0xdbc2ba85210126 0xb5401b86f30ad6 0x12ac25a821b11ae 0x130a049c0291792)) (q (w 0x1b141f3421b8cae 0xe641f1422f8906 0xd942668a3a85ab 0xd462a18c5c863f) (w 0x27b21c9c51311ad 0x1b8442643bd8bb2 0xc2c3fc43d387d2 0xd9451d43d58f2a))) (q (q (w 0x16fa1f2c827105e 0x2ad454f43eb832a 0x1eec3d987b7109a 0x26144bd8c168833) (w 0xfda221c959119a 0xfde3d987bb17b2 0x20b41f28b431051 0xf5c3d643e59036)) (q (w 0xd642f68a7687af 0xe941eb448586ae 0x12e642687b087af 0x202c406875b1029) (w 0x20bc43a877e8983 0x131e1d2881b0ffa 0x1ee43de8bd9058d 0x134e1bc87ce858f))))) (q (q (q (q (w 0x12e226ac3f50d41 0xf640198877120a 0x12e43cf84c08973 0x11a40198233074a) (w 0x2c9c5a685c30b32 0x20c17f80f517a6 0xcbc31481c705f6 0x4a419e8aa88973)) (q (w 0x1c542f184b9021e 0x2f4c2ac8b27169a 0xcbc31481c705fe 0x27fc2ba88988253) (w 0x2c9c2e187150066 0x71c17d86870466 0x2d34094832f0c52 0x20f454f8834867b))) (q (q (w 0x12e641088451056 0x12e227ac2010b19 0xf6420287c50b1a 0xfcc1d281170af6) (w 0x4d43a784c68a23 0x2564288857519aa 0x248c04e886310ee 0x2262263c3a50906)) (q (w 0x170c01984c70aee 0x71c17d82330a82 0xcbc3148559164e 0x2d3409484c90bda) (w 0x14a19ec33d0286 0x1eb43de8d9d0576 0x1e9c01983a508fe 0x119c1f6837d0aee)))) (q (q (q (w 0x132419e8d37144a 0x50c0948687090a 0xbec2ac8b27169a 0x14e1978629038e) (w 0x34ac3d8870f1151 0x8042c584fd0c02 0x1c6c49181070972 0xcc1d2809d0906)) (q (w 0x1e9c07a861b093e 0xbfc17d82330af2 0x15d42a081c7065e 0x10f406a80530956) (w 0x71c1978bd3096a 0xfc2094c0530956 0x333c1c5811d0772 0x1a5c150806d0c12))) (q (q (w 0x12ac01983a5112a 0x15e43d3820110be 0x8cc38d81170972 0x35406d847f013a) (w 0xf6409f862f0b32 0x12d425585c30de6 0x15e401983a500a6 0x50c0948c690c4a)) (q (w 0x35638a8575065e 0x15e406a808301b5 0xcbc0a1812918d2 0x1c4206ac57107b2) (w 0x1c542aa81a5010e 0x21e02984ab065e 0xcbc025802903a5 0x36fc0cf82ff0226))))))) (q (q (q (q (q (q (w 0xcbc0a18c690af6 0x21c02984ab097a 0x1c3c40f404b81aa 0x1bc41f284c3107e) (w 0x181443b809d120a 0x7c469d829508d2 0x127c1d2857b0f72 0xbfc02880f505f6)) (q (w 0x12d45e9843d1cd6 0x12c30d81cb038e 0x12f4255808701aa 0x1ebc019832f00a6) (w 0x170c260404b81aa 0xbfc17e88b30466 0x2bf4405870f01ea 0xcbc406881511ae))) (q (q (w 0x1d52028c4ab093e 0x36e20f870f1202 0xcc1d2849f065e 0x1f1a089c0530b86) (w 0x44c3fd882101d6 0x17b428986090542 0x12c2bb84b50286 0x14c46b8033074a)) (q (w 0xe9410d881e81d7 0xbfc07a870f0066 0x127c19780eb1166 0x354043804b00a2) (w 0x3ae0298033074a 0x23640ab888d0985 0xc4c24183b30dc2 0x20fc37382010e6a)))) (q (q (q (w 0x201442287a10f9a 0xcbc14181b501d6 0x15dc26e84bd093e 0x354043804b00a2) (w 0x14601983a500a6 0x5941ba889f18d1 0x220c22c8009038e 0xcbc09f814305fe)) (q (w 0x235c0258577010e 0x3d442640eb80a6 0x206c39a86e101d6 0x35404384ab00a2) (w 0x235a028c03300a6 0x12ac025805115fa 0x22ec651404b80a6 0x156401484b511ae))) (q (q (w 0xcbc029804b1aa2 0x18a425e86a28097 0x15c5a882c5038e 0x12e197804b1126) (w 0x3762028c5a31629 0xf1429640538196 0x5c427440878776 0x1a2c32340cb82f2)) (q (w 0x22c430240eb9c0a 0x3814622833a8227 0x1fb208ece290302 0x1f6a094c7ef099a) (w 0x65432a41659916 0xe94637822e834b 0x74e217846e8397 0x3aa10dc8a11759))))) (q (q (q (q (w 0xe640e540eb8302 0x1ac20e5c7fd1002 0x106c699804506d2 0xf9c04383810846) (w 0xb5439f84cd0986 0x120c4c086c50732 0x3a4a022c3e90dc2 0xc845e240878642)) (q (w 0x51415e8cb2845f 0x62c01d4295845e 0x62e01987ac8077 0xefc0df86610741) (w 0x55c18b879a857b 0x5c415e852f099a 0x23ac0f085b30086 0x9a4241898108fe))) (q (q (w 0x1d941e0809082e3 0x32c0bb88510742 0x108432289550d7a 0x65c17d82330b5e) (w 0x21f40b8818d0a56 0x9a424089590906 0x1eec27883050766 0xbec2108b788123)) (q (w 0x16c4065818d12aa 0x2564241887d099a 0x9a43da81718902 0x1eec27883050766) (w 0x42c3d880910f62 0x5c43dd409188f6 0x6c40da87b102ae 0x9a418282ff031a)))) (q (q (q (w 0x1e9c14183b309e2 0xcc1d2847f11d6 0xa0c0488239072a 0x1cd42a6800b074a) (w 0x62c2bc87a70aea 0x32dc1ec80250066 0x1edc0c585790f4e 0xa840bd400b8ae2)) (q (w 0x15ac14e847f0f4e 0xc445580170af2 0x5e01983a5005a 0x1322016cefd0389) (w 0x229c1bd8305091e 0x217c74187b90542 0x24601983a508fe 0x8cc3dd89570b35))) (q (q (w 0x15d401083ef0532 0x2441ec80250066 0x1e9c74182a1005a 0x11fc42f807f002e) (w 0x4c42bc8033074a 0x2c20285710ad6 0x28241bd40178316 0x229a010c7a7005a)) (q (w 0x225a016c3f10046 0x15c403f802d0006 0x1400584050542 0xc00280170006) (w 0x15e444887a68017 0xe9423f818b0016 0x1efa005c56b0066 0x255c0af401782d2)))))) (q (q (q (q (q (w 0xcc1d282908123 0x5a65eb82a10316 0xb6016801b114d 0x1ed43d98a9f0f6d) (w 0x25640bbc7b102e3 0x15d401983a50902 0xf6401287bb0016 0x5ec1198a6e82f7)) (q (w 0x5a62b5857102d2 0x1e020bdc3d90049 0x71641c88350452 0x3542e185711919) (w 0x1abc1bb85fb060a 0x194c39582bb1baa 0xe9423f885f038a 0xfe206ac18b0066))) (q (q (w 0x21ac1b183c50b8e 0x3841008639193e 0x1dfc3be87870f0a 0x1b5404587bd01aa) (w 0x194c395870b0e6a 0x11fc42f81c502d2 0xf6401983a50016 0x121c64f40d58316)) (q (w 0x11cc23882010c72 0x1dc2070c77d0f0a 0x1ef407084750576 0x22c0c581c501aa) (w 0x194c385847f10be 0x5a401983a507b2 0x4d42b5817b0f4e 0x22e2bc857502d2)))) (q (q (q (w 0x841dc8709150d 0x178c25c83fd07e2 0x387c3028959065e 0xe942b8856b0902) (w 0x1fc001818b0066 0x361c0058a2f02d2 0x8cc1f78d890032 0x2e045853f1466)) (q (w 0x62c00cc03300b1 0x1e9c00582a10ad6 0x1efa005c5790aea 0x643d34021892a) (w 0x16610080208033 0x1cbc3df830d0f55 0x12fc28c8131074a 0x182426483cb06ba))) (q (q (w 0x62c01985790de6 0x176c2ec86f3005a 0x15e42b58018805b 0xb60c5802d0542) (w 0xb42ba85710e51 0x193203fc0050872 0x15d403f83590ad6 0x3ae4010402d805a)) (q (w 0xa843dc8ce70402 0x1e9c0c5856b0032 0x343c13b86048043 0x640ae82a11466) (w 0x15d40c5856b0042 0x152c3d5802d0af2 0x862bc89a08033 0x179c1d982a11dd5))))) (q (q (q (q (w 0xd74447864d0bb6 0xfec1ff8033074a 0x12b40f58348805b 0x217c01684c90956) (w 0x15d400c818b08fe 0x152c0058033074a 0x15e430b866a805b 0x1abc15086050b86)) (q (w 0xcc1d286530e76 0x12ac0f5849f005a 0x2c00c84ad0316 0x8200cc4c90a96) (w 0x62c0168019080a 0x2b40e140198ad6 0x94c4fb8dfb0162 0xb6776846c8043))) (q (q (w 0x1fe182805703d5 0x22e1938e5506e5 0x3563df84f70f71 0x38645d840d01dd) (w 0x119a077c2251459 0x182a046c35d011a 0xadc1d9403b8076 0xf14200415d83f2)) (q (w 0x67c025817c82d3 0x7160c681f082f7 0x615d84750001 0x1e4a112c6110b55) (w 0x180c17f422981fa 0x14bc1ca818d0932 0x16ba148c5430db2 0x18ec342823b083a)))) (q (q (q (w 0x153c55d87030e0a 0x440de81750b02 0x7942d983850086 0x21f423f88eb1a0a) (w 0xefc24089590906 0x49a11dc4cd0eee 0x171436742b78066 0x32d421480ee857b)) (q (w 0x243a189c99d0992 0x1aba18bc0eb0726 0xcee3bc83a504ce 0x325a19ec30d0a61) (w 0x13342fb4349887a 0x28dc596827c86c7 0x2a144cf81531652 0x102417f41538066))) (q (q (w 0x26a406e8e811c02 0xdc64483bd1706 0xdd625583270066 0x135a1bbccff01b9) (w 0x176472e811316c6 0xe067008033062e 0x18941c9c541130d 0x145c36f83051302)) (q (w 0xe860ca83990986 0x1eea1ddcc470f75 0x365c64643c197f6 0xf2e51b8560878b) (w 0xcc3da804f0f5d 0xd4c64685d9059e 0x15b42bc8573064e 0x20744af404f8aee))))))))) (q (q (q (q (q (q (q (q (w 0x4dc49642cf9c0a 0x13c0cf89db059e 0xc9c1a9803312a2 0x8bc2f08c8e809f) (w 0x864109820d028a 0x3232027c327009e 0xb3e10c83270ae6 0xf2c6a1837907a5)) (q (w 0x33dc10c87b1009e 0x9dc17e80f50bca 0xc9c1098145059e 0x15b41e242138af2) (w 0xd4c0d387330356 0x13c19380330426 0x69c0cf817c834f 0xf6a027c033009e))) (q (q (w 0xe442d835f03f6 0x12ac24f80f51d02 0x216c36a86ac834f 0x142d680390e3e) (w 0x69c47b8c830466 0x12ac16d87b3083e 0x17fc16c81330272 0x170c5428c6906a6)) (q (w 0x5f445981c70382 0xc9c01987b10f76 0x341a01cc13f0286 0xcc45981c10bb2) (w 0x134c3d441a7864e 0x11d40e0c7730f7a 0x170c2ec87730f7a 0xc5c26b41fb8f62)))) (q (q (q (w 0xcc0fd812712be 0xc9c5e9835b0872 0x341a093c039034e 0xcc5428e051cfa) (w 0x21920fdc13f064e 0x12ac0928127091e 0x276c17d813903f6 0xe40278327034e)) (q (w 0x16744968c208073 0xe601981370072 0x323462385390529 0xc9c01985d91912) (w 0x1822093c59d0072 0x51465981850306 0x7ee2f281a78072 0x9c465081391cf9))) (q (q (w 0x371c02781a70282 0x2ea0d3c59d03f6 0xa02051c4510146 0x61430540bb85a2) (w 0x2ec0a28cb30306 0x69c17e81250146 0x28e01c832703f6 0x2a14027853710a9)) (q (w 0xc9c09380331656 0x2ee01c80a31652 0x2f9c00385370361 0x2a145948b2b0176) (w 0xcc09380a3133e 0x28e01c804f064e 0x1ef41bc86e90f69 0x1e9c3b987a90f72))))) (q (q (q (q (w 0xcc051804f0f62 0x1b546db84468177 0x11d40a8828b0d22 0x1ea438b87b509ca) (w 0x1ec43d382db0ee6 0xcc0518039009e 0x2ee2b4804f8176 0x32342e184c50381)) (q (w 0x2ec0518039064e 0xe6027856f0066 0x51442a82f70e25 0xc9c11185670b2a) (w 0xe609b8038809f 0x2cac075837511ad 0xe409981370f82 0xe94051c033064e))) (q (q (w 0xe9416888668177 0x63405d80d0824b 0x1edc0ca87ab06f2 0x30840278ca08177) (w 0x9e401b8cb4809f 0x1ccc2b58c87158e 0xe9401c83270066 0x1eac4258adb009e)) (q (w 0x65405d83a50172 0x13e0ea818d0f6e 0x88c10e8e871909 0x2e442540bb874a) (w 0x34405dc0bb024f 0x96c09c8eac8307 0xde41d28033116a 0x6160c180bb03aa)))) (q (q (q (w 0x4dc0d3c78901d9 0x2e6413b8379116a 0xe9401981850072 0x11a205dc1830176) (w 0x9743c4803910ba 0x9c41d2803304b6 0x102405183808307 0xde4051c2d71912)) (q (w 0x5444a54185874a 0x312c3d481c18f6a 0x60c0c285690ad6 0xd4c15082710272) (w 0x8cc02783a50066 0x2e406840bb8176 0x257a05dc0bb1096 0xd341bc8a2b0d6a))) (q (q (w 0x2dd4059827304b6 0xe9401980bb064e 0xe940688335028a 0x2e40c1c0bb04e6) (w 0x12ac24b41859096 0x84e2b487b483f7 0xba434e88d90caa 0xc1411987a90f56)) (q (w 0x2ec193804f0306 0x8660c283a50066 0xabc3b9813509e5 0xcc3d481db050e) (w 0x544109421d874a 0x231410e8c2f0427 0x1c5c3d582e90d36 0xc1411987a90f6e)))))) (q (q (q (q (q (w 0xc9c0278183066a 0x6141d280330176 0xc9c42a40bb8432 0x6166fc88548307) (w 0xb7a10cc5a318d1 0xcc1a9821d826e 0xe942ce825b874a 0x2e3c5308b8f04e7)) (q (w 0x15a43474279874a 0x29c14082db0542 0x16f420b8439026e 0x27ac25a80370f62) (w 0xcc0a285e100d6 0x9e42ac83a50176 0x1ae0938ef107b2 0xe92053c273024d))) (q (q (w 0x1eda139c1271c12 0x3bc40938b930742 0x1dfc157898a84f3 0x1f5c414882f104e) (w 0x49c2ce803304f2 0x1eaa13cc541074a 0x4dc13c828190aa 0x12ac25e861b0ad2)) (q (w 0x7541d28273093e 0x29c09385590176 0x1eca053c06b0f76 0x19d44c487b7130e) (w 0xf640278c4b03c2 0x89c0f985411de2 0x302a139c3a5014e 0x1fac3ae839900e6)))) (q (q (q (w 0x21542d282730fde 0x29c0f982270b3e 0x7541d285410ab2 0x3bc409380bb009e) (w 0x7546fc8280814f 0x1ac09383a50176 0x1ecc5c98c1e84e7 0x78433a890504f3)) (q (w 0x38841a981f31896 0x4cc24f84ab0bda 0x13c3148bc10c4a 0x1d0c77883d90b3a) (w 0x29c13983a5024e 0xe940938b6d00d6 0xcc0a887a880d7 0x1fcc17640a7874a))) (q (q (w 0x9ce33a88cd0f56 0x9cc0f280a70f69 0x97c2b48305009e 0x49c1d28327066e) (w 0x278c16d40a79de2 0x23143dd828b0182 0x7946178677047e 0x1ef43b982af0426)) (q (w 0xcc3d487b70f56 0xc9c182859d009e 0xe94053825f026e 0x1eca053cef1024e) (w 0x22ec5fd85a10726 0x1eec1458a7505b6 0x19dc11f8989118a 0x312c0f281c10cea))))) (q (q (q (q (w 0xa840c4813902a2 0x321c09b83530f6a 0x1edc42a87ab0ad2 0x4fc11180a70f52) (w 0xcc77883d900d6 0x2ec02781d5074a 0x1ac16b837880d7 0x26da053c3a506a6)) (q (w 0xe447b83730116 0x21540e38d430117 0x49e1d2813316e2 0x1d04554838902cd) (w 0x13247018a370af6 0x28c17085ff09b6 0x27ac314827b04b6 0x59e1d283530956))) (q (q (w 0x19d43dd88cd12d5 0x3f43e081e10146 0x1ea41bc8da10f1a 0x49c0b387ab0f66) (w 0x75401981330272 0xd4c03580bb009e 0x2dc2053c0a7074a 0xf34619416795ea)) (q (w 0x1ecc25584990c52 0x1eea0c4c0f51726 0x1ea41bc823f116a 0x4cc019818905de) (w 0x233403587ab074a 0x13c0f981e10cea 0x75405d80a702ce 0x1ac06840a7874a)))) (q (q (q (w 0x2f8a053c0a702cf 0x62620b84cb0b4e 0x84e47f84ef1455 0xba411f808f0749) (w 0x37741d2408f8f76 0x59c1998335028a 0xf2111c3a5014e 0x7940f081190406)) (q (w 0x1ac02783a50066 0x14bc2bf8e98807b 0x1fbc3e881290fda 0x2624378808f0fe2) (w 0xf433a8677119a 0x135c47f87bb0272 0x2ec02780330446 0x59c193830500d6))) (q (q (w 0xde201ec3a5014e 0xf601e808f80d6 0xe9416b879706a5 0x8fc4b240a7811e) (w 0x1eac3da87a90caa 0x1d5c1d280330406 0x34410983270f76 0x1ee409c8c4b0aea)) (q (w 0xe9416b80a7060a 0xf403580bb009e 0x230c06840a7811e 0x29c047806b074a) (w 0x368442b87aa814f 0xd4c15081270f52 0xcd402781d50066 0x312c2ba84d711fe))))))) (q (q (q (q (q (q (w 0x34405d83a50272 0x1ac01e808f014e 0x1ac05380d10052 0x1784751403d811e) (w 0xd9420f82c8809f 0x15bc01e406b8192 0x22c01b81a6811f 0x4942b881530956)) (q (w 0x7540198039064e 0x2e41d281330272 0x63438840a7807a 0xa8430d81fb0382) (w 0x180400380a90992 0x325c077835719e6 0xcc2348a2d19c6 0x8fc01e85711896))) (q (q (w 0x23c06880a70f56 0x1eec1d281390172 0x2cbc0c681c08177 0x18241da861b0542) (w 0xe2c00384c90c02 0x2b141a4835715f6 0x8fc6258033086e 0x2d742b887bb0f56)) (q (w 0xf405383810176 0x4e405c808f01a2 0xddc45640c9874a 0x154c29a835d0932) (w 0x12ac21884c90c52 0xcc5ae80bb0192 0xf405383810266 0xe9405c808f01a2)))) (q (q (q (w 0x3262558e428177 0x282c1a987970459 0x7541d286290aaa 0xa44ee4125807a) (w 0x74415083530c12 0xb6c0648125093e 0xe043dd80bb0f62 0x1eac09981d50066)) (q (w 0xf405c80d1014e 0x3092014c3a50272 0x2ee1d280330c3e 0x5443d7806b0f65) (w 0xf4468c87b880d7 0xcc3da806b0f5e 0x1eec11f8c4b074a 0x1ec43d580d1149e))) (q (q (w 0x1ae1d2803305b6 0xcc035861d1849 0xc1401e8571014e 0x1dcc04780d10176) (w 0x1ae1d281390172 0x105426c81af18a9 0x36641c080ef086e 0x3a2c05d806b0992)) (q (w 0x15c40148335069a 0x23c06880a7007a 0x1ea41d281390172 0xd4a014c3a50066) (w 0x37344d5406b84e2 0x177c01e408f806e 0x127c22140298052 0xe9409b8028807b))))) (q (q (q (q (w 0x29e45e87ba8053 0x1e9c064c56d06f1 0x16743e041258052 0xb442ce80a2824f) (w 0x2f5a051c3a5024a 0xe2c0b141538052 0x180432687f30832 0x1eac11f813313d6)) (q (w 0x1ea405187bb02f6 0x2d743da81530066 0x33942bb81250b3a 0x58e01487a7074a) (w 0x15fc03681c50a5d 0x11b41af84e71136 0x36ec0a380c105b6 0x1b1443e89811d36))) (q (q (w 0x16ac390871d0d26 0x1ed426681630b86 0x4dc0a985770f5e 0x16743dc82a1041a) (w 0x8fc68b87b7024a 0x28c3dd817b0f56 0xa43d387a919ca 0x38ca051c3a50066)) (q (w 0x1e9c092859d1ad6 0x28e05183a50052 0x28a0a9c7a30f4d 0x28e01487a70ae6) (w 0x28a0b1c0291dad 0x28a0b3c3a5069e 0x1eca0d3c3a516da 0xcdc18287f31ce2)))) (q (q (q (w 0xf820d7c3a50146 0x1ebc3628d1917b2 0xc144c2869d0f72 0xb220e0c3a50146) (w 0xd9404284171bfe 0x1ed43d7843b1372 0xea40d981c101ea 0xb6c5778b03072a)) (q (w 0xc9c19a80330f62 0x15dc09c859d02c6 0x28c09b80bb0af2 0x3a2c01487a702ce) (w 0x8fc1d281a705ae 0x3d44ef40858f76 0xf242d684990e42 0x2fc2648101082e))) (q (q (w 0x16740b18305010a 0x4dc05d857705ae 0xa43d381a70146 0x1eec11f85c3074a) (w 0x366421b40858bb2 0x6bc3d884c901de 0x170c2ec87bb010a 0x4dc05d85790aee)) (q (w 0x3a2c01487a70146 0x27b41d281a705ae 0xa43d380c9034e 0x1eac1d280330f52) (w 0xa61d280a3064e 0x1eea042ccfb0f75 0xa406840a38b76 0x1eea014c1250172)))))) (q (q (q (q (q (w 0xa423f40b98226 0x2fe709863e8177 0x14b439f860f0a09 0xa41cc84831302) (w 0x3461fa86128193 0x200a080cb770f75 0x44e4048801057a 0x4963d681ad0c6d)) (q (w 0xa41a241638256 0x69e696883c82cf 0x370a0d7c8531005 0x2e2a08cc11900e6) (w 0x10bc3dd41b385a2 0x71612687ba8383 0x1eea0e8c24f0f75 0x168c2f641e18b72))) (q (q (w 0x83645087ba8407 0xd2a109c5a309b5 0x168c12e42238052 0x9362d1843c845b) (w 0x1eea127c0290bf1 0x10ac3dd425b8852 0x97e2d1843e84bb 0x1eea138c4350f75)) (q (w 0x16d43dd42738866 0xa06014858c84f7 0x162a14ac0290b11 0xa430a42c98052) (w 0xb660148616859f 0x1eea129c2530f75 0x95c3dd42df8bb6 0x95612a87ba84af)))) (q (q (q (w 0x163a170c029068d 0x19243dd42ef8052 0xd162d189be866f 0x1eea1a3c9f70f75) (w 0xa4231434994ae 0xd3652787ba8697 0x1eea1a7c9d70f75 0xd6c3dd435d94be)) (q (w 0xdce54787ba86b7 0x2b121bac5a31305 0xa432943778b46 0xe26014846a86f3) (w 0x120204ec0290139 0xa41f443938052 0xe8601484828733 0x1eea1d2c0290911))) (q (q (w 0x29d43dd43a993ce 0xf1601484ba876b 0x2cca136c02904d9 0x168c57d43d18b46) (w 0xf6e3a987ba87a7 0x1eea1f2caf10f75 0xa43a843e796b6 0xac601482b087d3)) (q (w 0x303a1f6cc010f75 0x2ff43dd43f98b46 0x10062d18b0e87f7 0x1eea206cc450f75) (w 0x168c55f44199796 0x10762d18b128837 0x13ea210c5a3184d 0x2f1c3dd44238052))))) (q (q (q (q (w 0x10ae01485048853 0x1eea217c8ff0f75 0x35ec3dd4433932e 0x10f66bc87ba886b) (w 0x1eea21fc5a31aa1 0x281c3dd44439b0e 0x114644987ba888f 0x2df222ccb050f75)) (q (w 0x2d4c3dd44638b46 0x11be014850a88d7 0x1512238c9e30f75 0xa42a444738052) (w 0x120601484f088ff 0x1eea241ce050f75 0x38a43dd44858c8e 0x122670b87ba890f))) (q (q (w 0x16ca247c5a31c3d 0xa41c844b58052 0x12e601485b68723 0x174225dc5a31655) (w 0xa430c44bf8052 0x130e2d18df88983 0x2ed2262c5a31ac9 0xa431644c78052)) (q (w 0xad615a87ba89a7 0x1eea1d3c3a70f75 0xa447e417f82fe 0x77e2d181de89b3) (w 0x1eea187c5a3061d 0x168c54444db8c0e 0x115e22b87ba89cb 0x1eea07dc5a301f5)))) (q (q (q (w 0x2ea43dd40e381c6 0xde01b87ba89df 0x1422245c48b0f75 0x19cc3dd44f18052) (w 0x15e02b87ba89e7 0x1eea063c0c70f75 0x168c56e437f86fe 0x19e03387ba89f7)) (q (w 0x101a096c0290259 0x1c3a203c7bb0052 0x27643dd45058052 0x10ee2d1843a8a13) (w 0xeca285c5a30e81 0x168c21b43b38052 0x14465d587ba886f 0x1eea28ac95f0f75))) (q (q (w 0x1aec3dd4517921e 0x14762d18be68a37 0x19f2290c0290e71 0xa43bb45238052) (w 0x6860d087ba8a57 0x1a32298cb510f75 0x1bb43dd45358052 0x15262d1884c8a8b)) (q (w 0x9f22a6c0290dc9 0x943dd427d8b46 0x41e2d18106804b 0x45a2a7c5a31091) (w 0x1d343dd41178b46 0x70e0e187ba8aa3 0x22120c8c1910f75 0xa406745538052)))))))) (q (q (q (q (q (q (w 0x156e2d18ade819f 0x1eea2b0c5a31131 0xa43aa42c5858a 0x155e2ab87ba8aff) (w 0x1eea037c02900dd 0x168c0be401d803a 0x160e39287ba82fb 0x1eea11cc5a30471)) (q (w 0x39743dd41818302 0xd861b087ba8b0b 0x1aba2c3c02910b1 0xa41d845898052) (w 0x162e0148a268763 0x1b7226ac02909a9 0xa40af458d8052 0xef61de87ba82bf))) (q (q (w 0xfda07bc0f70f75 0xa406d43f78b46 0xeae01483aa81b7 0x57203fc07f0f75) (w 0x21c3dd415d8052 0x8be11787ba810f 0x1121f5c02907d5 0x2343dd40458052)) (q (w 0x38607087ba811b 0x1eea048c0290121 0x86c3dd40eb81d6 0x13d601484f48437) (w 0x1eea2c7c5a30f11 0x843dd411d823a 0x74e0e987ba8043 0x8ea0bdc5a302f5)))) (q (q (q (w 0xa4220423b8052 0xc4e18987ba8883 0xcf218bc3170f75 0xe043dd40298052) (w 0x6162d18184867b 0x1eea027c04f0f75 0xb4c3dd408f811e 0xe063ac873085a7)) (q (w 0x1fc22c9ce630ebd 0x347c12640e981d2 0x1ffc61687fc8b2f 0x10a447d82fe8b33) (w 0x166e1bc873a8853 0x167e250873d0731 0x31fa2d1c2ab0b11 0x171412745a78382))) (q (q (w 0x16ce15685888b63 0x1284188847305d9 0x13346f942ed81fa 0x1a5466344738742) (w 0x34122dac7b50f6e 0xe1c16445b789fe 0x3a643e842818502 0x45a164c7ef0fda)) (q (w 0x1f4a1c3c7d3047e 0x1c8c22245b99d32 0x1ffc2dc88008b77 0x163611f858c8b73) (w 0x2722dec3050901 0x105c0f045bf8da6 0x1a9c47882ce8b83 0x16f62de8482859f))))) (q (q (q (q (w 0xe822e3c4ad006d 0xe443d645cf90fa 0xcd414183050ba3 0xcd62ac84ab0c52) (w 0x12c455685190c01 0x156419a81811cde 0x1e9c03984b8866b 0x2d2a258c1f30422)) (q (w 0x105c5f044118822 0x8fc25f85ad01ea 0x14642b687a70592 0x1bc42e1828309fa) (w 0x15a42b3809d0e36 0x15643148305169a 0x16b619a84ab1a9a 0xe1c1a0847f0921))) (q (q (w 0x12022e9c283047e 0x174c3f2875d03fe 0x1684205856d0f4e 0x159c05d885f0b5a) (w 0x15a40e485c30bc6 0x18a46a68b4d060a 0xcd426185590956 0x1f940aa85888817)) (q (w 0x200400f88328b5b 0x8fc174847f12d2 0x2ec34986510b5a 0xa0c2b685670f4e) (w 0x10fc19783050986 0xb8200fc3350816 0x15a400f4335855a 0x50c1978218803f)))) (q (q (q (w 0x174e28c84108817 0xce619c85591c81 0x176611081a50ffd 0xdc27e8d0d0f61) (w 0x176e2b58411102e 0x3ad22eecded0ffd 0x167409f8143043a 0x1f2c222421d8506)) (q (w 0x198c32087230df6 0x1122efc2a30552 0x1f9c3d38d3303b2 0x18a424f856b0ada) (w 0x177c1d98589060a 0x18342be87ef0fd6 0x1c6c3788559036a 0x7c1d08981013a))) (q (q (w 0x5440fc8e368bc3 0x15f41d9856d0f4e 0x177c04e86f1036a 0x18942e185ab046e) (w 0x18342be85e1065e 0x1c6c3788559036a 0x15ac40845e1813a 0x146431a8ce28bcb)) (q (w 0x6343d884b50922 0x17941ec817d01b6 0x170c2f187a702a2 0x18a4312856d093e) (w 0x13340948829065e 0x17cc2ac82830bc2 0x12ea06dc01f0ace 0x12464008d33031a)))))) (q (q (q (q (w 0x1334248856b0ff1 0x1ff43f28801065e 0x50c141856701b6 0x7c10e83a11302) (w 0xc142c487e481b7 0x156421f840b02aa 0x55406d87b482ab 0x12fa06dc21d0506)) (q (w 0x3b0c3cd87ff0616 0x159c61f85de82ab 0x14844c282ad01fa 0x6d4306857d0616) (w 0x1bc405d865110be 0x36c0aa809d0e36 0x102e00f8339043a 0x159c31285c3070d))) (q (q (w 0x1ff407e84bf060a 0x8742ac82830816 0x1e7207ec0db003e 0x159c31e4387899a) (w 0x102e2ac86250b86 0x159c15683870bbd 0x1e4c20583050b12 0x1bc438d815501fa)) (q (w 0x15f406d823f013a 0x87419c81b50c1a 0x8a43fe40db803e 0x36e2b480da81fb) (w 0xfac57987190b11 0x8742b687a70ace 0x60628d818082ab 0x1ec473a8d0d1d85)))) (q (q (q (w 0x13f404781550de2 0x16843d3856b013a 0x7c2b488bb0ada 0x6042ac835d0672) (w 0x1c41d1415581b6 0x12c40c98063047a 0x47c17583c30972 0x1ffc3af85d90caa)) (q (w 0x1ff43c9880701fa 0x23ac32f8651120a 0x7c05d83930902 0x127c06d81810672) (w 0x8443d3821f03e6 0x32d42b4821d02aa 0x18e06d855906ba 0x1c62ac835d1969))) (q (q (w 0x13f42d080930341 0x218c143824f0466 0x135c05d809d0d26 0x16cc3ff81510ace) (w 0x16b419786250b86 0x1c42b4856d0f4e 0x15641ae88bb00c6 0x87414180db0302)) (q (w 0x87406d81810256 0xa0c09540638506 0x60403188070b12 0x1db2031c21d01b6) (w 0x201c41c85db09a6 0x72a038c09d0de2 0x14941d587f91cce 0x1fb))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335043359741347110937),(5,963884132261617799),(9,10847144907794660253719),(11,111834936590378910347878450),(12,136903090692231),(14,842273745229897842),(15,1139543211574140983),(16,8338910223695779127410),(18,102816619053134),(20,114859759901061978576658491),(21,46524764912514075155380629188968103953),(22,8486470643495065673878),(23,62870636635062723996123271),(25,1581239),(27,995415378846400626),(28,139102583791803),(29,9187577528181169660038),(30,8458391237142673787398800298926106),(34,34760565381073707878440974),(36,1810632),(37,139100771770541),(38,108206793901283456028827746),(39,9335133493863415980146),(40,1135044011469906035),(41,11437373171306787553299),(43,846779546564911218),(44,1134969232866893871),(46,9335174029561080438984),(47,1581084),(48,12618608887587232473170),(49,1139543208486207543),(50,1253404),(51,8523382168583935721586),(53,869298094323687600),(55,4169428079254035374094),(56,185597648401942055595562768971204270826566528090431535),(63,76169078846690581281251389),(65,1121499123834839191),(66,9298276030114096889970),(67,869297544567668850),(68,117659959230615),(69,9335034392131222782108),(70,75264155635162102235725938),(71,1049460223642288242),(72,113648325319807451179917368),(73,139102650769581),(78,420),(80,136904701313191),(81,134155586650226),(83,1139547609016713330),(90,524342),(91,15533194368767754649647),(92,9187577551273732784242),(93,432),(94,84121028665405),(95,7261384920476589642823214429437990),(98,9187320822455069933703),(99,6936818041063652671602),(100,37783175096033157212422223),(101,1612345298024603689),(103,1135039063197024304),(104,34155991682700714220847121),(106,1135039054674198608),(109,1139543208486658103),(112,8892366589653826519154),(113,75263786713786475701526642),(116,8855301948774091194429),(117,139104932823154),(118,968389380820852888),(119,1035946125889773774),(123,1017931725836279922),(124,16175046856),(125,8080637788417044865139),(126,38219726974010530988336725153693499439),(127,1824007880823758854),(128,842266599142613106),(129,1139547610761625714),(130,128657490829387),(131,7505070978810781986962331767668786),(137,623994323982949520452337795132),(138,126451555590243),(139,70730646814484620961644594),(140,69520835506133846053937167),(141,100617193595030),(142,626472923849592648565219623026),(144,1187868),(146,131954281414712),(147,9335174026260062372021),(148,8634112156672665083962),(149,136352328237113),(150,50583642456090),(158,222104838832168),(166,13208413748962376736809),(169,9187347846801613226030),(171,6125540257300004097690147737665578),(172,100616656707630),(173,788223404620783751),(174,35737282355225),(175,13873068562588793446456),(177,1117024661869609104),(178,8634112154473641828406),(179,11806425149670160793647),(180,37480722275687667310362664),(181,41874576557865098696580131602163679366),(184,111834272426527463511351346),(187,111834272426527470155358258),(189,1139513521807401075),(190,9334894774494520754291),(191,1139528917520367730),(192,1139547611097047154),(193,76473192036149335736828076),(194,5132046387552089907998960790126707),(196,97863179329587),(197,1499200),(200,6936818045460558168178),(204,13355924648406880313355),(205,17531343052985563827470346),(209,11806479223652350386231),(210,91277847448039477437923375),(211,9150666053128802877545),(214,131951059542065),(215,886437612163876186140134916160),(217,139104932602037),(224,120410953375858),(225,842273745968218226),(226,100617462112370),(231,131954281414705),(232,102816485367922),(233,986406525491798130),(239,9335169526510470668403),(240,134155586912370),(243,120410953146515),(245,1135009371148263485),(251,66801232157986431163744398),(253,139102919475354),(257,1117027411990839411),(262,842271545871089778),(265,15705333875),(266,14228791441),(267,12618036865563303231567),(268,9335169523759611019379),(269,71031291772857637833588850),(270,1139543209829310519),(272,66524816007216),(273,175926222979120),(274,111830250518345513156714546),(277,990912328303599755),(278,819754100241612915),(279,869297544567799922),(280,8634112159971199967296),(282,17833685210871661313736710),(284,8080637785666051260531),(285,2515303550009019421672902249234470),(291,1053963273782313099),(292,34456636623030742931537938),(294,981901281160478835),(295,1693419988130267192),(297,102816619585650),(298,100617327632498),(299,102816350888050),(301,118211795902578),(302,120410819158130),(303,981902380672106611),(307,1116998272919207993),(309,11142887365099632590862),(310,7707625170669437038695704552898632),(311,1072091135083769661873400815641),(312,120410684416114),(313,118211661160562),(314,64987585052536518210691208),(316,104580717454789898616406075),(317,134704335839346),(318,72544293987523164351414387),(319,1080969473349263407),(320,7464223873909382567510261274902572),(328,7708211984171665776226566818062434),(329,891425033308082321392344514600),(330,1657386792527921232),(331,136349643120727),(344,1441187618846318617),(346,69520134534379144305754226),(347,626472622282310626644432740504),(350,4612231017211802509372),(351,36269877760486248263516184),(352,6774919088359793276237139554197518),(354,102816619323506),(355,108208011521560239305146455),(356,7261682063565781206096727329161263),(359,1445724207648178236),(361,136901345615986),(362,12322906976431257542670),(364,1711436585662906428),(365,117659959230487),(367,136905641074802),(368,175926223011896),(371,37783396492986988307603485),(374,940939013525403961419945697309),(375,1657386792259289136),(380,1859630),(391,7785363769252576936051),(393,1085493968799195250),(395,139104932913266),(399,886401642377635721902182555727),(401,8855473096552094556231),(402,136905372401833),(410,1441218405574606903),(411,986406529451376754),(413,9150449851754151903256),(414,1139547607875928178),(416,175926223011888),(418,1135044010866016371),(419,1017928977057505394),(420,9298276030116244635762),(421,30790016974870),(422,1139547610761887858),(423,842273746773524594),(424,13577366650333239771216),(426,113262650056719),(429,1139542662825287794),(432,1058466873409724530),(433,896306371617738378730550288463),(435,136349642924089),(440,7932924208295196278922),(441,120410953326706),(442,9335169523761758765171),(443,981902930495455347),(444,413),(445,62126769537071),(447,9335110950026084720754),(448,91280983714334314741415950),(449,14429577351),(452,66528238829624),(456,136351656190012),(457,416),(460,428),(461,9150553435097082110009),(464,424),(466,32438948806682),(467,1121528264047370354),(468,124259646742642),(469,11878801464),(472,7896026202250874249295),(473,4362534960),(474,124259109585010),(477,9335174026812032729202),(478,139104932405362),(480,1017933926738837618),(482,940939013525403965817992208413),(483,198465338834984),(485,131957302050988),(487,14832345212),(488,1135044009322422387),(489,981902930294153331),(490,7600923335263932358715),(491,131954281414716),(493,9003029041347177382002),(494,118207566995527),(496,1504246261309063238),(497,1504246261309063182),(498,136901480063090),(499,69520134538887693346340978),(500,4243215057748501389391),(501,481918149437284378),(502,68312389450507019835555954),(503,1121499123901980838),(507,103371644061222677013782550),(508,569508639874179046496250413171),(509,1017933926738862194),(510,116562259992721),(512,6863013045421294633075),(515,563012631691485213),(516,130304208887976),(518,9335174021861613166706),(520,8892393620596902437009),(524,1121520564580032626),(525,6899902034917157068915),(526,1135044010866090099),(528,134705007009907),(529,517972787932479526),(530,846853145309220564801958363154),(532,6936818041062712983666),(533,63779392733266),(535,1139547610090455154),(537,134152365400178),(538,120410952753266),(539,69521278363136448215449715),(541,579422134970316159343226077299),(542,1099002568590942322),(543,9335169526508390031475),(544,68723839295544),(545,842274297670066290),(546,921139219441970303187357696050),(547,1099002566443196530),(552,846779546565165170),(553,106110992719927),(555,76171477238698530349047922),(556,842274297670320242),(557,1540278906820018198),(558,1540279456911474710),(559,1558295504352788506),(560,68723839205405),(561,626472622134709627167352127603),(565,1121511768487010418),(567,32989308665882),(568,120410952876146),(569,517973337956999210),(571,1035949424760234190),(575,481918149437308975),(576,4362567728),(577,1139547609687883890),(578,139104932528242),(579,1139534962821079154),(580,9335174026812368273522),(581,8523364138790316728434),(583,623997044287575753677247668339),(586,68723839295536),(589,990912320115400731),(593,14020088512500382474269),(599,139103053766856),(601,1139540462795194525),(602,26391433527334),(603,109417084915129649931706447),(604,463901001410535438),(605,6936818044912748806259),(607,517946946456313882),(608,508963937799495697),(609,1139543209829310579),(610,7505115550093174195750185911320626),(611,14020088505352482938909),(615,61479310120983581885907971940762877992),(616,562985691509047338),(617,35737886384145),(618,13577312604387052888081),(620,2398346971951317467174),(621,968388832742522994),(626,569518312461471699435135221875),(631,124255217016946),(632,463901001343385614),(633,8338896710697806643314),(634,13577312604387119996975),(635,563012083009781840),(637,851280397144834163),(642,517964540790104090),(643,563016481593065532),(644,842273747041992818),(645,626468390119487666072776704115),(646,842274846687944858),(648,76473745587107379573063794),(650,1139547610090717298),(651,139104932921458),(654,1103481976277581939),(656,1441187618846343197),(657,463919145969901590),(659,4612194984014454849553),(661,58830449360938),(664,846779546565034098),(666,486447589735653418),(669,130305953980587),(670,28455182449),(671,1121499123834757255),(674,132503701987442),(676,104580717454789895864901658),(677,118211393020039),(678,3948067152569081397327),(679,9187460449436949430387),(680,76473745618639723655815282),(681,13577884581332616077360),(683,8080624247379177029746),(685,6899902032168378056819),(686,136905372393641),(687,563013732679901276),(688,8634112159971267207218),(689,72544183090809514660061227),(690,563012083009585200),(703,63779392602162),(705,1121520566325100658),(706,1139547607003398258),(707,62126769537041),(708,4362567736),(709,4169450593402942357552),(710,4243233054552609906714),(711,950359589014364275),(712,563012080190840879),(713,9150449851753615007760),(715,72543592907666668718784627),(716,7342801794834034060705374474338346),(717,381),(718,139104932995265),(719,4612167953620597448730),(721,35738154885145),(722,16980336848),(723,70730241089747271422132338),(728,13872514559911175979064),(730,109416420787241579843117103),(731,108203325485551235583762470),(732,7261682063566002567025611843829807),(733,990463861641951598581708652594),(734,9335174018558178369584),(735,343),(736,134155586125907),(739,995413728974577778),(740,544997681681326127),(741,1121514516997619865),(743,359),(744,136352328237116),(745,9187564045973415370897),(746,297140974715081595626671513649),(747,162181455118376),(750,886434588446978270551398080559),(756,544997684231733304),(759,131957099831405),(766,1134969235685638192),(793,1441220604597854264),(795,12885360688),(796,544997684231667760),(797,213856219643910),(799,213308745809960),(800,224853617901608),(801,222652312666118),(805,96723363809152957745594416),(806,1121530463741853896),(808,3547451),(810,11142297321521979711530),(812,216057524879400),(813,3514649),(817,220455571390504),(818,11806479219254303776797),(820,179773641162792),(822,1666466566462398514),(823,164380478373928),(824,164378196393990),(828,8855486620552029077654),(831,3186995),(832,869297544769192109),(833,117657945956491),(835,136355885244595),(841,3547447),(842,128650578813027),(847,6369300608055669179713394143805487),(866,3481935),(867,3514703),(869,37783396483980339681173563),(870,3187027),(871,563013732679901244),(873,3449175),(874,3514711),(875,8634062628076712738963),(876,13356005721448725102666),(877,13960323275),(880,3514715),(881,8634062628076712550547),(885,12322906976431257542726),(887,986391134678147211),(888,3449191),(889,14228791503),(892,1932092074401251350),(895,111225787599529898595065903),(896,9298023770806375309376),(902,1441214007528095791),(905,1139540460647653546),(907,139104395559032),(908,9150639008432972570679),(909,3449203),(918,9150638968851158327395),(923,7627097208897392872371151748735037),(931,9187577553474702426318),(932,9187577559522016379086),(933,1139543211574485203),(948,35738087718941),(954,869297543829495962),(957,105565331071033),(967,62126769504303),(972,34456525915544702910005271),(992,9335174029561348718773),(993,1914056233065988110),(996,74960522101592658541912216),(1012,106108174065679),(1017,119857236893723),(1038,121510397894811),(1041,117660697673751),(1066,8633923006042299809964),(1070,103366643605651),(1071,3547457),(1072,8117553796211801292946),(1073,3449209),(1077,13872496542763753201752),(1078,1035946125755531464),(1079,6899915547366716153995),(1080,131945757900847),(1083,3408064),(1086,3481959),(1087,11142342363015744405542),(1088,100615582834826),(1093,37783101309046965024546833),(1098,1441214007528063023),(1101,12322933991431280402446),(1102,136904768413849),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1117,16174973137),(1122,3449143),(1126,3416379),(1130,121510733422799),(1131,16980353224),(1132,3481903),(1137,8486326530506415587462),(1141,3547439),(1144,3416445),(1146,1121496924475826326),(1147,1139516821147631770),(1148,103366643826827),(1149,842269349062525062),(1154,3416411),(1165,8486340029205837258813),(1166,13208413754460270542886),(1169,3481969),(1180,8486484158686758821927),(1186,102816753819802),(1191,8633918497494601515146),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,138555109056627),(1196,3416435),(1197,11142315338119445266446),(1200,13651153631026661179442),(1206,13208332681418425950255),(1209,11806461178466844139537),(1215,990912328639144083),(1216,3481963),(1220,3416427),(1226,11437765008663691845682),(1230,16175038671),(1231,1139544860908855483),(1234,14020088508102268911676),(1236,118211393167510),(1237,14832853192),(1240,7084252354570109820987),(1241,118211594215559),(1255,1135043461982617789),(1261,869297544030929050),(1266,11806479192865622056977),(1269,139104597270716),(1270,16712106153),(1274,851278746333962378),(1278,1053958323832209555),(1279,8634067138824709456076),(1280,1441220604597829661),(1282,131955691208861),(1292,1802321),(1297,783710457399689350),(1298,14430126215),(1300,139104932995253),(1302,1035946125889749192),(1305,8486331036855090659496),(1307,1941709),(1312,116010826260627),(1316,1035942827086372998),(1321,1080992019110232231),(1324,986403780672577675),(1329,132503232192657),(1332,98416425255046),(1334,11806425149669825175577),(1339,9335151511563212128460),(1344,36574175471422335386845231),(1346,1139540462862344379),(1358,1139544860908806301),(1360,1666466560019808338),(1363,118211594117258),(1373,37480832969660159670714408),(1383,14429634631),(1389,1139516821147566234),(1401,132504036917312),(1404,1058452027854921882),(1414,136905573474455),(1420,136901614207129),(1426,75264192600716640523985070),(1439,136904768413865),(1440,136904701305001),(1447,130306826453197),(1450,1441220608355999797),(1454,1139547611030405333),(1455,113809252556943),(1456,9187564044322335940742),(1458,136905573933257),(1459,13651153627726985224245),(1463,747805852612901954708832616486),(1464,1139516821147631786),(1471,8486466157489234174016),(1485,106115490054193),(1489,6863017558368784269427),(1491,32038674276311596202786826),(1499,1747432393037717551),(1502,1819489987075645487),(1503,102816485294234),(1505,120960977551507),(1513,103366643761299),(1515,1695790),(1516,126457662332999),(1517,761937),(1521,124258908258418),(1522,136904768422005),(1527,1950085030084952078),(1530,9298023808193931911324),(1535,6125438744705404038538038238920710),(1544,31131758528153741401669642),(1550,11437499272096421175334),(1551,12766200854575686836250),(1557,109412029908202684592807978),(1573,113259361722383),(1575,13577312602188029632529),(1584,1441290432109838392),(1594,995415378779332754),(1599,8634062630277010899082),(1600,968374537145409671),(1603,1974499),(1606,9335151511563211866284),(1609,117655865073689),(1611,968389380820631698),(1612,6494042137350181625991),(1614,13577348635934797389872),(1621,1974318),(1623,1139547610761617589),(1625,9335174003719671251113),(1626,16175038676),(1629,139104932995244),(1635,13355929156955920621615),(1641,134704335896755),(1649,1049465171444646094),(1652,9298212923639857995875),(1654,76473561092630749182853276),(1656,132505177284623),(1657,1121514518809747640),(1666,13208386729564038815782),(1670,108202698242195238399959087),(1672,9298194954321929101383),(1674,101167351849095),(1675,1581072),(1676,106110456045647),(1677,9298276032309361516649),(1697,1139540462795235515),(1700,968375087236792473),(1705,139104060399804),(1708,842273747646120104),(1715,9150404784419448447030),(1717,1121502422705234089),(1727,1058466323049701515),(1732,6899911046515666509959),(1733,10403111055),(1735,85770296336475),(1742,118209782145048),(1744,131951059410991),(1745,120410617364555),(1756,1892458),(1757,11437499272096421175318),(1758,1139513522210095258),(1779,118211594313875),(1784,139100906021032),(1797,13872496542763753201720),(1799,891425031574052344718489354278),(1800,6774938895399978805198602399047727),(1805,950361788171845811),(1811,9335174029561348661427),(1813,13429788193594314154028),(1815,33798608172834084745915700856586253414964740284426),(1819,7261399777570449922909246547361830),(1820,103916131229862),(1826,11142189240628413808657),(1828,134154512908402),(1829,76169411027718040785748122),(1831,108202661326189092844003375),(1833,136902688047273),(1847,139104933027954),(1856,119857237680263),(1867,936862535504150543),(1868,108203104088588605979025455),(1871,111834936590322284357967927),(1873,9335151511563211907253),(1875,15975961310911032246286),(1884,139104932520117),(1895,1892398),(1896,106114953125934),(1899,1925166),(1905,1892430),(1911,842273747645841542),(1912,1974350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c07e83ab15e5 0x13f420885a10ad6 0x2744318071049e 0x15b43d385c3003e) (w 0x113c45d88d70ad2 0xc1408186290c4a 0x87406d855900c6 0x40c10e82830256)) (q (w 0x1564031830501b6 0xa240098286803f 0x18e2b880368027 0xfb41e080ab08e1) (w 0x24e37c839880e3 0x1f8a06dc41f0afd 0x44c40340fd866a 0x7ac4d88808823f))) (q (q (w 0x64e2cd89a482ab 0xa520d0c54308e5 0x2b45af41cb87e6 0x12e433280b48423) (w 0x1e343df87b90f6a 0x12ac25682111b42 0x2d624c87a700da 0x244408019052d)) (q (w 0x84409786828423 0x1da4369878d08ba 0x3043d381ff013a 0xcc3d680ad082e) (w 0x8763ab87ab0f62 0x87e3dc81cf0bf9 0xf6401280fb04bd 0x8a42bc821c8453)))) (q (q (q (w 0x8764408135015a 0x1a0c10885bf08b9 0x2b420b80c1043a 0xa41e742118f62) (w 0x4b4352873b0fe6 0x105c264849f06f2 0x12f43f9421d8f66 0x127c365812d0f7e)) (q (w 0x17a423c84c90f66 0x3e465a412d8f72 0x1ef41b3812c81f3 0x942ab87ab043a) (w 0xcc3d6841707b2 0x15d43da8d9d01ae 0x8442a5856b0de6 0xfc46c580b4825b))) (q (q (w 0xde41d786a50af2 0x15d42b5812d06ee 0x152c00484650de6 0xd9a05ac0ad0422) (w 0x18da096c2a10c0a 0x10140e7812d0066 0x1134225899d0992 0x35c01987ad016a)) (q (w 0xff41f840b58422 0x1e3c3f2407b80f6 0x7dc264412d8fe2 0x7dc1f9863883ef) (w 0x4d43d387b91b42 0x1ef43da85790ad6 0x39400d80230112 0x8462ba80b5015a))))) (q (q (q (q (w 0x7dc379844d1619 0x6c01180890422 0x8e05a80ad01ca 0x3960aa81eb0fc9) (w 0x58a0aac1cd0129 0xd642ba864d026e 0x10e422680b50112 0x4d42b580ad0046)) (q (w 0x1efa011c0b50112 0x368425c41cd8abe 0x1b40408b5f0f4e 0x109c37981f68103) (w 0xfc436d83b883d7 0x368431c87bc83ef 0x15d432687b50f72 0x10143798403089a))) (q (q (w 0x7ac0fb83f307fe 0x288c06e41eb8f4e 0x2b42bc81eb0036 0x15c40118465016a) (w 0x15ac09a81628037 0x6c00180dd026e 0x33a0f5c0ad016a 0x33e2b8856b0b4a)) (q (w 0x33c12680e30091 0x112c13f860909fa 0x13242b5813501e2 0xc06e81370f4e) (w 0x7ac05680b50036 0x96c078854e819f 0x7ac06786f3084e 0x6c00180dd0046)))) (q (q (q (w 0x6e2bc80ad016a 0xda011c2a10531 0x4645f740cf849a 0x1752071c4b50176) (w 0x64c2c484810892 0x73c1a040f18d9e 0x36241f741198f5a 0x2e9a0c9c1430586)) (q (w 0x13e41a741cf8372 0x3160c980c483d7 0x3aa0c9c2150991 0x48c22841f7806e) (w 0x83e1078c988247 0x84627383dd0b5d 0x8762138477092d 0x44624c8bc30221))) (q (q (w 0x1102114c3ad066d 0xaa4111425f8556 0x7e455d42238412 0x99a0dec1bd0402) (w 0x1d431d4289826a 0x14ec1ba407580ee 0x8cc2e180a280ef 0x200c0748588852b)) (q (w 0xb840b988a281d3 0x5ce42f86510682 0x49a091c1230a11 0x33c63a41278666) (w 0xb0e0198822819f 0x1f2208ec0330239 0xc9c0c2432f8066 0x38620180e0830b)))))) (q (q (q (q (q (w 0x33b434f80e506f5 0x238c1198cd3038a 0xe4c46685750ae2 0xf6401280030f72) (w 0xcc084848d016a 0x2d62b585790f4e 0x1eac3df81ff0929 0x21c43d341c58eae)) (q (w 0x1fc199c56b0af2 0x1264255818b095a 0x11bc3d5407f875e 0x3d401984ab01ca) (w 0x94003810910c2 0x135c5f1823307b2 0x1fc05a85710aea 0xcc072833280ff))) (q (q (w 0x159205ac0330f5a 0x6c1fc418b87e6 0xebc0038003093a 0x15e42ba810900fe) (w 0x26a44d540b5816a 0x126452c801b0213 0x2d407d810f075e 0x12ac24c40b580fe)) (q (w 0x3ee05a83af021e 0x15d4003800307f1 0x1fc07d84930036 0x15e405a84ab075e) (w 0x1efc332878c80ff 0x2ec42f864b0f5a 0x9fc24c84ab095a 0x15e43d383af0ad6)))) (q (q (q (w 0x1fbc0d18840816b 0x3ee42187db1002 0xd7c0d1c2db0125 0x4241f881370f62) (w 0x126420b801b11aa 0x2d403f83af093a 0xebc4d58498816b 0x1ec1b782388213)) (q (w 0xebc003810906b2 0x4d40d14109816a 0xd7c03f87b1082e 0x127412e807b066e) (w 0x1ee1d780b50212 0x15ac3d480810f69 0x1ec2ba807f000e 0xdac006842480f7))) (q (q (w 0x1ec431f82350d9a 0x8f40dd86d503fa 0x13c425a807104ca 0x16341d283eb0732) (w 0x1eac3dc819502a2 0x11ec3d487b70f6a 0xfc2b8856b09ae 0x3d42bc87a700fe)) (q (w 0x1ee2ba807b021e 0x247203fc0f700e1 0x173c6824081959e 0x110c0c8829a816b) (w 0xae431f410984a6 0x2d5424083b30632 0x1ee20c8c3790d4a 0x68e3d5805980b2))))) (q (q (q (q (w 0x17020ddc3f70f61 0x7f643582170b86 0x19e20ccc39d0331 0x2f8a10bc517077a) (w 0x8ec239423583a2 0x9fe06b836684cb 0x141a042cc870109 0xb9c3c6429b9b1e)) (q (w 0x24604887b885cf 0x1e9a058c0b10499 0x6c23341f183e2 0xc02199c9a906de) (w 0xd640334337845a 0x442114067811a 0x67c3d3400f801e 0x4c426a87568023))) (q (q (w 0xa341198188811b 0x55a0c4c1511c9e 0x9742c141578612 0x1ebc1f487b2833f) (w 0x1b6219cc7b10f6a 0x2edc0c8434f87be 0x1edc20f80c88323 0x1ec434a87b30f7e)) (q (w 0xd7618680f08193 0xd04170820b0b25 0x8cc20b8be28683 0x4e2eb801286d7) (w 0x78a0b9c1f502e5 0x14821b7c1e50ac6 0x5cc24a43878576 0x82400941738176)))) (q (q (q (w 0x4e19a8309060e 0x11a418781470101 0x8261218c108103 0x4a121c66906d9) (w 0x8fc11082ad0b92 0xde435288350fb2 0x14aa009c09d118a 0x1114172852f1c56)) (q (w 0xc2432087070e4e 0xb9604e871b060e 0xb940ba816f0169 0x5be26685890766) (w 0x327417781bf02d1 0x13fc15982b90686 0x13242a081ca82d3 0x248c70585c30c46))) (q (q (w 0xb8435486ab10c6 0xb3c17041bf89fe 0x1cdc31341cb8a82 0x29da167c3050c52) (w 0x12ac1b042ef879a 0x1f603e87a686db 0x170c1b0849f05b1 0x8cc1e08e4909ae)) (q (w 0x70446688f105d6 0x6ba114c22901ea 0x39bc3a441af8462 0x39bc3a342d98382) (w 0x134441d42eb8382 0xe7620b8aa086c3 0x188a1d1ca2d0c9a 0x170c20b8a77169e))))))) (q (q (q (q (q (q (w 0x3721d2c5ab0b5e 0x376236846704e6 0x19e0e0837300cd 0x89216fc2df0c09) (w 0x8963da85b5099a 0x13340a8823b12d9 0x27437887b50b6a 0x8940ca83931312)) (q (w 0x27438d823f08fe 0x1e9a112c3931312 0x386c28a423b8982 0x368c2954373885e) (w 0x27438d85af082e 0x8961128caa8757 0x8ea1d7c1951955 0x345c2b887af0ae6))) (q (q (w 0x1ef43dc87b509fe 0x36ec06082108477 0x2ec3498695047e 0x84604e871b0de2) (w 0x13cc13982590145 0x170c3d88211009e 0xabc2f4815f052e 0xde439581370ee6)) (q (w 0x1ef427f823b09ae 0xcc3d587b90f6a 0xeb403d8110809f 0x368462584b88223) (w 0x44411dced70423 0x1ed409c84ab0266 0x176199805c8223 0x1ec419e803d0a09)))) (q (q (q (w 0xf402e823a807b 0x4443d981330fe6 0x1eac3da81390726 0x1a5411f83a48223) (w 0xcc255812706e6 0x1fcc01e41278f56 0x1eac1c9813300ba 0x1c6c3da81270f66)) (q (w 0xf608884d7013a 0x119c19e80ad0b2d 0x1bac3d8835f08da 0xf43d783f50a9a) (w 0x4e43ab81270f66 0x135c3dc87b50f6e 0x27438d83990d8e 0x24201ec04f0222))) (q (q (w 0xde439587bd08a6 0x17a41148c92809f 0x1dcc3c682af0622 0xe4c3d581370266) (w 0x343476b405d8f6a 0x1ed43de84ff0f62 0x132056c7af0f72 0x2b403881c10996)) (q (w 0x1ef4019804f00ba 0x1ed43df853d10fa 0x4cc173404d8f72 0x13e3de87bf0f56) (w 0x1efc09984070f19 0x1343d9804f0f66 0x3a7a026c03d0f56 0x1c6c3d587b50d2a))))) (q (q (q (q (w 0xabc015404f813a 0x1dcc16d8297040e 0x129409c81370eae 0x4cc3c684c70946) (w 0x1efc3de85ef193a 0x196c3d587b90f6a 0xde439d870b0732 0xcc02780710f62)) (q (w 0xbb402f402b89ae 0x1eac3df87b70f66 0x2ec32883990dc2 0xae01583790e76) (w 0x1ebc27f8d1901a9 0x1ee43da87bd0f6e 0xf4026802a809f 0x4e42b8823a8057))) (q (q (w 0x126c2d7404d8f6a 0x1a5411f84bf0db2 0xe4c4c4809d0e36 0x127c2e180b90f6e) (w 0xc4426387b30d9e 0x17bc099878d05da 0x1ee43da87bf0f6e 0x1b8426b80330f56)) (q (w 0x1cec05d86510732 0xf4015804d06f2 0x1edc11287aa8057 0x117c1b58994807b) (w 0x1ecc08287f30ada 0xec4157803d00e2 0x1ebc09b81330ee6 0x2ec37086930ad6)))) (q (q (q (w 0x1eac3da87bd0732 0xac2b384d70066 0x8fc1d782e8807b 0xc4405d86510f6e) (w 0x1363df87ab0f1a 0x2f6404981890f4d 0x1c43d882db0ada 0x1ecc2b587af009a)) (q (w 0x1cec378878d05da 0x4cc37086930ca2 0x2ec1bc809d026e 0x1ed43df87b70732) (w 0x135c2ce80330f56 0xae015803d0ace 0x312c135403d8ade 0x15d42bb87a71b42))) (q (q (w 0xf409c80bb11d6 0x6ac3d3403d8056 0x1760b087a6809b 0x1e9a02fc1d50361) (w 0x7bc3d340718352 0x1e603c87a6815b 0x1e9a05cc1d50af5 0x7a43d3411183da)) (q (w 0x5860ea89fc824f 0x238a0d4c1d507cd 0x106c3d341ab83aa 0x56e0ad87a68363) (w 0x1e9a0f4c4330f4d 0x35ac3d341ed9902 0x81e0ea8b6083df 0xad2112c1d51465)))))) (q (q (q (q (q (w 0x31c3d3422983aa 0x8ee0ea894e818f 0x1e9a12cc3710f4d 0x75442a416b82d6) (w 0x9ce0ea86d684d7 0x1e9a157c86f0f4d 0x75401642b58dde 0x86e10d87a6805b)) (q (w 0x6120bdc17b0f4d 0x7540c1418583aa 0xb9e0ea83808307 0x1e9a174c8fb0f4d) (w 0x83c3d342ed8852 0x7560ea8b24841f 0x1ea401585690079 0x11043df402b8066))) (q (q (w 0xc461858120807b 0xcf63d68589024a 0x1eac141812b0ace 0x6b4068436b8056) (w 0xc2c3c681310eae 0x12ac3dc84ff037e 0x18143368ce281a3 0xbac01b41ad8c12)) (q (w 0x3345ff42eb81d6 0x14e0a8828d00a6 0x12e432a8041039d 0x14c26740cd8fda) (w 0x9a4066823f0612 0x8041bd82230f1e 0x1a4c47583790d4a 0x14e04e871b0176)))) (q (q (q (w 0x6e40ce80990ce1 0xa1c1458041001a 0x54425c8655183a 0xc1c0a484ce801b) (w 0x1fb411f8309183a 0x361008167001a 0x1063c6812f0ee5 0xa843d885710359)) (q (w 0x17cc292878f00a6 0xdac04e871b0c1a 0x1eac11f87ad0f72 0x177204cced70056) (w 0x12f427e80e90f1e 0x121407585170542 0x1bc404c83bb0996 0xa0c0158ed7013a))) (q (q (w 0x13f45f2409986d6 0xd7c20b84eb0afe 0xa34060846d08d2 0x27437880bb0d26) (w 0x3a601587ac819b 0x3343d8414980b2 0x20ec0298151019b 0x17cc3c785910542)) (q (w 0x5243d54167847e 0x2662b380991dae 0x2620a4c1510519 0xd7c04940998ade) (w 0x6b61388be2833b 0xe9408a80990f6d 0x26404e871b0956 0x1dca0e7c7ab047e))))) (q (q (q (q (w 0xf5a12fc7bf04be 0xac097813501ca 0x1eac0e780e904be 0x1efc186811881cb) (w 0xac095833c8233 0x8fc0bb41cf8506 0x73c3a3809d0e36 0x16bc2d584170b86)) (q (w 0x1c6c11f87b7022a 0x3943d58bd7013a 0xd8c40040e58132 0x202440187f90ffa) (w 0x1bc3b741158ffe 0x16ea037c83b1032 0x73e4aa86630482 0xdbc43f81b9001e))) (q (q (w 0x13fc281870d0546 0x1f943f8812d02a2 0x1fb409482c90fde 0xde435282830056) (w 0x1c6c37880bb11d6 0x4b60728099013a 0x16e40d28581198d 0x1ffc40188010462)) (q (w 0xa8406642318506 0x20cc006805302a2 0x1a4c1bc86a5107a 0x4b4118871b047e) (w 0x1bc41c9898901ca 0x26405d88eb013a 0x172442085f30056 0x3940968231107a)))) (q (q (q (w 0x27437883931312 0xac04c80bb11d6 0x6941a18c1c801b 0x14e11f847f02a2) (w 0x150407f84b31271 0x21fc140813d029e 0x246c100878f0446 0xc2402988350026)) (q (w 0x163423f8305060e 0x8fc118800d032a 0x1a94141802b025a 0x1a4c47583790e16) (w 0x262404e86f10176 0x183407280990726 0xac11887e4801b 0x27437880bb11d6))) (q (q (w 0x39404c83931312 0x1b41f887e68027 0xd7c1ca83df07e6 0x25b436c86ff06de) (w 0x1fbc3f887f702a2 0xde438587ed0252 0x27437880bb11d6 0x39404c83931312)) (q (w 0x3ea066c00d0026 0xa0c015883d02ce 0x39404c83790d4a 0x3ee066800d0026) (w 0x8fc0ca805306c1 0x4c00680cd01f6 0x2ec475869301ca 0xc2c020400d9d9e)))))))) (q (q (q (q (q (q (q (w 0xde4352837b14da 0x4e07487ab0f72 0xc64140400d801a 0x389c1b940418a86) (w 0x3404c8283085e 0xc64385828080a7 0x1e3c1bd83790546 0xf8a066c5c90402)) (q (w 0x135403983f50a52 0xc441c840739c8a 0x3a43d5802b02c6 0x3b3c26b40e58506) (w 0x14e04c80e500a6 0x1efc3dc835d0f6d 0x14c07285f301f7 0x26400687ab01d2))) (q (q (w 0xa54367400d8026 0x77c3a589fe8027 0x32ac00640538956 0x1484090875681cb) (w 0x1ef41bc86a512e6 0xac14187ab0256 0x256a07fc0e501d2 0x2edc11e828500ea)) (q (w 0x2ec475848108fe 0xf1c28740758546 0x4b616c81f68253 0x3fc006801f1975) (w 0x7e00f871681ff 0x45e4038701022d 0xa2c18a81f90f31 0x1a9417083b3050e)))) (q (q (q (w 0x4f605d869306f2 0x1eba07fc0ff0f7d 0x3942b587b700ea 0x3fc319830d001a) (w 0x1eac04c83790d4a 0x6c10b400d81d2 0x1da4032836680eb 0x1eac3d682010f1e)) (q (w 0x1965eb802b0f72 0x19204cc1350ead 0xc1c0ab40658ad6 0x2ec1bd878f11d6) (w 0x3fe26e80e58402 0x1e320a7c00d0f51 0x16d418585410966 0xdec4c483050f56))) (q (q (w 0x2f5c2b8802b10ee 0x3a40d180e90f72 0xe7c717415797ae 0x9a4184814b12b2) (w 0x120425a88770a56 0x1edc10081950766 0x1ee43da86950f66 0xac30680e90f56)) (q (w 0x2f5c2b880650be6 0x9a4020414b82ae 0x55e63a80ea8083 0x2412a8271014d) (w 0x193200cc01900f6 0x14541ed801b1352 0x15d4737835b09ae 0x52c02c40198032))))) (q (q (q (q (w 0xac3d6800d01fe 0x15c43db81950f72 0x16200dc7ab17ae 0x1eac3d6801b0032) (w 0x15c40a780650056 0x5ca00cc56b17ae 0xccc024401b861a 0x144c0ea40498992)) (q (w 0x1960a38ba280b3 0x1ec40a381e70801 0x3b5c3db831f016a 0x1ed43de84ff0f5e) (w 0x53c1d0887d0f72 0x4d414b40a78032 0x2043d88339016b 0x53c1d0887d014e))) (q (q (w 0x1ef427f8c4f0eae 0x1ed41bc870b0f5e 0xac3d687b90032 0x162425582ce8103) (w 0x1ec46ce82bb0122 0x1ef476b87b7063e 0x1c2c3dc87af0f5a 0xac3da83790e56)) (q (w 0x640a783a110fa 0xe1c09040a78102 0x30405381bb1b3a 0x1b5462787570102) (w 0xe6427f86a50e16 0x1eb43d787b906f2 0x643da87bd0f56 0x1eba040c14f0056)))) (q (q (q (w 0xa43df40a78032 0x103c264849f0956 0x217c3db84cd0746 0x1c6c1bc873b0176) (w 0xe7453b4029813a 0xd5c26483d101de 0x3fe04e871b0746 0x3fc090c4ab0231)) (q (w 0x1eac01487b7099a 0xac05d885f01d2 0x1ed404080191dae 0x3b5c21187b68053) (w 0x11b4187835f028e 0x1eca07fc14f08d2 0x1eac3c687bf078a 0x165c67183448297))) (q (q (w 0x640a58131140a 0x12f413c87aa8297 0x93407784c9093e 0x3640a58ed716ba) (w 0x1cec32886e101fe 0x53c1bc80bb0732 0x1ed401480810032 0xa84290878c8053)) (q (w 0xd9427384fd0c12 0x4c43db84cd014e 0x2ec42f83a110fa 0xa8403240a79dae) (w 0x4945ec84231d72 0x217c01587b70232 0x1eac05380190176 0x3b5c01487b101d2)))))) (q (q (q (q (q (w 0xa63da8081029e 0xac3b083d50b0d 0x34401e40658032 0x1ef423880d706ce) (w 0x2d40fe403d8f5e 0xf43d882c70996 0x1cac36a8c4f0eae 0xe6427f892310fa)) (q (w 0x1eb43d783a106f2 0x53c01587bd0f56 0x47201ec0290032 0x4c43d580fb0956) (w 0x20607485f3029e 0x82c25685bd1031 0x1d84032881106ba 0xd32032c5f30032))) (q (q (w 0x1d5c26a80fb0a82 0x4841d089230be6 0x3a404087ab00ca 0xbe401580bb10be) (w 0xf6014803d1dae 0x1ed2032c05d0531 0x64a01ec7b9007a 0x1dca040c3a7006e)) (q (w 0x4c409a878d070e 0x217c01587ab0f5a 0x248c62787570176 0x1ebc3dc83a109fe) (w 0x6401587bd0f5a 0x1d5c44587b6814f 0x28643df80e90f56 0x6401b808101d6)))) (q (q (q (w 0x2d601e80291dae 0x1eaa068c35b0a21 0x34407485f301f6 0x29c76b84d7016a) (w 0x1ed43dc8029007a 0xb9c271889a8053 0x4c462587570aa6 0x8041bd830b0f1a)) (q (w 0x1eac3da87af0f72 0x248c46c86c501d2 0xa400c802b0742 0x36e201ececf0053) (w 0x1eb426e80e5032a 0xf4015800d0f56 0xa72014c7b90052 0xa201ec0d300ba))) (q (q (w 0xd9c26940a79956 0x1d5c3d680a7025e 0xa205ac02b0262 0x7fc04c40d18ad2) (w 0x1eac3d6830b0902 0xc2c2c483670056 0x1eac3d680b50f1a 0x162205ac02b014e)) (q (w 0xdc18940d986ce 0xc94016829c81cb 0x146420e402d859a 0x132443685c7097a) (w 0x2aea074c0290032 0xb941cb847f04c6 0x6540b780cb0a66 0x6d43db86950b6a))))) (q (q (q (q (w 0x15f43068cbb0ace 0x1eb43d585f30052 0x21dc4c487b50f5e 0x641d0887d0056) (w 0x1dcc6ce802c81f7 0x21b42098756805b 0x1a943df805113ca 0x1eac014837901f6)) (q (w 0x14600c802b0f5a 0x174c15085c30395 0xc3409d86090c02 0x21b4074808f028a) (w 0x38418983e50f7e 0x39c2ae8051025a 0xa400c80a7005a 0x1ea401587ad0f56))) (q (q (w 0x822016c0b5001a 0x1a5423f84230332 0x1dcc15885670f6e 0x27940fa8757026a) (w 0x3ec3df830d092a 0x1ebc3d687ab0052 0x1a943d88bd90f6a 0xb443b898906f2)) (q (w 0x29c05a80190056 0x23e0c08cba80a3 0x6540eb82b1017d 0x6c3b981f503f2) (w 0x7143df8135092a 0x21f40538051011e 0x2f641bc83a10d4a 0x1eb43da802d0f62)))) (q (q (q (w 0x64006802b0f56 0x3606880b50052 0x145200cc2b30379 0xb8c006401b82ae) (w 0xae28e8c8c8053 0xb641c81a1109d 0x210c0d387190b61 0xde439587db1082)) (q (w 0x29e0d087be80a3 0x44a016c02d108d 0x54a05ac2bd01fa 0x2fe00681b3064e) (w 0x31fa068c00d02fa 0x2efc18181b10b1e 0x133441d40e1801a 0x3ee125800c81d3))) (q (q (w 0x3207ec1d10019 0xcac00640ff8642 0x466194800c8227 0x32026c04d0019) (w 0x43c006411d841a 0x436086800c821f 0x32085c10b0019 0xbcc006412185ee)) (q (w 0x4b617d800c824b 0x320a5c2ff0019 0xbf4006414f8602 0x55e198800c82a7) (w 0x9120b3c3030019 0x94c006416f8052 0x46008800c82e7 0x32038c0710019))))))) (q (q (q (q (q (q (w 0x95c0064181864e 0x656128800c8327 0x320ccc2f10019 0xbd400641a1865a) (w 0x696340800c8347 0x320d3c9450019 0x23e400641b3868e 0x5860b0800c836b)) (q (w 0x320d4c1a90019 0x25fc00641bb95f2 0x406080800c837b 0x320e2c40d0019) (w 0x2a1400641cb97a6 0x75620c800c83a3 0x320d8c1b10019 0x276c00641e795b6))) (q (q (w 0x826657800c83fb 0x32106ccb30019 0x35fc00642179ab2 0x8f642e800c8463) (w 0x66a11fc4470019 0x1144006419b8052 0x92e22c800c848b 0x32128c02916dd)) (q (w 0x36f4006425388d6 0x95e5b8800c84ab 0x32114c2290019 0x8ac006425f88ae) (w 0x98e245800c8457 0x32138c2b70019 0x31c006405780ae 0x9e6725800c818f)))) (q (q (q (w 0x3211dc23b0019 0x12ec00642818a12 0xa564cf800c850b 0x3214cc6e30019) (w 0x1dd400642b18e26 0x9ae135800c856f 0x32163c5310019 0x1514006427384e6)) (q (w 0xabe157800c8593 0x3213ec27d0019 0xad40064025804a 0xb666f8800c856b) (w 0x32171c32f0019 0xfbc00642e58a7e 0x20e041800c85e3 0x32179c50d0019))) (q (q (w 0x70c00642f58aa2 0xbde2ad800c8387 0x3200ec01d0019 0x12c006417d82fa) (w 0x3de07b800c8097 0x3217dca9d0019 0x8bc0064087810e 0xbf647b800c845f)) (q (w 0x3210dc21b0019 0x8400642ff9a86 0x2e005800c8043 0x3201cc0390019) (w 0x614006417b82f6 0xa46148800c830b 0x32180cbbf0019 0x22c006430386fe))))) (q (q (q (q (w 0x60e0c1800c8117 0x32174c2e90019 0x7ac00642ed85da 0xc1e777800c83d7) (w 0x32062c0c50019 0xb1400641238246 0x426084800c858b 0x32184c3370019)) (q (w 0xa4124400d846a 0xa6014813c846b 0x4f6174811d0359 0x6b61e081210b4d) (w 0x39bc21781991919 0x1fc51280088493 0x26cc0f8407f8382 0x3b44087811d03a6))) (q (q (w 0x120a0e9c1c103ce 0x91a185c125091a 0x70403f85f10752 0x1eb203fc3fb087a) (w 0x1ee43df87b701e2 0xb2c0ac82f0848f 0xc3e24782f0861b 0x72402e801d03e1)) (q (w 0x359c2d4401d8012 0x20e20b2c1650fc6 0x33a441d43118e5a 0x4b2188c3110b8a) (w 0xcd43ee431f860a 0xc140a540b5816a 0x6644e781e88643 0x1ea411087ac83d3)))) (q (q (q (w 0x72c015812c864b 0x79c00880be8057 0x11a45ae80b0864f 0x4406282e88163) (w 0x32ac00882488653 0xee01d80f28493 0x3ce08c81a10289 0x31fa048c77b0121)) (q (w 0x46602682e90862 0x4640d0ced701c1 0x28dc1ba432b8362 0xb2196c4ab0a16) (w 0x13c08f8051066a 0xc1419681651956 0x10b4352871b02a6 0xde404e84170166))) (q (q (w 0x63402682e918fe 0x6845eb832b0362 0x1dc24c416597ae 0x2d408f40778956) (w 0xeac4b080e8816b 0x2d418281530466 0xde43528051005a 0x32ac027809d0e36)) (q (w 0x10ec20b842700ee 0xbdc0c6804d18fe 0x6c45eb8165000a 0x129c12e8496805b) (w 0x135c118821a80a3 0x7040fd8a250692 0x1c409e40b580a2 0x1a1c6558a7681d3)))))) (q (q (q (q (q (w 0x4f625581fb0456 0x32ac0b2cbd7009d 0x59c0808009027a 0xb476b84d701d2) (w 0x99c16d834a8343 0x6840b587a9025e 0x2409e8233016a 0x135c07481670202)) (q (w 0x68601682ed1dae 0x58c10dccab009d 0x2f5c65581a100f2 0x59c0808009027a) (w 0xb476b84d701d2 0xedc1e484c8827b 0x8ae25581a18932 0x9a118c9cf0145))) (q (q (w 0x22416d8187033a 0x9e3d8813706a6 0xd40b182150129 0x12b425489ab00d2) (w 0x9c00180510342 0x2b40938111018e 0x441158cab03d2 0x31fc20b80b500a2)) (q (w 0x2f5c76b813d0006 0xbbc24c4027805a 0xd62558cab0c46 0x4d403084750675) (w 0x1ec41cc81630daa 0xc1401a821b1956 0x1ef40b3814b0d0e 0xc63f8417004e)))) (q (q (q (w 0x2f5c05a8ed7027a 0x6642314027805a 0x1462cc8800805b 0x1861a0828905c1) (w 0x1ee43da80a70f6d 0x13ec035822c8113 0x1ebc61587b280d7 0x260404ac7b50f6e)) (q (w 0x3b5c0c68bd70742 0x592056c027014f 0x31e76b80ad03ce 0x1eb41bc86a500c1) (w 0x2b40a587b9060a 0x2892030ccab018e 0xbf413882ed04f6 0x4dc02680390302))) (q (q (w 0x2b6026806102ca 0xb3c09a80370761 0x1ee43d687af0b12 0x1ed43de81630ef6) (w 0x31e1bc872b0e16 0x1845eb80ad004e 0x4f619287bc815b 0x14d20b1c1990461)) (q (w 0x1efc3d787b30bde 0x2b45eb81658f6e 0x32ac026818d004e 0x31e0f380c6815b) (w 0x3b5c063804f0ba1 0x2f5c0a58305004e 0x9e6558061015a 0x18a4030ca3704f9))))) (q (q (q (q (w 0x32ac056c0890956 0x13401381a3031a 0x2f5c1d08981012a 0x1f72026c18d009a) (w 0x1f843ed87e3057a 0x13c04887bc818f 0xc140c085d08123 0x3b5c026817b0056)) (q (w 0x3b5c1bc872b0122 0x57a026ccab17ae 0x170c3dc87bd0ef6 0x61e0df87ac8123) (w 0x27aa027c039009d 0x2461bc872b0122 0x2443de877b18c1 0x6b405d885f009e))) (q (q (w 0x3b5c26b804d0346 0x9c087810b17ae 0xf040e9807e8123 0x2f5c027407f845e) (w 0x3b5c26b809100fe 0x2d3c4ff404f809a 0x27ac314827b00ff 0x12ac087810b13ea)) (q (w 0x1ee43bd8186833b 0x4b418287b50f7a 0x16220c3c4ab033a 0x1eb43df878d0636) (w 0x13c0c387bd0ef6 0x2f5c76b810b0122 0x13e6558027009a 0xd4a048c2310259)))) (q (q (q (w 0x57c150812b1da2 0x340f081250b86 0x41422f841717c6 0x32ac3dc87af0f66) (w 0xe6437084d7009a 0x3d402783790e56 0x365eb8ed7004e 0x222013cb7f035d)) (q (w 0x63400880bf1956 0x13e76b804d801a 0x3b5c0278bd701c1 0x1ed406487ae817f) (w 0x1ecc34a84b68193 0x26045eb87b50f5e 0x79c65581878742 0x13676b80bf009a))) (q (q (w 0xc8c68886cf0f6d 0x6b43d882c30126 0x28c2e18165082e 0x7bc182819917c6) (w 0x6340088071028a 0x3b5c6558bd7010e 0x11c4161408785f2 0x138414840bf8182)) (q (w 0x1ee468c80d5051a 0x1ea43db87af0f7e 0x1a4c39d89810f6a 0x32ac05d83790742) (w 0x2fc0b382331dae 0x137c37540bf97ae 0x1ee425b8d1901aa 0x1ed43db87af0f66))))))))) (q (q (q (q (q (q (q (q (w 0xe641d086c71302 0xc9c04380bf01ab 0x1346558ed717ae 0x1734137404d801a) (w 0x66c11b82a5063a 0x1b640ba81b7008e 0x1e3434a83510aca 0x1efc3dc87731a32)) (q (w 0x1ea43db87af0112 0x26045eb81370f6a 0x2ec1bc83a10e16 0x42c027800d01a2) (w 0x21e655804d1dae 0x21c76b80d1030d 0x13e655800d009e 0x21e217830b0a29))) (q (q (w 0x2fe060847105b5 0xe5c249849f04d9 0x24c1f08417072a 0x10d43d88bd90a46) (w 0x2468c84f70a02 0x1ebc3df87b90bde 0x1b1c39d87b50f6e 0x2fc2f9839906f2)) (q (w 0x13bc5eb8ed7026e 0x13417c8087021e 0x24e006804f1956 0x117c20b851501a9) (w 0x1b843d787b3020a 0x32ac5eb80f50732 0x3b5c049804d05f2 0x222026c00d009e)))) (q (q (q (w 0x3840c681a10956 0x32ac0d88ed717ae 0x6340d180ac809f 0x22049c04f1dae) (w 0x44c0a283d702b6 0x4340bd802b060a 0x1340278ed7021e 0x11c0cd40938126)) (q (w 0x118436c82a3040a 0x1e3434a82231402 0x2243d687b90f7e 0x24c3da87a90f6e) (w 0x21dc05d898910be 0x13c085804d1dae 0x10dc07740479956 0x63404a404f87a6))) (q (q (w 0x13476b88771312 0x5da049cbd7008e 0x2ac05980ad88d2 0x24c17b81670466) (w 0x13476b887712b2 0x11343264093808e 0x13e1e980ef009e 0xd6420e838b06ed)) (q (w 0x2ce027886d0992 0xabc55340bf8192 0x9341168cf3028a 0x2d74054886d0412) (w 0x5ec058804f00c2 0x1862a487b0809f 0x24140068bd7009e 0x11c0268ed710ee))))) (q (q (q (q (w 0x182027c09301ea 0x3d40278bd70166 0x3b5c43b89050126 0x32ac023804d001a) (w 0x39bc0438034808f 0x2d92027c2f91dae 0xf2415a841504f6 0x32ac24b84990342)) (q (w 0xbb2030ced717ae 0xc038805502d6 0x180413d849d18fe 0x12b44d58279071e) (w 0x3b5c5eb821500c2 0x13c17c819f03aa 0x514034802e8007 0x4403880e9024e))) (q (q (w 0xc40aa402f85f2 0x52c0b5833f17ea 0x472017c279005e 0x9e4017807900fa) (w 0x2c647298144805f 0xc1412340318022 0xbc09d80310296 0x132425684a91356)) (q (w 0x32ac02685f30006 0xbe402781d51dae 0x1eda001c00d008e 0x13241f98215043e) (w 0x1edc0e687b8805f 0x127c24681e10b86 0x3b5c655804d005e 0x11c02782f9033e)))) (q (q (q (w 0x33a001c003001a 0x14541ad80eb0202 0x3b5c5eb8cab0492 0x6340a5402f85f2) (w 0x1efc0788165060a 0xbc3db87ad0f72 0x2f5c655804d0be6 0x340238ed70006)) (q (w 0xd6c06780ea805f 0x1c2c04640318a2a 0x150c2cf83790f1a 0x1ecc3d687b90f7e) (w 0x13bc01887b70f5e 0xbe4001802f01ea 0x11c6558bd71dae 0x1dca001c00d009a))) (q (q (w 0x162415082bb1a92 0xcc0a78305023e 0xbe147848e801b 0x15fa018c21702cd) (w 0x105c11985af0622 0x46403b8c7f03da 0x27438d821d00e2 0x9d2023c003016a)) (q (w 0xdf40ac838d01e6 0xf406b846d053a 0x162415082bb0ee6 0x80c1198035022e) (w 0x52c1808167060a 0x2d410e80470f7a 0x8aa023c0030066 0xaf43b3404d80e2)))))) (q (q (q (q (q (w 0x39c09a82bf0ede 0x2904179829e809f 0xc17483070532 0x3b5c0388c7f0022) (w 0x10ec12f406197ae 0x1c40268061000a 0x2f5c02384d70006 0x1a1c01a40479dae)) (q (w 0xaf43c1403583f6 0x814105804f0f16 0x120415c82bb0566 0xc1401a811f0b12) (w 0xa043de814b02ce 0x3b5c0198283008e 0x5ca01ac0030f72 0x1622016c0fb005a))) (q (q (w 0x260402880238046 0x56412c80210742 0x54c12a8305028a 0xc26b8033005a) (w 0x63401a8ed717ae 0x222016c0710022 0xb4023c18d1dae 0xb1c1da8162809b)) (q (w 0x135c001804d02e6 0x22016c02d1dae 0x3643d6404d80ba 0x13e182803301ae) (w 0x139408d838303e1 0x252027c159009e 0x120415982050336 0xc141d089810b12)))) (q (q (q (w 0x345401f8a6880a3 0x7cc0f88051053a 0x41c2c484810542 0x85c0b68159009e) (w 0x59c1828233032a 0x1ee4019804b0296 0x27438d87bd006a 0x2f5c001802d0502)) (q (w 0x35c272403f9dae 0xa8415d8773007a 0x13e1908588807b 0x1ef40068195007a) (w 0xa041d08981022a 0xa0401f80c90066 0x3b5c5eb8035005a 0x3ae4044400d8006))) (q (q (w 0x441948145058a 0xc1868ed7031a 0x87433c8344805b 0x15401781f0806b) (w 0x72401a82390876 0x65404182170096 0xa04186814b02ce 0xc60258030805f)) (q (w 0x59c18782a1009d 0xc41d08981022a 0xc340168281005e 0x2f5c0018033001a) (w 0x354a006ccab1dae 0x68c0088ed70796 0xbe0538011801a 0xbc010811104b1))))) (q (q (q (q (w 0x3b5c26b80030022 0x46006812100e2 0x11a013c027100d 0x13bc004402f8022) (w 0xc008802f04be 0x340388ed709ae 0x7b400440119956 0xa840328008805f)) (q (w 0xc14017802705c2 0x217c0088033025a 0xc1d0887d0176 0x34087810d1dae) (w 0x3ec0928462804f 0x9e5eb8026805f 0x56401980230f59 0x4b41828113028a))) (q (q (w 0x3b5c008800d005e 0x57a011c0030096 0xde4395824b0542 0xbc0ac8144805f) (w 0x5cc05184870b86 0x1ee426b804b0046 0x322011ced70006 0x2ec42f82e10736)) (q (w 0x2f5c08a8011063e 0xe844c08023004e 0x9e00180331dae 0x8cc017c9570ac1) (w 0xcc76b8023004e 0xed404840278006 0xc011802702e6 0x460088ed709ae)))) (q (q (q (w 0x12c09681130289 0x4665580108047 0xc340114027805a 0x362c0e481f08047) (w 0x13471c829f067e 0xcc085810d021e 0x9c011800d017e 0x2f5c76b80030022)) (q (w 0x912011c027025a 0x20409d401d803a 0x7415a80210b96 0x48c2778bd7067e) (w 0x8c12281d5085e 0x3476b84d70066 0x7601380030022 0x43c183820f0275))) (q (q (w 0x3401380330216 0x12c187828f059a 0x440b9830d042e 0x12c05f801d0006) (w 0x740b9821717ae 0xc008830d1dae 0xd4a001cecf1956 0x128460f400d85a2)) (q (w 0x463df87b30f1a 0x379a00ecda101c5 0xbf401c822d0b1e 0x6342b880888047) (w 0x4e400e40238046 0x760018023031a 0x384424f850700dd 0x5c62587b9037a))))))) (q (q (q (q (q (q (w 0xe6404e86c70e36 0x2ac23487b10272 0x15c418282330b1e 0xc14282f702ce) (w 0x20a200bc01d03ce 0x3a62011c2bd0536 0x9e41d88431a36 0x8c283849f0379)) (q (w 0x31c26287bd004e 0x59c18281610466 0x79c15b828505ee 0x1c6c1d0887d003a) (w 0x5e0018017013a 0x8e0de842113d9 0xb0406d85c313d9 0x8c1cc86c70f5e))) (q (q (w 0x11a43d881391896 0x514119858f0156 0xa1417b81670ae2 0xb6c0a440238376) (w 0x269423487e31076 0x108401d87b70f72 0xde439d81bd093e 0xc14001809d118a)) (q (w 0x1c6c0564005800a 0xb5c09c8005013a 0x58411980a50156 0xa1417b8167028a) (w 0x5c01181e703fa 0x272002c003003a 0x71c2314017816e 0x8cc0a7401d8432)))) (q (q (q (w 0x1600287ac8047 0x9e184809717fd 0x6e4016c66f04a1 0x54432a82230063) (w 0x1a9429287b50f52 0x1e3c13483a111b2 0xde4002820106f6 0x3c01340358006)) (q (w 0x195425c8223031a 0x1ed43d487b702a2 0x8041828269006a 0x2364002837b0f1e) (w 0xc1bc83a10d4a 0x3a5c3d740058f72 0x8dc1518286804f 0x159c003805e806b))) (q (q (w 0x79c17e84c3045a 0xee2b38004800f 0xc14240801905c1 0x14ac2a083bf0432) (w 0xde4352860d08e6 0xc140c680228033 0x1a540a88019050e 0x1ef43db877b0ba2)) (q (w 0x23143d687b50f52 0x14003803b013a 0x7c3d440078006 0x1e00280070be6) (w 0x7e11b82a7050d 0x3c2a3804312a5 0x8e27884730a56 0x8c4aa83691de1))))) (q (q (q (q (w 0x25b42d5801f0482 0x1efc34a8151029a 0x1ed44ab87bd0f6e 0x1c6c46283a110fa) (w 0x1ea400fc003013a 0x8e00380050076 0x13c40ba818f0251 0x33c42d0403d8972)) (q (w 0x298c1ef852d0a82 0xf42b58c4b0f5e 0x25b427e838516ce 0x1edc3df86951d32) (w 0x21f44c0871b0f6a 0xc01d83a1013a 0x8c2f980070afa 0x1952002c7a9000a))) (q (q (w 0x69c0c687b51736 0x236400280ff0602 0xc02003c0030742 0xc443f4023831a) (w 0x8041bd88950552 0x1ee43d681510063 0x1413080070f6a 0xe8446c83790d4a)) (q (w 0x1e3d485250006 0x50c0c182771d45 0x7cc01186548077 0x16ba011c0ff001a) (w 0x2554120828d0136 0x80443f84b9001e 0x140c3de80230f5a 0x1a540a88e990b6e)))) (q (q (q (w 0x9843da87b90f6e 0x23141d0887d11b2 0x1c3d4809d0e36 0x12d2003c0050006) (w 0x1f0c1d0402382a2 0x10e2b38006807f 0xd4a006c0ff0019 0x32023c0ff034e)) (q (w 0xa84304404d844e 0x1343d6804f8766 0x3a6427e856b1896 0x21f400284b90f6e) (w 0x7c00187b50742 0x38da026c0070086 0x1a543d681f903ea 0x17cc02681f3001a))) (q (q (w 0x15f40028261003e 0x10c1d0887d000e 0x3600187b502a2 0x8cc1438a290255) (w 0x8c0c681e7029e 0x44c0a8809d118a 0x90400a8954803f 0x108c452828b04ca)) (q (w 0x7e43db87170256 0x7cc0238a290f5a 0x544006860d003e 0x1413081430f6a) (w 0x10c04e88c5000e 0xd52002c7a90006 0x4e410840078ae2 0x1ed43d48571001b)))))) (q (q (q (q (q (w 0x116a00fc0030ace 0xc6401640238312 0xd438682010446 0x1efc3d687b902a2) (w 0x1a9400f85250f6a 0x23141d088d906f2 0x1ea40018567013a 0x6340358256803f)) (q (w 0xb60f181e503e6 0x13c4016818d0395 0x2364003818102a2 0x7c00187b50742) (w 0x7e2b387b8800f 0x236446280350062 0xde41d0809d0d4a 0x54400387ad0a4a))) (q (q (w 0x1e3d480030f6a 0x5342d5824112a9 0x2d9c278803d0b8a 0x108c1c2809d0e36) (w 0xe8443e8e9902a2 0x2ec09c8ea6805b 0x10e00187b502a2 0x1b40ec818b07e1)) (q (w 0x22436c83950086 0xe844c0856b0f72 0x108c1af87bf0d2a 0x1ed40a880070f6e) (w 0x1fa401640478006 0x54421183690afa 0xd3c021404d8006 0x11c3d7804d0f72)))) (q (q (q (w 0x1efc34a83a11302 0x54400387b70846 0xa2a021c0030f6a 0xf4016877b002a) (w 0x27438d8b67118a 0x3a640a88423070a 0x4f2016c3a110fa 0xf7c29981d9009e)) (q (w 0x15f4016856b0f5e 0x13f43df86951302 0x108c1d0887d1d32 0x1eb43da81510f6e) (w 0xf7c1f98026805b 0x1b6437f84b9072a 0x1eb401687b90402 0x544211835f0086))) (q (q (w 0x1ed43db86950f7e 0xe844c083790e16 0xac2013c003000e 0x484116806b0b2a) (w 0x108a016c185015e 0x5e40e7404384ca 0x3c0ec82210766 0x2743788e990e36)) (q (w 0x54401a8043031e 0x190a023c0bb0d26 0x22941458241002a 0x8045de803d055a) (w 0x23ac01a804703c6 0x10c0cb80bb0d26 0x2743788e99070a 0xaa00ac1510846))))) (q (q (q (q (w 0x1eb4016818102fa 0x544021818d002a 0x18343da87b70d2a 0x1c0018005004e) (w 0x2643b940058f52 0x1a940018a6d00e6 0x12bc0e840078e16 0xb5410687b30812)) (q (w 0xfc68c805903e6 0xec142818d003a 0x1c3d680390302 0x23ac1bc8213000a) (w 0x1edc1cc86c70176 0x1477187b90006 0x562b48004800f 0x4d43b94007800e))) (q (q (w 0xde435287ad14da 0x4e40018c4b0f72 0x5400380031896 0x15bc3d480050aea) (w 0x15bc0024007800a 0x1d5c6d08526802b 0x1efc3d781390f72 0x1eb400ec0030f6e)) (q (w 0x13743dc85ef019a 0x1efc00a8003000a 0x15d40028569000e 0x294a002c7a9000a) (w 0xb2c59f82f10a3e 0x5a43de8eb9028a 0xde43c7837b0e16 0x1494001860d0096)))) (q (q (q (w 0x1ee400280330f5a 0xb9a003c56f0f6a 0xbc409881471896 0xd9a00ac0330006) (w 0x23ac1508015025e 0x118405d878f0f1a 0x1ee410080070f7e 0xc00280330f5a)) (q (w 0xdec3858040800f 0x1f0200ac3790f1e 0x9e02581450226 0x2d0401380150f7d) (w 0x1c3db85f3002b 0x1ee401987ad0402 0x9e00284dd0006 0x1c2c1b380730131))) (q (q (w 0xde43c788eb0d8e 0x1ebc01380bb0732 0xcc3d680070f6e 0x2e400187b9000a) (w 0x15a4003c003000e 0xbc437b8292804f 0xc5415080cb0cb2 0x17cc24083b30632)) (q (w 0x1a015c09d0de2 0x76c021402d8ace 0x12c65d403583b2 0x127402d81668077) (w 0x11f4022403d98fe 0x1ebc07a803d0f66 0x89201fc4170f6e 0x1e341728a010542)))))))) (q (q (q (q (q (q (w 0xf4087810b0012 0xf601987ad04e6 0xfc01e81310021 0x15842158233082e) (w 0x2ec42f83990dc2 0x1efc01581ff0eae 0x9c3da86950076 0xc003857d0ace)) (q (w 0x4600280330f5a 0x11cc15086110b11 0x383c0a381d705e2 0x17cc2e686590dee) (w 0x7e40fa809d0de2 0xf404a403f8056 0x44119841703b2 0xac01f85610856))) (q (q (w 0x217c4c4803b0f7e 0x1edc34a80bb0726 0x1eb4003857d0ace 0x1ed400180050066) (w 0x12ac4ff4011804e 0x1ed434a842b082e 0x1dcc00087b08057 0x1d5c09a80530956)) (q (w 0x1ef401987ad03fe 0x14008802d000e 0xc144f540018006 0xac2e180010902) (w 0x1401987ad03be 0x1c0168011004e 0x1145ed82d48003 0x1b1c3db80010f66)))) (q (q (q (w 0x1ed43d7802d0732 0x7746824001804e 0x3ec2b080190bea 0xc1421f826b0466) (w 0x401a84810766 0xcc3d680070f7e 0x1edc00887bd000a 0xb404e86f10d2a)) (q (w 0x601387b50006 0x27c0b7867f0321 0x17145aa802f0856 0x1a5442f80010c1a) (w 0x443de802d0176 0xc3d680270f6a 0x600280330506 0x15d400040078ae2))) (q (q (w 0x1ec183823a8023 0x8f40d540198006 0x9e00183070012 0x1ec00c810d0011) (w 0x63c00782428033 0x13b443f81e30a02 0xa72007c20109d2 0x3c0a382f104fe)) (q (w 0xa8401987ad08aa 0x6d4013400f8196 0x2c00c81710466 0x9a4182800f0f62) (w 0xf643dc878f06f6 0x23ac34a80330f5a 0x27438d86f10176 0x1c3db80110f6a))))) (q (q (q (q (w 0x15ac00280010006 0xb3417840018002 0x1e1b28022800b 0xbac06280df0451) (w 0xc2b78303058a 0x20740a7400b8002 0x189407e82530a72 0xef407582d905ba)) (q (w 0xbac1dd8e6f090a 0x2e000800b0912 0x3e2648a4901b9 0x85431481570275) (w 0x3bc27a825b0a82 0x1aac49184c907e6 0x41b68037112a 0x2c133856f0f5a))) (q (q (w 0x1ef2008c01f0006 0xa5c3dc87b51502 0x1ec42b382670f5a 0x2c001856f0022) (w 0xbec10a813a8023 0x13fc12785c30992 0x1aa443187b50f7a 0x1eb41b38003112a)) (q (w 0xdb40bf87b900c6 0x42b3856f02e6 0x2a02008c00b0022 0x1ec414b87bd06ce) (w 0x443d687b90f6a 0xc00585670ade 0xc3c787ac8017 0xaac3d440118f72)))) (q (q (q (w 0x159c00887ad0ee6 0xecc0fa80288023 0x7c3c780028033 0x48c0c684d8803f) (w 0xc143dc833f0402 0x159c0a0813f028e 0xa840d4824b0212 0xc00087ad003e)) (q (w 0x2e00580110ade 0x54411a80c30515 0x7d42b487b5002e 0xecc2d186930f72) (w 0x405d815d0f1e 0x1ea43b982ab0006 0xbd430040118f5a 0x5fc0e28e6f09ae))) (q (q (w 0x42200bc00102e6 0xc4a00fc2a1060a 0x6cc1e083b5019e 0x5cc1628569190e) (w 0xe6c3c740238002 0x1ee40b98017004f 0x5e00180010046 0x15c1f983050b15)) (q (w 0x98c01b80090992 0x80416280b900ce 0x1edc00b87bf0a86 0xc00080230f72) (w 0x8c3dc87ad004e 0x4400081730006 0x1a0c11d40098016 0x40b980030386)))))) (q (q (q (w 0x80426e8014802f 0x1edc00187b90172 0x123465a40158be6 0x321c0d983b50042) (w 0x5c0008173002a 0x243d6800b0022 0x117406081ea802b 0x392411f841709ae)) (q (w 0xe241cc85c30daa 0x543de8367052e 0x5cc00487ad0f62 0x26000800b0022) (w 0x1e3a005c001011d 0x407240118556 0x1ea400887b8802b 0xf6401287ad0ee6))) (q (w 0x15ac00180010012 0x3a0400740098012 0xdc0e8853703ce 0x15bc019813306da) (w 0x3e00080090072 0xbfc0e084ab00fd 0x118072 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,46),(2,136901479940249),(3,7261949482789720653150694150627350),(4,1573016),(5,16980582641),(6,8855365003013607841839),(7,139103993184408),(8,9335106464020187062386),(9,68308921007717462867148851),(10,1085493968664977614),(12,37783138013370733283368998),(13,76473745587107379572523122),(14,1135039063197860033),(15,100612964851769),(16,1017933376915955826),(17,132505581240503),(18,12281856078),(24,6491118823108328311970275931840550),(25,1581239),(27,995415378846400626),(28,16980295873),(36,14430109903),(58,626472924366146531271623958642),(66,9298276038360434098290),(69,1139530565445632156),(78,420),(80,136904701313191),(92,1080992568866095151),(94,84121028665405),(117,139104932823154),(118,968389380820852888),(123,124259243548786),(124,16174973128),(129,1139547610761625714),(149,136352328237113),(158,136352328237104),(185,12282388594),(193,9335106449724656681007),(201,12013690994),(210,106115221569709),(224,120410953375858),(251,9335174017465445892210),(259,9187564044321865908271),(309,1053945678844493871),(312,76473708774696121416556696),(317,134704335839346),(330,139104597278913),(356,16174719090),(361,136901345615986),(364,16980091048),(365,117659959230487),(367,136903493353586),(369,1116998822406758552),(395,139104932913266),(444,413),(464,424),(473,4362534960),(474,124259109585010),(478,139104932405362),(535,1139547610090455154),(576,4362567728),(621,968388832742522994),(650,1139547610090717298),(706,1139547607003398258),(722,16980336848),(873,3449175),(888,3449191),(1102,136904768413849),(1117,16174973137),(1122,3449143),(1132,3481903),(1146,1121496924475826326),(1611,968389380820631698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574520 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xcc045827b01d9 0x4401b82950072 0x401c800f0266 0x343da400f8012) (w 0xcc2b387a90006 0xa006c56f0012 0x3c00e4007800e 0x3e0048569001a)) (q (w 0x3dc01981c1192d 0x400480b9002a 0x1a008c4d70006 0x1bc400887b105b6) (w 0x1ed404e88c50da6 0xcc00787af0f52 0x15d4003c00d0012 0x15ac03a8514801b))) (q (q (w 0x2401c857109ae 0xb8c0c1400f8002 0x325a008c0090006 0x3c138801104f6) (w 0x15c42b584d701ee 0x2401980010072 0x9aa007c00d000e 0xa2c11982a1034a)) (q (w 0x4a008c003051a 0x4008828d060a 0xb6c26d80488023 0x1ee40a880110182) (w 0x23143da87b70f7e 0x15ac0078003013a 0x34000857109ae 0x1ea40048033000e)))) (q (q (q (w 0x40a003c0090066 0xef42c282d90aaa 0x4f4003800105a6 0x1c09a875703fe) (w 0x3e2004c0030f5a 0xb7c30487b90a32 0xa8409582a30062 0xe8400c86a511b2)) (q (w 0x54400487bf06f2 0x1eb43d4856f0f6a 0x2629280010006 0x804240801f0765) (w 0x159c3d687b9001b 0x2600080030012 0x64c00d807503ed 0x3e000842f0a2a))) (q (q (w 0x3aa008c001062d 0x12ac00740138002 0x4426b800b0026 0x1eb43ab81ff027a) (w 0x240038003026a 0x7fc05e84808017 0x1eb43df81350eae 0x2e00380030016)) (q (w 0x34c10380a10171 0x23d41668005113a 0xf640b980070006 0xa002c001004a) (w 0x1ee4001c001001a 0x363d6800b0ad2 0x8416485a50109 0xc3dc88bb0046))))) (q (w 0x940b983b507b2 0x1eb400684d70002 0x4dc004800b000a 0xe) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h79 h80 h95 h108 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4074,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1191,Z2044,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z342,Z1337,Z2298,Z3559⟩,⟨Z638,(R Z1498 u125 125),Z2653,Z3806⟩,⟨(R u82 Z1000 82),(R u34 Z1800 34),Z2872,Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1225,Z2080,Z3223⟩,⟨Z429,Z1394,Z2339,Z3596⟩,⟨(R Z697 u16 16),Z1527,(R Z2695 u114 114),Z3841⟩,⟨Z1052,(R Z1874 u33 33),(R Z2911 u128 128),Z3958⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,(R u34 Z2119 34),Z3324⟩,⟨Z512,Z1421,(R u63 Z2394 63),Z3682⟩,⟨(R u82 Z907 82),Z1606,Z2753,Z3876⟩,⟨(R u82 Z1103 82),(R u34 Z1912 34),(R (R Z2964 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z261,Z1288,(R Z2195 u59 59),Z3488⟩,⟨(R Z561 u79 79),Z1446,Z2598,Z3739⟩,⟨Z960,Z1751,(R Z2802 u114 114),Z3906⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z1979 u55 55),Z2998,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4078,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1200,(R u112 Z2052 112),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z351 u79 79),(R (R Z1364 u31 31) u59 59),(R Z2302 u61 61),Z3572⟩,⟨Z653,Z1502,Z2664,Z3823⟩,⟨(R u82 Z1011 82),(R u98 Z1826 98),(R Z2880 u55 55),Z3938⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,Z1229,Z2093,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1399,(R u112 Z2357 112),Z3616⟩,⟨(R u80 Z713 80),Z1532,Z2710,Z3854⟩,⟨Z1063,Z1887,(R (R Z2933 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4164,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1260 u17 17),(R u34 Z2134 34),Z3331⟩,⟨Z522,Z1427,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3688⟩,⟨Z922,(R (R Z1630 u16 16) u31 31),Z2767,Z3881⟩,⟨(R u82 Z1113 82),(R u98 Z1932 98),Z2969,Z4024⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1299 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3495⟩,⟨Z585,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R Z966 u81 81),Z1765,(R u127 (R u119 Z2837 119) 127),Z3914⟩,⟨(R u119 Z1159 119),Z1985,Z3010,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1212,Z2056,Z3195⟩,⟨(R Z379 u16 16),Z1370,Z2320,Z3578⟩,⟨(R Z665 u79 79),Z1510,Z2678,Z3829⟩,⟨Z1032,(R u98 Z1841 98),(R u119 Z2886 119),Z3945⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,Z1233,Z2103,(R u63 Z3266 63)⟩,⟨(R u65 Z450 65),Z1406,Z2363,Z3632⟩,⟨(R u112 (R u80 Z818 80) 112),Z1536,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨(R Z1072 u81 81),Z1898,Z2946,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R u98 Z2161 98),Z3339⟩,⟨Z542,Z1433,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3718⟩,⟨Z935,(R u80 Z1649 80),Z2781,Z3885⟩,⟨(R u82 Z1121 82),(R u98 Z1942 98),Z2977,Z4034⟩⟩,⟨⟨Z306,(R u82 Z1316 82),Z2226,Z3524⟩,⟨(R u80 Z597 80),Z1478,Z2623,Z3787⟩,⟨(R u18 Z972 18),Z1780,(R u127 (R u119 Z2846 119) 127),Z3918⟩,⟨(R Z1176 u95 95),(R Z2006 u111 111),(R Z3017 u114 114),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2067,(R Z3201 u61 61)⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R Z670 u79 79),Z1515,Z2690,Z3835⟩,⟨Z1043,Z1866,(R u119 Z2892 119),Z3951⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4156,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1242,(R Z2112 u97 97),(R u63 Z3273 63)⟩,⟨Z472,Z1412,(R u112 Z2369 112),Z3642⟩,⟨(R u112 (R u80 Z823 80) 112),Z1546,Z2733,Z3868⟩,⟨(R u18 Z1081 18),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u81 81),Z2175,Z3403⟩,⟨Z554,Z1439,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3733⟩,⟨Z948,(R u98 Z1736 98),Z2794,Z3900⟩,⟨Z1132,Z1958,Z2992,Z4044⟩⟩,⟨⟨Z329,(R u82 Z1325 82),Z2243,Z3540⟩,⟨Z625,(R Z1494 u95 95),(R u119 Z2633 119),Z3799⟩,⟨(R u18 Z985 18),Z1790,(R u127 (R u119 Z2852 119) 127),Z3925⟩,⟨Z1187,(R Z2033 u48 48),(R Z3093 u59 59),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4075,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R u112 Z2045 112),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z347 u79 79),Z1341,(R Z2299 u61 61),Z3560⟩,⟨(R Z639 u15 15),(R (R Z1499 u95 95) u125 125),Z2654,Z3810⟩,⟨(R u82 Z1007 82),(R u34 Z1801 34),Z2876,Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1226,Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1395,Z2348,Z3613⟩,⟨(R u80 Z700 80),Z1528,(R Z2696 u114 114),Z3847⟩,⟨Z1057,(R Z1875 u33 33),Z2912,Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4161,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,(R u34 Z2122 34),Z3325⟩,⟨Z515,Z1424,(R u63 Z2396 63),Z3683⟩,⟨(R u82 Z910 82),Z1617,Z2755,Z3877⟩,⟨(R u82 Z1107 82),(R u34 Z1916 34),Z2965,Z4019⟩⟩,⟨⟨Z262,(R u18 Z1290 18),(R Z2196 u59 59),Z3489⟩,⟨(R Z563 u79 79),Z1447,Z2604,Z3741⟩,⟨Z961,Z1754,(R Z2804 u114 114),Z3908⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z1982 u55 55),Z3003,Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4103,Z88,Z88⟩,Z1202,Z2053,(R (R Z3123 u108 108) u128 128)⟩,⟨Z353,(R (R Z1366 u31 31) u59 59),Z2307,Z3574⟩,⟨Z654,Z1503,Z2665,Z3826⟩,⟨(R u82 Z1012 82),(R u98 Z1828 98),(R Z2881 u55 55),Z3939⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1230,Z2096,(R u63 Z3235 63)⟩,⟨(R u65 Z446 65),Z1400,(R u112 Z2358 112),Z3617⟩,⟨Z722,Z1533,Z2719,Z3858⟩,⟨Z1064,Z1888,(R (R Z2934 u59 59) u61 61),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1262,(R u98 Z2148 98),Z3333⟩,⟨Z528,Z1429,Z2488,Z3691⟩,⟨Z924,(R (R Z1631 u16 16) u31 31),Z2768,Z3882⟩,⟨(R u82 Z1115 82),(R u98 Z1936 98),Z2971,Z4030⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1303 18),(R (R Z2220 u108 108) u123 123),Z3496⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R Z967 u81 81),Z1766,(R u127 (R u119 Z2840 119) 127),Z3915⟩,⟨(R u119 Z1162 119),(R u119 Z1987 119),(R Z3013 u114 114),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1213,(R u112 Z2057 112),(R Z3198 u61 61)⟩,⟨(R u80 Z396 80),Z1375,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨(R Z666 u79 79),Z1512,Z2681,Z3830⟩,⟨Z1037,(R Z1850 u108 108),(R u119 Z2888 119),Z3946⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1235,Z2106,(R u63 Z3268 63)⟩,⟨(R u65 Z452 65),Z1407,Z2365,Z3635⟩,⟨(R u112 (R u80 Z819 80) 112),Z1539,(R (R Z2726 u55 55) u61 61),Z3862⟩,⟨(R Z1074 u81 81),(R Z1899 u97 97),Z2947,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R u98 Z2163 98),Z3341⟩,⟨Z546,Z1436,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨Z936,(R (R Z1654 u95 95) u128 128),Z2787,Z3886⟩,⟨Z1126,(R u98 Z1943 98),Z2978,Z4035⟩⟩,⟨⟨Z310,(R u82 Z1319 82),Z2231,Z3536⟩,⟨(R Z615 u108 108),Z1479,(R u119 Z2627 119),Z3789⟩,⟨(R u18 Z981 18),Z1781,(R u127 (R u119 Z2847 119) 127),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1182,Z2011,Z3071,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1222,Z2070,Z3220⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R Z2327 u125 125),Z3593⟩,⟨Z671,Z1516,Z2691,Z3837⟩,⟨(R Z1044 u17 17),Z1867,Z2897,Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1245,(R Z2114 u97 97),Z3317⟩,⟨(R Z507 u66 66),Z1413,(R u112 Z2370 112),Z3665⟩,⟨(R u80 (R Z824 u79 79) 80),Z1547,Z2736,Z3873⟩,⟨(R u18 Z1087 18),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1283 u81 81),Z2181,Z3437⟩,⟨Z558,Z1440,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3735⟩,⟨Z949,(R u98 Z1739 98),Z2795,Z3901⟩,⟨Z1135,Z1959,Z2994,Z4045⟩⟩,⟨⟨Z330,(R u82 Z1329 82),Z2276,Z3542⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),Z3800⟩,⟨(R u82 Z997 82),Z1792,(R u119 Z2855 119),Z3928⟩,⟨Z1188,(R u112 Z2039 112),(R Z3094 u59 59),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,(R u112 Z2046 112),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z348 u79 79),Z1343,(R Z2300 u61 61),Z3564⟩,⟨Z650,Z1500,Z2655,Z3813⟩,⟨(R u82 Z1009 82),(R u34 Z1802 34),Z2877,Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,(R Z2089 u33 33),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1397,Z2349,Z3614⟩,⟨(R u80 Z701 80),Z1529,Z2700,Z3848⟩,⟨Z1058,Z1880,Z2922,Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u17 17),(R u34 Z2125 34),Z3327⟩,⟨Z516,Z1425,(R u63 Z2399 63),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1628 u31 31),Z2761,Z3879⟩,⟨(R u82 Z1108 82),(R u34 Z1917 34),Z2966,Z4022⟩⟩,⟨⟨Z276,(R u18 Z1293 18),Z2211,Z3491⟩,⟨(R Z564 u79 79),Z1452,Z2610,Z3756⟩,⟨Z963,Z1763,(R Z2805 u114 114),Z3912⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z1983 u55 55),Z3004,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1210,(R u112 Z2054 112),Z3177⟩,⟨(R Z377 u16 16),(R (R Z1367 u31 31) u59 59),Z2309,Z3575⟩,⟨Z663,Z1504,(R Z2671 u50 50),Z3827⟩,⟨Z1023,(R u98 Z1829 98),(R Z2883 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,Z1231,Z2097,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z447 65),Z1401,(R u112 Z2359 112),Z3619⟩,⟨(R u80 Z814 80),Z1534,(R (R Z2721 u55 55) u61 61),Z3859⟩,⟨Z1069,Z1892,(R (R Z2935 u59 59) u61 61),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1265,(R u98 Z2151 98),Z3335⟩,⟨Z532,Z1430,Z2499,Z3697⟩,⟨Z926,(R u80 Z1644 80),(R Z2778 u50 50),Z3883⟩,⟨(R u82 Z1119 82),(R u98 Z1937 98),Z2972,Z4031⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3498⟩,⟨(R Z590 u16 16),(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z970,(R Z1768 u33 33),(R u127 (R u119 Z2841 119) 127),Z3916⟩,⟨(R u119 Z1168 119),(R u119 Z1990 119),(R Z3015 u114 114),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,Z2060,(R Z3199 u61 61)⟩,⟨Z402,Z1381,(R Z2324 u111 111),Z3582⟩,⟨(R Z667 u79 79),Z1513,Z2682,Z3832⟩,⟨Z1038,Z1852,(R u119 Z2889 119),Z3949⟩⟩,⟨⟨⟨Z177,Z4154,Z177,Z177⟩,Z1236,Z2109,(R u63 Z3269 63)⟩,⟨Z460,Z1410,(R u112 Z2367 112),Z3639⟩,⟨(R u112 (R u80 Z821 80) 112),Z1541,(R u119 Z2729 119),Z3864⟩,⟨Z1076,(R Z1900 u97 97),Z2948,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1277,Z2170,Z3397⟩,⟨Z547,Z1437,Z2525,Z3722⟩,⟨(R Z940 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2788,Z3896⟩,⟨Z1129,(R u98 Z1948 98),(R Z2989 u50 50),Z4038⟩⟩,⟨⟨Z316,(R u82 Z1322 82),Z2233,Z3538⟩,⟨Z618,Z1481,Z2630,Z3792⟩,⟨(R u18 Z983 18),Z1782,(R u127 (R u119 Z2849 119) 127),Z3923⟩,⟨Z1184,Z2021,Z3086,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,Z2074,Z3221⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨(R Z694 u16 16),Z1519,Z2692,Z3839⟩,⟨(R Z1048 u17 17),Z1868,Z2898,Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1247,(R Z2115 u97 97),Z3318⟩,⟨(R Z509 u66 66),Z1414,(R u112 Z2371 112),Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1551,(R u119 Z2739 119),Z3874⟩,⟨(R u18 Z1089 18),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z244,(R Z1285 u81 81),(R Z2191 u59 59),Z3445⟩,⟨(R Z559 u79 79),Z1441,Z2594,Z3737⟩,⟨Z951,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,Z3902⟩,⟨Z1141,Z1969,Z2995,Z4046⟩⟩,⟨⟨Z332,(R u82 Z1332 82),Z2283,Z3543⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2647,Z3801⟩,⟨(R u82 Z998 82),(R Z1795 u97 97),Z2859,Z3929⟩,⟨Z1189,Z2041,(R Z3096 u59 59),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4077,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,(R u112 Z2051 112),(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z350 u79 79),(R (R Z1363 u31 31) u59 59),(R Z2301 u61 61),Z3570⟩,⟨Z652,Z1501,Z2656,Z3817⟩,⟨(R u82 Z1010 82),(R u34 Z1811 34),Z2878,Z3937⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,Z1228,Z2091,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1398,(R u112 Z2356 112),Z3615⟩,⟨Z707,Z1530,Z2707,Z3849⟩,⟨Z1059,Z1886,Z2932,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1259 u17 17),(R u34 Z2131 34),Z3328⟩,⟨Z521,Z1426,(R u112 (R u80 Z2476 80) 112),Z3686⟩,⟨Z917,(R (R Z1629 u16 16) u31 31),Z2762,Z3880⟩,⟨(R u82 Z1109 82),(R u34 Z1922 34),Z2968,Z4023⟩⟩,⟨⟨Z281,(R u18 Z1296 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3493⟩,⟨Z565,Z1455,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R Z964 u81 81),Z1764,(R u127 (R u119 Z2834 119) 127),Z3913⟩,⟨Z1156,(R Z1984 u55 55),Z3007,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1211,(R u112 Z2055 112),Z3194⟩,⟨(R Z378 u16 16),Z1369,Z2311,Z3577⟩,⟨Z664,Z1506,(R Z2673 u50 50),Z3828⟩,⟨Z1027,(R u98 Z1837 98),(R Z2884 u55 55),Z3944⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,Z1232,Z2102,(R u63 Z3265 63)⟩,⟨(R u65 Z449 65),Z1404,Z2361,Z3620⟩,⟨(R u112 (R u80 Z816 80) 112),Z1535,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R Z1070 u81 81),Z1893,(R (R Z2938 u59 59) u61 61),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R u98 Z2160 98),Z3337⟩,⟨Z541,Z1432,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3716⟩,⟨Z934,(R u80 Z1646 80),(R Z2779 u50 50),Z3884⟩,⟨(R u82 Z1120 82),(R u98 Z1938 98),Z2975,Z4032⟩⟩,⟨⟨Z303,Z1311,(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨(R u80 Z596 80),(R (R Z1473 u31 31) u61 61),(R u119 Z2621 119),Z3786⟩,⟨(R u18 Z971 18),Z1777,(R u127 (R u119 Z2843 119) 127),Z3917⟩,⟨(R u119 Z1171 119),(R u119 Z1994 119),(R Z3016 u114 114),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,Z2064,(R Z3200 u61 61)⟩,⟨Z406,(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R Z668 u79 79),Z1514,Z2683,Z3833⟩,⟨Z1039,Z1855,(R u119 Z2891 119),Z3950⟩⟩,⟨⟨⟨Z186,Z4155,Z186,Z186⟩,Z1239,(R Z2111 u97 97),(R u63 Z3271 63)⟩,⟨Z471,Z1411,(R u112 Z2368 112),Z3641⟩,⟨(R u112 (R u80 Z822 80) 112),Z1542,(R u119 Z2730 119),Z3866⟩,⟨(R u18 Z1077 18),(R Z1901 u97 97),Z2958,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2171,Z3399⟩,⟨Z548,Z1438,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3724⟩,⟨(R Z941 u17 17),(R u98 Z1735 98),Z2793,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1130,(R u98 Z1949 98),(R Z2991 u50 50),Z4040⟩⟩,⟨⟨Z319,(R u82 Z1323 82),Z2239,Z3539⟩,⟨Z624,Z1490,(R u119 Z2632 119),Z3794⟩,⟨(R u18 Z984 18),Z1789,(R u127 (R u119 Z2850 119) 127),Z3924⟩,⟨Z1185,Z2030,(R Z3092 u59 59),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,Z2076,Z3222⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2329,Z3595⟩,⟨(R Z695 u16 16),Z1520,Z2693,Z3840⟩,⟨Z1051,Z1872,Z2901,Z3957⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,Z1248,(R Z2116 u97 97),Z3321⟩,⟨(R Z510 u66 66),Z1418,Z2380,Z3680⟩,⟨(R u82 Z906 82),Z1552,(R Z2751 u125 125),Z3875⟩,⟨(R u18 Z1094 18),(R u34 Z1911 34),(R Z2962 u123 123),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z249,(R Z1286 u81 81),(R Z2193 u59 59),Z3458⟩,⟨(R Z560 u79 79),Z1444,Z2597,Z3738⟩,⟨Z952,Z1746,(R Z2800 u114 114),Z3903⟩,⟨(R (R Z1151 u31 31) u55 55),Z1971,Z2997,Z4047⟩⟩,⟨⟨Z333,(R u82 Z1334 82),(R Z2297 u61 61),Z3553⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),Z2652,Z3803⟩,⟨(R u82 Z999 82),Z1799,Z2870,Z3930⟩,⟨Z1190,(R u112 Z2042 112),Z3112,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

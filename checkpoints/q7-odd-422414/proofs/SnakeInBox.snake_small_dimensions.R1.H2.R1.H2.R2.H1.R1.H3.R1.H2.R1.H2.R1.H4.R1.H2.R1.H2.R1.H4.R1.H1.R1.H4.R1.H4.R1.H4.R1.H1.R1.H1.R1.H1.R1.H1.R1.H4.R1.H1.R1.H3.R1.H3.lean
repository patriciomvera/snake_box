import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362894422) (lf 90119) (lf 90119)) (lf 4094042157) (lf 12617996333166656897094) (lf 3162391)) (node (lf 87420906365067) (lf 12685058197) (lf 121510733455517) (lf 3162451)) (node (lf 32437673615379) (lf 1876169) (lf 13282160193960349040712) (lf 102264245534736)) (node (lf 1368227) (lf 1504253957957533710) (lf 16443662563) (lf 1491107))) (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417126) (lf 123709622509781) (lf 3309861)) (node (lf 11879456905) (lf 1414163272302936090) (lf 6510338079) (lf 3539297)) (node (lf 120407194820755) (lf 963880284776317062) (lf 129758144512202) (lf 12483493946)) (node (lf 56628003266567) (lf 101553901350691461164236816) (lf 1135041812513980596) (lf 15704342563))) (node (node (node (lf 110511187370119) (lf 133055537627226) (lf 110511187370119) (lf 110511187370119)) (lf 7583703087) (lf 12765570287955624935450) (lf 3277107)) (node (lf 14161240211) (lf 68723570860061) (lf 123709823844560) (lf 3482023)) (node (lf 12684861595) (lf 1663051) (lf 139104396091627) (lf 102265050841116)) (node (lf 15637815465) (lf 63227757748243) (lf 68727329366109) (lf 15369355310))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 68725718605901) (lf 3195205)) (node (lf 100615582834823) (lf 1597507) (lf 2007269) (lf 3416479)) (node (lf 10671562897) (lf 7315529805) (lf 1657386792527921200) (lf 12215107614)) (node (lf 102815948431499) (lf 7852466261) (lf 3162371) (lf 16107618416)))) (node (node (node (node (lf 1204359) (lf 1876035) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 14564384979) (lf 3375389)) (node (lf 96217938927759) (lf 100617327796375) (lf 139103322218709) (lf 3490135)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 1049465172316979368) (lf 123154966773776)) (node (lf 160535408902178) (lf 7583965261) (lf 16309313747) (lf 1335363))) (node (node (node (lf 4764917767) (lf 15369683030) (lf 4764917767) (lf 4764917767)) (lf 97318524510375) (lf 119311441666201) (lf 3260711)) (node (lf 3422724115) (lf 103916399583387) (lf 778327) (lf 3457383)) (node (lf 120409073868947) (lf 5973352521) (lf 129207784521898) (lf 15033630816)) (node (lf 96218610196615) (lf 123709085524113) (lf 1990871) (lf 16241279011))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 7583703057) (lf 120410684874907) (lf 3506491)) (node (lf 86321931657363) (lf 11658900734477227884572) (lf 133606435250403) (lf 3424627)) (node (lf 8117414155484147122316) (lf 6107521035) (lf 139104127639725) (lf 119857237147676)) (node (lf 58827026571307) (lf 102158438020455122562727954) (lf 1711436585662906428) (lf 133052584837166))) (node (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 100617462112403) (lf 68725987057741) (lf 3342661)) (node (lf 118208171532435) (lf 811075) (lf 1612345848116297798) (lf 3383707)) (node (lf 15100780697) (lf 14027432139) (lf 132506789224625) (lf 119857371365406)) (node (lf 129204361715851) (lf 14564368595) (lf 3260675) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 15436636262) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 1777753) (lf 3408159)) (node (lf 783705509597364358) (lf 100617260679318) (lf 139103322218653) (lf 3244381)) (node (lf 102815008792731) (lf 6912925767) (lf 58830516477995) (lf 133050571571216)) (node (lf 1417385) (lf 7584096337) (lf 1099011914909499570) (lf 14630469667))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 1008925627905638552) (lf 3326251)) (node (lf 3422773267) (lf 103366643826842) (lf 53332555800657) (lf 3457387)) (node (lf 8043618172539944263826) (lf 14027399367) (lf 62129722712109) (lf 16107372656)) (node (lf 100617059360903) (lf 1008921229187940496) (lf 1761463) (lf 12215238702))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 120410617757850) (lf 3375425)) (node (lf 47830836371475) (lf 139100906021037) (lf 1876069) (lf 3252619)) (node (lf 1288081172555055126) (lf 129207314784459) (lf 8855504637150434525356) (lf 126454307012636)) (node (lf 58827026554891) (lf 120410953375891) (lf 139104127525053) (lf 1597622))) (node (node (node (lf 25840603766799) (lf 133056611369066) (lf 25840603766799) (lf 25840603766799)) (lf 133603213631667) (lf 68725718491165) (lf 3244363)) (node (lf 118209782145159) (lf 1859779) (lf 15638257891) (lf 3506559)) (node (lf 123155906789528) (lf 15906513101) (lf 132506722107568) (lf 126454441230366)) (node (lf 8633859947400709554314) (lf 16443449557) (lf 3482023) (lf 12483076154)))) (node (node (node (node (lf 873787397950750854) (lf 16107724912) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189349415) (lf 6510288983) (lf 3178789)) (node (lf 44533509398541) (lf 33539064422427) (lf 9298154428528259072156) (lf 3408225)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 1245219)) (node (lf 1876141) (lf 53331750395921) (lf 13724936101522781798484) (lf 1876003))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 1794139) (lf 3522863)) (node (lf 10403111059) (lf 4094124077) (lf 1585320401457315920) (lf 3342701)) (node (lf 1286173) (lf 15638077641) (lf 68727060930605) (lf 10469269532)) (node (lf 8486322021408760414342) (lf 63227757764691) (lf 958553) (lf 117659421818926))) (node (node (node (lf 13624254603) (lf 15705350250) (lf 13624254603) (lf 13624254603)) (lf 132503030800529) (lf 68725987057755) (lf 3506497)) (node (lf 87421443301523) (lf 851282596235411612) (lf 958565) (lf 3187075)) (node (lf 87421510402190) (lf 5436448843) (lf 62129722695761) (lf 138548935098396)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 139104060407996) (lf 1491045))) (node (node (node (lf 2080497675) (lf 138554706460786) (lf 2080497675) (lf 2080497675)) (lf 8929061900174174208146) (lf 123709890977997) (lf 3457359)) (node (lf 17044376608779) (lf 1679555) (lf 1908841) (lf 86871082516496)) (node (lf 319523) (lf 5436399631) (lf 1666395641519816786) (lf 138549069316126)) (node (lf 3288703019) (lf 1761367) (lf 3293449) (lf 131953878499386))))) (node (node (node (node (node (lf 548875) (lf 14630469699) (lf 548875) (lf 548875)) (lf 3288702989) (lf 12617996333166656897046) (lf 3211543)) (node (lf 96216999387275) (lf 16443220149) (lf 139103053766861) (lf 3277139)) (node (lf 50029859659795) (lf 1745101) (lf 132506789404873) (lf 13087408144)) (node (lf 1400995) (lf 1504253957554880526) (lf 16443662547) (lf 12482723875))) (node (node (node (lf 2617368583) (lf 119861129461846) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417102) (lf 119311441764505) (lf 3326245)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 6376087639) (lf 3309923)) (node (lf 102815008776331) (lf 1646665) (lf 129758144512170) (lf 1597592)) (node (lf 1324083581831888902) (lf 132506252353741) (lf 1103514964915290292) (lf 15704809578))) (node (node (node (lf 92919001391241) (lf 138553095848026) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688721) (lf 12765570287405265141786) (lf 3326259)) (node (lf 14161436819) (lf 4094009373) (lf 1859683) (lf 3506545)) (node (lf 14832345243) (lf 6107537483) (lf 132507057873101) (lf 10469531676)) (node (lf 15637749897) (lf 63228026183699) (lf 68726792364093) (lf 126455514972206))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 1378133375235407890) (lf 68725718605853) (lf 3227973)) (node (lf 118207768879239) (lf 581699) (lf 1892455) (lf 3441021)) (node (lf 15100797081) (lf 5436448781) (lf 1657386792527724592) (lf 102265185058846)) (node (lf 129205167038635) (lf 5973385237) (lf 3187075) (lf 16241836146)))) (node (node (node (node (lf 1335431) (lf 1597541) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 14430134471) (lf 3490077)) (node (lf 96217938911371) (lf 12282388647) (lf 123709890928797) (lf 3359067)) (node (lf 85231410240267290920763402) (lf 5839069255) (lf 1925227) (lf 126453501706256)) (node (lf 1384611) (lf 5436448785) (lf 16309313715) (lf 1597603))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 97318524510351) (lf 123709622493337) (lf 3162411)) (node (lf 1812127763) (lf 102816351084699) (lf 6376054815) (lf 3211625)) (node (lf 120409073868939) (lf 7047094345) (lf 1941613) (lf 1245285)) (node (lf 127005338443943) (lf 132505178546321) (lf 1990839) (lf 16241680498))) (node (node (node (lf 1812062219) (lf 128657893703776) (lf 1812062219) (lf 1812062219)) (lf 11216124826914795126800) (lf 120960977617098) (lf 3522875)) (node (lf 954862087519248530) (lf 103916399665309) (lf 8634112179769926238370) (lf 3539315)) (node (lf 1302559) (lf 7181262859) (lf 139104396091597) (lf 123155772080156)) (node (lf 58827831877675) (lf 120410953392339) (lf 1711436585126035516) (lf 138550143057966))) (node (node (node (lf 17043571204107) (lf 133056342933606) (lf 17043571204107) (lf 17043571204107)) (lf 102816485367955) (lf 53332555702301) (lf 3162439)) (node (lf 100615985488007) (lf 1630403) (lf 1612345848116297766) (lf 3408255)) (node (lf 15100780689) (lf 14832738507) (lf 132506990739664) (lf 123155906297886)) (node (lf 129205167022219) (lf 14832804051) (lf 3293443) (lf 117660227125306)))) (node (node (node (node (lf 1597579) (lf 15704342595) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 53332287348821) (lf 3473695)) (node (lf 783713206178758790) (lf 1531963) (lf 139103053717661) (lf 3342685)) (node (lf 120407194837147) (lf 5839052807) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 1482921) (lf 6510223377) (lf 2007157) (lf 14631067738))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 977398781112287384) (lf 3359023)) (node (lf 5570256915) (lf 103366643761306) (lf 12986944728738600517712) (lf 3178861)) (node (lf 8043618172539944263818) (lf 14564270279) (lf 68726792478797) (lf 16241590386)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 133056343752886) (lf 102266258800686))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 1810525) (lf 3408193)) (node (lf 47830836371463) (lf 139100906021021) (lf 827491) (lf 3375481)) (node (lf 1288081172555055118) (lf 129207314768011) (lf 9298226494919463764140) (lf 128653330300956)) (node (lf 58827831861259) (lf 133605361344659) (lf 139104597410012) (lf 14362787926))) (node (node (node (lf 2080514063) (lf 138554169589866) (lf 2080514063) (lf 2080514063)) (lf 133602945163411) (lf 105180088500219139439820828) (lf 3293515)) (node (lf 7896026202252887867526) (lf 696397) (lf 15638257831) (lf 3539327)) (node (lf 123155906789520) (lf 15906611405) (lf 1085497268139327664) (lf 128653464518686)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3514795) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 16241279043) (lf 1105927) (lf 1105927)) (lf 26941189349391) (lf 5973401673) (lf 3195173)) (node (lf 10035389090457605750796) (lf 32439015923739) (lf 6510338139) (lf 3440993)) (node (lf 120407060603019) (lf 118210990497927) (lf 130307900334283) (lf 1335448)) (node (lf 1876149) (lf 62128917192777) (lf 139104664576213) (lf 1335397))) (node (node (node (lf 7305658333200028598407) (lf 126458467762266) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 51133398212635) (lf 3211569)) (node (lf 12013723795) (lf 4094124061) (lf 15101305049) (lf 3285391)) (node (lf 10478164998020038606868) (lf 14027399305) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 11879653543) (lf 63228026200147) (lf 860249) (lf 119858445107246))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 797232803100295312) (lf 53332555816989) (lf 3522881)) (node (lf 100615582834835) (lf 1135011022027194524) (lf 1876195) (lf 3219847)) (node (lf 10671595673) (lf 6241755211) (lf 62129722695729) (lf 10603487262)) (node (lf 102816082665643) (lf 5973385299) (lf 1139544861982818492) (lf 1876150))) (node (node (lf 25840603750407) (lf 12685058227) (lf 139103322218715) (lf 3490127)) (node (lf 32437673631771) (lf 1745091) (lf 7584161895) (lf 10939924496)) (node (lf 352291) (lf 5033746447) (lf 1666395641519816754) (lf 11677319203)) (node (lf 4094009387) (lf 48934106587207) (lf 3375377) (lf 133053390143546))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 12617996333166656798742) (lf 3293463)) (node (lf 87420906365063) (lf 16443154581) (lf 121510733389981) (lf 3293523)) (node (lf 32437673615371) (lf 1876173) (lf 132506789404841) (lf 117657408552976)) (node (lf 1466531) (lf 1712209) (lf 16443662515) (lf 12483584058))) (node (node (node (lf 4764852231) (lf 123159664394326) (lf 4764852231) (lf 4764852231)) (lf 1360113478899384334) (lf 123709622509769) (lf 3162407)) (node (lf 1204243) (lf 103916399648939) (lf 778331) (lf 3342691)) (node (lf 120407194820747) (lf 5436416071) (lf 1062978719843958954) (lf 14362542166)) (node (lf 1324114368157466630) (lf 132505178579089) (lf 1135041811574325428) (lf 16107044899))) (node (node (node (lf 900812294115631238) (lf 15033213024) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702993) (lf 121510733439131) (lf 3391803)) (node (lf 7748434236364146507923) (lf 8389107757) (lf 63229100089443) (lf 3359091)) (node (lf 14832607389) (lf 7181279307) (lf 132507057873069) (lf 13087506460)) (node (lf 1044931881915957384) (lf 102157552558725185994768402) (lf 1711436585663037532) (lf 128654538260526))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 1378164161560985618) (lf 68725987057749) (lf 3260741)) (node (lf 118209782161559) (lf 614467) (lf 57731273482279) (lf 3539325)) (node (lf 15100797073) (lf 7315628109) (lf 1657386792259289136) (lf 13087522846)) (node (lf 102816082649227) (lf 7852499029) (lf 3195139) (lf 16912924796)))) (node (node (node (node (lf 1597575) (lf 1876163) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 14430134423) (lf 3522845)) (node (lf 96217938911367) (lf 12282388631) (lf 139103322218701) (lf 3391835)) (node (lf 87421711769747) (lf 6912811079) (lf 59930565173323) (lf 128652524994576)) (node (lf 1417379) (lf 6510223433) (lf 16309182643) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 128657222615126) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 123709622395033) (lf 3244331)) (node (lf 3422740499) (lf 846779546229620890) (lf 778271) (lf 3309929)) (node (lf 6862900449933387776138) (lf 5973286921) (lf 68727060930667) (lf 15436284006)) (node (lf 100616656707719) (lf 132506252353681) (lf 1892567) (lf 16912449571))) (node (node (node (lf 2885804043) (lf 131956428636256) (lf 2885804043) (lf 2885804043)) (lf 97318524526737) (lf 120960977617050) (lf 3277117)) (node (lf 954862087519273109) (lf 139100906021045) (lf 8929260084949279064226) (lf 3309941)) (node (lf 17044242358287) (lf 58829979607051) (lf 139104396091565) (lf 10469810204)) (node (lf 32438747488267) (lf 133605361361107) (lf 139104664527069) (lf 12483739706))) (node (node (node (lf 17043571204103) (lf 138553901154406) (lf 17043571204103) (lf 17043571204103)) (lf 133603213615283) (lf 68725987057693) (lf 3211591)) (node (lf 118208171532423) (lf 1663171) (lf 1612345848116068390) (lf 3441023)) (node (lf 15100747921) (lf 15906480331) (lf 132506990739632) (lf 10604027934)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3326211) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 15705071722) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 5973401685) (lf 3490079)) (node (lf 1187857) (lf 33539064487979) (lf 139103053652125) (lf 3318163)) (node (lf 102814874558611) (lf 6912794631) (lf 1630362445917470762) (lf 10470227996)) (node (lf 1876137) (lf 7583965201) (lf 8389566579) (lf 15033172003))) (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (lf 96768768688270) (lf 1008925627905540248) (lf 3457327)) (node (lf 5570453523) (lf 102816283967642) (lf 1585320401457348696) (lf 3244397)) (node (lf 8043618171440365453450) (lf 13490512009) (lf 68726792478765) (lf 16912679036)) (node (lf 127005338427527) (lf 1728595) (lf 7852597337) (lf 11677491246))) (node (node (node (lf 5033517067) (lf 15436914790) (lf 5033517067) (lf 5033517067)) (lf 132503030849681) (lf 53332555817045) (lf 3440961)) (node (lf 1252017190627065862) (lf 139100905971869) (lf 860261) (lf 3424633)) (node (lf 1288081172555022350) (lf 981896882577490058) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 8929188018558074372242) (lf 139104597409980) (lf 14631223386))) (node (node (node (lf 3154255887) (lf 133057014022256) (lf 3154255887) (lf 3154255887)) (lf 133603213598867) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 972861642219094152) (lf 11953940565911115726914) (lf 15504007335) (lf 10201726992)) (node (lf 123155772539024) (lf 5436432455) (lf 1990771) (lf 131951999451166)) (node (lf 8633913991695749628042) (lf 14832803989) (lf 3547567) (lf 126456320278586)))) (node (node (node (node (lf 1006706695) (lf 16241942642) (lf 1006706695) (lf 1006706695)) (lf 26941189316623) (lf 6510288981) (lf 3227941)) (node (lf 10035389090457605750792) (lf 1414163272303001642) (lf 6510338135) (lf 3490145)) (node (lf 120409073885339) (lf 127007083520135) (lf 130307900137643) (lf 11678187566)) (node (lf 1026919682631073954) (lf 53331750363153) (lf 139104664576181) (lf 15435874339))) (node (node (node (lf 145140366778374) (lf 128657491050586) (lf 145140366778374) (lf 145140366778374)) (lf 3288719405) (lf 12765570287955625001034) (lf 3309873)) (node (lf 14161207443) (lf 8389107771) (lf 15101305041) (lf 3375473)) (node (lf 10478164998020038606860) (lf 15638143177) (lf 110016824868412175078228012) (lf 95667980976156)) (node (lf 11342766217) (lf 63228026216531) (lf 206715971502168) (lf 123156980039726))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 1080961228892078224) (lf 68725718605909) (lf 3547567)) (node (lf 87421443301511) (lf 499761) (lf 1908965) (lf 3375485)) (node (lf 10671595665) (lf 7315497035) (lf 62129722499121) (lf 10940039198)) (node (lf 96218878664843) (lf 6241820755) (lf 1139544861982818492) (lf 15436529766))) (node (node (lf 2080497671) (lf 12148170901) (lf 123709890977949) (lf 3539279)) (node (lf 50029859676187) (lf 1679561) (lf 7047274569) (lf 95667175669776)) (node (lf 417827) (lf 1504253957957566534) (lf 1666395641519685682) (lf 11678277678)) (node (lf 3020251149) (lf 48934106587159) (lf 3490065) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 15033983072) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 12617996332616565440534) (lf 3244315)) (node (lf 96216999387271) (lf 1098981675319574676) (lf 139103053766813) (lf 3424599)) (node (lf 50029859659787) (lf 1876181) (lf 132506789159081) (lf 119856431841296)) (node (lf 1859747) (lf 6510223437) (lf 134706483585203) (lf 1597475))) (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 1360112928808026126) (lf 123709622509721) (lf 3211559)) (node (lf 1543675923) (lf 103916399648923) (lf 6376087583) (lf 3424615)) (node (lf 120409073901723) (lf 5973286983) (lf 129758144315562) (lf 14630977626)) (node (lf 100617059377319) (lf 132506252353737) (lf 1990887) (lf 16107462768))) (node (node (node (lf 900812294652559497) (lf 15369764960) (lf 900812294652559497) (lf 900812294652559497)) (lf 7583703085) (lf 121510733373595) (lf 3440955)) (node (lf 151738241949714) (lf 8389107741) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 121508719730837) (lf 7181393995) (lf 139104127639757) (lf 117658213859356)) (node (lf 1400875) (lf 102158438002440724053245970) (lf 1711436585663037500) (lf 131953073193006))) (node (node (node (lf 918828892453707914) (lf 128658296356966) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816619602099) (lf 53332555767837) (lf 3293509)) (node (lf 100615985488019) (lf 680003) (lf 56631493189671) (lf 3359103)) (node (lf 10537345169) (lf 7315496973) (lf 132507057856721) (lf 117658348077086)) (node (lf 129205167055019) (lf 7852433429) (lf 3227907) (lf 12482797626)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 972895731106496662) (lf 3359007)) (node (lf 711647915559436422) (lf 12282290327) (lf 123709890863261) (lf 3490139)) (node (lf 87421711769739) (lf 56630687899719) (lf 59930564976683) (lf 131951059927056)) (node (lf 1482915) (lf 5436416017) (lf 133605898215603) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 1008925627905638600) (lf 3309867)) (node (lf 5570224147) (lf 103366643826858) (lf 1843297) (lf 3391851)) (node (lf 8043492070650799079562) (lf 99135754527527676485877768) (lf 62129722712141) (lf 15704719466)) (node (lf 127004935774343) (lf 1080987069898653896) (lf 1892535) (lf 16912769148))) (node (node (node (lf 5033287691) (lf 133055940280416) (lf 5033287691) (lf 5033287691)) (lf 132503030849709) (lf 120960977551514) (lf 3350935)) (node (lf 1237015) (lf 103916399599773) (lf 8929278099347788546210) (lf 3342709)) (node (lf 10551960965571011592206) (lf 99740291233316286277107722) (lf 139104127393965) (lf 15369207836)) (node (lf 58827831894059) (lf 120410819158163) (lf 139104664395965) (lf 1491011))) (node (node (node (lf 1140973575) (lf 131957099724906) (lf 1140973575) (lf 1140973575)) (lf 102816619585683) (lf 68725718556701) (lf 3424585)) (node (lf 118209782210711) (lf 1728707) (lf 1612345298024710182) (lf 3473791)) (node (lf 86871888822416) (lf 14832771277) (lf 132506990543024) (lf 15369224222)) (node (lf 8633913991695816810658) (lf 14832836821) (lf 3350935) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 53332287348809) (lf 3522847)) (node (lf 44533509398543) (lf 33539064487963) (lf 8265136760400524181660) (lf 3375457)) (node (lf 120407060603027) (lf 56630687883271) (lf 1630362445917274154) (lf 10604445726)) (node (lf 1482925) (lf 62128917192781) (lf 7852679253) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 14630559834) (lf 13355835527) (lf 13355835527)) (lf 96768768655502) (lf 1008925627771322520) (lf 3506479)) (node (lf 10403094675) (lf 1548349) (lf 1585320401457348688) (lf 3309933)) (node (lf 8043618172539877081226) (lf 14564335817) (lf 68727060930637) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 958569) (lf 13087653934))) (node (node (node (lf 11476770955) (lf 15704342629) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 53332555817037) (lf 3473729)) (node (lf 1252047976952643590) (lf 139100905906333) (lf 893029) (lf 3449251)) (node (lf 10671546511) (lf 1053954476615417994) (lf 1974385) (lf 133051376877596)) (node (lf 90068884478223274941366282) (lf 8929206032956583854226) (lf 139104597278908) (lf 15033876576))) (node (node (node (lf 25840603750411) (lf 138554572243056) (lf 25840603750411) (lf 25840603750411)) (lf 8929043885775664726162) (lf 123709890978005) (lf 3359055)) (node (lf 1269787) (lf 1646787) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 1335331) (lf 5436432399) (lf 64329148424243) (lf 133051511095326)) (node (lf 1417261) (lf 16443416725) (lf 3383707) (lf 128655343566906)))) (node (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (lf 25841409253391) (lf 6510288969) (lf 3260709)) (node (lf 14026940559) (lf 1414163272303001626) (lf 794719) (lf 3514795)) (node (lf 102815008776339) (lf 1035945575462789314) (lf 129207851638955) (lf 1491096)) (node (lf 1368103) (lf 62128917192721) (lf 139104664330421) (lf 15436374118))) (node (node (node (lf 92918464454791) (lf 131956025983066) (lf 92918464454791) (lf 92918464454791)) (lf 3288719377) (lf 12765570287955625000986) (lf 3162419)) (node (lf 12013756563) (lf 68723570860077) (lf 15101272273) (lf 3457393)) (node (lf 10478164998020038557708) (lf 15638012041) (lf 110016824881924623227781164) (lf 12215091228)) (node (lf 15637749927) (lf 50033618214931) (lf 2072701) (lf 11677769774))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 51133398294557) (lf 3178821)) (node (lf 100615985504407) (lf 21475328048) (lf 1941733) (lf 3391869)) (node (lf 15100797085) (lf 6241787981) (lf 1657386792527921232) (lf 95668115193886)) (node (lf 129204361732267) (lf 6241853525) (lf 3129438) (lf 15704965226))) (node (node (lf 3154370575) (lf 16443154611) (lf 139103053766869) (lf 3211601)) (node (lf 50031738724379) (lf 1745097) (lf 7584161865) (lf 12214992912)) (node (lf 811043) (lf 1504253957957566478) (lf 1666395090623021106) (lf 1490979)) (node (lf 7315234859) (lf 47834326425623) (lf 3277077) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf243dc4d70a79 0xdf243ec2490482 0x13a243fc391093e 0x13aa440c2e305d2) (w 0x1592441c17902fe 0x1ba4307488590fa 0x2122443c6510c1f 0x1ba4328488989f6)) (q (w 0x223644382de9117 0x196a447c10902a1 0x3dc158465b8bea 0x224e36b86d49123) (w 0x4243f748958caa 0x10a62148308912f 0x1a6a44cc6e90c65 0x12e234dc6d50dae))) (q (q (w 0x13ec2de46d58942 0x227630786969137 0x17de2fb86e70bbd 0x1a5c44fc6e90dcd) (w 0x12e4451c5df1143 0x1aa62f886a8914b 0x227c36948a789de 0x222c319489f8bbe)) (q (w 0x22a637486bc8c67 0x22ae2ef85650dce 0x1ad230bc5f50c2d 0x14f430e88ad8da2) (w 0x14f44568662915f 0x1a7c2fe453d85ea 0x22b60f382388bfb 0x22c641f845b0ea9)))) (q (q (q (w 0x17cc459c6f10bbd 0xaec3aa48b58c2a 0xbb41788520916f 0x22ee1cf84b89173) (w 0x221245ec10902a5 0x16ec2b2488589f6 0x1a5c35e84b9117f 0x61413a80189183)) (q (w 0x18fe36c863e9187 0x9960c482650c32 0x149a462c0ef02b1 0x2242463c23500be) (w 0x15042b54891856e 0x232e2a085209193 0x233616f888702a9 0x233e36f86e10d31))) (q (q (w 0x2346400878f0031 0x1964469c69f0d39 0x235e360867891ab 0x18dc33dc69f0cf5) (w 0x1b7c37086528c6f 0x46c00c48d985be 0x1ba434548db822e 0x192246fc69711bb)) (q (w 0x1b8432246498be6 0x1926324868e91c3 0x1fa43c288db0fd9 0x20143c9801891b7) (w 0x47408a81190f27 0x237436e48db91b6 0x1ebc410801891c7 0x1e5c403801891cb))))) (q (q (q (q (w 0x1fa43c280188f2f 0x1bb637685de8f0b 0x239e24684890611 0xb7a211c4230851) (w 0x12a4411442991aa 0x17c431a48d5894a 0x23a632b82250c6b 0x23ae24f84a91049)) (q (w 0x4c6099800f0261 0x4ce00980170259 0x23b625684a90ecd 0x23be17682ef0895) (w 0x23c626f84e10ba5 0x174a343c6d70d0d 0x23ce18485a306e2 0x1e063e887810031))) (q (q (w 0xc2231cc5f50c71 0x10643e948f58906 0x1b8436f48f78fae 0x17ce2f9861491f3) (w 0x1e3e414878f0339 0x175247dc65f05e9 0x67247ec4df09c2 0x188a3d7c8650f5e)) (q (w 0x19a42f7c1890bde 0x49c0ac462385ea 0x48c08f879291ff 0x79c1184901824e) (w 0x241604581589207 0x79c29349078246 0x22be45781889213 0x19da474c8e905bd)))) (q (q (q (w 0x243634b890b8dd2 0x184a487c6e10d19 0x51c065461391ae 0x1d7a488c28107ea) (w 0x6cc11c4913895a 0x21ac1de883a922b 0xaf415d8758922f 0xb7c44586e69233)) (q (w 0x246e163888b8bbe 0x24763fa82bb0ea1 0x247e3ab82bb0ff5 0x248639e82c70f95) (w 0x62491c4fb09d9 0x1dca3bec77d0f6e 0x249e3bb8925898a 0x20d2494c4c51095))) (q (q (w 0x8d2495c74b01fa 0x6040db492d83ca 0x15b419c8508836f 0x3ec3a8492f8ade) (w 0x1bc2498c7f50ee2 0x185630a86f18d3e 0x15c2499c8b502a9 0x1afa49ac337067a)) (q (w 0x10643dc45f18be2 0x214423188348d7f 0x1b5c36449378e96 0x1b12323c6470d93) (w 0x137c2a946c58dd2 0x24ee36c85e09273 0x24f60c480050c32 0x1b1a49fc1c903a2)))))) (q (q (q (q (q (w 0x165441946c78dc2 0x250e0e782269283 0x23ac4a2c5b10fad 0x251e2ca877891d7) (w 0x1f4c4a4c5ab1061 0x16c42d487e29297 0xb7a4a5c94b129b 0xa424a7c2230c66)) (q (w 0x127c475495184be 0x178c2f0800491d7 0x178e2ca857c8bc3 0x8e411b820b03e5) (w 0x6040c1823892a7 0x49c226495392a6 0x17d62fa864a92ab 0x192e0c384db0999))) (q (q (w 0x255e03080630a51 0x15b42b783390761 0x17402f852892b3 0x25762a0852292b7) (w 0x174a33bc8a90ced 0x15042e948a98b26 0x16ac2d784cc92bf 0x23d623f88f492c3)) (q (w 0x168a4b1c3d108a1 0x14ac454496587e2 0x175a4b3c5791153 0x4a422649698b26) (w 0x1ac636086b092d7 0x25b62ec82830ba5 0x25be10782130469 0x25c610682110469)))) (q (q (q (w 0x8d24b9c96f0bb2 0x1b8435749758376 0x56420684508d5f 0x25e61f683d492ef) (w 0x15aa4bdc5f50539 0x49c15a497d8a06 0x26061f985d892ff 0x260e17682ef08a1)) (q (w 0x197c340c6d90d01 0x1f1c11f870e930b 0x262610b8241130f 0xad24c3c87d130d) (w 0x1b5c353498b838e 0x263623c83088d4f 0x14224c7c19704b9 0x26462b5856f0382))) (q (q (w 0x108621084250611 0x26324c9c21105b1 0x259c289498d88ee 0x2656358851692cf) (w 0x1c6e391871b0031 0xbd4002893b0cbd 0x173c14185a48cbf 0x62e0c580188b4b)) (q (w 0xad22e7c3a70611 0xfc42e9493b84e2 0x208c07f874687e3 0x132e26d84ca932f) (w 0x1b0a214c4290969 0xd4422746c38d3e 0x11ec2eb49998906 0xd9c10486229337))))) (q (q (q (q (w 0x4f42e485cb07ce 0x82630486dd0276 0xd9e0a8889d0969 0xf9e228836b0899) (w 0x12d24cec6e10c21 0x243c375499f9146 0x268e2ef843d1343 0x13324d2c49b08b2)) (q (w 0x197a266c5a90b5a 0x8221a1c3430692 0xd5a104c2c701fa 0xd26226844b00c6) (w 0x161e13f85870b45 0xbfc260816b0765 0xdcc2a949a78606 0x146414d857e8aa7))) (q (q (w 0x13e42c985bc9353 0x1a364ce868c9357 0x26760848441111e 0x26b61df83b70cbd) (w 0x26be216842b0611 0x26c611d84f90ae1 0x11022e7c3a30b9d 0x154a4d9c34701fa)) (q (w 0x26d62b8856b0426 0x26de13f8283055d 0xe4c0a9889d0971 0x3ec0a8489d80e6) (w 0x25d64ba82389373 0x237e21f88df0969 0x18562ef861502a5 0x1a724ddc5470a41)))) (q (q (q (w 0xe4425b469d8d86 0x12e4486837c8d87 0x1bbe37785de937b 0x19e61c186790d82) (w 0x24ca360c8b502a1 0xe442af49bf80e6 0x270e1c684b89383 0x6da4e2c453133d)) (q (w 0x1bc434449c78376 0x1bac2ef46f18bbe 0x272e236899e9393 0x116c3e582d30e79) (w 0x11644cf49cd88b2 0x1b7c37086ea939f 0x17144e8c5df0dd7 0xbd24eac45913a7))) (q (q (w 0x1a6425a46698cd2 0x171a34cc6df0dc2 0x1a7c34446df8dba 0xe540b686fc8d13) (w 0x27660b1871c93af 0x177c15185f50de5 0x27760b1875e93b7 0x1cf24efc5ab0f61)) (q (w 0x1bac2e349e18582 0xb0414f46eb8bbe 0x1b8637089c893c7 0x10024f2c89f1135) (w 0xdc426049e78622 0x5b438e49e986e6 0x27b627d84e893d7 0x1912331c66305e9))))))) (q (q (q (q (q (q (w 0x1b8615086458dc2 0x27be1a884790895 0xbd24f8c1090881 0x1a5418686678cce) (w 0x129c2ef49f389d2 0x27de102853c93eb 0x12da34dc69b0b79 0x27e6039837f121a)) (q (w 0x1a3a4c2c98505e9 0x4ac228468f8d3e 0x1f0c4f287c693f7 0x1ba435e888493fb) (w 0x1f1c3e185df0dce 0x221623f85d28dcf 0x148c290806506a9 0x2806322829e93ff))) (q (q (w 0x280e2cd84890ba5 0x11644fa88a1096d 0x228e45184b69143 0x26862ef89a1087d) (w 0x21fa4fac31106f9 0x24842e4487f8622 0x1a2c37486dd140b 0x1cf425280fd087e)) (q (w 0x1cc0a9468b8f96 0x281e03986fc8dd3 0x132a325c2f10c95 0x61413c44cb830e) (w 0x168e27085a284f3 0xc7a267c187099d 0xbac190431f85d6 0x9de0c2827685d7)))) (q (q (q (w 0x7b2190c2ef07ad 0x60c0f741ed8306 0x7ce0c181f283df 0xd520f8c18303e1) (w 0xbbc1ea435585da 0x6e60c081b887ab 0x7d21ebc4e10b41 0x137c2a841f58306)) (q (w 0xd5e17683568aa3 0x14222aac4df0aa9 0xbbc4bc450989ba 0x259627089648b43) (w 0x161a4b0c18712c1 0xfcc2d2458789c2 0x13360c384cc8b4b 0x14020ebc17b03ad))) (q (q (w 0x13642cc450189aa 0xc6617183188b33 0x7621a7c2e5069d 0x5f413141d982f6) (w 0x68e0bc81a284c7 0x14ea29fc4d70a7d 0xb9c1e4453b89ae 0xf1617383c48793)) (q (w 0x7521e3c2e7078d 0x5e40d241d582f6 0x131e0bf84c6834b 0x22f2447c4a7111d) (w 0x5f413249798942 0x269e24589a684cb 0xd0a49fc17b127d 0x127c4de434385ca))))) (q (q (q (q (w 0x2276256889c937b 0x26b24e7c49b139d 0x126c46f49ad85ce 0x228625088a091bf) (w 0x12479c8f111e5 0x17b400245eb8bd6 0x17962f280048bdb 0x122f3c5e70009)) (q (w 0x18640c440058bd2 0x186630d81888bd3 0x62230dc61d0311 0x18840c4461d8c3e) (w 0x187e33082f48313 0xcba17ac66505e9 0x1bcc2ef432f8cde 0xcbe36b832e8bbf))) (q (q (w 0x1832305c69f0c15 0x1b64335460d8cba 0x180636c86008c43 0x18aa312c6d90c49) (w 0x1b6c2f2462b8db2 0x186636d86188bcb 0x179a30fc6db0c3d 0x1b4430d45e78da2)) (q (w 0x197636886628c37 0x12314c6bb0c51 0x1aec30e40058d76 0xbd635d82f48c3b) (w 0x18122fcc6950bf1 0x1a5433946058d2a 0x198e34a86848cc3 0x199a2f5c6950bd5)))) (q (q (q (w 0x193c31846658d2a 0x190e32786428c63 0x622f6c64f0bd9 0x63c00c41818302) (w 0x61e0c38018831f 0x620bbc1770031 0x61400c41838306 0x6360c68018830b)) (q (w 0x62327c7890031 0x1d7400c46678f36 0x19be3cf80188cd7 0x62339c7ab0031) (w 0x1cec00c46858f4e 0x1a7e3d180188d2b 0x67200cc6fb0031 0x440ce400b8016))) (q (q (w 0x5600a819c8023 0x131a0cec78b0339 0x132a263c4d305d2 0x136c26744cb85e2) (w 0x1aee1788960899f 0x16922c3c3ed0b0d 0xbc426645a589c2 0x61e1788186899b)) (q (w 0x193a0bbc78702ed 0x202c33342e185c2 0x676406819c8c9f 0x19ba333c7650cd5) (w 0x2074339466b9022 0x19ce40c86848cdf 0x1a7a342c7450d29 0x1c0c00c4695902a)))))) (q (q (q (q (q (w 0x1a7e253899c8033 0x1b4620d84150cc9 0x110c203814d0705 0x1bbc487868711ae) (w 0x27d236bc9c90dda 0x14242b846d9868e 0x1b6e49c82130322 0x171a379c0ff13c5)) (q (w 0x17c447c856105ba 0x61237dc6ef1392 0x1c7239dc0110016 0x12943dd475d82d2) (w 0x1e2e1a384428f13 0x268a3cdc90f1391 0xca4311479f868e 0x1e9e27e86228f47))) (q (q (w 0x7c23d5c9e10b91 0x8340f8480d80c2 0x3044b0c2b50562 0x17dc328499d801e) (w 0x1724448843e9347 0x17dc4e486dd121e 0x278632d82de9123 0x278e26081630865)) (q (w 0x54a4fac54b1321 0x24e2309c3830c26 0x28262b585710426 0x282e2eb82150aa1) (w 0x17b2506c87d0ac5 0x283e0aa80d301a2 0xb7a508c2c50bdd 0xdfa509c87d1242)))) (q (q (q (w 0x281e1c283ad140e 0x1df250ac4631365 0x1df600880150016 0x4d250bc3950ac5) (w 0xed42264a198012 0x1bc18a83809437 0x287e1e18342943b 0x2886252843f0882)) (q (w 0x2484511c9d10b91 0x289e3e58595144b 0x289a514c5b10f61 0x11dc24584530f12) (w 0xc2424489df0f92 0x10fa245c7b70f82 0x16bc3d8478991c6 0x1a36346843e91c7))) (q (q (w 0x1722513c52b0add 0x1e2616080ff0f12 0x1712515c2c11445 0x23e421e85790a1a) (w 0x1bcc2bb843e8a1b 0x97c2be45778b92 0x1bce4e488910d8e 0x1002448c9eb0765)) (q (w 0x34c1bd83430836 0x17cc360815301a2 0x243c22188b30d12 0xfb42eb4a2d9392) (w 0xb1c46c85c8945f 0x21f246cc59508c6 0x1302518c8d913d6 0x602448c48b1122))))) (q (q (q (q (w 0x10ac38e4a33806a 0x1f0418488910857 0x3f45164a358f6e 0x58c0b4875f0e7a) (w 0x185251bc77b0f7e 0x1d7c39e807301fa 0x1ada30ac16302d2 0x81c51cc53b0cca)) (q (w 0x1bf430a871c9477 0x185624584c1075a 0x28f630c86ab0a01 0xc2451a842b0c29) (w 0x130230ac7b70f82 0x27643af4a358766 0x3dc45a86e9147f 0x22cc33d8a069483))) (q (q (w 0xd0438e81630ebe 0xeb437e8a41089e 0x1eec448848b0982 0x1f04184842b0c2a) (w 0x2764489442b8f6e 0x3ec374442b8856 0x58c12584730ebe 0x17bc38e863b0d26)) (q (w 0x81429685330c32 0xaf416f85c90b8e 0x177c32886dd0c2e 0x12bc3bd87bf0bee) (w 0x118c3c444738b2a 0x14e429b86228917 0x185650585d28a67 0x15da349c0f7089d)))) (q (q (q (w 0x13a22bbc46301fe 0xa0c2ec47898622 0x1f2c4b688f29123 0x1f1c3ae873d1462) (w 0xc0c3db83710746 0x23ce4ef87c90856 0x16fc2ca84630d15 0x117c21f468b8e7a)) (q (w 0x3f44e48a2d121e 0x276614185a29227 0x28c4503c75d0e79 0x1cf411d88d89417) (w 0x13041b9848f0ade 0x10ac50587c70746 0x1302247c9df0f92 0x123c3e5848d11e6))) (q (q (w 0xac2247c7bb0856 0x16f246cc0f704be 0x150c2b584f9113e 0x27642ec489f8b2a) (w 0x1a41bf48f38ba6 0x28b61b5852093b3 0x28c628981ff0a7d 0xf1a3bec7c10ef9)) (q (w 0x27342ec43c7930a 0x9418c498588a6 0xc6628085bc804b 0x14061a384c50a25) (w 0x273629585410f8a 0x124e24984950611 0x17bc35c44958bb2 0xfbe1f783f09483)))))))) (q (q (q (q (q (q (q (w 0xfc612c82570ef9 0x923bec3ef11e5 0x187c1bf837d0cda 0x2302336c41f0962) (w 0x1cf438e816710fa 0x17dc46984b708b6 0x288243ec3911166 0x3f436081530042)) (q (w 0x59c0b0873d0ebe 0x1efc25b83930dfa 0x1ad429d4a218ef6 0x1074510871c8a77) (w 0x234c34785f3083e 0x19b2510c99f1166 0x15044e687c5068e 0x115422b87b50f7e))) (q (q (w 0x19b620c84590f96 0x1bf43af807312f1 0x26140b3815b0f66 0x116c39e84590f96) (w 0x19ec357866d0e3a 0x288445989c90be6 0x23ca336c87d0f8e 0x59c37e487d85fe)) (q (w 0x234c38e84b90726 0x288422d873d1166 0xce42b6466d8cda 0xb140c443398ade) (w 0xdfc012837c930b 0x19b44ef87c8804b 0x101401083828cdb 0x16642de49cd8626)))) (q (q (q (w 0x15042a583488b33 0x740d14a218f6e 0x13f4197838109da 0x1efc31482f5071a) (w 0x261200ec6a70f6a 0x16f42e384fd0cca 0x7434183c90b2a 0x14ac51087cb08d2)) (q (w 0x1eec3bd87b50f7e 0x272447c889308a6 0xf741da88b30cf6 0x1a1c2008405015e) (w 0xdf2197c3110dda 0xec2314c35f06b6 0xc0c2b5856d07e2 0x16f427c88f305fe))) (q (q (w 0x17642e985930506 0x13c03785ec8507 0xeac1c0837d0dfa 0x1dec3da856b070a) (w 0x1f041c2899087e3 0x842f6498589c6 0x28861c0837d009e 0x2bc51083f11309)) (q (w 0xc4435f84050802 0x19a43da877b0f72 0x16542de84f909fa 0xf242ba82830f96) (w 0xcbc314801d0d06 0x100420283dd015e 0x22cc34388930cf6 0x1ed43df83110dda))))) (q (q (q (q (w 0x1ee4229866d095e 0x238c3e1401d8d7e 0x101405783c88507 0x74141432f8802) (w 0xf261b68356803b 0x1f1c1f8c3911149 0x11d200ec6bf003a 0xf1223ac65d0d22)) (q (w 0x19b62bd8579016a 0x27da348c3910971 0x13ec2af856506ca 0xd941ad8512930b) (w 0x267c514801c93ef 0x288634c85c8803b 0x7600e8a290d7d 0x168a35fc353089d))) (q (q (w 0xb440f84a2984fe 0x16042914a43856a 0x291e08e82b0948b 0x68a524c3850ad5) (w 0x9ec13b4a4b8c4a 0x293e15a8a4d8566 0xcde19b833d1191 0xaca19ec33d0ad5)) (q (w 0xf52528c1eb0232 0x27bc529c44f0182 0x27be181847906a2 0x130452ac42d0e39) (w 0x1f043db85cf14af 0x27f252dc2ff14b3 0x296c2ca89fd91c6 0x297600e87bd0856)))) (q (q (q (w 0x17bc29b82bf0b8d 0x131c35186a50da2 0xdf418883fb0af2 0x1ed43df871d13ae) (w 0x29741fdc5950ef6 0x22cc36488f90cf6 0x296c3e386ed1392 0x142c3dc844b0682)) (q (w 0x1ed600e87bd0856 0x114c23e8a2b0e79 0x275e00e87bd0b2a 0xbfc00e8a590f79) (w 0x19ec1fd89fc9457 0x272445986c911f2 0xd0451587c70dda 0x1ed41ea80c1089e))) (q (q (w 0x27bc21582ff13ae 0x16543dc801d0f7a 0xfee28587cb0f92 0xe8c2478411113d) (w 0x1ed600e87bd0856 0x1cf400e875d0f79 0xef43e585950916 0x1f241fd87b90f76)) (q (w 0x1004188828287f7 0x130423984110772 0x1bb434387b90746 0xa0e00e87bd0872) (w 0x1f241418a2b0855 0xa0e00e87bd0f8a 0x14b4239c2bd0b8d 0x1f242ca82830f8e)))))) (q (q (q (q (q (w 0xa0e3e289c911f2 0xa0c229847d0f55 0x1f242ca801d0f7a 0x281a141c9c911f2) (w 0xa0c3dd83bd0916 0x1ee400e87bd07f6 0x1ecc3e587c90b2a 0xfee11d82de8507)) (q (w 0x222a141c9df0505 0x1d7424c448b857a 0x1f244f787b48933 0x1eae00e87bd0856) (w 0x171c3d9c52b0ae5 0x1cf448d82dd0476 0x10cc2de816909f2 0xc0c2ca84c10822))) (q (q (w 0x1bb4449842b0746 0x1e7a3dac9c911f2 0x114c23c87bb077a 0x10ac3d587c50f6a) (w 0x1f243dc801d0f7a 0x114c23e8a248f57 0x743de8a2b0f6b 0x1f2c3d587c90b2a)) (q (w 0x28ac22986f2913f 0x1ee444f87bb077a 0xa0c3d587c90b2a 0x11f450246f38f96) (w 0x1d7434547ab88a6 0x1ee41de801d0f7a 0x227e2dc85c88d17 0x822379c9df0de5)))) (q (q (q (w 0x5a4490420988c6 0xf52490c4c10866 0xda4225844f0252 0x1f1429685c71242) (w 0x1f242ca847913de 0x11e621583030f96 0x123c34589dd0865 0x10ac18184790f76)) (q (w 0xa0c3e5801d0f7a 0x1bcc3e389c911f2 0x1eac52b42838f92 0x1f2c2ca89c911f2) (w 0x1a2e061899c88f3 0x238c37347ab87aa 0x1f2423c83850752 0x7450587bc88f3))) (q (q (w 0x1ef414184790f76 0x1f2437987c7003a 0x1012141c9df0f96 0x27ac50944798622) (w 0x1bce0f185548dcf 0x1482373c75d0dcd 0x1c72379c5290de6 0xe8c215471d884e)) (q (w 0x1f1a3aec4c1074e 0x196c38e875d0dce 0x743de82830bbe 0x743de87b50dcf) (w 0x1ed63e587c90b2a 0x12623d9c4f90f65 0x12ec24782fd05fe 0x1ed4373801d0f7a))))) (q (q (q (q (w 0x2822141c2830b52 0x113a24cc2fd0a06 0x1c741ea46e78682 0x112c22784c10182) (w 0xa0c479836d06e2 0x1ed6181801d0f7a 0x1bf407e868d0dd1 0x5b439e845f0ebe)) (q (w 0xef40b48a3702c6 0x10ac18187b90866 0x23ca22fc01d0f7a 0x1c7422f468d8a96) (w 0x10ac3da87bb091e 0x117e3e4801d0f7a 0xea437785f11419 0x1d7426087c7070a))) (q (q (w 0x1ef414188f30a56 0xea622f82ff003a 0x304247c357089d 0x1c761a483d5001e) (w 0x743de8a550751 0x244c51f43a988be 0x27fc281864a88bf 0x28fa3aec5411192)) (q (w 0x114c459868f1366 0x11ec3dd84910e7a 0xa0c00e87bd0752 0x1efc1de845e8ebf) (w 0x117e00e87bd0ef6 0x1dee1ca82490ac9 0x1f0c27d89eb0dfa 0x17c422f87b90b5a)))) (q (q (q (w 0x1f143ae87c70dde 0x12f439e87bb0ebe 0x239c246849108f6 0xa0c3e087b70752) (w 0x277c3e4801d0f7a 0x12142408308803b 0x186c31681d68507 0x117e1c888a28753)) (q (w 0x113c1da834112cd 0x3442034481889a 0x150c2b544858782 0x1bf6529844a8c5b) (w 0x26ea3afc2bd05bd 0xb442ec47b586a2 0x2fc13b47b78a92 0x7523dec2af0566))) (q (q (w 0x15e23dfc5e90c56 0x23223e0c6ed0d92 0xeec50f47c38b9e 0x1f1e1de89e68f8b) (w 0x1f1a316c5cf0c59 0x8542eb47cb8de2 0x1a4e229869291c7 0x15da489c54d0ba9)) (q (w 0x83c0f645778582 0x92c30c863a9243 0x54c07c8a0e92cf 0xa0e141844e933b) (w 0x150419b83ef085d 0x275e2c385da9377 0x125a4eec5950b91 0x91c2f749df85fe))))))) (q (q (q (q (q (q (w 0xcdc1f7830893d7 0xc0c21743ef8a82 0xdb436d442f85fa 0x9d415a46db9322) (w 0x27f6153844c93df 0x1b324ffc64104c5 0x106425c4a058cca 0x282636985bc940f)) (q (w 0x1a3234dc69b0971 0xc0c2a8468d8606 0x22ec34e85649417 0xef4201469d873e) (w 0x28361de84009177 0x19a2324c6490541 0xf52507c2630c86 0x84c2ea4a138186))) (q (q (w 0x289607f843e943f 0x28ae39f846d0fc9 0x116c3f282d30e7d 0x7941594a3788b2) (w 0xd8c1f18622947f 0xd8e09e813b0406 0xad21f1c2170121 0x71c11a4a5383ce)) (q (w 0x295e1a3844094ab 0xad252cc4ff0a65 0x8f42f44a5b83d6 0x40c08385ea94bb) (w 0x29861b0853e94bf 0x1142531c23d0311 0x9ec15a4a65824e 0x1e02534c2b314cf)))) (q (q (q (w 0x29ae3ed80150022 0x1bfa536c5950af1 0x4741594a6f8726 0x29ae0058a6a94e3) (w 0xaca539c4f30461 0x21c11b4a7585a6 0x29e612a823494ef 0x142253dc1e70565)) (q (w 0x93c11a4a7d837e 0x2a0613d85d694ff 0x2a0e22780c10895 0x8da542c1f30461) (w 0x12ec3eb4a8784aa 0x11440f383568977 0x1462544c2b507ce 0x47c3c04a8b868e))) (q (q (w 0xdb41aa4a8d8246 0x10d2547c5290a46 0x1662218c43105fe 0x1f6c5354435940a) (w 0x29ae13a82b0940b 0xaba548c1ab0461 0x15ba549c2b3017e 0x2245374a958422)) (q (w 0x129c0a947b18f62 0x23d42264a9781fa 0x2a6e29585149533 0x24ba54ec27f04ed) (w 0x88a54fc191049e 0xda41d84aa18c72 0x2a9613d82da9547 0x171a553c0bb0309))))) (q (q (q (q (w 0x7ec49e4aa98a6a 0x2ab60f28a4e9557 0x8e2557c1b112a5 0xb7a558c1830302) (w 0xdcc2aa4ab38576 0x14a44908520956b 0xaec24387469243 0x2ae60d0893c956f)) (q (w 0x15f255dc4c50af1 0x1b1c2be46478c8e 0x2afe31c8220957b 0x882560c27f0ba9) (w 0xd0428c46338c66 0x2b1610a85549587 0x2b1e09080bd02b1 0x2b260898487089d))) (q (q (w 0x2b2e07580e711a1 0x113a521ca430561 0x2b364fd83d507d6 0x2b3e003800f01e5) (w 0x1c12568c3eb07a9 0xf3454c4ad3847e 0x28bc54c43cd8612 0x11fe4c182ff08fe)) (q (w 0x562517c19f0441 0x153c2ec4ad580d2 0x2b5e2ca88428a9f 0x14a256cc4c50af5) (w 0x1be256dc52306da 0xe0256ec07500fe 0xe542b24adf8622 0x2b8e03f893295c3)))) (q (q (q (w 0x1d2a572c3950e11 0x3ec3aa4ae7858e 0x148a574c7f90eea 0xe441bf4aeb8a8a) (w 0x21a4188838295db 0x148c56282b295df 0x25ec2ef4ac595b6 0x18ba578c2bd12f7)) (q (w 0x19ba579c1d50bd6 0x2bd643080110016 0x4400581830461 0x440058181033a) (w 0x16c0474af7833a 0x8c402d8a3295f3 0xef446f4a33846a 0x2bf609182b295f7))) (q (q (w 0x2bda57fca931465 0x2bfc1594af7802a 0x2c06188877095ff 0xc8622283eb0641) (w 0x1dbc00580110ccd 0x168a222c76f002a 0x17643b7c5d507e6 0x2c161ca86f89607)) (q (w 0x15b42b883711271 0x36408f815886e3 0x2c260618450960f 0x1eda585c6bb151d) (w 0x1dbe16885490ede 0xd5a586c2d10f79 0x30c1f3c45107ce 0x26064c085a2961f)))))) (q (q (q (q (q (w 0x254a471c8e30ba5 0x5624a9c23903be 0x153454f4b118122 0x77c2a485229627) (w 0x76c4b882b2962b 0xf5e4c083d6962f 0x260622c845b0eb1 0x15c258cc3030761)) (q (w 0x15042b64b1b8b9e 0x2c7e1a3837c963b 0x7ca590c34706fd 0xf441f34b2380c2) (w 0x237e22c88de964b 0x210a593c1270565 0x26064c0874908da 0x1f72594c5951081))) (q (q (w 0xdcc2a84b2b898a 0x2cbe16682ae965b 0x24da547c1e7151d 0x14b43b949379302) (w 0x175459685d69663 0x29de0d48a76965b 0x2cce0198039046d 0xdbc47388f5092d)) (q (w 0x2baa59ac3f30926 0x543258b3783be 0x1e8a139c27304d2 0x17142af820106be) (w 0xf23d1c5610b8e 0x62200fc32d003e 0x2740fe801f0bf2 0xbfc58c401f8136)))) (q (q (q (w 0x26e27d8560807b 0x964222409d8482 0xb4c538425784ae 0xbdc2e78498865b) (w 0x22444af449985fe 0x2cd42ec45f98a82 0x18c09648918baa 0x12bc475899e94e3)) (q (w 0x114c59ac4111633 0x2cee2e784c09673 0x295a59ec5410ba9 0x1da259fc9c9121e) (w 0x27142eb4b41868e 0x2d161d583089687 0x14525a3c11d0899 0x11643b44b49839e))) (q (q (w 0x131445386ee9697 0x1c7c2d88724914f 0x66410a892e969b 0x2d4620c8728969f) (w 0xece17f83030765 0x4940c04b538982 0x2d443924b558242 0x2d5e1a3887296a3)) (q (w 0x8c25acc5b111a1 0x10643b34b5b80ba 0x231a5afc5b116bb 0x2d6c11b48c783d2) (w 0x2d861d68adc96b7 0x2d8e0e081bf046d 0xad25b2c0e902b1 0x39c1378159045a))))) (q (q (q (q (w 0x2da6045892c96cf 0xac415981e5154d 0x2db61c887e096d7 0x54a5b7c07f02a9) (w 0x1dc2f64b7180fe 0x167c1844b738cd2 0x133e17884ce96eb 0x133235dc4db0d75)) (q (w 0x30419044cd89b6 0x154e26f85528643 0x2212077c0ef1595 0x129c4f8459b8b36) (w 0x1cee00a873a910b 0x2c4a45dc4a31175 0x12944d949f18332 0x1b6625286d89367))) (q (q (w 0x2852374c4ad0dd1 0x129c45e4a15894a 0x1f1e25287c6917b 0x22ca242c4ab0909) (w 0x65c3b744ab8942 0x2b2e47783488edf 0x1f2a1e3c2e7078d 0x5ec57947cb894a)) (q (w 0x11fe183847e95e7 0x14ca4e6c4a91399 0xbdc3ae453389ae 0x296626a8a588ebb) (w 0x1e9a55cc1791571 0x23bc38e47a789aa 0x1b5e25686d68e3b 0xd52589c49f0d21)))) (q (q (q (w 0x2dde290852300ca 0x283239dc19d0e75 0x127c5764a0d8946 0x1b0e24f86c295db) (w 0x2ab254fc199153d 0x12943cf4aad801e 0x1d7617e875c8f3f 0x222a5bcc4a90bed)) (q (w 0x16145144b7b8576 0x1c004812c9453 0x2df6229844c825b 0x13aa5bfc2070c45) (w 0x1c50c4b81898a 0x2e0e1c987129433 0x7ca5c2c3930ded 0x14740328b87841e))) (q (q (w 0x8c45ad8b869713 0x24e617e8938970f 0x15b25c5c28f02b1 0x21b25c6c4dd09be) (w 0x16bc0db4b8f8622 0x69c4974b918326 0x24e42844b938366 0x24e60308a328a13)) (q (w 0x20925cac45b0e0d 0x16c44154b978b62 0xc0c1f58a349733 0x1940f64a3585fe) (w 0x2e762918b9b8a42 0x26b25cfc6270345 0x3ac5584ba1861e 0x16c43b34ba381ce))))))))) (q (q (q (q (q (q (q (q (w 0x148c56d8554974b 0x2ea627d886a974f 0xa425d5c0151561 0x20c25d6c1b101d6) (w 0x77c11849419282 0x2ec61b486da975f 0xac25d9c1a70521 0x15342ec4bb58172)) (q (w 0x2ee61de8578976f 0x244e2a683d71225 0x17625ddc3a30ae5 0x16544324bbd88f6) (w 0x165457a486590c2 0x2c008801511ca 0x79c291486590ca 0x4400a818695eb))) (q (q (w 0x1cea5dfc4db0016 0x540c04bc184ce 0x21dc2ca88749787 0x193630e864c978b) (w 0x2f1e260836906ad 0x4ba5e4c9470eed 0x2f2e54982b300c6 0x2c260948b090561)) (q (w 0xbc417682f90de5 0x1b9e37385168de7 0x2f225e6c11d089d 0xd4c4fd4bc98b56) (w 0xacc1678bc0979f 0x99c1564bd1856a 0x21c11c4bd38596 0x2f5e13882ae97ab)))) (q (q (q (w 0x2cb45818a0b0b45 0x2f2e2238bca9417 0x2f4a348c8d30d21 0x1b1c2bd4bd38232) (w 0x282c1098b0297b3 0x2e9c109852297b7 0x2c16582856497bb 0xdc25efc619173d)) (q (w 0xd0422845098a12 0x2df61da8b7c97c3 0x27724e8c9d113b9 0x22ea467c4b5119e) (w 0x2f8e3b486f18de2 0x13ba5f2c1291465 0x106c2de4be78622 0xac25f4c53314b2))) (q (q (w 0x12a45a64beb859a 0xed432382a297db 0xa8e227844b01ee 0x60a323c1db1525) (w 0x1d225f7c0150016 0x54c45e8bf181f6 0x2fd6262883a97e7 0x2fc25fbc3471069)) (q (w 0x73c3ef4bf18212 0xdbc1d84bf98f9a 0x1e5c22d879297f7 0x7cc11a4bfd8d0a) (w 0x1cda5ffc007006a 0x2c7a600c0ff0212 0x12943c54b1f894a 0x301607e87409807))))) (q (q (q (q (w 0x19aa590cb210fbd 0x215400880150016 0x88c31b837e980f 0x2afe55f85de8c6f) (w 0xe0a309c4ad0c25 0x184a604c31100fe 0x1fc3b546138622 0x303626c81889817)) (q (w 0xdfc188834710cd 0x58c4764c0f8702 0x304e0448a789823 0x8da324c6490881) (w 0x8142e34c158352 0x30662328664982f 0x15942b0839716fd 0xe5c4c284b696ff))) (q (q (w 0x306e20e841f0cd2 0x307620e841f0cc9 0x145a60fc21515fd 0x14bc60e4c21838e) (w 0x1bbc2f8855f114a 0x19a260ec1890722 0x14a2611c46908ca 0x107c4e14c2586a6)) (q (w 0x30662348c189387 0x692613c32b0b79 0x8e11082230046 0x90416f82b90bdd) (w 0x30ae08a88d09853 0x226a616c0b3078d 0x18944cf802307ca 0x19a42f48639083a)))) (q (q (q (w 0x73c61482b90bbe 0x71c561402385be 0x14f61b2853c9587 0x24b2614c1e90469) (w 0x1ac428a492d8106 0x107420f8532985f 0x1b7444f899e9863 0x17bc611889f8bee)) (q (w 0x30ce2fb86971386 0x2b0e15a8ac3089d 0xf4c2c8851f08a1 0x30de08285e0986b) (w 0x15ba29dc61b0a75 0x5a43a3461b875a 0x94c127878e9873 0x30e607d8c389877))) (q (q (w 0x1c124cbc15f132d 0xe4c4514c3d82ca 0x31061c98704987f 0x295246ac8d50bed) (w 0x54c1508a5580d2 0x8ca322c8b50c8a 0x23ac61f4233838e 0x141458e48b5895e)) (q (w 0xcfc19d8570987f 0x310e19c88f48677 0x117a622c45b1449 0x116c451445f88b6) (w 0x31261d28b76988f 0x30da625c1630e49 0x107c2594c378202 0x313e22c85c8989b)))))) (q (q (q (q (q (w 0x17aa4bdc1cf12f5 0x110a628c07b00ee 0x15042b74c53809e 0x20bc38283ad18ab) (w 0x315e11d8241047e 0x316615d815f0e8d 0x298a62dc5ab0fa5 0x309c4524c5d9832)) (q (w 0x8142f78c23083e 0x122c36986dd0b8e 0x1ffc15e89d10bee 0x2094475878d104e) (w 0x316c4a088310fd6 0x9542b74c279066 0x82c109852698bf 0x2d161d28b4498c3))) (q (q (w 0xd3c186838d06f9 0x1b0a33ac6750cd2 0x2b041484c6388b2 0x1a7c32480cf056e) (w 0x8a43c785f908a6 0x71c2a087d304a6 0x35a324c7eb0212 0x1b040a980af00da)) (q (w 0x145414a82990afe 0x2b06262857e8d3f 0x5540a98029186d 0x229c11a80690bd2) (w 0x14540cf81c70396 0x64c497852b170e 0x272435785df0c2e 0x2adc4114c65898a)))) (q (q (q (w 0x30ec324888b0bf2 0x2d8a324c7eb0476 0x2c74497838513b2 0x14841a0864918aa) (w 0x27c4414854112ba 0x1452324c8b30cf6 0x15ec451829514c2 0x17542ec859308a6)) (q (w 0x1a7a14ac2b70b7e 0x1ae430282950a56 0x1c1415c85ef0312 0x209c11d82551116) (w 0x177c30b882f0f1a 0x1fac4e486c70d5e 0x18165ad8a84852b 0x31943c7869f834e))) (q (q (w 0x192441684c5052a 0x1aec4a5882b13e2 0x209c3ff87670b5e 0x23ac3f5878d1052) (w 0xa5641787d3104a 0x9cc0a184470269 0x8ac2fc829102b2 0x20a41298c3b0452)) (q (w 0x1f4c0f480ef0b5e 0x2d8c0448aa281df 0x315458e892f0672 0x15044ae852101de) (w 0x1f4c35d85af1052 0x16ec1ba88a481df 0x144c0cf88a709d6 0x1abc262852b170e))))) (q (q (q (q (w 0x20b437686a71392 0xb6444841359056 0x24bc2b783390326 0x1d1c5bd823b026a) (w 0x27c4077872502b6 0x20a414a85af1296 0x23ac3e987eb1002 0x3be4178c27104a)) (q (w 0x230209ac2b71115 0x36c46841438bee 0x26c1cb88ae84e7 0x222c35e88c10572) (w 0x1e3441382958bee 0xfc2324c50b0fd6 0x209c3ff89eb1836 0x1af434b850b0f1a))) (q (q (w 0x16bc41586490bee 0x1f4c2df882511d6 0x10742c989e48c93 0xe6c2958b7f0baa) (w 0x222c460809b056e 0x27662fb86bd09f6 0x209c3ff82471839 0x209447584fb0f1a)) (q (w 0x209c3ff882b13b2 0x16bc41288eb0f1a 0x309c3e98649105a 0x2572077c7b901de) (w 0x65c62d864b1736 0x3bc6138541042e 0x276603a837e8c93 0x1940f6820d1225)))) (q (q (q (w 0x316c325895d0a42 0x150407782170c92 0xeac4be41ed984e 0x1f4c2d781ec8757) (w 0x209c14a882a83db 0x209447587eb0f1a 0x904613850b0b7e 0x7b607781ed105e)) (q (w 0x7b414ac5af0fa5 0x1926520853e83db 0x19724bec88b0572 0x1ad427483d9061a) (w 0x14fc27c83a50612 0x15b42b783390e0a 0x25f411d823f047a 0x2d2428c852b06ba))) (q (q (w 0x155c62d8831098a 0x1e3441488270ffe 0x20ac0e785bf1002 0x1bb435389c90d5e) (w 0x8a1d2c7eb11d6 0x90446083970736 0x194436983a5105e 0x1e3441387ff0bee)) (q (w 0x20b43f5882511d6 0x3bc61381ed052a 0xd7435c853e8047 0x3be5a485190bde) (w 0x12520f6c4fb1155 0x1abc28c42958756 0x14ea1d2c4c51392 0x27442e38365040a))))))) (q (q (q (q (q (q (w 0x1b742d588311282 0x209c2ab848b0bee 0x1fac41982bd0f1a 0x1c9224ac50b0fa6) (w 0x122c124870502da 0x20cc0118495105e 0x1e9c4f944958fd6 0x15e429a83dd0312)) (q (w 0x274426285c713ee 0x1a9c62d88311282 0x1bb436e86af0d8e 0x125441685f71392) (w 0x1e3441387ff1056 0x16bc3f58833057a 0x304439244958fa6 0x30f24bec0231157))) (q (q (w 0x25f424a49f38492 0x13a419385bc892b 0x29062d7882a92fb 0x1faa542c07f1179) (w 0x5a43924997932e 0xb7c15d8aa38e8e 0x8ec16e8644956f 0x8c46a8651156e)) (q (w 0x23563f588230212 0xd52551cb7b1545 0x15bc29088c70746 0x27cc41748c78a82) (w 0x2adc11d88c713e7 0x23543b385f70ca2 0x125435d87eb0046 0x30e439248c78fa6)))) (q (q (q (w 0x1fac01182dd0c8a 0x57c16c46458476 0x15044f885f90bb2 0x2adc322876713e6) (w 0x231c23d85f70ca2 0x1f4c24a80230b5e 0x56c39246458fd6 0x229a463cb7b0e8e)) (q (w 0x8c42f0819f062a 0x74c0e582610bd2 0x3164150829f038e 0x272447088c70476) (w 0x231e3c688270ffe 0x23543b389971482 0x20b43f588310046 0x23563e985ab0c8a))) (q (q (w 0x1a411a89731645 0x1d9c55181530476 0x1b1c24080f7118e 0x22cc4e485f30d5e) (w 0x11ec2d7882b098a 0x20c4322882d11aa 0x8c3e987eb0b56 0x315c5514645892a)) (q (w 0x19143dc84950046 0x314453148c78fd6 0x17cc13088bd1546 0x209c3ff88b313b6) (w 0x235608481cf0f1a 0x25224b9c5070611 0x1fac01187d311aa 0x19143dc88c7105a))))) (q (q (q (q (w 0x1d9c6258022918f 0x315c55b48c7918e 0x112c2d085d291ab 0x2d241a0852b1506) (w 0x20ac35784c5074a 0x16ac41885af1392 0x20b43f581cf0fa6 0x208c23d89a311aa)) (q (w 0x1fac32287b9118e 0x8c45584950046 0x125602f8c608047 0x19163ab85950eb1) (w 0x178a3dcc0750445 0x76c1b848ab877a 0x1a8415b89e0918f 0x2f4246ac4b90566))) (q (q (w 0x4d415849498232 0xad410682da826b 0xe1405149978562 0x87411b801c9347) (w 0x27ce11d8069033e 0x2332164c64d0591 0x79c5ea464d80e2 0x2a8e13382da9483)) (q (w 0x12d2326c23f0c99 0x2e145034ab78832 0x11b45c18a069647 0x267a503cab71646) (w 0xcfc0224b638832 0xe4c1c8870e96ff 0x2f561c9870a9737 0x222a1b3c0fd06cd)))) (q (q (q (w 0x11645114c118476 0x306e03f87609447 0x8da60ec3930e0d 0x222a613c251034e) (w 0x445f74c398482 0x440974bef833a 0x1ec5b94c3d802a 0x2a5c1e183db06b2)) (q (w 0xca430b843f0882 0x228c2ef899f121e 0x2dce07e845b1392 0x25a622989690af9) (w 0x215c40987a116e5 0xd9a625c8710ea6 0xc44453436788b6 0x31661688bb698af))) (q (q (w 0x2ade55b845b1645 0xb7c591c23f0dfd 0x3186283857098b7 0xf26032851d0791) (w 0x149a632c19f18ad 0x2d2c3bc4c6786a6 0x31a63328a629697 0x11ae23584670cd1)) (q (w 0x1b02635c2c713a1 0xe342354c6d8212 0x234c4ce86d5096a 0xb5c5db46d58be6) (w 0x2676192832e85af 0x2ede3aa8c550ea5 0x31be26c84d50b79 0x222c33282b90311)))))) (q (q (q (q (q (w 0x17bc2354c71873a 0x31d6081865e98e7 0x28ea63bc5f3152d 0x17162e285c906c2) (w 0x228c48783590881 0x30aa51dc4571392 0x240974c2b8232 0x2dcc4184c79800e)) (q (w 0x209c3c688230e8e 0x2f045f54c7b8ffe 0x9fc39d4c7d8022 0x320608487cc98ff) (w 0x312662a85411891 0x1bda641c60301ad 0x3443604c858576 0x321e03d8c5114be))) (q (q (w 0x2cc2f386070215 0x181e18889ec8217 0x10fa626c38d1899 0x17aa644c4410f8a) (w 0x5844c34c8b809a 0x323e0e78a8a991b 0x324620b838d1149 0x4400580150ce5)) (q (w 0x216c40b86229927 0x8541b84c958f4a 0x116441e4c978ada 0xee432f4c9990e6) (w 0xd141c681a11937 0x121445384010696 0xc4420c8c0915be 0x1bb434386ef11ae)))) (q (q (q (w 0x17b451d8668993b 0x327e03b807b029a 0x2e862018ba10809 0x19a42ccc4fd0b31) (w 0x321c2f684550d9a 0x2e8406889cf133e 0x1b4c20c807b00ee 0x1b3637686870bee)) (q (w 0x10643668457133d 0x2e8622d89b28d9b 0xd36083834d0885 0x321e0e0820b17dd) (w 0x32863fb8ba10e81 0x54a651c7c710cd 0x272c5c24ca581f6 0x21ba653c8a51706))) (q (q (w 0x1de2654c7f9039e 0x62a655c7fd117a 0x1e4a656c2ed06a6 0x32be00a80110016) (w 0x21a2649c85d1925 0x2a1441f4cb18622 0x20e46574cb38ff2 0x32d61c986f4995f)) (q (w 0x2e545c24cb7896e 0x24dc4cf4b958726 0x11645c14cb9895e 0x217265dc4b9096a) (w 0x116439a4cbd8722 0x4441594cbf996e 0x20cc4a085c89983 0x10d61f284349987))))) (q (q (q (q (w 0x284a5cec5411739 0x121c5a382b108fe 0x32fc3934a13823a 0x32ae6558842997f) (w 0x1c4221bc303086d 0x73c4394cc58726 0x7ac2944cc78ffa 0x6740058bc29993)) (q (w 0x21f44c84bc38022 0x287e50f8b2c90fb 0xdc2665c27f04f1 0xe443ba4ccd8a0a) (w 0xe5c1cd8434999f 0x22944cf89e50da6 0x1a5a21ac4fb0bee 0x2de61c884b916f2))) (q (q (w 0x33463a080fd0fd9 0x21d44378bc515b1 0x90e121869c99a7 0x1a764dc888f0e91) (w 0x20fa240c4c50901 0x216c43a875516e6 0x274a66ac8170f4a 0x11b45c24cd78a5a)) (q (w 0x16544f24cd99706 0x30360bc8c0c99b7 0x2b7a180c3010931 0x126c62244998952) (w 0x128625089b895bf 0x18b21a6c4a70699 0x2ec5da44a7860a 0x12a62548c088177)))) (q (q (q (w 0x24ba316c49f1385 0x65c489492f971a 0x270e1f48a349227 0x2d9a3dfc17b0f7d) (w 0x135c51c4a35823e 0x14ee26b853a9473 0x192229ec4d70a79 0x260c141464989ae)) (q (w 0x128e2518c0e8507 0x2b8a1b3c49b06cd 0xb4c5094ae3895a 0x2d9e5e582b29427) (w 0x281a33cc4a50cf1 0x5ec00f449d893a 0x281e24d8b72803f 0x3132253c2f9094d))) (q (q (w 0x129452b4b73893e 0x126e24d8a2294af 0x19d2252c4a51911 0xe4c1bf449f893e) (w 0x288e02f8acc8ceb 0x2ed607580e70305 0x123a5e5ccd310d1 0xf9c1ea83eb0606)) (q (w 0x206c50687fe891f 0x26c41f4c0985c6 0x234457d866e981f 0x3dc257890117fa) (w 0xdbc4c84afb8246 0x17541f9849705fa 0x19aa1b7c19b0bb2 0x165c31143f3898a)))))))) (q (q (q (q (q (q (q (w 0x175c3468b74892f 0xa42311c19b11ea 0x13ec1214c45833e 0x3136296884a8487) (w 0x1432511c00f1445 0x1262286c90f0d8e 0x168a644c5650cee 0x11ec4cd896516a6)) (q (w 0x334e1aa852696a7 0x2e4613d8b910521 0x213c428893713a1 0x337e1da8b4699bb) (w 0x101445d83111075 0x338e099898299c3 0x1262672c52d0135 0x8545d34ce7872a))) (q (q (w 0x33ae0d3890299d3 0x1fba676c26f0309 0x2bfa3f5c7eb0832 0x27fa379c1e70de6) (w 0x2e3c4534005800a 0x24ba4ffc87310da 0x11b432245098a12 0x112677c5cb0b8e)) (q (w 0x27fc419433b8676 0x118c32249ff90f2 0x171c59485cb0b8e 0x1fbc4e587408c8b) (w 0x10644194b298ffa 0x2d3c2844cf190a2 0x33ce2628872969f 0x2afa02ac0550f7d)))) (q (q (q (w 0x14cc3d147bf89ca 0x33d607d829e8f47 0x1ff43ac8ca50ef1 0x303e607883a994b) (w 0x2132303c4c50c0d 0x1fea67bc82f0832 0x1ff43fc87f519b6 0x30a60418c2899b7)) (q (w 0x8820dec1bd036d 0x44457d42218482 0x39c51a829099f3 0x8545494a3584de) (w 0x1a46348865899f7 0x33f651a89070ce5 0x1a4615b869105bd 0x30645088a631115))) (q (q (w 0x13f467fc99f1846 0x17dc3698d018b7a 0x216c43b8869178a 0x741f887a5102e) (w 0x34164ab8ac49a07 0x1d5441f8cdf0f81 0x272c4e784c508a6 0x337e434886f133e)) (q (w 0x19ca682c1e51a09 0x79c2918ba719f6 0x2f1443a8cdf1a0a 0x192c68183f110ee) (w 0x33ee2d88cf699bf 0x250427d85330df5 0x33c43c687ff1056 0x107420c84af0b62))))) (q (q (q (q (w 0x12bc66f8cfb083e 0x16c401145338b56 0x171a681c41919bf 0xaf424585950aba) (w 0x222a682c86d10d6 0x19a40c489eb0572 0x220c4f283e50cca 0x31bc68284fb1102)) (q (w 0x1b7435383970736 0x1bb4452899f0da6 0x34162998cdb0bee 0x171c3d382051115) (w 0x1b7423484650b7a 0x1e942fb89d10da6 0x21d45e28869102e 0x313a683c877057a))) (q (q (w 0x341a34cc4590d32 0x340c2998cdb1a0a 0x31f2299c5ab0a66 0x1faa627c2b305a2) (w 0x17442904cdb8b62 0x78463e4a839506 0x2de43924c4f989e 0x27429585da98fb)) (q (w 0x31f62d88c7c8bb7 0x1d4441d8a0710d5 0x1e7440788530ee2 0x17453a8174940f) (w 0x2d3253ac1590102 0x23525a6cc7d0832 0x253a46ac05d1736 0xad415881c7056e)))) (q (q (q (w 0x19ac121801898fb 0x1a446a8c7d04de 0x90406f815902c2 0x2f8c3b34243803a) (w 0x81c04e48d58eee 0x222c35e845b0592 0x1d6c3b485f7133e 0x282a5f1c2410eda)) (q (w 0xac40f581e104ce 0x22a404e41e18566 0x114c44985f11136 0xb7c21486550cae) (w 0xadc0f0409d856e 0x7412086579116 0x30e2454c5330b56 0x1bc440e4c7d856e))) (q (q (w 0xacc158818304e2 0xd9e1b3868505a6 0x60c378caa70569 0x199c1b387931306) (w 0x33c07280db11a2 0xe6c64f82229a0b 0x229431c80d107ca 0x177c1b389e5133e)) (q (w 0x193c0bb82e10f26 0xac40e3826f16b2 0x16fc5f1809d0566 0xd9e00e82410526) (w 0xd9c335826f0269 0x60a09ac01d0482 0xd9e15982b104de 0x22a409a89830d22)))))) (q (q (q (q (q (w 0x7412085330486 0x114c2ed4135969a 0x27944cf86bd0b26 0x31f4121c01d0bee) (w 0x46409585ab140e 0x4d4299801d0246 0x4442d88afa8bb7 0x4545034691823e)) (q (w 0x2741214afb8cd6 0x9042d5869115f6 0x2de45ac409d803a 0x4d42ed809d0252) (w 0x394139409d8a66 0xa4444c8a2e826b 0xadc0e382df0ca2 0x5c1378367056a))) (q (q (w 0x904454813516b2 0x27420c8b4d003a 0x9ce63d87668487 0x4ac2d585db8b62) (w 0x1a4600e81230232 0x4a408a811f04e5 0x1a442d58b590b62 0x7404e84190486)) (q (w 0x195a121c731013b 0x195e2d58533191a 0x78666a82d303c1 0x21bc348c07f1939) (w 0x1e944178acd06a6 0x21d4007885b102e 0x195c3ba81e10b62 0x14cc00e82430b56)))) (q (q (q (w 0x23a20f0c09d10d2 0x5640b080691312 0x18ce31982de8487 0x24c18889a31379) (w 0x18cc4c48a830682 0x1dd466a899900ce 0x67c4e381bd0486 0x36c14885ab0d76)) (q (w 0xb4c16881c70e62 0xad44178cf7056e 0x9bc2d883671486 0x12bc0f08673002e) (w 0x2744348533003a 0x1dd42d58cd48127 0x48c08c812b037b 0x47c0de41e1803a))) (q (q (w 0x7843398129022a 0x24e04e801d0126 0x741c882410285 0x1c3c4c48c70813b) (w 0xd7c458845502ba 0x205c3d288a5133e 0x1d520a1c83f10b6 0x1cc4646815b16f6)) (q (w 0x7862018022837b 0x720dec1bd0ff1 0x90e45985f31966 0x1fc11384e70705) (w 0xd4c4378ca90a32 0x86c37046338682 0x1d540a982bb16f6 0x113c2438ae90caf))))) (q (q (q (q (w 0x6f43ba82430c66 0x17cc33d86390d5e 0x7445985df1392 0x21a404985330ff2) (w 0x31a45bd41bd813a 0x50c3aa841d083e 0x216c40b87a5021e 0x50e07b883f1476)) (q (w 0x50c121ccb30ee9 0x22cc2f987f9003a 0x46c32b87748287 0x22cc2f98143024a) (w 0x6f407b87f9003a 0x1cc20a1c093013a 0x340c4cf41bd82b6 0x90c0de88b10c67))) (q (q (w 0x1cc2121c8b30be6 0x2dec4c4865782c2 0x8a0dec1bd0eaa 0x11341a083d10952) (w 0x19ec4cf8453089e 0x6f43ba8d031166 0x6f633987f90486 0x90e090810d1161)) (q (w 0x17cc1218b710ee9 0x340c07b88b3133e 0x740a18673037a 0x24e04e88690126) (w 0x208c3a3845b0d85 0x1b0c4f5846a813b 0x1d1c3c687ff104e 0xfc420c841f0b62)))) (q (q (q (w 0xb4c44585f70d2e 0x50e0f282b3056e 0x17bc44582070135 0x27941f2866913d6) (w 0x1af427d88811106 0x1b4c63786ed0d4e 0x340c1f841bd8bee 0x30920a1c1431133)) (q (w 0x50c29948a983d2 0xe6c0de41438126 0x6f6452899f072e 0x6f420c85b10139) (w 0x20ea04ec5f70d2e 0x4ac04e875108be 0x2760a188990232 0x2fac1688bb30029))) (q (q (w 0x20a41378367026a 0x50e46888010e4a 0xe5e0de84190b62 0x267c123839b18e5) (w 0x2e6222fc88b114a 0xb4c3a8845f0832 0x19ac00b8367056e 0xe5c3ce880f10a6)) (q (w 0x27404985331132 0x79c13782b4872f 0x6f420c8b5888bf 0x180406b48e98cd6) (w 0x2a5c36088fb0042 0x209c3a387671476 0x268e45985f31046 0x106420e841f0b62))))))) (q (q (q (q (q (q (w 0x1bb43538881037a 0x2d8c41541bd89f6 0x20ec3a8845b0b62 0x4a408a811f037a) (w 0x27447480a501ee 0x113204ec899072e 0xb4c1b341bd890e 0x20bc67b8478872f)) (q (w 0x5644628689019e 0x21a4257808b1166 0x2e6c67d88a488f3 0x19cc07381590112) (w 0x27404984af08f2 0x12bc67b899e88f3 0x182404c813c9133 0xaec2fb8b7b188e))) (q (q (w 0x22c439881610e1e 0x4943fc8755107e 0x26607b8123021e 0x19cc08f82430c65) (w 0x26604e84790132 0x69c445823b16b5 0x7941598c4f056e 0x17b464886688487)) (q (w 0x31c223cc02101a2 0x59c3874097812e 0x182622a8731012e 0x205c3d2899f114a) (w 0x1782319cd0310b6 0x280447d8021015a 0xaec250846702a6 0x205c3d2875515d2)))) (q (q (q (w 0x22cc2f9877510b6 0x59c39844a18ff2 0xd7c5cd862d0942 0x1a5c024899f114a) (w 0x12bc1218cfb0bee 0x33dc68244a190ba 0x69c2d887310522 0x9bc16682d11926)) (q (w 0x24c29984af06ce 0x231604e8673002e 0x20fc458860912f1 0x17cc42d88170f4a) (w 0x267c452835f1166 0xf444f3882e8c13 0x114c304844d076a 0x340c4598689133e))) (q (q (w 0x128446287f90ce6 0x1dd443480930a66 0x2262049c09d0132 0x46409588b10b62) (w 0x25e2250c093013a 0x22cc51d85f30c66 0x1dd441f81310ff2 0x7e449e453381ee)) (q (w 0x2dec50086e1015a 0x14cc08d87550576 0x1b042f981530042 0x12425087f91166) (w 0x1dd442d88170f4a 0x24c07b809d0132 0x4a4458899e8943 0x1e423c4533822a))))) (q (q (q (q (w 0x205c3d2882f0c13 0x20fc51d86c110b6 0x16c445985f302a6 0x1dd441f899f08aa) (w 0x12bc67d80f70132 0x322a319c09d0126 0x54c44cc1890042 0x2dec37085f303f2)) (q (w 0x1d5415d88b30d82 0x14cc3fc8633022e 0x128433980a519f6 0x216c40b87a5095e) (w 0x3dc04e80990eea 0x2bc1e340938126 0x2d440b08c408133 0x12bc451899f0832))) (q (q (w 0x128620c87ca813b 0x116c3a887470eae 0x1c1c0b08a748a67 0x1a246708393019e) (w 0x210420c88b3114a 0x2744c085331046 0x52204ec4af0b56 0x9fc2d1805707ee)) (q (w 0xb4c2eb82b30562 0x1a5c4cf8cbb08a6 0x2d440ae80578bee 0x12bc2d5809d02b6) (w 0x27604e815b0e4e 0x1da43b384a10eed 0x16c42d5809d0ee2 0x1ce43488756813b)))) (q (q (q (w 0x224c22d8c0918de 0x312c20c899f0d12 0x9cc45986ed140e 0x2bac55141498296) (w 0x7ac4ae82b50566 0x5260a4801c8943 0x116c4c0874f0485 0x8241218cf08c67)) (q (w 0x1ffc41488270e8e 0x267c20c841f0f1a 0x52425785f70c66 0x5262d5864b0942) (w 0x8260be817f0afd 0x34418786690bda 0xef445d8a0d01a6 0x71c2958516861f))) (q (q (w 0x54c15985d90876 0x1ea443886cd05a6 0x1a242f9830f10f2 0x273c4e486af0d92) (w 0x114c376889318de 0x234c25a845708aa 0xc9432f46339166 0x22ec50680d301a2)) (q (w 0x1a24319879d10d6 0x1bb44498c6f114a 0x234c25a845708aa 0x71c54d46339166) (w 0xb4c15985d9118b 0x20c44168833098a 0x302422986331056 0x234c34484b5139e)))))) (q (q (q (q (q (w 0x18ce4e486af1166 0x15ec1e18361141d 0x33c44a0850d13a6 0x1ffc37686c91392) (w 0x2c0a286c831104e 0xb4c1598193118a 0x143445048c5989e 0x13144628cf108b2)) (q (w 0x20ac4148831105a 0x18cc20c841d083e 0x12bc00e89c90d5e 0x90a319c0490526) (w 0x90a450c87910c2 0x20ca42ac86d10aa 0x215418788290486 0x31bc22a84571142))) (q (q (w 0x1244cf89cf1812 0x1b2444988b30d12 0x14ac4ea48558dda 0x2d6c5c98cf11282) (w 0x10644148c3b0486 0x7945e984af10aa 0x18ce2d580930c66 0x273c02b81670e69)) (q (w 0x33c422c8cc280af 0x17dc36e80570832 0x29444ae82b7095e 0x24c0a4863303d6) (w 0x15e2d5864b013a 0x210c12186910039 0x12843a4883d1396 0x20dc401864b0126)))) (q (q (q (w 0x210441d88390f22 0x208c20c809d0b56 0x200c348414980ae 0x20f441d8791106e) (w 0x2d450744a19046 0x16f42bd857909fa 0x90c42184650b2a 0x1abc4fb84a10f76)) (q (w 0x27244cf86d30d92 0x20f42fb84c50dda 0x20e441b88030526 0x90e41184191076) (w 0xadc42185950dd5 0x148c528895d0a56 0x21040a4824303d6 0x24c2d5864b00ae))) (q (q (w 0x20c53c4057813a 0x10e02180a28107 0x31aa02bc5b100ad 0x2764218749126e) (w 0x20ac41684c50a19 0x228c20c841d083e 0x5262578937133e 0x12bc5fe8b6311a1)) (q (w 0x267c20c88308487 0x9bc52189370292 0x90e14984af0486 0x12862bf8325141d) (w 0x13141de8401014a 0x20cc43c886d11ca 0x31bc22a84571932 0x267c45289cf1812))))) (q (q (q (q (w 0x1b2444988b30d12 0x143445146338dda 0x20c44168459098a 0x107420f8cf11056) (w 0x143625786330832 0x19ac319c3bd1581 0x200440a881d04be 0x14341cb8a43002e)) (q (w 0x1b242d882930486 0x222a121c0570dda 0x1a4615b832518d2 0x1eb41b383bd0802) (w 0x115c410883310f2 0x273c6048c6f08aa 0x22cc344899f114a 0x228a375c6ed1126))) (q (q (w 0x250442ac4590b8a 0x107c67887ff104e 0x12bc3758419083a 0x1bae2fb86dd003a) (w 0xe14445823b176d 0x22864cf88a508b6 0x9cc445816115a5 0xadc450841916a2)) (q (w 0x1484176839706ce 0x90c28586eb0a82 0x7432580930aae 0x90e25780570b62) (w 0xad429482ed0309 0x1d42139c45f03ce 0x116c3a387570f96 0x28a45a146eb933e)))) (q (q (q (w 0xe5c16982fb0562 0x192c139850d0dd6 0xe5e121829300ae 0xe5c0a1c4190285) (w 0x90c13982930a1a 0x16ac2d880570c96 0x224c2ca8d008487 0x150443e43978dda)) (q (w 0xe141cb88431486 0x10644cf88a508a6 0x24c3dd85b11046 0x20e43c888371006) (w 0x15c3c9883b04de 0x283a375c2431082 0x11942de857b09fa 0x36c14847bb8b2a))) (q (q (w 0x2fac00a8727034e 0x27dc3dd884313e2 0x20dc4018293133e 0x131413780a51072) (w 0x1abc37686c91126 0x208a3ddc83b1392 0x20f43dd84190b62 0x192c42086eb04e6)) (q (w 0x90c02b87930126 0x2e3c50640578b56 0x1dc2121c68910f2 0x1d443968a8502b6) (w 0x22f2375c7c70fea 0x1ccc0ad87770d9a 0x21ac3fd87a90eae 0x1a2460485f30dd6)))))))))) (q (q (q (q (w 0x224c63788b308b6 0x8c20c899f0dda 0x1dc2366c057003a 0x10ec37046eb950a) (w 0x2d2428c8649040e 0x32643d6886d098a 0x1abc3fe8cc710f2 0x267c22b89cf1392)) (q (w 0x1b362d886cc8f77 0x1ea418b83251359 0x21ac45d84050806 0x1f1c3bb43179176) (w 0x228623c88bc90fb 0x17cc18787fb0f52 0x1bb436488b30d12 0x23164cf845708aa))) (q (q (w 0x22cc344804910fa 0x1e7445087f490fb 0x33c482887d0ee2 0x115c6048c6f062e) (w 0x17cc344889308aa 0x22cc376899f114a 0x16c401184190092 0x1e0a43ec6cd00ae)) (q (w 0x22860bd817d13b6 0xc2243ec5ab10f9 0x26ac46448e993ea 0x224c229838512be) (w 0x25e6376899f114a 0x1a241de84a11419 0x128637686c91166 0x12e422a845719be)))) (q (q (q (w 0x1fc42fb8697096a 0x1fdc26280a50fce 0x1e142578cdb0fea 0x180406a47e78ff6) (w 0x2834014832511f6 0x26ae6048c6f1176 0x1dda46acc6d11a9 0x1bae37587c7150a)) (q (w 0x106445989cf0485 0x257410689128487 0xaf434c47c7973a 0x16ac36646998b2a) (w 0x90e12180228d9b 0x294250c4c50941 0x1fd43c287fb0fee 0x19ac3e5866e935b))) (q (w 0xd3406a49bd8832 0x328c3e5879d0bc2 0xa419288fb0c02 0x31bc1de88bb141a) (w 0xd5814a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949416075656205592248326),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,11677712430),(15,5517063027102662613042349071278094),(17,14362820694),(18,827042477460491792596444201032),(30,123159598211216),(33,62870636635067122243977356),(42,3689686616602887684139),(43,569518311428350450714188456030),(65,1085463728873414795),(73,8855473083909187313758),(75,136129065564578778643717814935995778473999),(76,282280555275775397087943393303),(77,1657386792527913008),(78,76170591758937148277637210),(93,103366643605651),(106,281388211992500034827295162586577596145014492732424258),(119,492749472607348386295151917373951203164194),(133,1683603422718953213516427619811334),(150,837756402579759239),(152,981886983952629915),(153,878304192523108507),(154,6752197464743073595478),(161,42041176265398035444087271106410192985),(164,2810223327230622354990302631284852686393663546),(187,80273610948643),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,222108060057634),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(209,161631296610310),(210,161635054706694),(219,1035923583082487942),(220,1035927981128999046),(222,1139531116342124698),(234,10994520702001000833034),(235,10994736874783114616842),(236,10994736881380184383498),(240,103371053621235555769139222),(246,508963389050585136),(247,1053944579064430763),(248,1053937981860438154),(249,1053944578930204810),(250,1053944579064422538),(260,203417369329699),(272,1360149213027319846),(281,792729752825872427),(289,623994928298384490101971075163),(299,8892141388778314014750),(305,168229171781650),(306,513465336524537874),(313,581900129672843494267743715462),(315,1089971177462849682),(316,1089973376486105234),(321,8412701696994047139994),(330,5132046388157954950503711359869073),(337,544759813427198308464242081834),(356,37480390031619712386088988),(363,1139543211641249949),(368,80273610948675),(373,117661167575174),(378,14794739153262386675778),(384,9298244509318174744777),(391,33801038947253083342561130401299748573454094557194),(395,3813756860497249378172170579336250647883464714),(396,113652309221987349571502152),(399,126458200129735),(400,133055739748507),(406,1139531114798727325),(407,6937420966373282454330931436748870),(411,1139543212648243401),(412,132506990485680),(413,8892123369431062618246),(414,1085497267132694729),(417,247615514018863101733507317766),(420,8634067138824709439682),(422,12765628834200420605963),(423,12175328519691929477130),(426,119860459298954),(427,128656552321162),(433,3166841946426044148032764345845681046144917530),(435,58639839069354975732777094),(439,5132046388157918039014359571013788),(440,9298244509318241452204),(459,20771520166289605273591178656932552738),(466,4243233078744483184682),(468,32040223775792190040850442),(469,1085497268072161425),(473,131955691233424),(482,12470404365078758055954),(483,282280555275775397087943393298),(484,15906463915),(486,626471110534645705914879328410),(490,1089988771796639890),(491,1103514965451964596),(497,648596970684858415),(499,1053962723422060682),(503,76473450479740094625972418),(504,62128917299288),(505,69518621698681124309262435),(509,21476286524),(528,8412728726839155589314),(529,8412692696941886718105),(532,3579091739248066789424),(533,1013422079767593006),(535,123159866687693),(536,123159866687640),(538,2515301075337719083077889872822338),(539,1008925627301560472),(546,810742502202261534),(559,8670811988390866796691),(565,123314123386407213708361757),(569,1711436585663037499),(570,2515266406971510306941989988876316),(572,1115169305105090209305787530566639268858552330),(575,1139531116543705242),(576,7505387898412236316570225952514151),(578,12618090908207934595091),(581,68725785452592),(583,73148646149317537614151818),(585,9335079443521531822237),(586,1058443230822129803),(587,289712729499784032815606497314),(588,1504258906229702670),(589,563013731606028348),(590,12987642820769193140311),(591,555396320233986056471815510634630354583562),(592,86062991346867720528468784917566334074095045871878162),(593,100953940049925980071526414),(594,7017998479299053705291418459914246),(595,8892389116998885998797),(596,12322888959833321889823),(597,28723388447),(605,121510598983776),(611,194620672491619),(613,15705358563),(614,1859799),(615,16242262243),(640,13355960682703672369243),(644,76171219020333934464827560),(646,2810223327230622354990301967287634425769844794),(665,73148498552815060138041435),(669,4132561623149539852322),(670,307042076882487431396084695084),(671,13429788193594314162220),(679,1139531665762648237),(680,1080994218401956012),(681,1135037413930541228),(682,1135039063399170220),(699,7708172398800109287982643586490397),(707,16443400371),(716,931043344219136124505633226825),(717,1139544312226996437),(720,1103514963975757970),(721,134706416484532),(722,16443482301),(738,517249969260297448407461202620828797698114),(743,8892357587952331268290),(749,4908882921255018789506542283178031),(751,3539038),(752,14351864145614343323654),(753,1666400589322010674),(754,14499438098204019736582),(755,14647012050793696149510),(756,213311967035426),(757,14942159955973048975366),(758,15089733908562725388294),(759,224856839127074),(760,3481969),(761,3514655),(762,3547451),(763,3383390),(764,1139543212648267957),(766,3514641),(770,8633913992795529773222),(771,13208386732862775025751),(772,136129065564586207190647891914872957624335),(773,3514653),(774,3547421),(775,3383583),(777,3800421133035759681550),(778,9335151511563212128460),(779,3547423),(780,216060746104866),(781,1085497267669303441),(782,220458792615970),(783,14499591248083033849922),(784,3187015),(785,626470808782806145974608036021),(786,3186983),(788,1504253958830006342),(789,3186987),(790,23623114825),(792,3350827),(793,111829881547431942942285874),(794,3481903),(795,28412708573288342992797710),(796,3547439),(799,3186995),(801,3350835),(802,940910601112730732725827108924),(803,846779546028318867),(804,4575296993366718644258),(805,16242229475),(806,3468258127675641741329),(807,80273610948709),(811,131952066830448),(813,3547457),(814,14647165200672710262850),(815,2028448957264014187361744988487686),(816,3318091),(817,3318099),(818,14942313105852063088706),(819,711649014735487006),(820,15052993570294320398402),(821,1035908187906162790),(822,916177787583101432530488442964),(823,1089951383434608754),(825,1080944184179867760),(826,12322861942083848118286),(827,3023183),(828,50032745693198),(829,3514703),(832,3187027),(834,702641815480746012),(835,3449175),(836,3514711),(837,1053958323832209555),(838,1139543762806735053),(839,3514715),(840,31405039874137120480973087967675801634),(841,120410079993883),(842,1053922586415644778),(844,37783175050994961915510843),(845,4280113052794485407824),(846,86446239585475346231975958),(847,70729023460506727251017897),(851,3449191),(852,3481959),(855,3416427),(856,3481963),(861,1859767),(863,1058466873409224843),(864,51679127093270),(865,193521630584924),(866,3383667),(867,3416435),(868,3449203),(870,4665494006011789031242675885162587),(872,14942313108601580388418),(874,583941158953904205632737868802668655517710),(875,3357699279667662995487),(876,12322906983029065572432),(877,623994626214575619725585899720),(879,1855551773738893372),(880,423371354281426970),(883,109415904228889360551731242),(884,157232243359761),(885,56830298188184296022711898212233863215),(886,3440734),(887,3473502),(888,58639802099289691528446086),(889,76171182131326297667141807),(893,4612208498113818460254),(894,8929215044004330766538),(909,83572682735750),(910,73148646153823890047664332),(925,1026919683100868776),(942,76473487400253688167137481),(943,175930249535536),(951,1139543762403811501),(957,202317723664401),(958,1139543762471190745),(960,100065357152390),(962,837749804301860922),(964,1612345848116297815),(965,12765628835850292445210),(967,963869287847886934),(969,981864992377716826),(971,1008886590141939808),(973,2842718),(975,58830046847058),(977,4237642504136466491769223306672095225784582178),(979,31738103172507354574192674),(981,73148646126798443791212718),(983,1135006073687965820),(984,6715330993792620306478),(985,1085481871217631337),(986,1139539913509396685),(987,1139539913106481325),(988,1360113478899417105),(989,2810223327230622354981838527153005352968716335),(990,8929070911221921120426),(991,31738103240071243381465130),(992,522480785271013458),(993,626470506330048875623198916802),(994,284756435538809090376894529542),(995,76473487400253688703828142),(997,517970588104065111),(1011,329432215763759919269775567589906368389178),(1013,1008923976758140986),(1030,1053937981860438171),(1066,4237311748180356697353922356382311742475665474),(1074,9298248983227028275317),(1085,13429788191944845393964),(1086,4665494006011051093925733092540507),(1087,12322934004627232448586),(1088,196819561537603),(1089,196819561537571),(1090,12765561280205473407007),(1091,2629919),(1092,1035951067181686880),(1093,6308724784),(1094,19260735536),(1095,1288079525166702614),(1096,76473265980763713637466300),(1097,3449209),(1098,3088705),(1099,8264979067335235330075),(1100,247607956756606848324866293775),(1101,1693417239149863000),(1102,436897544447148049),(1103,563003286044246076),(1104,102260889903130),(1105,53332622934096),(1106,53332622901328),(1107,4243233078744483151910),(1108,1058470171944280203),(1109,13651153627726515724338),(1110,1058448728514674830),(1111,37480722275698114281439266),(1112,8855419025868775497821),(1113,3506270),(1114,6510313489),(1115,1080949679992578107),(1116,15839617219),(1117,12618090910408166268950),(1118,1288079525166702606),(1119,1657386791252656176),(1120,15200626076827186233392),(1121,8965991420966902775942),(1122,22107286374146322474783346099861870473862604578826),(1123,623994626214584604382704558251),(1124,1139543212648366288),(1125,1139543212648317130),(1126,3468258128225397555214),(1127,37783175050994961982619708),(1128,963850593868234838),(1129,3514721),(1130,4908882930624193612293442552422422),(1131,3481935),(1132,103366642786331),(1133,707150362641645626),(1134,3383643),(1135,4612122917624928157722),(1136,3416379),(1137,139104597278893),(1138,1134987379708313724),(1139,9335079445721964413122),(1140,626470506145563411690359947458),(1141,1835103),(1142,14362591327),(1143,14765744323),(1144,16980418780),(1145,1139543762471190740),(1146,9335079443522806939842),(1147,123159665098841),(1148,3416445),(1149,14315123807345938333762),(1150,16980418748),(1151,986391133402873998),(1152,842260551895662682),(1153,1058448728581857446),(1154,788217356300238987),(1155,842269348257251467),(1156,1062978718233223343),(1157,3383631),(1158,2892111),(1159,3416411),(1160,121508719665298),(1161,1139543762806472877),(1162,1040432130981970062),(1163,8929260079443331440723),(1164,138548934582331),(1165,68725785362461),(1166,1035930179346415677),(1167,1089973374874959933),(1168,8670987639222433071242),(1169,1612350795918393382),(1170,8633787858466026315806),(1171,8929278060856559296542),(1172,8634085096041432768608),(1173,8265123215508995563547),(1174,842269899086766219),(1175,1085497268004847784),(1176,8486340030308973068315),(1177,51679127060494),(1178,132505715417264),(1179,1135030266030686301),(1180,7158129430351393734795),(1181,1094477526070542490),(1182,30225580658760535538483206),(1183,32342455320769489149247494),(1184,1135040161366581334),(1185,11142315338119445266446),(1186,15034146912),(1187,1134993975368638494),(1188,68915671624569631903293579),(1189,933974),(1190,1761394),(1191,270242369075757070),(1192,100616455241779),(1193,6862977020473640075402),(1194,990912328639144095),(1195,129207784136843),(1196,8892393616199057277072),(1197,129207784038539),(1198,1139543212648317098),(1199,1139544862318485724),(1200,8633918497494601515146),(1201,986406529451376787),(1202,134706416525492),(1203,33853612518726032263757840),(1204,111834973213594453799485490),(1205,990912328639144083),(1206,139104060407989),(1207,130303873360014),(1208,103915594293390),(1209,72846377841457033391915177),(1210,96218677321870),(1211,8080642289266014240910),(1212,9335137998006356000856),(1213,3948026603128125538351),(1214,113652235435006656753975369),(1215,986391134678106271),(1216,1135026963334570077),(1217,14698438810),(1218,500916249433730844048614312445708524388418),(1219,131953073455153),(1220,131951059410991),(1221,102816283836459),(1222,8412728729038447247554),(1223,1080963428250878096),(1224,8892393619499203035336),(1225,851282596235452572),(1226,1914089222441615402),(1227,9298001285247925452954),(1228,1139539913039519898),(1229,1139544861244612796),(1230,56831352556529929865878990329846833225),(1231,53332622934104),(1232,423388948615282714),(1233,2431072534601339458591156642161997959103987730),(1234,563003285842837578),(1235,1080987620124303517),(1236,7505387856700126030729720984199195),(1237,34349102234134057675401911415474251966082929901586),(1238,12153903547658288738312437794776837536079168467394120911437882),(1239,8412728726838417309849),(1240,132505110650929),(1241,12765628834750780399645),(1242,76171219020335037466517712),(1243,134702725243050),(1244,10551960980964509982742),(1245,9335137998014879834326),(1246,599232497635822734174277296215),(1247,51679127060497),(1248,1657386792527921249),(1249,1080987619922960528),(1250,121502545199192),(1251,1035925232752582790),(1252,3407966),(1253,563003286044213277),(1254,12619077197077225750535),(1255,68725987041368),(1256,563013181648896060),(1257,563013732344250460),(1259,9335115471769533120691),(1260,12322848423588384858129),(1261,423370803921633306),(1262,1711436585595797564),(1263,8265136760399987286172),(1264,29058629680),(1265,68010194884602205730046111),(1266,522479686094930008),(1268,130307229155533),(1269,1842034376712790050),(1270,1612350795918622790),(1271,1094477525197996179),(1272,1139543212312354989),(1273,51680335159311),(1275,1630361895557636173),(1276,29319919527915766031835153),(1277,986403780672577675),(1278,8117553796212002873523),(1279,623994928446030515680660144166),(1280,423371354281492506),(1281,1139544312227045589),(1282,100067639132328),(1284,226507180802136),(1285,76473487395749536770457772),(1286,12618090910408166268998),(1288,1842040973782655010),(1289,9335142492817742848157),(1290,12765709907790410276893),(1291,1657386792527462417),(1292,981886983818403975),(1293,120960977158227),(1294,12322888963682014994439),(1295,9335151511563211866289),(1296,37783211944483109401722940),(1297,73148092724462484783751307),(1298,104575551798932480008347677),(1299,132505111232621),(1301,1135007172125270109),(1302,1062978719844114637),(1304,7383693401798483610300883088785451),(1305,7158129430352400441490),(1306,842273747377578131),(1307,6973711533054597242971),(1308,277331515939597768003812868140),(1309,436900847008981018),(1310,33853797224887238302990370),(1311,846779546028163211),(1312,8670811983992216232071),(1313,76473192009122789901680778),(1314,1103515515208163498),(1315,986391685037965469),(1316,132506990739537),(1317,213858098929670),(1318,73146911988722182323912850),(1319,8929066404872709161106),(1320,1058449279075721355),(1321,1058448728716075162),(1322,96768767647759),(1323,1558304301117038618),(1324,37783101318067909449760802),(1325,1058448728715903115),(1326,1747451634289860642),(1327,122407096840658888262115334),(1328,13429788193594314203180),(1329,1819509228327788578),(1330,986403780672577695),(1331,851283146058317978),(1332,102816485294234),(1333,1094478076094660755),(1334,1666400589322141778),(1335,100065222598737),(1336,7490215850328657715346),(1337,1049465718582927530),(1339,792729753027223687),(1340,1085463728873414798),(1341,1058449279075868826),(1342,128108541313191),(1343,1085463729074946190),(1344,1139544860908757171),(1347,1085463728604979342),(1348,66196437098682903925309578),(1349,1630361895557619754),(1350,842273196547989638),(1351,8670987648018593210506),(1352,1040428282691272873),(1353,103366643761299),(1354,1085497266528559277),(1355,1288079523287638030),(1356,76472970792326687394119834),(1358,1103514961828012178),(1359,1085497268004839597),(1360,1950085030084952078),(1362,1135011021960085660),(1363,873796744135131270),(1364,14020088509751536091181),(1365,247607957383796146830655438854),(1366,8929066404873044705419),(1367,70729023460506175280332935),(1368,7158124910807975280774),(1369,175925820260381),(1370,1135039063399309484),(1371,106391228158810043718525015),(1372,255045873673460613462607675402),(1373,13651113095330943262802),(1374,1878064824006098994),(1375,423364756406353958),(1377,896335087443210298913547182178),(1378,76171182131347188388020378),(1379,986404327542382734),(1380,1139531115805270173),(1381,1053963273782313164),(1382,599229175598864247485581377675),(1383,963870386017198219),(1384,1089992620221554834),(1386,87421510402063),(1387,1135026960717471834),(1388,13651113095330943262770),(1389,129207784546474),(1390,86871082655759),(1391,12765583798204147130397),(1392,1657386792259026961),(1393,3154370582),(1394,1008885488952279121),(1395,1008892086827352125),(1396,8855274911783164182555),(1397,1085496717980573866),(1398,1504264404458881038),(1399,827016490277817630130642173966),(1400,563001634427650090),(1401,163425616307353245215308726278),(1402,1062978719843836079),(1403,8412526042313250930856),(1404,711653962940539014),(1406,846779545692659851),(1407,7158183480145401471146),(1408,1035914781552861214),(1409,1139543762470928564),(1410,111227005224253652019314718),(1411,842260551761551502),(1412,986399381686542483),(1413,8670996655217579475082),(1414,76473487157030168680571050),(1415,8634062613231090950282),(1416,52594139911488624389079174),(1417,193521630584920),(1418,1139539913509036205),(1419,842269349196808334),(1420,6510313560),(1421,72846340947976033335263408),(1422,1139543212648366256),(1423,1504261105521393734),(1424,100953939833754847493619726),(1425,100065222205487),(1426,8634062633022300250250),(1427,986391685037899935),(1428,76170591614821958792446010),(1429,1035927977571737699),(1430,9335151511563211866284),(1431,1139513522210095274),(1432,8633787863964255625246),(1433,96768768532615),(1434,14563418204),(1435,1085496717980590253),(1436,14832836705),(1437,72846193360509896266252482),(1438,1139544862318485692),(1439,481936843349909530),(1440,981871587366625310),(1442,8892357580805304238225),(1443,990912328639144093),(1444,13355929156955920621615),(1445,9298140884736309698590),(1447,76171219020333935337275560),(1448,123159664853081),(1449,626470808745939689869910900880),(1450,8080547694432385982598),(1451,1135035757280059467),(1452,824239005419749462),(1454,963857188186169374),(1455,824245599737683998),(1456,8892344068353730928655),(1458,968361341395034254),(1459,66800641758581733673123996),(1460,842269899086880907),(1461,58639839069350577686372486),(1462,131953609941073),(1463,1288081173628837910),(1465,193520556802121),(1466,76473598022154291630325941),(1467,1062978719844090060),(1469,51681006321693),(1470,120406858768467),(1471,1049431081818857606),(1472,13208386729564038815782),(1473,1134986279256858705),(1474,702640713217220636),(1475,8744810635517526139046),(1476,130305752514731),(1477,824250551701291150),(1478,16175112368),(1479,1135033558256771143),(1480,6973693518111499796614),(1481,72846488521905530851418279),(1482,8043483056850581823569),(1483,123157584019542),(1485,131951059804241),(1486,76473450479738993033724076),(1487,215507366371334),(1488,12765628837499559469085),(1489,58639654547857848767987850),(1490,100615917846558),(1491,9298240006267967209642),(1492,1089997561312190569),(1493,4624869764775942602002249773301894),(1494,824256600089026695),(1495,1058442681200779430),(1496,623994626214575619725384573128),(1498,7158160953350030549130),(1500,13651113095330339184727),(1501,8892393620598513311920),(1502,1139540463198101692),(1503,124806650757288),(1504,8412557571359201657000),(1505,1026919682631073959),(1506,1135040163111411824),(1507,8634089657373004750986),(1508,1135007722015465502),(1509,916151800327122249307646722098),(1510,990912328102273181),(1511,1058466323049701515),(1512,68915671624569631903293594),(1514,1035907085978312785),(1515,1094478076094898346),(1516,1878064824006230066),(1517,76473487395749536770457777),(1518,9298240006267967250602),(1519,3689556004516642701318),(1520,120410617364555),(1522,66195846802871445708161179),(1523,1612345298024849446),(1524,7626495531045867648397989466619938),(1525,1139513522210095258),(1526,1245279),(1527,1026919682631098536),(1528,981870484633411611),(1529,86446239585475346231975950),(1530,8486484121854260568154),(1531,1008926170479853643),(1532,1053944579600277547),(1533,1008927826593251472),(1534,67707889381477186628796509),(1535,70729023428980979902242951),(1536,711654509138894875),(1537,1558304301049856026),(1538,6862891406993494630427),(1539,1035926881885814886),(1540,12618662935181008764995),(1541,1008893184392421391),(1542,222109200908327),(1543,111230030877649032968880176),(1544,11879039036),(1545,1085463728873529489),(1546,792729753027199111),(1547,14020088509748381884461),(1548,122408351372412926619615298),(1549,100066161713167),(1550,981863890114265169),(1551,71636012991137276994363562),(1552,1630397080600928330),(1553,123315045737123898500644930),(1554,1058470171944239243),(1555,824254950418817166),(1556,1058442681200550027),(1557,7896048723000072126550),(1558,282280555275775397087943393307),(1559,1914089222441812010),(1560,37783101318063511738794018),(1561,309515236545927159406685159458),(1562,604188190085763263703031169171),(1563,117570471193471488694116358),(1564,62128715694127),(1566,564566551012904980684949651611),(1567,9335137998015349260457),(1569,626470506366924345523415040176),(1570,100617260548135),(1571,436900847009005597),(1572,76473450479738995181224081),(1574,8634085101539662078048),(1575,76472970648196653763477643),(1576,122406174417886809864421391),(1577,104575551794423928820195339),(1578,1139543212648169648),(1579,4243233078744483291174),(1580,1139543211641364653),(1581,1441251945980854319),(1582,2535548817784198423396314041933858),(1583,1085497266528444561),(1584,1085481872895901865),(1585,1585335795895246939),(1586,6161730493406922915927),(1587,1062978719373934731),(1590,423388396711567382),(1591,25233760344),(1594,136128068440738034159215693611858126782470),(1595,1932094270001618958),(1596,981871590655615111),(1599,1103507265045233832),(1600,837769592356200475),(1601,1765458334472880134),(1602,702640710801121296),(1603,1049464069583937707),(1604,34155991790799201516257294),(1607,13355924648408021164079),(1609,1080962878159519856),(1610,8854941604723439501356),(1611,9298244509318241558704),(1612,9298212975316300472413),(1613,156546505898354161178027518096747805097990),(1616,856725236208822016331158601759),(1617,846821717517667809981486530647),(1618,708177871660773688811612520462),(1619,9297861653862831341656),(1621,86447494243346119557873678),(1622,8670956114573656211590),(1623,981883686357368922),(1624,1080990361923018823),(1626,83572548182097),(1627,12987192454206232182876),(1628,9298140883636798079064),(1630,131956764057681),(1631,106394770266968808303108190),(1632,846779545692659869),(1633,114857251112391684953653308),(1634,1089950282312065105),(1635,9298212957725321977899),(1636,1058470170803527819),(1637,1103514962096447634),(1638,76171219020334484220641449),(1639,1080950778497736734),(1640,8043618171433854951451),(1641,8707921668563799457930),(1643,4612208498113751269468),(1644,9297861653862831333457),(1646,623994928077041559123224412220),(1647,12483747926),(1648,846820508149126330986011484182),(1649,986395533261389980),(1650,13577366650333239762992),(1651,12322934004626560786446),(1652,76171182140359338062487722),(1653,8670811988390934077609),(1654,7158178974346951868550),(1655,940910601112451492505358966844),(1656,1135030265761988697),(1657,9298212923639857995875),(1658,11584825526706189361181),(1659,1080987070233444441),(1660,40213568967682161182465079300225507416),(1662,594267742891346064199224705136),(1663,2535548817784235388945355174699042),(1665,102266863099993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a404b8a790e21 0x1ccc0ad8777117a 0x26f406a87a90eae 0x115c6378c09135a) (w 0x1a24347845508b6 0x267c45286d30be6 0x27c40f985f71166 0x8c20c80930486)) (q (w 0x25e02b887d0d9a 0x1e14337869911c9 0x90e02b824281ab 0x1504290868d06a9) (w 0xd561b583548c03 0x15041b5c5210c02 0x24c43e80970486 0x1b7442a40978c96))) (q (q (w 0x16c404b42438bee 0x9ec2ee40978b56 0x1e22300c27904fe 0x14ac41d856b09f2) (w 0xe140e784c50a2a 0x229441e86a70d5e 0x210c4bc86ed1392 0x1e4441b8803072e)) (q (w 0x106442087ed1076 0x171c10287a68d33 0x165415e848b0b7a 0x17dc36e86d308ca) (w 0x1b36452899f06be 0x13ac1ce86651819 0x72c04187a70e0e 0x14ac1dc8515038e)))) (q (q (q (w 0x97c300857f0af6 0x1a9c3c888371006 0x272435786ed0d92 0x13ae42084c50fda) (w 0x22cc34480cf19c1 0x1e2663282908c03 0x25e441e84eb0c02 0x114c1af86cd1086)) (q (w 0x1e44401899f114a 0x106442087ed1076 0x8c34c801d0f26 0x69c11844eb8126) (w 0x9a43c4460184a6 0x1c9c06d8601002a 0x27c44bc81f3107a 0x1e4440186cd1086))) (q (q (w 0x21043f6883b1072 0x13ac00780230832 0x24c0118699003a 0x15e2d88057012e) (w 0x298c67f86631339 0x22944cf848b08ca 0x25e45986890832 0x16f45a482dd0f7d)) (q (w 0x175c2ec85930a56 0x17dc3698419056e 0x36e0e789c90d5e 0x15a3c4c32509d9) (w 0x8345ce40578b56 0x3c56647bf92ba 0x28fc1b3485580ca 0x26761a98acc90fb))))) (q (q (q (q (w 0x2e8a22fc45f04e6 0xc145d8415782ae 0x206c3d48c32937b 0x1ea467f49d58b2a) (w 0x16f42be832b1036 0x1bb436488a513aa 0x222c11e86d318de 0x2e3c20049e78bee)) (q (w 0x97c4f3883313eb 0x19415982b5056e 0x23924f3c8b30d12 0x5dc170866f072e) (w 0xed434589e70cd6 0x1b4c226844f18de 0x744cf85f708a6 0x194608823493cf))) (q (q (w 0x281e0078acd00be 0x1ece2de87b30b8d 0x19bc28b826f1315 0x1ecc2ca85c110e2) (w 0x1b4c36e86af0476 0x17dc4e4888b070a 0x113c1a0899f114a 0x260c43e82b70126)) (q (w 0x2b0a4c5c9c500ae 0x9bc26284530d5e 0x21e4439899f1392 0x281c4c588e510da) (w 0x260c4f3887d056e 0x2154159498b80ae 0x267242ac98306ce 0xe5c337499d801e)))) (q (q (q (w 0x193c335817705c2 0x6fc4e3856c93cf 0x2f428e8291036e 0x2884229844d089e) (w 0x283e13782b50b2a 0x8ec11e89d50f65 0x222c1c286d30dba 0x283c42f88a50bee)) (q (w 0x27d24eac01d13ce 0x114c344844d076a 0x2754419899f1166 0x117c42a82b7133a) (w 0x15c32580931316 0x3174445498b8b62 0x209c4a082b70b92 0x33c442a878d0ffe))) (q (q (w 0x1b7420f8419095e 0x15c00e85b10bee 0x286c3e0499d9316 0x20b44e884c508a6) (w 0x33c441588311282 0x267443e82b70b62 0x106402b8983095e 0x79c612498b9316)) (q (w 0x192c4c5899d04e6 0x100c392498b80ae 0x26760ac80cf01be 0xba426285ef093d) (w 0x1dda24fc57f02fe 0x127e24f88310952 0x1dc43a8807f0da9 0x127c3ce880f1056)))))) (q (q (q (q (q (w 0x19415a825f133a 0x19ec21c804900be 0x290a24fc3410d12 0xf6424f46d5830a) (w 0x19419683b507aa 0x1c440218732893f 0x5fc17484968087 0xc8c021857f0afa)) (q (w 0x8fc24f83cb0612 0x97c445823b047a 0x16415982b5056e 0x1b54627805f00ca) (w 0x23c463783b50d16 0x1b24226844f0d1a 0x114c1af83850da6 0x22942fb88b30dda))) (q (q (w 0x262c00e8983133e 0x24c4bc809300ae 0x315441640439316 0x19b445184c5070a) (w 0x29742f7868108d6 0x8ec11e86c90b72 0x209c15b888b0dda 0x1e343ff88310e8e)) (q (w 0x10e442a8a131056 0x16c420f841d0832 0x262c02b8043003a 0x174462140438126) (w 0x113c346835680b3 0x127e5c68058892f 0xadc22984290476 0x117c15b8a07092e)))) (q (q (q (w 0x260c43e864b0b62 0x24c02b898b0086 0xadc2d88a070286 0x260c4c5804310fa) (w 0xbfc36d404380ae 0x22941c283d5060e 0x50e049800f0b62 0x10a62f1817d072d)) (q (w 0x10a466383a510e5 0x21b462e875e874b 0x25a214c79d0fea 0xe943fd88790f52) (w 0x100417183250852 0x1944452899f0046 0x1bb436488b30d12 0x25e2fb86d318de))) (q (q (w 0xf441d2c9e711c9 0xed41a08143012e 0x267c229844d089e 0x15c021801d0872) (w 0xc941888428812f 0x11341da840105c6 0x1b4c344845318de 0x22cc4cf88a50ca2)) (q (w 0x50e00e80230bee 0x113c1e883530749 0x25c0a189c5089a 0x340c02b8043003a) (w 0x305c44540978086 0xba46118a110bde 0xcac1da87c102fe 0x114c2de8c6f089a))))) (q (q (q (q (w 0x267c45286d30dba 0x30620a1c5950bee 0x8c40c4819f0f12 0xd0428b81c70396) (w 0x1ecc22785c10b6e 0x1a9c3578453070a 0x229411d86d30dba 0x17dc37689c9133e)) (q (w 0x1ea443882bd0916 0x1fec435885f1036 0x72c324432b8286 0x113c1a085190a26) (w 0x1314357845306be 0x21cc4e4899f114a 0x21b43d688790ffa 0x3312195c5570656))) (q (q (w 0x272c3ab873302ce 0x8a0a1c143114a 0xd4c47283d113ea 0x114c226844f076a) (w 0x50c459899f0d12 0x15c02180970656 0x25e0218d030126 0x1cb439984810e5d)) (q (w 0x33c07281e08287 0x11d409c82d881cb 0x175c1ec854d1722 0x16fc2d083d50ba6) (w 0x271c63041e188a6 0xf3c14888e9036e 0xb8c19281e10186 0x10e42d880230802)))) (q (q (q (w 0x114c478835f070a 0x9fc54041b7876a 0x50c07281b683c3 0x31bc229844d076a) (w 0x15c4c1899f114a 0x22cc34485f70da6 0x272435786ed0d92 0x24c04b864b0f8e)) (q (w 0x3960218d030086 0x23ea0a1c90506ad 0x1241ea85e107b2 0x1dc40688357001e) (w 0x100401482e30f3a 0x50c18883b50806 0x100c20080cf064a 0x1134227868d076a))) (q (q (w 0x1a24229835f18de 0x25e44cf88a50da6 0x8c20c85f71166 0x24c07280970b62) (w 0x3d2021c04300ae 0x10a02bc333066a 0x10642ed40438b56 0x4644c0801d133e)) (q (w 0x273c47240978246 0x45465c40e58f26 0x20c2072c0e50287 0x106461588230292) (w 0xa4c02185b101ca 0x210a04bc043012e 0x200c41d8841072e 0x17dc36987bb18de))))))) (q (q (q (q (q (q (w 0x25c00e88a11a06 0x10c07b80930aae 0x20e0418ca6812f 0x25c02180610232) (w 0x236c04e40e58126 0xa4c257850d1082 0x10c072809d8b62 0x33c448d874681cb)) (q (w 0x8ec2d88419095e 0x3c03081191466 0x39404b80430026 0x27fa04ec043013a) (w 0x27427580e5939e 0x16c11c819f001e 0x16c40218061012e 0x1e4a04bc09d1a06))) (q (q (w 0x67c07240d581aa 0x35405c80bf0522 0x25e021809d012e 0x210442186cd0fd9) (w 0x39640187911076 0x27407285b1012d 0x274204bc09d1a06 0x19bc47282c708da)) (q (w 0x474094812b0d0a 0x331c4e58752813b 0x2ca448c86e1039e 0x20c00e40e5895e) (w 0x3dc030811b01ca 0x23944e586848107 0x1b3208dc1210226 0x2394170866b02ee)))) (q (q (q (w 0x1eca0a4c7850cde 0x9940348ca50b2a 0x8ec0e381f9046a 0x2464500888b0dc2) (w 0x1b742f9838518de 0x22cc59488a50da6 0x39400e84af0bee 0x46c0a480a5022e)) (q (w 0x340c04e80f70106 0x10c0498097013a 0x23441de88de8107 0x50c3c9866f11ca) (w 0x25e325895701ee 0x25043ff88270485 0x106420e841f1046 0x12bc2d8809719e2))) (q (q (w 0x20c049850b0aae 0x106446740978086 0x239446882c708da 0x4a434285b10cde) (w 0x10c4ab8097023a 0x10a04bc0830c96 0x276041864b12ae 0x21e418783bd18a5)) (q (w 0x273c22a8c0910da 0x210c36688da81cb 0x394401883b1082 0x31bc0868b4b02a6) (w 0x1a3c364893706be 0x229436985f30d12 0x17dc45986ed133e 0x8c07b84af1142))))) (q (q (q (q (w 0x10c04b809d01aa 0x27604b8d030b62 0x207c3bc8c511949 0x14ec31d8cef0496) (w 0x2540fc86190312 0x246466c86e11116 0x1b742f9835f18de 0x267c4528b290da6)) (q (w 0x12bc45085f71166 0x29409081170a16 0x192c4ab80f70292 0x20c04b809d1a06) (w 0x20e02180930aae 0x1d1c3a8830f0e6d 0x115422d8c090eae 0x54c2338478812f))) (q (q (w 0x1da43a488230d82 0x17cc04b88030f22 0x1bb436488b30d12 0x25e4cf88a506be) (w 0x17dc3698c6f0b62 0x3dc02481230232 0x11541a6830e813b 0x28ec344868f0d92)) (q (w 0x1bb44cf83bd0cce 0x19ac4688cf91166 0x16c4337864f05c2 0x3dc04e86950f26) (w 0xbb40c1409d8086 0x15044ae89570a42 0x192c0218093013a 0x12843a9409d8106)))) (q (q (q (w 0x116c3ab87470ea2 0x208a06ac35f08aa 0x20ec420883d18ae 0x25c0cf800301aa) (w 0x1b4c63785b10522 0xa4c2fb899f114a 0xdbc5814003814a 0x192c2a0895d0552)) (q (w 0x2e408f81150006 0x24c257809d017e 0xe041804301ee 0x1b0434780af087d) (w 0x1d9c45989a308b6 0x16c441187ff0e8e 0x2d640918119012f 0x107420c804301ee))) (q (q (w 0x25a04ec003083e 0x3dc04e811f022a 0x107c20e84190086 0x60414840038006) (w 0x33c22988ef030a 0x2d6420c86c1133e 0x49c094812b0cce 0xe02180f70006)) (q (w 0x16c4001853309d5 0x1f2c5ac4097933e 0x43c3c9866f0cd6 0x328a04bc043012e) (w 0x1dda04ec3bd0f16 0x302404e886b118a 0x3dc01184eb062e 0x1a2402181370092)))))) (q (q (q (q (q (w 0x22941af88b30d1e 0x17dc3698c6f133e 0x340c2d88003012e 0x26ac3ab40978006) (w 0x8c34c845b08aa 0x2adc60e40d586be 0x744f881f31826 0x1a5c369868901aa)) (q (w 0x17dc459899f114a 0x4342d8814b0046 0x29400780830126 0xc02180971a06) (w 0x8c37587e681ab 0x7445986890be6 0x35404b8d03001e 0x24c00e86990006))) (q (q (w 0x22f2072c0030046 0x235404e87770c12 0x228422a8c09135a 0x22cc34786890be6) (w 0x31bc4cf88a506be 0x1f0204ec5f70da6 0x67c2c984ef07fe 0xb540348239050e)) (q (w 0x32bc3608153098a 0x20ec4208769107a 0x27c40f98601013a 0x1bb42f986a701ca) (w 0x3c04180f71166 0x3540988d03016e 0x24c0218097017e 0x25e2d880030046)))) (q (q (q (w 0x25c2a0895706d5 0x24c041864b0086 0x73c06d86e0812f 0x27634a87850cd6) (w 0x10042eb82e30d21 0x1bf41da85a107b2 0x8c04e80630896 0x1a2422980f71142)) (q (w 0x267c452835f1166 0x2762fb86d318de 0x8ec2b88a7d170d 0x26442eb82b71116) (w 0x1c7456582ff07da 0x1a34478809d003a 0x267c4528453070a 0x20c04b80930086))) (q (q (w 0x1a34565409d8006 0x274060899f08a6 0x20c04b80930086 0x2760018d030b62) (w 0x17e42ec811705b1 0x2a7c17684470306 0x25743e389570a42 0xc04b809d0a82)) (q (w 0x10c049864b0106 0x295c3b940038b56 0x20e2628a8a8087 0x2fb204bc3c11935) (w 0x23b404ec8eb02c6 0x79415a40bf8b62 0x3561378a428183 0x36e007812b1599))))) (q (q (q (q (w 0x396181836d0df9 0x43e26e84df0ad5 0x25aa08dc28d0569 0x12b43b0413187a2) (w 0x58c38f40bf817e 0x27604e80be826f 0x1afa05fcacf02b1 0x30d44f74143824a)) (q (w 0x6de1248a168293 0x90e37f877b0fc1 0x19ca13fc52d0a2d 0x2dda170c11f0246) (w 0x2742fb430f8a82 0x1da43cf8772862f 0x274084843e8657 0xcd604e848a8667))) (q (q (w 0x1c4a1b5c09d0f35 0xdb604e8b8313b2 0x212a1b7c09d113d 0x1dd21cbc09d167e) (w 0x27445143a59662 0x10a6626884c8783 0x20fa22fc0750031 0x150419c44798722)) (q (w 0x122e17e89de8903 0x239a24bcc01053d 0x27425a4425884a 0x12b604e888a8943) (w 0x12d613681db0e75 0x3332275c39313f1 0x1bc085450d8322 0xdfc21e8a570096)))) (q (q (q (w 0x12dc34b890b11ba 0x1be04e83470726 0xac2085c09d09d5 0x30b225ac2b3096a) (w 0x10741e344eb883a 0x176e1298c148a67 0x60a214c42910a1 0x27437645f783ca)) (q (w 0x18ee18b86968c13 0x1dca348c09d1341 0x22444c846999682 0x42a35fc8fd0a82) (w 0x2740a8410b868e 0x55604e815482a3 0x12e2200c09d0801 0x2740a944b9813a))) (q (q (w 0x53e04e814e82a7 0x10fa220c09d0881 0x27421e443f813a 0x12de04e84b6887b) (w 0x1012259c09d0965 0x2742034405813a 0x100e04e8402880f 0x2302221c09d0885)) (q (w 0x2741bf46cd813a 0xe0604e838086ff 0xe0a1bec09d06f9 0x2744664383813a) (w 0x1b6e04e89328dab 0x26e2375c09d1235 0x27437d46ed813a 0x177e04e85de8df7)))))))) (q (q (q (q (q (q (q (w 0x22ca3c4c09d1391 0x274377478b813a 0x9604e80248ddf 0xcba3cdc09d13b5) (w 0x274360432f813a 0x15de04e85768d83 0x18a23d9c09d1439 0x27400e4629813a)) (q (w 0x1eee04e8aee803b 0x2bc23f3c09d1149 0x27451247ff813a 0x207e04e88a69007) (w 0x1a6a3e0c09d0f81 0x2745bd469b813a 0x215604e89e49057 0x18da445c09d1641))) (q (q (w 0x2744e94637813a 0x228604e8bf2913f 0x2802451c09d13a1 0x2744bd48a5813a) (w 0x22ce04e8c46914f 0x27ca460c09d157d 0x27451d48c5813a 0x1b8604e86e0919b)) (q (w 0x26fa326c09d0c99 0x27465b48d5813a 0x237e04e8c3891bb 0x335a21ac09d0869) (w 0x27466e48eb813a 0x19d604e867491db 0x32fa34ec09d0d39 0x2744e54905813a)))) (q (q (q (w 0x233e04e88ce9237 0x24a001c09d0005 0x2741f84093813a 0x7b604e81ec87e3) (w 0x2dba499c09d18d9 0xcc11c409d813a 0x25061378289030a 0x28524bccc770f15)) (q (w 0x8d400e497b86d6 0x267603480751317 0x72202c6890809 0xd40dc499f846e) (w 0x128c41641b9846a 0x126441144a3868e 0x223c60249a19076 0x1cc0aa49a382a2))) (q (q (w 0x2acc44381529357 0x115c25b488781f6 0x92438849ad870e 0x26fe07d81529373) (w 0x2aaa4e2c11d17a1 0x88c0558051004e 0x18e40aa8153044a 0x153454a49c78c2e)) (q (w 0x243648684b69393 0x271e32d89c705bd 0x272e06e80d90cdd 0x29fa4e8c6170bbd) (w 0x48c52d49d38116 0x24e6007893893ab 0x25d24ecc1c70dc1 0x8ec25649db83ce))))) (q (q (q (q (w 0x80610085ee93bf 0x27524f2cb670a4d 0x1aec5478907051a 0x4a405e83e693cf) (w 0x8c424a823893e7 0x12560f282891782 0x79458b89750021 0x148c2a28ac493eb)) (q (w 0x27e61de86908a8b 0xe8c253850511d1 0x1f0a1d1c2fd0606 0x1a2450644a792e6) (w 0x23a61de84428f87 0x27fe33e861702a5 0x46008800b1755 0x720dcc1b90461))) (q (q (w 0x1acc29f4a018472 0x7c403280da940f 0x283e23d871c81b7 0x7250bc48d0d19) (w 0x15045654a1b915a 0x12f43ae4a1d8a96 0xdfa3aec47b11ce 0x2a641a080f713fe)) (q (w 0x5c00c49ff8896 0x36c0f740198026 0x7be1a0838281b7 0x2886260838506fd) (w 0x10fa512c123189d 0xef4203443f877a 0x1a744d187ec9453 0x150445c88908d3b)))) (q (q (q (w 0x14841b48b769347 0x28be2f886ee86d3 0x12b251dc06306a9 0x17c445f4a3f856e) (w 0x1a2420348bf8dde 0x1b1c4b4832a94b7 0x1d9c3bb8789077a 0x128e251837e92d3)) (q (w 0xef453acabd0f11 0x110c1a68c7494fb 0xc2c487846108ba 0x1b5c3c4879f0626) (w 0x134c3e0430b868e 0x5fc28c431389b2 0xb8c185434d82f6 0xd341de86d70626))) (q (q (w 0xb8e1a387890d5e 0x110c0a7837b080d 0xc2e27a864a829f 0x1bba189c8d70ddd) (w 0x1164250434d932a 0x1186282857088bb 0xbaa4cac07f138d 0x1fc0a942eb806e)) (q (w 0x2a0e35886ee9503 0x14b436fc3170dbd 0x2a560618276950b 0x24224cac9950bbd) (w 0x17522a3c54706a2 0x25724dbc2cd136e 0xcc41754a9b83ce 0x6ac230823709ee)))))) (q (q (q (q (q (w 0x307c1b842eb8a0a 0xc5c36943318ada 0x9631080248a0b 0xaba1a6c3470699) (w 0xf02310c2b1101a 0x231c198480d88b2 0xb3c1658af68663 0x2a8e1de8c02918f)) (q (w 0x1dda555c7d50fbe 0x2a8e3b487731546 0x2bc1ed804f0cbd 0x1a3c4668803110a) (w 0x1e2c2f981530042 0x2c6419480fb0d82 0x72c49e48038782 0x54c150804d0042))) (q (q (w 0x23843c585f30d82 0xc4c36c42a18f12 0x3a455687808db3 0x13da074c5a901da) (w 0xf0249ec5a7099e 0x10143c54ab788da 0x16ca55ec311080b 0x2a2c3ea45b38aea)) (q (w 0x1f5a560c4c5157f 0xe4c3f381370832 0x1c7a561c1370fae 0x2b3637f8ac582c2) (w 0x9142f74ac39586 0xe4c25b846b1566 0x1a5c3168ac50dfe 0x1f3c3ec83170ca2)))) (q (q (q (w 0xdac52b4ac58efe 0x1f54547845b0fbe 0x1f5c56287cd024e 0x3dc00384cd026e) (w 0x2b0c3e980ed02b2 0xe4c3f34acf811a 0x2bbe0ad871e95a7 0x2552567cacf0e7e)) (q (w 0x114c22d87d507a2 0x1f54547888a95e3 0x242c33a834112c6 0x1bfc57884b70d2e) (w 0x56403487b10112 0x2a3455680e90f02 0x2bbc39f8ac50f9a 0x2b0c3e984cd159e))) (q (q (w 0x4dc3eb82170aea 0x1f5c1c98acc81d3 0x16a447b87e7026e 0x4dc3eb80e90fc6) (w 0x13362ca889e81d3 0x17a23d8c5411211 0x113244fc2df048a 0x2bfa484c44b14e2)) (q (w 0x1b242bd8593143e 0x14a44378609098a 0x97c43a864b00c6 0x2a4c1578bd70ce6) (w 0x206443e81b310d2 0x13143e040638362 0x20bc43a883f077a 0x16c42d585930252))))) (q (q (q (q (w 0x7944378b2d0ce6 0x21a403181e703b6 0x6c440c887d0366 0xb341688c9280c7) (w 0x1f02031c1a700c6 0x19cc26280c5076a 0xad452981e510de 0xffc3e0496390d2)) (q (w 0x21bc262881f0d82 0x258c07b82a9174e 0x21d45e28cfd0eea 0x16c42d586bb105e) (w 0x21745e08c930502 0x18c0d881a7033e 0x20fa1ffc1b310d2 0x25c45f2806912f2))) (q (q (w 0x1d5410682111032 0x6c41708775059e 0xa2c15a42cf87fe 0xffc10682cf12c7) (w 0x6c440c887c859f 0x46433943ff859e 0xa2c1574119822a 0xaba4b8c2cf03b6)) (q (w 0x27e443a406180c2 0x118c2d885ab105e 0x1843398129107e 0x69c42e89711782) (w 0x3dc167806310ee 0x6c41ff81190eaa 0x8ec51f887c80c3 0x206411c823100b6)))) (q (q (q (w 0x18e0f2800700c2 0x282c08cc6c91795 0x240c11882a50c12 0x46430442cf84be) (w 0x184c3ba411997b6 0x1a404680f70682 0x22b40f38a7b0a52 0x28fc32588690232)) (q (w 0x97c0c882cf0476 0x84c2918118859f 0x324c0ed82310422 0x192c2d8882f059e) (w 0x97c03085ab0b5e 0x18c137867304ce 0x302030c0610522 0x39c075867305c2))) (q (q (w 0x1b043ba406380c2 0x33c03182b501ee 0x1b543ba406380c2 0x2504034823b0116) (w 0x18c14482390462 0x1840678819056e 0x18c14682ae80c7 0x277c11b406380c2)) (q (w 0x30603082b7051e 0x33c06080690db5 0x20640f28bb50eea 0x1cc2060c06300c2) (w 0xac405c867301c2 0x30403081e5051a 0x2a0c28c406180c6 0x3061b2853a80c7))))))) (q (q (q (q (q (q (w 0x4664ea81eb1499 0x160c15885a50899 0x93c00e42138b0a 0xb3e2ca857a851f) (w 0x24ba170c1c70ffd 0x13da1ffc1910a9a 0x94c548431d863a 0xba428988128b0b)) (q (w 0x81406042e585ca 0x4a434583e68b4b 0x10407a4613801e 0xebe4d383ae8083) (w 0x1a2e62a81c11191 0x4d2409c2d31981 0x2ea42b2413581c2 0x240e0f58afc9193))) (q (q (w 0x724a0c07f0705 0xd04349497180fe 0x269e127873a8d27 0x287e13386010462) (w 0x1dd2526caa10bbd 0x24a44244a71960a 0x2c645be84029253 0x28a2201c6090d0e)) (q (w 0xb442a74a838622 0x28bc2b2448d891a 0x28be56c883c8a9f 0x15f62be83bd1082) (w 0x1daa4f2c1eb13c9 0x2b944264a8d9696 0x2f643c44ac39736 0x249e3bb8771124e)))) (q (q (q (w 0x1ff43ac89bf0ef1 0x1a44e889be958b 0x27464e888bc959f 0x1bfa56cc3950701) (w 0x1a7c57b4ae580e6 0x2bc61da84008d3f 0xbaa57dc2a917c9 0x65c58642eb84a6)) (q (w 0x25ce4b98b1a95fb 0x2c1618489351675 0x108623d84211675 0x12e2586c4190941) (w 0xc445784b218832 0x234075815895e3 0x38c0204b29824e 0x2cc605d815881c7))) (q (q (w 0x2baa523c2d3148d 0x120c3464aeb83c6 0x24e600989388907 0x3920eec1dd13a5) (w 0x3c4f940e586e6 0x35600780d486e7 0x26424dac10f1369 0x23f44484991821e)) (q (w 0x129e0ca84a69123 0x421d1c3050745 0x5ec1d44011833a 0xea626a8a3c833b) (w 0x25a47ec12313e9 0xbfc1d7409785ce 0x4660078118875f 0x27fa4e9ca5113c9))))) (q (q (q (q (w 0xbe41d149e591ea 0xe8e0958a2285f3 0xeba47ec08b11f9 0x79c2a243038606) (w 0x151648189d2875f 0x54a037c10b00dd 0x42e038823f111a 0x2efa446c2130b21)) (q (w 0xea24e9c2d1059a 0xafc55443a9847a 0x10861e58420857f 0x15442d585b101c9) (w 0x27d6462892293e7 0x1da2251c4a31341 0x2adc38a49a19156 0xc4c67349ff8e6a))) (q (q (w 0x28f618984a29447 0x2c620f7c31103dd 0x245a528c7e719b2 0x15f653a86c70afa) (w 0x1cea363c95b13b5 0x1b1c54741e183c2 0x15562aa8b768d8f 0xda42b78c870ad5)) (q (w 0x300a2a1cadb0a86 0x33440a949178212 0x3c04748a19142 0x2d5c4214aa98012) (w 0x2cc1ed83c6967f 0x200e22d8802878f 0xc3a5a0cc010dc1 0x17cc54045438a86)))) (q (q (q (w 0x1fc3ba4a818f16 0x1d0416387fc9687 0x94c4d349199232 0x4a413a8148934f) (w 0x2d3618884008293 0x2b462278ad108a1 0x2d5e20083110fb9 0x308a5acc9870959)) (q (w 0x2d6e25084b9071a 0xb7c2e582050bd1 0x2d9e0fc819c96c7 0x2dbe39b82bb092d) (w 0x4fa1b1c32906c5 0x17fc2f780c70406 0x3222063c2f50cd2 0x1cc642413f89f6))) (q (q (w 0x17fe1a3837e8407 0x1fb407e8c010e81 0x2a5c38a4b7197e2 0x1ba437f4b7980fe) (w 0x2df63c585f316f7 0x1b825c3c23f1055 0x280c2534b8d839e 0x32043ea44a78a82)) (q (w 0x2e66303866a9407 0x2e6e43a877b0e21 0x1da43bb8b011451 0x2e8e1298c3e9453) (w 0x216c40b8989138d 0x1fc4bc48178f4a 0x1dd441f8755174f 0xbfc2d186149757)))))) (q (q (q (q (q (w 0x29f4438461585fa 0x1d4253ec34d105a 0xd225d8c75510aa 0xabc2c387b7091a) (w 0xbec16885d9041e 0xd260cb88e30b46 0xc0c1d9816518f1 0x1c9c5bc89688607)) (q (w 0x17cc21583b302da 0x2bcc53e442b8f16 0x1f453a87270786 0xecc0a98ba902da) (w 0x245403089270abe 0x17c4172842b042e 0x1e2c37786af0be6 0x28944a4805b0f12))) (q (q (w 0x644181818d0092 0x123414981f70332 0x97c549852b0b26 0x83c15980f7055e) (w 0x17642a687b70c2a 0xe142d182fb05a2 0x65c47189650982 0x334a024c5b10692)) (q (w 0x12342a481e30a8a 0x636024847b05a2 0xb9616881971605 0x1bbc2f881b70de9) (w 0x20fa181c16302ca 0xc0c417887513f2 0x2a4c229812f0b62 0x1d4a097c2b301ee)))) (q (q (q (w 0x25a452b807f152e 0x1e2c2f98789121e 0x17c45d58241181e 0x16c44b786ef003a) (w 0x3dc157825f08a6 0x4bc51282b300b6 0x634172852b041e 0xb44024849108f6)) (q (w 0x20ea024c1910332 0x4be41e88230c0e 0xef44fc88d914e9 0x244c2d78048831b) (w 0x992024c5ab05a2 0x4f409d81fd0152 0xaec37040a98c1a 0x1f9a0fec0ff027b))) (q (q (w 0x14a2107cb19172a 0x9960f382f105da 0xb961ac83610a25 0xc0e3fb84c50fe9) (w 0x1f9a1a4cb2b0fbd 0x120c1f743b38832 0x3154345825a87df 0x12364618a528857)) (q (w 0xc3e2a08a2d061d 0x2a2c02883150cbd 0xb9419283c30776 0x1e7c2628a570706) (w 0x1ac446b83470bfe 0xf0e3c5868f0dde 0x2dfa2a2c38d0781 0x5a437a41c38386))))) (q (q (q (q (w 0x15365c982368a93 0x1c44038c071138d 0x1c22afc81b0eee 0x23c40f04071847e) (w 0x15ec1de8ad68b0f 0x2ee441345a38afe 0x1364269883710be 0x1c1c45587128c1b)) (q (w 0x15f62be87888c2b 0x21ac43c8ce510e1 0x1c2c319870c9157 0x2f0414848d98e0e) (w 0x245603885de91c7 0x9e614885ab04f1 0x252607a81930195 0x6c40ed824f0461))) (q (q (w 0x25be075812c92d3 0x28965298aa514f5 0x263a516c3750a2d 0x22fc3f3498f8326) (w 0x16e424d4ad78482 0x16ec3d14b2b9632 0x12cc2ac84cc8f47 0x171a259c3170d2e)) (q (w 0x1ce43a685591422 0x171c10085628ab3 0x13fc611855914b2 0x1d0c39c874d0b7a) (w 0x1b4c35e84650b2a 0x1e8a100c3170dba 0x1af436e8201083e 0x1d0c39c874d062e)))) (q (q (q (w 0x8063a584650b2a 0xc5c35e86dd0f45 0x16543a187390e9a 0x1d2c20e841f0ab3) (w 0xc5c2598a0896f3 0x16543a5820116f2 0xee42d687468403 0x17bc35284c70f82)) (q (w 0x1d34266853914b2 0x165447587430e72 0x14142ca88550b7a 0x12ce2ca85571762) (w 0x13fc19482dd0ac9 0x246457a873c89ff 0x5b439b86f700e2 0x1c543e084c302c6))) (q (q (w 0x14ac27f855907b6 0x177c45184cd0d7a 0x23ac3a984b3062e 0x16fc3a187390e9a) (w 0x6da1edc2010b2a 0x1bdc12484ad0b86 0xf6c18b86bd02da 0x148a100c7150402)) (q (w 0x3fc47443db99d2 0x79453344b3868e 0x2b8227fcb6b11fa 0x2a2c3d045058cee) (w 0x30da291c17b02fe 0x1b60aa815100da 0x156c2ae8c310d35 0x15760b589b88ab3))))))))) (q (q (q (q (q (q (q (q (w 0x79c1ed8bdd0de5 0x19de2438bcc87b7 0x1f2411f816d0e21 0x58c2af469b8e66) (w 0x1f2442f87a902da 0x157e2ef869b0e66 0x1a6e36080af0885 0x206c3d482411329)) (q (w 0x1a6a352c7c910be 0x1a6e3c5868f0206 0x298a379c1670e65 0x2ac4a080290bd6) (w 0xf8406340f981f2 0x1eaa063c2c70b92 0x23d424087e30b62 0x15141c380c710f2))) (q (q (w 0x114c1f58b190782 0x3e41a0844f08a2 0x3f44df88410ff6 0x3dc05586f30eae) (w 0x2b8c4e381530476 0x17cc33d88f900fe 0x1e2c3c485df0c16 0x218442f881b0f52)) (q (w 0x157c42787c9103a 0xdfa063c6a510ea 0x11341a08453121a 0x1ea448a40f988a2) (w 0x1c443e4885f1036 0x272448940c7818e 0x58439943e18856 0xd8a063c0c70eee)))) (q (q (q (w 0x1e2c48d8ab70c16 0x10644a543eb88da 0x157c42787e70857 0x157c42780c7198a) (w 0x151620c83f0818f 0x22ba2afc5af0fc5 0x218427f436186c2 0x1b52352c0c7103a)) (q (w 0x276c67580690476 0x294c52782b7092a 0x3c067886114f6 0x22b224ac0c703ca) (w 0x294a01cc0390066 0x20743378aa70172 0x1dda36ac0c70072 0x207443084ff092a))) (q (q (w 0x125636a80c70072 0x16c4ab830b1159 0x16e06386d5092a 0x1ddc07b80cf0d81) (w 0x26ac3bb430b8246 0x31c4968b690e22 0x13fe14487e2892b 0x8e427f8a3f0559)) (q (w 0x1a943bb86db00d2 0x1e2c2f984950476 0xc2c06381e5019e 0x2e440e86f0855b) (w 0x1cca185c2ad0cde 0x92c25644959396 0xb4c43c852d0a6a 0x297c07e863d0eae))))) (q (q (q (q (w 0x1b6c46a815100fa 0x31c10b881b0f52 0x3f63c585f3056e 0xd3407e84950eed) (w 0x21c406783731082 0x2dac18581c700b6 0xab433780b9018e 0x1c24a405b903a)) (q (w 0xac414687e281fb 0x2ccc11d84ad056e 0x33c36080f7018e 0x16e02d80fd0eee) (w 0x8d207ec4f5166d 0x3ec16080c713b2 0x1fec43c87570eee 0x54411d833482a3))) (q (q (w 0x1ddc56787fb10f2 0x1cca0a8c7fb0eae 0x14ac62f424b82c6 0xab61c88ab6851b) (w 0x1ccc0b08cc5156d 0x542185c757109e 0x21e40a8830b0496 0x16602c895e82a3)) (q (w 0x268a185c44712d9 0x22442b744958902 0x95430d44ff8672 0xefc068814e8c37) (w 0x20c42d887e2829f 0x21c21dfc7e70832 0xd0453d82b31842 0x114c2e18bcd023a)))) (q (q (q (w 0x10ac4e78b191082 0xb1c3af87570ff6 0xc5c32880c710f2 0x12b415b86ef0d62) (w 0x1b1c1038a7c8b87 0x164c12f8bc11082 0x1aec2eb82911426 0x16bc00181b10b62)) (q (w 0xb240fb81fb0fc6 0x218442f87a90272 0x16fc25682b7018e 0x7de02d85c30526) (w 0x1994367859910d5 0x1f8c0c485ef0b5e 0x224c42f881b0f52 0x1d5c23382c30c12))) (q (q (w 0x170c2df84ad03ee 0xefc58c835f08a6 0x64c0cb81e083ef 0x3840d882790522) (w 0x16bc00141e18012 0x1f8c39981e10587 0x218458c845303ee 0x7de21585c3018e)) (q (w 0x8b401a80030371 0x8d40e38a2c845b 0x13cc43584ed045a 0x1bbc35880c7037e) (w 0x15c427c856f0a56 0x1824353839110ea 0x21aa116c3bf070a 0xdd427682358abe)))))) (q (q (q (q (q (w 0x8b411881c70a2e 0x14ac37786b1018e 0x13e462a88710ade 0x1a9c1c888750ae2) (w 0x8ec1df83850c12 0x21c662422d83ee 0x8d427187e30006 0x31c116819f046e)) (q (w 0x8b60fb823b077e 0x31c04382c30fc5 0x199420e8b18846b 0xe741cc81891832) (w 0x6cc00142c9848a 0x8dc3f183758362 0x1c44063823b046a 0x7dc11688790592))) (q (q (w 0x1ea440d885f077e 0x8b624a8c5483ef 0x290207ec0fd0461 0x157419a4235836a) (w 0x93c07e415182a2 0xfec51340fd83be 0x1fea164c8790b96 0x31c43c83db02a2)) (q (w 0x157c32581f7109e 0x1d7459d40c790ea 0x15044c882ff066e 0x21844d7873282a3) (w 0xe660fb884f103a 0x3fc0fe80a9053d 0x17d442f87fb123e 0x1dda054c7570bbe)))) (q (q (q (w 0x19ec24c80730496 0xe142af886b0f16 0x213c1d687111296 0x27d424c424b83ee) (w 0x1af433d86a71192 0x21d418b878b0c12 0xe144a583110496 0x1cca1cec55f10d6)) (q (w 0x13ec5cd83bf82da 0x157c43581f7109e 0xc5c35e83fb8aae 0xbf42a589908857) (w 0x3dc56a877688cf 0x295c4d983110706 0xc3c438894b068e 0x19ec2af886b0c96))) (q (q (w 0x12443ab84530d1e 0x7dc427847b1082 0xfec43a405b80b6 0x11ec42080a900b6) (w 0x213c26084530922 0x1af43c5839d03ee 0x119c1cc405b862e 0x21d402d855f073a)) (q (w 0xefc388405b8856 0x7dc42788ab0492 0x21d418b86bd00b6 0x2a602d80c70abe) (w 0x1d5c16380e50c89 0x264421381690a56 0x1b741cc82fd0e66 0x2a402d88790abe))))) (q (q (q (q (w 0x12fc18b81f7109e 0x1cca063c1f7109e 0x16c16440e582d2 0x114c18b86dd0ca2) (w 0x213c063824b0982 0x3943ab40c783ee 0x16c43c80c7058e 0x16e05481f7109e)) (q (w 0x26a2054c50515b1 0x121c1da844f0682 0x156c32440c7837a 0x1aa45c088c1040a) (w 0x1314031835d0dde 0x7de16088a281cb 0x1c7a125c5951509 0x8fc37a42c18b62))) (q (q (w 0xe6621d837e8593 0x16a1cec313163d 0x115c47d43bf8b4e 0x1f9c3b543fb88aa) (w 0x101c1de87268857 0x15c0188044880f 0x31fa018c40f01ea 0x11ec226404589c2)) (q (w 0x115e2d487d280af 0x119e3ef8349157d 0x23ba22bc45700b5 0x160402d44bf88f6) (w 0x13b652285d289c3 0x1462279c07319cd 0x1f020e9c1d30696 0x1ac4289879f0b82)))) (q (q (q (w 0x562282c3470dde 0x27bc02d455d8112 0x1fe445b84ac8abf 0x1606102853a8ae3) (w 0x1fd20a7c103029d 0x2eba2ccc7f913da 0x10441f845a7849e 0x170603a86fe8b53)) (q (w 0x16a2e1c07f0ec9 0x9b402d45ab8b56 0x16762ce805a84db 0x16a2c8c59100b5) (w 0x230c02d44c98992 0x133e2ba84ce8c7b 0x16a2c7c58f00b5 0x162c02d45898b12))) (q (q (w 0x9de2ba82768b17 0x16a1eac57507a9 0x163402d43d387a6 0x160e2c1805a8b1b) (w 0x16a138c27100b5 0x15d42d0427584ea 0x19162ba864a8b43 0x23ca325c57512c9)) (q (w 0x166c02d466f8aea 0x1a962ba871c8b37 0x1df2363c5750df9 0x15d434646cf8aea) (w 0xf361e6805a8d1b 0xf5a36ac5751559 0x15d419043d78aea 0x1bc6535805a8643))))))) (q (q (q (q (q (q (w 0x244a379c5750edd 0x15d45e246fd8aea 0x1c762ba88648e23 0x282a399c5751605) (w 0x15d4661473d8aea 0x1d5e2ba88ec8e87 0x188a3aec57516a5 0x15d41d146238aea)) (q (w 0x1dbe2ba87c68747 0x16a241c5750905 0x15d450b44b5896a 0x1df649d805a8eef) (w 0x123a06dc57501b5 0x15d4507448f8aea 0x1eae2ba87bc8f53 0x16a3dec5751539))) (q (q (w 0x15d455142138426 0x4662ba81188f8f 0x249a3e4c575149d 0x223402d47e38aea) (w 0x206e2ba8afc8ff7 0x16a40ec57515a1 0x52402d44a7894e 0x20c62ba8a288293)) (q (w 0x15f21f0c57507c1 0x15d4306457d8aea 0x1236246805a8c1b 0x2a52420c5751995) (w 0x15d41f7484f8aea 0x5462ba815087df 0x1fe202dc4ed00b5 0x22243bd44ed916e)))) (q (q (q (w 0x129631684a48aeb 0xaca42fc5b101d1 0x18a378c6f10bee 0x71c2d6894d07e6) (w 0x21862d8878087e7 0x17642eb854b16e9 0x131461748658336 0x2fd428a486b8dde)) (q (w 0x21c637786b1069a 0x1fb243ac4191069 0xd343ef4879869a 0x22462d787d4911b) (w 0x1f5a455c4fb1701 0x2532457c7e107e2 0x1292190c40f0642 0x12963c5868f11a6))) (q (q (w 0x1f6c2128b390fad 0x246c25d44258fa2 0x1cfc20884250fca 0x1c7c21387d6884b) (w 0x12ee39f84111236 0x1a343eb85a90fc1 0x1f443ed8423084e 0x1c7c25d87e5084a)) (q (w 0x1cfc208891a884b 0x10de17e8436884f 0x26ec56583e90d49 0x114c2578425085e) (w 0x1f8439f845b0faa 0x2cd431d84111626 0x1f8429581b6884b 0x239c37f87770d9e))))) (q (q (q (q (w 0x1f6c21689af02da 0x1f5c18b86bd0fa2 0x1b1a212c71f084a 0x1f82216c44b07d2) (w 0x8ec2ad852b1776 0x13e416386eb0b8e 0x109c3f2442f935e 0x10bc38f4427884a)) (q (w 0x16542de84270fae 0x1f9418b86d30dba 0x1f443ed873f084a 0x1c7c0b484258822) (w 0x10be0b4871e884f 0x22ec25dc6870c11 0x54c02788e88b53 0xc941fd85e1020e))) (q (q (w 0x34406987e71632 0x1e2c34785f30b52 0x18ee34b84b88b53 0x11ec47a84b7100d) (w 0x29cc00e48b788a6 0x70e0e180f49177 0x6e60c881db0371 0x1f02356c6ad0631)) (q (w 0x1ab21dcc3b907ca 0x1f3c3ec8c190b2a 0x1f44211871e87cb 0x59c53744238fb6) (w 0x1f9c21284230862 0x108e21387d70822 0x10da218caf10899 0x2b4a211c423084e)))) (q (q (q (w 0x1bfc21387d70822 0x108e212842302ce 0x1a52212c5af01d1 0x72213c8e9068e) (w 0x12743eb4437884a 0x2ddc36c88588d5b 0x20e426f830509b6 0x230e23d88f09183)) (q (w 0x228c23e82c70e9d 0xa5c3f9474f88a6 0xef44fc818d0bc6 0xadc364874f1072) (w 0x1ebc38e88a30c12 0x114c0cd8199032a 0x1d3e2d587da831b 0x16c43ed418d831a))) (q (q (w 0x6360c687f39052 0x17c420a841b0f45 0x1e24377885511f2 0x16c438e8c070f1e) (w 0x13443ed85ab0b5e 0x6543d788090f32 0xdf2268c19b0332 0xc4446b86c70682)) (q (w 0x16bc60386ef1182 0x6640ca819b0b56 0x15ac1c2818d060e 0x134442e84df09ba) (w 0x720c6c7db07f2 0x6343f9419590be 0x1e7c1de87f2831b 0x230c41c88f108a6)))))) (q (q (q (q (q (w 0x136c5bb8859031a 0x63446184df060a 0x14b4435418d8e9e 0x63465e88468333) (w 0x1fca087c385021e 0x43c0c688470766 0x63623e8b46821f 0x1ffa0cdc4110b79)) (q (w 0x11f4477430584be 0x296c3c541338266 0x177c2e08aa0860f 0xc26087830886fb) (w 0x23d2268c10f11cd 0x43c2e744db821e 0x137e08789ae89bb 0x2a00ac10f0029))) (q (q (w 0x43c249400b821e 0x1706087873a8927 0x2a621e6c10f0799 0x43c59d45cf821e) (w 0x1c760878b0a8d8f 0x2bda39dc10f1635 0x43c5e0474f821e 0x1e660878b928f1f)) (q (w 0x30f214ac10f0529 0x43c5f747af821e 0xa0e08782828fb7 0x263225ac10f0969) (w 0x43c5a247f3821e 0x4608780109013 0x2712414c10f13c9 0x43c4634839821e)))) (q (q (q (w 0x21660878972908f 0x2f0a34fc10f0d3d 0x43c50f485d821e 0x1086087842090bf) (w 0x150a460c10f134d 0x43c24a4543821e 0x1536087854c892b 0x162461c10f11c5)) (q (w 0x43c1f74059821e 0x546087815087df 0x782463c10f1609 0x43c11641e1821e) (w 0x43e08788b6845b 0x22de23d858d0899 0x1b1a464c5ab0f9d 0xcde17f847b066e))) (q (q (w 0xe0a46ac2bb19e9 0x16dc44043138626 0xba43e086090d4e 0x16bc40788c905ce) (w 0x4a40c042e78f9e 0x6c4454826504e6 0xba62e684c084e7 0x1f3e03c810702a5)) (q (w 0x1fe2404c8090add 0x2140ac480f80c2 0x18ea464c0ed1103 0x25c231dc37f1216) (w 0x238e03486671562 0x276c58b8a690021 0x111c2ec48e783ce 0x8141208648888f))))) (q (q (q (q (w 0x240ae8b108c93 0x436073810d001e 0x8940bc87d9138d 0x1bbc31a85df00fe) (w 0x5b43eb48eb85ce 0x7b427d83910486 0x90437785f10fba 0x5b438f41ed8e3e)) (q (w 0x7b60f687e08487 0x17e227ec4fd12f9 0xf24337430f861e 0x23b60ad849c8be3) (w 0x110c02586290cbd 0x10541a18679087a 0x12e17383bd0836 0x5e40bf8be70f39))) (q (q (w 0x10f665a89fe82ff 0x12c41fd83270739 0x10ec33a432785ce 0xe763c5867b116a) (w 0x2b0a221c30f0a85 0x150e24c873102c6 0x197e005878f165d 0x114c23d8b0d1099)) (q (w 0x23c610d89be916b 0x17cc0fc8899137d 0x1e2c36086e10ae2 0x1fe43ba885b0f4a) (w 0x15c617384ed0eaa 0x4a409080f7014a 0x1844b04899822e 0x10141bc87e691e7)))) (q (q (q (w 0x13b457488a491eb 0x5a456148a58ff2 0x21a43c5867b0932 0x23f40d9895291fb) (w 0xb8411c41b3801e 0x1cc0d98c93034e 0x21dc0b3870f1552 0x97c44c88a5037a)) (q (w 0x9a441787f90186 0x59c3aa41b38eea 0x177c470881711aa 0x6cc00e8b430f12) (w 0x6ce3fc825f0eea 0x1a44268ac301f1 0x6cc0ac816302c2 0x3c00b8aa71132))) (q (q (w 0x1cc43f080c30012 0x6ce2d887e081f3 0x9bc3f040f981f2 0x9bc47940f981f2) (w 0x2ba42b84269801e 0x226407c82b085c3 0x265c45a896a8ae3 0x6cc41787310192)) (q (w 0x2b8c06780c50502 0xc5c34b85710eea 0x58406640c99132 0xa041fa81470122) (w 0x3c00480c511fe 0x2ed43f040c592aa 0x5c064897f018a 0x85c44c8571001e)))))))) (q (q (q (q (q (q (q (w 0x314544801c818b 0x1eea062c899001e 0x1f8422785af0682 0x2d0c3c5867b105e) (w 0xb6a064ca53003a 0x3360c8819302ce 0x1a5c06688b50191 0x1cc42ef8817062e)) (q (w 0x743ba85711686 0x3141e8882f14a6 0x2e443f040c99132 0x31405e85710012) (w 0x324c0f182b4819b 0x226452980c9019a 0x32413487e08193 0x150c43440c99132))) (q (q (w 0x3c0048091084a 0x1e2c33d83d1105e 0x3240628ac700d2 0x24607c80c90cae) (w 0xb82062c4c510dd 0x1cc404880a502d2 0x3262d780928123 0x24048884d0fc2)) (q (w 0x326064884c8123 0x3361a38a311515 0x1b4207cc2e7127d 0xb9c2f3414785ce) (w 0x9a617385ea8323 0x26121fac2e70bd9 0xb9c23a442585ce 0x150e173865c88eb)))) (q (q (q (w 0x199217ac2e705e9 0xb9c47d457185ce 0x17ae17386688bcf 0x17822f6c2e70c3d) (w 0xb9c2f245e185ce 0x187e1738af28bcb 0x1e9a32ec2e71571 0xb9c51c466585ce)) (q (w 0x1b461738be88cd3 0x3142387c2e71831 0xb9c61b47a785ce 0x14f6173853c8f77) (w 0x1712235c2e708d5 0xb9c21a45c585ce 0x1be173806e886b 0xa8240bc2e7138d))) (q (q (w 0xb9c40142a185ce 0xd8e17383629007 0x245244cc2e716b5 0xb9c1e148a585ce) (w 0x1e8e17387a28787 0x1562038c2e700e1 0xb9c002455985ce 0xfae17383ea800b)) (q (w 0xfea036c2e700d9 0xb9c2d443fb85ce 0x16a60a58b7085cf 0x108219bc4bf066d) (w 0x2ffc3024421897e 0xebe58a83ae916b 0xa6616f82990445 0x17cc32d863902a6))))) (q (q (q (q (w 0x1b82479c78b0bbe 0x92437f48fb81f6 0xa8443948fd895a 0x21da47fc7ad10c6) (w 0x17842f3490b87e2 0x144c0ff861e921b 0x1ee2489c3471516 0xe7437447b9847e)) (q (w 0x245607b8a80873b 0x20ca48dc8170bbd 0x1b6a48fc3930766 0xb142f448f591ea) (w 0x20c43b34927895a 0x24ee0438a869063 0x24fe00386bb151d 0x22843b18b6f0ed1))) (q (q (w 0x185c12f85870922 0x252e14885df0bea 0x26843fa84f3101d 0x177c30b8cab0ffe) (w 0x1b2430a878b0cf6 0x252c148825f0c12 0x8c046808700d2 0x1c740ef81c70b62)) (q (w 0xcc0d885af000e 0x64c13c41df927e 0xcc0d881df09e7 0xa420efc93f0012) (w 0x171a182c721060a 0x5a448c88a11792 0xc5c36e8cab060a 0x24bc29585df0c2e)))) (q (q (q (w 0x8ac0ef844309e6 0x1c322871d038e 0x23403481b10012 0x16ac019893f0b5e) (w 0xf564e183d483bf 0x3dc39681ef1039 0x19ec2ef861702a6 0x240b487170f16)) (q (w 0xc44498815283df 0xd04279c3831602 0x19ec0f7812d103a 0x242ef878b0c2e) (w 0x254414f41ef8046 0x16c40f781de901f 0x1a404685ab0b5e 0x6c442f829083df))) (q (q (w 0x11ec4fe875c927f 0x19142d883db07aa 0x24fc4c785af0522 0x7bc0f385ab0462) (w 0x24019808703be 0x1ffc39a40338362 0x9ec0b6899b0e42 0xa442d5825f1082)) (q (w 0x9e44c78239038e 0xcc11b8009115a 0x28401d41df8362 0x263c2aa82fd063e) (w 0x24003895304f2 0x16c435d85af046e 0x77c0d88033115a 0x1c8419987168143)))))) (q (q (q (q (q (w 0x1af43478c0f077a 0x114c29583170f16 0x2840b685870baa 0x16ac420827b0046) (w 0x64c11d82910b62 0x254c13c898f02ca 0x16bc11b8009000e 0x6c401988ad03be)) (q (w 0x71c18287348143 0x6c401988ad0472 0x7be48c84ac83bf 0x8ec0ef827b82d2) (w 0xcc0d888ad046e 0x16bc3228279061e 0x22b400480a10b56 0x17e20efc1b10066))) (q (q (w 0xcf44c8430588f6 0xc3e260842d0a3a 0xc7c01d827b008d 0x8ec11c830f074e) (w 0x16bc49d8193046e 0x9e40ef83050b62 0x6c401988ad0012 0x7ba023c0a10b56)) (q (w 0x77c182804708fa 0x22b400482790142 0x6c401982370476 0x1c8419a8734808f) (w 0x11c07082370476 0x2860d88033115a 0x2e2439382970545 0x176449986c10b26)))) (q (q (q (w 0xadc39087170bae 0x77e0e38491095a 0x185c344869d1061 0x11340f7c5df0f16) (w 0x2451f85d70b42 0x2840ef896f0b5e 0x33c07580f101c2 0x11c11c82370476)) (q (w 0x9e60d88033115a 0x16bc13c847b03dd 0x3c407080a103be 0x8ec02380cf01d6) (w 0xcc4568239046e 0x1972019c5ab0362 0x11e4538b8d0162 0x7d2050c5e10bd1))) (q (q (w 0x16b401140f19242 0x7be2d787d083bf 0x1a120fac5af0f01 0x394435423782d2) (w 0x1e4c5d3823681cb 0x8e648a8982846f 0x199c11c82370e35 0x17b433f83a0846f)) (q (w 0x1ee411183590482 0x105420d86790702 0xc443e5867b0c6a 0x1e4c468878b0dde) (w 0x12bc11b8a6510c2 0x8de17682ef0c9e 0x8dc11cc0030f2d 0x61c17680f10f02))))) (q (q (q (q (w 0x60c0fa866b003a 0x2ff44fc4237838e 0x5640ae80f702ca 0xc441de8307019e) (w 0x2994430879311a2 0x8dc03485c308be 0xbb4177818701e2 0x7d4335801d0306)) (q (w 0x61e0b2845e81e3 0x3c411bc5ab0f01 0x105c209834281e3 0x1f2c1de814f0dae) (w 0x1a3c34485f30622 0x1a1206bc0d70f16 0x35c15d880702d6 0x1b8413085e50c06))) (q (q (w 0x1e1408489330f36 0x1ac4041881503ce 0x193c0bb81c70dde 0x7d433580f10306) (w 0x16ac3e840d78f26 0x1cc38180d70306 0x35e03e80790306 0x60c0fa80030fa1)) (q (w 0x57c20c879684f3 0x23440fe87cb0d0a 0x79c3c287810b62 0x1bbc3588083102a) (w 0x71c06b8765046e 0x3c43c981f50cd6 0x29c2f040d78306 0x114c09d8b630d82)))) (q (q (q (w 0x182c32886dd01ee 0xc5c1f388ef058e 0x63447286850f16 0xbbc3278177097e) (w 0xb1c1f584ac814f 0x206414685168277 0x43c361838506ee 0x4ec41088ef08a6)) (q (w 0x1e2c37788d30d62 0x5dc34282f7038e 0x29c3cb86950c9e 0x3c4039870304ca) (w 0x35c333807d00f2 0x236c4c140a78306 0x35c1498439014e 0x3dc4c140a78306))) (q (q (w 0x29e0c180d7014e 0x121c37082bd11c9 0x260c4778ce301ee 0x1e140e3818301ae) (w 0x4cc4c140a7814e 0x44c09e8684821f 0x1e140e3898301ee 0xbbc053813394ca)) (q (w 0x29e0c180d705da 0x60c17682ef0265 0x23bc2438ce281af 0x4f607b81528267) (w 0x29c3c585f31306 0x35e0c180d70cce 0x23420bbc3110625 0x19ac1a3817707e6))))))) (q (q (q (q (q (w 0x99434a80a703ea 0x35c3c980f10306 0x17cc45e866681e3 0x1a140af87850f16) (w 0x201c078878503fa 0x29c06b879304f2 0x319a053c1c70306 0x107c48640f183d2)) (q (w 0x12dc1ac804f0776 0x54c4428adf0942 0x116c2f9868f11a6 0xb542498864809f) (w 0xdfc1ad83c083eb 0x7f63c5867b070e 0xf0211bc25908c1 0x17841fd42798732))) (q (q (w 0xa362f28c8284f7 0xa5e45184630401 0x8063ac82010ea9 0xa8e11d856f1311) (w 0x11ca187cc130039 0x17bc2f543138b2a 0xcce12a801c863f 0xd3a19ec2411235)) (q (w 0x1b0a0c8c1910ce2 0x107c20e8391084a 0x14402980628687 0x76e0ed801c86b7) (w 0x721c0c9690039 0x13e45384399962e 0xfae26484428743 0x16f21f9c8e70039)))) (q (q (q (w 0xb9c3e143a98752 0x23d442442e78956 0x1f2c3b44413957a 0x179a20ac7670ee2) (w 0x11941c6832f0d02 0x1f9c34388d70c52 0xcbe30486ef1632 0x10162098b010809)) (q (w 0x5da209ca7f0039 0x25c03c815300a6 0x235c314838d169a 0x1f9c06986170d0e) (w 0x177c30486ef1632 0x20d204bc311157a 0xae444f4417912e 0x106e13485e10312))) (q (q (w 0x196c30b815501a6 0x12e408081050d42 0x2b9437f8393113a 0x25a216c77f0fb2) (w 0x118e3f587f10f06 0x1064434885b012d 0x1824353817f0a8a 0xbb4053852888e7)) (q (w 0x118c3b14493802e 0x1f2c60e44638046 0x6e612781b88957 0x25a127c3f110d1) (w 0x12be30486a702fe 0x20fa25fc4190045 0x1f9a264c7a505ce 0x297449345178736))))) (q (q (q (w 0x744c488168aab 0xef428245e58bbe 0x24943b487790ee6 0xb8c3ea45058ece) (w 0x5e411345ed8fbe 0x23dc457460382f6 0x1f34401873e8c53 0x1f543ec877f0fae)) (q (w 0x10d620c84348c9f 0x8c3e688f70859 0xcbe3ec832e885b 0xdde1e083770881) (w 0x96a335c5af0c9d 0x2cf414a83d70326 0xa562a086fd045a 0xf5e16b896d177d))) (q (q (w 0xf5c22989f903bd 0xf5e2a084431746 0xf5c338caab03bd 0x16bc3c4890f1406) (w 0x11643f243d78cd6 0x1e2c2f9815306ee 0x243c1eb8a030fae 0x16bc3ea85af0f12)) (w 0x3e4014867887af 0x14ac3fb8879068e 0x19ae3f8856f18aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126456119214177),(2,2140052014824209596422),(5,98967590600839),(8,810744151738220686),(10,98967590600851),(12,107212048482320),(14,1425454),(15,5517063027102662613042349071278094),(17,14362820694),(18,117580358841978371581755464),(24,534855084482477764892679110800),(25,1058469619772547207),(28,1058448728514551943),(30,123159598211216),(32,7969898747490334834823),(33,104580717184511244448808986),(34,134702188298408),(35,2170472873464180889091779112263690),(36,1139534413333717165),(37,471006293420127573605149673968834426585094),(39,4783666391590919861918527405427953650618220550),(42,3689686616602887684139),(43,1139534415481421978),(44,626471413245788021328593789104),(45,9335115480016474161266),(48,1080966727188471920),(49,58830449360938),(54,117578587760863920896786449),(55,264948488252807802602666557457),(56,15975330753636013957137),(65,13355960682153648021546),(72,1080984317696565360),(73,1080990366688133217),(75,284757342565278252218162888735),(76,282280555275775397087943393303),(77,1657386792527913008),(78,157233317142550),(80,3689546991818420338694),(83,94018043199622),(84,4169432573505733533710),(93,103366643605651),(95,64684246680382504472526987),(96,4132561623150680703010),(98,8855491060922825105507),(99,503678055741790088286143465109240276279323),(100,1080987068153249904),(102,901329760961728956335557140556),(106,76473192009125538680750227),(107,986382336437338246),(109,70730241085226080816947315),(113,7969961824273598414983),(114,307043890308155357140560953378),(116,12215247007),(119,492749472607348386295151917373951203164194),(120,1062978719373975691),(124,3948053617577990176774),(126,1085496718316134573),(133,270241818246070289),(134,824254399992012947),(135,1013430325769355422),(140,71031291804385585078034547),(141,842273747041992855),(150,837756402579759239),(151,886435798775263908915116384346),(152,990912328974688403),(153,1139531115335729310),(154,824242854582894678),(155,15100985503),(157,4612136431718720839706),(158,157240564899854),(159,4169428079254102736910),(161,1058466873409265803),(163,1824012830639841356),(164,9003069574291767058546),(167,104584702257691367991140371),(168,626470506330039866773535735923),(169,157232243359758),(170,157232243326990),(171,7158160955549053804682),(187,56630687907854),(191,196828017123363),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,68007944075539751606018063),(196,222108060057634),(197,873791246241448070),(198,1013430326775996573),(199,873797843311214726),(200,262470491963684835303855570950),(202,14429708334),(204,4612203994514123972650),(205,206722749595752),(206,3911160128880882573322),(209,161631296610310),(210,161635054706694),(217,16107888752),(219,202317723697169),(220,8892366574258851537069),(222,1139531116342124698),(225,70427898675125208245993606),(233,1630361895557357579),(234,10994520702001000833034),(235,10994736874783114616842),(236,10994736881380184383498),(237,102815948431406),(238,1085463729074856075),(239,15503671382),(240,76472675495787875253035143),(246,131956831862831),(247,1892547),(248,1053937981860438154),(249,1053944578930204810),(250,9335137978771412787357),(251,563013181514407965),(254,6510190606),(256,1135039057962623004),(257,5756032702882785779727),(260,203417369329699),(263,981870490338205784),(265,1103502317779632242),(272,1360149213027319846),(278,1139543212648005808),(281,792729752825872427),(282,8671010148973494280327),(283,1085494517749325969),(284,8486511180838037700742),(289,15100985489),(293,563013182924087356),(295,1080990361252012120),(299,8892141388778314014750),(305,168229171781650),(306,129205704024239),(308,1823976541990764550),(310,102816485367922),(312,102816619585650),(313,71032730817071915745009831),(314,102816350888050),(315,819754100241612915),(316,12322861940434983411726),(317,2028481148843671343907465085403142),(319,13356005721448724906026),(321,986399382491603098),(326,3172993115710965235718),(327,132503030833198),(330,5132046387855723342474367261188211),(331,5755947164180304060476),(332,96725207668329623993933838),(336,264949393766436764474719551506),(337,1062963870932803631),(342,68727060832285),(351,14020088509751536082989),(352,1761432),(353,12282019937),(356,83572547788847),(359,1666400589322141746),(363,1139543211641249949),(368,8855274911783164182546),(369,4612203991214515216415),(370,1630361895557537869),(371,284756435760206055206260326431),(372,9335156013512968044752),(373,8892371099301103132841),(378,1805998431794724936),(380,9335137998014946844841),(384,9298244509318174744777),(385,8634112156672665083962),(386,9335137998014946959541),(387,47834259308566),(388,116561924391106),(389,9335115471219240378523),(391,1085460979356147758),(393,1711436585595928635),(395,413),(396,113652309221987349571502152),(398,8560329705973458714759),(399,3689727158896883499042),(400,8154433776309922652310),(403,117269752556264099083411545),(405,8634058098082430205982),(406,1139531114798727325),(407,450647957438035924678553034822),(408,623994626214584608231733461167),(409,132503030603822),(410,8389091376),(411,9335137998014946959561),(412,132506990485680),(413,8892123369431062618246),(414,4169414546461900922894),(417,7464798281412341473378472293048409),(420,1053968768856645731),(422,59380809293866),(423,12175328519691929477130),(426,121510666264714),(427,128656552321162),(429,58830448975883),(432,37480722275698114616983586),(433,47189622319132747471766724304563314714),(435,58639839069354975732777094),(436,1062978719844090065),(437,347),(438,100954603745421208274419759),(439,68725987049532),(440,9298244509318241452204),(441,1053962721878532243),(442,100617059360865),(443,12765583798754506653711),(446,819734300240240682),(447,183623811153934),(448,8892172917275247042606),(449,183623408467982),(459,8634085085595334041626),(460,842268248410013742),(462,10551974509355578040334),(464,111230030891126848917733406),(465,8080637777418975797363),(466,8855491084563197567006),(468,7626473246915828768984949636587554),(469,1085497268072161425),(471,8670987630975357657242),(473,6510272592),(476,517967839459205205),(479,1892466),(480,6510313552),(481,284758551601791844287768707086),(482,12470404365078758055954),(483,282280555386464868729455443995),(484,15906463915),(486,76472638683373868250513522),(489,120410684416114),(490,72543851175597248313688179),(491,596756922666759269343189426207),(493,9298240006267967332527),(496,76473450479729096623521907),(497,648596970684858415),(498,62477407509958681201685172551951253576),(499,1053962723422060682),(501,9335137998015349604466),(503,76473450479735146823565427),(504,7584096344),(505,1058448727105191982),(506,1841990940500246534),(509,14315123814493904920648),(511,1139543212312363181),(512,1540279456911474758),(513,8080367511959618904086),(514,8486511167090249621526),(515,103371201042077302919839766),(521,1085462629361762350),(522,69521278372114504304230430),(523,8265123232001669980187),(525,792311850465002674646610427910),(528,76473450434699150415782092),(529,14564114547),(530,61147003104703472173903114312220278856),(531,7018293122932747845498288541982746),(532,9298240005718076661856),(533,1008893183855820830),(534,67707741942652377385148447),(535,15100985501),(536,103371275130816214342500439),(538,37480906774665699647037527),(539,15503450158),(542,1134992878206058593),(543,12765664863547799822362),(544,1558296054712582170),(545,1139543212648317146),(546,810742502202261534),(547,9335115471219240435867),(555,12214747222),(558,1585335794821455960),(559,5387097863744825712655),(560,1085494517749383337),(561,554661821994100173205563777082),(563,109416420787298209658462250),(565,15052993577442286829597),(569,8855473046523308859423),(570,307039356319764441765379637276),(572,1080983763846643793),(575,1139531116543705242),(576,1139543212648112304),(577,1139543211574403187),(578,12618090908207934595091),(581,1008927827197239452),(582,581890458266250536891381235826),(583,70730241085215083955568755),(585,1058470170333364358),(586,9335137998013872963760),(587,94906506713487256108621874),(588,1504258906229702670),(589,563013731606028348),(590,12987642820769193140311),(591,76473450416684750496833712),(592,193520556802136),(593,100953940049995807582715918),(594,284756435760210560451598303238),(595,626470506330017337229587062898),(596,12322888959833321889823),(597,539785382701146987553343856721),(598,491568),(599,569487178489068539521494867999),(601,104576326629737570555617309),(602,6936818041063652671602),(603,193520556802128),(604,193520556769360),(605,343),(607,117660227215449),(611,194620672491619),(612,4868318081494279162553590996459551),(613,15705358563),(614,68727195140188),(615,15705333875),(616,1139534415615557826),(621,1139532216458084546),(622,1085491219483205826),(623,1013429226861772953),(624,16443531378),(629,2312442312143882537840047045541915),(630,1080966175620202557),(633,6775032978842226687406730597974030),(638,13873563895874768879689),(639,9335137998562622144688),(640,13355960682703672369243),(642,623992510004023387682637668382),(644,76171219020333934464827560),(646,9298244509318174343337),(651,62128917250121),(657,199027308847139),(665,2312442312143882537840047045541906),(669,4132561623149539852322),(670,37480722275694266527842348),(671,13429788193594314162220),(673,1787984033285242952),(674,7584096343),(675,9335110967619747274927),(676,123705595396112),(678,8892393593657189851278),(679,62129386946608),(680,1080994218401956012),(681,1135037413930541228),(682,1747465381607759906),(684,37783212016548950112084002),(686,788217356300238993),(687,842266599142613106),(696,1824012830304206920),(698,13577839589317411602449),(699,940939013525403965817992208413),(702,70730646931578211273465906),(704,4132561623149539893282),(705,16443400306),(706,1085494515534741673),(707,1139531664017686696),(708,15235440754),(709,15235178610),(710,14161436786),(711,124808731189362),(712,1099002567986659442),(716,108207716328594867174817850),(717,1139540462795399282),(718,139104664068210),(720,1103499570611110003),(721,111834936455214295537082418),(722,4132561623150680743970),(723,1085496714558021798),(724,981886983817388059),(725,1499250),(729,126458199982195),(736,98968060395688),(737,107212987293711),(738,63140865388219903370051416335550390344),(743,9335038905077571535002),(749,1085463728806281351),(751,432),(752,1751918947952836614),(753,1666400589322010674),(754,72541969292388725611028494),(755,1747451636638908488),(756,213311967035426),(757,1837523629186318408),(758,70730204047595803461214239),(759,224856839127074),(760,9335043409776911671411),(761,3514655),(762,3547451),(763,7158178969948368552070),(764,1139543212648267957),(766,3514641),(767,1504261105521393678),(768,1085468127255675049),(769,166029410197518),(770,8633913992795529773222),(771,13208386732862775025751),(772,420),(773,3514653),(774,1666451723256750181),(775,3383583),(777,1053962721878720659),(778,916151799441246122774821748752),(779,3547423),(780,216060746104866),(781,1085497267669295249),(782,220458792615970),(783,17531121683048928624328710),(784,8633923006042299809964),(785,626470505739608931382236455027),(786,3186983),(788,131956429471926),(789,3186987),(790,23623114825),(792,3350827),(793,111829881547431942942285874),(794,3481903),(795,2951812344557387202574),(796,3547439),(797,436897547735875598),(798,7158178972145177116786),(799,3186995),(801,3350835),(802,15436898419),(803,846779546028318867),(804,4575283464424082759714),(805,134704738500723),(806,270241818246037521),(807,8265123232007442366495),(811,131952066830448),(813,3547457),(814,31133529415584817518624778),(815,76471457997162163891142791),(816,3318091),(817,3318099),(818,3874280172425214001186),(819,711649014735487006),(820,33853944816845430664527916),(821,2821372336041517698986454846481667355723317262),(822,916177787583101432530488442964),(823,1139540462862499955),(824,856725237869308255076290027546),(825,1080944184179867760),(826,1504255606821888014),(827,1139531115805499549),(828,50032745693198),(829,3514703),(836,3514711),(837,1139543212648169641),(838,1139543211641512051),(839,3514715),(840,50583642456090),(841,120402764980251),(842,1053922586415644778),(844,1053962170175938590),(845,50032745373715),(846,10552519497145680912406),(847,70729023460508926341406892),(850,70730278001254219290083443),(851,3449191),(852,3481959),(854,106394770294006899547439191),(855,3416427),(856,3481963),(861,1859767),(863,76473450479741192996667580),(864,2080587798),(865,193521630584924),(866,3383667),(867,8892344074404938547394),(868,3449203),(870,1855545175393828912),(871,1139540462862540915),(872,930968692754622515673582698530),(874,6899902034917157068915),(876,481941791085092944),(877,2080555022),(879,68727262249020),(880,32989308600346),(883,109415904228889360551731242),(884,157232243359761),(885,8389001245),(886,1288061931101593622),(887,424),(888,58639839069350577686233202),(889,1139539910891774067),(893,563013732679909480),(894,1139543209493766259),(903,14942425704640249831496),(904,1135039055345377392),(909,83572682735750),(910,1058465771481809034),(921,1139540460714754163),(925,8892375602350840627376),(926,76473413581726354863652979),(929,114857250986236469561704508),(935,810744701695393960),(939,76170591758937148277653564),(943,175930249535536),(951,76473450479738993033724019),(955,1139543211977056371),(957,202317723664401),(958,842273747041992818),(960,100065357152390),(962,837749804301860922),(964,416),(965,428),(967,842273747646120104),(969,981864992377716826),(971,1008886590141939808),(972,8892393593657189851303),(975,58830046847058),(977,63145794036037720617175310477638041634),(979,14942074387581001416719),(980,626468390340871114055342456947),(981,6936818044912748806259),(983,65893098771575330949005467),(984,9335137998013403193519),(985,1504258905759424519),(986,1139539913509396685),(987,1139539913106481325),(988,166029410254865),(989,14351832620417824284678),(990,1103481976277581939),(991,76473450479738993235148974),(992,63779392733266),(994,284756435538809090376894529542),(995,856725237389422654143160631322),(996,6899902032168378056819),(997,517970588104065111),(999,157236269932555),(1005,98967590625448),(1009,70730646661362233630933022),(1011,6510280784),(1013,1008923976758140986),(1017,1013431426891710658),(1021,68312389427989571186147442),(1028,8892393609601316421777),(1030,68725987041360),(1031,94907429095759373452927002),(1033,1139513521471742109),(1035,130869909538296972991258638),(1037,9334894774494520754291),(1038,8080637785666051260531),(1039,517972787932479526),(1044,626463856315559657587754655758),(1045,3959816221),(1052,8080516178031825715357),(1059,6973711529761297465501),(1063,950359589014364275),(1066,63779258556504),(1068,72846082621489861283414185),(1070,98967590600871),(1071,72844680538322124993282214),(1072,118207299010694),(1074,76473450412170705508991157),(1077,517973337956999210),(1080,8486484121854327742506),(1082,1008926169338945623),(1085,13429788191944845393964),(1086,58639839069354977142194310),(1087,12322934004627232448586),(1088,716157013214765191),(1089,196819561537571),(1091,265738768374538254),(1092,1035951067181686880),(1093,12323478983612450865166),(1094,1053942375611326506),(1095,1288079525166702614),(1096,15503933530),(1097,3449209),(1098,3088705),(1100,15054128499942016950360),(1101,1693417239149863000),(1103,14316114608058978811921),(1104,10552519497145680912398),(1105,68727195009084),(1106,450385803542257681),(1107,481918149437308975),(1108,1058470171944280203),(1109,13208386732862775025702),(1111,131956429209688),(1112,8855419025868775497821),(1113,53332421509149),(1114,8633913992795529773191),(1115,9335065931621728469106),(1116,15839617219),(1117,1049465718582886446),(1118,1288079525166702606),(1119,62128380313648),(1120,1085466478256726191),(1121,6899906536868456743062),(1122,3288653839),(1123,72846082657523057020125360),(1124,968361341395017863),(1125,1139543212648317130),(1126,53332421484570),(1127,4612203985717024194620),(1128,963850593868234838),(1129,3514721),(1130,1414162721943052317),(1131,3481935),(1132,7505070978810781671668024774901776),(1134,1585350641382596700),(1135,7583793199),(1136,3416379),(1137,7158048349614041513999),(1138,1134987379708313724),(1140,12765664862997775466522),(1141,100058779738143),(1142,106394770001256980044062807),(1144,86440373038948906868924445),(1145,265738769448296462),(1146,436897548205285398),(1147,123159665098841),(1148,3416445),(1149,270248416054075421),(1150,100065222729788),(1151,623992506535341893051163557906),(1152,842260551895662682),(1153,1058449279075737739),(1154,12987642854854590857313),(1155,842269348257251467),(1156,66499000698567076326113426),(1157,1135039055814991960),(1158,247613398103517339262421909510),(1159,3416411),(1160,121508719665298),(1161,7342497225312351914061631659786246),(1163,12765628834200420835359),(1164,138550948626493),(1166,1035930179346415677),(1167,1135024762163830801),(1169,1612350795918393382),(1170,8633787858466026315806),(1171,1747465381607768098),(1172,8634112177563386011744),(1173,8265123215508995563547),(1174,842269899086766219),(1175,1085497268004847784),(1176,8486340030308973068315),(1177,50031738740758),(1178,132505715417264),(1179,1135030266030686301),(1180,96768768565387),(1181,1085463728604979335),(1182,1053969871657287846),(1184,1504242962169978911),(1185,11142315338119445266446),(1186,15034146912),(1187,1134993975368638494),(1188,534854176275425996681086386312),(1190,1761394),(1191,270242369075757070),(1194,990912328639144095),(1195,129207784136843),(1196,8892393616199057277072),(1197,129207784038539),(1198,1139543212648317098),(1199,1139544862318485724),(1200,8633918497494601515146),(1201,842273747042099354),(1203,33853612518726032263757840),(1205,990912328639144083),(1210,96218677321870),(1211,8080642289266014240910),(1212,50029859676174),(1213,563008783400558621),(1215,986391134678106271),(1216,1135026963334570077),(1219,131953073455153),(1220,131951059410991),(1221,96768432914478),(1223,131953543487632),(1224,1085497268005109960),(1225,851282596235452572),(1227,9298001285247925452954),(1228,1139539913039519898),(1229,1139544861244612796),(1230,96768431890447),(1231,96768164479022),(1234,563003285842837578),(1238,193520556793933),(1240,132505110650929),(1242,9298244509318241820880),(1243,1139540460647653546),(1245,9335137998014879834326),(1246,76171219020333936411238600),(1247,1288061931101593614),(1248,1657386792527921249),(1254,12619077197077225750535),(1255,68725987041368),(1256,50031738740750),(1257,1139535512979595432),(1258,1058448728715944075),(1259,9335115471769533120691),(1262,1711436585595797564),(1263,1450044),(1264,29058629680),(1265,68010194884602205730046111),(1267,8670951602178875580575),(1268,130307229155533),(1269,1842034376712790050),(1270,1612350795918622790),(1272,1139543212312354989),(1273,8855504637149830373548),(1275,1630361895557636173),(1276,517964540790104090),(1277,986403780672577675),(1280,93469629595694),(1281,981886985562218523),(1282,100067639132328),(1283,14315231909132372639788),(1286,12618090910408166268998),(1288,1842040973782655010),(1290,12765709907790410276893),(1292,981886983818403975),(1293,1058448727910498350),(1294,9335137999114123043026),(1296,12323438472114914017294),(1297,508963388580306958),(1298,76170997447705630625464474),(1301,1135007172125270109),(1303,916146359274931756155043266610),(1305,7158129430352400441490),(1306,842273747377578131),(1307,6973711533054597242971),(1309,121510666264731),(1310,8634112174271494750222),(1311,1548336),(1313,76473192009122789901680778),(1315,1139531114798792861),(1316,132506990739537),(1317,213858098929670),(1318,26391433527310),(1320,1134992877668802648),(1321,1058448728716075162),(1322,96768767647759),(1323,1558304301117038618),(1326,1747451634289860642),(1328,13429788193594314203180),(1329,1819509228327788578),(1330,986403780672577695),(1332,102816485294234),(1334,1666400589322141778),(1338,63779392602162),(1339,792729753027223687),(1340,1085463728873414798),(1341,1058449279075868826),(1344,3154370586),(1345,12618090917005437362198),(1350,9298167939323516395550),(1351,8670987648018593210506),(1352,1040428282691272873),(1353,103366643761299),(1355,1288079523287638030),(1357,9335137998015013806255),(1359,1085497268004839597),(1362,1135011021960085660),(1363,873796744135131270),(1364,86871284777103),(1365,104580717454776701725368346),(1367,70729023460506175280332935),(1368,7158124910807975280774),(1369,175925820260381),(1370,1135039063399309484),(1373,13651113095330943262802),(1374,56630755123222),(1376,109415830275258438956933162),(1377,131956428898385),(1378,86447494099215538185011214),(1379,986404327542382734),(1380,1139531115805270173),(1381,1053963273782313164),(1382,12215115792),(1387,62128917184559),(1389,129207784546474),(1390,86871082655759),(1393,3154370582),(1394,100065222057999),(1395,1008892086827352125),(1397,1085496717980688557),(1398,1504264404458881038),(1399,12215115933),(1402,1062978719843836079),(1404,711653962940539014),(1405,66195846811884692344004763),(1407,7158183480145401471146),(1408,1035914781552861214),(1411,842260551761551502),(1412,986399381686542483),(1414,193520556802135),(1415,8634062613231090950282),(1417,193521630584920),(1418,1139539913509036205),(1420,6510313560),(1422,1139543212648366256),(1424,193520556761168),(1425,100065222205487),(1426,8634062633022300250250),(1427,986391685037899935),(1428,8080516178032161185927),(1429,563003285910020156),(1430,9335151511563211866284),(1432,6936818032266620067982),(1433,96768768532615),(1435,1085496717980590253),(1439,1135035763588563019),(1440,5829873738865894187050),(1441,1080950779504091151),(1444,13355929156955920621615),(1445,9298140884736309698590),(1446,1540287703315832914),(1447,76171219020333935337275560),(1448,123159664853081),(1450,8080547694432385982598),(1451,12618608874393092939858),(1452,131953073455164),(1454,963857188186169374),(1455,824245599737683998),(1456,8892344068353730928655),(1458,968361341395034254),(1459,3911160130530284232714),(1462,131953609941073),(1465,193520556802121),(1469,1288129558650019866),(1470,100065222058010),(1472,13208386729564038815782),(1473,1134986279256858705),(1474,702640713217220636),(1475,32438747373585),(1477,824250551701291150),(1478,481918149437284378),(1479,1135033558256771143),(1480,6973693518111499796614),(1483,123157584019542),(1484,7261672134656253607543457840980055),(1486,76473450479738993033724076),(1487,215507366371334),(1488,12765628837499559469085),(1489,9335137998015349252265),(1490,100615917846558),(1491,50030933434397),(1494,824256600089026695),(1498,7158160953350030549130),(1502,1139540463198101692),(1503,124806650757288),(1507,8634089657373004750986),(1511,1058466323049701515),(1514,1035907085978312785),(1519,3689556004516642701318),(1520,120410617364555),(1522,66195846802871445708161179),(1523,1612345298024849446),(1525,1139513522210095258),(1531,1008926170479853643),(1532,1053944579600277547),(1533,1008927826593251472),(1534,67707889381477186628796509),(1537,1558304301049856026),(1541,1008893184392421391),(1542,222109200908327),(1549,100066161713167),(1555,824254950418817166),(1556,1058442681200550027),(1567,9335137998015349260457),(1570,100617260548135),(1572,76473450479738995181224081),(1578,1139543212648169648),(1580,1139543211641364653),(1581,1441251945980854319),(1585,1585335795895246939),(1591,25233760344),(1596,981871590655615111),(1607,13355924648408021164079),(1610,8854941604723439501356),(1611,9298244509318241558704),(1612,9298212975316300472413),(1616,856725236208822016331158601759),(1621,86447494243346119557873678),(1622,8670956114573656211590),(1624,1080990361923018823),(1635,9298212957725321977899),(1636,1058470170803527819),(1639,1080950778497736734),(1647,12483747926),(1654,7158178974346951868550),(1656,1135030265761988697),(1657,9298212923639857995875),(1659,1080987070233444441),(1665,102266863099993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284433fc41d0bd5 0x32ac22c89cf1656 0x9e411d83850cd6 0x1fc44d6862d102e) (w 0x27445e84170206 0x19ec2f9814b1502 0x1fc301878b11a6 0x177c31c83d7003a)) (q (w 0x9c2f08a5c8207 0xd3c014894084f3 0xd3e0c4866104d2 0x40411e82791286) (w 0x2a0404e8299020a 0x20dc41a87ed03fa 0x7403f86030206 0x19ec32d863907ae))) (q (q (w 0xefc3c585df0be6 0xd1c34d85e0813b 0x1f3c3ec87df0bce 0x18b4081c78b0be6) (w 0x234c4d6837708aa 0x17cc0a9807d0a46 0x5b438042798f16 0xf5e2d787cc86ef)) (q (w 0x19c42a0861b15c9 0x243c00e85af0212 0x2744e887891502 0x2d9a30dc3d70212) (w 0x24642568b410fb2 0x1f942f6828c8cc3 0x19840be82610a16 0x24cc2178919092e)))) (q (q (q (w 0x1f403c81091502 0x52c3c488e113a2 0x2741eb861b0b5e 0x4261218ae4813b) (w 0x276448809d077d 0x16f224bc25308c1 0x8ec27c875f112a 0x15ae2ca856f0ad6)) (q (w 0x224c3af89b10b79 0x171c37286e30cb6 0x165415e856b0a56 0x27604e87e08ad7) (w 0x77e1c883b303bd 0x16bc3eb85af013a 0x1f3408489d0813b 0x276448809d0b5e))) (q (q (w 0xe7e124839f0d99 0x186e26a84d70ac1 0x19ec0828101069d 0x18e430186db0f16) (w 0x7f4540823d0bbe 0xe1c23484b6869f 0x1641f685ce8cc3 0x120c11684810612)) (q (w 0x246423688a280b3 0xd3a2e7c7fd0e82 0x11a429d434f90c6 0xaf42ca88a30b8e) (w 0x180c14c823d069e 0x1b742ef86390cb6 0x3042e3434f862e 0xaf42ca866b9146))))) (q (q (q (q (w 0xa641a7823d10a2 0x18e432d807f0c06 0xd3e18b86dd0bbe 0x19b2338c4db0bf1) (w 0x23e433544c7898e 0x8ec47546118c22 0x19b619a87e48cd7 0x75e0eb82690c5d)) (q (w 0x10b62d785ad0859 0x1f5a1a7c34f1501 0x2c52216c5af085a 0x2e8c58e8a0509e2) (w 0x3dc540801d04aa 0x257c2fc83ed089a 0x15041d584db0612 0x18be0a581330906))) (q (q (w 0x10643518683098d 0x11941f2870f05ea 0x234c4ee86610c5a 0x196436288f91126) (w 0x1f6432886530caa 0x81436f42f58b2a 0x165417a875f12ce 0x1f643bf87e5057a)) (q (w 0xd3c285843909c6 0xf5c317850b0872 0x155c2d7842d012a 0x2562d787d7013a) (w 0x91c29e85bb1381 0x107c20e88bf0d7a 0xe441f883c1062e 0x25428585af0fc2)))) (q (q (q (w 0xe4456b42f58b7e 0x1dfc3d187e4869f 0x1af436e85b90fb2 0xfc418b841f083a) (w 0xbd404a85af0fc2 0x2542d787d6812b 0x6940288226812b 0x25604a83be85eb)) (q (w 0x31bc30187bb0bd1 0x34c11e86d30c72 0x2a0447983170bbe 0xf9620c807f11ea) (w 0x19ba216c07f0679 0x27743f244c78a82 0x8ec16f865311f2 0x11ec28189190e76))) (q (q (w 0x114c3f9847708fa 0x15b405c81c288fb 0x264c0b78909025a 0xfdc1d6844d0282) (w 0x17e42ec84c107da 0x15041f784c712be 0x91430840b9821e 0x2b9437f8153110e)) (q (w 0x1f942608595075a 0x1cfc07d877f0846 0x2e421785571232 0x43c285847d07ae) (w 0x16bc0a5809d012a 0x43e12188fc8173 0x50639f87e10576 0x6760ce8079137d)))))) (q (q (q (q (q (w 0x2e43e6842f0281 0x2561df80950b5e 0xf0205cc07f11e5 0x5063f787f90722) (w 0xc5c34b8b0d0fad 0x228c3f241c38046 0x114c2d681c287af 0x28ac1eb41c38b5e)) (q (w 0xde44df43d79232 0x106420087cd0e7e 0xed42d680230766 0x1f5c1eb84831596) (w 0x1a242f981c3013a 0xf5e04a85af0f16 0xafc3ec877f12cd 0xec2200c7e50b2a))) (q (q (w 0x281411d846102ce 0x175c15b84ad0e3e 0x1a9417f83ed03ea 0x4cc24182d71596) (w 0xecc1c9840088c3 0x19b418b86dd07ca 0x11843ef87cd0fae 0x16bc1eb85ad0046)) (q (w 0x25404e814b0aae 0x302c19e40958386 0x135426b89c0813b 0x1f5c0ef87e08387) (w 0x19a204ac0950b5e 0x22620efc465040a 0x198431685eb083a 0x7d4191831887af)))) (q (q (q (w 0x1cfc50285930d56 0xaec37e85d70c32 0x31bc2ab82b70572 0x2541df43198efe) (w 0x1e540a5809c812b 0x8843d2409d908a 0x153400e43e582f2 0x2972200c06916c2)) (q (w 0x54c14c86030f76 0x11860b687308533 0x11f600e8241130e 0x1cfc4df816d15c9) (w 0x1e2c2f987cd0e3e 0x25421785af012a 0x92c3f240958b5e 0x1dfc05682a08c23))) (q (q (w 0x3ec46a86ed0fb2 0x1e2c2f989190e7e 0x1fba317c5df0bea 0x20d2329c7ed1942) (w 0x13c3a94397872e 0x13e41e884b0f42 0x195641a8bf711d1 0x19660018007155d)) (q (w 0x13c540801d0caa 0x1b24011860d01a2 0x8403485a90c12 0x194c2f988a10d3a) (w 0x16c404a878b0d1e 0x1784359404f8c9e 0xc066869b0036 0xc0c4d683470f9e))))) (q (q (q (q (w 0x1e0c3f787f70f9a 0x17cc18b86970fda 0x223c43a45a98f16 0x1e2c2f9814b080a) (w 0xc94104827a880b 0x274450683bd00ee 0x1824364878b0d12 0x20ea104c7e71632)) (q (w 0x741048791012e 0x18042c382908413 0x1c0f982090362 0x2c6422982d70006) (w 0x1824364860d097e 0x101406880d3019e 0x25432284430046 0x105c32a884a8413))) (q (q (w 0x1a3c2d880230412 0x25432284430f16 0x1f5c50182788413 0x13c2d482090faa) (w 0x1e2c3c4868f0d5e 0x16fc04a86450886 0xe4c31d404f8aae 0x16c438087eb00e6)) (q (w 0x1f3400183751276 0x80c25642098fde 0x1a42a6823b04aa 0x1e2c2f9867b09e6) (w 0x14841a080950296 0x1dbc2d880230a82 0x35a101c0950c8a 0x94c1d8811714ee)))) (q (q (q (w 0xfb43ed8991037a 0x131c4af85f905fe 0x25742418203090e 0x1dbc2a080f1166e) (w 0x23ea08bc0950c8a 0x3dc37042038576 0x17641f682b7037a 0x1cfc24384c712be)) (q (w 0xd0410481170406 0x1dbc4ae8521038e 0x13c04a86450a82 0x1fd42d88462822f) (w 0x52c3f782098f9a 0x250c16e804684ab 0x23cc3a9874d047a 0x1fc49880fb020a))) (q (q (w 0x18e404a814b1502 0x106404b40478bbe 0x52c49880fb0e9a 0x54c034865884f3) (w 0x1e2c2f9817f04f2 0x16c401186090d4e 0x2314277417f812a 0x1d2c188882b137e)) (q (w 0x8c0bf89291092 0x17cc023801d0b62 0x95430486a70f16 0xa0bfc095022e) (w 0x3dc2278357000e 0xadc4ef42799502 0x7d42eb869f04f7 0x16c435282ff07da))))))) (q (q (q (q (q (q (w 0xb5e2438acb05ae 0x302c4a181a10531 0x9e442588451092 0x5fc24382d7003a) (w 0xc5c328814b0266 0x177c31c878b0be6 0x13c241811704aa 0x1ba44b34133812a)) (q (w 0x20ac07d820303f2 0x1e2c2f9873f008e 0xa82023c77f0fb2 0xadc295886b0536) (w 0x9842c985d70ba6 0x2b2c1da857f0af2 0x1f7c1a48047090e 0x4cc3ee87d90efe))) (q (q (w 0x45c30486c904aa 0x155c04a804f0906 0x3ec063874a808f 0x81429e404f81ee) (w 0x18b41c88455117e 0x1fbc0a08b131382 0xc5c35e86970ff2 0x1fe43fa87ed09f6)) (q (w 0x142c02385bf012a 0x10641f884c8818f 0x182436480230c1a 0x22bc1a187e0822f) (w 0x45c2d887dd0fb2 0x1af434b80470b7e 0x12a099c095062e 0x3441de8b4d0622)))) (q (q (q (w 0x5044a280228283 0x21244e8893300fa 0x4cc41a8795108a 0x1e2c34786890cf6) (w 0x31c2858133812a 0x5062398022818f 0x5020bfc0950366 0x107421241418b62)) (q (w 0xe441f886c30c5a 0x9563ee81b38386 0x142c2df817f0282 0xc5c35e8697008e) (w 0x5340bb417f812a 0x113c1da8341060e 0x3ec3a58487037a 0x21ea0a6c31101ee))) (q (q (w 0x26c15c86b30712 0x231440785e10a9e 0x54c06780d300f2 0x248c0cf814d0d82) (w 0x16c40118311090a 0x13ec3ca850b0b7e 0x1fbc18b86bd1092 0x1a9c3c586890be6)) (q (w 0x1f5c2ef85f50c12 0x5fc023884d018e 0x16c408b40c7812a 0x11c3f04117808e) (w 0x13a418a8bde829b 0x13ec2628179048e 0xfc43ee88ab117e 0x4cc0a681c30722))))) (q (q (q (q (w 0x1af408b81ed0f9a 0x11c30486a7062e 0xeec2f34117812a 0xc344fb869b0bc2) (w 0xe5c5fb81d3122e 0x212c41a878b0d1e 0x22ac01588450f2a 0x1fbc424884d13da)) (q (w 0x45c49484171096 0x1e2435786090d4e 0x45e04a8047018e 0x16c467b84af0045) (w 0x11d2099c85b10d2 0x31bc44d81390b2e 0x4b41af839b049e 0x123c58683b30832))) (q (q (w 0x2409985b10046 0x16fc0a58093000e 0x31c18b86d30d2e 0x45c21c8047012a) (w 0x91c0158bde825b 0x22ac1c8854f13da 0x220c3ef87d90692 0x1f7430486a709f6)) (q (w 0x31c09681ed0fc2 0x8ca096c095008e 0x742b285190476 0x1af404e837906f6) (w 0x54c0cf8069062e 0x13c4f688ab1112 0x212c3f78849109a 0x1abc08b812d1252)))) (q (q (q (w 0x1e242f986a70d92 0x11c063878b0c12 0x52c1044047812a 0x2f9c011404f812a) (w 0x27614885b1033e 0x1c4a063c5810b8d 0x16c449d8117923e 0xa62096c00306ea)) (q (w 0x218c096801d00fe 0x6c31c878b0be6 0xc5c32885df0006 0x17240ef85c68267) (w 0x165433082bd066a 0x155c285862d0266 0x4ce18b86dd0d2e 0xaf42e3877f0b01))) (q (q (w 0x19b43f285950cc2 0x1a5c2ab804f0266 0x142c02383170dba 0x16942e3404f812a) (w 0x165415e83350b92 0x13c3f7879510a2 0x142c02383170dba 0x107c2e2404f8aae)) (q (w 0x116440689cf083a 0x1e8a099c3170dba 0x1b7420e814d883e 0x165418b88550d7a) (w 0x1e0c3fc87fd0fea 0x1af40d941798fe2 0x21b443b83170d2e 0x2540a0417f8a16)))))) (q (q (q (q (q (w 0x1dfc0a64141809e 0x11943f088550fb2 0xdbc3ee86bd0dba 0x5042ca82bd062e) (w 0x11c04a817902fe 0x1b4466f4141809e 0x1f5c369814d87be 0xaf437d83171146)) (q (w 0x21442ca885509f6 0x1fbc3ca8849109a 0x11c04a804f0282 0x98c32183d6809f) (w 0x234c364857b016a 0x16543c587c10c12 0x5063f887fd0606 0x23cc359823d0a7d))) (q (q (w 0xd74540807f0f76 0x746638b4900c6 0x155c001801b025a 0x21b443984c50f5a) (w 0x5043f287890d5e 0x4b604a8047009e 0x5e60e585350a29 0xdbc36e8469018d)) (q (w 0x1e8415e8317066a 0xdd454f8604818f 0x4040be80a082ff 0x745c688a7020a) (w 0x135c10280c702fe 0x1b7411d85c70a56 0xc00d8317066a 0xc7a050c2bd0aae)))) (q (q (q (w 0x1f743ec877f09fa 0x11a423282bf0692 0x31c36986dd0d4e 0xaf418b860906de) (w 0x4b42ca80a10b2a 0x11c02781410aae 0x16c467840a1812a 0x31e43b87e507e2)) (q (w 0x40643787a10ab1 0x3254096c4c509f9 0x814080824b10d2 0xdbc2e3846908ca) (w 0x31c15e83350b2a 0x182436986dd0d4e 0x2540a080a1062e 0xc7a050c04f008e))) (q (q (w 0x13f415f89f707ba 0x1b7435386af1146 0x1e2415e87c10da6 0x21442ca83170c12) (w 0x1fbc3ca88451092 0x13c05089291096 0x1452023c095008e 0x20a2027c1cb040a)) (q (w 0x1e1438083cf00e6 0xeb426e83a706d2 0x1f340a88033070a 0x25740f485411172) (w 0x5a439640a18c8a 0xcdc1aa40c78ea2 0x150445c86bf0bb2 0x1641b4410183d2))))) (q (q (q (q (w 0x1b8411d80f718aa 0x71c2a088b9095a 0x40415b814192ba 0x1dbc4ae88cb0142) (w 0x28602380950c8a 0x40648c81690e69 0x80c10d804d16cd 0x1cd40b48759158a)) (q (w 0x1e2c2f98101095a 0x54643187fd0296 0x5420bec4df01e9 0x286023850b0142) (w 0x11ec23f84df0d8d 0x1ba445080f70906 0x1c040a8c16900e6 0x1fa43c585f302da))) (q (q (w 0x21ac02a851282ff 0x1fc430287990a56 0x1c8202ac2170fee 0x2b2a0bfc2b702fe) (w 0x72e241847b0842 0x91400e89f100a9 0x8ec0b68701114a 0x5fc25687cd0e42)) (q (w 0x1fc43c187f50606 0x1e2435780a1008e 0x9c55e4055812a 0x207c27481a30b76) (w 0x189c0bfc4c50622 0x1c6416086190046 0x1824353872f0e56 0x1bda0e9c217018e)))) (q (q (q (w 0x5463a2816d02a2 0x1e2c2f981d302d2 0x5b437b41d3812a 0x74c05c801c83bf) (w 0xaec15b804705ba 0xbfc43240b98572 0x7a62a58491118e 0x1d3426281cf01dd)) (q (w 0x3be3a987510e72 0x2e602a80a10171 0x3ec46a82610541 0x1c54397872b0e32) (w 0x5f2104c5df0bea 0x1e6419d80cf0a96 0x64c14085e900da 0x13c37b88b50c0a))) (q (q (w 0x544262816d0d3e 0x1d1439c874d0e7e 0x1e2c2f980c70ea6 0x26fa036c9f10476) (w 0x17cc036820314aa 0x80a036c23b0f16 0x7411e80ef11e2 0x17cc2ab820900da)) (q (w 0x1c0a036c4ad0f16 0x1e640e981e9048a 0x27c434f860505aa 0x10bc09c823b012a) (w 0x1522077c04702d6 0x5ac077801d047e 0x15405c84ad00da 0x11c04a87890d5e)))))))) (q (q (q (q (q (q (q (w 0x98447f40558142 0x5a43ac80fb11aa 0x177c2fa81010e6a 0x11c05080550ffa) (w 0x1594103836080ab 0x1b627d82dd0136 0x1e0c3f883170d7a 0x2543fa80550ff2)) (q (w 0x9241bb40a18a16 0x2f7a05cc4ad0e42 0x26c3808531114a 0x1af439082dd02da) (w 0x2e43c187f1062e 0xc0c45585990056 0x1fe405c80a10fee 0x1a9c02a80470fea))) (q (q (w 0x1cb2050c0950c12 0x1cc4395871900da 0x3be0b487508173 0x13b439c874d00d9) (w 0x142c05c80ef02d2 0x3be18b86bd0576 0x1e2c2f9819d0405 0x4040b587148203)) (q (w 0x92412082470dea 0x77a080c7310e56 0x75a0a8c7550492 0x7e4026802104c2) (w 0x26fc46a817b0436 0x1e2c2f982030dda 0x542026c5df0bea 0x12b4080804d02d2)))) (q (q (q (w 0x25402a850b01de 0x2152077c0a1008e 0x14bc2ee81470b26 0x8c0c484910a56) (w 0x1c6439687150136 0x1cbc39882c10e56 0x189c45281a28137 0x18644f6802b0dee)) (q (w 0x1d3426288ab02da 0x13b448e87530e72 0xb7404d86090d4e 0x5a418b86bd056e) (w 0xc5c35e82dd0136 0x26e15c82bb056e 0x18644f6802b173d 0x1314455804f0482))) (q (q (w 0x1cc439587190e5a 0x22ac429404f8e5e 0x8bc17082a1033e 0x71c0348261003a) (w 0x23540268b8d02f6 0x54407d8203137e 0x1a9c3c585f30296 0x8ec2ef85f50c12)) (q (w 0x12b40278169095a 0x11c05080ef0136 0x1abc30486a700aa 0x68a027c0950f12) (w 0x17a431387bb1502 0xac3d688630c32 0x27b445587fd0572 0x1a9c4368873098a))))) (q (q (q (q (w 0x2f7a04dc8770c12 0x26c25688df048e 0x131445589ed0056 0x1eb443b80ef10e6) (w 0x1a9c027886d10c6 0x13e02a80950c12 0x1afc4c983ff05b1 0x160202ac337060a)) (q (w 0x12b445185c708e2 0x1c840b489190e82 0x1b742ab85bf0f06 0xc5c023850b0b2a) (w 0x13e4441409b809e 0xd94063856d0a76 0x8ec026852b040a 0xaf419a88a30b8e))) (q (q (w 0x1b7435385950136 0x13c04a83170c12 0x26e28580470aae 0x19042e385350c39) (w 0x1c840b482631232 0x2d43c187f10b7e 0x1f0436e86c90af6 0x1fdc18183170c12)) (q (w 0xee42f540a18b2a 0x13142f7802309fa 0x1cbc38c872d0582 0x182435383170da6) (w 0x4063d0853a81df 0x15cc26084f90335 0x12643d9828c82a3 0x31c39c86f7020a)))) (q (q (q (w 0x1b6c4df81530156 0x2540a5862f0802 0xe143c5867b0be6 0x4040a88169075a) (w 0x135c1b2820501de 0x8ec22985c70a56 0xcd445186d30dba 0x16542ab85bf062e)) (q (w 0x11c04d80a1057a 0x337a04dc04f012a 0x14e40c480a1828e 0x13ec37d87cd0a6e) (w 0x1e0c3fa87f910aa 0x16f2063c5950fe2 0x1e742ad81890142 0x28610284d710d2))) (q (q (w 0x532077c7a50a75 0x3bc27d889b1106 0x134100842f0142 0x182435386d30b7e) (w 0x171c10288a306ca 0x165415e83170dba 0xf7464a404d866a 0x21a426287c109fa)) (q (w 0xd94102804d0a5a 0x1b4c36e86a70b8e 0xc5c30483351146 0x11c06382bd0b2a) (w 0x11e02780950136 0x298420e85710d6d 0xf0458c82e50652 0x13e22a8542809b)))))) (q (q (q (q (q (w 0x280a04dc2f9094d 0x237a050c0470b56 0x16ac3e6406d80da 0x114c21840c7808e) (w 0x25340118419161a 0x1a5c07b85ab0fba 0x3be3c58689062e 0x16ac39f842f0fad)) (q (w 0x3ec023809501de 0xf32050c0a1018e 0x1f7a063c9990902 0x106a077c7d51806) (w 0x11c2d5406b80d6 0x18b41ee890c81f7 0xd7c5868b5700f2 0x1f5c47b83b3161a))) (q (q (w 0x1dfc03586ff02da 0x8c38f80d10fb2 0x843448697129a 0x1f343c585f302a6) (w 0x28436083170ca2 0x11e04a804701f6 0xc1eb801b07e9 0x21e043801c80d7)) (q (w 0x1e9c2f08a63124d 0x14c0c8407780ee 0x25624c838306b2 0x34c02540a181a6) (w 0x1f2c188814f1506 0x1a3c344867b0be6 0xd1c0bb404b8f16 0x18e4301881681f7)))) (q (q (q (w 0x41618a89408203 0x8b204ac67b0129 0x1efc4ae8b9d0416 0x15043da8958828f) (w 0x12e422e84788297 0x53e20f8516829b 0x1e40a9805315d9 0x34009849280f3)) (q (w 0x1654099415185e2 0x4941a9881c8323 0x333c1d94125801e 0x333c54683c08337) (w 0x10640a6890a833b 0x960128326829b 0x10aa0d1c80d0fa9 0x15dc39341d3999e))) (q (q (w 0x2f8403141d78e2a 0x1824364857f076a 0x1cd423688dc83bf 0x69c00e41e98e2a) (w 0x79e0f3801c834f 0x720d8c1b10039 0x6a400e41b5836a 0x236046801c8353)) (q (w 0x72101c2310039 0x85c0f8420584a6 0x81e10b825a83e3 0x720f2c1e50039) (w 0x22400e408b8116 0x826115801c8113 0x720d5c1ab0039 0x93400e420b84a2))))) (q (q (q (q (w 0x8a6114801c8457 0x72117cab10039 0x85c52142318daa 0x936548801c8467) (w 0x72128c9f10039 0x28cc00e425395fe 0x9e6547801c84b7 0x72140c74f0039)) (q (w 0x2eb400e429994f2 0xa86599801c8537 0x7215cc6470039 0x25d400e42bf97ca) (w 0xb56613801c8583 0x7216bc2170edd 0x21f400e42d98c02 0x51e10b814685c3))) (q (q (w 0x72172c2171721 0x22a400e415782ae 0xbe6614801c85e3 0x7217fc9070039) (w 0x12d400e4303946a 0xc1e10b8960860b 0x36a186c9e70039 0x4400e40db842e)) (q (w 0xc7e53d801c8023 0x72192c9390039 0xebc00e432794a6 0x7760ee801c8653) (w 0x7206ac21701a9 0x85c3104337908e 0x3a6074801c8677 0x72030c0610039)))) (q (q (q (w 0x2c5400e434395ea 0xd6654d801c86ab 0x72175c2eb0039 0x1ec400e43318662) (w 0xd9610b861286c3 0x721b4c5db0039 0x151c00e436f8b0a 0xde6594801c86ef)) (q (w 0x721bdcafb0039 0x24b400e438390be 0xe6e10b8b588713 0x721d3c8c10039) (w 0x3f400e43ad94ee 0xebe10b83e081fb 0x721f0c48d0039 0x289400e43db87b6))) (q (q (w 0xe601c801c87db 0x720f0c1e10039 0x99400e4235846a 0xffe2ae801c84cb) (w 0x72200c5a70039 0x17dc00e437586ea 0x6e60dc801c880b 0x7220bc6f10039)) (q (w 0x85c086427384e6 0x106e10b85e4821b 0x72078c0f10039 0xcc00e441f9276) (w 0x7624b801c8067 0x11f214ac2170529 0x116c52b4217842e 0x75e0eb87348843))))))) (q (q (q (q (q (q (w 0x15ea212c15b0e51 0x1cc2218c4d909a6 0x9042b0445582c6 0x21bc0d9886688b3) (w 0xc5c35e86971096 0x316062886888bb 0x1bd2231c047128d 0x5ec1f244658ef6)) (q (w 0xe54287837e87cb 0x6de3dc81b700ea 0x3ac440815d1431 0x886622822086ff) (w 0x3fc45983630941 0x182c15d882b08b6 0x30207fc78b11a6 0x1d7c18988a3047a))) (q (q (w 0xb5c060c851057a 0x1e5428585570c8a 0xba632582e88627 0x1d843b5819b19bd) (w 0xf7c23a419b808e 0xc5c1cf8acc86c7 0x8a1efc19b0fc2 0x11a61ef85b10a8a)) (q (w 0x11a41d986571585 0x66c1ef85b10046 0x68e0d187e487bf 0x11a638481610e51) (w 0x1f5c2d784738aea 0x66c42683170d7a 0x5b438b419b87be 0x1dec37c819b07bf)))) (q (q (q (w 0x1dc418b86bd09f6 0x119223ac0470eea 0x58c396816309f6 0x11d418b86bd0336) (w 0x119623a819b02ca 0x101e20383110e59 0x66c23a846508a9 0x90e1218b7c88ab)) (q (w 0x1152232c16d0df1 0x11d602387610b5e 0x1cfc15d816511f9 0x66c3e687e1085e) (w 0x66e22a84750b5e 0x2a656e80a90df1 0x298a22ac375083d 0xcd415e89dd0e1e))) (q (q (w 0x11c0b3871688eb 0x1dac5af842a82cf 0x1dac1c980470ec2 0x11c0b386f902d2) (w 0xa0b3c0470e2e 0x5b43b5442b88aa 0x5fc66f44558856 0x1dc43b181410ee6)) (q (w 0x227c31286ef0d52 0x66c3b084550df2 0x1d6c18b86510eda 0x50632280470e2e) (w 0x11bc29d812d0bd5 0x118c0fb85c708e2 0x1dc42ab81410ef2 0x1bbc354878911f2))))) (q (q (q (q (w 0x9142f786091126 0x1d8438b84550df2 0x1db43ad84ad0336 0x16ac02387630576) (w 0x1cdc2d780470ec2 0x4b6023876102ce 0xf0458c83870cfd 0x5b43b5862d08d6)) (q (w 0x8fc11e86f90bde 0x1d6c3c584ad11a6 0x11c3b182bb0eda 0x4b40b387370e2e) (w 0x17bc235412d808e 0x246437087208283 0x56407b81210886 0xbe45da80a702ba))) (q (q (w 0x6c418781c70c8a 0x2244cf81610e3e 0x4860cd8333025a 0x9440f983251715) (w 0x14220b3c19b133e 0x2d541ff815703ba 0x59c4cf81b105aa 0x66c18780890666)) (q (w 0xc3ab4157825a 0x59c0ae891902ae 0x267c38f81b10242 0xc3c04481610666) (w 0x562044c19b025a 0x2ed410280110616 0x2574078814b0412 0x9442a084431196)))) (q (q (q (w 0x171a078c19b025a 0x11c42ca82450a76 0x214438482df03ee 0x12743f787950e96) (w 0xc5c32886970dba 0x8c48c819b0aae 0x3a4090c5b102b6 0x56404680028297)) (q (w 0x10f40898403019e 0x16c40118b510e52 0x55e285814b01d2 0xc5c34b89050e51) (w 0x142c078814b02ae 0x4b404480e90c8a 0x52e1c983b281e3 0x114c0f041578e1a))) (q (q (w 0xc5c34b8b0d0006 0x227c312817e82cf 0x212442587090576 0x1fbc42287950e96) (w 0x19442d8802302ce 0x56c37786a9062e 0x97c04e416781d2 0x2340f98a00813b)) (q (w 0x1ca20eec0070362 0x9440b381dd0006 0x4b404480e90336 0x15ac5c1416781e2) (w 0x2d4439087e7070a 0x1a5c0cd849d02b6 0x3a42d88023062e 0xee433284e883bb)))))) (q (q (q (q (q (w 0xc444ee817913ee 0x2144494884b057a 0x7743f787951092 0x1b7407485b10046) (w 0x1bbc35886a9062e 0x4b404480f102ce 0x3c6324882a8113 0xd043ea8ac90e7e)) (q (w 0x2d2428c808306ba 0xb5c1a487df17f2 0x1ac431684750fca 0xc5c37786970dba) (w 0x1dfc3ec87d70fba 0x59e322819b0f9a 0x734130806b0e69 0x1b8414f8c6f02f6))) (q (q (w 0x246439080f71a06 0xc075815d1102 0xc5c369878b11a6 0x66c0a385df0bea) (w 0x302035c1610c8a 0x66c2ab87ef0f2a 0x30618b86dd0ca2 0x51c060806b0241)) (q (w 0x59c28586450336 0xa42090c12d0112 0x3ac12f8159006a 0xed41b680030bc6) (w 0x114c227844d0682 0x4840f488dd0226 0x234c36480c100d6 0x51c3c586090cf6)))) (q (q (q (w 0x59c322819b0a16 0x1c52035c12d0112 0x1cbc3908b8d0576 0x3ac0ae888101ee) (w 0x1d2a060c1610006 0x1fbc2df8ac901e2 0xf742b840f18f2a 0x17242bc84fd14c6)) (q (w 0x21442ca8335057a 0x14641a0834501e2 0x24a44258b49039e 0x1fbc42287951092) (w 0x1aa418b86dd0da6 0x182436486ef0d62 0x89400f87e681e3 0x1d411f83930f72))) (q (q (w 0x17f43f88701003f 0x4862ef86390f16 0x51e3868b870ea5 0x131415d809d0539) (w 0x73c3dc870b0dee 0x177c2fa8639028e 0x48404ec6ef0d52 0x1c07583571592)) (q (w 0x59c07880c10006 0x1c82090c19b0906 0x123a0a3c5cf02b6 0x27408981798b62) (w 0x1c00480eb028e 0x3c406080030242 0x4b4044816700d6 0x59c1bf800280d7))))) (q (q (q (q (w 0x24a4647884a813b 0x66c3f788350626 0x1ac418b86dd0ca2 0x12ac5ea40c18dde) (w 0x30404e84190766 0x59c03585b10046 0x4b2035c12d0112 0xea2044c06b086e)) (q (w 0xadc2d682df11ee 0x136c2e985d90b26 0x138c2ab85410756 0x11d43f286d300d6) (w 0x19443c588d30c5a 0x1f5c04483170dba 0x66c3e6877f0fb2 0x3062b88a62813b))) (q (q (w 0x1a9418c83d905be 0xe141af8453046e 0x8c47b83b3161a 0x120c369806b09c6) (w 0x234c31684750fca 0xc5c36e86510f16 0x1dfc3ec87d70112 0x16b404e819b0f9a)) (q (w 0x27603585af00d6 0x1f9c1e0862d06c5 0x1a5c0fe83351566 0x1d411f83930ca2) (w 0x1f643eb86ff062e 0x10e404e85af0f9a 0x222a04ec08900d6 0x1d41c982b7052a)))) (q (q (q (w 0x1f940ae86ff18b6 0x235c39f862d08ea 0x3fc32886970dba 0x1f5c3ea83170dde) (w 0x4b43e6877f0fb2 0x274044819b00d6 0x4b2035c06b0b5e 0x4b2044c06b02ca)) (q (w 0x120c565409d82be 0x13a2078c19b00aa 0xc442628b4d0b76 0x8c39783b50e5a) (w 0x16bc2d8805501e2 0x58c38f815f08f6 0x1aa4096806b0336 0x1563c586890dde))) (q (q (w 0x171c238817f0a75 0x9142ca81f70c4a 0x1bd439a8023113e 0x16c4395872d0e32) (w 0x12b42d787210e2a 0x1b7435480551232 0x155c18b86ef0ca2 0x58c38f815f0112)) (q (w 0x3c6096806b0336 0x15448c82c90959 0x58c078809d0112 0x1aa02ac06b025a) (w 0x75c3904089813a 0x177c2fa844302c6 0x1e2c34780890c8a 0x1ac02a83170dba))))))))) (q (q (q (q (q (q (q (q (w 0x4b204ec12d0336 0x12cc39340f182c6 0x1c842d880230e2a 0x1a3c078809d0e5e) (w 0x1ac09b80890f16 0x4dc2d78055025a 0x207a011c12d00d6 0x1564368873171e)) (q (w 0x1bfa035c0e90259 0xc5c2fd87d9003e 0x1f5c0ae85df0c72 0x50200fc06b025a) (w 0xe344158b19047a 0x1dfc4a688f70fce 0x1cfc3eb806b0fb2 0x7e01187cd003e))) (q (q (w 0x7e00f81370259 0x7e00f80230b55 0x201c3e8800d0585 0x58c38d4023803e) (w 0x1d9400980170046 0x7e00f800d008e 0x4f433340238526 0xfc2023c01f0f92)) (q (w 0x1f843eb89c10b76 0xd0c29583170d7a 0x1f5a035c01f0c8a 0x142c2df87e10366) (w 0x22618b86bd0d2e 0xad415b89df06f5 0x27600f81e7055e 0xf6a044c0890fb9)))) (q (q (q (w 0x1ac04e80890b16 0x82c561406b803e 0x27435e878f0ac6 0x7c11d8061062e) (w 0xf6c1aa852b0406 0x79c322834304e6 0x1ac2d5801f00d6 0x2263de8b2c80d7)) (q (w 0x121c0de83c913ad 0x4741698677148e 0x14c45ef409d803e 0x220c01589c109ae) (w 0x1af427d88ab13da 0x131437786a9062e 0x11743eb87e10fba 0x1dfc4f5402b8b7e))) (q (q (w 0xc5c0a786cd08d6 0xae035802a81e3 0x21b207fc1990fc9 0x3fe3f080ff055a) (w 0x44e3f281990fb9 0x44c06287110f81 0x80408e83e7076a 0x31600f87df01fe)) (q (w 0x314424842910d5 0x7c0e381e50fbe 0x80416387e4818b 0x184415b82b3023a) (w 0x1f8400f87df018a 0xf9a015c06b0056 0x29a415a8231109e 0x6643bc40c5803e))))) (q (q (q (q (w 0x44e262886c81ff 0x7a090c267003d 0x9b400f412d84d6 0x506166801e826f) (w 0x7a0a3c2cb003d 0x7ac00f416783c6 0x5fe0f3801e82f7 0x7a0cdc63d003d)) (q (w 0x4a400f412b8256 0x47608e801e8253 0x7a093c127003d 0xaac00f41238246) (w 0x6f6153801e8367 0x7a088c111003d 0x45400f411f823e 0x736157801e822b))) (q (q (w 0x7a0e7c2b3003d 0xb4c00f41d78562 0x78615a801e83bb 0x98a0ecc02303b1) (w 0x8c0ea41e38046 0x79e138801e83ab 0x7a0edc1db003d 0x9d400f41e583ca)) (q (w 0x7ce137801e83d7 0x7a0fbc2a5003d 0xaa400f423785a2 0x986480801e848b) (w 0x7a131c7b7003d 0x25ac00f4267946e 0x9b62af801e84d7 0x7a137ca93003d)))) (q (q (q (w 0x8c400f427193f6 0x8ce119801e8463 0x7a13ac0230c3d 0x94c00f4293964e) (w 0xa56583801e84a7 0x7a13cc279003d 0x286c00f429d8de6 0xa961cc801e853f)) (q (w 0x7a153c32d003d 0x2f3c00f42a98f1e 0xab6584801e8557 0x7a157cbeb003d) (w 0xafc00f42b18572 0xad61d1801e8567 0x7a15cc2e1003d 0xd9c00f42bb85fe))) (q (q (w 0xafe181801e857b 0x7a165c305003d 0x8c03742cd932e 0xb46183801e80df) (w 0x7a169c30d003d 0x1df400f42d59992 0xb863d5801e85af 0x7a17cc31f003d)) (q (w 0xc9c00f42ff93aa 0xc164aa801e8607 0x7a183c329003d 0x46c00f430b86e6) (w 0xc3641c801e8237 0x7a06ac0d5003d 0xcdc00f4313936e 0xc7e409801e8633)))))) (q (q (q (q (q (w 0x7a192c33b003d 0x84c00f406180c2 0xc9e1a1801e8427 0x7a194c359003d) (w 0xd8400f432d8662 0xcd61b2801e8663 0x7a05dc0bb003d 0x46400f433792c6)) (q (w 0xcee1bb801e8233 0x7a1a1c903003d 0x299400f41318262 0xd564e9801e868b) (w 0x7a1acc379003d 0xe0c00f435f86f6 0xd8e598801e86c3 0x7a1b2c7c9003d))) (q (q (w 0x1fec00f436795d6 0xdce40d801e86db 0x7a1bbc389003d 0x52400f40498092) (w 0xde61f0801e8293 0x7a002c0230009 0x230c00f437b87b6 0xe0e1f6801e86ff)) (q (w 0x7a1c4cc59003d 0xe400f43818702 0x8d611a801e8073 0x7a1ccca69003d) (w 0x25fc00f426584ca 0xee6202801e8747 0x7a0dcc1b9003d 0x63400f43d9882e)))) (q (q (q (w 0x9ce139801e831b 0x7a1edcced003d 0x197c00f43e187e6 0x8e0118912803f) (w 0x7e60fc81fb0959 0x2b405783490afd 0x7e60fc827487db 0x213443b813b0ea9)) (q (w 0xdb213ac7a510b6 0x66e1dc819b07a6 0x1ac43f2827f0fbd 0x82c1d6427f8dde) (w 0xac4a68628875b 0x1f9409d873e8057 0x5e21e9c77f0fb2 0xfce049800903ca))) (q (q (w 0x3843608b5103a5 0x6cc2d88291019e 0x24c0d883f301ee 0x181c5cb41d38b56) (w 0x1aa41f9c84b1092 0x1ac0e985ab0dde 0x2e920e9c02b00c2 0x21c0a98ac30766)) (q (w 0x28042ef861700d2 0x240d8817901ee 0x1aa41f98093000e 0x74c2d580610dde) (w 0x2d5a015c06b0056 0x113a035c7d30832 0x1f6c1ab8205093e 0x7940bf81410906))))) (q (q (q (q (w 0xa0c4de830883a7 0x1f6c102832d0a0e 0x5fc1f383cb028e 0x6e40eb81d303ca) (w 0xd2453687e48507 0xadc4ef85088613 0x64c16d432d82fe 0x1ac0e98283065a)) (q (w 0xf9c1da878b0d12 0xac0dc81d70fae 0x5c2141c17f03ca 0xbc2eb828501ea) (w 0xa8449a899f0642 0x91431185b30636 0x4740f2812901ae 0xccc0b940f58056))) (q (q (w 0x1dc455d877282e7 0x175c1da81530b26 0x3d4190840f00d2 0xc6c0b982a1126a) (w 0x1b242ef86170c46 0x79409480d70c12 0x5fc07b8245023a 0x1dca07ac02b0b66)) (q (w 0x1a40a9877110d6 0x1f6c39983690a56 0x71c01581b901ea 0x4a406b85df0c2e) (w 0x5fc07b824503ca 0x1f5c07b811d07a6 0x12ec03540f58506 0xdb40b9c3b50fae)))) (q (q (q (w 0x5fc26580f5129a 0x13fc2e68a1c8507 0xa162ce87db040a 0x127419983ad0a11) (w 0x1ac1da8591050a 0x474122894d0fa6 0x1e2c34483170d2e 0x794141812901ae)) (q (w 0xac0dc84cb01ea 0xee206bc7d702fe 0x35c0d981e5161e 0x1040b840f582fe) (w 0x2743118409081a 0xf9c13b827d03ee 0x6cc0f28009091e 0x33cc436417182fe))) (q (q (w 0x1b242bf81710b2a 0xf9c1da860914ea 0x7940bf802b01ea 0x3d606b81b304be) (w 0x3d41f3894d02e5 0x5fc0f280d70366 0xadc4ef835e81af 0xb6a07ac1cd03c2)) (q (w 0xe64061826b028a 0x7a20a2c2f906ca 0xc5c20886970062 0x1ba4384403194a2) (w 0x177c01886170ed6 0x81401c827d0b66 0x11240c282770666 0x3dc08e81290566))))))) (q (q (q (q (q (q (w 0xbc429480f5028a 0xac0dc86450652 0xd544ae403181ae 0x278435086ac828b) (w 0x8140a2894d0fa6 0x4741af823b0666 0x5c60e681e1056e 0x32b4155858905a9)) (q (w 0x80c12d81a906f2 0x4dc0f583a70b82 0xac0dc803102e2 0x9ec159403181ae) (w 0x35c01880c502e3 0x237420880e282e7 0x114c18b86971632 0x6e42c386230b66))) (q (q (w 0x6143eb83d304fa 0x8140b981cd05c2 0x4ac09482b30666 0xac06280f7023a) (w 0x9c2018c03101ae 0x6a40c5805f0b1a 0xe9c2e082031316 0xc407a813703d6)) (q (w 0xc601581b901ae 0x214206bc11710a1 0x191413940e395ce 0x5fc18182d706c2) (w 0x45e0d8829081eb 0x51416d818f0072 0xacc14782a9039a 0xc3407a812b0252)))) (q (q (q (w 0x123a07ac17f05b2 0x7940e98357055a 0xcdc10141458906 0x3d412885b1028a) (w 0x14240d3829082e7 0x123c0f9830b031f 0x3d40ed81e50b62 0xb3c42841a982e6)) (q (w 0x80c1ba825f1252 0x1b240b981a903c2 0x75a07ac0f50c12 0xa3c10282a9147e) (w 0x3d62d580f50476 0xa420b9c0310056 0x6cc1dc81b10542 0xc40b9812904b6))) (q (q (w 0x38436087168353 0x8a41dc8291019e 0xaa40b9812901ee 0xac0d48205051e) (w 0x4a411c801f0062 0x81414781730256 0x38601580310352 0x7a424e813506fd)) (q (w 0x1d2a09ac3170d2e 0xadc0e641b98dd6 0x35c09a81b883d3 0xccc10285b101c2) (w 0x4740d4823b051e 0x4ac09482390362 0xae018802b02e6 0x70c1c880f10d85))))) (q (q (q (q (w 0x7743eb87e10e7e 0xc618b86bd0d2e 0xee4070c12d0e79 0x9e401881d703b6) (w 0x3c601582310c8a 0x76c07880090111 0x191413c803103ae 0x73a078c02b0462)) (q (w 0x1f82018c0f10062 0x14b43f240f18c22 0x4d63ef88710fc2 0x1914018837b038e) (w 0xadc0e741738056 0xdec0d4c7df01e2 0xc601881730c8a 0x1a5c36182670fa9))) (q (q (w 0xeb437f4173862e 0x5cc1ec82cb073e 0xc401587e1062e 0x5cc3f040318fae) (w 0x68e5b681a282e7 0x1f720dcc14d08ad 0x16fc22e81eb9582 0x1ac40e3817f026a)) (q (w 0x9e209ac02b0dde 0x2240e6425192ae 0x4d41b9817304de 0xac018864504a2) (w 0x95209ac02b0346 0xc5c35e86970a16 0x1a5c0dc85bf0fc2 0x5ce09a802b062e)))) (q (q (q (w 0x10d420e88cd0131 0x1f7445787d501de 0x1e2c34785bf0d82 0x53c18b86bd0386) (w 0x5cc09a87e10ec2 0x6e4015803101ee 0xac09a83170d2e 0x266097883e8063)) (q (w 0x8a018c0310fad 0x28ec18140ef8d36 0xcc4322858b00b6 0x16e0bf895d0a82) (w 0x4ce4e785b90265 0x155c3f287d90faa 0xac018805b0a16 0x774129405b8fae))) (q (q (w 0x7ac5d081c70e7e 0x1e2c34787d50fbe 0x16c01586ef0d62 0x1bfc039839c826b) (w 0xc409a83330faa 0x4d601585df0c2e 0x7fc35a804f0099 0xd1c4d68513019a)) (q (w 0x1da449280830c5a 0x4d43b687710ee6 0xc5c37786970d62 0x16c01885570056) (w 0x273408140318b7e 0x23dc3168347135a 0x1a5c3e9877f0fbe 0x1e2c344867b062e)))))) (q (q (q (q (q (w 0x1a2403587d5076e 0x1d844a687d30f16 0xc602d802b0062 0x126c0fd863103a9) (w 0x16540f587cf07ae 0x1f543ec87df0fca 0xc5c34b85df0c2e 0xc43b086ef0d62)) (q (w 0x14ca026c05b0056 0x273c34d89a50832 0x1f941a389ad0c5a 0x1a5c3ec87df0faa) (w 0x26b4275404f862e 0x10c58c8b0d16e6 0x1db43b48b4b0656 0x1a5c347804d009e))) (q (q (w 0xac01883170f16 0x3ba018c7d700b6 0x21b44398b3f098a 0x185c3e786ef0d62) (w 0x256c1f040438bbe 0xac322827904a2 0x4ba026c0310b56 0x18437786a90b62)) (q (w 0x1e434d81f8809f 0x177c30b83470106 0x1bbc358878b0cf6 0x16e049801b00c2) (w 0x1b0c1c884190049 0x53c02d824f068e 0x70c3c5867b0d2e 0x13c18b86bd00c2)))) (q (q (q (w 0x1dc43038ba4804b 0x1aa42df845d004a 0x1b0a027c0610dde 0x13c0ce80251932) (w 0x9603083170d2e 0x208a027c1571059 0xb9a02dc7070296 0xeec3cf406b8832)) (q (w 0xfd42f085eb07f6 0x26b43e7862d0d36 0x13c02d83470a46 0x1a5c2ef86170c1a) (w 0x1b2437786b1062e 0x2d7420a405b8c12 0x10ac00d85b100b6 0xc401580250006))) (q (q (w 0xc5433c4025809a 0x1a6c3e7802300fa 0x20d4425892917ee 0x1ac4012876b1092) (w 0x1342ef86ef0c2e 0x8e01885ab0056 0x9600a82370561 0x8a015c45b13f1)) (q (w 0x1af4239403181d2 0x3d40308093062e 0xc40118359024e 0x3ac0468158809b) (w 0x1d1a03cc00300b7 0x24e41688230842 0xe044cf820506fd 0x24c1d9839100c2))))) (q (q (q (q (w 0x6c414f878b0d1e 0x47c11c80eb011a 0x1e407b81110246 0x16d43e04079832a) (w 0x1aa41de87cb09d2 0x212c37785ab098a 0x20944248311106a 0x13403c82d3019b)) (q (w 0x8e0188023032a 0x10fa018c09d054d 0x44407b826117fa 0x1c1a026c11f0246) (w 0x1e61c9872702c2 0xee2026c04d11a1 0x216204ec17f164a 0x15c23b8ab50416))) (q (q (w 0xf440988015011e 0xf8456d8327060e 0x27406283650732 0x191401185b30462) (w 0x11ec2f8844e813b 0x77c2f18112818b 0x3c415b81d704be 0xf2c06281c70fbe)) (q (w 0x182436483b50046 0xd940bf848f07ce 0x3be04e80090462 0xcfc10482290075) (w 0x1fcc2a989b50672 0x102c07784dd0d8e 0x3140ed840d0812 0x5fc24783e70796)))) (q (q (q (w 0x27400483650462 0x1624178403b8046 0x163c0c6409d8556 0x8441d3838306f6) (w 0x2741bc80350406 0xc0c17c8399116e 0x276011817f07c2 0x42062c1e50335)) (q (w 0xa944c58a010376 0x16340f040118732 0xec04e84cb018a 0x3c602f801081df) (w 0x7840c280ef08a2 0x27426580c504da 0x2f1c22740ef8076 0xa84020871e81eb))) (q (q (w 0x1e2c3448b570822 0x1fcc48889df0fa6 0x1a245ab841101ea 0x240eb82b70f16) (w 0x27400383e7076a 0x3bc011894d0fa6 0x1c1f3858d0076 0xee01d809d01de)) (q (w 0x43a04ec1f70e79 0x3be3f081d7056e 0x3fe3b880ff0ee5 0x20ec42181991079) (w 0x14240df899e8207 0x71c233410f86e2 0x20fa089c6ef0d62 0x20c3b441038206)))))))) (q (q (q (q (q (q (w 0xaba097c7710ee6 0xb1c16f4131826e 0x4d6217873f0fca 0x1de43b483a50699) (w 0x42454b414b8ee6 0x17cc3ea842f0e7e 0x8c01d87610f16 0x1cfc50a87e48077)) (q (w 0x4263ea842f0fbe 0xb6a07fc0ff0ee9 0xbc14f414f931e 0x90c3b0402f805a) (w 0xee01d80f70046 0x1dc20abc069133d 0x71c0e741738a0a 0x6365cc8694830b))) (q (q (w 0x94201dc0e90075 0x19144ad40e9824e 0xf8418182d707b6 0x5fc01d80230066) (w 0x23c0b6871a8333 0xcc094812b045e 0xce0cc803b0046 0xcc12886450b55)) (q (w 0x552019c1990076 0x16c401d415582ae 0x174c367858282af 0x11ec22780f50792) (w 0x6660f283e70046 0x5b4389824b0e19 0x1fcc21980f48337 0x1d0c451805481eb)))) (q (q (q (w 0x3d417e86a508a6 0x924148819f0336 0x1b740308023095a 0xc2c1ed8157062e) (w 0x7941f383b9079e 0x66401d82b9056e 0x15601984cb018a 0x154004848f0b55)) (q (w 0xcc0ab803b03ca 0x2074078848e80ab 0x15416b81e103e6 0x15601d803302ae) (w 0x276090809d03cd 0x8ec14880cf02a9 0x3163c585f3095a 0x16ac37786b1025e))) (q (q (w 0xabc15b87db034e 0xcc01d809d03ae 0x2760ed81c700aa 0x6244bc807d04d1) (w 0x8a412383190402 0x1f3c06284ad034e 0x148c3c585f300c2 0x71c08186ef0d62)) (q (w 0x1824364860d056e 0x6c4062407d8b56 0xadc03e80a50772 0x1c1203ec03b03ae) (w 0xe5451e40a58c2a 0x6c40c040f180e6 0x16ac03e817281eb 0xec02a809d02ae))))) (q (q (q (q (w 0xeb4052407d8066 0x1f412f82a907b6 0x5cc30486c901e2 0x79404e81570b56) (w 0xec030803303b6 0x8ec101407d80aa 0xadc15481a7095a 0x8c02481cf03c2)) (q (w 0xaa204ec03b00fa 0xf6a0aac20b0456 0x5541bb82030362 0x78412f80f1014a) (w 0x1b2404e85b102e6 0x15403e82d70c12 0x15601d80610066 0x1f602482a903c1))) (q (q (w 0x1f6c15b81a70189 0x2760ed82af03ae 0x7142eb856705d1 0x21641b4802d0912) (w 0xaa41ed828b09fe 0x27409083a703ee 0x1ac43bb8199025e 0x8c02a85ab0dde)) (q (w 0x76c0e380330076 0x8a4148409d83ca 0x123c05e81f3031e 0xec2d5815707ce) (w 0x1422052c1e503b6 0x2f60ed81a70452 0x3c606282b703ad 0x219c41e804b1059)))) (q (q (q (w 0x15bc29588710f42 0x16c40348a3d070a 0x4841d38431021e 0x4bc05e80f104be) (w 0x71c0ed809d014a 0x182436486ef0d62 0xcc01d80550b56 0x12b411d8b4e813b)) (q (w 0x1f40e780a5856e 0x154019809d05b2 0x2ef202ac03b0046 0x76c019803b13e6) (w 0x1f60118055048a 0x1a44191878d0f89 0x114c268843f0882 0x215204ec78b0d1e))) (q (q (w 0x21c44f488670822 0x1b02078c52b0aa2 0x1e2c2f981530042 0x3c42ec809d0043) (w 0x4bc2d880990c1a 0x182435486b10d92 0x1840e380f70dde 0xcc59685930076)) (q (w 0x8c02a824503b6 0x1f601d85ab00fa 0x26636080cf0521 0x3dc09483b90362) (w 0x1f407f80550366 0x276019803b038e 0x3c610082c7052d 0x3c408a81170771)))))) (q (q (q (w 0x1b0401080cf0086 0x3dc07f809d0206 0x18402a81b3038e 0x16ac03e80330076) (w 0x168456540218076 0x8c094847b1336 0x10e02a82450066 0xa1c2cf85cd118d)) (q (w 0x21741dc84ff016e 0xa440d381b10452 0x1ac409786c1019e 0xcc3bb80430dde) (w 0x6cc0ed81c701ee 0x842d885ab048a 0x10e01d80550046 0xb1c40f8a4b113d))) (q (w 0x1de458087730df2 0x1db43b887370ece 0x177c32d80990eb6 0x4a41dc801b083e) (w 0x16ac0d980f7023a 0x10c05e80550b62 0x1f601d80330042 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126456119214177),(2,229702273901608966),(5,98967590600839),(8,93468824289326),(10,98967590600851),(12,107212048482320),(14,1085494517749325870),(15,9334876754598251790471),(16,8855473089958984794158),(17,126458871169070),(18,1139509673046728750),(21,4243188036150669582362),(23,129201811284014),(24,16980336797),(25,1058472369289674798),(28,129202750808110),(29,126456857804846),(30,123159598211216),(32,7969898747490334834823),(33,9335088435875433136174),(34,134702188298408),(35,5801219808203854782019430184280078),(36,139103321907373),(37,34760417793609769295298591),(38,57493654617255370003802555713768702067),(39,1053959970213412961),(42,1035934577527570478),(43,1139534415481421978),(44,626470506329990310133056618611),(45,824246153319079982),(48,131953677172782),(49,58830449360938),(53,34760307099634528155877407),(54,911161349783889534680591360034),(55,32342344757422825855483921),(56,15975330753636013957137),(59,309515234700982516813815472134),(60,981872136451473489),(62,8486488668888892686382),(65,13355960682153648021546),(67,79724190687278),(68,5132043911671826842771677682745459),(69,87420772114478),(70,87420772081710),(72,1080984317696565360),(73,856725237389674878262953295898),(74,583942155996585598118379497838247522975750),(75,284757342565278252218162888735),(76,824256599483998234),(77,76473450479738443814740082),(80,3724368744993824620562818228358145883599159310),(82,9298244509318107340968),(83,94018043199622),(84,391232577913118867024146456606),(92,111230030877612750159036477),(93,12617703571),(94,623994626214575594984090951726),(95,64684246680382504472526987),(96,30226244885683269959802914),(98,6752310062974859853855),(99,626470506329990310133056618610),(100,1080987068153249904),(102,70730646958655890775269472),(106,9335106444225487724591),(107,1135030265762152572),(109,70730241085224981237751855),(112,626470204061502298493289652339),(113,1135030261869445181),(114,307043890308155357140560953378),(116,1058470167917584430),(119,1080987617842315418),(122,7158160951150134771758),(124,3948053617577990176774),(125,481941791085092878),(126,1085496718316118062),(128,15975330754186642186254),(130,12322888952684684238855),(132,104581381609644595720142879),(133,270241818246070289),(134,824246153520504879),(136,10671595675),(137,8634112174269348012147),(138,10537361555),(140,8670789457197181001843),(141,100616723710103),(142,14698127515),(143,10671579283),(144,12282405043),(145,10671579275),(146,8670956120620299018355),(147,14698143899),(148,14698111123),(149,14698111115),(150,12148170899),(152,139100368879730),(153,4612190479866481352795),(154,1441290434324643888),(155,12148170866),(157,4612136431718720839706),(158,157240564899854),(159,4169428079254102736910),(160,16980091061),(161,1058466873409265803),(162,344405803063988875291993666469117633126446),(163,12685058205),(164,1099007516392710258),(165,76171182126839188766933022),(166,12987642866953647562839),(167,76171181924154666487349392),(168,1925315),(169,157232243359758),(179,15772000427),(184,8080547706527752085550),(185,623992510446763290639387746334),(187,56630687907854),(188,70730240945603495507083379),(189,15771984011),(190,68009604498687414991224968),(191,15771983918),(193,873792345753075846),(194,12617728043),(195,68007944075539751606018063),(197,873791246241448070),(198,7261682063564305268422893059842135),(200,37783175118555553999888475),(202,14429708334),(210,161635054706694),(211,100616656707630),(212,76171182126819398363857011),(213,127004935774254),(217,12013887643),(218,127004801294382),(219,111233499189736339107340305),(222,12685041819),(229,76473450475234845865468019),(230,12617924778),(231,12617859226),(233,42041723969688821616046912506413604910),(235,12617924762),(236,1342130966025822218),(237,11611234350),(238,16980091037),(240,11946770586),(241,20535730194),(242,11476754478),(244,11946770493),(246,131956831862831),(247,1892547),(248,1053936882281431087),(249,12282388627),(250,9335137978771412787357),(251,12685041835),(254,6510190606),(257,96768433111086),(258,132503030800430),(259,797231703320035375),(261,97318121644078),(263,981870490338205784),(265,134704872505458),(267,131956495228975),(272,91280651690958685013925930),(278,1139543212648005808),(280,819739803905843246),(281,9335106441476708581423),(282,1058472915756965934),(284,8486511180838037700742),(289,123707272192026),(290,12684976283),(294,1040428282355720238),(296,1058470171877007406),(297,873801693615439918),(299,8892141388778314014750),(301,7158129427602614665262),(304,87421577379930),(305,139103993299117),(306,15772180526),(308,1823976541990764550),(314,9298240000215955144730),(315,819754100241612915),(319,9298212955525560746026),(320,810744701494034478),(326,3172993115710965235718),(327,132503030833198),(329,120409141100703),(330,87421443268750),(332,1085460978416599086),(333,824256599015088174),(334,139103992914035),(335,129203757498414),(337,1062963870932803631),(340,100617327837352),(341,129207314825355),(342,120410080772243),(343,139100369076378),(345,8080547699380926505006),(346,986405975736017011),(349,87421241876526),(350,7158183477944901517446),(351,100615985455150),(352,93469830922286),(353,12282019937),(356,83572547788847),(358,1135006074090520730),(360,1053940179675463727),(364,1085468126920122414),(368,846776797584769139),(369,4612203991214515216415),(370,6973693518109889052719),(373,8892371099301103083566),(378,747804643539458836346993467398),(380,129205233991726),(383,129204562944139),(384,9298244509318174744777),(385,129204562903086),(386,120960977617055),(388,111834936527335117130981458),(391,1085460979356147758),(393,139104060088490),(395,413),(398,8560329705973458714759),(399,139099630723229),(402,1053945678844493871),(407,450647957438035924678553034822),(409,132503030603822),(410,128657558495279),(413,1139539913039519790),(414,4169414546461900922894),(417,129205234032779),(418,120410617757855),(420,1053968768856645731),(423,7584096303),(429,58830448975883),(432,8892154900677513232430),(433,846764151456030862),(434,819748601005752435),(435,132506923581613),(437,347),(439,1085494515199189038),(441,1139510772894089331),(445,1135039063265132590),(446,819734300240240682),(447,824253301084438678),(452,139104395952301),(459,8634085152665811779610),(460,12148097178),(461,131951059501103),(464,111230030891126848917733406),(465,120408470012063),(467,1085466478256726062),(468,7626473246915828768984949636587554),(469,1085497268072161425),(471,76473450479729094610018351),(473,6510272592),(476,873792345753042990),(479,1892466),(480,6510313552),(481,284758551601791844287768707086),(482,12470404365078758055954),(483,282280555386464868729455443995),(486,76472638683373868250513522),(489,1135007172125270042),(490,72543851175597248313688179),(491,1837662170403078241),(493,873798945037435014),(495,123705662513182),(496,129202952192046),(497,648596970684858415),(498,166042362306595),(499,1053962723422060682),(501,9335137998015349604466),(502,111834272426507672301527059),(503,76473450479735146823565427),(504,7584096344),(512,1085496714423746606),(513,8080367511959618904086),(515,103371644061192990199832598),(521,1085462629361762350),(525,72540862289556782375493646),(527,1085458779393286190),(528,12765628837499559452698),(529,14564114547),(530,123155973906528),(531,7018293122932747845498288541982746),(534,508961736628650015),(535,15100985501),(536,203417369485362),(539,15503450158),(544,1558296054712582170),(545,1139543212648317146),(546,810742502202261534),(547,9335115471219240435867),(556,1657386792527921199),(559,5387097863744825712655),(560,131956496015472),(562,1013396787844857872),(564,123155973406736),(577,1139543211574403187),(581,1008927827197239452),(583,70730241085215083955568755),(586,9335137998013872963760),(590,12987642820769193140311),(593,100953940049995807582715918),(594,284756435760210560451598303238),(596,12322888959833321889823),(598,491568),(603,193520556802128),(614,68727195140188),(615,15705333875),(624,16443531378),(640,13355960682703672369243),(646,9298244509318174343337),(669,4132561623149539852322),(682,1747465381607759906),(696,1824012830304206920),(702,70730646931578211273465906),(711,124808731189362),(717,1139540462795399282),(720,1103499570611110003),(721,111834936455214295537082418),(725,1499250),(729,126458199982195),(736,98968060395688),(737,107212987293711),(751,432),(752,1751918947952836614),(753,1666400589322010674),(758,70730204047595803461214239),(759,224856839127074),(761,3514655),(767,1504261105521393678),(769,166029410197518),(771,13208386732862775025751),(772,420),(774,1666451723256750181),(775,3383583),(779,3547423),(781,202317723639856),(786,3186983),(788,131956429471926),(789,3186987),(790,23623114825),(793,111829881547431942942285874),(794,3481903),(795,2951812344557387202574),(796,3547439),(799,3186995),(802,15436898419),(804,4575283464424082759714),(806,270241818246037521),(810,856722215074679958388804870170),(813,3547457),(814,31133529415584817518624778),(817,3318099),(821,100067436781599),(823,1139540462862499955),(824,76473450479735145682714805),(825,1080944184179867760),(826,1504255606821888014),(829,3514703),(836,3514711),(837,1139543212648169641),(838,1139543211641512051),(839,3514715),(841,120402764980251),(844,1053962170175938590),(851,3449191),(852,3481959),(855,3416427),(861,1859767),(864,2080587798),(865,193521630584924),(867,8892344074404938547394),(868,3449203),(876,481941791085092944),(877,2080555022),(883,109415904228889360551731242),(885,8389001245),(887,424),(894,1139543209493766259),(909,83572682735750),(910,1058465771481809034),(921,1139540460714754163),(926,76473413581726354863652979),(939,76170591758937148277653564),(955,1139543211977056371),(960,100065357152390),(964,416),(965,428),(969,981864992377716826),(971,1008886590141939808),(975,58830046847058),(980,626468390340871114055342456947),(983,65893098771575330949005467),(988,166029410254865),(992,63779392733266),(995,856725237389422654143160631322),(999,157236269932555),(1005,98967590625448),(1009,70730646661362233630933022),(1017,1013431426891710658),(1028,8892393609601316421777),(1035,130869909538296972991258638),(1038,8080637785666051260531),(1039,517972787932479526),(1070,98967590600871),(1072,118207299010694),(1077,517973337956999210),(1087,12322934004627232448586),(1088,716157013214765191),(1094,1053942375611326506),(1096,15503933530),(1105,68727195009084),(1106,450385803542257681),(1112,8855419025868775497821),(1117,1049465718582886446),(1124,968361341395017863),(1125,1139543212648317130),(1127,4612203985717024194620),(1128,963850593868234838),(1129,3514721),(1131,3481935),(1132,7505070978810781671668024774901776),(1135,7583793199),(1137,7158048349614041513999),(1138,1134987379708313724),(1140,12765664862997775466522),(1141,100058779738143),(1142,106394770001256980044062807),(1147,123159665098841),(1154,12987642854854590857313),(1159,3416411),(1170,8633787858466026315806),(1172,8634112177563386011744),(1173,8265123215508995563547),(1175,1085497268004847784),(1179,1135030266030686301),(1182,1053969871657287846),(1184,1504242962169978911),(1187,1134993975368638494),(1188,534854176275425996681086386312),(1190,1761394),(1191,270242369075757070),(1198,1139543212648317098),(1199,1139544862318485724),(1211,8080642289266014240910),(1213,563008783400558621),(1216,1135026963334570077),(1220,131951059410991),(1221,96768432914478),(1223,131953543487632),(1224,1085497268005109960),(1228,1139539913039519898),(1229,1139544861244612796),(1230,96768431890447),(1245,9335137998014879834326),(1255,68725987041368),(1264,29058629680),(1265,68010194884602205730046111),(1276,517964540790104090),(1280,93469629595694),(1282,100067639132328),(1283,14315231909132372639788),(1296,12323438472114914017294),(1297,508963388580306958),(1303,916146359274931756155043266610),(1311,1548336),(1316,132506990739537),(1318,26391433527310),(1326,1747451634289860642),(1328,13429788193594314203180),(1329,1819509228327788578),(1338,63779392602162),(1344,3154370586),(1362,1135011021960085660),(1363,873796744135131270),(1364,86871284777103),(1365,104580717454776701725368346),(1377,131956428898385),(1379,986404327542382734),(1381,1053963273782313164),(1387,62128917184559),(1390,86871082655759),(1393,3154370582),(1395,1008892086827352125),(1399,12215115933),(1404,711653962940539014),(1408,1035914781552861214),(1414,193520556802135),(1420,6510313560),(1424,193520556761168),(1425,100065222205487),(1441,1080950779504091151),(1445,9298140884736309698590),(1448,123159664853081),(1455,824245599737683998),(1458,968361341395034254),(1462,131953609941073),(1469,1288129558650019866),(1470,100065222058010),(1472,13208386729564038815782),(1473,1134986279256858705),(1474,702640713217220636),(1490,100615917846558),(1491,50030933434397),(1498,7158160953350030549130),(1503,124806650757288),(1533,1008927826593251472),(1534,67707889381477186628796509),(1542,222109200908327),(1549,100066161713167),(1567,9335137998015349260457),(1572,76473450479738995181224081),(1578,1139543212648169648),(1581,1441251945980854319),(1585,1585335795895246939),(1596,981871590655615111),(1611,9298244509318241558704),(1624,1080990361923018823),(1639,1080950778497736734),(1656,1135030265761988697),(1659,1080987070233444441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2f403e809902e5 0x842d585b10086 0x3dc01d80330366 0x5c40e6402180aa) (w 0x1cf2021c0550042 0x10c03ec121037a 0xcc02a80230092 0x1f1c5d240998076)) (q (w 0x69c3c5868f018a 0x5040ee80990f5e 0x3dc03e81cd056e 0x124019802100aa) (w 0xec2d580230076 0x2662d8817280fb 0x2640a980691315 0x1e2c2f984ad0476))) (q (q (w 0x8402a80f703d2 0xec019807d0086 0x54c0348a008087 0x1f8a04cc78b0be6) (w 0xa2c04c409d928e 0x27402a802101ee 0xcc03e804304be 0x10e01d85ab0076)) (q (w 0x504222885d0189 0x1f602481cd056e 0x1f40e682d90149 0xcc010804305b2) (w 0x96a011c0230076 0x8c09081f3074e 0x15401d80210086 0x16c15f83b88043)))) (q (q (q (w 0x784011c0210076 0x22c1448a008067 0x8c01983db0576 0x8e010803b00b6) (w 0x47c0d9829b0771 0xce01d80210046 0x47c091818d11a1 0x10c0468a008087)) (q (w 0x191407486ef0d52 0xcc2d58061032a 0x8c091811f01ea 0x2342021c0210076) (w 0xd8414d8261084e 0x3d43c5868f0066 0x3dc091811f01d2 0x10c2d586450046))) (q (q (w 0x8601081950076 0x3bc01085ad0c51 0xce1a582688047 0xab4048834104fd) (w 0x7dc0ed80888077 0x7dc0ed80e102fe 0xec247404382fe 0x16b43e987d7029a)) (q (w 0x52a01dc78b11a6 0x16b424780558212 0x10c01d878b0d1e 0x71c0bf81e503ee) (w 0x15202dc0210046 0xec02d80c307ce 0x843c5868f0086 0x8c0fb81e5038e))))) (q (q (q (q (w 0xefc010403b82fe 0x82c554403b8076 0x84012824d0087 0xec1b2839907c2) (w 0x15627a8202804b 0xe6417c80150422 0xec012837b06ca 0x82c12640158042)) (q (w 0xd94004808f002a 0xec01083e10462 0xdcc1cc85c0802b 0xec01181a9004b) (w 0x10c5004015802a 0x64c0d5824d04ee 0xec0118021002a 0x233a00ac021077e))) (q (q (w 0x1cfc47b87d708da 0x81428640238fca 0x842d6848e8077 0x8a021c17f03ca) (w 0xec3ed8147056e 0x1b1a011c1db02fe 0x8c18087f30846 0x74c02183cf07a2)) (q (w 0x76c00a802107ce 0x1f6a011c17f03ca 0x76c15785ad05d6 0x1862f687e480b7) (w 0x8c03ec5ad0fa6 0x133c02d81d70ec2 0x8e010801502fe 0x1f943ea897b0e7d)))) (q (q (q (w 0xc7202dc7610fbe 0x22343ea40898a06 0x51402285d50a56 0x5401085ad05d6) (w 0x5fc26781db038e 0x1be2022c02303ee 0x1dcc3b48b4b00de 0x10bc030875b0ed6)) (q (w 0x1f4c0da841f0272 0x4b402183b90b5a 0x8400a803b0fb6 0x5fc022802303b6) (w 0x1f6c096804300b6 0x8401180450076 0x8e0bf81db002a 0x1702012c02503c1))) (q (q (w 0xdbc181839901fa 0xee0118021002a 0x325a021c02303c1 0x73c1cc83a71176) (w 0x84011836f004a 0xefc00a803b0086 0x90c31440158042 0x842d687610047)) (q (w 0x8201dc01501ee 0x2aac3e940438b5a 0x2df43b040458086 0xee40da841f00b7) (w 0x5407b80210252 0xac3eb406f8076 0xae3e988910e7e 0x7d41dc81b50111)))))) (q (q (q (q (q (w 0xaa044c021022a 0x1f6c04480f70486 0x76c01085ad05d6 0x540bf84cf0076) (w 0xdac3e3402b80de 0x842d687d30056 0x1bc0bf801501ee 0x1f4c03087608057)) (q (w 0x5fc037802b0086 0x1e02015c021077e 0xee00a812b0252 0x10e5618b210fad) (w 0x174c33783f702f9 0xf54225851b02de 0x2784350804308f6 0x13dc2d682b70fa6))) (q (q (w 0x9744c781c105c2 0x4a408e83730676 0x8d400a82b30476 0x280401b802f0072) (w 0xec010802b036a 0xe6108814e805f 0xbc01c898f05c1 0x474159803b046a)) (q (w 0xbe01580150042 0x26201cc4f5053d 0x94407b876109ea 0x8400a802b005e) (w 0xee4718046805f 0x21c01183a11279 0x6d42d68a01006e 0xc5c2f986bd0076)))) (q (q (q (w 0x4ac159823b0f16 0x5407b80210252 0x112011c02f0056 0x1a3c011801501ee) (w 0x2efa011c02f0f16 0xbe4ae85410626 0x1a5c24e81350fad 0x1d845bd860f0ca2)) (q (w 0xa3c01785ad0fa6 0x474159823b0666 0x8c1b7801501ee 0xba01bc0210056) (w 0x154128402f86e6 0x8400a802b006e 0xccc57c80388077 0x5401b82510076))) (q (q (w 0x1d8201cc0230042 0x168c365861716f6 0x1f4c0a381cd04be 0x31e420085ad177e) (w 0xbc01c8235036a 0x3dc01b82510986 0xac011836f002a 0x504140402f8042)) (q (w 0xccc02d403784a6 0x5407b82b30073 0xda01dc02b0046 0x5407b83730072) (w 0x84015802306de 0x5403e8760802b 0xefc010802f0076 0x5601085af0042))))) (q (q (q (q (w 0x8e4288ae70ead 0x5600a84370041 0x164624402183da 0x12b4328823b18b6) (w 0xadc3228015062e 0xae01085410e66 0x1ccc15b86490959 0x21ac031852b06ba)) (q (w 0x864080402f8b7e 0xa407c4037843e 0x1b2410d86db07da 0xdc27787df0c12) (w 0x1aa41a485df0fb2 0xbc47587dd0dde 0x1dfc3ee83490fbe 0xae0158761002a))) (q (q (w 0x6841ae85e1140d 0x18d4113886b00c6 0x14c4a040378dde 0xe63ec865d09ce) (w 0xe4113805103b1 0x18ac31f81e30af6 0x404055823d14ba 0x1dfc28586db02a6)) (q (w 0x19ec2f985df0fb2 0x1b2437786350f16 0x1f942ca8c1b0c12 0xe600a87dd0ec2) (w 0x2d4002403b8056 0x684014881e8087 0x1b6c0a9835b0086 0x1b242bd878b0be6)))) (q (q (q (w 0x1f7c60d80438c12 0xc243f283490b2a 0x1b243bf87dd0ec2 0x5401d80458c12) (w 0x306c111402b8056 0x257411681c70476 0x1bbc31a80390282 0x840158645002a)) (q (w 0x7241f6865c8043 0x293411286db03a2 0x182436486ef0c6a 0x1d843ee87d91836) (w 0xa4277402b8fbe 0xfb41ad82690cba 0x1e2c2f986db02a6 0x182436486ef0d52))) (q (q (w 0x87410d80e48073 0x8f453180390077 0x1f7c02285bf0056 0x1f643ee87610692) (w 0x8600a80210efe 0x111a015ca810ec1 0x25742a088cb048a 0x11632280398886)) (q (w 0x5401080f70055 0x3e432486e68043 0x2c3403584530faa 0x34c0b687d703fa) (w 0x16fc2d687d30e3e 0x1dfc45286ff0db6 0x542ef87d90202 0x234c0a980f70156))))))) (q (q (q (q (q (q (w 0x1e2c36d86af0be6 0x1f7c3b080210f12 0x1f643bf833c8057 0xaa029c7e1002a) (w 0x2812015c0151836 0x30fc62a84950282 0x306c029829d0cd6 0x840158761002a)) (q (w 0x15607c82268057 0x165447b862d0751 0x23ac46986d30b5a 0x1dfc271878b062e) (w 0x1f5c2ab80150fca 0x18645286fe80b7 0x1dfc38f805b02da 0x306c02980150fb2))) (q (q (w 0xac3b08021002a 0xa32015c5af0043 0x82029c0ab020e 0x186c216405b8b62) (w 0x18e18b86bd0482 0x20bc67b809710d1 0xf94031885b109a 0x16c00a85df0c72)) (q (w 0x32c4050406b8056 0x216c41788690096 0x2b8c54080ab00c6 0xf943c5867b00fe) (w 0x5402d85df0c72 0xfc202dc02b0a16 0x16c010877516be 0x1c5c0b680a880df)))) (q (q (q (w 0x16c427d87671602 0x1dd4120802b0ee2 0x1bc3b580150042 0xf94031405b80b6) (w 0x18e00a85df0c72 0x106a021c0430f81 0x216c3d28b4308c2 0x18e00a806b00c6)) (q (w 0x1dd43b58ccf15ad 0x1192035c01500c6 0x19ec35e8717036e 0x177c3c583170c72) (w 0x1dd402d877300d6 0x15202dc01500c6 0x15652e8625034a 0x2974134862505e9))) (q (q (w 0x15ea031c60314c6 0x78c4a082270a22 0x15431f8029004e 0x764113402994ba) (w 0x18ac000802700ab 0x8f40558a5d00c6 0x1e2c33d80288003 0x18e430186090d92)) (q (w 0x178a013c07f0bbe 0x1ec03b80b30162 0x182436486c10db6 0x2b40578a748053) (w 0x1a2c15481d680c7 0x18dc4a78385056e 0x1641a081c70476 0x54465895d0072))))) (q (q (q (q (w 0x302035c44306ce 0x34404a406f8b2e 0x2a043c5804b01a6 0x16c4419831115c6) (w 0x1ac43688630f5a 0x142c00a864500fe 0x1ee15482ae80ef 0xac02d80770041)) (q (w 0x1f6003817880ef 0x2a0407b80d50006 0x3e418a881e810f 0xd6c11e80370cba) (w 0x21244948817006f 0x180c04388451096 0x2ac2ef863900fe 0x20ea043cae31502))) (q (q (w 0x1bc2be8053145e 0x8cc12f8431102e 0x7f431680070036 0x1b243c588d30006) (w 0x1fc3018ae30c12 0x2a0407b85df0c72 0x7740c280828113 0x212c424892b106a)) (q (w 0x1e2435780870112 0x2882041ca8101ee 0x1ea440e83e90682 0x1ddc0e5805708f6) (w 0x1c2c0b58750810f 0x214c41d88a5174e 0x177c31c807f0c06 0x20b428088228113)))) (q (q (q (w 0x34c019883c8117 0x2984045804b0952 0x8f453185ef0d72 0x1abc3c5867b102e) (w 0x18e403f86030f12 0x2b8c54080ab0bbe 0x16c4251860d002a 0x35404180870112)) (q (w 0x1824364878b0cf6 0x155c54080f700fe 0x131401b4033802a 0x21b44318873102e) (w 0x2a0430180ab0066 0x18e42ab807f15c6 0x8403b80150bbe 0x205a019c02b00b6))) (q (q (w 0x18e430188530002 0x2ac18880a08003 0xf7429d84cc806f 0x78c2f183c505e6) (w 0x298c52e86630c7e 0x18e43018817047a 0x12c2d888268097 0x1b243c5867b006e)) (q (w 0x18e403f86030c12 0x2b8c54080ab0bbe 0x1974315805480ef 0x180c40b823d14ba) (w 0xc5400240558c72 0x1354269843109d2 0x403b87cf00aa 0x2b8c54086030156)))))) (q (q (q (q (q (w 0x1e2c2f9855700fe 0x1b2435385df0c72 0x628580150c12 0x15ec1fe84e50b79) (w 0x12c11381e30bc6 0x297408380510c7e 0x17cc0a9881700aa 0xc5c36986390f16)) (q (w 0x18c2ef86090d92 0x9c40b40298052 0x1fc301885310ce 0x2a0405585df0c72) (w 0x1314021402795c6 0x177c31c86030052 0x68400240298b2a 0x215c2188b8106b6))) (q (q (w 0x9c01484d509a6 0x2a0430180ab0b2a 0x177c31c807f15c6 0x430486c90d4e) (w 0x8400a802b0066 0x95a000c05b0aae 0x16456e825900f6 0x8401c844300d6)) (q (w 0x19141b380150002 0x1daa002c05b0056 0x17bc1eb802787be 0x1d6c11e823f0df2) (w 0xf5c3b540298eda 0xb1438b81690bde 0xa437584ad0e6e 0x1e2c46980050ef2)))) (q (q (q (w 0x400a876d0eb6 0x1dac5af8b18800b 0xed4565845308f6 0xa63b889250f82) (w 0x9c31681fd00dd 0x1db43ad823f0df2 0x120c014878b11a6 0x4015800500b6)) (q (w 0x1daa013c0150042 0x175c4cd84531632 0x9c25682b70b72 0x8424180290b26) (w 0x16c00280010056 0x1a640bb8ba4804f 0x1dc40028021004e 0x2e02013c0010056))) (q (q (w 0x1f8c01785b7043e 0x1bf4192825f0242 0x9c01d84ad056e 0x843ad805b0ef2) (w 0x182435389250ee6 0xac3b88015000a 0x18fc2aa40218002 0x2743e080b503c6)) (q (w 0x249401085bf0b2a 0x1db40158771000a 0x600a80010eb6 0x135426b845910b5) (w 0x2124036884c800b 0x882010c3170d7a 0x7340e381830176 0xf6c00a88df056e))))) (q (q (q (q (w 0xa60c18364804f 0xae0b08081017d 0x541f18aa702b1 0x71c0348a4c805f) (w 0x7c2019c1cf06c6 0xb441b28277032e 0xf8c5b280288073 0xee0008119002a)) (q (w 0x23943398c630f2d 0x1b0c07140438f26 0x1e2c13a88d311be 0x9c339404b926e) (w 0x1f841a787d6804f 0xf8c14a4051802a 0x11a202ac00f02c2 0xd0c1a7884b036e))) (q (q (w 0x18e435e82b7057a 0x177c18b88df0cf6 0x14400080150f16 0x61202dc0510192) (w 0x1a41cd8a4d056e 0x3ac0ac88811312 0x144000801500b6 0x18e2d7823880b7)) (q (w 0x2d440b08ac315ad 0x1954010406b87e2 0x142d7806b104a 0x18e435e85bf07ca) (w 0x177c18b804b0d1e 0x3dc00a85b10f16 0x16c093811100a2 0x22c425240058002)))) (q (q (q (w 0x216c3d2884d107e 0x44409380f7000a 0x48c08f80630036 0x16000805100b6) (w 0x19402e89771039 0x6e00083650052 0xa8a010c2c71709 0xb1c37585cb0a56)) (q (w 0x24dc1e08385170a 0xa2025c3170dba 0xd9202dc0010232 0x16b400d805b0226) (w 0x56c20c820e80cb 0x174015815901e6 0x6c00083650052 0x1c2200dc0650fa6))) (q (q (w 0x6c0e3802b0f72 0x400a83650052 0x6e03285df0c72 0x400d80550e3d) (w 0x2c8c526401b802a 0x3b4464815900d2 0xd940e380150053 0x2a015c0010012)) (q (w 0x2e12c83ab0ce2 0x15a41d881af0639 0x16cc00583af040e 0x59c002801500b2) (w 0x207428e851f06a2 0x100a005c00906ca 0x22040b080cf16a2 0x2bbc24e40598fa6)))))))) (q (q (q (q (q (q (q (w 0x1f4c02c878b11a6 0x6c000802b0016 0xd940e380288017 0x29241d940298012) (w 0x14221854109e2 0x1c7c0b088ec8057 0xac32240598fa6 0xa43e980590886)) (q (w 0x54005878b11a6 0xe400d80050002 0x6c0048007002a 0x6e2d8800b8fae) (w 0x1f6c166809f0d15 0xb94106815902ea 0x39c08680550746 0x5403183db057a))) (q (q (w 0xdfc01e89488053 0xfbc14e83af02ea 0xc600280150062 0x19d438281770e15) (w 0x1a43c5867b0b5e 0x220440e81590682 0x494014800901d6 0x2c00280010036)) (q (w 0xe647689048037 0x110a01ec2c30015 0x64441940558d76 0x183402a80391046) (w 0x1e2c30488d30d92 0xf407588810b62 0x428585570036 0x49200dc00b000a)))) (q (q (q (w 0x1400080290b62 0x1bac212874a8053 0xd411f803110a2 0x22040ac8709005a) (w 0x54014800901d6 0xa600580010036 0xa402a84250045 0x2c00280010036)) (q (w 0x37c16187288037 0x16c424782b502b2 0x5419a807d066a 0xa600d800b0002) (w 0x16bc2d880030199 0x1c1c31987048007 0x1b2402783930e16 0x19ec25180cd0c12))) (q (q (w 0x97c03485b10f16 0x3ac44082d102b2 0x542d78003000e 0x228c5c140038002) (w 0xa4001402d8782 0x1c7a001c00b0036 0x28fc019400b81b2 0xa611f88d88037)) (q (w 0x58401680211705 0x24dc01184b70e3e 0x1e2c46985ad008a 0x1400181270222) (w 0xac3eb40218002 0xc09380210fa6 0xf4c011402b8002 0x49c08880f70056))))) (q (q (q (q (w 0x1d22015c0010006 0x20d43c888430276 0xac022893713f2 0x1f4c30486c90c1a) (w 0x44407b80050042 0x860008003024e 0x1cfc3ea84210fbd 0x1e2c347802b8fae)) (q (w 0x8407b81270222 0x12a010c0010006 0x16c45a88cf102c2 0x15449b80231632) (w 0x49c0888005002a 0x8e01080010006 0x132016c5b10041 0xc6093811f0246))) (q (q (w 0x12dc04989f900f1 0x1e2c469868f072e 0xfc12c80a28067 0xe14258820f010a) (w 0x1e2c34780930766 0x212c32a8824806b 0x1a3403380348073 0x26041c481f1003e)) (q (w 0xc401984530072 0x8c016878b0d1e 0x3dc00280150042 0xc09381110246) (w 0xad424740038002 0x59401d4005866a 0x862d880030002 0x2b1c011c16507c5)))) (q (q (q (w 0x40b28002805b 0x1474151801a8063 0xc401781e1097a 0x16c0168345060a) (w 0x840928003002a 0x8c0ac401b8002 0xf6c0f08bb50047 0x5401081250036)) (q (w 0x200dc0030002 0xc41f181590016 0x400a805b0232 0x9c51f83428017) (w 0x1544c485df0c72 0x782010c001002a 0x562013c3db0306 0x149c02f802d8236))) (q (q (w 0xbfc1a18aa5042a 0x4010802702f6 0xf8c0ac40218062 0xc4010800f01ce) (w 0x400a801b0016 0x2e001800102be 0x12400280db0059 0x8601484ac8037)) (q (w 0x73c0f082b704be 0x101c067815900ba 0x1b242d7801b0e4a 0x543c586090d12) (w 0x6e000800302ca 0x1cd438a82c90dd5 0x59400d815f004f 0x2c38f85b10e36)))))) (q (q (q (q (q (w 0x2e00a80010006 0x2c00780e70045 0xc00080150e3e 0x16844af83d48017) (w 0x1c72007c05708f6 0x1544c48a4d038e 0x9c0ac8069001e 0x59400480070b62)) (q (w 0x2c38f80eb02be 0x2600a80010006 0x16bc0e782b70041 0x12411981f104be) (w 0x1c9401386090d92 0x57c00485b1000a 0x59438f80eb02b2 0x400a800b000e))) (q (q (w 0x58c00140058006 0xe6a002c0050002 0x15418b86bd0172 0x542df871f0b5e) (w 0x4002850b024e 0x5401880270062 0x1e00080050222 0x1408f81230e35)) (q (w 0x165c2b840098002 0x7ec606838f0716 0x1d43dc82250946 0xb7c148825f0afa) (w 0x1c9430686f5047e 0x196c31c86c90b62 0x1e2c2ef86090cf6 0x3ac00f81ad0b5e)))) (q (q (q (w 0x1c7c02481f10012 0x1c09381230006 0x40028031002a 0x1c0888026800f) (w 0x400280150062 0x6000800302c6 0x44a640038b56 0x1e00083be800b)) (q (w 0x10bc39f8ba70fa9 0x42d5871e8013 0x5400381ec8017 0x2db409f87d2801f) (w 0x1f843ee8c1b0482 0x400a87d7129a 0x202437f401b800e 0x23ac00a823b047e))) (q (q (w 0x400a85410b36 0x7c19787e4803f 0x1f5c47b87dd0622 0x400287d30ec2) (w 0x16ac00d80070872 0xc028401b8002 0x8600083ea803f 0x2c64540843b02ed)) (q (w 0x1f543ee8c1b11ee 0x5400287d30fae 0x1d8400f801b0042 0x1f5409987e48043) (w 0x6c28587d90fae 0xc010801f0aae 0x19f401b810a8037 0x26c103892e803f))))) (q (q (q (q (w 0x5b400080150a82 0x4fa010c0070016 0x1f7437f87e1072a 0x1c010821715ba) (w 0x253423d87d304c6 0x2c000801502da 0x7c32640218036 0xb1c0b686ff00e2)) (q (w 0x10bc3ee8c1b0e7e 0x543bf87d90fca 0x143e984390016 0x6c2858021000e) (w 0x7c0048014803f 0x42d587610036 0x1f4c60d80fa8013 0x5dc3498a808037))) (q (q (w 0x1f5c00a8c1b1632 0x23dc3e980070fba 0x14a00fc001129a 0x54c36d8347020a) (w 0x1bbc46b877f1836 0x1f743ea87df07f2 0x1e2c2f9801b002a 0x543ef87d50fba)) (q (w 0x1d8400f80070012 0x1f6403040038006 0x2c0b680150efe 0x42d587610006) (w 0x163c2e885248007 0xaac1a9814302f6 0x2a004c2ff0686 0x584005401b82b6)))) (q (q (q (w 0x374020401f8006 0x32c10882070316 0x4c41e685d50292 0x24109859b018e) (w 0x400a81271332 0x1504001801b0016 0x122c5fd89908013 0x2422184e112be)) (q (w 0x6c00285411376 0x1cfa004c0030002 0x1bfc11f84ad058e 0x2400280d702b6) (w 0x7c00780030016 0xdf2002c007002a 0x177c32d8c5b05ba 0x3dc0154007802a))) (q (q (w 0x1c0e38293039e 0x243c32d8c5b056e 0xc00d87890bbe 0x58c0028015003e) (w 0x42d5800b0006 0x2001c00d0003 0xbbc000400585ee 0x2617d8000800f)) (q (w 0x2005c0130001 0xbb4000400d802e 0x4e3c38000801f 0x29a00ac80b0001) (w 0x5e0058003001a 0x114407b8a810ec9 0x6e00780070002 0xcf200fc1ef0001))))))) (q (q (q (q (q (w 0x2010c013002a 0x59400c402382a2 0x2ff2014c807004f 0xae1e08043063e) (w 0x1d9433985c30041 0x34001800b0002 0x181c2d888008043 0x182435387d10b56)) (q (w 0x19cc0108265102a 0x34000801f1022 0xaa010c0030016 0x234c4038391068a) (w 0x5c33980210f16 0x400680030016 0x9a015c00f000e 0x61c00180011446))) (q (q (w 0x19cc01588611002 0x2c010801f1022 0x9e000800d0006 0x19ec43f83950051) (w 0x20043c583470db2 0x9c1328195102a 0x20440108345100a 0x40018673003e)) (q (w 0x1c007800b001a 0x8614c8018803f 0x17cc2d880471299 0x5c00688010f16) (w 0x9e00080030016 0x7c03480730041 0x8600b80030002 0x1c007813d08a1)))) (q (q (q (w 0x42e180268053 0x5dc0f788108057 0xac00d8805068e 0x401188150b86) (w 0x6c01080268037 0x92013c0010eca 0xb8c474882101ee 0x204400e85af077e)) (q (w 0xd1c2ff8177070a 0x19ec3478029100a 0x84013878b0be6 0x8c40a87650036) (w 0x6e0008017003e 0x1e7c22083c71631 0x5744088bfd0786 0xe3434788010b5a))) (q (q (w 0x19d400c85ff070e 0x20141a3878b0cf6 0x8c40a801b068a 0x2c0098015100e) (w 0x1c000800d0006 0xc7c4104013801e 0x201458689cf17fa 0x1e2c469801b068a)) (q (w 0x400b88070832 0x1c00680030016 0x1c8a009c013001e 0x117c000801b02c2) (w 0x34001800b0026 0x3400588608027 0x114c4f140158006 0x20441df83bd0f3e))))) (q (q (q (w 0xe1400a880102ee 0xd1440283470bfe 0x20543c5867b0036 0x2400280130046) (w 0x61c00780070002 0xc005801b0026 0x10dc4084005801a 0xd14402834702ee)) (q (w 0x6c00281951002 0x1c0008023102a 0x23a409b4009801e 0xadc00881cd01ee) (w 0x280411d885d095a 0x1a44ce84130582 0x20043c5868f0012 0x1418781950032))) (q (w 0x6c1a28805068e 0x5c00f8023102a 0x1c00780030002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4082,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1087 18),(R Z2191 u59 59),Z3422⟩,⟨Z328,(R u82 Z1331 82),Z2362,Z3697⟩,⟨Z630,(R u98 Z1737 98),(R Z2670 u20 20),Z3902⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u39 Z1983 39) u55 55),(R u123 Z2940 123),(R Z3984 u27 27)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1151 u31 31) u55 55),Z2250,Z3495⟩,⟨(R u80 Z396 80),(R (R Z1471 u31 31) u61 61),(R u63 Z2392 63),Z3764⟩,⟨Z657,(R Z1794 u103 103),(R (R Z2747 u119 119) u125 125),(R Z3924 u12 12)⟩,⟨Z936,Z2037,(R Z3013 u124 124),Z4007⟩⟩,⟨⟨⟨Z176,Z4130,Z176,Z176⟩,(R u32 Z1191 32),(R Z2300 u61 61),Z3559⟩,⟨(R u65 Z450 65),Z1510,(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨(R u80 Z700 80),Z1852,Z2781,Z3945⟩,⟨(R u82 Z1009 82),Z2080,Z3194,Z4027⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,Z2337,Z3633⟩,⟨Z546,Z1659,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R u80 Z808 80),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64),(R Z3964 u27 27)⟩,⟨Z1057,(R u34 Z2131 34),Z3317,(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R u123 Z2199 123),Z3451⟩,⟨Z334,Z1381,Z2367,Z3722⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),(R Z2697 u124 124),Z3909⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u39 Z2014 39),(R u123 Z2952 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1156,Z2258,Z3503⟩,⟨(R u1 Z414 1),Z1481,(R u63 (R u39 Z2399 39) 63),Z3789⟩,⟨Z663,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),(R Z3931 u12 12)⟩,⟨Z949,Z2055,(R u127 (R u123 Z3056 123) 127),Z4011⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,(R u32 Z1202 32),Z2320,Z3595⟩,⟨Z486,(R Z1525 u26 26),Z2525,Z3837⟩,⟨Z722,(R u39 Z1867 39),Z2788,Z3951⟩,⟨Z1027,Z2089,(R (R Z3200 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,Z1264,Z2343,Z3641⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u80 Z816 80),(R u98 Z1932 98),Z2904,Z3971⟩,⟨Z1065,(R u98 Z2145 98),Z3323,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),Z2223,Z3462⟩,⟨(R Z349 u103 103),(R (R Z1388 u92 92) u95 95),Z2371,Z3745⟩,⟨Z647,(R u39 Z1763 39),Z2719,Z3915⟩,⟨(R u82 Z906 82),(R u39 Z2019 39),(R Z2963 u125 125),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2272 u124 124),Z3525⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2446,Z3806⟩,⟨Z667,(R u98 Z1826 98),Z2757,(R Z3936 u12 12)⟩,⟨Z960,(R Z2059 u103 103),(R u127 (R u123 Z3063 123) 127),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z525,Z1535,Z2541,Z3854⟩,⟨(R (R Z747 u16 16) u31 31),Z1886,Z2802,Z3955⟩,⟨Z1039,Z2103,Z3223,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z308,Z4159,Z308,Z308⟩,Z1274,Z2349,Z3665⟩,⟨Z558,(R u98 (R u65 Z1695 65) 98),(R u123 Z2622 123),Z3885⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3975⟩,⟨Z1072,(R u98 Z2157 98),Z3335,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4096,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1130,(R u60 Z2229 60),Z3488⟩,⟨Z369,Z1455,Z2380,Z3759⟩,⟨Z652,Z1770,(R (R Z2726 u55 55) u61 61),(R Z3920 u12 12)⟩,⟨(R u82 Z912 82),Z2026,(R Z2990 u26 26),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u95 95) u119 119),Z2276,Z3543⟩,⟨(R u65 Z443 65),(R u32 Z1502 32),(R (R Z2460 u16 16) u64 64),Z3817⟩,⟨Z671,(R u98 Z1837 98),Z2768,Z3941⟩,⟨Z967,Z2067,(R u60 (R u28 Z3087 28) 60),Z4023⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1227,Z2332,Z3618⟩,⟨Z539,(R Z1547 u96 96),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1906 34),Z2871,Z3960⟩,⟨Z1048,Z2117,(R (R Z3227 u125 125) u128 128),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4166,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1286,Z2357,Z3684⟩,⟨Z620,(R u98 Z1731 98),Z2647,Z3897⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1965 39),(R (R Z2933 u59 59) u61 61),Z3980⟩,⟨(R u18 Z1077 18),Z2170,Z3357,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4083,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1088 18),(R Z2193 u59 59),Z3424⟩,⟨Z329,(R u82 Z1332 82),Z2363,Z3703⟩,⟨Z631,(R u98 Z1739 98),Z2679,Z3905⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u39 Z1984 39) u55 55),(R u123 Z2941 123),Z3985⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1153 u31 31) u55 55),Z2253,Z3496⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3773⟩,⟨Z658,Z1799,(R (R Z2748 u119 119) u125 125),(R Z3927 u12 12)⟩,⟨(R (R Z938 u20 20) u27 27),Z2051,(R Z3015 u124 124),Z4008⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,Z1192,(R Z2302 u61 61),Z3561⟩,⟨(R u65 Z452 65),(R u32 Z1514 32),Z2488,Z3831⟩,⟨(R u80 Z701 80),(R u39 Z1854 39),Z2782,Z3947⟩,⟨(R u82 Z1012 82),Z2083,Z3197,Z4028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1256 u26 26) u27 27),Z2339,Z3635⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),Z2594,Z3876⟩,⟨(R u80 Z810 80),(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64),Z3965⟩,⟨Z1058,(R u34 Z2132 34),Z3318,(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),(R u123 Z2210 123),Z3456⟩,⟨Z340,(R u123 Z1382 123),Z2368,Z3733⟩,⟨Z639,(R u39 Z1751 39),Z2700,Z3912⟩,⟨(R u82 Z901 82),(R u39 Z2015 39),(R u123 Z2953 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1158,Z2262,Z3517⟩,⟨(R u1 Z417 1),Z1490,(R u63 Z2401 63),Z3794⟩,⟨Z664,(R u34 Z1811 34),Z2753,(R Z3932 u12 12)⟩,⟨Z950,Z2056,(R u127 (R u123 Z3057 123) 127),Z4012⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4136,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1205 u20 20),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨(R Z510 u66 66),Z1532,Z2537,Z3841⟩,⟨Z724,(R u39 Z1868 39),Z2793,Z3952⟩,⟨Z1032,Z2091,(R (R Z3201 u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨Z302,Z4155,Z302,Z302⟩,Z1267,Z2344,Z3642⟩,⟨Z555,(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨(R u80 Z818 80),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3972⟩,⟨Z1069,(R u98 Z2148 98),Z3325,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4093,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),Z2224,Z3464⟩,⟨(R Z352 u103 103),Z1447,Z2374,Z3749⟩,⟨Z648,(R u39 Z1764 39),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R u82 Z907 82),(R u39 Z2020 39),Z2965,Z3998⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1178 u119 119),(R Z2273 u124 124),Z3536⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3810⟩,⟨Z668,(R u98 Z1827 98),Z2761,(R Z3937 u12 12)⟩,⟨Z961,(R Z2060 u103 103),(R (R u123 Z3068 123) u124 124),Z4018⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,Z2329,Z3615⟩,⟨Z530,Z1536,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R (R Z748 u16 16) u31 31),Z1898,Z2804,Z3956⟩,⟨Z1043,Z2109,(R (R Z3224 u125 125) u128 128),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4161,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1277,Z2351,Z3668⟩,⟨Z562,(R u34 Z1723 34),(R u123 Z2629 123),Z3886⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1948 98),(R Z2911 u128 128),Z3976⟩,⟨Z1074,(R u98 Z2160 98),Z3337,Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4097,Z88,Z88⟩,Z1132,(R u60 Z2231 60),Z3489⟩,⟨(R Z377 u16 16),Z1464,(R u63 Z2385 63),Z3760⟩,⟨Z653,Z1781,Z2732,(R Z3921 u12 12)⟩,⟨(R u82 Z914 82),Z2028,Z2997,Z4003⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,Z1182,Z2285,Z3546⟩,⟨(R u65 Z446 65),(R u32 Z1503 32),(R u80 Z2474 80),Z3823⟩,⟨(R Z694 u16 16),(R u98 Z1838 98),Z2776,Z3942⟩,⟨(R u82 Z997 82),Z2070,(R u60 (R u28 Z3091 28) 60),Z4024⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1229 u96 96),Z2333,Z3619⟩,⟨Z541,(R Z1552 u96 96),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u80 Z804 80),(R u34 Z1910 34),Z2872,Z3961⟩,⟨Z1051,(R u34 Z2119 34),(R Z3228 u125 125),(R Z4043 u27 27)⟩⟩,⟨⟨Z317,(R u82 Z1319 82),Z2358,Z3686⟩,⟨Z621,(R u98 Z1732 98),(R u60 Z2652 60),Z3899⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1971 39),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R u18 Z1081 18),Z2172,Z3392,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R Z2195 u59 59),Z3428⟩,⟨Z331,(R u82 Z1334 82),Z2364,Z3704⟩,⟨Z632,(R u98 Z1740 98),Z2680,Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,(R u123 Z2942 123),Z3986⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4115,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1154 u31 31) u55 55),Z2254,Z3498⟩,⟨Z406,Z1478,(R u63 (R u39 Z2396 39) 63),Z3774⟩,⟨Z659,(R u34 Z1800 34),(R Z2749 u119 119),(R Z3929 u12 12)⟩,⟨(R (R Z941 u20 20) u27 27),Z2053,(R Z3017 u124 124),Z4009⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4133,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1196 32),Z2309,Z3591⟩,⟨Z455,(R u32 Z1515 32),Z2499,Z3833⟩,⟨(R u80 Z713 80),(R u39 Z1855 39),Z2783,Z3948⟩,⟨(R Z1021 u92 92),Z2086,(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1259 u26 26) u27 27),Z2341,Z3637⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),Z2598,Z3879⟩,⟨(R u80 Z812 80),(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z3968⟩,⟨Z1063,(R u34 Z2134 34),Z3319,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1107 82),(R u123 Z2212 123),Z3458⟩,⟨Z343,(R u123 Z1383 123),Z2369,Z3735⟩,⟨Z645,(R u39 Z1752 39),Z2706,Z3913⟩,⟨(R u82 Z902 82),(R u39 Z2016 39),(R u123 Z2954 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2267,Z3521⟩,⟨(R u1 Z420 1),(R Z1494 u95 95),(R u63 (R u39 Z2402 39) 63),Z3799⟩,⟨Z665,(R u34 Z1814 34),Z2755,(R Z3934 u12 12)⟩,⟨Z951,Z2057,(R u127 (R u123 Z3061 123) 127),Z4015⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4137,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1211,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R Z511 u66 66),Z1533,Z2538,Z3848⟩,⟨Z735,Z1872,Z2794,Z3953⟩,⟨Z1037,Z2096,Z3220,(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z305,Z4157,Z305,Z305⟩,Z1268,Z2345,Z3644⟩,⟨Z556,(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u80 Z821 80),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3973⟩,⟨Z1070,(R u98 Z2151 98),Z3327,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R u60 Z2226 60),Z3465⟩,⟨Z353,Z1452,Z2375,Z3756⟩,⟨Z650,(R u39 Z1765 39),(R (R Z2722 u55 55) u61 61),(R Z3918 u12 12)⟩,⟨(R u82 Z909 82),(R u39 Z2021 39),(R u60 Z2966 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2274 u124 124),Z3540⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R (R Z2458 u16 16) u64 64),Z3813⟩,⟨Z669,(R u98 Z1829 98),Z2762,(R Z3939 u12 12)⟩,⟨Z962,Z2064,(R u60 Z3085 60),Z4020⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1218,Z2330,Z3616⟩,⟨(R (R Z533 u12 12) u27 27),Z1545,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1900 u103 103),Z2805,Z3957⟩,⟨Z1044,Z2114,(R (R Z3225 u125 125) u128 128),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4162,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1280,Z2354,Z3670⟩,⟨(R Z615 u92 92),(R u34 (R Z1729 u2 2) 34),(R u123 Z2635 123),(R Z3895 u12 12)⟩,⟨(R (R u80 Z829 80) u96 96),(R u39 Z1959 39),Z2912,Z3977⟩,⟨Z1075,(R u98 Z2161 98),Z3339,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4098,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,(R u60 Z2235 60),Z3491⟩,⟨(R Z378 u16 16),(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3762⟩,⟨Z654,Z1782,Z2736,(R Z3922 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2029,Z2998,Z4005⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),Z4128,(R (R (R Z165 u2 2) u12 12) u20 20),(R (R (R Z165 u2 2) u12 12) u20 20)⟩,(R u32 Z1184 32),(R Z2297 u61 61),Z3550⟩,⟨(R u65 Z447 65),(R u32 Z1504 32),(R u80 Z2476 80),Z3826⟩,⟨(R Z695 u16 16),(R u98 Z1839 98),Z2778,Z3943⟩,⟨(R u82 Z999 82),Z2076,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1234 u96 96),Z2335,Z3620⟩,⟨Z543,(R u32 (R u28 Z1617 28) 32),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R u80 Z805 80),(R u34 Z1911 34),Z2875,Z3962⟩,⟨Z1052,(R u34 Z2122 34),(R Z3229 u128 128),(R Z4044 u27 27)⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1322 82),Z2359,Z3688⟩,⟨Z622,(R u98 Z1735 98),(R u60 Z2655 60),Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u39 Z1979 39) u55 55),(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R u18 Z1082 18),Z2174,Z3397,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4086,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R Z2196 u59 59),Z3445⟩,⟨Z332,(R Z1337 u92 92),Z2365,Z3719⟩,⟨Z633,(R u98 Z1742 98),Z2692,Z3908⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2013 39),Z2948,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1155 u31 31) u55 55),Z2256,Z3500⟩,⟨(R u1 Z408 1),Z1479,(R u63 Z2398 63),Z3787⟩,⟨Z660,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),(R Z3930 u12 12)⟩,⟨Z948,Z2054,(R u127 (R u123 Z3055 123) 127),Z4010⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4134,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1197 32),Z2311,Z3593⟩,⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R u32 Z1516 32),Z2511,Z3835⟩,⟨Z716,(R u39 Z1866 39),Z2787,Z3950⟩,⟨Z1023,Z2088,(R (R Z3199 u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4153,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1262,Z2342,Z3639⟩,⟨Z550,(R u34 (R u1 Z1668 1) 34),Z2610,Z3880⟩,⟨(R u80 Z814 80),(R u34 Z1924 34),Z2897,Z3970⟩,⟨Z1064,(R u34 Z2137 34),Z3321,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R Z2218 u111 111),Z3460⟩,⟨(R Z348 u103 103),(R u123 Z1387 123),Z2370,Z3739⟩,⟨Z646,Z1754,Z2710,Z3914⟩,⟨(R u82 Z903 82),(R u39 Z2018 39),Z2958,Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),(R Z2270 u124 124),Z3524⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2435,Z3803⟩,⟨Z666,Z1824,Z2756,(R Z3935 u12 12)⟩,⟨Z953,(R Z2058 u103 103),(R u127 (R u123 Z3062 123) 127),Z4016⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4138,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1212,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z512,Z1534,Z2539,Z3849⟩,⟨(R Z746 u16 16),Z1877,Z2799,Z3954⟩,⟨Z1038,Z2097,Z3222,(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4158,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1273,Z2348,Z3654⟩,⟨Z557,(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3974⟩,⟨Z1071,(R u98 Z2154 98),Z3328,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2228,Z3467⟩,⟨Z363,Z1453,Z2377,Z3758⟩,⟨Z651,Z1766,(R (R Z2724 u55 55) u61 61),(R Z3919 u12 12)⟩,⟨(R u82 Z910 82),Z2025,(R u60 Z2968 60),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2275 u124 124),Z3542⟩,⟨(R u65 Z437 65),Z1500,(R (R Z2459 u16 16) u64 64),Z3816⟩,⟨Z670,(R u98 Z1836 98),Z2767,Z3940⟩,⟨Z966,Z2065,(R u60 (R u28 Z3086 28) 60),Z4021⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4143,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1224,Z2331,Z3617⟩,⟨(R (R Z536 u12 12) u27 27),Z1546,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u80 Z755 80),(R Z1901 u103 103),Z2859,Z3958⟩,⟨Z1046,Z2115,(R (R Z3226 u125 125) u128 128),(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z314,Z4164,Z314,Z314⟩,Z1285,Z2356,Z3680⟩,⟨Z618,(R u98 Z1730 98),(R Z2643 u119 119),Z3896⟩,⟨Z830,(R u39 Z1962 39),Z2922,Z3978⟩,⟨Z1076,(R u98 Z2163 98),Z3341,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4101,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1141,(R u60 Z2240 60),Z3493⟩,⟨(R u80 Z388 80),(R (R Z1470 u31 31) u61 61),(R u63 (R u39 Z2390 39) 63),Z3763⟩,⟨Z656,(R Z1793 u103 103),Z2745,(R (R Z3923 u12 12) u27 27)⟩,⟨Z917,Z2031,Z3010,Z4006⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,(R u32 Z1190 32),(R Z2299 u61 61),Z3553⟩,⟨(R u65 Z449 65),Z1509,(R u80 Z2479 80),Z3829⟩,⟨(R Z697 u16 16),(R u98 Z1841 98),Z2779,(R Z3944 u27 27)⟩,⟨(R u82 Z1000 82),Z2077,Z3177,Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2336,Z3632⟩,⟨Z544,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u80 Z807 80),(R u34 Z1916 34),(R (R Z2880 u55 55) u64 64),Z3963⟩,⟨Z1053,(R u34 Z2128 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4045 u27 27)⟩⟩,⟨⟨(R u39 Z320 39),(R u82 Z1323 82),Z2361,Z3690⟩,⟨Z628,(R u98 Z1736 98),(R u60 Z2664 60),(R Z3901 u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u39 Z1982 39) u55 55),(R (R Z2938 u59 59) u61 61),(R Z3983 u27 27)⟩,⟨(R u18 Z1083 18),Z2185,Z3417,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664225296) (lf 90119) (lf 90119)) (lf 15637881001) (lf 99740291179273090748661770) (lf 13429720636300764741676)) (node (node (lf 43431850270727) (lf 15704342563) (lf 43431850270727) (lf 43431850270727)) (lf 7583703087) (lf 941365585509941392) (lf 66528306077753)) (node (node (lf 30238247673863) (lf 128656685744206) (lf 30238247673863) (lf 30238247673863)) (lf 101167352135846) (lf 8120901657) (lf 3162407)) (node (lf 10805813401) (lf 680003) (lf 1089999767986790562) (lf 3391835))) (node (node (node (lf 4764917767) (lf 102264782405656) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 7315529805) (lf 62129722695729)) (node (node (lf 113811198697611) (lf 11677769774) (lf 113811198697611) (lf 113811198697611)) (lf 1080961228892078224) (lf 133604958691475) (lf 2072819)) (node (node (lf 972878685320454292) (lf 126458467762266) (lf 972878685320454292) (lf 972878685320454292)) (lf 8120639529) (lf 50033349713947) (lf 3424567)) (node (lf 1384611) (lf 56630151028807) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 12322848423588720623686) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 128655075131446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 16443416787) (lf 3129438)) (node (node (lf 14698111123) (lf 2064485) (lf 14698111123) (lf 14698111123)) (lf 32439015923739) (lf 12839352759550854397980) (lf 3473729)) (node (lf 56628003266567) (lf 127007486173319) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 7583965263) (lf 66528306159701)) (node (node (lf 12013756563) (lf 16912957498) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 12617996332616565440534) (lf 3490065)) (node (node (lf 10805797007) (lf 16913465464) (lf 10805797007) (lf 10805797007)) (lf 103916399665309) (lf 6241853473) (lf 3359055)) (node (lf 8486322021408760414342) (lf 13490512009) (lf 58830516477995) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 15369109520) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 113813212455051) (lf 132507057873069)) (node (node (lf 9961448974183116652550) (lf 16241279011) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 3288670225) (lf 63227757764691) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 16913121358) (lf 47832446984199) (lf 47832446984199)) (lf 12349530278) (lf 136903762043081) (lf 3244331)) (node (lf 88521156264080) (lf 630857) (lf 893029) (lf 3375457))) (node (node (node (lf 11208351879) (lf 119856968712216) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 14027432139) (lf 1657386792527921200)) (node (node (lf 13892968591) (lf 131953073193006) (lf 13892968591) (lf 13892968591)) (lf 63225878454323) (lf 1089990970954121427) (lf 1990891)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 12765570287405265141786) (lf 3277113)) (node (lf 1482921) (lf 56630151012359) (lf 127558852591782) (lf 3342697))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 114912858300615) (lf 1666395641519816754)) (node (node (lf 7674638256168252833928) (lf 16912924726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061901273685835922) (lf 14564368533) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 133056342933606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414162721943142426) (lf 139103053652125) (lf 3178821)) (node (lf 88859811120682653817520134) (lf 1035945575462789254) (lf 136904835915977) (lf 3391859))) (node (node (node (lf 95117487743115) (lf 1335363) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 5436448785) (lf 139104933028083)) (node (node (lf 1220629) (lf 1876035) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 14497276102) (lf 3293463)) (node (lf 10738679950) (lf 139100905906333) (lf 1585318752055656480) (lf 3539279)) (node (lf 3825541159) (lf 15638143177) (lf 1630361895557480490) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 133050571571216) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 1053962173398221003) (lf 132507057627309)) (node (node (lf 9731956871) (lf 2064419) (lf 9731956871) (lf 9731956871)) (lf 97318524526737) (lf 50033618214931) (lf 136905641238713)) (node (node (lf 48932092846101) (lf 126458199326806) (lf 48932092846101) (lf 48932092846101)) (lf 3825655849) (lf 136903761928345) (lf 3440943)) (node (lf 417827) (lf 1745097) (lf 1941733) (lf 3539297))) (node (node (node (lf 13745036271623) (lf 128653061865496) (lf 13745036271623) (lf 13745036271623)) (lf 8633913991695749628042) (lf 14832771277) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 102266795671606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225610002451) (lf 6241820755) (lf 1925307)) (node (node (lf 50031738707979) (lf 15704342629) (lf 50031738707979) (lf 50031738707979)) (lf 136901614280857) (lf 14698504347) (lf 3440955)) (node (lf 1876149) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3539307))) (node (node (node (lf 9597722763) (lf 126454307012636) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 936862535504150670) (lf 134706483716307)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 1761367) (lf 3482023)) (node (node (lf 121506840682651) (lf 133056611369066) (lf 121506840682651) (lf 121506840682651)) (lf 846779546229620890) (lf 1135028616763637916) (lf 3293509)) (node (lf 100616656707719) (lf 7047028807) (lf 9150666052579048063176) (lf 3228021))) (node (node (node (lf 112711552868493) (lf 14362632278) (lf 112711552868493) (lf 112711552868493)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 139104933028021)) (node (node (lf 117108525670547) (lf 16241279043) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 5973401673) (lf 3490077)) (node (lf 2214830105) (lf 4094042145) (lf 1859683) (lf 3293523)) (node (lf 7046897705) (lf 50033081294923) (lf 15906726059) (lf 3506559)))) (node (node (node (node (lf 1543626759) (lf 10200834072) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 5436448843) (lf 9298226494919463764140)) (node (node (lf 13892722831) (lf 11677491246) (lf 13892722831) (lf 13892722831)) (lf 132503030849681) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 1794139) (lf 3211569)) (node (lf 1466531) (lf 1876181) (lf 57731273482279) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 16912678936) (lf 92919001391241) (lf 92919001391241)) (lf 3020251149) (lf 8707854109071898132620) (lf 132506990739632)) (node (node (lf 97317584773263) (lf 119858981978166) (lf 97317584773263) (lf 97317584773263)) (lf 102816619602099) (lf 5973385237) (lf 16980549853)) (node (node (lf 12550643867) (lf 16241279077) (lf 12550643867) (lf 12550643867)) (lf 1116994424494424216) (lf 6241869901) (lf 3277117)) (node (lf 56628003282983) (lf 127008023060679) (lf 66528037642313) (lf 3342701))) (node (node (node (lf 10403045515) (lf 136349911810076) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 1712209) (lf 16309182643)) (node (node (lf 5570453523) (lf 128655343566906) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 47834326425623) (lf 3293449)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 6376087639) (lf 3342663)) (node (lf 127005338427527) (lf 5973286921) (lf 1925227) (lf 3252619))) (node (node (node (lf 1171471) (lf 1335397) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 117110136348821) (lf 119860592590926) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501828630) (lf 8120901717) (lf 3227941)) (node (lf 270365) (lf 175925887369248) (lf 106994141370980030466244642) (lf 3490135)) (node (lf 15637749927) (lf 50033081278475) (lf 1062978719843958954) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 113259361976336) (lf 155655) (lf 155655)) (lf 15637749897) (lf 99740291233316286277107722) (lf 13429734148748914294828)) (node (node (lf 43433863553039) (lf 15704809578) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 1080978823225868432) (lf 66528305946681)) (node (node (lf 47830433718279) (lf 131955220676686) (lf 47830433718279) (lf 47830433718279)) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3211559)) (node (lf 10805813393) (lf 811075) (lf 1876069) (lf 3490139))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 5436448781) (lf 62129722499121)) (node (node (lf 11745222791) (lf 15369355310) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 133605361377491) (lf 2072811)) (node (node (lf 972878684850651272) (lf 128657491050586) (lf 972878684850651272) (lf 972878684850651272)) (lf 8120639513) (lf 12765570287955625001034) (lf 3506487)) (node (lf 1417379) (lf 56630687899719) (lf 128108608413863) (lf 3178857))) (node (node (node (lf 2885787659) (lf 102265050841116) (lf 2885787659) (lf 2885787659)) (lf 7315365933) (lf 12322848423588720623630) (lf 64329148555347)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 14295916693) (lf 3162371)) (node (node (lf 12550627467) (lf 2064613) (lf 12550627467) (lf 12550627467)) (lf 1414163272303001642) (lf 121510733455517) (lf 3506497)) (node (lf 56628540137479) (lf 127008023044231) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 5436465169) (lf 66528306159669)) (node (node (lf 14161240211) (lf 13825065027) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 118761685926086) (lf 3522833)) (node (lf 10738679950) (lf 103916399599773) (lf 6241787937) (lf 3408207)) (node (lf 8486322024707295297670) (lf 14564335817) (lf 1630362445917470794) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 9961593089371192508422) (lf 16241680498) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7583703081) (lf 63228026200147) (lf 1693419988130136120)) (node (node (lf 10256632912558071889926) (lf 119861129461846) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282380454) (lf 119311441666201) (lf 3309867)) (node (lf 1335331) (lf 696393) (lf 958565) (lf 3440993))) (node (node (node (lf 13355835527) (lf 10201374744) (lf 13355835527) (lf 13355835527)) (lf 8633913991695816810658) (lf 14832738507) (lf 1657386792527724592)) (node (node (lf 7600842263877932630150) (lf 133052584837166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225475784723) (lf 1089990970819895442) (lf 1990875)) (node (node (lf 32437539397651) (lf 16913219674) (lf 32437539397651) (lf 32437539397651)) (lf 101717107875993) (lf 121510733439131) (lf 3326265)) (node (lf 1876137) (lf 56630687883271) (lf 127008761233574) (lf 3359083))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 114912858267791) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 16443482325) (lf 3326211)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 12685107379) (lf 1135028616763703500) (lf 3195205)) (node (lf 100617059377319) (lf 1646665) (lf 136904835915945) (lf 3424627))) (node (node (node (lf 95118293049483) (lf 13825064995) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 7583965257) (lf 136905641320661)) (node (node (lf 10182981059645284720658) (lf 15435874371) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 14430126278) (lf 3522841)) (node (lf 1310862) (lf 1135011022429913260) (lf 1585318752055590944) (lf 3244369)) (node (lf 7046766631) (lf 14564270217) (lf 15906726115) (lf 3408255)))) (node (node (node (node (lf 89070240874630) (lf 136349106503696) (lf 89070240874630) (lf 89070240874630)) (lf 58827026554891) (lf 981897982156300426) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 2064547) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 48932092846089) (lf 128657222615126) (lf 48932092846089) (lf 48932092846089)) (lf 3825655833) (lf 1117012018962530504) (lf 3457327)) (node (lf 811043) (lf 1876169) (lf 2007269) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 131951596797976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417261) (lf 15906513101) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 12214362166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878437907) (lf 7852433491) (lf 1794235)) (node (node (lf 10404368996933625331722) (lf 15705350250) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 136901614182553) (lf 990912328639266970) (lf 3473723)) (node (lf 1026919682631073954) (lf 118211393167559) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 10403029131) (lf 128653330300956) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 114363102478478) (lf 134706483585203)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 48934106587207) (lf 3514795)) (node (node (lf 121506572230805) (lf 136355146301546) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 778331) (lf 3342661)) (node (lf 127005875314855) (lf 5973352521) (lf 8855486620552901755048) (lf 3277173))) (node (node (node (lf 112711552966797) (lf 14630469667) (lf 112711552966797) (lf 112711552966797)) (lf 96768768688270) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 8120901719) (lf 3522845)) (node (lf 2214830105) (lf 3825606689) (lf 63229100089443) (lf 3359063)) (node (lf 11879653543) (lf 58829174317131) (lf 130307900137643) (lf 3539327)))) (node (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 6241755211) (lf 9298240007367613317292)) (node (node (lf 113811198713999) (lf 113261375242286) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 119309428007049) (lf 16913186902) (lf 119309428007049) (lf 119309428007049)) (lf 3825639449) (lf 51133398278219) (lf 3162419)) (node (lf 1859747) (lf 125358554317000) (lf 1612345848116297798) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 1695823) (lf 132506990543024)) (node (node (lf 114909770817679) (lf 12214640694) (lf 114909770817679) (lf 114909770817679)) (lf 100617462112403) (lf 7852499029) (lf 16980484317)) (node (node (lf 14698127515) (lf 16242221170) (lf 14698127515) (lf 14698127515)) (lf 1531963) (lf 6241869853) (lf 3350935)) (node (lf 56628540153895) (lf 118210990497927) (lf 66528037642281) (lf 3285391))) (node (node (node (lf 11476787339) (lf 16912711708) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 5436465229) (lf 133605898215603)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 12617996333166656897094) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 16913399920) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094074909) (lf 6376087631) (lf 3162443)) (node (lf 127005875298439) (lf 14027399367) (lf 59930565173323) (lf 3375481))) (node (node (node (lf 25839664226315) (lf 1876131) (lf 25839664226315) (lf 25839664226315)) (lf 3288719405) (lf 132505178595473) (lf 9298276040562678857908)) (node (node (lf 954862087250813074) (lf 13825253454) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 5973385241) (lf 3260709)) (node (lf 2214797329) (lf 175925618933792) (lf 133606435250403) (lf 3539287)) (node (lf 12416589993) (lf 58829174300683) (lf 1941613) (lf 95667175669776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 120410416455883) (lf 139104396091627)) (node (node (lf 43433863536651) (lf 16107044899) (lf 43433863536651) (lf 43433863536651)) (lf 3288702993) (lf 1728595) (lf 66527500640313)) (node (node (lf 47832447000599) (lf 133054732320846) (lf 47832447000599) (lf 47832447000599)) (lf 12349530290) (lf 136903762043093) (lf 3326247)) (node (lf 10805780625) (lf 630851) (lf 827491) (lf 3244381))) (node (node (node (lf 11208302727) (lf 113259898847256) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 7315628109) (lf 62129454063665)) (node (node (lf 13892706439) (lf 126455514972206) (lf 13892706439) (lf 13892706439)) (lf 32439284441139) (lf 120410953375891) (lf 2072795)) (node (node (lf 972878685320454280) (lf 131956025983066) (lf 972878685320454280) (lf 972878685320454280)) (lf 94300641405253634983526424) (lf 12765570287955625000986) (lf 3522871)) (node (lf 1482915) (lf 56630687948871) (lf 127558852821190) (lf 3211625))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 12322848423588720590862) (lf 64329148424243)) (node (node (lf 7674638247921714299016) (lf 133053121708086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 14832836821) (lf 3187075)) (node (node (lf 14698111115) (lf 128658296356966) (lf 14698111115) (lf 14698111115)) (lf 1414163272303001626) (lf 121510733389981) (lf 3522881)) (node (lf 88858040197222780681601030) (lf 963883583378350214) (lf 132506789404873) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 62127843434513) (lf 13724904574675183108148)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 12416622741) (lf 14497276114) (lf 3277077)) (node (lf 10738679950) (lf 139100906021037) (lf 5973352481) (lf 3457359)) (node (lf 1384489) (lf 15638077641) (lf 1630362445917470762) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 120410416439435) (lf 139104396091597)) (node (node (lf 9731956875) (lf 16643981347) (lf 9731956875) (lf 9731956875)) (lf 7583703057) (lf 63227623530515) (lf 1693419987324829752)) (node (node (lf 10256777027746147745798) (lf 14362124374) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1515577) (lf 136903762043033) (lf 3359023)) (node (lf 319523) (lf 11953940565911115726914) (lf 1876195) (lf 3490145))) (node (node (node (lf 13356032135) (lf 15369175064) (lf 13356032135) (lf 13356032135)) (lf 8633859947400709554314) (lf 15906480331) (lf 1657386792259289136)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 1744981) (lf 1990843)) (node (node (lf 50031738724379) (lf 15435874405) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 120410684874907) (lf 3359035)) (node (lf 1482925) (lf 98530627489893313900199942) (lf 1908841) (lf 3391851))) (node (node (node (lf 5033385995) (lf 10469810204) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 113813078204559) (lf 13651113095330339110962)) (node (node (lf 5570207763) (lf 113262180548666) (lf 5570207763) (lf 5570207763)) (lf 3825639475) (lf 16443416725) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 16913317990) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824107) (lf 995415378645057692) (lf 3227973)) (node (lf 96218610196615) (lf 5436416071) (lf 136905372803273) (lf 3539315))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 5436416017) (lf 136905641320629)) (node (node (lf 86321931657363) (lf 15704342595) (lf 86321931657363) (lf 86321931657363)) (lf 16443154581) (lf 1777753) (lf 3162395)) (node (lf 1261710) (lf 4094107697) (lf 1585318751787155488) (lf 3162451)) (node (lf 3825606697) (lf 15638012041) (lf 130307900334251) (lf 3441023)))) (node (node (node (node (lf 1105927) (lf 16912613392) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 1053962173263995018) (lf 9298240007368016167084)) (node (node (lf 113809185431687) (lf 100067235512366) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 63228026183699) (lf 136904835801273)) (node (node (lf 84628054144109948558278664) (lf 131955757547606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8120639543) (lf 977398781112287384) (lf 3506479)) (node (lf 1368227) (lf 1745101) (lf 1892455) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 133051108442136) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 14027432077) (lf 132506789224625)) (node (node (lf 82209907429036952849055752) (lf 113261912113206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92484965266054652776169490) (lf 6241853525) (lf 1135040162709586106)) (node (node (lf 10537361555) (lf 16107044965) (lf 10537361555) (lf 10537361555)) (lf 833265998702641304) (lf 1810525) (lf 3506491)) (node (lf 1368103) (lf 127007486189767) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 11476770955) (lf 131951865233436) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 114363102445710) (lf 16309313747)) (node (node (lf 3422773267) (lf 15369453626) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 48934106587159) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 16913350762) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124085) (lf 778327) (lf 3162439)) (node (lf 100617059360903) (lf 7047094345) (lf 9150634525732254580904) (lf 3309941))) (node (node (node (lf 918820095555379338) (lf 14631067738) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768655502) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 117108525703317) (lf 2064451) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 5973401625) (lf 3178789)) (node (lf 2214830097) (lf 175925887434800) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 12416524455) (lf 58829979623499) (lf 15772442795) (lf 83572547584016)))) (node (node (node (node (lf 4764852231) (lf 95667712540696) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 7315497035) (lf 1974385)) (node (node (lf 11745222795) (lf 117659421818926) (lf 11745222795) (lf 11745222795)) (lf 132503030800529) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 828750302635262088) (lf 14630559834) (lf 828750302635262088) (lf 828750302635262088)) (lf 8120639541) (lf 51133398278171) (lf 3326259)) (node (lf 368681) (lf 1630279) (lf 1612345848116297766) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 10940022812) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 44535523139655) (lf 132506722107568)) (node (node (lf 114910844559497) (lf 15369420854) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 14564368595) (lf 16980484285)) (node (node (lf 120407060603027) (lf 16643981413) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487979) (lf 6241820701) (lf 3375425)) (node (lf 30239724199943) (lf 127008023109831) (lf 108807456308923179341512744) (lf 3375473))) (node (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 44535523155985) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 12617996333166656897046) (lf 3293455)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094009373) (lf 6376054863) (lf 3293515)) (node (lf 6715398561535624495238) (lf 14564270279) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 43431850270731) (lf 15435874339) (lf 43431850270731) (lf 43431850270731)) (lf 3288719401) (lf 132505178579089) (lf 2039929)) (node (node (lf 30238247673875) (lf 15369617486) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 8120901705) (lf 3309861)) (node (lf 270361) (lf 581699) (lf 1053968771944571042) (lf 3211609)) (node (lf 15637815465) (lf 58829979607051) (lf 62129722712141) (lf 100065222246416))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 43433863536647) (lf 16107462768) (lf 43433863536647) (lf 43433863536647)) (lf 7583703085) (lf 50033618231379) (lf 1693419988130267224)) (node (node (lf 47832446984211) (lf 136353267253326) (lf 47832446984211) (lf 47832446984211)) (lf 101167352135846) (lf 119311441764505) (lf 3162411)) (node (lf 88521223381137) (lf 696387) (lf 860261) (lf 3318163))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 6241755149) (lf 1657386792527921232)) (node (node (lf 113811198697607) (lf 128654538260526) (lf 113811198697607) (lf 113811198697607)) (lf 63225610018867) (lf 133605092909203) (lf 2072763)) (node (node (lf 7969822190145161560200) (lf 133055537627226) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3211577)) (node (lf 1417385) (lf 47834057990151) (lf 127558852821158) (lf 3309929))) (node (node (node (lf 2885804043) (lf 113260167282716) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 12322848423038629232654) (lf 1666395641519816786)) (node (node (lf 7674638256168252850312) (lf 136351656640566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929061900174174208146) (lf 16443449557) (lf 3195139)) (node (node (lf 14698373275) (lf 131956831289446) (lf 14698373275) (lf 14698373275)) (lf 1414163272302936090) (lf 139103053717661) (lf 3547567)) (node (lf 88859811084653856798556166) (lf 1035941177416278150) (lf 132506789404841) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 12483584058) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 7583965261) (lf 13724918087123332661300)) (node (node (lf 945853788618653843) (lf 14630469699) (lf 945853788618653843) (lf 945853788618653843)) (lf 16443187381) (lf 118761685926086) (lf 3162391)) (node (lf 1310874) (lf 139100905971869) (lf 1585318752055656528) (lf 3490127)) (node (lf 3288670247) (lf 14027399305) (lf 1630362445917274154) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 129206509461643) (lf 139104396091565)) (node (node (lf 96216999387275) (lf 16644333688) (lf 96216999387275) (lf 96216999387275)) (lf 91882494582086001678942224) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 3825655861) (lf 136903762026649) (lf 3408175)) (node (lf 352291) (lf 1679561) (lf 1908965) (lf 3514795))) (node (node (node (lf 891803995215036551) (lf 126454038577176) (lf 891803995215036551) (lf 891803995215036551)) (lf 8633913990596238000266) (lf 13758980237) (lf 132507057856721)) (node (node (lf 44533509398541) (lf 16912859182) (lf 44533509398541) (lf 44533509398541)) (lf 63225878470707) (lf 5973385299) (lf 1925339)) (node (node (lf 50031738707987) (lf 15436914790) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 14698569883) (lf 3391803)) (node (lf 1876141) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3457387))) (node (node (node (lf 5033517067) (lf 15369207836) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 114363102478534) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 9003002018649834406036) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 131957099724906) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12550758555) (lf 1135028616763703452) (lf 3260741)) (node (lf 127005338443943) (lf 5973286983) (lf 136905372803241) (lf 3178869))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 7583965201) (lf 139104933028053)) (node (node (lf 99516339626131) (lf 16107044931) (lf 99516339626131) (lf 99516339626131)) (lf 9002857885867424759956) (lf 5973401685) (lf 3375389)) (node (lf 1318945) (lf 4094107681) (lf 1585317652275527712) (lf 3277139)) (node (lf 7046832169) (lf 1663051) (lf 15906726091) (lf 3473791)))) (node (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 90067113590792198824411146) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 102266258800686) (lf 11745239183) (lf 11745239183)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 136905574121688)) (node (node (lf 119309428007061) (lf 133055269191766) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 1117012018828214424) (lf 3522863)) (node (lf 1400995) (lf 1876173) (lf 57731273482311) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 136349643374616) (lf 92918464454791) (lf 92918464454791)) (lf 4094009387) (lf 15906611405) (lf 132506990739664)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 92487031301390908245950482) (lf 7852466261) (lf 16980549869)) (node (node (lf 10537361547) (lf 16108003440) (lf 10537361547) (lf 10537361547)) (lf 1116994424628740264) (lf 6241869909) (lf 3522875)) (node (lf 30239724216359) (lf 113812943986823) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 13624254603) (lf 133051376877596) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 113813011087502) (lf 16309313715)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 48934106488855) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 133057014022256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094124077) (lf 778319) (lf 3211591)) (node (lf 127005875364007) (lf 7047159881) (lf 9150666052578913616040) (lf 3342709))) (node (node (node (lf 918828891648401546) (lf 1876003) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218677297294) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 117110136316053) (lf 117661569302606) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828646) (lf 66526426882073) (lf 3195173)) (node (lf 2214830097) (lf 175925887434784) (lf 106994141352965631956762658) (lf 3424599)) (node (lf 11342766217) (lf 58829979639883) (lf 15772246187) (lf 85771570872336)))) (node (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 96218878664843) (lf 6241787981) (lf 62129722695761)) (node (node (lf 13892706443) (lf 119858445107246) (lf 13892706443) (lf 13892706443)) (lf 797232803100295312) (lf 133605361361107) (lf 136904768684216)) (node (node (lf 972865490711117960) (lf 15369715802) (lf 972865490711117960) (lf 972865490711117960)) (lf 3825541145) (lf 51133398212635) (lf 3359031)) (node (lf 10773348927599370633250) (lf 47834058006599) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 95667980976156) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702989) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 114910844690577) (lf 126456051843126) (lf 114910844690577) (lf 114910844690577)) (lf 102816485367955) (lf 14832804051) (lf 1139544861982818492)) (node (node (lf 12550627475) (lf 16644874360) (lf 12550627475) (lf 12550627475)) (lf 33539064422427) (lf 6241755165) (lf 3440961)) (node (lf 56628540203047) (lf 118211393151111) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 5436465225) (lf 2007157)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 12617996333166656798742) (lf 3326223)) (node (node (lf 8117414157133615890572) (lf 16913416306) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11658617006051033448476) (lf 6241853521) (lf 3342667)) (node (lf 8486285992611741450374) (lf 15638012103) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 25839664226311) (lf 15436374118) (lf 25839664226311) (lf 25839664226311)) (lf 3288719377) (lf 132505178546321) (lf 66528306077785)) (node (node (lf 47830433718291) (lf 126457662455886) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957927) (lf 5973286937) (lf 3326245)) (node (lf 270353) (lf 614467) (lf 1089997568963535010) (lf 3359067)) (node (lf 12416524425) (lf 99739700883462732043010058) (lf 62129722712109) (lf 102264245534736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea4b1c5890c01 0x11024b2c28d0502 0x25a623089678aae 0x25ae1be83830b35) (w 0x25b60c681930b39 0x114a4b7c3e30735 0x1e624b8c45707b6 0x1f7c38847998fd2)) (q (w 0x140441749738f3a 0x25de3f4873c92eb 0x25e64ac85011065 0x25ee04d847508a5) (w 0xdec3a2c6d50e89 0x25d64ba894a92fb 0x1cfc4bfc7df0fb9 0x26061bd86890e7f))) (q (q (w 0xe6a4c1c57b0b49 0x1fa438649858a16 0x1f743ef878a8e1b 0x1a1a3eec68b0ada) (w 0x1fc436049878b5e 0x1b5c3f386c09313 0x1a2a4c5c7db0daf 0x1fa43c4498d8646)) (q (w 0x1e243f487e6931f 0x264e2b689918d82 0x1cb24cac7990fb5 0x11bc405472d8fd2) (w 0x1e1c37e4997928e 0xe344ccc19f0ea2 0x26764c5868a9337 0x16844cfc6d10f3d)))) (q (q (q (w 0x268e0fa83049343 0xc124d2c98b130d 0x7e42eb49a7861a 0x26ae214896e9353) (w 0x1fa43de49ad88aa 0x1b0431687e7135f 0xe3c20a49b18b5e 0x11d423c839a9367)) (q (w 0x26d6162830488f3 0x1be44dbc7d90f69 0x1d324dcc19f0c02 0x18061c68601136e) (w 0x1f0c370c78f0dc1 0x8961128276936f 0x1ef24ddc1bf04c1 0xa041bd49bd8e1a))) (q (q (w 0x249429d8854937f 0x1b0436a87f29383 0x27161ac88549387 0x15b24e3c39d08a9) (w 0x242a4e4c46f02f6 0x115a4e5c5530aaa 0x84413149ad935a 0x237c2798992939b)) (q (w 0x60442449cf919e 0x140448588270a76 0x5bc2b6856b09e6 0x1a16342862c93a3) (w 0x1e243de837b0ada 0xef449049d38e7a 0x1f8438d49d59216 0xade0cf82b70dea))))) (q (q (q (q (w 0x175238dc31505ed 0x19ea4ebc3df0b46 0x10cc31c467b85ce 0x9401f49d98c7a) (w 0xf6c1f184e893b7 0xf1c239839a93bb 0x1cb439e49df87b6 0x278e302863693c3)) (q (w 0x169a4d5c4bd1355 0x143434f49e583ae 0x27a6054816893cf 0x22d24f5c8710025) (w 0x4a4f6c8950152 0x27be44988af013a 0x1d0c4f8c78f0f19 0x1d924fac56b13e7))) (q (q (w 0x1e3c3b349f78f82 0x1c824fcc7150ecf 0x1fa43bf46cf8d9e 0x1cd23bfc7890e43) (w 0x1f9439749fb8da6 0x27ee4fd878293fb 0xde243ac8750025 0x224c00949f593ea)) (q (w 0x219e433801293ff 0x1bea500c135026e 0x3ac0cf86e50f76 0x1b961de844e81d7) (w 0x1c923f6c7ed0d81 0x141c4c249c39386 0x227c05488f8930b 0x21d404f88f89407)))) (q (q (q (w 0x281e3688712940b 0x4a504c74104ca 0x155443888f7013e 0x21ec0094a0b8aae) (w 0x154c48f487b8736 0x283e2a9892a941b 0x1c8a38fc7e90e3d 0x1f7c3bb46d38da6)) (q (w 0x1dce3f487728eef 0x1fba508c8630025 0x1b043898a138f82 0x1c5a50ac2650e27) (w 0xc5448c47178daa 0x75c1854a17916e 0x22dc27988c69433 0x28763b987889437))) (q (q (w 0x1bda50fc50d0d35 0x1c9e0cf87270fc6 0x5a2510c32f0609 0x2a41394a23813e) (w 0x243c43881b2944b 0x289e3a4838c90e3 0x224e4a188930365 0x1b360cf86cd0dfd)) (q (w 0x1bfe1c682d51331 0x59a4ccc09d02d1 0x154c43a4a29827e 0x28b64f983789457) (w 0x233a517c14702d9 0x12942724a318aaa 0x6540cc830a9467 0x50c09f8874946b)))))) (q (q (q (q (q (w 0x2740b64a37828e 0x5b251dc1431473 0x28241bc4a3d8152 0x29060a08166947f) (w 0x1d82521c1410025 0x291e3c48a458fd2 0x1a5a3c0c7e50f01 0x171c2d44a498cd2)) (q (w 0xc3434d4a4b839e 0x293e0eb8276949b 0x2524528c48f1241 0x29561ac885a94a7) (w 0x1b041bc89770fcd 0x235c1ac885092ef 0x215c1ac88dc94af 0x296e2d7859e94b3))) (q (q (w 0x1c9e49e87270649 0x4a52ec85f0025 0x21b40094a35946a 0x284111827290db) (w 0x29864ef863c94bf 0x298e2a4836902b9 0x141c532c49d09c9 0x77e0ca81de94cf)) (q (w 0x18ec31c83e50ba9 0x1fc63c787f094d3 0x29ae2c785930d31 0x18f2536c2c10609) (w 0x120a537c3e307d2 0x115422b83e30852 0x29ce36887be94e3 0x29d644e84f31159)))) (q (q (q (w 0x29de2c884330c35 0x29e61c883950905 0x11523d5c7e90f55 0x8441a34a7b8782) (w 0x29fe13f837a94fb 0x282613f8a0906f5 0x1f2a4dec9bd0c51 0x10a420a47cb8fbe)) (q (w 0x2a0e22a84571503 0x59a3e3c7e90f8d 0x7ec14f47e98302 0x6fc5048806950b) (w 0x154c47c8a030132 0x4a543c0790aae 0x6fc4904a89814a 0x1f1c3de4a8b9172))) (q (q (w 0x2a3609a81668f8f 0x1862547c7db0d19 0x1cf41bb4a918b22 0x2a564f083449527) (w 0x1f843614a9786ee 0x67c00286f51533 0x2a7610582131537 0x1ffa54fc6610d15)) (q (w 0x1a2a550c8cd0132 0x1f943e44aa38a02 0x2a9e1088266954b 0x254a554c3eb0079) (w 0xa8c1804aab862a 0x1b0c0024aad836a 0xf6c1e446c38d8a 0x1e6e4fe879a8d8b))))) (q (q (q (q (w 0x1b1622b86c508a5 0x1c3a557c245045d 0x2ace3978ab18fca 0x2ad61898315106d) (w 0x22b24f0c9e1068d 0x225255bc8df0422 0x155c4824ab9862a 0x2af62ab88b49577)) (q (w 0x23e255fc5571211 0xe6a560c5530aae 0xabc1a44ac388ee 0x2b1e0df8266958b) (w 0x2a8a36ac6d50e6d 0x6fc2d043198632 0x66c2c6857e8e6f 0x2a8e052816a8aff))) (q (q (w 0x18e431d83e50901 0x2b2e2aa88f69593 0x2a3a566c31506f5 0x26bc3b04a8f8b5e) (w 0x1d024d7c62d0ec3 0xd6454b46d18da2 0x1b4636887be952f 0x193a3dfc2af0c9d)) (q (w 0x155c56547c78f8e 0x26f64de82629597 0x1f22567c4c70ced 0x1f043d747c99562) (w 0x2ac60f982728f5f 0x8442d0879b1589 0xd123cdc573037e 0x8442f34ad1855e)))) (q (q (q (w 0x1eb63f287ac95a7 0x62256ac55710d9 0x11dc22a4ad788f6 0x2b6e319861695b3) (w 0xd0a56ec5730bd1 0x171431b4adf8daa 0x2af404f8a8895c3 0x154c502486390c6)) (q (w 0x2816560843b014a 0x2342544c5fb0bc5 0x50409f8ae38aa6 0x2b9e13c863c95cb) (w 0x248a574c5531241 0x155c47f4aeb8aa6 0x1db63f0876c95db 0x24a23adc7e10eb5))) (q (q (w 0x2a452e4a439486 0x9e413a4aef814a 0x22a413f880e95e3 0x2bd612b828115e7) (w 0xc12579c96515e5 0x2940b64af78546 0x2bee1ee83c695f3 0x115257ec4eb09ca)) (q (w 0x1f7c3ce4aff8052 0x1f7e4b985a08f3b 0x115a4b9c9a303bd 0x16422949a3877a) (w 0x2c0e02f81689603 0xe6a582c02d09d5 0x2a42294b07898a 0xa401684509613))))))) (q (q (q (q (q (q (w 0x2c3601684e89617 0x13923e4c7c90c9d 0x5040b64b0f87ba 0x2c4e0d682a09623) (w 0x17524d5c9ab09d1 0x2c5631b863b03fa 0xc2a58bc3bf09d5 0x69c19c4b198546)) (q (w 0x1a7c17386789637 0x10142284b1d8d2e 0xc342d6869e963f 0x1a6c10085d29643) (w 0x89c13b4b238d2e 0x2c9e3d785e6964b 0xc2a594c0a908ad 0x2cb60708b2b92e6))) (q (q (w 0x206c0094b2f82ce 0x1454c87489037 0xab454d4749871a 0x6840094a99854a) (w 0x1a5c2c98b1c8343 0x2cce04681689663 0x2b1259ac2c30615 0x4b44244ab39566)) (q (w 0x16342be4ac59216 0x2cde2ab89008afb 0x15a259cc5571135 0xe542a84a2d945a) (w 0x11bc2b6454f8a9e 0x1f0e3c787c28aa3 0xde259dc4a309c9 0x1a6a54ac359152a)))) (q (q (q (w 0x13aa59ec6970402 0xaec1824b0f961e 0x2d064c88568967f 0x148c5a1c7810fd5) (w 0xfe43a44b458d82 0xf6c2d44b4787e2 0x10dc30c4b4987ca 0x17a41a0864e8c33)) (q (w 0x110c52385669697 0xf8401f4b4d88c2 0x18f21f0c1ff004e 0x28742b64b4f8b86) (w 0x121c3a44b5189be 0x16b431e44918922 0xc8c1bd868d04f2 0x18dc127861896a7))) (q (q (w 0x87c0d946198c7a 0x2d560ec81cf0026 0x29bc31c86110735 0x2d661de84ea96af) (w 0x2c02558cab104ed 0x1fac3604b0180c2 0x14943bf85688fd7 0x1b2c39d875e8eff)) (q (w 0x5aa200c0050802 0x2d6e04c875f830a 0xbe23c6c7c30f19 0x6140b147c39386) (w 0x291c2204b5d811a 0x1b4c3bc4b5f8ada 0x1fbe3f786c08da7 0x189a3b2c7650f82))))) (q (q (q (q (w 0x171c2d347c188c2 0x117c2b64b6183a6 0x2d960f981de96c7 0x1fc636087f10ef1) (w 0xe323f2c7e50fd5 0x284c3cf47538ea6 0x22a42d7859b0d82 0x284e04f816c8f3f)) (q (w 0x2d425b3c62f0d2d 0x59a5b4c10502fa 0x263c2b34b6b82de 0x1e3c3bc47e78fce) (w 0xd2436a87f28ef3 0x1d1c392498f8d82 0x2db60be8b408e4b 0x2dbe229802b089d))) (q (q (w 0xf225b8c0990ff5 0x18aa5b9c44f16de 0x56441f4b7588c2 0x2de62d7859a96ef) (w 0x1a7a5bdc1fb0611 0x2df62e585a703ea 0x172c5bfc1d30b4d 0x1d363a6838c9703)) (q (w 0x2e0e2d3802d0789 0xf042d54b858b4a 0x16944d485aa970f 0x1cbe3f2872e9353) (w 0x170c34b47e5868e 0x2e2e35088ae9713 0x2dca5c6c17f0ff5 0x7e42e94b8f880e)))) (q (q (q (w 0x1d463a8838c9723 0x17025c9c2410c01 0x2e562cd85a103d6 0x13925b8c17f16e1) (w 0x1f9c3604b9789da 0x4d404880128fcf 0x20fc3fd813702d6 0x5bc0bc817f02ce)) (q (w 0x1e3c3c1485f90be 0x2e664d288a88f07 0x5723cfc79f1149 0x2e644524b9b80ee) (w 0x2e7607a84ce9733 0x15aa397c72f0689 0x2d0c2924b9f9322 0xe942204b438d82))) (q (q (w 0x2e8e1d289689743 0x18da5d2c3bd09c5 0x1640b54ba78b86 0x2eae1ce84449753) (w 0x276a5d6c31306f5 0x66c2be49db83ee 0xb1e0cc82c68afb 0x78a0eec19503b9)) (q (w 0x164c33b41e3832a 0x19e62c986788cef 0x8a22c0c19b0b01 0x65c1154229832e) (w 0x8be0cb822e8457 0x782116c1970459 0x66416441e1832a 0x275e2c789d68593)))))) (q (q (q (q (q (w 0x8c233dc5930cf5 0x164430b4231832e 0x17462c785d08c2f 0x175a2e9c58f0ba5) (w 0x164430d45d78b1e 0x18562c886148c37 0x2bba2eac58f0ba9 0x164c5674aef813e)) (q (w 0x2abe0cb8aae959f 0x16f210cc18f0431 0x162c33245bd8b0e 0xec61be83b08ccb) (w 0xffa201c37f0805 0x63c10d43ff86fe 0x16fe2c385be8437 0x199a2e0c5870b81))) (q (q (w 0x64415a46678b16 0x7160c681c4856b 0x125a301c5890c05 0x63c10b44978702) (w 0x7260c681c8842f 0xeba0e3c18d038d 0xdf41d643af86fa 0x15de0c98576875b)) (q (w 0x15e22bac1930ae9 0x1cc53145798326 0x2b6e2c88ada94c7 0x290a592c09d1649) (w 0x64415b4a43911e 0x1c9e4468726856f 0x10025aac19716a9 0x272c4e8440186fe)))) (q (q (q (w 0x2a760c78a9c93a3 0x2d1a5a8c55516a1 0x155c5af4b4786fe 0x12461c0849096bf) (w 0x2da23bfc5530efd 0x11bc2b74b6989ea 0x1b263648004975f 0x12365c6cb0009)) (q (w 0x1bd40cf40058d8e 0x1bd637b819e8d8f 0x67a37bc6f9033d 0x1bf40cf46f98df6) (w 0x1bee3a5838c833f 0x1b021c6c74f0719 0x1e3c37846c18fe6 0x1b8e3a386e28de3))) (q (q (w 0x1bca375c7470dd5 0x1f843c946f38e8e 0x1d1e3f087548dfb 0x1bb2373c7e10dcd) (w 0x1f8438046ed8fc2 0x1c1e3f087068e03 0x1bd2002c7e30009 0x1f8c37d46f58fc6)) (q (w 0x1d2e3ec87d08df7 0x1d3237bc7d90ded 0x1eec37c474d8fb2 0xe363dd838c8df3) (w 0x1b7236cc7870db1 0x1e1c37446dd8f0e 0x1d3e3c3875c8dd3 0x1b223aac7870ee1))))) (q (q (q (q (w 0x1e1c3a846c98f0e 0x1b7e39d86de8ea3 0x1c72382c73b0e09 0x1cec395471d8e76) (w 0x1b2e39d86ca8e57 0x4a0cac1950025 0x66c00941a5834a 0x62e0c580128337)) (q (w 0x4a0cbc1970025 0x68c00941998332 0x1cee43480128347 0x4a3aec8790025) (w 0x222c009477190fe 0x1e3e44380128f0f 0x4a3c9c83d0025 0x220c00947bb911e))) (q (q (w 0x4e3fc80128fa3 0x6ca005c00b0365 0x440d9400f801e 0x6ce1c185768023) (w 0x15e22bac3830ae9 0x16140d945778706 0x15d62c285748367 0x16022bbc5850aed)) (q (w 0x7e44eb45798b1a 0x1f662198ada8b03 0x273a3f0c5571699 0xe7422747e39462) (w 0x1fe61fb8ba08fe7 0x93c0d385d50c79 0xa4185483d9522 0x3c005819890d3)))) (q (q (q (w 0x21fe1ac837690f3 0x220e2da85b71335 0x1cf2443c0091655 0x6d4184488b8dae) (w 0x273e3068b14911f 0x275e03c812902d1 0x105256dc28d0c55 0x11542278b4d80ba)) (q (w 0x18f41278a909743 0x19ac5c44bb18c6e 0x2ed613c83789767 0xdea5dbc48516b1) (w 0x1b2c3cb4bb99116 0x1d963b284429777 0x1a325dec1ef0d99 0x16b439fc37b0e7e))) (q (q (w 0x2efe31d863704f2 0x3c008800b14b9 0x2f0e00481489783 0x269a5e2c1290a51) (w 0xea42224bc78546 0x12545a34bc98102 0x2f361ce84409797 0x11525e7c88b06ed)) (q (w 0x17602e80070792 0x25da5e8cb73082a 0x2f342714bd386a6 0x13725eac4850a36) (w 0xa40ca4bd7820a 0x2f6e32f864697b3 0x16f25eec7510f4d 0x15d25efc6f50f4a)))))))) (q (q (q (q (q (q (q (w 0x2440b54bbb9776 0x2f8e01e812297c3 0x26725f2c07902d5 0x50452e4be78646) (w 0x170c5c24be9828a 0x2fb624284e497d7 0x1b461bd86d10c59 0x13aa443c0e5110d)) (q (w 0xfdc5a24bef8056 0x11f45c6837897e3 0x2e3631c863704f2 0x180a5a2c3ef1689) (w 0x2fce2f485e30476 0x28b25e0c8a31781 0x33c3654bf582f2 0x2fe600e83b097ef))) (q (q (w 0x2fee230844312d2 0x16f23f3c4610fcd 0x26743438bfd83e2 0x1fb44bf85730c86) (w 0x1d343d287b517e6 0xfdc5f8848b0df6 0x178a5ffc7eb0f5a 0x181445383f70ae6)) (q (w 0x1b2c3ac4c018bf6 0x12540258c03803a 0x149c4b4844317f6 0x1e041fb8bf10bce) (w 0x26243b387eb0f5a 0x1146014c0588c2 0x25a42218bfb092a 0x300e23085230a4e)))) (q (q (q (w 0x15d4603cbed0c8d 0x300c1f887510f2a 0x189c33f85af180a 0x13f442e88991142) (w 0x1fb43e584f909e6 0x26243b387eb0f02 0x301623086d70f7a 0x151e2a385490735)) (q (w 0x189a604cbed17e1 0x178c5fd89690b2e 0x1b5c3d687670f7a 0x1ee22cbc7eb1312) (w 0x2d2c2944c0b8d9a 0x122c24a87489697 0x17a42fe82151696 0x16bc2b983a10c4e))) (q (q (w 0xe7400e89a9114a 0x22a423089690886 0x217444c88a11146 0x2fe2606c3f7115a) (w 0x1bec22184410eae 0x2d2a5fcc4fd0abe 0x157c5fc8bd50ae6 0x134429b853907ee)) (q (w 0xddc0be881c97ab 0x30460948166981f 0x13942428c138a52 0x227c3f5878107ee) (w 0x22742478c12982b 0x1fac3c08c151827 0x22ac35188a707ee 0x2dda60ac89f0d42))))) (q (q (q (q (w 0x2f9a5bbc129025a 0x20745bb85290c86 0x178c1cd89850992 0x17ec35e86bb0c1a) (w 0x225c35188a71146 0x1fac3d687810d4e 0x190e27686a11156 0x159c22f845b17fd)) (q (w 0x2f9e0be837696ef 0x20741a98bff8646 0x305e26385070d7e 0x57c2d684350c6d) (w 0x197c56782ed0d0e 0x2c5260cc4ed0d7e 0x2e342b685c708b2 0xda41b38bc110be))) (q (q (w 0x305c1cd8c1906a6 0x2ddc29a853b107e 0x304c60a84ed0c86 0x27c45398c0d0c3a) (w 0x25fc3c087ad0ece 0x26243f787450f96 0xfdc36087ed0fd6 0x22ac4538579112e)) (q (w 0x22bc35086a30d4e 0x22b444c88a11146 0x10ec321c89f1136 0x25944e94b8d8a32) (w 0x140441f881d030e 0x5bc2b5856d0a76 0x30162768c04981b 0x191c609c48509c5)))) (q (q (q (w 0x19fc45285750772 0x258c120862d0b5e 0x1d343a887b50f2a 0x13b41e588991142) (w 0x148c1ce8c12982b 0xfc460cc969182f 0x13e42768461182a 0x1d9c60488ad14ea)) (q (w 0x2e343f687cb0f06 0x26244f886d7181a 0x29d460284ed08c2 0x22b43f78a730fce) (w 0x305635188a6980b 0x12545a54c1b915e 0x17a402382170d96 0x2fe42ff83a90ae6))) (q (q (w 0xfdc2cb89690886 0x1d9c42e84f31836 0x1eb43f687cb0f06 0x1bec3ab87530fd6) (w 0x228429c874d0e12 0x30345c683cb1132 0x118436b898913e2 0x85e6028537115a)) (q (w 0x198c5fcc1e7033d 0x15cc4c3859d0c5a 0x165c5fd85ff0b5e 0x1fb44bf879d08c2) (w 0x2fda2cbc7ef14e6 0x123c26e8529008a 0x25a4221801d0b2e 0x1d5c10b8c1b07ee)))))) (q (q (q (q (q (w 0x14dc37d87510ea6 0x2e341e58c050a72 0x1de43c189f1181a 0x11844c486d70ece) (w 0x22b442e88991142 0x165e35188ae842f 0xee45c6c5c50b49 0x29d46048c1a97ef)) (q (w 0x2ddc4534bfb89da 0x26244f88bfb0b2e 0x85c45688991142 0x229c5ea889696ef) (w 0x1f2c3d686a30d4e 0x1fb43f587670f06 0x22b444c88a11312 0x29d42768b77115e))) (q (q (w 0x61c5a9881c97ab 0x15b422c84630ff6 0x2fdc5fdc64302de 0x18146008579114a) (w 0x22bc32085190876 0x3006456898913e2 0x18dc602c3df09d1 0x1fec0c386430a16)) (q (w 0x217c2b6845908c6 0x11645a9450b8876 0x142c40e817d0ada 0x26244f885191802) (w 0x15e42d2450b915a 0x22945fd85c50d46 0x123c26d83a5073a 0x25fc3d6850b113a)))) (q (q (q (w 0x1fac3bc89f10e8a 0x10ec4c486c10fda 0x20fc45686410a32 0x22a45bb88af0a76) (w 0x169210bcbd5042e 0xf6c31b450b8772 0xf9431c464387be 0x2e2c4554b778c76)) (q (w 0xb5c3324217842e 0x11025eac6870d1a 0x1b2a5fdc41f0836 0x111422080490032) (w 0x3026190819e9803 0x1d42606c6a5113d 0x1a944574c1d88be 0x1a1c5fe868a983f))) (q (q (w 0x308637d87a517fb 0x15063a687850a81 0x192432380d9092d 0x308e3ca85748f0b) (w 0x111422080490805 0x29762528a5c8807 0x189c31684251725 0xe742744b938b5e)) (q (w 0x109420d85e2984b 0x30a636687a8984f 0x30ae1bb89f30ad1 0x85c616cc1f113d) (w 0x16ac1ef85a6842f 0x2fd61ac8bf4985f 0x278a618c3c309d1 0xc12619c3e307d2))))) (q (q (q (q (w 0xe9426d4c3581c2 0x30e61dc84e8986f 0x30ee1c785c51761 0x225a61ec4850c95) (w 0xc341bb4c3f8d4e 0x15142a1839a9883 0x1bdc38482188a8b 0x100c3ad8a268433)) (q (w 0x1bde5ee85be8807 0x2daa384c18302cd 0x1e40b4475b8276 0x169401681dc97bb) (w 0xb6c1634c438b4e 0x76c622c30b0612 0xee428484e8988f 0x3126186837a8773))) (q (q (w 0x5b427480791755 0x312e2e6839a9757 0x313628485050735 0x142a627c5c90b49) (w 0xf745c2450b8b92 0x1d146244c518b4a 0x1444287839a9893 0x2e242658b1c8a23)) (q (w 0x10c44b744cb8b86 0x173458e496f898a 0x29742714c538722 0x1bde0f786f694bb) (w 0x3156313862b07ae 0x315e33883290d31 0x2c7262cc4b10ea5 0x191a58ec39107ca)))) (q (q (q (w 0x169262dc7ed0f96 0xb041854c5d8b5a 0x31865be8bc098bf 0x1a7a631cc110a49) (w 0x7ec34f4c65865a 0x319e30285cf0c72 0x1b2a634c245053d 0x14a43a98045025e)) (q (w 0x31ae00e848f073e 0x31b61b383691781 0x225c63584e91139 0x226445085370d4e) (w 0x31ae1ce88ab10ba 0x1f9c24783cf1805 0x110c2fe8c6b17e2 0x22a423089690c4e))) (q (q (w 0x217444c85950b86 0x16b445783f7042e 0x1e0c3b386d70f7a 0x30b42cb88a71312) (w 0x12543654c039156 0x1d4c44b8b4b042a 0x228429c85370d4e 0x31be2f4885d1132)) (q (w 0x22746378c1317e1 0xe741d283a90742 0x300c45285730b36 0x1e0c3ce87cb0f5a) (w 0x22ac4c487ed0fd6 0x30b42cb88a707ee 0x3182601c5ad115e 0xf4437b4c618c1e))))))) (q (q (q (q (q (q (w 0x11844b4862b0c4e 0x22842fd8c611152 0x1bde2ca867d1132 0x18dc2d284591799) (w 0x25a46358442979b 0x1bdc5e688a908c2 0x14dc29c86970ce2 0x22541978c0e98c3)) (q (w 0xc34324833d055e 0x225c34b869f0cbe 0x22942b985e90d4e 0x1e0c3e587ad18c2) (w 0x1fac39e87bd0ece 0x22ac36b89890fda 0x165c45383f70af2 0x300c10b88af185a))) (q (q (w 0x2f365e688a8981f 0xe6c20b86f71832 0x123c245889d1872 0x2fc43de87670f06) (w 0x22ac45186d71312 0x165c45383f70af2 0x19c43378c0f185a 0x22bc10b8c030d2e)) (q (w 0x19241a08c3e8def 0x149c2f486970cbe 0x1fac3c187cb0f5a 0x22942b989890fda) (w 0x22bc6018c0f0dee 0x229c1fb88ab042e 0x2f2a37bcc2d0b2e 0x31b435f4bcb8916)))) (q (q (q (w 0x14ec2fd883f1807 0x11843f386270a6a 0x172c36b88a90f7a 0x30b42d6868f0b86) (w 0x85c45786f709da 0x25a43098bcc981f 0x16945c0839d1782 0x85c4518c4d18ae)) (q (w 0x1d9c60788af0dee 0x10ec62846139312 0x165c2bc8c0f0dee 0x306622c863c979b) (w 0x7cc4b484411152 0x16942d38c43073a 0x26243b38bcd0c26 0x184e60785970af2))) (q (q (w 0x30b430983f71829 0x41c5a34613915e 0x2f362478c3692d3 0x22742868b6d1039) (w 0x22944c48779179a 0x22ac61684ed0c26 0x31ba10bc2170dee 0x15cc1fb83a90742)) (q (w 0x117c00d8c6e8def 0x1bdc22084470b42 0xfdc2b988af042e 0x1f2c3d68597114e) (w 0x1fac3b387830f3a 0x184c45289890fda 0x2f3210bc8ab185a 0x2df462146138fe2))))) (q (q (q (q (w 0x1fc614d863e8def 0xf8c61d4c0f8c22 0x85e5c58216982b 0x1fca61bc57b0a15) (w 0x60c0b447f387de 0x4b441f8c398132 0x2dc42294c3b8252 0x5bc3c18c62987f)) (q (w 0x318e303839a98c3 0x5a2635c3bd0b49 0xf745b94c718132 0x13b45b64c73889e) (w 0x2d0263ac50d103a 0x3186247898918c2 0x13b44558c75113a 0xeba606c8af181a))) (q (q (w 0x1b2c20087590712 0x1494010804d019e 0xe2626e84db0a46 0xe7445285730b35) (w 0x1d6622786e50803 0x12145d2840109c5 0x31d624e8aee8803 0x1c62339c6730d35)) (q (w 0x13a2147c28f0dea 0x19bc5914719877e 0xfbc200852298ef 0x8cc36644018eb2) (w 0x16c419687531782 0xaa415788a9112a 0x1a9c35b88970c6e 0x16b442e88991142)))) (q (q (q (w 0x7ac24584170ce2 0x168432386490736 0x13a42b9839d0766 0x31ac32f866f114a) (w 0x10042d686970d3e 0x228c35188a70af2 0x1e0c45782171136 0x1fb43e5879d1312)) (q (w 0xe4463b41eb9156 0x1e2442f856a98ef 0x303436b81eb08b2 0x217e1de84e883d7) (w 0x31e62e785c303bd 0xcbc454869f0612 0x4243fd889508de 0x138406786c30132))) (q (q (w 0x2dbc61f839d0ad6 0x217444c844f08a6 0x166a63dc2171136 0x1a5c36185ad0756) (w 0x191c327865f01aa 0xb443334c7d8ae6 0xe6a63fc6470c9e 0x11cc5c484770cde)) (q (w 0x31fc2ed8c551152 0x116463e88a5115e 0x289c1c687d318f6 0x228c2cb88a707ea) (w 0x226c42e88991142 0x13bc278867d042e 0x1de436b87bd0f12 0x20743f687cb0f3a)))))) (q (q (q (q (q (w 0x1341f78c6109ea 0x26243c185230a4a 0x30fa62ac8ab091e 0x2dc422a4c3f87de) (w 0x61c036815498f7 0x7ac62a889c98fb 0x13d45eb41eb981a 0x1a7c19786f697af)) (q (w 0x303614586cc8def 0x29720f5c1eb1859 0x1d642cd840d073a 0x166a3acc7190ae6) (w 0x301a52ec89d184a 0x30b62d686970cbe 0xeba62ac0451535 0xebe26e84db0042))) (q (q (w 0x13a21c4c48f0711 0x16c2294c818766 0x321627684e89907 0x1b9427584851689) (w 0x227c10b889b077a 0x226c63a8b58968b 0x2edc2914c75842e 0x1c8463a845707de)) (q (w 0x116444f85670f12 0xef44d484730736 0x31ac5a283e503d6 0x85c44d85970af2) (w 0xef46428c1f1146 0x227a5a2c2171136 0x22ac44e8c1f18c2 0x2d160f58b4514ea)))) (q (q (q (w 0x1bec01187570759 0x11ac23386610b3a 0x22a43cf8b990b5e 0x229410b88991142) (w 0x13aa5dbc7ed0f3a 0x113c1f78523090a 0x17ec61f85e2983f 0x307c61fc3b3162a)) (q (w 0x2d042b38bb71146 0x1e242b982171136 0x1eb44c487830dae 0x134445688a50fd6) (w 0x301e33f8c06983f 0x227c60f84ed0802 0x1e0c2b982171136 0x1fb43e5879d1312))) (q (q (w 0x100645588ad114a 0x101460fc98509d1 0x5f440e88a3089e 0x2d042b38bb7187e) (w 0x15cc10b889b1146 0x1fac3d686d70f12 0x2ede26888ad114a 0x1214323867f0eb1)) (q (w 0x10045db84ed172e 0x1e742b982171136 0x22b445287ed0f96 0x301c52e44019156) (w 0x100422c856709da 0x1b5c3c4857309a2 0x22943f687cb0f3a 0x1792200c8ab115a))))) (q (q (q (q (w 0x67c2ff8629046a 0x1a342ce875103d2 0x11ac23386610cc6 0x22844548b990b5e) (w 0x1ef42b9885d1132 0x1fb43ce86d70fb6 0x1d6645287eb0f5a 0x29762b3845918f5)) (q (w 0x179420c804f0e91 0x16d431b85fb0bc6 0x1224249801f0b5a 0x168426d84df0b36) (w 0x11643ac8a5d073a 0x227453a8b410ace 0x217444c88a10802 0x1e242b982171136))) (q (q (w 0x1e744c487790dae 0x22943f587ad0fda 0x100645588a7115a 0x100252ec6fb0ead) (w 0x7ae0f58597168a 0x3032200c3910a99 0x6ec2ce454d850e 0xb3415b4b458b6e)) (q (w 0x2e5e1f78452856f 0x5aa5ccc02903b9 0x2e2c0f54bb782de 0x2e2e1ef844e83d7) (w 0x1392603c40f08a5 0x10b431b4c0d894e 0x11cc2e186e5187f 0x31d6203844e98c3)))) (q (q (q (w 0x2ec2561c4731585 0x31ee1cd84770b9a 0x2daa5c7c38f171d 0x2d3422a4c878252) (w 0x144a5a6c3bd0dca 0x2e82289c38f072a 0x10b441e4c898766 0x30fe61f8bb0907b)) (q (w 0x2ec241ec83d1629 0x1aac3548ba107be 0x1a32645c477071e 0x1c841c4498b9316) (w 0xe262b487890ee6 0x15b2646c7510fa9 0x323e313878d8f1a 0x14ca648c4f30ad9))) (q (q (w 0x3212649c4eb089a 0xf546104c95877a 0x1e243ed856d0d0e 0x325e10a85e89843) (w 0x16a264cc1db170d 0x115264dc1db0782 0x11643fd8c9d8132 0x1b5c3c4856d0aa2)) (q (w 0x327e45482171136 0x2d64650c4bd0955 0xef464f4ca390be 0x327e44e82171136) (w 0x10bc0ae80df09d5 0xef43728b4d1946 0x13042638ba4994b 0x11cc317839b0d7e))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc0fc8c6d194a 0x1a8c2bc85ab0b4a 0x22bc29a88a3193e 0x7ac44f853b107e) (w 0x227410b889b077a 0x327e0718b58974b 0x226c44e8ba51946 0x8c2cd4ba5842e)) (q (w 0x178c637861f0b3a 0x15cc3ac8c7f0a36 0x1eb44c48783114a 0x1fb43ce87eb154a) (w 0x22a423587510faa 0x14e429b88991142 0x1e242b68c1b03d6 0x1b2a3acc8af0dae))) (q (q (w 0x166c3dc84950046 0x180c5a582150b3a 0x18dc11d88970b5a 0x18342f185e90d4e) (w 0x22642278ba107de 0x187444f853910ba 0x39a5a5c8a70ae6 0x127407882a3026a)) (q (w 0x146c2298aef0c9e 0x18342f1839b07de 0x166c2d686370bf6 0x11645a5839d0766) (w 0x1eb4552879d0ada 0x1fac3f687890f06 0x229c2b986d71312 0x2e9445287590d46)))) (q (q (q (w 0x20fc44e88ab1146 0x7ac457889f0a76 0x22b23acc2171136 0x13b43cf859b185a) (w 0x1e743f58aa50ae6 0x31fa3cfc8a50fda 0x8c2ce85af1826 0x1d443a387d5075a)) (q (w 0x1e7c1ce83cf144e 0x14e444c88a11152 0x85c44e81eb0a6e 0x1fac552857309da) (w 0x1e7e45287ed0f3a 0x19fc323851b17e5 0x1d443d387b7172a 0x32141ce859b07ae))) (q (q (w 0x2a943ce879f0c3a 0x15cc3f587ed0f5a 0x1a8c4538c95114a 0x2264450889d0eb2) (w 0x14e445782171136 0x7ac44f88ab0a6e 0x16941f489a88eb3 0x26a661d89648f3f)) (q (w 0x2d2e5138747075d 0x1e243bc856d08d6 0x228445486d71312 0x7725d2c2171132) (w 0x7cc1278bc118ae 0x15b422c863d0c6e 0xf0426d87770f16 0x170c2d285a7073a))))) (q (q (q (q (w 0x183432f8c0297e7 0x16945d086870b8e 0x136c5a5839d07a2 0x1e243c5877312fe) (w 0x226c2ca88991142 0x1c845e2815c9837 0x197c33b8c2105da 0xfbc2178c6d0d7e)) (q (w 0x113c2e383950c1a 0x226445085a51742 0x18742ca8579113e 0x26422942ed915a) (w 0x2f1661d852907de 0x18dc35f85c718d9 0x1dc078815c985b 0x3c6577809f026a))) (q (q (w 0x207408180310229 0x4bc36580e901ea 0x15c294804102ba 0x114c1f7841500c2) (w 0x183435e839b01e2 0x11b43a98c2d0c1e 0x308432f8bc50ff6 0x1dd43b986eb0f02)) (q (w 0xe741da84db0ef6 0x225c60d856d05da 0x226445088a30d4e 0x14ec41f853510ba) (w 0x2e945f988ad0c3a 0x7ac29c85370b2a 0x227c24785970af2 0x226c45787591156)))) (q (q (q (w 0x18bc6014031842e 0x2ae42d585a503a6 0xf4434686870cbe 0x25fc26d8b4b073a) (w 0x15b43c4878b0ee6 0x165444c88a108b2 0xc444d8bf3115a 0x14d410b8595174a)) (q (w 0x20fc29b8539115e 0x1d6424781eb0a76 0x165c2bc889f1156 0x31bc1fe86ca8063) (w 0x841d180d10ea6 0x2a9426e84db0c9e 0x1fac3bc87830f5a 0xc445285731312))) (q (q (w 0x22644508597114e 0x14dc29c88af10ba 0x22ac3ac848f03d6 0xccc34f4031913e) (w 0x26a444b40578b96 0x31fc2ed86a70a52 0x1e0c55286270c5a 0x1b5c4c487eb0f7a)) (q (w 0x14dc10b889b1152 0x170c2d688a703d6 0x22ac35185790dee 0x1fac5528c7e81d3) (w 0x22942cb88a70ae6 0x1d4440e87d501d2 0x13cc53a84f109ea 0x123c01884ed0abe)))))) (q (q (q (q (q (w 0x14e429b875909a2 0x7ac44c88a1113e 0x313a018c8ab115e 0x11644c940e9876a) (w 0x40e0f981dc81e3 0xe6a08acc8d18fd 0x1a9401841eb8866 0x10b42274031915e)) (q (w 0x1a34312837a85db 0x27c44bf873d0ada 0x165e4c487ed0dae 0xc645786a10061) (w 0x5922edc48f09b9 0x123c26d462f826a 0x2dc45db80308d97 0xc610b889b0062))) (q (q (w 0x2e8210bc6d7151d 0x1bae1c783dd1866 0xad615a871d0ea5 0x18da38ec6710d35) (w 0x1f523acc39b086e 0x1a3c31b47758d92 0x1fee26386788f17 0x2640b5481d8d32)) (q (w 0x21760968524907f 0x1c1e36387070435 0x12e416a80cd01d5 0x14940f6823f0222) (w 0xddc1bc814f029a 0x1e243a286f30e42 0x1bfa066c3590f22 0x7b411f84230972)))) (q (q (q (w 0x2842075c14f029a 0x1b5c4e94111826a 0x108e1ac8976847f 0x67a25cc323118d) (w 0x1bce121832105a6 0x11d622b84750829 0x115a37fc20704e5 0x2c5c1df88978a5a)) (q (w 0x13a425e89ac9143 0x442451cb17077e 0x14045a04111826e 0x14041918c2a914b) (w 0x9ec13e86c6914f 0x26a621086029153 0xdda53ac53b17e9 0x67a547c3550636))) (q (q (w 0x284255cc27b04fa 0x2d2e45e8011001e 0x1b325b8c4630ff9 0x9b40814ba58642) (w 0x14ec3bf41038052 0x2d2e0058b4a978b 0x9ca5f9c09304e9 0xa4c13946338c66)) (q (w 0x2ac40f0827697eb 0x9d455782769807 0x30860e785a69837 0x2842615c0a908a9) (w 0x2f52616c143027e 0x22f45a54bd5991a 0x30ce04d82749697 0x1cfe14085af0e7d))))) (q (q (q (q (w 0x16bc34689950b3d 0x36c0af49958646 0x7e40f04c3b82b6 0x31b601584e8989f) (w 0x73c1384c6f82d6 0x3236125863a990b 0x22544f6809716e1 0xed61da839a93db)) (q (w 0x11461df809508a1 0x2dc61df809508a9 0x1a72651c477089d 0x1abc2bc4ca58cbe) (w 0x69c1498a68994f 0x32ae31a82729953 0xd644f0c9e106f1 0x9d413b8279040e))) (q (q (w 0x9e454a4cad82de 0x32842744a9582de 0x32c61df8b17195f 0x300c0f081a7045d) (w 0x14c45944cb39836 0x32ca656ccad005a 0x115265acc0300be 0x622540cb291502)) (q (w 0x62265bc11912f6 0xc9c0914cb9865e 0x17c60d4cbb81ee 0x26ac22a4cbd84ee) (w 0xefc58b8b291357 0x33060628188997f 0x2a6a661c4a515f9 0xc3454b4cc5846e)))) (q (q (q (w 0x2a5e18583090546 0x2afa663c05f02d9 0x2b5255fcac10d4a 0x2b5656081450282) (w 0x9da664c1d70611 0x2afa665c197032a 0x32b44244ccd947a 0x4ec09485551462)) (q (w 0x5140a08ccb02d6 0x2afc0548ccd028e 0x2c5c2968b289463 0x5046658a31077e) (w 0x2afc0548ccd028a 0x32b60548cbe9463 0x10bc08c83e11981 0x32cc20a8aaf060a))) (q (q (w 0x290a1f0c4490bee 0x249400889950652 0x62441482990522 0x9cc0da83050232) (w 0xf8413b8ab11806 0x13ac272839d09da 0x4d407080e315d2 0x5ac0308875193e)) (q (w 0x32b4054816d146e 0x28c448f85551216 0x24921f0cabf0aa6 0x5ac0c4899508f6) (w 0x2ca44ea839d1612 0x1394276813507c2 0x2afc054816d01c6 0x154c41485551216))))))) (q (q (q (q (q (q (w 0x32dc6268a431462 0xc2c18281b50232 0x4d407080e309ca 0x5ac1f0887502da) (w 0x247c2aa890b195a 0x2afc05485531462 0x26563518a0e8893 0xef451b8449196a)) (q (w 0x247c65683e11652 0x242c55f80a902da 0x11262aa85531462 0x234409482a31529) (w 0x9cc09b884b146e 0x17c48f8cad02d6 0x2afc054816d0892 0x15542a98a311216))) (q (q (w 0x167c2d78924952b 0x1cf400787990526 0x624494837b064e 0x2a54182830d1972) (w 0x9cc0da8279017e 0x17c13b8ab11806 0x27541de8449026e 0xf845948b09073a)) (q (w 0x2a40b5816d02de 0x247c2aa890b195a 0xf8655f85531462 0x114c1de80631805) (w 0x327c502444988aa 0x272c560816b02ce 0x16ac0fc81dc8f33 0x11ec4034a318b4a)))) (q (q (q (w 0x2a56140827f124a 0x5ac27280e31409 0x20a449481670a1a 0x2abe4e58313062a) (w 0x201a543ca8702d5 0x2a1e543817f107e 0x2a1a659c17d1051 0x1e645748ac1155e)) (q (w 0x28140528b2c950f 0x2b041f0816b02ce 0x84413047998f32 0x1e6454388b8955f) (w 0x5d41bc47998aa6 0x12f42744a8786b2 0x29ea65bc3bf162e 0x2acc1314cb9814a))) (q (q (w 0xef42d54ab384fe 0x33060a28168997f 0x5ac0528a411415 0x28c2505c7991596) (w 0x2acc4314acb877a 0x8440b38a350252 0x219c3e880130f0e 0x2bbc04f8099014a)) (q (w 0x290435586af0d66 0x2fba431c0790f32 0x282c3cc8ad50a5e 0x1e660b5816710c6) (w 0x16842b986af0fa1 0xd641a28733133e 0x13aa431c1bf055e 0x218c3b84897912e))))) (q (q (q (q (w 0x1e1c44b839d077a 0x219c51a8a110d56 0x5140a08be90f26 0x218e09481470276) (w 0x1e6c44bc9951245 0x282e1f08553113e 0x6a40fa82c70609 0x22e4559cc4503be)) (q (w 0xe744ea83bd1416 0x18409484d108ae 0x28ac0a1855311a2 0x282e32083e110c6) (w 0xd1a577ccaf09d5 0x2a541304be986b2 0xf8444f8733140e 0x248c1088be90aa6))) (q (q (w 0xf842a9889f0252 0x27540df86a90e67 0x1842688b0108ae 0x234409b884b113e) (w 0x50c1f088630aa6 0x1ccc0da8a96952b 0x4a40b78b010d52 0x50c46881371096)) (q (w 0x1e644318a951172 0x282c493855307c2 0xf844318a2b0aa6 0x7040dc8a9a8e67) (w 0x225e2a988969417 0x249c515c6a1141d 0x227c45c88970f36 0x2cac275839d0aa6)))) (q (q (q (w 0x2b9407080e315d2 0xf844318733193e 0x283445147338252 0xabc32548638e66) (w 0x1ccc4508862912f 0xdf452e83ac8e67 0x120e2188482875b 0x192a431c6a51171)) (q (w 0x1c5c13048a1954a 0x2a562a9880694bb 0x227a54bc5531051 0xabc17b489f8aa6) (w 0x163c635892e9537 0xa045d64ae58b1a 0x33362a988b8975b 0x2d6244fc3e1113d))) (q (q (w 0x26ae1de89a31356 0x249a667c5531249 0x154c4944cd18aa6 0x1cce399816c99a7) (w 0x3112602c3e91809 0x2b54355852f160a 0x1ccc560816d028e 0xf0c3cd8aec99ab)) (q (w 0x2cdc55d84eb073a 0x2b0435786ab0a5e 0x2b5409483e11672 0x155c4668cd5157a) (w 0x1ccc560816d028e 0xf0e3998ac11622 0x13ac272802b15f5 0x2acc0148c448e67)))))) (q (q (q (q (q (w 0x2aee2768c248f37 0x16aa39fc3230e7d 0x1cfa55ec0290056 0x299c2728a9709da) (w 0x227c3cc816f093a 0x227a54bc3c3140a 0x1a944ff4ac184fe 0x29404f8a0515ab)) (q (w 0x255a502c3c3157e 0x204430c856f08de 0x167c2b985ad1276 0x1c543ce89f10b42) (w 0x5bc1088ac70e22 0x2afc04c80790f32 0x25540df85350786 0x236a2b7c6a50d56))) (q (q (w 0x99413c82830c76 0x10dc2d087a10e2e 0x2a8446e839b0ae6 0x6fc2b788d511b2) (w 0x2afc21d83c300f2 0xf8445786ab0d66 0x1314352894d0d4a 0xecc1ce81611926)) (q (w 0x13b455f84eb0896 0xf0c50284a509ca 0x1a94464456f8f32 0x15122b7c56f0e23) (w 0xc2408c81891286 0x13ac27283b30ade 0x58425286a51926 0xf0c55f80990f32)))) (q (q (q (w 0x1f7c563456f940a 0x131427247df837e 0x322257dc49d15db 0x2caa59bc38f13ba) (w 0x1f7c6668b39858a 0xf8425384eb073a 0xf0c55f80a500f2 0x18f2644cae9113e)) (q (w 0xce466781fb0402 0x31341cd8cd3152e 0xaec2258b37141a 0x2cac07284e50232) (w 0x28141f08abf014a 0xe743ef8ccd0612 0x15bc03c889f15d2 0x4254bc7990786))) (q (q (w 0x145c0c4832d14c6 0x139408c8a97072a 0xc2415d80dd01ca 0xe743ef8ccd1656) (w 0x2640b0807907c2 0x227c5068a05014a 0x2afc2b78b3715d2 0x1f223efc7990786)) (q (w 0x2cac6668ac7055e 0x1f7c275848501ca 0xf846448cd10d6a 0xf0c55f80a500f2) (w 0x84419d8ae9140a 0x1f262b78aeb113e 0x1f242b98a2b19a1 0x1f262b78aeb15d2))))) (q (q (q (q (w 0x333c23982ed0c75 0xbb644f82790506 0x1f2457186a7141d 0x29bc1cd456f8ade) (w 0x9e414182ed199e 0x26454a889f141a 0x13a427584bd157e 0x1abc4ca42838786)) (q (w 0x1f1c31642ed8ade 0x2b8c6668ccf055e 0xa0c668845908e6 0x129463a86b10616) (w 0x30141cd857901ca 0x19542b8819b0b5a 0x2b942748485097a 0xef45ac85ab0b52))) (q (q (w 0x29404f82ed0b2a 0x2a52141c3c3157e 0x2afc1e180991582 0xabc3588ae285db) (w 0x28c42b885790c9e 0x12141de83e105e2 0x6545ac84a719a2 0x2a9455f80a5013e)) (q (w 0x6d417682650e1e 0xf0c03c889f0506 0xc141868a0885db 0x2d6407282ed199a) (w 0x6540da807902de 0x1e64052809f0506 0x2afc04c8a95113e 0x19e434c42ed8786)))) (q (q (q (w 0x186c2d7839519a6 0x17e4351863d199e 0x16842cf857315d6 0x7d415d8ae9036a) (w 0xb0411481f303f2 0x33442bf81df034e 0x1134225839d058a 0x78c59580e509d6)) (q (w 0xa0c0ca83e105da 0xf0c55f80a5013e 0x1c5c56082648453 0x227c54a82290f42) (w 0xa0c0da809900f2 0x2a82114c3c3157e 0x1cf41bc8a55175e 0x10ec38a870d13e2))) (q (q (w 0x2bcc27284ed0a6a 0x29841d9854512b6 0x13ac0f98c9315f6 0x2d640ef81ab03f2) (w 0x8a435986a5094a 0x29404f8283032a 0xf0c55f809902c2 0xbb61f0879902de)) (q (w 0x2bcc1768265115d 0x6ac0fc81f314c2 0x324c27581df15f6 0x8a425286a516b2) (w 0x29414181b5032a 0x58455f809f0132 0x1e641f083c300f2 0xa0e27b898c8453)))))))) (q (q (q (q (q (q (q (w 0x1e4176c12902d9 0x98455683428767 0x2b621e1c7170daa 0x170c2d343e1876e) (w 0x15160da826089ef 0xf222b7c07902d9 0x2640b6461b88ee 0x1554352891a8cab)) (q (w 0x1792114c2291396 0x318a387c2110ae6 0x6d458c479994de 0x1f1e21584148f43) (w 0xf223e4c3df0791 0x4dc0b447df87ba 0x22be2b98648913f 0x26f24c6c5cd0c6d))) (q (q (w 0xe9422249958502 0x272e232862c937b 0x323a502c71304cd 0x4e40b34a0988c2) (w 0x283e2308442941b 0x1b02515c2810c51 0x2c3c34a9595be 0x219a54bc93b001e)) (q (w 0x2afe46a800f0016 0x9c2560c0a302d5 0x3c0058197032a 0x9c402c8bd8958f) (w 0x4455f4ad984e6 0x2b1e0088ac6957f 0x14ae29584bf0955 0x2a4256fc29315b1)))) (q (q (q (w 0x18e431e8ae38866 0x2bae09f816c95d3 0x65a1a7c34f04ed 0x9c413a821f0146) (w 0x30bc1e24afb8526 0xc2c0708166975f 0x318e2bd85aa97b3 0x32260fd81f504e1)) (q (w 0x306a647c18517c1 0x32a2649c2770442 0x28c0b64ca98c1e 0x118c2378902999b) (w 0x334629d885a999f 0x2aa669c18902d5 0x205a66ac73303ae 0x20a266bc8590a02))) (q (q (w 0x175266cc9290a02 0x14ec4214cdb980a 0x337e302863899bb 0x110a220c3f70881) (w 0x129c57e4ce187ee 0x25c04e801299c7 0xb46574ce58146 0x7541854caf960a)) (q (w 0x2340488a3499cf 0x33ae015816c99d3 0x24aa676c0ab02d9 0x220c4a64cef99a2) (w 0x33c62c386631122 0x22fa577c6ad15dd 0xfc42484cf38ae6 0x163c5c243f987f2))))) (q (q (q (q (w 0x76413a4cf58726 0x1aa42bf4cf7957a 0xfa45c84cf98bf2 0x1a7a67dc6990d36) (w 0x19e426383911722 0x5c0194cfd99f6 0x1b640cf403387b2 0x2c405982390066)) (q (w 0x8e61ca84808067 0x8ba36cc4610ad5 0x69c644827500b6 0x18a2644c1fb03ea) (w 0x34061408cff8b5e 0x18e201dc03b023d 0xfdc3b24d038b86 0xb8c34c47658ab6))) (q (q (w 0x341e0be8bce9a0b 0x34163388d050d7d 0xe6a684c3f70a4d 0x9e44be4d0b88fe) (w 0x13a400483c692fb 0xfa42eb4d0d8956 0x1792687c6950402 0x172c2d34d118422)) (q (w 0x344e3eb86648b97 0x2dcc1e4842b1741 0x151c1b486be9a2b 0x5f41898bb89a2f) (w 0x15cc4d087ee9a33 0x13cc27a88369343 0x347628088269a37 0xb8432980e5058d)))) (q (q (q (w 0xf9465585d28ca7 0x5040a281949957 0x346c68e89189a3f 0x34761fb89549a37) (w 0x348641284f511ed 0x20c2691c2e10605 0x13d441a4d2589ea 0x34a602d82709a4f)) (q (w 0x9d2224c0a10891 0x131c3cc4d299a52 0x1e6634f8ae90d32 0x50c695c13f1469) (w 0x32ac22a4d2d82da 0x10544b84cab8f92 0x173c5744d2f871e 0x138c1ef869e9a63))) (q (q (w 0x50c09f81949a67 0x163c28a86969a6b 0x34de1c985930732 0x22d269acd3502d9) (w 0x27d269cc8c308c2 0x14524fac35902f2 0x1f6269dc38f072a 0x38c29547d9849e)) (q (w 0x2e462c78b908a57 0x21e2607c47d181d 0x11dc4c648798022 0x176e2ac85da9a7b) (w 0x2fd2654c1af1951 0x156c3fc4d3f8442 0x2f362ad8bcc8ff3 0x1baa629c39318a5)))))) (q (q (q (q (q (w 0x155c50446eb87c6 0x34ce2848d329413 0x31da5b4c55516d1 0x246234c778732) (w 0x184e2ad8612988f 0x33ea224c0070891 0x6bc68b4cfb94d6 0x34c60d38d309a2f)) (q (w 0x282a5abc1af16ad 0x161c4414a0b831a 0x33c63308cf09107 0xe2266ac02919a9) (w 0x15545eb43898aa6 0x1b2e2ac86ca97af 0x283a640c5091901 0x1acc5774a0f8aae))) (q (q (w 0x1b662ab86d895df 0x1f9a53ac55314e9 0x156c5f847e78aae 0x229e0be88a697e3) (w 0x32aa540c0a91501 0x4b40664cab9562 0x35061248616819b 0xe9423180830889)) (q (w 0x235455f4d438aaa 0x35160ea8c44957f 0x260e4c1857b1705 0x16725c1c2431335) (w 0x1c5e14d478ae6 0x313a6a4c16d1787 0x7126a5c02d0b46 0x118c40a4d4d8046)))) (q (q (q (w 0x118c4234d4f9212 0x9241174d518fee 0x35562f980631aa7 0x354e1388d291aa5) (w 0x167a6abc38f1521 0x186c5944d59874a 0xb74182461b9612 0x357607082c69ab7)) (q (w 0x357e163800903bd 0x35862c785910c71 0x358e48483a51299 0x29a26b2c3c709d1) (w 0x17526b3c1d70396 0xb141854d579aae 0xc141708d5c9ad3 0x34bc1e44d5d82da))) (q (q (w 0x2b626b6ca811ad7 0x30bc2eb4ad980be 0x16bc4b045d78b4e 0x30d40b34d6f929a) (w 0x35ce38181c49ae3 0x5b26bacc290b7d 0x2941f04d778f36 0x35ee0ca83089af3)) (q (w 0x35f618481d50329 0x57a6bfc2eb0d31 0xb841824d8181e6 0x446654d838d32) (w 0x3c00887ba9b0b 0x16aa6c3c93f0016 0x103c3624baf975e 0x30d451e4d89800e))))) (q (q (q (q (w 0x18d45844d8b9afa 0x17a2584c5a7175e 0x13042724d8d87ee 0x364611082709b1f) (w 0x191a6c9c09b0189 0x1d412a4d95891e 0x26de4db80b280eb 0x2c00780110335)) (q (w 0xae443c4d978b1a 0x366e00881949b33 0x1ce26cec4c10cf1 0xf945c547398df2) (w 0xa641394b8b8ba6 0x368616183049b3f 0x368e0e88d990609 0x15e26d2c54d0ea5))) (q (q (w 0x36a62d58da78d62 0x139427583dd160d 0x36b601483089b57 0x36be1f283e30d3d) (w 0x2ba26b9c6f51ae5 0x75c1814d579aae 0x1fee3fd869e9b63 0x9d460d80631611)) (q (w 0x75c5d780a9149e 0xbe2584c579188e 0xcb46cb4db3855e 0x4440d4db58652) (w 0x20b4005882d001e 0x3c00587d09b6f 0x65a6dcc9330022 0x21b26ddc0110016)))) (q (q (q (w 0x23f4008800f0016 0x23fc0df88b49b7b 0x370615d83029b7f 0x1a626e1c5c31885) (w 0x15cc4904dc58cd2 0x1d611880749b8f 0x23026e4c0831209 0x20d26e5c8b10422)) (q (w 0x21d2452c229114a 0x4a6e6c7930a76 0x44005879302ee 0x5cc3fa4dcf801e) (w 0x8bc139417382ee 0x22d20bbc0070052 0x4a670c8c119c2 0x2c3b84dd1801e))) (q (q (w 0x24be497800f0022 0x110a54bc011152d 0x1b024fcc26313f2 0x6fc4a54a5d94ba) (w 0x11ec31e4dd3918e 0x9840238cc49bab 0x131c33d4cc584ca 0x375e14083788cf7)) (q (w 0x33c6ecc2ad05f9 0x7a416b819e9bb7 0x123c44b42d78b16 0x3776352890a912f) (w 0x2dc01e4ddf9236 0x59c06d811f07ce 0x163c34b40b782d6 0xfdc4a243e78b26))))))) (q (q (q (q (q (q (w 0x37862228443074a 0x273446081bf1289 0xc545dc4de384ca 0x379604b8d9e9773) (w 0x246a58dc1ad1635 0x14d44fa88490a8e 0x8a436b49f5921e 0x5a409b89ea9bcf)) (q (w 0x18a42338b829bd3 0x13f43a84deb8c5a 0x15343eb4ded89f2 0x13e416c86651bdf) (w 0x37c61bb868d0d12 0x189c4c985fd1bd9 0x21c2313c7ef14e6 0x2d8a6f6c291052a))) (q (q (w 0x7645c34b6389fa 0x98c00d81c8970f 0x7c0e341c984c2 0x13e433086869be7) (w 0xd545d24deb9bd6 0xa041bc89bf06ae 0x1b1c38081c8974b 0x72425d89869beb)) (q (w 0x1c5c27c87011682 0xd5c36087530d8e 0xc741bc8211174a 0x29ea4c3c9bf0642) (w 0x25c0b44a7b812a 0x2de46a6859c974b 0x10943004d4d8b5e 0xcf431085e48c03)))) (q (q (q (w 0x37e63d785e49bef 0x2eba6fdc0a104e5 0x75413a4dfd957a 0x4dc5994dff814e) (w 0x102e2058b6e9667 0x1a62700c0a313d5 0x73c2e54e038b86 0xa5c14988708b97)) (q (w 0x381e3928a9a9c0b 0x300c003802d1501 0x118c4024e0984ee 0x38366f3873c9c17) (w 0x346c4c94e0f86ee 0x1a8448d4e118452 0x38562338da49c27 0x217270bc029189d))) (q (q (w 0x8a44bb485d8a76 0x199a70dc2791c33 0x1c043634e1d8966 0x388630788709c3f) (w 0x245a61ec65f1879 0x8a43604e238d42 0x18bc5608de89c4b 0x27409a89ea9bd3)) (q (w 0x6045608de902ce 0x389e706837a9bd3 0x1342214e2984f2 0x81c47b898f08c6) (w 0x9d413880790152 0x2a6c36381b50d86 0x1d9c07e81010512 0x26243e18d190e4a))))) (q (q (q (q (w 0x60c11488050d82 0xc4c437890d11ca 0x4d47004e2b855e 0x263a700c16702d6) (w 0x1047004e2d8262 0x2a6c0f386c70d86 0x346439280fd0202 0x239411486c10f86)) (q (w 0xabc189886f121a 0x270c54d40419c56 0x1a9456240fd922e 0x384c48b82af0e5e) (w 0xd6448d88b70452 0x8a439741019092 0x2b16157872e9387 0x37a4413817d1c51))) (q (q (w 0x341e1898d069c03 0xd543508041122d 0x209c1148d0706ae 0x209c1898e011bd2) (w 0x246c45b88cf1bd2 0x2b42020c8cf0202 0x114a080c73d0e5a 0x3222241c9710906)) (q (w 0x3884683c20119be 0x380629d8b9e9bd3 0x15da5abc4c716ad 0x8413385a10422) (w 0x1bf4373810d0032 0x2a6c15282ad1152 0x38860df82f705f6 0x16742d083d10b81)))) (q (q (q (w 0xab46ed872e9c57 0x2e9a156c6c10e4a 0xe6a6edc60708fa 0x10de31d8a6f086e) (w 0x38be18b81b705ed 0x2a52718c4fd0acd 0x2f9c7104a958422 0x337c48a4e3386ea)) (q (w 0x167c13c82810b5a 0x1b2400c802104ca 0x244c1078209033e 0xabc54a834305fa) (w 0xc4418786a1122e 0x1c5c392879d1c66 0x1fb415689fd0e8a 0x243447287eb0d82))) (q (q (w 0x22dc0df822910de 0x246c020889d119e 0x84435489129c67 0x1ba4086801904ce) (w 0x9f413d82a5033e 0x2ffc1ba871b05f6 0xab43a287170e4a 0x233c437890d0d82)) (q (w 0x8a4020889d116e 0x8a445b88cf01fa 0xab60988ddc81fb 0x9641a183471532) (w 0x27f43a2837504f6 0x243447287eb0d82 0x8a448d88cf10de 0x227445b81b7037a)))))) (q (q (q (q (q (w 0x9641ba4e358082 0x285c71a80fc9c6f 0x19bc56140fd9232 0x192470e864e9c6b) (w 0x1bf43eb85751c3b 0xc3c71cc6c70d9a 0x38dc17b4e3b8622 0x1c941a182091c76)) (q (w 0x1b044fe8aa50e8a 0x245c1578a950fd6 0x233c437890d1c26 0x8a4020889d116e) (w 0x3f671980fd0cfa 0xc645b684bb0cc9 0x1b343eb8e210a02 0x2a6c19e826104fa))) (q (q (w 0x1c944bf879d0e36 0x6fc36087ed0e2e 0x38b2710c35506ae 0x34c24b86c9041e) (w 0x2a94324864f0cc2 0x179a716c7550fd6 0x1347088bad1352 0x434364810f02fa)) (q (w 0x15d4108898f019e 0x1ba437e87b91c5a 0x6f40cf86c70d9a 0x1d143928a9b1c5e) (w 0x1fac36087c30f5a 0x38847098917055e 0x22dc437890d11ca 0xd5c1148041113a)))) (q (q (q (w 0x246446780fd06aa 0x12ec3bf404d942e 0x192c3338ddf096e 0xcfc00c86c901a6) (w 0x98413287d7041e 0xdbc1b6819f0d9a 0xabc54d82fd0622 0x1c5c39286a1122e)) (q (w 0x6fc3f586c1154a 0x8a4437890d11ca 0x1ba633e835506ae 0xbdc1b68aaf1c75) (w 0x377a3bfc2af06ae 0x263c15686c9025e 0x1f5c70e85750422 0x67c36386cd0dfa))) (q (q (w 0x1c943bf81bd036e 0x1fac3608aa50e2e 0x1ba43508917055e 0x8a4437890d11ca) (w 0x13433e835506ae 0x227445b88cf01fa 0x2b82020c91b0082 0x198c324404d9692)) (q (w 0x3f63ca819f0aea 0x16fa156c20904c1 0x90c315862907aa 0x181431d46e9847a) (w 0x22de35189128eff 0x22da21bc4c5086d 0x22de4fe83490422 0x58c5ae809113d5))))) (q (q (q (q (w 0x2abe09d87e8942f 0x2b86194832d10e1 0x140e37d877d0a05 0x18ec31e86111895) (w 0x312e23e8d0a8efb 0xaf41824d0b8efa 0x384e10883429bbf 0xd1c1a180d5056d)) (q (w 0x8a41868bce81ab 0x2f3e2d689e4856f 0x33f667d82e119f9 0x2d4a683c2971a0d) (w 0x209c68d80f181e2 0x1b5c3ed873d1232 0x15cc3274e218452 0x34a411782709c5b))) (q (q (w 0x2c2465488709c67 0x1a8c3508e21064e 0x3062584c0411a0e 0x19fc1bd899304f2) (w 0x167432485ad0d02 0xa8c0da89110ae6 0x1e7418283091992 0x1fac3f6873d154a)) (q (w 0x244c35089170dae 0x246402082290d46 0x2c2648a891b1612 0x27c42b5853b1bb9) (w 0x21241ac83770e86 0x2ddc34884591a2e 0x38146f486390c76 0x233c186832915c2)))) (q (q (q (w 0xd4c35f4d078082 0x13b45a089770a6a 0x315c33886310d36 0x10448a82791c0a) (w 0x1a645ab88709bbb 0x16742d68c570d3e 0x245c2b987ed0f3a 0x244435081b50396)) (q (w 0x244c6ee8cc90612 0x24545848d070d46 0x2c2648d82290082 0x1f6c5abcdf106f5) (w 0x1a842bc4d078e7a 0x32240eb85d71bbb 0x387c6a64de98082 0x15cc145828706aa))) (q (w 0x341c3ce837b06ee 0x16bc36b87ed0e7a 0xbc4437890d1222 0x341e46789190082) (w 0xc3435189131bd2 0x2c2430e891b0452 0xde9913a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(24,11677712430),(25,203543699398976242476939802418115188018589915515330574),(29,7969898751338826858641),(32,117660227911766),(38,1085497268072161446),(43,1121523315305160857),(46,69521130771167260804972683),(58,321265438430319699119964784956359499186314),(91,65289705754905494624034950),(102,58654213787730314096133783631901753373),(106,52174511276858908223245567086349860904),(116,1121523315976560841),(117,212523165492200682788326650029407069528578917757329434),(120,931027632500050767823985967129),(126,549957784193497929607120731413282958934050),(128,11843327642267988451354),(129,100067437764751),(136,819741454247182390),(138,61479228978961233119319965065135325250),(185,83572547657757),(187,70729023428980979902242951),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194621209362531),(226,10846928735012546469894),(227,10847144907794660253702),(228,747804643539490373091471999016),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(245,1067478470241165512),(267,4464621029226762141752),(268,2150183021712667094620374800023562),(269,10994736881380184383498),(274,1058448728514674830),(276,95),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(280,1053944579064422538),(284,959381633421082768),(287,4464621024278019964960),(321,1693419988130127897),(327,2271877479334687806636249575604240),(342,11142099159290017587238),(346,16617053857906804222975521130776256530),(347,12415631392),(355,1089973376486105234),(356,1089973376620322962),(363,14905496164052754554914),(374,1163291),(396,1693419988129865753),(423,842269348727054478),(452,156547503123609431374476603121202731696160),(454,14794739153262386675778),(470,247614002861602096447494873094),(471,6937391252185562137352696987500616),(472,12027736550504451858438),(473,221199),(474,8523422699330979070151),(476,136904701567177),(481,1072111691360620170398830813226),(496,1085481323139809415),(499,16711983320),(508,2028466291749516073564784185065478),(511,12175256455500821782538),(512,995415378108162204),(513,3724368744495445259213762556098501381221564482),(517,1058466322915647623),(529,423370803787333661),(539,8892357585753643548848),(544,100949253964441708053258310),(548,7933036814229268979851),(552,7933036814230610911367),(570,579421832554398342737652990090),(572,1026937277300465809),(577,8855432564711244300430),(584,2028466291749516060052333485178886),(587,12470404365078758055954),(604,1116992766971658265),(613,623997044361412295409798979800),(635,1121528813870399654),(641,2434136767347830231678982132613144),(645,1121523315976626377),(648,1121521666105114777),(649,136354006221005),(661,133055739748507),(672,247616118703174372530829410332),(674,1360178899908419626),(675,1139536064882999453),(678,15089945614031377539106),(679,138553297944732),(680,12987016786332369551377),(695,1261583),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,15705358563),(703,16242229475),(704,136355079839911),(715,4464621024278556901408),(734,13282160193960348811304),(735,13282196222757367775272),(736,13282196226605859799080),(741,1121523315976298665),(744,1117024664621465800),(745,1080992019110232232),(746,1117020816129196200),(747,9150666051479267508390),(749,12618090910408166268950),(768,269902968788200383292715319340),(769,1639371844329504812),(777,4243215057748501389391),(778,1135039063399415980),(779,1080994218401956012),(780,76171219020335037466517712),(781,72846267097939447437975686),(787,67294621737980199399420342478463057952),(791,87971467518094),(793,8892398111550401233038),(801,132506990485703),(809,134704335896755),(810,13892796561),(818,1675403390463148084),(819,1675405039931916340),(825,1121515068766748853),(827,1117027414004367540),(828,1135041812513849524),(829,1135043461982658745),(834,111225640025567413313937456),(864,3539038),(865,14351864145614343323654),(866,8486466158039661658246),(867,14315123789751604543522),(868,14942159955973048975366),(869,12618090910408166268998),(870,15089887040847405711394),(871,3449143),(872,4169432579003828797472),(873,2810167),(874,3547451),(875,3383390),(876,1585329197416046624),(878,3318031),(879,3350799),(880,3514641),(881,3547409),(882,1040449725382910154),(883,3186967),(884,911232676665532739478851264552),(885,9335137988668561154249),(886,3186971),(888,3514653),(889,122105972384090723415695394),(890,14499591230488700059682),(891,75264192600716640590872729),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,96768768458795),(896,3186983),(898,3350823),(899,2150183023526277184971203076702218),(900,10537353361),(902,3383599),(903,109412029912708484048576559),(904,14698332214),(905,2482270),(907,3547439),(908,118761685901447),(909,1396182408629731366),(910,1139547609419415733),(911,3383607),(912,3383643),(914,3547447),(915,614054529363309102598229131288),(917,3350841),(918,3383611),(919,423371354281492506),(921,1035946125889749135),(923,13208332681418425950255),(924,11695686131284848214050),(925,80273610948675),(927,36574175471422334178689049),(930,3547457),(931,3187015),(932,2028448957264014187361744988487686),(933,3252597),(934,14647165200672710262850),(935,3318091),(936,14942313105852063088706),(937,15052993570294320398402),(938,3318099),(940,72846340947973834312122568),(941,14698127393),(942,80273610948709),(943,10268844174),(944,3023183),(946,481935193277063182),(947,3514703),(950,3187027),(952,1035908187906162790),(953,3383639),(954,13761568335255637671942),(955,3449175),(956,3514711),(958,75264524628591471362441389),(959,1139543212648169648),(960,3416411),(961,3514715),(962,916177787583101432530488442964),(963,1089951383434608754),(965,9187582063123053093072),(966,1661879945452453920),(967,1080944184179867760),(969,702641815480746012),(972,5111783787106310499644423416447148),(973,73148498426729119146459279),(974,3449191),(975,74962256293719262833090758),(976,12281339943),(981,3383659),(982,3416427),(983,3481963),(989,1116972981198831736),(991,13651108582383788974135),(992,1657386792527921231),(993,423369154989801494),(995,1053963823470960778),(996,1049465171377447046),(997,3449203),(1000,1053922586415644778),(1004,130307833077937),(1006,36574286111354382004453408),(1007,1035947225669755014),(1008,4169378540207890579470),(1009,9150548933140145455136),(1010,423371354281426970),(1011,62128581705807),(1012,10537353369),(1013,3407966),(1014,3440734),(1015,3473502),(1016,8892393620597372199057),(1017,114363101438023),(1020,100949254004974105169363023),(1021,76171514217785310546690228),(1037,684627416971264024),(1038,76171514204269013099806900),(1054,5111781311226121239412233716981960),(1055,13892845713),(1070,12765570287405265018909),(1071,127008090284239),(1073,139100435464246),(1075,837749804301860922),(1076,100617260490887),(1078,927821796849270862),(1080,963869287847886934),(1082,981864992377716826),(1084,1026919683100868776),(1085,7822338331537795268742),(1087,1441184320109936669),(1089,2454431560583041301546289728946210),(1091,1035943925054292115),(1093,2629726),(1095,12349530151),(1097,138550546104488),(1099,111829918476942290041921591),(1103,87971467477131),(1104,1878064824006098994),(1105,1026938926433157255),(1106,8928908745346887942176),(1107,544987238132842521),(1108,14315123789751940145186),(1111,13651113095330943262770),(1115,1032518465217691580115760570394),(1175,1035926881885814886),(1201,1639370194860736556),(1202,95667176218673),(1203,1504246261309063238),(1204,136128068501605072126751667837006543773702),(1205,196819561537603),(1206,196819561537571),(1207,125359158403281),(1208,113813011112078),(1209,8486326530506415726726),(1210,1117019161626460249),(1211,51681073430560),(1212,1117024659184681049),(1213,932357836364963985),(1214,238056146141216),(1215,3449209),(1216,4464634540572849602592),(1217,73450914556265487358607560),(1218,1026940026482163865),(1219,18883483704888716559820497047745214599461562624610296893030432),(1220,3506270),(1221,544992735825428536),(1222,1121528814205796553),(1223,423370803921633306),(1224,2891870),(1225,51682952740896),(1226,4169450606595873783822),(1227,1080990364070625361),(1228,96218006110347),(1229,2028448957264014187371642338213922),(1230,544999332895195192),(1231,3481959),(1232,4243233078744483151910),(1233,1040449725315760270),(1234,4464634545523806421080),(1235,12282380345),(1236,1639371844329545772),(1237,1040456872678252686),(1238,8412692695292820635790),(1239,1508768004556062768),(1240,4464621029226762076208),(1241,1053962173196869770),(1242,133603012305043),(1243,111526358554691710335696904),(1244,269902968788123804504984715298),(1245,11142297321521979711530),(1246,100949106390486919353589774),(1247,1441214006924009504),(1248,1080983767806247005),(1249,32989308665882),(1250,1080949679992578107),(1251,114363101986887),(1252,12987016786332369494033),(1253,13577312602188029493265),(1254,11142315338119512449038),(1255,626472622171585122908373622984),(1256,12987489730268840796240),(1257,124523824041331083014701088),(1258,8043712770668483002454),(1259,10737639439),(1260,132506722082992),(1261,109962371203209),(1262,14430118089),(1263,72846267160992591470190726),(1264,2213875027614258954266),(1265,1139543212648366288),(1266,1044962122311065775),(1267,1121523864993988761),(1268,113811198836890),(1269,963850593868234838),(1270,819733752699076654),(1271,1134987380043857966),(1272,3514721),(1273,2892097),(1274,547234182274608479299422347312),(1275,3481935),(1276,232756908816962640674497576974),(1277,2842939),(1278,3416379),(1279,138548264124550),(1280,837755852756664378),(1281,981863339888590894),(1282,423364206314962958),(1283,3481903),(1284,4169450606598625550368),(1285,2089335797133173826439968242941962),(1286,12550668445),(1287,1504264403250921486),(1288,819735405792378934),(1289,13892796555),(1290,423364756406321166),(1291,64683435001124712956960854),(1292,127005875388591),(1293,1117010367546597430),(1294,2892119),(1295,1121530462063755417),(1296,136901480038553),(1297,113810192154763),(1298,113811266068650),(1299,14315123807345938333762),(1300,12550668435),(1301,1657386792527921199),(1302,3468402265405652336672),(1303,14698373262),(1304,8523413684433464967302),(1305,120411020517523),(1306,100615112966278),(1307,102814740168794),(1308,11745312907),(1309,12550791307),(1310,13892968602),(1311,2213825487468333629454),(1312,14698152083),(1313,9150283194377475915866),(1314,3383631),(1315,2892111),(1316,1139547611231748312),(1317,1085494517078286505),(1318,136905573990457),(1319,1040432130981970062),(1320,8486484121853924925523),(1321,8929260079443331440723),(1322,138548934582331),(1323,1035930179346415677),(1324,1089973374874959933),(1325,13208413754460270542886),(1326,423364756406353958),(1327,932347939015483531),(1328,596757225119620152176533700742),(1329,9334975834338937225364),(1330,118761685950611),(1331,118211795427475),(1332,74962293209726508034556072),(1333,16711983288),(1334,102816686727315),(1335,132505715417264),(1336,8855414550312466382990),(1337,3481969),(1338,409875948562153501),(1339,1135039063399211180),(1340,131955691233424),(1341,1040445877024596103),(1342,11585037196439035699226),(1343,1441182670238515217),(1344,8634058125027579388042),(1345,8634058125027579117706),(1346,833263249520951440),(1347,1441184319573041169),(1348,1630433364417462346),(1349,8486484158686758821927),(1350,10738704531),(1351,1441184319908610073),(1352,1135037413930401964),(1353,226503422312480),(1354,3948026603128125538351),(1355,8929251051358054056050),(1356,16616688732438838669006218255830958086),(1357,11437499272096421175334),(1358,2170465435547780508135207559380998),(1359,13872496542212319518776),(1360,837748151007264784),(1361,13892845703),(1362,3416435),(1363,11142315338119445266446),(1364,977373487780929670),(1365,1117021357562339383),(1366,101167351095335),(1367,14698127513),(1368,96218677321870),(1369,73148498426729119146459270),(1370,136349642858551),(1371,9150422825756194070571),(1372,14905419600110645796898),(1373,14429134919),(1374,127008760782983),(1375,837768498281513018),(1376,11745362055),(1377,1085492868750647503),(1378,4243174508307478405146),(1379,8412526042313250930856),(1380,8892393606303452627088),(1381,69823804979453883109982342),(1382,1441218404903419936),(1383,1117027414004408500),(1384,11585073225236054728730),(1385,13355929156954310008879),(1386,120406322266246),(1387,8892272009660383592600),(1388,792729752087707787),(1389,1657386792527724561),(1390,13355960682153647882282),(1391,8892118868581959295122),(1392,9187442420744721891414),(1393,1135037413930442924),(1394,125908511481958),(1395,132506722107441),(1396,9298244509318241452204),(1397,12550561934),(1398,121510465020114),(1399,118210789073042),(1400,96218408665137),(1401,131953073455153),(1402,131951059410991),(1403,12349530163),(1404,13892796551),(1405,1085463729074913426),(1406,1035946125889749126),(1407,936862535235461255),(1408,114363102093451),(1409,94018982756491),(1410,118211594215559),(1411,1026942225639637192),(1412,7896044229293163331616),(1413,936862535503896711),(1414,118761685573767),(1415,14430126281),(1416,14698045582),(1417,1080963428250878096),(1418,74962293209726508034818248),(1419,118211594543239),(1420,12282282035),(1421,136351858401432),(1422,76171514204266814009647305),(1423,8080610766820489085070),(1424,136903694032953),(1425,75264635363109006095352008),(1426,129204361674891),(1427,1914089222441615402),(1428,113813011087535),(1429,1035928531555958918),(1430,8486326528306117238918),(1431,8486326528306452783238),(1432,9298280542513307254996),(1433,87971467501707),(1434,133603213631654),(1435,1053962174002225353),(1436,8966153548354129387654),(1437,133605361385687),(1438,136905573990569),(1439,101167352160403),(1440,51683221241888),(1441,423388948615282714),(1442,13208413748962376736809),(1443,2028466290842674116885172300431366),(1444,127007620407462),(1445,819754099772031030),(1446,70730683825120790760251596),(1447,1121528813870252208),(1448,3247018814125625311254),(1449,931027632500442595834974175257),(1450,69823878608786598065922194),(1451,62480206472580162623368228409599868960),(1452,127008023134415),(1453,13892788369),(1454,84672664182923),(1455,3246987288378746650656),(1456,1085494518957400233),(1457,12987052815128784871456),(1458,1035925232752582790),(1459,9187577559523492823249),(1460,391857152744415257),(1461,1261601),(1462,51683221241881),(1463,114363102478471),(1464,968388282986668167),(1465,8486466158589753508040),(1466,1657386792527716400),(1467,132506990485680),(1468,13208413754460270772294),(1469,100617193595046),(1470,1121523315976634537),(1471,1044962122311065769),(1472,1121523315976364201),(1473,18112759891526742782501747786997104674),(1474,8560329705974331457736),(1475,1040455772629491847),(1476,1121530463808970968),(1477,8855486620551492485288),(1478,1085494518957547718),(1479,8671005660219488985293),(1480,1080992019110232231),(1481,500915750973232424705161973518060919259202),(1482,7302553858654636807934968194465862),(1483,114363101986891),(1484,819750800968704143),(1485,4462635249165255837419295248351370),(1486,73752592536779443454320793),(1487,51683221176352),(1488,8634058125577939419334),(1489,12322934004626561294410),(1490,96218006110353),(1491,1121528814205984976),(1492,10738688139),(1493,100953275899619967203147855),(1494,11806425144171730042905),(1495,8523413693231168536710),(1496,9298244509318241714380),(1497,9187573055923462799573),(1498,175933739204640),(1499,1163297),(1500,544987235649716256),(1501,262474119589653374185372729350),(1502,123616539322239865447612450),(1503,72846488431799447536992288),(1504,810743601982406702),(1505,981886983818403975),(1506,3357703783264471457818),(1507,12281389107),(1508,100949106390483070995275783),(1509,2332724719933924086383570313297926),(1510,103367400792108542938767439),(1511,1040455771018879081),(1512,579425459663930110651060027592),(1513,103910157451296),(1514,62476170255734852596722090179832643650),(1515,1540278906819895321),(1516,100616455323795),(1517,1666466560019808338),(1518,10738679823),(1519,2271889873848535090615370251567138),(1520,10738606215),(1521,534850550051423518200243028102),(1522,1310735),(1523,175925887434777),(1524,1414162721406165018),(1525,75264524642109967228846280),(1526,14497275987),(1527,118211594018951),(1528,481935743771099215),(1529,792729752825897095),(1530,1085463729074946190),(1531,1085494518957662409),(1532,122105197364106410166902818),(1533,12322848430735546228806),(1534,931039717331005828323848421448),(1535,175929981108249),(1536,67963555842068352477073370509482319890),(1537,8486322025257252274310),(1538,15638126793),(1539,1058460275534053515),(1540,122105972343534686665277474),(1541,13466573562360965169186),(1542,133605160050835),(1543,1085495067303846033),(1544,1310747),(1545,118761685827667),(1546,9298244509318174679241),(1547,856719797112265680849350508615),(1548,132506721845329),(1549,8633913992245169733770),(1550,122407428963142850071593026),(1551,1026938926232289433),(1552,1044962122311000233),(1553,222108463186019),(1554,14497275975),(1555,1630361895557636173),(1556,13318999609771288756258),(1557,114363102445743),(1558,842273196279382070),(1559,127008761258150),(1560,127008090284167),(1561,932341891634348177),(1562,101167351947411),(1563,9187573052624927908041),(1564,113809990828177),(1565,8117414157133615882380),(1566,1666466566462398514),(1567,9298244509318241714379),(1568,175934276075552),(1569,8560329705972183711912),(1570,1089973376687325330),(1571,1089998115900416135),(1572,238056682946592),(1573,1085492868750647441),(1574,1121521666105204940),(1575,1049465169229701254),(1576,8560329705974532849870),(1577,9298280542513911234761),(1578,16616688715104353167133541411229655046),(1579,1139547610493149365),(1580,123314123368387317909225538),(1581,522480785271013458),(1582,127008761233513),(1583,102816619479187),(1584,9187564043225576104141),(1585,1094503917571063974),(1586,1121523865061089449),(1587,9335174030111171870889),(1588,797232803033186448),(1589,1044962122311327951),(1590,118761685377159),(1591,118761685516423),(1592,113810192154769),(1593,8486479672687237652682),(1594,1058460275534569670),(1595,9335174029561080512725),(1596,9187564044322335940742),(1597,623997044324487280414646984908),(1598,56825896802486888877424785),(1599,112443752355270242096283730),(1600,136903627759817),(1601,936862535503929483),(1602,1040428282691272873),(1603,270363),(1604,1053944579802652841),(1605,1135040712935071945),(1606,1085497266528559277),(1607,10268844167),(1608,12987052815129321799712),(1609,6862977020473640075402),(1610,127008023109721),(1611,13355924648406880313355),(1612,1040455772629557383),(1613,1044962121035997319),(1614,114363102445713),(1615,1040449725315375251),(1616,1089990971155439762),(1617,1085481323207401670),(1618,1121523865061097589),(1619,16242204891),(1620,9335169526511208620205),(1621,576949579437753854169768378502),(1622,1026938926433427591),(1623,8929206034602898112647),(1624,8929206034605582467207),(1625,119856968712225),(1626,579425458483194356600140841094),(1627,118211795869831),(1628,127007553347719),(1629,7969952807180618113160),(1630,8633913992245169840270),(1631,1040455773166624934),(1632,120407261823115),(1633,8486488680436113498246),(1634,3367548648892260790728930442054176270729756678),(1635,11476779147),(1636,127005942538415),(1637,788210208669253766),(1638,11745312903),(1639,131955220422673),(1640,138548934844507),(1641,85772108693646),(1642,532377693099126095157325324426),(1643,1116978479696125980),(1644,1117012564556595289),(1645,1117020816129319080),(1646,837755298839748666),(1647,1139543212648366256),(1648,6774904225824438227951665614864398),(1649,8966153565948462915718),(1650,96217066496016),(1651,100617260753031),(1652,100615113023631),(1653,13355925639),(1654,7600842269375557877894),(1655,138553096110173),(1656,5111736709112615321188628100038700),(1657,8486321992267675230262),(1658,1040457423172321486),(1659,1040455770549117063),(1660,1062978720112394410),(1661,9187577558973266985127),(1662,5111783787408652626005323712716967),(1663,13577348635934797389872),(1664,13577348635934797389871),(1665,1121528814205984944),(1666,9335174027362191507637),(1667,337598327631345975119187657942967135879200),(1668,104576031423286146071388186),(1669,75264524628591469214933137),(1670,4908912642396202648349303235002568),(1671,131957033476281),(1672,13355929156955920621615),(1673,1837532977048485940),(1674,4746653366473757432139193024839814),(1675,9335151509361906786461),(1676,51680737886233),(1677,136353804386393),(1678,1135035755065368651),(1679,120407731691654),(1680,963883580156223566),(1681,1103483076057931942),(1682,1053925882802675799),(1683,1089954680358510679),(1684,96768768655499),(1685,842273746035228806),(1686,102816619282566),(1687,8634058125027780444298),(1688,9298280541963685331113),(1689,1121514518809747640),(1690,102815545540742),(1691,136904567341208),(1692,1080977172481056822),(1693,119311374590104),(1694,1121528814205788361),(1695,1085496714558021774),(1696,1080994218401956011),(1697,12322888959833657434129),(1698,8929061901823173083271),(1699,13208386729564038815782),(1700,981886983818297479),(1701,128106460790951),(1702,7261830583424573286802588852142120),(1703,138552290705489),(1704,927827294809628700),(1705,8744810635517526139046),(1706,130305752514731),(1707,5111781311226231937892171847663784),(1708,13208337187767973437478),(1709,103916198355125),(1710,9039994569494434865294),(1711,599232499111751435999570624679),(1712,16175112368),(1713,1135033563759697991),(1714,8486475169637231820934),(1715,614091105974070521880817033383),(1716,133602945056915),(1717,4746653365566915461945481910894726),(1718,4746653365566915461932287771361414),(1719,1135043460975173737),(1720,101167351988371),(1721,2028374673607142817089751238328326),(1722,2434149150677748454006948261855266),(1723,73148498426729119146524818),(1724,132505044328583),(1725,828762946549137542),(1726,828762948495360138),(1727,1121523863249158325),(1728,66497856869815823421874316),(1729,1121523862913605813),(1730,564555066033151200969620537478),(1731,1116991675178483832),(1732,8671005660219421343883),(1733,932346290217803914),(1734,13355924648408021327914),(1735,134704671678677),(1736,1058442681200779430),(1737,62871780364736984255660168),(1738,13651113095330339184727),(1739,124806650757288),(1740,8412557571359201657000),(1741,68915413320611904489603206),(1742,1135041812513841332),(1743,1085463728873414798),(1744,133603213639863),(1745,68915671629080378624761991),(1746,2292159898610742275262896285294626),(1747,16242204859),(1748,1089998116705755302),(1749,1026942225505468620),(1750,101167351849095),(1751,136903225057464),(1752,1040432681274720431),(1753,11437499272096421175318),(1754,1121521114201645228),(1755,810742502202212376),(1756,1053941280395296874),(1757,8412526040113959207050),(1758,927840490828922958),(1759,8486430115490425069607),(1760,828762948898177171),(1761,75264524642109965081100456),(1762,1139547611231748280),(1763,8486484121854260568154),(1764,8929151935873978343439),(1765,8633913996085943459883),(1766,8043483057952845250653),(1767,68915413320611903751454753),(1768,564555065922452710034360025104),(1769,9150620988537844391975),(1770,1085495067438088337),(1771,1441214007192444960),(1772,11437247068317056942099),(1773,9187564045425673085073),(1774,16980459747),(1775,133603012305077),(1776,6774904233074746505169469876854798),(1777,747786514375139103323181146126),(1778,132502896590993),(1779,413),(1780,74961296860341797808095264),(1781,281390219092857026533687849693621094568548899668426786),(1782,7896017208799139078230),(1783,13761780040724289822754),(1785,10847144907794660253719),(1786,411078048925814595148352666896638757109794),(1787,7342512083313423121744144143638577),(1788,1914089222441812010),(1789,932341891634380939),(1790,8523413693231168536719),(1791,932345739992227975),(1792,423388398120861725),(1793,1121530463808970936),(1795,15975398314228970872870),(1796,579425459663898571157869510798),(1797,963849490866511951),(1798,321),(1799,4026990624),(1800,1117010365533257760),(1801,11585037196439035723823),(1802,2292159898610926742703633380810786),(1803,1049465169229701263),(1804,4026925088),(1805,11878760480),(1806,112443752355270242096021554),(1807,10884029392041627942946),(1808,9150670545728079314976),(1809,139102583144534),(1810,432),(1811,3758489632),(1812,11878727712),(1813,891425031574052344718489354278),(1814,13651108587333000773682),(1815,11437526291494759424041),(1816,12987052815129657344073),(1817,8633913992795529773222),(1818,76473745672688417816322255),(1820,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c2358deb1c45 0x239413c8deb92ee 0x1f6c3de886f121a 0x1bfc06a4df18dae) (w 0x353447b85730136 0x2014313870308c2 0xa341b6819f0dea 0x21bc48688e5050e)) (q (w 0x16bc020889d05e2 0x1b0436a831d0642 0x233c11487ed0f3a 0x1ef43ed8df11bd6) (w 0x16bc36b8321063a 0x243447289111a0e 0x35648c822910de 0x244c06a8cc90081))) (q (q (w 0x2c2448d8de90d46 0x8c36440d5913a 0x18841fe859d0b36 0xacc19e85e50bd2) (w 0x15340cf87d71c3a 0xdec1bb8a8f0516 0x1cf43d68aa50f3a 0x15cc36b87eb0fda)) (q (w 0x1a8435289171216 0x21bc48688e51222 0xc3448988cf0cfa 0x2b84119832f104e) (w 0x2f3c31646278082 0x1d04237857914e6 0x37b41bd88050d42 0x27d237fc04104f2)))) (q (q (q (w 0x26c402828d08de 0x2af43488baf0d7e 0x1a842bc89e5185e 0x9d41388d53048e) (w 0x2b8431381d70dfe 0x104467830d0652 0x174c1f4869a8c4f 0x316237fcc570ce2)) (q (w 0x1b344c98b4108ce 0x316c34f82a909da 0x16c42d982330c92 0x1674438865f0b5a) (w 0xc240da81cb19f6 0x1874437890d11ca 0x1fac55289170082 0x233c48887ed0f3a))) (q (q (w 0x1d040d486fe8e83 0x244435089170ae6 0x332430e82290082 0x35435189130c4e) (w 0x8a4020889d1612 0x8045bf40d59236 0x1d060da83068c4f 0x199244ec6a31235)) (q (w 0x12de344868d096e 0xc844facc0b0c05 0x25dc1bd835706aa 0x1d32584c6d70e7a) (w 0x166c47b84ad0742 0x11ec23e839b0f6a 0x2ddc40286030b5a 0x9fc13d86390c76))))) (q (q (q (q (w 0x17ec20e8b0904f2 0x245c2b98d110bd2 0x2434472861d0d42 0x84448c886f121e) (w 0x1e743f587ad1222 0x2c2646782290fda 0x274c233846b130d 0x2c2448a8281130f)) (q (w 0x239436b873d0fb6 0x104178886f121a 0x244c46789190452 0x2dfe20e86029613) (w 0x2f3e3d68d110bd2 0xd541bd83211be9 0x25dc39e871706ae 0x21bc48686d70d82))) (q (q (w 0x2464114804105e2 0x302e2ca88cf0422 0x1ec410287451881 0xf142b88d11006e) (w 0x169c2d485fb1692 0x74c31c863d1baa 0x11fc31e40378b8e 0x6140b342058b8a)) (q (w 0x8442e2c3470252 0x19d417747b1919e 0x1bc45b839b0546 0x3cc0ac815f0252) (w 0x151c02088cf064e 0x171233ac187121e 0x19da2e2c8cf06a6 0x1b468b815f099a)))) (q (q (q (w 0x61c33a88710c1e 0x1ec41ac88490a8e 0x388436a8b610b8a 0x1a842bc86c10fd6) (w 0x9e413f8805040a 0x8a4020890f1816 0x2c2446789130422 0x1cf43ed89868b8b)) (q (w 0x171448a82810dae 0x239448c889d1226 0xbc4467886f121a 0x35448d82290082) (w 0x10740dc89f48b8b 0x281c68885e904c2 0x15cc3f587ef0f5a 0xd5c1aa86a1122e))) (q (q (w 0x1874437890d12ee 0x180a33ac8cf0422 0x1b3420e87b18f72 0x1eb41548d110bd2) (w 0x245c2b987eb152a 0x1874437890d0d42 0x9ec13e88cf0422 0x2f3c3f548b78cea)) (q (w 0x1a843dc89170ae6 0x9ec45b83550d9a 0x244c108867504fa 0x21bc48689110d46) (w 0x21c233ac61d119e 0x340c402860f006e 0x233c4bb827904fe 0x244c02085c318ae)))))) (q (q (q (q (q (w 0x2e1471a8d16806f 0x21c43078ba70c86 0x1a842bc8b810b4a 0x1a8c01b83591092) (w 0x243c33a85c318ae 0xde0208229119e 0x387233ac28117a5 0x1b3415988b78fae)) (q (w 0x9840f480491416 0x281c1bd85e9139a 0x1fbc39e87ad154a 0x245c2b986d70fd6) (w 0x844437890d11ca 0x25dc1ab83550d42 0x2454140867d1222 0xa044bb486f9226))) (q (q (w 0x1e422988f6930f 0x26545048433085a 0x13b435f85fb0c2e 0x16b42e4869b0a8e) (w 0x2e044388c570ce2 0xd6442486a10af2 0x8444878ae1130e 0x245433a886f1226)) (q (w 0x233c1148041006e 0x102461d89ea8c2f 0x201422c8439030e 0x15442b6854700e6) (w 0xf7462885150736 0x1a6434f866f09da 0x27c439e837b061a 0x76c13087150e1a)))) (q (q (q (w 0x243c2d385a5036a 0x245414080410452 0x32744024715806e 0x1164230846f11ee) (w 0x98438687bd0c5a 0x1a4418481b50b46 0x1c542d685c91a2e 0xdc48a82810082)) (q (w 0x1f1462483088e2b 0x6d42d385ad0c52 0x1c542fd871304c2 0xd6442486a10af2) (w 0x19d44378617130e 0xa0444e89130422 0x3542e28037122a 0x246c1148041119e))) (q (q (w 0x323c02c89ea806f 0x356546816702d6 0x15cc3f587ad0bd1 0x209c06a88048b8b) (w 0x5e40be817f1092 0xde01b80d582de 0x185e36687a91c55 0x81c33ac09704e5)) (q (w 0x1c561fb8ad28e27 0x169a3e2c1cb0611 0x18e22a2c2110a8a 0xc5442047998f32) (w 0x227613f8acc90df 0x241a487c29312ad 0x15a42b584f308c6 0x2d2c2e788c2932b))))) (q (q (q (q (w 0x97413a80309413 0x97613c8079036a 0x13c427784690ea5 0x2b86144837a95a7) (w 0x1ce41af4b098622 0x1ce60508ab086bf 0x1cda558c48f1685 0x92c6814bcf874a)) (q (w 0x117c5a8425184a2 0x9da5e9c39f09e2 0x13cc4094c0b814e 0x32424cac9950ad2) (w 0x3242620c8591aa2 0x230a62cc9611a9e 0xf2648c8bf0b86 0x11844074d0787da))) (q (q (w 0x202a667cccf1006 0x207434f4d4d88c6 0x37a62798b40903b 0x37ae36b873d14fd) (w 0x18f26f6c46311f1 0x37c623d85cf053a 0x874702c29104e5 0x2ad425c881e9c43)) (q (w 0x388e23188068973 0xa5614a81cb04e9 0x1a6a6ddc00f1b75 0x285271bc6710662) (w 0x7cc6214a15837e 0xa6c14e88789887 0x38f61ce86ca9c77 0x38fe3fe846f1185)))) (q (q (q (w 0x39060df83a51341 0x264a54bc93b152d 0x14ec6204e4388c2 0xc543fe4995932a) (w 0xddc13f8c419026 0x16b460c4e4586f2 0x2dd61408b749833 0x1d4a723c4310901)) (q (w 0x1b0a29fc53f0a7a 0x10fc293852301ae 0x1a7a21fc087010a 0x74c1844e49861a) (w 0x162c2c386869c97 0xc841ab819e9c9b 0x29fc4bb8751063a 0xc341844e4f88da))) (q (q (w 0x9941bd81b51ca3 0x39562e1869e9ca7 0x149a569c6cd15a5 0x1fac5cf87810832) (w 0x1b40ad4e578a72 0x2c0088dd09cb3 0x39661b48e589ba3 0x396e079836702b1)) (q (w 0x11c272ec5391335 0x254a238c74d0ed6 0xc9c6ef476b956e 0x397e1408bb8956f) (w 0x1fda730c20904c5 0x252a731c17902fe 0x14ec5584e659a86 0x2ac648c885912ba))))))) (q (q (q (q (q (q (w 0x1492718c45f1c61 0x3562293c5271796 0x13cc3464bcb837e 0xe942d04e67862a) (w 0x58e04881629cd3 0x241a437c86f10b1 0x361a735c8b5062a 0x1b326c3cb4b062a)) (q (w 0x2d743c74e6d861e 0x4dc5ae4e6f95e6 0x39ce07a815e9ce3 0x2e9a211c1790845) (w 0xccc4494e758c0e 0x117c4c943338662 0x443c74e7789e2 0x211a73cc00f0016))) (q (q (w 0x123c3274e7b82f2 0x23bc4cd4e7d855e 0x1b2273fc885126a 0x1f02740c12f0262) (w 0x1d2262ec39d18ba 0x2b0c73a4e838912 0x170c34f850f0a22 0x13b46094e75865e)) (q (w 0x3a161228dba9827 0x2672743c1bf1a8d 0x8444a94e8989e6 0x8444a74e8b91be) (w 0x1c3c4284e8d91b6 0x3a3e0be88328e1f 0x44007800b10e9 0x39e649b8e789d23)))) (q (q (q (w 0x241a749c3a5128d 0x3a4274ac8250a02 0x140446f4e91923e 0x3a66194871c9d2f) (w 0x1fda6e8c8091ba1 0x5ce0b9881702f6 0x3a6e41c850112c1 0x15b274bce971041)) (q (w 0x13d448d4e9d9a9e 0x3a6c74e4e9f9072 0x3a5423089789d43 0x20ba751c5690ad6) (w 0x20c4034ea589ea 0x399448c4ea791f2 0x12ec5ea4e659026 0x1e7e3cf84e897ab))) (q (q (w 0x2042754c3950a2d 0x1e7a755c90508c6 0x25523cfc3bd15ca 0x1e7a756c8e10422) (w 0xb4559479f8b2a 0x224a757c887188a 0x2c6cd4eb18572 0x14ec4234d9b801e)) (q (w 0xf7428b4eb391f2 0x26b275ac4e509d6 0x337446849ad877a 0x2b3c6c7867699bb) (w 0x3ade2e38ae89b1f 0x1f6c233846b17a9 0x1b5c4c98b41134a 0xb40ef4bd58b5e))))) (q (q (q (q (w 0xc146af83089d73 0x3aee26181229abf 0x245275ecd4f1325 0x333a75fc83309ea) (w 0x244a760c45908aa 0x4dc5114d259a4a 0x208427a88ce9447 0x3b166d68d7a9d87)) (q (w 0x26d40b3816b026e 0x33060468cc09d8f 0x35ec764c1db0611 0x3b36674816a9d97) (w 0x28d2767c09f1355 0x5ac02c80ab193e 0x20c4834c9f82ce 0x37244084ed19026))) (q (q (w 0x322e3508c8a9b93 0x26f216bc18d05ad 0x156c22049bd8aba 0x154e2a9885c8883) (w 0x2cca42ec1810c5d 0xca46c14ed38306 0x2d8e2ab8b629b07 0x2c72534cd6114d1)) (q (w 0xb8c6ad4b1d8726 0x35d62c38d749ab7 0x180205bc009016d 0x16244fa46018b12) (w 0x29866b08a6093eb 0x1ba22acc5591bc1 0x64454c419d833a 0x285e0c28a168dd3)))) (q (q (q (w 0x342a3bec1af0ef9 0x15747204a99835e 0x33f65358cfc8abb 0x1e622aac55518b1) (w 0x156c21f47999ac2 0xce0c78032887f 0x34222abc5571c61 0xf8c58e4c598ab6)) (q (w 0x10de6b08436963b 0x149a54cc29b1531 0x399448345278ab6 0x342623184428ab7) (w 0x8e2685c4631379 0x11bc40a42398722 0x23c436588e49bc3 0x32bc6964e3186fa))) (q (q (w 0x1fda0b0c161028e 0x2f12657c8070a76 0x1c3c4294bc5825a 0x183c31d470f90ae) (w 0x2f765ee89cc9a5b 0x39064a38d431205 0x2bf2122c2450459 0x214a6a4c7331a92)) (q (w 0x1b541a24e65825a 0x1646b88ec49dab 0x3b2a762c16702d6 0x4b442d4ed79ae2) (w 0x3b6e6b7898a9db3 0x176c76ec3a51241 0x6545d74edf89be 0x3b86005800f0022)))))) (q (q (q (q (q (w 0x3b8e428812d1241 0x175a772c2c10331 0x13cc4674ee783ae 0x355e6ab8a68919f) (w 0x246a76dcedb12b5 0x2f544a64ee989e6 0x3bb60fc8e329dd7 0xeb26abcae91aae)) (q (w 0x266a777c59d0046 0xd1a778c5b30b62 0x114a779c273040e 0x2fb2135ccf904d6) (w 0x8444c74ef589da 0x256427989149def 0x3bee46788de9df3 0x220a77ec53b1251))) (q (q (w 0x6d452d4eff8cc6 0x1e842d04f01873a 0x13a4242839d0c9e 0x8746dd47a189ca) (w 0x3c166f089929e07 0x34a2783c5730f41 0x3a6c76d4f098396 0x3c3623089bc9e17)) (q (w 0x3392787c28104c1 0xc8c41c4ce582fe 0x5f44104f0b9e16 0xb0c4b98b349e23) (w 0x393447a8eea92e7 0x2caa775c6d70fb6 0x93c53b4f138582 0x2841398cf908a6)))) (q (q (q (w 0x1e3a53bc227081e 0x5aa78aca6d1476 0x3c1278bc16f19ca 0x50c5b5814316ba) (w 0x256c7858f1313fe 0x3c660c28a2896bb 0x3ac44bb835306a1 0x2c0439c8e2104f2)) (q (w 0x1164047890914be 0x88c4c98f051c86 0x29b41868eda8e73 0x1ce65ae873913fe) (w 0x297e0b78a291e2d 0x1ce64ad8b5d0e72 0x257c7748f0712a9 0x2a9427686b1129a))) (q (q (w 0x1ce43f6879d0fd6 0x19843a847398d5a 0x11ac1ab819f134a 0x23d44a6895f08ce) (w 0x2d764c989871122 0x59c0b5805913fd 0x216c5ae816f151a 0xc744ad82810846)) (q (w 0x238476d8e4d0642 0x1ce436b87db0062 0x13a475784e496bb 0x3ac627684f3006e) (w 0x1d7a5aec73916ba 0xd5c4bb4f05812e 0x1d443a9819f0a9a 0x25ac4b689a50976))))) (q (q (q (q (w 0x11ac726894d0b5e 0x1e74190831d08ce 0x3b6c4c98b410fb6 0x3c5a783c6d70fda) (w 0x5e442d8f1b951a 0x2d744708f0702de 0x31125aec95b0e72 0x2532783c30b01ca)) (q (w 0xe743f6879d14b6 0x139478381b509d2 0x2d74279803709da 0x3baa5aec95b0e72) (w 0x3b4c3b84f1d8c82 0x3c7e428880b165e 0x1184484883f1029 0x16bc36b87bd0c5a))) (q (q (w 0x5e40bf8f1f1e43 0xc41408f1d02de 0xdcc7904f1d96ba 0x3c860bf816f042e) (w 0x5fc7908f051015 0x2d743208f1d1dd6 0x3b4c3c74eeb9e16 0x3bae775895a9e17)) (q (w 0x5e40bf89b11e3d 0x3c76140816f0aca 0x296c0da86590615 0xe744a687ed0f3a) (w 0x13cc01b84e509d2 0x1ce45ae8eeb09da 0x2d76353873992b6 0x236a775c0970311)))) (q (q (q (w 0x2340b64f1f8d4e 0x4fc09c87929e43 0x3c9652b89869e47 0x2aca793c6411565) (w 0x1e343164f298d42 0xc742c48b828f1b 0x119c4b5896d0642 0x274c3ce89bf1a02)) (q (w 0x1fb44c3873d0f7a 0x2e0e2d782810dae 0x345ae8f290e71 0x2f5433089a49e53) (w 0x25ac5c1858909f2 0x1ef43ce846b1a02 0xa0436b87ed1362 0x3cae0188b838b5e))) (q (q (w 0xa043848997047d 0xc45ae8f2b1e4a 0x139401b423f96d6 0x26fa795c4ed09e6) (w 0x14dc23587511812 0x395c39e835706aa 0x1b5c4c38b411326 0x235c49688eb10fa)) (q (w 0x3c92475c0311706 0x3cac4758921027a 0x4a45c1877101c6 0x3ca40188b5d047e) (w 0x23ae0a08a34827b 0xd125c1cf1d0061 0x1b545508265155a 0xc341b784610e2e)))))))) (q (q (q (q (q (q (q (w 0xa0410b89b10d82 0x2142550c07902fe 0x5ac5508771026a 0x3ca40bc816f0252) (w 0x8fc09e80311706 0x2bd4727413d96ba 0x270429b8ed3101e 0x22144c98b41083e)) (q (w 0x1b5c39e893511de 0x108c42a423f924a 0x25e40b38e6f0302 0x2a84352823e9543) (w 0x1ce400688db0062 0x2ae2550c13d16ba 0x5343a8837705aa 0x13e427e83590846))) (q (q (w 0x4dc11f88551382 0x1cf449a88ef110a 0x249472b86d70dde 0x51446d80310252) (w 0x5365ae813d1542 0x203c419832314fd 0x8fe0b387090302 0x154c5a084851e55)) (q (w 0x236c11f88551382 0x26243c186d70e7a 0x614419423f924a 0x8fe352823e85ab) (w 0x2a860a081351381 0x38c556cf2b1682 0x1ce40a6878f047e 0x53609e8b5d0062)))) (q (q (q (w 0x21544078a8d1e15 0x5340b7817902fe 0x53651c813d827a 0x8fe7218eb31681) (w 0x9e452d842310a1 0xe7413b8273036a 0x284229845500c6 0x1fb43ce823f19ba)) (q (w 0x8fe4c984591682 0x1b344bb824319fd 0xc7425d87530a9a 0x25b410b89a50642) (w 0x1e743de85af12d6 0x1b5c3ed8e4d0fda 0x2d766f784b692d7 0xc24320830d16ad))) (q (q (w 0x2de40da8585188a 0x1e742d7896d14b6 0x1b5c3f6873d0fb6 0x265c066856a92db) (w 0x214449081850a76 0x21f449688d712ea 0x5ac274839d12da 0x8fc27684f3006e)) (q (w 0x340a18137028a 0x11ac4b5423f80b2 0x25ae4c98b4108ce 0x5360a6823f0279) (w 0x3cac2748f011e0d 0x13cc01b8a35181a 0x1fb43ce896b09da 0x390c51e88fe847f))))) (q (q (q (q (w 0xd4c63e880a92d7 0xddc4978851051a 0xc34193855306f6 0xc14490873d0f06) (w 0x129436b89890396 0x3c1c24280df01ca 0x25d401b8c0d1e56 0x235c4b584ed09e6)) (q (w 0x1ce4353823f0ee2 0x34aa11fc14d027a 0x165a39cc23f029a 0x1ce47958305061a) (w 0x53451a80e101c6 0x8fe5b5814d847e 0x4f239cc00d1e2d 0x2aa408e496b9e2e))) (q (q (w 0x25c0b9896d8242 0x2a34180816b0396 0xc344b580e101b6 0x8fc0b784f3042e) (w 0x352206dc13d029a 0x5ac0718a8d0152 0x5ce01b8a3511d6 0x1dc40bc8a8d10a1)) (q (w 0x5bc52f817301b6 0x4f40a6823f0e72 0x13b45d58ef881b7 0x333c4c489930ece) (w 0x5b451e80971206 0x53a0a6c0db027a 0x108c70086ef015e 0x3c1440783590dae)))) (q (q (q (w 0x27041ac88a71066 0x51446d8855124a 0x2be0948143026e 0x2ab20a7c6d51de5) (w 0x2bc3c780e3027e 0x2be06d813d029a 0x2a3c4c583571105 0x1b5c39e832317fe)) (q (w 0x5e478d8854829b 0x4f406d80af02de 0x36e3538960815f 0x12d42d985b11cb9) (w 0x11bc2a8862d173e 0x4f636b87bd0f12 0x223409e87091025 0xd541ab893d11e6))) (q (q (w 0x237c2118859130e 0x24a209ec8ad0502 0x36c4b0813d0d4a 0x4f6057894b12b2) (w 0x369211fc0af01b5 0x1cbc23584af059a 0x154c1bb8b411cae 0x14ec211812d1c02)) (q (w 0x1e0c36b873d06b2 0x2840b642cd9312 0x14dc77844af827a 0x118436c862d0a72) (w 0xd5c1aa84af120e 0x24f4479888d12ee 0x252c36b87bd0f12 0x24a411f88df12b2)))))) (q (q (q (q (q (w 0x3b4c40944af815e 0xb3442c84af051a 0x24f4479888d1252 0x2bc4ac823f11be) (w 0x12be27687a0847f 0x8fc397c6a512c1 0x28f409e423f815e 0x2d1c00c84e08e73)) (q (w 0x2e8c36c84ef0a36 0x390c73b83a5137a 0x24a439c890708c2 0x1eec065893d111a) (w 0x1b5c3c48919047e 0x252c4c487790ece 0x2c42453c0af12b2 0x241c23089bd00f2))) (q (q (w 0x26243b388a70e72 0x1eec4ac894b1232 0x149211fc0af047e 0x26243c18b411dea) (w 0xb9408b83388e73 0x303418580e70396 0x229e16284a7136a 0x118472184ed1755)) (q (w 0x26243b38a3d120e 0x2bc4ac813d047e 0x216211fc143027b 0x223449482cd026e) (w 0x51446f893d11e6 0x2bc4ac813d047e 0x8fc09f87ba847f 0x21624b5c13d015e)))) (q (q (q (w 0x23cc44682cd026a 0x25d649488df127a 0x19ee32e86a10cf5 0x8fc3dd897512b1) (w 0x504057896b027a 0x4f4057823f0f76 0x4fc0a187ba827b 0x2a3476987ba847f)) (q (w 0x5e40bf88591026 0x2be057813d02de 0x346c47b8a171c15 0x284c5cf8b4109e6) (w 0x27c4e3413d801a 0x1de422c88470d96 0x13cc4c489930c26 0x14ec428884910ae))) (q (q (w 0x4f43538cee92d7 0x1e243538e9c827b 0x346c7698a130dae 0x241209ec13d0fd2) (w 0x12f46b24975874a 0x1ccc4bbc4ab0722 0x5b451c809f12e6 0x4f609e8973801a)) (q (w 0x6460c881930c9d 0x246a4cbc6a712bd 0x1a9c49549c78d4e 0x296e0318c82942f) (w 0x27aa047c08f1b3d 0x28d252fcdcd1bd2 0x198c15a4aa99e26 0x32c62d864f079a))))) (q (q (q (q (w 0x27fc2b9848f09b6 0x255448d895f129a 0x38c472685370a72 0x26243bc8b411326) (w 0x3ba43f687cb12fe 0x123c71642b585e2 0xcec35382b4955b 0x2aa609e8aa8856b)) (q (w 0xad609e86b10569 0x33c41bd823d06ed 0x1cf429c895f11ea 0x1b5c5a0898b133a) (w 0xdec13c8a6096af 0x13a424e888b9116 0xc345ab84ed09ca 0x72c66d86a714da))) (q (q (w 0x2aa415a8a3518be 0x285c356813d015e 0x137c4ba8948827b 0x1fa441a42b58bb6) (w 0x90c28f87e492eb 0x15cc68885e913ea 0x22444a6831d0642 0x3ab44af8b5712aa)) (q (w 0x14e43f587ad11c2 0x345594a179682 0x25de4bb8afc94c3 0x2b82554c13d14c1) (w 0x28e45544ae18642 0x48c193800e9553 0x23c139803d0526 0x114c31985f89707)))) (q (q (q (w 0x18ce113840f0142 0x33bc0a687e91071 0x31f644888f51813 0x14e429b84f311c2) (w 0xdc2798b410d42 0x3526350894c9907 0x1a844704c839906 0x14e429b8c7c9acb)) (q (w 0x4f45a08d650d42 0x3cac32c8b2a98fb 0x352232cc13d1552 0x1966554865918fa) (w 0x30224e7c9cf0735 0x23d45a085370a72 0x1962554c94d1122 0xa5c78446599472))) (q (q (w 0x1b9c5a9810a98fb 0x1b2c01083cd144e 0x11647268d498bb6 0x2d4c4ba4da59c62) (w 0x32c6d2897590ae 0x1f6c39e82f11566 0x14ec29b89890ef2 0x15b422c85690a72)) (q (w 0x2bc01b86d70f12 0x213c4e74de9827a 0x2e6a533ca670fd2 0xe5458a860f0d7a) (w 0x299c75a81890732 0x1bac0b681670132 0x2cac2728afd01ba 0x19646f48a35110e))))))) (q (q (q (q (q (q (w 0x14d4057861d142e 0x15b422c85690a76 0x4f401886d70f12 0x13a47578f2a942f) (w 0x3ac450b4a67806e 0x4f46418a17827a 0x221c33d8c0c9737 0x320e51a89b5058a)) (q (w 0x285c2be86591736 0x1b3403c8e60942f 0x11543a987511572 0xf346b1831d0642) (w 0x23d43658b57073a 0x257c4a088e11122 0x1c5c29b853908b2 0x1b045a089930ef2))) (q (q (w 0x30225abc4f31312 0x14dc29c88e11122 0x2e6e4a688f51682 0xc43518b5714cd) (w 0x4f43518b9b09da 0x285e50b86a9142e 0x297c5a987e91035 0x116436b87db0e7a)) (q (w 0x2c5252fc4f31326 0x113c1c78397085a 0xbc46a44a679742 0x25d40658e4d08b2) (w 0x14e422c8e3114be 0x1f6c3bc85370a76 0x26245a089930e7a 0xdc27980af0dae)))) (q (q (q (w 0x1a324bac13d0cb2 0x198c67886cd0642 0x336c573837a94bf 0x3c1c18281cb061a) (w 0x116451e8afd01ca 0x28d436b89930e7a 0x196450b8975015e 0x11cc4e74ae7827a)) (q (w 0xc3444549cf872a 0x39478383050b02 0x13b479584e9093a 0x4f44ba8a3515ce) (w 0x2aa2445c0af0cb2 0x4f44458d650d42 0x229e4538a3492eb 0x229c01b84f312e9))) (q (q (w 0x4f432c8a171116 0xb8416e86be8cb3 0xe9447c488b858e 0x16b43e4859b089e) (w 0xfbc2fd89210c6e 0x8442b985c50bca 0x248c3ce87ad08b2 0x1a8c3f687eb1326)) (q (w 0x249c46889211256 0x1d4416b48a789e6 0x201c4c5859d08da 0x81c106808f1106) (w 0x19242fd84890bca 0x239c151888b0c9e 0x1e742798873123a 0x1fac3d687ed0f96))))) (q (q (q (q (w 0xb5e493857311a2 0xe741d28a6711f1 0xb5c18081b51342 0x248c41482cb064e) (w 0x32a43518b531d22 0x14d420f84591256 0x2d044c9873d0fb6 0x13cc49389210dae)) (q (w 0x229c018887518fa 0x9c216bc0af006e 0xc12445c2970396 0x444bac2bb064e) (w 0x2d4c11788291116 0x11644958ca90d46 0x1b5c4c9873d0fb6 0x3401b84f3123e))) (q (q (w 0xdc453803105ae 0x285e09e8659015e 0x1e8457e86eb1629 0x1e744c98459110e) (w 0x12bc05787ed0f96 0x15cc2f285fb1566 0x24ac35189230422 0x1fac3ce87cb0f5a)) (q (w 0x248448f80310fda 0x2612257c92711a2 0x25dc3d08b37139e 0x33640784aa98d46) (w 0x248c2b98aa91052 0x1e743e5892b0d46 0x1b5c3f6873d0fb6 0x249c490891f015e)))) (q (q (q (w 0x2a7c0a6882881e3 0x2d041868327184e 0x1e8415d84ed060a 0x248c44585731d22) (w 0x24ac65486a3045e 0x1f6c3ce87cb0f5a 0x239c36b87ed0fd6 0x34468892110e6)) (q (w 0x249c50b84af01e2 0x3c609e8659015e 0x3c409ec6a11255 0x53635980f18cb2) (w 0x257c7568add12a9 0x221c55944af929a 0x2d0429a85330cb3 0x1e841f784ae8f43))) (q (q (w 0x3c435787eb0f5a 0x2aca257c14d0062 0x13b427980371466 0x12be0a680f1095e) (w 0x1b1422984991585 0x1e8607283048933 0x27fc26d84a5006d 0x126422780a1073a)) (q (w 0x297a24cc4851286 0xa643a98d570466 0x12644848d4f08be 0x14cc2428c5b0976) (w 0x15cc47a88911282 0x1b5c3ed894d12aa 0x116429a89890ef2 0x297c3d84499883e)))))) (q (q (q (q (q (w 0x17a42d6823b0d0e 0x12641f78c3f0bc6 0x1f6c3d68459083e 0x1fac5a089930ae6) (w 0x23d44af89550dae 0x1abc4a0894d1122 0x3c40a684af0c3a 0x28e451a4499815e)) (q (w 0x53427980371466 0x3c4257849909da 0x53435280f0829b 0x50c078c0f10d56) (w 0x1ad40a6c0f11a56 0x3af422c8b008933 0x51447544af9326 0x126607884990a67))) (q (q (w 0x23c75e47b18d62 0xb5c6c48b570062 0x17c02c800d006e 0x1ec40788499015e) (w 0x250e3d88a6091d7 0x18ce4a1863312ed 0x1264057800d11d6 0x18cc01b48eb8afe)) (q (w 0x15fc00688eb09e6 0x15fe3d880af0932 0x27fc5a0813519dd 0x28d2319c0f10afe) (w 0x15fc3198f2b01c6 0x126435787b101e2 0xb5a2bfc6a70933 0x3c42bf814912d6)))) (q (q (q (w 0xb5c580897685af 0x5245a0899308b2 0x28d216bc57f01e2 0xb5e07882d7026e) (w 0xe642618b830311 0x72c4b8808f02d6 0x16402f81370956 0x31144bb8ab300c2)) (q (w 0xdc2768a351e56 0x2bc07882d709e6 0x1c3c01842d78afe 0x9e42fd80a90846) (w 0xf2431e86371a5e 0x215a319ca670f92 0x229c29d85371b4a 0x201a387c41f006e))) (q (q (w 0x37944ca87b19bda 0x1c3c0188ca9045e 0x1eb466e84590c66 0x1cf43c487db0ef2) (w 0x26243f58b411326 0x622319c0370dae 0x2a408c822f1b3e 0x2cac0b984e51952)) (q (w 0x34268830515fa 0x18cc09a80e301c2 0x126405782f1026a 0x38c79580cb001a) (w 0x5ce2bf80f105ae 0x5ca16bc97d0f21 0x1b120b9c4990d46 0x5ca2bfc06100b2))))) (q (q (q (q (w 0x33ba0b9c4990d4a 0x214a24cc9ff026e 0x1262319ccdd1dee 0xdc2798b410d42) (w 0x197c4d38e888933 0x126407080e30cba 0x5cc07880370afa 0xa8c3194499829a)) (q (w 0x4a46418b2b026e 0x1ce429d80310afa 0x4f424c80f10252 0x3a6a09ec14d02e6) (w 0x2b7c2578893156e 0x28d402f8c7d011e 0x5cc09e86a101e2 0x19ec182408f815e))) (q (q (w 0x3840718c0d027b 0x5cc0788499011e 0x1aa40b986ab0afa 0x5f43fa408f82e6) (w 0x2dac04740f182fe 0x50c0bc8f22829b 0x12660b78ba882e7 0x23c24c8b2d1469)) (q (w 0x5e43c94499829a 0x18ce2b98d8c895f 0x4d40b580971cc5 0x23c0a6816f1e2e) (w 0x284c2ad408f8932 0x5344b98d76829b 0x22b43dd87ef13ee 0x1a844b0414d811e)))) (q (q (q (w 0x1eec790808f029a 0x23c3dd8a39011e 0x12661868740829b 0x98c4b086a30ed5) (w 0x2ac22adc8ad04fe 0x216429d812d0e72 0x237c2ad88130306 0x2dac36087171e26)) (q (w 0x5b403c81671252 0x53459c808f029a 0x11141e78b468ab7 0x1d9c29b8d091792) (w 0x22344c48b9f1326 0x23c4a580cb127a 0x25c483881308c6 0x5b403c855b147a))) (q (q (w 0x2dac0478929029a 0x3a0a0a6c08f0e5e 0x2f1c1a2455b8926 0x19ee3a1873506ee) (w 0x306a360c1fb0541 0x3c0a36bc1d5014e 0x1c3e13a827703f6 0x1cbe582852f02d9)) (q (w 0xc1a39ac0091961 0x32fc32d85a91a1e 0x196e52a8e12860f 0x332a39cc1451425) (w 0x3ec0ae47418152 0x20f42c78c3e8f27 0x163c2c88636907b 0x22b604f8c06914f))))))))) (q (q (q (q (q (q (q (q (w 0x327a313c6271c95 0x17fc4cd48eb9d9a 0x1b942158b4c9287 0x25ae153871a8857) (w 0x175a4b9c0070829 0x2e824bec1950342 0x170c62849958d62 0x169c0f98d30942f)) (q (w 0x1afa52fcdc30b86 0x50c3c74aa996ce 0x88c6014ab1827e 0x2b7620a84569567) (w 0x2eea56fc9370735 0x31644954ae78706 0x24aa596c9551212 0x18ec57a4b399db2))) (q (q (w 0x354c31d4b5784f2 0x2e6e25f84e49707 0x29143908c170881 0x15aa5d4c22907ee) (w 0x2ea43c4822902fe 0x255429a88151a9e 0x27fa5d4c92b1212 0x60c7698c6f181a)) (q (w 0x1a842a786a91752 0x2eee0bf88029753 0x2032603c17f100d 0x4dc0b34c0982fe) (w 0x110c4eb8c58982f 0x8a41fb8a450e42 0x2916350890893af 0x20e2628c17d1061)))) (q (q (q (w 0xc8418f89610a1a 0x2cb419f85e713ea 0x1d1439087ab06f6 0x1e443c4835706aa) (w 0x25542768569145a 0x27fa3d5c2291122 0x3b4c6478c6f951a 0x5fc0be88151072)) (q (w 0x24ac1fb87ab02de 0x10dc13c8a4512aa 0x153c35485350c3a 0x13142a58431082e) (w 0x2d02218c6a11752 0x1f423d5c22909da 0x3b4c6478a45951a 0x275c0a8816c9907))) (q (q (w 0x1f842b380790f12 0x24ac4ad83f708c2 0x14d4218890912aa 0x2ea42a784ed0d52) (w 0x219a0a8c2290d42 0x10c67388c8f026a 0x153e0bf87ff02ce 0x1ab4350815111c1)) (q (w 0x8a40df8a0482a3 0x275e2e78c648fc3 0x3b32502c3e71645 0x11844924b23951a) (w 0x154c4234ba991f2 0xd645494c9f91f2 0x32c614c82749527 0x1002102c2990409))))) (q (q (q (q (w 0x5d44034401871e 0x33c60bc884a99b7 0x2152687c28106e9 0x12e41bd4d2b82f2) (w 0x202c0df87fc9a63 0x355e0d38eb69a93 0xec25f9c1d917e5 0x4e43f443b18e8e)) (q (w 0x88e11181969acb 0x230a576c4bf15d9 0x1fb26bbc947037e 0x8a45dc47ed8452) (w 0x36960bc88529773 0x264611489911d45 0x5b25a1c2291685 0x18da6f4c1671dd6))) (q (q (w 0x2bb46864ded8b9e 0x136a0a8c15109ca 0x8a42b644db8452 0x15a611485688adb) (w 0x14924e4c2291391 0x8a429145258452 0x15ae114856a8a47 0x137a2b3c2290acd)) (q (w 0x8a427044df8452 0x137611484dc89c3 0x274a294c2290a51 0x8a422149d38452) (w 0x111611484448887 0x2d02223c229088d 0x8a45164aed8452 0x15461148550945b)))) (q (q (q (w 0x26723e1c2290f85 0x8a43f5499d8452 0x262611489888fd7 0x30023f7c2290fdd) (w 0x8a44c74b418452 0x2f261148bc8931f 0x2eaa5fdc22917f5 0x8a42014bab8452)) (q (w 0x33611480cc8807 0xeba018c2290061 0x8a44c943af8452 0x268611489a09327) (w 0x1f72600c22918b5 0x8a45b647dd8452 0x316e1148d1896db 0x26925cfc229173d))) (q (q (w 0x8a467049a58452 0x27e611489f899c3 0x380254ac2291529 0x8a42e24d198452) (w 0x29761148a5c8b8b 0x97250ac2291429 0x8a472b425d8452 0x1f9611487e49bdf)) (q (w 0x397a211c2290845 0x8a44c34e018452 0x2b161148ac4930f 0x3b6a5eac22917a9) (w 0x8a410b4e0b8452 0x38b61148ede842f 0x3a82684c2291a11 0x8a44c54e318452)))))) (q (q (q (q (q (w 0x1e36114878c9317 0x37aa047c229011d 0x8a415a4deb8452 0x2be11480ae856b) (w 0x165a721c2291c85 0x8a44d845978452 0xb3611482cc9363 0x1fea0a6c2290299)) (q (w 0x340c70185c30c1e 0x1f404084908453 0xfdc3fc844708ba 0x9cc018407d874a) (w 0x117603c80830103 0xc22248c77909bd 0x393e22a87fb805a 0x34545b980070f8d))) (q (q (w 0x395e01481e08f8f 0x9ca72ec0791379 0x244a70bc2711c2e 0x22e22acc3f70ab2) (w 0x2f2e490890b1796 0x2e2472a82e71b39 0x13ec27f87529cbf 0x39be17383349cc3)) (q (w 0x27e273bc39d0889 0x15b24fcc3f70422 0x33240184e8393e6 0x76c1e08da89d13) (w 0x15ac212862a9b53 0x3a7623387890f7a 0x3a8622d85390ad5 0x15b2602cc050ba5)))) (q (q (q (w 0x348c7014ea393e2 0x7a41304d238652 0x3ac63078a969d5f 0x2e22759c60f1919) (w 0x93c5a74eb78cde 0x221c57e424f974e 0x3a0c53f4ebd8012 0x3b6609c87089d07)) (q (w 0x2a5a76dc6091a05 0x8444b14edf8536 0x35d60f88d749dd7 0x394a778ceaf1be9) (w 0xc22729c7450e2e 0x13a434f83df1722 0x1e1a779c50d065e 0x323c77ac167026a))) (q (q (w 0xd541ba4e719ce2 0x83c364819f061e 0x98c0db81bd0412 0x3bde3a2871704ca) (w 0x3c06048808d0f0d 0x159c781cde70f11 0x5fc73888109e13 0x5f441a817910ae)) (q (w 0x13cc7844e7182de 0x55c4b781269e13 0x113e2278904824f 0x2b62706ce0d06e9) (w 0x81c1a84ad9801a 0x3c5e2fd86be9e17 0x19e033813702ad 0x111278dc211131d))))) (q (q (q (q (w 0x3c76230856d148e 0x2caa166c1790599 0x36840b0486990d2 0x3c960ea822482c3) (w 0x2eba794c32d0609 0x75c2d54f2d84de 0x34d60ec8d349e5f 0xc22798c34f02d9)) (q (w 0x2d0a0b0c13f02c2 0x1de43654f33891e 0x3cde24785289e6b 0x361279cc2650061) (w 0x34fc6c2c00f0016 0x11240548c1a9a7f 0x296c353822e9e77 0x183c12386be9e7b))) (q (q (w 0xe6c5d38b8e9e7f 0x2f425c7cd3d1586 0x2d3c31e860d0b9a 0x1f1a5e8c77f0c76) (w 0x18c434886bf0d46 0x1f1e5e885cd0b86 0x39964918e131cc9 0x31ca7a0ce13068a)) (q (w 0x2e8462687df12e6 0x1afc34789d892e7 0x3d0e13f881298e7 0x12a27a2c6b70d2d) (w 0x3d1e3378d0d9a1a 0x18f27a4c2850d99 0x2fb43254f4b8b9a 0x2df4633857897db)))) (q (q (q (w 0x2a62633c5cf1492 0x183c68b8f4d8cde 0x15e42a289009e9f 0x1c3435386a3119a) (w 0xa4c44d8a7f0e7a 0x340c4018bbb04f2 0x3adc6de860f1532 0x19a43388c670b86)) (q (w 0x151672a830d1712 0x2c30680e910f5 0x2e9c6cb8011001e 0x19c42a28ac3049e) (w 0x2e2475b8c670b26 0x226e7a286368a8b 0x1eb42cd87f30bc5 0x15cc3f687eb0f3a))) (q (q (w 0x36e449786a1152e 0x16b42fd860f0c0a 0x36da3f9c89b0b9e 0xcbc1bd8db782fa) (w 0x6fc5048d7b061a 0x1fb439e879d0b3a 0x442d68bc11bce 0x2a5c2b9800b001e)) (q (w 0xe746154a098d42 0x16b43f6879d0b36 0x28243508a970ae6 0x44351800b0fa2) (w 0x187445385cf001e 0x9e444d85cf125e 0x1afa504c7f30c76 0x10241cd866f1736))))))) (q (q (q (q (q (q (w 0x68c04f845300ba 0x17343f98a091d66 0x1f1a5e0c8a71136 0x1a94184888709ca) (w 0x389a443c63b16ca 0x139406f811f02de 0x173c18683350f8e 0x3d16352863b04f2)) (q (w 0x139422680e302d9 0x2854458444d89d2 0x1f226f1cde311ae 0xe6c21c8455089a) (w 0x3d1434d866f0d72 0x173c01e824d114e 0x281c6f180790b9a 0x2f0444380310fde))) (q (q (w 0x1a8c44d829b0526 0x18ec13c8a091d66 0x2312226c6a70fe6 0x167c2cd81bf0ae6) (w 0x22fc62d882e8d73 0x6fc35c88c0910f 0x60444386b98b3e 0xe74551816d0292)) (q (w 0x378c03c86a508aa 0x1fb43f7879d140e 0x226c2d680310d4e 0x18ec351829304f2) (w 0x1a842268009000e 0xc123f9c7f31412 0x1c6475986a50f8e 0x2f0435382c69783)))) (q (q (q (w 0x1a8422680090fe6 0x1492226c89b1412 0x2c0450947f3891e 0x133c24e81a51413) (w 0xb9435286bb17a2 0x1734306839b0c62 0x1134338869b114e 0x1e7435c42e59136)) (q (w 0x11543f68887073a 0x3cec14f80310132 0xb9431d86a304f2 0x16b43e3871903c2) (w 0xca471b81ad0b9e 0x19c434d82e30d4a 0x1a84353889b089a 0x19bc55442e58a8a))) (q (q (w 0x113623b8ac30a8e 0x383a267c5931c69 0x373c5cf46b986a6 0x5fc6f547c78a8e) (w 0x221e008800b0026 0xd4c05b816f1c1d 0x2f0604f816a9137 0x2a8c5e081a3110d)) (q (w 0xcd444d86b902de 0x1d235cc30d05c6 0xcc407840759782 0x14d40b780750f8e) (w 0x2aa42268535173e 0x1a6c59e86350d72 0x95c2678b670d2e 0x11cc23b847b08b2))))) (q (q (q (q (w 0x1d635383e70d46 0x313c6a580071505 0x133c34b863504ea 0x1a8c03a80310152) (w 0x345c66940758d4a 0x2b72226c0a9158e 0x1ae663c802d000e 0x28d23e3c0091889)) (q (w 0x298420a86c514ca 0x221e34b86b90f8e 0x21e45978d170311 0x221c05288690f36) (w 0x11dc23d8ac3089a 0x1a9435186a708e6 0x2d9c4eb83e70d42 0xcbc19486970c6a))) (q (q (w 0xb9426780750d36 0x4b453e40758a8a 0x113627288f685cb 0x2a4a23bc485091e) (w 0x1a9c434c8cd1bce 0x345c412884702e2 0x1a6c2e6830d065e 0x3a646de860f0d2e)) (q (w 0x11dc600488793ae 0x1a9448088f90ae6 0x197c33489050d46 0x151403a88ff110e) (w 0x39f4242844c88ef 0x15cc3f687cb0c9e 0x240447c8905055e 0x1a8c35286a1119a)))) (q (q (q (w 0x11dc45a88ff0d4e 0x1ef2226c54500ea 0x20922a2c62d1bce 0xf6c2d248878646) (w 0xe8c2cd489b970a 0x389c539868494c3 0x1e043f546858fde 0x2a4e55287ea94fb)) (q (w 0xabc3e14add8c9e 0x2d9e1108e04967b 0x26225c2c77909c1 0xa047134bc18ef2) (w 0x15662ac8442989f 0x1fba450c8a10fd5 0x11ec31d4cd393ee 0x373e13f8e189a97))) (q (q (w 0x26fa593cb270fdd 0x171c31e4de38e7a 0x55e07681569c0b 0x1a7a6bfc2e31afd) (w 0x1fba71ac6971cde 0x395c1384e6f8f5e 0x10141da4e5784e6 0xed623c845308aa)) (q (w 0x15b2759c46f0ad5 0x271c0204f3b88c2 0x2f7e0f78bde8083 0x2a4540858104e9) (w 0x3d161798e2a8b03 0x18dc13c85ad1301 0xfdc59349818c76 0xd8c1b08ac6964f)))))) (q (q (q (q (q (w 0x3d4e1fb85289ea3 0x22d44608f55891e 0x5bc70c4f579172 0xffe20c83fe9eb3) (w 0x3d6e27784f10ea5 0x2d4a7aeccd30ff1 0x176a7afc73d0fb6 0x3d8627a856d143a)) (q (w 0x3d8e09683590fc9 0x5d47b2c3591c31 0xe9424889889ecf 0x3da608881668923) (w 0x3dae234846d144d 0x3db62bb81c10b41 0x366473c82e30609 0xc1273cc1cb126e))) (q (q (w 0x1d141bb830d0696 0xd8c69583531c4a 0xbfc78a4e799cf2 0x39e40ea821d06a2) (w 0xd44137816c9e2b 0x72c49b8f151b32 0x39e60ea8ab11cf2 0x28c3874f158612)) (q (w 0x24dc78a82b91cf2 0xc2c51d82c10f1e 0x39bc2f4470f9cf2 0x39e618a88de9cdf) (w 0x29a60d3860f14d1 0x321278ac2af131d 0x1b4c6d94c85852e 0x3d827b7c10509be)))) (q (q (q (w 0x234441088dd020a 0xe0c2f188ec9ec3 0x181c5c74f7186fe 0x3dce6f58810971f) (w 0x23744a8821114b9 0x25742888e549eeb 0xc341898315106a 0x61c01d4f779276)) (q (w 0x4841f58b068077 0x283c484411d823a 0x10de4b7843687d7 0x9da507c29310f1) (w 0x5f44c9434d869a 0x23fc55688f6960f 0x3de647c89051202 0x248a7bdc4f50fe9))) (q (q (w 0x123c49388af915e 0x38b447c4f7d8c96 0x3dfe26084aa9c5b 0x1a6a7c0c28112b5) (w 0x34da7bfcca11efe 0x348269bca6b065e 0xcd27c1cebf08c2 0x19ac5d98e030a1e)) (q (w 0xcd60d381ad1532 0x35d254cc4650889 0xca46ef4f8587aa 0x3e1e1198abe9bbf) (w 0x39542638a6f0a29 0x41426f4f899c06 0x2a40b544df89ea 0x3e3658583089f17))))) (q (q (q (q (w 0x2c022bfc0070afd 0x38ca580cad9017e 0x11527c7cac70396 0x2e2a7c8c4570852) (w 0x2bfa4d9cb911366 0x115257fc1df1d72 0x168c5c84b8b8136 0xef425384ea9f27)) (q (w 0x3e5e27985689f2b 0xc227ccc5cf0c79 0x1d27cdc1d1065a 0x3a3203ac43b189a) (w 0x50c7914f9d8502 0x3c4e0048f129e47 0x330a7cfc1350e11 0x60c0334cc38012))) (q (q (w 0x10de6b0843680cf 0x2c5230cc8a70c31 0x1745b94b15914e 0x2cbe0048b2e80bb) (w 0x139210cc18f0431 0x161c5ef4fa181ca 0x35b60548d6c97bf 0x156a639c60d18e5)) (q (w 0xc1c5ac455b8702 0x3bae11d8eea860f 0x23a7a3c68f1e8d 0x6b4114408f8cfa) (w 0x5860b08ec48453 0xc1a37fc3290dfd 0x19a47a34307877a 0x382e33e8e0a8cd3)))) (q (q (q (w 0x340c5a7833515c5 0x2b8e5128030866b 0x9ec5ef4f4784f2 0x2dc623c8b709f47) (w 0x2af41de89ad09d1 0x7ac22949ad9596 0x194427141eb92e2 0x111476e890a89c7)) (q (w 0xf7c7c945598ab2 0x25c6041880e8ca3 0x264a76ec65319f5 0x10a42084f939d3e) (w 0x10a66a789928823 0x22845528f7d14a5 0x134474f856c94a7 0x20e418c88c89efb))) (q (q (w 0xc8c46f431992c2 0x7cc6ab4fa59042 0x88472b4d5783ba 0x3e9e6268c648443) (w 0x24aa5bdc1f316f5 0x256c1f58d1d9a3a 0xa3434243eb9212 0x39e673c88b09f53)) (q (w 0x3eae461831512b1 0x3eb64838e4312b1 0x20944838e950e7d 0x238274ac8ff1206) (w 0x220c5ef4faf94aa 0x283e14b8a0e9f63 0x2f827d9c3a509b5 0xc7c1bd4fb58306)))))))) (q (q (q (q (q (q (q (w 0x1d443a9819f0a9a 0x1d1c3d14fb78a06 0x5ec4c947a3875e 0x3a4e749890282f7) (w 0x1d66262896f0eb1 0x137445f8105105d 0x118446d4fb99f66 0x3e6614b8f989f77)) (q (w 0x48a6f6c6071bd9 0x2bcc70c43ed87da 0x12c11a82189f7b 0x3aa10cc3450686) (w 0x76413b40eb87a6 0x8d65e085da83b3 0x18623c5c78b0d7d 0x197230cc6370d76))) (q (q (w 0x303416289b50d26 0x129c7ca857d027a 0x132a09ecc0d058a 0x2b42253c5c30eb2) (w 0x26bc4de44cb93f6 0x2b344a9457d8b5e 0x1a9c46c465d9182 0x26be35388dc8d27)) (q (w 0x110a4fdc99f0fdd 0x15cc5bc4acd87ee 0x3efe1ac88469f2b 0x3d9a7e0c2111201) (w 0x8443f24fc384fe 0x3f1e20b838c9f8b 0x20a27e4c3131051 0xa0e48589290506)))) (q (q (q (w 0x3f2e1bb8dd71f55 0x251a7e6c46515b5 0x255c492894f155a 0xa043154aad922a) (w 0x3bbe777859a9f9f 0x338a7e8c17f1025 0x14ec3d84ce38012 0x1ec657689931aa2)) (q (w 0x354642c81831025 0x1b1a629c64118a5 0xc3c18888a9055a 0x83c04287e0855b) (w 0x37660838dd89fa7 0x106620c84210bc5 0x16760f881e90b39 0x178e6818433169d))) (q (q (w 0x3d2a5c7c395171d 0x18b27a5c39b1586 0xf661eb83d9136e 0x26de24d850709c9) (w 0x5f47eac179102d 0x23642b988d69faf 0x33ce67988c09fb3 0x38227edc4f31325)) (q (w 0x8444dd4e098152 0x12c1d487489fbb 0xf3424a848b1b1a 0x15cc62c84470832) (w 0x27dc1fb8acd17e2 0x26243c187ef0f5e 0x340c0f98dc28753 0x5e451641f389ee))))) (q (q (q (q (w 0x80e1018d068e93 0x9d2683c32f0611 0x118c0bd4d679ace 0x3f7e0b78aa282f7) (w 0xce2792c0a71e49 0xc2401a81ff0572 0x36a20ffc02f0616 0xf945d04da98d5a)) (q (w 0x3f862e9838f076e 0x328c7f1c6b10829 0x328e003838f076e 0x2dbc31d86110829) (w 0x3df44024611800e 0x11644c48deb13e2 0x37fe6ff80309fcb 0x2c71486111fca))) (q (q (w 0x175419783290d62 0xc342c786b31946 0x328e6d48fdf0402 0x1acc65186b11fc1) (w 0x328e3538da90402 0x3e6c18486b11365 0xf944ca49b3800e 0x26cc2e8838f076e)) (q (w 0xb47c886b8876f 0xc243588dad03aa 0x24e46ca890c87cb 0x17462c58585123a) (w 0x34bc2ea81f90611 0x1c6d483b707ca 0x328c6d686b31946 0xf9679b892a876f)))) (q (q (q (w 0x389a1dbc6b1076d 0x1ae61868af51fbe 0x302c13a821d0d81 0x1ae401880a703aa) (w 0x1b0652987ea8d73 0x29c79287fb1505 0x243635c86b3000e 0x11644d8869912c1)) (q (w 0xf944a683ef1f1a 0x197c3538af90252 0x1ae41db89c70d82 0x2ab44c4878315e6) (w 0x36a448687eb154a 0x1ab44cb86ad0d66 0x1ae635886b915ee 0x3f7c486c4591325))) (q (q (w 0x216409c8af8932b 0x2e7c27989290a76 0x1acc7ef8459132a 0x24644e88aa2932b) (w 0x1acc4c489f1132a 0xcbc7f2499588b2 0x360c353881d061a 0xedc3568fdf132a)) (q (w 0x18dc2168fe2932b 0x1c018899516de 0xede35c83b70d66 0x29c0ea834d0615) (w 0x2bcc713434d876e 0x11647ef8e10876f 0x8f425d8efe8d73 0x1a2c4ab88ef110a)))))) (q (q (q (q (q (w 0x1a3439f8bff1c4e 0x1f6c71287450646 0x264c576841f1bce 0x14ec7da88588e7f) (w 0xd3439f892911df 0x1bca39fc6b315da 0x34042cb846b0ea2 0x208c4198537130e)) (q (w 0x1cfc41488371032 0x1ef44c98aed083e 0x1fac55285d11bce 0x1bce68d8fdf0d66) (w 0x251c41783230b2d 0x3f7c68d86f31296 0x11c2379c6ad0062 0x2bb41d1841f0a6e))) (q (q (w 0x3f7c68d86cb1326 0x208c41a89890ef2 0x20a4413882b105e 0x1acc1a680ad0876) (w 0x379c7af43a38c3a 0xe8e1d18fdf1a36 0xe8c49488ef15d9 0x1ae43798fdf1a36)) (q (w 0x323c35686b3069a 0x76c0ff43a3869a 0xd341d183c1012a 0x389c1868d7c83ff) (w 0x9e400380091fbe 0x7fc1d1c1d504ea 0xc020ffc34d012a 0xc067428d99064e)))) (q (q (q (w 0x11c604a847908a9 0x1ae667e866f19f5 0x11ec3588e3b0c21 0xae423886b90de7) (w 0xc2418287fb1b46 0x7fc1a686b31b42 0x26fc3588aac8573 0x2a9471287450546)) (q (w 0x1bcc01882c30fd6 0xc341a68fdf0d66 0x3e6c15c83290016 0x182430842c383fe) (w 0x11c623d829b1a96 0x1ea471581b50615 0x253c16785730d9a 0x1fbc4cf8e0f155a))) (q (q (w 0x1fac55285d104fa 0xa044428957128e 0x11c435686b11c4e 0xca400582330586) (w 0x19f435982b9061a 0x7fc7ef80311f36 0x1ab46d342b9869a 0xae66d482b88587)) (q (w 0xe8c15c8d3703fd 0x2a0ffc34d012a 0x1c0ff8c931a6e 0x35f215cc0a703aa) (w 0x1c00482b903f6 0xae605381d504ea 0xae419480091af9 0x13341cd42b9800e))))) (q (q (q (q (w 0x14440918daf0d36 0xcbc57f8f911a6e 0x7440ed80290572 0x966838025005a) (w 0xa0446d8fb51389 0xc41db8e0f1c4e 0x1ffc04a8e4e83a3 0x3b0c4c989c908b2)) (q (w 0x27c401288db1042 0x34921a6c1ff1312 0x11644c98e9f0d46 0x4a422a82a31e36) (w 0x29457c87fb060a 0xd3401282b90062 0xd3418681d0869b 0x326a0e8c1ff0572))) (q (q (w 0x1aac653434d8b86 0xc1c39a43a39932 0x2c1a183c1db1862 0xc1c01288331d7e) (w 0x1b42238c34d0746 0x326c2d68ec9061a 0xae401882811fbe 0xc1e1a683a3060e)) (q (w 0xc1c1a6c4591971 0xc1c1a68470860f 0xd360048d44860f 0xe8e5b7853115f1) (w 0x1aa40058e290c21 0x1f1c1868329065a 0x29422a802d0ff6 0xe8c7ef81ff114e)))) (q (q (q (w 0x2c05288a28017 0xc3416b400b914e 0x29ac6b08fdf0ada 0x116438c84ed189a) (w 0x3a7a16bc00b08e6 0x264c21d84ed08ee 0x116416b80251fbe 0x294538400b8016)) (q (w 0x74438c83bf0016 0x2c7c56f40258016 0x389c4c9828108b2 0x32dc39a84ed0a12) (w 0x2540058719077e 0xb5e00581d1004a 0x3a8a1d1c00b03a1 0x26fc228874308b2))) (q (q (w 0x1c1cb8937082a 0x13b425186a916e2 0xe8c38c8b17196e 0x94005830d05ae) (w 0xc2476e8304804b 0x7440058307162e 0x7fc3fd8aee83a3 0x2c01281d10012)) (q (w 0xbc05e8454804b 0xae438c83bf14e2 0x2c05381d504ea 0x2c01280308017) (w 0x2b0c533400b9fbe 0x29e00386d6804b 0x2aca05ec2810f19 0x9c2050c0070142))))))) (q (q (q (q (q (w 0x7460ea821d0526 0x264a15cc1a91625 0x175a16bc2810d0a 0x85a100c5a70402) (w 0x27cc79d430789e6 0x394c71243a3937e 0x11c604c89aa88a3 0x128e09b81350f75)) (q (w 0xe6c1ed84e317ed 0x29241cd8c371762 0x178c6268bb31712 0x13da1edc5c31ac2) (w 0xe6a271cd9b1b2e 0x143427245319f22 0x1a1609b8a128c23 0x26b235cc28d1029))) (q (q (w 0x2b9429846d195ca 0x3cc46234531877a 0x75c7978baf0056 0x1bce16d8e848daf) (w 0x1bca39fc0a31835 0x9a46be830b16f6 0x1d863b089ca8de7 0x1e3612382511c2d)) (q (w 0x63c0c98d8d1101 0x209e3cf80368ff7 0xda453cc871385 0x257466a89a1074a) (w 0xc344d389b501ca 0x2744a587bb1c1e 0x9cc0da81d703aa 0xcfc4a9867504e2)))) (q (q (q (w 0x9e4512890711be 0x1112072c76b040e 0x67c364802108c6 0x24f4479888d061e) (w 0xbf40f680cf118e 0x9c422e81b505ee 0x231c13c8a25120e 0x1fbc4fb8e250e4a)) (q (w 0x9e47ac8ba488bb 0xcfc09488130e26 0x386233ac76b11be 0x2dac072471382fe) (w 0x81c33a871308ba 0x254c106876b042a 0x237c19f83410252 0xcfe0a1878681cb))) (q (q (w 0x1e1a22eced31de9 0x5a233ac0a3013a 0x28a47808c8f067e 0x23be5208786867f) (w 0x3ec24cacb970bcd 0x8f425d83d508b6 0x26744c5899305b2 0x222470788a51c4e)) (q (w 0x1404191817d11e2 0x1a944af49b3906a 0x37c47588d4a938f 0x272e351895e9393) (w 0x1d44730845f1325 0x9f41aa8ab90d9a 0x5f462d8e0f04f6 0x2644ca49d18626))))) (q (q (q (w 0x254410887ef0f5e 0x11ec6a5877f0bf6 0x22ac1898c4f12ae 0x265413c8c5a932b) (w 0x265c46e89d1120a 0x222429b853912be 0x5f4455893911e2 0x6fc16782f6932b)) (q (w 0x2d3c3a989490d9a 0x116c13c827b04fa 0x13ec27f86cf08b2 0x2e7c62d8e0f12ba) (w 0x22244d98aed0fda 0x313c4ab893911e2 0x20d40be88ab0626 0x13b4226895e93a3))) (q (w 0x255c4528aed12ba 0x5f44558313189e 0x20d4493899513a2 0x315c54b48a5938e) (w 0x2d4c4ae85c3049e 0x1d143f6897f12be 0x272c2bc8e2516c2 0x99582fa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,136903090692231),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(18,5030634339535196795101708847538374),(24,1425454),(25,24846642993039092099235815724867576661325478240270),(27,14362820694),(29,7969898749689559416977),(32,14362787926),(38,1085497268072161446),(43,1121523315305160857),(46,8486466158589753491595),(51,990878239617589387),(58,76473745654666871608828108),(62,454635022720153215127120197213664087130129),(64,96768432914478),(71,126456119214201),(80,8486434621845811880075),(83,8634008573885799587975),(87,1117024664419754118),(91,7969934784534362136723),(94,4169432583403485913120),(102,7159938205905548295119050396401693),(106,14362001441),(109,16644530296),(114,9150639005135377096731),(116,1121523315976560841),(117,25942769225122153660669548427196984680334556897306),(120,10201727009),(126,549957784193497929607120731413282958934050),(128,11843327642267988451354),(129,100067437764751),(136,819741454247182390),(138,61479228978961233119319965065135325250),(142,68916926097749932372074644),(147,37887237359087562859652910133361606792),(158,8966171580347039801491),(166,1117019163707261062),(167,130872714015405558066536474),(168,69521389070625237620080840),(171,66496823744058005826723980),(176,968376736571383963),(177,87971266175111),(185,102814740168737),(187,70729023428980979902242951),(189,48383813427217),(197,80273610948643),(200,203417369329699),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,111234457600773039487164461),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194621209362531),(226,10846928735012546469894),(227,10847144907794660253702),(228,747804643539490373091471999016),(232,8892172917275381571719),(236,1040427732599685255),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,1035927981531652230),(245,8744783628215493673102),(249,75264524664630714949877934),(255,963884132261617799),(256,9150666051479267647654),(257,128102769434758),(258,1085494517279613073),(267,544997684231733304),(268,52174349017582079009859655311515041832),(269,10994736881380184383498),(272,71032878224385271357874344),(273,842269349062525062),(274,1058448728514674830),(276,75264561580636857687212205),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(280,1053944579064422538),(282,517963990832963606),(284,117112015798416),(287,1116995522328051832),(290,1053939631262097546),(295,1121528813870252205),(296,1121528813870096557),(302,3288653839),(309,584378731421040985658298343599),(321,113648177610738079072419930),(327,2271877479334687806636249575604240),(330,824254950418817166),(342,7870322672225898957079418149060642),(346,846824135369716858559388114966),(347,12415631392),(348,131953543487632),(353,1859771),(355,1089973376486105234),(356,1089973376620322962),(358,34155844162791870029905949),(362,1080952430986657816),(363,544997682687893536),(370,94904624852840719457837085),(374,1163291),(384,4624852434522160758367318917300377),(387,544997684231725112),(396,13873086586887337082996),(409,1135044007711572121),(410,5111783787710920992413176068178065),(415,8929066392776940331122),(422,1089973376687399047),(423,842269348727054478),(431,247606446115881701997610811420),(452,156547503123609431374476603121202731696160),(454,14794739153262386675778),(465,4169360520860035047456),(468,19109822912281631034617071769791774734),(470,247614002861602096447494873094),(471,846849518089030855946956030024),(472,14352026303791855362054),(473,221199),(474,69823878784447326914224270),(475,1080959577744670752),(476,136904701567177),(481,1072111691360620170398830813226),(492,279801350429790208583092281358),(493,9187573055923462791344),(496,1085481323139809415),(498,104581381537526519750541338),(499,16711983320),(501,100954604177827253762768910),(502,8597155626381430956180),(508,2028466291749516073564784185065478),(511,12175256457150223441930),(512,121510666248348),(513,454634856505781752285016908601761049657410),(517,1058466322915647623),(520,1053962173599563979),(524,1630361895557537869),(529,3959816221),(532,1135020365459423264),(533,70730683838633239379574991),(536,6862895945783870365754),(539,132505983983792),(543,64640729236572871077548868048787881999),(544,12322906976431257542726),(545,1504246261309063182),(546,1504246261309030414),(547,1504245711217672206),(548,7933036814229268979851),(550,1139547611097399374),(551,8929160991461878939726),(552,824185123242246158),(558,8928944793937196925042),(568,1040456872678252689),(570,579421832554398342737652990090),(571,9335174030109896532046),(572,1026937277300465809),(577,8855432564711244300430),(584,463919145969901590),(587,12470404365078758055954),(588,100617259786279),(593,1116979029653635192),(595,623997044361412295409798979784),(599,702641815480746017),(603,113652751966364216383176756),(604,136351656902713),(613,12802558334100885135386),(615,9335174032310597722319),(621,1540279456911474758),(622,1540279456911474710),(623,1540278906014588953),(624,1540278906820018198),(625,75264524642111064458494120),(635,1121528813870399654),(641,2434136767347830231678982132613144),(645,1121523315976626377),(648,1121521666105114777),(649,136354006221005),(657,1558296054712647754),(658,1558296054712647706),(659,57491443542417847953778846112267059206),(660,1558295504352788506),(661,133055739748507),(664,69823399137573463825432678),(665,120408805433478),(671,15052993575241854238749),(672,247616118703174372530829410332),(674,62129386946608),(675,1139536064882999453),(678,15089945614031377539106),(679,6862909457682263392289),(680,1585329197147226129),(681,1558295504352665629),(682,106394770402106483938091040),(683,1585333595462557769),(684,827014676889565655717609332750),(685,2332724718724998253256490438705158),(686,34760565381070958293868591),(691,193520221225040),(692,193520221224992),(693,193520221159456),(694,193519952724000),(695,1261583),(698,194620672491619),(699,194621209395299),(700,16242262243),(702,299615645461887276137289482254),(703,1035945575932190859),(704,614088990243160709035369816202),(715,544997683224838176),(718,1612345298024603689),(734,13282160193960348811304),(735,13282196222757367775272),(736,13282196226605859799080),(738,517972787932512298),(741,1121523315976298665),(744,1666464917665529957),(745,1080992019110232232),(746,1117020816129196200),(747,9150666051479267508390),(749,12618090910408166268950),(753,1121528813870227632),(768,32947139713123221101887532),(769,1639371844329504812),(776,136903627784345),(777,4243215057748501389391),(778,1135039063399415980),(779,487304290122605574901487157182466651111458),(780,1085496168627806416),(781,72846267097939447437975686),(787,127008761110697),(791,87971467518094),(793,109412029908202684592807978),(801,132506990485703),(808,131957033328807),(809,134704335896755),(810,13892796561),(812,73148498539320759702372486),(813,94909974701381909530165295),(814,96723216208173269390852128),(818,1675403390463148084),(819,1675405039931916340),(820,5132066197918740406717715165331656),(825,1121515068766748853),(826,1089967326890156146),(827,1117027414004367540),(828,1135041812513849524),(829,15791237118816493502490),(834,13892821131),(841,139103925256250),(860,138548129701937),(864,599233709661055631262449590322),(865,14351864145614343323654),(866,8486466158039661658246),(867,14315123789751604543522),(868,14942159955973048975366),(869,12618090910408166268998),(870,15089887040847405711394),(871,3449143),(872,571996610391708742179544744038),(873,2810167),(874,3547451),(875,73148535500378296238399663),(876,1585329197416046624),(878,3318031),(879,3350799),(880,3514641),(881,3547409),(882,1040449725382910154),(883,3186967),(884,2028404386284037923462673126735878),(885,9335137988668561154249),(886,3186971),(888,3514653),(889,68915524023598193442963594),(890,14499591230488700059682),(891,75264192600716640590872729),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,76473745650164369345388712),(896,3186983),(898,3350823),(899,2150183023526277184971203076702218),(900,10537353361),(902,3383599),(903,1080966727188471920),(904,14698332214),(905,4026925073),(906,109411771653779054783848495),(907,3547439),(908,118761685901447),(909,1396182408629731366),(910,1139547609419415733),(911,3383607),(912,3383643),(914,3547447),(915,614054529363309102598229131288),(917,3350841),(918,3383611),(919,986406527102468231),(921,1035946125889749135),(922,1089990971021189255),(923,13208332681418425950255),(924,14698537099),(925,80273610948675),(927,8633913992245169700999),(928,932341339932147846),(930,3547457),(931,3187015),(932,414379548256632861),(933,3252597),(934,14647165200672710262850),(935,3318091),(936,14942313105852063088706),(937,15052993570294320398402),(938,3318099),(940,8892375604000712237256),(941,14698127393),(942,80273610948709),(943,10268844174),(944,12359827493323199086609),(946,481935193277063182),(947,3514703),(949,9150639005139001606187),(950,3187027),(952,1035908187906162790),(953,3383639),(954,13761568335255637671942),(955,3449175),(956,3514711),(958,9187564032779745624237),(959,1139543212648169648),(960,3416411),(961,3514715),(962,916177787583101432530488442964),(963,1089951383434608754),(965,626472924403067043765989015740),(966,616566985941785177053134708909),(967,1080944184179867760),(969,4462655056206179551408873255616652),(972,76171514199765411257778348),(973,73148498426729119146459279),(974,3449191),(975,9150666051479267893455),(976,116010826260627),(977,893896075285153764909821575240),(981,14563377184),(982,3416427),(983,3481963),(984,8043708243432174190624),(989,1116972981198831736),(991,13651108582383788974135),(992,1657386792527921231),(993,30790016974870),(994,101167352111273),(995,1089973376687325319),(996,1049465171377447046),(997,3449203),(1000,1053922586415644778),(1004,130307833077937),(1006,4464634531778367258656),(1007,1035947225669755014),(1008,463901001343385614),(1009,9150548933140145455136),(1010,32989308600346),(1011,62128581705807),(1012,10537353369),(1013,416),(1014,420),(1015,424),(1016,8892393620597372199057),(1017,12765664863547799822362),(1020,100949254004974105169363023),(1021,1630431714076123171),(1037,684627416971264024),(1038,9298280542513306992820),(1043,74962256293718162046140502),(1054,623996742093032377856596467912),(1055,13892845713),(1070,86321931640974),(1071,127008090284239),(1073,139100435464246),(1075,837749804301860922),(1076,7600896270783738019869),(1078,927821796849270862),(1079,1116992773615460380),(1080,963869287847886934),(1082,981864992377716826),(1084,1026919683100868776),(1085,7822338331537795268742),(1087,1441184320109936669),(1089,2454431560583041301546289728946210),(1091,927825094242844729),(1093,1085468127255675049),(1095,12349530151),(1097,138550546104488),(1099,111829918476942290041921591),(1101,8560329705974331482318),(1102,11806461172968749006865),(1103,87971467477131),(1104,63779392602162),(1105,1026938926433157255),(1106,8929007841583200878647),(1107,32989308665889),(1108,14315123789751940145186),(1110,129206576603275),(1111,916146359274931756155043266610),(1115,123324084731801904668377138),(1127,963872582959571002),(1141,69823399006950930005508230),(1143,8929210507964009463922),(1158,14026473504),(1159,8929021365028345757808),(1175,1035926881885814886),(1185,153825742750172195953045889649568328777762),(1201,1639370194860736556),(1202,95667176218673),(1203,1504246261309063238),(1204,136128068501605072126751667837006543773702),(1205,11437526324480443850790),(1206,55616786528941771397922950),(1207,125359158403281),(1208,8855085735304879267855),(1209,5050899416769298818574337200218316),(1210,100617461899411),(1211,73148498570861901555843206),(1212,1117024659184681049),(1213,932357836364963985),(1214,74962256293718157952106630),(1215,3449209),(1216,72846488431799449416040480),(1217,73450914556265487358607560),(1218,1026940026482163865),(1219,62126433886240),(1220,428),(1221,66527433523256),(1222,1121528814205796553),(1223,32438948806682),(1224,9150666037730405482528),(1225,5906235424),(1226,599235825318088445848223154201),(1227,16241877106),(1228,96218006110347),(1229,2028448957264014187371642338213922),(1230,66528238829624),(1231,3481959),(1232,517972787932479526),(1233,1040449725315760270),(1234,544999334170386520),(1235,12282380345),(1236,1639371844329545772),(1237,1040456872678252686),(1238,571997215260460432665081200814),(1239,139104462192698),(1240,544997684231667760),(1241,8928908745346888106063),(1242,133603012305043),(1243,133605092925593),(1244,269902968788123804504984715298),(1245,11142297321521979711530),(1246,12322888959833724805134),(1247,1441214006924009504),(1248,1080983767806247005),(1249,32989308665882),(1250,1080949679992578107),(1251,16242139250),(1252,5132066197012341086308238137368690),(1253,16242270322),(1254,11142315338119512449038),(1255,626472622171585122908306514120),(1257,15200662114419358433312),(1258,8043712770668483002454),(1259,1121528812863414441),(1260,132506722082992),(1261,109962371203209),(1262,14430118089),(1263,72846267160992591470190726),(1264,2213875027614258954266),(1265,1139543212648366288),(1266,1044962122311065775),(1267,1121523864993988761),(1268,113811198836890),(1269,963850593868234838),(1270,819733752699076654),(1271,1134987380043857966),(1272,3514721),(1273,2892097),(1274,33853944681719847509622818),(1275,3481935),(1276,264946674421302480245042307086),(1277,359),(1278,3416379),(1279,138548264124550),(1280,837755852756664378),(1281,981863339888590894),(1282,9187577558973267247304),(1283,3481903),(1284,13960339595),(1285,2089335797133173826439968242941962),(1286,12550668445),(1287,8892357563211104788655),(1288,819735405792378934),(1289,13892796555),(1290,463901001410535438),(1291,75264524642109967430238414),(1292,127005875388591),(1293,1117010367546597430),(1294,2892119),(1295,1121530462063755417),(1296,136901480038553),(1297,113810192179339),(1298,113811266068650),(1299,14315123807345938333762),(1300,12550668435),(1301,1657386792527921199),(1302,414379548256632864),(1303,14698373262),(1304,8523413684433464967302),(1305,120411020517523),(1306,100615112966278),(1307,102814740168794),(1308,11745312907),(1309,12550791307),(1310,13892968602),(1311,2213825487468333629454),(1312,14698152083),(1313,9150283194377475915866),(1314,8633796888757374337130),(1315,2892111),(1316,1139547611231748312),(1317,1085494517078286505),(1318,136905573990457),(1319,1040432130981970062),(1320,8486484121853924925523),(1322,138548934582331),(1323,1035930179346415677),(1324,1089973374874959933),(1325,114363102224523),(1326,26391433527334),(1327,623997044324487282064853745838),(1328,13208337187768711700553),(1329,9334975834338937225364),(1330,118761685950611),(1332,9335169526511208628397),(1333,16711983288),(1334,102816686727315),(1335,132505715417264),(1337,3481969),(1338,409875948562153501),(1339,76171182131349388753494155),(1340,131955691233424),(1341,1040445877024596103),(1342,347),(1343,1441182670238515217),(1344,8634058125027579388042),(1345,8634058125027579117706),(1346,833263249520951440),(1347,1441184319573041169),(1348,1630433364417462346),(1349,8486484158686758821927),(1350,10738704531),(1351,1441184319908610073),(1352,1135037413930401964),(1353,371),(1354,481918149437308975),(1355,1089970077414260850),(1356,12322933991431280402446),(1357,11437499272096421175334),(1358,2170465435547780508135207559380998),(1359,13872496542212319518776),(1360,1080949132585992285),(1361,13892845703),(1362,3416435),(1363,11142315338119445266446),(1364,626472924513770026206316077244),(1365,1117021357562339383),(1367,14698127513),(1368,1080966725309087856),(1370,136349642858551),(1371,133602945179801),(1372,14905419600110645796898),(1373,14429134919),(1374,127008760782983),(1375,837768498281513018),(1376,11745362055),(1377,1085492868750647503),(1378,517946946456313882),(1379,8412526042313250930856),(1380,8892393606303452627088),(1381,69823804979453883109982342),(1382,12322906976431257542670),(1383,1117027414004408500),(1384,11585073225236054728730),(1385,16617155297192223428673112734328700945),(1386,120406322266246),(1387,8892272009660383592600),(1388,96768768565387),(1389,1657386792527724561),(1390,63228495937586),(1392,1441218403963764753),(1393,113811266027566),(1394,125908511481958),(1395,32040297801453765893636102),(1396,9298244509318241452204),(1397,12550561934),(1398,6174736416),(1399,118210789073042),(1400,96218408665137),(1401,131953073455153),(1402,131951059410991),(1404,13892796551),(1405,1085463729074913426),(1406,1035946125889749126),(1408,7637740264971633303691),(1409,94018982756491),(1410,118211594215559),(1412,1441182120080048145),(1413,936862535503896711),(1414,118761685573767),(1415,14430126281),(1416,14698045582),(1418,9150670557827942711496),(1419,118211594543239),(1420,12282282035),(1421,136351858401432),(1422,1135044011537080521),(1424,136903694032953),(1425,100616052646033),(1426,129204361674891),(1427,486447589735653418),(1428,113813011087535),(1429,1035928531555958918),(1430,104581381609640746623402010),(1431,1035928531287408787),(1432,9298280542513307254996),(1433,87971467501707),(1434,133603213631654),(1435,1053962174002225353),(1436,1135026963334258715),(1437,133605361385687),(1438,517946396499173398),(1439,101167352160403),(1440,8296332496021207130562548075782162),(1441,50583642456090),(1442,13208413748962376736809),(1443,2028466290842674116885172300431366),(1444,127007620407462),(1445,819754099772031030),(1446,70730683825120790760251596),(1447,1121528813870252208),(1448,3247018814125625311254),(1449,931027632500442595834974175257),(1450,69823878608786598065922194),(1451,1062963870932803631),(1452,127008023134415),(1453,13892788369),(1454,62476170255737572827444203485907001378),(1455,3246987288378746650656),(1456,1085494518957400233),(1457,1585333594590093344),(1458,1035925232752582790),(1459,1058442131310518414),(1460,391857152744415257),(1461,1261601),(1462,6174736409),(1463,114363102478471),(1465,8486466158589753508040),(1466,1657386792527716399),(1467,132506990485680),(1468,13208413754460270772294),(1469,12282372265),(1470,1121523315976634537),(1471,1639371844329496620),(1472,1121523315976364201),(1473,72846414644858892733243558),(1474,1932092074401251350),(1475,1040455772629491847),(1476,1121530463808970968),(1477,936862535235526801),(1478,1085494518957547718),(1479,75264524660125465249964237),(1480,1080992019110232231),(1481,500915750973232424705161973518060919259202),(1482,7302553858654636807934968194465862),(1484,819750800968704143),(1485,121510532145365),(1486,73752592536779443454320793),(1487,6174670880),(1488,8634058125577939419334),(1489,12322934004626561294410),(1490,96218006110353),(1491,1121528814205984976),(1492,1080983771161509969),(1493,12323397936965327913039),(1494,11806425144171730042905),(1495,8523413693231168536710),(1497,9187573055923462799573),(1498,175933739204640),(1499,1163297),(1500,66524144861216),(1501,113259361976353),(1502,123616539322239865447612450),(1503,72846488431799447536992288),(1504,343),(1505,981886983818403975),(1506,3357703783266283421725),(1507,12281389107),(1508,12322888955985366491143),(1509,7261672156419722481872720093634607),(1510,103367400792108542938767439),(1511,108202661326189092844003375),(1512,626472924402985975673557475504),(1513,391856603189739542),(1514,299615948062349129858532524064),(1515,1540278906819895321),(1516,100616455323795),(1517,1666466560019808338),(1518,91279803032621260193792047),(1519,277330306866150144393750085666),(1520,10738606215),(1521,534850550051423518200243028102),(1522,1310735),(1523,175925887434777),(1524,1414162721406165018),(1525,75264524642109967228846280),(1526,13651563510269865779250),(1527,118211594018951),(1528,481935743771099215),(1529,1040428282691068039),(1530,1085463729074946190),(1532,122105197364106410166902818),(1533,1504253408134668358),(1534,931039717331005828323848421448),(1535,175929981108249),(1536,63779392733266),(1537,8486322025257252274310),(1538,1080992019110355112),(1539,119856431841313),(1540,128652524994593),(1541,932341341542989959),(1542,133605160050835),(1543,1085495067303846033),(1544,1310747),(1545,118210788270163),(1546,9298244509318174679241),(1547,10738704523),(1548,132502963167313),(1549,8633913992245169733770),(1550,122407428963142850071593026),(1551,1026938926232289433),(1552,1044962122311000233),(1553,222108463186019),(1554,14497275975),(1555,1630361895557636173),(1556,13318999609771288756258),(1557,114363102445743),(1558,842273196279382070),(1559,127008761258150),(1560,127008090284167),(1561,932341891634348177),(1562,101167351947411),(1564,113809990828177),(1565,8117414157133615882380),(1566,1666466566462398514),(1567,9298244509318241714379),(1568,1116992772810154000),(1569,70126220951324129169359015),(1570,1089973376687325330),(1571,1089998115900416135),(1572,238056682946592),(1573,1085492868750647441),(1574,1121521666105204940),(1575,62126165450784),(1576,128653061865505),(1577,9298280541962477576307),(1578,16616688715104353167133541411229655046),(1579,1139547610493149365),(1580,12765628834750780792858),(1581,3691380761),(1582,111229698818183583326920775),(1583,102816619479187),(1584,9187564043225576104141),(1585,1094503917571063974),(1586,1121523865061089449),(1587,9335174030110903435433),(1588,797232803033186448),(1589,1044962122311327951),(1590,118761685377159),(1591,1134995077564809350),(1592,113810192154769),(1593,626472924402994984521878175920),(1594,1058460275534569670),(1595,9335174029561080512725),(1596,9187564044322335940742),(1597,623997044324487280414646984908),(1598,1085468127255666827),(1599,112443752355270242096283730),(1600,136903627759817),(1601,8633796888758381060202),(1602,1085494515534741673),(1603,270363),(1604,1053944579802652841),(1605,133606837706953),(1606,1085497266528559277),(1607,10268844167),(1608,9187527987483609186358),(1609,6862977020473640075402),(1610,127008023109721),(1611,13355924648406880313355),(1614,114363102445713),(1615,104580127104908851625443387),(1616,1089990971155439762),(1618,1121523865061097589),(1620,9335169526511208620205),(1621,576949579437753854169768378502),(1622,1026938926433427591),(1623,981870490338172944),(1624,1085463728604979342),(1625,119856968712225),(1626,579425458483194356600140841094),(1628,127007553347719),(1629,7969952807180618113160),(1630,8633913992245169840270),(1631,1040455773166624934),(1632,120407261847691),(1633,1035948325248549011),(1634,3367548648892260790728930442054176270729756678),(1635,11476779147),(1636,127005942538415),(1637,788210208669253766),(1638,11745312903),(1639,131955220938833),(1640,138548934844507),(1641,335),(1643,1116978479696125980),(1644,1117012564556595289),(1645,981863889644036125),(1646,981886983817895994),(1647,1139543212648366256),(1648,827014676003959742973000204302),(1649,1094501167718318227),(1650,96217066496033),(1651,100617260753031),(1652,100615113023631),(1653,13355925639),(1654,7600842269375557877894),(1655,138553096110173),(1656,119857237147681),(1657,8634112154473641828406),(1658,1040457423172321486),(1659,1040455770549117063),(1660,1062978720112394410),(1661,9187577558973266985127),(1663,13577348635934797389872),(1665,1121528814205984944),(1666,9335174027362191507637),(1667,136901479940249),(1668,1504245711217238030),(1669,12322888959833657188366),(1670,599232500292505204447992463560),(1671,1441214007192518703),(1672,13355929156955920621615),(1673,1837532977048485940),(1674,4746653366473757432139193024839814),(1675,9335151509361906786461),(1676,50033148035101),(1677,136353804386393),(1678,1135035763588194379),(1679,120407731691654),(1680,963883580156223566),(1681,9187564043223428407462),(1682,1053959970750283865),(1683,1089954680358510679),(1684,96768768655499),(1685,131951865233441),(1686,1139543210835968173),(1688,11807033199947459985440),(1689,1121514518809747640),(1690,1040434330005201038),(1692,1080977172481056822),(1693,119311374590104),(1694,1121528814205788361),(1695,72846451628415734097707150),(1696,1080994218401956011),(1697,12322888959833657434129),(1699,13208386729564038815782),(1700,8486322008206566809616),(1701,1085497266461343889),(1702,1035907085978181711),(1703,138552290705489),(1704,1116981226327212048),(1705,8744810635517526139046),(1706,130305752514731),(1707,623994626214580098034163835014),(1708,13208337187767973437478),(1709,12685074613),(1710,9039994569494434865294),(1711,599232499111769452597506064552),(1712,16175112368),(1713,1135033563759697991),(1714,12550643865),(1715,614091105974070521880817033358),(1716,133602945056915),(1717,4746653365566915461945481910894726),(1718,579425459663930110099156189318),(1719,1135043460975173737),(1720,101167351988371),(1721,2028374673607142817089751238328326),(1722,297137347494716231541116469282),(1723,8855473083357954695207),(1724,132505044328583),(1725,828762946549137542),(1726,828762948495360138),(1727,136904768463029),(1728,66497856869815823421874316),(1729,136904768413877),(1730,8412526041763293757582),(1731,9150404814659709632569),(1732,8671005660219421343883),(1733,932346290217803914),(1734,13355924648408021327914),(1735,1117027414004392116),(1736,1058442681200779430),(1737,62871780364736984255660168),(1739,124806650757288),(1741,1026919682631073959),(1742,1135041812513841332),(1743,1085463728873414798),(1745,68915671629080378624761991),(1746,128653330300961),(1749,1026942225505468620),(1752,1040432681274720431),(1753,11437499272096421175318),(1754,1121521114201645228),(1755,810742502202212385),(1756,1053941280395296874),(1757,1026919682631098536),(1758,927840490828922958),(1759,8486430115490425069607),(1760,828762948898177171),(1761,75264524642109965081100456),(1762,1139547611231748280),(1763,8486484121854260568154),(1764,8929151952371149299727),(1765,8633913996085943459883),(1766,8043483057952845250653),(1767,32988503212049),(1768,810742502202146832),(1769,9150620988537844391975),(1770,1085495067438088337),(1771,1441214007192444960),(1772,11437373171306787553299),(1773,9187564045425673085073),(1774,16980459747),(1775,136905506611381),(1776,138548129701969),(1777,1855545172642095136),(1778,132502896590993),(1779,413),(1780,96217737674904),(1781,30789479956497),(1782,9187564045424129581225),(1783,50032946708506),(1784,1121528812259319953),(1785,10847144907794660253719),(1786,411078048925814595148352666896638757109794),(1787,7342512083313423121744144143638577),(1788,1914089222441812010),(1789,932341891634380939),(1790,8523413693231168536719),(1791,932345739991900206),(1792,544997681010171936),(1793,1121530463808970936),(1794,1085494517749383337),(1795,15975398314228970872870),(1796,70730646931628243549544618),(1797,9298240003512141021240),(1798,4026990640),(1799,4026990624),(1801,11585037196439035723823),(1802,2292159898610926742703633380810786),(1803,8597218666330316988586),(1804,4026925088),(1805,11878760480),(1806,112443752355270242096021554),(1807,10884029392041627942946),(1808,842269349196734606),(1809,981863889644429391),(1810,432),(1811,3758489632),(1812,11878727712),(1814,6937153602761000305435512970862614),(1815,11437526291494759424041),(1816,106394770402106484475428896),(1817,8633913992795529773222),(1818,9187523502580377649304),(1819,1139547609419391129),(1820,503637843795665278203456558679590902759458),(1822,12618469225971206258775),(1823,1080963975791386678),(1824,827016490278240978391219429393),(1825,62128313196576),(1826,96723215973965194959642656),(1827,995410430440046736),(1828,136904768684089),(1829,127005942538409),(1830,206716307021912),(1832,12282282041),(1833,15975704552955713945614),(1834,1121528813870317752),(1835,8486322025807343861928),(1836,76472675437228434505547921),(1837,76472675473257231524511897),(1838,12323069112615382417487),(1839,76171514204273961841918163),(1840,15052993573043099418649),(1841,10470162465),(1842,52176945458194211648724393209652174875),(1843,1693419987324821559),(1844,13208332681419566997542),(1845,1117005969499996217),(1846,123616354661145993307029538),(1847,58830449360938),(1848,16241279009),(1849,66498779238544706291048588),(1850,616566986015761329823170355353),(1851,1504311682318065678),(1852,1116994974383554617),(1853,113260167282721),(1854,111829881506892948957519927),(1855,594245071879327059109264850984),(1856,122407096840672632358789126),(1857,3246987275732550680593),(1858,1026919682966642856),(1859,108203104088588605979025455),(1860,127005942538286),(1861,9150639005135377129515),(1862,8855491099955487432747),(1863,131951596797985),(1864,981883686357368922),(1865,8855473096552094556231),(1866,614090803521155593098198638624),(1867,1116994972370542650),(1868,1139547609419407541),(1869,138555109343321),(1870,1855545174051389472),(1871,138552827641945),(1872,1585317101915709472),(1874,1035911484024758359),(1875,8043708236831480209423),(1876,1117012018358452376),(1877,1089984369185931345),(1878,1135035761440448555),(1879,11142090152090762821673),(1881,1585329197415661585),(1882,1117010919316668568),(1883,9335174030110903435477),(1884,1035937327380496551),(1885,7969952822573982228616),(1886,8486470661088258408595),(1887,1080981568514555993),(1888,1080972771884908625),(1889,963872585039945786),(1890,12349530272),(1891,1094475876803018909),(1893,1040432681274458250),(1894,100616052555921),(1895,1040456872678252683),(1896,9150512881256066572303),(1897,10537279627),(1898,1950091627960090650),(1899,1040432681274572938),(1900,12550643857),(1901,9187564045425672847533),(1903,73148904228073844054827122),(1904,571997215260455925765106925736),(1905,8486484144393913065499),(1906,842273747645841542),(1907,74962256293718160435437736),(1908,138552827387993),(1909,13429720619805338624043),(1910,70730757467960454830981289),(1911,59485062437019639940397353020015870024),(1912,411078048925822023393198867443441444667426),(1913,9187559539076192723097),(1914,8928944793936727162994),(1915,71946493676244855658828510660783128590),(1916,1117024663345430617),(1917,1117010367815032890),(1918,1117012562409136157),(1921,353),(1922,11745304721),(1923,1089987120784138406),(1924,66526628208720),(1925,846779546229489707),(1926,12322934004626561294350),(1927,1360149213027319846),(1928,102264782405665),(1929,1035930730914758803),(1930,517946396431958042),(1931,1139544860908814445),(1932,102814606057617),(1933,481917599077490714),(1934,4169360520860974448654),(1935,139104327958586),(1936,10335953035),(1937,102814740168732),(1939,69520097640890996618215539),(1940,136901480038569),(1941,115461204156505),(1942,571996610354788214841436921990),(1944,102816082608270),(1945,517964540790104090),(1946,15827824379233628250182),(1947,12765664862997775466522),(1948,1360182748199043086),(1949,1585329197147611168),(1950,9335106457972940046507),(1951,9335151512112028033195),(1952,777497074875149279111913291823),(1953,1116971880478548015),(1954,59822521210098784730594229708680224808),(1955,113810862383150),(1956,123616354638624696366809105),(1957,75264524628591471295561904),(1958,9335174032310597427345),(1959,76473745654651475627057297),(1960,68915745429563624255717533),(1961,12765628834200420999194),(1962,104576326629737570555781146),(1963,7018293144695921571928420030791706),(1965,15052993573043837698114),(1966,3948067152569081397327),(1967,124528251687765581851000857),(1968,4908882922161491482530907096014880),(1969,50031738830877),(1970,32438814507037),(1971,32438814482449),(1972,819743103648841782),(1973,14315123807346273828881),(1974,886472062269703258505560317959),(1975,284752808613717738307371589657),(1976,199027308986435),(1977,8928872712697685598240),(1978,73148646000643767215185958),(1979,73148904457772264833097783),(1980,7505090787060779112545627602010162),(1981,684626314170916880),(1982,12987642818566344540192),(1983,9187568539678109270162),(1984,138554571628591),(1985,8855401038960740999249),(1986,297137347494756763937762803746),(1987,837768498012176429),(1988,75264524642103368145567896),(1989,13892968608),(1991,579424854020289055635369484460),(1993,1135024764042739744),(1994,108203325485551235583762502),(1995,1585333595462623264),(1996,1121528812326477993),(1997,136901479964807),(1998,8855491099951259574315),(1999,10537296017),(2000,118761685672083),(2001,277330306866150144393750110242),(2002,1116994972370288697),(2003,75264192587199793589575849),(2004,4464621021529240764433),(2005,1117024661197946937),(2006,9150666037728257966112),(2007,138550948626493),(2009,12618036865563303231567),(2010,10537279623),(2011,239463390782703347343532781840636591166970466146730016),(2012,846820506821127387566534443087),(2013,1080966170586767418),(2014,1080959577744703520),(2015,927827290380279867),(2016,8634004010904221769771),(2017,32438747373585),(2018,481918149437284378),(2019,14795212040019890470978),(2020,981868287690743863),(2021,96723216235194864068059168),(2022,1657386792527716369),(2023,1657386792527724591),(2024,136349106503713),(2025,3800385095994014294027),(2026,85772107784216),(2027,10470228001),(2028,8634112156672665083962),(2029,66526292607008),(2030,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27266f88edf1391 0xc143c382df00cd 0x77c4e483291b82 0x2d4c4ae8df10016) (w 0x25fc39e895f10ae 0x1fb46f385350a76 0x5f423d899515da 0x223c7874067924e)) (q (w 0x1d4c36682df846e 0x14dc29c8a0708d6 0x264c186831f0636 0x313c4c38aed0fde) (w 0x23c4444806712ae 0x249c0be88ab1272 0x3a7416f8fb680cf 0xc3418d8a070e7a))) (q (q (w 0x313c4c387ef1bce 0x24e447888890502 0x13fc27d817d1156 0x11dc4af42df8a02) (w 0x14044ae82df12ae 0x10ec03384ed1a4e 0x229446289c7106a 0x14d42768aa880cf)) (q (w 0x312c5cf89930cde 0xd4c4af8d2d08b2 0xdec5f38a9704f2 0x24ec1868329065a) (w 0x11de6f3873d02fa 0x2a5c11486a71abd 0x18744d9895d08ee 0x22944628067120a)))) (q (q (q (w 0x9646ac4995906a 0x1e9459389170b82 0x31cc37d85fb1f4e 0x14dc22f89490c7e) (w 0x264c5b08c4b0a6a 0x15e44a8866f15da 0x275c66f869909da 0x24ec49c88f10b9e)) (q (w 0x27c475087ed0f3a 0x9e44ae861d1312 0xd7a37dc8ab04fa 0x2bb44a8853b0e2a) (w 0x3a644fa84ed0d46 0xd4c37d89950596 0x1fbc3d789391112 0x18744d9895d08ee))) (q (q (w 0x5f44c489f11d42 0x22944628067120a 0x257c41a89c7124e 0x22ac13e827b04f2) (w 0x264c29b8c1c8597 0x2ae43668e6115da 0x9f416583770636 0x24e4478888904f6)) (q (w 0x27c47508de70e7a 0x20d40be88ab1312 0x19c48289c7124e 0x8dc44782608597) (w 0x117c3a942619156 0x398457689930a6e 0x1bee4c489f11d42 0x22ac13d82611c31))))) (q (q (q (q (w 0xdea130c7ef140e 0x2224366831b0596 0x24e437d8de70e7a 0x249c23b826111e2) (w 0x241430e89b312ba 0x271c45288c500ce 0x389a165c83502fa 0xb7a23bc27d063e)) (q (w 0xb2c4ab8e431a4e 0x2314033890508ee 0x20d40be88ab114a 0x398421380b480cf) (w 0x1b845cf89930226 0x271c49340b59312 0x1d4457685370597 0x2d4234846d1cc2))) (q (q (w 0x231413086cd033e 0x37ac62d830d0636 0x5f449c88f11112 0x2d6455881104fe) (w 0x5f419185011d05 0x19c05a883484c3 0xc7c0be8f72816b 0x22ac41a8067016a)) (q (w 0x2d67388e1880cf 0x3f3c1eb81f11285 0xb7e3f78a730a8a 0x1a9c4fa81e91ee9) (w 0xb4c45588890486 0x28347ba431b92be 0x19c0c088ab03d2 0x13f40df8324884f)))) (q (q (q (w 0x1d4c3948f750366 0x1be419d8d110f2e 0x23c4444835f0d9a 0x2544033810f1272) (w 0x215c21382d31156 0x109c1ab89ae884f 0x14e429d82df0636 0x264c3d782d3096a)) (q (w 0x25443f78deb173e 0x222413f80b50d46 0x39c4455893911e2 0x117205ac95f08b2) (w 0xb7e0338c8f030a 0x204416f8d1910ad 0x2d622c8e71016a 0x6146478cc111dd))) (q (q (w 0x2d4165431b80ce 0xc6c6e78810816b 0x215c17288dc8597 0x61416f86d5067e) (w 0x1dfc40889511c4a 0x2d4033827904fe 0x261c4ab892712be 0x39c470c88ab1ce2)) (q (w 0x2d673888ab0596 0xb2e42e889f0f0d 0x61416f833f14b1 0x2b3216fc0b500ce) (w 0x249c4828eab1b92 0x22ac4c4876705be 0x2a8c16542e5938e 0x29644e6818100f2)))))) (q (q (q (q (q (w 0x9fc05a806711ba 0x389438b82df1022 0x1a9c4a882e51156 0x19e4af86a312be) (w 0x24e4444836d16b9 0xb2e21089b8816b 0x25c16fc18302d5 0x4dc4cc42e580ce)) (q (w 0x6045608ef50637 0x9a4574433f80ce 0x109e054806684d3 0xd5436381ef096d) (w 0x2ee4707897f047a 0x1f3c49c88890fda 0xbbe19882ee88bb 0x19c7bb8db11189))) (q (q (w 0x3cc1774787861a 0xc4c4ae88350ce2 0x269c46240f3862a 0xcfc41a40f381e6) (w 0x223e4ae83230f4b 0x2a5c52c80f31c4d 0xcec13c8293052e 0x3ce151835300ce)) (q (w 0x1b3434786fb0899 0x20d4191831f12ba 0x24e44788889067e 0x13943fc8916863f) (w 0x1a3c334844d1292 0x1a244ae85c3099e 0x1a9432f8927063e 0x151c22c89510d7e)))) (q (q (q (w 0x2ddc31d85ad0d46 0x26243b3893b0c72 0x20d218fc7ed12fe 0xa2407a86cd1cc2) (w 0x154408815d0ada 0x8bc22c847b15b2 0x109c0f5827308a6 0x249c59383f5120a)) (q (w 0x23c444486a50d76 0x17ec033893b1272 0xfbc30289510c1e 0x25442f3898913e2) (w 0x296418f85fb0c0a 0xb3c07983570676 0x257c4c787e506a6 0x25721fac7ef0f5e))) (q (q (w 0x186c41a80750646 0x249c5938905067e 0xfd471387870d4a 0x25440bb85e707de) (w 0x1814307860d1aa6 0xd5c52c831f0bf6 0xd4c033833b1276 0xb3c15187ef0f5e)) (q (w 0x257c3f2898f01e6 0x7842ca81b281e7 0x183c6a985e502ee 0xc7e4a880670bf6) (w 0x2f521fac1a71dd9 0x109e49c88f10a02 0x1e242a882e51021 0x1a9449342e59bce))))) (q (q (q (q (w 0x13fc7db8def0c37 0x22241728d2709f6 0x1cf452c893911e2 0x109c08789571bce) (w 0x1e944ab894912be 0x1f941ab835514b2 0x259a079c0f30676 0x170c44d42e58a36)) (q (w 0xb6c50c4427849e 0x13ee0bc8d1885b7 0x19a622b80631505 0x349c09a8bab122d) (w 0x289419f8675120a 0x19d6276806704e6 0x3ca3c3cc250881 0x2a433483bd05da))) (q (q (w 0x19d41038787120a 0x349c48b86a711ba 0x215c4e58951067e 0x19c28c853b12be) (w 0x2e7c27687ef13ee 0x3ce30d8e711326 0x349a176c33d0e35 0xe742748917067e)) (q (w 0x1fb43ce81b50b3e 0x3cc4af433f89da 0xc24016808e81e7 0x231418684e91992) (w 0x13b40338bb91c4e 0x13cc48b80f304f2 0x186e4ae8e711326 0x7f4316890f152d)))) (q (q (q (w 0x19c38e869f0b5a 0x389c186895f04f2 0x13b407982790c36 0x379c3de8e711326) (w 0x15447a5895681e7 0x1afc4088eab0cde 0x574126825300da 0xb1c07080dd14c6)) (q (w 0x94e738893b035a 0x18c46bd8ad91471 0x315c37f82bb0d7e 0xc141298a970ce2) (w 0x19c3e28cc9069a 0xd4c0798de70f12 0x2bb429a8e27061a 0x39c470c899714b2))) (q (q (w 0x316c3d2425392be 0x296412982bb918a 0x223c7388e19132e 0x389c70c899714b2) (w 0x16b419f42539ce2 0x2524276869f0612 0x23a19fc0671992 0x332419f895d069a)) (q (w 0x94c713830d00ce 0xaec7388e1914b2 0x265c7388e1914b2 0xc240ea808e84a7) (w 0xf545ef42bb9992 0x3cac3468597067f 0x23c2ca81d71e0e 0x18f44ab461b869a))))))) (q (q (q (q (q (q (w 0x8f41aa861a8ceb 0x39c4033888906ee 0x379c39e87ed12fe 0x186e46e825301e6) (w 0x1a9c30d830d0575 0x2d215dc95d00ce 0xbb418f40b58c4a 0x18f45c183f5036a)) (q (w 0x2d44ab86a30c76 0x237422e83550dfa 0x1fb4367897f00ce 0x9e422c87ef0f5e) (w 0x39c4462831506ee 0xaec3538de70e7a 0x2d64ae825301e6 0x11641ce843d089d))) (q (q (w 0xb644cd42bb87de 0x1a2411e83d309f2 0x1fb44bf83771316 0x2042176cde70e7a) (w 0x118423789051866 0x11640338b8312ae 0x24145c58810863f 0x1164033846108de)) (q (w 0x31341d28916889f 0x3e3c5d08e99120a 0x1a9431d860f0c1a 0x167c1ce844f12ae) (w 0xc7c0da81d71292 0x19c49d86a70d46 0x3cc22c87ed0f3a 0x6d43538b82863f)))) (q (q (q (w 0x81c2f382bb0b3e 0x17ec4a889491cae 0x3e6431d877f169e 0x1ebc3f6879d00ce) (w 0xc7c07984590fde 0x1a8c4a842bb84f2 0x114c10383ef0bce 0x2414408809b04e6)) (q (w 0x255c230846f0c46 0x1fbc3d780670576 0x19e13c80f308b2 0x19c2d686250ce9) (w 0x9e40798459016a 0x75c047406784a6 0x19c4af40b583aa 0x3ce669844080cf))) (q (q (w 0x2a62129c6811c1d 0x2bd44e642738ec2 0xaac246864e8577 0x1ecc3da86c30e9a) (w 0x7bc310860313ea 0xf44024801d0482 0x1c5c6a3826714ba 0x2a943f7899f1c4a)) (q (w 0x15cc737841d0fd6 0xc7e35480668557 0x2ed2220c6ab00cd 0x1ab4033444f8e8a) (w 0x123614c8dd488bb 0x65a30dcc6300cd 0x259a311c137026a 0x1384278856507f2))))) (q (q (q (q (w 0x1de43b383a50922 0x135429244919312 0xdc452e45258ac2 0xe9c22246758fca) (w 0x15842918b47010e 0x1586278856509de 0x289a354c2ad1535 0x1492355c5370a72)) (q (w 0x3ecc2b084e1019e 0x21c2484525874a 0x14942b284d5137a 0x26243b387790f06) (w 0xb9617285668923 0x111c1fb8f6d07f1 0x158c51386fd087e 0x267c172845f08b6))) (q (q (w 0x26243f7878313e2 0xb961d28487091e 0x2f8221fc09702d5 0x2a3440d448782de) (w 0x3c47ea84871da6 0xdc43f2448782de 0x21410781311dee 0x148c21e85668a4b)) (q (w 0x841cf86c30d56 0x1e0c2b084dd09b6 0x14943c487670ef2 0xe7e7128de71312) (w 0xe7e1cf812f1685 0xd0a292c6a100cd 0x15861578a9b04b2 0x2d422b1c7690889)))) (q (q (q (w 0x15a22b2c3a508c6 0x5b2350c551195e 0x136402046ad8e66 0x1cce32984e48e3b) (w 0x23523a6c48f0a45 0x1ba41a147618d4e 0x1e1e62185a68eff 0x28f23d2c7cb1c71)) (q (w 0x1d9449447f9827e 0x1e4359846312a6 0x204c35880a9120e 0x338c0334811812e) (w 0x20d608284869037 0x862035c06b02b5 0x8660f682af061e 0x240a42bc2931b21))) (q (q (w 0x1904163488992e2 0xaf615e8066858f 0x19a336c66d00cd 0x190433b457b8af6) (w 0x19e632086788cef 0x19a2bcc6410af1 0x190425546578cae 0x126e24d80668957)) (q (w 0x19a24fc49f00cd 0x190425444a18942 0x1ad632086b48953 0x19a164c6410591) (w 0xb14033466b8cd6 0x223e3208ace858b 0x19a44fc6411661 0x2ecc03348a5966a)))))) (q (q (q (q (q (w 0x23164da80669157 0x2c7246ec641188d 0x322c03348ef8c82 0x24163208c4491e3) (w 0x14aa3cdc6410f35 0x260c033452b8c82 0x245e3208d5c921f 0x19a493cdc500cd)) (q (w 0x19046af4939956e 0x250e3208d8e9277 0xad24a4cec700cd 0x190432c42b58c82) (w 0x25463208f068cb3 0x25da39ac6410e69 0x303403349578c82 0x257e3208e5e92bb))) (q (q (w 0x8a23e3c6410f8d 0x190468642298c82 0x25de524806692e3 0x3d824c1c6411b39) (w 0xcd403349958c82 0x2076320881c866b 0x3de24cbc6411efd 0x190465049998c82)) (q (w 0x26be6ef80669337 0x129a09ec13d00cd 0x190436044a78c82 0x174632085d08d83) (w 0x1b5a1a6c6410699 0x2cec03346418c82 0x26ce4db80668daf 0x19a1edc3db00cd)))) (q (q (q (w 0x259479c40679ad2 0x16fc11d89ba92cb 0xf5c3a887a7033e 0x281c7e7862d084a) (w 0x24f4479888d14e6 0x271446d45bf8502 0x7dc0c2803c936b 0x37400481210246)) (q (w 0x84478741f785fe 0x26de46889251246 0x287c510850d0e65 0x3741f64733865e) (w 0x3a6434f82c703ee 0x2a44d541f7865e 0x3cc40168aee87db 0x27fa4dcc0a30012))) (q (q (w 0x4fc0a189b90d4e 0x271e35389549373 0xc4c70749c98d62 0x347468488149397) (w 0x26243b389d19212 0x17640b68079141b 0x25c51e86a70d66 0x26e64e489b902da)) (q (w 0x300a4e4ca351421 0x89e003809d044e 0x28e250fc4590ad5 0x53c3c84a25826e) (w 0x53e516856904f2 0x29266668a390329 0x22d2529c4b91c4d 0x112252cc9a3164e))))) (q (q (q (q (w 0x2c9c13a88b50fb2 0x17ec0d48a5903c2 0x3cca224c8c1000e 0x11240208a598a76) (w 0x22c445c8841025a 0x1fbc2b98df88893 0x29c647f890114cf 0x1ebc5938dc70bc9)) (q (w 0x13cc4944a978fde 0x81c2fd8a969533 0x17942b9894c952f 0x2a5c35287ef0f5e) (w 0x17c453882070bf6 0x1392538c5fb040e 0x29c44e3497192e2 0x28e411549c78be2))) (q (q (w 0x17c4124822f00be 0x1c5c71249c7938e 0x3be077815c94e3 0x2a6a134c2690b4d) (w 0x22e43928a97862a 0x572554ce251252 0xc3471340f981f2 0x2ace02d8cc6955b)) (q (w 0x65c4dc8f2d15d5 0x8b4134863119ee 0x1a9c30a89c70af2 0x9242f88ab3045e) (w 0x2554593890884d3 0x17c429282070bf6 0x1104292892b04d2 0x13a401b426984d2)))) (q (q (q (w 0x114c054822c938f 0x2a44239842d14b6 0x2a4613482490be2 0x1b3c177871b1251) (w 0xd0c414873101ee 0x22e41ac82af16d2 0x15aa07bc8d11096 0x216429d8bc5019a)) (q (w 0x33646f893d111a 0x13cc7cb8a1d0d95 0x1b4c36542ef8a76 0x210415784f30e36) (w 0x123c06682ef1086 0x1dec7038994819b 0x144418686cb0892 0x3342268e0309da))) (q (q (w 0xb2407c8e6301ee 0x268c0eb8b55006e 0x1a94292843b040e 0x183435b86bb0d7a) (w 0x7ac02a805f001a 0xe7423d84590b22 0x6d46aa805b08ae 0x9a452d87d91a52)) (q (w 0x2a44353822b045e 0x2142066c5f10492 0x13ec07bc8531342 0x23644d088d681f3) (w 0xbbe26184e48593 0x2752224c15d0992 0x112407c89231342 0x6d406686c509a2)))))))) (q (q (q (q (q (q (q (w 0x11643ec839d1a52 0x16c52d845703d6 0x3554003805f00aa 0x1af435d822f0456) (w 0x2a4435385250d4a 0x9a412485f10b22 0x18542198f3c80bf 0x924134805f1a82)) (q (w 0xb64450405f8be2 0x389436a82a91c26 0x3e62a98858819b 0x7ae35186a71c65) (w 0x22e415783150f85 0x1a9c46885251252 0x193c58c82498d4a 0x13a401b84d309ae))) (q (q (w 0x85c5bc84ed073a 0x15e410089210ae6 0x1fbc4cf89251246 0x149449487eb154a) (w 0xc3435286a70d46 0x10ce2d78d468403 0x26dc0188ee71242 0x6d40fa8a9b1172)) (q (w 0x248c2bc830d0402 0x38943928717124a 0x149449487ef133e 0x1a9435388d10d46) (w 0x75c4db80308403 0x2a5c45c4449836a 0x6d421989210892 0x1c9438b89251246)))) (q (q (q (w 0x24a43f7899f1c4a 0x1a9c46886a30a4a 0xc2455444c38d4a 0x234429282010986) (w 0x271a269c6a50d4e 0x13b426a85f1873a 0x15cc10b8b790c9e 0x3bda30ac5250d4e)) (q (w 0x33c1ab828118aa 0xc43318f1b1c26 0x16b40fe83f50d12 0x24842eb85a703ca) (w 0x134c00f82f50c2a 0xc2445c8249055e 0x2a944bf82010986 0x1fac3f686d5133e))) (q (q (w 0x15e44948e250fde 0x247443988e70a4a 0x234435189251246 0x26fa100c6a50d4e) (w 0x3c6c094874516d6 0xd5437a42499c4a 0x8cc10387030686 0x79c0f58271038e)) (q (w 0xabc48e887304f2 0x16542928e250daa 0x1a9c4688031036a 0x9cc40341eb8d4a) (w 0xecc0b68a03012e 0x2494018839d0252 0x1dd433342738d4a 0x193c25982d901a6))))) (q (q (q (q (w 0x2b142ee82150c92 0x7ac31482731e2a 0x169c2d585ad0492 0x2a6c17c81b5003e) (w 0x248c43988e70af2 0xabc100867d124a 0x1fbc5398e250e4a 0x1a8c29287eb154a)) (q (w 0x7ae35286a711a2 0x193c70e80d30ee9 0x18ac7c286288493 0x4243b6849684e7) (w 0x12cc06984c38f9e 0x19243278e1d0492 0x83416982730bba 0xabc78a8ac5042a))) (q (q (w 0x1fac55287ef14e6 0x92425984c289a7 0x1774324864f1c3a 0xabc10a820d04e6) (w 0x1fac55287ef14e6 0x212a10ac4d3019e 0xd0c7e483590fd2 0x239c2698129042a)) (q (w 0xabc33e892310e6 0x1a9c4688e250daa 0x1a8c292830f0b2a 0x3c1440342158d4a) (w 0x1a9410a8fc9051a 0x2a9c1d98f1a842b 0x248c17a82150062 0x389438b82af0d46)))) (q (q (q (w 0x1a9435388d10a4a 0x60c4ea8ea6842b 0x35c42584e102d2 0x17fc36386c30256) (w 0x1e412e80450c52 0x1de448e887311ce 0xe743f78a731312 0xa044e640d78252)) (q (w 0x3c6c70982d301ae 0x7a436a8717037a 0x35e712872505fa 0x9c4103836d0685) (w 0x1a9435388d104f2 0xd640998f148257 0xc00085dd0686 0x1c043eb81c71c3a))) (q (q (w 0x17fc36386cd0dda 0xc4187812b0c52 0x169c2d585ad01ae 0x85417e81b503d2) (w 0x21cc2bc859503d6 0x19f44928923123a 0x1b5439282af0402 0x2a943f78a731c4a)) (q (w 0x234435185250fd6 0xfd2000c6a50d4e 0x3a1c2e9803103fa 0x1a6434d85ad07d2) (w 0x1fbc4cf82011246 0x449088af0cbe 0x1a8c3f58aa5055e 0x149435286a711a2)))))) (q (q (q (q (q (w 0x166c26c80368007 0xda06bc5ad180a 0x12141ce84d909d6 0x31347e3876e8257) (w 0x1542099c037092e 0x20a47828807180e 0x166c2d88133020a 0x35c34b84ed0256)) (q (w 0x2a2c06980311912 0xc1868a9b05f2 0x22bc327865f0966 0x2a9400089210ae6) (w 0x1fac39289f1133e 0xabc71289890fde 0x239c48f852505e2 0x1a8c4928923123a))) (q (q (w 0x80435286a711a2 0x2a3c2a688b68003 0xcbc4148cb306f6 0x22bc32f8699061a) (w 0x1a9c468891d10e6 0x248c29285730cfa 0x383a001c6a50d46 0x1fbc3d7837b1bee)) (q (w 0x1a945108cb281af 0x12c429f85408257 0xc945b68993083e 0x8cc37c86cd0e52) (w 0x26dc01887c51d22 0x13b432f81b51802 0xc3434f86990612 0xa8c154812b01ae)))) (q (q (q (w 0x16cc2d88c570006 0x247443988e70b5a 0x22e4100867d124a 0x1cf449185730002) (w 0x2a9471287171bce 0x234435185250fd6 0x1bfa001c6a50d4e 0x79c6b940d78352)) (q (w 0x8cc547837b189e 0xcbc74888291966 0x35c184830d065a 0x351c2cd81b50046) (w 0x1fbc39e899f0006 0x14942ca8de70ae6 0x2494491891d10e6 0x80435388d10d46))) (q (q (w 0xe35280011172 0xc46a98d171095 0x383c627827906b2 0x1a9c46886a31c4e) (w 0x169c61786910d4a 0xca4748830d124a 0x15e400189210c4e 0xcbc65986a30a4a)) (q (w 0x1a9410080011172 0x1c346f180308257 0x32cc095844903ae 0x1a8c353830d065e) (w 0x445c8201124a 0x4ae35280031242 0x1a9c3518a710891 0xc49080011172))))) (q (q (q (q (w 0x22e409583090d4a 0x1afa000c6a50002 0x3a1c458400392de 0x3852095c8d911ae) (w 0x5f4243413388d6 0x7ae66e8aec838f 0x23320fec7d31c39 0x3c6a100c8db1c86)) (q (w 0x323c7b44215855e 0x27c42ab85268493 0x3cca138c9890f06 0x218c4644273825a) (w 0x21043d5853b0767 0x3aa21fac84102f2 0x390c4614497871e 0xebc2b888268987))) (q (q (w 0x1d5c3a984b11802 0xde41ab86f50d9a 0x3cec31288bf116a 0x218445d88c3134a) (w 0x1e2439e88b11166 0x107c4c487791bce 0xc741ea84ed15da 0x134e46386810642)) (q (w 0x1d4c1ab8bbd1c4d 0x198433182530d02 0x390c31d88c284a7 0x1386276899308b2) (w 0x9222abc4cd0ced 0x5e442045d382de 0x5f440f45d38ba6 0x5fc3fe45d38ba6)))) (q (q (q (w 0x92c1b545d38ba6 0x185604189f886d7 0x2842330c4b91bd5 0x1494464469190ba) (w 0x1aee66e8b9e8d6f 0x38a2072c0e50685 0x1734307863f1c92 0x1bb61868a7e8d7b)) (q (w 0xdd223fc47f0fe1 0xc43b583150ac2 0x1b541a187250e8a 0x233c4ce4375855e) (w 0x15863e182af11be 0xbc40d683370241 0x176c14146ff834e 0x1c8c38f87790fb6))) (q (q (w 0x3c4468d88351b66 0xbc4020816f0dfe 0x4a47998c068507 0x398c35f81550a6a) (w 0x2ddc14d824b049a 0x5560b780410c1e 0x59a141c6a50505 0x92c73186bf02a6)) (q (w 0xe4433b8b770536 0x1bfe0b7860f035a 0x398c23e829b0c75 0x6b433b839b1a2e) (w 0x2162381c60f035e 0xabc450471f82f2 0x26742b088cf09aa 0x1c0c2668d170e3e))))))) (q (q (q (q (q (q (w 0x10430782830dfe 0xdd4467428385e2 0x18e42d68e251316 0x1afc79f83531bca) (w 0x3c221bac60f0536 0x18ec22c83750a6a 0x345c731871f0536 0x197c17880410c1e)) (q (w 0x2fc447f43758506 0x25144908a51004a 0x1e45cc8a15009a 0x1afc29a815302d2) (w 0xa4c1258e630062 0x190c0aa82790536 0x197c1ba839116ee 0x183c0d781a70506))) (q (q (w 0x5bc35282f10082 0xf8c30c86be804b 0x183c68b836907d2 0x1862026c1ad111e) (w 0x1314289839b07d2 0x262a0a9c1af12de 0x1afc12586390b5a 0x223c026871f02a6)) (q (w 0x183c0d6802509da 0x9629286a70d46 0x5bc4c282ef0241 0x323423e8fd71896) (w 0xda430781af1cc6 0xbc40d381ad066e 0x151c32184e882a7 0x1afc2ab815e82ab)))) (q (q (q (w 0x398c351804d02aa 0x6bc0d6829b049a 0x556307852502de 0xa0e0d689430d7d) (w 0x1c0c14184371735 0x183c292815516ee 0x3f42012c02502a6 0xc540b7871f1666)) (q (w 0x1c7a0a9c0250346 0x9540368155862a 0xa6c78286a30462 0x2ad4514800d0c1e) (w 0x562036c16f004a 0x3b409a8a63023a 0xc340d7806d1cc6 0x1b60b78025156a))) (q (q (w 0x94178817f1881 0x2ad40368153191e 0x2c0c12a406d804a 0x183c14d808d00d2) (w 0x941b4815480d3 0x5e4421402580da 0xe7c24882e480db 0x20ec426884510a2)) (q (w 0x3992076ccf102f2 0xabc56286a3152a 0x389436a806d0a4a 0x1a947318de50062) (w 0xd94123836906a6 0x28a464781a2823b 0x1044c2815082a7 0xbc429a840101da))))) (q (q (q (q (w 0x3d3435f40ed9cf6 0x8c412a807101da 0x1a4018815300da 0x1fbc4fb816f1e0a) (w 0x1a8c6a58d031fae 0x4740d78e630536 0x1a630786a5004a 0x183c7a785cd08fd)) (q (w 0x546560803081db 0x4a409b8f1b0346 0x2b220a9cc3b02b6 0x54c12680731e96) (w 0x1afc351866f1812 0x3b40b7860f035e 0x54e272804080e7 0x197c4508485091e))) (q (q (w 0x151c28885cd0d2e 0x1ffc15780730a92 0xbc40bf817d090e 0x301c3538525035e) (w 0x1a94034811d01da 0x24343c54025804a 0x1a6307802509da 0x235a039c9dd12e1)) (q (w 0xabc46c88d11eba 0xbc403980410d82 0x370a039c4590876 0x3b60d38d030526) (w 0xc45e588970255 0x25c414985ad0082 0x18ec31b879d0f96 0x3b403987ed131a)))) (q (q (q (w 0x15e4034844d0876 0x1afc351865f0cde 0x183c29282f10d4e 0x151a034c6a506d2) (w 0x1a401281af0d7a 0x116429a8b9e80e7 0x1eac034802500e6 0x1a601280690a6a)) (q (w 0x13603486a30099 0x151a039c6431719 0x1a8c2bc8073035e 0x13cc3ee40738c1e) (w 0x9418a898108b2 0xda403986bf0cbe 0x13417881530c1e 0x1a40d686770982))) (q (q (w 0x183c1b480730d7e 0x54e24788a0823b 0x237c15784e50082 0x19dc260811d1252) (w 0xbc403986bf0cbe 0x183c35386a5035a 0x136026806906d2 0x1ce46f8fdd1295)) (q (w 0x1d1438b865d1772 0x29a401882791c4a 0x1a9c351804d1952 0x136034802505e2) (w 0x1492034c30f06bd 0x3aec272404d809a 0x48a08ecc310406 0x47425580df0406)))))) (q (q (q (q (q (w 0x264a08ec4e51862 0x116408e815589da 0x183c534863b0c72 0xbc419b80250d4a) (w 0x47629281ad034e 0x25bc58a842b0f61 0x2f8a0acc40109da 0x12ac06f852b19d6)) (q (w 0x56427284e9097e 0x47412586bf0802 0x183c0d781851286 0x149402680250d4a) (w 0xbc40d683370d46 0x233c0f5411d834e 0x2efc42c415991be 0x1d144c9845910fe))) (q (q (w 0x3e4494415b9c4a 0x56c27984d501f3 0x1c943c081591b66 0xbc40208e250fd6) (w 0x13401286a50c1e 0x56e08e85250d4e 0x844118c27f04c5 0x61438b8c410ade)) (q (w 0xbc478d81291c4a 0x3bf442c4247855e 0x116412acb9f1fb6 0x91c01882930c76) (w 0x39e4555811d0082 0x1a9430782f102b6 0x1494353804d004a 0x21a4423411d8d46)))) (q (q (q (w 0xbc413c8a5282b7 0x111412e8a52848f 0x27dc0da85ab073a 0x2a6c35d42838fde) (w 0xbc425c85790506 0xa0e22c8e250e4a 0x18ec1418ad702b5 0x1a94307824714d2)) (q (w 0x1494353804d004a 0xbc408e84b90d46 0x21fc1ac8100823b 0x248c42988d9025a) (w 0x18ec22c86ba8203 0x183c1788e791c52 0x1a9c02680250d4a 0x212c12e8764848f))) (q (q (w 0x56c39283591536 0xa0e7128e0f1c4e 0xc5443784fb1251 0x9435282f10506) (w 0x91c29286a7009a 0x4a438b8bdc8507 0xa4c01882151c4a 0x112c51842e584f2)) (q (w 0x4a40b489e91546 0x87e10f8dfa85df 0xbbc10a80310b02 0x18ec31c84590506) (w 0xbc412382e514d2 0x14942bc86a50c1e 0x40208ec11d0d46 0x94352811d1556))))) (q (q (q (q (w 0x1a8c29286a7009a 0x4b41ac8ac48203 0x1a94491885311b2 0x1a8c29286a7009a) (w 0xd646c6884a823b 0x1ebc77183430ae6 0x38943f78f150daa 0x1a3c0014247855e)) (q (w 0x1e341038247089a 0x1a940d781a71cae 0x15e408080ed009a 0x47417886a30a4a) (w 0xe30786390c76 0x1fb4771879d1d0d 0x16b40018031042a 0x3b402686a50c72))) (q (q (w 0x1a8c29285790202 0xe08e82f10c1e 0x84477181bf14b9 0x9e41498031042a) (w 0x3b402686a50006 0x1a8c29285790202 0xe08e82f10c1e 0x1f4c3d48f451c39)) (q (w 0xc3c18886f90d9a 0x18ec22c84fa823b 0x1e743e5811d1c52 0x234446b8fd90fda) (w 0xc42188d310ca 0x15e4080867d01da 0x187435385250d46 0x1a94307823305e2)))) (q (q (q (w 0x185a001c04d004a 0x9e4681402584fa 0xbe46f982f6809b 0x1834239863a8203) (w 0x13b42e9890c848f 0x2f3424485408507 0x22cc45d88bf1f72 0x230c3518579142e)) (q (w 0x13b421d846108be 0x144420f83f50296 0x232445e8c4d0082 0xc343388e0285cb) (w 0x1e1c610837b1696 0x93c2e1857904f2 0x1cf414186a3169e 0xbbe2e988c91bce))) (q (q (w 0x1a940008e3d1741 0x1b2c1ce8c9c86cb 0x1ff41b286af1172 0xa0c17788c308de) (w 0x232445e8c4d0082 0x1fb43bb82e5116a 0x174c2768aed1326 0x22f428c897285df)) (q (w 0x122425d8c0086cb 0xdd61ea8a6086d3 0xe7e67983690a82 0xbbc45f86a306ca) (w 0x10446482e5116a 0x22f445988bb189a 0x107c14183f50296 0x13b42e9899315da))))))))) (q (q (q (q (q (q (q (q (w 0xb963f6879d0eee 0x22cc45d839f117d 0x2bb420f83f50296 0x1e7427685d31326) (w 0x123c1d742ef8fda 0x22d45a6804106cb 0x389a1cfc5190b2a 0x11842de81ef03e2)) (q (w 0x38fa1f1c5950ba6 0x26b4136809b0c76 0x1b9465f8531085a 0x22f445a83650082) (w 0xe541c784590b2a 0xc846e581c887d3 0x231c44a898b0d4e 0x18ec5d382790532))) (q (q (w 0xf8c46187fd0c1a 0x1e9c1f4846108c6 0x23243a887470e02 0x22cc45d85370d56) (w 0x1fb43bb85950af2 0x2bb44c9841f08b2 0x389438b85d309da 0xf8e3528b4c8393)) (q (w 0x12ec25887a317f9 0x289c3a3839e87d3 0xf8c02083e90a82 0xa0c4bf8777083e) (w 0x1a8c57687ed1326 0x22cc45d859509da 0x22d41fa814b0ba6 0xe7e46388c90c3a)))) (q (q (q (w 0x1acc25d84d30d0d 0x22cc45d88b90a82 0x107c3f6897f0296 0xfd44c9859708d6) (w 0x174c46188c715da 0x1d1c1b243e989da 0x22ec02083e90d56 0x1fb43bb8aed1166)) (q (w 0x13b42e9899308d6 0xef464e43e99186 0xb9423787fd07d2 0x165427689930506) (w 0xfa646188b50ba6 0xf8c02086cb10c5 0x23241cf86a3079a 0xa0c17283e90eee))) (q (q (w 0x13b445a87ed1326 0x4bc1a442838ba6 0x67c085820d0566 0x230435587510dce) (w 0x1b2c3518021079a 0xc744c28041046a 0x22ec25c83230642 0x264c45e88b310c2)) (q (w 0x1fb43bb85390a6e 0x22c446387eb13fa 0x2bb417288c90d4e 0xe7e45c85d309da) (w 0x262c4ce83d504a5 0x22cc43088bb073e 0x22c446385391326 0x2bb417288c90d4e))))) (q (q (q (q (w 0x94e45c85d309da 0x2a7c4c583d50a81 0x52c45988bb0972 0x107c3f6897f07ea) (w 0x174c2768aed1326 0x1abc177439f918e 0x94c28c843b0506 0x118c12487fc8507)) (q (w 0x6040208283116a 0x13b44c988bd130a 0xb941cf83f50ba6 0x199a129c2530a32) (w 0x4bc32589c305b2 0x1b9c085812f8566 0xf343a88a270faa 0x123c36585370042))) (q (q (w 0x1ddc4c98aed046a 0x22c443187ed0f96 0x145433e810f0d4e 0x22ec27680410a26) (w 0xe541c785d31166 0xa0e12988c9082e 0x125c1fa81870491 0x1a8c0e4418784a6)) (q (w 0x11b446188b5139e 0x61c3fe846f08c6 0x22f42e984ed1326 0x4520c3c253071e) (w 0x11b429b87cb0a36 0x264c57687ed1cde 0x174c45988bb19e6 0x291c67041159182)))) (q (q (q (w 0x22d423180830ada 0x372c08a85950da2 0x1a8c44a85d30af2 0x19f44648417072a) (w 0x2d2c14e84e0822b 0x3d3c306878b06ce 0xe3c2e984611186 0x116412983f50a92)) (q (w 0x37c41b38b4a8493 0xe3c7a7860d0f16 0x33cc73742e58a92 0x101c4608dcb0392) (w 0x72644a825307de 0x182c4608dcb14cd 0x1b9421c88bf0bf6 0xb94461846b0392))) (q (q (w 0x1bc22c8249116a 0x61c27681150ffa 0x152414187111172 0x94c44a88c907ea) (w 0x1a9c2e984ed1326 0xa642f141159192 0x6045608110830f 0x1ff20e4c4970fd2)) (q (w 0x5ac45a818302f6 0x22f427680a3195a 0x4540e4850d103e 0x5b20e4c3f504a6) (w 0x174c276899313da 0x724088811504ae 0x27b434841c987ea 0x6044c9831b1582)))))) (q (q (q (q (q (w 0x174c27681c90a2a 0x94c1ca838f07ea 0x3c5208ac11504ae 0x5fc40a41c98262) (w 0x94e25e84a88493 0xa0e5cf8f8315d9 0xb962e984c31169 0xbbe08282351255)) (q (w 0x20a4410853b04e5 0x8942bc4273902e 0xe7e0bf801286cf 0x21521f1c3571c71) (w 0x33d21f4c8db178a 0x28c0ec43f58b1a 0x1006265855283b3 0x236c42a88c3136a))) (q (q (w 0x10de1918dea8857 0x138a21cc0831ca5 0xa4c72a8b8905ce 0x33bc141447f852e) (w 0x12462478bd68507 0xcb41948db51dc1 0xfdc436449787ea 0x4fc51b8f370fa2)) (q (w 0xdda254ca7d0252 0x2e144c444c3862a 0x1fe451d8740898b 0x132e3588579170e) (w 0x132c5d786b10af1 0xafc0ca44cd8146 0x28c35884a906a2 0x75c020826f013a)))) (q (q (q (w 0x94c073819489a7 0xba402084a90d36 0xb8c17582dd0d66 0x20540ba84c284a7) (w 0x38943a288c910b6 0x3d4435882531022 0xfd46cd84d306a6 0x13340e781d704da)) (q (w 0x132c051809d012e 0xfdc49441cf8d4e 0x19745dc83e51212 0x4a40a3816f1eae) (w 0x1fac3c0816d02d6 0x1ac40208e250e8a 0x132c69a827504f2 0xa0a129c6a7039e))) (q (q (w 0x3b640b68fd7028e 0x9d427b82a11e0a 0xa0e2bc85cb0996 0xa865f58a1718a5) (w 0x94c3588d350505 0x1902129c1cf0d4e 0x73c12981d706ce 0x24120e7c0310996)) (q (w 0x6ac44942538052 0xdea141c1b1035e 0x1fa441642dd93e6 0x3864427812902fa) (w 0xb8e01884231f8a 0x1a8c4998d6104f2 0x1c4c40442e98506 0xba46b082790532))))) (q (q (q (q (w 0x13b405b887a85d3 0x159c6e88ed3191e 0x1e240b7817f038e 0x186422c8de7173e) (w 0x1afc351884f0a6a 0xe4c174835306b2 0x163c1cc83970b26 0x6bc0d881ab0b22)) (q (w 0x2de14187610506 0xa0e18a84f30b2d 0x2794174c34d015d 0xbae05b858f0b1a) (w 0x37421b3c133173d 0x6ac0bf8db71e0a 0x3e521c9c1af0362 0x13a4572893f073a))) (q (q (w 0x1b6427688fd07ce 0x1fb43ce839315da 0x120a1cbc0b7126e 0x23f41f780a91872) (w 0x123c0948bf10a46 0x14d41cb88711e66 0x1fac3c08de70f12 0x23a443b82cd109e)) (q (w 0x24dc0d781b10356 0x361a1cbc583016e 0xddc1868a6b05d6 0xe5c35f83530726) (w 0x16442c98de70e7a 0x23540d781b10356 0x1a8c49980010a4a 0x12545a142eb816e)))) (q (q (q (w 0x67c1fe86c31d02 0x15cc0dc8e6f0d8e 0x169c29a801b125e 0x1c5c0da86bf139a) (w 0x29741a9835506ae 0xa0410882e31c4a 0x449982eb0062 0x164c2c685250d46)) (q (w 0x21dc2c8858f0b06 0x6bc0d881ab11d2 0x224c46a80b7126e 0x2de0d781b10356) (w 0x2da171c32f13cd 0x11bc56d40b78d4e 0x6bc05b889285d7 0x236a05bc1ab0362))) (q (q (w 0xc3462741ab989e 0x6c65798378835f 0x9da1c9cee912c1 0xc3418143978cd2) (w 0xe6660180308607 0x237a1f2c3131c4d 0x14ec75940f981f2 0x230c3fe88b91082)) (q (w 0xfd60c0831a87cf 0x1dc43e881bf1341 0x36fc13244959422 0x38943b38717088a) (w 0xe4c34644a99312 0x20e417788c88997 0xe6e05b839a85df 0x2612266c0b713bd))))))) (q (q (q (q (q (q (w 0x2dc00844d3816e 0x3e05b800e8023 0x3132270c0b718f5 0x2dc2884513816e) (w 0x146e05b8c1e8a23 0x151a295c0b71959 0x2dc4514547816e 0x155e05b89aa8aa7)) (q (w 0x2b0a2b0c0b710f1 0x2dc5634567816e 0x160e05b8da28b03 0x36ea2c6c0b71b55) (w 0x2dc73a458f816e 0x164e05b8ece8b23 0x34fa2d5c0b7139d 0x2dc62545cd816e))) (q (q (w 0x185e05b8d848c17 0x25ca093c0b7024d 0x2dc7424619816e 0x11e605b84788c6f) (w 0x366a321c0b71f1d 0x2dc4d6464b816e 0x1d605b80748cef 0x283a343c0b70eb1)) (q (w 0x2dc1da468f816e 0x1a4605b8b8e876b 0x138a253c0b7094d 0x2dc6b344e3816e) (w 0x11c605b84708d77 0xc0235ec0b70de5 0x2dc1f64301816e 0x2de05b847e87db)))) (q (q (q (w 0x6b419485830611 0xbd617a8e2688ff 0x134a2c1c6a71195 0x217c372863b085a) (w 0x3184289885e8d83 0x1b9635388f48da3 0x2a4c1c083830f7d 0x136e5e084da8de7)) (q (w 0x1c1a379c6f31195 0xa8c56e46ff846e 0x1b9637286f28e03 0x1b94379c52511e9) (w 0xe041be84da8dcb 0x1c0e18f813c89b7 0xa34059811306f5 0x111c3b486e30e8a))) (q (q (w 0x1932089c37f06fa 0x2a3c1a0874b0cce 0x1a9c30188cb0f6a 0x14a47b885e90476) (w 0xe141c1837f11ce 0x23b437983870702 0x1d1408986a30d4a 0x2a943d687810ed2)) (q (w 0xdfc1be84470ec6 0x20042318b5f11ea 0x1e4411816f0306 0xdf40b687e902ce) (w 0x266c274411386fe 0x241439d8b05005a 0x4ec09c8137026a 0x8ee37288b30de6))))) (q (q (q (q (w 0x44c231850116bd 0x1fa4411837f06fa 0x59c0c1880102de 0x9fc22841138476) (w 0x44c47180a91132 0x20040b7816d00f2 0x22cc11d81670306 0x136c47241138dca)) (q (w 0x1c04510423b8226 0x13cc27a88f31046 0x22cc1c083830476 0x1bcc08988e50dca) (w 0x8ee0c18ba48227 0x1bcc1c0838315b9 0x160c47a437d8546 0xc141868e0f06b2))) (q (q (w 0x44c422817906fa 0x163a089c6e51166 0x236a1bec47f1f36 0x198c5ef437f8e1e) (w 0x15aa1c0c68d0d16 0x2440b6438388b6 0xe1e0528552870b 0x1632228c1831645)) (q (w 0x88223fc54b097e 0x37844ad41a7834e 0x8866f387890ada 0x3df475f846f1ef5) (w 0x8866f387890442 0xd9e089837106cd 0x904140827d13e9 0x247cf8cec897f)))) (q (q (q (w 0x21fa26dc135001a 0x3b4c4ff417182e2 0x160e7cf8fb50a97 0x2bb44c9853b1751) (w 0x379c39e8fca8b1b 0x240c7358c4e8c07 0x22fc23089b08c9b 0x16fa333c281118e)) (q (w 0x3eb423086d9096a 0xb4c3338e010622 0x26244f887ef189e 0x1b0a2dfc64d0c06) (w 0x199e0898087010a 0x4e46688c5912a9 0x249435886a70252 0x236c1a986b306a2))) (q (q (w 0x199c1338207067a 0xa8c06882cf1152 0x3eac17d82f71772 0x22144618d7712b2) (w 0x1e0432685bf126a 0x281c3f686cf0fd6 0x18ba2dfc6030fde 0x11dc366462f8306)) (q (w 0x24d4371c1130df6 0x1b967478833110a 0xd5c379cf1f12b5 0x236c0a9845c8e03) (w 0x1b941aa82cf05b2 0xc20a9c9150e02 0x25a40e242cf9372 0x2e542d9818d003e)))))) (q (q (q (q (q (w 0x1e9c2bb859b0b42 0x1d4c3a887050f2a 0x44c1f883f7074a 0x64c734887c838b) (w 0x3a944884193831a 0x10a42318f7a85b3 0x13cc2b646e59f26 0x1c167ed89068e03)) (q (w 0x3ca383c4f50ad9 0x44c2af86ab079e 0x217c286879e8abf 0x1ca64da8e0e8e27) (w 0x256a398cef915d9 0x29c44e6473b8d4a 0x9e4064474b929e 0x3afc0bd40c988b2))) (q (q (w 0x15cc4a747599066 0x286451080ae8ec3 0x1d962768baa8ec7 0x31c21f2caf507c9) (w 0xd745694769830a 0x2c242b4856b061e 0x1cf43c48a7f0362 0x203c0188935110a)) (q (w 0x21544e08de70226 0x1da40b3816f0302 0x1dae48a88c30e76 0x6c40558aeb1369) (w 0x240b781850302 0x379c39e8167001a 0x2e7a3b5c76b0363 0x5bc0c08ccf1382)))) (q (q (q (w 0x1db651e8f0502ce 0x1db23b5c73b0ed6 0x6c60d8876d8e76 0x2bac36186a911b5) (w 0x1b3c03c807b00fe 0x1fbc3f68a15140e 0x257442f89471aee 0xc449a88850196)) (q (w 0x270203dc1131186 0x1d0c4f885690fd2 0x14347d5817f14fe 0x203c579807b09da) (w 0x1db401881b10ed2 0x26d203dc73b0ed6 0x13b408c874914da 0x1fe39d89c110aa))) (q (q (w 0x1fc42f8ef3015d 0x7dc4ad407f8012 0xcbc1628ee50612 0x6c600680091442) (w 0x1aa639d89c10e61 0x3b94276848f07d1 0x1aa451081b1058a 0x28f4579807f122a)) (q (w 0x5bc492800d0012 0x1ec3f48167030a 0xa8c76a407f8e76 0x1d8c3c889b5025a) (w 0x2ac2b5870f06fe 0x21544e0807f199e 0x1fa40b7818502da 0x34004807b02ce))))) (q (q (q (q (w 0x19ea03dc73b124a 0x5e4795856913e2 0x26d442a88db1382 0x3840948a2112b2) (w 0x1cec0048ab101c6 0x1ea03fc07b026a 0x2b144ae41b19542 0x4a44da8aed09da)) (q (w 0x6c40048ab111b6 0x245403d81351a56 0x10aa0d8c07f1186 0x14944ad437f891e) (w 0x4a4492837f07d3 0x6c439d80091562 0x1ee03d807f026a 0x2a3203fc1d700cd))) (q (q (w 0x2f1c4e141b182de 0x26d4096817106ff 0x379c39e833b10aa 0xc403c8e528677) (w 0x28f40b6816f15e6 0xcec09a8a8d1f3e 0x249403d88331c4a 0xc4c0b8442b8e76)) (q (w 0x1cf403d883310aa 0x10ac46186a99bce 0x59c0b783e48e63 0x4d451e80311872) (w 0x20cc21588c30e62 0x2a3c37143e580f6 0x1b8e3ac880e8857 0x2c245478f490df5)))) (q (q (q (w 0x5bc0c1880f18b6 0x22146f3873d151a 0x249403d8833126a 0x44c1f289030e76) (w 0x1ec7cf86e28e63 0x264a371c3e51206 0x1b8c2288ccf0eca 0x230c4c487670362)) (q (w 0xf9448181350e62 0x1ec19d883287cb 0x1ee39d892507ca 0x1ec46183e50d51) (w 0xd4c785826680f7 0xcee7128e0f0e2e 0x2a7203dc07b0de5 0x44c36443e58226))) (q (q (w 0x1b260898b928d53 0xe322a0c1130a81 0x44c3a8438d8226 0x1bce0898a268dc7) (w 0x1b0a398c1130ea5 0x44c00246c38226 0x1d260898b40800b 0xe22201c1130805)) (q (w 0x44c50543898226 0x1d4e08988828ea3 0x1ba23acc1131989 0x44c30046e98226) (w 0x14fe089853e8c03 0x2f523b1c1131d01 0x44c16647658226 0x1dae0898e60859b)))))))) (q (q (q (q (q (q (w 0x140a3b6c1131ded 0x44c7ad45038226 0x1dd60898f6a8edf 0x3aa099c1130265) (w 0x44c1d440eb8226 0x1bee08986fa8753 0xaaa176c11305d9 0x44c3bf42ab8226)) (q (w 0x44e08986aa8eff 0x2152355caf10061 0x5dc719417582ea 0x78e6ab81e282ef) (w 0x1e0642f899b16b1 0x2412159c2b31e35 0x1b0c379478b83b6 0xfae66983ea8f1b))) (q (q (w 0x37c1cd83bb13fd 0x117439f40df81ea 0x98a1ddc1d5000e 0x216a39fc27f0106) (w 0x23844958f630b06 0x389438b873f102a 0x242422e8ead0882 0xeee1dd80310016)) (q (w 0x351a2c1c1d71a45 0x3a7c2b2479593f6 0x246c41c81051236 0x334c5f289bc8f47) (w 0x24aa3dac91b08c6 0x118c0c0885b09f6 0xa24736876e8f7f 0xfcc7078993050a)))) (q (q (q (w 0x22444a089551eca 0x2e7a144c8e108c6 0x13bc201841b8836 0xe944b3894109e2) (w 0xa242ec89931236 0x1efc28c86b31f5e 0x60442d83a512ce 0x246c23187a30f6a)) (q (w 0x1ac468e428999a6 0x26f44b38079145e 0x246c1d2846319a6 0x2c440a28d7c8f47) (w 0x258474f816d065e 0x246c68e8fdb1326 0x9dc10387e48f6b 0x4ec4ff8faf03aa))) (q (q (w 0x5b40948141028a 0x1f4c09747bf91c2 0x13543a4838d038a 0x267c3e584f109de) (w 0x1fb47ed89930ede 0x1efc49583f10fde 0x26f44b3803100f2 0x1e8c4708cd31a86)) (q (w 0xe9423188911282 0x4be14488c91236 0x1e420185d90f69 0x259c5fd83f90062) (w 0x13146a189bd1792 0x15942778cd3173e 0xa24464812f17a6 0x246c4488941074a))))) (q (q (q (q (w 0x2fec3b7412f88c6 0x71608384d70e92 0xc54345864505f1 0xc405189ee8513) (w 0x50c09b8fae87e3 0x50c21188e087f3 0x2b6413c813710b6 0x5fc16e856c8807)) (q (w 0x206a16ec0ad1a9e 0x9e413244d58e06 0x24e0498cb089af 0x9d418481fb0c2d) (w 0x19161fd8c968acb 0x12e1a1804b0689 0xd5c4cf87cb0239 0x1fbc3f68e270ae6))) (q (q (w 0x24d44a78bb91c32 0x1b0c3634749910a 0x25c05488028f47 0x36cc1b783428f6b) (w 0x1fb471286cf0daa 0xaac53347bf855e 0xb4c1eb8d748557 0x1e241bc837b1e76)) (q (w 0x144c5c443d78e7a 0x8a43cc47cf8bc6 0x144c72a42298b86 0xb9c3e747998bc6) (w 0xb6c66447998f32 0x116c20d844285b7 0x381220dc9890ece 0x90c1eb429d853a)))) (q (q (q (w 0x3a223ecc62d0c56 0x319c46447dd9572 0x1fc64618c911c6a 0xd541ab81e7051d) (w 0x1fe62618bb90e36 0x20547698be113fd 0x83c3744801951a 0x1b541a287e50412)) (q (w 0x9c10143459c4a 0x922092c12509d2 0x1a8c60448098122 0x2fbc242852907ee) (w 0x2eec4c48783180e 0x2447318aaf1012 0x5bc0b38129014a 0x13a44cd84ea8a53))) (q (q (w 0x20460bf880a9013 0x14a60b7852902d5 0x14a45db809101e1 0x14a660d80308123) (w 0x9d413b81fb0c6d 0x59404684ae9047 0x2904048875b1cc6 0x4ec257475b82de)) (q (w 0x5bc520875b028a 0x6f438d44af8122 0x38bc2ca80fd0d52 0x143438f8e4d15fa) (w 0x379c3ed809109da 0x1fb43e58e250e4a 0x63c104820f0062 0x4a478a82af042a)))))) (q (q (w 0x12bc0a480e30196 0x32413240fd8062 0x38943b38717088a 0xe7432580711312) (w 0x13ac0da81d30236 0x25d45ec8d71165e 0x1b40b780fd0ba6 0x39ec03c8f050062)) (q (w 0x38c04c84e509a6 0x3f5c73184af0292 0x111c1fb8da48193 0x13ac1ce89890ece) (w 0x26473d80c9063e 0x5240718e6300f2 0x64c4af19e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,139104395567159),(2,1769933346462318598),(5,136903090692231),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(18,3991996744684384869592982791661288652735299618),(24,1425454),(25,24846642993039092099235815724867576661325478240270),(27,14362820694),(29,7969898749689559416977),(32,14362787926),(37,1414163272303001611),(38,1121528814205984817),(43,1121523315305160857),(46,8486466158589753491595),(47,1941675),(51,100616455217266),(52,2028392006581487419746960189702172),(53,66497856833787026402918539),(54,102265050841121),(57,6125901788082387373775800200724527),(58,9335174030109829619916),(61,16107331696),(62,454635022720153215127120197213664087130129),(63,1040432130981781618),(64,96768432914478),(71,126456119214201),(72,14429511713),(73,1085463728604979335),(80,8486434621845811880075),(83,8634008573885799587975),(87,1117024664419754118),(90,100617059360889),(91,9187564043225642967215),(94,4169432583403485913120),(100,64986625695728501712306209),(102,4243233067197262110767),(106,14362001441),(107,9335174029561080242357),(109,16644530296),(111,5111699598115477812909324188688522),(114,6369290704535133238451958136061979),(116,1121523315976560841),(117,3166841946426044148029137236295895989476368410),(118,75264524664630714949877933),(119,66497856869814173953056908),(120,10201727009),(121,481935193277063238),(123,70730646652354481600380956),(124,104581233963612967367802962),(128,767611684168065468537604784168),(129,100067437764751),(136,819741454247182390),(137,1747451637243011144),(138,119309226369078),(142,4126125166018348756271647798104106132606124066),(146,70427898954367077646016656),(147,4239479217460481894408915371786376),(149,7261682063565781206096727329161263),(151,9298122840100021993489),(153,34155844131274918505881634),(158,8634044614227690414194),(166,1117019163707261062),(167,433321934011076674869470167066),(168,10738524206),(169,594275901996646566211476758575),(170,14563278880),(171,66496823744058005826723980),(172,74961444560395731504414752),(173,7600896313666168094752),(176,968376736571383963),(177,87971266175111),(184,1441184320109912089),(185,102814740168737),(186,1080949679992348689),(187,8633913992795529773191),(189,48383813427217),(195,9187564043224904753297),(197,80273610948643),(200,203417369329699),(201,1612415116274950179),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,111234457600773039487164461),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(211,8671005642625155195053),(213,8855274856800871374880),(215,101712409255968),(216,10537295905),(217,194621209362531),(226,55497297295264351977437296352259489815),(227,1245217),(228,4243160996958571937803),(231,8523359635189950996526),(232,8892172917275381571719),(236,127005338452103),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(241,76171219020307546051502214),(245,8043618171435868438560),(249,75264524664630714949877934),(251,5132066189152294008878099034480755),(254,120906233092572646318964786),(255,963884132261617799),(256,8855364999164310536224),(257,128102769434758),(258,1085494517279613073),(266,4243233054552609906714),(267,544997684231733304),(268,52174531574135881641439197620817240110),(269,10994736881380184383498),(271,932341891634405515),(272,76171182036730911396651040),(273,842269349062525062),(274,1058448728514674830),(275,1058472368484507787),(276,76171514199764861501964403),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(280,1360112928807854094),(282,517963990832963606),(284,117112015798416),(285,96217804783761),(287,1116995522328051832),(290,1053939631262097546),(291,1139543210769096880),(292,16912613409),(295,1121528813870252205),(296,1121528813870096557),(297,6863013034425708503155),(298,9150566931046450462752),(302,3288653839),(304,544979538531262481),(308,15906488491),(309,584378731421040985658298343599),(312,2454456318477427859907135211257862),(313,65893320060437822446428184),(321,544997683157721120),(324,931024605758256128664122351638),(327,2271877479334687806636249575604240),(330,824254950418817166),(334,1085494517749325969),(336,623997044324473768516387455091),(341,2332742054721878693805620354924578),(342,7870322672225898957079418149060642),(345,4243233054552072863763),(346,846820507706404471567714803734),(347,12415631392),(348,131953543487632),(349,91282754466637057448337422),(350,100617462112370),(353,1859771),(354,100617327632498),(355,837768498751094899),(356,70730646787462470421659686),(357,269902968788146322503121567778),(358,4169414570652834480157),(359,14429937710),(362,1080952430986657816),(363,544997682687893536),(364,1035945572240769113),(365,127005875413167),(366,9298086803055122448401),(367,10537279630),(369,1121523864993980569),(370,1080977172481114166),(372,74962256289192570575511667),(373,202317723697169),(374,20106683054458123760474751245190709280),(375,76170370235876478154375255),(378,247724370401951767),(384,463044889579901707345624088729),(385,100617260679225),(387,544997684231725112),(396,13873086586887337082996),(397,96218006134923),(399,1925234),(409,1135044007711572121),(410,5111783787106199814651092227203186),(413,463043377573554475933295181838),(415,277330306866190676790396420130),(418,247606143921333798935885725702),(422,837770147750010995),(423,842269348727054478),(431,247606446115881701997610811420),(434,6937391256114866212516770131591240),(435,279804675418565553326421057570),(436,517967839459205205),(437,1135011022429913265),(442,13208332681419567013961),(446,9187320822454533054599),(447,824191721117523994),(448,511804786755282129721090455014657052999714),(449,1585317651671523360),(450,10335953031),(451,14430101639),(452,19109802627393729415829663466943430688),(454,1805998431794724936),(457,138555109851225),(459,70730204160225930347069582),(460,8486322022506594091054),(461,14228750536),(463,657604719695413281),(465,4169360520860035047456),(468,2332742054721878788405404268511246),(470,247614002861602096447494873094),(471,846849518089030855946956030024),(472,14352026303791855362054),(473,12214550582),(474,8523382166934332252302),(475,1080959577744670752),(476,136904701567177),(477,9298280538111971745906),(481,1072111691360620170398830813226),(491,68457675951881792599749365216173113376),(492,279801350429790208583092281358),(493,9187564043225575850098),(496,1085481323139809415),(497,4125801216374089959042716460785138797541392418),(498,264949393471234821048244518918),(499,871582331249684748320582844448),(500,16107061360),(501,9298240005717674803214),(502,127008023109807),(504,138548264165422),(506,96217804775563),(508,138548868112445),(511,12175256457150223441930),(512,284753715123569972545816076314),(513,138550210420875),(517,1058466322915647623),(520,1053962173599563979),(524,1630361895557537869),(525,43435876941838),(529,3959816221),(531,75264524642109967228846253),(532,1135020365459423264),(533,53171148297685965694998770165934719001),(536,6862895945783870365754),(537,108203325485551235583762470),(539,544961395582771217),(540,130872971837425347853549585),(543,11745362065),(544,1794162),(545,1504246261309063182),(547,1504245711217672206),(548,6125881982252345275668867631603802),(550,1139547611097399374),(551,238056146173984),(552,12282208401),(558,1532018),(568,127008023109777),(570,579421832554398342737652990090),(571,25841274978329),(572,116562259992721),(575,1135028616763728076),(577,8855432564711244300430),(579,10200817688),(582,1085495067438080145),(584,12618090910408098897945),(586,4746653354684074017435684610555951),(587,75264155630656302309892268),(588,100617259786279),(589,118211795902578),(591,120410819158130),(592,117112149532786),(593,1116979029653635192),(595,76171514199764863985188979),(596,569514684465960249142689521678),(597,981901281160478835),(599,14698602529),(603,113652751966364216383176756),(604,136351656902713),(607,4021732510230953451554),(609,1441218405239021600),(610,47834259308566),(613,113648325319798655489474616),(614,8892366588004559020166),(615,9335174032310597722319),(617,119311441690777),(618,1035946124077326450),(619,1360184397399375886),(621,113261375889555),(622,1540279456911474710),(623,1540278906014588953),(624,76171514199766512648708300),(625,9187564043223227007144),(635,1121528813870399654),(637,6107562013),(641,297135835857889432578000748568),(645,1121523315976626377),(648,136903761952921),(649,136903762043084),(653,118211191816345),(657,1558296054712647754),(658,2072690),(659,57491443542417847953778846112267059206),(660,8633913987295756763182),(661,118211392954503),(664,69823399137573463825432678),(665,120408805433478),(671,1837523629790265373),(672,30226576990133590396829724),(674,62129386946608),(675,139103053611165),(677,1134993427559227526),(678,15089945614031377539106),(679,6862909457682263392289),(680,1585329197147226129),(681,118211392684167),(682,106394770402106483938091040),(683,127008023109774),(684,827014676889565655717609332750),(685,2332724718724998253256490438705158),(686,34760565381070958293868591),(687,117269752556261899925921871),(688,98968060395688),(689,1945599024791339022),(690,6752319075129434095758),(691,132505379938511),(692,193520221224992),(693,193520221159456),(694,193519952724000),(695,1261583),(698,194620672491619),(699,194621209395299),(700,15705333875),(701,129208120270962),(702,299615645461887276137289482254),(703,1035945575932190859),(704,810744701695393960),(705,9187564043223428407471),(710,8855419053354955046941),(711,98967590625448),(712,75264524660127114047447193),(713,127008023109771),(715,544997683224838176),(718,1612345298024603689),(725,76473708761179823164465352),(734,13282160193960348811304),(735,74962256289203565623631904),(736,13282196226605859799080),(738,517972787932512298),(741,1121523315976298665),(742,8892389088408227872910),(744,1666451723256750181),(745,12214255649),(746,1117020816129196200),(747,9150666051479267508390),(749,12618090910408166268950),(753,1121528813870227632),(760,118759738753095),(768,4021867640762111950892),(769,9150666024530091565088),(773,132505379938449),(776,136903627784345),(777,4243215057748501389391),(778,264946674421302480245042307089),(779,810744151738220686),(780,616564870211051010642616639692),(781,1058472919313989746),(785,94018781536390),(787,127008761110697),(791,86321528971406),(793,109412029908202684592807978),(795,98967926169768),(800,69823804974949733793914995),(801,70729023460508926341406892),(802,13355924648407215857675),(805,98967590600871),(806,74962256181103973447884832),(808,131957033328807),(809,134704335896755),(810,13892796561),(811,15235178610),(812,69521019991610430659281011),(813,94909974701381909530165295),(814,96723216208173269390852128),(816,9150404799258157121553),(818,1675403390463148084),(819,14351922699557398528015),(820,8634058125027579355278),(821,136905641074802),(822,136905640812658),(825,1121515068766748853),(826,2176927492972508094490),(827,69823804979456633566838958),(828,1135041810500321395),(829,15791237118816493502490),(834,13892821131),(835,1085495068377948360),(839,1085466478256726191),(840,9187564045424532250829),(841,139103925256250),(848,106393515609144219029667872),(852,1823976541990764550),(853,91268994965550),(854,1035946125889749146),(858,1135035763589070963),(859,12214747190),(860,138548129701937),(861,74962293209700666021634190),(862,6752305564330484711562),(864,72846303995931744575815833),(865,1751918947952836614),(866,8486466158039661658246),(867,14315123789751604543522),(868,61146942257474661218891842470466420808),(869,12618090910408166268998),(870,15089887040847405711394),(871,3449143),(872,1121528813870309583),(873,2810167),(874,3547451),(875,120411020517490),(876,1585329197416046624),(878,3318031),(879,3350799),(880,3514641),(881,1824012830304206920),(882,623986464931924225892377288736),(883,3186967),(884,247605841542286926641138581510),(885,9335137988668561154249),(886,1441253588738506769),(888,3514653),(889,1747451636638908488),(890,14499591230488700059682),(891,75264192600716640590872729),(892,14794739135668052885538),(893,15052993574142812094489),(894,3187043),(895,2150183024433192946639856491315210),(896,1585333595127021600),(897,968387731620257906),(898,9150512849917301080096),(899,1585314902959194137),(900,10537353361),(902,3383599),(903,1080966727188471920),(904,14698332214),(905,8855477611153751400601),(906,109411771653779054783848495),(907,3547439),(908,118761685901447),(909,1396182408629731366),(910,963870381386031127),(912,3383643),(914,3547447),(915,614054529363309102598229131288),(916,8855274910680699306016),(917,3350841),(918,3383611),(919,986406527102468231),(920,1837523629186318408),(921,1121514517198987417),(922,981902930159394931),(923,13208332681418425950255),(924,14698537099),(925,16107921520),(927,1360130521329647633),(928,932341339932147846),(930,3547457),(931,3187015),(932,4868357695575536308212293714706464),(933,72544182757539843632652302),(934,12765664863547799822410),(935,3318091),(936,255045873156951779398740230154),(937,299613227610234533879222730786),(938,3318099),(940,411077715827796721407849408258558233034758),(942,80273610948709),(943,10268844174),(944,8855491060922825105507),(945,14942272559708702466054),(946,36574212409954727765934112),(947,3514703),(948,113809789493393),(949,1837523629521862681),(950,8782530964222715566986650928168974),(951,1837523629521952844),(952,1035908187906162790),(953,3383639),(954,1747451636638949393),(955,3449175),(956,3514711),(958,9187564032779745624237),(959,52174227224088951577941800193437548550),(960,8523377664983972331635),(961,3514715),(962,916177787583101432530488442964),(963,8560329705972183736494),(965,8523233532199616700531),(966,247613398103517339262421909510),(967,1080944184179867760),(969,4462655056206179551408873255616652),(970,517972787999858726),(972,9187564043225575891120),(973,69520097640890996618289267),(974,3449191),(975,9150666051479267893455),(976,116010826260627),(977,247603725516224686323537100806),(978,573055446647536724749984978595671617896482),(981,14563377184),(982,3416427),(983,3481963),(984,8043708243432174190624),(986,96216864636944),(989,1116972981198831736),(991,4243016879570600337430),(992,1657386792527921231),(993,30790016974870),(994,101167352111273),(995,837770147146031219),(996,1049465171377447046),(997,3449203),(999,9187577559523090161840),(1000,1053922586415644778),(1004,560846487607681651635434110030870636412960),(1006,1000325373997896039789326901282),(1007,1035947225669755014),(1008,463901001343385614),(1009,9150548933140145455136),(1010,32989308600346),(1011,62128581705807),(1012,10537353369),(1013,416),(1014,420),(1015,424),(1016,616563963000015300279711612982),(1017,12765664863547799822362),(1020,3568541202006726980068712615176941253043683344),(1021,1630431714076123171),(1024,138549203804176),(1028,981902929555505267),(1032,126453501706273),(1037,1035946125620830322),(1038,9298280537012527595635),(1041,833264898855452814),(1054,623996742093032377856596467912),(1055,13892845713),(1067,1085496714558021798),(1071,127008090284239),(1073,139100435464246),(1075,837749804301860922),(1078,927821796849270862),(1079,1116992773615460380),(1082,981864992377716826),(1087,1441184320109936669),(1091,927825094242844729),(1092,8855364976076176875535),(1093,1085468127255675049),(1097,138550546104488),(1099,111829918476942290041921591),(1101,8560329705974331482318),(1102,11806461172968749006865),(1103,9298280537014675341427),(1104,63779392602162),(1106,102816619479154),(1107,32989308665889),(1108,14315123789751940145186),(1109,9187564043225643262066),(1110,129206576603275),(1122,101167351881842),(1127,963872582959571002),(1134,1040433780785995891),(1141,69823399006950930005508230),(1143,1135044009322422387),(1144,132505044328562),(1154,837770147146121331),(1158,14026473504),(1159,71032952232058840738758770),(1163,9039742366815723044979),(1171,1139547610493157490),(1175,1035926881885814886),(1180,100617461899378),(1181,569508639911113083534869594227),(1188,828762947488817266),(1192,950361788238839923),(1195,69521278376644494291419251),(1198,118761685409906),(1199,76171514199764863649734771),(1201,1639370194860736556),(1202,11142617126028152455182),(1205,11437526324480443850790),(1206,55616786528941771397922950),(1208,569518312498405754068088193139),(1210,100617461899411),(1211,1139547610493419634),(1212,1117024659184681049),(1213,932357836364963985),(1214,74962256293718157952106630),(1215,3449209),(1217,1135041810433212531),(1219,62126433886240),(1220,428),(1221,66527433523256),(1223,32438948806682),(1224,9150666037730405482528),(1225,5906235424),(1227,9187460449436949430387),(1228,7505070978810781986970028349177906),(1230,66528238829624),(1231,3481959),(1232,517972787932479526),(1233,1040449725315760270),(1235,12282380345),(1236,1639371844329545772),(1239,136901480063090),(1241,118211795427442),(1245,11142297321521979711530),(1246,12322888959833724805134),(1247,1441214006924009504),(1248,1080983767806247005),(1249,32989308665882),(1250,1080949679992578107),(1252,80273610948662),(1253,32989040082969),(1254,11142315338119512449038),(1256,100954604150796859099709454),(1257,15200662114419358433312),(1259,1121528812863414441),(1260,132506722082992),(1261,109962371203209),(1262,14430118089),(1264,2213875027614258954266),(1265,1139543212648366288),(1266,1044962122311065775),(1267,1121523864993988761),(1268,113811198836890),(1269,963850593868234838),(1272,3514721),(1274,33853944681719847509622818),(1275,3481935),(1279,138548264124550),(1280,837755852756664378),(1282,9187577558973267247304),(1283,3481903),(1284,13960339595),(1286,9298212975323011743758),(1288,819735405792378934),(1289,13892796555),(1290,463901001410535438),(1291,75264524642109967430238414),(1292,127005875388591),(1293,1117010367546597430),(1295,193528072994848),(1296,136901480038553),(1297,113810192179339),(1298,11745337483),(1300,12550668435),(1301,1657386792527921199),(1302,414379548256632864),(1304,8523413684433464967302),(1305,120411020517523),(1306,100615112966278),(1307,102814740168794),(1308,11745312907),(1309,12550791307),(1310,13892968602),(1311,2213825487468333629454),(1312,14698152083),(1313,9150283194377475915866),(1314,8633796888757374337130),(1316,96218475872402),(1317,1085494517078286505),(1318,136905573990457),(1319,1040432130981970062),(1321,1116992773346951200),(1322,138548934582331),(1323,1035930179346415677),(1324,517963990765379610),(1325,114363102224523),(1326,26391433527334),(1327,623997044324487282064853745838),(1329,9334975834338937225364),(1330,118761685950611),(1331,517973337956999210),(1334,102816686727315),(1335,132505715417264),(1337,3481969),(1338,409875948562153501),(1339,76171182131349388753494155),(1340,131955691233424),(1341,1040445877024596103),(1343,1441182670238515217),(1344,8634058125027579388042),(1345,8634058125027579117706),(1346,833263249520951440),(1347,1441184319573041169),(1348,1630433364417462346),(1349,8486484158686758821927),(1350,10738704531),(1351,1441184319908610073),(1354,481918149437308975),(1356,1117012560395837527),(1357,11437499272096421175334),(1361,13892845703),(1362,3416435),(1363,11142315338119445266446),(1366,12415533088),(1367,14698127513),(1368,1080966725309087856),(1370,136349642858551),(1372,14905419600110645796898),(1373,14429134919),(1374,127008760782983),(1375,837768498281513018),(1378,517946946456313882),(1381,69823804979453883109982342),(1382,12322906976431257542670),(1384,11585073225236054728730),(1386,120406322266246),(1392,1441218403963764753),(1393,113811266027566),(1395,32040297801453765893636102),(1397,12550561934),(1398,6174736416),(1402,131951059410991),(1404,13892796551),(1405,1085463729074913426),(1406,1035946125889749126),(1408,7637740264971633303691),(1412,1441182120080048145),(1413,936862535503896711),(1414,118761685573767),(1415,14430126281),(1416,14698045582),(1418,9150670557827942711496),(1419,118211594543239),(1421,136351858401432),(1424,136903694032953),(1426,129204361674891),(1428,113813011087535),(1429,1035928531555958918),(1430,104581381609640746623402010),(1431,1035928531287408787),(1435,1053962174002225353),(1436,1135026963334258715),(1438,517946396499173398),(1439,101167352160403),(1441,50583642456090),(1442,13208413748962376736809),(1444,127007620407462),(1445,819754099772031030),(1447,1121528813870252208),(1449,931027632500442595834974175257),(1451,1062963870932803631),(1452,127008023134415),(1453,13892788369),(1456,1085494518957400233),(1457,1585333594590093344),(1458,1035925232752582790),(1459,1058442131310518414),(1461,1261601),(1462,6174736409),(1463,114363102478471),(1465,8486466158589753508040),(1466,1657386792527716399),(1468,13208413754460270772294),(1469,12282372265),(1470,1121523315976634537),(1471,1639371844329496620),(1472,1121523315976364201),(1475,1040455772629491847),(1476,1121530463808970968),(1480,1080992019110232231),(1486,73752592536779443454320793),(1487,6174670880),(1488,8634058125577939419334),(1489,12322934004626561294410),(1490,96218006110353),(1491,1121528814205984976),(1493,12323397936965327913039),(1494,11806425144171730042905),(1495,8523413693231168536710),(1499,1163297),(1500,66524144861216),(1501,113259361976353),(1503,72846488431799447536992288),(1505,981886983818403975),(1506,3357703783266283421725),(1507,12281389107),(1511,108202661326189092844003375),(1512,626472924402985975673557475504),(1515,1540278906819895321),(1516,100616455323795),(1517,1666466560019808338),(1519,277330306866150144393750085666),(1520,10738606215),(1522,1310735),(1524,1414162721406165018),(1526,13651563510269865779250),(1528,481935743771099215),(1529,1040428282691068039),(1530,1085463729074946190),(1532,122105197364106410166902818),(1533,1504253408134668358),(1535,175929981108249),(1536,63779392733266),(1538,1080992019110355112),(1540,128652524994593),(1541,932341341542989959),(1543,1085495067303846033),(1544,1310747),(1545,118210788270163),(1546,9298244509318174679241),(1547,10738704523),(1548,132502963167313),(1549,8633913992245169733770),(1552,1044962122311000233),(1553,222108463186019),(1555,1630361895557636173),(1556,13318999609771288756258),(1557,114363102445743),(1558,842273196279382070),(1560,127008090284167),(1562,101167351947411),(1564,113809990828177),(1566,1666466566462398514),(1567,9298244509318241714379),(1568,1116992772810154000),(1572,238056682946592),(1575,62126165450784),(1576,128653061865505),(1577,9298280541962477576307),(1579,1139547610493149365),(1580,12765628834750780792858),(1581,3691380761),(1582,111229698818183583326920775),(1583,102816619479187),(1586,1121523865061089449),(1587,9335174030110903435433),(1588,797232803033186448),(1589,1044962122311327951),(1590,118761685377159),(1591,1134995077564809350),(1594,1058460275534569670),(1595,9335174029561080512725),(1596,9187564044322335940742),(1598,1085468127255666827),(1599,112443752355270242096283730),(1600,136903627759817),(1601,8633796888758381060202),(1602,1085494515534741673),(1603,270363),(1607,10268844167),(1609,6862977020473640075402),(1610,127008023109721),(1614,114363102445713),(1615,104580127104908851625443387),(1618,1121523865061097589),(1620,9335169526511208620205),(1621,576949579437753854169768378502),(1624,1085463728604979342),(1626,579425458483194356600140841094),(1628,127007553347719),(1629,7969952807180618113160),(1630,8633913992245169840270),(1631,1040455773166624934),(1633,1035948325248549011),(1636,127005942538415),(1637,788210208669253766),(1638,11745312903),(1639,131955220938833),(1640,138548934844507),(1641,335),(1643,1116978479696125980),(1644,1117012564556595289),(1645,981863889644036125),(1646,981886983817895994),(1648,827014676003959742973000204302),(1650,96217066496033),(1651,100617260753031),(1652,100615113023631),(1653,13355925639),(1655,138553096110173),(1656,119857237147681),(1657,8634112154473641828406),(1660,1062978720112394410),(1661,9187577558973266985127),(1663,13577348635934797389872),(1665,1121528814205984944),(1666,9335174027362191507637),(1667,136901479940249),(1669,12322888959833657188366),(1671,1441214007192518703),(1672,13355929156955920621615),(1673,1837532977048485940),(1674,4746653366473757432139193024839814),(1676,50033148035101),(1677,136353804386393),(1678,1135035763588194379),(1679,120407731691654),(1680,963883580156223566),(1682,1053959970750283865),(1688,11807033199947459985440),(1689,1121514518809747640),(1692,1080977172481056822),(1693,119311374590104),(1694,1121528814205788361),(1697,12322888959833657434129),(1699,13208386729564038815782),(1700,8486322008206566809616),(1702,1035907085978181711),(1703,138552290705489),(1704,1116981226327212048),(1709,12685074613),(1713,1135033563759697991),(1714,12550643865),(1717,4746653365566915461945481910894726),(1718,579425459663930110099156189318),(1719,1135043460975173737),(1720,101167351988371),(1722,297137347494716231541116469282),(1724,132505044328583),(1725,828762946549137542),(1726,828762948495360138),(1727,136904768463029),(1728,66497856869815823421874316),(1729,136904768413877),(1732,8671005660219421343883),(1733,932346290217803914),(1737,62871780364736984255660168),(1739,124806650757288),(1743,1085463728873414798),(1753,11437499272096421175318),(1756,1053941280395296874),(1758,927840490828922958),(1761,75264524642109965081100456),(1765,8633913996085943459883),(1766,8043483057952845250653),(1769,9150620988537844391975),(1770,1085495067438088337),(1771,1441214007192444960),(1772,11437373171306787553299),(1773,9187564045425673085073),(1774,16980459747),(1778,132502896590993),(1779,413),(1780,96217737674904),(1781,30789479956497),(1782,9187564045424129581225),(1783,50032946708506),(1786,411078048925814595148352666896638757109794),(1790,8523413693231168536719),(1791,932345739991900206),(1792,544997681010171936),(1793,1121530463808970936),(1796,70730646931628243549544618),(1797,9298240003512141021240),(1798,4026990640),(1799,4026990624),(1803,8597218666330316988586),(1804,4026925088),(1805,11878760480),(1806,112443752355270242096021554),(1807,10884029392041627942946),(1808,842269349196734606),(1809,981863889644429391),(1810,432),(1811,3758489632),(1812,11878727712),(1814,6937153602761000305435512970862614),(1816,106394770402106484475428896),(1817,8633913992795529773222),(1818,9187523502580377649304),(1819,1139547609419391129),(1820,503637843795665278203456558679590902759458),(1824,827016490278240978391219429393),(1825,62128313196576),(1826,96723215973965194959642656),(1827,995410430440046736),(1829,127005942538409),(1830,206716307021912),(1832,12282282041),(1833,15975704552955713945614),(1834,1121528813870317752),(1835,8486322025807343861928),(1836,76472675437228434505547921),(1837,76472675473257231524511897),(1838,12323069112615382417487),(1841,10470162465),(1843,1693419987324821559),(1845,1117005969499996217),(1847,58830449360938),(1849,66498779238544706291048588),(1851,1504311682318065678),(1852,1116994974383554617),(1854,111829881506892948957519927),(1855,594245071879327059109264850984),(1859,108203104088588605979025455),(1860,127005942538286),(1861,9150639005135377129515),(1862,8855491099955487432747),(1864,981883686357368922),(1865,8855473096552094556231),(1866,614090803521155593098198638624),(1867,1116994972370542650),(1869,138555109343321),(1870,1855545174051389472),(1871,138552827641945),(1872,1585317101915709472),(1878,1135035761440448555),(1879,11142090152090762821673),(1881,1585329197415661585),(1882,1117010919316668568),(1883,9335174030110903435477),(1884,1035937327380496551),(1886,8486470661088258408595),(1887,1080981568514555993),(1888,1080972771884908625),(1889,963872585039945786),(1890,12349530272),(1893,1040432681274458250),(1894,100616052555921),(1896,9150512881256066572303),(1897,10537279627),(1899,1040432681274572938),(1900,12550643857),(1901,9187564045425672847533),(1905,8486484144393913065499),(1906,842273747645841542),(1907,74962256293718160435437736),(1909,13429720619805338624043),(1911,59485062437019639940397353020015870024),(1912,411078048925822023393198867443441444667426),(1913,9187559539076192723097),(1916,1117024663345430617),(1917,1117010367815032890),(1918,1117012562409136157),(1921,353),(1922,11745304721),(1926,12322934004626561294350),(1927,1360149213027319846),(1928,102264782405665),(1929,1035930730914758803),(1930,517946396431958042),(1931,1139544860908814445),(1932,102814606057617),(1933,481917599077490714),(1934,4169360520860974448654),(1936,10335953035),(1937,102814740168732),(1939,69520097640890996618215539),(1940,136901480038569),(1941,115461204156505),(1945,517964540790104090),(1946,15827824379233628250182),(1947,12765664862997775466522),(1949,1585329197147611168),(1952,777497074875149279111913291823),(1953,1116971880478548015),(1955,113810862383150),(1961,12765628834200420999194),(1962,104576326629737570555781146),(1963,7018293144695921571928420030791706),(1966,3948067152569081397327),(1967,124528251687765581851000857),(1969,50031738830877),(1971,32438814482449),(1975,284752808613717738307371589657),(1981,684626314170916880),(1982,12987642818566344540192),(1984,138554571628591),(1987,837768498012176429),(1988,75264524642103368145567896),(1989,13892968608),(1993,1135024764042739744),(1995,1585333595462623264),(1996,1121528812326477993),(1998,8855491099951259574315),(1999,10537296017),(2000,118761685672083),(2001,277330306866150144393750110242),(2002,1116994972370288697),(2004,4464621021529240764433),(2005,1117024661197946937),(2006,9150666037728257966112),(2007,138550948626493),(2010,10537279623),(2013,1080966170586767418),(2014,1080959577744703520),(2015,927827290380279867),(2016,8634004010904221769771),(2017,32438747373585),(2018,481918149437284378),(2022,1657386792527716369),(2024,136349106503713),(2025,3800385095994014294027),(2027,10470228001),(2028,8634112156672665083962),(2029,66526292607008),(2030,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa07ecfaf1589 0x5bc0b3816f0192 0x46e046816a8193 0x3260b78e630192) (w 0x121c01882151365 0x28040be8ce50fa2 0x59c0b58a8d0252 0x11442e9809102de)) (q (w 0x1ef451544458192 0x370c6f385ad0f1e 0xcdc2fd89570d2e 0x66c0cb81a50bf2) (w 0x139401c849d0982 0x3d408f81210062 0x5bc78289b30a0e 0xe5420984510122))) (q (q (w 0x3242578445038e 0x5bc41f80c91da6 0x48609a8156823f 0x5bc05685251001) (w 0x1f4435189fe815b 0x174c056821502af 0x1bc090886708a2 0xc40488ed302de)) (q (w 0x2b60b78c111e0a 0x71c056854918dd 0x324769809102de 0x219c0908f10815b) (w 0x2c3c1cd412182de 0x111625784ab0827 0x134c01d852501bd 0x111428d84130736)))) (q (q (q (w 0x47c76981b1038e 0xe7a01dc0ad0192 0x5bc60b80910362 0xc201dc0c90076) (w 0x1ec3c740ad9bca 0x2b141b78b3c8193 0x26e04d803081bf 0x49a08fc2990061)) (q (w 0x10440fd847901ea 0xe601c80c30182 0x2440b7817302cd 0x255c18f403b8076) (w 0x1f8410887d10d5e 0x2a344338be50ee2 0xfdc35187d08123 0x2b54546887518de))) (q (q (w 0x1d9c518839d088e 0x24416f80791312 0x21b40cd8a110062 0x2f845468ed3107e) (w 0x60c21f84510306 0x1cf421540919db2 0x390c41940c19bce 0x1a7c4f384ed104a)) (q (w 0x1052061c30d0076 0x11d2030c0610a5a 0x49e0038a7b0782 0x30240bc8c8310a5) (w 0x306a0b9c16f18a2 0x6c60038b0d18da 0x7ee4c98c191315 0x1f0a16fc72505f1))))) (q (q (q (q (w 0x1b8c3ea866505a2 0x2a6c3718bf885f3 0x1a9c49188d90a72 0x220433189550d4a) (w 0x13f471287251262 0x16642ba43c189f2 0x14e41af87851536 0x1d5437187970a7e)) (q (w 0x2fb2208c19f0d9a 0x1a240f78411054e 0x1f6c49888810782 0x1c943f58aa51bce) (w 0x13e427e84ed1c4a 0xf0611e84f31226 0x16b4312863d129d 0x104622c82790d12))) (q (q (w 0x38943928a9b0d25 0x217c4a2442b92aa 0x116c1478901037e 0x10ac0f382ed08d2) (w 0x104433f866306ce 0x383c11e83c1173e 0x13cc27c865d1226 0x1cf417889311102)) (q (w 0x13b433e8de70fb6 0x6c00e89a0851f 0x7b60f68eae85db 0xc2149c2930061) (w 0x744018421d843a 0xd9e37187dc83a3 0x22fa1e0c5db1251 0x104645a88b90c26)))) (q (q (q (w 0xde2215c3571de1 0xa2426e443f86ae 0xa264bf86cf0eee 0x44a222cc8509c5) (w 0x1b2c1e683650e8e 0x262457689930ef2 0x116413c8b4e86cb 0x1ddc11a8e2c879b)) (q (w 0x104620887ed020a 0xc2223cbf50061 0xdb410c44759f32 0x1ddc14483c08433) (w 0x12ae3138ee68783 0x1232257c3e306f1 0x184c711448d8b86 0x23fc72189468983))) (q (q (w 0x146e23589928a0f 0x16660c7818d04cd 0x3322262c55b0989 0x1d94463455b9046) (w 0x2cb22edc8bf1176 0x11847ae45f99672 0x24a44ac894b12a6 0xcbc6644625920e)) (q (w 0x1b647cb89068c7b 0x40670f81008cff 0x992344c2a305ed 0x24f2133c2671f3a) (w 0xb6c2ad46939c9a 0xc8c0b8455b83ae 0x1c7e15787f882e3 0xda3aac9511e55)))))) (q (q (q (q (q (w 0x1d54483475b992a 0x1e160ca8cbe8ecb 0x1c041c0c3d50701 0xc544398a991cce) (w 0x75c3aa47d19252 0x118472182d70062 0x1d5647c8929124a 0x1f76146846f13a5)) (q (w 0x1fe6276885f1df5 0x13b4279885f006d 0x237c73c85969003 0x155e03c8556904f) (w 0xf5e23083d70c59 0x1b8a2adc55b0061 0x18a2416c19f0a6e 0x3bc2314c5870b12))) (q (q (w 0x1b343b748358422 0x213e5dc88c8908b 0xf5a385c6a90e15 0x39442cb43d78f7a) (w 0x241c48181d70eca 0x217623082d68ecb 0x402255c4ab0061 0x219e1ab83550516)) (q (w 0x10fe39e843f07ad 0x21a67cb867f12b1 0x21c652780631835 0x232444889410e3d) (w 0x233442e88da8e3f 0x109462e8bfa90bb 0x161c2c487c0884b 0x219e43384c28f83)))) (q (q (q (w 0x262a43bc20d0685 0x3c3c442487997be 0x1aec018487b831a 0x220e14082648d77) (w 0x255a447c31512c1 0x225657e814d01c6 0x4a44948f55120d 0xe0a44cc14d011e)) (q (w 0x67c36686e30a7e 0x3f6c01b438386b6 0x114c22b8459077e 0x1c1f085ab082a) (w 0x228e2a9808e882b 0x1b645b184f90d91 0x1b263e084611c86 0x20d21cbc3970061))) (q (q (w 0x20d64a2892d10fa 0x2ee418a8e0110cd 0x24b443e88bf055e 0x1b3c6f3873d128e) (w 0x309c1d648678fda 0x3f6c5cf84ad09fa 0x10ec22c84791326 0x12b60978814875b)) (q (w 0x22be27684e90725 0x20e404a8035005d 0x1a3472183231212 0x35bc4b0808f115e) (w 0x165c60984ca805f 0x232415783150c9e 0x20540da839d005e 0x35bc3ee843316f2))))) (q (q (q (q (w 0x25844aa895b0ae6 0x1e746f387db129a 0x39ba017c7ed0f96 0x387419e85e516fe) (w 0xd5c36687b90fae 0xd63f687cb06aa 0x25610682410bc9 0xd40f781e70f29)) (q (w 0x8362b98e0f1c4e 0x33fc31682430595 0x16bc18e832106da 0x20ac40c882f0483) (w 0x1cc2165c3231066 0x1b8c3db45e5879e 0xf4c4d484f90c5b 0xf4e5cf8aed0832))) (q (q (w 0x313a13bc2770061 0x12da20cc9870482 0x208a346c6cd0fae 0x7546738309057a) (w 0xf8422c8b14857b 0x2c521f0c08f0e02 0x105404743df87be 0x23047a988b48f2b)) (q (w 0xf7c4f148239172 0x29c01843df8c0a 0x395405b8a84814f 0x226c2138a17169e) (w 0x315c6e144278b86 0x2d3c14e84e30532 0x3ada14ec5c3049e 0xa74305889b0a0a)))) (q (q (q (w 0x19bc1cd429d8b86 0x1a8c2bc89e48c0b 0x28b4104882c8c17 0xa2c1bd466f93c2) (w 0x22be7dd88cc9137 0x2cfa44dc3111135 0xa5430b48b38652 0x17c31d429596ce)) (q (w 0x144c4c184e4916f 0x109a3e7c5e30f9e 0x22f63518579053a 0x1f12284c50918a5) (w 0x15e414e47c5865a 0x183c5a5429d8d46 0x2dc71a83311a06 0x170c08a8c671caa))) (q (q (w 0x83404a811c816f 0x1f6470c48cb8ae6 0x2f6a3eccde70f7a 0x23562728a05090a) (w 0xcd2465c8cb0e91 0x170c14c8205121e 0xa66217815c840b 0x14c2217c19b0f09)) (q (w 0x14c62ca885f0a0a 0x12f42b386c10a2d 0x145e42f8a6f16b2 0x1daa360c9cd02e5) (w 0x13f428d47858d9a 0xaac1d583e48a37 0xb242d982b1054e 0x234c0df812b05fa))))))) (q (q (q (q (q (q (w 0x236445888d710ca 0xeae3f6879d0d9e 0x1604580050db5 0x2b9c73e46cf8032) (w 0x83c78a46db8212 0x2bb47cb875a91c7 0x3c5a3adc98913e2 0x147c45085e70cbe)) (q (w 0x1fac3d685350a3a 0x147e0df894c8a3b 0x239673e87631845 0x1ffc46d846f0fc5) (w 0x33429083488fc7 0x33671286d50552 0x67c3a887630565 0x17a42ff83fd019a))) (q (q (w 0x218445d8cf314ce 0x7040dc87eb0f5a 0x3c1466742b3917e 0x8021a4c991173e) (w 0x146c77743fd9d2e 0x15cc2d785390a6e 0x23ec47c8903120e 0x14863f6879d11fe)) (q (w 0x19f4272848518fd 0x23541e5838d0fa6 0x1b6427684b5184e 0x234c46d8fd90402) (w 0x1fb43e5898913e2 0x1312473c7eb0f5a 0x7145fd83fb05da 0x2e8c78686d909e2)))) (q (q (q (w 0x236c10088af074a 0x27c43b388d311ae 0x1fb43ce81931312 0x33bc36c895a87f7) (w 0x7aa262c98913e2 0x320429848e99d2e 0x337475987fe91db 0x15d432748f391b6)) (q (w 0x20e4248892a91eb 0x233474b817a8923 0x10a247ec8210ffe 0x1f4409490f9d36) (w 0x24560cd897c80fb 0x7720e5c1cb0061 0x75401841dd84ae 0x7360e6803083ab))) (q (q (w 0x2aa051c0a30061 0x9d401840ab84ae 0xa5e14b803084eb 0x8b2115c2570455) (w 0x95c14f422d84ae 0x75e0eb8030853f 0xc204ec09d0061 0x9bc0184097812e)) (q (w 0x9b6136803084df 0xc2054c0a90061 0x95c0ef42918522 0x246e594803083bf) (w 0xc248ec97b0061 0x95c37b491f964a 0x24b652580308def 0x2caa499c2571e4d))))) (q (q (q (q (w 0x14ac018493784ae 0x24fe54080308a57 0xc24a1cccb0061 0x95c5184967996a) (w 0x1e6e12b879a92d3 0xc24b7c2571595 0xd3c01849739952 0x25ee6498030869f)) (q (w 0xc24becafb0061 0x16040184225844a 0x25fe51e80308b03 0xc24c0cd7d0061) (w 0x95c63c49839b16 0x26366cf8030930b 0xc24c8cc2b0061 0x293c01849959b26))) (q (q (w 0x26966b680309337 0xc24d5ccab0061 0x5dc01849ad93ca 0x26c612b8dc282ef) (w 0xc24d9cc0b0061 0x95c49d49b59c42 0x9ae13580309277 0x19624dbc2571e25)) (q (w 0x95c597465984ae 0x222e44580309373 0x23aa4e3ca770061 0x28e401848eb84ae) (w 0x274e63e8030939f 0x2d924eaca3b0061 0x95c52f49df84ae 0x278e6f4803093c3)))) (q (q (q (w 0xc22e5c5cb0061 0x95c63449e597e6 0x17362e6803093db 0xc24f7ce170061) (w 0x95c75c49f3974a 0x27ee12b8ebc93f3 0xc230bc6170061 0x286401849e993d2)) (q (w 0x1c3e387803093fb 0xc2501ce570061 0x95c1224a059e0a 0x282e6108030848b) (w 0xc2507cb010061 0x95c33b46438c86 0x285e66680308cef 0x78a50cc2571f79))) (q (q (w 0x1a3c01841e384ae 0x7ce12b81f28d1f 0xc21dbc257076d 0x1af40184a1d9c12) (w 0x190632080308d7b 0xc21a6c34d0061 0x2840184a279962 0xc6e18d80308143)) (q (w 0xc23c3c2570f0d 0x95c4b2485790ae 0x2d605a803092cb 0xc2111c2230061) (w 0x292401843f587ea 0x53e0a78030945f 0xc21f6c3ed0061 0x61c0184a31970e)))))) (q (q (q (q (q (w 0x87e10f8030830f 0xc2113c2270061 0x1d0401841d983b2 0x289651280308e83) (w 0xc251ccce50061 0x38cc0184a3b997a 0x69e0d38030947b 0xc212bc25709b5)) (q (w 0x8ec018407f80fe 0x100e20180308477 0xc226dc5830061 0x123401845838c7a) (w 0x15962b28030891b 0xc2049c0930061 0x6c401842db85b6 0x18f67c580308363))) (q (q (w 0xc2222c4450061 0xba401847b58f6a 0x182e305803085d3 0xc21a4c3490061) (w 0x1f140184295852a 0x21c643880308f8b 0xc2102c2050061 0x2dc01847658eca)) (q (w 0xc615e8030816f 0x1f2206ac03b01a9 0x3622013c0c7004e 0x181434d40c7813e) (w 0x4a447142bd8b92 0x172608381670d52 0x15ea302c0490d9d 0x1022bdc5711cfa)))) (q (q (q (w 0x1b3e27684f510be 0x15b23e4c1070f45 0x6040c18ec112f2 0x9e413a816b005a) (w 0x15b639e878906f6 0x238e46b830711b5 0x2a6c71381b50d55 0x18f2355ce250e4a)) (q (w 0x1aac55a8a478302 0x16c43004a498152 0x38642a2862b06ae 0x4a44bf462b8432) (w 0x293e50287fe9497 0x3543ee8e971c02 0x235c4718de7042e 0xbc473c88df11b6))) (q (q (w 0x257438c874091c7 0x165c14184ed0082 0x1d02528c31505e2 0x294403d87290ada) (w 0x294605483151bce 0xa2c14383550d19 0x379c5dc8e0f0fb6 0x12cc1d7428b862a)) (q (w 0x1bd43e987570cca 0x15b4394468d8df2 0x250a2b6c0a31bce 0x90c30046f59472) (w 0x398c54686f48487 0x5f42438a0502a2 0x81c7a3460182de 0x1d5e1a98e188deb))))) (q (q (q (q (w 0x2a418a86ab14a1 0x294617888e3044e 0x1a8c5288e0112b5 0x2424364894c94a3) (w 0x379c3c487bd12b6 0x294635185d914a2 0x382a52fc16f0c79 0x1a8c18a80d509e6)) (q (w 0x2946351896114a2 0x246c2ea85f30c71 0x188c6bc802d039a 0x3ebc571827512fe) (w 0x1a8c5dc8e0f04f2 0x736054831514a2 0x295467784ed029d 0x4a409a814112ba))) (q (q (w 0x2a4295897f0e82 0x1e5c2bb87368a57 0x11543668a9b073a 0x9f4392879d06aa) (w 0x383c23d809904f6 0x20545dc8e250fda 0x25044a68deb037e 0x73418a88e11122)) (q (w 0x73652886a30bb2 0x3a6a2bbc0911df5 0x118c54689930302 0xbc4355871f07e2) (w 0x1c946f3873d062a 0x3ebc18f83f19c4a 0x294430e89091c1e 0x1a8c0e688e1062a)))) (q (q (q (w 0x10408486e88bab 0x6fc04882fb0e36 0x25044a688151fa6 0x9f43928faf1212) (w 0x2ee47128e0f04f6 0xbc447085d51bd6 0x7360e683150d46 0xd040b280790fc1)) (q (w 0x89c30043418252 0x19d419e83448bab 0x1c6c17d81090682 0x38944c587250b6e) (w 0x23844a0894d037e 0x16de18a80d502de 0x16da1a0c3410689 0x175406a84f30d46))) (q (q (w 0x398a0e6c2f1039a 0x9f41a04345951a 0xbec70682f70212 0x25821a0ce250e4a) (w 0x26f20e6c6a3039a 0x5443c7425d84ba 0x1a6c61e84e48b6f 0x41450288208bab)) (q (w 0x9d43ff81b505f6 0x1c947138279051a 0x4243ac45f39c4a 0x26ec17e8dd9031e) (w 0x19d619e8639837e 0x32042898c770735 0x26ec02386fe8e3f 0x1bfe43288d7142a)))))))) (q (q (q (q (q (q (q (w 0xd5c31c887d1c71 0x313c16986ff055e 0x1cf414089871136 0x389439287171bce) (w 0x192231cc7ed0f96 0x17522c5c58b0b0a 0x34438545d58a1a 0x640c782370436)) (q (w 0x2a6c17b82fb008e 0x11e0df8a151376 0x2a6c1aa81b71c71 0x235c43e82af06ae) (w 0x86e1408d0f008e 0x11e14080471a1d 0x17cc14680970ffd 0xc3c37f45f39c4e))) (q (q (w 0x6ac14089871136 0x379c39e88d311b6 0x1b0a37fce250e2e 0x28546ec82fd0032) (w 0x82471c86c7037e 0xc3c0258343031e 0xa0410d836f0622 0x66157858b01aa)) (q (w 0x167c45085ad1949 0x13a4272839d090a 0x23822cfc7ed0f3a 0x291c7d7470b8d46) (w 0x86418988391c32 0x17644aec0a90d56 0x162c71286d50d46 0x1c2c15787ed0f96)))) (q (q (q (w 0xa3404b8814937b 0x12d43158e270d56 0x24242308e430db2 0x162c4de894d12b6) (w 0x1e243de86d50f96 0x17646f38e250fda 0x18ae38582af0d46 0x1042cfc50d0b3d)) (q (w 0x18e441c81bf0d57 0x313c5d6830d129a 0x379c39e867d05e2 0xabc3f687cb0b16) (w 0x1da6094876894a3 0x18ac37f8a5112b5 0x18ae35181cd0bb2 0x5443ff8a010475))) (q (q (w 0x1bfe0b7806d02fe 0x216c4ff80970c5d 0x29460b781510492 0x1a8c178822702f2) (w 0x644ad4a558c56 0x1c9438b8de70e7a 0x1fb43e58e250daa 0x1e5c24988f494c3)) (q (w 0x124e36686c70d86 0x18ac52a8a610e15 0x1a8c0e6867d0bb2 0xb34528462b863e) (w 0x22444a0895b1256 0x389436a895c91eb 0x1fb43e582af0b16 0x1b0c10781c892bb))))) (q (q (q (q (w 0x167c0208dd90212 0xab418683131072 0x24ac0df8a9b05fa 0x1c5c1788891129a) (w 0xabc2c58e250e4a 0x1abc0e4c7ed0f96 0x1764351870b12ba 0x19d24aec31f039a)) (q (w 0x389c4dd82d30622 0x389439287171c32 0x101c135863a8ceb 0x69a135c60708e6) (w 0x41416f41a78526 0x124441c877b0626 0x216c59c840085bf 0x123c16f8a471f5e))) (q (q (w 0x100647082af1256 0x72635781c911c1 0x7344ae8a5f0d46 0x2f0c57c477b863e) (w 0xcce19985d492bb 0x2a6c1ab81bb0d99 0x1bec18989cb151e 0x38943928de70e7a)) (q (w 0xabc3f687cb0b16 0x281419984ac8377 0x253449581bb1072 0x1fb448487cb1122) (w 0x2a343b84333855e 0x1c2a37dc18102a2 0x73435786a30666 0xbc431581a70ef6)))) (q (q (q (w 0xc7c17882270c02 0x89e62d8838834f 0x69c35181c90399 0x235c5e788cc834f) (w 0x69e0d3831e8393 0x20520e6cfaf1395 0x13cc1b243339bd6 0xff47d48a4e8c57)) (q (w 0x22bc46d88df104e 0xfd4546891487fb 0x1dee0c081510302 0xd540f3818d0201) (w 0x383c7138a9b06ae 0x1f2c2c58e250e4a 0x12ba080c2af0fda 0xc441878219111a))) (q (q (w 0x1f2c2c58101062a 0x38943f6873d0daa 0x28020f3c2af1bce 0x12be0c087e902a2) (w 0x6041fa815118dd 0x5442518166904f 0x79c38549158302 0x79e0d385950bb2)) (q (w 0x272e0b7831b0c01 0x272c7318a051fad 0x212a0f3c1e71397 0x380446d484b99b6) (w 0x1e92500c1e711be 0x1fb4188830f06ae 0x24f44ac8c4f130e 0x1a8c4ad47a5911a)))))) (q (q (q (q (q (w 0x1e940f38e01149f 0x16542ec8a01055e 0x1db23d2c1e7034e 0x270c78a837104be) (w 0x162c0c68b6b0252 0x1c943e581071536 0x35471287ed0f86 0xc54385825f855e)) (q (w 0x229a3b6c7a503ce 0x237c157825f06de 0x1db60f387a50eda 0xe4c26583811fb5) (w 0x224440a80910082 0x130c44e827b1f5e 0xbc418a8bb90d46 0x1cf430e81e70b2a))) (q (q (w 0xe060d38de70fb6 0x1db41c086a312c1 0x132e23d8c9c8703 0x1db608481bd05f9) (w 0x124a3d2c31504bd 0x1e944b044938412 0xe040f3870b0d46 0x9ec1aa887883cf)) (q (w 0x2ee470788851df2 0x262a1c0c315189e 0xe0477c8fdb07aa 0xc541788041189e) (w 0x236c1d188cc8703 0xf5636982fa8747 0x38da0f3c1e7063d 0xaf434f46d38a22)))) (q (q (q (w 0xa043ec42bd8a22 0x219446d88cd115e 0x21e60a0897e8f4b 0x340c477811f0901) (w 0x100402048a7974e 0x79c17880a911da 0x10060d386af0d46 0x864448843f12b5)) (q (w 0x40436a87cb0b16 0x379c71287ed1212 0x16542ec88e1055e 0x1a8c0f3867d034e) (w 0x23d420189f29387 0x270c37f816f0492 0x23d635786a30802 0x261c44d830f07c5))) (q (q (w 0x22444ad83e3989e 0x1cf43e582af0b16 0x16542ec8de70fda 0x79c0d3870b0cfa) (w 0x63c2494a018d46 0xc3c18883430096 0x1db42c5825f06de 0x1fb439286d50f96)) (q (w 0x124e15780d51c4a 0x1764528ca0111c2 0x295635181a70b2a 0x16542ec8a5111e9) (w 0x139247ac6a3034e 0xb7440a495f92be 0x178c0c3831304f2 0x13b428685131072))))) (q (q (q (q (w 0x3ebc227418792be 0x15ec4138d030f9a 0x10415082df0bd6 0xabc178892b030e) (w 0x1abc47a84010e16 0x61e0d381e70d46 0x3c47318d7f1b01 0x11144778e47086a)) (q (w 0x17d45d388a7015a 0x5bc01d82a10bd6 0x170c3518401030e 0x61e0f381a711ea) (w 0x395402b833109c5 0xabc16f82dd8a22 0x1b44348870b0082 0x23d435786a305e2))) (q (q (w 0x257a21ac1a703ce 0x9ec06044458a1a 0x25044488839044e 0x1042bd82a08183) (w 0x1fb43e580c1088a 0xbc447089091256 0x1abc35181e7034e 0x30621a818711ea)) (q (w 0x5fc16e8ddb0ffd 0x176424944359e22 0x61c06084350b2a 0x3060f381a711ea) (w 0x26f20c3c0a911d9 0x312472a443594aa 0xb7c2bd85110f9a 0x10438582af1256)))) (q (q (q (w 0x1b4434880ed04f2 0x10d435786091db6 0x1a8c0d381e705e2 0x28044e140ed8182) (w 0x2ab470142df81da 0x9e414d82390cf2 0x3b416f824f1db6 0x6b435181a703ce)) (q (w 0x39cc73140ed8182 0x11ec12684a701e2 0x3b6c12888ef0ace 0x79c2008a55049e) (w 0x5bc06086a3034e 0x45c70142df81da 0x8e40af8679113e 0x93425380f11cc6))) (q (q (w 0x3b6c12888ef0536 0xb7c47a85c3049e 0x3040d680ed02de 0xc7c35181a703ce) (w 0xfec47380408183 0x30446c82f1119a 0x389c27d806881db 0x166c310861f1c32)) (q (w 0x19a4533839d0bfe 0x1a944688a1d040e 0x1e7417880ed0152 0x235c46988650fda) (w 0x226c47188d91fb2 0x3046f3873d11b6 0x292c78a406991c2 0x1a94076ca1d040e))))))) (q (q (q (q (q (q (w 0x251208bc0c105e2 0x253c4a989010d92 0x57e6f387bd0f12 0x1e8a0d3c8671295) (w 0x70c069828706aa 0x36cc7138e0f031a 0x162c71287251536 0x226c3f687cb055e)) (q (w 0x3ca069cde70e7a 0xc4c49485030742 0x118432280d30d06 0x379c3c485211e76) (w 0x192432784b30b16 0x309c15787ed0f96 0x69c2b987eb0f5a 0xa0c31241ad85e2))) (q (q (w 0x25473f41ad835a 0x240c5a2866316c6 0x309c0d689590e92 0x1e746f387890692) (w 0x193c25987eb0f5a 0xbc40d385730c92 0x57c15787ed0f96 0x6040a88a44812b)) (q (w 0xb34418885307ea 0x24044a289230376 0xabc2c58881129e 0x333a0afc7ed0f96) (w 0x13b442389930122 0x21ac47c84e5059a 0x1fb43e5858b1332 0x13c437187d4834f)))) (q (q (q (w 0x139418780411c3a 0x19142768c2701a6 0x12cc0d38f3b0db2 0x15cc3278649090a) (w 0x1eb46f3878905e2 0x1f2c157858b0fd6 0x17920d3c67d0fda 0x153475080f30a6e)) (q (w 0x248418784610db2 0x40428388ff087e 0x379c3c481a710fa 0x1fb43e582af0b16) (w 0x251a0d3c15f0cfa 0x1eb43ce88851196 0x1f2c157858b0fd6 0x19f40af81a70fda))) (q (q (w 0x30408b86a5012a 0x4ec07e409580d2 0x30401740fd8252 0x13b452680d2805f) (w 0x379c3c48f3b0c8a 0x197c32787eb0f5a 0x1fb43e585730c92 0x25544a68909055e)) (q (w 0x3f44bf802f12b6 0xbe03480c1012a 0x1a406082f101d9 0x209c41c40d3805e) (w 0x242449584c50376 0xbc0698891129a 0x1562017c069012a 0x2edc03c8097199e))))) (q (q (q (q (w 0x1f2c4c487671332 0x1a6157803b0fda 0x1a435280fd02cd 0xbc0b786ff0c7a) (w 0x1d844a3402f8182 0x25607e897e80d3 0x1cf426180e51589 0x30471286d51bce)) (q (w 0xac40fe40d3855e 0xbb4072c3e50df2 0xc3c1338f0f046e 0x6fc2d785b31bae) (w 0x4ac46c88db0356 0x219446988d71fb2 0x1c5c6f3873d05e2 0x1fb43e5879d1c4a))) (q (q (w 0x1aaa076c02f0182 0x20c431c81bf061a 0xbc44a789450436 0x162c3928de70e7a) (w 0xbc07687cb055e 0x30471287170fda 0x38045d689530cfa 0xbc6f3873d129e)) (q (w 0xdb454d40fd8182 0xabc54a81bf1fba 0x6f43b18000822f 0x57e44d8f0f033e) (w 0xd541ab8117128e 0x84410a8a9510f6 0x3b4157858b01fa 0x1c9438b8de70e7a)))) (q (q (q (w 0xbc3f687cb1c4a 0x193c1688c0081db 0x41c78784d907ca 0x6fc39b85b30212) (w 0x4ac46c88db0756 0xbc446988d71fb2 0x1f2c3ce8e250e2e 0x3f601780c10fda)) (q (w 0x251400c8315008d 0x1c5c6f3873d129e 0x1f2c71286d50e4a 0x3f401780c10fda) (w 0x85200cc0ed01aa 0x3f400c8047990e 0x6601780ed01aa 0x45c4a640ed91c2))) (q (q (w 0x3b40d3c95501fb 0x1c5c392802f0032 0x3ca00cc0c11c4a 0x1e7c1fe402f873a) (w 0xbc473c85f30082 0x236c00c80c10af2 0x22bc55d80f281db 0xfb40008201119a)) (q (w 0x6b600c80c111b2 0x23cc29183ef1239 0x1f620ddca4719ba 0x2334457876f0a9a) (w 0xaf420b81bb0402 0x43528821091e 0x17cc186830f0626 0x165417881ad0082)))))) (q (q (q (q (q (w 0x1e0c6f387890032 0x236c46988651312 0x2162076c0ed0cfa 0x34c55a8359122a) (w 0x6b62ca8101062a 0x20cc04d85510fe9 0x217c389853109da 0x13b41b2409b8a16)) (q (w 0x10444b865f0d36 0x15e4178843b0136 0xabc2c58de70f12 0xc4c18687ed0f96) (w 0x4920ddc5950202 0x281428688470302 0x4964358825059a 0x13b410c802f09d1))) (q (q (w 0x1e242308f3b087e 0x379c09287fb062a 0x1fac3d68e250daa 0x1fb43e582af0b16) (w 0xbe0808313061a 0x1ec41989970c21 0xc4c18680c3005e 0xbe0dd85950202)) (q (w 0x20cc4c98a05199d 0x1a6c27683651e76 0xbc02088970cbe 0xbc400086a50376) (w 0xabc2c58de70f12 0xc3406087ed0f96 0x6b42ca81010626 0x28e2017c01901da)))) (q (q (q (w 0x30e04b816f068a 0x5bc4258a8d10e9 0x41c2f086da81db 0x3c5406f8f37009e) (w 0x64473e89890f06 0x1fb43e580d5091e 0x1a940768c87009f 0x2edc051809d012e)) (q (w 0xbc00c85950dfe 0x1ae206fc8e1005f 0x242441c843f140a 0xc546f3889101db) (w 0x26c4ad81010626 0x4041898de70f12 0x1ad204dc5790b2a 0x216a04ac0c1012a))) (q (q (w 0x209c278854d0a7e 0x20e479d86d9087e 0x254092c7891212 0xabc2c58de71122) (w 0xc3c18a87ed0f96 0x1044ad81010626 0x165417881ad0136 0x37c060802f0032)) (q (w 0x63c43d402f9396 0x15c7c386cc812b 0xd94276876f1c6e 0x19dc02086a511a2) (w 0x21942ca87a50876 0xaf420b839511a6 0x236c4df8e79061a 0x20844708de70e7a))))) (q (q (q (q (w 0x26fc7008bad061e 0x15e417888db1136 0xbc6f3873d0032 0xa0432e409b8182) (w 0x6040b440df929e 0x34c443780790377 0x1cf414089bf139a 0xd6471287171bce)) (q (w 0x2bd20e1c2f10c06 0x25645dc83810122 0x85409481c310aa 0xbc4301835901be) (w 0x37e6f3873d0b2a 0x379c39e83e3129d 0x1fb43e582af0b16 0x70e7128717012a))) (q (q (w 0x162c6f3873d02bd 0x1c5c04a87ed0f96 0xd5410a82111c4a 0x57e1578a9506ae) (w 0x60472d806b001d 0x32e45be88330f1e 0x2bb422c84ed0d9e 0x151c492851d173e)) (q (w 0x4a42bc80e90d4a 0x14743a6406b80f6 0x104352892507ee 0x240c39f880f0122) (w 0xd640af885500d6 0x84410a8a9506a6 0xbc406f867d0386 0x1e0c71287170b2a)))) (q (q (q (w 0xbc00c82af1312 0x89a035c09b0182 0x4a436a865b0376 0x3e044e68079042a) (w 0x26c0358955055e 0xbc0608e250e2e 0x179c5ba860480d7 0xd7c1f285ff04c6)) (q (w 0x16ec3318109020e 0x399c687868b0512 0xbc446f8e791df6 0x1f6c3de873d0fda) (w 0x1eb471287171bce 0x30446c88d30fd6 0x1a9401c409b8502 0x2afc115808d00ca))) (q (q (w 0x1bc72d8e590242 0x3c440b1806d0a92 0x3a4466403982de 0x14d42a3848f17e2) (w 0x2afc3528e5911a2 0xe4369851100ae 0x5fc3ff809b0862 0x15e4788806d02f2)) (q (w 0x236406a803b02de 0x1ac00c88db0182 0xbc7128717012a 0x41c0db87a28073) (w 0x1efc787835506ae 0x85454a8065808a 0x1c5c0b986c10422 0x1db43f687cb0b16))))))))) (q (q (q (q (q (q (q (q (w 0x3047128725055e 0x13a037c28101aa 0x1fb43e5892311ca 0x1944e6404f81aa) (w 0x13c1088215152a 0x162c38b82810d4a 0xabc3b687ed0f96 0x3540608e250e4a)) (q (w 0x13c023894e809f 0x642ca80950072 0x3040178e250e2e 0xe6470801980d6) (w 0x64035806f12b5 0xbc7128717012a 0xbe29280198072 0x1494470403991c2))) (q (q (w 0x11942ef8442809f 0x19639f8fcd0106 0x1ae20f84bb0ea5 0x165a037c31b0b6d) (w 0x1dec04887f50a02 0x15b4512878e8137 0x1ec1788fab0e52 0x179c1f9854081bf)) (q (w 0x199a074c2110e2a 0xbe437989cd020e 0x12ec07485fd0c42 0x1c5c4c5899d0b72) (w 0x3a63f587ad1c4a 0x1a4c4ce85b90d19 0x379c3ed84f31cce 0x6dc18a89890ef2)))) (q (q (q (w 0x389438b82111e1e 0xc54687835706aa 0x1f9a083cde70e7a 0x1ef427987c101d2) (w 0x1ec03740e99bce 0x486286885e80df 0x25844a08d6f0515 0xe44ad88910032)) (q (w 0xa0c020415f805e 0x383c1468faf0136 0x37c44789611c4e 0x26e01782f102be) (w 0x26c4ad888f189d 0x37e4e5809b805e 0x256c4b083071299 0xbc04d80d5111e))) (q (q (w 0x2584074810682bf 0x1c5c04a888f01aa 0x57c2ca81791c4a 0xbc060817301be) (w 0x256c04d80190072 0x127c5ce409b805e 0x37e33585430a1e 0x642958403139d)) (q (w 0xde2074c02f0072 0x6147d78815051a 0x12c409941078302 0x2db45478bd70e0e) (w 0x41c11388391d3e 0xbc431e80e90082 0x379c3c4873d0072 0x250444889890ef2))))) (q (q (q (q (w 0x89a074c02f12b6 0x131441380910d72 0x24244ad80190882 0x3472083c02f01d2) (w 0x41c0208ba30882 0x25344ad80e91212 0x26243b3801905e2 0x732083c0c1005e)) (q (w 0x379c44880ed0122 0x71418782fa81db 0x3b402084f5024a 0x205404b8275036a) (w 0x10fc36c8279051a 0x3a44848e4308c2 0x26243c487250ece 0x25044ad8de71c4a))) (q (q (w 0xbc01c82f11122 0x41c2ca809b0cfa 0x25547ee894c81d3 0x389438b895b0502) (w 0x304074802f0072 0x1d8c1ff899281db 0x263c3b785e9008a 0x6f417980410366)) (q (w 0x3c3c090874f0dfa 0x24240cf86c70d9a 0x25544a08ead139a 0x10fc1aa83570622) (w 0x89c74e87170f5a 0x1fac4488987189e 0x641788de71c4a 0x26c33e802f0072)))) (q (q (q (w 0xa0407685950182 0x116017895b01d2 0x5e4243882710b5 0x37c1da40e982fa) (w 0x37c093854a81bf 0x1f0a06fc0790c5e 0x1ba41b783550f92 0x2dd404285ff0efe)) (q (w 0x6f44a680df1212 0x3c3c3608fdd036e 0x256c7c0824910b6 0x1ef40b982111282) (w 0x1c5c04a86d51bce 0x26c07480d51c4a 0x30400c8039005e 0x1140be848702f2))) (q (q (w 0x203c03781748033 0x28ec4bf402f82de 0x9c64e40398152 0x2e7a013cdd508f6) (w 0x1b3429f873108d2 0xa9c3ff884315c2 0x13f438d8a05095e 0x7ec0da8e9709f2)) (q (w 0x1c9413c823d147a 0x38945dc8e0f0e7a 0x30400c80031bce 0x39e446f88d310ca) (w 0x1d02022c6ff05e2 0x2a439c8b111462 0x1b9c279810c80df 0xd5c13c86c703f6)))))) (q (q (q (q (q (w 0x1c6c00f80d31772 0xabc3e18e250e4a 0x9e451e401f8032 0x1c6c5dc8085836a) (w 0x474106409b8182 0x254c446894b0ae6 0x187406983570136 0x1e7471287250006)) (q (w 0x1f2c2c587eb0f5a 0x30402282af0fda 0x1144e581ad0032 0x6fc4b540458a4a) (w 0x219446988d706be 0x3c540c18c108137 0x26c54d82591a92 0xc547078deb05e2))) (q (q (w 0x9f413d8e250e4a 0x26e0a580451772 0x37e3ff857703f5 0x3a602086a50fa1) (w 0x3a404886a5100d 0x9640cf8f150ec6 0x2a6c2c5818d037a 0x165406f8355055e)) (q (w 0x37ac30e82f10136 0x379c3ed898913e2 0x1fb43e58e250e4a 0x2ee413e827b04f2) (w 0xc5400c8e0f008a 0xf941e98a668137 0x1b342da80210a7e 0x4ac16480d1054e)))) (q (q (q (w 0x234c46c8fd91086 0x2a6c17d871b10ca 0x3041788a57037e 0xc5470780190c3a) (w 0x1fb43ce8e250e4a 0x9f413d87eb0f5a 0xe0c42140d19772 0x7a06fc86511a6)) (q (w 0x854426883b019e 0x37c1ac83551b66 0x13e427e880102b6 0x3440fd828f0a02) (w 0xc5470780c10136 0x3894392898913e2 0x9f413d82790032 0x9a00fc0451772))) (q (q (w 0x7c29240278132 0x22a41aa877e803f 0x241c3338fd3010e 0x60c02080271bb2) (w 0x374c446893d0122 0x9ec13c894b05e2 0x26e13f881304fa 0x21647b184411251)) (q (w 0x252c55381170136 0x237c17880731ba6 0x1c5c0228e8b12a6 0x7c71286d50e4a) (w 0x39aa039c0190182 0x37ac39f89cd0aae 0x1c5c048881304fe 0x172455c409b9c4a))))) (q (q (q (q (w 0x37ac7138db31aa2 0x1043b6888d127a 0xabc712872505e2 0x67c3b1892881a3) (w 0x1db406883110d4a 0xd5c1aa809b0082 0xbc406982af042a 0x22344a9893d11be)) (q (w 0x389439280451d16 0x52c03980c1003e 0x34c29240738a4a 0x237c039885906b2) (w 0xe74265401f803e 0x5fc39b81c90ffe 0x97c039c8d71fb2 0x26e06080d50032))) (q (q (w 0x5bc788854f00d9 0x97c29240d1803e 0x11400f831501a2 0x237c023852481a3) (w 0x30400f817301a2 0xa9c1af401f808a 0x78417b81e5008b 0x8f451e8177036a)) (q (w 0xbc47078e2704f2 0x234c43280030182 0x149471287250032 0x52c25788210626) (w 0x1e6426f8040808f 0x9e43bc8abf073a 0x316c4c485cb0b4a 0x12bc29288210af2)))) (q (q (q (w 0x30417880470b86 0x11e00c801f0006 0xf44068cc290b81 0x7841648d4703ca) (w 0x9e451e8177036a 0x383c713835d06b6 0x219433e80030c3a 0x1e7446b88d911a6)) (q (w 0x7c06085250fda 0x1ffa06fc2f10032 0xd745028e19050a 0x37c189811d1042) (w 0x1e743e585251fb2 0x187406088d70fda 0x234c432801f0cfa 0x37e02388430032))) (q (q (w 0x13b455f86711711 0x1a942bc81eb0b96 0x30402380df0a4a 0x11e00f80190006) (w 0xbdc11e827d0089 0x38943928e0f1c4e 0x82c13d89ba808b 0x1141ad802481bf)) (q (w 0x3f6408e8e0f1c4e 0x219433e80190c3a 0x1f2c3ce81bf11a6 0x389438b80df0fda) (w 0x30446c88d7003e 0x144c7c440258a4a 0x183463381f5057a 0x169c0f989b10f0e))))))) (q (q (q (q (q (q (w 0xf3471340458b86 0x13b418680e99326 0x1142bc8977124e 0xbc402380250b86) (w 0x9600f80190182 0x389a023c8770239 0xc0608a9b010a 0x21600c8e250e4a)) (q (w 0x118c0208e5d0731 0x24042ea8151045e 0x2034523818107ea 0x20c42118a0510a6) (w 0x30417889450432 0x1d9c71286d50006 0x1f2c157858b1312 0xc3400c801f0fda))) (q (q (w 0xd402340ed8626 0x1e7471286d50ae6 0xabc2c587eb0f5a 0x11e18887ed0f96) (w 0x3b8a083c3f50df5 0x41c52b8ad10d4a 0x19f430e8047105e 0x6400f8e250daa)) (q (w 0x1c72083c0850626 0x20644d082fd0b3e 0x41c0c6819110fa 0x214186831301da) (w 0x389439282f1055e 0x7c01287ed0f96 0xc3470140858a4a 0x138c0da86711536)))) (q (q (q (w 0xc2bc85cb0b4e 0x21429280ed8b86 0x9471287250182 0x2482042c01f0032) (w 0x3c54083c7630d4a 0x6f41aa82591572 0x383c713818d037e 0x162c71287251536)) (q (w 0x2143f687cb055e 0xdb4025410d804a 0x4246ec86750d86 0x20c4156859f0082) (w 0x6fc08b82fd1102 0x1b54392871705e2 0x1f2c157858b1c4a 0x12e189830d0fda))) (q (q (w 0x273452e801b020d 0x2a541ab836d033e 0x251443e82111e36 0x43418783110096) (w 0x1c5c06082af0b16 0x943f687cb1c4a 0x6e2928085003e 0x21400d8ddd0089)) (q (w 0x7c00c80c105e2 0x4141ea84de8037 0x3cd441440259042 0x940768f6f0e46) (w 0x341430685130082 0xc3419886a50d0e 0x2e2470184ed07ba 0x6d41ce84e30ce2))))) (q (q (q (q (w 0x169c02285a51416 0xc06082f10af2 0xe00c801f0b86 0x235c04d80df0239) (w 0x219446986ff1fb2 0x5cc33e80190c3a 0x1e7471287170182 0x6c00f87ed0f96)) (q (w 0x1e7404d89ca803f 0x272a012c01b0fda 0xabc012836f152a 0x6c0608173003e) (w 0xe29280030a4a 0x2924484401b91c2 0x34c7d7896107e2 0xc00c861d0036))) (q (q (w 0x7c07e801a803f 0x3894392871712aa 0x253200fc0c10006 0x832012c891008e) (w 0x1fac3d681011122 0x1fb43e582af0b16 0x187400d8955004a 0x19f406080030032)) (q (w 0x69c00d401f803e 0x389438b8725003e 0x1bfa00fc0c10006 0x7c06a801900e6) (w 0x9606087ed0f3a 0x9407e89cb003d 0xc71287170e4a 0x7e060801f02e6)))) (q (q (q (w 0x280a012c2930ef9 0x1102023c475116e 0x1ac576404b803e 0x3a6c18c898b1326) (w 0xd5c7d78355104e 0x25344b083150986 0x1f6c39e82f11122 0x1ae00d80031bce)) (q (w 0x2443668b091029 0x264c29c8e9f0ed6 0x11c41c8459173e 0x3ebc1aa8279104e) (w 0xbc41bb8e2706ae 0x224400d8de70e7a 0x1ac220892b1282 0x11e0018019003e))) (q (q (w 0x386468c80eb15d9 0x3ebc42d8cd11672 0x11c1898839104e 0x1bbc44889411256) (w 0x110400d80031bce 0x1ecc4d4401f803e 0x376438a8f5d0cce 0x24401380411212)) (q (w 0x24ac7b1885b0306 0x9e413f88150096 0x3f740df80df0fc2 0x25544488ead129a) (w 0x1c9438b861d05e2 0xc3f587ad1c4a 0x6400f801b0182 0xd02013c9cb003f)))))) (q (q (q (q (q (w 0x3f740df837106e6 0x3540b78941129a 0x1c5c0b9801b004e 0x7c06080031c4a) (w 0x264c19f898a803f 0x3ebc1aa88271d36 0xc54261884f06ae 0x1874178889112c2)) (q (w 0x379c39e801f0b2a 0x9e00d80030032 0x258444e87091029 0x34c10a8faf0252) (w 0xc6f3873d12aa 0x11e00d80270182 0x10425b833f0e01 0x205436680910fae))) (q (q (w 0xd5c7d7835504fa 0x213c44e88911282 0x187417883150986 0x1cf400f85950032) (w 0xc6f387db0f12 0xc00d804712c2 0x11e4e58027804e 0x6dc4c581ef14b9)) (q (w 0xe2c689404b862e 0xa9413d8fa30d9a 0x1992035ca951c1a 0x1ea43eb85bd0716) (w 0x1ac1ab83550d9a 0xe4c733868b0096 0x379c3ed88911282 0x6c12f8211062a)))) (q (q (q (w 0x7c2ca861d062a 0x35401d80030032 0x9c0608173008e 0x812013c00312c2) (w 0x10142294047891a 0x264c15084590d6a 0x13b408189e70a22 0xc4c72a82291072)) (q (w 0xbc400d8101061a 0x13dc2e185950006 0x7c00c80c10af2 0x3a7a025c9cb004e) (w 0x9e407483db104e 0x647078e271f5e 0xc0258027003e 0xa4c14b889280d7))) (q (q (w 0x19ac336839b0bc6 0xc3472a8e03182a 0x9c00180c100d6 0x1ae025801f0032) (w 0x3c473183f50c01 0x12c035803b008e 0x6400f800305e2 0xcd440a4047804e)) (q (w 0x15e47138a7f04f2 0x12e6f3873d13c2 0x22441ab89f51a21 0x178c13c8e1912aa) (w 0x3054335839b082e 0xc3c1888e551c06 0x1eb400d804b061a 0x15e42b8861d0fd6))))) (q (q (q (q (w 0xc00c804713c2 0x30401382f1003e 0x11f416e84868097 0x340c124817d0536) (w 0x6c68885fb174e 0x12c0b987eb0f5a 0xbc402389e10ae2 0x7c06080030032)) (q (w 0x143c4554003804e 0x6622c85671efa 0x6e0cd819509ed 0x159200fc0031191) (w 0x7546ff897b0572 0x5ac0c181350e82 0x2ba013c97f0152 0x7c4bf80271786))) (q (q (w 0x11e35186af138e 0x8c1ce83ad1321 0x10cc2d7859b0ffa 0x22fc4608cf30fba) (w 0xc45d88c3118e 0x1eb43f6879d1bce 0xe5a011c0470fd6 0x12e294891b081a)) (q (w 0x8c035c0a7015d 0x1af44d94023808e 0x1c00481d51bfe 0x9e512802680e7) (w 0x1ac042c525003d 0x2322011c023008e 0x1ae00180478d46 0x26e01180a90ab6)))) (q (q (q (w 0xd94060c06f1171 0x1e7c45d80411436 0xc04d85790956 0x1adc01185950876) (w 0x8c054855b0006 0xca414a81888047 0x9c4e38983065e 0x2a403586a302d6)) (q (w 0x16cc3c2409b8046 0x17fc2cd8a8f0aa2 0xe7440f87fd0bfa 0x19a4523818314ce) (w 0xb3450e8841040e 0x22ec43080010d4a 0x27c467988c11186 0x22fc6f3873d1312))) (q (q (w 0x232405487ed0f3a 0x26c00188b10c7a 0x11e4038899481a7 0xe5401f81890522) (w 0x1ccc640816b004e 0x35c30b800b0e3e 0x25fa01fc7c50152 0xfc038c9a50afe)) (q (w 0x1f9201fc00b0d4a 0x4a47d78e190dea 0x37e054816d004e 0x2a439c88791285) (w 0xfc06f88e081d3 0xfe06980230136 0x26e00188c90a4a 0x1a72069c21f0c85)))))))) (q (q (q (q (q (w 0xc242728b910ca6 0x624510832f0a1a 0x5ac0138b37141e 0x2a4381816d0e82) (w 0x1c418f800b01d2 0x26c00580e9063e 0x3a22013c023007e 0x266c13a86370652)) (q (w 0x207a01fc1d70f8a 0xd9442086cf148e 0x21842ca843b059a 0x11c2bc80c11176) (w 0xdc00188b11186 0xfc0138023030e 0x1c601180270152 0x26e00188c90a4a))) (q (q (w 0x62407d836b02b9 0x2fc53c82b90906 0x21c44f48a5b00aa 0x28ec13b82750a52) (w 0xc7c054858300fe 0x1c404d81d70a4a 0x8e4e58023004e 0x156a013cd6b1505)) (q (w 0x259c4bf40558152 0x1ac01186a5082a 0x232400188c70152 0x113446440718006) (w 0x10ec08a80710137 0xc35b80030046 0x26e08a809a80e3 0x2f14420811112fd)))) (q (q (q (w 0x286c03788b9091e 0x28c408a885f006e 0x10ec01188b10136 0x1ac2bc80710006) (w 0xe6a037c0030d6e 0x1c628485130ce6 0x14242898a650735 0x1a7c263839a8137)) (q (w 0x17bc4d58d3d0d32 0xca403886c50bee 0x9ac351800b0b9a 0x26ac62b864a80e3) (w 0x1f7c031804b088e 0x1a9405386c5004e 0x22cc51a404b8046 0x9422986170812))) (q (q (w 0x12c03a850508e6 0x32ea025c0a70046 0x4dc01e818909a6 0x2a40b5816d141e) (w 0x26340c4403d8736 0x1d041178327026a 0x72c325803d1306 0x5b459b816b0072)) (q (w 0x29c07480a90046 0x9c2bf814c8073 0x16ac01c403d814e 0x25cc054803d166e) (w 0x1a8c05380e90046 0x23c4b0403980de 0x1bc039806f0072 0x1ad4025844c8073))))) (q (q (q (q (w 0x2c3e280e900e2 0x8c21d80a90072 0xa4c069403980de 0x3e01189d3001e) (w 0x8e013813d1285 0x5ac5128a0f0311 0x3c054816d1272 0xc7c05380e90046)) (q (w 0x3e03780390152 0x297c007805500dd 0x379c3de8240801f 0x231c45f8603189e) (w 0x218445d85d31186 0x8e2ec800f0006 0xe61c28fb51785 0x6041db82cb1431))) (q (q (w 0x2be40a4816b0306 0x1ef40578009000e 0x3c2ec86af1bce 0x8c05780a50046) (w 0x60468d8550807b 0x1cd47da816b1026 0xb340578859014a 0x237c49e89591252)) (q (w 0x27c43578095007a 0x3c71287171312 0x384499403d8046 0x24da025c16d126e) (w 0xf418f4055858a 0x26e45518a34807b 0xf40b7803b018e 0x176a011c00f0046)))) (q (q (q (w 0x22c27c80490b8a 0x1b7428d87dd0e62 0x1b340cf89cd0bfa 0xd5c3de87171456) (w 0x16bc0e081b906aa 0xa0452e8de71c4a 0x231c45f88c10c06 0x22ec2e988c31b96)) (q (w 0x10ec00188b110c2 0x251201ec023001e 0x1ef4498894f0832 0x389438b80951bce) (w 0x18e057803c8093 0x13b4296890d1615 0x1cd438c8b170f8e 0x323c3f1406f95f2))) (q (q (w 0x3c3a038c1ab1f4a 0x26a203acc4f0932 0x299c1b483750c5a 0xa8c03a894700d2) (w 0x8441a38f1b06ae 0x3f6c349841f00e2 0x1bc01b84f31f2e 0x26244f880230092)) (q (w 0x1b5438b8de70fb6 0x3c3f6879d1c4a 0x18c01e8af90252 0x3c6c151807480df) (w 0x237c4ac8e8b12a6 0x18c57c812900de 0x8c0078e250e2e 0x6f807a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508762),(1,1523767),(2,23575307942155871548686342),(5,136903090692231),(7,13893058606),(8,98967590600851),(9,657604719695413264),(12,58491143598323404496802631850237026336),(13,9187564043220945027206),(15,16912957622),(17,9150666053678559518906),(18,9187564032779745599534),(19,579425459663930110096941596806),(23,1080943082922688545),(24,824236806195003438),(25,24846642993039092099235815724867576661325478240270),(26,492748808054210104164257477494990757494818),(27,14362820694),(28,119859250864263),(29,1761313),(30,9150666050928236773558),(31,1121523313090347054),(32,14362787926),(34,76473745654668521614262319),(35,15772074038),(36,72544183288998688415146016),(37,69520097640873403626709039),(38,1121528814205984817),(39,12483182650),(42,8486326513461300707375),(43,1121523315305160857),(46,8486466158589753491595),(47,1941675),(48,1053958324973297819),(49,9150666050928236773510),(50,911224825362320089969479507985),(51,100616455217266),(52,8855491124144945102947),(53,15772106934),(54,102265050841121),(55,74962256289204115648438304),(57,113811735502894),(58,91280651690938339619586080),(61,16107331696),(62,30511612167709800151641673470340260763679257591842),(63,1040432129102463022),(64,96768432914478),(66,12483739762),(71,126456119214201),(72,14429692049),(73,1085458779393286190),(74,166042362306595),(75,9731956782),(77,76171514199756066750881907),(78,9597706286),(80,8486434621845811585070),(81,9597673518),(84,13892706350),(85,7600707155339020124207),(86,132502560841774),(87,1117024664419754118),(90,100616522113070),(91,626472924403044504870284869678),(94,4169432583403485913120),(97,9596944417),(99,1058472370632253579),(100,131950657454192),(102,284758551158957378383563317290),(104,2434166482744992814041768730624034),(106,704545),(107,9335174029561080242357),(109,16644530296),(114,276877832720684736982283334288412518613609320615788550),(117,3166841946426044148029137236295895989476368410),(119,66497856869814173953056908),(120,10201727009),(121,481935193277063238),(123,70730646652354481600380956),(124,104581233963612967367802962),(136,819741454247182390),(137,1747451637243011144),(138,119309226369078),(141,10738606219),(143,132503030603822),(151,9298122840100021993489),(153,34155844131274918505881634),(166,1117019163707261062),(167,351602779697796339931573125146),(168,10738524206),(169,594275901996646566211476758575),(170,14563278880),(171,80273610948714),(172,74961444560395731504414752),(176,968376736571383963),(184,1441218405171699737),(185,15704342561),(189,48383813427217),(197,80273610948643),(200,203417369329699),(201,1612415116274950179),(202,91819019944070),(203,94018043199622),(204,98416089710726),(206,111234457600773039487164461),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(213,8855274856800871374880),(215,101712409255968),(216,8634049122225565524014),(227,1245217),(231,8523359635189950996526),(232,8892172917275247042606),(234,100616522227758),(235,127005875298350),(236,127005002620974),(238,819747502366441519),(239,1035920284480225327),(241,76171219020307545581469743),(245,8043618171435868438560),(246,1360118426701742121),(251,5132066189152294008878099034480755),(253,8892123343588780605472),(255,963884132261617799),(257,128102769434758),(262,492748808054210104164368166965532556541984),(267,544997684231733304),(270,102815948431406),(272,76171182036730911396651040),(273,842267148361449518),(274,1058448727910498350),(278,1053936882281431087),(279,1053944578930204810),(280,1360112928807854094),(282,517963990832963606),(284,117112015798416),(285,86321998733358),(287,1116995522328051832),(288,7464226349789387355821755966365730),(289,4021867640762111950909),(290,1053939631060500527),(291,1139543210769096880),(295,1121528813870252205),(296,1121528813870096557),(297,6863013034425708503155),(298,9150566931046450462752),(299,113260234956847),(302,100949106358957873603944487),(304,544979538531262481),(307,91282754872004453815599118),(308,15906488491),(310,97317987409966),(311,94019452526638),(312,2454456318477427859907135211257862),(313,65893320060437822446428184),(314,96768164479022),(315,93469629595694),(331,132503030800430),(332,66498484158208914511577236),(334,76473745654668520271782003),(335,797231703320035375),(336,623997044324473768516387455091),(341,2332742054721878693805620354924578),(345,2609500278247919831964112394942857018977108007),(346,846820507706404471567714803734),(347,12415631392),(349,91282754466637057448337422),(353,1859771),(354,100617327632498),(355,837768498751094899),(356,70730646787462470421659686),(359,14429937710),(362,1080952430986657816),(363,544997682687893536),(364,1035945572240769113),(365,127005875413038),(369,1121523864993980569),(370,1080977172481114166),(372,74962256289192570575020078),(373,202317723697169),(374,517972787932028935),(375,76170370235876478154375255),(378,247724370401951767),(384,463044889579901707345624088729),(385,100617260679225),(397,87971467452462),(399,1925234),(409,1134986274693046304),(413,463043377573554475933295181838),(422,837770145065492526),(423,842264400186425390),(434,284757040333796326963105349664),(435,38385190794772798360790299043072188450),(436,517967839459205205),(446,9187320822454533054599),(447,824191721117523994),(450,10335953031),(451,14430101639),(452,19109802627393729415829663466943430688),(454,1805998431794724936),(463,657604719695413281),(465,594273485399277829430834487328),(468,2332742054721878788405404268511246),(471,846849518089030855946956030024),(472,14352026303791855362054),(473,12214550582),(475,1080943079164600352),(476,136904701567177),(477,9298280538111971745906),(480,1042420474522404676952757035030),(481,1072111691360620170398830813226),(491,8356649896469834601647316048035872),(492,279801350429790208583092281358),(495,76473708761182573487063239),(496,479158783581195780647959141068336834207776),(499,871582331249684748320582844448),(500,16107061360),(501,9298240005717674803214),(508,138548868112445),(517,1058466322915647623),(520,569518312129322200471960215577),(521,118211728785612),(525,43435876941838),(529,3959816221),(530,911224822743391341560090714189),(531,75264524642109967228846224),(532,1135020365459423264),(533,3367551376800415157656411500290138221190660130),(535,8523364149782950002822),(537,108203325485551235583762470),(539,544961395582771217),(540,130872971837425347853549585),(543,8356649896469834601653363630424096),(544,1794162),(546,76171514199764863582150771),(547,1085462629361762350),(548,6125881982252345275668867631603802),(550,1139547611097399374),(552,12282208401),(558,1532018),(568,127008023109777),(571,25841274978329),(575,1135028616763728076),(584,103372455717932233420103735),(586,4746653354684074017435684610555951),(587,75264155630656302309892268),(589,118211795902578),(592,117112149532786),(593,1116979029653635192),(596,569514684465960249142689521678),(598,9298122862641621360672),(604,136351656902713),(607,4021732510230953451554),(608,539785382701146982605474373711),(614,8892366588004559020166),(615,9335174032310597722319),(618,1035946124077326450),(619,1360184397399375886),(621,9187564043223428407342),(622,1540279456911474710),(624,76171514199766512648708300),(625,9187564043223227007144),(635,1121528813870399654),(637,6107562013),(641,297135835857889432578000748568),(643,8855473096551423475744),(644,9298280541962410467443),(649,136903762043084),(651,9150670555078157000880),(653,66528037380128),(655,1135033553625931815),(658,2072690),(659,57491443542417847953778846112267059206),(665,120408805433478),(672,30226576990133590396829724),(674,62129386946608),(677,1134993427559227526),(678,15089945614031377539106),(680,1585329197147226129),(681,118211392684167),(682,106394770402106483938091040),(685,127005875093550),(686,34760565381070958293868591),(687,117269752556261899925921871),(688,98968060395688),(689,1945599024791339022),(691,132505379938511),(692,193520221224992),(693,193520221159456),(694,614090801897522337046505832480),(695,1261583),(698,194620672491619),(700,15705333875),(702,299615645461887276137289482254),(703,1035945575932190859),(704,810744701494034478),(705,1121523313090437166),(710,8855419053354955046941),(711,98967590625448),(712,75264524660127114047447193),(713,127008023109771),(716,166029410197518),(718,1612345298024603689),(735,74962256289203565623631904),(744,1666451723256750181),(745,12214255649),(747,9150666051479267508390),(760,118759738753095),(764,856730678146176996343204773947),(769,9150666024530091565088),(773,9335097463416457945134),(777,4243215057748501389391),(778,264946674421302480245042307089),(780,616564870211051010642616639692),(781,1058472919313989746),(785,94018781536390),(787,127008761110697),(788,202317723639856),(789,299616249887962148147464618016),(790,1643868845209387080),(793,109412029908202684592807978),(800,69823804974949733793423406),(805,98967590600871),(806,74962256181103973447884832),(808,131957033328807),(810,13892796561),(811,15235178610),(812,69521019991610427974770735),(814,96723216208173269390852128),(816,9150404799258157121553),(821,136905641074802),(823,74837197103240795461536383146128633131930449202118682),(829,15791237118816493502490),(831,106394622638951579131764768),(834,13892821131),(835,1085495068377948360),(836,1396214294534086694),(839,1085466478256726062),(841,206724829847640),(848,106393515609144219029667872),(852,1823976541990764550),(854,1035946125889749146),(858,1135035763589070963),(859,12214747190),(861,74962293209700666021363758),(864,91282532722869768208785422),(869,12618090910408166268998),(870,15089887040847405711394),(872,1121528813870309583),(874,3547451),(875,120411020517490),(876,1585329197416046624),(879,3350799),(880,3514641),(881,1824012830304206920),(882,623986464931924225892377288736),(883,3186967),(885,9335137988668561154249),(886,1441253588738506769),(888,3514653),(891,75264192600716640590700591),(896,1585333595127021600),(897,968387731620257906),(898,9150512849917301080096),(899,1585314902959194137),(901,15772106810),(902,3383599),(903,1080966727187955758),(904,14698332214),(907,3547439),(909,1396182408629731366),(912,3383643),(914,3547447),(915,614054529363309102598229131288),(916,8855274910680699306016),(917,3350841),(918,3383611),(919,986406527102468231),(920,1837523629186318408),(921,1121514517198987417),(922,981902930159394931),(924,14698537099),(925,16107921520),(927,1360130521329647633),(930,3547457),(931,3187015),(933,72544182757539843632652302),(936,255045873156951779398740230154),(938,41210936219631460668830779014474580000),(939,12683968544),(940,411077715827796721407849408258558233034758),(941,8523328109439380848672),(942,80273610948709),(943,10268844174),(946,41210936219627833153488623993807552544),(947,3514703),(948,113809722318875),(951,1837523629521952844),(952,1035908187906162790),(953,3383639),(954,1747451636638949393),(955,3449175),(956,3514711),(960,8523377664983972331635),(961,3514715),(965,8523233532199616700531),(966,247613398103517339262421909510),(967,1080944184179867760),(969,4462655056206179551408873255616652),(970,2821381867769849424746181357440721797226897440),(973,69520097640875603253944367),(974,3449191),(975,9150666051479267893455),(976,116010826260627),(978,594273485399421968808300372000),(981,14563377184),(982,3416427),(983,3481963),(984,8043708243432174190624),(986,78620316254224),(989,1116972981198831736),(994,136901479964718),(995,837770147146031219),(997,3449203),(999,623997044324473762466791555187),(1004,297139765346391501690844233760),(1006,1855549574513688593),(1008,463901001343385614),(1012,10537353369),(1013,416),(1014,420),(1015,424),(1016,616563963000015300279711612982),(1017,12765664863547799822362),(1020,9150625505885796638778),(1024,1040445325859299417),(1028,981902929555505267),(1032,126453501706273),(1037,1035946125620830322),(1038,9298280537012527595635),(1041,856725237389638863758578597914),(1043,138549002444846),(1046,2028471244718340748745637368234018),(1050,411099983824577139094696388581190034382892),(1054,623996742093032377856596467912),(1055,13892845713),(1058,247614909666638251466359636002),(1067,1085496714423746606),(1070,72543150073172173854728224),(1071,127008090284239),(1073,139100435464246),(1076,106394622792125093753053216),(1078,927821796849270862),(1079,1116992773615460380),(1082,981864992377716826),(1087,1441184320109936669),(1089,1360149213027287054),(1091,927825094242844729),(1092,8855364976076176875535),(1093,1085468126920122414),(1098,614087780763925260846740062323),(1100,57494141424797629246681508794203988055),(1103,9298280537014675341427),(1104,63779392602162),(1105,8486470661638013960313),(1106,102816619479154),(1109,9187564043225643262066),(1110,129206576603275),(1113,136901480063123),(1118,76473745654668520809152627),(1122,101167351881842),(1127,963872582959571002),(1130,7505108120034717828284770050531426),(1134,1040433780785995891),(1140,74961444434278448995188768),(1141,69823399006943232484491311),(1142,1121523315238363278),(1143,1135044009322422387),(1144,132505044328562),(1150,9150512904347959033914),(1154,837770147146121331),(1159,9298276019117101285408),(1163,9039742366815723044979),(1167,129203757473838),(1174,1085494517078237230),(1175,1035926881885814886),(1177,69520097640875602649964591),(1179,1035928531555631151),(1181,569508639911113083534466506799),(1183,8634058125027579084846),(1188,828762947488817266),(1192,950361788238839923),(1195,69521278376644494291419251),(1198,981898530703769735),(1201,1639370194860736556),(1202,11142482000992471924750),(1204,8523413684433464639535),(1206,55616786528941771397922950),(1207,69823804979453883109654575),(1208,569518312498405754068088193139),(1209,9335169526511208603694),(1210,100617461899411),(1212,1117024659184681049),(1214,1085462629093359662),(1215,13892796462),(1216,828762946549137454),(1218,9187564044321865908271),(1219,62126433886240),(1220,428),(1225,5906235424),(1227,9187460449436949430387),(1228,7505070978810781986970028349177906),(1229,1040432130646196270),(1231,3481959),(1232,517972787932479526),(1233,1040449725315760270),(1235,12282380345),(1238,1044962122311065646),(1239,136901480063090),(1242,842268247806033966),(1243,1035930730914537519),(1244,1035928530347778095),(1248,1080983767806247005),(1250,1080949679992578107),(1252,80273610948662),(1253,376865),(1254,11142315338119512449038),(1256,100954604150796859099709454),(1258,12550496302),(1259,1121528812863414441),(1260,132506722082992),(1261,109962371203209),(1262,14430118089),(1263,1035925232282550319),(1264,623997044324487282064853745711),(1265,85772242976814),(1266,1040428280677720110),(1269,963850593868234838),(1270,797231153564221487),(1271,8597218666330316947502),(1272,3514721),(1273,87971266175022),(1275,3481935),(1276,1035937326977835055),(1277,8486470661088258187311),(1278,127005875388462),(1279,138548264124550),(1282,10268844078),(1283,3481903),(1284,13960339595),(1286,9298212975323011743758),(1288,819735405792378934),(1289,13892796555),(1290,463901001410535438),(1291,10335871022),(1292,1080943079433035808),(1293,1117010367546597430),(1295,193528072994848),(1296,136901480038553),(1297,113810192179339),(1298,10537230382),(1299,1085458779393343534),(1300,12550668435),(1301,1657386792527921199),(1302,414379548256632864),(1303,91819556880430),(1305,120411020517523),(1306,100615112966278),(1307,102814740168794),(1309,8633913987296629211182),(1311,2213825487468333629454),(1312,14698152083),(1313,9150283194377475915866),(1319,16108052592),(1321,1116992773346951200),(1324,517963990765379610),(1326,26391433527334),(1329,9334975834338937225364),(1331,517973337956999210),(1334,102816686727315),(1337,3481969),(1338,409875948562153501),(1347,1441184319573041169),(1348,1630433364417462346),(1349,8486484158686758821927),(1350,10738704531),(1351,1441184319908610073),(1356,1117012560395837527),(1361,13892845703),(1363,11142315338119445266446),(1366,12415533088),(1367,14698127513),(1368,1080966725309087856),(1372,14905419600110645796898),(1374,127008760782983),(1382,12322906976431257542670),(1392,1441218403963764753),(1397,12550561934),(1398,6174736416),(1402,131951059410991),(1404,13892796551),(1406,1035946125889749126),(1418,9150670557827942711496),(1421,136351858401432),(1424,136903694032953),(1430,104581381609640746623402010),(1441,50583642456090),(1444,127007620407462),(1447,1121528813870252208),(1449,931027632500442595834974175257),(1451,1062963870932803631),(1452,127008023134415),(1453,13892788369),(1456,1085494518957400233),(1457,1585333594590093344),(1461,1261601),(1463,114363102478471),(1465,8486466158589753508040),(1469,12282372265),(1472,1121523315976364201),(1476,1121530463808970968),(1487,6174670880),(1488,8634058125577939419334),(1491,1121528814205984976),(1493,12323397936965327913039),(1495,8523413693231168536710),(1500,66524144861216),(1501,113259361976353),(1503,72846488431799447536992288),(1505,981886983818403975),(1507,12281389107),(1512,626472924402985975673557475504),(1516,100616455323795),(1520,10738606215),(1524,1414162721406165018),(1528,481935743771099215),(1533,1504253408134668358),(1535,175929981108249),(1536,63779392733266),(1538,1080992019110355112),(1543,1085495067303846033),(1555,1630361895557636173),(1558,842273196279382070),(1560,127008090284167),(1562,101167351947411),(1564,113809990828177),(1567,9298244509318241714379),(1568,1116992772810154000),(1575,62126165450784),(1577,9298280541962477576307),(1579,1139547610493149365),(1580,12765628834750780792858),(1581,3691380761),(1583,102816619479187),(1586,1121523865061089449),(1589,1044962122311327951),(1594,1058460275534569670),(1599,112443752355270242096283730),(1607,10268844167),(1615,104580127104908851625443387),(1628,127007553347719),(1633,1035948325248549011),(1639,131955220938833),(1641,335),(1643,1116978479696125980),(1644,1117012564556595289),(1648,827014676003959742973000204302),(1652,100615113023631),(1653,13355925639),(1655,138553096110173),(1656,119857237147681),(1657,8634112154473641828406),(1660,1062978720112394410),(1661,9187577558973266985127),(1667,136901479940249),(1669,12322888959833657188366),(1672,13355929156955920621615),(1674,4746653366473757432139193024839814),(1677,136353804386393),(1679,120407731691654),(1680,963883580156223566),(1682,1053959970750283865),(1689,1121514518809747640),(1692,1080977172481056822),(1693,119311374590104),(1697,12322888959833657434129),(1700,8486322008206566809616),(1702,1035907085978181711),(1703,138552290705489),(1704,1116981226327212048),(1709,12685074613),(1713,1135033563759697991),(1714,12550643865),(1720,101167351988371),(1722,297137347494716231541116469282),(1724,132505044328583),(1725,828762946549137542),(1729,136904768413877),(1739,124806650757288),(1756,1053941280395296874),(1758,927840490828922958),(1765,8633913996085943459883),(1766,8043483057952845250653),(1769,9150620988537844391975),(1771,1441214007192444960),(1779,413),(1781,30789479956497),(1782,9187564045424129581225),(1783,50032946708506),(1786,411078048925814595148352666896638757109794),(1790,8523413693231168536719),(1792,544997681010171936),(1793,1121530463808970936),(1799,4026990624),(1804,4026925088),(1805,11878760480),(1810,432),(1811,3758489632),(1812,11878727712),(1816,106394770402106484475428896),(1820,503637843795665278203456558679590902759458),(1824,827016490278240978391219429393),(1825,62128313196576),(1826,96723215973965194959642656),(1827,995410430440046736),(1829,127005942538409),(1830,206716307021912),(1832,12282282041),(1833,15975704552955713945614),(1834,1121528813870317752),(1841,10470162465),(1847,58830449360938),(1851,1504311682318065678),(1855,594245071879327059109264850984),(1859,108203104088588605979025455),(1860,127005942538286),(1861,9150639005135377129515),(1862,8855491099955487432747),(1864,981883686357368922),(1865,8855473096552094556231),(1866,614090803521155593098198638624),(1869,138555109343321),(1870,1855545174051389472),(1871,138552827641945),(1881,1585329197415661585),(1882,1117010919316668568),(1887,1080981568514555993),(1889,963872585039945786),(1890,12349530272),(1893,1040432681274458250),(1894,100616052555921),(1896,9150512881256066572303),(1897,10537279627),(1899,1040432681274572938),(1906,842273747645841542),(1909,13429720619805338624043),(1912,411078048925822023393198867443441444667426),(1913,9187559539076192723097),(1917,1117010367815032890),(1918,1117012562409136157),(1921,353),(1927,1360149213027319846),(1932,102814606057617),(1933,481917599077490714),(1934,4169360520860974448654),(1936,10335953035),(1937,102814740168732),(1940,136901480038569),(1941,115461204156505),(1945,517964540790104090),(1947,12765664862997775466522),(1952,777497074875149279111913291823),(1953,1116971880478548015),(1963,7018293144695921571928420030791706),(1966,3948067152569081397327),(1967,124528251687765581851000857),(1969,50031738830877),(1971,32438814482449),(1981,684626314170916880),(1982,12987642818566344540192),(1984,138554571628591),(1993,1135024764042739744),(1995,1585333595462623264),(1999,10537296017),(2000,118761685672083),(2002,1116994972370288697),(2005,1117024661197946937),(2006,9150666037728257966112),(2007,138550948626493),(2010,10537279623),(2015,927827290380279867),(2016,8634004010904221769771),(2017,32438747373585),(2018,481918149437284378),(2024,136349106503713),(2027,10470228001),(2028,8634112156672665083962),(2029,66526292607008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc09482a31e35 0x26415d407182da 0x1244a9408b80f2 0x29e57a8e528093) (w 0x1f747d28c8f0ffd 0x379c46d88df189e 0xa8c03a83e8817f 0x1c5c05f82111e36)) (q (w 0x2be409480491c4a 0x8c007806f00c6 0x2a8c0314023807a 0x2c52011c02302de) (w 0x2dbc1f785e70bf6 0x60433087fc807b 0xc08881650306 0x13ec07585688093))) (q (q (w 0x108c43f853b025a 0x26244f886f106b2 0x2102031cde70e7a 0x218445880630092) (w 0x1abc45c800f1176 0x1da440f406f8006 0xd640b88fc51c8a 0x231c45880491082)) (q (w 0x3c6f3873d0006 0x126001806f1182 0x98c132820f0ea1 0x9fc1aa83570196) (w 0x27c3fe8e451422 0x1c5c02480790132 0x22c46f38e250e7a 0x3c00188bf1176)))) (q (q (q (w 0x139c03084568093 0x1042768af9077e 0x2944638fdb1326 0x230401e845908e6) (w 0x1eb46bc80471b96 0x3c00187eb0092 0x23c46f40498046 0x18c42c40618092)) (q (w 0x223449484a300df 0x1d6047814d127a 0x2fe02480610d5e 0x2732060c27f1ca5) (w 0x5b403c80991e86 0x254c28c87391486 0x389438b808f00ea 0x3a2c118881281a7))) (q (q (w 0x124069806081bf 0x2162030c00f017e 0x20dc13f8f670302 0x11ec7ed87071026) (w 0x2fe4c489f108b2 0x258440a84371071 0xf7c4ae8fb50302 0x29400784550816)) (q (w 0x2fc01180611546 0xe1c01b8aa3001e 0x34e01180610e16 0x14941f08fd91511) (w 0xfbc46c898913e2 0xdc7ed845916de 0x1eb405288df1146 0x18406980490fd6))))) (q (q (q (q (w 0x11645b7883d0046 0x237c45180371fb6 0x18405280231af2 0x1e52074c04901a6) (w 0x18405280230d4a 0x35e441e80d30092 0x2a8c01b80bf16de 0x154c074800f01a6)) (q (w 0x1260308023014a 0x124745803d12a5 0xdc5518d79017e 0x18401180a50aa6) (w 0x3c06987eb0f5a 0x3e7c42c402381d2 0x23c0bc8fd10f76 0x27c2bf8168807b))) (q (q (w 0xec2e98aa3007a 0x8e001802302de 0x28ac2a284211dd5 0x1ee42ba86490d02) (w 0x37d4366833d0f2e 0xc843de87170f96 0x38943f6835506ae 0xa044c38c4f1bce)) (q (w 0x1c5c1aa842a8077 0xa047128987189e 0xc8420f882c8093 0xb5c3ad820906aa) (w 0x1244c38c4f0a36 0x22c42ca86af1172 0x3c00188bb10c2 0x8c00188c3118e)))) (q (q (q (w 0x11bc5ad87fe80c3 0x1fe462789931f4a 0x296011800f11b6 0x254456803b0191) (w 0x1f6c38b84590d26 0x17646f38e251326 0x165400780031002 0x29401188dd0046)) (q (w 0x11dc41b40bf80c2 0xcf42518e390fd2 0xd541ab88590f96 0x261c21187ed0092) (w 0x24f44ac888d0502 0x3c00180a5017e 0xc7c46e85d90b2a 0x3ba030c0610046))) (q (q (w 0x2c6c19c80771ab6 0x31d408c847f0312 0x38c2b381d302ce 0x11c43c089510f42) (w 0x217c5ac84bd0b26 0x1abc01186a3077a 0x3d4725896c80ef 0xdec41c830d0302)) (q (w 0x1e4413f82610e8a 0x11ec2b38701102a 0x8c46e800f08b2 0x1d1c3b983ae814b) (w 0x11b43ba873d017f 0x9fc191826106f6 0x3e7c3f488151072 0x2944568a35026a)))))) (q (q (q (q (q (w 0xe24247853719de 0x10ec44889411256 0x1a8c2ec8595001e 0x1dc01b86af11ba) (w 0x18403580231002 0x18618f86a312c2 0x217c01b83650765 0x22ec2ca843b022a)) (q (w 0xc46380231002 0x9fc40a4077810a 0x1e404c8e53014b 0x28d4064c14102da) (w 0x237400786a51c4a 0x34e39c80770046 0x1f6c224869306c9 0x38946f380370e2e))) (q (q (w 0x165421d879f0bae 0x1dc03085790c4e 0x3a6011880101a6 0x1e8431a830d177d) (w 0x13ac3c085170c62 0x3d7a075c3bd18d6 0x11643ba846d017e 0x1fa4406883104c2)) (q (w 0x1a1451a81351f3e 0x123c29d853710a6 0x10ec07580370712 0x23742bc8595001e) (w 0x8c03b80e91002 0x18449188811262 0xc7477840bf81a6 0x183c31d8bbf04f2)))) (q (q (q (w 0x21d44ba8e910466 0x21cc41482111412 0x2d4c01b836511a2 0x165421d800301d6) (w 0x3a42bc862711ba 0x389438b874501a6 0x1a4c4c9845900c2 0x3c05f8de70fb6)) (q (w 0x1ad4011880100ee 0x37a05fc0d300c2 0x1c5c2518c390ade 0x24a40318e2510b2) (w 0x2fc46f893d111a 0x2374030800f01a6 0x1104030c0770046 0x34e1868332817f))) (q (q (w 0x282451a88c51f3e 0x264c67784591972 0x3c40085250eb6 0x2fc03080770046) (w 0x8c29289608047 0x20fc731402380c2 0x288c51a406182de 0x5bc5518061151a)) (q (w 0x8e00180230ba6 0x93c12884cf0d7d 0x139203bc64b0c1e 0x2fe27085130936) (w 0x12074cc3f08a5 0x191c324855101b2 0x197c2768213003a 0x319478782670b42))))) (q (q (q (q (w 0x24ec0da81f919f6 0x27c421d80d70612 0x1e7471287171312 0x3c01187ed0f96) (w 0x1c2c46c8fd911c2 0x236c46b81ab061a 0x3c00188651162 0x3b4c7cf89fe800b)) (q (w 0x14dc2d8862c81b3 0xbac759854512c6 0x3ebc06c881508de 0x25346eb8e9d06ae) (w 0x25044ad8f811256 0x1cf44c489f10016 0x8c0078de70f7a 0x1a8c35785d9000a))) (q (q (w 0xacc43140d980d6 0x372c460828114ba 0x3c00188c31192 0x99c03c891681d7) (w 0xc3418481b519f6 0x1c5c075873b189e 0x3b6011800f1c4a 0x6d413380790095)) (q (w 0x2c627830d0612 0x3c712871701d6 0x12fc1e140ef8046 0x1074066830d006a) (w 0x299c737820d0b3a 0x2494746894f00d2 0x3b40778935128e 0x1c5c3ce87ad012a)))) (q (q (q (w 0x19f471287ed0fd6 0x1406c80eb001e 0x1a618f80058046 0x13a066c0050109) (w 0x27c03840d9800a 0x2c06c89ff12aa 0x334292800f0046 0xc34462800500d2)) (q (w 0x1494007895b189e 0x1e3a002c005019a 0x35d2034cecb035e 0xb4c1ab889109e2) (w 0x313c4c389930a8a 0x116401b895b0502 0x103c456809f1346 0x165433e88e100d2))) (q (q (w 0x1ac351800f0016 0x5b2034c0050046 0x394c1868079186a 0x1c67128281189e) (w 0x1ac007806900f6 0x230c6e5804880d3 0xc45888611176 0x3c03480050b2a)) (q (w 0x7b42ee8962819b 0xc945158647033a 0x16b432f87a70f6e 0x1a7c34d86e30e56) (w 0x13c427784f50ede 0xdc247836509da 0xc34169899716b2 0x313c4c38e9d0c52))))))) (q (q (q (q (q (q (w 0x3c21d80030502 0x379c3de85950cfa 0x1fb43e58e250e2e 0x3afc1b240d98046) (w 0x23b409b87e9006e 0x1e3c7b1808b10aa 0x24d446d8e8d129e 0x2c2ca843b01b2)) (q (w 0x33400086a50a4a 0x1a47128717000a 0x882034c023001e 0x3ebc1fc8ed30fd2) (w 0x27c4768037130e 0x8c002800b13fe 0x256c0668069001e 0x1c4007400580d2))) (q (q (w 0x16002807b019a 0x10ec22681150a49 0xc46480030046 0x27b467c4069800a) (w 0x181c2398ded0c76 0x24cc04c809b080e 0x2c00786d10096 0x22e011831f0d46)) (q (w 0x5b440a80790181 0x24dc42d80e11f3e 0x24ac4ff8e2500c6 0x31c00588911282) (w 0x1a435786a30116 0x1c2c0078023000a 0x24ac74f8364818f 0x16442ca843b1282)))) (q (q (q (w 0xdc35186af018e 0x14034831f0116 0x2dec14f408b8046 0x384123818914c6) (w 0x104c04c89b901ba 0x12c49989370cb2 0x2c00787330a0a 0x1494011843b089a)) (q (w 0x277c6838d3a8097 0x264c22c8bd10c32 0x22c005800f0096 0x1a9421d844d09da) (w 0x12e002802300d2 0x2e0462b868700ed 0x15e402585c309ee 0x113429286a50dd6))) (q (q (w 0x8c03480050876 0x2c4ff404b8116 0x22c01186b50e72 0x3c71280c900d2) (w 0x22c02580690d6a 0x2fc2398a0880ef 0x2fe00587031392 0x1164063c7e91ef9)) (q (w 0x18c2bf805d10b6 0x22444a0892b13fe 0xc05f803711c2 0x12c03b844111e2) (w 0x27c400280690016 0x15404580231312 0x8c034800b001e 0x1d14376405580ee))))) (q (q (q (q (w 0x205433587911c06 0x3a423d85670032 0x2c007801b013e 0x1a403b804b0116) (w 0x15436880370b86 0xdda007c023000a 0x39c3a281351f5e 0x128445584c90f22)) (q (w 0x192c12785670032 0x19c162830d065a 0x1b4401b800f118a 0x12c03b89af00aa) (w 0x160118069000a 0x2a34511883f073d 0x140b78aa300c2 0x3e25a8540800b))) (q (q (w 0x14043fe8a05103d 0x231c6f382e50fba 0x6600280031186 0x13b41ce8f1d0ec9) (w 0x1e427284eb00f6 0x75c2ad8951120a 0x221a011c00505d2 0x2bc6678217191e)) (q (w 0x1d9438284f311fe 0x8c01b8005120e 0x90c70c404b8032 0x2814409828d05d6) (w 0x3f6c68d84ef09e2 0x19fc02584611c86 0x146f387890f7a 0x176400c8023006e)))) (q (q (q (w 0x15e432082e88097 0x323c4194055800a 0x3f6c2b68ccf0646 0x1ec05a891f0f1e) (w 0xdc02a804b12b2 0x6600280190046 0x389c242830d1a65 0x2a3c3e9854d18fe)) (q (w 0xf2c2818731071a 0x19f46798c2711aa 0x45446188bb10c2 0x1cf425a84d11182) (w 0x1fb43e588b11bce 0x8e00187eb0f5a 0x157c00e83cf0761 0x16540008acd01e6))) (q (q (w 0x2e7c3b388c90046 0x22ec00c82e51312 0x34e403588c1116a 0x762688003000a) (w 0x8e45f8f5d10c5 0x1b7c1d381310111 0xa340798acd1eae 0x1f6400086a50ede)) (q (w 0x23240118595084a 0x2e7c3de87670f06 0xdc6f382e51312 0x1ac2bc88c1003a) (w 0x22ec46188b51a72 0x1400188b110c2 0x227a000c0190cfa 0x13b427483c70722)))))) (q (q (q (q (q (w 0x1f1460280051326 0x41a680190d46 0xe7478e8908803b 0x1e427284eb09da) (w 0x740eb803f12a2 0x400c86a3000a 0x8e2308908803b 0x763518005003a)) (q (w 0x20e40978a051029 0x1c1c484803f929a 0x8a025cde70f12 0x160c74f4023800a) (w 0x1401189930096 0x1a8c00e8055806e 0x200a00ec0010032 0x3dc398845117f6))) (q (q (w 0xaa41ac828d0a9a 0x389c16483cb0b0a 0xf1c60088a11c1e 0x13a432f830d073a) (w 0x12d40c886970d3e 0x2e7c3b387cb09da 0x12144c487ed1326 0x28ba02ec00515fa)) (q (w 0x172030ccc30a66 0x38c0b68097199e 0x25440da806112ae 0x643e28afd180a) (w 0x41a68005003a 0x254434a84e480bb 0x1740eb8e89135a 0x742bc80190002)))) (q (q (q (w 0x28840fb830880bb 0x34844848067865e 0x1a6002899309da 0x1b8c713859d033d) (w 0x2bb454783690266 0x8cc5028d21104a 0x119c01180d71b7a 0x15cc0348ccf08d6)) (q (w 0x240443588fb11fe 0x432087c5119a 0x1e746f3873d0af2 0x7402e80370fda) (w 0x20a2034c019000a 0x349416c8f5d0d4a 0xdc2bc864100ce 0x12c2768461000a))) (q (q (w 0x1a42308e430e0e 0xdc3208de70f12 0x1400e857900ba 0x255a00cc0010032) (w 0xd3448281d700c2 0x6d4482401d800a 0x3a4c527894f1342 0x7401b8005128e)) (q (w 0x12e000801900f6 0x19043c7891f0af1 0x7402581d711ba 0x14000801900f6) (w 0x313c59085448003 0xb5c46381150502 0x230c00280011a72 0x10cc12040198006))))) (q (q (q (q (w 0x13a42768fad0a0e 0x1fb43ce898713f2 0xa046f387bd0c52 0x6d47128717012a) (w 0x12e627830d0612 0xb5c42e84611f7d 0xfe409b86a31d16 0xb1c0d4804b1d96)) (q (w 0x6d40b68f0f186a 0x1c5c729830900f2 0x261c712830d134e 0xa0400c8005189e) (w 0x4ec7d7404b8002 0x6a44fc80d71012 0xf5c09b8fbe80bb 0x1742ca8ecb0f4a))) (q (q (w 0x38478782c7046e 0xc24182816d036a 0x394c04a830d00f2 0x1c5c1408c4f130e) (w 0x140008de71c4a 0x12e025867d0032 0x1760028fc11199 0x2332030ce530ac5)) (q (w 0x139436c8485193e 0x1d0c276872113e2 0x3ebc6eb8a2d0e7a 0x19e140800519de) (w 0x1c1474a8c8f199d 0x12c01b80050002 0x1c9a034c019015e 0xb4c77d84f506ae)))) (q (q (q (w 0x390c16b854503e2 0x1a42308c4f130e 0xa0402580370006 0x84401d40698002) (w 0x241c43588fb0092 0xee0028003119a 0xa0416b888d0fb1 0x165401d806b88c2)) (q (w 0xc1201dc00100d2 0x3efc06b8257058e 0xc3400288cd1212 0x1a60008987189e) (w 0x1dbc2d9872b0649 0x390c2a287070fb2 0x261c1698e9d08c2 0x379c3de8629189e))) (q (q (w 0x17477840778502 0x24241ab85950d46 0x25403b88cd00d2 0x1ef438b82d30c52) (w 0x3894627898713e2 0xec33e89891bce 0xc02580370502 0xee00c80050002)) (q (w 0x27146678bff05a9 0x2024276813b1326 0xb40b6816b09d2 0x1cf44ac80af0f36) (w 0x236c00280011bce 0x6401d807b120a 0x1e467480a68097 0x1d54031885480d3)))))))) (q (q (q (q (q (q (q (w 0x1a40b68533026e 0x6402588dd0f1e 0x1ec46d8935110a 0x14000803b1c4a) (w 0x27145ff88328097 0xd9a044cfb5191e 0x386429e830d063a 0x3b4c4e288550e52)) (q (w 0x116c044878f015e 0xdc7ed8869199e 0x1cf43c48b630096 0x221400c89591bce) (w 0x240c03d88db126a 0x39fa025c03b000a 0x117c70c853d04f6 0x2bb420b89c510aa))) (q (q (w 0x13b4289813b1326 0x11dc54784e91012 0x20cc016816d0e7a 0x3bcc499879b1bce) (w 0x1448188db0002 0x12c01d807b120a 0x27c450f40898032 0x4a4029867b018a)) (q (w 0x11440b689c51382 0x1ec13c8af519d2 0x333c444806080a7 0x13fc293408b9206) (w 0x19ec53a80870f06 0x21544e08129147e 0x33a4228816d138a 0x20cc4ed80530116)))) (q (q (q (w 0x20241ce865105c6 0xee43c7873b124a 0x24140da808911ba 0x236c49a88850002) (w 0xec002890300f6 0x2f0a025c0190096 0xe144d0894f0d5e 0x241449981b51f6a)) (q (w 0x251c7498e41101e 0xdc4c4876700f6 0x3c844074053800a 0x1abc0a28e8d0e7e) (w 0x1471287171206 0x12c02988dd0f1e 0xec03d80190002 0x1fa40a98a18810f))) (q (q (w 0x18c42a81371da6 0x23743c78087124a 0x1ec481804b00a6 0xec442893511b6) (w 0x600280010032 0x28c0184019810a 0x55201dc0af0063 0x429286d70046)) (q (w 0x28940188a348097 0x14940118b9f19de 0x400c84d50096 0x28c04e8a348047) (w 0x12e03f80318ab6 0x8e00080190046 0xee000803b0031 0x156c4fe86571bf9))))) (q (q (q (q (w 0x8c002803b03ae 0x15201dc0010032 0x8c00c803b0a4a 0x10e448440238002) (w 0x19c22888151c4a 0x21422080050a4a 0xee01182810002 0x16bc6478ccf0179)) (q (w 0x241c74a88ff09e6 0x346c6478ed080a7 0xe94030899309e6 0x14c03584610502) (w 0xdc0028023015e 0x242200cc0190076 0x14e00080050a4a 0x27c438b809500ed))) (q (q (w 0x14c00189891c4a 0xdc00c80538cfa 0x231a00cc0230076 0x140018d3905ae) (w 0x17402440558046 0x23ec43588cd0006 0x1654000831f000a 0x5ac0c287fe8093)) (q (w 0x1e4472980790106 0x233c1d18fa50e02 0xa0401b800511be 0xec02a804908c2) (w 0x2fa202ac0230032 0x5ac0b68d510252 0x1cb44e6873f00f2 0x3a2c4a9843f0e1a)))) (q (q (q (w 0x11841408fdb111a 0x16540008055063e 0x6401d8049006e 0xec01b80530046) (w 0x41f440198046 0x51479040018032 0x14661801c8033 0x4b41bf887e8047)) (q (w 0xee40387f706b2 0x20d2024ca171469 0xb448240538d46 0x144fd880912ae) (w 0x1ffc03288d880ab 0x2ba02ec005119a 0x42e9816f17c2 0xa042be40658006))) (q (q (w 0x333c0b580790186 0x145dd8fd11022 0x19400080d502de 0x266c3118fd680cf) (w 0x2f840618a0513e6 0x6d4441407782de 0x1e402c8a3517b2 0x174c0b7816702d6)) (q (w 0x43f78a070006 0x3e7c7698a34810b 0x2f840428076810f 0x42e9806702de) (w 0x1b0402e40778006 0x186c5398a0713ee 0x76c0158af50fde 0xe7c018807911ba)))))) (q (q (q (q (q (w 0x2a343f4813702d6 0x174c0b78e6301e2 0x1dc03380030002 0x1940bf880e8063) (w 0x46c3c7405d8002 0x19603d816f17c2 0x76c015861b0e95 0x5ac02c878f11ba)) (q (w 0xbc4448af502ce 0x236c03d805d00ca 0x174c0b780050062 0x35ea017c0030002) (w 0x59c0b58d7100b2 0x2f840e38031865e 0x3b5c3cd405d82de 0xcbc0b589811292))) (q (q (w 0x3c454687e9026e 0x174c0b7805d1cc6 0x401780658006 0xbe42b8d968003) (w 0x170c001860b016d 0xbc2bc40678002 0x26b426d81d70f8a 0xbc033801e805f)) (q (w 0x7ea00fc0010b86 0x231c25c881f0a02 0x1aea017c0010006 0x8ea033c00100be) (w 0x47c03340778c46 0xbc00080ad012e 0xbe0008a05023e 0x121429780471045)))) (q (q (q (w 0xdc5d584e50252 0x118c4fb87831fb6 0x4543fe87ef1312 0x1400188b5118e) (w 0x379c3c4855480cf 0x8c01b8085800a 0x23c251408980ce 0x22e0c087e902a2)) (q (w 0xdc04ec34d1129 0x19c0448005010a 0x143c48e30810b 0x212053cde7013f) (w 0x3f6a042c02f0d46 0x254c480880d08c6 0x2d61a6808e815f 0x108c231825d1341))) (q (q (w 0x252c42c8813074a 0x2bc05a88df120e 0xdc00287ef13ee 0x2d6033808b0046) (w 0x3e204ec0050139 0x2234483894b00fa 0x2bc27984f11532 0x1ec404e80370ba2)) (q (w 0x26243c187ef13ee 0x1f600287ed0f96 0x276033808b016a 0x9da05ac08f0f75) (w 0x1c0ea80a3045e 0x1403a88fc800f 0x25cc04e86a5000e 0x21401780670002))))) (q (q (q (q (w 0x27c045807c800f 0x2146f380070112 0x218a003c02f00ce 0x1a8c4608dcb0c66) (w 0x22fc3f787af1192 0xbe0028003116a 0x323c00c8a410169 0x1e6c0b64067830a)) (q (w 0x214c0b8883080fb 0x23840948fc511b2 0x23c7da83851f5e 0x1a944b08de70e7a) (w 0xc74019406780ce 0x2b8439f82651326 0x20c13f84631bd6 0x1446988cd0ffe))) (q (q (w 0x379c39e89890dc2 0x214a019ce250e2e 0x211a042c80d1f86 0xd0a044c8031f86) (w 0x1fdc1ac887f178e 0x21410880890e7e 0x1b5438b8de70e7a 0x37a042c0051c4a)) (q (w 0x1f204ec0051da2 0x2447080850276 0x19c04e808f0d4a 0xbc3578e250e2e) (w 0x3ed46774067800e 0xdc4b0808f1f2e 0x23c44c895280fb 0x15401b807d0d46)))) (q (q (q (w 0x144c489f10f06 0x5aa03ec02f0072 0x1a8c2aa40858f36 0x27c40178055006e) (w 0x2de03e80051312 0x240c0825302d5 0x209421b8802817b 0x30e2608d4c817f)) (q (w 0x1ec406180bd017d 0x27404784f31fb6 0x389438b807d016e 0xbc0338055006e) (w 0x1c42003c005000e 0x46419c402f8006 0xb6c5ec8a3300cf 0x2d84320801d1d12))) (q (q (w 0xbc0eb86af0af2 0x1f60008007000a 0xd6429d812d029d 0x22e440f88410a02) (w 0x289c0eb88b1118e 0x281408f89e500ee 0x400180ad012e 0x3cc7ed85f0816f)) (q (w 0x118c46486a31182 0x231c08a87fd1172 0x2f60028003116a 0x8e45a48eb50789) (w 0xcac5b085ed0c7e 0x1a3c445892d0b8e 0xb6c4fe89510022 0x215c48f8e89146a))))))) (q (q (q (q (q (q (w 0x75c46e8001000a 0xb6c0338bd8817f 0x74744895109ca 0x2fc2bc8b610c82) (w 0x1f405b80bd03ae 0x19e0008007000a 0x20e40c280191dad 0x1f6707830d0646)) (q (w 0x61400c8a411469 0x3ebc03e89608033 0xbc46e86a5010e 0x2d8c007402f800e) (w 0x106c5438993173e 0x9fc231873d0f12 0x231c3fe8de70106 0xc45888bb116a))) (q (q (w 0x353c5d5400f800a 0x22401b84ed0a66 0x1455785550852 0x27dc4708de70f12) (w 0x9fc406407d8fde 0x1e40da8e53154e 0x2de38b816d120a 0x3c002807d121d)) (q (w 0x3c46e86a50a32 0x1c033802f0a32 0x3cdc067810a801f 0xe9c21e8f5f0dce) (w 0x1b2c11a84590226 0xdc50d8fdb1f2e 0x1e0c3bc88bb0002 0x379c3c48b631312)))) (q (q (q (w 0xc4638005116a 0x118c3518ce0805f 0xbc04887fd0106 0x18c4fb88411192) (w 0x22ec45a88b90fde 0x1400188b110c2 0x3b32017c00f00ce 0x13b4272816701c6)) (q (w 0x56447481eb030a 0xc3479581fa80fb 0x52476b827901c6 0x59c03c808d1ca6) (w 0x3894000818502d6 0x20644158062817b 0x2fe2808cd919ae 0x20644148063102d))) (q (q (w 0x264c72684591ebe 0x1f6c00080bd017e 0x21c033807d1bce 0x3c017800711ba) (w 0x22340378928817b 0x1f405e806f927a 0x3c01788dd010e 0x1a8c05b40bd800e)) (q (w 0x4dc3f4809f11fa 0x19c0028257146a 0x2f4003802f11ba 0xca003ce251bce) (w 0x182019c8df0a02 0xe74041827f08c6 0x13cc01b84e90076 0x2242768de70e7a))))) (q (q (q (q (w 0xee00287b10066 0x1c3d8803300de 0xbc0078067000a 0x1cbc4824007817a) (w 0x302007c9330f36 0x272c003402f8106 0x95c0b780848067 0x18600185d3000a)) (q (w 0x1c2e9878b1469 0x4dc03080678006 0x1412b81c70fd2 0x33c2030c0070066) (w 0x5cc3518cef1e66 0x645ec81b5154e 0x398c5f080d500ce 0x5ac02c80790252))) (q (q (w 0x174c0b78fd702ce 0xcc71287170006 0xf4030800700da 0x2f840b3816b00b2) (w 0xc2e9816f1cc6 0xda003c061000e 0x1fa440f87071756 0x44411d87fd08c6)) (q (w 0x1e2408a8005116a 0x1fbc4fb80031bce 0xce0c081508033 0x1c1c01b80470361) (w 0x5440c187fd08c6 0x1e2400c8033103e 0xc45a81151bce 0x6040184019800a)))) (q (q (q (w 0x16041818e288067 0x68c0ca8199034a 0xd343e28a8d0636 0xf600380650032) (w 0x20ba023c1951209 0x16641287f51a16 0x1e402c8d4f0e0d 0x27dc00f800502da)) (q (w 0x1946f387890fde 0x1a940118037000e 0xd34019801f0276 0x60c00380650032) (w 0x1a544ec4023807a 0x13344ee848109d2 0x440b6826d004a 0x4d43d0849d12a2))) (q (q (w 0x1400e8afd1166 0x641a687c5003e 0x60c003800100ca 0x15cc63f4011807a) (w 0x1a8c37189010faa 0x2424236848f0a6e 0x107c47f87b511f2 0x13d43838aed0186)) (q (w 0x4d40b6807900b2 0x60c33e8005008e 0x641a68033007a 0x27dc6f38789006e) (w 0x1fb43e585d10fde 0x1c032801f0046 0x39da008ca250022 0x1ff4274808308c6)))))) (q (q (q (q (q (w 0x1445a80370122 0x4443f440198006 0x12fc70c40238006 0x344401a85e9083a) (w 0x1a8c67988c11b96 0x207c23b8a8f1192 0x1fbc39e87af0046 0x19433e861d1bce)) (q (w 0x1c45d88611162 0x8e00880030002 0x2d2435184450789 0x7742bc824f0b52) (w 0x1402b86f709c6 0x39545c482e70b86 0x1fc40008003022a 0x4430e80230b2a))) (q (q (w 0xc08a8001000e 0x45466980188047 0x395402940198006 0xb4c1ab88c91a86) (w 0x386438b89f7061a 0x6471287ef1bd6 0x19464787fd04fe 0x45400080071162)) (q (w 0x440018005116a 0x118c25440198046 0x1ff41ce808304fe 0xdc0488c3109d2) (w 0xc00288b5022a 0xa743528410804b 0x13d40bd87fd1192 0x8c00c881f004a)))) (q (q (q (w 0x40028003116a 0x1e4a00cc011000e 0x93c12882391c8e 0x5b46c1805109c6) (w 0x4dc2e183b903a6 0x24451a8933120a 0x8e00282570002 0x11b420f84890a81)) (q (w 0x2bb44c982b509ba 0x1de447d8d211006 0x9601b80051312 0xd600282571265) (w 0x23bc11c8515113d 0x15e42f586a3174e 0x170c00d8ed3084e 0x40198023006a))) (q (q (w 0x1400c8257000e 0x1d6433740238022 0x9fc23680ff0a72 0x2bb44c98477151e) (w 0x2094401802511f2 0x1cf4466886b1a42 0xdc6f38e250e2e 0x143f687cb0ba2)) (q (w 0x3dec3098806804b 0xbe01780339016 0x1547128037004a 0x5b40c081290276) (w 0x1f1c3cd81b502d6 0x8c00a88dd1f6a 0x194008801904ae 0x4600380050296))))) (q (q (q (q (w 0x27bc1038f630765 0x383c13c830d0d3e 0x210400f83591c32 0xc45885d3022a) (w 0x242435288f88033 0x23ec43588cd00c6 0x8e0028847000a 0x8c08786a5007d)) (q (w 0x642c1873300ca 0xfa012c0070022 0x943d884ed03ee 0xc24502810f000a) (w 0x1ccc0328a210046 0x4400c832f0b06 0x38c4f14025800e 0xd34002801d15fa))) (q (q (w 0x47c134863a803b 0x1ec401ac459015a 0x1413984f50e0e 0xf66f387890002) (w 0x1a947c980350dc9 0xdc0008005007a 0x64032801d0046 0x6601280070022)) (q (w 0x6200ec20d10a5 0xeca00cc007003e 0x210445d886100c6 0xc2e988b10022) (w 0x211c03188f8803f 0x8e00288cd10d6 0x1a6c18282e11275 0x1eac012c00113ae)))) (q (q (q (w 0x33bc7d78e0f061a 0x3a01ac6a30d5e 0x1400c801f13f6 0x213400e8850801f) (w 0x1ebc6f3873d10fe 0x358c4d0401d8fde 0x3da01ec94d12aa 0xf201fc851074a)) (q (w 0x3ebc7078e51036a 0x1400780370d4a 0x4400c801f006a 0x3b0c0f5400f800e) (w 0x1874186832f003a 0x8c0c9867d0002 0x267c3f687cb0ba2 0x3d0200ec0370fde))) (q (q (w 0xfc1ac83050546 0xc2427681b503d6 0x7471286d5004a 0x1542e880370046) (w 0x1fb43e58035001e 0x7c00380190022 0x3952007c00700ca 0x4544208359056e)) (q (w 0x7600080031162 0x5b43e7807909ad 0x6d468f8d830e2e 0x15e427b82a11c4a) (w 0x6400286af0d4a 0x3c00388dd0b86 0x34055401f8002 0x140c488eb02d6))))))))) (q (q (q (q (q (q (q (w 0x3ebc70d87ce8047 0x1ccc6c18023053a 0x446e85c3000a 0x4400c800f003a) (w 0x17ac0264019800e 0x3ebc35a82a11c32 0x640008005117a 0x44007801d003e)) (q (w 0x1e0038065000e 0x1102007c0030d6e 0x34c7624011800e 0x379c04f808b0302) (w 0x3c00385250122 0x1c5c01d809c8033 0x1d403e401d9c4a 0x2f0c675401f8072))) (q (q (w 0x13a424280f9011e 0x7c3d884ed09ca 0x644c48783000a 0x149200cc00f0022) (w 0xc344a44023800e 0x27c04581810666 0x8c47080750072 0x1c0078de70022)) (q (w 0x7c29285548047 0x379c3c480110046 0xdc0028007001e 0xe404340198032) (w 0x8e13f8614803f 0x3c003804b0031 0x4dc0698ed6804b 0x9405387e90302)))) (q (q (q (w 0x640088525003e 0xc7a01ac00f000e 0x1d7c05f4037800e 0x2584576807d011a) (w 0x23147658037003a 0x33bc7d78e0f061a 0x640038525006a 0x660128011001e)) (q (w 0x255440a8d4f0045 0x5fc3ff401d9256 0xa8c18f81731e36 0x4dc51a80290616) (w 0x3c43f4816b0252 0x5bc002801f04ae 0xc2e980070022 0x5ca00fc0191396))) (q (q (w 0x149418f8faf1f8a 0x7c03681670252 0x64003816f1396 0x7e256894c8033) (w 0x28ea011c007009d 0x272402480a303aa 0x1c007831f0006 0xc03f881a8007)) (q (w 0x3c0038005144a 0x7c03b80ac8007 0x2424292831f0776 0x149400c8065000a) (w 0xc00780070002 0x75c4be8496804b 0xc0128e8900fe 0x640038001000a))))) (q (q (q (q (w 0xe42a54001801e 0x44003831f003a 0x1494484800504ae 0x1400080070046) (w 0x26243c185f88003 0x4677831f000a 0x1c29288e10022 0x2001c6b10003)) (q (w 0xafc00040058d66 0x3e1b08000800f 0x2008c1470001 0x4e400040198286) (w 0x8e09f8000803b 0x2012c6a70001 0x1174000403586a2 0xe610e8000806f))) (q (q (w 0x201dc2c10001 0xd8c000403d8696 0x11e5148000807f 0x2024ca370001) (w 0x30b4000404b914a 0x13e1a78000809b 0x2028caeb0001 0xb0c0004053844a)) (q (w 0x15e4da800080ab 0x202cc9b70001 0x3c64000406194da 0x1964ea800080c7) (w 0x2033c23f0001 0x2ac4000406d9e46 0x1d66b2800080df 0x203bcc5f0001)))) (q (q (q (w 0x1c3c000407d82c2 0x20e050800080ff 0x2042c3010001 0x744000408783fe) (w 0x22e06d80008113 0x204ec2230001 0x73c000409f859e 0x29e77280008143)) (q (w 0x2056c37d0001 0x7c48440018676 0x16347218846803f 0x1cc047808a816f) (w 0x22e057891280e7 0x9bc2c783290611 0x272047c7c50072 0x25fa04ec039015a))) (q (q (w 0x9c49f802d009e 0x1400180830152 0x209c2484027813e 0x23244aa8bf119de) (w 0x94484892b091e 0xc3f687770082 0xdc0028027013e 0xb629d8c58804f)) (q (w 0x532027cd1b15d9 0xb44244083942e 0xb6489890b11ee 0x2b647c8a59108d) (w 0x9d40c482970109 0x1fc044809304ee 0xb412a80ad08c2 0x12c02989890f06)))))) (q (q (q (q (q (w 0x2d405181d502a2 0x4a400e80190046 0x14039809f0106 0x1042016c9cb004e) (w 0x37343f9404b89ea 0x6400e81290092 0x23c0b640538046 0x1fe030898080e7)) (q (w 0x29c01a8353056e 0x9c0328a1700e6 0x14c4f54065805a 0x1e0c13c80810146) (w 0x6404f89891c4e 0x27401b830d0046 0x19400c802300fe 0x1960168027000a))) (q (q (w 0x1740a8803101e1 0xb4013806502de 0xfc007864a804f 0xe40ec81a2801f) (w 0xb60118019004e 0x27c411d8ccf018d 0xc604f80411312 0x2e7a01fc09700ad)) (q (w 0x140188ccf19de 0xfc016897f004a 0x2dac013809f0142 0x27c01380a1005a) (w 0x944e84031806e 0xc00289890ece 0x111c03c897f007e 0xb404f80a10072)))) (q (q (q (w 0xc404f80270142 0x15e46fe402d806e 0xe44cd80030152 0xb40eb809f0142) (w 0xbda013c037004e 0x342016c2a7061e 0x28543f081ef0416 0x1fbc50382628063)) (q (w 0xfe15589a08073 0x2ee471381f101c9 0x3a1c3e582ed04b6 0xfc10587ed0f3a) (w 0x389439281bf005a 0xac401086a880af 0xc418a871b05f6 0x15c13282811572))) (q (q (w 0x38943928717005a 0x3a1c1e8803f0426 0x6fc4d087ed0f3a 0xb617a82648043) (w 0x13a2018c32d1c95 0xfe28682e30b46 0x161c2c48a2b1269 0x17617f803480af)) (q (w 0x26140ef81a91039 0x13ec03640658612 0x1b64484406d8092 0x5b403c83ea80e7) (w 0x1fe0018025000a 0x26244ad89f100e5 0x1fc008801d19de 0xa0403d4073804a))))) (q (q (q (q (w 0x5b403c8e5300d2 0xfc68340699c4a 0x9450989fe807f 0x1544b7407f80e6) (w 0x8840204081804e 0x8dc0f488448107 0x60401c82650d42 0x20c028804700f2)) (q (w 0x379c020807b1d3a 0x1c5c04a898913e2 0x14041c2d31c4a 0x386471380570caa) (w 0x2046f387bd0502 0x94013807f00f6 0x2060398af900e6 0x2160cb81990069))) (q (q (w 0x1e32044c3531426 0xf6425a80170086 0x3acc2a880b30162 0x18a46a48e9d08de) (w 0x1c5c3de818f12ca 0x379c01c86e113e2 0x26457a89891c4a 0x1ec065816d00f2)) (q (w 0x1fc0408073004e 0x140a00bc07315f2 0x3ccc576848b18b6 0x2d0c6f7828108d6) (w 0x1bc036875d1b9a 0x64094804d0092 0x10e0088023003a 0x946778f331255)))) (q (q (q (w 0x1cc39a806d8082 0x10c008801d0252 0x5e013867d002e 0x9c4c380710111) (w 0x284c3c740438016 0x1cc005804300f6 0x3ccc4f54043802e 0x640118a3480e3)) (q (w 0x1cc00b800b0086 0x323c3c180528017 0x747318fd71312 0x5bc0b380d50022) (w 0x1932005c00b002f 0x10e2df859500d6 0x2c021802512b5 0x2ac0284053804e))) (q (q (w 0x147a028c00d00c6 0x15413283e70f3e 0x1e404c8075004a 0x1ec140816d14a6) (w 0x1c5c1a98a13010a 0x2624712860313e2 0x14c0058027000a 0x94031808280ab)) (q (w 0x1ec1408c4f14a6 0xd4c02b8a13010a 0x146f386030f7a 0x14c005802700aa) (w 0x9c2029c05315f2 0x1e3c49289c1002a 0x10c326805712b2 0x1c5c04a8de70f7a))))))) (q (q (q (q (q (q (w 0x380403740439c4a 0x3bf202ac067009a 0x313c437856b05ae 0x15aa02bc98913e2) (w 0x26244f880571382 0x323c2378c4080af 0x18e1408c4f14a6 0xedc5768b5b12f1)) (q (w 0x15c0318fab1382 0x74011804300aa 0x14c09480190022 0x9a021c00b004e) (w 0x1f2029c04300d2 0x95448c4055955a 0x346c6478ccf05ae 0x9c1408055016e))) (q (q (w 0x10c00c8023146a 0x2c0298011003a 0x24944e0827080ab 0x240c49a888512b2) (w 0x74008812900aa 0x640118a35002a 0x2e005804300a6 0x28d40058735010d)) (q (w 0x14c00c80110046 0x2782005c0170086 0x255c00ac027008a 0x1400580030af2) (w 0xc2ae8db88087 0x68c4368a110ee2 0x9c00d81a50342 0x109c012801e8037)))) (q (q (q (w 0x6c79080030af2 0x6e00580430082 0x142467787ab12e1 0x1ab4252849d004a) (w 0x2e404880bb169e 0x34023816d0156 0x9402588388087 0x140018579002a)) (q (w 0x6c02880430082 0x2bb200dc00b004e 0x38c40488cef1d36 0x2742021c98913e2) (w 0x5b40b38079030a 0x26243b380250086 0x6e001801b000a 0x10e01281e3175d))) (q (q (w 0x2554464855d1299 0x10401280431212 0x9c00185790036 0x33ac404401b8016) (w 0x346c17740438012 0x323c2aa40458082 0x10a022c041008a 0xe1400f4043800a)) (q (w 0x942bc800b002a 0x7e00d80030086 0x10c00f8f030089 0x6e00d8025000a) (w 0x360c007805d1039 0x13dc2e1805b0312 0x27246748031007e 0x59c0b682f112ae))))) (q (q (q (q (w 0x170c60784e2801f 0x22cc04d80ab1e52 0x3c006803b00b2 0x3e0b6800b004e) (w 0x7e03c8ce91419 0x8b43258d5b0069 0x1dc0308b1b16c2 0x3401d805100b2)) (q (w 0x9c0b6800f003e 0xc00280250af2 0x2012006c00b0036 0x2344cc802f1bd6) (w 0xcbc0b682a3014e 0x38943f687cb126e 0x9c1508065061a 0xc00280250af2))) (q (q (w 0x3e006800b0036 0x11440c28cef009d 0x5b40b38079141a 0x14012800d001e) (w 0x2012006c01b0006 0x389c13f88030066 0xa841848d07061a 0x33bc1d4400f8af2)) (q (w 0x1fa447b890b1222 0x27c471885550116 0x389438b85991312 0x2af43f687cb0ba2) (w 0xac0148809001e 0x241c2816d00f2 0x15e40028025001a 0x2c013801b0006)))) (q (q (q (w 0x12541ce88088013 0x45450a894c801b 0xd4c10380351f42 0x340528e190072) (w 0x1e4509857912de 0x1a24000400d82da 0x9fc1b687fd1a92 0x32007ce250e4a)) (q (w 0x9c0128655000a 0xd2006c0030012 0x18ec122829f0496 0x2dcc61f842d0b9e) (w 0x314a00dc3c91742 0x6c00fc38f0c32 0x21413f87568053 0xa62009c0270026))) (q (q (w 0x6c5d0803d01ba 0x7c1e48b731a2a 0x9c0c48f7d08b2 0x2c2bc80150082) (w 0x253410987508037 0x99411982d312aa 0x15847138e190072 0x30fc21685cf16ae)) (q (w 0xf245b980071742 0x33bc50f801f0052 0x9c00a801b0302 0x26244f885790016) (w 0x59c0128e250e2e 0x1f2c00285d100f2 0x26400980cb0fda 0xc0068a1302da)))))) (q (q (q (q (w 0x91431d40158012 0xb41e0401b80be 0x294c09188c909da 0x37440a833704fe) (w 0x80c00d8035000e 0x25a42d3844b0b8e 0x15e4722835303c6 0x1fb471287170e8a)) (q (w 0x5b404c80791426 0x374c3a8862a800f 0xb4c11b82131516 0x1974713803904ca) (w 0x540038e45001e 0x142e880130196 0x284c0b680790132 0x1d1438b87cb004a))) (q (q (w 0x340208e250fda 0x2421d800b004e 0x160048af90006 0xc140da830d0001) (w 0x5b405380790616 0x2400280271426 0x82000c00915f2 0x33bc59640058ae6)) (q (w 0xc4c48783004a 0x4008801d0252 0x24bc00281568007 0x6940d1818b085e) (w 0x9c026875d0342 0xc00080230032 0x28d2002c003070e 0x4400c80050e6a)))) (q (w 0x1600180010046 0x4400e812900d9 0x1c2003c0050002 0x1c04380491b9a) (w 0x740118003000a 0x409480190022 0x37002e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h62 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3904,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z1875,(R Z2778 u62 62)⟩,⟨⟨Z307,Z4007,Z307,Z307⟩,(R u32 Z1191 32),(R Z2059 u112 112),Z3086⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,(R (R Z1388 u75 75) u95 95),(R u48 Z2242 48),Z3498⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1668 1) 34),(R Z2539 u97 97),Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R u34 Z1917 34),Z2872⟩,⟨⟨Z342,Z4026,Z342,Z342⟩,(R Z1234 u96 96),Z2100,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R Z614 u75 75),Z4127,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u32 Z1412 32),Z2294,Z3575⟩,⟨(R u82 Z901 82),Z1752,(R (R Z2620 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z194,Z3944,Z194,Z194⟩,(R u18 Z1089 18),(R Z1979 u55 55),Z2912⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1273,(R u98 Z2151 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z657 79),(R Z4151 u62 62),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1464,(R Z2354 u62 62),Z3617⟩,⟨Z936,Z1791,Z2673,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2019 48),Z2968⟩,⟨⟨(R u65 Z449 65),(R Z4064 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3397⟩,⟨⟨(R u79 Z752 79),(R Z4167 u62 62),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1532,(R u48 Z2448 48),Z3680⟩,⟨Z967,(R u98 Z1829 98),Z2719,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1882,Z2783⟩,⟨⟨(R Z321 u15 15),Z4011,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u32 Z1199 32),Z2067,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,(R Z4113 u62 62),Z532,Z532⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2257,Z3521⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4030,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1242,(R Z2111 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,Z1424,(R Z2302 u61 61),Z3585⟩,⟨(R u82 Z907 82),Z1765,(R (R Z2645 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z1985,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z405,(R Z4049 u62 62),Z405,Z405⟩,Z1287,(R u98 Z2158 98),Z3325⟩,⟨⟨Z669,Z4155,Z669,Z669⟩,(R (R Z1473 u31 31) u61 61),Z2375,Z3632⟩,⟨Z941,(R Z1796 u97 97),Z2681,Z3835⟩⟩,⟨⟨⟨Z276,Z3991,Z276,Z276⟩,Z1156,(R u48 Z2026 48),Z2992⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R u82 Z1331 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3428⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1546,(R (R u48 Z2458 48) u64 64),Z3688⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R Z1899 u97 97),Z2795⟩,⟨⟨(R u79 Z331 79),(R Z4015 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1211,Z2077,Z3112⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R u32 Z1399 32),Z2269,Z3539⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z146,Z3935,Z146,Z146⟩,Z1075,(R u98 Z1942 98),Z2898⟩,⟨⟨Z377,Z4034,Z377,Z377⟩,Z1251,(R u34 Z2122 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z638,Z4143,Z638,Z638⟩,Z1436,(R u125 Z2322 125),Z3593⟩,⟨(R u82 Z914 82),Z1770,Z2653,Z3809⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3955,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z2946⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2170,Z3335⟩,⟨⟨Z701,Z4159,Z701,Z701⟩,(R Z1494 u95 95),(R Z2379 u112 112),Z3639⟩,⟨Z951,(R u34 Z1802 34),Z2694,Z3845⟩⟩,⟨⟨⟨Z289,Z3996,Z289,Z289⟩,(R (R Z1177 u95 95) u119 119),Z2034,Z3004⟩,⟨⟨Z492,Z4097,Z492,Z492⟩,Z1341,(R u48 Z2228 48),Z3456⟩,⟨(R u32 Z789 32),(R u32 Z1620 32),Z2488,Z3704⟩,⟨(R u18 Z985 18),Z1854,(R u125 Z2735 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3920,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,(R u34 Z1906 34),Z2804⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1218,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1404,Z2276,Z3546⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2598,Z3784⟩⟩,⟨⟨⟨Z184,(R Z3939 u62 62),Z184,Z184⟩,(R u18 Z1082 18),Z1955,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,Z1262,(R u34 Z2132 34),(R u125 Z3209 125)⟩,⟨⟨(R u79 Z647 79),Z4147,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1446 u96 96),(R u48 Z2331 48),Z3602⟩,⟨Z924,Z1780,Z2664,Z3817⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3959,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z2011,(R u125 Z2957 125)⟩,⟨⟨(R u1 Z426 1),Z4060,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2185,Z3357⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,(R u32 Z1503 32),(R u63 Z2394 63),Z3651⟩,⟨Z962,(R u34 Z1814 34),Z2700,Z3854⟩⟩,⟨⟨⟨Z300,Z4003,Z300,Z300⟩,Z1182,Z2044,Z3016⟩,⟨⟨Z504,Z4104,Z504,Z504⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2235 48),Z3491⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2513,Z3722⟩,⟨(R u82 Z1000 82),Z1867,(R Z2749 u119 119),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3906,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z1877,(R Z2779 u62 62)⟩,⟨⟨Z310,Z4008,Z310,Z310⟩,Z1192,(R Z2063 u112 112),Z3087⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,(R (R Z1389 u95 95) u123 123),Z2247,Z3500⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1669 1) 34),Z2541,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,(R u34 Z1918 34),Z2875⟩,⟨⟨(R u79 Z343 79),Z4027,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1235,Z2102,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R Z615 u75 75),Z4128,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u32 Z1413 32),(R Z2297 u61 61),Z3578⟩,⟨(R u82 Z902 82),Z1754,Z2630,Z3793⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3945,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1094 18),(R Z1982 u55 55),Z2920⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1274,(R u98 Z2152 98),Z3317⟩,⟨⟨(R u79 Z658 79),(R Z4152 u62 62),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1469 u31 31) u61 61),Z2362,Z3618⟩,⟨Z937,Z1792,Z2678,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2020 48),Z2969⟩,⟨⟨(R u65 Z450 65),Z4079,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1534,(R u48 Z2450 48),Z3682⟩,⟨Z969,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z1892,Z2787⟩,⟨⟨(R Z322 u15 15),Z4012,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u32 Z1200 32),Z2070,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z533 u15 15),Z4114,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2258,Z3524⟩,⟨Z830,(R u34 Z1720 34),(R u34 (R u18 Z2561 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1071,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z349,Z4031,Z349,Z349⟩,Z1245,(R Z2115 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z624,(R Z4132 u62 62),Z624,Z624⟩,Z1428,Z2309,Z3587⟩,⟨(R u82 Z909 82),Z1766,(R (R Z2646 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z1991,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1288,(R u98 Z2160 98),Z3327⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R u125 Z1480 125),(R Z2376 u112 112),Z3633⟩,⟨Z948,Z1799,Z2682,Z3837⟩⟩,⟨⟨⟨Z281,Z3993,Z281,Z281⟩,Z1158,(R u48 Z2028 48),Z2994⟩,⟨⟨(R Z483 u2 2),Z4091,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3439⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R Z1548 u96 96),(R (R u48 Z2459 48) u64 64),Z3691⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R u125 Z2731 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3916,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1039,(R Z1900 u97 97),Z2799⟩,⟨⟨Z332,(R Z4016 u62 62),Z332,Z332⟩,Z1212,Z2080,Z3113⟩,⟨⟨Z585,Z4119,Z585,Z585⟩,(R u32 Z1400 32),(R Z2270 u112 112),Z3540⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3936,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1076,(R u98 Z1943 98),Z2901⟩,⟨⟨Z378,Z4036,Z378,Z378⟩,Z1254,(R u34 Z2125 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z640 u15 15),Z4144,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1440,(R Z2324 u111 111),Z3594⟩,⟨(R u82 (R Z916 u66 66) 82),Z1777,Z2654,Z3810⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3956,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z2948⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2172,Z3337⟩,⟨⟨Z704,Z4160,Z704,Z704⟩,Z1500,(R u63 (R u48 Z2385 48) 63),Z3641⟩,⟨Z952,(R u34 Z1810 34),Z2696,Z3847⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z3007⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,Z1343,(R u48 Z2229 48),Z3458⟩,⟨(R u48 Z790 48),(R u32 Z1623 32),Z2499,Z3716⟩,⟨(R u82 Z997 82),Z1855,Z2736,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3921,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,(R u34 Z1910 34),Z2805⟩,⟨⟨Z336,Z4022,Z336,Z336⟩,Z1224,Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z611,(R Z4123 u62 62),Z611,Z611⟩,(R u32 Z1406 32),Z2281,Z3553⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2615 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,(R u18 Z1083 18),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z388,Z4042,Z388,Z388⟩,Z1264,(R u34 Z2134 34),(R u125 Z3211 125)⟩,⟨⟨(R u79 Z648 79),Z4148,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1447,(R u48 Z2333 48),Z3613⟩,⟨Z926,Z1781,Z2665,Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3960 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R u48 Z2013 48),Z2958⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3384⟩,⟨⟨Z721,(R Z4164 u62 62),Z721,Z721⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3661⟩,⟨Z963,(R u98 Z1826 98),Z2706,Z3858⟩⟩,⟨⟨⟨Z303,Z4004,Z303,Z303⟩,(R u32 Z1184 32),Z2047,Z3017⟩,⟨⟨(R Z509 u66 66),Z4106,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2236 48),Z3493⟩,⟨(R u48 Z795 48),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2525,Z3724⟩,⟨(R u82 Z1007 82),Z1868,Z2753,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,Z1880,Z2781⟩,⟨⟨Z316,Z4009,Z316,Z316⟩,(R u32 Z1196 32),Z2064,Z3091⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2252,Z3506⟩,⟨(R u79 Z808 79),(R u34 Z1715 34),(R u34 (R u18 Z2551 18) 34),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u34 Z1922 34),Z2878⟩,⟨⟨(R u79 Z344 79),Z4028,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1236,Z2103,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R Z616 u75 75),Z4129,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1418,(R Z2299 u61 61),Z3579⟩,⟨(R u82 Z903 82),Z1763,(R (R Z2641 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R Z1983 u55 55),Z2922⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,Z1277,(R u98 Z2154 98),Z3318⟩,⟨⟨(R u79 Z659 79),Z4153,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1470 u31 31) u61 61),Z2364,Z3619⟩,⟨Z938,(R Z1794 u97 97),Z2679,Z3832⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),Z2021,(R Z2990 u62 62)⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1328 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3417⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z1535,(R u48 Z2453 48),Z3684⟩,⟨Z970,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,Z1893,Z2793⟩,⟨⟨(R u79 Z328 79),Z4013,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1202 32),Z2074,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4116,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1394,Z2259,Z3536⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1072,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1247,Z2117,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,Z1429,Z2320,Z3589⟩,⟨(R u82 Z910 82),Z1768,Z2647,Z3803⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3953,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z1997,(R Z2937 u61 61)⟩,⟨⟨(R u1 Z415 1),Z4053,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3328⟩,⟨⟨Z694,(R Z4157 u62 62),Z694,Z694⟩,(R u125 Z1491 125),(R Z2377 u112 112),Z3635⟩,⟨Z949,(R u34 Z1800 34),Z2690,Z3841⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z1161,(R u48 Z2029 48),Z2995⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,(R u82 Z1334 82),Z2223,Z3441⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u32 Z1617 32),(R (R u48 Z2460 48) u64 64),Z3697⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2733,Z3883⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3917 u62 62),Z88,Z88⟩,Z1043,(R Z1903 u97 97),Z2801⟩,⟨⟨Z333,Z4017,Z333,Z333⟩,Z1214,Z2083,Z3117⟩,⟨⟨Z587,Z4120,Z587,Z587⟩,(R u32 Z1401 32),(R Z2271 u112 112),Z3542⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2594,Z3773⟩⟩,⟨⟨⟨Z172,Z3937,Z172,Z172⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2904⟩,⟨⟨Z379,Z4038,Z379,Z379⟩,Z1256,(R u34 Z2128 34),(R u125 Z3175 125)⟩,⟨⟨(R u79 Z645 79),Z4145,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1441 u96 96),Z2329,Z3595⟩,⟨Z917,Z1778,Z2655,Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3957,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,(R (R Z2009 u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨(R u1 Z423 1),Z4058,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),Z2174,Z3339⟩,⟨⟨Z718,(R Z4161 u62 62),Z718,Z718⟩,(R u32 Z1501 32),(R u63 (R u48 Z2388 48) 63),Z3642⟩,⟨Z960,(R u34 Z1811 34),Z2697,Z3848⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3998,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2041,Z3010⟩,⟨⟨Z498,(R Z4101 u62 62),Z498,Z498⟩,Z1349,(R u48 Z2230 48),Z3488⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2511,Z3718⟩,⟨(R u82 Z998 82),Z1860,(R u125 Z2744 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3922,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R u34 Z1911 34),Z2859⟩,⟨⟨(R u79 Z340 79),Z4023,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1227,Z2094,(R Z3121 u123 123)⟩,⟨⟨(R Z612 u75 75),Z4125,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u32 Z1407 32),Z2283,Z3561⟩,⟨(R u18 Z890 18),Z1746,(R (R Z2616 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3942,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),Z1959,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z398,Z4043,Z398,Z398⟩,Z1265,(R u98 Z2145 98),(R u125 Z3212 125)⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1452,(R u48 Z2342 48),Z3614⟩,⟨Z934,Z1789,Z2670,Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3981,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,Z2015,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3388⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u32 Z1514 32),(R u63 Z2399 63),Z3668⟩,⟨Z964,(R u98 Z1827 98),Z2707,Z3860⟩⟩,⟨⟨⟨Z304,Z4005,Z304,Z304⟩,(R u32 Z1187 32),Z2053,Z3071⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2240 48),Z3495⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u1 Z1663 1) 34),(R Z2537 u97 97),Z3726⟩,⟨(R u82 Z1009 82),Z1872,Z2756,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1881,Z2782⟩,⟨⟨Z319,Z4010,Z319,Z319⟩,(R u32 Z1197 32),Z2065,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,(R (R Z1391 u75 75) u123 123),Z2253,Z3517⟩,⟨Z814,(R u34 Z1716 34),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u34 Z1923 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z345,Z4029,Z345,Z345⟩,Z1239,Z2106,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z617,Z4130,Z617,Z617⟩,Z1423,(R Z2300 u61 61),Z3582⟩,⟨(R u82 Z906 82),Z1764,(R (R Z2642 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3949,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,Z1286,(R u98 Z2157 98),Z3319⟩,⟨⟨(R u79 Z660 79),Z4154,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1471 u31 31) u61 61),Z2374,Z3620⟩,⟨Z940,(R Z1795 u97 97),Z2680,Z3833⟩⟩,⟨⟨⟨Z275,Z3986,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),(R u48 Z2025 48),(R Z2991 u62 62)⟩,⟨⟨(R Z455 u75 75),Z4083,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u82 Z1329 82),(R (R Z2220 u75 75) u123 123),Z3422⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z1545,(R (R u48 Z2456 48) u64 64),Z3686⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3914,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,Z1894,Z2794⟩,⟨⟨Z329,Z4014,Z329,Z329⟩,Z1205,Z2076,Z3111⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,(R u32 Z1395 32),Z2265,Z3538⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3934,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1074,(R u98 Z1938 98),Z2897⟩,⟨⟨Z369,(R Z4033 u62 62),Z369,Z369⟩,Z1248,(R u34 Z2119 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z637,Z4142,Z637,Z637⟩,Z1430,(R u125 Z2321 125),Z3591⟩,⟨(R u82 Z912 82),Z1769,Z2652,Z3806⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3954,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),Z2166,Z3333⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,(R u125 Z1493 125),(R Z2378 u112 112),Z3637⟩,⟨Z950,(R u34 Z1801 34),Z2691,Z3842⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,Z1167,(R u48 Z2031 48),Z3003⟩,⟨⟨Z491,Z4095,Z491,Z491⟩,Z1337,(R u48 Z2224 48),Z3451⟩,⟨Z777,(R u32 Z1618 32),(R (R u48 Z2461 48) u64 64),Z3703⟩,⟨(R u18 Z983 18),Z1852,(R u125 Z2734 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1044,Z1905,Z2802⟩,⟨⟨(R u79 Z334 79),Z4018,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1215,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z607,Z4121,Z607,Z607⟩,Z1403,(R Z2275 u112 112),Z3543⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2597,Z3774⟩⟩,⟨⟨⟨Z173,Z3938,Z173,Z173⟩,(R u18 Z1081 18),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,Z1259,(R u34 Z2131 34),(R u125 Z3208 125)⟩,⟨⟨(R u79 Z646 79),Z4146,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1442 u96 96),(R u48 Z2330 48),Z3596⟩,⟨Z922,Z1779,Z2656,Z3816⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3958,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R (R Z2010 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z424 1),Z4059,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2179,Z3341⟩,⟨⟨Z719,Z4162,Z719,Z719⟩,(R u32 Z1502 32),(R u63 (R u48 Z2390 48) 63),Z3644⟩,⟨Z961,(R u34 Z1813 34),Z2699,Z3849⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4002,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2043,Z3015⟩,⟨⟨Z501,Z4103,Z501,Z501⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3489⟩,⟨(R u48 Z792 48),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2512,Z3719⟩,⟨(R u82 Z999 82),Z1866,(R u125 Z2746 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1052,(R u34 Z1916 34),Z2871⟩,⟨⟨(R u79 Z341 79),Z4024,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1229 u96 96),Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z613 u75 75),Z4126,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u32 Z1411 32),Z2285,Z3572⟩,⟨(R u18 (R Z900 u2 2) 18),Z1751,(R (R Z2619 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3943,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1088 18),Z1962,(R Z2911 u128 128)⟩,⟨⟨Z399,Z4044,Z399,Z399⟩,Z1267,(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z656 79),Z4150,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1455,(R u48 Z2344 48),Z3616⟩,⟨Z935,Z1790,Z2671,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3982,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R u48 Z2016 48),Z2965⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3390⟩,⟨⟨Z723,(R Z4166 u62 62),Z723,Z723⟩,(R Z1525 u62 62),(R u48 Z2446 48),Z3670⟩,⟨Z966,(R u98 Z1828 98),Z2710,Z3861⟩⟩,⟨⟨⟨Z306,Z4006,Z306,Z306⟩,(R u32 Z1190 32),Z2056,Z3085⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,Z1369,(R u48 Z2241 48),Z3496⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R u1 Z1666 1) 34),(R Z2538 u97 97),Z3733⟩,⟨(R u82 Z1010 82),Z1874,Z2757,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

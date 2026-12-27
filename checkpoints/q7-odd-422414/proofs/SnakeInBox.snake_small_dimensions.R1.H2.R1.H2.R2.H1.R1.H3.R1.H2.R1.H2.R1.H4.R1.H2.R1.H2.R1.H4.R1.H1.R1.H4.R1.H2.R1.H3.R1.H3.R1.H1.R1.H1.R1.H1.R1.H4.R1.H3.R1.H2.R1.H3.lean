import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1876131) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 114912858267791) (lf 16309313715)) (node (node (lf 11745222795) (lf 136353267253326) (lf 11745222795) (lf 11745222795)) (lf 63225878437907) (lf 16443482325) (lf 3244315)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 121510666338508) (lf 3211609)) (node (lf 1876137) (lf 1035941177416278150) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 5436448785) (lf 66527500640313)) (node (node (lf 114910844559501) (lf 15435874405) (lf 114910844559501) (lf 114910844559501)) (lf 7852171315) (lf 5973401685) (lf 3457327)) (node (lf 14698111115) (lf 499757) (lf 1585318752055590944) (lf 3424615)) (node (lf 100616656707719) (lf 1663051) (lf 1630362445917274154) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 128655075131446) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 63228026200147) (lf 1794235)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 170428060852274) (lf 119311441666201) (lf 3440955)) (node (lf 1319055) (lf 581699) (lf 958565) (lf 3408241)) (node (lf 11879653543) (lf 129206509461643) (lf 132507057873069) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 1089990970954113170) (lf 3293443)) (node (lf 1761415) (lf 8120639529) (lf 14698504347) (lf 3342661)) (node (lf 1335331) (lf 56630687899719) (lf 127558852821158) (lf 3506553)) (node (lf 58827831861259) (lf 15906480331) (lf 132506990739664) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 114363102478478) (lf 66528306159701)) (node (node (lf 13892706439) (lf 126458199326806) (lf 13892706439) (lf 13892706439)) (lf 100617462112403) (lf 1761367) (lf 3178789)) (node (lf 10537361555) (lf 12685107371) (lf 778331) (lf 3318163)) (node (lf 1026919682631073954) (lf 7047028807) (lf 136905372803273) (lf 10939924496))) (node (node (node (lf 1122313) (lf 128654538260526) (lf 1122313) (lf 1122313)) (lf 25841409253391) (lf 132505178595533) (lf 1693419987324829752)) (node (node (lf 7674638247921714299016) (lf 16107044965) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 5973401625) (lf 3309875)) (node (lf 33537319477275) (lf 103916332548268) (lf 63229100089443) (lf 3211625)) (node (lf 127005338427527) (lf 50033081278475) (lf 130307900137643) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 26941189333009) (lf 63228026183699) (lf 7852499005)) (node (lf 12282175635) (lf 12416639143) (lf 1117012018962530504) (lf 3375425)) (node (lf 2214830105) (lf 630857) (lf 2007269) (lf 3506545)) (node (lf 12416589993) (lf 1053962173263995018) (lf 1067481769849749676) (lf 10940022812))) (node (node (node (lf 43433863553039) (lf 15704342595) (lf 43433863553039) (lf 43433863553039)) (lf 132503030800529) (lf 7852433491) (lf 3482023)) (node (lf 1253401) (lf 136901614297257) (lf 6241869901) (lf 3342667)) (node (lf 811043) (lf 56630151012359) (lf 1908841) (lf 3375485)) (node (lf 102816082665643) (lf 14027432077) (lf 1085497268139327664) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 5436465229) (lf 136905641320661)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 1540282755513507910) (lf 3309861)) (node (lf 102814874558611) (lf 4094124085) (lf 6376087631) (lf 3490145)) (node (lf 56628540153895) (lf 14027399367) (lf 9150666052578913616040) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 132505178595473) (lf 136905573990584)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 5973385241) (lf 3424567)) (node (lf 121506840682637) (lf 4094107697) (lf 133606435250403) (lf 3391851)) (node (lf 8486322021408760414342) (lf 99740291233316286277107722) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 86321394720907) (lf 12483076154) (lf 86321394720907) (lf 86321394720907)) (lf 3288702993) (lf 133605092925651) (lf 208914994659388)) (node (lf 1761433) (lf 3825655861) (lf 1794139) (lf 3506497)) (node (lf 2214797329) (lf 1876169) (lf 1612345848116297798) (lf 3277173)) (node (lf 15637881001) (lf 7315497035) (lf 62129722499121) (lf 10469531676))) (node (node (node (lf 9731956875) (lf 117661569302606) (lf 9731956875) (lf 9731956875)) (lf 1080961228892078224) (lf 7852499029) (lf 3326221)) (node (lf 14563877013) (lf 833265998702641304) (lf 6241869853) (lf 3162451)) (node (lf 1859747) (lf 118211393167559) (lf 66527500755017) (lf 3506557)) (node (lf 102816082649227) (lf 44535523139655) (lf 64329148424243) (lf 13825064995)))) (node (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 7583965263) (lf 1117027414004498644)) (node (node (lf 82209907429036952849072136) (lf 128657491050586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8929061901273685835922) (lf 14564384967) (lf 3244331)) (node (lf 120409073885339) (lf 4094124085) (lf 6241787937) (lf 3309923)) (node (lf 56628540137479) (lf 14564335817) (lf 59930564976683) (lf 9664503824))) (node (node (node (lf 5033517067) (lf 119858981978166) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 1080978823225868432) (lf 1990875)) (node (node (lf 1269907) (lf 133056342933606) (lf 1269907) (lf 1269907)) (lf 9002857885867424759956) (lf 103972048106303450790821912) (lf 3211577)) (node (lf 8117414157133615939724) (lf 175925887434800) (lf 1876069) (lf 3244397)) (node (lf 7046766631) (lf 129207314784459) (lf 7584194637) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 1089990970954121427) (lf 3187075)) (node (lf 1499283) (lf 66524279136281) (lf 12765570287955624935450) (lf 3195205)) (node (lf 10805813393) (lf 125358554317000) (lf 128108608643271) (lf 3375481)) (node (lf 58827026571307) (lf 7315628109) (lf 1657386792527724592) (lf 15369207836))) (node (node (node (lf 113809185431687) (lf 126457662455886) (lf 113809185431687) (lf 113809185431687)) (lf 63225878454323) (lf 14295916693) (lf 3522833)) (node (lf 7969822190145161560200) (lf 1531963) (lf 6241755165) (lf 3408215)) (node (lf 1417379) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3408255)) (node (lf 8633859947400709554314) (lf 12322848423588720623630) (lf 1666395090623021106) (lf 14630469667))))) (node (node (node (node (node (lf 1138823) (lf 15435874339) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 113813078204559) (lf 1099011914909499570)) (node (node (lf 13892706443) (lf 119861129461846) (lf 13892706443) (lf 13892706443)) (lf 92484965266054652776169490) (lf 14832803989) (lf 3277083)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 121510666338460) (lf 3359067)) (node (lf 1482925) (lf 1035945575462789254) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 1368199) (lf 11677769774) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 7583965257) (lf 1693419988130267224)) (node (node (lf 114910844690577) (lf 15436914790) (lf 114910844690577) (lf 114910844690577)) (lf 4094107701) (lf 66526426882133) (lf 3522863)) (node (lf 14698373275) (lf 499741) (lf 1585318751787155488) (lf 3457383)) (node (lf 127005875314855) (lf 50033081294923) (lf 1630361895557480490) (lf 133050571571216))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 3288719405) (lf 63228026216531) (lf 133056612221114)) (node (node (lf 954848893111279762) (lf 133057014022256) (lf 954848893111279762) (lf 954848893111279762)) (lf 170428060852262) (lf 136903762043033) (lf 3506491)) (node (lf 1269903) (lf 614467) (lf 1876195) (lf 3441009)) (node (lf 12416524455) (lf 1053962173398221003) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 25839664226315) (lf 14630469699) (lf 25839664226315) (lf 25839664226315)) (lf 132503030849705) (lf 1744981) (lf 3326211)) (node (lf 1761463) (lf 8120639513) (lf 990912328639266970) (lf 3211591)) (node (lf 319523) (lf 56629748359175) (lf 1044962122311188646) (lf 3539321)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 132506990739632) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 114363102445710) (lf 7852679221)) (node (node (lf 113811198697607) (lf 128657222615126) (lf 113811198697607) (lf 113811198697607)) (lf 133602945179827) (lf 48934106587207) (lf 3195173)) (node (lf 10537361547) (lf 12550824107) (lf 778327) (lf 3375457)) (node (lf 1368103) (lf 5973352521) (lf 136905372803241) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 131953073193006) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417126) (lf 114912858316945) (lf 136905641107641)) (node (node (lf 7674638256168252850316) (lf 16108003440) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 66526426882121) (lf 3326259)) (node (lf 51131384569877) (lf 103916332548252) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 127005875298439) (lf 58829174300683) (lf 15772442795) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (lf 3288719377) (lf 102157552558725185994768402) (lf 7315628093)) (node (lf 14429659283) (lf 12282388647) (lf 977398781112287384) (lf 3408193)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 1892455) (lf 3359091)) (node (lf 11879653513) (lf 1679437) (lf 1080994217999302828) (lf 95667980976156))) (node (node (node (lf 43433863536651) (lf 16107044931) (lf 43433863536651) (lf 43433863536651)) (lf 797232803100295312) (lf 6241853525) (lf 3514795)) (node (lf 48932092846089) (lf 136901614297241) (lf 761947) (lf 3359055)) (node (lf 1368227) (lf 56630687883271) (lf 66528037642343) (lf 3391869)) (node (lf 96218878664843) (lf 15906611405) (lf 1990771) (lf 12215148598)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 62127843434573) (lf 136905641320629)) (node (node (lf 26939175854089) (lf 14630559834) (lf 26939175854089) (lf 26939175854089)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 3326245)) (node (lf 120407060603027) (lf 4094124077) (lf 6376054863) (lf 3514795)) (node (lf 30239724199943) (lf 14564270279) (lf 1925227) (lf 113259361976336))) (node (node (node (lf 5033287691) (lf 12214362166) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 132505178579089) (lf 1121530463204868280)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 8120901705) (lf 3473719)) (node (lf 6936696433977169445004) (lf 4094107681) (lf 1053968771944571042) (lf 3441003)) (node (lf 8486322024707295297670) (lf 120410416455883) (lf 7584194667) (lf 10201096216))) (node (node (node (lf 95117487743115) (lf 15369453626) (lf 95117487743115) (lf 95117487743115)) (lf 7583703085) (lf 133605361361107) (lf 208914457788476)) (node (lf 12282175623) (lf 3825655849) (lf 51133398278219) (lf 3522881)) (node (lf 270361) (lf 1745101) (lf 1612345848116297766) (lf 3309941)) (node (lf 15637749897) (lf 6241787981) (lf 62129454063665) (lf 113260167282716))) (node (node (node (lf 96216999387275) (lf 119860592590926) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 14564368595) (lf 3211535)) (node (lf 12416458905) (lf 1116994424628740248) (lf 761941) (lf 3277139)) (node (lf 434221) (lf 127007486189767) (lf 66527500754985) (lf 3539325)) (node (lf 129205167055019) (lf 44535523139599) (lf 1666395641519816786) (lf 13825761358)))) (node (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 5436465169) (lf 1103514964915290292)) (node (node (lf 82209907429036952849055752) (lf 131956025983066) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 14430134471) (lf 3326251)) (node (lf 12550627475) (lf 4094124077) (lf 5973352481) (lf 3342691)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 58830516477995) (lf 15369109520))) (node (node (node (lf 9597722763) (lf 12214640694) (lf 9597722763) (lf 9597722763)) (lf 96768768688270) (lf 1728595) (lf 1990843)) (node (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (lf 1499191) (lf 136903762043093) (lf 3326265)) (node (lf 8117414155484147122316) (lf 175925887434784) (lf 827491) (lf 3309933)) (node (lf 3825606697) (lf 120410282221707) (lf 7584194605) (lf 10201374744))) (node (node (node (lf 112710479126669) (lf 133053390143546) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 981902380739747986) (lf 3195139)) (node (lf 1761427) (lf 3825639449) (lf 12765570287405265141786) (lf 3227973)) (node (lf 10805780625) (lf 1630279) (lf 128108608413863) (lf 3408249)) (node (lf 58827831877675) (lf 6241755149) (lf 1657386792259289136) (lf 126454307012636))) (node (node (node (lf 11745239183) (lf 128656685744206) (lf 11745239183) (lf 11745239183)) (lf 32439284424723) (lf 14832836821) (lf 3490073)) (node (lf 1269787) (lf 33539064422427) (lf 761885) (lf 3424599)) (node (lf 1482915) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 8633913990596238000266) (lf 12322848423588720590862) (lf 16443662563) (lf 14631067738))))) (node (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 114363102478534) (lf 2007157)) (node (node (lf 113811198697611) (lf 14362124374) (lf 113811198697611) (lf 113811198697611)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3326235)) (node (lf 10404224881745549475850) (lf 1414162721943142426) (lf 121510666272924) (lf 3391835)) (node (lf 1876141) (lf 1646665) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 1630343) (lf 15369355310) (lf 1630343) (lf 1630343)) (lf 26941189349415) (lf 5436416017) (lf 1693419988130267192)) (node (node (lf 6493974569610265067656) (lf 15704342629) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639445) (lf 5973401673) (lf 3211569)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 1585317652275527712) (lf 3506535)) (node (lf 100617059360903) (lf 58829979623499) (lf 15906726115) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 133053121708086) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 50033618214931) (lf 7852630109)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 170427993702438) (lf 136903762026649) (lf 3522875)) (node (lf 10738679950) (lf 680003) (lf 1908965) (lf 3457393)) (node (lf 11342766217) (lf 981897982156300426) (lf 1080994218402152652) (lf 133051108442136))) (node (node (node (lf 25839664226311) (lf 1876035) (lf 25839664226311) (lf 25839664226311)) (lf 132503030849681) (lf 5973385299) (lf 3350935)) (node (lf 14429905031) (lf 94300641405253634983526424) (lf 1810525) (lf 3162443)) (node (lf 352291) (lf 56630687948871) (lf 127558852591782) (lf 3187075)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 132506990543024) (lf 11677319203)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 113813011087502) (lf 8121131061)) (node (node (lf 13892968591) (lf 131955757547606) (lf 13892968591) (lf 13892968591)) (lf 102816485367955) (lf 12617996333166656897094) (lf 3227941)) (node (lf 12550643867) (lf 846779546229620890) (lf 778319) (lf 3408225)) (node (lf 30239724216359) (lf 7047094345) (lf 8855486620552901755048) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 7674638256168252850312) (lf 16241279077) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443154611) (lf 66526426882073) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 103916332482716) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 15772246187) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 117660227125306) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7583703087) (lf 102158438002440724053245970) (lf 208914994790492)) (node (lf 1253511) (lf 101167352135846) (lf 1117012018962432152) (lf 3440961)) (node (lf 270365) (lf 1679561) (lf 57731273482311) (lf 3391859)) (node (lf 15637815465) (lf 5436448843) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 16241279043) (lf 43433863536647) (lf 43433863536647)) (lf 1080961229026328720) (lf 7852466261) (lf 3547567)) (node (lf 10330573028833030774804) (lf 136901614280857) (lf 6241869853) (lf 3457359)) (node (lf 1400995) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3416479)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 64329148555347) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 5436465225) (lf 134706483601589)) (node (node (lf 44532435656719) (lf 15369715802) (lf 44532435656719) (lf 44532435656719)) (lf 8929043885775664726162) (lf 119311441748167) (lf 3162407)) (node (lf 102814874558603) (lf 4094124061) (lf 6241853521) (lf 3539297)) (node (lf 56628540203047) (lf 15638012103) (lf 59930565173323) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 113261912113206) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 132505178546321) (lf 136904768684216)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 5973286937) (lf 3506487)) (node (lf 8117288054694580748428) (lf 4094042145) (lf 1089997568963535010) (lf 3457387)) (node (lf 3288670247) (lf 129206509478091) (lf 7315742797) (lf 113259898847256))) (node (node (node (lf 112709673787531) (lf 126456320278586) (lf 112709673787531) (lf 112709673787531)) (lf 3288670225) (lf 120410953375891) (lf 3129438)) (node (lf 14429659271) (lf 3825655833) (lf 12765570287955625001034) (lf 3547567)) (node (lf 270353) (lf 1876173) (lf 1612345848116068390) (lf 3342709)) (node (lf 1400875) (lf 7315529805) (lf 1657386792527921232) (lf 117658213859356))) (node (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 14832804051) (lf 3375377)) (node (lf 14563942553) (lf 1116994424628641944) (lf 6241820701) (lf 3342675)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 66528037642313) (lf 3359103)) (node (lf 129204361715851) (lf 43435743043599) (lf 1666395641519816754) (lf 14362001443)))) (node (node (node (node (lf 1171591) (lf 113261375242286) (lf 1171591) (lf 1171591)) (lf 15906349229) (lf 62127843434513) (lf 2039929)) (node (node (lf 114910844559503) (lf 133055537627226) (lf 114910844559503) (lf 114910844559503)) (lf 3825639475) (lf 118761685926086) (lf 3359023)) (node (lf 14698111123) (lf 4094124061) (lf 1585318752055656528) (lf 3359079)) (node (lf 100617059377319) (lf 15638143177) (lf 1630362445917470794) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 15369420854) (lf 11476770955) (lf 11476770955)) (lf 96768768655502) (lf 50033618231379) (lf 1925339)) (node (node (lf 1728659) (lf 131957099724906) (lf 1728659) (lf 1728659)) (lf 31339772796967) (lf 119311441764505) (lf 3359035)) (node (lf 8117414157133615890572) (lf 175925887369248) (lf 860261) (lf 3285391)) (node (lf 7046832169) (lf 129207314800843) (lf 110016382146554406048989228) (lf 15369175064))) (node (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 1089988771796639890) (lf 3227907)) (node (lf 14429905043) (lf 8120639541) (lf 14698569931) (lf 3260741)) (node (lf 88521223381137) (lf 47834058006599) (lf 127008828350631) (lf 3424633)) (node (lf 32438747488267) (lf 14027432139) (lf 132507057856689) (lf 128653330300956))) (node (node (node (lf 13892722831) (lf 131955220676686) (lf 13892722831) (lf 13892722831)) (lf 63225878470707) (lf 16443449557) (lf 3522841)) (node (lf 32437539397643) (lf 32439015923739) (lf 121510733455517) (lf 3490135)) (node (lf 1417385) (lf 127008023044231) (lf 108807751488355205353373736) (lf 3473791)) (node (lf 1417261) (lf 12322848423038629232654) (lf 134706483716307) (lf 1876003))))) (node (node (node (node (node (lf 1335431) (lf 15704342563) (lf 1335431) (lf 1335431)) (lf 3288702989) (lf 936862535504150670) (lf 8121131123)) (node (node (lf 11745222791) (lf 15369683030) (lf 11745222791) (lf 11745222791)) (lf 102816619602099) (lf 9003002018649834406036) (lf 3490077)) (node (lf 10404368996933625331722) (lf 103916399583387) (lf 121510263619740) (lf 3490139)) (node (lf 1876149) (lf 5973286983) (lf 136904835915945) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 7583965201) (lf 1693419988130136120)) (node (node (lf 7674566190327676371080) (lf 15705350250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 8120901719) (lf 3162419)) (node (lf 1286173) (lf 103916399599773) (lf 1859683) (lf 3539303)) (node (lf 127005875364007) (lf 58829979639883) (lf 15906726059) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 3288719401) (lf 63227757748243) (lf 7852630077)) (node (node (lf 1253523) (lf 136355683172466) (lf 1253523) (lf 1253523)) (lf 12416639155) (lf 136903761928345) (lf 3350935)) (node (lf 1318945) (lf 811075) (lf 1941733) (lf 3482023)) (node (lf 15637749927) (lf 1053955576194228362) (lf 1080994218402152620) (lf 136349643374616))) (node (node (node (lf 43431850270727) (lf 15435874371) (lf 43431850270727) (lf 43431850270727)) (lf 132503030833297) (lf 6241820755) (lf 3449251)) (node (lf 963870386017157254) (lf 136901614297269) (lf 6241869909) (lf 3244363)) (node (lf 417827) (lf 47834057990151) (lf 127008761233574) (lf 3219847)) (node (lf 90068884532266470469812234) (lf 15906513101) (lf 132506722107568) (lf 11678277678)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 1712209) (lf 112434528969722038816768052)) (node (node (lf 7600842263877932630150) (lf 133055269191766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816619585683) (lf 1540282755513507922) (lf 3260709)) (node (lf 14698127515) (lf 1548349) (lf 6376087639) (lf 3440993)) (node (lf 56628003282983) (lf 7047159881) (lf 9150634525732254580904) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 136351119769646) (lf 1812062219) (lf 1812062219)) (lf 1360113478899384334) (lf 114912858284177) (lf 136905574121656)) (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 8120901717) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 103915929829532) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 8486285992611741450374) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 9887797121271134789642) (lf 119859250413626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62125695688721) (lf 120410953392339) (lf 208914994790460)) (node (lf 1499289) (lf 1515577) (lf 1117012018828214424) (lf 3473729)) (node (lf 2214797329) (lf 1745097) (lf 57731273482279) (lf 3424627)) (node (lf 12416524425) (lf 6241755211) (lf 62129722695729) (lf 102265050841116))) (node (node (node (lf 9961593089371192508422) (lf 16643981379) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1080961229026295952) (lf 5973385237) (lf 3383707)) (node (lf 10330573028833030774792) (lf 136901614182553) (lf 6241869901) (lf 3490127)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 62129454243881) (lf 3441021)) (node (lf 102815948431499) (lf 1695823) (lf 64329148555315) (lf 12483584058)))) (node (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 62127843434569) (lf 136905641074869)) (node (node (lf 82208726765350394861289480) (lf 126458467762266) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8929061900174174208146) (lf 14564384979) (lf 3162411)) (node (lf 120407060603019) (lf 499771) (lf 6241853473) (lf 3162467)) (node (lf 56628003266567) (lf 13490512009) (lf 59930565173291) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 117659958689846) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 941365585509941392) (lf 1990891)) (node (node (lf 1220755) (lf 131956831289446) (lf 1220755) (lf 1220755)) (lf 16443220149) (lf 8120901657) (lf 3522871)) (node (lf 8117414157133615939732) (lf 3825606689) (lf 1089999767986790562) (lf 3539307)) (node (lf 3825541159) (lf 113813212455051) (lf 7315742765) (lf 117657945423896))) (node (node (node (lf 95118293049483) (lf 128655343566906) (lf 95118293049483) (lf 95118293049483)) (lf 7583703081) (lf 133605092909203) (lf 3162371)) (node (lf 14429905049) (lf 8120639543) (lf 12765570287955625000986) (lf 3178821)) (node (lf 10805813401) (lf 1876181) (lf 1612345298024710182) (lf 3252619)) (node (lf 32438747504683) (lf 5436448781) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 9731956871) (lf 15369617486) (lf 9731956871) (lf 9731956871)) (lf 63225610018867) (lf 16443416787) (lf 3490065)) (node (lf 119309428007061) (lf 1116994424494424216) (lf 761933) (lf 3359063)) (node (lf 1384611) (lf 127008023109831) (lf 66528037642281) (lf 3383707)) (node (lf 8633913991695816810658) (lf 12322848423588720623686) (lf 1666395641519685682) (lf 14362632278)))) (node (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 7583965261) (lf 66528305946681)) (node (node (lf 114909770817677) (lf 136354072559706) (lf 114909770817677) (lf 114909770817677)) (lf 4094074931) (lf 1777753) (lf 3440943)) (node (lf 12550627467) (lf 499765) (lf 1585318752055656480) (lf 3408231)) (node (lf 127005338443943) (lf 15638012041) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 63227757764691) (lf 1925307)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 136903762043081) (lf 3391803)) (node (lf 1319067) (lf 175925618933792) (lf 893029) (lf 3375473)) (node (lf 7046897705) (lf 120410416439435) (lf 132507057873101) (lf 126454038577176))) (node (node (node (lf 918828892453732493) (lf 13825065027) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849709) (lf 1089990970819895442) (lf 3260675)) (node (lf 1499271) (lf 3825541145) (lf 120410684874907) (lf 3293509)) (node (lf 88521156264080) (lf 56630151028807) (lf 127558852821190) (lf 3449251)) (node (lf 58827831894059) (lf 14832738507) (lf 132506789224625) (lf 131951865233436))) (node (node (node (lf 113811198713999) (lf 133054732320846) (lf 113811198713999) (lf 113811198713999)) (lf 63225610002451) (lf 14564368533) (lf 3162395)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 121510733389981) (lf 3539287)) (node (lf 1482921) (lf 963883583378350214) (lf 136905372803303) (lf 3506559)) (node (lf 3288703019) (lf 114912858300615) (lf 16309313747) (lf 1335397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232612c824d0f15 0x1064465c50d07ed 0x233e1cc8358919b 0x234620683910811) (w 0x234e2a8835b0939 0x1efa34fc75f0d3d 0x1ddc36448d5896e 0x231425b87c291af)) (q (w 0x1fc215840891b3 0x1b4e33686d291b7 0x1d7246ac8d51175 0x1b3636688dd8ebe) (w 0x1d0e3ae875f0e85 0x157a46fc259067d 0x13041ac48e18a62 0x238e3bb869c8983))) (q (q (w 0x1d763ae875f0e1d 0x1952472c56b0c45 0x1dd432a48e78efe 0x23ae3ac88e98cde) (w 0x1dd2476c7770e15 0x23be32a870b0eee 0x1ddc35e48f18a46 0x1b7c38486908d7b)) (q (w 0x23d61a588f382ea 0x1c8a47bc8eb0c4d 0x23ee2ab88f98cd2 0x189247ec8eb11c9) (w 0x235c34e48ff8eb2 0x24060e385908d3b 0x233a481c01d0815 0x1cfa482c40b07ba)))) (q (q (q (w 0x24263ba89078eee 0x242e2b586550bb6 0x2436215842f06b1 0x8fa33bc7130ced) (w 0x654115490f83e6 0x244e126833e9223 0x245644d84ed0fbd 0x245e32a866d0f01)) (q (w 0x220a48cc3150fbd 0x103248dc5090a16 0x77c1164905920a 0x247e31085da923b) (w 0x1c2c39f833f0a46 0xddc3ce49218d92 0x1d9435349238f2a 0xa160ba82850d12))) (q (q (w 0x163a353c2d7057d 0x1012492c3950ab6 0xce2493c429076e 0xc643274929862e) (w 0x241c38e492b8c1a 0x16cc2b585550baa 0x18a43a185d68e3b 0xd62483c5b30ad6)) (q (w 0x24b61c883810852 0x1b22149c2ab0525 0x69c2b0492f8d7a 0x24ce26186349263) (w 0x24d63b5876d0e19 0x21c249bc0d1103d 0x2340a24939811a 0x24f63fb800e9277))))) (q (q (q (q (w 0x205c3f58081001d 0x25063378768927f 0x1b444a1c7130e21 0x1bb24a3c521128b) (w 0x1c4c37749498e8e 0x199e33386b08ddf 0x252e3b5876d0d95 0x25360898117001d)) (q (w 0x1c2c381c7770e05 0x19ae33586c2929f 0x1c1a4a8c76d0d7d 0x2534427466b8cd6) (w 0x1fec007494d8fde 0x46408881150ff7 0x1fbc007494d929a 0x254e084810b0fdf))) (q (q (w 0x19524aac3770809 0x245c35b477b8ef6 0x12f625e84c0922f 0x1306410808d10e5) (w 0x255e3fd808310e5 0x8bc4acc6690d41 0x20c007495b8d9e 0x143428587f710e2)) (q (w 0x257e285881e92bb 0xd64400c801001d 0x258e284889492c3 0x189a4b2c7770d59) (w 0x259436449678d9a 0x1bea4b5c2c312d3 0x1ddc37b46fb8ebe 0x25be3f5800e92db)))) (q (q (q (w 0x1a844b8c7470ef9 0x25ce11786a18caa 0x2242351c66d0d45 0x25de41b897585ae) (w 0x25e641b84a7108d 0x1daa4bdc96d0e15 0x130c318497d8eda 0x26060e3818892ff)) (q (w 0x1a2a37bc8d70ded 0x1ae60ba86b90ece 0x47c4c1c0830289 0x261e046823a930b) (w 0x6224c4c11f001d 0xd2a4c5c8870fee 0x1994349498d8dae 0xa94479466582ea))) (q (q (w 0x2040a242a58696 0x1fde3fb89888d27 0x18d42a486131301 0x1032479c16b0c62) (w 0x14243fd49818936 0x263e471870a9313 0x26463f580c7001d 0x21324c9c9450679)) (q (w 0x46c3fd49958a16 0x1aba4cbc123023e 0x2666162830112a2 0x1c12375c7770dd5) (w 0x266e37c87058eda 0x2676446857f1111 0x18c234fc69f0d61 0x69c2b246b1859e)))))) (q (q (q (q (q (w 0x26860d3823e933f 0x102c20483830096 0x110c44b49a3810a 0x235c3ba49a59172) (w 0xc8c46bc655067a 0x215418a87da934f 0x26ae0f8823e9353 0x1f724d6c3230f95)) (q (w 0x1ae417249af8646 0x1f9c00746b99162 0x1fce3f9800e9363 0x2144d9c1f10475) (w 0x6be0b581ae936b 0x17942f1839b0b1d 0x1dfe389877e936f 0x26e62a285490c5d))) (q (q (w 0x26ee1cc839d0bcd 0x10341cc83dd0871 0x19a43a249bd8816 0x207c253882e937f) (w 0xd3c1a984389383 0x271630386269387 0x18a2397c7770e5d 0x102a3a1c5d50e86)) (q (w 0x77c18149c786f6 0x5fc17949c9863a 0x92c19f42f385ea 0x92c4ad833e85eb) (w 0x1d3e3af874e92b7 0x10344e5c3dd0791 0x1ddc3a549cd8816 0x273e0e4826a8eef)))) (q (q (q (w 0x1f40ca895b0f2d 0x143428488730982 0x22400744c180c2 0x19444a5833a92b7) (w 0x20e40ca889693a3 0x1d343b686ae93a7 0x19444a0874a93ab 0x1d2e13e831d0bea)) (q (w 0x3a4a0c7590c51 0x17224ebc0e101b6 0x15ac3a149d98a8e 0x1b2419d47438b66) (w 0x27763b2865693b7 0x277e0ba80010d12 0x2786425807d0f1d 0x1d623a6c76d0e99))) (q (q (w 0x275416047778eee 0x77c11849e38bea 0x17d44ea82c493cb 0x8b434e833c93ab) (w 0x234ec24b062e 0xe0a32bc6590cae 0x12dc29246598722 0x279e4a8871e8a4b)) (q (w 0x102a3a0c97d0e81 0x181c2fb49e9804a 0x103432c840893d7 0x27b610681fa8cb3) (w 0x27be16a82d70f8d 0xc5c19d892f0605 0x21740ef882e925f 0x27ce16b881693e3))))) (q (q (q (q (w 0x21fa4fac2d51061 0x143441a49f78a1a 0x27ee286888093f3 0x27f6284850d10e5) (w 0x8c24ffc42d06b1 0x19b43624a01832a 0x1b1630386508cdb 0x155a501c2d50f6d)) (q (w 0x150c29a4a05832a 0x142c438453582e2 0x143448d83bd140f 0x282e16b833e9413) (w 0x1b3a4a0c56b1281 0x17e2334c7450cd2 0x1434503474584fa 0xcec4b482c0940f))) (q (q (w 0x1cd63a38734941b 0x283e10782150475 0xc02508c1c10475 0x1db43984a1384fa) (w 0x1fca50ac6af0e63 0x11dc22e4a178a1a 0x286e33682fe9433 0x1fac4fc808312b5)) (q (w 0x256e286884a8fd7 0x178250ec509109d 0x142444b4a1f8b62 0x288e28488989443) (w 0x1bc2512c2d713f5 0x289e36b86f18eca 0x1b92514c5690aa1 0xeb436b86e58eca)))) (q (q (q (w 0x2344d84a2b8696 0x90411e4a2d8112 0x20ac12587a0945f 0x28ce111824d1463) (w 0xb0a464c8c91461 0x16cc3294a318316 0x28de2d985d8946b 0x1032390c75f0e41)) (q (w 0x104204475f86ee 0x28ee04684089473 0x163a51ec18304e1 0x28fe2f085e5039a) (w 0xd62520c0890819 0xacc30d4a4388ea 0x9b2522c62d0c6a 0x1d2a136c26f02fa))) (q (q (w 0x2604271426f8c0e 0x26062b486348e97 0x7442c64a47859e 0x8fa524c62d0c62) (w 0x1cd42d04a4b83ea 0x293e046840c949b 0x1b5a3d5c7ab001d 0x1b5e1a5800113ba)) (q (w 0x277613a827b13bd 0x29120bbc177001d 0x512528c62d0a92 0x6544164a5380e2) (w 0xb04161827d1172 0xcfc364866f0d5a 0x205c16a87ac8cdf 0x14ce2a185328d5b))))))) (q (q (q (q (q (q (w 0xdfa52ac50d10f5 0x264c28f4a578726 0x140c1a985049327 0x141621385228a07) (w 0x18c23a4c7130e91 0xcfa52cc62d03a2 0x23da4b4c2c112d2 0x23bc28f4a5b8c0e)) (q (w 0x297e382877894bb 0x13ac530c65509aa 0xea436b4a638a12 0xe442b24a658746) (w 0xc8c19d4a678736 0x259e4b3833a94d3 0x16722e4c3eb0b91 0xe5c0154a6b8b66))) (q (q (w 0x73e0e783978036 0x148a536c57f0bcd 0x1b5a537c49112f6 0x179a538c445087a) (w 0x18a4539c2410ad2 0x172253ac2e3067e 0x29de2f385e10432 0x26ec2f185c306b1)) (q (w 0x29ee27584d894f3 0x28e2508ca11047d 0x1de432a4a398092 0x135c4a7851e94fb) (w 0x1d263a48710929f 0x29fe2b684230ba9 0xb02540c10f0289 0x1df432a4917922e)))) (q (q (q (w 0x1bb637687470efb 0x1f2a3a3c4190ba9 0x160c2b04a83829a 0x10542914a858346) (w 0x19543bf86fc950f 0x2a261b284910eff 0x29f2545c4fb14b9 0x2a3e3b58a8d8eda)) (q (w 0x13ac52e4a918c9a 0x1dac3b687789527 0x1b86370834a8ed7 0x154432a89710e45) (w 0x1eb2391c82b0ad6 0x252c329476d81ae 0xc5c0a9833b0ef3 0x2a56041840c92e3))) (q (q (w 0x206254bc40f0a41 0x23b428e4a99862e 0x1c4c37e47758eea 0x19543b586528dfb) (w 0x23b620783f68ed7 0x1954182866d0f01 0x2a6e0a38144860b 0x127235bc6d50d6d)) (q (w 0x54c52e4a9d804a 0x10240108404953f 0x1c4c3b886529543 0xc7418047118e22) (w 0x2a8e012840c8ee3 0x1272552c6b70589 0x1e2a553ca9d0702 0x2a841c14aa980fa))))) (q (q (q (q (w 0x10642ec4aab880a 0xb3401181ae955b 0x24264848654955f 0x161c2b081c30c69) (w 0x2ace0d185609563 0x1b6c1a54ab58b0e 0x17543a0864c8db7 0x1584013837e956f)) (q (w 0x159a55dc55f1573 0x24042b34abd86f6 0x2a3435f49018abe 0x18b2546c3030d7f) (w 0x1f9c4eb4abf8afe 0x275e1da8aaa8fcf 0x1942560c1c70b19 0x35c2674ac38c0a))) (q (q (w 0x1b7c1a54ac5893a 0x2b1e54f87ac8dbf 0x6e42be4ac98986 0x2aa20dcc5510aae) (w 0x1dd432a4aa982aa 0x24da565c40f0eeb 0x289c1a54acd8912 0x2b3e2628630944f)) (q (w 0x20aa383c7130e0d 0x1c8c41348fd91fa 0x23f647e88268e47 0xc02568c0c1090d) (w 0xb8c3b646bf8d7e 0x23bc290476d93e6 0x195452f84d691df 0x297e1b283f693e7)))) (q (q (q (w 0x1272466c3651199 0x15fc2f04ad386ee 0x2b5e171896695ab 0x14ca56cc2d5067d) (w 0x5bc14b453382e2 0x6b60b581ac852f 0x18620d9c16b0365 0x152430d46198a92)) (q (w 0x14de0b885368c37 0x7da14ac16f0529 0x5b40fd41f782da 0x7e60b681f883f7) (w 0xa620d8c16b0361 0x1514492429982de 0x16362a2858c924b 0x172a2c8c5450b21))) (q (q (w 0x151c2e245cb8a8e 0x171e2a385c68b8b 0xa4a2c7c5450b1d 0x20c516429382de) (w 0x27b60b689ec945b 0x15e20f2c16503c9 0xd041b745798a7a 0xec61a183b086df)) (q (w 0xeb21d7c343075d 0x5940f343ad8686 0x15ee29e857a83cf 0x183a2bec53d0af9) (w 0x59c141460f8a82 0x16f629f85bc8507 0x1132225c3450895 0x5940f1444d868a)))))) (q (q (q (q (q (w 0x66e0b1819a83c7 0x14b21b6c34106d9 0x5a4295452d82d2 0x14be0b4852e8a57) (w 0x29ea525c0811495 0x59c1424a7b8a12 0x1ae640986b8850b 0x2992537c50b14dd)) (q (w 0x14245494a658686 0x29c61a28a7095b7 0x24a7c509129d 0x198c00046618cc2) (w 0x196e32d80008cc7 0x232ec65d0001 0x1a240ba40018cbe 0x1a2634581748cbf))) (q (q (w 0x5d2345c68d02e9 0x1a440ba468d8d1e 0x1a3e36c834a82eb 0x19521a5c6dd0695) (w 0x1c4c33d46558f02 0x1a1e38986868cf7 0x19f233cc6d50cf1 0x1d9438b467d8daa)) (q (w 0x19fe3b2867e8d23 0x1a5a34ac7650d29 0x1d9c32d46978eca 0x1a263b386888cb7) (w 0x1972347c7670d1d 0x1d5c345465d8eae 0x1b563ab86da8d17 0x1a32000c73d0001)))) (q (q (q (w 0x1cf41a5468d8e7a 0x198638486608697 0x19c236cc7090dbd 0x1b1c34246718d8e) (w 0x1a6e363869a8d0b 0x1aea355c6c70d55 0x1b1c33146bb8d8e 0x5ae0b5800e8cc7)) (q (w 0x3a0bdc17b001d 0x584007417182e2 0x5b60b6800e82c3 0x3a0b7c16f001d) (w 0x1ffc007417982f2 0x1b6e402800e8d8f 0x3a36ec811001d 0x1f2400746df901a))) (q (q (w 0x1c4e40a800e8e13 0x3a38bc809001d 0x1c0c4400f8f12 0x2e0058188800f) (w 0x14b2006c00d0311 0xd1c2954189868e 0x14b61a3852e8a57 0x14aa0c4c53b0311)) (q (w 0x14ec296452b8a76 0x14be2a185368a5b 0x268a29bc1c71249 0x128c36c473d8006) (w 0xe9c52f44a38956 0x5f42c785e68957 0x28fc3abc9d90432 0x1d9e07f87708ecb))))) (q (q (q (q (w 0x1e06005800702dd 0x23d23c4c3150675 0x1b223e4c5710ae6 0x24242ec47ff91d2) (w 0x202617d85a0900b 0x2aaa406c3b71361 0x1141e448118766 0x276240ac40b080a)) (q (w 0x24962f085e70432 0x20ac53587350ef9 0xc8433249a39052 0x2b763088abe94bf) (w 0x42c0a2803b0269 0x242648485d495bf 0xcf2570c7ff067d 0x2f422d47798ef2))) (q (q (w 0x2dc15a80c495c7 0xfe215ac1350272 0x1d0432746ed8dda 0x2b9607d81388e83) (w 0x2b9e19f86cd0c51 0x2c00680071361 0x496002812495d3 0x1daa575c1db11e9)) (q (w 0x1dae414882b0b66 0x1de253bc57f14ed 0x17842f385b10482 0x16cc41547798afe) (w 0x20162d9880495db 0x2082577c0390759 0xda41fd4af18c72 0x2a3c3284af380ce)))) (q (q (q (w 0x2bde3ff833a95eb 0x90432985b10bc9 0x2be653e89a712fa 0x13542f985950c99) (w 0xe0c2054afb92fa 0x135a57ec0450006 0x2bfe32887670be2 0x29f43b489510e0a)) (q (w 0x2c0607f831d11d2 0x512581c5f10ca1 0x7c0b54b05945a 0x2c2630285f2960f) (w 0x1cea585c6d90e55 0x82c39dc5bd0db2 0x1a243948578961b 0x2c4602289b0961f))) (q (q (w 0x2c4e54e80b91361 0x23d258ac5b10b5d 0x26c258bc5bb0b72 0x175258cc121023a) (w 0x15fc55d4b1b8b66 0x2c7e3028630963b 0x29a4590c651059e 0x2c9618b88d69647)) (q (w 0x2bfe27880ff15fd 0x2982593c3a714c1 0x20945744a618742 0x1136513844c95d3) (w 0x289e3bd86fb091d 0x123426a83f10a39 0x239c37d87051286 0xdba594c77b14fa)))))))) (q (q (q (q (q (q (q (w 0x10643ba436f802e 0x2cb60df85789657 0x1eb2597c8f70c46 0x2cce0a98b3181a2) (w 0x2cc259ac4431651 0x99c5744b31896e 0x289e2218a26966f 0xfe41fb86e306dd)) (q (w 0xdbe25985150d1e 0x1eb23b6c76d0c51 0x2f422f4b3982a6 0x2cf6221848e9677) (w 0xb8c59fc1530675 0x2b3656684ce9683 0x15dc2ed81bb0c49 0x18942b5852a9687))) (q (q (w 0x5d414f82a30bea 0x16e436c87191686 0x12bc32686510b76 0x23744be89bf0966) (w 0x29f43be8b2b0e9e 0x2d1620c86070ef6 0x2d145a3c5b30c99 0x29f44be84eb0c0e)) (q (w 0x208c40d87e5105e 0xd6c21d849c968b 0x2d2e59889c09693 0x20ba59dcb3b0939) (w 0x1ce42de4b4b9696 0xdd42c0855e8b7b 0x2d362b48a1e8e73 0x237430386230c9a)))) (q (q (q (w 0x103c53e897d0ef6 0x2d3e47389430a3a 0x2d3a5a8c5b702e9 0x2d14415882f1696) (w 0x2d3e06b81ac968b 0x13ac5a24b538046 0x2d561ba855e968b 0x20b25abc6371051)) (q (w 0xe6c2f14b598c6e 0x2ccc52e4b5b8bca 0x12425afcb4b16bb 0xd940c44b6186ce) (w 0xbc01a83fd0b46 0x263438c8b610cae 0x147420a84110db2 0x1cc4377894309b2))) (q (q (w 0x29f447386fb0e0a 0x2d6441483a70ef6 0x207c5948445087a 0x206c4118b5f1653) (w 0x13ac5a58b450fca 0xf4c1e783f6968b 0x2704544881e9697 0x2d8e31c882c96bf)) (q (w 0xf841e34b659042 0x1dec46e8b2e96cf 0x1242597c68f0e52 0x13dc3038b2f06ba) (w 0x20bc40d882316ca 0x17344e0881f168a 0x13cc3bd86fb16be 0x188c596862696bf))))) (q (q (q (q (w 0x2d963478729165b 0x16ec2ec82050c9d 0x14ac2fa829d02ea 0x188c2ba86d90e32) (w 0x1d3c3038a5b1686 0x29f44be877b11ba 0x188a5a1c77d137e 0x2d625b4c5d50c8a)) (q (w 0x206c41185931686 0xcdc52d4b598fca 0x5d449581e296d7 0x268c2cf83ab03fe) (w 0x16cc2ec8b6b0312 0x1f944118b591052 0x26fc53e897d0e62 0x15ac38c882b0efa))) (q (q (w 0x15d436a86d90d32 0x13dc2798b690aee 0x1dec46e881b1046 0x250c291877d137e) (w 0x2d7c415841911ce 0x112a2bac82f1382 0x2d62fa85f3016a 0x2cbc20a8b330a45)) (q (w 0x250c40d88230c0e 0x2d8c2a585cd11ce 0x2d144108575105e 0xcf2495c4f309ee) (w 0x5d4190864f0412 0x1f94411851905ba 0xfdc01983b096b3 0x1534294803387f6)))) (q (q (q (w 0x1b9c3788b59016a 0x15c436a86d9131a 0x296c30386230ae6 0x1954369881b1046) (w 0x25f43bd88dd0e9e 0x13dc47386ef14fa 0x106459783b189e6 0x13dc40d8823082a)) (q (w 0x209a2a6c60709e6 0x1224417892b0762 0x20842ba8639105a 0x2dac2ec43b1968a) (w 0x20ac4728b430b66 0x181c2a685230762 0x13dc2798639105a 0x20bc3f2881b1046))) (q (q (w 0x15d42448b451042 0x239c4a1877b11ba 0x26c21d8c77d137e 0xc5c327445588aa) (w 0x2064294836f0b2a 0x208c31e86411052 0x13dc25784891036 0x1bbc05a88210c0e)) (q (w 0x29f4473874f12fa 0x181c4c686f10ef6 0x122440d882309ee 0x20bc1d884af0966) (w 0x16721b7cb450aea 0x20b21d8c3d9079e 0x2d14410863906de 0x1536332872c86df)))))) (q (q (q (q (q (w 0x2a622bac63d1041 0x29f44be86510c82 0x18e441686071042 0x20bc5a2882106de) (w 0x1b563038b4686df 0x1b9e2b383950ac1 0x35606a80cb1361 0x17a2404c80909b1)) (q (w 0xd94246492b8b62 0x2cbe30f86509533 0x2cea5a1c3650921 0x24aa1bac34f06ea) (w 0x1604492492b8ad2 0x19943aa4b45869a 0x2d66167833a968f 0x2d7e27f84fd06b1))) (q (q (w 0x194416786050c5d 0x1c34369897d0676 0x1de420785210e2a 0x1a2c34c81e48ef3) (w 0x1a662bf877883cb 0x1eb403881510f15 0x207c49b81450fce 0x1b944c64779828e)) (q (w 0x2c2c2bd4b638066 0x6f41c784f309ee 0x17542ec85210a46 0x1df447389bf1286) (w 0x20ac20c85b316d3 0x2db6322859c96d7 0x29f44be89ad1645 0x2c8e3e586550da6)))) (q (q (q (w 0xf84522849509c5 0x17844928abb06a6 0x14bc2bf855f168a 0x291423b84e296df) (w 0xfdc24f83a1157e 0x239c4a489430a46 0x2dbc207857f0efa 0x157c013835b1632)) (q (w 0xfbc412857f0ac2 0x14825b8c52f06de 0x1c4627d831d0e22 0x208c2a58b7116d5) (w 0x20a41b7861d1036 0x26c406d881e96d7 0x6e400e807106ca 0x1b640ac872b028a))) (q (q (w 0x208c27d84f30f96 0x104420c84151036 0x1eb25b8c41b0f16 0x36c063881f0952) (w 0x51400e80711362 0x2dcc0ac8b2296e7 0x18745b88a5d093e 0x1e2c3bd872106de)) (q (w 0xc7457c4b238836 0x2c8c08787cb09f6 0x2be620784191056 0x24dc27184790569) (w 0xd941d0803b15be 0x741fd83f9011e 0xfbc0a28b7300c2 0xb6c332408f821e))))) (q (q (q (q (w 0xcec37081bb04a2 0x1eb418b84b5067a 0x23c0ac81570f16 0x13ec27984f70f96) (w 0x1b4c57c85210a46 0x239c32a89491286 0x2dac41385290efa 0x206c41186411032)) (q (w 0x20a4410882d0fca 0x2a2441349378aea 0x1f2c087877916de 0x146c20c882b029a) (w 0xdbc1f78825081e 0x2be603083fa9513 0x157c087835b028a 0x51c0a6857f0f96))) (q (q (w 0x2c64030814496d7 0x157c1ad802707f6 0x16cc2ea85690ac2 0x25244df8b6b1056) (w 0xdbc3be85d5828e 0x2d0e5a1877896d7 0x2a0c0a3810f011e 0x1dec3be86fb1292)) (q (w 0x24dc5448b6b104e 0x15d4414852f1042 0x157c01381ac811f 0x37c40b49378ac2) (w 0x29dc4154a8384fa 0x2a26412840f0832 0x239c4a185d50a41 0x2a241b788290efa)))) (q (q (q (w 0x1dc22eac4e506de 0x43c40c87cb1506 0x1dc607d81231632 0x29f44a885211646) (w 0x2d0a541c8e71286 0x146c0a687cb021e 0x5141b28af89513 0x2a243b881470ef2)) (q (w 0x1bec4a889491506 0x14a43bd8a7d0efa 0x139441485d5104e 0x1dc624f86308bab) (w 0xcec52e8a83859e 0x14bc2ea808e9513 0x23e410882d0aea 0x175654e80db1361))) (q (q (w 0x17840e48b37086d 0xb3c3174a9d8bc6 0x2c662c4835895f3 0x2c8e25f84bb06b1) (w 0x157a5a1c48b0be5 0x16145aa4b6b8b0a 0x13cc250851c96ab 0x2dc613e881896df)) (q (w 0x2dd62af83931575 0x2dde26384c506b1 0x2afc5bcc4811489 0xf944674b7b8afe) (w 0x162452248cf88f6 0x115424e4b7d869e 0x2dfe18b833a88ab 0x2d25c0c3170679))))))) (q (q (q (q (q (q (w 0x6e41b283f116da 0xd3c1cd8a4496db 0x197c34b81e29707 0x1dec3a785f283c7) (w 0x29941b38492970b 0x152c29585f90162 0x1b6438c84430fca 0x2e1e40d88230746)) (q (w 0x18c25c4c5690aa9 0x2e1c26b4b8b85ce 0x298c37e87070e9e 0x129425088e70ef6) (w 0x164c4168443166a 0x2ba25c3c08f09d6 0x2a742d285c11562 0x291431a861706a6))) (q (q (w 0x2e36412857f157e 0x42c26b843b1625 0x1f2c290877901f6 0x239c580870b0e0e) (w 0x2c4e40f84eb11d2 0x20ac20c808f105a 0x2e1c40f8375171a 0x23c268836f07de)) (q (w 0x124a5c3c63f1032 0x239c37e844306ca 0x2b6a5c6c82d011e 0x135c07d877916e6) (w 0x2df40ac8aa70876 0x106420d882b0f16 0xdbc1f788251626 0x2c043e588e70e0e)))) (q (q (q (w 0x209c5c6881f105a 0x20645c3808f09d6 0xba431a47798c7e 0x16340bf861a9603) (w 0x16cc2f68ab69627 0xe9c41589a30832 0x20b404784eb164e 0x16d436b4ab79052)) (q (w 0x16741b4835f006a 0x209c29485510b46 0x1cc453d8ab70afe 0x110422487070e42) (w 0x2c9c473877b14fa 0xdbc3f2881b1046 0x13ac41483a7105a 0x20aa1b4c569011e))) (q (q (w 0x19342d885b3153a 0xd3c1a986050c2e 0x1da4522862d0c6a 0xdbc1f7882511d2) (w 0xda404784eb1052 0x54c56d43698ef2 0x2a7626187ad0ef3 0x20b41b78b35103e)) (q (w 0x23c2758369093e 0xda618b8992811f 0x2a6255bc40f0bcd 0x2e2a3bfc77f0886) (w 0x2ac449b4a998c26 0x2dce18b8698966b 0x2ba25a2c3991689 0x54c2914b878b86))))) (q (q (q (q (w 0x2e2e17587ad0952 0x130c3d6849f0ef1 0x127c54e836e971b 0x2e3e31b808e953b) (w 0x208c2758a9d1651 0x23c2f587e51036 0x2c6a54ecaf1093e 0x2a740474b298832)) (q (w 0x19342078a1e953b 0x13ac38587690a3a 0x2afc30288e9143f 0xdbc595882b0afe) (w 0x2d5a5c8c4eb153a 0x23a4415873f1652 0xdbc2b4857f1727 0xe1c1fb4b95811e))) (q (q (w 0x1194059844d082a 0xe9c59385b514f6 0x181432686371052 0x1da437787070c5a) (w 0x206c41188e911ce 0x2a741b7808f0bd6 0x2e465ca8b9109d6 0x20a4593843b154d)) (q (w 0x2ba41768b38972f 0x23c2b48b9295d3 0x162431b8b969673 0xdbc04783ef1672) (w 0x2e4440f84eb153a 0x19342d98b569673 0x2a7459c862d0c0a 0x1da4275836f011e)))) (q (q (q (w 0xe1c2264b9191d2 0x2e4e28e83f708ca 0x17a43c581c9166d 0x2cc5c9840f0836) (w 0xe9c59385b514f6 0x2e444158b8f1052 0x1814309864d0b62 0x1c1c59c862d0c6a)) (q (w 0x239c38587690dde 0x17ac40d882311d2 0x13ac54e836f011e 0xbc00a86d68b6b) (w 0x10f422284150822 0x2c9c2558a7b07fa 0x1c1c37784eb074e 0x15545ab836511ce))) (q (q (w 0x1dec413872106ca 0x206c4118569172a 0xdba255c08f0fca 0x23b21b7ca9d0c5a) (w 0x16c450f85e10916 0x20ac27587690c9a 0x20a41d38b270b66 0xdbc302864d171e)) (q (w 0x23a447387690dde 0x2bc42da84ab09d6 0x4640a2408f811e 0x4660a3814d0f96) (w 0x197a1b7c53116a9 0x2bfa255c52d0d22 0x5640a245b5863a 0x3fc3e585e980fa)))))) (q (q (q (q (q (w 0x2aa420448ed81f6 0x2a7608687ca943f 0x287a578ca27103d 0x2bfe26283590766) (w 0x1dac2d983350bad 0x16fc1ac4b379056 0x2d5e1bb855e9673 0x2bc624f8b8d15e1)) (q (w 0x1e2c087807d0289 0x51c0a481510f96 0x1eb42638afe971b 0x23c40e8825171a) (w 0x1c2c28e840f14ba 0x20b4578882111d2 0xe451544c7893e 0x10141c98aaa9457))) (q (q (w 0x175621d85d495e3 0x14a42a84aff89aa 0x25545c6c35b104e 0x2e3424e4b8f880a) (w 0xe84531843b15a6 0x36c5164b8d971e 0x23c40e84091723 0xf042ea8a629727)) (q (w 0x23c40e8b930742 0x20745c685d59052 0x1dec3908569011e 0x185c3184b8d905a) (w 0x96c34486a4972b 0xde61bc890284b7 0x178441585b30ba9 0x23a43b4864d0b62)))) (q (q (q (w 0x17565c6862d0c0a 0x1482352c47706b1 0x103c38589039666 0x175626388e90baa) (w 0x2d5c2c38b530acd 0x1b941d74b5386ee 0x1643c543af931a 0x2ba4060813302aa)) (q (w 0x4a43188a590f96 0x194c1ac8605061e 0x3ec4128b830c9a 0xf342908a1f028e) (w 0x164c1d783cb07a2 0xe8440e881b1046 0x15fc0d74129806e 0xd6c24943d18b16))) (q (q (w 0x2ba6047881d080a 0x15a42bf8b1b1055 0x18d45c58b349637 0xdac2a84b1b9636) (w 0x2c431686570ad2 0x14a42f985f90c0a 0x2e3458d8826971b 0xe944c68ae9081e)) (q (w 0x208c09488290a5e 0x129404787e51036 0x1da439f870b0942 0x1d3c39086fd11d2) (w 0x289c25487ad0ef6 0x135426b80370742 0x20b422188e70e0e 0x51c55481448253))))) (q (q (q (q (w 0x53454e8818874b 0x18c45c5881704fa 0x17cc2fc83a50c0a 0x2a761d08a1e874b) (w 0x207a574caa90815 0x4a626385d50252 0x54c1d98a97171d 0xd642b4870b0e42)) (q (w 0x2d5c474877b0f5a 0x20a42978b5316aa 0x207c569844f0c7a 0x23c40e882d104a) (w 0x2d4e254848e8bab 0x1daa2bac1290ae9 0xbac59a4b55862e 0x95c3324b358c6a))) (q (q (w 0x1b84102860b171b 0x16cc20f85d70c9a 0x15a42bf882b0ed6 0x128425487ad166a) (w 0x1f9440d8823094a 0x1c2c39f8b1b0ed2 0x2cda3b5c82911d2 0x1eb459a85690afe)) (q (w 0x1cfc3b58a5d02a6 0x15d4297882911d2 0x2084263882d0baa 0x249457645758252) (w 0x291430283530c9a 0x175641488250c5a 0x15441df835b08a9 0x11561bc8529171e)))) (q (q (q (w 0x20a422a85690ba9 0x240c40f4455905a 0x1dac20784548ed7 0x1dec38587690e42) (w 0x207440f863d11d2 0x2d0a22ac821011e 0x2aa419e8a5d0c8e 0x16742d885e50482)) (q (w 0x101420583a11346 0x17542b4855106b6 0x1b24294808f103a 0x1d3c39088e90ed2) (w 0x20a453e87310ef6 0x209c22a863d105a 0x4645b845d59042 0x2e2c2fa88171552))) (q (q (w 0x15a431686350c0a 0x14741d2848b0aa2 0x1d3c2ea840f0a42 0x23a43bd870b0e42) (w 0x115431e88290a52 0x4a44108575104e 0x131c416808f103a 0xde4588840a8233)) (q (w 0x18ca094c37712aa 0x28b21d2c605059e 0x2f40944455818e 0x127c3ba412995a6) (w 0xc5c32844c7881e 0x18fc40c86070aeb 0x20bc4168a7d12fa 0x25f42ba45d58232))))))))) (q (q (q (q (q (q (q (q (w 0xd3c1b88b3a8aeb 0x240e02184088ed7 0x35625b80d50f59 0x1942576c3791361) (w 0x10ec5304b11926a 0xf240d68353158a 0x102c1ce8045003e 0x71c08c812912aa)) (q (w 0x14bc5ab83770ace 0x2084047881d0baa 0x1c3c46e876c94c3 0x103c2b4882f0a3a) (w 0x14bc5ab8a610232 0x1db6047881d0baa 0x3543d68003169d 0x3740d640d5896e))) (q (q (w 0x102c1df801f1362 0x29860e3837712aa 0x1c3c46e86070c45 0x1db4530840f0a3a) (w 0x159c2b481c701aa 0x464417837716ae 0x20742ea852f105a 0x289c41040d5811e)) (q (w 0x20745548a5c8edb 0x23c40e8409011e 0x23a43b486d4944f 0x1d6a36ac8291056) (w 0x181c2b486230aea 0x1b543208819124a 0x23c40e8a270766 0x2b2c416881f0eda)))) (q (q (q (w 0x46441780d51382 0x1d7428f40d58baa 0x64371836c8aeb 0x107c30485530d1e) (w 0x1c8c47e856b0846 0x23c40d88231056 0x18263bd8721104e 0x101420580450fcd)) (q (w 0x16c454e859c8dab 0x209436a8371147e 0x207452e851d0c12 0x23a43858529011e) (w 0x20bc4138a7d0e62 0x20b44178b310912 0x103c598851c8c13 0x20bc474870b0c12))) (q (q (w 0x14742078ae88c13 0x1c8e1ad84908dab 0x207c4e08a5d0daa 0x1c2c047881d0c12) (w 0x20a447386fd11d2 0x1b5634786e28c13 0x4642ea80d50c11 0x4661298b8c81ab)) (q (w 0x17562b981910aa5 0xa12304c0c71609 0x1d4c3074285853a 0x2d5440c46e38db2) (w 0x1d4e06a863b0c6e 0x1b8a3adcb470c1d 0x10223aec2a908da 0x1d74326476d8782))))) (q (q (q (q (w 0xf842f0475d8ca6 0x10a42bf895511fb 0xedc0418408944f 0x18ec5b9881894c3) (w 0x1e2c2188924953b 0x1eb4265815106a6 0x17841f08a1e958b 0x2b1426283590852)) (q (w 0x209431b8b45153a 0x354564808f103a 0x1eb250fc7530afe 0x5140a88a2d018e) (w 0x136407d88ed0f16 0x103c3838af10742 0x147c28e88e7028e 0x23a440c88210e16))) (q (q (w 0x23c40e863b0c72 0x27fa562cac9153b 0x287c5624ac98852 0x17f45ab4a1f81aa) (w 0x2b162bf8abf15a6 0x184431882c70c05 0x29845764b0588a2 0x16244924aed8852)) (q (w 0x1f9a58dc359085a 0xedc3f34b3180ea 0x275a3f3cb310812 0x7245c349d7869a) (w 0x17842f389250c26 0x2cc62bf8abf0c6a 0x1f2c51680c70569 0xad60a3814d028a)))) (q (q (q (w 0xf8c41084d901f6 0x2aac40883a107be 0xf2259ac34d06a6 0xd3c5558afd0c72) (w 0x1c1c59a8b379636 0x20945988a5d11ce 0x2b2c047881d0c6e 0x1d4c06a8a1f16ba)) (q (w 0x26c45308b1a943f 0x14cc41280dd160a 0xde44178637158a 0x2cd6047881d093e) (w 0x2bfc22b859511a5 0x18e44108a6115da 0x1d742d885e10ad2 0x206c41185210716))) (q (q (w 0x23a43b4870b0bd6 0x1dec39088e70e0e 0x18dc4148ac5104e 0x23c40e882f093e) (w 0x1f9c3c544578796 0x23c40e845702aa 0x18ec05d829288af 0x1844149c6310c06)) (q (w 0x2cd422b8b1b08a2 0x2b1431b8533104a 0x23c40e882f093e 0x1844582829288af) (w 0x115c2148b1b08a2 0x209456286370a66 0x127c417808f103a 0x5400980968527)))))) (q (q (q (q (q (w 0x1e2c331804f056a 0x2064476810301fe 0x19c43f2881b0c76 0x15a4120855501f6) (w 0x17842f284450916 0xf8c2db84d509b2 0x20841d083df07c2 0x204455586e10eba)) (q (w 0x208c1a683530796 0x128425285eb1036 0x1c8459b8827103e 0x1dec33a87690e0e) (w 0x20a459888e911ce 0x127c14988250c6e 0x4e047881d105e 0x10c43c5815511dd))) (q (q (w 0x35450f8013081e 0x1d4c417808f103a 0x13e0e485e68027 0x18741a683531599) (w 0x12f456340978026 0x25e24f8825012e 0xa4e1a683530991 0x12441ad84550815)) (q (w 0x207428f870b12da 0x2b7c3e542b5811e 0x26c437f866d0ece 0xdec1ad80bb0922) (w 0x180c15a814704e6 0x207449288150ab2 0x18ec40c8637011e 0x51215ac6391042)))) (q (q (q (w 0xad21f1c40d0092 0x11ec239847f098e 0x2d1426484cd08fa 0x1d4c06a8637153a) (w 0x25c149881f093e 0x2b2204bc0130c3a 0x2094569812908a2 0x20241d08b928253)) (q (w 0x103c51f85b10ca6 0x1c1430e88250a42 0x205215aca7d0e62 0xad4207834d06e2) (w 0x1c2c3b48b330a42 0x2064410882911d2 0x4a431d86390c6e 0x1d5a094c08f103a))) (q (q (w 0x31c40642b587c2 0x54c55487ad0812 0x51222acae906f6 0x2aa420483c91472) (w 0x207452e814708aa 0x18dc30e89c1011e 0x23f449244558c72 0xad615a8a3e88af)) (q (w 0x207441284551556 0x2b2c31b861d011e 0x249222ac61d1382 0x18e431b8815072a) (w 0x1154263c42d069a 0x1d4c06a80970252 0x4e009808f103a 0x18a204bc3df1485))))) (q (q (q (q (w 0x25b459e40d591d6 0x148a094c51f0e16 0x29fc51543df8e92 0x268c39889bf0b3e) (w 0x208c2948a7d0efa 0x20ac2d9808f1036 0x129c29144559052 0x15662bf8b56899b)) (q (w 0xecc2a885691249 0x1656205840906b6 0x2d92338c37b0819 0x148c33ac623071a) (w 0x28323a4c70b0eb2 0x1ab43a9c31704fa 0x5140ab80e3102e 0x190440c810f1722))) (q (q (w 0x14142538b688d5b 0x16cc474870b084e 0x206c411882b08aa 0x70413544559052) (w 0x24942f085e70b86 0x1bec3878523081e 0x15fc2af85610e46 0x17a43c584550a5e)) (q (w 0x1f2c356881f021e 0x18f4047881d09f6 0x13cc27b882d1042 0x1242387c01309d6) (w 0x208c3118b650712 0x6b23abc54b1036 0x160c00f8a2d01b2 0x14bc2af85670816)))) (q (q (q (w 0x148c20787230c7a 0x25b43ab87611286 0x1c3c41786070e92 0x173440d88230a96) (w 0x43c2f4878b08aa 0x13ec3e586ad103e 0x208431e808f103a 0x13ac27984f7105a)) (q (w 0x7842d1470f8026 0x101433183a10e47 0x2bc248835b06d6 0x10942ca86e1145a) (w 0x1cc43908523081e 0x29f43bd870b0dfa 0x209c29488e911ce 0x1f9440d88230e1e))) (q (q (w 0x115441486411032 0x207c08785e90f16 0x207427d87cb0d5a 0x20b4410863d011e) (w 0x4c27584f309ee 0x1eb40ab860888ab 0x1ab440f84550952 0x43c416808f103a)) (q (w 0x13ec3e584eb1042 0x13ac41086390026 0x1f420544558026 0x1ab6239845e8c13) (w 0x2402387c0bd15a5 0x18d23a4c55f073a 0x2daa3abc58705de 0x7040d6476186e6))))))) (q (q (q (q (q (q (w 0x20261f383588fcf 0x148c31485d3067d 0x23a44a188dd0d92 0x2a02406c8e70ef6) (w 0x13ec3e581471552 0x4c275882108aa 0x1232009c08f103a 0x181c4b3408f8886)) (q (w 0x1f2e320881888ab 0x124a40ec8e91281 0xc0a412c4d51336 0x1aac370466b8cd6) (w 0xfac2f046ab8506 0x15fc2af482b86b2 0x23ae31c8a4491a7 0x18bc476c47d0c35))) (q (q (w 0x250607f84d691fb 0x259e01180bd02d5 0x1a5e32f869703cd 0xa921b4c4eb06d1) (w 0x6ec10383d708de 0x25ba096c12f025a 0xc5446b412f8212 0xa961718846840f)) (q (w 0x5b21ebc0d10f5d 0x251c5c0446f808e 0x12dc1eb494789d6 0x266e423897907af) (w 0x194a3ffc7ff1251 0x11cc48249a3863a 0x4be085812e9383 0x2972334c669146d)))) (q (q (q (w 0x10c42044a1f896e 0xb7418f833a9457 0xcec153865085bb 0x91c32f4a3f863e) (w 0xb6c19d4a438486 0x91c0ba4a618622 0xed446d4a9d8486 0x73c0e9863491b7)) (q (w 0x2c4b741cf872e 0x17ca554c83d001a 0x8d43f34ac58c0e 0x13b44a747e7803e) (w 0x2aa60038aa8929f 0x8ea563c5df0479 0x2142064acb84be 0x28440d8823e959b))) (q (q (w 0x2bb6013823e95d3 0x27b611e89ed047d 0x179257fc6071621 0x2342054b058b4e) (w 0x2b8e2398ae29623 0x2cc608f811b12dd 0xe5a554c83d1551 0x29e05380ab0396)) (q (w 0x72e126856b15cd 0x8e2573c1c70361 0x86c02e4b33833e 0x272202ec135026e) (w 0xdcc1ac421b81fe 0x2cde5bc862c966b 0x29225a1c27d0be9 0xa52522ca451626))))) (q (q (q (q (w 0x259c24e4b13855a 0x5f412f89b6968f 0x181c16c89e2969f 0x18b447c8a2896ab) (w 0x278c16086050d66 0x2d762ef823a93c7 0x8b25b2c18b047d 0xf7421b4b698d46)) (q (w 0x2dc606d8a1696d7 0xeec5bcc0e1142d 0xeee4fe8a0701b6 0x28325bcc12116f1) (w 0xb544b44a0d85aa 0x2e1e4b5833e92d3 0x27b25c5c0bb02dd 0x940118a4f1412))) (q (q (w 0x102a504c00301c2 0x27b24e5ca4f1396 0x193a5c6c23f008e 0x25ac19d4b8f8b6e) (w 0x2e4618a82d512d7 0x11c527837715d1 0x5125c9c1450092 0x281c4fe80db16f2)) (q (w 0x2040438b7096f3 0x21c25b8ca0716f2 0x2e5e286850b01c2 0x90406889690f69) (w 0x142c2868871047a 0x9f40a08b71028e 0x212a5ccc9f716e2 0x27f42868b990c82)))) (q (q (q (w 0x285a5ccc9fd0c72 0x285e4fe8121023a 0x19a612c86691701 0x27125cdc147084e) (w 0x17824e2c9fb144a 0xfac1f28a7715ce 0x271459183bb09c6 0x9f416289650eb2)) (q (w 0x27f443b863913ee 0x127c5cc818b0576 0x142c2868871092e 0x27121ddcb97142e) (w 0x2a9a1f5c9fb096e 0x113c492849d0ab6 0x27164fe8359086e 0xd4c475857f15cd))) (q (q (w 0x1d641f58b7d138a 0x27dc13e82c512ca 0x27f443b83bb0c72 0x1ed45cc818b0576) (w 0x142c4388b9701a2 0x21f21ddc50d1096 0x2dc43c983bb1736 0xeee52a850d1096)) (q (w 0x51c0ac8b910fa5 0x3443da884b0776 0x2e640c5850b10e2 0x27f431e850d16e2) (w 0x138a1ddc9fd0c82 0x38c4fc43c7878e 0x143428588710776 0x11741f284e28777)))))) (q (q (q (q (q (w 0x15842ef89c30872 0x18e411e852f0146 0xe441c181a70c7a 0x24f41df8a4f1476) (w 0x142c07180d901be 0xfae1dd808d028a 0x19a42b085df1119 0x1e544ca86390a5e)) (q (w 0x51c28583831116 0x292c5278391081e 0xefc51d823d0146 0x23411f81f1028a) (w 0x9f44b448eb8776 0x22bc3de883d10a6 0x126c271815f16be 0x7c447580d10c72))) (q (q (w 0x8f411f82410146 0xfac0468145028e 0xefc5278a3b0722 0x27bc4b548eb8776) (w 0x210c171874292d7 0x266c42087af107e 0x1c7442c4743908e 0xc5c4d4885710ba)) (q (w 0x2cdc2f1874312d6 0x8cc0c085c916be 0x190427181f503d6 0x12645748ae70362) (w 0x34431c83770936 0xd6c0468145028e 0x293c51d8391081e 0x274238ec18b077e)))) (q (q (q (w 0x22444ba83170c0e 0x18d44ca888f09f6 0x156c32086390faa 0xe0c0ab80f501e6) (w 0x23ac38e883701ce 0xefc5278a3b0722 0x5140a3850b0012 0x1c761f583bb011a)) (q (w 0xc5c3a1c6411099 0x283413e874291d7 0x20dc0a2814711d6 0x24f406387b707d6) (w 0x223c1dd808d0e3a 0x8fa1f5c6390a16 0x36c3a1c16d02d6 0xeec046871d07d6))) (q (q (w 0xfac3208a0887d7 0x1d0a1f5c3bb011a 0x48c090811d1412 0xfae1dd808d07d6) (w 0x10241bb804b15d1 0x2d44327471d8816 0x6440cc8661062e 0x25f430182c30c0a)) (q (w 0x1b24365889d12ca 0x9cc13a827d04f6 0x224c16a8969067e 0x3443dc88630ff2) (w 0x213c510802d1072 0x7d4299889903e2 0x2ba40258a4f0936 0x36c3fd808d01c6))))) (q (q (q (q (w 0xfac44183bb01c2 0x9040a3850b0a12 0x25ae16a8b8691d7 0x12c11f89758316) (w 0x9044758377149e 0x20e406887b9011a 0x38406d87fb01c6 0x14241f5850b1106)) (q (w 0x2dfa475c1470776 0xb5416189650d92 0x51c41c80d10f72 0x23411e818b109e) (w 0x3843fd88eb136a 0x220c07180db0776 0x2e4c285850907d6 0x38407180db0ff6))) (q (q (w 0xeec04683eb1106 0xf8a1ddc50b0a12 0x36c3fd43e38106 0xddc1f183eb81c2) (w 0x6b2475c91b13fa 0x26a62af8567038e 0x2e1a4e2c3e10811 0x3443dc49fb832a)) (q (w 0x282250bc1531413 0x1f5a504c91b05aa 0x1ee4085884f1722 0x51406883eb132e) (w 0x1ee2260ca170982 0x3842604a1782a6 0x208448d81951412 0x13064758a210776)))) (q (q (q (w 0x20e2475c0e31235 0x130628488eb0982 0xb54125814f13f5 0x27ee29385a291d7) (w 0xb12504c089138d 0x1a7e0ca8a010d3e 0x1edc512c0db0f55 0x38c06c895c94ab)) (q (w 0x2d461bb856694ef 0x5125b8c58d0c5d 0x5245c84b878242 0x2a0409187090fde) (w 0xddc36d8195028a 0x2e5e18b8a0c9727 0x4742708aa31279 0x1a72551c1450242))) (q (q (w 0x257406387b702a2 0x18403e80890f2a 0x265444581df1546 0x142c1dd8a07103e) (w 0x2576260863d0c82 0x1b6c551c3771351 0x29dc3f5827d0d3e 0x1b740b880610776)) (q (w 0x18f438b81df0c72 0x22404187ef145a 0x13044ae80db0c82 0x1e4c0a88b968d3f) (w 0x1fac3da807104fa 0x7453b80d10fe6 0x143434f884b13ee 0x257406d86390c82)))))))) (q (q (q (q (q (q (q (w 0x2e4c52a469f8982 0x3844d8840d12de 0x48427080e301a2 0x36c34f8b79028a) (w 0xeec260850b12ba 0x13864f385568983 0x1a7e0cb818f13bd 0x175a09fc13f0981)) (q (w 0x18c42b486050e82 0x26e445947418c6a 0x1ee40ca896a8fd7 0x51c1dd8821049a) (w 0x257606885090982 0xdb61a086d506d9 0x176236ac12702bd 0x19844df81750b76))) (q (q (w 0x9fc0cc81910d9e 0x25ac46f882d04ee 0x96431c896905aa 0x206c3f289b1005a) (w 0x25aa13bc1471046 0x109c13b8195049e 0x36c26081470776 0x9344b5424f81c2)) (q (w 0x1b3e0a38277832a 0x2834416827d0f95 0x1e2c0ac89ad0c72 0x51c1dd824f0d9e) (w 0x18f43e0424f8982 0x1b2c4be8a350f17 0x1ec23e5c24d067a 0x1eb43e583170c82)))) (q (q (q (w 0x13040a383bb049e 0x1b3c4d8424f81a2 0x13943a583bf0f56 0x36c26083bb049e) (w 0x257409f80e101a2 0x1b3e1f28438849f 0x1f2e25b82e3120d 0x20e44b886411061)) (q (w 0x1f9627285b30a12 0xc5c20684990e81 0x1f9416786411062 0x1d2c12687cb108e) (w 0x16cc2848839077e 0x25bc3d7863d1082 0x20e406d80d101c2 0x93c1dd88170a12))) (q (q (w 0x17da127c13f01c6 0x1a8c11547418e9a 0x1f9628487968f97 0x208240dc5090f71) (w 0x9f415f48238a12 0x15145ab88a291bf 0xefc0b849078a86 0x25761bb875f1352)) (q (w 0x215412682d50cdd 0x209c41f81470c82 0x257431c80d10f7e 0x36c07083bb01c6) (w 0x2b62337c4c1049e 0x1cdc3698969849a 0x18ec50e81df0b46 0x34440d83a1028e))))) (q (q (q (q (w 0x14bc51185270982 0x26a406d89890782 0xeec1bb80e301c2 0x93c3378a210ebe) (w 0x25ae2848838849f 0x93c411c3bb1045 0x93e071866f12d6 0x19be23984951209)) (q (w 0x2272482c5091135 0x142444f49ad8a12 0x102c49389fe93cf 0xd641db8408924f) (w 0x249c1bb8371125a 0x27fe16a82c2924f 0x1554506c7270d6e 0xd6c1bb8a21032a))) (q (q (w 0x206c41180e312d6 0x190a516c56901a2 0x103424e83c108a2 0x262449382f9145a) (w 0x93c48280e101b6 0x28342a94a2d92c6 0x2a8c51081950a52 0x18ec511852f135a)) (q (w 0x15a45168a1d0c7e 0x208c071896b0776 0x283607080d11036 0xb3c16c863513cd) (w 0x29de125822a945b 0x287421881df0fca 0x14a44d6863b124a 0x1f9256cc8231446)))) (q (q (q (w 0xf04204843111d6 0x23ae411819515b2 0x1acc4ac88f90aae 0x28841ad81950586) (w 0x208c23b8ad3093a 0x36c4c4892706a6 0x28b44b1824f120a 0x384068881b141a)) (q (w 0x26b25bcc0e312d6 0x2e6631b8b938c0e 0x28845cdc3770ac9 0x2e76411818b032a) (w 0x2a8c1e084510a5d 0x17ca5cfc75f15a6 0x10ec22889ad1726 0x2b642ab835b093a))) (q (q (w 0x2de431689e706a6 0x1d3435988f912b2 0x28b45ce82c30d5e 0x25ac068881b141a) (w 0x258c4938b9f1442 0x241407080db1312 0x11461dd80e3049e 0x287413e88eb13a9)) (q (w 0x18dc31f8b99135a 0x25645cf8a2108a2 0x279c5ce82c30d66 0x28345168b790c5a) (w 0x206c071896b0776 0x2624493835301a2 0x93c48280e101b6 0x24c115445192c6)))))) (q (q (q (q (q (w 0x18ec50e81df1402 0x1d6407786271726 0x1ad44b289590cf6 0x51c0ca82c30d66) (w 0x279c16c849f1046 0x258c26089270976 0x38c4b580d11036 0x262420683c11446)) (q (w 0x10c43f280e101b6 0x241422884990816 0x15a45ce4093849e 0x1adc46e82c30c52) (w 0x77c2d187370e66 0x149c297863b143a 0x288c0498a211546 0x103416c83a10782))) (q (q (w 0x12ec24f849913ce 0x258c1dd892708a2 0x241441180e312d6 0x2624068881b049e) (w 0x1f7a049c0e101b6 0x1f0c42c8b5f1722 0x93c26081471156 0x24c3a5864101a2)) (q (w 0x3be2068371027e 0x14a413e84e105fd 0x230446389f1063a 0x1ad44a1852488a3) (w 0x13040a382d90586 0x114445d44e189ca 0x77c13e82fe88a3 0x209c45a88b9063a)))) (q (q (q (w 0x1abc47c89510aaa 0xb3c2b482c30d66 0x114622886310c5a 0x19ee31882cf13c5) (w 0x1f743f1852904fa 0x138422887db0fc2 0x2172270c4810776 0xb0c29282cf0c62)) (q (w 0x1c9c39286b71286 0x216c42b85290aae 0x2d7c24084e110aa 0x13942608147125a) (w 0x132270c40f06b6 0xd5c0fb85070262 0x4c626083bb030a 0x1e9c294826f08a1))) (q (q (w 0x1efc3d887c50f82 0x257406880ef09c2 0x18f407180db01c2 0x139431c86410776) (w 0x12045af849906b6 0xdc420483e506b2 0x4fc049874b081a 0x2c413c89de81df)) (q (w 0xbfc122824900ca 0x19b411582311392 0x1e342ab87270d46 0x10c40ef8529063a) (w 0x210441888450f9a 0x20ec40b8843107e 0x257407787e91066 0x18e407180db01c2))))) (q (q (q (q (w 0x4c45af802d06b6 0x18f4320840907ca 0x4fc3a583bb049e 0x91620683710126) (w 0x2c413c85b713bd 0x1cc44e482ff0b3e 0x77c393871f0cda 0x2bfc2924249863a)) (q (w 0x15442b48b37108e 0x63c294831d0492 0x20c442287cd032e 0x205c41f87af1082) (w 0x51c1dd88331076 0x63e0b184e50982 0x9f45aa867b105d 0x1eb4414882d0a52))) (q (q (w 0x1ac445d4249832a 0x250c33385250582 0xc7417f86c30d82 0x22e43ed81df04fa) (w 0x92441387bf116a 0x92626081470776 0x92440c819510a9 0xd642408245031e)) (q (w 0x344016813116be 0x38c06d80e112ba 0x18e432083bb0c7a 0x12641b8835b09ca) (w 0x10241f2840f081a 0x4c609f80930e96 0x200436d819501dd 0x257409889b112de)))) (q (q (q (w 0x38c04980db01c2 0x285416240ef8776 0x654294827d0b46 0x1b6c3f786dd03be) (w 0xefc4d8896f0e2e 0x190431c80ef0742 0x36c070895d0c7a 0x24e1dd809301c6)) (q (w 0xbc2077c50d0f69 0x4c63188a59055e 0x51c09fc27d172d 0x256c31c89f70982) (w 0x34407789fd0c82 0x24e04980e313f2 0x8600f80210acd 0x1152077c6070c49))) (q (q (w 0x92c5c0418f85c6 0x24a124c6c9048b 0x257a049c4c10282 0x24f2127c0930776) (w 0x159a137c0df01b2 0x75402643bb804a 0xc00480e688a3 0x24c320891a89c3)) (q (w 0x24c31e891a8a0f 0x19ee2f7864e8a4b 0x1cbc4be82ff0b3e 0xc5c36486cb0d7a) (w 0x18e444785b31702 0x41c04886d48d5f 0x33c339868300de 0x2c441b865b0002))))))) (q (q (q (q (q (w 0xbfc00a8195005e 0x238c35e822b0606 0x13040a3833d0d92 0x93c48d84d10a1a) (w 0x1ac604988610fea 0x149444581df0d5d 0x142c1268507132a 0x24c48d84c1028e)) (q (w 0x37c5c54507849e 0x142c4464525859a 0x102a283c5070126 0x1abe2168925072a) (w 0x132a359c57f0ac1 0x1d84317863508fa 0x141c0498a070afe 0xefc137471f819e))) (q (q (w 0x1c9603e84310812 0x224438f86b11111 0x18e429787b705c6 0x1e5434e824b062e) (w 0x51c50385070e4a 0x142c44581df0982 0x246c32089950c7a 0x1ac6067824f0126)) (q (w 0x56c35e82490f29 0x20dc13e8a0305fe 0x223c26081470d62 0x18f444581df0c72) (w 0x19044ca8317049e 0x926049891b0a16 0xb343ca818b14ed 0x9cc13e88370e4a)))) (q (q (q (w 0x1b2447186bd05fe 0x13040a382490676 0x18e44478507140e 0x93c31e888b03be) (w 0x142c3208995062e 0x41a124c0931236 0x434180cf0daa 0x1e5434e806300ca)) (q (w 0x9f414088370e4a 0x24bc36486bd05fe 0xc5c12482cf0676 0x134450384c1028e) (w 0x223c43087f50a0e 0x142c44581df0c72 0x19044ca824f0c7a 0xbfa000c0931236))) (q (q (w 0x1fea031c2750632 0x2ce2032c0c7019a 0xe541c140939376 0x93e1c983828493) (w 0x17d218cc10b0289 0x16242f043938a52 0x141e1b283fa8983 0x8c220ec41d0bb5)) (q (w 0x5fc5b846838d42 0x1a8650d86548d3b 0x1c36e46b1862e 0x1fba36ac8af0016) (w 0x1c7e429800b000e 0x1c0b6816b0471 0x10458347258016 0x1c7a393c23b0472))))) (q (q (q (q (w 0x18ec14a471f801a 0x343924295861a 0x1cbe1f389d88e4b 0x5ea399c5e30bce) (w 0x5b239bc081010e 0x8e411e81eb010e 0x15d4313474b84be 0x1f96373837e8aeb)) (q (w 0x8e2400c5310acd 0x159a40cc1c90386 0x11d422d481b86b6 0x106c213887c9047) (w 0x1f8c25b87a6904f 0x227c25b87b89053 0x23ae27687ce91c7 0xfda482c6eb07f1))) (q (q (w 0x20400743f7874e 0x57a48dc08700f6 0x13ec3eb49278276 0x106c3d2492d89d6) (w 0x181c43f492f9102 0xc3405d829492b7 0x257e294883e92bb 0x258e1d483a314e1)) (q (w 0x25ae1a885451575 0x844c4c1a90479 0x18ec2978560932b 0x8c11e49ad8c7e) (w 0x14d24ddc01d1363 0x2b0229ac5af0c6e 0x27263178631073a 0x11f41a78ac10c69)))) (q (q (q (w 0x10da4eac9c90c36 0x8cc16649df86a6 0x279e20c852093c7 0x206411e804303f5) (w 0x70e0e481c302fa 0x1bb240cc57f0bc5 0x8ea376c511074e 0x1d3c2fc49f780c2)) (q (w 0x27f61d384d893f3 0x2bd2500c43506b1 0x141c04a038c0a 0x24221c0c45f1676) (w 0x41b449098b66 0x281e0ef859e86d3 0x8f2506c5870ac1 0x28560cf8561039a))) (q (w 0xcb250ec3bd0811 0x2b82195c32b0306 0x1df2196c15305aa 0x209247dc52911f6) (w 0xe6c2c848258886 0x1eac25687129443 0x1447 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(16,127008760782983),(25,6775141880085588885621298107613254),(39,1085495067505270953),(46,544755278406032920444406988938),(49,1414162722278776874),(50,119857036214362),(71,103367400751576146292432966),(73,72846525446943617425506480),(75,1026942225236975816),(83,62871485144761566481203340),(90,916177787583101432530488442964),(106,544992735825428536),(119,1693419988063158328),(140,15089945614031377539106),(146,8043618171440365387911),(148,34760085716187645571948576),(150,212523165492200682788326650029407069528578917757329434),(151,819741454247182390),(152,9187577545776375971992),(159,517946396431876121),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194621209362531),(199,4464630028177397514265),(205,10847144912192706764806),(214,819750800968704134),(215,1035923583082487942),(216,1035927981128999046),(217,1035927981531652230),(220,7302553858654636807934968194465862),(225,1053944579802652841),(229,36574175471422334782791712),(231,1121515067826962569),(241,2028384577127457100133599765872650),(242,2150183021712667094620374800023562),(243,10994736881380184383498),(251,1053944579064430763),(252,1053937981860438154),(253,1053944578930204810),(259,423370803787333661),(269,11585037213481465929757),(290,1441184319505956881),(292,1049465171377447046),(295,1035947225669755014),(301,2271877479334687806636249575604240),(310,131953275027600),(311,117660026224726),(315,4169428061659701968921),(321,11289668611578937106450),(322,282280554205729115229634494482),(329,136354006221005),(330,56826413423925238221193362),(331,1089973376486105234),(332,1089973376620322962),(338,1116992766971658265),(346,614091105900292577526392905928),(366,175929981050912),(377,136351858475160),(378,1441182670238515217),(386,423370803921633306),(396,87971467477131),(405,12685099164),(406,51680737886233),(421,14794739153262386675778),(436,409875948562153504),(438,247614002861602096447494873094),(439,9187573052624927908041),(442,8929264583050610270409),(444,118211460325511),(448,4908912642396202648349303235002568),(457,13651113095330943262770),(459,109412682498185),(466,1121523865060548665),(470,12175256455500821782538),(471,2150183031385254387290908018622474),(472,1630361895557636173),(477,127008760971399),(483,579422437386256546727319519370),(488,9187564044322335940742),(491,968373983563685942),(495,1661879945452453920),(497,113812742340747),(501,119861196963930),(507,100949253964441708053258310),(526,13577312602188029493265),(549,12470404365078758055954),(550,2312442308819152052944432278290450),(552,7453178238195995861035),(554,4464630028177397710880),(555,1085496168627699915),(567,94018647244934),(593,122408203798455938494070850),(597,282282369181081190045405478946),(606,1026940026482163865),(608,1121528814205796553),(611,133606837706953),(614,12987052815129321799712),(624,117659959230603),(641,14832844956),(642,12987016786332369551377),(643,100949106390486919353589774),(658,101167352037514),(661,194620672491619),(662,194621209395299),(663,16242262243),(665,15705358563),(666,1062978720112394410),(667,136355079839911),(678,13318999609771288756258),(684,9187564043226314367183),(698,36574286111356581564579872),(700,13282160193960348811304),(701,13282196222757367775272),(702,13282196226605859799080),(710,1080992019110232232),(711,1117020816129196200),(712,1117024664621220008),(714,7261699395936474623288240319029346),(730,940939013525358918276846411805),(734,14610325769466728251436),(738,131957302051020),(739,131957302050988),(740,1067481769849888940),(741,131957301805228),(746,13208413748962376736809),(756,113809990828177),(772,114363102445713),(775,13724918087124272185396),(780,136355885498580),(781,134706416484532),(810,3539038),(811,14351864145614343323654),(812,8486466158039661658246),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,4169446089802912104465),(821,1562782060006162458),(822,3547451),(823,8412692696942356586638),(824,1040445326933213319),(826,511804786775564539325184919369362681987138),(827,3514641),(828,3547409),(829,14020043469356679004211),(830,3547417),(831,3186971),(833,423364206314962958),(834,3350811),(835,3514653),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,96218006110347),(842,3186983),(843,2150183023526277184971203076702218),(844,75264524642037391272935456),(845,3350827),(846,75264635363109004216041653),(847,17115838850114959986196219847254360074),(848,423371354281492522),(849,3547439),(850,1103507267192979656),(851,1396182408629731366),(853,16617053857906804222975521130776256530),(854,1089990971155439762),(855,8892384599653953904782),(856,51681006338090),(857,1121528813870399654),(859,3547447),(860,614054529363309102598229131288),(861,3350841),(862,3383611),(863,423371354281492506),(866,1711434386572542012),(867,80273610948709),(870,3088705),(871,1080985420631179408),(873,3547457),(874,8929034874177625145458),(875,2028448957264014187361744988487686),(876,14942313105852063088706),(877,1035908187906162790),(878,1089951383434608754),(879,1080944184179867760),(880,15052993570294320398402),(881,2434178864865468816033824912195636),(882,3187019),(883,127008761258150),(885,3383631),(886,481935193277063182),(887,3514703),(888,3187027),(891,2810177),(893,3449175),(894,3514711),(897,3383643),(898,3416411),(899,3514715),(900,702641815480746012),(903,1040450275608486035),(904,3984920102270660771869),(905,1116972981198831736),(907,1053922586415644778),(910,532377088673105276788441964678),(911,8412553066109837049914),(912,3449191),(913,13355924648406880313355),(914,8412526042313250930856),(915,792729753094414482),(919,130307833077932),(920,3416427),(921,1085496168627437740),(922,3481963),(923,99517547561103),(924,1085494518957662409),(925,2271899778577775247328590166507564),(926,64685206127272410331078795),(928,1878064824006098994),(929,788210208669253766),(930,13651108582383788974135),(931,1657386792527921231),(932,74962256293719262833090758),(933,1085463729074913426),(934,3416435),(935,3449203),(937,517946396499173408),(939,1121523315305160857),(941,2434178864865468816020628893401122),(942,63140763971218915807341201539184787522),(943,1040449725315760270),(944,1121523315976560841),(946,614091105900292577526392914120),(947,1414180314733232157),(949,8929206035155875651785),(950,1058460275534053515),(952,136905573728345),(954,51683221241936),(955,3088755),(956,6107627545),(957,3440734),(958,3473502),(959,34760417766588171598618703),(960,8412526043962317013138),(964,1441184320109936669),(965,120406724657176),(981,684627416971264024),(996,20106703344301110340738612848971055138),(997,1950085030084952102),(1010,69823804974949734867583110),(1011,100067437764751),(1013,15369437304),(1015,837749804301860922),(1017,927821796849270862),(1019,7896048721899956518998),(1021,981864992377716826),(1023,51681006387248),(1024,1094503917571063974),(1026,508965588073840688),(1028,1067478470241165512),(1030,4464621024278556901408),(1032,69521315265630145689002184),(1034,8634058125577939419334),(1036,1121528814205984944),(1037,127008760971335),(1038,4464621029226762141752),(1041,995415378779332754),(1042,34760085716187645504733254),(1043,131955220422673),(1044,1116978479696125980),(1045,72846340947973834312122568),(1124,131953073455153),(1125,1504246261309063238),(1126,12322934004626561294410),(1127,125359158403281),(1128,113813011112078),(1129,1121528813870399686),(1130,1117019161626460249),(1131,51681073430560),(1132,1117024659184681049),(1133,1058459725644292241),(1134,3449209),(1135,11437499272096421175334),(1136,1094503917638443206),(1137,1117012564556595289),(1138,13872496542763753201752),(1139,3506270),(1140,3383390),(1141,837755298839748666),(1142,134706416525492),(1143,51683221176352),(1144,51682952740896),(1145,9187573042176412975271),(1146,2028448957264014187371642338213922),(1147,544999332895195192),(1148,3481959),(1149,4243233078744483151910),(1150,9187568547375093317812),(1151,1855549574715605048),(1152,74962256293719262832951494),(1153,936862535503929483),(1154,15237433987234829778958),(1155,125908511481958),(1156,508965588745044048),(1157,4464621029226762076208),(1158,1026937277300465809),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,1441214006924009504),(1162,1080983767806247005),(1163,51680805052466),(1164,1080949679992578107),(1165,96217066496016),(1166,11142315338119512449038),(1167,111225640025567413313937456),(1168,124523824041331083014701088),(1169,7637848342013284106256),(1170,1085496168627699916),(1171,544750442739634438176733528204),(1172,175925820325936),(1173,1085481871217631337),(1174,14631010397),(1175,1117005966950203473),(1176,1044962122311065775),(1177,1121523864993988761),(1178,3121505),(1179,8560329705972183711912),(1180,963866537121988686),(1181,113811198836890),(1182,963850593868234838),(1183,6715272446999947296814),(1184,104575551798932480008347677),(1185,3514721),(1186,2892097),(1187,3468397757407911346208),(1188,3481935),(1189,3121473),(1190,707150362641645626),(1191,3357703783264471457818),(1192,3416379),(1193,837755852756664378),(1194,1040449725382910154),(1195,8043438020307035308110),(1196,3481903),(1197,1089984367642452046),(1198,6936818044912748806298),(1199,8486321992267675230262),(1200,7822338331537795268742),(1201,2028466291749516073564784185065478),(1202,3383607),(1203,14161338506),(1204,11806425144171730042905),(1205,1040457423172321486),(1206,3383639),(1207,819735405792378934),(1208,486439341250773017),(1209,423364756406321166),(1210,752131377562124313),(1211,1117010367546572857),(1212,1117010367546597430),(1213,2892119),(1214,3416445),(1215,1121530462063755417),(1216,136903694680169),(1217,113810192154763),(1218,113812004143243),(1219,113811266068650),(1220,1040428282691043463),(1221,963869287847886934),(1222,14315123807345938333762),(1223,2892079),(1224,819739254083076150),(1225,3468402265405652336672),(1226,1040455770549117063),(1227,102814740168794),(1228,2213875031463086571546),(1229,136351656386614),(1230,9187528005075795230806),(1231,1044962120432017583),(1232,1040432130981970062),(1233,1711427238203187229),(1234,8929260079443331440723),(1235,51680267993117),(1236,8523413684433464967302),(1237,842269348726947979),(1238,127558852501670),(1239,128653330300989),(1240,96768768458887),(1241,842269899086741643),(1242,932347939015483531),(1243,74962293209726508034556072),(1244,16711983288),(1245,11812593799),(1246,8855414550312466382990),(1247,3481969),(1248,8412692694743064821902),(1249,131955691233424),(1250,1067467474789310606),(1251,1040445877024571527),(1252,75264635363109006095089831),(1253,70730204160225930346872970),(1254,8634058125027579117706),(1255,833263249520951440),(1256,522468138336845856),(1257,8486484158686758821927),(1258,616567288431679170616388649127),(1259,8671005660219488985293),(1260,130307833036972),(1261,226503422312480),(1262,16616688732438838669006218255830958086),(1263,959381633421082768),(1264,837748151007264784),(1265,6789226075725338370219),(1266,11142315338119445266446),(1267,12987016786332638371872),(1268,114363101986951),(1269,1666398390298755122),(1270,8633913992245169733770),(1271,136349642858551),(1272,9150422825756194070571),(1273,423388948615282714),(1274,837769590141820953),(1275,96768768688143),(1276,1896078671618916402),(1277,1630427866859126826),(1278,104576031423286146071388186),(1279,170427993604121),(1280,8892357580805304320145),(1281,134696483389500),(1282,13208332681418425950255),(1283,13355929156955920621615),(1284,127007553347719),(1285,1441218404903419936),(1286,1121523315976249510),(1287,103915594293390),(1288,96218677321870),(1289,11585073225236054728730),(1290,1040455770481959054),(1291,119856968712225),(1292,1103514963975757970),(1293,1950091627960090666),(1294,1058466322915647630),(1295,544987238132613145),(1296,1117024664621293736),(1297,74959009283906837427200087),(1298,968357492030488600),(1299,9187564043225576104141),(1300,1612416766616289350),(1301,1085481323206942862),(1303,96218408665137),(1304,170435509944375),(1305,131951059410991),(1306,1711429987989159996),(1307,1657386792460615728),(1308,114363102093451),(1309,114363102478511),(1310,1080963428250878096),(1311,1711543786435682336),(1312,113813011087495),(1313,14315123789751940145186),(1314,616567288431679170618536394952),(1315,136903694032953),(1316,75264635363109006095352008),(1317,129204361674891),(1318,1914089222441615402),(1319,113813011087535),(1320,1121529363693240532),(1321,87971266175115),(1322,684623018655924248),(1323,977398780709625990),(1324,136905573990569),(1325,544998783139381304),(1326,51683221241888),(1327,15089887045795744907298),(1328,1441184319908610073),(1329,6107578442),(1330,2028466290842674116885172300431366),(1331,127007620407462),(1332,175925618802717),(1333,1630365194696540234),(1334,1121528813870252208),(1335,396364601333694496),(1336,2028466291749516060052333485178886),(1337,132505110650929),(1338,931027632500442595834974175257),(1340,72846340947971635288604845),(1341,190221619118106),(1342,3407966),(1343,1657386792527913033),(1344,120407261945998),(1345,136905572950073),(1346,1085494518957400233),(1347,12986931214640310984736),(1348,96723253146649033632612384),(1349,51682952347677),(1350,423371354281426970),(1351,3121246),(1352,63778922938460),(1353,51683154133024),(1354,113813011087499),(1355,1585381974108504096),(1356,1121529912375042229),(1357,10335928353),(1358,14905419600110645796898),(1359,51683221241881),(1360,114363102478471),(1361,69823804979453883109982342),(1362,238047958810662),(1363,8486475169637500305608),(1364,819754099772031030),(1365,8486466158589753508040),(1366,1657386792527716400),(1367,8486331036855090659496),(1368,1121523315976634537),(1369,1044962122311065769),(1370,1121523315976364201),(1371,132506721845329),(1372,70126220951341723301773511),(1373,8560329705974331457736),(1374,1040455772629418119),(1375,1121530463808970968),(1377,208923651702844),(1378,1666398390298886226),(1379,8892380097151891718286),(1380,1085492868750647503),(1381,1085463729074946190),(1382,932356186829086859),(1383,1121530461929537689),(1384,73752592536779443454320793),(1385,1040450275608510671),(1386,1121528814205984976),(1387,4464634531777024884761),(1389,6107627552),(1390,9187573055923462799573),(1391,990879889489035403),(1392,51680804995104),(1393,119861331804371),(1394,8117414157133615824923),(1395,1049465169229701254),(1396,8486322025257252274310),(1397,145657470096019569166547312004427082432546),(1398,896312544523829383),(1399,12175256455500821782571),(1400,8486479672687237652682),(1401,100949106390483070995275783),(1402,63777983397948),(1403,51681073496096),(1404,136905574121529),(1405,69293514628531661270652851772896010322),(1406,69521130771167260804972683),(1407,1589837196633538620),(1408,1121523865061089449),(1409,14020043460559512240179),(1410,1085496716772638891),(1412,1666466560019808338),(1413,13318999627365622546498),(1414,2271899778577775247328590166507581),(1415,2271889873848535090615370251567138),(1416,114363102445743),(1417,1103514961828012178),(1418,1058470170803388525),(1419,2292182186367447838471540521107490),(1420,9187564044325960188108),(1421,75264524655621865488376012),(1422,75264524642109967228846280),(1423,136903694680181),(1424,14020647011079904788537),(1425,1121521666105204940),(1426,51681006321696),(1427,3948026620722459328591),(1428,1657386792460812367),(1429,508958441114107983),(1430,931039717331005828323848421448),(1431,14020070482157679116345),(1432,842273196279382070),(1433,1040428282691272873),(1434,8523422699330979070151),(1438,12618090912057635045463),(1439,175925887434777),(1440,175929981108249),(1441,13651113095330338922551),(1442,1085496168560664777),(1443,972895730300936330),(1444,118761684885575),(1445,12322848430735546228806),(1446,132505110683753),(1447,74962293209726508034547885),(1448,1040455773166624934),(1449,1540282755446358041),(1451,1044962122311327951),(1452,175934276075552),(1453,132506990485680),(1454,8892380097151891751054),(1455,1026942225773822109),(1456,12617996333166656872455),(1457,3724368744495445259213762556098501381221564482),(1458,96218677100583),(1459,1067481768373346442),(1460,1950085030084952078),(1461,941365585442832528),(1462,1247046469598402444110914919839952431605977935049799202810015844524104),(1463,1585318751720087632),(1465,75264524642037391272927264),(1466,8560329705974532849870),(1467,1121521666105114777),(1469,75264561580636860640370904),(1470,9187568552323634102473),(1471,175925820325920),(1472,175925820260384),(1473,9187568545176003158217),(1474,522480785271013458),(1475,120407261823115),(1476,1612416766616059942),(1477,12013617286),(1478,8633913992245169840270),(1479,1711431637256339501),(1482,1121515068766748853),(1485,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b625384a90f8d 0x163253bc4b70f6d 0x28ea560c39b16ba 0x4840b54ad98742) (w 0x29dc4484b07823a 0x12a44384b37945a 0xab41664b398f6a 0x2d5625487c09677)) (q (w 0x8e25aec4a90f89 0x2ec14b4b718086 0x21438e4b79859a 0x2dc65b8823c8e3b) (w 0x1ccc317847d0125 0x71c11e40938c6a 0x2b042054b91839a 0xd343574b938492))) (q (q (w 0xd341e488d08d5f 0x2e660a68946972f 0x18d25cec58b0e65 0x26ca1cac49d072a) (w 0x18d459b49b38102 0x106441a4b9f893e 0x2fc07c4ba19086 0x31c066896e81f3)) (q (w 0x2b8e24b8ae29747 0x9ba2e4c5470b91 0x129c53b426f81c6 0x2e960678ba294ef) (w 0x13023c0c00d0f01 0x143c59e442d885a 0x2cf60f68aca8983 0x2df25b7c50b16dd)))) (q (q (q (w 0x12fc1ca4b7d86a2 0x11361a2844c872b 0xeba371c5410dc5 0x14443bf43af8686) (w 0x1c76001871c8eff 0x2e724e4c9b91391 0x61453c4b9d82fa 0x2d862898b6094f3)) (q (w 0x2c5a408c34d1021 0x14244a34b178a7e 0x1a7e0b1869e928f 0x2e623e4c53d0f91) (w 0x14240944b998a12 0x2d4e2858b528253 0x1daa047c50f011d 0x14344f3476b897e))) (q (q (w 0x2d3e0c28b4e93cf 0x2c9a595c50d1655 0x2344e54b278a22 0x209628788249397) (w 0xfea5c9ca111725 0x142c1b2841b00d2 0x1c7e429871e974f 0x238647085311571)) (q (w 0x49255cc5290aa5 0x156c57341258006 0x106c3e94ba9804e 0x84c0fd4bab8f0a) (w 0x27625d6c23916e2 0xd942aa4baf869a 0xa5c00281ae9763 0x15142a385e29767))))) (q (q (q (q (w 0x69c0ce89b6976b 0x2ebe5d7858e976f 0xe0a4e4c1a71391 0x2eee4e58bb9972e) (w 0x14ba5dec04b0cb1 0x1b9c2c84bbf8b56 0x15342bd45918ac2 0x2f060b585248a9b)) (q (w 0x2f0e29281a502d5 0x2f1606c80df0e85 0x27a25e3c2b70c5d 0x2fc09e4bc98116) (w 0x184c4e482cc9797 0x15ac4634bcd8516 0x343a14bcf9172 0x2c006871297a3))) (q (q (w 0x159a5e9c8b3000e 0xf0432c47e58fca 0x2345e24bd58006 0x2f66300852e97af) (w 0x168a5edc607111d 0x18543014bdd874e 0x2f7e0f682388c2b 0x17ca1cfc39f0055)) (q (w 0x181c4574be18886 0x181c36a4be39166 0x1c005800d0e26 0x340b84be397c6) (w 0x2f962a180070016 0x230a5f3c00d02d5 0x8040f14be98c0e 0xe60b2803903c7)))) (q (q (q (w 0x2fae23c84770571 0x19c25f6c607108d 0xc8c51a46718116 0x2fc6132823a97df) (w 0x2fce19282870619 0x1b82074c0e905ed 0x18fc2974bf58232 0xa44143861a97ef)) (q (w 0x2fce08a8bf297f3 0x2fee14780b90619 0xb325d7cbaf0e65 0x2a3c3624bfd834e) (w 0x2bfe57f851e951f 0xb025ffc8ed0c69 0xba45f24c0184fa 0x38452a4c0385ce))) (q (q (w 0x37c3d54a558912 0x343d54c0581b2 0x1ef400387bd0016 0x2c0038716980f) (w 0x5b2604c8a7001a 0x20d2605c00d000e 0xb32606c879032a 0x15fc49b42898512)) (q (w 0x2c2e585857c981f 0x8e2608c529112d 0x2102609c18b03aa 0x1ec260ac83103be) (w 0x1f1260bc001143e 0x1fea50fc001143e 0x3a60cc70909da 0x3400387090296)))))) (q (q (q (q (q (w 0x5243c14c1b8016 0x2c007414b8296 0x3400386da983b 0x1b5260fc8a30016) (w 0x1f2c32a46d5801a 0x211c0ca88ba8f97 0x308e21885e69843 0xb12612c24d0679)) (q (w 0x18143b84c2784f6 0x15242a2862c8ee3 0xd941d388b49853 0x22d2615c3fb07f2) (w 0x8bc48e8841032a 0x2b8616b8ae0985b 0x2fc2617cb710a49 0x19ac26c4c3180f6))) (q (q (w 0x30ce00088e88cd7 0x824303860d0955 0x193a255c6510ca6 0xcec0ba861f0412) (w 0x13dc28b86d905ba 0x29f4369897d0956 0x12ae25984af0caa 0x297a61ac4f30db1)) (q (w 0x42c49e4a5f863e 0x1d5261cc145186f 0xc40f34c3b8232 0x2e0428c8a34987b) (w 0x28dc3b486c9062e 0x13cc3704c3f8e7e 0x30ec3074c4189ee 0x297c3274c3b854e)))) (q (q (q (w 0x8ac61e822e9887 0x2a1e2598a86987b 0x2de261ac4f71869 0x6a455e4c458bd6) (w 0x8b400a819a957b 0x2e442c8419b8456 0x4342f44c478ac2 0x446088893c9893)) (q (w 0x66a226c0b30899 0x2d0a0cdc65f0d2a 0x271a34ac88f17b6 0x1ec0a2407980f2) (w 0x2d0e0fa823a938f 0x1482625c7350b3d 0x21411d4c4d89d6 0x8601087e4989f))) (q (q (w 0x23a43b48b2f14b9 0xcec54386651882 0x2cbe474870b05ba 0x2cba628c10b14a5) (w 0x259a597c8e90d92 0xefc2044c53877e 0x24f262bc07518ab 0x15fc3174c598236)) (q (w 0x28360cf8a0c98b7 0x1cca2dec68b0b79 0x1df2345c8190426 0x262a62ec5b31896) (w 0x262a62fc26304be 0x1d543074c618b82 0xc01389ca98c7 0x1072632c23f15d2))))) (q (q (q (q (w 0x31c3db441d84b2 0x2043ca893d029e 0x24f2633c07b010e 0x3343db4c69808e) (w 0x31b6063893c98d7 0x31c60438c6f8102 0x2c940ea82410475 0x1dc43284c738d62)) (q (w 0x25dc2758adb0ee3 0x31a263ac33b059e 0x31a605c823b1376 0x24f40a6810b0fa9) (w 0x24a416a87b7019a 0x51405c8c690482 0x1da463a814718ce 0xc5c41b8c330d92))) (q (q (w 0x1b22634c6391106 0x31de19d8c759866 0x166426c4c79862e 0x31a442645998ca6) (w 0x90400087fe98d3 0xbfc0c581d50472 0x1b244b286bd11be 0x223c13e83170676)) (q (w 0x46388c7298f7 0x9f463d82d50f6e 0x24f2638c837111e 0x300402382d518d6) (w 0x1b040c58667047e 0x3ec05c83011332 0x31c40a38c67028a 0xc5c634888f04fa)))) (q (q (q (w 0x3132360c84d106e 0x107c5fa4999884e 0x319e00f8ae6989b 0x235a4a0c4ed1281) (w 0x31ae1208c698002 0x1952637cc6f0289 0x33461c4c718002 0x42449e4c39818e)) (q (w 0x33461c8c6f0102 0x31d419f4c3982ae 0x245a639c24118df 0x9f416a89178002) (w 0x31f621385d898f7 0x1afa63fc0010d7d 0x1af45094c8184fa 0x1b3c2044c838d92))) (q (q (w 0x2a5c2f246cf91a2 0x321627688ee952f 0x24c31a847d14f1 0x22344ce881918b6) (w 0x2c9253cc889110e 0x42461b4c87849a 0x1edc3ca85e9019a 0x5340a981550faa)) (q (w 0x32260ca82c2986f 0x223c34a84ab14b5 0x221443085930c6e 0x1dec3a783170fea) (w 0x220a255c0010ffe 0x18e40c4887117ba 0x3ec44786910bd2 0x18c181827d1486))))))) (q (q (q (q (q (q (w 0x12ac44581df0d62 0x91c53e87310cda 0x5343ea824b0f2a 0xc5c3698c890676) (w 0x22143fa86550d6e 0x22444bb80010ffe 0x213441b86c1103e 0x102c06683828957)) (q (w 0x10c403e87b70b12 0x9043ca82d51846 0xc5c59282450676 0x223234ac6550da6) (w 0x30dc5928695049a 0x2b6c1c7857c9917 0x18e429688830aa6 0xb12646c61d0bd6))) (q (q (w 0x32344478c8f84fa 0x290c33286910e5a 0xcec123824305a2 0xc5c3fa8885164a) (w 0x195435b86d3032a 0x1afa646c77b0e42 0x195c441827b0202 0x184036865f1502)) (q (w 0xb4c16881dd03ae 0x21843ff822b045e 0x65418b87f5110a 0x3222648c6550d46) (w 0x5343ea8c91066e 0x324632a86b7028e 0x3244592824d1919 0x22242c98c8b10e2)))) (q (q (q (w 0x21c461b86949917 0xbc446865700da 0x8c4126827b1486 0x8ac35880630606) (w 0x2184645888b03be 0x65418b87f5110a 0x222432a866d0d46 0x19543698a888d2b)) (q (w 0x155c1c4857c9513 0xb3c53c457d8aa6 0x2c9419d8241049a 0x322e32a86d3062e) (w 0x32362df843315a9 0x22344ce863516ee 0xca648c54b110e 0x1ba41c4851d09d6))) (q (q (w 0x18d4332854d093e 0x17642b485bb0b72 0xb4464884190bb6 0x22143ff82cf05a6) (w 0x1bbc2a5861d0fea 0x23a439f88e71286 0xbb46304c918b26 0x223453c881905de)) (q (w 0x21c46488241049a 0x1e540a987b7186e 0x1a542a58c8b02aa 0x1ffc15e822a986f) (w 0x1ffe35886550d46 0x20640c485b1140d 0x934521888d0d22 0x18c13e87ff0482))))) (q (q (q (q (w 0x30dc44581df0d62 0x195453e866d0e62 0x1a542a587f5110a 0x20dc42680010956) (w 0x154a255c6c1103e 0x77c35046558a5a 0x1a8631b888a8d2b 0x8aa360c6b70585)) (q (w 0x33c3db47ff83ae 0x23a43648b41186f 0x12ac42683170002 0x23a461f4c619122) (w 0x322e61a8a9c987f 0x32463db80cf0955 0x16c43ca82650bc9 0x194c446840f0836))) (q (q (w 0x1b2c4be89e70a42 0x262a649c6d11286 0x12e264ac2e705d2 0x2c6225cc68f0e02) (w 0x170e2f285e70b86 0x170c347c4331401 0x1c062d88a968b87 0x97c36889711286)) (q (w 0xbac64a833b0f6e 0xc5c00084ab059e 0x2a624b8cc61109a 0x98c1b4898b093e) (w 0x12ac426824104be 0x2a5e57186029403 0x262c47986130596 0x30bc5ce823b03d6)))) (q (q (q (w 0x3645e180811402 0x2dcc31b853312e2 0x12ac31c888309d6 0x23ce4268c610002) (w 0xa8439d81df05fd 0xf5423686e302e6 0x1af44be86530ca2 0xda436486cb0716)) (q (w 0x13ac18b833d128e 0x250c380865282e7 0xa8636586d112fa 0x162c4c5828b155d) (w 0x1c062f285e70b82 0x25f43288a3f0eb5 0x14841ac870d08c6 0x10ce2078433086a))) (q (q (w 0x77c3b982731435 0x162c4458653155e 0x17942f387010b62 0xa8419d8433059e) (w 0x92c12382430f2a 0x23cc40f81730482 0x18e444184eb16e6 0x1fd4443888510c2)) (q (w 0x187442683170002 0x173425585eb18c2 0xa860008b2482e7 0xc0c17f80b10509) (w 0xa160a98c368163 0x1a820b9c4ab02e6 0x10ce365897d146a 0x67411d81eb1315)))))) (q (q (q (q (q (w 0x3646178bc31236 0xb3c1208259179a 0xc5c219833b1702 0x13ac0b9888d109a) (w 0x12ac63086391106 0x10cc643881e8867 0x5cc4468001109a 0x31aa0b9c4ab050a)) (q (w 0x10ce4268285862e 0x1caa350cac31511 0x154c2be8389186a 0x2daa380c52911f6) (w 0x17945ad8535011a 0x1704618823b1032 0x2d0c5e1470d83da 0x6744c580d90e6e))) (q (q (w 0x10cc3868c95185e 0x2bda386c4ab18c2 0xc5c39bc001059e 0x6ec380473b909a) (w 0x1da4390833b0d42 0x2c94474877b0d92 0x1cec6178a790316 0x1734386888b0866)) (q (w 0xc5c000888510c2 0x12ac630861d109a 0x10ce40f8173111e 0x2aa380c63d1105) (w 0x1ec0ac825d00b2 0x14843ca87d5081e 0x25f44a189990b6a 0x1b2c36886bd0e06)))) (q (q (q (w 0xb3c64a833b0d92 0x213418b80010956 0x13ac0b9888f18c2 0x28ec1e08bd68b6b) (w 0x251c649840f10e2 0x213418b8001067a 0x12ac31e888309d6 0x30bc50189c88e1b)) (q (w 0x13ac2da870d0482 0xc5c000863d1106 0x207c2558c61109a 0x30fa2dac433111a) (w 0x16d4445884d0002 0x30ba386c433111a 0x14a462e475b834e 0x8ec0d381d51112))) (q (q (w 0x9643ca807b047a 0x16d4445870d0482 0x12ac40f8433111a 0x5ce0b9888f0002) (w 0x1da435084eb0e01 0x213418b800111d2 0x9cc557443398c2 0x2e7453c854b0d2a)) (q (w 0x223439d82a10482 0x12ac63083170002 0x5cc426888b0446 0x44268433190e) (w 0x54c648417382e6 0x14a42fc417382e6 0x2dc40fd82388867 0x326064893c8b6b))))) (q (q (q (q (w 0x2d620e8c1d11565 0x10d42f346a18da6 0x93446b44358b02 0x29f439885a28b03) (w 0x1cb42be47018a52 0x1ec11d470d8cca 0x6745bc473b83aa 0x24e04985e291e7)) (q (w 0x20e24b8c2d70f99 0x13ac44f49c995b6 0x280e01b83ae9403 0x1484253841b1101) (w 0xf543294a1b8a3e 0x28fe1688a9d0db2 0x29e61a083450925 0x62c113823d0025))) (q (q (w 0x2622113c24100c2 0xd6c20349898116 0x2ace12a833e9513 0x9045ce4ac385a6) (w 0x2c660428a1095ef 0x1f4a5a1c03d0275 0xd945024b598646 0x87410a881896b7)) (q (w 0x129420a8a6e96d7 0x22c11f4bcd86ba 0x147c25387a4985f 0x2eac2664a1b9436) (w 0x133650d84fb0fc6 0x286e41f857f1085 0x209c3c984190f41 0x109c25388c4904f)))) (q (q (q (w 0x159261bc5210a3e 0x23f431a4c3f8b0e 0x31862408bf891fb 0x324647486c905e9) (w 0x148c275841b10e5 0xe742654c938a3e 0x3256318862f08f6 0x179a57ac4eb15e9)) (q (w 0x325e218858b04d2 0x32660f4825d0475 0xa964f782a50f5d 0x18c2605c00b1815) (w 0x6544b94c9b85da 0x99c134878092e7 0x327e1ad808e993b 0x32860ca836511f5))) (q (q (w 0x23c236ac8af0da9 0xb5c3c64ca38832 0xcec1258ca58f4a 0x15a455b4ca7867a) (w 0x12c2d48b66956f 0x2ab61268aac8b53 0x10da5b3c4eb0f2d 0xc8c3ef4ca987ca)) (q (w 0x32b61918a8e9957 0x136426a80b30cad 0xfce036806b07e6 0x188a0d1c1a316f1) (w 0x18d2657c5410a7a 0xf545864cb18afe 0x1362586c64d0ca2 0x29f44778705079a)))))))) (q (q (q (q (q (q (q (w 0x4540884cb389d2 0xcec4898caa8223 0x32d652f8c40822b 0x3076003800d1839) (w 0x230265bc30f0441 0xf3450149f193e2 0x32e61c686e29407 0x193a65dc24d15c1)) (q (w 0x10644024cbd854e 0x33060a689a6997f 0x2cc32e86810209 0x5340aa87848cbb) (w 0x330e066817a8d03 0x18c2662c18b0f95 0x2ec2663c2ed0c26 0x129c3144cc9832a))) (q (q (w 0xd942ab4ccb85ae 0x28a65148634999b 0x333e43d85b310f9 0x22024b8c9710fc5) (w 0x2f4a668c83505ae 0x1c22669caa905ae 0x33560058007001a 0x81a66bc0c10279)) (q (w 0x16fc56a4207829a 0x9f422185f899b3 0x22a443588f499b7 0x8743994cdd9016) (w 0x13ac44c421d8bc6 0x3386081866099bf 0x3382671c35b1351 0x10fc36b41018202)))) (q (q (q (w 0x33965c4863499c3 0x336264fc49f193d 0x18d42628b771592 0x302a66cc2eb0afe) (w 0x65455c4ce7841a 0x21740ef88c099d3 0x1f8c10d889e99d7 0x22f210dc85d1182)) (q (w 0x1f0a676c85903be 0x1c3fd4cef82a6 0x2202678c00d0016 0x33c2679c7b5096e) (w 0x12dc42e4cf1912a 0x33de25b878299eb 0x1484679841b0f4a 0x1e6c60e4cf98a3e))) (q (q (w 0x1e9c0a88784983b 0x52466a414b8296 0x33d43d84cd5980e 0x33ee27d87e299eb) (w 0x1f7a67ec4fb0fa5 0x13ac67c4cff89f6 0x340e25487be9a03 0x34163da81490fa5)) (q (w 0x544683c4eb0f71 0x2cdc413877516ce 0x1f0c0a487de8eeb 0x5260a487d89a13) (w 0x1942603ccd5180e 0x132a66ac89117b6 0x238c6494d0b8c2e 0x324e67c8d0116ce))))) (q (q (q (q (w 0x133a67cc0530151 0xe5c05444cf86a6 0x343608b84e29a03 0x343e43f841b0f45) (w 0x2552688ca5b1185 0x2884569837518a6 0x241c5ab87491202 0xdd62c8854b06ee)) (q (w 0x107c21184b10dc1 0x68e0bf81a29203 0x2312629c5450abd 0x106c4824d119a22) (w 0x1c5f349058e16 0x23ac4274be78016 0x344e2c1873291d7 0x295e012849914ad))) (q (q (w 0xb3268ac4190f69 0x2ecc5bc4cc5998a 0x2fa41c94b79955e 0x28da1c9c8c3117a) (w 0x16cc5484bb3884e 0x1e9463e88c497d3 0x345e27d8baa98fb 0x34663e184a91119)) (q (w 0x1e163c284270fbd 0x222a68dca351135 0x1dd44784d1d96aa 0x42c4c14775904e) (w 0x1ec4254884c9a3f 0x1e9c25487d49a43 0x2e1e0388b869a47 0x6ae5e081ab0a49)))) (q (q (q (w 0x29746848b2b1a09 0x1c4c40e86de8a4b 0x74c1cf4d058db6 0xe7e0688a5483a7) (w 0x141a52ac0cf1809 0x14441fb45078a26 0x2506284894087ef 0x2a1a602c15918a1)) (q (w 0x14244cc450d8a1a 0x26de5da89b69333 0x1532543c3511705 0x5940f1454d8a7a) (w 0x16f629f85bc83c7 0x2772287c50f1855 0x6142e149dd82ce 0x2e0e2858c368b87))) (q (q (w 0x2752289c5131941 0x142c26649d59372 0x24e5da8092899b 0x16521f9c51107e5) (w 0x14444fe450b943a 0x16561cc8a868a23 0x2bd22e1c2670b85 0x106c1fc45098a12)) (q (w 0x2a1e20d850693fb 0x5b24efc34f13bd 0x30ae06f8af581b2 0xe4e4628393116d) (w 0x253a61bc2131815 0x2e9c43e494f81fe 0x8340fc4c51916e 0x1c143a68afa9943)))))) (q (q (q (q (q (w 0x349606c81aa95f7 0x138a511ca231a09 0xd9444b4d0588e6 0x34a624884c11a4f) (w 0x1f92695ca7910c1 0x1c005800d02d6 0x34b6147816e801b 0x2132697c1a70b21)) (q (w 0x296c5e7484d894e 0x2ebc4db4bcf81aa 0x2ebe0428bd4936f 0x16d25e7cbcf1a21) (w 0x34c639989b7038e 0x34ce2b7856d11e9 0x23ca69ac42716cd 0x71c1ba48f382fe))) (q (q (w 0x2f4a0e3cb5716a2 0x22321bac98b094e 0x217269bc8c5094e 0x13b444f4d39909a) (w 0x23042d98c7c9a77 0x12c11d4c7d918a 0x34fe0ce8b709a7b 0x1d643e2856b01dd)) (q (w 0x23a425b88d511b2 0x106428340ef979e 0x72e17181ca9a83 0x8aa6a1c2e30f55) (w 0xc9c1864d45849a 0x284411f82710596 0x47c04081f11366 0x35260aa891a9a8f)))) (q (q (q (w 0x1efc3e2860711c9 0x23a417187590f86 0x1ec2077cb3701de 0x18ec0774d4b82a6) (w 0x2d0618b8b409a9b 0x353e52e8c051259 0x288e06c8d431445 0x5cc31c8d351a9e)) (q (w 0x3bc6a688f114ba 0x2d043e14d35966e 0x23a43648d3510b2 0x20c3ba4b419a9a) (w 0x2a223bacb3700e2 0x149428e8491081e 0xc640a2892d0092 0x239c38586fd0eea))) (q (q (w 0x5cc31c8b3711d2 0x18ec0b981471446 0x33c0718b4101de 0x297c54e88d681df) (w 0x149652e8c41186a 0x1dd64038869162d 0x1c22064c0d70191 0x176a511c11b021a)) (q (w 0x294c3c143df87be 0x51c0aa8153019e 0x2d0606787aa9513 0x34d608580cf0f4d) (w 0x2d026a1c153029a 0x5ca6a6c1530172 0x35462538d4f81c6 0x3a26a9c0d70f55))))) (q (q (q (q (w 0x354c5e0817702f6 0x2d060a98b4081d3 0x167c03a83a108a1 0x32fc294888114d6) (w 0x31f446080510b66 0x1cfc39887e30c7e 0x231c4748a7d1982 0x231412688bb0c76)) (q (w 0x7546624051905e 0xc3c489830d059e 0xa3c47485810d92 0x20bc12680510e26) (w 0x321c4174051918a 0x3bc028885d118a 0xa3e06c871280a3 0x22044da82411981))) (q (q (w 0x231427688ef0832 0x351a228c05101de 0x3bc22887e3180a 0x190444f445180a2) (w 0x11460778451105f 0x135422180dd1121 0x102431d83a1118e 0x1e94207888100fe)) (q (w 0x13ac4cc88ef13ce 0x23a43858713118a 0x114441788e70e0e 0x2fd2228c05101de) (w 0x1afc2118465053a 0x250419d8a5d1966 0x13b410380ff190a 0x1c1c47486c9062a)))) (q (q (q (w 0x2cdc282446591ce 0x1a4c2f481570f4a 0x11943f188e90e16 0x21bc458885d113e) (w 0x231402880e31026 0x34ca282c0ef08a2 0x279c2ed84e909ce 0xc4428288810832)) (q (w 0x21bc40988d70626 0x23a439f870b1162 0x114442e88c51176 0x1e92282c0ef113e) (w 0x141435fc259180a 0x204c44f84650fc6 0x114442e88b110de 0x138a282c0ef118a))) (q (q (w 0x103c47784e50936 0xefc32c8409081a 0x1462828051010a 0x2c92282ccbd0675) (w 0x22044f38cfb0d7e 0x2314474870b00a2 0xa3c077845110ba 0x114608f805181de)) (q (w 0x227c232810b0fc5 0x2174458886f1026 0x231402884510242 0x46c389445181de) (w 0x1afe02880ef08a2 0x204c23281090fc5 0x227c42e88b110de 0x1442288713118a))))))) (q (q (q (q (q (q (w 0x1c4c08e80ef0d7e 0x14602880ef08a2 0x114608d811f0e25 0x1e9406c8c050e25) (w 0x1440a681550fc6 0x33c59b405181de 0x20be4968a5d0d7f 0x4ea46bc4eb0251)) (q (w 0x2cdc5494941890a 0x97c67849b5819e 0x2044d98a1117e6 0x32444104bf383e2) (w 0x1ee43cb82e317e6 0x20bc60280cf136a 0x1aaa417c0e300a2 0x2a442fa844907aa))) (q (q (w 0x33545ed831f15f6 0x1da43bd874f14fa 0x223c442886111d2 0x17e214805e87ab) (w 0x2fc2224c04b1205 0x24b4656490380e6 0x37407449b58fae 0x14a41ea88ee95f7)) (q (w 0x2224447888b09d6 0x2b6c25384af0966 0x10ca5f8c2bb07ab 0xbe45f844338886) (w 0x18ec31f882f15f6 0xb842b8852495f7 0x181c52d82dd0c46 0x23a4364877b11ba)))) (q (q (q (w 0x17d42b886aa97e3 0x181c16e84f30c46 0xbe415d8a5d0762 0x14a4057889310c6) (w 0x1b243bd874f11ba 0x225c53e873111d2 0x129c06488e28ae3 0x227431f88990ae2)) (q (w 0x18ec57d882f0ff6 0x15c61708ab28193 0x5cc355c4a715b5 0x34fa417c0c901c6) (w 0x33c3dc4ab384c6 0x1d642078a7515f7 0x129c47488f10d92 0x20bc5f9c05102e6))) (q (q (w 0x12cc64540c98192 0x2fc459282dd151e 0x20be47486c9062e 0x2f12064c0e30191) (w 0x2fc44474bf58282 0x123c69588890fea 0x21b44078b2e97e3 0x14924adc60712b6)) (q (w 0x193a292c86d101e 0x322495c6231256 0x1ea44174b2f8c82 0x2fc2417c7c50f66) (w 0x4c271843b01c6 0x1d6465788e70dfa 0x2fc652e84e511d2 0xb8430383850a49))))) (q (q (q (q (w 0x151406a8623056a 0x2fc416e84570ad2 0x1444788caf081e 0x18f447487590d92) (w 0x20ba292c0130192 0x35c67a88d50f76 0x149425384b702e6 0x310a292cb2f0026)) (q (w 0xd1c2f08c410b62 0xb840b38569071a 0x296c4f58623170a 0x1dec3a787690c0e) (w 0x23a43ac8caf081e 0x14dc202895a905f 0x179c49581fd175a 0x9041708d310bca))) (q (q (w 0x216c18b8b250676 0x1b24271843b105e 0x103c52e84e50ed2 0x23a43ac8caf11e2) (w 0x16840ed866483fb 0x21b440788bf1882 0x1914303838510b6 0x35431182b505c2)) (q (w 0xe8422b85690a8a 0x103c16e8caf03fa 0x23c436487590e62 0x18f44748a7d14ba) (w 0x1440648b2f0a4a 0x7f45978d5083fb 0x10120fec0c90c72 0x47c0fe42b59592)))) (q (q (q (w 0x22744a689b485c3 0x3a21eac2f907aa 0xaec17083d50236 0x1c22074c64303fa) (w 0x48408e810f1516 0x129c090826e85c3 0x3a60fe80e905c2 0x2a4c5f941fd8c7e)) (q (w 0x7f46a880e303fa 0x21e2074c0e90c7a 0x10432c41fd874e 0x18e406442e18092) (w 0x54c3c140c981d2 0x2a245a040e982aa 0x149606483d581b2 0x14de08f814d1445))) (q (q (w 0x14940648d431a99 0x14962948bdc8193 0x38c0678b3715b5 0x20be064889f07aa) (w 0xd84474c44719c1 0xf4c248848f06d6 0x239c4788a5d0dfa 0x22c44378813118e)) (q (w 0x2cdc448802d1176 0x1c4c31c80e3019e 0x36441783d50192 0xf562188c5686d7) (w 0x27b2417c63f1181 0x1f3a495c1a50116 0x1d0a4a6c3170646 0xa2c30a495b811a)))))) (q (q (q (q (q (w 0x26d6062813a8c2b 0x5dc5e080cf05ed 0x15143b242f782f6 0x99c67c4765924a) (w 0x15142a385e093d7 0x1d2662987489513 0x2d423b6c0830ed9 0xddc3878b4702e2)) (q (w 0x68e0e881a28e1f 0x74600480b9078d 0x1dd21e3c2d51801 0xc1e447758b66) (w 0x5ac0bb85909527 0xb3c30289d0964b 0x210a4e8c6350c5a 0x107641a878d083a))) (q (q (w 0x2c6a597c57f16e9 0x2fbc4464a899512 0x2e7258dc7d51116 0x15fc2b08b418382) (w 0x18fc2554bdd981e 0x46c08f86de97e3 0x303e0f88ae897e7 0x28ca621c3910939)) (q (w 0x2262629c2410bca 0x5543c94c579a36 0x322e0aa879698fb 0x1f02656c1550f3d) (w 0x24142904cbd82a6 0x2416000841b00d2 0x1a0e00081950d05 0x2922580c58b1601)))) (q (q (q (w 0xb540584a499852 0x21cc20c889a997f 0x276e18a89da9983 0x10d2662c2650479) (w 0x5343eb443584ca 0x3386126833899ab 0x33ba678c2a5067d 0x252c6124cf98832)) (q (w 0x1e740ca878c9297 0x344e0be8d129a37 0x144401780670cb9 0x1bac38183f909aa) (w 0xe9c20d85210e16 0x9a438f40678002 0x30143d5426984ce 0x1bae0cf8c3e8cbb))) (q (q (w 0xdf61be81a90acd 0x5b2381c94b1469 0xd5c280494b83e2 0x6544214c3f86aa) (w 0x43bd4d33916e 0x2b860008ae08ef7 0x27ca69fc14d0fbd 0x42ba49f38002)) (q (w 0x39406e816c8aeb 0x1236000848c9a87 0x147a291c0010a45 0x426c451f8002) (w 0x135e00084d689b3 0x148226ac00109a9 0x428e45218002 0x124600084908a3b))))) (q (q (q (q (w 0x123a249c0010925 0x426d448f8002 0x2486000892089b7 0xfea1fcc00107f1) (w 0x41fe43fb8002 0x269e00089a687fb 0x264a52ec00114b9 0x452d49938002)) (q (w 0x23de00088f694b7 0x239a53ec00114f9 0x43be48e78002 0xce00080328efb) (w 0x2bca182c0010609 0x45a54af38002 0x2dce0008b729697 0x1a62388c0010e21))) (q (q (w 0x45b146998002 0x4e000801296c7 0x1ac2478c00111e1 0x448446b18002) (w 0x23ee00088fa9213 0x2a7a5c2c0011709 0x41964a9f8002 0x23be00088ee865b)) (q (w 0x2a3a548c0011521 0x43354a8f8002 0x31760008c5c8cd7 0x1a522ccc0010b31) (w 0x440246958002 0x321e0008c86900b 0x1c02642c0011909 0x43e547018002)))) (q (q (q (w 0x25ce00089728f97 0x32ca113c001044d 0x45464cb38002 0x29e60008a78951b) (w 0x32ea103c001040d 0x42c04cbb8002 0x32060008c808b03 0x20725e7c001179d)) (q (w 0x4688481d8002 0x2fa60008be89a23 0x27f2694c0011a51 0x464949fd8002) (w 0x35600080d49927 0x34aa545c0011515 0x41ef4d2b8002 0x2bfe0008afe87bf))) (q (q (w 0x3242064c0010191 0x40284c918002 0x3be00080ee80a3 0x2032651c0011945) (w 0x4485480d8002 0x119600084649217 0x2ffa000c00106d5 0x4a1b5cc5b0afe)) (q (w 0x1bf42484bff8476 0x353607f866a9a8f 0x8ea6a8c01f0361 0x222a633c23918ce) (w 0x2272287c3a70a1e 0x12d43704d5389d6 0xacc1784d558962 0x35660ac8a809aaf))))))))) (q (q (q (q (q (q (q (q (w 0x15fc31f8b411359 0x2d064a28522935b 0xb3c120875b0025 0x356e19e8c250676) (w 0x35761738b3b0c61 0x22746afc64110b5 0x14841ec85d89ac3 0x358e20f870b0e7e)) (q (w 0x1a926b2c9810bad 0x1a9631a86310b12 0x359e20884e90a41 0x4ea6b4c0a104e1) (w 0x724479421f843e 0xb9c59d8c5a9ad7 0x119c05986d69677 0x1b5e0db822a88cf))) (q (q (w 0x31043328a5f0a09 0x2b5410c8a6c8a0b 0x35b62e088188433 0x66a6b7c1bf0a99) (w 0xc4419c419b8dae 0x774330817505a2 0x8b40c6819303ae 0x1b5e36986a3045e)) (q (w 0x35c603b80710db9 0x14746b9cc330e15 0x33460286dc9aeb 0x1f843d18d77818e) (w 0x54c0a681550f8a 0x35d62538d749af3 0x3346bdc0c70db9 0x35fe202887e9afb)))) (q (q (q (w 0x2b2a6c0c35b0921 0x31d419c4d838102 0x361e4be8a7c9b0b 0x30926c4c3171519) (w 0x5643f04d8b8646 0x11960a684649b1b 0xcfc19d81b514bd 0x30bc042816e9b1f)) (q (w 0x102402f804c9b23 0x364e4b6849080bf 0x365637c870509a9 0x27326cbc1a70acd) (w 0x28c21c4d99804e 0x367622189f29b37 0x2f426cfc44309b5 0x2cf45e8c00b000e))) (q (q (w 0x368624c8b10967b 0x7ec00180851779 0xbb46054bbd83ee 0x2b544eb42ef85de) (w 0x10b62168ac906b2 0x5124ebc27d10b1 0x2a4c5784da382be 0x2a4e40a8b23049e)) (q (w 0x2c421c0c38108b1 0x25cc418445986b6 0x922616cc2d10aa 0x110c26b4da581b6) (w 0x369e221849289af 0x31da62ac08318a9 0x103c4774da9861e 0x212c61989da9b57))))) (q (q (q (q (w 0x176c619873e93b7 0x36be17187b49b5b 0x36c655d83910abd 0x247a1b0c3610aa1) (w 0x247e3be8c6f137e 0x29f26d9c70514f9 0x9f448b4db58e9a 0x36e637e84929b6f)) (q (w 0x239a6ddcd870c9d 0x9346374dbd8dfa 0x143e28783f89b7f 0x1df23a0c74114f9) (w 0x10c42f24dc19292 0x37161258c689b87 0x31b26e3c63f1115 0x1edc636c0cd180a))) (q (q (w 0x29343be4dc982a6 0x5346e487d4949b 0x37240aa87949b93 0x372e08681729b93) (w 0x4cc125830f1325 0x127c0788adf09ca 0x31b43ca881f1b92 0x33449e803b1872)) (q (w 0x3c60ab8145018e 0xc3c01480f90529 0xbd419e8099059e 0xa612586d30cf2) (w 0x190407cc4eb1105 0x148401487148cf3 0x106c07886791b92 0x24f4041804310e2)))) (q (q (q (w 0x5143ca80cd00c2 0x5cc0638c6d019e 0x372c61c881f02ae 0x3c6275851e8053) (w 0x297233cc24115c1 0xabc5e34993893e 0x2f1e01487b695bf 0x30e63168d570c69)) (q (w 0x36ea636c7350ef9 0x354411c4d578b66 0x1fdc0a24d518476 0x1fde063815b019a) (w 0x14826e5c6411105 0x13ac4f349019202 0x1f5416a8bc69b9b 0x37245e3c9a718de))) (q (q (w 0xecc59a4dcf906e 0x2cd648684090816 0x148a6e8c4270a41 0xcc46b24dd38832) (w 0x16cc31886050c9e 0x25dc1678bf11116 0x359661987690e7e 0x359424f80f11b95)) (q (w 0x30cc3858dc90956 0x372e0d48c2e9acb 0x3594360c6c118e1 0x13ec58d4d65906e) (w 0x240454f4b1b8faa 0x108c25a85229203 0x2ece12c8bb2953f 0x94c4808a9f0a09)))))) (q (q (q (q (q (w 0xb541968d8f04ae 0x2c6c2d980290f6e 0x372443087f5110a 0x164c6b285cd106e) (w 0x30cc3b4870b0d92 0x158a282c4ab1b8e 0x158e11e85e70802 0x262c62f8583033e)) (q (w 0x2a7e0de8b0e9203 0x8cc186811f18b1 0x60c56f82ab0e66 0x7a4200823a961f) (w 0x157c62f890114da 0x2c3c480c8910afe 0x9c3178abf16ea 0x22442bf85610abe))) (q (q (w 0x2df44808b1c961f 0x18ae448862b0566 0x24c22b87e70811 0x23b423e81831592) (w 0x2c3c3158cb116ea 0x15fc2b088870956 0x18fc282888d1122 0x372433c462b8956)) (q (w 0xc32443c8370fcf 0x1f5418782730222 0x1adc534833b057e 0x25dc31287630da6) (w 0x187441b8dc90956 0x8e40c5823b003e 0x157c2008db0803f 0x8ec00f85690bce)))) (q (q (q (w 0x372433c8505111a 0x30cc47f401f906e 0x19e630e89770223 0x221c3b1c7330ad2) (w 0x2f6c5f8801f03d2 0x141444684ab0c56 0x7cc0f48762803f 0x18ae282888d0956)) (q (w 0x319c0be863f0e65 0x2234255862b1aa2 0x7c41b87e70a0a 0x1cb415e857c8c57) (w 0x1d3c1698a5f0bea 0x1dec6378c6911f2 0x221444585290efa 0x18fc4448dc90fea))) (q (q (w 0x18fc5ce47638482 0x141444684ab1aa2 0x19841d589388fcf 0x16dc13f823d02ea) (w 0x17d400c818b0322 0x154414d85530b3e 0x262c47c87350e9e 0x1c043be877b0ad2)) (q (w 0x222c3998b9d0a52 0x1f9c0ea81f303d2 0x21843fa88850ec6 0x2234255888f106e) (w 0x224400f88890a0a 0x36ac2f241918c56 0x1cd42cf85b10c8a 0x7cc44585290efa))))) (q (q (q (q (w 0x372425587e703aa 0x22444448505111a 0xe42cf462b8c0e 0x1cd416986470b3a) (w 0x14a43be8c6f18d2 0x18ac120863f1116 0x7c44481910c16 0xbe441b8dc9110a)) (q (w 0x2fdc111888f0956 0xb5c63b401f8956 0x64620788f08073 0x3554315ca5f167d) (w 0x1f5401487b705aa 0x1fd444284f709f6 0x207c123883710c2 0x23bc61986c91b9e))) (q (q (w 0x7c2078dc911e2 0x19165ed86788053 0x1914674899d1121 0x223c28288370ad2) (w 0x7c3be88f9103e 0x179c1208bc6803f 0x37245f8888b003e 0xa4282888d106e)) (q (w 0xa61d38a4c803f 0x7e255863b003d 0x12ae19383250e49 0x31a2282cd870ca5) (w 0x75429a4645828e 0x128425286e08a6b 0x1b243ac8a748c8f 0x105c20986e08cf3)))) (q (q (q (w 0x105e27d88ee8827 0x1d8e07f83151519 0x31a23f3c25918d1 0xe8429a47f5862a) (w 0x20de6a388e68a6b 0xc5c282488786ca 0x23b63038a908a0b 0x155a47fca710919)) (q (w 0x9c20cbc52d032e 0x1ce5b8823f00e6 0x221c390849f1451 0x24061b285290ef6) (w 0x24e604784431b29 0x168a4bbc4f10fb9 0xb5c42e4a2998da 0x1d7c2ef8d3c949b))) (q (q (w 0x204071871d16ae 0x2a965528c70961f 0xc1258dc1df1451 0x98c599430584fa) (w 0x2e4c0f88bbc9667 0x2f5c00180e3175e 0x2b1a5c9c183011a 0x234001844915ce)) (q (w 0x177c6d28b10958f 0x234573816d047a 0x177c4d84ac7958e 0x26c60468ac71792) (w 0x8fc5608ba91621 0x2342bf8b931362 0xe6421c49b182fe 0xd1c2ce88688733))))))) (q (q (q (q (q (q (w 0xe742c644398686 0x10b62df842c873b 0x183a2c6cc910f45 0xc5c282864f08e2) (w 0x123a560cc330ed2 0x97c3c04ac792f6 0x2e4e20c880495cf 0x21ec43c843310e1)) (q (w 0x32525e3c87310fe 0x12a43c14bc998c2 0x2f6e1268a3697af 0x369a5f8c0df1a59) (w 0x25045fc4c5986ca 0x11fc09d494198c2 0xc9c02b84cb1792 0x2fc408f80cf01c6))) (q (q (w 0x23f42c587810b12 0xa1c16389b90522 0x2a421883c288ff 0x5040af804d193a) (w 0x294c0a58a5c9793 0xa1c320892d1792 0xd4c5e4c11f019e 0x18fc00180cf03a6)) (q (w 0x162c3c08bf103de 0xb1c14389b911fa 0x317e23f849f0522 0x1e563ce88870f29) (w 0x318644389a5091d 0x317c01d80531b45 0x47c067847f0996 0x1e045f880e30b12)))) (q (q (q (w 0xa1c4dc88fd0b16 0x51223fc291058e 0x269c3ea4c5f8076 0x26942fb4c6d9b92) (w 0x31b45aa8b5d1202 0x2f243bd874f178e 0x33c0e982730482 0x7bc31f80e30006)) (q (w 0x23f42c5878117e2 0xa44143836b1372 0x18c45fc83530c0a 0x2a42480c2c708fe) (w 0x24b430285e50b62 0x11fc31886411202 0x9241f1811f18be 0xa4447e800306d6))) (q (q (w 0x2fc40718287058e 0x33c0af83e313be 0x2fc407180030492 0xa44143836b11fa) (w 0xb1c23f863117f2 0xc9c02b89409203 0x10c432083c29283 0x1c402980a9009a)) (q (w 0x33c0e9811f193a 0xa1c3c081ef0006 0x2fe41a989411202 0x1e0431f847f0c62) (w 0xa1c14888fd0b16 0x2fc408f82c71372 0x30144968a5c8787 0x47c0418145028e))))) (q (q (q (q (w 0xf0c24f8083137a 0x38c5f88003049e 0x240604189aa88ff 0x102a4a0c2490c69) (w 0xc16389410322 0x47c0418145028e 0x11fe5f880e308fe 0x2506484851517d1)) (q (w 0x18d468c85691a3a 0xb1c24f8b1f093e 0x11fc07183c3019e 0x1f54191870288ff) (w 0x1c0e41b899d1116 0x20b440f89391041 0x18144a047038e06 0x127c68e8d190c62))) (q (q (w 0x9b4602892d0e06 0x1714110826d8ad2 0x51c1d0803f076e 0x7bc08f8083028a) (w 0x15c029815e8443 0x57c13680a880a7 0xc0e98145028e 0x15e08f804d0742)) (q (w 0x14c02683270441 0x7bc041811f028a 0x14c02683ff00ae 0xd6c2a2878103de) (w 0x152c2b38561156a 0x20c0a2890108fe 0xf0c16582c7050e 0x2fc408f80cf01c6)))) (q (q (q (w 0x2232029c2910a5e 0x2f1c6308dc91946 0x239c3bd86fd0e9e 0x34645948d1c80af) (w 0x1cfc5e38b9f0ad2 0x15c3bd8c330e9e 0x38c001852f0fca 0x2fc41e18053019e)) (q (w 0x9cc14882c70596 0x15e694887280a7 0x14a0e9c1531a29 0x117a029c6410c7e) (w 0x32ac19e422188ee 0x1ab4110863084db 0x346420c8b38850f 0x316c26282f08523))) (q (q (w 0x60c2e1861115ba 0xe346b742c782fa 0x11fe1d08a6a8787 0x170e173861318b5) (w 0xa2c3098a971531 0x1ab605c893a8b8b 0x2682381c0db003d 0x38c5e28baf03ea)) (q (w 0xc1704781811a 0x11c4d082e08fab 0x93e24c824e85c3 0x676392819d0b69) (w 0xf7620683dd0815 0x239240fc07f0815 0x129c28f4821894e 0x24e602982cc91cb)))))) (q (q (q (q (q (w 0x24e24a0c58b0bcd 0x30da0d0c1a105d2 0x934676499d8a8e 0x26ae08f8a22934b) (w 0x360a4decd3514a9 0x3443fb4a2383d6 0x2a5e57e8aaa8fef 0x7920e8c0bd03a1)) (q (w 0x14f454f41e582ca 0x10602082e09533 0x119a170c08d1775 0xd144744467868a) (w 0x29166148a4491d3 0x93a51fc331147d 0x1874064424f804a 0xdae0c1836a8193))) (q (q (w 0x3ba020c0030081 0x18745e740ef8c3a 0x29b4163872e953f 0x261c00942c79032) (w 0x2ad625385748e5f 0x15d257ec2431531 0x2024204457585b2 0x17f424e480991a2)) (q (w 0xc6e18d8b8e8bfb 0x143c1fd8d271105 0x220e0c589388a1f 0x18ba58fc0690f41) (w 0x16cc388439d873a 0x105c69147118832 0x345c52e4b8f91e2 0x12a46834b9f91e2)))) (q (q (q (w 0x21725d7c5230a42 0x344a5ddc7b105c6 0x35420e0c1ad0382 0x29344184bc983da) (w 0x210c16b88c4949b 0x220465188c4979f 0x2fe616b8b7e97e3 0x1ed44408cf30395)) (q (w 0x21ca0e5c87910fa 0x1f2454c4c3789d6 0x2b9e1318ae698bf 0xcfa630cd91047d) (w 0x1b840ba811905be 0x333a636c4b90db2 0x32562ed85d70832 0xe5a1d7c3cd075d))) (q (q (w 0x2ae05580a902ba 0x24ea1e6c15111e1 0x233c4154c9d81ea 0x33e428e447b88f6) (w 0x106442c482b8a3e 0x2506131894099d3 0x232c1e7834316c5 0x1ce0fa807296c7)) (q (w 0x31a267cc1571501 0x10546204d079192 0x792689c51f0a46 0xc0417f803503fe) (w 0x4b61c5812c83ff 0x8fa68ac3090475 0x36f42604d178352 0x15fc23d8b7a9a47))))) (q (q (q (q (w 0x210450588c088f7 0x349e47c877c9417 0x21ea1fcc3a707f1 0x77c5464d2983be) (w 0x34f616a87b89a6b 0x351e19d8c25179d 0x226c45e8433116d 0x1762219c88d1186)) (q (w 0x1143874d65849a 0xde61bc89550816 0x1e926c1cbbf0acd 0xb8c3d34d8f82aa) (w 0x36562f58b7c9b23 0x197a6d1c1e91595 0xb441698a430ffe 0x6fc0db85528fff))) (q (q (w 0x20641f38a6c836f 0x10b61a9842c9b4b 0x369e3e389ef167d 0x1f2c36482bd1251) (w 0xc5c0ef8c330d2a 0x373e0a687a69b8f 0x14a442a4dd582a6 0x257c4204dd790ae)) (q (w 0x376625388f092bf 0x2442632c08d18c9 0x31c2374ddb83be 0x11be4e38c31019a) (w 0x2d6a6eec6ef07f9 0x1a0c3bd859b0e42 0x1a0e1b28dc107fa 0x1a026e0c18b1549)))) (q (q (q (w 0x2b326efc1471502 0x2edc11e4de18782 0x18f42f481d0976f 0x106c1e641d1821e) (w 0x378e00e8a80879b 0x1f6a047c49f011d 0x13ec5f74de58646 0x17d25f7c8bf0fc2)) (q (w 0x2f844424de78c0e 0x150429d8893115a 0x23264648c6e910b 0x2fda5f0c0231271) (w 0x744f44bf78c76 0x37a618b8dc493d3 0x5cc69084a90f06 0xcec1208cb69bd7))) (q (q (w 0xc4954cb7867e 0xf7e12683de9257 0x303a53bca7715ad 0xad256bc003010a) (w 0x12743528477076e 0x11240264c0f9372 0x1d451c83b700aa 0x23bc2e8850480ab)) (q (w 0x54c4de4ded8542 0x28f60bf8a3c937b 0x247e126891f11e1 0x31dc52e861f0a11) (w 0x37be253881c8c3f 0x37c606c80df0e11 0x37ce48989451ba5 0x37d608581090e25)))))))) (q (q (q (q (q (q (q (w 0x3841cf8151001d 0x17f439c415181b6 0xdbc49283590722 0x2c8c56e8abf06b2) (w 0xdbe2bf8bb51b4a 0xe465f38be50d65 0x17f65a880231545 0x18d239cc3dd06b1)) (q (w 0x2a9a027c58b009e 0x321c36f4c439886 0xddc48387389bef 0x241e01287e48e73) (w 0x365a5dfcbbf1b06 0x216a483c1a7120e 0x21c4f64d838c7e 0x103c5a64df982e2))) (q (q (w 0x2b063aa8ac0969b 0x167c35881190bde 0x1df439a85b300c6 0xc5c6ab8c710cda) (w 0x2b0608c8ac09bf7 0x37ec2f78cb90bad 0x26fc031859f0d62 0x31c4336877d0e6a)) (q (w 0xf4c18b8d5708e2 0x2baa2f7c5b30a0a 0xb4c1e985ef071a 0x26fc49488050bae) (w 0x11c463886d30efa 0x16cc28283171aae 0x22040e381728bdf 0x166c2f688cb091a)))) (q (q (q (w 0x166e2f586fd0dde 0x134c05984910895 0x22ec2cd85f914d6 0x1b841c4838f0ada) (w 0x239c37e88b110de 0x29f43a6877d0e6a 0xc5c6ab84710b9a 0x1bd442e85b30a0a)) (q (w 0xec4294854c8897 0x1cd42e9844b0692 0x2b0408c85050efa 0x204c129885d0b66) (w 0x22021a4c8b104ae 0xd244848413130e 0x17ac13e8a130a5e 0x464560801303aa))) (q (q (w 0x17bc120824d1bf6 0x19b4458886f1026 0xc5c6ab847118e2 0x217446085b30a0a) (w 0xb4413a82c08693 0x217463886b70692 0x694040828e8693 0x75412082390476)) (q (w 0x62c162441393e2 0x211c12082390897 0x271a2a6cc710d6e 0x1e9439d82410c8a) (w 0x27c442e82fb01f6 0x17b60aa8c688b37 0x166c2f684130a99 0xbec17e89f103aa))))) (q (q (q (q (w 0x21438942fb90ba 0x51408f86dc85fb 0x104e0638d71019a 0x11c41c6841118bd) (w 0x35447882a9040a 0x31dc50f8c6f11ee 0xb8c0a9886d101e 0x2c2102c7c5096e)) (q (w 0x22b45bf854d8662 0x1b4c0a98b808b37 0x32fc5bf45ed98e2 0x17b41218247062e) (w 0x22fc0a988ad03be 0x20b4638866d0da6 0x17b631e87c51abe 0x19940ca829f057d))) (q (q (w 0x91c53686e11172 0x103c20882410486 0x231c25884b50cce 0x1dec477832d18ee) (w 0x21b4407820514ba 0xb546df88c3115a 0x17be3e28153105a 0x297c548831f18c5)) (q (w 0x9041238dc30b62 0x29741968c770962 0x230c456880f143e 0x54c41682d51b7e) (w 0x227427585ef10fe 0x22722f7c5ed0f8a 0x220c6a246f58ef2 0x31b4189820110b6)))) (q (q (q (w 0xb6c4ac86c91ac6 0x16043be8c33059e 0x21b4407824d1b7e 0x12c40a9882d115a) (w 0x1cee25b88c7096a 0x2ec1568939052d 0x32c45578631035e 0x2a403a8178852f)) (q (w 0x9043f0805901ba 0x1b5463a833f14d2 0xac14b82cf05ce 0x1cec4618431009e) (w 0x223c463876b01ca 0x1bd424f8b5d096e 0x21142f687c502a6 0x297c6aa40598bde))) (q (q (w 0x2cfc123815301e2 0x21b440782cf067e 0x250c0a9882d115a 0x1bd661986c911ce) (w 0x80442d88830455 0x1b82115c82d0626 0x297447884e7082a 0x239c4a18d671aaa)) (q (w 0x90c1158c6889cf 0x8ae3be8959105a 0x203c33282db0c55 0x22b42738c330d92) (w 0x359c37a822b10da 0x231c44e88e71286 0x16443f85cd040a 0x54c2f685ef108a)))))) (q (q (q (q (q (w 0xb7c63742058f8a 0x2d7439d45ed848e 0x17b410288c31946 0x17bc422805910fe) (w 0x1663e28153105a 0x3ac6aa83db0135 0x239c33b88ef11e2 0x1b642798a5c8137)) (q (w 0x26c21084251aaa 0x231c115866502ea 0xb3c17182db108a 0x21b44078c91065a) (w 0x1e8c1258153115a 0x26e02c87c5105a 0x26c16f81530b19 0x16641687c500b2))) (q (q (w 0x16204dc14f1921 0x2e1c6bd42059aee 0x8ae02c815b019a 0x1e8a16fc3171b05) (w 0x20b410283db9b8a 0x19c43f458d9af2 0x22746be84eb0106 0x81432081450f46)) (q (w 0x1f8445f810d02ae 0xc5c19182df10b6 0x1646bc886d101e 0xb7e6bc8c69040b) (w 0xf6a2c6c2050b19 0x8146bc882d0456 0x31dc343812c8457 0x13ec4738a8b082e)))) (q (q (q (w 0x104c42d80ff07b7 0xb7c12587a302b6 0x16343f0822b113a 0x22b4436880f040a) (w 0x16602c8d79105a 0x6fc1c786211615 0x8ae0858692840b 0xb7e02c81571afa)) (q (w 0xf344618cc50f45 0x104e02c887f1946 0x2d74209819113d1 0x21c0708023111e) (w 0x35f43e28d7900b2 0x20dc20784588827 0x2d746bc805911e2 0x104c36e80db111e))) (q (q (w 0x36344e3458d9afa 0xf3444e87a309da 0x163443f864114ba 0x46c06d888f16ba) (w 0x35f43e284130dba 0x163a209cd7900b2 0x115c36a89b10ab6 0x2c440408a230d5e)) (q (w 0x2fba2c6c0591476 0x230c21387a3180a 0x23bc3b4840f0b1a 0x190444e84eb1866) (w 0x7c44808b190c7e 0x16366bc841300b2 0x1644d982411009 0x21fc20988c30832))))) (q (q (q (q (w 0x354c477458f8b1a 0x163c4818d0f0c82 0x104c0f88d79117e 0x104e31f858d00b2) (w 0x160c0cf82630ac5 0x163611987328ac7 0xb3c16b875b1089 0x1641508c770482)) (q (w 0x22722c7c85b062e 0x45c36e45ef8c7a 0xb7c3e241178226 0x121e30b84868c43) (w 0x36c2269c4d31195 0x3212315c2190afe 0x12c4e646dd829a 0x12c5cb46f5881a))) (q (q (w 0x23ba39dc3830cb2 0x1f166bc877989d6 0x297c6ab82a718ed 0xe3c62082a78232) (w 0x6f443688ef11e2 0x30cc39f8a371212 0x203c4568d79117e 0x6f63e2889d0c7a)) (q (w 0x35e431f8b7f10b5 0x23bc27585ee8f8b 0x15fc34545ef9af2 0x6ec104854c8d17) (w 0x2dfc15086050c9e 0xaec1738631062e 0x7ec0018b710362 0x35e402c88ad0daa)))) (q (q (q (w 0x254461987690d92 0x15360ea885b14fa 0x2d1c44782df16b9 0x1c840c5855506b6) (w 0x8f216fc49f0ef6 0x4e42b482df0282 0x83c0f582110bc6 0x362407d854d0426)) (q (w 0x216c272849f03aa 0x1f842f78b9d0c82 0x230c02c88f1082e 0x23bc275889d037a) (w 0x166a0a0c8b91af2 0x181418d864f0b2e 0x8140dd86310aa6 0xc5c5bf82a1059e))) (q (q (w 0x8e46a8818b0576 0x22b443688b90282 0x30cc3b486c90e42 0x22fc24f8a7d12a2) (w 0x17bc5ce864110b6 0x1dec478846b09ee 0x22740de88c300b2 0x5066bc88ef09d6)) (q (w 0x8743998485043d 0x206455f8359022e 0x5046d289950afe 0x139424f88af16fa) (w 0x1640de88c311e2 0x105c3f085ef0a5e 0x35e447784eb113a 0x50652f8038822f))))))) (q (q (q (q (q (q (w 0x45c46384b70c41 0x35e447884170fc2 0x13ac5c08d60822f 0x35e447781170482) (w 0x216a08bcc330d92 0x30cc3648b810826 0xfc46bf41bd9af2 0x8161d0840f06b6)) (q (w 0x109c43f881f0f45 0x83e20780590832 0x5d461a875d14b9 0x1e8c12884250842) (w 0x8f44ce807f0536 0x203c0c581b50472 0x1da46bc88ad10da 0x16c44a0861d1866))) (q (q (w 0x6f412080590bca 0x15520dac117081e 0x1dec39081b508b2 0x179c2b48a6d1172) (w 0x90408b840f00b2 0x1ec02c41b5837a 0x2c142d088be8423 0x814108823b03aa)) (q (w 0x17942d8877d0e6a 0x103c0de824100b2 0x81608b81b51a1e 0x15540c5807b0479) (w 0x15a40da8d0f040a 0x1c8453685e71172 0x90408b840f0ef6 0x29720dac059037a)))) (q (q (q (w 0x5d461a86d9095e 0x15c412884250842 0x81661986c905ba 0x8760d281a70191) (w 0x211410fc2d70585 0x84411e818b043a 0x164120877b0cce 0x6d446382050f46)) (q (w 0x22b46bc8117037a 0x2b020dac80f10da 0x2114168885b0b1e 0x22fc0d387c50c7e) (w 0x7542aa85a11172 0x8f411d83a10316 0x1e8c1ad807f0812 0x17442e9820f10fe))) (q (q (w 0x6d44618419084e 0x22b440781bd0482 0x1dec3908d7900b2 0x1df439a8c330d92) (w 0x102a02cc117081e 0x45e2f3823d1752 0x2b9a0dac0a31479 0x6f65fe875b0516)) (q (w 0x162102c63700b1 0xc74547420f8c72 0xb7e3038d568423 0xde21f8c63b00b1) (w 0x18dc3e0437986ee 0xc5c5908b7e8827 0x14466d9851088b3 0x19b446f8c1305fd))))) (q (q (q (q (w 0x308a2a6c27d0d6e 0x200402c458f84ca 0x146c4b188ca8b2f 0xd944438493094a) (w 0x166e47386fd0dde 0x2994036836707f5 0x146c250851709aa 0x1b42cd43fb894a)) (q (w 0x239c377851b0a0e 0x134e269851c8a0f 0xff41d3819712c5 0x14644c6869107e6) (w 0x23e426984150822 0x239c3be87071286 0x65e1b2843d0886 0x4243d580110b35))) (q (q (w 0x1eec3d4822b138e 0xfce0a380e91b9e 0x1eb447386ef032d 0x1eec3d987a907e6) (w 0x3846028a24832f 0x65c269c7b7087b 0x1eda0cbc0e91b9e 0x51c11583f3073e)) (q (w 0x141c26943f39b9e 0x1ea40cb83f30f5a 0x65e0748dcf0f76 0xfce074843d1b9d) (w 0x40c36b83351519 0x1472081c06b03ba 0x352a19ac4e90822 0x1ecc3d481030c76)))) (q (q (q (w 0x20044f641038f76 0x43408487ab0046 0x40c3d689c700f6 0xd9c245833514e2) (w 0x1eec3d4835b06ba 0x110c02c8445028e 0x146401784d88207 0xcd61d488cb07fa)) (q (w 0x104428d8b6111fd 0x104a1aec8cb082a 0x40c19a835d074e 0x1bbc37e870709c2) (w 0x31c461988e70e16 0x373c3dd87a90f5e 0x1640cb87bf01d2 0x40e1f987b70886))) (q (q (w 0x65e06f80d90cb9 0x1bf438383fb091d 0x1eac47380af0dde 0x10f40a287b700ee) (w 0x271c3d687bb0f52 0x1eda03bcc05028e 0x1bf428b843d091e 0x1dc07d88e713e6)) (q (w 0x3a46e781970206 0xf7402d80a680ef 0xdc430440a78856 0x812081c90d06b2) (w 0x10341d083c91b3e 0x942688147014e 0x3ec08487b70f56 0x1c1c60285e9087a)))))) (q (q (q (q (w 0x1dc3da807d11ce 0x17a203bc0e91b9e 0x373c03b87b9021e 0x89417f40a781d2) (w 0x1e2a084c27d11be 0x1eb40e9824d100a 0x51c07480a7138e 0x1dc3dc8dcf021e)) (q (w 0x2df42978b1c83a7 0x1f0434186390f7e 0x1ed43db849f0c7a 0x1efc2978ce2866b) (w 0x1f043418639106e 0xd763da87af0f5a 0x1eb43d783350c7a 0x8141ae43358f6e))) (q (q (w 0x1f1c51689ef14b6 0x1ebc0e987c3066a 0x18405387b7138e 0x3a40cb8de31502) (w 0x1ee46e7810f028e 0x9f435840a780ee 0x373c21e80a6832f 0x12b444f40a781d2)) (q (w 0x124424984430f72 0xcd64ee82fe83a7 0x20ba1aecdcb08a1 0x62c1ad805911f6) (w 0x12411f8acd0c76 0x27321b3c8bb010a 0x31ac11d43f38246 0x2b321fdc30f011a)))) (q (q (q (w 0x6dc0f185a30742 0x230447d852906b6 0x2fec389802d0c7e 0x1df415188f90e6a) (w 0x69445d8c6f18d2 0x8fc4d082410316 0x88c17c88b10476 0x6961fd863b00b2)) (q (w 0x2140458bfb0e25 0xc320d2c3fb034a 0x31820f1c3fb0176 0x69442381e31b82) (w 0x78e1fd830d04e6 0x22e0458d99185d 0x1c9c11a863f07e5 0x78c01380030236))) (w 0x69411a835d15d2 0x6960f1811b0e4e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707261062),(3,1026919682631073927),(5,1026919682631073931),(6,571997215260455925765106925736),(7,657604719695413264),(9,1425454),(15,14362787926),(16,8523413693231168536719),(20,486447589735653418),(25,827043686533867342118183862342),(28,66524480462880),(32,7896138809287613046923),(39,1121528812863619241),(40,1117024664419754118),(41,136901748514995),(42,936862535705043083),(43,846820508149536170097108516951),(44,1982578),(46,544755278406032920444406988938),(47,40047192331988312521137636160897663115),(49,1414162722278776874),(50,119857036214362),(51,17780290650635751623875466738102665233),(57,72544219934816898037104779),(59,83568990887960),(60,1040445877024596103),(69,70730204160213285627576455),(71,12618550290764498919494),(73,9187564043773251289260),(75,1026942225236975816),(77,30789479899153),(83,10200817688),(85,515043206896254627164032450700),(88,52174511276858908223245567086349860904),(90,916177787583101432530488442964),(100,126456119214201),(106,66527433523256),(116,10201727009),(119,1080990366688133241),(120,193520154116128),(124,119861129486422),(128,122407096840672632358789126),(129,8412683688093565943953),(132,6369444173129812637842476311650351),(136,66528238960696),(138,11806997156850347401248),(139,72845455409661261185933454),(140,15089945614031377539106),(146,981886983818403975),(148,4243165518152600313888),(150,25942769225122153660669548427196984680334556897306),(151,819741454247182390),(152,9187577545776375971992),(159,517946396431876121),(160,123617129618051872816644128),(164,125904550633497),(165,85772108693537),(168,118207164792865),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14362820694),(186,14905419600110310195234),(187,92918531571846),(188,95117554827398),(189,99515601338502),(196,194621209362531),(199,4464630028177397514265),(200,14026473504),(203,63225878470698),(205,411078048925822023393198867443441444667426),(206,579424854020289055635369484460),(208,1121499123834757255),(209,8929264587446643253417),(210,614080828296584180381615325216),(213,1040432681274458250),(214,819750800968704134),(215,1035923583082487942),(216,1035927981128999046),(217,1035927981531652230),(218,1080978821682176161),(219,1612345298024603689),(220,7302553858654636807934968194465862),(222,73451135912689120964960431),(224,72846414748439485005226118),(225,1053944579802652841),(227,74962330121229603585056975),(229,614090803521155593098198638624),(231,1121515067826962569),(232,8117553792911320178833),(233,103372308143979643743690822),(241,614080828296584180380742909984),(242,262473513392659557448776220682),(243,10994736881380184383498),(251,1053944579064430763),(252,1053937981860438154),(253,1053944578930204810),(254,8486430074260350001227),(255,52174349017582079009859655311515041832),(258,1925234),(259,3959816221),(263,1794162),(264,544998783004925981),(268,1121528813870252205),(269,777501306706093033125370069039),(270,100617059360889),(271,170432422928422),(272,1103514964244193426),(275,3288653839),(277,96218006134923),(290,1441184319505956881),(292,1049465171377447046),(295,15436816583),(301,2271877479334687806636249575604240),(308,8892168412026620747834),(310,11806997156854105505824),(311,12282052694),(315,4169428061659701968921),(321,11289668611578937106450),(322,11878752288),(323,9187568539678109270162),(324,828762948898177171),(327,1116993322163945592),(328,8855401038960740999249),(329,136354006221005),(330,56826413423925238221193362),(331,5050919227134030513600115477119110),(332,1089973376620322962),(336,3959816224),(338,136351656902713),(339,1012669108237898796818969673760),(346,8892357580805170086086),(355,616567590700045578468744102033),(366,175929981050912),(367,544998784414605372),(368,579425459663930110099156189318),(375,9187505471138766872729),(377,136351858475160),(378,1441182670238515217),(379,1116993322700849286),(381,9150639005135377096731),(382,74961038556363733322481784),(386,517946396431958042),(396,87971467477131),(397,1711431637256331309),(405,12685099164),(406,3691380761),(410,427411269541433626037819477481425268195334),(420,9150639005135377670199),(421,14794739153262386675778),(430,614088082589425677049554755704),(432,13208337187768711700553),(435,5030607096692496575629402760634488),(436,409875948562153504),(437,9187568552323835166893),(438,247614002861602096447494873094),(439,9187573055923462791344),(442,9150548929847785488473),(444,1040450275608494287),(446,1040455773166362759),(448,599232500292505204447992463560),(456,75264524642111064458494120),(457,916150591401302634678472015922),(458,1121514518809747640),(459,109412682498185),(460,1080983221607956624),(462,75264635363109005356892328),(463,14429536280),(466,1121523865060548665),(470,12175256455500821782538),(471,262473514573408822846990909450),(472,1630361895557636173),(477,127008760971399),(481,297137347494756763937762803746),(483,1396179110363324441),(486,48383813427217),(488,9187564044322335940742),(490,1085487920612253835),(491,968373983563685942),(493,247607957346929680281940238362),(494,113813212414094),(495,4169432583403485913120),(497,113812742340747),(501,119861196963930),(504,1532018),(507,12322906976431257542726),(508,12322906976431257542670),(510,1504245711217672206),(523,5368971293),(526,111230030769542853118722102),(534,75264524660125465249964237),(537,7505090788874315469965556129333298),(538,1085494517279613073),(540,199027308986435),(542,968360241749172248),(548,114363102224523),(549,170435509936178),(550,282280555275775397087943393307),(552,1116995522328051832),(554,4464630028177397710880),(555,1085496168627699915),(556,114859759901112006355673120),(562,34155844162791870029905949),(563,2028471242300489109506482273075206),(567,1085463728202391697),(573,75264561580636860640370888),(575,1630414673122517090),(579,75263749811297729922900116),(582,1540279456911474758),(583,188022394642514),(584,188022394642502),(585,188022327492678),(593,122408203798455938494070850),(597,68915745429563624255717533),(604,2434136767347830231678982132613144),(606,1026940026482163865),(608,1540294300586934359),(611,133606837706953),(614,106394622638975222121422880),(615,1117012018358452376),(618,1558296054712647754),(619,12765664863547799822362),(620,1558296054712582170),(621,1558295504352788506),(624,117659959230603),(627,123314123359377918959812633),(641,14832844956),(642,7248511035),(644,7785373756),(645,886437913989574825051809439842),(646,1585333594590093344),(647,827014676889565655717609332750),(648,481935743771074586),(649,34760565381070958293868591),(654,193520221225040),(655,193520221224992),(656,193520221159456),(657,193519952724000),(658,109412029908202684592807978),(661,194620672491619),(662,194621209395299),(663,16242262243),(665,15705358563),(666,1062978720111353899),(667,102814740168737),(678,1072109273214080734491128037431),(684,9187564043226314367183),(689,8892371099300633370793),(696,1441218403963764753),(698,36574286102347181071794201),(700,13282160193960348811304),(701,13282196222757367775272),(702,891425031574052344718489354278),(704,62126433886240),(710,72846414752939236207714471),(711,1085495067438080145),(712,9150666051479267508390),(714,136905439715529),(715,1058472919313989746),(716,940939005888303287318314573850),(717,255045874595977980374298140678),(724,130305953980587),(730,8633913992795529773222),(734,277331515939561726010775109666),(737,9187573055923462529205),(738,9187573047676252905653),(739,131957302050988),(740,130307833176236),(741,131957301805228),(746,13208413748962376736809),(756,113809990828177),(758,25841274978329),(766,8523413693780991590574),(772,114363102445713),(775,13724918087124272185396),(778,8966135550450710536373),(780,136355885498580),(781,134706416484532),(783,544986138554105888),(789,75264524642109967228846253),(802,10805018672),(803,15052993573043837698114),(810,108211921663782136115421222),(811,14351864145614343323654),(812,8486466158039661658246),(813,14499438098204019736582),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,4169446089802912104465),(821,27808651491857247890653210),(822,3547451),(823,8412692696942356586638),(824,1040445326933483655),(826,511804786775564539325184919369362681987138),(827,3514641),(828,124528251687765581851000857),(829,14020043469356679004211),(830,3547417),(831,3186971),(832,10470162465),(833,32342566095827116572925966),(834,3350811),(835,3514653),(836,14499591230488700059682),(837,9187564044875917033643),(838,14794739135668052885538),(839,1085492868750647441),(840,3187043),(841,96218006110347),(842,481918149437308975),(843,2150183023526277184971203076702218),(844,9187564043217320509472),(845,3350827),(846,75264635363109004216041653),(847,2089335797133173826439968242941962),(848,238056683044896),(849,3547439),(850,75264524628593670587252920),(851,1396182408629731366),(853,66526561099808),(854,113811198836883),(855,1085496166949920910),(856,3959832618),(857,1121528813870399654),(859,3547447),(860,614054529363309102598229131288),(861,3350841),(862,3383611),(863,136353804640345),(864,3758546982),(866,1711434386572542012),(867,80273610948709),(870,3088705),(871,8855432564711244300430),(873,3547457),(875,71946493676244855658828510660783128590),(876,14942313105852063088706),(877,1035908187906162790),(878,6107562013),(879,1080944184179867760),(880,15052993570294320398402),(881,297140974714950986839901093940),(882,3187019),(883,127008761258150),(885,1121523314097250473),(886,481935193277063182),(887,3514703),(888,3187027),(890,8634058125027579355278),(891,2810177),(893,3449175),(894,3514711),(896,517972787932512298),(897,12215017558),(898,3416411),(899,3514715),(900,702641815480746012),(902,487304290122605574901487157182466651111458),(903,8523368657784717525126),(904,4169446089253156290589),(905,1116972981198831736),(907,1053922586415644778),(910,7933036814229268979851),(911,837768498281513018),(912,3449191),(913,13355924648406880313355),(914,8412526042313250930856),(915,792729753094414482),(919,113811266027566),(920,3416427),(921,1085496168627437740),(922,3481963),(923,12415631392),(924,69823399137573463825432678),(925,4746653365566915461945483857084550),(926,64685206127272410331078795),(928,63779392602162),(929,788210208669253766),(930,13651108582383788974135),(931,1657386792527921231),(932,9150666051479267909830),(933,1085463729074913426),(934,3416435),(935,3449203),(937,517946396499173408),(939,1121523315305160857),(942,63140763971218915807341201539184787522),(943,1040449725315760270),(944,1121523315976560841),(945,50031738830877),(946,74962293200719307437867208),(947,1414180314733232157),(949,9187568539678377894089),(950,129206576603275),(952,14020646993487718981692),(954,70726329902555008782991400),(955,3088755),(956,6107562016),(957,420),(958,424),(959,4243215057748501389391),(960,129206509297839),(962,1080949682140225564),(964,1441184320109936669),(970,8486466123397394456592),(981,684627416971264024),(996,2454431560583041301546289728946210),(997,26391433527334),(1002,1035945575932190859),(1010,8523413693231168536710),(1011,62126433763345),(1013,15369437304),(1015,837749804301860922),(1017,927821796849270862),(1018,32438814507037),(1019,842257252689756246),(1021,981864992377716826),(1023,7870322672225898957079418149060642),(1026,62129588273200),(1028,8744783628215493673102),(1030,544997683224838176),(1032,8486488679886492393677),(1034,8634058125577939419334),(1036,1121528814205984944),(1037,127008760971335),(1038,544997684231733304),(1040,13872496542763753201751),(1041,995415378779332754),(1042,4243165518152533098566),(1043,131955220938833),(1044,1116978479696125980),(1045,12987588775371151704143),(1051,5906292806),(1062,963872582959571002),(1090,1666464917665529957),(1091,56630755123279),(1124,1080959577744670752),(1125,1504246261309063238),(1126,12322934004626561294410),(1127,125359158403281),(1128,113813011112078),(1129,1121528813870399686),(1130,1117019161626460249),(1131,517963990832963616),(1132,1117024659184681049),(1133,1058459725644292241),(1134,3449209),(1135,11437499272096421175334),(1136,73450914556265487358607560),(1137,1117012564556595289),(1138,1585333595462623264),(1139,428),(1140,2332724718724998253256490438705158),(1141,981886983817895994),(1142,66528171884636),(1143,6174670880),(1144,5906235424),(1145,8929061902373466005673),(1146,2028448957264014187371642338213922),(1147,66528238829624),(1148,3481959),(1149,517972787932479526),(1150,1121529363692978356),(1152,932347938948300939),(1154,3394556734618204373009),(1155,8523413693231168676015),(1156,62129588469840),(1157,544997684231667760),(1158,1026937277300465809),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,1441214006924009504),(1162,1080983767806247005),(1163,3758546994),(1164,1080949679992578107),(1165,96217066496016),(1166,11142315338119512449038),(1167,544997682687893536),(1168,15200662114419358433312),(1169,7637848342013284106256),(1170,1085496168627699916),(1171,544750442739634438176733528204),(1172,175925820325936),(1173,8634008573885799587975),(1174,14631010397),(1175,1117005966950203473),(1176,1044962122311065775),(1177,1121523864993988761),(1178,3121505),(1179,8560329705972183711912),(1180,1121499123901980838),(1181,113811198836890),(1182,963850593868234838),(1183,6715272446999947296814),(1184,1121528812326477993),(1185,3514721),(1186,2892097),(1187,409871550515642400),(1188,3481935),(1189,842269349062525062),(1190,12483526717),(1191,3357703783266283421725),(1192,3416379),(1193,837755852756664378),(1194,1040449725382910154),(1195,8043438020307035308110),(1196,3481903),(1197,932341339932147846),(1198,6936818044912748806298),(1199,8634112154473641828406),(1200,7822338331537795268742),(1202,3383607),(1203,14161338506),(1204,11806425144171730042905),(1205,1040457423172321486),(1206,3383639),(1207,819735405792378934),(1208,1116992773615460380),(1209,463901001410535438),(1210,752131377562124313),(1211,1053928081825964123),(1212,1117010367546597430),(1213,2892119),(1214,3416445),(1215,1121530462063755417),(1216,136903694680169),(1217,113810192154763),(1218,113812004143243),(1219,113811266068650),(1220,1040445325188653191),(1221,963869287847886934),(1222,14315123807345938333762),(1223,2892079),(1224,819739254083076150),(1225,14563377184),(1226,1040455770549117063),(1227,102814740168794),(1228,1585329197348552721),(1229,136351656386614),(1230,130304208887976),(1231,1044962120432017583),(1232,1040432130981970062),(1233,1711427238203187229),(1234,8855491099951259574315),(1235,3221487645),(1236,8523413684433464967302),(1237,102814740168732),(1238,1121528813870080169),(1239,128653330300989),(1240,9187564044324550647983),(1241,102816149790859),(1242,4462655056206179551408873255616652),(1243,74962293200719305290121384),(1244,16711983288),(1245,11812593799),(1246,100615716085788),(1247,3481969),(1248,8412692694743064821902),(1249,131955691233424),(1250,1067467474789310606),(1251,96218006110353),(1252,981884780230918176),(1253,8634058125027579388042),(1254,8634058125027579117706),(1255,833263249520951440),(1256,9187523502574336966688),(1257,8486484158686758821927),(1258,75264561576132708304060583),(1259,8855274888140710928435),(1260,130307833036972),(1261,7600896270783738019869),(1263,117112015798416),(1264,837748151007264784),(1265,6789226075725338370219),(1266,11142315338119445266446),(1267,1585329197416046624),(1268,13960339591),(1269,72845455256518530608226440),(1270,8633913992245169733770),(1271,136349642858551),(1273,50583642456090),(1274,837769590141820953),(1275,96768768688143),(1276,1896078671618916402),(1277,1630427866859126826),(1278,1504245711217238030),(1279,170427993604121),(1280,136354072559709),(1281,262473514573408822846990909467),(1282,13208332681418425950255),(1283,13355929156955920621615),(1284,127007553347719),(1285,96723216208173269390852128),(1286,1121523315976298665),(1287,103915594293390),(1288,96218677321870),(1289,11585073225236054728730),(1290,1040455770481959054),(1291,119856968712225),(1292,1103514963975757970),(1293,9187527987483609186358),(1294,1058466322915647630),(1296,1117024664621293736),(1297,132502896615563),(1299,9187564043225576104141),(1300,58830449360938),(1301,1085481323206942862),(1302,136349643120727),(1303,96218408665137),(1304,170435509944375),(1305,131951059410991),(1306,1711429987989159996),(1308,114363102093451),(1309,114363102478511),(1310,131953543487632),(1311,4237277715955412646778460564567175162835099682),(1312,113813011087495),(1313,14315123789751940145186),(1314,75264561576132710451806408),(1315,136903694032953),(1316,9187577558973267247304),(1317,129204361674891),(1318,1116994974383554617),(1319,113813011087535),(1320,1121529363693240532),(1321,87971266175115),(1322,12282052632),(1323,14564311239),(1324,136905573990569),(1325,66528171720760),(1326,6174736416),(1327,1842027227269890082),(1328,1441184319908610073),(1329,6107578442),(1331,127007620407462),(1332,175925618802717),(1333,1630365194696540234),(1334,1121528813870252208),(1335,396364601333694496),(1337,132505110650929),(1338,931027632500442595834974175257),(1339,64683139704580399163506713),(1340,22951944259),(1341,190221619118106),(1342,416),(1343,1657386792527913033),(1344,120407261945998),(1345,136905572950073),(1346,1085494518957400233),(1347,12322888959833657188366),(1348,75264524655613069126918348),(1349,5905842205),(1350,32989308600346),(1351,66528171753532),(1352,7785513052),(1353,5050899416769298818574337200218316),(1354,113813011087499),(1355,8486466158589753491595),(1356,277330306866150144393750085666),(1357,10335928353),(1358,14905419600110645796898),(1359,8929305122037949988920),(1360,114363102478471),(1361,69823804979453883109982342),(1362,3691397158),(1363,8486475169637500305608),(1364,819754099772031030),(1365,8486466158589753508040),(1366,1657386792527716399),(1367,8486331036855090659496),(1368,1121523315976634537),(1369,1085468127255666827),(1370,4464634533977860276256),(1371,132502963167313),(1372,13208386729564038815782),(1373,8560329705974331457736),(1374,1040455772629491847),(1375,1121530463808970968),(1376,2434171436923296868801944423374882),(1377,1441182120080048145),(1378,1666398390298886226),(1379,194069708595282),(1380,1085492868750647503),(1381,1085463729074946190),(1382,932356186829086859),(1383,1121530461929537689),(1384,73752592536779443454320793),(1385,1040450275608510671),(1386,1121528814205984976),(1387,8486434621845811880075),(1388,114363102257227),(1389,6107627552),(1390,9187573055923462799573),(1391,136904768463029),(1392,66524144861216),(1393,14631510227),(1394,8117414157133615824923),(1396,8486322025257252274310),(1398,896312544523829383),(1399,12175256455500821782571),(1400,8486479672687237652682),(1401,12322888955985366491143),(1402,100616790687878),(1403,1121528814071259185),(1404,136905574121529),(1405,119859049087000),(1406,277330306866150144393750110242),(1407,4464630030378300047392),(1408,1121528812863414441),(1409,14020043460559512240179),(1410,1085496716772638891),(1411,120407731691654),(1412,1666466560019808338),(1414,63140682836628136580608174587552268354),(1415,72846304045475188767580299),(1416,114363102445743),(1417,1103514961828012178),(1418,1058470170803388525),(1419,279807395206457740615961870370),(1420,932341341543014539),(1421,481939041164943407),(1422,75264524642109967228846280),(1423,8855085735304879267855),(1425,1121521666105204940),(1426,74962256293718157952106630),(1427,481935743771099215),(1428,1657386792460812367),(1429,62128581705807),(1430,931039717331005828323848421448),(1431,75264524642109967430238414),(1432,842273196279382070),(1433,1085494515534741673),(1434,69823878784447326914224270),(1435,136353804386393),(1436,963883580156223566),(1437,9187564043223428407462),(1438,72846451628415734097707150),(1439,175925887434777),(1440,176477522493472),(1441,66497856824778177679360139),(1442,1085496168560664777),(1444,118761684885575),(1445,1504253408134668358),(1446,132498466873425),(1447,9150670557827942441133),(1448,1040455773166624934),(1449,188022327492633),(1450,1053925882802675799),(1451,1044962122311327951),(1452,113260167282749),(1453,108202661326189092844003375),(1455,1026942225773822109),(1457,55497419007054343473973257905663180870),(1458,96218677100583),(1459,119856431865872),(1460,1950085030084952078),(1461,1121528813870096557),(1462,1247046469598402444110914919839952431605977935049799202810015844524104),(1463,193519885656144),(1464,96768768655499),(1465,9187564043217320501280),(1466,8560329705974532849870),(1467,1121521666105114777),(1468,599232499111769452597506064552),(1469,75264561580636860640370904),(1471,175925820325920),(1472,175925820260384),(1473,106394622792062421254275089),(1474,63779392733266),(1475,120407261847691),(1476,1612416766616059942),(1477,12013617286),(1478,8633913992245169840270),(1479,963856092365455392),(1480,128104850071694),(1481,62129588265008),(1482,1121515068766748853),(1484,409871550515642397),(1485,1044962121573064870),(1486,1121528814071316649),(1487,927827294809686048),(1488,1080977172481056822),(1489,100065826914358),(1490,10268786742),(1491,12322888959833657434129),(1492,128106460790951),(1493,927827294809628700),(1494,8744810635517526139046),(1495,12987489696179013943328),(1496,13208337187767973437478),(1497,202317723688977),(1498,16175112368),(1499,614091105974070521880817033358),(1500,4746653365566915461945481910894726),(1501,1116994972370288697),(1502,70730646913613845308473515),(1503,8929264580850915565734),(1504,828762946549137542),(1505,828762948495360138),(1506,100617059156106),(1507,7505090787060779112545627602010162),(1508,71032878224385271357874344),(1509,66497856869815823421874316),(1510,47834058006560),(1511,1117024661197946937),(1512,8412526041763293757582),(1513,1116991675178483832),(1514,8671005660219421343883),(1515,684626314170916880),(1516,15705333939),(1517,1657386792460615727),(1518,75264524655623515695136942),(1519,1058442681200779430),(1520,1121499123901980807),(1521,9150675030637351862389),(1522,124806650757288),(1523,1026919682631073959),(1524,63779258589276),(1525,7859263338288086687922),(1526,1116992770998689846),(1528,9150666037728257966112),(1529,1080966725309087856),(1530,100617059311754),(1531,1859771),(1532,1441218405171912736),(1534,1040432681274720431),(1535,96768432914478),(1536,1396179110363332663),(1537,1121521114201645228),(1538,10537279627),(1539,6641602578040793268257),(1540,1053941280395296874),(1541,1026919682631098536),(1542,8486430115490425069607),(1543,5050926654774266365506549070626955),(1544,8486484121854260568154),(1546,8633913996085943459883),(1547,6862873409089941487648),(1548,8043483057952845250653),(1549,68915413320611903751454753),(1550,810742502202146832),(1551,1035926881885814886),(1552,9150620988537844391975),(1553,1085495067438088337),(1554,1441214007192444960),(1555,1396148323769171987),(1556,16711983320),(1557,12282323082),(1558,747786514375157185341655736334),(1559,932341341542989959),(1560,132502896590993),(1561,413),(1562,1824012830908153922),(1563,119860592615502),(1564,9187523502580377649304),(1565,2434178864865948503441732438204450),(1566,747805852612901954708832616486),(1567,15369740506),(1568,1837523629790265410),(1569,8486475169637500330190),(1570,6863017558368784269427),(1571,74962256293718159898493070),(1572,113812004118673),(1573,1914089222441812010),(1574,2292159898610926742703633380810786),(1575,932341891634380939),(1576,827016490278240978391219429393),(1577,1062963870932803631),(1578,120410483581067),(1579,114856808354507317928738876),(1580,12618090917005437362255),(1581,1121530463808970936),(1582,62129588420650),(1586,70730646931628243549544618),(1587,8597218666330316988586),(1588,4026925088),(1589,11878760480),(1591,3758489632),(1592,432),(1593,11878727712),(1594,321),(1595,4026990624),(1596,3959881760),(1597,63225878470681),(1598,113259361976353),(1599,32989308665882),(1600,517946946456313882),(1601,11843327642267988451354),(1603,62126366777376),(1604,1396172513092231215),(1605,119856431841313),(1606,9187564045425673085073),(1607,1396179110363324454),(1608,30789479956497),(1609,106394622693045905977901088),(1610,111230030895656834744254512),(1611,1121528812259319953),(1612,842269349196734606),(1613,1121530462130839705),(1614,977394930338185369),(1615,12618550336945597931607),(1616,1053939631262097546),(1617,62128313196576),(1618,1116992772810154000),(1619,96723215973965194959642656),(1620,995410430440046736),(1621,131951865233469),(1622,128652524994593),(1623,206716307021912),(1624,1121528813870317752),(1625,50032946708506),(1626,30226576909058900492615714),(1627,96722773211589328304013344),(1629,544997681010171936),(1630,128653061865505),(1632,1080983771161509969),(1633,99516071166090),(1635,1121529912375025817),(1636,108202698242195238399959087),(1637,1693419987324821559),(1638,13208332681419566997542),(1639,1080992567254687822),(1640,1117005969499996217),(1641,9150404814659709632569),(1642,119857237147681),(1643,66498779238544706291048588),(1644,616566986015761329823170355353),(1645,111829881506892948957519927),(1646,594245071879327059109264850984),(1647,128657491050589),(1648,1441214007192518703),(1650,108208048306936699987476518),(1651,1026919682966642856),(1652,1080966170586767418),(1653,9150639005135377129515),(1654,8855491099955487432747),(1655,131951596797985),(1656,11807033199947459985440),(1657,1117005967486820430),(1658,1116994972370542650),(1659,684626316318416912),(1660,120407060586638),(1661,136349911810141),(1662,113260167405646),(1663,131951865233501),(1664,515043206896254624415253381260),(1665,1035911484024758359),(1666,8117553800061904306330),(1667,1080959577744703520),(1668,1080949682677350433),(1669,75264672153005564112576664),(1670,8117553796212875042955),(1672,9150675063618673508408),(1673,123323420558928413895180320),(1674,851283145722814606),(1675,1040427732599685255),(1676,1080981568514555993),(1677,8486322008206566809616),(1678,1053959970750283865),(1679,113810192179339),(1680,963872585039945786),(1681,63228026224727),(1682,127005942538378),(1683,359),(1684,8634004010904221769771),(1685,22952984643),(1686,842273747645841542),(1687,74962256293718160435437736),(1688,614091105900292554434501009580),(1689,8855473083357954695207),(1690,481918149437284378),(1691,1117024663345430617),(1692,1117010367815032890),(1693,1117012562409136157),(1694,981868287690743863),(1695,131951865233441),(1696,12322934004626561294350),(1697,118209782309002),(1698,1360149213027319846),(1699,96723216235194864068059168),(1700,96217066496033),(1701,102264782405665),(1702,27808651491857247890653213),(1703,12483747926),(1704,8486322025807343861928),(1706,15052993573043099418649),(1707,63779258589244),(1708,120407060521102),(1709,11806956639300933353504),(1710,1121515066753458342),(1713,1855545174051389472),(1714,1657386792527724591),(1715,1585317101915709472),(1716,8855378505021028368525),(1717,8929061901823307538601),(1718,9187564045425672847533),(1719,297137347494716231541116469282),(1721,353),(1722,66526628208720),(1728,188029843734615),(1730,4026990640),(1731,381),(1733,1441214006319906845),(1735,136349106503713),(1736,702645112874147868),(1737,227055057428550),(1738,1121528812863561843),(1739,1040455772025577647),(1741,8855378519866314465441),(1742,517964540790104090),(1743,12765664862997775466522),(1744,977399330599723183),(1745,1085470326278955150),(1746,1121528813870227632),(1747,11807033183452638183479),(1748,12684034080),(1749,14026506272),(1750,62129386946608),(1751,927825094242844729),(1752,8560329705974331482318),(1753,347),(1754,371),(1755,63225878478903),(1756,235851083300934),(1757,7785513020),(1758,343),(1759,62126165450784),(1761,1085497266461343889),(1763,481917599413043247),(1764,14362001441),(1765,1040445325121503367),(1766,1585329197348937760),(1768,1585329197415661585),(1769,1585329197147611168),(1770,10470228001),(1771,8634112156672665083962),(1772,66526292607008),(1773,91277847448039477437923375),(1774,1932087675817869326),(1775,120406188081185),(1776,1058459725174530187),(1777,120407261945991),(1778,126454307012669),(1779,1666398390298886194),(1780,32438747398161),(1781,64684394222804394970570784),(1782,62128581468192),(1783,544997684231725112),(1784,100615784054812),(1785,4169360520860035047456),(1786,1116979029653635192),(1787,72540936247717693487439904),(1788,70730536107031019956355210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69461782fd047d 0x28420d2c1e30236 0x51c0d241e3811a 0x1c4a11dc11b1276) (w 0xd741b3408b8116 0x8ec320863f0116 0xc0008ad685fb 0x102c2ef8a2086bb)) (q (w 0x5540d243678abe 0xffc02680a10f4a 0x78c2978c4f06ce 0x22c04282fd06ba) (w 0x190431d863f0476 0x10241d08a62834b 0xddc4488443034a 0x313c17e835d06ce))) (q (q (w 0x164297808b010a 0x190431d863f113e 0x227a045c1e30476 0x190420d88c10dda) (w 0x18fc046888100c2 0x2c0a0d2c07b0f4a 0x30cc63f89f30ed2 0x212c5c9885883c7)) (q (w 0x181c5c2423b90ae 0x16e454842fd8886 0xb440ff435d89de 0x2f7a0ffc1bb04fa) (w 0x2d7c68643f384be 0x1a460643fb877e 0x2c7c43e44139a36 0xa2e14580588857)))) (q (q (q (w 0x162222c61300b1 0x14c402c448b8c06 0x134e2f58618895b 0x14ba274c5eb0c35) (w 0x17fc02c44ef8bd6 0x14be30080588a0f 0x117a298c5fb00b1 0x114c02c445f8bd6)) (q (w 0x11762f5845c88a7 0x190a230c5eb08c1 0x17ac14c45a18bd6 0x174e30880588533) (w 0x29422f3c5eb1431 0x2b7402c45ef8bd6 0x17fe2f58b7a8bf7 0x1daa2cac5eb0b29))) (q (q (w 0x131c02c46018bd6 0x180e2f58a44898f 0x162308c5eb13a9 0x17ac5f1461391c2) (w 0x186e2f58a9e8c33 0x71a310c5eb1a21 0x17ac5bc41c78bd6 0xe4e2f583928c6f)) (q (w 0x68a31cc5eb11e5 0x185402c41a38bd6 0xdae2f5836a8c2b 0xe0231dc5eb1ad5) (w 0x17ac58943818bd6 0x170e2e180588c87 0x23f2163c2c700b1 0x17ac143465d8bd6))))) (q (q (q (q (w 0x1b562f58bc6850f 0x162110c5eb0441 0x17ac21945c58b8a 0x11ee2f5847a8867) (w 0xa5a376c5eb1109 0xdbc02c42978bd6 0x17ae2f58bbe86df 0x1620dec1bd00b1)) (q (w 0x80c4884059998e 0x1b6439581750af6 0x35942ed83d9071e 0x21bc40989bf12b2) (w 0x21621ecc24d1162 0x77c6a2475b9232 0x1dae427889b1132 0x26ac07d84f10a21))) (q (q (w 0x18fc38b87f3132e 0x46c08f80e112b6 0x1844fe891a8a23 0x1d0c070895b0fe6) (w 0xe9c47386ef01c2 0x1e2e070895b0fe6 0x3843c586410ff5 0x1e2c31f87168f17)) (q (w 0x31da3c5c0db01c2 0x38c4b747a385aa 0x1a4a3dbc0db0f5b 0x26cc12085110c8a) (w 0x19c41a46458f16 0x301451e878d161e 0x20e419184eb0f9a 0xbe441987e91082)))) (q (q (q (w 0x26cc3208693028e 0x13bc070808115d2 0xc3c14a83f10c7e 0x2428880e30c8a) (w 0x9cc552878b03e2 0x62c322830f061a 0x1e2c0f88081047e 0x166418140678a22)) (q (w 0x144607f84f1063a 0x986130825d0015 0xc04081f515d1 0x191620785208b33) (w 0x1d7c4ad804b130d 0x62c360478b811a 0x1f1e1528c6e8f8b 0x2d0a3f0c27d1549))) (q (q (w 0xa441a4801808e 0x17ae0d385ea901f 0x207e3be85291895 0x167a416c87910f6) (w 0x1df439a80291822 0x2116253889e905f 0x20be0ea85b1105d 0x375c35883170cf5)) (q (w 0x1df43b487350b3e 0x16c441786411866 0x169c41685a703aa 0x2a9a33dc5b103aa) (w 0x13ac476482f8702 0x32f242dc6411132 0x20bc24f8adb0986 0x22642d8885b1182)))))) (q (q (q (q (q (w 0xd4c1a6867b0c82 0x20be2d3821313b2 0x230430282ef0c61 0x347466f84a71522) (w 0x20bc445877f093e 0x84c2a386411132 0x22d42d881d5105a 0x2262177c5a70cf6)) (q (w 0xd4c22e482f98b2 0x169c2e489d909c6 0x216e02380090426 0x84c0fd8173105e) (w 0x20be2d388e70dfa 0x34442083c70f81 0x31c435b882f01c6 0x19ec45a82ef10ae))) (q (q (w 0x169c0ea85b1105a 0x357469742ef8b52 0x8f424c899d0bba 0x69c4988d970346) (w 0x84c0fb804309de 0x350c2f543c78b4e 0x1acc119868a8933 0x21740cb88468bd7)) (q (w 0x293418b8dba832f 0x16362c685608cf7 0x65c303867b0221 0xf1c2f5858d0ad2) (w 0x16c42d085c710b6 0xbbc27785a903aa 0x4462d3821303ee 0x65e5d685dd0ac1)))) (q (q (q (w 0xf1e4258029109d 0x324a2d4c2cf18dd 0x4ec05f80ab028e 0x34040af40ab8272) (w 0x1904055814501a2 0x17744ce88e71286 0x26a42b087e50b06 0xbbc2778bdd0382)) (q (w 0x10c01e80470006 0xf9c2e481f10612 0x169c08885c713b2 0x19ee06780ab8426) (w 0x38c27782c90fc9 0xa5a416c4d30572 0x2a1446982e714ae 0x19ec061882c852f))) (q (q (w 0x241a9830b0612 0x2ac542899d052e 0x7c410985c713b2 0x13bc17780030222) (w 0x2a464940c38b4e 0x239c4a187cb0482 0xb3432080130316 0x2fc0a382b10056)) (q (w 0xa5c06181390276 0xf9c0558a85133a 0x17244ec85c7069a 0x444184830b03e2) (w 0xc023803d0086 0x169c277821303aa 0x2dc15c402b85de 0x31c184830b05e6))))) (q (q (q (q (w 0x12642f5835309a6 0x26742ee899502da 0x13bc0fc858d0b06 0x7ec4ec85c705de) (w 0xae10985a70056 0x1f4a054c3c710ad 0x2ae27889770052 0x1dcc3698a9b0675)) (q (w 0x20044a680ab0ca6 0x267415785c90562 0x11c02181f70386 0xac1f8821303f6) (w 0x2ae2d881d50b4e 0x30cc3b4892d0ca5 0x2ac42787d7063a 0x267415782b11002))) (q (q (w 0x17240fb85b10386 0x83c10985a703f6 0x278a055c02b07e2 0x6f44ce89b70516) (w 0x7dc0fd85471566 0x84c2d385c707e2 0x24a41208d308187 0x28c40cb4111909e)) (q (w 0x1cd42cf85270222 0x31c43be86c90d6e 0x16c444c88391866 0x84c2e381f703aa) (w 0x30c1f8820f0b4e 0x2102088c02b0156 0x1adc1618139901e 0x17745b8818b18e2)))) (q (q (q (w 0x171c0fb81d50b62 0x169c10983f103f6 0x44401580ab0186 0x2a649480a88157) (w 0x1b2405587330482 0xfc410781d50b62 0xac10985a70b8e 0xb5c09c40ab9866)) (q (w 0x30c2d381d50b62 0x44601580ab059e 0x30c08882d71071 0xac10780ab059e) (w 0x2304014889e8157 0x7542d880ab1102 0x2ae015820f0b4e 0x30e2e185330b89))) (q (q (w 0x9041678c750151 0x2674222868b18b6 0x27641f381f71282 0x83c10985c70156) (w 0x7542d3802b07e2 0x2be405441118b62 0x2eb436982410bba 0x16c408881b118e2)) (q (w 0x11140fd800303aa 0x7dc4a0899d0186 0x2ac4ec83e707e2 0xac10782130b8e) (w 0x2340fc402b8b4e 0x10a41f084490812 0xac10985a713b2 0x1f7447d87da8153))))))) (q (q (q (q (q (q (w 0x84c05485c68157 0xb5c48b40a98b4e 0x15ac55c411184fa 0x69c3b580128273) (w 0xf0c2eb41978316 0x108c62641c38bb2 0x1de0a9807683ef 0x212a0fcc8eb14b9)) (q (w 0x210a109c8591946 0x2e92145c7c318f6 0xa9452d4297980a 0x1f3427d899285df) (w 0x133a184c7cd029a 0x328c421430b869a 0x84627d82108787 0xbbe24f82ef108d))) (q (q (w 0xf1e4218d8b0f99 0x1f321f3c70b0a45 0x1eba24cc297029a 0x1e3224cc49902a6) (w 0xca224cc49902aa 0x83c41c44cf842a 0x20c424c8c7889e3 0x15a42bf841c8b07)) (q (w 0x1b2c4be864e883b 0x30cc39f85d68b4f 0x32d22e1c8410b66 0xbec17f45c7837e) (w 0x17260688dd485f7 0x7a2eec14d0f9d 0x110c3a0467b81a2 0x21746ed88ba8d17)))) (q (q (q (w 0x1dae69385528d97 0x200642e884d03f1 0x1f4a407c24b0459 0x7ac627482d93b6) (w 0x216e123870c905f 0x1482436c2411031 0x21ee19f86d11286 0x1ef243fc153014d)) (q (w 0x126464341498292 0x220e3208831102e 0x10a45ee89550525 0x138c089896e910b) (w 0x2214408849507f6 0xad4550863d09de 0xd4c27f83b30852 0x44e184883d069a))) (q (q (w 0x20f459184bd05dd 0x1c043208c14856b 0x20fc15a8af10742 0x88c089863d1082) (w 0xad63958b2c8227 0xf4c27988dd0ce9 0x2fb452e877b11e2 0x20ec2a58bdd108e)) (q (w 0x210c24f84991066 0x644089449589de 0x1264421863d092a 0x642089c223093e) (w 0x25ba0c8c49f0932 0x1e340c8807903a2 0x11cc1fd88f1084e 0x1394184883d06b2))))) (q (q (q (q (w 0x1e624c849f14ba 0x207c2ce81e10759 0x20c403c883f12be 0x21042d984d10c82) (w 0x1b9453e87310c7a 0xf4c2798423131a 0x127c24c88f114ba 0x1e6419883b07de)) (q (w 0x257c40f8aef0b39 0x1b942d98841107e 0x1d84544898d1086 0x20cc41d834f070a) (w 0x7462778841106a 0x286c4af808d0a15 0x44c40b89250afe 0x18f40e880791086))) (q (q (w 0x23c41e98191106a 0x29f4398877b0e42 0x2b6c41c8a5d09e6 0x257a03cc499093e) (w 0x20fc1b281b90c7a 0x1dec390883b0373 0x23c420a8419003e 0x16a20e8c49f0932)) (q (w 0x7445368c5b0482 0x18740c8835908fa 0x2b6c41c883d1646 0x1b6439584191086) (w 0x20cc41d8079082a 0x23c452e83d309e6 0x32d20e8c49f0932 0x90440b833d0bda)))) (q (q (q (w 0x1fa441d8a6d086a 0x30cc36484991066 0x1b6439581d10372 0x106c20a88430f1a) (w 0x13cc41c80790832 0x644419883b15b6 0x12644788a5d07a6 0x18743bd8721093e)) (q (w 0x2ddc3d78b23003e 0x11c45c24079907a 0xe341b04191887e 0x1f2418d82828373) (w 0x17d4311829d088e 0x2fb452d86a9170a 0x257c0c881b90db2 0x20cc3f4883b107e))) (q (q (w 0x12644788a5d07a6 0x1d3c39088dd093e 0x211c53e897d0ef6 0x32d416f41919082) (w 0x6fc36c872b165a 0x2fb452d8623071a 0x20cc3f4883b09e6 0x6e642383d3093e)) (q (w 0x20ec61a8bed0569 0x21020e8c8471066 0x2b6c41c863d0372 0x12644788a5d0a96) (w 0x1e43bd88dd093e 0x126424f8ada83c3 0x18f40c842839072 0x64603c828303c2)))))) (q (q (q (q (q (w 0x7a0f0c2970f19 0xbbc41e84bd0322 0x14a40dc407980f2 0xe341a586f3016a) (w 0x23c442388dd0c46 0x1d3c41983cb1076 0x2fb452e84f30ef6 0x122424c849f15b6)) (q (w 0x21020c8c0790526 0x2b6c41c81910c7a 0x20e20c8c499093e 0x127c24c8adb1106) (w 0x18f424a895e8373 0x126424f8adb1072 0x2db441f42838372 0x64430e8841092a))) (q (q (w 0x1cc43bd874f0e42 0x30d4395828314fa 0x20d420a834b0de6 0x20e440b81b90226) (w 0x13cc41d88f115b6 0xf2c24c849f14ba 0xfb20c8c83300f2 0x16c0c883b90b7e)) (q (w 0x44c41a841b0f1a 0x139420781b91086 0x2b6c52e88f11072 0x1e41848499093e) (w 0x344185405b902e 0x368441a41138526 0x1e3447883cd081e 0x1ebc24c849f02b2)))) (q (q (q (w 0x1e402d81130986 0x8ac3db41138612 0x16c18480e10226 0x55c1158ba28227) (w 0xd3418481130996 0x16e02d807906a6 0xafa03ccb9117a1 0xc1419981d516ca)) (q (w 0x25443bd86671426 0x23ba089c27d14fa 0x64649688270d02 0x6e624c83c31069) (w 0x348c44f82d914b5 0xa4e69187b88507 0x13ba14bc2ed0e3d 0x6a43a541f383e6))) (q (q (w 0x13ba003c005000e 0x554007429d921e 0xb662a1896a856b 0xd6216fc0871a2d) (w 0x3242177c4c91b4a 0x1bdc17a430985c6 0x2afc15983908617 0xd2e131825f1962)) (q (w 0xba41738c030019 0xe9c3f9400d85b2 0x46c4cb8d9f0e2e 0xcea1b0cdb301f6) (w 0x1b4c67843ad85ae 0x252c24980c70dfe 0x227c1ad837b0886 0x36f40e943b99396))))) (q (q (q (q (w 0x170a1e1c9cb06b6 0x24b463788251a7a 0xe846348cab0c82 0x9c42f480a31476) (w 0xee21e9c1470482 0x51c1e9857f0c82 0xd6c08d80c70d5a 0x1d0c1208569039a)) (q (w 0x8fc11e85610ace 0x13bc55e808d1202 0x1bf432081d2839b 0x31c15282c30d6a) (w 0x22e423808b1296 0x67c61c849f106d 0xee66dc88e683a7 0x156c1ad80c703a5))) (q (q (w 0x3274079863483a7 0x256c08f84e10d26 0xd6c2ad808b03a6 0x7340c584ef157a) (w 0xf8c2ef81b48117 0x27320dacb111366 0x151403c81b50c82 0x234277808b0abe)) (q (w 0x2404615408b8c7e 0x6d604681a71342 0x187406386410785 0x7c04580090c7e) (w 0x7cc55e41cd836a 0x156c49241d39b96 0x17c1b383b707fe 0x56c0ab84ef04e2)))) (q (q (q (w 0x2844270863f0d26 0x252c48089b3023e 0x18740e681d312b6 0x6d400f808d0116) (w 0x6460ab81908117 0x22c3f2863f09dd 0xa340b541b5810e 0x21c31f8361061a)) (q (w 0x69c00f82370102 0xb0c6918d3c839b 0x107424f816b018e 0x199c4df8adf0c62) (w 0x7c0c5877b0efa 0x74e15782b70c82 0x74c0d2892d151d 0x73418784ab0c82))) (q (q (w 0x69c11a82d917ce 0x20403d81b5033e 0x5ea0dac08b010e 0x5ea0e6c2a5018e) (w 0x31c0668145023e 0x361463482a5028e 0xc1c16f874283a7 0x74a0f9c11b023e)) (q (w 0x74e1878d150482 0x2f4c5e88a770f79 0x31ac11e42358c32 0xcbc0ab8235033e) (w 0x7cc0a2814703a6 0xb0c423419f861e 0x1dec46e86670c4a 0x134c1a78abb0ad2)))))))) (q (q (q (q (q (q (q (w 0x2dc17982b90c0a 0x7340b580c7051a 0x6a40c5863f09de 0x30cc38584cc816f) (w 0x13840a3815702b6 0x7c05b811f0d26 0x7360638cc2816f 0x73459b881b106d)) (q (w 0x7c431f84ef003e 0x296a05bc0b7047e 0x2aa45e982d706ea 0x18fc27780b7142a) (w 0x2de0da808b033e 0x13bc04583bb0fc9 0xa43258b26833f 0x20e469e82c28053))) (q (q (w 0x2ce40148b54839b 0x199c0e684431a46 0xa60c5801f0ef6 0x646014815b0321) (w 0x64417680f51961 0xd8432081450052 0x25ba014c01f0352 0xc34139828d058a)) (q (w 0x199c1b0802903aa 0x7c0d4818b0ef6 0x3d465882708053 0x1a4c27082ed02b6) (w 0x36520c8c9b3023e 0x23d20e9cb1d165e 0x824235838702ce 0x193c32884930bee)))) (q (q (q (w 0xf2c0e684431a46 0x199c0b58359018e 0x25f43bd874f0df6 0x181430b818b14fa) (w 0x31dc16781bb0c62 0x5140a3829b18d2 0x348c0e641f386c2 0x1dec333849f01ea)) (q (w 0xa61878028846b 0x7cc1a785850bdd 0x190437682350052 0x34ac0c88361028a) (w 0x2f440cf818b0352 0x1dec50686fb0e9e 0x22c16c801f09de 0xa60da80b70c7e))) (q (q (w 0xa40d3829d120d 0xa6009808b036a 0x22e08e81210fdd 0x225205bcd871469) (w 0x16cc40f411d9a46 0x67e60289608323 0x22cc2f7849f0239 0xd5c60f852905fa)) (q (w 0x6144c588950a8a 0x4761f88181030e 0x30720dac63f114d 0x5240a780d9033e) (w 0x6140c08351030e 0x5263de835706aa 0x79a0a7c2cf1b09 0xccc477419f8406))))) (q (q (q (q (w 0x17843f5840f151e 0x79e16785470a8a 0x9943bc81550f35 0x15142f08bb5081e) (w 0x7ce32088950a8e 0x1474218849f1885 0x17845da840f04d6 0x6140c085470a8a)) (q (w 0x117c619870b09d6 0x22541ab811d01ba 0x6d42a581f30c82 0x474644883c823b) (w 0x1dec33381f30026 0x1de40678076823b 0x228c49b85e1081e 0x151c2a28543023a))) (q (q (w 0x7cc32088950302 0x4764a2833e80ef 0x225427581e700ed 0xb3c3f540778c82) (w 0x1de03b83f083cf 0x9943cd81550541 0x1dc4298bb50482 0x1f64540889483e7)) (q (w 0x22cc30c82110a12 0x61c0c28181062e 0x80c0a789b88407 0x2b943ec414f862e) (w 0x2e641d381df0cd6 0x225461f88a709d6 0xc5c0a7820f040a 0x28c050809d10ee)))) (q (q (q (w 0x103c120826b0862 0x151c2a285e1176a 0x60403b88530652 0x7cc0098187030a) (w 0x54c06887bc80ef 0x2dfc1d681e6813b 0xc5c071883d013a 0x2864298c330d92)) (q (w 0x16cc1538a7f1881 0x95c43287fd0a72 0x229a0a7c0771156 0x13ac44a814f0c7a) (w 0x22ac4298ded1702 0x3ec4e3414f80ee 0x33e444a84eb03c6 0x1ef40a3831700f6))) (q (q (w 0x30740a687d902a6 0x1b2439f814f02aa 0x60460f88531866 0x20820a7c187030a) (w 0xb3c4dc87eb0c32 0x262c0a7801319c2 0x30cc36487590142 0xc5c03b88ab183e)) (q (w 0x214c0c281870302 0x321c06781488143 0x1dc4558013126e 0x158401388530302) (w 0x2842a185450abe 0xb3c3178cd2804f 0x152463886b7057e 0x62c0c381850302)))))) (q (q (q (q (q (w 0x20f42a185450ac2 0x9c498883d04fa 0x28442985450a86 0x13ac1078894804f) (w 0xc5c03b88ab016e 0x229a050c02710a6 0x9e01380a1040a 0x39407740a180ce)) (q (w 0x18cc5ab88b319a6 0x29744f3849f10ee 0xb3c2a285490a86 0x6140c381811b7e) (w 0x4c619870b013a 0x39603b88ab0142 0x35942eb84230b8d 0x21943fe85390c96))) (q (q (w 0x2746df8581049a 0x2840098c330e7e 0x27607280771156 0x9c27586411129) (w 0x127c61483748143 0x1dc45588771656 0x6040c38185013a 0x2dc0da409d8142)) (q (w 0x1dc45587d90646 0x23ba072c0a1004e 0x31243cd8155084e 0x9c050809d01ca) (w 0x1182013c0771156 0x176203bc3f10c82 0x36fc42c409d881e 0x3961678dbe8143)))) (q (q (q (w 0x3be01f80490269 0x5cc1ad843b0771 0x4d624d80bd00ee 0x4c61986c9194d) (w 0xd4c23a805c8293 0x53e5b3852080bb 0x27e20c0c6f5047d 0x1fbc294877b04fa)) (q (w 0x6164b787170db6 0x83a0c3c35b0771 0x1dc0b941b588ba 0x2ef20f1c0e3017a) (w 0x261c11e882f034e 0x6d422d41e7811a 0xd4c6cd873c836b 0x5140f381b5069e))) (q (q (w 0x1d0c3c080770082 0x38c06f80bd011a 0x38c2078b8e83e7 0x80e0678c051baa) (w 0x6d211ac96d07cd 0x38c05e82031386 0x12a40a988f08407 0x103c10181e314aa)) (q (w 0x148c4bd848c8407 0x10ec0c3840a851b 0x80e101808303c6 0x1b7c0a980e51781) (w 0x7cc009820314aa 0xb320f9c0df017a 0x5646f84203859e 0x904007812b015a))))) (q (q (q (q (w 0xcfc59f82f501da 0x1b4c33e870b0a3e 0x100c24686ff12da 0x33c21d835b072e) (w 0x12a44ad801302ee 0x2e2c101815303c6 0x2f406f896714aa 0x182404d800e81db)) (q (w 0x80c4ad801301da 0x37c4b38a551716 0xc2c246409b817a 0x101403e835b001e) (w 0x4c21d809b0812 0x54c0f184a912b6 0x259c52a8b8b0406 0xbd204dc0bd01be))) (q (q (w 0x148c00787150da6 0x80c04d840f0862 0x2e2c00984a902a6 0x2f44ad896714aa) (w 0x26e0f981e301be 0x2442078deb0a45 0x14545b940ed82aa 0x2ebc54b8b371a42)) (q (w 0x116c1ad834f091a 0x250c0768c550816 0x10ec36486d112da 0x4ae0aa80770106) (w 0x51401f8479124d 0x28e4204845b1046 0x3b214dc08318aa 0xcf4187829b1ae6)))) (q (q (q (w 0x2440aa824b0256 0x2b1c291409180ee 0x103c21880e917ae 0x17a45b340ed8876) (w 0x25b4385851f125a 0x2a5c55f8a2d091a 0xd6c1a78477028e 0x102c571845b028a)) (q (w 0x10ec0768c551472 0x78c07180cf017a 0x3b604d808303e6 0x14cc00084610b89) (w 0x104206899f077e 0xa3455f8b368083 0x177c020835b0706 0x11cc23b873d081e))) (q (q (w 0x79c5e881b5069e 0x4c3c08ab31446 0x33c21d81550122 0x20c0f981e301be) (w 0x2f4071809b00ee 0x8d2020c02701da 0x2cdc4f4848f081e 0x2f421d801f01ce)) (q (w 0x4ec41440778082 0x148418788e309da 0x1b24385833b0a46 0xf24024803f1866) (w 0x10a423c8475089e 0x246013840f1592 0x4c0228c91001d 0x26e588840b0c12))))))) (q (q (q (q (q (q (w 0x126c07080bd0122 0x24b4477409180ee 0xfc157813b01db 0x29641e482f10092) (w 0x11dc23a844f0d4a 0x103c564842908f2 0x38424b849b0136 0x9c0488041017a)) (q (w 0x26e26e83c88123 0x1384044802507ba 0x2f4048812b81ce 0x2f409540918082) (w 0xb543d5412b8082 0x126c3188c0f12de 0xa9409580e1092e 0x10405e8091059e))) (q (q (w 0x4ae23082048123 0x2440f1c3bd017a 0x79c53183ea83cf 0x10ec04883bd0782) (w 0x9dc00940918742 0xe7c4ad896f0db6 0x10405e86df0e1e 0x7320f3c49701c2)) (q (w 0x1efa0e6c43b14c6 0x7340ca8d3312d2 0x7345318838839b 0x1b243bd86670876) (w 0x2ba400941cd9866 0x38402081cd03e7 0x1a4a0e6c1e70106 0x2a8c1cd878b1b36)))) (q (q (q (w 0x13bc283423596ae 0x2f40e68379046a 0x79c24b80e10082 0xf0402483b70096) (w 0x2441d081e7077e 0x79e01389c0839b 0x1040e684e10135 0xd4c1d9845a8137)) (q (w 0x11dc5248076846b 0x118422d8597069e 0x8d404d83bd03ce 0x39c0118089004a) (w 0x10405e8091039a 0x1f342768dd080ef 0x246421878d1072 0x26e03b80d103c5))) (q (q (w 0x20540e6c92d1b55 0x55c21d83b906b6 0x20c020801f028a 0x34411a83c90092) (w 0x78e04d80bd00ee 0x1fbc48e824b001d 0x514320806100fa 0x1fd20f3c95b0026)) (q (w 0x1fbc0ad800f0496 0x137c009864103ce 0x256c38b8c710d46 0x3340f183bf0136) (w 0x79a11ac077017a 0x1a8c11a870902ae 0xefc26f871718e2 0x1dc066809b03c6))))) (q (q (q (q (w 0x744d44077817a 0x10ec0c38041081a 0x26e020801f09de 0x2fac511856319a5) (w 0x270c31886d30676 0x3cc37f894d0656 0x1d0c2498cf902b6 0x2af451d835b01ce)) (q (w 0x26c046840d1276 0x7c22e85e708e6 0x18f427780770876 0x104320820f0532) (w 0x293c551409b817a 0x10404d80e10936 0x18f410784ef00ee 0x126c249801e8137))) (q (q (w 0x6120f1c43b06b6 0x78c206801d0106 0x10ec04d88e70dfa 0x190403b8041017a) (w 0x103204dc63d041e 0x26e04d814300ee 0xd6c24d83b9003d 0x26e020843b0136)) (q (w 0x1de20c2c1570455 0x1fec20281e7881e 0x1dc09a80bd0136 0x1dc09a8a948137) (w 0x8d4520809a846b 0x17203bc13500ee 0x54460d845d08f2 0x1dc0a3807d0286)))) (q (q (q (w 0x2f40bd817702f2 0x1f843f7405d804e 0x4340688c068137 0x26c320814508c2) (w 0x5dc0bc814700ba 0x1dc24c819502f6 0x2f44ad80130082 0x137c26d87fa80bb)) (q (w 0x3ec0a1840d0742 0x1c5a04dc0bd0876 0x51403089e5040a 0x1c1c35181e30136) (w 0x1fbc4738c710dfa 0x12640ca814707e2 0x256c009804100ee 0x26a202ec05d017a))) (q (q (w 0x2a8c00f843b030e 0x5c44ad805d0db6 0x4aa02ec041017a 0x26e1e480bd01c2) (w 0xf7404d84df0289 0x1740448025081a 0x3ba02ec077028e 0x10bc081809708f2)) (q (w 0x102c1ee80e91baa 0x104270849b081a 0x1740418077028e 0x51c1f14097804e) (w 0x7c02e843b030e 0x10403b809701a2 0x1c5c0ca88fa8083 0x122a02ec96f0db6)))))) (q (q (q (q (q (w 0x2da203bc2050a66 0x25e3e58c710826 0xa4c14184991391 0x2f601383588137) (w 0x17fa005c0270015 0x9c59140ef804e 0x4ae01388ce8207 0x2dda09ac02716bd)) (q (w 0x9c3374143804e 0x78e0138ac882a3 0x302a11ac0270e49 0x9c66c4277804e) (w 0xa360138b3c8507 0x2a4a149c0270d1d 0x9c255429b804e 0xabe0138ce6853b))) (q (q (w 0x67215bc0271219 0x9c404419d804e 0xb660138b34857f 0x11ea179c0270859) (w 0x9c1c84307804e 0xca60138bb68617 0xfea0dec0270379 0x9c130432f804e)) (q (w 0x1e6013807884c3 0xbba003c027000d 0x9c1a542ef804e 0x31a42388c3a804f) (w 0xd2e6ab80b718ee 0x2b121a7c2e717c1 0x4a1a8c345068e 0x21241a383431636)))) (q (q (q (w 0xd5e0208ad286ab 0xff21acc0db0f15 0x28a437781d513ee 0xd1c1a1834111ce) (w 0x2b8456a886e86c3 0x10e420780950b62 0x1bbc39883fd1196 0xd0c1a088e714fa)) (q (w 0x90413287910b26 0x87c437409586c2 0x8a420785b115aa 0x1cc41fe88cb0872) (w 0x29f451486ef0d6e 0xd0c1a088e718e2 0x2540098593068e 0x40c1ab409590be))) (q (q (w 0xa2114ca27043f 0x254244808d1b46 0x18a21b0c22307e2 0x21bc16b83510eee) (w 0x2d5c2ac849f0ad2 0x2541b0886106ae 0xd462c983f109de 0x127c55f84a710dd)) (q (w 0x18142fe8861091a 0xd444738b850dfa 0xd1c1a083f109de 0x2542c982bb068a) (w 0x6a4583886286a3 0xd0c07d8b8d09b6 0x1e243e841a9868a 0x32c4437815705ae))))) (q (q (q (q (w 0x51c4248c9d01e6 0xd8604a83551276 0x1ecc4f682d51461 0x1c140d4836109c2) (w 0x1bfc37c86d30d6e 0x164c15d808d14f2 0x122404a835106aa 0x2e6c4ba87b28353)) (q (w 0x9942ef80d101d2 0x3841ac8b110482 0xd540d4886106ee 0x2e0204ac09506a2) (w 0x6a618b8b7f03fe 0xd461a283470e89 0x21a21aac63f1091 0xd421acc095040a))) (q (q (w 0xd541ac83519b6a 0x123204ac09510d2 0xd4442443559b7a 0x34aa1a8c2050c7e) (w 0x1c842a885691266 0xb5443787b30ef6 0x219c1a3834105ae 0x16721acc2cf012a)) (q (w 0x1cd42a888cb169a 0x1dec3be87211292 0x219c1a383430682 0xd861a88869012a) (w 0x1bec1ac8155067d 0x178c1208c710da6 0x15a42f084310f22 0xd043bd87210aa2)))) (q (q (q (w 0x1df439a859d0b62 0x219c1a88869068e 0xd8442f8343012a 0x1df439a8a6a812b) (w 0xd86100869686b3 0xd0c1a8835910d1 0x25604a886b068e 0xd061a2834106a9)) (q (w 0x20ca1a1c49f08b1 0x21821a2c09501c6 0x1eca1a0c3450682 0x20cc1a084a9019e) (w 0x2561a28861012a 0x9da1a0c159138d 0x2a0a0d0c34f0342 0x245c69183458c0a))) (q (q (w 0x185c05e43478e82 0xd4625b8a5c869f 0x132a1aac17d1791 0x109c5eb43598ba6) (w 0x1c2c56d8baf1a32 0x27d43d843679866 0x1c543698369067e 0x4746e8436981e2)) (q (w 0xa7c332411d82aa 0x245c63b85ed0486 0x54c16a832d09ce 0x2fe442c4375812a) (w 0x351a1bcc843118a 0x36fa1c8cc330d92 0x242a1cbc87d19a2 0x934423883f0832))))))))) (q (q (q (q (q (q (q (q (w 0x279c23583d88737 0x32ec1698bf10832 0x1df46df82a30736 0xe5c1c888e71286) (w 0x1b403586568737 0x2f3c161406b812a 0x199c1cd88431a66 0x17b4332439b8ef6)) (q (w 0x22a41d9c09509ce 0xef667787c31016 0xaa442c868b07e1 0xc841de8311053e) (w 0x19c009429f911a 0x5a466688028553 0x340c44443bd82c6 0x2e7c20d8bd68787))) (q (q (w 0x376444043c9971e 0x29b44ef85ee87a7 0xf8e254852287b3 0xf9e27d831d15fd) (w 0xe62144c2891889 0x1034202849d00ea 0xe661bb874880eb 0x2c21f6c75b18ed)) (q (w 0x19b419e833b0376 0x1cb42bc40b18da6 0xff668c882a87f7 0xa2a1ffcbcf0c41) (w 0x190442c80c701b2 0x342428f428b841e 0x104e68c8403922a 0xa2c44d8cef15b5)))) (q (q (q (w 0xa2e06380db1a32 0x1982216c0950945 0x254331442f812a 0x10fe04a86d88873) (w 0x1b8222dc0951319 0x25432b445d812a 0x118604a865a88bf 0x1b8a238c0950eb9)) (q (w 0x25458b4473812a 0x11de04a869e88eb 0x310223cc0951869 0x25451f447b812a) (w 0x122e04a8b0c88fb 0x1192080c0950201 0x2546aa4465812a 0x125604a86d6891b))) (q (q (w 0x191a24bc0950971 0x2540fb44a3812a 0x4b604a812c83ef 0xf6a255c0951a25) (w 0x25465a43db812a 0x25604a83348973 0x210c0098d330d81 0x12f65178012866b)) (q (w 0xf8a0d9c1c10365 0x103c0a287c3028e 0x31540908083019e 0x7064468c330e16) (w 0xc0a3808b1305 0x1336020832e8993 0x269c3e7808311a2 0x13241df80130496))))) (q (q (q (q (w 0x2dc42ef84088993 0x13460d380851262 0x13441ea84c90f1d 0x13261df820f09de) (w 0x134e1ea8ddf1bd1 0x77c2698061101d 0x134463886a30026 0xbac65844d3877e)) (q (w 0x127c2538d1d1182 0x91436889430a46 0x1d7c656840f02e6 0xf5426980830812) (w 0x83c27784d10026 0x11e2175c4c9077e 0x23bc4788a9d094a 0x248c2078ddf067a))) (q (q (w 0x9e4041840d0812 0xc5c61986950d92 0xbac3c387990f3e 0x1344009854b07aa) (w 0x13241df820f09de 0x20c32c42eb8c82 0x353c1df80030912 0xbae31e864105d6)) (q (w 0x9c2264c0831535 0x16040e044d18c76 0x253426483bf0ebe 0x48404182eb0026) (w 0xefc00186588383 0x70426dc0e309a7 0x31ac5b841c18106 0x20c0e084db034e)))) (q (q (q (w 0x7064a681210992 0xcbc1a6837100e9 0x134a03ac041077e 0x157a03ac0750106) (w 0xdcc3b084051442 0x18f427781a3099a 0x70403a820f077e 0x6c203ac64105d6)) (q (w 0x11c57441c182fa 0x2141df875f0006 0xb3c43d42eb80ea 0x139424084830572) (w 0x9dc19784e30656 0x78c1318ddf089e 0x102420788d107aa 0x2b5c10780090532))) (q (q (w 0x1d41758ae903d6 0x21400183bf0ebe 0x28c0a242998482 0xefc20486cf0573) (w 0x104271432b810a 0xbac14c832b065f 0x51c4774299877e 0x270c27180a509ca)) (q (w 0xf4204840f089e 0x2ea439981b1038a 0x2ba40f58acd16e2 0xbac31e82990006) (w 0x1d404283bf0ebe 0x2f41f2832e814b 0x102446882eb014a 0x1e32052c085077e)))))) (q (q (q (q (q (w 0x210c42088310cd2 0x1b3c0da84e2838b 0x6d620480091386 0x48405283bf010a) (w 0x2dc45d487328533 0x1634266805e85d7 0x1d456682eb0bbe 0x102431e820f09de)) (q (w 0xc46880a50cb2 0x2141df812107aa 0x17c12f882e80bf 0x7ac10b804c80bf) (w 0x1345088d688657 0x3412026c0850656 0xae4138412b8256 0x8cc2b08c470b0e))) (q (q (w 0x1964204832b009a 0x83c27780a50006 0x214090863d077e 0x56c349404d80be) (w 0x31dc1678635054a 0x4ac54d8c05129a 0x2ea43208409056e 0x1345b88acd00ea)) (q (w 0xa6404283bf0242 0xefc0da404d80be 0x37443c6405f8912 0x1b2c50540a59086) (w 0x7140a88ae10c06 0x103c4e1864109c6 0x1a8c46884090d9e 0x1d7c1078c710da6)))) (q (q (q (w 0x1d41df805f003e 0x4c519863d1bbe 0x32c40a4405f809a 0x57c06880f309a6) (w 0x377c0268075028a 0x253420481e30256 0x17c32088d1026a 0x2fe4460404d877e)) (q (w 0xcba02fc84110ae 0x1022026c3bf009a 0x51c27184e51b56 0x1341df8b870082) (w 0x23ec3ce404d8106 0x13203ac79f1a36 0x1a4116404d8242 0x69c59d41218496))) (q (q (w 0x4d66938ab88257 0xb5c31385f10581 0x47c085894c8293 0x15fc01383d88217) (w 0x6d61d5872282a3 0x8ce17f80350601 0x256a14ccc830679 0x1ab44ad42b98046)) (q (w 0xbfa195cd1f019a 0x199c3368c010666 0xcbe13e877b18e2 0x7060fd81c113d9) (w 0xdce19183db18d1 0xf561b28ddd11cd 0x35ba1ecc9d71085 0x374c15183db871e))))) (q (q (q (q (w 0x1b24385833d067e 0x10162a785f487cb 0x113e32689350a41 0x24e2bf836b0125) (w 0x217467a85750f61 0x120654c862486d7 0xf92241cd3d1071 0x82e2ed85d90416)) (q (w 0x103c2d884eb089d 0x18140e4804f1032 0x286c55f8cb11872 0x267c009444f9086) (w 0x133623c81748993 0x4a269c1550f39 0x72415744db93da 0xe7a26ec23d047e))) (q (q (w 0x253464044df82a6 0x139e24f835689c7 0x137e2e48c0509bd 0x137e26f80d101d1) (w 0x36da27fcc310025 0x4a283cc810666 0x994009450b80fe 0x2fc19281328a73)) (q (w 0x4c1ba87fa817f 0x36c0b086c700ce 0x38c4b780d1087a 0x36c3208c490fe6) (w 0x1b02033cc0501c2 0x1b6c1cf819505aa 0xc5c3d1839e8267 0x25bc06d87ef09be)))) (q (q (q (w 0x38c07080db180a 0x301438b406780ce 0xbfa192c0cd018e 0x197c3ff81d7057a) (w 0xb44199849500d6 0xe7e351833705a6 0x32b40a683250fb9 0x2adc06a4325997a)) (q (w 0xd6c672443d91e2 0x104161849d059e 0x150e5018a62892b 0x5600a801711f5) (w 0x5e01a80371451 0x4a01ac25f0025 0x1bac00941e983d2 0x151618b87a284bf))) (q (q (w 0x20fa2a3c4c1113d 0x152641a88390efe 0x66a22ac31708a9 0xc4c19e454f8626) (w 0x23dc3248c768ab3 0x19e22adc2e314ba 0x157e537896d081e 0x199c37d8149091d)) (q (w 0xc5c6ad414991ba 0x15d646b884e8ac7 0x15e662d8d0b1961 0x29b22c6cb330615) (w 0x15a2cbc40f0482 0x15e3bd86fb1a46 0x4a2cecacb0025 0xcc40ff45c39282))))))) (q (q (q (q (q (q (w 0x1bec0a4854683ff 0x151e0d18d2e8293 0x2b6a2c7c57f0b1d 0x22da2e3c84f1a72) (w 0x10ca2e4c8791946 0xf6653e874d07b2 0x254461986c90351 0x10ce64381a994fa)) (q (w 0x84a2f1c9790371 0x23a41dc45e79a72 0x17de18b834a8be3 0x210a2fecb271101) (w 0x20c43e688410e22 0x17dc42145ff906a 0x20ec3f488311082 0x279c47288808c07))) (q (q (w 0x186612180b08c2f 0xc5c15081df18e2 0x8c44d2822e8c43 0x18ce65788b08c53) (w 0x6f4167894d18ed 0x120619084808c77 0x227c3dc88e3031d 0x139e2738172831f)) (q (w 0x212c4408bf91069 0x21745268a5a8c8f 0x35e06b8cf28caf 0x268232dc16b16a1) (w 0x3c2042c0850dea 0x2140b846619a72 0x2792042c92b1b2e 0x159c205818b00c2)))) (q (q (q (w 0x2e0436686228cc7 0x17942f082410ad2 0x29cc31145e18c0e 0x1dbc36988dd1702) (w 0x17842d8864f0ee6 0x2122f0c607062e 0x2482042c37701ba 0x34e2334c259084e)) (q (w 0x5ca335c49f06ae 0x19be24f84a706ae 0x19d642e8a4d1019 0xf942ed467d8cd6) (w 0x2d241fb43e58832 0xe661cc835687ef 0x1a3e29e853f0bad 0x203233ec67d10b1))) (q (q (w 0x13dc290469792f2 0x1234255469f8822 0xb6e34f82db0cca 0x1d64259831f0901) (w 0x1fb4619865718ee 0x120642e8607149a 0x1ed21f2c73f07c9 0xb8c1448bc101a6)) (q (w 0x35c0b940d3859e 0x1ca06bc881094e 0x34c62286390306 0x69c06b880d059e) (w 0x4a069c88110fa 0x15641f240d78a8e 0x185c46243e58d92 0x12c4f6448d91ca))))) (q (q (q (q (w 0x120457045479342 0x14fc3a344819062 0x12bc25545598a7a 0x185e34f850d08ba) (w 0x7460e8838d0c45 0xa260d382891781 0xc6e239831b0cc9 0x2c612181df0161)) (q (w 0x11ce0b18d451015 0x1862194c3290025 0x33b430cc2a1062e 0x188e63888591152) (w 0xd2203fc07f05b1 0x155a16ccbcf05ae 0xc546a64227844e 0x30409d455789da))) (q (q (w 0x47612c811c8183 0xb020c0c1810025 0x199c41f827d05ae 0xec41b642c18ef6) (w 0x376447784630966 0xfbc20782b711e2 0x12bc259848a856f 0x1da4275877915b6)) (q (w 0x18f4427436d9866 0x76c2db859e8917 0x12ce53f847a895f 0x76e0ed82090b3d) (w 0x8262d885a70675 0x102a11fc23f0025 0x24ac009459f83c6 0x150429f864e8b4f)))) (q (q (q (w 0xf561d383d48b6f 0x40c0a889cf1961 0x8645368ad50b7e 0x32c401389ce8b7f) (w 0x36c43158b2f14da 0xbb4317462b8afe 0x95c19f462f888a 0x1a963bc884e8ccf)) (q (w 0x199a354cce91095 0x15a41d2466785a6 0xc5c4848d5716fe 0x1ad605485e4874b) (w 0x3be18384bf01dd 0x2dfc12082cf0125 0x15a409a46cb9702 0x12fe25f8d94826b))) (q (q (w 0x1da4364834314b9 0xba431c46cd9866 0x181410488188c73 0x2afc0138317059e) (w 0x6a2104c05b1962 0x18144bf46d1914a 0x1cfc1058c688daf 0x10ec584420b9866)) (q (w 0x201a36ccaa71492 0x1b860b2816918ba 0xb1a259c2a70965 0x15fc13284350c26) (w 0x148c0788cc084cb 0x184e0b8865a886b 0x152c1ab84bb0e71 0x196e2e98ace8977)))))) (q (q (q (q (q (w 0x31721e7c3cf08cd 0x257c4208843182a 0x10345768ae888cf 0x107e20f84708dc7) (w 0x21544278c591095 0x1bc230867288e3 0x213c3358ada80df 0x297447284e688c3)) (q (w 0x2e32273c8e71286 0x24ec04686ad0572 0x103c56c8a7a8573 0xdb2335c84f0d4a) (w 0x110c531436d8c0e 0x346c4cc8d328ce7 0x1986330884e8dcb 0x24ec63280470571))) (q (q (w 0x1e3c4cc8858808f 0x16644ad46eb909e 0x15645b146ad8d5a 0x128420c89e706ca) (w 0x33d410946f3894a 0x1be635486a48def 0x1bee47386fd08e1 0x10d237fc0cd0e25)) (q (w 0x1c062468a01094e 0x18b631685691211 0x18145c283f70169 0xe1422d86f10c5a) (w 0x127c23583b10db2 0x375c10986a913ce 0x250c377885110b2 0x1cc43bd874f11ce)))) (q (q (q (w 0x17c205ac48914fa 0x12945a583ab002a 0xd944668d4113ce 0x214442a88590426) (w 0xef447389430dde 0x1bfa00ac77b0e42 0x30dc47242138b32 0x2e1c36f43859102)) (q (w 0xeae4138419019a 0x1aa466085110fbd 0x1c1c49688ef13ce 0x31c433688e71286) (w 0x1e5a1fbcc330ed2 0x1d9c44d445b8ece 0x1bac13e845b084e 0x23bc4a1866d0f0a))) (q (q (w 0x116e49688e718e2 0x17c624f835711a9 0x268a25dc6010975 0x28ec009462d89f6) (w 0x1f3c21384168db3 0x17e2378c8590f1e 0x1dc454546ff8a56 0x30cc3b484fb063a)) (q (w 0x1f3c67a8a8a863b 0x212c67a83cc8e0b 0x105a1e6c7b10f1e 0x1e3c3e7884b0836) (w 0x17c62f88b368e1f 0x181c46f84050c49 0x49449d440584fa 0x5c459241258d5a))))) (q (q (q (q (w 0x1c6421684c08d5b 0x181c17e835d0a56 0x1bf442c885d109e 0x88c0d642fd91ce) (w 0x7d60fa8012835b 0x4a0f6c1ed0025 0x8e40094087810e 0x8f611e80128473)) (q (w 0x9aa131c2630025 0x7c4009426b8446 0x69e0d3801283e3 0x4a040c0810025) (w 0x8dc009407b80f6 0x2360468012846f 0x4a12ec25d0025 0x88c0d741eb83d6))) (q (q (w 0xd7639e8012835f 0x4a216ca4f0025 0x292c0094711941e 0x1c8e11189368e33) (w 0x4a392c8db0025 0x272c009471d8e3a 0x1cce3a180128e5b 0x26a239ccb4f0025)) (q (w 0x88c551473d8446 0x1c9e39380128e83 0x4a3a1c74b0025 0x2dc40094235846a) (w 0x1d1e5e180128e8b 0xf423a4cbc50025 0x26ec00943d18446 0x1d3658880128e97)))) (q (q (q (w 0x4a3adc9b30025 0xb84009475d9342 0x1d9e498801285c3 0x4a3b7c223155d) (w 0x326400947719632 0x18de11186368ee7 0x4a349c6930025 0x2acc009477797ea)) (q (w 0x1e161118bdc8eff 0x4a3c3ca0d0025 0xa34009437d86fa 0x1e2e6338012851b) (w 0x4a3c8c9c70025 0xa7400947999446 0x1e6e49d8012853b 0x32823d9cd510025))) (q (q (w 0x262400947b78446 0x1f264d880128f7b 0x4a3e8cc4f0025 0x2ff4009419d833a) (w 0x1e063c080128fb3 0x6ca3f0c2231a0d 0x1cc00941b38446 0x1fae11188c880e7)) (q (w 0x4a3facc650025 0x11bc00947fd920e 0x201e6fc801288df 0x4a404cad70025) (w 0x694009422b8456 0x15362a68012834b 0x4a0dec1bd0025 0xfcc0094117822e)))))))) (q (q (q (q (q (q (q (w 0x87610e801287e7 0x4a406c94b0025 0x44c0094185830a 0x1e603c80128227) (w 0x4a013c0270025 0x984009480f957a 0x2046417801284c3 0x4a40bcde10025)) (q (w 0x166400945eb8bd6 0x1e00380128b33 0x4a16fc2df0025 0x3524009481b92b6) (w 0x208e5c680129043 0x4a2dac5b50025 0xd04009435586aa 0x134626880128683))) (q (q (w 0x4a111c2230669 0x54400942eb85d6 0x4ae095801282a3 0x4a19ac58f0025) (w 0x70400944dd89ba 0xcae19580128383 0x4a2c6c58d0025 0x18e4009458f8c76)) (q (w 0x84e10980128c73 0x4a2a3c5470025 0xae400942898512 0x18ee33880128573) (w 0x4a338c6e30025 0x11c009426584ca 0x2160428012808f 0x4a069c0d30025)))) (q (q (q (w 0x19ac00942098412 0x1fe03f80128cd7 0x3722009c1250025 0x162405e412589be) (w 0x2b400d82488b13 0x2b60418bd48037 0xae2124c443068d 0x12b2023c047009a)) (q (w 0x7a1a3c52719b6 0x12b624f84a906ae 0x1d2a080c10102e9 0x1b8e364833f0482) (w 0x1d2e42a8def10b1 0x237c637818b0979 0xcaa25ecc710d6e 0x12f44f7832b82ae))) (q (q (w 0x1ec3d2482b811a 0x20be63784bd04b2 0x7c419c0d119e9 0x216442a874b103a) (w 0x1d2e15d8a4d10ba 0x20f606d80e11035 0x1cca371cc330dc5 0x33406388499042)) (q (w 0x217e0a980a710a7 0x1d2a430c30f18d1 0x812431c2d718f2 0xb5c09284a70c36) (w 0x10cc102461b90c6 0x218e46288b10b26 0x1c4c0ee801108bd 0x31c6138d450ffe))))) (q (q (q (q (w 0x2b4195819519c2 0x219645d88b11026 0x6546708c27073d 0x219444080c70426) (w 0x218c26f814d0fc6 0x1a8c35b866d1b4e 0x30cc63883170d92 0x204c45888c51176)) (q (w 0x84e15d861b10ba 0x1adc30dca310479 0xb5c5708c710482 0x19c3304863811a) (w 0x10c4385894d143a 0x1e3c4f08c3318ee 0x218c63c83ef1922 0x34e2431c2d70426))) (q (q (w 0x15cc3c780d500ce 0x253430b814104aa 0x2b846198c770e16 0x1fb442888551096) (w 0xb5c63c414185ae 0x506431814104ab 0x1b022b9c59910bd 0xb5c42a8863832a)) (q (w 0x219e16b886290cb 0xe2654c83890921 0x183412188671006 0x35447b8d850dfa) (w 0xc5c16b84a711ce 0x4942e6886501ab 0xaec10981410ae6 0x164c0d482048283)))) (q (q (q (w 0xaec42e85731162 0x109426645738282 0xa844788a5d04a2 0x1e9403d8cf890cf) (w 0x2b6c43387e3113e 0x219e45888131516 0x1ca42be8c8f0a59 0x1ffc12186910d12)) (q (w 0x31dc15082d305a2 0x1a8c18b88b11026 0x1dec3908c710d6e 0x1bc00887128a5b) (w 0x22040ee80ad018e 0xcdc1cf89730f96 0x137c0aa8c270d82 0x1adc3368da70a5a))) (q (q (w 0x30846198c710d92 0x22c445d83170ae6 0x17340a0885d1026 0x462c982bb0426) (w 0x186a037c0cd0dbd 0x31c435b8c6f0482 0x84e0ff83e48283 0xd821cfc1950589)) (q (w 0x21544b989110062 0x14ec2fa40318fda 0x6543b543618a82 0x96403d878e8a5b) (w 0xc20a0cc6f0282 0x9342c0866705a2 0x1b2442888590142 0xc663886a31866)))))) (q (q (q (q (q (w 0x4a050c463092d 0xcac31e86f102b6 0x4c31e86f88027 0x21640a082d50f62) (w 0xcac4a640138576 0xd842c981a888c7 0x14ee13e877b0e9e 0xd840d440138026)) (q (w 0x321c69982c48353 0xc4638827d0d6e 0x4e2c982bb0026 0xd02018c3a11629) (w 0x554066878f12a6 0x44a2a0cd4b0bba 0x2343cd811381f6 0x31c4104573828e))) (q (q (w 0x1ac40ea81f30afb 0xaec0a980a7019a 0x15f4074461b84fa 0x1a263c881450afb) (w 0x186e009861b0a81 0x1bc605680cd0fdd 0x2ab45b7856d08e9 0x1bc442586a91992)) (q (w 0x322416982d1018e 0x1fb442a8d4b10b2 0x1c2c009812509be 0x31c435b8c330e7e) (w 0x11d630d877b0e42 0x117c38d84470dfd 0x64c2b6c6650cbe 0xb1416982d1032a)))) (q (q (q (w 0x8cc0b281d7122e 0x9f41b083170d62 0x1adc336874f08ea 0x49430d8c710ef6) (w 0x1412009c5930026 0x4c10244758b7a 0x14d62d885348027 0x27a40bd88250e05)) (q (w 0x1b64146835b0742 0x13ac20785c30e9a 0x166431e884f0d4a 0x1adc24a428d811a) (w 0x12563bd872118e2 0x110c6ce84a10a85 0xe2c24f8495003e 0x213c35284eb15b6))) (q (q (w 0x2154146863d032a 0xfbc2c982bb10a2 0x6a2146c0110026 0x6a63bd874f04fa) (w 0x2b6a24ac31d020d 0x1da436484eb0686 0x89416243439866 0x150e15082258d62)) (q (w 0x164c146827d0352 0xa361028c710d6e 0x15d21aac03506a9 0xaec00f85759a42) (w 0x196c2c486348b7b 0x19cc42745898286 0x1e3c4f08a2a8c37 0xfbc30d81550742))))) (q (q (q (q (w 0x19450b4673824a 0x298c29a850480cb 0x494221827d0d62 0x137c056806509d6) (w 0x4c146863d0ce6 0x56c2374065840a 0x14e458284fe851b 0x1a94207841b0f1e)) (q (w 0x194009863d1096 0x33406386da88df 0x164c0d4846e8a0b 0x81415d859910be) (w 0xe043d180a088df 0x12fc0338aa7129a 0x105400f849f0f1e 0x1a7c37d8adb0836))) (q (q (w 0x2144425884f0d4a 0x30cc385861d0576 0x28413e85428143 0x19431e8c710d6e) (w 0x4623780130022 0xb440c9810113a5 0x320460082c505a6 0x1ac418b816503ae)) (q (w 0x18f4376847104fa 0x1bf463886b70576 0x137c3bd874f11ce 0x1942378011024a) (w 0x4e12589728023 0x19642a8b5b1095 0x20f2008c0110409 0x348a050c377102e)))) (q (q (q (w 0x81c4b84381894e 0x1bb441584bd03fe 0x31c43bd866d0e9e 0x18f404682bb0b26) (w 0x28415d80110cfa 0x3442f340a18022 0x36c35641ff8dee 0x96467b4415830a)) (q (w 0xa943e388d9105e 0xaec47880e1082a 0x1056033882700ce 0x1ec06882a50979) (w 0x7fc31e841508b6 0x105600880a10576 0x204c4628213105d 0x152c2c983d31bb2))) (q (q (w 0xd84638866d1866 0x7fc13e877b0e9e 0x209c109c0110142 0xb5c5f843d38142) (w 0x123425e82130a2a 0x30cc1e9870b00f6 0xaec00f80a103fe 0x44c3c840a1882a)) (q (w 0x51c0888d8f00f6 0xbf2050c0a10a82 0x44e2a585930c7a 0xdac0ffc4eb0915) (w 0x7fc55a421381a2 0x293442e8213003e 0x7fe42e86070576 0x61406680c70e25))))))) (q (q (q (q (w 0x164c0d481fe8427 0x51c115885e8353 0x1a041468dd483ff 0x28605081a903fe) (w 0x1b4c2a682410671 0x217465d88588353 0x321c46241ff8142 0x30cc364837885fb)) (q (w 0xbf405082bb1976 0x420ffc0a103fe 0x21440ff81250226 0x19b408489288227) (w 0x42618b86d30d6e 0x44e16b8db70225 0x14ac21784470bf1 0x197c16286910326))) (q (q (w 0xbfc11981d702ea 0xb4435b866d0e9e 0x31c43bd833305a6 0x204c458827d1b6e) (w 0x7fc092811310ba 0x284008854b0b26 0xaec240885c8227 0x5d62e680110a96)) (q (w 0x1b2435b82251701 0x5d413e8c3318e2 0x1822089c1130142 0x11f429041758862) (w 0x137c69c865683ff 0xbf60c982c4844b 0x8cc19cc1d70ad9 0xc5c35882d305a2)))) (q (w 0xd8408888131b6e 0x1adc336874f05fa 0x4942c98c710ef6 0x152c15d822504fa) (w 0x28608980a10022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019163707261062),(3,8892371074009248358446),(5,98967590600843),(6,75264155630656302309892268),(7,657604719695413264),(8,129208052826167),(9,463901001343180814),(10,39881505337843831550733543138652536864),(11,58830448975883),(13,4726370954754116574936580775616654),(15,14362787926),(16,8523413693231168536719),(19,9187564043225642967086),(20,8523359635189950996526),(21,15906488491),(24,1058470168655405131),(25,827043686533867342118183862342),(26,132503030833198),(28,66524480462880),(32,1728719),(35,70730646882077102776254510),(38,14698537099),(39,1121528812863619241),(40,1117024664419754118),(41,136901748514995),(42,936862535705043083),(43,8486484171882576412759),(44,1121515066619011186),(45,119309226369078),(46,4746653354684074017435684610555951),(47,96723216208175473514856480),(49,1414162722278776874),(50,7261672152791911627048988138987567),(51,14429692049),(53,14351922699557398528015),(55,1080948033007468656),(57,72544219921303899997298734),(58,579425458335449234233570484240),(59,1099004767009914994),(60,1049437680767713326),(61,9731956782),(63,8523382166934332252206),(64,9597706286),(66,579425761895389517356815802414),(67,9597673518),(69,986390583378493498),(70,13892706350),(71,12618550290764498919494),(72,871582331249684748320582844448),(73,9187564043223495475315),(74,52174227224088951577941800193437548550),(75,69520835506133846121111594),(77,74961444416261848979669079),(78,1657439569421631536),(80,1117021912687337527),(82,106394327382977051152007200),(83,10200817688),(84,1941675),(85,70730646652354481600380956),(86,1058472370632253579),(88,71946777731502781677783662595364216864),(90,2776769487173891045340234366332159701369176096),(91,62129588371516),(94,14228750536),(95,56523960509000859153277068),(96,66498779238543056822280332),(97,75264524655616365983866994),(100,126456119214201),(105,337599989592382750654689843269511336542240),(106,69517699244358006238273583),(107,614090803558139171936909811758),(114,101712409255968),(116,10201727009),(118,119857237065760),(119,9187564043225978822771),(120,193520154116128),(124,119861129486422),(128,2028466283285891480484579008274438),(129,136903762043084),(132,15975398314228970872879),(133,10403012669),(138,11806997156850347401248),(139,72845455409661261185663022),(140,15089945614031377539106),(142,62128581443601),(144,1360130521329647633),(146,704545),(148,4243165518152600313888),(149,9187564043223428407342),(150,3166841946426044148029137236295895989476368410),(151,819741454247182390),(152,9187577545776375971992),(153,69521167385394293544247343),(154,1049401942277414950),(156,108203325485551235583762470),(159,517946396431876121),(160,56219219837480483386933280),(161,136903761952921),(164,127248593081348227167084599),(165,85772108693537),(167,12987489691780497276944),(168,616566985868119811140227063854),(176,80273610948643),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14362820694),(186,132505044304017),(187,92918531571846),(188,95117554827398),(189,99515601338502),(192,70730204160225929742893102),(194,86321931575342),(195,13355376722),(196,194621209362531),(199,74961444281133517515489312),(200,517976086736068650),(203,6125881982252345275668867631603802),(205,411078048925822023393198867443441444667426),(206,70729023460508926341382190),(207,10994750418568285085706),(208,9187320822454533054599),(209,8523413677836462268531),(210,1116995521522630702),(211,127005875298350),(212,130870462994668978352611374),(213,1040432681274458250),(214,819747502366441519),(215,1035920284480225327),(216,1035927981128999046),(217,8892384585907574980655),(218,13355924648407215857675),(219,1612345298024603689),(220,1080977172481114166),(222,8892371076209278074926),(224,4746653355894328151246808166744110),(225,61146921975065661993044060364001869858),(226,594281947880438517480640921632),(227,74962256293718162583183475),(229,614090803521155593098198638624),(230,119860794458144),(231,1121515067826962569),(232,4192877687674134084470198527603607687471439926),(233,75264524642109967228846195),(237,13355924648405873598509),(240,819741454112309264),(241,132505379938511),(242,262473513392659557448776220682),(243,14026498080),(244,102815948431406),(245,95119232557102),(246,129204227498030),(248,102815813951534),(249,8486322022506594091054),(250,129204093018158),(251,34155844131274918505881634),(252,8043618171435868438560),(253,1053944578930204810),(254,8486430074260350001227),(255,4237620721910659215239016636100542848181747744),(257,100617260679225),(258,1925234),(259,3959816221),(260,5050916748230382704389428429045792),(261,297139765346391501690844233760),(263,1794162),(264,66528171483165),(265,1116979029519302702),(268,1121528813870252205),(269,777501306706093033125370069039),(270,100616522113070),(271,1121523315238363340),(272,1103501769634365555),(273,8855473083357954768943),(275,13208332681418425901071),(276,1121528813870309583),(277,87971467452462),(281,1414163272303001611),(282,810744701494034478),(283,94019452526638),(284,96768433111086),(285,8855491110955569856560),(286,96768164479022),(287,93469629595694),(290,1441184319505956881),(292,9186996512698122297394),(295,15436816583),(298,66524413354016),(301,2271877479334687806636249575604240),(302,97318390079534),(303,1121523314097201198),(304,810745249437671470),(305,132503030800430),(306,5050916748231563705905338003636270),(308,8892168412026620747834),(309,797231703320035375),(310,11806997156854105505824),(311,12282052694),(315,98967590625448),(321,75264524660127114047447193),(322,11878752288),(323,9187460449436949430387),(324,571984519989683820992238870574),(325,16107331696),(326,132501419991086),(327,1116993322163945592),(328,8855401038960740999249),(329,132505379938449),(330,56826413423925238221193362),(331,75262495293066586417733690),(332,34758831188952051725107226),(333,616564870211051010642616639692),(334,6973711529760827613230),(335,594275901996646566211476758575),(336,3959816224),(338,136351656902713),(339,1012669108237898796818969673760),(340,14429937710),(343,98967926169768),(346,657604719695413281),(347,492763597581726603163388678545601907130374),(348,8634008573884255780910),(351,1067469673812541582),(352,8486321995566747009083),(355,616566985978867816384903127154),(364,74962256307206969016918071),(365,7139655792371633129678117485674521),(366,175929981050912),(367,127005002620974),(368,579425459663930110096673128494),(373,596757828438624641545248268334),(375,72846304004942242701181104),(377,9187564045424532250829),(378,1441182670238515217),(379,1116993322700849286),(381,6369290704535133238451958136061979),(382,1396146124410445831),(386,517946396431958042),(387,9187564043225978699891),(388,544961395582771217),(389,9187564043223227007144),(396,87971467477131),(397,37363872909213406456434423825222731411863135125538),(398,1121497466244694045),(402,15704342561),(404,74962293209700666021363758),(405,113809990819886),(406,3691380761),(407,517946396431958049),(410,9187564043225038725166),(412,2268179463381507375383937647645512103186050552332260818950),(416,86321998733358),(417,136895305048096),(418,136897050124345),(419,916146661986501892092209881143),(420,9150639005135377670199),(421,297140067983796383705364447264),(423,1121531011081502901),(424,66526627758105),(426,8892389115896488370222),(427,127008090284239),(428,75264672153005564112339058),(430,64685206127272410330783790),(432,203417369485362),(435,594277113210042619103594340384),(436,56221765911520263945977888),(438,36574249298940924825133088),(439,9187564043225575850098),(441,450378656582443034),(442,30226503153601754792476697),(446,1040455773166034990),(448,66528171745367),(450,106394622693045901615284256),(452,56826768709679001659074063422953193506),(456,9150666024530091565088),(457,916150591327488634579128811570),(458,1121514518809747640),(459,74962256181103973447884832),(460,9150666051479267893455),(461,74962256289203565623631904),(462,75264635363109005356892328),(463,1396172513025081391),(466,792356888744416792031225405472),(469,594277415146385651330047418447),(470,1441218405239021600),(471,262473514573408822846990909450),(472,1630361895557636173),(473,2028466289330520592070722787213337),(476,5839142982),(477,127008760971399),(478,1612415116274950179),(481,1035945572240769113),(483,96722920826066612273930272),(484,529900602249921688370739273760),(486,9150512904347959033914),(487,2028471242300452216018334853971974),(488,9187564044321865908271),(490,3948067152569081389070),(491,968373983563685942),(492,4868357730336064831845895062315120),(493,297137347494792792734781767714),(494,113813212414094),(495,4169432583403485913120),(497,1585314902959194137),(498,8356649896469834601653363630424096),(499,4464630028177330405405),(501,119861196963930),(502,8855274910680699306016),(504,1532018),(505,1085496714423746606),(507,594277112915047842909715554336),(508,12322906976431257542670),(509,15053047625036465766440),(510,106394327527096638616862799),(511,9150666024533783085144),(513,106394327545113238834118744),(514,7627102180298314910977776543006775),(521,106394327545145124940087408),(523,5368971293),(526,911199133143534076116367179830),(527,63140763971220427259799655452164890696),(533,8855364976076176875535),(534,113813011087406),(537,34760786755517787174002720),(538,12987588811662685831200),(540,1841990940500246534),(542,8892123343588780605472),(543,1824012830304206920),(546,136905640812658),(548,114363102224523),(549,170435509936178),(550,282280555275775397087943393307),(551,41376907140269058784390328597313142816),(552,1116995522328051832),(553,120410819158130),(554,4464630028177330602016),(555,1085496168627699915),(556,114859759901112006355673120),(558,1837523629186318408),(559,1751918947952836614),(560,74961924193767593347596320),(561,932347387715231790),(562,4169414570652834480157),(563,594281949503770031258660683823),(569,1360219032015683619),(570,2271892346705413610077013898756130),(571,255045873156951779398740230154),(572,222657816272968),(573,224307083714632),(574,517245814935963457858698758852144938737698),(575,1630414673122517090),(577,981884784526180409),(579,75263749811297729922900116),(583,188022394642514),(584,188022394642502),(585,188022327492678),(586,5720256057983243560866206395285514),(587,297135835857889432578000748568),(588,12214255649),(593,1837523629521952844),(597,15054128486197316149280),(598,1040445325590601753),(599,1630361895557357613),(601,500914421643827067651109288332570042581024),(604,3689767689093768347682),(605,75264155648675650097758323),(607,1121528812796452979),(608,1540294300586934359),(611,132505044328562),(612,1044962120432017454),(614,30226576909051202770370594),(615,103916332548273),(616,594267440659900174887608541230),(617,126453501706273),(618,1558296054712647754),(619,12765664863547799822362),(620,1558296054712582170),(621,8633913987295756763182),(622,833264898251276334),(623,1761313),(624,117659959230603),(625,6862891420187701469210),(627,8523328109439380848672),(628,134704402956403),(631,15705333875),(632,100063209275446),(639,132502560841774),(641,14832844956),(642,126454105981030),(643,517946396431884314),(644,7785373756),(645,113809185431598),(646,1585333594590093344),(647,827014676889565655717609332750),(648,114860719424477891580616733),(649,34760565381070958293868591),(654,193520221225040),(655,193520221224992),(656,193520221159456),(657,193519952724000),(658,109412029908202684592807978),(662,468430992672481327),(663,15235178610),(664,16443531378),(665,15705358563),(667,102814740168737),(668,132503030603822),(669,8670487661039921250336),(672,102258474074145),(674,32439284269081),(675,579425761341856577560853463086),(676,569518312129322200471960215606),(679,3367551376800415157656411500290138221190660130),(683,409868251980709917),(684,202317723639887),(685,66526359322649),(687,849299709194911080426949050393),(689,11806956639300933345312),(696,1441218403963764753),(697,7637469992912186359841),(698,539806541522648588307936002080),(700,616566985868110800645122334872),(701,13282196222757367775272),(702,79174434144289),(704,62126433886240),(705,102266795655222),(708,9187564028380088311922),(710,75264524642084675642540078),(711,596756921264649077257536913440),(712,9150666051479267508390),(714,136903225057395),(715,1121528813869211697),(716,1058472368484212782),(717,255045874595977980374298140678),(718,1085462629361762350),(719,1085484072321990798),(720,128657491705971),(723,8634008573885799260206),(724,12415533088),(730,8633913992795328397358),(731,25502195772),(734,539806541522648588305989820448),(735,5050916749441116755365167694479475),(737,1121528812326428718),(738,9187496482082192269426),(739,9150566962938931265568),(740,8855473096551423475744),(741,131957301805228),(745,136905641074802),(746,13208413748962376736809),(750,102265050841121),(752,72845455022314853686009888),(753,9150666042132076609590),(756,113809990828177),(757,75264524655623515695046702),(758,25841274978329),(759,1121523865061326963),(760,1117006517242740825),(763,297140067983796383705297338400),(765,9187564043225643262066),(766,74961001415156162498355282),(767,594281948618326315723353669664),(768,9187460451637516640371),(769,594281947880438504288783089696),(772,114363102445713),(775,13724918087124272185396),(776,75264487744095128156168307),(777,8523364149782950002822),(778,8338887703498350567538),(779,15054128497742993547296),(780,1072090532096612891804014297120),(781,8043618148895813091386),(783,544986138554105888),(784,34458333912641107277504544),(785,594281947880132255112048795680),(788,91282754872004453815599118),(789,75264524642109967228846224),(790,208914457518109),(791,1121523862712033394),(793,206724829847640),(795,569508639911113083534466506799),(796,9187316318854703898670),(797,1040445326933155886),(801,1103481976277581939),(802,193528072994848),(803,96723216082074683948253216),(810,108211921663782136115421222),(811,9150422830153904881722),(812,8486466158039661658246),(813,1121513417552896114),(814,1121523862913581171),(815,14315123789751604543522),(816,106394622693050306305409056),(817,6125859696912937899834266526113839),(818,15089887040847405711394),(819,1441214006856851488),(820,1855549574513688593),(821,856720401280441895455585206298),(822,3547451),(823,1040445325859299417),(824,69520872489714884996612142),(826,74960263824619689279438880),(827,3514641),(828,124528251687765581851000857),(829,12215066710),(831,3186971),(832,10470162465),(833,32342566095827116572925966),(834,3350811),(835,3514653),(836,87971265364001),(837,522480784801194034),(838,14794739135668052885538),(839,202317723639856),(840,3187043),(841,87971266125870),(842,481918149437308975),(843,614082943732057839522166521888),(844,9187564043217320509472),(845,3350827),(846,75264635363109004216041653),(847,193519348719648),(848,238056683044896),(849,3547439),(850,981886978717335584),(851,1396182408629731366),(852,1080977172749492282),(853,66526561099808),(855,1085496166949920910),(856,3959832618),(857,1121528813870399654),(858,132505111232683),(859,3547447),(860,614054529363309102598229131288),(861,3350841),(862,3383611),(863,136353804640345),(864,3758546982),(866,1711434386572542012),(867,80273610948709),(869,96723253133213552840499232),(870,136895372156960),(871,8855432564711244300430),(872,70726403676006759702839328),(873,3547457),(874,7505070978810781986970028349177906),(875,1121514517064523893),(877,1035908187906162790),(878,6107562013),(879,1080944184179867760),(880,15704399907),(881,74220793348128),(882,7140002461224194863013769129549856),(883,127008761258150),(885,106394327545129730971222048),(886,1666451723256750181),(887,3514703),(889,500954136914040568625366261630482141274144),(890,8634058125027579355278),(892,8855419053361531928608),(894,3514711),(896,106394622792131698473230368),(898,9150422815862736502816),(899,3514715),(900,702641815480746012),(902,487304290122605574901487157182466651111458),(903,7600896313670597296160),(904,103915459821614),(905,1116972981198831736),(907,1053922586415644778),(908,129203757473838),(910,7933036814229268684846),(911,837768498281513018),(912,3449191),(913,8560329705972183662639),(914,1058459725644046382),(915,792727003308638254),(918,8634058125027579084846),(919,113811266027566),(920,3416427),(921,657603620183785518),(922,3481963),(923,12415631392),(924,9150670557827942424622),(925,4746653365566915461945483857084550),(926,8523413684433464639535),(928,69823804979453883109654575),(929,1085462629093359662),(930,96768164454446),(931,828762946549137454),(932,100614844530734),(933,9150666050926826438711),(934,114363102445614),(935,3449203),(937,517946396499173408),(939,1121523315305160857),(941,102816149495854),(942,1040432130646196270),(943,1040449725315760270),(944,1121523315976560841),(945,50031738830877),(946,74962293200719307437867208),(947,1044962122311065646),(950,129206576603275),(951,8486331036855090610223),(952,932338592696590382),(953,842268247806033966),(954,70726329902555008782991400),(955,100616119599150),(956,6107562016),(957,420),(958,424),(959,1085468126852767790),(960,129206509297710),(962,75264524655623515695136815),(963,1121523315976249390),(964,1441184320109936669),(965,8597218666330316947502),(968,87971266175022),(970,8486466123397394456592),(972,132502762119214),(973,113810192154670),(977,32989040082969),(981,684627416971264024),(982,968354193495605302),(985,8486322025807008301102),(987,1053939631060500527),(990,1040445325188325422),(994,11207639095),(995,1116992773346951200),(996,9187564044324550647854),(997,26391433527334),(1000,932341891298582574),(1002,1035945575932190859),(1004,1040432681274720302),(1008,1080943079433035808),(1010,8523413693231168536710),(1011,62126433763345),(1013,1080943079164600352),(1015,837749804301860922),(1017,927821796849270862),(1018,70730646931628243549503534),(1019,842257252689756246),(1021,981864992377716826),(1022,8523413693231168675886),(1024,74961444560395731504414752),(1026,62129588273200),(1027,70730536107026070811787310),(1028,8486434621845811585070),(1030,842267148361449518),(1031,1040455772629164078),(1032,932341891499909166),(1034,8634058125577939419334),(1035,1058459725174235182),(1036,1121528814205984944),(1037,932325396476641326),(1038,544997684231733304),(1039,517973337956999210),(1041,8633913987296629211182),(1043,131955220938833),(1044,1116978479696125980),(1046,7600896313666168094752),(1049,1117010917570846778),(1051,5906292806),(1058,1117012560395837527),(1060,657601420891373601),(1062,963872582959571002),(1065,84121900924961),(1069,3991996744684384869592982791661288652735299618),(1072,12683968544),(1073,56628607377455),(1074,8486340009961430900783),(1075,5030416427628657072639853977731104),(1078,1121528814205984817),(1087,1245217),(1091,56630755123279),(1132,1117024659184681049),(1137,1117012564556595289),(1138,1585333595462623264),(1139,428),(1143,6174670880),(1144,5906235424),(1147,66528238829624),(1148,3481959),(1154,3394556734618204373009),(1156,62129588469840),(1160,11142297321521979711530),(1161,1441214006924009504),(1162,1080983767806247005),(1163,3758546994),(1164,1080949679992578107),(1167,544997682687893536),(1174,14631010397),(1175,1117005966950203473),(1177,1121523864993988761),(1180,1121499123901980838),(1182,963850593868234838),(1183,6715272446999947296814),(1185,3514721),(1187,409871550515642400),(1188,3481935),(1190,12483526717),(1191,3357703783266283421725),(1193,837755852756664378),(1194,1040449725382910154),(1195,8043438020307035308110),(1196,3481903),(1198,6936818044912748806298),(1199,8634112154473641828406),(1202,3383607),(1207,819735405792378934),(1208,1116992773615460380),(1212,1117010367546597430),(1216,136903694680169),(1218,113812004143243),(1223,2892079),(1224,819739254083076150),(1225,14563377184),(1227,102814740168794),(1229,136351656386614),(1235,3221487645),(1237,102814740168732),(1238,1121528813870080169),(1239,128653330300989),(1242,4462655056206179551408873255616652),(1246,100615716085788),(1249,131955691233424),(1250,1067467474789310606),(1252,981884780230918176),(1254,8634058125027579117706),(1256,9187523502574336966688),(1257,8486484158686758821927),(1263,117112015798416),(1264,837748151007264784),(1266,11142315338119445266446),(1267,1585329197416046624),(1269,72845455256518530608226440),(1271,136349642858551),(1273,50583642456090),(1277,1630427866859126826),(1279,170427993604121),(1280,136354072559709),(1282,13208332681418425950255),(1283,13355929156955920621615),(1284,127007553347719),(1291,119856968712225),(1300,58830449360938),(1302,136349643120727),(1304,170435509944375),(1305,131951059410991),(1310,131953543487632),(1313,14315123789751940145186),(1315,136903694032953),(1318,1116994974383554617),(1321,87971266175115),(1322,12282052632),(1323,14564311239),(1325,66528171720760),(1326,6174736416),(1327,1842027227269890082),(1328,1441184319908610073),(1329,6107578442),(1331,127007620407462),(1332,175925618802717),(1333,1630365194696540234),(1334,1121528813870252208),(1335,396364601333694496),(1338,931027632500442595834974175257),(1342,416),(1343,1657386792527913033),(1347,12322888959833657188366),(1349,5905842205),(1350,32989308600346),(1351,66528171753532),(1355,8486466158589753491595),(1358,14905419600110645796898),(1363,8486475169637500305608),(1365,8486466158589753508040),(1366,1657386792527716399),(1368,1121523315976634537),(1375,1121530463808970968),(1376,2434171436923296868801944423374882),(1377,1441182120080048145),(1384,73752592536779443454320793),(1386,1121528814205984976),(1389,6107627552),(1391,136904768463029),(1392,66524144861216),(1401,12322888955985366491143),(1402,100616790687878),(1403,1121528814071259185),(1405,119859049087000),(1406,277330306866150144393750110242),(1407,4464630030378300047392),(1408,1121528812863414441),(1428,1657386792460812367),(1432,842273196279382070),(1435,136353804386393),(1436,963883580156223566),(1440,176477522493472),(1442,1085496168560664777),(1449,188022327492633),(1452,113260167282749),(1459,119856431865872),(1461,1121528813870096557),(1463,193519885656144),(1465,9187564043217320501280),(1466,8560329705974532849870),(1471,175925820325920),(1472,175925820260384),(1473,106394622792062421254275089),(1475,120407261847691),(1476,1612416766616059942),(1477,12013617286),(1479,963856092365455392),(1481,62129588265008),(1482,1121515068766748853),(1486,1121528814071316649),(1488,1080977172481056822),(1490,10268786742),(1491,12322888959833657434129),(1492,128106460790951),(1493,927827294809628700),(1495,12987489696179013943328),(1496,13208337187767973437478),(1497,202317723688977),(1500,4746653365566915461945481910894726),(1501,1116994972370288697),(1509,66497856869815823421874316),(1510,47834058006560),(1511,1117024661197946937),(1515,684626314170916880),(1516,15705333939),(1517,1657386792460615727),(1522,124806650757288),(1524,63779258589276),(1526,1116992770998689846),(1528,9150666037728257966112),(1529,1080966725309087856),(1531,1859771),(1532,1441218405171912736),(1535,96768432914478),(1537,1121521114201645228),(1538,10537279627),(1540,1053941280395296874),(1542,8486430115490425069607),(1546,8633913996085943459883),(1547,6862873409089941487648),(1548,8043483057952845250653),(1553,1085495067438088337),(1554,1441214007192444960),(1557,12282323082),(1558,747786514375157185341655736334),(1561,413),(1563,119860592615502),(1564,9187523502580377649304),(1566,747805852612901954708832616486),(1572,113812004118673),(1576,827016490278240978391219429393),(1577,1062963870932803631),(1579,114856808354507317928738876),(1580,12618090917005437362255),(1581,1121530463808970936),(1588,4026925088),(1591,3758489632),(1592,432),(1593,11878727712),(1595,4026990624),(1596,3959881760),(1598,113259361976353),(1599,32989308665882),(1600,517946946456313882),(1603,62126366777376),(1605,119856431841313),(1606,9187564045425673085073),(1608,30789479956497),(1609,106394622693045905977901088),(1610,111230030895656834744254512),(1611,1121528812259319953),(1613,1121530462130839705),(1615,12618550336945597931607),(1617,62128313196576),(1618,1116992772810154000),(1619,96723215973965194959642656),(1620,995410430440046736),(1624,1121528813870317752),(1625,50032946708506),(1627,96722773211589328304013344),(1629,544997681010171936),(1637,1693419987324821559),(1639,1080992567254687822),(1642,119857237147681),(1643,66498779238544706291048588),(1646,594245071879327059109264850984),(1647,128657491050589),(1653,9150639005135377129515),(1654,8855491099955487432747),(1658,1116994972370542650),(1660,120407060586638),(1661,136349911810141),(1662,113260167405646),(1663,131951865233501),(1665,1035911484024758359),(1670,8117553796212875042955),(1676,1080981568514555993),(1679,113810192179339),(1680,963872585039945786),(1681,63228026224727),(1682,127005942538378),(1684,8634004010904221769771),(1686,842273747645841542),(1690,481918149437284378),(1691,1117024663345430617),(1692,1117010367815032890),(1693,1117012562409136157),(1694,981868287690743863),(1695,131951865233441),(1698,1360149213027319846),(1701,102264782405665),(1703,12483747926),(1708,120407060521102),(1713,1855545174051389472),(1715,1585317101915709472),(1718,9187564045425672847533),(1722,66526628208720),(1728,188029843734615),(1730,4026990640),(1733,1441214006319906845),(1735,136349106503713),(1736,702645112874147868),(1737,227055057428550),(1738,1121528812863561843),(1742,517964540790104090),(1746,1121528813870227632),(1747,11807033183452638183479),(1748,12684034080),(1750,62129386946608),(1751,927825094242844729),(1755,63225878478903),(1759,62126165450784),(1761,1085497266461343889),(1763,481917599413043247),(1766,1585329197348937760),(1768,1585329197415661585),(1769,1585329197147611168),(1770,10470228001),(1771,8634112156672665083962),(1772,66526292607008),(1777,120407261945991),(1778,126454307012669),(1779,1666398390298886194),(1780,32438747398161),(1782,62128581468192),(1785,4169360520860035047456),(1786,1116979029653635192),(1787,72540936247717693487439904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f2088c15b09c1 0x31dc3b484a50942 0x30cc56d87790542 0x7fc19e4113862e) (w 0x7fe364870b0ed2 0xbfc18081d70201 0x4064b286bd05fa 0x1d5a050c0a10409)) (q (w 0x2ac2112c25f193e 0x175a12fc58716ea 0x321c43e4301849a 0xd3e2c2834e86d7) (w 0x20642ca8539086d 0x15cc29d437995aa 0x18d41a7863087a7 0x50c112871f05da))) (q (q (w 0x7c2218b530f62 0x28415d884f043e 0x16ba112c63d0022 0xf0440b80730aba) (w 0x892039c1f50ee2 0x89647383d30dfa 0x9c21a7c1431935 0x1245ff81450222)) (q (w 0x1161e285ad008a 0x18f4024c53b0df1 0x8dc01043c5844a 0x75418280fb028a) (w 0xaec3c380450b5e 0x1ec18c8848808b 0x285c66a82df018e 0x1141a385ab1916)))) (q (q (q (w 0x284008877b0e9e 0x137c0a385cb0c7a 0x8941e28541024a 0x1ec4231833c808b) (w 0x96438a82d50da6 0x1e3c27586eb023a 0x34f208ec859109e 0x23a112c753018e)) (q (w 0x2ea436185ef0dfa 0x9c40ea823d05fe 0x23e1ad87870b5e 0x23c2d5855d047d) (w 0x1cc40d8225062e 0x10b425d82bf003e 0xaec08e827d011a 0x1c941a9863d0142))) (q (q (w 0x4402283b50c76 0x3a4195868080e7 0x1143928073011f 0xd0407d8c7e808b) (w 0x1ce66a83171916 0x150413e81250492 0x18f405080450092 0x89606387ee808b)) (q (w 0x103c3d8876d1412 0x213c6df877905aa 0x226a11bc01110b2 0x1dec3a783610866) (w 0x164c1a1824984fa 0xb4c08081fe84b3 0x12843a984a505a2 0x13ac18b827d0252))))) (q (q (q (q (w 0x28412c82368203 0xe840c3840c83ff 0x55422189e10c36 0x61e09283ef109e) (w 0xbfc11981650671 0x36dc19982d105a6 0x19b43a782fd06c2 0x494638877b0d6e)) (q (w 0x7fc0c3823784fa 0x7fe008854b0b26 0x75c12382d108e9 0xa8408484eb1016) (w 0x9246438d670d62 0x164c37c827d06d6 0x7fc619870b18e2 0x30f40c6857a8213))) (q (q (w 0x128c21f869b0e56 0x36b41d185bb094a 0x13ac5568b6f0a3a 0x212c354861b049a) (w 0x1bb411b8859109e 0x1d3c08484df024a 0x1dec385873f0d46 0x1140ff8c3318e2)) (q (w 0x1874008854b0b26 0xa5a022c63d0142 0x16f40a18cb10eae 0x11411482f30c7a) (w 0x14ec0ebc0110142 0x1140088335011e 0x27c09b408f8142 0x54453684850276)))) (q (q (q (w 0x40c05e8027157e 0xda2013c4bf01de 0x17bc120849f0986 0x15fc01383531b4a) (w 0x13ac34c894d061e 0xdf42d582de804f 0x1a644a6802712a6 0x127c0a8402789d6)) (q (w 0x9c2de8adb051a 0x11431e82bb109e 0x9e04780110142 0x1c5204fc4eb16e5) (w 0x130c2918d3d0352 0x16fc0a8840f093e 0x2b7c5e540ef80ce 0x16340ab83e9026f))) (q (q (w 0x16ac3dc8ad506f2 0x3bc0e9813f0b4a 0x2dcc04f84e5125a 0x4401383170afe) (w 0x23c05080450c7a 0x3a409b8680804f 0x16342ca8ca907d2 0x16ac56a837909fe)) (q (w 0x51c26f81d30b4a 0x1142bf808f004e 0xc2a013c0a10022 0x50c658875705da) (w 0x1eec3d48100811f 0x7c047813f0f72 0xaec11482f303ae 0x4405080450c7a)))))) (q (q (q (q (q (w 0xa5c3d840ef804e 0x127c1d9804f1962 0x297418f8321081e 0x212c275869911de) (w 0x4063f68851109e 0x4de61986c90d95 0x28400880ef0202 0x3be01380450c7a)) (q (w 0x5540478c8d0f1d 0x164c11b408f9a96 0x9c077808f0a96 0x9e0508011008a) (w 0x7b408e825d0e5d 0xb12022c63d004e 0x62c5c086c912ca 0x234397823f0482))) (q (q (w 0x9c0f6804504fa 0x11431e81fe808b 0xb3c3698cb6808b 0x50c2908cb10e2a) (w 0x18f442785bd09d6 0x103c11482f30b82 0x35b410682170432 0x9c00880a1008a)) (q (w 0x1ee4060892c811f 0xa6407d8b73013e 0xc1c0478317027e 0x16540f18241042e) (w 0x18f410c8d6d16d6 0x9c00880a1008a 0x11741c38032808b 0x42402440338dd2)))) (q (q (q (w 0x316a024c0450c7a 0x99c4ef84e90b52 0x12410c8d6d0482 0x60c00880a1008a) (w 0x15cc2a04045804e 0x335c3404049808a 0x10c410b830701d2 0x35b45b5859503c6)) (q (w 0x28402481ff0432 0x1140a380270022 0xd1c01840498c7a 0x13ac221865309aa) (w 0x1da4383874f062e 0x30cc473877b00e6 0x7b42a0827d024a 0x18f402280270022))) (q (q (w 0x41413f85f88063 0x128c39186850a4e 0xe8c1d484d70ad2 0x13ac221851d0bb6) (w 0x1aa430d824d029a 0x1bb442c884f1096 0x1cfc383874f046e 0x30cc473877b0e16)) (q (w 0x152c2c982bb0062 0x137c013817d0022 0x12431e8045024a 0x17bc07b8c5a8063) (w 0x1a044ef813d09d2 0x99c10b830701d2 0x8646b68b6b0b2a 0x51c02480310afe))))) (q (q (q (q (w 0x2840138183008a 0x3ec28340118022 0x460088204804f 0x7a018ca7f0999) (w 0xaec4258015016a 0x1ec338801110ae 0x29ac3c781d50742 0x1d2c42c8bb30322)) (q (w 0xaec42a8dd710ae 0x29f43988c330e7e 0xb0445d40158022 0x1260338826808b) (w 0x1ce07d810f09c5 0x234026844b09b5 0x10141a4408f8022 0xaec1c982d9008a))) (q (q (w 0x31c435b8c330eb2 0x9f4008877b0e9e 0x37b43058030808b 0x14a42fa84af0b66) (w 0xd8453e87310e7e 0x199c3bd874f04fa 0xf6a018cc330d92 0xf941688b2904a6)) (q (w 0xc46db85c910f2 0x1b44619873f0dc2 0xe2c57940318c3a 0x337412d845f0956) (w 0x197c33284690166 0x6d464082d105a6 0x76c34f85f90bea 0x21f4294831716fe)))) (q (q (q (w 0xc440588b70542 0x30cc38586c9008a 0x29f439888e70dde 0x1b443bd874f06c2) (w 0x9f463886b7011e 0x312018c0150022 0x270c367813b147a 0x1c74025803d047a)) (q (w 0x1cec0e0818b01b6 0xcac1a08025058a 0xbfc07d830f129a 0x1fd40ea86f5060a) (w 0x19b435b82bb011a 0x5413e801118e2 0x3ec1a040458062 0x37b45b38c81125a))) (q (q (w 0x30cc39f8bb3062e 0x5400880310da2 0xfdc0248778811f 0x23c1ec887d1136) (w 0xc402286d10576 0x51200ac0150022 0x143a013c147004e 0x9c030807b104e)) (q (w 0x1d3c47386ef0daa 0xc613e84df0ef6 0x11c01880730d11 0xaec00a81470a82) (w 0xbec64040158022 0x19b461986c9075a 0xc613e801118e2 0x212a022c1df065d))))))) (q (q (q (q (q (q (w 0xfd42078061080e 0x2f6c314835b0742 0x21640ca8a0514d6 0x1cfc42a8dd710ae) (w 0x1c8463886a31866 0x4453e87310ef6 0x77c3584049802a 0xe7c45a407384fa)) (q (w 0x124047c27d00e6 0x4463886b7002a 0xc5410987e2802b 0x36dc16b803113de) (w 0x28619584e08093 0x1be2059c07b0af9 0x1e4407d808b0cd6 0x1e3c3d8815b019a))) (q (q (w 0x1cfc0a08bb305aa 0x215c47387071866 0x8e2045c8590022 0x1ac412081d50896) (w 0x9f463886b70542 0x2cc013408b8116 0x22e04580278a82 0x70a05ac16508e5)) (q (w 0xb44060c5b30642 0x93448985811976 0x152c3f6885710b2 0x30cc39f86c9002a) (w 0x22f2077c0110116 0x1d3c13e83610866 0x4407780730ef6 0x11419240ef8116)))) (q (q (q (w 0x1340b540f78022 0x28240c38561018e 0x542778d4b0476 0x15a45ed840f01de) (w 0x215c2d9824d0bae 0x440458c330e7e 0x3dc077401590b2 0x34e200ac0150116)) (q (w 0x3be33a808b9066 0x297407bc46d0c1d 0xe3c484410197d2 0x40425c842311e2) (w 0xd2c18f8a5f0eaa 0x21443f680ef0c3a 0xaec61986c90cce 0x4442b8859002a))) (q (q (w 0xddc1ee821e81df 0x208a082c08d0203 0x150407741099462 0x146c6c08608821f) (w 0x1bf411d8805081e 0x215c0aa878f11ce 0x93407781250022 0x1e3a077c859021e)) (q (w 0x8ac037410f8bd2 0xb645bf406f8516 0x4415d8c330d92 0x4240a2411d81de) (w 0xaec16c81098166 0x47463886b7028e 0x44084413d8022 0x9346e34109828e))))) (q (q (q (q (w 0x4fc06a88c4827f 0x474192812501de 0x4f20a0c011027a 0x3bc0088325027e) (w 0x90c1c4413f823a 0x371c0318ccb0287 0x137c09f88c51a6e 0x239c37e81df024a)) (q (w 0x152c05a866d0eb2 0x4741928c330282 0x4463886a301de 0x114c568411d827a) (w 0x1fc2e984fd098a 0x6641b1855480ff 0x2543ba85cf116a 0x2b042fb84f303ca))) (q (q (w 0x19b43708ded04a6 0xa843bd872118e2 0xb443b483170b6e 0x30cc3648b7f05a6) (w 0x22d415e8654827b 0x17dc11985cf0e36 0x1b8409e8ac10232 0x1dec3908c710cda)) (q (w 0x1da418b85b70542 0x30cc3648b7f05a2 0x10842368cdc827b 0x105c32882510716) (w 0x1f7c67f87a11516 0xaec023832b02b6 0xb4415083170ed2 0x30cc3648b7f05a6)))) (q (q (q (w 0x187409e85450f86 0x4400a80ef023a 0x1294250831a808f 0xd9441b813f8946) (w 0x21f434f80d1003e 0x22dc45e87c3008e 0xb44169813d1016 0xc5c2a28b7f0b6e)) (q (w 0x30cc364870b0ed2 0x4407780150576 0x333a023c11d0c3a 0x1e7c478807f0066) (w 0x174466f87dd0f82 0x13ec27984eb09ee 0x1f9c56081190bee 0xa8430e86e11bda))) (q (q (w 0x1da42db88e70dde 0x315a019c3171866 0x1f7c67f804d0a22 0x1cbc19587bd02da) (w 0x19b461987690516 0x904473870718e2 0xcc3e188bd0542 0x11c18b8c7705a2)) (q (w 0x3bc2a28015023a 0xeac21a407f8022 0x23c43ef882702ba 0x34400f813f1516) (w 0x1fc43e869f0516 0xcc40588bd0f86 0x1da416882d30b6e 0x30cc2a28c770e16)))))) (q (q (q (q (q (w 0x187400880150576 0x3bc18b8047023a 0x11e0ad81448067 0x1fe0198c8701dd) (w 0x3ec1188061008d 0x31dc35187c3057a 0x31c42a286b11a6a 0x33b46e38a33062e)) (q (w 0xcc077807f117a 0x9d448b40338022 0x146440283371582 0x16dc37085b3016e) (w 0x11e6198769062e 0x29c023806f1a7d 0x1be192814702a6 0x1fe04a81930585))) (q (q (w 0xa2c06686df005a 0x16dc19b8243048e 0x29c18b8dc7008e 0x1da419281df02a6) (w 0x31c433686b71866 0x3bc08e861d00de 0x560198011002a 0x308c218801b0c11)) (q (w 0x904045843c8037 0x293442e801515c2 0x203c40d40338576 0x6a023c04d018e) (w 0x1ac4f2401b80fa 0x1be107889e80d7 0x290c13d82bd00d5 0x31c43518c690d2a)))) (q (q (q (w 0xd6c0ba406b85a2 0x55450280650f1e 0x892032c8551bae 0x244204ac185019a) (w 0x31ba053c1d90486 0x141205bc8f10b2e 0x90408b40ef830a 0x22c32b4117881e)) (q (w 0xc5c018408b8576 0x19142f240318116 0x75440f85b10c96 0x31bc1208b9d0f66) (w 0x30cc38586c90676 0x23408b84168117 0x253438787cf18d2 0xb543d8828d012a))) (q (q (w 0xaec42b88550116 0x22e00a80310022 0x9040ea8b9d0f65 0x22c13e82a10d62) (w 0xc400880150576 0x31bc18f885a8117 0x1c8461986c90676 0xb4c38641178ef6)) (q (w 0x654053811705a2 0x214442b8dd710aa 0x1a8c00a85cd0fda 0x443bd872118e2) (w 0xc430e808b011e 0x22e0088c710d6e 0x49400a80650a81 0x443bd87210116))))) (q (q (q (q (w 0x1cc013808a80cb 0x44045832500ca 0x305c32488f680cb 0xeb44a6809519ea) (w 0x1b2415d885d149a 0x1ad43d940739866 0x1643d8408b8b86 0x90401a832d0e3e)) (q (w 0x103c24f85c30116 0x83c427877915b6 0x5403282bb00e6 0x23e432885c80b3) (w 0x45e6e1807d1389 0x18141078509109d 0x212c255849f0c62 0x92c3c78293022e))) (q (q (w 0x19943858c690482 0x162432d82d105a6 0x1b0416782d50f62 0x215c63886a3014e) (w 0x1fb44288855032a 0x164047801500ca 0x115a08bc0111866 0x167c204835b1712)) (q (w 0x19c00f411983c6 0x12ac03484a30f1e 0x30b403081191096 0xf2c08b894d0662) (w 0xaec047865b0b12 0x1c84619870b002a 0xb543d882cf0ef6 0x1b0416882d30cca)))) (q (q (q (w 0x29c0328851032a 0x215463886a300b2 0x1663f6801110ae 0xf8432786d71555) (w 0xd3421485e50b62 0x19410740a78b12 0x3dc284806e822f 0x1e94128868d0ea2)) (q (w 0xb44169828d10ce 0xa845bf88131b4e 0x1be18b85b717f2 0x1da43648065002a) (w 0x1b3207bc0591866 0x32c287811d986e 0x16d411e874300c2 0x1bbc05380cd0362))) (q (q (w 0xb3c3b4820f11ce 0x103c61986c916fe 0x3dc5ce80650116 0xaec1508241002a) (w 0x22e02c83170022 0x151404583430f71 0x16403280f7041e 0x19c089801e8117)) (q (w 0x204c10d8a01113e 0xc5c2db8bf9194e 0x1da436482bb022e 0x44638866d1866) (w 0x1f02065c08b00b2 0xd0c24a40a7814e 0x290c4f2867f005e 0x1a540b3827b057a)))))))) (q (q (q (q (q (q (q (w 0x31c435180a71a6a 0x15143b483170b6e 0xb4416782a10482 0xbe61986c916fe) (w 0x472053c3431131 0x29c34a816700d6 0x16dc5bf8117005e 0x19400a80cb062e)) (q (w 0x4461987690d92 0x1502017c08b00b2 0x363a02cc02f011e 0x42416b89ef051a) (w 0x22e63886b7002a 0x35445d408f805e 0x23c6e3833710c6 0x49400a85cd00b2))) (q (q (w 0x1660178011064a 0x4642228353069d 0x1c8400d807d04d2 0x137c0a380110ef6) (w 0x21540328015005e 0x33e42cd884e811f 0x212c341806d00c2 0x6540aa878f011e)) (q (w 0x150442a8d4b0bba 0xc9409287ed10a2 0x16602c802f0022 0x8c18181d503e5) (w 0x51419980fb1046 0x1adc15d80b30212 0x440a38c710cda 0x41a036c059005e)))) (q (q (q (w 0x6c00b8a2903fa 0x19fc3ce8189029a 0x9ec52188630d22 0x90419b824b02ce) (w 0x371c35880631a6a 0x1b40ef83170b6e 0x19400a832500b2 0x31c43368c330ed2)) (q (w 0xbc26f81470022 0x1da4364806e805f 0x1cc02480151866 0x10241d08a288093) (w 0x1a44218807d0312 0x329c0358a430c8e 0xc5c1508b7f00c6 0xc412a88b11026))) (q (q (w 0xbc2a5803303be 0x1b2402f8c710cda 0xaec00880151866 0xce04580318092) (w 0xb0a024ca5f07f5 0x35d41c68049031a 0x1adc0a18d850c92 0x332c47386fd18e2)) (q (w 0x1d6416b86270c1a 0x1fb4428884d1866 0x54017854b0b9a 0xc4019812509be) (w 0x62400b807e8093 0x59c332871b002f 0x90c1238d350b6e 0x371c18b86b100c6))))) (q (q (q (q (w 0xb5c02481df1b6e 0x30cc3b4802f0a96 0xcc638866d0d6e 0x1260188011064a) (w 0x91c69a8691002d 0x11452183370486 0x33ac6e3831700c6 0x12442e88b11026)) (q (w 0x1adc017854b064a 0xc40088c710cda 0xcd413240178066 0x13bc3e286b28063) (w 0x5c01780150022 0x1e3c21284b88067 0x14e44788a5d18d2 0x32c4049849f0482))) (q (q (w 0x214401982cf05a6 0xbc00b80150fda 0x5c0178015026e 0x2b0c25c4027804e) (w 0x1e3c2d8864d094a 0xb1c40c8605003e 0x127c1208abf06de 0xaec05b8c7718de)) (q (w 0x1b2400b802f002a 0x1fb40088c330ed2 0x98c38f403390a2 0x111449982ef006a) (w 0x316c3d88b450ba6 0xcc16782d51962 0xbc00b857f0022 0x31e4022c027002a)))) (q (q (q (w 0x2f41428da48093 0x32c462d8b450ba6 0x1140248059859e 0xbc00a80170022) (w 0x6144294045804e 0x137c01880e90d02 0xbc15d8027008a 0x316a013c017002a)) (q (w 0x13bc01982cf0a62 0xbc00a80270f0a 0xc600880170576 0x13bc018805918f1) (w 0xbc00a80270f0a 0xc600880170576 0x18bc3c78269058d 0x13bc2bf8d4b02aa))) (q (q (w 0xbc00a80270f0a 0xc400880170576 0x20641208dc68067 0x1cc40198a070b62) (w 0x149c018832514fa 0x5415d80270f0a 0x4600b802f0022 0x78c5d784c50bf5)) (q (w 0x5ac3594015881e 0x13ac6f6401782e2 0x4441888431072 0xbe31e8781004f) (w 0x641ad82b70e99 0x4e42b585510f1a 0x20fc420895f0cd2 0x4441d8843108e)))))) (q (q (q (q (q (w 0x1cc43bd87211866 0x602018c02f14fa 0xce26d842d077e 0xc4022c5a700a1) (w 0x1261028031805e 0x124022820f004d 0x1aac41c40318062 0x16c1ab863d003e)) (q (w 0x1e04022c011108e 0x11c41c40498062 0x25e434b8d23054a 0x71c4218847003e) (w 0x4402484ef01ae 0x83c4e440498062 0x12402cc8470cde 0xcf202fc0110062))) (q (q (w 0x31409d830f1682 0x57c3678a3d1386 0x90459b840f0146 0x33c01e84490f36) (w 0x208c2a3823d01c6 0x69c06c875d09b6 0x124102808d00be 0x18f401340318062)) (q (w 0x37b40db84b2804f 0x1c842c185b30542 0x257c619877b0e7e 0x20ec421883f1082) (w 0xbc00888310fd2 0x1024120809c8093 0xe843c7850b17fe 0x6445358bb303aa)))) (q (q (q (w 0x216442a8dd70b66 0x1cc4619873f10ae 0x1343a4405f94fa 0xa143e84063811a) (w 0x38c32c82e10096 0x18c017808d00be 0x180a017c04901be 0xc4024c61d004e)) (q (w 0x107a02fc011005e 0x13ac3bc8adb14fe 0x216442a884f0b66 0x1da439f885110ae) (w 0x20440ce40659866 0x174c28089b480d7 0x33c165807702be 0x133c130823f0082))) (q (q (w 0x1ac025803f076e 0xb8400487d50d26 0x14cc2e280e30cb2 0x17c06f8063040a) (w 0xbe018802f011a 0x7d415782e70511 0x69c31c875d047a 0x12b419587ae807f)) (q (w 0xd0c41c405f8f9a 0x348a037c63d00db 0x20ec3f4846500be 0x298427981f680bf) (w 0x1ebc6f682a1074a 0x1b2402f8839008e 0x1bc27788411866 0x1fa441d884300b6))))) (q (q (q (q (w 0x4140b980111062 0x134202fc02f0062 0x7ac3cd84490146 0xfc411823d09b6) (w 0x17c06f81a70eba 0xfe018802f011a 0x210c3c684270389 0xfc024405f8022)) (q (w 0x4ea018c0110062 0x1b3c0af80c5099e 0xf405189c3147a 0x136c2a3879b0892) (w 0x364411823f047a 0x69c102808d019e 0xbe017803f0062 0x4401787810931))) (q (q (w 0xae43ea86928063 0xc401ec4df028e 0x208c3cd4031805e 0x69c3c080b3007f) (w 0xbc0a384990062 0x2ee44e6402f8022 0x12629787d88063 0x2bfa01fc08d007d)) (q (w 0x20c418b88471336 0x1e2039c4eb0022 0x13ac03989d10f92 0xc5c02d808d005e) (w 0x20e41aa80111062 0xbc008863d040a 0xbc104820480e7 0x1de03980111062)))) (q (q (q (w 0x1cc03b80450409 0x1ce4cd88f0808b 0x844152832b0f99 0x4442388310b06) (w 0x18d40c5813480ef 0x160c02682cf09b6 0x210402d80770b42 0x440468045107e)) (q (w 0x7ec12082ea80ef 0x4441887390542 0x1e4036883080f3 0x1fd404686f50152) (w 0x1140088077041e 0x157c2494077805e 0x2843d7872d06b6 0x110c4a787cd0656))) (q (q (w 0xa9422a40799072 0x5cc4bc8079008e 0x824423805b06ae 0x1dc008802f1062) (w 0x13c2022c04509de 0x19bc56d4047813e 0x20e404f8011108e 0x20c403b8045041e)) (q (w 0x2f2022c02f0022 0x1de25f8103172a 0x168203cc7810089 0x1e6022807900c6) (w 0x1dfc005803500d5 0x374399406b805e 0x185405e407f8062 0x19641db84c70082))))))) (q (q (q (q (q (q (w 0x18c03f806b01c6 0xbc10285a70a66 0x18e0228079011a 0x1ae3a285df06b9) (w 0x2cdc19f8d930d91 0xcc067824106b6 0x2140b9808d047a 0xb3c0d38205041e)) (q (w 0xbc0318079037a 0x100410c4033808a 0x1acc60184c909ba 0x6f4019857f0256) (w 0x11403181a700f2 0x1e0401e4033805e 0xf600880330932 0x1d9c373806b0571))) (q (q (w 0xf40d3878109de 0x126426f8147005e 0xfa017c0110066 0x51c01e8205034e) (w 0xbc00880330932 0xce6438842805f 0xbc00888310932 0xfe06f8050807b)) (q (w 0x37c17b403d807a 0x147a031c0d9008b 0x13b407f86dd025a 0x1a1c18a82070f12) (w 0x30cc36488e71286 0x1ebc248867a80d7 0x103c205867906b6 0x30cc423899b11e2)))) (q (q (q (w 0xf403cc8e70dfa 0x77423b407f8022 0xc4c057822d045e 0x329c4b7824b0622) (w 0x18403e80830f1a 0x31c436486a300fe 0x20fc41d88311866 0x1e203fc02f0022)) (q (w 0xf4008807f0112 0xf4064885c807b 0x37d403587e280f3 0x44588813113e) (w 0x134147407f8192 0xf403c80c900fe 0x1e406f803c80f3 0x1e6064828e807b))) (q (q (w 0x1e404187d50289 0x51c26f849901be 0x153a01ec011007a 0x16046df86a30622) (w 0x27ea03cc24d18e2 0xddc4aa86630742 0x18f44e4408583be 0x44423803d0cde)) (q (w 0x23e06c82f68117 0x1f5c0ab8d1f1a49 0x1154355818f059e 0x171c0b9831707ce) (w 0xf4337863d01c6 0x33c2f840938116 0x24c44f8a010252 0x152c31e80e302e6))))) (q (q (q (q (w 0x22e102803d0116 0x23c4421840f0bc1 0x1fa4418854b00f2 0x211c01e866f1076) (w 0x162049c02f0022 0x305401e80930022 0x166045802f0022 0x65a031c04d00c6)) (q (w 0x31c40b986a31a46 0x13bc0d183990b22 0x19bc03180590116 0x348c57d4093807a) (w 0x24c0718a7502e6 0x103c63886d300c6 0x164619875911e2 0x353a049c03d0cde))) (q (q (w 0x227c06785f11a46 0xf42a580630126 0x337c273409380b2 0x20c6c0840a813b) (w 0x2140b9808f0143 0x1a8c398840f1412 0x29f423088f10dfa 0x19bc04e88e718e2)) (q (w 0x16401e808b005e 0x1864638403d80c6 0x21744588ceb00b3 0x22c0178011007a) (w 0x33c6ea403d8126 0x36468f82f680c7 0x12640a380df00c6 0x1e1201ec011007a)))) (q (q (q (w 0x1874032408589de 0xa8c0604065807a 0x23e122800e8117 0x207c12085b11b85) (w 0x1b2436d808f0542 0x1022047c1df1866 0x224c058409388ae 0x1bac4a985e8813b)) (q (w 0x20c406f863d129a 0x254c08740a38022 0x28c42b894d1766 0x30cc63489430e7e) (w 0x216406f824d11ce 0x28e01780111062 0xa2c36f80e30159 0x37c01780a3190e))) (q (q (w 0x442334027804e 0x346456d40af805e 0x37dc0268c871136 0xbc07180d9019e) (w 0x28c01380af01be 0x4401988308147 0x1343f74033805e 0xcc05180df00ca)) (q (w 0x443118c87004e 0x3640518027005e 0x103c35240278066 0x1963f7876d009a) (w 0x28e0d580e50dbd 0x4a4057c0cf1a31 0x5cc643889b09d6 0xf04041804d0ebe)))))) (q (q (q (q (q (w 0xbc06f80650146 0xcc06c80270066 0x37dc3f74027840a 0x301464386ea80cb) (w 0x1940268581129a 0xbc473894301be 0x301451940b18066 0x33b43b182a10fbe)) (q (w 0x13405888591136 0x9c01980df00ca 0x3640194027805e 0x18b43e64027804e) (w 0x370c00d85b102b2 0x1da4120824b0f1a 0xf200dcc330542 0xce008883100de))) (q (q (w 0x25ba032c04d00d9 0x196070806501b6 0x19400d8085008d 0xbc00888310066) (w 0xeba00dc03d004e 0x1de401b84a50942 0x186c2758d9d15b6 0x164c1f78851109e)) (q (w 0x81407181730c7a 0x3643fd40338036 0x38c05680df0686 0xcc01e801b0c7a) (w 0xde2ba81728067 0x1034207835b14dd 0x255c3fd83c10eda 0x1ee425480d907de)))) (q (q (q (w 0xcc1418037013e 0x38c0b9863d01be 0xf4013801b040a 0x1c5c04787ee8067) (w 0x1684017804d01be 0x364013801b0066 0x3640b540378036 0x168402680370d66)) (q (w 0x9c00d80df09de 0x2a5a01bc033007a 0x37c42787ef03ce 0xdc07184c7041e) (w 0xa82023c0270036 0x29c1a18317013a 0xbc0088c71008e 0xf401b820f0066))) (q (q (w 0x316a023c01b01b2 0xbd41678cb106b2 0x348428f87150da6 0x42c2f480cf0f1e) (w 0x1fbc2758699129a 0x83c06f802f109e 0x8a400d8037098e 0xbe01e8027008e)) (q (w 0x1c5418b86a118b5 0x24c0f180150ba6 0x37c01780170106 0x6c01b820f0066) (w 0x11c11481730afe 0x6c06c803d004e 0xad44de85e8802b 0x18c09380d91a3e))))) (q (q (q (q (w 0x5424c814701be 0xf5c0dc40158022 0x5400888470bc6 0x20740668dae8037) (w 0x34c253887900a2 0x38c0b980151102 0x1afc65140278036 0x9e00d80e3004e)) (q (w 0x5427787fd007d 0xb8c06687c2805f 0x87438c86df0dc6 0xbc01388c50516) (w 0x20e200dc01b01c6 0x4431e80278ef2 0x30cc36483a4805f 0x210402d88310036))) (q (q (w 0x210c00a8ba1005e 0x19c2ff401b8022 0xbe00a801100be 0x2ce2019c0e30035) (w 0x3bc6814037819e 0x1de420b86f30fb6 0x1cfc38588f1006e 0xf647386ef1866)) (q (w 0x1ec61b8d5919f9 0x106435488271bda 0x158c6904047802a 0x11c478803d019e) (w 0x5cc00a8c330d92 0x17e00d85930066 0x11c00a803711e1 0xa9a01bc0330036)))) (q (q (q (w 0xf45c9847b04ae 0x328c4f38559094a 0x1c8401b8419077a 0x30cc3bd870b0e7e) (w 0x13bc01981730ffa 0xce00d801500be 0x1d1c04081f517fd 0xa845bf8241059e)) (q (w 0x346444340378516 0x21f445b805f819e 0xcc0718173002a 0x1c6427740658036) (w 0x69c06f87fd0dbe 0xcc14580e300ca 0x36b200dc0150036 0xce1268dbf148e))) (q (q (w 0x2e8448f884700b6 0x4442180150036 0x212a036c0e300cb 0x72a037c0151a52) (w 0x14400a801b019a 0xc4c35c408580ca 0x6fc1518d390952 0x1604651891f1b5a)) (q (w 0x4404284191b7e 0x6c126806d02e6 0x54643884a810b 0x247c409820a811f) (w 0x23c049c419049a 0x21600d80850a96 0x23e00a836b1095 0x1aec172409d8036))))))))) (q (q (q (q (q (q (q (q (w 0xf8c10584a30ade 0x358c20c8ca31b5a 0x1a3c6df85810546 0x27e1268c330e7e) (w 0x250c35180b5013a 0x21430e88e718e2 0x6c008806d02e6 0x13e427a8cdc810b)) (q (w 0xff45e6824304f2 0x56c63486950376 0x2e1c48c87df07da 0x33b409087a1180a) (w 0x1c2c43e863d117a 0x31c435188591866 0x37c36f801502e6 0xa2c032801b00da))) (q (q (w 0xa7c3f0409d810a 0x1ac3ef8c05019e 0x37c36f809d1136 0x2164145887d00da) (w 0x194042880b1152 0xba00dc0150036 0xbe071801b040a 0x376441d87e90bed)) (q (w 0x20c45d082051082 0x5cc00d80150022 0xfe01f8065805e 0x31bc5f88ca31b5d) (w 0xbdc51687450482 0x69c06c80df019e 0xbc0b98015007e 0xe94690406d80ca)))) (q (q (q (w 0x1b24478803d093e 0x540b98c33008e 0x194067802f00da 0x7ac6018048807b) (w 0x1f9440380810eba 0x69c06c820501be 0xbc032806d007a 0x20e2017c01b002a)) (q (w 0x2e84107824d128e 0x38c00a80111062 0x27a01ec02f0036 0x31c44a186a3016a) (w 0x1874047801111ce 0xf40b9803f008f 0x247c423403f805e 0xbc00a80111742))) (q (q (w 0x4403780788093 0x5443a87f11096 0x1962a5801b040a 0x77c1028dd91181) (w 0x2d415183130336 0x14f436986a3184a 0x374c1ef8bbb0e2a 0x10640678a2d1be6)) (q (w 0x6c008804900ca 0xf40b9803f0a96 0x5cc023802f049a 0xfb2017c02f007a) (w 0x1f0c36f82e3180a 0x376441380cf01be 0x5446280e302e6 0x4401788430516))))) (q (q (q (q (w 0x31c43698036807b 0x44017884310b2 0x38c02f8172806f 0x44421887d116e) (w 0x1f6201fc02f002a 0x1d740f5800d17b2 0x38c36f87e50102 0xdc01f81a701be)) (q (w 0x210c1458015007a 0x210a006c011005e 0x83a01bc01101c6 0x263c090403d8036) (w 0x21f441387a107c6 0x226c1d38556807f 0xfc60287df007a 0x1f0c10288bd19da))) (q (q (w 0x5cc06f80cf0dbe 0xa2c43e800d006e 0x44017884310b2 0x1fca006c01b002a) (w 0x3a200dc7fb18b2 0x301417b402f819e 0x33c43f403781b2 0x4401fc499007b)) (q (w 0x2a72006c00d008f 0xc5c362804988f2 0x215202fc2a105ba 0x19600a884b1762) (w 0xa845bf824305b5 0x13bc1f98be480db 0x1d9c09581a70c72 0x44104883080df)))) (q (q (q (w 0x342bf806f001a 0x1ebc25b843c80df 0x340088847054a 0x34054832880f3) (w 0x3427f807b0a72 0x34146853900f2 0x1e3420d807280f3 0x1ce00a8011106a)) (q (w 0x21600a870b1925 0x23c420785e1125d 0x340678b37079a 0x1e403980e3002a) (w 0x1da4286805e80e7 0x17e61986c90e16 0x1fa03cc5ed00d9 0x1e4a03fc66101be))) (q (q (w 0x20d2047c7b50612 0x20ec039801500be 0x4442388310fd2 0x8446c88c7680bf) (w 0x2cdc3828a5d19f6 0xdc4a680cf01c6 0x1e3202fc05f01be 0x27600888311bd2)) (q (w 0x376420d855b0f05 0x23c0718173166e 0x23e04e8015019e 0x23c42e8de90f49) (w 0x200202fc07300be 0x1eec035407381c6 0x12dc47188290f52 0x216067808480d7)))))) (q (q (q (q (q (w 0xf52035c0cf00d5 0x213c42a885700d2 0x23e00a884b0f1e 0xfe008803f00bd) (w 0x1ac202fc1851749 0xec422e84390502 0x7cc4af884103aa 0x25bc49f802d0b32)) (q (w 0xf8c25a817301b6 0x2bcc235805f0f5e 0x1e3420d88f111de 0x20ec3f4812f0682) (w 0x1c2c41f8015106a 0x252400888311866 0x152202fc77d0e6a 0x3846f181730952))) (q (q (w 0x4406687af002a 0xf8c0708172813b 0x2740ac878d0836 0x1c2c02f80cd0f5e) (w 0x5400888351866 0x80c639405f80de 0x5ac0b7817b046a 0x18e406c822b02f2)) (q (w 0xfc023805f01be 0x1e0c54387be813b 0x14a4113409f8f6a 0x1f0404f82a106ca) (w 0x543d887b50f7e 0xa8403240a982e6 0x8fc2b482410316 0x3434025845717fe)))) (q (q (q (w 0x123c20784e50876 0x3425483e314ba 0x1df447c8c330e16 0x2a404088e70dfa) (w 0x1df44a488f90eee 0x1bc31e80e302e6 0xfc023805f019e 0x17a032c09d02b2)) (q (w 0x27601f804701c6 0x1ed43dc8c590f7d 0x2b625480568153 0x239c37e80b18152) (w 0x19404e81730167 0x1bc00a805f019e 0x5ca02fc03f008e 0x2e9c0f0406581a2))) (q (q (w 0x1df44a4883f00ca 0x17c0088015106a 0x19403c87ae80cb 0x11c61986c90e16) (w 0x20d441d87e91062 0x19602f8011002a 0x159453380d106fd 0x1d5c18581ad0432)) (q (w 0x2afc159857f002a 0x34008805b1962 0x72431e8b9c80f3 0x1e42278c391072) (w 0x1942a5857f1962 0xfc02f80470b9a 0x334008805b001a 0x1b24385806c80cb))))) (q (q (q (q (w 0x1943d78c330bda 0x20c43f4883b106a 0x17c02380150022 0x1b6c254888680cb) (w 0x1e4a036c7f30f56 0x30cc364884b048a 0x2f5c3ca4079802a 0x106c1f1809e813b)) (q (w 0x301403c809d00d2 0x2524619870b00da 0x3640b980150efa 0x132c2f7406d81c6) (w 0x169456a859513be 0x5c602862b09de 0x33c071806d0afe 0x36401f800d008e))) (q (q (w 0x37c02f801500ca 0xd7c1e7405f80ca 0x15442d184590032 0x257c42085530be6) (w 0x2a3441c80fd0c7a 0x15a43c581d50ec6 0x1d3c31886350c0a 0x1b243b488f90e6a)) (q (w 0x1df43bd8241059e 0x20fc6348c771866 0x16c3e6806f062a 0x1fa441d8499106a) (w 0x6600a80111062 0x19600a831d1095 0xfc02f80cf0031 0x20b4167806480db)))) (q (q (q (w 0x1792032c0150fa6 0x103c27f85390056 0x3400a8b8f0792 0x11c071806502e6) (w 0x1b401f805f0032 0x31dc167831c8033 0x20c402f87cd062a 0xae0088499007e)) (q (w 0x18c43b782ad0c6d 0x264c032c00d1602 0x24b44a68c77059e 0x38c015406d8c7a) (w 0x1e654587d280df 0x221c3df836105b5 0xb3c16680cf04e6 0x1f6c1b280aa813b))) (q (q (w 0xef404e818b1516 0xb3c032849f00f2 0x31a463b82470486 0x1c2c0378173129a) (w 0x1d3c3be88f91866 0xac03680150ef6 0x11c01f805f0032 0xc5439b8cb08033)) (q (w 0x44418805b0f9a 0x38c0e9402b801a 0xfc00a863d09de 0xaa02dc00d0032) (w 0xfc02f801901c6 0x31a42d2886c80cb 0x544a685a103a6 0xac02d8065001a))))))) (q (q (q (q (q (q (w 0x11c01f805f0032 0x13ac18b861e8033 0x20c400c820f1072 0xae00888470022) (w 0xaa01fc019041d 0xfc03f405b81c6 0x16c0158c330e16 0xde06f803680b7)) (q (w 0x30cc015803f010a 0x16c00c858e80bf 0x16e02f802b001a 0x1ca032c0190409) (w 0x19410d8a5d00d6 0x17c4968c710cda 0xae02d803f0056 0x1e3c1d384eb1209))) (q (q (w 0xba02dc84f10ae 0xac0088499006e 0x44015849900c6 0x126441883430057) (w 0xbe008803f1072 0x12c425484110899 0x298c38384d9096a 0x1ec42758adb0ef2)) (q (w 0x25442b88e7074e 0x54428884b109e 0x6401f8047040a 0x3643cc8746806f) (w 0x2dfc12082cf033a 0xfc06180470542 0x340178019040a 0x17e0158c330d92)))) (q (q (q (w 0x19c02d4037806e 0x6401f8047040a 0x1fba031c0151096 0x5cc04780df180a) (w 0xfc00c820500c6 0x162031c02f01b2 0x30cc3b483170b6e 0x18c02cc0a703be)) (q (w 0xfc02382050022 0x18e01b80190056 0x3406f8c05002d 0x212a006c02f0056) (w 0x3402c801500b6 0x4401b80d900c6 0x11c00c802f040a 0x1422006c03f0056))) (q (q (w 0x213c0fc8c77068a 0x253401f802b008e 0xbe02f8015801a 0x253405385b70c41) (w 0xbc6198769002a 0x641028011001a 0x3601f802b008e 0x18fc006401185f2)) (q (w 0x66320800c802b 0x32015c1230019 0x434006402f823e 0xfe08d800c806f) (w 0x32023c30d0019 0x7a4006405987e2 0x17e0f8800c80b7 0x32031c1ef0019))))) (q (q (q (q (w 0x265c0064065864e 0x1b6598800c80d7 0x32037c95d0019 0x1d6c0064073852a) (w 0x2165fb800c80ff 0x32047c7730019 0x26ac006409588a2 0x27e5f9800c813b)) (q (w 0x32053c9ad0019 0x1fdc00640ab853a 0x30649c800c816f 0x32029c0530019) (w 0x69400640c39012 0x32e29b800c818b 0x67a069c80d0019 0x312400640118022))) (q (q (w 0x35e154800c81ab 0x3206ec9850019 0x34b400640298052 0x3be0d0800c81cb) (w 0x1f7a006c0bf0019 0x2fe40588a906e6 0x1c4a03ccca300f1 0x2e8401340c98192)) (q (w 0x20e42928834804f 0x175452f40f7907e 0x22641d685290c2e 0x227c3fc8893112e) (w 0x31c4369883910e6 0x1df447c8c330e16 0x16c07780d281fb 0xc4012872c81df)))) (q (q (q (w 0x54018c0c3011a 0x3fe06b80190187 0x298a082c36d1181 0x4162218105074e) (w 0xe1438085cd01fa 0x1bb4619870b003e 0x35c00a877b0e9e 0xc207fc01901fe)) (q (w 0x15c00f403181ae 0x41e06b80150062 0x129c28b84430bf9 0xc9400f8107108a) (w 0x35c00a80ff0062 0x2972018c0590032 0x51c34440ff966e 0x606f8000820f))) (q (q (w 0xbc01f80df0191 0x30a000c0310002 0x6c36d403181ae 0x34c0f980810037) (w 0x7c05680a9018e 0xc406b88e70dfa 0x162040c0590032 0x20437e80cd0162)) (q (w 0x35c00f803111ce 0x306426b40318032 0xbc01b80fb00d6 0x3340584081807e) (w 0x17e02f8c2a8153 0x1cdc058c0d90e8d 0x17c0728047061e 0x90443080468187)))))) (q (q (q (q (q (w 0x30a03fc07f00a6 0xc402f807f01be 0x20449e405f8002 0x1c1c1208bff010e) (w 0xbc06b88e718de 0x3bc02c82cf007e 0x17c017803f0162 0xf400080310032)) (q (w 0x3dc42040018062 0x2d643d187b48063 0x1f5c69e8a6880bf 0x2ac032827080ff) (w 0x37c00d826e810f 0x25e427d8afe8157 0x1c9a058c8470f9a 0x2dac01a806f0172))) (q (q (w 0x13bc2f580a70616 0x29e000801500b2 0x2e6046871100dd 0x402d82df02f1) (w 0x1ba061c03f005e 0x23a043c341010e 0x209c076407b80f6 0x2e40be8019010e)) (q (w 0x1ec0c1805b0186 0x41c00080d70052 0x35c00080290186 0xe4058408780b2) (w 0x20e201cc30f00ca 0x11c139868b0d4e 0x31c435b86070072 0x16740628019003e)))) (q (q (q (w 0x16c01a82390316 0x52a01ac0d70052 0xd4063806f00ca 0x1ec053800702f2) (w 0x5f402d87990186 0x35c00080290306 0x82003c059010e 0x1d7400a808d09de)) (q (w 0x69c06b802900b6 0x602c8001000e 0x22d2003c6e513a5 0x256411640218116) (w 0x12e447240298efa 0xc04211808b0aee 0x9345ed89130b02 0x31c436988e71286))) (q (q (w 0xd62d98c330e7e 0x25e46ec81d111c9 0xe65f68847003e 0x36fc2c0873f0115) (w 0x16dc024405b9866 0x2bf43128331151e 0x1d6447389430a1a 0x1b4c16e8c330ed2)) (q (w 0x22a2024c60718e2 0x1be29e853f0602 0x4452e869b0945 0x70c0cd85b90c96) (w 0xa8c04583211116 0x18746df8581049a 0x1cfc0378c710d46 0x1842008c0011866))))) (q (q (q (q (w 0xb3c06081af02fe 0x27aa037c0011b7e 0x5fc32e407b8862 0x21e06083d1035e) (w 0x379a045c0f1113d 0xca046c16702d2 0x272019cca3093e 0x2232047c06b0dba)) (q (w 0x2a2019c8710066 0x1c22053c8e70dfa 0x36c054c6df1b16 0x2c663886d30002) (w 0x17c16a84190f85 0x24b408a802711de 0x2c403880b70032 0x19c0008c710da6))) (q (q (w 0x6b2013c01f01c2 0x51202fc7e504be 0x2058c0710222 0x122400a84ef00be) (w 0x8c1dd4027804e 0x9e00a84ef004e 0x2de00c877907d5 0x58c2ec820b199d)) (q (w 0xa43e5873f0856 0xa64138a331866 0x18c40ea8643008d 0xb3c30e8a570052) (w 0x28cc3f08c6f061e 0x152c05b80090e7a 0x13bc01388270002 0x17a014c0e1002a)))) (q (q (q (w 0x400a802909de 0x33464a87c2816f 0x31bc2b4841d05aa 0x1cfc05b825f0e46) (w 0x5427780291866 0x9e00080271466 0x2a9c24f80790805 0x36c14380d1072a)) (q (w 0x250c0338115059e 0xa663886d311ce 0x1fec3f98dcd0dbd 0x2ebc148843480f3) (w 0x1e4063801f1286 0x250c00c80290162 0xa6000802711ce 0x38400f8019014d))) (q (q (w 0x18c2014c0270052 0x1cc321817f073a 0x11c5c58009016f 0x1fac0ea830f059e) (w 0x28cc01380970fc2 0x11a05cc0010052 0x75418782cf016e 0x1404b87e10fd6)) (q (w 0x9c0148a330172 0x279c5ac40058002 0x239c05f89430b02 0x3ec0158037125a) (w 0x160008005004f 0x104a014c0a30001 0x3014529815b0022 0xb447389430576)))))))) (q (q (q (q (w 0x1a466781c28023 0x8bc15182010856 0x53c3f0833f0f96 0x62c0088a33104e) (w 0x5400c80850fca 0x250c2a5861d0052 0x30cc39f86d311ce 0x38c63886a3016a)) (q (w 0x36406f8001000a 0x5fc3b74011800a 0xb3c02980c10c22 0x3142014cc05022a) (w 0x209c0a7803300de 0x38c00c80790052 0x36447389430dde 0x140088c710da6))) (q (q (w 0x9c00280df0002 0x20c30940058002 0xd460440118202 0x5dc0bc8161002a) (w 0x436386df02f6 0x110c6e88796804f 0x24b41ad826d0772 0x55c39e89430da6)) (q (w 0x13bc4738c711466 0x37402680b109c2 0x4400f8027002a 0x46002854b0002) (w 0x9e00080850e81 0x35400a805b135d 0xa2c1268c690a96 0x7c1b384828053)))) (q (q (q (w 0xa400c802d818e 0x1a8c05a824d18de 0x44145802718e2 0x46002861d0002) (w 0xdec01180850acd 0x1e9a008c0050022 0x45416a87c31b16 0x1e00387ca8047)) (q (w 0x3540688023078d 0x5b40b780468047 0x1cc321869c804f 0x7540034029808e) (w 0x1fac18782cf0052 0x18040118a330fc2 0x31c44a186d30032 0x44002800111ce))) (q (q (w 0x35405880a8800f 0x2944c0852c8047 0x37944d7892d0a52 0x13427080f502ae) (w 0xb3c013801501ba 0x8c3f087eb061e 0x239c63889430da6 0x440028001000e)) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(2,1121528262435954720),(3,616566681828604732096480436256),(5,98967590600843),(6,6678442016945235763340),(7,657604719695413264),(8,75264487748597626526654496),(9,463901001343180814),(10,235),(11,9187564043220945027206),(12,219),(13,6937153602761000445073492785651799),(15,14362787926),(16,61149234459442074659741255117815808034),(19,846761402140016774),(21,1794203),(22,594277113210177728745239420960),(23,1269899),(24,7342811701981568587536459180195882),(27,1286299),(28,62480855824154475146498978643362365472),(30,1499169),(31,1269907),(32,1728719),(34,136351723962506),(35,103366039781530),(36,2454456322104574199572809596026912),(38,14698537099),(39,1121528812863619241),(40,1117024664419754118),(41,16711606451),(42,936862535705043083),(43,8486484171882576412759),(44,114),(46,4746653354684074017435684610555951),(47,616563963369094326633490333743),(49,11611234443),(50,12684992669),(51,14429692049),(53,10402971738),(54,100065961099318),(57,6936795525814429106322),(58,579425458335449234233570484240),(59,75264524570040276549542003),(61,72845418363030383189123208),(63,96722109052231582134755360),(64,12766128768946921168983),(66,227),(67,616566985831082195159677296687),(69,12987624840453933432864),(70,203417772253219),(71,10402971728),(72,871582331249684748320582844448),(73,9150094023398225469472),(74,136349844815992),(77,74961444416261848979669079),(78,10402971676),(79,131951798304880),(80,12618509808948608696407),(83,8486484171883918811223),(85,846820508149536207484262367347),(86,8486484171882576404505),(87,1080981570594930777),(88,963870386151366795),(89,8486484171885059661911),(90,166042362306595),(94,14228750536),(95,1080949679992340506),(96,136901547188390),(101,10402971681),(106,13892821137),(110,13892845707),(114,100617327558790),(116,10201727009),(120,193520154116128),(124,119861129486422),(126,5030617007165278159206472533884960),(127,1117010365533356064),(129,136903762043084),(130,5030616972404749658110667176665120),(146,704545),(152,9187577545776375971992),(153,69521167385394293544247343),(164,127248593081348227167084599),(176,80273610948643),(186,132505044304017),(187,92918531571846),(188,95117554827398),(189,99515601338502),(217,8892384585907574980655),(230,119860794458144),(231,1121515067826962569),(233,75264524642109967228846195),(272,1103501769634365555),(273,8855473083357954768943),(295,15436816583),(309,797231703320035375),(311,12282052694),(315,98967590625448),(323,9187460449436949430387),(325,16107331696),(333,616564870211051010642616639692),(338,136351656902713),(346,657604719695413281),(379,1116993322700849286),(402,15704342561),(406,3691380761),(424,66526627758105),(441,450378656582443034),(442,30226503153601754792476697),(448,66528171745367),(450,106394622693045901615284256),(456,9150666024530091565088),(459,74962256181103973447884832),(461,74962256289203565623631904),(476,5839142982),(481,1035945572240769113),(494,113813212414094),(508,12322906976431257542670),(511,9150666024533783085144),(548,114363102224523),(555,1085496168627699915),(575,1630414673122517090),(579,75263749811297729922900116),(585,188022327492678),(587,297135835857889432578000748568),(588,12214255649),(604,3689767689093768347682),(607,1121528812796452979),(608,1540294300586934359),(617,126453501706273),(623,1761313),(624,117659959230603),(631,15705333875),(641,14832844956),(649,34760565381070958293868591),(658,109412029908202684592807978),(696,1441218403963764753),(700,616566985868110800645122334872),(704,62126433886240),(789,75264524642109967228846224),(793,206724829847640),(801,1103481976277581939),(802,193528072994848),(812,8486466158039661658246),(814,1121523862913581171),(827,3514641),(833,32342566095827116572925966),(849,3547439),(855,1085496166949920910),(857,1121528813870399654),(859,3547447),(867,80273610948709),(873,3547457),(877,1035908187906162790),(879,1080944184179867760),(886,1666451723256750181),(887,3514703),(894,3514711),(899,3514715),(920,3416427),(928,69823804979453883109654575),(935,3449203),(944,1121523315976560841),(946,74962293200719307437867208),(957,420),(962,75264524655623515695136815),(982,968354193495605302),(987,1053939631060500527),(995,1116992773346951200),(1010,8523413693231168536710),(1017,927821796849270862),(1021,981864992377716826),(1026,62129588273200),(1034,8634058125577939419334),(1044,1116978479696125980),(1058,1117012560395837527),(1087,1245217),(1132,1117024659184681049),(1139,428),(1143,6174670880),(1144,5906235424),(1162,1080983767806247005),(1174,14631010397),(1182,963850593868234838),(1185,3514721),(1195,8043438020307035308110),(1207,819735405792378934),(1208,1116992773615460380),(1224,819739254083076150),(1235,3221487645),(1239,128653330300989),(1254,8634058125027579117706),(1273,50583642456090),(1279,170427993604121),(1305,131951059410991),(1321,87971266175115),(1322,12282052632),(1325,66528171720760),(1326,6174736416),(1332,175925618802717),(1342,416),(1355,8486466158589753491595),(1363,8486475169637500305608),(1365,8486466158589753508040),(1389,6107627552),(1402,100616790687878),(1403,1121528814071259185),(1435,136353804386393),(1436,963883580156223566),(1459,119856431865872),(1473,106394622792062421254275089),(1493,927827294809628700),(1495,12987489696179013943328),(1511,1117024661197946937),(1538,10537279627),(1540,1053941280395296874),(1542,8486430115490425069607),(1548,8043483057952845250653),(1561,413),(1563,119860592615502),(1577,1062963870932803631),(1588,4026925088),(1591,3758489632),(1592,432),(1598,113259361976353),(1608,30789479956497),(1609,106394622693045905977901088),(1611,1121528812259319953),(1618,1116992772810154000),(1619,96723215973965194959642656),(1625,50032946708506),(1629,544997681010171936),(1647,128657491050589),(1691,1117024663345430617),(1693,1117012562409136157),(1694,981868287690743863),(1698,1360149213027319846),(1738,1121528812863561843),(1742,517964540790104090),(1748,12684034080),(1759,62126165450784),(1770,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x26bc32c852908fd 0xa2c2c080d500fa 0x5400c8021005a 0x2d42c0824d1b7e) (w 0x29f4351873f0e62 0x406d8c711866 0xa2c00880050c3a 0x644e64007800e)) (q (w 0xc0448025002a 0x1600280070007 0x2974220832d092d 0x32cc12684231b3a) (w 0x23c3638c1913e6 0x3ec036806b013e 0xac01f8037005e 0x160419187d6800f))) (q (q (w 0x7c49680bf1b3a 0xac01b80fb01c2 0x430e8005000e 0x24546ce889a800b) (w 0x35140ea8046800f 0xb3c060818b0596 0x42c08dbf061e 0x3c2008cc710d46)) (q (w 0x250c008889b015e 0x1400c80e311ce 0x866ce893c8023 0xfc0358c1901c6) (w 0x3ec017802b006e 0x1600280df0022 0x17c402851b00ad 0x93400a8085064a)))) (q (q (q (w 0x51400e812509be 0x1c43d04011828e 0x7400886df02aa 0x21fa008c147028a) (w 0x400c8011018e 0x31c15a4011800a 0x374011c07d01d2 0x51c0a2801d0022)) (q (w 0x1c1c0404011800a 0xdc6ea88e7019a 0x42012c1250056 0x160028025007a) (w 0xe6c2a58093072d 0x23140248c6e8023 0xe5c2a58011179e 0x31c435180b50736))) (q (q (w 0x88a008c001000a 0x13bc15287411b7e 0x14000801501a2 0x34ec5c140298022) (w 0x25c45e78ca51976 0x28cc0ab8c6f0122 0x7c06e80b109c2 0x1f1a016c8e71286)) (q (w 0x9c145824d018e 0x641c8830f005a 0x4400280010052 0x27a008c0110006) (w 0xa604a806d1976 0xb612680cd0f8d 0x7c52e80d111b1 0xa40168007122a))))) (q (q (q (q (w 0x4407d802b006e 0x11a003c0050002 0x21c2008c0e515ea 0x24c44088730702) (w 0x407180510a96 0xa600c8007000a 0x38c4468d370981 0xb644d88e70dfa)) (q (w 0x1c00280190052 0x160418780108053 0x28407c40118002 0x2cdc4788a5d081e) (w 0x1bf40718011019e 0xa400c800511ce 0x1400c802d000e 0x4600380df000e))) (q (q (w 0x44017803f0089 0x2012003c005000e 0x93400a83250a36 0x400c877b0292) (w 0x1c24c8005024a 0x4469b83fe8023 0xf400384df000a 0x4cc3d64005800e)) (q (w 0x1e140004007802e 0x225c1ba87be8023 0x1ed2014c8a11006 0x1f02016cc0d13fe) (w 0xb0c69e82d50a4a 0xc40168029032a 0x29f43988c710d6e 0xbc415580468053)))) (q (q (q (w 0x13c11082870262 0x23bc24f840f154e 0x1ee2016c4bf14ba 0x26447883f901d6) (w 0x92c20d80691922 0x24b466f8c0516ce 0x239c3778677186e 0x5401481d5005a)) (q (w 0x54277801101a2 0x640028001000e 0x542898c08800f 0x5e43f9896f0db6) (w 0x400b817b02ee 0x19441918baa802f 0x18c4496860511de 0x30cc3b480f302ae))) (q (q (w 0x194c2d88c528053 0x103c5d58323134e 0x30cc3b4892d11de 0x31a457b800a805b) (w 0x34039830f00ca 0x514021803b005a 0x7c02b849f0052 0x2c400a84ef0c56)) (q (w 0x1e0c20d8bae801b 0x250c056800d0f6a 0x13bc315801f11ce 0x7c00b80b1002a) (w 0x140008019000e 0x13bc00880b2800f 0x36c00f8019002a 0x1e0028007018e)))))) (q (q (q (q (q (w 0x24b452e8a691051 0x250c1528c9300ce 0x34463886d311ce 0x1f92006c0070032) (w 0x4141c240178366 0x5c473894301fa 0x13bc006801f0dda 0x643bd874f002a)) (q (w 0x1c00285cd0002 0x7c59b809a800f 0x44053400d819a 0x7c00c84ef000a) (w 0x34003801501c2 0x1e003801901c2 0x294c0ad892d01fd 0x38c003400d980a))) (q (q (w 0x18c6d480468053 0x36402980ab0016 0xb9c17488e70dfa 0x40e98087059e) (w 0x1c00a801909de 0x324a016c029000a 0x33c06c82f7001a 0xa401688e71286)) (q (w 0x1c06f80070032 0x1dc1588486800f 0x325c0e7807b0016 0x15428180bd0eca) (w 0x126c06d805d009a 0x5d41ad8371049e 0x35403e80d10862 0xa600084ef0e82)))) (q (q (q (w 0x112413b842900ed 0x190c2c5804700c6 0xb3c18786310c6a 0x1d41258c9118d2) (w 0x1d041ad824f00ba 0xb606d800109de 0x127c1ee8adb12ad 0xfbc016849d0206)) (q (w 0x5400280290032 0xb6003804101b6 0x1e943c18b6706a1 0x34401682a51922) (w 0x1400080290032 0x20e2014c007002a 0xee400c844300fe 0x5d40a2835b02b6))) (q (q (w 0x31c436980d500fa 0x1914205402d803e 0x1abc0ab8383125a 0xc64738943028a) (w 0x264400780130db5 0x39c01880610106 0x9ac10a8046801f 0xf842c585e50f6e)) (q (w 0xe0c40a8aab08ae 0xd3414d8d948027 0x2ec5d7840f0026 0x440078009018e) (w 0x239c4a184ef0002 0x14014802d003e 0x2600380150032 0xd6c0ab81cd0815))))) (q (q (q (q (w 0x9c24980dd0106 0x329c422830f0886 0x173400080390292 0x1d6463886d31286) (w 0x1dec002802d1866 0x6447386fd0012 0xa4073801f000e 0x442a5800e8023)) (q (w 0x14014802d0002 0x3e00380150032 0x2cdc1528a5b0115 0x64004800f018e) (w 0xc01488e71286 0x12a456d4003800e 0x3641378a550ff6 0xb242bc865c8013))) (q (q (w 0x3e35987610afe 0x92c2b884b918d1 0x23c40468b67084a 0x22c319800d14ba) (w 0x250c36987590e9e 0x239c6388c330ef6 0x1940af400d966e 0xba421880470016)) (q (w 0x21c54b804b05ce 0x14c00786af0cb2 0x2406e8083001a 0x1400080e3019e) (w 0x1c00a801909de 0xe00180df0006 0x274363816106e5 0x1e01f802f01f6)))) (q (q (q (w 0x36743fc83730fad 0x1c0014009925a 0x1bb4004400781c2 0x3ec00f877b0e9e) (w 0x1c001802b006e 0x1ac60c80208013 0xfc003800901be 0x3ec017802b006e)) (q (w 0x1c407440038006 0x5c002400785ee 0x51400a84ef003a 0x400184df028e) (w 0x33c0e980068013 0x137c002800901b2 0xc0a38145003a 0x134a002c01509de))) (q (q (w 0x1e0928c7d0d06 0x31c1e185131671 0x126400380b10036 0x74030812509be) (w 0x15c01e8147028a 0x239c37e8019000a 0x4940008015064a 0x600180250006)) (q (w 0x3740a2801d0045 0x3340654005828e 0x400280371baa 0x590006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h62 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4004,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z1991,(R u125 Z2956 125)⟩,⟨⟨(R u79 Z340 79),Z4112,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1254,(R u98 Z2160 98),Z3445⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R (R Z2376 u112 112) u126 126),Z3726⟩,⟨(R u82 Z909 82),(R Z1795 u97 97),Z2679,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u48 Z2026 48),Z3091⟩,⟨⟨Z395,Z4141,Z395,Z395⟩,(R u18 Z1297 18),(R u48 Z2224 48),Z3540⟩,⟨(R u79 Z659 79),(R u62 (R u32 Z1515 32) 62),(R (R u48 Z2459 48) u64 64),Z3787⟩,⟨Z951,Z1852,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4045,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,Z2070,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2258,Z3593⟩,⟨(R u79 (R u75 Z755 75) 79),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 Z997 82),Z1894,Z2783,Z3935⟩⟩,⟨⟨⟨Z300,Z4081,Z300,Z300⟩,Z1214,(R Z2116 u97 97),Z3325⟩,⟨(R u79 (R u75 Z556 75) 79),(R u32 Z1412 32),(R u125 Z2322 125),Z3641⟩,⟨Z830,Z1754,(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨Z1043,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),Z2968⟩,⟨⟨(R u79 Z344 79),Z4118,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1264,Z2170,Z3488⟩,⟨(R u79 Z645 79),(R u125 Z1482 125),(R u63 (R u48 Z2385 48) 63),Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z2690,Z3899⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1141,Z2040,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R u18 Z1306 18),(R u48 Z2230 48),Z3560⟩,⟨Z674,(R (R Z1548 u96 96) u126 126),Z2499,Z3794⟩,⟨Z962,Z1867,Z2736,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1188,Z2083,(R u62 Z3196 62)⟩,⟨(R u75 Z541 75),(R u75 Z1375 75),(R Z2270 u112 112),Z3614⟩,⟨(R u48 Z790 48),(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),(R Z2804 u126 126),Z3942⟩⟩,⟨⟨⟨Z310,Z4093,Z310,Z310⟩,Z1227,(R u34 Z2125 34),Z3335⟩,⟨Z565,Z1429,(R u48 Z2331 48),Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,Z2647,Z3873⟩,⟨Z1051,(R u98 Z1944 98),(R Z2911 u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R u82 Z1108 82),(R u48 Z2013 48),Z2994⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1274,(R (R Z2195 u11 11) u59 59),Z3495⟩,⟨Z650,(R u32 Z1501 32),(R u63 Z2396 63),Z3762⟩,⟨Z926,(R u98 Z1826 98),Z2699,Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R u48 Z2236 48),Z3575⟩,⟨Z712,(R u32 Z1617 32),Z2525,Z3803⟩,⟨Z967,Z1877,Z2753,Z3924⟩⟩,⟨⟨⟨Z275,Z4057,Z275,Z275⟩,(R u32 Z1196 32),Z2093,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u79 (R u75 Z545 75) 79),(R u32 Z1395 32),Z2276,Z3618⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),Z2875,Z3947⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4103,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1234 u96 96),(R u34 Z2134 34),Z3380⟩,⟨(R u75 Z595 75),(R Z1441 u96 96),(R u62 Z2339 62),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,Z2655,Z3878⟩,⟨Z1063,Z1959,Z2922,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),(R u48 Z2019 48),(R Z3012 u126 126)⟩,⟨⟨Z378,Z4128,Z378,Z378⟩,Z1287,(R u75 Z2205 75),Z3521⟩,⟨Z654,(R u62 Z1507 62),(R u48 Z2450 48),Z3773⟩,⟨Z937,(R u98 Z1836 98),Z2710,Z3910⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2063 u112 112),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4155,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1337,Z2247,Z3582⟩,⟨Z721,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2541,Z3813⟩,⟨(R u18 Z974 18),Z1886,(R u62 Z2767 62),Z3930⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,(R u32 Z1202 32),(R Z2111 u97 97),Z3318⟩,⟨(R u79 (R u75 Z550 75) 79),Z1404,(R Z2300 u61 61),Z3633⟩,⟨(R u79 Z805 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623,Z3858⟩,⟨Z1027,(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z333,Z4108,Z333,Z333⟩,Z1242,(R u98 Z2152 98),Z3399⟩,⟨Z617,Z1447,(R u48 Z2344 48),Z3718⟩,⟨(R u82 Z902 82),Z1790,Z2670,Z3882⟩,⟨Z1072,(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z1997,(R Z2962 u123 123)⟩,⟨⟨(R u79 Z341 79),Z4114,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1256,(R u98 Z2161 98),Z3446⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R (R Z2378 u112 112) u126 126),Z3733⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),Z2680,Z3895⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4026,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1129,(R u48 Z2028 48),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z399,Z4142,Z399,Z399⟩,(R u18 Z1299 18),Z2226,Z3543⟩,⟨(R u79 Z660 79),(R u62 (R u32 Z1516 32) 62),(R (R u48 Z2460 48) u64 64),Z3789⟩,⟨Z952,Z1854,(R (R Z2726 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1184 32),Z2076,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2259,Z3595⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u82 Z998 82),(R Z1899 u97 97),Z2795,Z3936⟩⟩,⟨⟨⟨Z303,Z4083,Z303,Z303⟩,Z1215,Z2117,Z3327⟩,⟨(R u79 (R u75 Z557 75) 79),(R u32 Z1413 32),(R Z2324 u111 111),Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),Z1756,(R Z2643 u119 119),Z3864⟩,⟨Z1044,(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),(R u62 Z2972 62)⟩,⟨⟨Z345,Z4119,Z345,Z345⟩,Z1265,Z2172,Z3489⟩,⟨(R u79 Z646 79),(R u125 Z1491 125),(R u63 (R u48 Z2388 48) 63),Z3758⟩,⟨Z917,(R u34 Z1810 34),Z2691,Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4030,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2041,Z3113⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R u82 Z1316 82),Z2231,Z3561⟩,⟨Z690,(R (R Z1549 u96 96) u126 126),Z2511,Z3799⟩,⟨Z963,Z1868,(R u125 Z2744 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4053,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1190 32),Z2086,(R u62 Z3197 62)⟩,⟨(R u75 Z542 75),(R u75 Z1381 75),(R Z2271 u112 112),Z3615⟩,⟨(R u48 Z792 48),(R u34 (R Z1729 u2 2) 34),Z2594,Z3833⟩,⟨(R u82 Z1008 82),Z1905,(R Z2805 u126 126),Z3943⟩⟩,⟨⟨⟨Z316,Z4095,Z316,Z316⟩,(R Z1229 u96 96),(R u34 Z2128 34),Z3337⟩,⟨Z585,Z1430,(R u62 (R u48 Z2332 48) 62),Z3680⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,Z2652,Z3874⟩,⟨Z1052,(R u98 Z1948 98),Z2912,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),Z2014,Z2995⟩,⟨⟨Z359,Z4125,Z359,Z359⟩,Z1282,(R (R Z2196 u11 11) u59 59),Z3496⟩,⟨Z651,(R u32 Z1502 32),(R u63 Z2399 63),Z3763⟩,⟨Z934,(R u98 Z1827 98),Z2700,Z3906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2053,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u48 Z2240 48),Z3577⟩,⟨Z718,(R u32 Z1618 32),(R Z2537 u97 97),Z3805⟩,⟨Z969,Z1880,(R u62 Z2755 62),Z3926⟩⟩,⟨⟨⟨Z276,Z4058,Z276,Z276⟩,(R u32 Z1197 32),Z2096,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u75 Z546 75),(R u32 Z1399 32),Z2281,Z3619⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2878,Z3949⟩⟩,⟨⟨⟨Z329,Z4104,Z329,Z329⟩,Z1235,(R u98 Z2145 98),Z3384⟩,⟨(R u75 Z597 75),(R Z1443 u96 96),(R u62 (R u48 Z2341 48) 62),Z3703⟩,⟨(R u18 Z894 18),Z1778,Z2656,Z3879⟩,⟨Z1064,Z1962,(R (R Z2933 u59 59) u61 61),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),(R u48 Z2020 48),(R Z3016 u126 126)⟩,⟨⟨Z379,Z4129,Z379,Z379⟩,Z1288,(R u75 Z2211 75),Z3525⟩,⟨(R u79 Z656 79),(R u62 Z1509 62),(R u48 Z2453 48),Z3774⟩,⟨Z941,(R u98 Z1837 98),Z2719,Z3911⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4042,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4156,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1341,Z2252,Z3587⟩,⟨Z722,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u18 Z981 18),Z1887,(R u62 Z2768 62),Z3932⟩⟩,⟨⟨⟨Z288,Z4062,Z288,Z288⟩,Z1205,(R Z2112 u97 97),Z3319⟩,⟨(R u79 (R u75 Z551 75) 79),(R u32 Z1406 32),(R Z2302 u61 61),Z3635⟩,⟨(R u79 Z808 79),Z1746,Z2630,Z3859⟩,⟨Z1032,(R u34 Z1923 34),(R (R Z2884 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4109,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1247,(R u98 Z2154 98),Z3437⟩,⟨Z618,Z1455,(R u62 (R u48 Z2345 48) 62),Z3719⟩,⟨(R u82 Z903 82),Z1791,Z2671,Z3883⟩,⟨Z1074,(R Z1983 u55 55),(R u125 Z2943 125),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z342,Z4116,Z342,Z342⟩,Z1259,(R u98 Z2163 98),Z3449⟩,⟨(R Z639 u15 15),(R (R Z1473 u31 31) u61 61),(R (R Z2379 u112 112) u126 126),Z3735⟩,⟨(R u82 Z912 82),Z1799,Z2681,Z3896⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4027,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1130,(R u48 Z2029 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R u18 Z1302 18),(R u48 Z2228 48),Z3546⟩,⟨Z669,Z1532,(R (R u48 Z2461 48) u64 64),Z3791⟩,⟨Z960,Z1860,(R u125 Z2731 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4047,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,Z2077,(R u62 Z3194 62)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2265,Z3596⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u82 Z999 82),(R Z1900 u97 97),(R Z2800 u126 126),Z3937⟩⟩,⟨⟨⟨Z306,Z4088,Z306,Z306⟩,Z1218,(R u34 Z2119 34),Z3328⟩,⟨(R u75 Z558 75),Z1418,Z2329,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z1046,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R u62 Z2978 62)⟩,⟨⟨(R u79 Z346 79),Z4120,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1267,(R Z2191 u59 59),Z3491⟩,⟨(R u79 Z647 79),(R Z1494 u95 95),(R u63 (R u48 Z2390 48) 63),Z3759⟩,⟨Z922,(R u34 Z1811 34),Z2696,Z3901⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),Z2043,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u82 Z1323 82),Z2233,Z3572⟩,⟨Z694,(R (R Z1550 u96 96) u126 126),Z2512,Z3800⟩,⟨Z964,Z1874,(R u125 Z2746 125),Z3922⟩⟩,⟨⟨⟨Z244,Z4054,Z244,Z244⟩,(R u32 Z1191 32),Z2088,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u79 (R u75 Z543 75) 79),(R (R Z1389 u95 95) u123 123),(R Z2274 u112 112),Z3616⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1735 98),Z2597,Z3835⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2859,Z3944⟩⟩,⟨⟨⟨Z319,Z4097,Z319,Z319⟩,(R Z1232 u96 96),(R u34 Z2131 34),Z3339⟩,⟨(R Z588 u11 11),Z1436,(R u48 Z2333 48),Z3684⟩,⟨(R u82 (R u65 Z862 65) 82),Z1768,Z2653,Z3875⟩,⟨Z1053,Z1955,Z2920,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),(R u48 Z2016 48),Z3001⟩,⟨⟨Z362,Z4126,Z362,Z362⟩,Z1285,Z2198,Z3498⟩,⟨Z652,(R u32 Z1503 32),(R u48 Z2446 48),Z3764⟩,⟨Z935,(R u98 Z1828 98),Z2706,Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4038,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2056,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),(R u48 Z2241 48),Z3578⟩,⟨Z719,(R u32 Z1620 32),(R Z2538 u97 97),Z3806⟩,⟨(R u18 Z971 18),Z1881,(R u62 Z2761 62),Z3928⟩⟩,⟨⟨⟨Z277,Z4059,Z277,Z277⟩,(R u32 Z1199 32),Z2103,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u75 Z547 75),(R u32 Z1400 32),(R Z2297 u61 61),Z3620⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z1023,(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z330,Z4106,Z330,Z330⟩,Z1236,(R u98 Z2148 98),Z3392⟩,⟨(R u75 Z598 75),(R Z1445 u96 96),(R u48 Z2342 48),Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2664,Z3880⟩,⟨Z1065,Z1971,(R (R Z2934 u59 59) u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4022,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u82 Z1120 82),Z2021,Z3071⟩,⟨⟨Z389,Z4130,Z389,Z389⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3536⟩,⟨(R u79 Z657 79),(R u62 Z1510 62),(R (R u48 Z2456 48) u64 64),Z3784⟩,⟨Z948,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4043,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1180 u95 95) u119 119),Z2065,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4158,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1343,Z2253,Z3589⟩,⟨Z723,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 Z983 18),Z1892,Z2776,Z3933⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,(R Z2114 u97 97),Z3321⟩,⟨(R u75 Z554 75),(R u32 Z1407 32),(R u125 Z2319 125),Z3637⟩,⟨Z814,Z1751,Z2636,Z3860⟩,⟨Z1037,(R u98 Z1932 98),Z2898,Z3956⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4110,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1248,(R u98 Z2157 98),Z3439⟩,⟨Z626,Z1464,Z2362,Z3722⟩,⟨(R u82 Z906 82),Z1792,Z2673,Z3884⟩,⟨Z1076,(R Z1984 u55 55),Z2946,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1088 18),(R Z2006 u111 111),(R u62 Z2966 62)⟩,⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1262,Z2166,Z3456⟩,⟨(R Z640 u15 15),Z1481,(R (R Z2381 u112 112) u126 126),Z3739⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2682,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,(R u48 Z2031 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,(R u18 Z1303 18),(R u48 Z2229 48),Z3553⟩,⟨Z671,Z1534,Z2488,Z3792⟩,⟨Z961,Z1866,(R u125 Z2735 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1187 32),Z2080,(R u62 Z3195 62)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4165,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R u75 Z1370 75),Z2269,Z3613⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),(R Z2801 u126 126),Z3938⟩⟩,⟨⟨⟨Z307,Z4091,Z307,Z307⟩,Z1224,(R u34 Z2122 34),Z3333⟩,⟨(R u75 Z562 75),Z1424,(R u48 Z2330 48),Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z1048,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),Z2011,Z2989⟩,⟨⟨Z349,Z4121,Z349,Z349⟩,Z1273,(R (R Z2193 u11 11) u59 59),Z3493⟩,⟨(R u79 Z648 79),Z1500,(R u63 Z2394 63),Z3760⟩,⟨Z924,(R u34 Z1813 34),Z2697,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4032,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1154 u31 31) u55 55),Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R u82 Z1325 82),(R u48 Z2235 48),Z3574⟩,⟨Z695,(R (R Z1552 u96 96) u126 126),Z2513,Z3801⟩,⟨Z966,Z1875,(R Z2749 u119 119),Z3923⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4055,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1192,Z2091,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u79 (R u75 Z544 75) 79),Z1394,(R Z2275 u112 112),Z3617⟩,⟨(R u32 Z794 32),(R u98 Z1736 98),Z2598,Z3837⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),Z2872,Z3945⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4099,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1233 u96 96),(R u34 Z2132 34),Z3341⟩,⟨(R Z590 u11 11),Z1440,(R u62 Z2337 62),Z3686⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,Z2654,Z3876⟩,⟨Z1057,Z1958,Z2921,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4017,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2017,Z3007⟩,⟨⟨Z374,Z4127,Z374,Z374⟩,Z1286,(R u75 Z2200 75),Z3517⟩,⟨Z653,(R u62 (R u32 Z1504 32) 62),(R u48 Z2448 48),Z3765⟩,⟨Z936,(R u98 Z1829 98),Z2707,Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4039,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R Z2059 u112 112),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4154,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u82 Z1332 82),(R u48 Z2242 48),Z3579⟩,⟨Z720,(R u32 Z1623 32),(R Z2539 u97 97),Z3809⟩,⟨(R u18 Z972 18),Z1882,(R u62 Z2762 62),Z3929⟩⟩,⟨⟨⟨Z281,Z4060,Z281,Z281⟩,(R u32 Z1200 32),Z2106,Z3317⟩,⟨(R u75 Z548 75),(R u32 Z1401 32),(R Z2299 u61 61),Z3632⟩,⟨(R u79 Z804 79),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z1025,(R u34 Z1918 34),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4107,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1239,(R u98 Z2151 98),Z3397⟩,⟨Z607,(R Z1446 u96 96),(R u62 (R u48 Z2343 48) 62),Z3716⟩,⟨(R u82 Z901 82),Z1789,Z2665,Z3881⟩,⟨Z1071,(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u48 Z2025 48),Z3087⟩,⟨⟨Z394,Z4131,Z394,Z394⟩,(R u18 Z1293 18),Z2223,Z3539⟩,⟨(R u79 Z658 79),(R u62 (R u32 Z1513 32) 62),(R (R u48 Z2458 48) u64 64),Z3786⟩,⟨Z950,(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1181 u95 95) u119 119),Z2067,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3591⟩,⟨(R u79 (R u75 Z751 75) 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 Z985 18),Z1893,Z2782,Z3934⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4079,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1212,(R Z2115 u97 97),Z3323⟩,⟨(R u79 (R u75 Z555 75) 79),(R u32 Z1411 32),Z2320,Z3639⟩,⟨(R (R Z829 u96 96) u112 112),Z1752,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z1038,(R u98 Z1936 98),Z2904,Z3957⟩⟩,⟨⟨⟨Z336,Z4111,Z336,Z336⟩,Z1251,(R u98 Z2158 98),Z3441⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2364,Z3724⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2678,Z3885⟩,⟨(R u18 Z1077 18),Z1985,(R u125 Z2955 125),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

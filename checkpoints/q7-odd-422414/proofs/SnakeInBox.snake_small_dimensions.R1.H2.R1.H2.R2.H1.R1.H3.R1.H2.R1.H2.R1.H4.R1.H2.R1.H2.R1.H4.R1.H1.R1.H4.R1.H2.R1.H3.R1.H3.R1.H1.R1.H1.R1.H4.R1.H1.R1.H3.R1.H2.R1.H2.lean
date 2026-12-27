import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155659) (lf 11879702699) (lf 5973401625) (lf 3359055)) (node (lf 113811198828687) (lf 1396146674501730326) (lf 66528037642281) (lf 3416479)) (node (lf 828750302635262088) (lf 102266796621982) (lf 64329148555315) (lf 10603749406)) (node (lf 88521223381137) (lf 43435743043599) (lf 3178765) (lf 12483076154))) (node (node (lf 11208302727) (lf 132503030849681) (lf 16980336797) (lf 3391835)) (node (lf 5570256915) (lf 8120639541) (lf 1630362445917470762) (lf 9664225296)) (node (lf 120407194837147) (lf 47834057990151) (lf 68727597867061) (lf 12483584058)) (node (lf 56628540153895) (lf 62127843434513) (lf 3522847) (lf 16912449603))) (node (node (lf 5033385995) (lf 133602945179827) (lf 193520355442720) (lf 3211625)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 68727060930637) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 1035945575865442438) (lf 1693419988130267192) (lf 16644333688)) (node (lf 12416524455) (lf 63228026183699) (lf 3309875) (lf 138552827412566))) (node (node (lf 43432789811215) (lf 12416622771) (lf 1892455) (lf 3391859)) (node (lf 118207768879239) (lf 4094009373) (lf 62129722499121) (lf 10469531676)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 139104597409980) (lf 102266795671606)) (node (lf 3288703019) (lf 48934106587159) (lf 3473729) (lf 136354877866086)))) (node (node (node (lf 1335431) (lf 792729753094504590) (lf 8120901657) (lf 3260753)) (node (lf 82209907429036952849072140) (lf 101717107957911) (lf 136905372803303) (lf 3441023)) (node (lf 50029859676187) (lf 3825606689) (lf 1666395641519685682) (lf 10604027934)) (node (lf 811043) (lf 12322848423038629232654) (lf 3457297) (lf 133053390143546))) (node (node (lf 11208417415) (lf 1080961229026328744) (lf 778331) (lf 3375457)) (node (lf 10403111059) (lf 136901614297257) (lf 130307900137643) (lf 9664503824)) (node (lf 120407194820747) (lf 12027736546106338197510) (lf 139104933028083) (lf 14362632278)) (node (lf 127005338443943) (lf 12396716465226540220432) (lf 3260709) (lf 126457662455886))) (node (node (lf 11476787339) (lf 133602945163411) (lf 63229100089443) (lf 3457387)) (node (lf 47830836371475) (lf 12550758555) (lf 110016824868412175078228012) (lf 119856968712216)) (node (lf 10551960966121102983190) (lf 1908945) (lf 136905574121656) (lf 12483674170)) (node (lf 15637815465) (lf 133605361377491) (lf 3424567) (lf 131956025983066))) (node (node (lf 87420906365067) (lf 12416622741) (lf 1612345848116068390) (lf 3178869)) (node (lf 118208171532423) (lf 139100906021045) (lf 1657386792527724592) (lf 10469810204)) (node (lf 2214846481) (lf 129207314768011) (lf 3195139) (lf 119858981978166)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3178821) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 3288670225) (lf 1558297154224275530) (lf 3359063)) (node (lf 7674638247921714299016) (lf 3825655861) (lf 136904835915945) (lf 83572547584016)) (node (lf 32437673615371) (lf 175925618933792) (lf 134156727894194) (lf 133051511095326)) (node (lf 1859747) (lf 114363102478478) (lf 3293467) (lf 14362001475))) (node (node (lf 10268844169) (lf 63225878454323) (lf 6376087639) (lf 3514795)) (node (lf 14161240211) (lf 833265998702641304) (lf 129207784521898) (lf 133050571571216)) (node (lf 10478020867438799962132) (lf 13893165191) (lf 136355885498548) (lf 15436374118)) (node (lf 6715398561535624495238) (lf 16174948497) (lf 3211559) (lf 136353267253326))) (node (node (lf 13624500363) (lf 1482805) (lf 133606435250403) (lf 3342701)) (node (lf 47832447049751) (lf 4094124077) (lf 139104127639725) (lf 136349643374616)) (node (lf 10805829787) (lf 50033081294923) (lf 68727329366077) (lf 14631157850)) (node (lf 10994520700901422022666) (lf 119861130453138) (lf 3391803) (lf 15435874405))) (node (node (lf 96216999387271) (lf 9002857885867424759956) (lf 127558852821190) (lf 3252619)) (node (lf 7896026205551422750854) (lf 139100905906333) (lf 132506990739664) (lf 133051376877596)) (node (lf 2214830097) (lf 5436448843) (lf 3293443) (lf 131953610063926)) (node (lf 11879686315) (lf 14430126278) (lf 3293509) (lf 138554572243056)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 14698569931) (lf 3490135)) (node (lf 1812127763) (lf 8120639543) (lf 16712016041) (lf 10939924496)) (node (lf 85232590831888008332066826) (lf 811075) (lf 68727597867123) (lf 1425571)) (node (lf 1482921) (lf 5436465229) (lf 3408159) (lf 15704342595))) (node (node (lf 1812062219) (lf 63225878437907) (lf 6376054815) (lf 3342691)) (node (lf 99516071190675) (lf 33539064487963) (lf 62129722712109) (lf 86871619387416)) (node (lf 12684894365) (lf 127008023109831) (lf 66528306077785) (lf 16107462768)) (node (lf 3825606697) (lf 63228026200147) (lf 3309867) (lf 128657222615126))) (node (node (lf 95118293082253) (lf 4094107701) (lf 827491) (lf 3457393)) (node (lf 118207768879251) (lf 68723570860085) (lf 138554573168812) (lf 10940022812)) (node (lf 10671546511) (lf 50033081278475) (lf 208915598770236) (lf 16107552880)) (node (lf 129204361715851) (lf 7852466261) (lf 3350935) (lf 16643981413))) (node (node (lf 113810124955787) (lf 31339772698647) (lf 1908841) (lf 3187075)) (node (lf 720660063086346376) (lf 1532063) (lf 132506722107568) (lf 10940039198)) (node (lf 270353) (lf 1695823) (lf 3482023) (lf 12482797626)) (node (lf 11879686285) (lf 14430027926) (lf 3342663) (lf 11879686285))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702695) (lf 66526426882073) (lf 3457359)) (node (lf 7600842271574514024582) (lf 1396146124410372118) (lf 13282160193960349040680) (lf 3359103)) (node (lf 1269787) (lf 4094107697) (lf 64329148424243) (lf 113260301500446)) (node (lf 319523) (lf 12322848423588720623686) (lf 3211535) (lf 126456320278586))) (node (node (lf 10134610055) (lf 132503030833297) (lf 2064602) (lf 3440987)) (node (lf 5570453523) (lf 8120639529) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 120407060603027) (lf 56630151012359) (lf 112434528969722038816768052) (lf 13825064995)) (node (lf 56628540137479) (lf 7583965261) (lf 3178789) (lf 117661569302606))) (node (node (lf 5033517067) (lf 133603213615283) (lf 193520355377184) (lf 3309929)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 68727060930605) (lf 102264782405656)) (node (lf 1302559) (lf 1712327) (lf 1693419988130136120) (lf 16912449571)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3326259) (lf 14630559834))) (node (node (lf 43432789794827) (lf 12685058227) (lf 57731273482311) (lf 3424627)) (node (lf 118209782161559) (lf 8389107757) (lf 62129454063665) (lf 113260167282716)) (node (lf 2214846493) (lf 129207314800843) (lf 3129438) (lf 12214362166)) (node (lf 4094009387) (lf 48934106488855) (lf 3506497) (lf 138553901154406)))) (node (node (node (lf 1204363) (lf 1450033) (lf 12691900403601495457816) (lf 3162451)) (node (lf 97316511015053) (lf 12416639143) (lf 16175145191) (lf 3473791)) (node (lf 50031738724379) (lf 175925887434800) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 1368227) (lf 113813078204559) (lf 3211543) (lf 136351925076026))) (node (node (lf 13355901063) (lf 1466419) (lf 778327) (lf 3408225)) (node (lf 12013723795) (lf 136901614297241) (lf 129758144512202) (lf 126453501706256)) (node (lf 120409073868947) (lf 12027736550504384708614) (lf 136905641320629) (lf 14630469667)) (node (lf 127005875314855) (lf 16174948559) (lf 3309861) (lf 128656685744206))) (node (node (lf 13624270987) (lf 133603213598867) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 47832446984211) (lf 846779546229620890) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 10551960966121102983182) (lf 1908873) (lf 16712106168) (lf 1425475)) (node (lf 1400875) (lf 120410953375891) (lf 3506487) (lf 133055537627226))) (node (node (lf 96216999387275) (lf 16443187381) (lf 1612345298024710182) (lf 3277173)) (node (lf 118209782210711) (lf 139100906021037) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 2214846481) (lf 119860593516682) (lf 3227907) (lf 12214640694)) (node (lf 3288702989) (lf 12617996333166656798742) (lf 3195205) (lf 138554169589866)))) (node (node (node (lf 1105927) (lf 7583703081) (lf 1558297154224275482) (lf 3408215)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 16712081641) (lf 85771570872336)) (node (lf 50029859659787) (lf 581699) (lf 134156727763122) (lf 136350046027806)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3391773) (lf 14630469699))) (node (node (lf 11342651529) (lf 32439284424723) (lf 6376087631) (lf 3539297)) (node (lf 14161436819) (lf 1116994424628740264) (lf 1941613) (lf 136349106503696)) (node (lf 10478020867438799962124) (lf 15503909063) (lf 138554908754100) (lf 15704342563)) (node (lf 8486322021408760414342) (lf 1728595) (lf 3309863) (lf 138552290541646))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 128658297348258) (lf 3285391)) (node (lf 47832446984199) (lf 4094124061) (lf 139104396091565) (lf 138548666662936)) (node (lf 10805829775) (lf 58829174317131) (lf 208915598835820) (lf 1425509)) (node (lf 10994736873683535806474) (lf 133055538421906) (lf 3506491) (lf 15704342629))) (node (node (lf 113809185431687) (lf 1499191) (lf 127558852821158) (lf 3375481)) (node (lf 1253401) (lf 1135011022429913260) (lf 132506990739632) (lf 136349911810076)) (node (lf 270365) (lf 7315497035) (lf 3326211) (lf 133053121708086)) (node (lf 12684992683) (lf 118211594469526) (lf 3342661) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 14698504347) (lf 3539287)) (node (lf 3422740499) (lf 66524279136297) (lf 1925227) (lf 11678122000)) (node (lf 85232590957988797898440714) (lf 1459221260487196738) (lf 66528306159701) (lf 12214255651)) (node (lf 1482925) (lf 62127843434573) (lf 3440927) (lf 16107044931))) (node (node (lf 2885804043) (lf 92484965266054652776169490) (lf 6375989279) (lf 3424615)) (node (lf 99516339658901) (lf 33539064422427) (lf 68726792478797) (lf 10200834072)) (node (lf 10537312397) (lf 118211393151111) (lf 66528305946681) (lf 16241279011)) (node (lf 7046832169) (lf 63228026216531) (lf 3211569) (lf 131955757547606))) (node (node (lf 1171471) (lf 3825639445) (lf 860261) (lf 3482023)) (node (lf 87421443301511) (lf 68723570860061) (lf 1974385) (lf 11678220316)) (node (lf 720663361889681550) (lf 58829174300683) (lf 16980549869) (lf 16241770610)) (node (lf 6862972516324592599178) (lf 5973385237) (lf 3375425) (lf 16912449637))) (node (node (lf 113811198697611) (lf 11437233557518980268054) (lf 66528037642343) (lf 3219847)) (node (lf 828750302635278484) (lf 1499311) (lf 1085497268139327664) (lf 11678236702)) (node (lf 88521357631641) (lf 44535523139655) (lf 3514795) (lf 113262180548666)) (node (lf 15906250925) (lf 118211594469526) (lf 3162443) (lf 15906250925))))) (node (node (node (node (lf 1138823) (lf 11879702671) (lf 8120901717) (lf 3490127)) (node (lf 1187857) (lf 12416639155) (lf 13282196222757368004648) (lf 3383707)) (node (lf 17044376608787) (lf 4094107681) (lf 1666395641519816786) (lf 117658348077086)) (node (lf 352291) (lf 12322848423588720623630) (lf 3244303) (lf 128655343566906))) (node (node (lf 11208351879) (lf 132503030800529) (lf 1786012) (lf 3490139)) (node (lf 12013707411) (lf 8120639513) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 120407060603019) (lf 56630687883271) (lf 112434676543674628493180980) (lf 13825761358)) (node (lf 10846928731713944436742) (lf 5436448785) (lf 3195173) (lf 119860592590926))) (node (node (lf 13624254603) (lf 133602810945683) (lf 1585318751787155488) (lf 3342697)) (node (lf 47832447000599) (lf 1414163272302936090) (lf 62129722466349) (lf 113259898847256)) (node (lf 18144022454287) (lf 1908935) (lf 1693419987324829752) (lf 16912769148)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3359031) (lf 126458467762266))) (node (node (lf 43432789794823) (lf 16443154611) (lf 1612345848116297798) (lf 3506547)) (node (lf 118208171532435) (lf 8389107741) (lf 1657386792527921232) (lf 117658213859356)) (node (lf 2214846489) (lf 120410416439435) (lf 3162371) (lf 113261912113206)) (node (lf 3020251149) (lf 47834326425623) (lf 3522881) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 3288702993) (lf 1794139) (lf 3277139)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 132506789404841) (lf 3506559)) (node (lf 32437673615379) (lf 175925887434784) (lf 134706483716307) (lf 128653464518686)) (node (lf 1400995) (lf 114363102478534) (lf 3244315) (lf 138550948364346))) (node (node (lf 13356032135) (lf 32439284441139) (lf 778319) (lf 3440993)) (node (lf 14161207443) (lf 136901614280857) (lf 129758144512170) (lf 128652524994576)) (node (lf 120409073868939) (lf 14430101703) (lf 139104664576181) (lf 14631067738)) (node (lf 127005875364007) (lf 14027448465) (lf 3326245) (lf 131955220676686))) (node (node (lf 11476885643) (lf 6863008549520194945170) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 30238650327047) (lf 1548349) (lf 139104396091627) (lf 126454038577176)) (node (lf 10551960966121102950414) (lf 127557309087880) (lf 16712007864) (lf 13825851470)) (node (lf 58827831877675) (lf 133605092909203) (lf 3522871) (lf 136354072559706))) (node (node (lf 113809185431691) (lf 16443220149) (lf 128108608643271) (lf 3309941)) (node (lf 118209782145159) (lf 139100906021021) (lf 132507057856721) (lf 128653330300956)) (node (lf 270367) (lf 128656686538890) (lf 3260675) (lf 126456051843126)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3227973) (lf 133057014022256)))) (node (node (node (lf 1543626759) (lf 7583703057) (lf 1558297154224209946) (lf 3424599)) (node (lf 7674638256168252833928) (lf 3825655849) (lf 136905372803241) (lf 86871082516496)) (node (lf 50031738740763) (lf 614467) (lf 133605831098546) (lf 138549069316126)) (node (lf 1482915) (lf 113813011087502) (lf 3490077) (lf 827459))) (node (node (lf 1138699) (lf 63225878470707) (lf 6376087583) (lf 3162467)) (node (lf 7748434236364146507923) (lf 1531963) (lf 68727060930667) (lf 138548129792016)) (node (lf 86322065875085) (lf 14430036103) (lf 138555110105268) (lf 15704809578)) (node (lf 3288670247) (lf 50033618231379) (lf 3162411) (lf 119861129461846))) (node (node (lf 9887797121271134789642) (lf 4094074931) (lf 133056343859362) (lf 3375473)) (node (lf 84023517546404981246148614) (lf 8389107771) (lf 131957302050988) (lf 86871887822876)) (node (lf 10671579287) (lf 58829979623499) (lf 1711436585663037500) (lf 15436464230)) (node (lf 129204361732267) (lf 5973385299) (lf 3522875) (lf 16107044965))) (node (node (lf 113810124972175) (lf 31339772796967) (lf 127558852591782) (lf 3424633)) (node (lf 84122774184073) (lf 1532087) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 2214797329) (lf 7315529805) (lf 3350935) (lf 136351656640566)) (node (lf 15906218155) (lf 14430126230) (lf 3162439) (lf 138554706460786)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 120410684874907) (lf 3293529)) (node (lf 5570224147) (lf 66524279136281) (lf 59930565173323) (lf 100065222246416)) (node (lf 87421711769747) (lf 1630279) (lf 66528306159669) (lf 12215148598)) (node (lf 98967590600866) (lf 7583965263) (lf 3473695) (lf 16241279043))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 5973352481) (lf 3457383)) (node (lf 98966516703378) (lf 32439015923739) (lf 68726792478765) (lf 10939990040)) (node (lf 12684861589) (lf 127007486173319) (lf 66527500640313) (lf 16241680498)) (node (lf 7046897705) (lf 50033618214931) (lf 3162419) (lf 133055269191766))) (node (node (lf 17043571204107) (lf 7852204085) (lf 893029) (lf 3506545)) (node (lf 100615985504407) (lf 4094074909) (lf 62129722695761) (lf 100066027552796)) (node (lf 1318945) (lf 99739700883462732043010058) (lf 16980549821) (lf 16644423800)) (node (lf 8633913990596238000266) (lf 1761367) (lf 3408193) (lf 128658296356966))) (node (node (lf 113810124955783) (lf 1396146674501828646) (lf 62129454243881) (lf 3375485)) (node (lf 828746454143238280) (lf 1499295) (lf 1990771) (lf 100066161770526)) (node (lf 88521357631633) (lf 44535523139599) (lf 3547567) (lf 117660227125306)) (node (lf 15906218125) (lf 5973401685) (lf 3195211) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 11745452175) (lf 5973385241) (lf 3211601)) (node (lf 44532435656719) (lf 101717107957927) (lf 13282196226605860028456) (lf 3408255)) (node (lf 32437673631771) (lf 4094042145) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 417827) (lf 12322848423588720590862) (lf 3326223) (lf 131953878499386))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 2064540) (lf 3318163)) (node (lf 14161191059) (lf 136901614297269) (lf 130307900334283) (lf 119856431841296)) (node (lf 120407194820755) (lf 12027664488512300269574) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 10847144904496058220550) (lf 7583965201) (lf 3227941) (lf 13825253454))) (node (node (lf 10403045515) (lf 133603213631667) (lf 1859683) (lf 3391851)) (node (lf 30238650327059) (lf 1414162721943142426) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 17044242358287) (lf 1630345) (lf 16712106216) (lf 12215238710)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3408183) (lf 128657491050586))) (node (node (lf 9961593089371192508422) (lf 12685090997) (lf 1612345848116297766) (lf 3539315)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 1657386792527921200) (lf 119857237147676)) (node (lf 2214846489) (lf 129206509461643) (lf 3187075) (lf 117659958689846)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3547567) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 7583703085) (lf 50033349713947) (lf 3342675)) (node (lf 7674566190327676371080) (lf 1515577) (lf 16712016103) (lf 3539327)) (node (lf 50029859659795) (lf 175925887369248) (lf 134156727894226) (lf 131951999451166)) (node (lf 1466531) (lf 936862535504150670) (lf 3277083) (lf 13825065027))) (node (node (lf 92919001391241) (lf 63225610018867) (lf 778271) (lf 3490145)) (node (lf 12013756563) (lf 136901614182553) (lf 129758144315562) (lf 131951059927056)) (node (lf 1286173) (lf 15503843527) (lf 139104933028021) (lf 15435874339)) (node (lf 127005338427527) (lf 132505178595473) (lf 3162407) (lf 133054732320846))) (node (node (lf 13624369291) (lf 8929061901273753084066) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 47830836371463) (lf 4094124085) (lf 132507057873069) (lf 131951596797976)) (node (lf 10551960965571011592206) (lf 1663051) (lf 2072701) (lf 14362722390)) (node (lf 58827831861259) (lf 133605361344659) (lf 3359035) (lf 138553095848026))) (node (node (lf 87420906365063) (lf 16443154581) (lf 128108608413863) (lf 3342709)) (node (lf 6715326495144419672198) (lf 139100905971869) (lf 132507057856689) (lf 131951865233436)) (node (lf 2214830105) (lf 128657491845258) (lf 3285391) (lf 128655075131446)) (node (lf 7315365933) (lf 118211661586583) (lf 3260741) (lf 136355548954736)))) (node (node (node (lf 2617368583) (lf 11216124826914660876304) (lf 12765570287405265141786) (lf 3473751)) (node (lf 1204243) (lf 3825655833) (lf 16175145129) (lf 9663963152)) (node (lf 85231410240267290920763402) (lf 680003) (lf 2007157) (lf 1425443)) (node (lf 1417385) (lf 1712209) (lf 3359007) (lf 15435874371))) (node (node (lf 1006739467) (lf 63225610002451) (lf 6376054863) (lf 3309923)) (node (lf 86321931657363) (lf 33539064487979) (lf 62129722712141) (lf 85772107743256)) (node (lf 10537361557) (lf 15503777927) (lf 2039929) (lf 16107044899)) (node (lf 3825541159) (lf 63227757764691) (lf 3244331) (lf 14362124374))) (node (node (lf 86321394720907) (lf 7852171315) (lf 133056612294818) (lf 3408241)) (node (lf 87421443301523) (lf 33539064504349) (lf 138554371817644) (lf 10469269532)) (node (lf 10671579279) (lf 58829979639883) (lf 208915598835772) (lf 15704899690)) (node (lf 129204227498123) (lf 7852433491) (lf 3277117) (lf 16241279077))) (node (node (lf 113811198713999) (lf 31339772796951) (lf 127008761233574) (lf 3449251)) (node (lf 101715094462613) (lf 1532079) (lf 132506990543024) (lf 10603487262)) (node (lf 270361) (lf 5436448781) (lf 3449251) (lf 138550679928886)) (node (lf 12685025453) (lf 118211594469526) (lf 3211591) (lf 138555109113976)))) (node (node (node (lf 4765048839) (lf 132503030849705) (lf 120410617757850) (lf 3359067)) (node (lf 3422773267) (lf 3825639449) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 87421711769739) (lf 56630687948871) (lf 68727597867093) (lf 12482723875)) (node (lf 1368103) (lf 5436465169) (lf 3490079) (lf 16643981379))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 193520355442768) (lf 3178857)) (node (lf 1237015) (lf 11584825526706189451290) (lf 59930564993069) (lf 11678187544)) (node (lf 12684861581) (lf 127008023044231) (lf 1693419988130267224) (lf 16643981347)) (node (lf 11879653543) (lf 63227757748243) (lf 3277107) (lf 136353804124246))) (node (node (lf 17043571204103) (lf 7852236853) (lf 958565) (lf 3359091)) (node (lf 118208171548823) (lf 8389107765) (lf 62129722695729) (lf 102265050841116)) (node (lf 18144022470681) (lf 99740291179273090748661770) (lf 16980484285) (lf 16912859260)) (node (lf 1417261) (lf 48934106587207) (lf 3440961) (lf 131956831289446))) (node (node (lf 113811198697607) (lf 1396146674501828630) (lf 66527500754985) (lf 3391869)) (node (lf 828750302635278472) (lf 1433759) (lf 64329148555347) (lf 102265185058846)) (node (lf 88521357598865) (lf 44535523106831) (lf 3383707) (lf 119859250413626)) (node (lf 8707709976289488486540) (lf 8120901719) (lf 3244363) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13223fcc3c907e1 0x85434d44c988ba 0x1ff621683828ff7 0x62423347ff873a) (w 0xd0c1c848018306 0xc742324803872a 0x1fee3fd84ea900b 0x176c2cbc6850b2d)) (q (w 0x202634285da900f 0x202e3f784090d9d 0x5b4406c1150291 0x1f34389878b0852) (w 0x17962be85e4901f 0x177c408c6770ce9 0x204e22884708bbf 0x19d633a86770c59))) (q (q (w 0x1e0a40ac47b0a7d 0x18a240bc7c5022a 0x206e0a688198b2e 0x15ec40ec68d0ac5) (w 0x534410c59f103f 0x15fc34185629047 0x1a0a413c673104b 0x20a62b186290d0a)) (q (w 0x1a142e7482b888a 0x1c3c1d386948b9f 0x17c431385aa905b 0x20c618d882f8326) (w 0x18f2419c8270a85 0x20de23588358af2 0xe4a40ac8271029 0x15f42d048398046)))) (q (q (q (w 0x158c2be868e8b43 0x20f616986ee9077 0x52a41fc0e107f1 0x210e0b68841822a) (w 0x1c1a3fdc47b0ff5 0x20aa422c429085e 0x211e3be878b07fe 0xc44222853d09d5)) (q (w 0x14f62ed86290caa 0x21260c7824b0021 0x168c2dec6790b79 0x9f211ec193047a) (w 0xb54185484b8532 0x213e1358534909b 0x932428c34307f1 0x7d42b0485384c2))) (q (q (w 0x173c2ed485583e6 0xb5418682c110af 0x1334278485982da 0x21760d6847290b7) (w 0x151a42fc5290a25 0x37c07c48618926 0x21962bf867c90c7 0x178c433c6310c5d)) (q (w 0x180e32d860290d3 0x1722302c6310c09 0x206422145778aee 0x19fc34085dc8b93) (w 0x21b6218870690d7 0x174a30fc6850c3d 0x1a042e8486f8af6 0x1892439c59910e3))))) (q (q (q (q (w 0x1cb4008486f90de 0x21d63a280108e5b 0xe32390c7210021 0x1a242b148778672) (w 0x20ee41d85cc8d13 0x10ac3d180810e9d 0x1c0c21c87a290f3 0x10ec21b870490f7)) (q (w 0x1a142e2487b90f6 0x21f62ef85428b8b 0xb0a43fc5c50bb5 0x19dc30a48818456) (w 0x1842441c59b0c2b 0x221633986118d0a 0x42443c5770b35 0xa643df471d8e3a))) (q (q (w 0xffc3ba48898ece 0x1a0433f488b8ece 0x167e2bd859e911b 0x15ee2bd862f0885) (w 0x16a411f856f0b7d 0x1ca6394819c8adf 0x672447c5e90635 0x15d42d647458e8a)) (q (w 0x96c41745758326 0x14a42a5425b8636 0x20be1f783948b5b 0xfd2448c42b0ef9) (w 0x14a428848938796 0x225e22884ac912b 0x18a4300c6850c01 0x226e34086209133)))) (q (q (q (w 0x151a44ec32d0725 0x21b4382489f8a52 0x10e421a87b490db 0xb4c37a486d90da) (w 0x202434148a185aa 0x1e22404c563061e 0x42451c6f105a6 0x1c9400848a58e32)) (q (w 0x10ac21787048e4b 0x22a6224870c914f 0x10bc37c48ab8e22 0x22be1a184f8915b) (w 0x22c60df81c309f1 0x22ce27b834909e5 0x1962346c6310d19 0xffc3ae48b58af2))) (q (q (w 0x122c1a648b78e9e 0x19dc33148b98756 0x22ee342865e8cc7 0xaca45ec4d709e5) (w 0x107a45fc1970336 0x71411348c186da 0x155c435830c9187 0x198434085c6918b)) (q (w 0x197e432865e918f 0x42432c6730a89 0xb0a464c0e901ca 0x233618688cb90ae) (w 0x168c467c6790ac9 0x1c4a468c1930006 0x1a0433048d38a32 0x234e46987148cc3)))))) (q (q (q (q (q (w 0x15962b385650005 0x1b422b3c88d0cad 0x1d1a32bc2970532 0x15f42ea48d58532) (w 0x175628c85568afb 0x19f222ac19108a9 0x235e2ab82c30b9e 0x12c246cc3630729)) (q (w 0xc4246dc0490096 0x11ec43248dd8532 0x237e26684ac90cb 0x1c0a2bcc5790bc1) (w 0x2332470c42d085e 0x15e432c48cd85a6 0x196611a88cc8af3 0x42466c2350a15))) (q (q (w 0x3641f948ad915a 0x239621786fa91c7 0xb0a324c65b0c91 0x1a0432348e7846a) (w 0x23a622484a48c8f 0x13c2475c57d0581 0x12cc27848ed8916 0x182e33c860a91df)) (q (w 0x19e42fd48f18bd2 0x23ce28c87b28bf7 0x1f603e80811149 0x156247ac363083d) (w 0xcbc1c948f7896a 0x23ee19683f891f3 0x18ea47ec3c9083d 0x11c1c8463b8cee)))) (q (q (q (w 0x19de196838c808f 0x14ca47fc33b07f5 0x14ce2a3854d04d6 0x1532480c5170a8d) (w 0x2416147890388f2 0x42158c2610561 0x19f42ac46bd8d7a 0x233c2f4457f8afe)) (q (w 0x23422f4c31b0006 0x14d2467c22d0466 0x1afa136c55d04da 0x1972483c747052e) (w 0xf241fa465d8c62 0x242e1b1838c9213 0x64a486c4990a8d 0x1a042cc456f8ade))) (q (q (w 0xb0c439814a921f 0x20ca439c2d502d2 0x20a422049118a32 0x245644d86869227) (w 0x10a448bc5630822 0xd441ac85e89233 0xd241a1847486b3 0x9fc443814c9237)) (q (w 0x21f643e830c923b 0x247e25282bd0a15 0x13e2490c4b5093d 0x243c31049238912) (w 0x188608a8415101a 0x243e1de83b50bd1 0x196c345c68b0ac5 0x42420a463d8c7a))))) (q (q (q (q (w 0x7ec26b492586ae 0x1892493c4f909e2 0xc142a1481f903e 0x206422249298882) (w 0x24ae030839f0296 0xfea496c1070291 0x13c023492f8672 0x13e3438562808f)) (q (w 0xffc28c89290aad 0x141431886649253 0x197431749318c4a 0x19761e487508c5f) (w 0x1a6a41dc83b04fd 0x20840a4493382f2 0x24de443827e926b 0x1b6a49cc39d09c9))) (q (q (w 0x15c029493b82e6 0x24f60b386be80a7 0x1a362b1868d0c31 0x1b6a410c8211019) (w 0x1a04027493f85da 0x154c4a1c67f1283 0x251e0b686fa928b 0x19fe33f86810d0d)) (q (w 0x1afa2f9c5f30635 0x18f4232468781f6 0x1afa31ec75908f6 0x21ac2ac494981c6) (w 0x13b6276854690d7 0xbe44a5c2d50e91 0x18c430c494d8df6 0x1a0c16a857e8c33)))) (q (q (q (w 0x1bec17c85630e92 0x158c33f85588aff 0x18f631e87548cff 0x158c163857d0d1d) (w 0x254640a8758929f 0x15124a9c2f90df5 0x17324aac67311aa 0xac1fa45cd8bce)) (q (w 0x20a421f45e787e2 0xe524acc39712af 0x256e47f833b0046 0x1bea4aac68512a9) (w 0x1d437d495d81be 0x2554341495f8d36 0x5ac37d49558ac6 0x258e068814892c3))) (q (q (w 0x1192346c68d07cd 0xa142a5496588f6 0x11cc0e0854c850b 0x6ac23949678922) (w 0x2cc1e849698922 0x17b418d496b8a22 0x255e1ce89568bdb 0x159e27285670aa5)) (q (w 0x17424b6c33d08ed 0x250616285d19282 0x154a4b7c4890a8d 0x24f437d49019202) (w 0x4446480d9127b 0xd3c25747198e32 0x25c618e83f69193 0x1a14314816d0885))))))) (q (q (q (q (q (q (w 0x155a341c5630d06 0x45420a46858a2e 0x17c62f8831a92e7 0x143c28a82650a69) (w 0x5b40bc895e92eb 0xfd406c86be92bf 0x24fc3a449778812 0xc6a49fc1150212)) (q (w 0x18c431248f191e2 0x25e6096841e8c4b 0x9fa4a9c9530e91 0x25443aa497b81a2) (w 0x424085895292a3 0x17462e882c292fb 0xdaa4bfc4290ea1 0x260625684ab00a2))) (q (q (w 0x252646a82a51291 0x104a4c1c8290885 0x13ca48ac563122a 0x1ffa4c2c20b08f2) (w 0xce41f84987863e 0x262e24484f09313 0x114a4c6c0610295 0x62c0d844538322)) (q (w 0x115e0c884568363 0x7720edc18d03b5 0x62c0d941dd831a 0x93e0c7824e8367) (w 0x214a126c18f0499 0x1e403e4853831e 0x1f60c281d280f3 0x14920e9c45b0905)))) (q (q (q (w 0xc4c195448388be 0xd8618a83608657 0xd721afc31506bd 0x116c242435d862a) (w 0x121e22d8486890b 0x148a292c45f0a4d 0x61c11f452388be 0x8ee0c3823a847f)) (q (w 0x132a0d2c1830349 0x117426344cb88ba 0xf1e18b83c6898f 0xf121e1c3170785) (w 0x6140e843c5862e 0x69e0c181a683a3 0xc9a194c3130651 0x62422643278626))) (q (q (w 0x112e0c4844a889b 0x229a227c189089d 0xcbc45c452790f2 0x203621a880c90f3) (w 0x210a45cc4290829 0x61c11e4843885e 0xd6618a8358847b 0x244a495c43b1255)) (q (w 0xc5c487498f8852 0x15c62b88002921f 0xa2b9c5730005 0x15ac00145698ad2) (w 0xe2b680028ad7 0x64a2b6c5a30325 0x169c0c945a38b4a 0x169e2d481928b4b))))) (q (q (q (q (w 0xc6a0c9c5ab0325 0x17bc18d45a98bd6 0x158e34785628637 0x16222c9c6810b25) (w 0x18c42ca45898cb6 0x16ae33c86348b2b 0x16ba2f5c6790be9 0x19e42da45af8cf2)) (q (w 0x17be33d85fc8b6b 0x168a2b4c67b0ad1 0x19ec2d445a38cf6 0x15ae338856a8b53) (w 0x17b22d2c6710b49 0x194c30445ed8ce2 0xe32980028beb 0xc6a2d3c6530b4d))) (q (q (w 0x189c2c8431b8ca6 0x17f6313861c8b23 0x17c22b8c6270ae1 0x17642c345f18c4e) (w 0x170e2ec85c28b0f 0x422b9c5d90ae5 0x654008418b8316 0x6460c88010832b)) (q (w 0x420c6c18d0021 0x1be4008418f831e 0x182639880108bb3 0x4230ec73d0021) (w 0x1b6400846278e72 0x18d63a080108c63 0x42329c7350021 0x240ce40118d32)))) (q (q (q (w 0x36006819c8013 0x1132007c00f0339 0xc64225419d8632 0x113618c844e8897) (w 0x112a0cec4590339 0x1164226444b88b2 0x113e2168526889b 0x1882293c43912c5)) (q (w 0x5ac4954621886a 0x19c644888468cb7 0xb0a33cc31d0719 0xa24429467b90e2) (w 0x34004818e8d03 0x1a66169830c8d1f 0x176a36cc47f1061 0xbf437d46f9904a))) (q (q (w 0x1cd617e87468e63 0xfa22e0c5710b81 0xb0a39cc543110a 0x166239ec2d3020e) (w 0x52c37d467b8cf6 0xe34025836e8e83 0x192434548478726 0x22163ab87591242)) (q (w 0x53406780c90ae5 0x24ae17185749123 0xc424b1c3b3125d 0x21ac18749918df2) (w 0x252e17a894a90d7 0xd3c1ab88770e99 0xc442ef85449327 0x13dc278820b08f2)))))) (q (q (q (q (q (w 0x26562b9860e8bbf 0x3400780091149 0x26661d98512932f 0x1d5c3ac84b50cfd) (w 0x12cc105886a8cff 0x21ae24484f109f2 0x10544cdc3c106b1 0x155a4cec4330826)) (q (w 0x31439c49439286 0x1be637c830c8e73 0x1362281c5030aad 0x1a1a4cfc4b103ea) (w 0x1a1e1478949054a 0xfa24a4c0bf07f1 0xa7439c49a1818a 0x111c28b85048e73))) (q (q (w 0x190e2f886429347 0x7bc26385f10c9d 0x168c32081d2934b 0x26a602588a4934f) (w 0xfcc47180e11149 0x130c260883091c7 0x26b625a84e49357 0xca62b985f90651)) (q (w 0x152a4d7c3b307e9 0x26ce14789b18a2e 0x10424dac2d51011 0xd5c48b49319262) (w 0x26de1d983f0922f 0x132a4dcc411063a 0x12944ddc49f03ce 0x26fe47883c4937b)))) (q (q (q (w 0x10fa4e0c3570821 0x219c1f3841106f6 0x13c40e86151136 0x27161dd89c38d12) (w 0x1ffc195c0190655 0x74a4e3c39d070a 0x74e419853f037a 0x1a24408844909fe)) (q (w 0x17b4320864d137a 0xd5c48b83b90b52 0x1d1a320c04f0c8e 0x26f617e8749046a) (w 0x272600c85730bf1 0xe144e383c1007e 0x245c25184150ffe 0x13c323889b06ae))) (q (q (w 0x272e1ce881d0c0a 0x271c1e080391391 0x104420a87ff070a 0x37c1fa49c7873a) (w 0xe1c00e814e9393 0xd644e486fb00ca 0x14141d983c1081e 0xd442f886370896)) (q (w 0x14e423d89cb138e 0x1c5c3a5875309ca 0x102435f840507fe 0x1a2433185630b42) (w 0x2074302804f1136 0x761ce88250caa 0xe1c081805b02b5 0xfe41d9831d0826))))) (q (q (q (q (w 0x5b437d80df1392 0x1a1c1378560881f 0x265c1878311059a 0x1a6c10582250446) (w 0x110c1cb839f09ee 0x103e21e840e84df 0x5164e481450df5 0xecc20a83850886)) (q (w 0x245c44d860510ce 0x1a1e1ab804f103a 0x1814433840f0885 0x103e027881d1136) (w 0x145c36d82ef0ac1 0x11e44cb853f02e6 0x13dc27882250446 0x10fc1cb839f0d36))) (q (q (w 0x1a2448988671022 0x11024e5c75f103a 0x88c4cb49cd82ee 0x27460bb86be939f) (w 0x190621f83990c81 0x15024e9c1770619 0x275624084eb0372 0x141c2a0847b0895)) (q (w 0x27540c9825504b2 0x130c26085f10c6e 0x22d420285530aae 0x255c3318811111a) (w 0x1464344804f0d16 0x12d42a949d5873a 0x223428c89d513af 0x26dc28249d9809e)))) (q (q (q (w 0x14e43aa844b0666 0x13240f684eb08f6 0x17b42f8864d0c6e 0x1ffa4edc74b0ea6) (w 0xe744ed83511372 0x1a1c3ae88b7080a 0x1a2433186250c0a 0x1d4c3a5871713b2)) (q (w 0x102435f839d103a 0x22d44ab88b7003a 0xf4a00ec75d0d16 0x26e61fc83f1015a) (w 0x260422a89d98666 0x276e45b875f099a 0x155c4eec16d1299 0x223427e89db0a32))) (q (q (w 0x9ba4edc75d009e 0x7bc263426f899a 0x14644efc5530aae 0x17b4326826f0ebe) (w 0x1d4c4ed84430732 0x17943ac83790e96 0x22dc027888d0ac6 0x9be3ab875d080a)) (q (w 0x24d40a580151339 0x5fc36d86fb0212 0x110c1cf869b0302 0x267638b875302ba) (w 0x11c2263c64d098d 0x276e199864d8916 0x44c1c480650ae5 0x27241f886fb063a)))))))) (q (q (q (q (q (q (q (w 0x105430287170e96 0xecc40e862506ae 0xe642f989170782 0x1afc4ce826f0d0e) (w 0x1d4c45b84050812 0x167c00e840d0e96 0x1d7440e88670c4a 0x1d7c26689ca84df)) (q (w 0x23be23c88ee933b 0x267428c853f0aa6 0x13c44686891022 0x2074433843f072e) (w 0x6f425e8192933b 0x14fc2a9855704b2 0xee428c89110be2 0x26743ab89170c82))) (q (q (w 0x2234137843f0732 0x1a2402788671022 0x1c5c3a58753103a 0x7600e87590eba) (w 0xc42137c9c9128d 0xbd446a8541130a 0x6c2320c2d50e92 0xccc23848d581c6)) (q (w 0x11ec3aa8451130b 0x22d43ab84e508f2 0x26761ce868b0d0e 0x272e20486bf0966) (w 0x104c2b0893f0df5 0xfe41d9850d01be 0x18f418e89e187e2 0x226c3af844708a2)))) (q (q (q (w 0xe743438757009e 0x1a1c3ab89810eb2 0x102435f840d06f2 0x22dc3ac89cb073a) (w 0x272e3ae801d0eb6 0x64c29082930a81 0x119c27581b5034a 0x1d5431e847b0646)) (q (w 0x204431d87170ea6 0x1d6434588b50d12 0x278e2288980834b 0x16c431b844d034a) (w 0x130c26085a90be2 0x1a1c3ab899d0966 0x10341bc874b0ea6 0x743ad88b7080a))) (q (q (w 0xe743ae84090d7e 0xf120d2c9cb0eb2 0xc6c37d810f0c1a 0x226c1cc89c9082a) (w 0x245c02786870766 0x130e3a5875306ae 0x15fa343c45113b5 0x2841e2499d82da)) (q (w 0xdec48c88b9078b 0x183431b844d08ca 0x110c1cc831b0be2 0x219c2a98539133a) (w 0x207431d889b111a 0x1d2c3a98689009e 0x1d54266875f0966 0x1afc26187570d0e))))) (q (q (q (q (w 0x1d6c1ff84050812 0xd141a184f0933b 0x10344c089e11397 0xde4027889b0ebe) (w 0x1afc26187570eb6 0x26741ff84050812 0x1d7400e88b7034a 0x279606f83f893c3)) (q (w 0x279e4e5816d0df6 0x6dc4f4c2e30325 0x9442338311061e 0x88c3aa8997089a) (w 0x82c23c84970c6e 0x13c42f8869b0d0e 0xe5c1cc839f09ee 0x18ec43389e70886))) (q (q (w 0x158c344881d0bca 0x1d6c38b874b0ea6 0x102435f84c30eae 0x6944ce83ff080a) (w 0x27843ae801d116e 0x130e1058310834b 0xf1645c83c50821 0xcae1c2832b0705)) (q (w 0x27a24cec1a512ad 0x11341bd846508fe 0x17c43068637078a 0x148428f83990636) (w 0x219c2a98559087e 0x207431d889b111a 0x1d7c3aa8689009e 0x1d4c24d84cd0d0e)))) (q (q (q (w 0xf743ad87170e96 0x5141c443c58966 0x1d540bb84630d7e 0x26fc1eb853f13b6) (w 0x10fc05084470732 0x18144338415093e 0xecc408889b0c8e 0x1a24027881d1226)) (q (w 0xf143ab8357122e 0xf743a587530966 0x279c17e8906828b 0x5b423c86fb0a8a) (w 0x10fc1cb875d09e2 0x2074489881110ce 0x26743ac81450d12 0x5163ae801d034a))) (q (q (w 0xe221e2c45112e9 0xd642b284150072 0x11341f5846b0036 0xe642f8888f0c6e) (w 0x226c3028867087e 0x13c40e86150c76 0x270c1da83bd0d12 0xf143aa860d863e)) (q (w 0x1d2c3a9849b099a 0x1d6400e875b0e2e 0x1d3c4e183b3133a 0xe221e2c1a5028a) (w 0x241e19083eb002a 0x10fc01f8399121e 0x181443384150946 0x207430a889b0c8e)))))) (q (q (q (q (q (w 0x1d5c1ab8689009e 0x1c5c3a984b3078a 0x6940a2874f1386 0x18342288754878b) (w 0x1d2c3a9849b1302 0x1d6c20683790e2e 0x129418f819c8c1b 0x159401c803f0712)) (q (w 0x17c44478637120e 0x219c20a843f0732 0x185444d86470c0a 0xd5c344804f103a) (w 0xed41e2860d0eae 0x5143a789c3077a 0x7438b874b0ea6 0x5b4398401d834a))) (q (q (w 0x69622884aa828b 0xfe21e2c20b1011 0xccc23a460d81c6 0xf400a85728e63) (w 0x64a483c3870706 0xc4412882e10546 0x82c1128997061e 0xf1a128c7170ea6)) (q (w 0xb861f383eb013a 0x74a4cec48b1025 0xb820e9c6891022 0x1d2c3a989c391e2) (w 0x1a6c111825093c3 0x279e09188a484a3 0xf0a4f4c3b30a1d 0x27ae28385050146)))) (q (q (q (w 0xe1c1c1803d06c1 0x3a4070893c86c3 0xf2c45247198e32 0x27b618e83f8927b) (w 0x27be3af84211275 0x204444688671252 0x1a24027881d1226 0x1d3c00e87510eba)) (q (w 0x9640de89a69253 0x155c29f854303de 0x1d7438b87530aa6 0xc7428f89e093e3) (w 0x1d3c3ae899d13e2 0x27863ac87550eb6 0x191425e82590ae9 0x154c2ab853f037a))) (q (q (w 0x1a24408883303a6 0xc2a0dec04f111a 0x64c15185450376 0xdec24f8551097a) (w 0x18dc305819d05c2 0x148428f85f1111e 0x1d4c4f08757037a 0x743ae87170e96)) (q (w 0x179449489570e9e 0x1a2440886150ac6 0xe64027888d0c8e 0x67640e8867087e) (w 0x223441983050aad 0x147c4e141bd809e 0x1d4c0ce831f037a 0x1d3c00e875d0e96))))) (q (q (q (q (w 0x1a2430a89131252 0x2074433843f0732 0x743a8891313de 0x249c23683f0833b) (w 0x109a0e9c3c90d0e 0x9661b488fd024a 0x74c22983f50e32 0x14643ad83c90a1e)) (q (w 0x244c2a781bd0a2e 0x2074433843f072e 0x74e0b1895c837b 0x27ba170c33307e1) (w 0x255c3ac8913037a 0x743a8819d0eba 0xb6c11a88d6833b 0x49409686db0e92))) (q (q (w 0xda43a3841f0206 0xfd42f388a501c6 0x146420486bf12ee 0x277c32f89ea837b) (w 0x18dc327860b0896 0x1a6a1bdc5f1111e 0x110c37d83b102d6 0xcc43380df069a)) (q (w 0x141407181b10cca 0x111c41f83f908ea 0xe644ed83330916 0x126c0de83b306f6) (w 0x10141ff874b0ea6 0x136c20486bf0ea2 0x19021bdc4610a32 0x20442b185e50a32)))) (q (q (q (w 0x1274195843d0d12 0x223c2fb860b13d6 0x155c25984bb0b52 0x198c44686050aa6) (w 0x1d5c344804f103a 0x1d2c3a9846106f6 0x1d6c28c840507fe 0x12ac20c81bc8657)) (q (w 0x6f628c85530966 0x112425d88f113d5 0x22342a981bd0eae 0x1154344804f0cc6) (w 0x1d6c28c832b0eaa 0xffc3a8874b0ea6 0x114c4ba41bd880a 0x179c452825905c2))) (q (q (w 0x153c0de83c912ee 0x67400e8751116e 0x6fc46a41bd8eba 0x22cc41f83f908ea) (w 0x6fe26683330916 0xda420c89cb11c5 0x13340df84550956 0x27ac0518994837f)) (q (w 0x14e40d185050a0e 0x1d1c232846b006a 0x179c071831d114a 0x1d2c4bb83f507e2) (w 0x1afc20283ff0e2e 0x12fc24f432b8812 0x15942f9856d06a6 0x8dc0d080350ae6))))))) (q (q (q (q (q (q (w 0x38c0708747114a 0x119c18e832307f2 0x142c29c851d08ca 0xcac1d983cb0a0a) (w 0x101438b874b0ea6 0x112420486bf0ea2 0x191c4ed83538eaa 0x1a24027863b0cc6)) (q (w 0x1d6c0df875708ae 0x67420486bf116e 0x1d7c00e87510eba 0x15c412841bf837a) (w 0x18403285e509f6 0x208c2b1855b020a 0x114c0b1850f126a 0xccc36d885b006a))) (q (q (w 0xd0c1a288a50df6 0x179c4e48421017e 0xf244bb83f507e2 0x1d2c0de875f037e) (w 0x743a888b70e2e 0x1d740ce84090d7e 0x1b6c0e983f8820b 0x1afc0dec4210666)) (q (w 0x6fe45b875d0812 0xda43ff871913d9 0x139425984ab069e 0x6fc3aa845508f6) (w 0x1d4c24d89d50ebe 0x1d4445b87170e96 0x18143ae819d003a 0x219c221868b116a)))) (q (q (q (w 0x4143ac839d103a 0x14644eb41bf8eb6 0x94606f894683a7 0x743a881bd116d) (w 0x110c0ce84090d7e 0x1d7c1ce881d10ce 0x1d6c0df875703a6 0x4143ac804f111a)) (q (w 0x6fc3ab83530eba 0x67400e88b70eb6 0x1a24331863b0eba 0x23f20dec04f0c8e) (w 0xd3c36d81bf824a 0xc7437d87ff02c6 0xfd41f889c90e32 0x219c22181bd0792))) (q (q (w 0x1d641ce881d0c0a 0x743a888b7020a 0x1d740ce84090d7e 0x11444cf81a4803b) (w 0x6760a18300820b 0x6f623b834508e5 0xfc20e9c33f07f1 0x17240a443539396)) (q (w 0xd4e266835286f7 0xc4225fc50d0ac1 0x364452460b8bb6 0x2dc05a461581c2) (w 0x12fe25f89808c83 0x193e1b5800b07a1 0x1d5232fc53b0aad 0x130427247ff9026))))) (q (q (q (q (w 0x26ba1cdc39b116b 0xa3c18648d5817e 0xb0246bc54b129a 0x12cc11a84ad0396) (w 0xbf42bf87490e8e 0x21c437d894d05f2 0x14ca471c455009e 0x267c25548f1891e)) (q (w 0x257628b85489253 0x22341868557051e 0x110c319862b0bca 0x1f2315c86b072e) (w 0x74a2dbc5a50b6e 0x1224315486b81d2 0x25de1ce89828c57 0x743af88f111c5))) (q (q (w 0x7142a648e38eb6 0xd842fd888e91e3 0x1d64249885a933f 0x110a4e1c397073a) (w 0x207443389c302e6 0x7447184210db6 0x190c24249c38ea2 0x275601681b08c87)) (q (w 0x11c24dec2f91379 0x1a6a4eac47313aa 0x5e427989d5044a 0x19fc25984890c56) (w 0x1bec4a682fd0afe 0x235a315c75f003a 0x155c28b85630bca 0x235e027888d129a)))) (q (q (q (w 0x124c01883b10699 0x1afc34d80df0682 0x5740bb817902b6 0xdb4002804b11ae) (w 0x142c08183b3083e 0x26f433f87490586 0x741bc894d05f2 0x1a2433184490df6)) (q (w 0x1d5c3aa804f10e2 0xfe21a0c75f0c56 0x130c27d436d8666 0x151c2a6855b051e) (w 0xe5c1ce87590926 0x2074433801d0886 0x5cc315c5630bca 0x115c1a084210db6))) (q (q (w 0xd063a8875b1386 0x259c2a6828b13a9 0x3241f648d788e6 0xf7c282494d877e) (w 0x275e24784709387 0x10fa4c2c48f1309 0x122429949df87fa 0x27ae249853293c3)) (q (w 0x26cc18649ed803a 0x1a0a4f7c2d50aae 0x27b64f68759073a 0x7144cb49f18682) (w 0x268e4d1854693e7 0x130e14784c31165 0x108436d81630c55 0xd061a0875113e2)))))) (q (q (q (q (q (w 0xc32315c93d07e1 0x6ec321493d85aa 0xc3a321c4e509d2 0x18c2b249f185aa) (w 0x27d64118935013e 0x27de29782a70a91 0x7424fcc3490a65 0x27ee2b685b58b6a)) (q (w 0x27f634486630a09 0x238a4ffc9d90e9d 0x241c1f648e393da 0xd643ac8321073a) (w 0x142c28b809f12de 0x1c5c230844b0a0a 0x17c431b85f30776 0xc863a5875306a2))) (q (q (w 0x24c4464c1f11191 0x14bc0e28447132e 0x13cc2a688d70a2e 0xeec266848912de) (w 0x10441fe83209263 0x189433189c50826 0x207434486050c32 0x1d6c1a0801d0776)) (q (w 0x21a426143218936 0xec434d81790886 0x1224278854d072e 0x1afa261c01d099a) (w 0x5744ab8177081e 0x1d3c41286290886 0x1d641ce83410642 0x13ca190c8e30986)))) (q (q (q (w 0x103e266849511e2 0xbe157802f01fd 0x2742261c4cd1301 0x15342978997055e) (w 0x134427284790a8e 0x110c4c088f18966 0x130c3ac839d0c52 0x19541bc840d08aa)) (q (w 0x238c1908341104a 0x11542554321803a 0x12d427f856691c7 0xd5c3ac8885073a) (w 0x1d5c3ad8341122e 0xfc25d85e889ff 0x1194252849f0646 0x13fc24487550892))) (q (q (w 0x189431d86471172 0x1a2402783b90782 0x1d2c3a98917103a 0xd5c3ad801d0e2e) (w 0xc8e23c83410eae 0x1d7c19185330039 0xbc44cb43238642 0xeec4e344ff85de)) (q (w 0x11842448759122e 0xd5c00e87170e96 0x1d5c40e86250c0a 0x159e3ad83410642) (w 0xc7c3a789b7122d 0x1d542248465063a 0x1d6c344863b0ace 0x11e41a083210eae))))) (q (q (q (q (w 0x245c1dd89fe8acf 0xc843ab875b081a 0x25f408b49b78682 0x16e41658591127e) (w 0x8ac15e874903a2 0xfc2a385170a0e 0x129408181cb03ce 0x191c1e08415093e)) (q (w 0x13c48b86250cc6 0x1d54224881d0d12 0x741918567136e 0xc843ab83570eb6) (w 0xee44cd41178682 0xb2e1cb84f883a3 0x13a190c1770889 0xe5c27b43238cc2))) (q (q (w 0xf061a283f08683 0x1afc0bb894b1189 0x27522b3c28f0556 0xf241e0474992ce) (w 0x252e1e78514927f 0x15824bec62f0885 0x13fc49d499b8966 0x24ee060814889ff)) (q (w 0xaac35f84010641 0x26de1ce89ac8643 0xa26144883b0e8d 0x27164cb82ad13a1) (w 0x1d624e3c40d0845 0x7144e749d18926 0xe5c1cf84fb0d36 0x68c4fa888e939f)))) (q (q (q (w 0xa041cc86fb080e 0x110c07286bf04fe 0x18543aa87470882 0xb842b38719114a) (w 0x1c5c3a5875304b2 0x179c34485770ebe 0x145c1e483f5017e 0x24fc2a6828f0a8e)) (q (w 0x209431489c70ea2 0xa222b3c01d022e 0xccc22985150456 0x24fc2a6828f0ace) (w 0xf241f883f5017e 0x45c4e38751003a 0xc7c24787548513 0x277c2f685ff06c2))) (q (q (w 0x124c3ac839d0736 0x743a587530936 0x195431489c70ebe 0x1d3c40e8605104a) (w 0x27421b0c4790512 0x11e41b08757136e 0x209432a875f003a 0xc7418f87fe86c3)) (q (w 0x154c260899e8737 0xe744ef85470a2e 0x1d7c00e874b0ea6 0x209433e8629138e) (w 0xe6c24d881d0c0a 0x45c144874f06c2 0xe0c46489c48acf 0x13cc1cb81c50886))))))))) (q (q (q (q (q (q (q (q (w 0x145c2a984b309e2 0x159c3ac85470a9a 0x45c3af801d0736 0x1814412867d0c52) (w 0xd84144874f103a 0x7425a89008513 0xd84412867d0ebe 0x110a144c2890eae)) (q (w 0x12cc4e7875f13ba 0x145c29585530aae 0xa243ac85470a9a 0x2094314867d06c2) (w 0xa263af801d022e 0x13c427c84cf13e5 0x139427f899a86c3 0xe0e31486550886))) (q (q (w 0x11e4486839d104a 0xa2408b85290a8e 0x134c2b0439b803a 0x151c1cd89d08acf) (w 0x7408b82890a52 0x45e4b5850e803b 0x235a144c4511309 0xd3c33c439b88a2)) (q (w 0x19e64af83908bdb 0x107c08181570e81 0x168430883e70766 0x16c22086330c52) (w 0xe341c8831d12be 0x11c20abc01d0e9a 0xe5c2f646118672 0x189421f83e70822)))) (q (q (q (w 0x209440e86290c32 0xeec2f6c01d0e9a 0x1ffe0fa81da8e83 0xc743aa844908c9) (w 0x20c2464c38d10ee 0x168c2dd4901836a 0x20e41fc4217842e 0xcb41f845bb8676)) (q (w 0x26e249fc3b31073 0x743a6896b865a 0x22924dbc40d1337 0xd7a4e3c07300da) (w 0x268a2fdc88f0bf6 0x23c427284ab08f2 0x24c426688e291e3 0x19e44fc88f10eb2))) (q (q (w 0x17ec1b983710886 0x1d343a587530936 0x1041a7875b0776 0x1594069873491c7) (w 0xfb444880990df6 0xe4433c831d00b6 0x1d3438b874b071a 0x26b43ac4735803a)) (q (w 0x1d22448c4790912 0x2246448854d0642 0x159423c832508c9 0x142c28b809f0a8e) (w 0x1492478c4490a0a 0x95e282850b04ae 0x127432183ab0eb1 0x23c43aa889104ae))))) (q (q (q (q (w 0xc6c3358735072e 0x115c1aa888f0be6 0x1d2c3a988e30eae 0x14dc00e874d0e2e) (w 0x209432a862907fa 0x198c31d86190b3e 0x1041a787410d12 0x207431284110826)) (q (w 0x254a12bc75b0776 0xc6e3a3823502da 0x142c28b854b0642 0x10044e643558a0a) (w 0x13fc26885608c87 0x257c1c94735938a 0x26dc12b874e9123 0x5ac40d844284af))) (q (q (w 0x271c0ac869b0df6 0xe341ca839700b6 0x2fc00e874d06c6 0xd8c197838c9037) (w 0x23c620089a091c7 0x940e0828b0361 0x246c24783950a9a 0x1d341b188e3065e)) (q (w 0x9612b8751003a 0x235a145c2130ae9 0x960128457091e 0x76c1e582c9083d) (w 0x16ec1c88049114a 0x156c1a485468593 0x7d416488d793f2 0xb261b184ab0962)))) (q (q (q (w 0x11941b2831d0c55 0x18ae2dd84491192 0x151c28b893f0a09 0x1d5c224862b08f2) (w 0x8dc2b948c98eb6 0x17e42858747006a 0xc9c1d980e30e32 0xc7400f83f107f2)) (q (w 0x1c5c3a5846508ce 0x9444d745f98e9e 0x11e42a385170a0a 0x110c0bb86bf0bf2) (w 0xe5c46442518e9e 0x18a431d866304a2 0x1d5c22488250d12 0x743a6874f0592))) (q (q (w 0x14ca128c75b0ea2 0xe341a285470ab6 0x235c22a83630956 0xb2622a83630956) (w 0xc3c48985511385 0x12cc27b820b12be 0xe4c1a78885093e 0x11e4232831d071a)) (q (w 0x743a6875f0a66 0x18ec41285db0892 0x13c32386890cc6 0xc3a2a8c75b0eae) (w 0x158427082cd09fe 0x221625985db0706 0x15cc37d803f029d 0xefc1f289bd0be6)))))) (q (q (q (q (q (w 0x145c2828507076e 0x12643ac84b7110a 0x16c24f84a50926 0xc941c68393069e) (w 0x1d4c23c8465063a 0x743a687170e96 0x18ec40e859f0892 0x13c32386890cc6)) (q (w 0xe44684325904a 0xa0441181a30342 0x1bec068816d126a 0xefc4de81df045e) (w 0x141428389970e8e 0x14bc14782ab055e 0xc942a3854d0a2e 0x1d4c2a886430d7e))) (q (q (w 0x18a422487170e96 0x1a243318577104a 0x2212192c75b0eae 0xb241924551904a) (w 0x1d443aa845504a2 0x141a192c01d0e9a 0x153428b83210636 0xf7c23284790a8e)) (q (w 0xe5c221843f06aa 0x18a431d8663064a 0x1d5c22488250d12 0x1d5422a82510592) (w 0x1d3412b8751004a 0xe4a012c75b003a 0xce443b85bb1352 0x95e0a686fa84a3)))) (q (q (q (w 0x24a2164c3971305 0x2b41fc431b86c6 0x9464c4833904a2 0xc863a788b70e81) (w 0x16c05f815904ad 0xc9638c83f884af 0xc82024c0490721 0x1d6c01287511336)) (q (w 0xd561b186768643 0x21441f880ad1035 0x743a68355065a 0x25640ab874e86ab) (w 0x743a68363116e 0x55e1908355004a 0xc8600e82510e99 0x10241fc86150d7d))) (q (q (w 0x18441a4832086ab 0x743a6815708ae 0x244c19788908643 0x22dc4ac801d0e9a) (w 0x1102190c0250642 0xecc1fd46118cea 0x12c20887190c87 0xcb41c68393069e)) (q (w 0xe341b283248ceb 0x1d344898325865a 0x14e43154719803a 0x1c6419583b30a0a) (w 0x743a6899b081a 0x1a24331863b0892 0xcae3ad875d0eaa 0xecc34d89c912c1))))) (q (q (q (q (w 0x14e43ac8505075e 0x102435f85f908f6 0xcac1cb843f0886 0x112400e874d07ba) (w 0x198c31d88250c52 0x1d6c3ae87550d12 0x139c0f084a08657 0x17c40db81930972)) (q (w 0x146c28e854508ce 0x1d644a8847b0746 0x112438b874b0ea6 0x18ec41286730caa) (w 0x1d5402786470d12 0x10fc1cb88908bf3 0xdc402185e88c57 0x13c4259849f0942))) (q (q (w 0xedc1df801b08f2 0x11ac1f383eb08ca 0xe5c2fc862b063a 0x1d3c45b8913087e) (w 0x1c5c3a587530656 0x18a4224801d0e9a 0x18ec40e8619104a 0x1d5402786470d12)) (q (w 0xc843ad87570eba 0xa2a012c02502ae 0x6842334157841e 0x3440a6428b88fe) (w 0x1d441b186788643 0x17e61a783908657 0xc943a8462b938e 0x1d3440e86250cea)))) (q (q (q (w 0x10fc1cb8441003a 0x123c40943259052 0x13744024679865e 0x5b44af857f0726) (w 0x17c431b844d072e 0x1d2c3a985ed076a 0x743a6849b09fa 0x18ec21f83a30882)) (q (w 0xc943a7832b0d12 0x19e43aa84410ebe 0x20a421f83970eb2 0xc9600e874d004a) (w 0xcae2ba86450909 0x139427481bb03d2 0x19b429143b584be 0x277433f44858be2))) (q (q (w 0x1d7c19288290882 0x243439a43258eba 0x14a441484410a96 0x95c4b184108aff) (w 0x18cc2d083931326 0x1c6619c86290c3e 0xd3c1ca825710a1 0x18cc2d087190822)) (q (w 0x197419c86290c3e 0x1a6a32ec9890766 0x1c660bc8251075a 0x7f4047465d8cba) (w 0xd2c1e68561138e 0x243428789c509fe 0x1a6c229854b0a8e 0x5741cb83a704a2))))))) (q (q (q (q (q (q (w 0x1d344148441087e 0x15fc2948759003a 0x7f6012875d064a 0x151a27fc2f9128d) (w 0x1d447c446d88da 0x51427f819d0df6 0xe5c220801d0e9a 0x20a421f83a70d36)) (q (w 0xc74346419d8eb2 0x743a6839309ff 0x106427f838e8d1b 0x2cc4e385ed0ea2) (w 0x114c28785110766 0xe5c1d3869b033a 0x7f43a78829087e 0x1d7419285290afe))) (q (q (w 0x1d64012801d0e9a 0x9644f3842683fb 0xf241b1895b083e 0x15640f484e684b3) (w 0xf3c4e343258326 0x11040a2895489ff 0x1d643aa847b1052 0x12120a2c1fd033a)) (q (w 0x154c1da825f0746 0xe5c38c8442833b 0x19f40ce41fd84a2 0x12d433f88250caa) (w 0x1d2c3a986790eae 0x11843ac84fd0e2e 0x20a40fe874f07fa 0x743a6875d0ebe)))) (q (q (q (w 0xed64d78412833b 0x15fe12f83d90909 0x22942f6c3670721 0x16ec34d8679938e) (w 0x154a38cc397074e 0x19d22bfc5590afe 0x1c642218933075a 0x20743128839079a)) (q (w 0x1d343a782590ea2 0x9663ac8025003a 0xd3c1b189190ea1 0x119418e83df071a) (w 0x17c426e8637089a 0x1d4c1cb83a30afe 0x19d61fe849b0e96 0xeb41c983310cf1))) (q (q (w 0x35c07c4331938e 0x1b6c37d80b70cf3 0x574018817302da 0x1a6c19881790d36) (w 0x18ec33a844302f2 0x13f441286890cfa 0x743a687550eb2 0x20a412c84010d7e)) (q (w 0x940a2875f033a 0x11f40f485a684b3 0x148c27284e90cd6 0x15fc1ec825f0746) (w 0x19fc32a867d0aa6 0x9643ab84b5104a 0x1d4c3af819d0eaa 0x9427e87170e96))))) (q (q (q (q (w 0xc020cec1450eb2 0x1d428988490492 0x1a6c1d989c700e6 0xe0c31283a70822) (w 0x743a68825103a 0xd3c1b183670ea2 0xd141a4838d0726 0x24343ac801d0e9a)) (q (w 0x674294854708f2 0x7f212cc75d004a 0x9400e874d0cba 0x69a0fec2590eae) (w 0x95413f827d01a6 0x17c42f985750b66 0x10f41d18213061a 0x19541c1857709ce))) (q (q (w 0x209434485510bb6 0xa3c38b874b0ea6 0x1d1c1fe854708f2 0xab44cb81df0556) (w 0x24342a584010d7e 0x1d6423081fd0e9e 0x940ce8529028a 0x10443a841fd8eba)) (q (w 0x271c1c7834f0832 0xe0c31283a70d36 0x743a68825103a 0x2cc1d985290eb2) (w 0xd141a4850f0a22 0x11e412c81fd08a6 0x6742948547121a 0x1bea0cec0250eba)))) (q (q (q (w 0xfe41cb80df0d06 0x102435f833904a2 0x743a68537116e 0x1fec0bc897c83fb) (w 0xf3438c83310d36 0x94600e874d1072 0x18f4233801f064d 0x9bc1d98411093a)) (q (w 0x139425b85a90bee 0x11ec3a587530886 0x195431487590eaa 0x18ec40e8625104a) (w 0x19a12cc01d0d12 0xd4234814d0346 0x185418e86fb0e8e 0xfc44e480bf01c6))) (q (q (w 0x18ac208426f87ea 0x161c13783b3079a 0xe9c1d1869b0be6 0x1d4c12c8397087a) (w 0x1d5c23d83ff0e96 0x1d64202875504a2 0x18ec40e86250b3e 0x22dc20486bf0d12)) (q (w 0x7f400e874d0a6e 0x94619687f883fb 0x22dc12881fd0ea1 0x1d340a2819d0a6e) (w 0x249a0a2c025003a 0x19da0cec3ab0926 0x9661a781fd8756 0xe6a137c3cd07e9)))))) (q (q (q (q (q (w 0x14ac1b043838912 0xeac24985470a9a 0x1d340ce801d0e9a 0x1d740a28025003a) (w 0xe6e0e284f886c3 0xd8421ec52910c1 0xd860a280250eba 0x211a24ec0d11019)) (q (w 0x26a41c64551865a 0xeac19685bb0726 0x743a68839079a 0x17de131824c8b0f) (w 0x244a30ac34f0729 0x161c315c537116e 0x1bec05c86788b0f 0x133c0b68225132e))) (q (q (w 0x22441a289cb115e 0xc40ae83ab0662 0x5e434d81770d7e 0xe4c27f88468173) (w 0x249c229834512ea 0x1afc01888790172 0xeac0bc81770d36 0x1d340a280250b0e)) (q (w 0x2e61b08537003a 0x18cc2d0825707f1 0xe3402583550882 0x1d341d5832d0726) (w 0x224212bc62b003a 0x27a434643318756 0x8944cb895f0a5a 0x216c45784d308a6)))) (q (q (q (w 0xd144e5874f116e 0xc443c8331065a 0x5dc0bc86bf0d36 0x14dc05c83ab04ae) (w 0x743a6814506c2 0x209c2a2401d804a 0x2e62478546804b 0x12920a2c33d0729)) (q (w 0xabc2a64257839e 0xcbc4eb43318922 0x15142718310867b 0x219c40885db088a) (w 0xd5640e8689104a 0xf9a1b0c62f09d5 0xd9445244918776 0x161e28c887c89ff))) (q (q (w 0x18ae19683cd07e1 0x151a31ec82510c9 0x19d6278865d8ab6 0x26aa33bc52f0a95) (w 0x104a33cc5210a3e 0x2b40c5467f8216 0xcec1fc40298052 0xddc1ed825a8d07)) (q (w 0x4cc09881b903d6 0x47608e871c84b7 0x1dba346c2d31011 0xe2c20f469b896a) (w 0x1dd21c5c3cb07f6 0x114425843fb854a 0xb6e16d85588db7 0x23fc19d841d0729))))) (q (q (q (q (w 0x47608f811c883b 0x15ca38bc4091225 0xc3238cc10d0222 0x155a39ac2a105be) (w 0x1d0616f830d04ba 0x1d4e08781130ae1 0xa7e167829f0619 0x24007800d0e39)) (q (w 0x1d5e10184748eab 0x11ca3acc07b0729 0xb542c3475f8352 0xd0625983408ff7) (w 0x252a0d9c1c30365 0x1442402c71d1092 0x1c7240dc2430a56 0x229a023c0a9008e))) (q (q (w 0xe4a413c8e10d06 0x2382414c33b00e6 0x141a432c8a71072 0x1ec4724877846a) (w 0x209e011882690f3 0xe5441388791159 0x229c42283cb11c2 0x17fe2d285fe904f)) (q (w 0xa3c28288c70501 0x21e62a3854d0a2e 0x229c470832d104d 0x209e43288450832) (w 0x21161f8802907f1 0x932432c0ab031d 0x21f628a850f04ca 0x1452442c3c90a29)))) (q (q (q (w 0x22461e4850f04ca 0xf24448824d0a29 0x22b617f8826914f 0x11c423b81c30361) (w 0x232619c83f8916f 0x5c61698171061d 0x153246bc8ad12fd 0xccc45b48e18692)) (q (w 0x12c43ff84aa91c7 0x10b4456874c8fff 0x1b1c07286bc91cb 0x24a619c847691ff) (w 0x209a03cc079104d 0x1e4472415982b2 0x49c1c5844e80f3 0x209c47288d700f2))) (q (q (w 0x2f407d407982b2 0x2f614782970d7a 0x187405e81730cb1 0x18c40c88195114e) (w 0x1d3205ec71d0e42 0x10b445680bd083a 0x48408182f905fa 0x1e446b815b0252)) (q (w 0xc7423540bd904e 0x22b405e874e82b3 0x22b43a740bd8856 0xd94401438b8856) (w 0x113e07488a5083b 0x1d3232cc82f083d 0x209c05e838b089e 0x1e421688d7115a)))))))) (q (q (q (q (q (q (q (w 0x56c072874e817b 0x209c03c80bd024e 0x1e621588d7115a 0x209a05ec339116d) (w 0xe520a8c07902a2 0x1984284444f865a 0x5441b286588a13 0x3a445288ad12fe)) (q (w 0x54641388ad01ca 0x13fa32cc23504f9 0x1d441fa844f0796 0x22b40a884290d06) (w 0xc6422c88d082a3 0x13fe1a283f8889f 0x15420a8c15111c9 0x54c0a8455190a2))) (q (q (w 0x1e61c58079104e 0x11ca0a8c3970bf1 0xb6416041538912 0x1124283422d845a) (w 0xe2e24984f085b3 0x1a3c26882eb0ac1 0x152c486885304c2 0x14a4288850f0166)) (q (w 0x1af618f83868bf3 0x1b8a1f4c0d107d1 0x1d463bd8703020e 0x1e1c38781070ddd) (w 0x20be26784ac904f 0x72452c0d11239 0x235e17b88ad80f2 0x143c059854b10a6)))) (q (q (q (w 0xc7c1c448e58a22 0x158a498c7ad0fbe 0x1c82475c2d511d6 0x24ce007800d0012) (w 0x3c004800d0bb1 0x18463088542927f 0x70413082870565 0x75426884ac8567)) (q (w 0xe7c1d387ac928f 0x1f3420486c89297 0x254626684f28d93 0x1582479c8f30f5d) (w 0x11243b649538a52 0x256628b899892ab 0x176226ac4d50ac1 0x20ba038c07100d6))) (q (q (w 0x1cc2ec482f83aa 0xe74221407380da 0x11c41a188b092b7 0x3e24afc49708e6) (w 0x17ac2b649618062 0x258e24484f28bd7 0xba629782e90ac1 0x13e24bec6630a15)) (q (w 0x14bc2a3497f8926 0x25fc27785469327 0xba629782e909da 0x1ae427d81770591) (w 0x15342ad82af038a 0xb2603c8495121a 0x141a1cdc4950735 0x24fa191c8ab0646))))) (q (q (q (q (w 0xc8a164c2e90592 0x11cc37e870b046a 0x153422b81c10552 0x1c4428b8495081e) (w 0x1e416486ff0a52 0x13342b042a9921a 0x24fc24989928593 0xd5c38342a98552)) (q (w 0xc8e1ab841485d3 0x6f2276c967127d 0x114449f81db0352 0xd144ea44ef80a2) (w 0x924277819703aa 0x1762277c451048a 0x13be02884ef066e 0x14427783371091))) (q (q (w 0xcfc1e685d889df 0x26041e785d8867f 0x1442778515066e 0x13be19784510952) (w 0x13ee1e783690bb1 0x6a437d464f8c9e 0x25d413284d1127e 0x6f4327850f0a2a)) (q (w 0x12b41978333066e 0x1bea132c45109de 0x114413284b103b2 0x143c2ad897489df) (w 0x100c39c4849879e 0xa405380fd0d72 0x1ffc12585150766 0x7040d581a90dfa)))) (q (q (q (w 0x6940fa852d127e 0x6a628b84510962 0x1bf40d682f50ffd 0x3f435c84030e72) (w 0x213c1d98029014e 0x45c28b81a912ea 0x21ec27785d91092 0xcdc1a381bd0e0a)) (q (w 0x1c4c13281a50666 0x13b2014c32f08a2 0x193c0d284b103ea 0x14ac1978451066e) (w 0x1762053c33f0052 0x11cc4ea802d0492 0x12cc33e8552822f 0x45c0ea84ad104a))) (q (q (w 0x21ec2768451032e 0x29c28a848f0666 0xcbc22885170a56 0x2392053c7150052) (w 0x114408bc5110482 0x2cc142824c8353 0x6ae228850f0a22 0x6a40d5824711c9)) (q (w 0xa422880a70a22 0x134442a8896814f 0x14441208969127e 0x6a622885290bf2) (w 0x123c0de82870a99 0x1d220d5c4510052 0x14ac126848f05ee 0x6a4053800b08a2)))))) (q (q (q (q (q (w 0x6ac47281ab0052 0x193a0d5c02908a2 0x1419784b10666 0x145401481a9014e) (w 0x13b20e0c4510356 0x144429581c103ae 0xa40d480a70356 0x122c082402988a2)) (q (w 0x90428880a78a5a 0x7640eb88b7127e 0x11dc0e1800500a2 0x416014881308a2) (w 0x76c05981af0bb1 0x14ac40d850f0a22 0x17640d781da8353 0x143c28880b30486))) (q (q (w 0x12a449f80a70357 0x114423b81c303ea 0x29e08280291026 0x7060d682f503b5) (w 0x188c40882990a81 0xf34383886d0822 0x1bec0d785d909f6 0x25d41d981c10dfa)) (q (w 0x6ac38985170a5a 0x114423b819b0352 0x414014881308f2 0x29e05381a5069e) (w 0x29c49f81d50df5 0x204c22884770386 0x19bc24140a78052 0xe840488694820b)))) (q (q (q (w 0x195427384e50416 0x1c1c3818433104a 0x13ec46d8367008a 0x143c37d81af0bb2) (w 0x24fc1a4834b0a5a 0x11e426684d10e1e 0xa440984770386 0x29c25684b30962)) (q (w 0xbdc12641a588a2 0x144437d819b035a 0x66c01484770a6a 0x29c25681a509b2) (w 0xa4409848f08a2 0x69601488130916 0x25d20d4c0291339 0x91449f84d1091e))) (q (q (w 0x204c23b81c30166 0x114405384ad0052 0x134429a41a5834a 0x14b426c41ab927e) (w 0x144424781ab0336 0x29c25681a9034a 0xa440984770386 0xa341fc402988a2)) (q (w 0x6961b18390814f 0x6a60bb82971321 0x6ae22488370d15 0x7061ff84010da1) (w 0x7043df84090d8d 0x75e01487108383 0x24ea120c4951179 0x5e434a415f82be))))) (q (q (q (q (w 0xe743b2424382da 0x2ec08042478ee2 0x502142c2ad04cb 0x99407c826702aa) (w 0x36c38e41558176 0xd2c080428781ae 0x1ce03a8072851b 0x25ca06ec0dd050d)) (q (w 0x3c3474287886a 0xcde21c83e885eb 0x263219fc4331249 0x10ac4ef434b8876) (w 0xfa621a88408743 0xc82201c4391299 0x10bc40e43218872 0x10ee0c4844e886b))) (q (q (w 0x1212227c317137d 0xc542fd448588be 0x65e0cb824089b3 0x26aa0aac17b02a9) (w 0x117433c424188ba 0x13be22d86d889db 0x1242215c42b11e1 0x10b44ad44318862)) (q (w 0x10b621689568923 0x19a27dc433122d 0x14422c2c56b0b0a 0x112423345fb8a6a) (w 0x193e1b188028c47 0xb6016846f0365 0x6ce3f1847b0fed 0x12b4255805103b5)))) (q (q (q (w 0x1fc03d85d883b7 0x19e61ab84a488df 0x159a347c3bb0a09 0x10641f846d98a62) (w 0x3400781908df7 0x3c0c547398012 0x175e2d385d68e93 0x51240dc47b0a81)) (q (w 0xf242f3414580fe 0x20de1b489788bcf 0x155a420c1570be5 0x1c0a424c41312b2) (w 0xa4386484f863e 0x8d413f40298e22 0x13402888fc90ab 0x1afe17f86be809b))) (q (q (w 0x3a61ee80e911fd 0x21ee00780090319 0x3c00680090e49 0x22de08386e69157) (w 0x1522472c48913a9 0x45445b48f18a52 0x34406086c6916f 0x1e438b86c291ff)) (q (w 0x42c08a86d48e2f 0x1b0406187668217 0xebc27c40c391fe 0x245e1a187f891ff) (w 0x57a492c0d10501 0x594186415f820e 0x9740c9493b852e 0x3ba12ec45f036e))))))) (q (q (q (q (q (w 0x2c00282ad054e 0x8a60e28228854f 0x22aa4a6c2991321 0x24aa4abc2ad055e) (w 0xe8c45a492b85be 0x25661b484b0916b 0x69a0d7c1af12d9 0x72c116495b8036)) (q (w 0x25a603b81a4845b 0x25b62b685af034d 0x15924b9c6490941 0x12242a449798222) (w 0x10bc44486f88a93 0x152c444498d82da 0x16942634991851e 0x1696156854a898f))) (q (q (w 0x265e25a89730d15 0x2666217816d0df1 0x1c12475c07911d5 0x26324cdc2d51332) (w 0x250a4c6c70505aa 0x267628b82d500f2 0x26344cd828f0a96 0xf4428a498d8efa)) (q (w 0x263617f898c9337 0x2126446889b1091 0x15924d0c3a70885 0x72c10449a3819a) (w 0x1a16342854a9353 0x26ae217811506f5 0x26b617782f10e51 0x1efa4d7c48d12a1)))) (q (q (q (w 0x71447889b7929a 0x82c3e089ad0392 0x9c415689b68393 0x87c394852d0176) (w 0x178a138c20b0436 0x16b4444452d8af6 0xe9c2968311051e 0x82c0e482710f76)) (q (w 0x7264c687c10ece 0x87401882850e51 0x253435287bf0432 0x82c210886d0392) (w 0x9c64c687c10ece 0xb3c296c3a31081 0x25344cc8983080a 0x1efc44485171066))) (q (q (w 0x1edc3c889530ac2 0x20ea2bdc7670e4e 0x72435247298572 0x726138818100f2) (w 0x24a138c05b1351 0x2b407c47bf8062 0x4f4019851307a2 0x26b4210855d0272)) (q (w 0x144c1d989148067 0x22cc2bd87ba8273 0x21b408a81390ab6 0x72401984210f6a) (w 0x26343e087050efa 0x4e6294890c8067 0x11041d9885f0381 0x165c44d86290826))))) (q (q (q (q (w 0x21b408a880d0b32 0xcc06184210f6a 0x26343e087050efa 0xf6c1bb85e88067) (w 0x110406380cd006e 0x52c09981310886 0x165c2c98867125a 0x41c2ed85dd0bc6)) (q (w 0x4c44c8830c8263 0x1c9c3db879100f2 0x70616987050ece 0x1edc3c880790261) (w 0x14a4444830d0e4e 0x26343e087670382 0xcc37282d30e0a 0xf5c29240338efa))) (q (q (w 0x7062d7856c8263 0x8ac11a80330f79 0x57a019c7670efa 0x17a20afc1070cf6) (w 0xf40e4c3d506e2 0x110422180c7019a 0x20341f482870826 0x174c2cf862510ce)) (q (w 0x10843da81150586 0x1c9c3db879100f2 0x41c46543778e0a 0x33401b856487b7) (w 0x41c496814b018e 0x167c09981eb0ada 0xa4416185d30b2a 0x1e44187830d052a)))) (w 0x41c3b387270f6e 0x1d9c1bb86e507b6 0x1bc0790e0a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,1425502),(18,544992735825428536),(20,1040418382992457758),(22,128106460790951),(23,9187239745015581425809),(25,529894558580157897545706004512),(27,5131979523072641110951788330500128),(35,62871780391747587306209334),(36,936862535503929483),(38,1094495120404078731),(39,3407966),(41,61057026490673648194666635),(56,6457072074813548388382),(57,932325396946477086),(60,95),(62,1342130966025822218),(83,118210789040295),(92,16712106215),(94,69823804979453883109982342),(97,963870386016215063),(110,716156463526002742),(116,7932816107608877383704),(130,15053101674829869383732),(133,711654509138894875),(139,1121530463943147701),(142,6715331001493094449206),(152,13724936103172250427444),(156,139104933011625),(162,1040445326933483655),(168,113808983597131),(169,1121528813870399654),(170,6678437513345541177480),(171,15089945614031377539106),(172,1612398074918617126),(175,232750863449909237285759721497),(184,1441184319573041169),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,99515601338502),(203,9298280541963685331113),(206,1135044011470176463),(210,1058466322915647630),(211,1324114368224616454),(212,51680737886233),(213,4243233078744483151910),(215,1040455772629491847),(216,819750800968704134),(217,9298276032309361516649),(222,15503999142),(223,8966104026352293486731),(224,10884029392041627942946),(228,16617155287288703446494508757656092678),(232,284756435538809092576119111686),(233,127008022642823),(235,1058472916629209118),(237,8707921672960638042284),(238,1053944578930204810),(254,132505581248714),(267,277328793864097631546246447120),(276,1080965627274182828),(278,11585325462549315379253),(285,11289668611578937106450),(286,282280554095039643588122443794),(287,11289920815357093109778),(288,309519165997517728723721584674),(289,10604380193),(291,1080977172481056822),(294,837769598330101906),(295,1089973376620331187),(296,133605361377487),(299,13355924648406880313355),(300,132505581248587),(301,3166841945927421353194763392032168516887224346),(302,14905496164052754554914),(306,6789217058629136621704),(310,16645005501),(311,133605092409491),(312,792729752825061391),(322,9187293788211378331784),(323,1558295503815794719),(324,1121529913650503895),(325,13208413748962376736809),(326,1049439878985752724),(335,1441184319908610073),(339,9187311814154826997899),(340,9335174030106943537182),(344,833265998635532440),(345,136351858450599),(356,1139544862318485692),(357,132506721845329),(364,13651113095330943262770),(365,1711436585125765149),(368,15503909074),(372,8043492043707663343646),(378,98968060395688),(397,9298240006267967594703),(400,10551929453568162258958),(401,12765628835850292420634),(402,549959450738272593770551726788949766897698),(403,1468220762757849094),(404,252563344687434976083396608006),(405,297137347494842329581366870050),(408,136904701190297),(411,12617969311018801094687),(414,136904701657295),(415,12765628834200219279389),(416,132502963200081),(421,10551893412126692425745),(425,1139543212648227026),(426,4464621024278556901408),(428,247615514018881117781284241414),(430,12175256455500821782538),(431,12175328513094859710474),(432,1589832797848731696),(438,15503909014),(445,3468348191421851975702),(449,9187573055923731357870),(453,136905372827856),(461,1121528812326559913),(464,193519885656144),(474,12766115255396575436826),(480,15638126802),(481,12470404365078758055954),(482,97313087782944),(483,12470512453668838203410),(500,10551947470165694996494),(509,1116992766971658265),(513,12618090908207934595091),(519,1139547611097555113),(526,120410415939723),(533,1540278906819895321),(534,7584022607),(536,12618090910408166268998),(538,3506207),(541,29922832695026112912244742),(542,139104933011697),(549,194620672491619),(550,194621209395299),(551,34458075595187426402336786),(553,15705358563),(554,16242229475),(555,16242262243),(566,1121530463137849543),(567,7637740263321761865758),(577,13724936101522781667380),(578,36272091640008665385680948),(579,1621361844068098088),(584,193521630437408),(590,86441553801713007995387935),(607,626471110829865676385589772476),(609,9335137998015014060238),(611,2271899778577775211286597128749090),(612,13429788191944845393964),(613,13429788193594314162220),(618,9335151511563211866284),(620,32040223946947669793529866),(630,309521584144435491191057088546),(631,2454431560583041301546289728946210),(637,58829979664463),(639,15638126742),(641,14020088509200169664563),(644,1878064824006098994),(657,13724918087124272185396),(658,13724936103172250435636),(659,10551929453568162258970),(662,279804675123404140096965189666),(665,138555177189608),(670,124523824041331083014701088),(676,1121530463808970936),(680,1053962174002225302),(689,3539038),(690,14351864145614343323654),(691,1139544862318100653),(692,14499438098204019736582),(693,14647012050793696149510),(694,14315123789751604543522),(695,2312442300355490579888528234397714),(696,14942159955973048975366),(697,15089733908562725388294),(698,15089887040847405711394),(699,3449143),(700,3023169),(702,3547451),(703,7707625170669437038700102599409730),(706,193138594659002634868287946758),(707,37783396492985339107278880),(708,3481873),(712,3318043),(714,3514653),(715,3383583),(719,3514655),(720,3547423),(721,14499591230488700059682),(722,136905573703833),(723,14794739135668052885538),(724,1769969634775760962),(725,3187043),(726,139104933011640),(730,1751932143837470730),(731,262473513392650549699564290058),(733,118211460325511),(734,3186995),(736,11326598117525976858630),(737,3350835),(738,3383607),(740,157786227474464),(742,3547447),(743,3383611),(744,423371354281492506),(746,1711436585998639164),(747,11695686131284848214050),(748,711649014735487006),(751,72846488431799447536992288),(754,3547457),(755,133605361377415),(756,247613398103490317664657686534),(757,12064621012759039246370),(758,1058460275534053515),(759,3219787),(760,1824012830304206914),(761,1837523629186318402),(762,3285329),(763,851282596369686674),(764,9335174031210683580598),(765,9298276039463032750258),(766,3318105),(767,12212194965348715659298),(768,3383631),(769,3481935),(770,3514703),(772,1035908187906162790),(773,226503153811488),(774,118210789040281),(776,4464634535077439012896),(778,113812742193227),(780,3514711),(782,1089951383434608754),(783,3383643),(784,3357640720225304567830),(785,13208386729564038815782),(786,3514715),(787,1080944184179867760),(789,133605092876435),(791,3023201),(792,702641815480746012),(794,1116972981198831736),(797,3449191),(798,4464621029226762141752),(800,63475173277808086433841299),(801,118210788769875),(803,3416427),(804,3481963),(806,132506655146182),(807,129207314800782),(809,1053922586415644778),(811,136349642858551),(812,11437499272096421175334),(813,396360199998488593),(814,139104932962536),(815,14020088512499107201081),(816,3416435),(817,3449203),(824,9150548933140145455136),(826,1139547611097530576),(827,139104932528309),(828,13355924648408021327914),(831,12765570287405265018909),(832,837771247530205330),(833,118211392749703),(834,1711504759947501628),(835,1094507216374653143),(836,3440734),(837,3473502),(838,423370803787333661),(839,13651113095330339184727),(844,1441184320109936669),(845,8633895950355312517174),(862,100949106390486919353589774),(863,10671554584),(868,1117012564556595289),(876,76473708765689468830515373),(877,1094503917571096746),(892,51681073496096),(893,120410953310406),(907,837753101695270944),(908,123615100291544634567647238),(910,819735405792378934),(912,837749804301860922),(914,927821796849270862),(916,28412007529463946202538006),(918,981864992377716826),(920,127558852731046),(922,1441220608355901472),(924,124806650757288),(926,1414162721943052317),(928,1711543788650274848),(930,1135006073687965820),(932,6641602578041531351174),(936,7600896314770914394139),(937,122407096840658888262115334),(938,819754099772031030),(939,1044962120431968431),(940,932356186829086859),(943,1044962122311000233),(991,7674638256168789745806),(1020,133605361377478),(1021,37783396492985339040170016),(1022,1504246261309063238),(1023,8670987639222433071242),(1024,196819561537571),(1025,13893189774),(1026,601707171482019217629267410998),(1027,2629919),(1028,51681073430560),(1029,1117024659184681049),(1030,10551947470165694996502),(1031,86447346669393529881427990),(1032,3449209),(1033,1094503917638443206),(1034,4464634545523806421080),(1035,8486484160886587252763),(1036,2892063),(1037,13872496542763753201720),(1038,3506270),(1039,2842718),(1040,3468397745861227175958),(1041,423355959239426062),(1042,3383390),(1043,8855274911783164182555),(1044,968388282986668167),(1045,51682952740896),(1046,1080950781651853342),(1047,1085496717980590253),(1048,247613398103490327562007412770),(1049,544999332895195192),(1050,3481959),(1051,1058466323049701515),(1052,14430126287),(1053,423369154989801494),(1054,1080949679992578107),(1055,118210788794503),(1057,1288079525166702606),(1058,118210788909194),(1059,1053962173532463302),(1060,1032515441575152629865408593946),(1061,1396182408629731366),(1062,1441220604195176496),(1063,7600770183740147687454),(1064,14430118038),(1065,837771247731761298),(1066,11437499272096421175318),(1067,2629947),(1068,4611951761595084128287),(1069,1139543212648366288),(1070,1044962122311065775),(1071,1139547611231568050),(1072,16712106225),(1073,7932820615056929751176),(1074,98416425255046),(1075,3514721),(1076,2892097),(1077,127008022716551),(1079,2842939),(1080,3416379),(1081,309513421755047010233657466894),(1082,1134987379708313724),(1083,13651113095330338922551),(1084,616564261504849560192244039702),(1085,810742502403670154),(1086,8966135548799832473746),(1087,2629943),(1088,1414228693312036890),(1089,2810143),(1090,1094498968963571890),(1091,2547999),(1092,1117010367546572857),(1093,1117010367546597430),(1094,3416445),(1095,1747451636638908482),(1096,1094498968963571893),(1097,120410952876179),(1098,1139547611231699122),(1099,1094504467595583658),(1100,2892111),(1101,3416411),(1102,118211460325518),(1103,139104933011688),(1104,138548934582331),(1105,1089973374874959933),(1106,232759023588511171590498803726),(1107,73450582456316567458594962),(1108,8633787858466026315806),(1109,927840490828922958),(1110,174),(1111,132506722033840),(1112,132505111175335),(1113,16175169712),(1114,1657393389933232205),(1115,981870484633411611),(1116,190221619118106),(1117,3383667),(1118,9298244509318241452204),(1119,136351858475181),(1120,8634062630277010899082),(1121,833263249520951440),(1122,563013729122713632),(1123,3039543),(1124,127008023109782),(1126,13651108582383788974135),(1127,16616688732438838669006218255830958086),(1128,2028404384168011861222355525255174),(1129,9298275992726473170974),(1130,14429085719),(1131,187),(1132,1058466322848465038),(1133,129207784038539),(1134,1441218404903419936),(1135,1139543212648317098),(1136,16711819448),(1137,8523413693779313803398),(1138,75264524642109965081100456),(1139,11585073225236054728730),(1140,13355960682153647882282),(1141,68723436568618),(1142,132506990731472),(1143,132505110683753),(1144,1139547611231748280),(1145,9298248997517256466510),(1146,1058466323049865370),(1147,1711436585461702716),(1148,127007553347726),(1149,14430101654),(1150,1094495120404332698),(1151,1085495067438088337),(1152,2028448957263792763390713772957730),(1153,16711614569),(1154,16710967353),(1155,67963555842068352477073370509482319890),(1156,133605361377430),(1157,1058466322915647686),(1158,16712106153),(1159,247615514129579597171806781446),(1160,4612231017210527285304),(1161,6308954144),(1162,51683154083866),(1163,133605361377489),(1164,6107578442),(1165,15503859878),(1166,232749654376493142173167042574),(1167,7505387856700126030729720984199195),(1168,13356005721448725102666),(1169,1121528813870252208),(1170,11437373169657520111647),(1171,1135039612953886928),(1172,1040455773166624934),(1173,15089999657227509891106),(1174,86441664356061815668711446),(1175,1040449725517127830),(1176,6774919088359350094984720541106190),(1177,837768498281513018),(1178,423355959239458838),(1179,1292563883072307222),(1180,1657386792527921231),(1181,1441184869798633497),(1182,1441220604195176480),(1183,810742502202261534),(1184,423371354281426970),(1185,68727262134332),(1186,68727262249054),(1187,1139539913509036205),(1188,14430027799),(1189,131955220422673),(1190,544987235649716256),(1191,423370803921633306),(1192,1139543212648366256),(1193,1139547611231781052),(1194,8486321992267675230262),(1195,9187406391946964574286),(1196,1058470171944239243),(1197,1324114368224616471),(1198,136904768422005),(1199,132506655146153),(1200,720660063086346385),(1201,1121528814205984944),(1202,13208413754460270772294),(1203,136904701657257),(1204,8670956117324985655441),(1205,133055538454735),(1206,252569993078367505851036745734),(1207,136905574195431),(1208,118211594076231),(1209,1914089222441812010),(1210,1135043461848514770),(1211,62128715849760),(1212,963137300016918435382201303046),(1213,11437373169657520209951),(1214,1896078671618916402),(1215,136905372598448),(1216,1062978719844090062),(1217,6308888608),(1218,136904701657303),(1219,12322934004626561294410),(1220,127008023134415),(1221,1121528814205984976),(1222,7896044233145682206806),(1223,6107627552),(1225,139104932921525),(1226,12507189738243388162054),(1227,4612194984015730294826),(1228,4026990623),(1229,8966135553199758000274),(1230,16442695739),(1231,454634856505791657618867499523742844371010),(1232,1585329197549879313),(1233,963137299869344482792256454666),(1234,277331515939669829996165742653),(1235,277330306866276245182980882466),(1236,792729752825872427),(1237,3357667741823068790806),(1239,9335137998015349260457),(1240,16711614581),(1241,16711065657),(1242,563001634427633696),(1244,133055538454726),(1245,7383693401798483610300883088785451),(1248,12765628835850292445263),(1252,118211594150041),(1253,16175169735),(1257,175925887434777),(1258,8560329705972183711912),(1260,133056410894551),(1261,132506655146199),(1264,1135044011537342695),(1265,8966180598543021719758),(1266,118210788843673),(1268,134156727894099),(1269,138555177189617),(1271,14020966784797604536352),(1272,1441220604195110944),(1275,1139547610493149365),(1277,247605539200120032794440384522),(1278,522480785271013458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c066803b0391 0xa1c20984410886 0x219c0a4814b058e 0x178c2cb85cf0c3e) (w 0xa1a099c1150bb6 0xec01e82c710de 0x52c06380cd0aca 0x102a0e4c1150292)) (q (w 0x18a420984410772 0x7242cc85971136 0x64c2fe85ad0f7a 0x222414c82950ada) (w 0x1c9c3db8791051e 0x7ae08a80f30ece 0x1eec0c083b10f7d 0x15b410882130d4a))) (q (q (w 0x1e440a581c900b6 0x82c08a87270f6e 0x8441ab83a88393 0x64c0ab860700fa) (w 0x17c42f985a90b72 0x110c02183d506e2 0xb1c14384130882 0x165c438889b0c52)) (q (w 0x7ac18881c90b32 0x10843da81150266 0xb4416982cf0dca 0x1c9c3db8791006e) (w 0xde03c87050ece 0x110416883d51201 0xc441b8841304f6 0x15dc314893b053e)))) (q (q (q (w 0x165c099837b1136 0x203431085990b36 0x1e4421087b5022a 0x10e14b87270f6e) (w 0x10c37282d302bd 0x1e401b86c70186 0x1f043b3877d0066 0x1c140b68705131a)) (q (w 0xde11a85d08067 0x22ca019c2ff0065 0x119a021c4930cba 0xcc3a74133890e) (w 0x55e08689788067 0x31c4d1415f8ada 0x141c098850a8393 0x16ac337844b0263))) (q (q (w 0x23b20f5c56d0aea 0x1474283427b9236 0xa7e31b81930896 0x13da1bbc0b30499) (w 0x30c38243b9899a 0x15d41ec810487b7 0x102e08a8848820b 0x102a225c8db1005)) (q (w 0x12ba205c1151102 0x25fa243c1f103f6 0xbec3a7457b8762 0x99c2b045938066) (w 0x1124285426784d6 0x3f601880fc8b37 0x120a2d4c3b111d9 0x120e2a0854507b2))))) (q (q (q (q (w 0x13e21b9c3730995 0x13522d5c48b0762 0x191c25245af8a5e 0x4ca2fec449009e) (w 0xa6436e46078c8a 0x8fe2e0823e8c3f 0x46a2e0c0610641 0xfb208dc56b0b1a)) (q (w 0x8fa2b5c313062e 0xc4211fc187013e 0x18de14a858d8422 0x197606889370a4d) (w 0x954173c5d705cd 0x19ee148856c8baf 0x1a9603180650235 0x1aba24cc4990a99))) (q (q (w 0x1b1e4a586a3073a 0xfee32b83fb0d81 0xf7406180c50d71 0x1b96006887a818b) (w 0x104a2d2c52f0b49 0xbd21f0c62507c2 0x24d2393c223044a 0xf86489881d07c2)) (q (w 0x1a723b3c39d1055 0x1be23dfc6b30532 0x11e416548418532 0x124431789388597) (w 0xe741b084908c5f 0x21262b2864a86c3 0x210637e88410e25 0x15321f0c11507c1)))) (q (q (q (w 0x3443b4486d8912 0xdd44d247b58f6a 0x1ce2437c5530aae 0xdc420a487b855a) (w 0x220602789831136 0xf12444c3970129 0x4543b043c5859a 0x3562c580d49197)) (q (w 0x162e26882f112a5 0x23fa476c0bb01f5 0x23a480c225092e 0x12443b8491b80ae) (w 0x5cc0bc8692926f 0x10540e884129297 0xab4295854a83a3 0xa641ff8544882b))) (q (q (w 0x263618f846a92f3 0x1bca4c8c03b0ae1 0xa643d8461f8c3e 0xbbc49949a38eca) (w 0x5cc34649a585e2 0x2400786268d1b 0x5cc37149ad801a 0x8d41dd850a936f)) (q (w 0x7fe02c81fe937b 0x1b921dbc3b70bd1 0xcfc36f41f183e2 0x206c3c5433f8f0a) (w 0x266a40dc7830f0e 0xfa438a499b85ea 0x58c49649bf8f1a 0x27160bb86ce9387)))))) (q (q (q (q (q (w 0x271e0b681770d71 0x266e00787391335 0x1b1636284090f61 0x1fda4e6c4090f15) (w 0x1b0a4e7c6d30812 0xe7440549cd939a 0x1b1622084430d8a 0x5d60b581750d71)) (q (w 0x5d434a81670d21 0x27461b187fe82eb 0x76a4ebc2f51129 0x26fc3e741db899a) (w 0x1e3408a87ce937f 0x34004874893bb 0x3625a89448013 0x100636784010f75))) (q (q (w 0x1a4e34983a70ddd 0x11ba3a4c7170f15 0x37c07440818102 0x9760c1825c81d3) (w 0x2692062c2730189 0x10dc35e42ed85da 0x11be214867e886f 0x268233fc42f1385)) (q (w 0x116c19546bd8852 0x1b660cd86d88657 0x22924d0c18513f5 0x117426344398872) (w 0xdee217837a898f 0x102a217c187119d 0x10cc191440b8852 0x2296111857a8647)))) (q (q (q (w 0x742214c4291285 0xe7c21b41d18866 0x213e427870a8867 0x1e4221bc603086d) (w 0xffc3be48cf8ad6 0x250e26b88b28efb 0x25223e0c3ff0f81 0x9042a949a5863a)) (q (w 0x1fbc1ff87ba8aa7 0x1df63be878a9387 0x724efc1770d85 0x1b42f649e785f6) (w 0xffc1fa85928bdb 0x273440686c893db 0x27ce05f80e30d72 0x5020ecc1d912b1))) (q (q (w 0x5b436a49598302 0x5b438149f582e6 0x27ee0b6870a93f3 0x23a4ffc16d0bb1) (w 0x544c84a018062 0x108437949918326 0x207431283b49407 0x1d721dac935017e)) (q (w 0x624285475d85f6 0x1440244a05830e 0x166e1dd859a8093 0xfd2075c0eb13e5) (w 0xa8c2c649f387a6 0x237c0f986d88b1b 0x237c2fd41db83b6 0x6440c68195031e))))) (q (q (q (q (w 0x27b40758592831f 0x8f2075c3ff0812 0xa8c10b419583c2 0x8f617f801c83e7) (w 0x2be05780b10a29 0x2c60bc81770d21 0x18c2204c3af0bd9 0x112433c463182e6)) (q (w 0xede1df83b68d23 0xf6a4f6c0e71211 0x840d843db818a 0x11d41a688b10406) (w 0x1fe2010c48b09f2 0xac428841b18666 0xfc2158c54b121a 0x15e4185434d8686))) (q (q (w 0x22c603c88248af3 0xfe2420c0791081 0x1c32013c0270046 0x281e383870309f6) (w 0x104e03c81150825 0x23da504c0610d69 0x4541da4a0b85aa 0x283616a8840876b)) (q (w 0x1c1a351c1790d45 0x5b43864a0f82da 0x26d603c89b49423 0x244a15dc2bb11ed) (w 0x1e411e4a1380f2 0x1e44f389a2847b 0x285e295896e942b 0x197a4f3c07913cd)))) (q (q (q (w 0x13c4898999111a 0x17241a5465f80f2 0x281a2e4c079073e 0x6841404a198826) (w 0x21c42054a1b8536 0x1e44c1440b8b32 0x11ae13a846a943b 0x1c324f4c9e909f5)) (q (w 0xe743e449c19382 0x82510c7a5143f 0x122c1998475014e 0x20fe19a883e814f) (w 0xfd443e80ab0a29 0x2fc075880e90fb 0x28641d983f510fa 0x244c1cb80a708a6))) (q (q (w 0x207444d859f1306 0x1e411e82b5009e 0xfd4071887c81d7 0x114c50c8a238766) (w 0xad44e383b1014e 0x3ac40f823d0486 0x13bc24140eb80f2 0x289618682d1059e)) (q (w 0xa6407f80e30ed1 0x6040188a25051e 0x29c353866d0f8a 0xe5c1cc839f0be2) (w 0x179433986c9080a 0x158c41289131306 0x1f0c3c9854f09fa 0x29e03c87cd0e56))))))) (q (q (q (q (q (q (w 0x108c07587a5141e 0x21f2075c425047a 0xfd417080e308a6 0x219c3628a190766) (w 0xad4027881d1136 0x104c4e046a780f2 0xb841d9881f00f2 0x288c4e342e180f2)) (q (w 0xad4027889b1432 0x27e4170845300f2 0xb86075823d0d4e 0x1e943e48a0f12ed) (w 0x1e411e80eb05c2 0xb8611085aa81d7 0x104e05b80d901f1 0x21ac17f82fd11c5))) (q (q (w 0x133445946a788a2 0x1b241e284be8d93 0xf1603c84cd06a6 0x4ec45f82290129) (w 0xbf443182ff01fe 0x1b1c0bd80df0062 0xe5c43383c50d8a 0x3ac03c8983103a)) (q (w 0xed2114c423084a 0xe7438743b580f2 0xf141da86c58e06 0x287a1e2c0791306) (w 0x29e03c8983014e 0x1e9240fc2a10ad9 0x8a421183c5014e 0x2c2053c0eb084a)))) (q (q (q (w 0x7140e382250202 0xbbc09e82f10e72 0x26041a986c9097e 0x99209ec15d099a) (w 0x70c15982f50062 0x144412189c71026 0xccc23b84d10ab6 0x5744f184510d4e)) (q (w 0x9c03589fe8387 0x145c2b0813f011a 0x82c1848541003a 0x19cc49c84eb0966) (w 0x1b14412847b0caa 0x27e40b687130e1e 0x271c20989fb0486 0x271c018807902ba))) (q (q (w 0x4f40e1823d0486 0x108c07580a7084a 0x14441e68680804f 0x123c27f84530782) (w 0x14a42a385ad056a 0x1da2053c423004e 0x179417d830d0e52 0x124400e837b0c66)) (q (w 0x1e943e48707073a 0x1e405f828f078a 0x17e42c58738803b 0x744e382ad0556) (w 0x109424984ff047a 0x151c48685ad014e 0x7621180270a52 0x9e26684bf06a5))))) (q (q (q (q (w 0x29e126885304c9 0x2022075c39d1389 0x1e437c413d80f2 0x71e1d98970827f) (w 0x1c5a114c405089d 0x12443c342ab93be 0x11041cc82288567 0x272437f816d0886)) (q (w 0x18a431283230142 0x209440e82ab0766 0x1e041ee878b09f6 0x8a603c877b0f0a) (w 0x2e43c2845313d1 0x108c27e82290a52 0x2e600e877b0efe 0x204c3c384790c5d))) (q (q (w 0xccc34384b30386 0x108c00e877b13c6 0xc0410f82ec8387 0xb9a013c0270d92) (w 0x2044186881b04be 0x18b410782130bca 0x11ec24883610c66 0x1bfc0b680270f0e)) (q (w 0x1e043bd871f0a9e 0x4bc3c587610532 0x70c211823d0f06 0x9e00e80b9084a) (w 0x1e1a0e1c0f70281 0x124c25989df0c5e 0x151c13382ad08f2 0x162c48687390b5a)))) (q (q (q (w 0x9c2fc8529084a 0x108c00e877b0172 0x1e4344401d91ae 0x2e603c894c804f) (w 0x1d32114c1730ddd 0x5b438942ab85ee 0xbb60b686fc856b 0x1c32184c0791229)) (q (w 0x1ce44eb42e985d2 0x764f3801c8647 0x8221a9c8f30f61 0xa04105805b033e) (w 0x16842e68311029a 0x18421b0c0790bca 0x1e40a443c580f2 0x53603c814c8293))) (q (q (w 0x11121f3c07907cd 0x1e4220442380f2 0x52e03c814a884b 0x10420a7c079029d) (w 0x1e4221441180f2 0x10fe03c843e8883 0xfb21f5c07907d5 0x1e420b43ed80f2)) (q (w 0x110e03c853c882f 0xe1a1c2c0790709 0x1e41c4438780f2 0x111603c88228713) (w 0x21ca227c0791239 0x1e448844bf80f2 0x158603c892c8a7b 0x20ca308c0791075)))))) (q (q (q (q (q (w 0x1e42b1462d80f2 0x13e03c804e8ac7 0x1a2a317c0791039 0x1e4483468180f2) (w 0x1a2e03c894e8d13 0x267a353c0791269 0x1e449846f980f2 0x1ca603c882a8e2f)) (q (w 0x27f20d5c0790355 0x1e40d4480980f2 0x204e03c88148353 0x174240ac0791289) (w 0x1e44cb45d180f2 0x17f603c85fc903b 0x22021f0c07907c1 0x1e44a0482380f2))) (q (q (w 0x15ae03c856a904b 0xda346c0790d19 0x1e431e403780f2 0x3603c800c8c7b) (w 0x233a012c0790049 0x1e43b3482b80f2 0xd5603c83548ecf 0xfaa03cc0791041)) (q (w 0xf6c37e48218c32 0x86c45640c38186 0x20ce44183ec87b7 0x53241dc34f0821) (w 0x7bc195485380c2 0x22b20f7c4eb09d2 0x26941c3432b8412 0x206640c844089d7)))) (q (q (q (w 0x17ca431c8d5082d 0x201c0a5486b880e 0xe4a0b8c10702e2 0xd9430e480780da) (w 0xe8c314844086cb 0x21ce1cc84408c3b 0x24ba440c1070295 0x226422048838796)) (q (w 0x262c0fd89229133 0x10fc458862883f7 0x1c4417f875a919f 0xffc46748e382da) (w 0x23ce2d08562919f 0x176a483c06d1235 0xc2e18589119162 0xe52489c88d009d))) (q (q (w 0x226c208491586de 0x6b60d684769237 0x105a23bc3bb0611 0xaa4389491d8776) (w 0x24be10f88ac925b 0x1b92265c8490995 0x1e1a372c2af055a 0xe6c2a64849846a)) (q (w 0x73c0e684ca8737 0x24c617d87708997 0x22ca49ac3c10a8d 0x8842bd494187b6) (w 0x259c20784568af7 0x1d32207c495113e 0x22ac26989630436 0x22ae4b7852f081e))))) (q (q (q (q (w 0xeac0fd87390679 0x25bc207852f1156 0x182e458860a881f 0x19d2455c3db09ed) (w 0xe5c50e46758926 0x19d41d78243128b 0x19d61d58674929b 0x1d3633a82fb0e99)) (q (w 0x2fc1f283f70f45 0xa3c2328611063a 0x18ec2a3854b08f2 0x142c28b83b3004e) (w 0x198c3d482350a0e 0x103c3a68765004e 0xaac3bd43e58cea 0xaae33a87af07ca))) (q (q (w 0x10841c589b71289 0x159c175824c8717 0x14442d289570166 0x16b429482b10a1e) (w 0xaaa126c6750e9a 0x114c12687af0892 0x103c33a87a90936 0x1441c5836a849b)) (q (w 0x1eac26688df0956 0x1152028c675049a 0x1462078051087a 0x13a126c34308e1) (w 0x198402742ab9136 0xbae11a86108563 0x15521c5c61907d9 0x142402743e59226)))) (q (q (q (w 0x6140c484a487ef 0x10f61dd84fa881f 0x105c0a7838107d9 0xfb630186808703) (w 0x13da238c2f90e09 0x11c42c944fb875e 0x8c07c447182da 0x123624684f88a13)) (q (w 0x1a02288c6490d01 0xeb447c454b906a 0x1c161d384408acf 0xa0412a809b0add) (w 0x17942e6830d04fa 0x182c2b18213041e 0x1e8e12a856e8e9b 0x269a0cdc19b0b5d))) (q (q (w 0x9d409945af8376 0x253e14c813e91f3 0xce01982f70e9d 0x1dbc1dd8357082d) (w 0x15623a7c7690eca 0xf42f449579226 0x11bc143809d07aa 0x52c00a86251046)) (q (w 0x41c353862f0b3e 0x734468446f9426 0x52c162803b002a 0x21c4317859f0d4e) (w 0xff42f945e9809e 0x25c6438804e91a3 0x4f24bbc2150279 0x2084317498385a6)))))))) (q (q (q (q (q (q (q (w 0x255a4cbc31f1043 0x146440a495785aa 0x834108881e902b 0xf9a40fc30f061a) (w 0xe9444743e7921e 0x267e0b08698921f 0x39e07380ed0c4d 0x1c1a076c5110949)) (q (w 0x10c621883eb0f6a 0x1e1a288c2990f15 0x1a2a4d2c7c9022a 0x21fc49e49a7846a) (w 0x127c3cc487f90aa 0x22724dbc3150632 0x270603b889d875a 0x218e406811510c5))) (q (q (w 0x1240fa84a903b9 0x282c3fa40498412 0x1bc40d287e70842 0x149c24e81070f96) (w 0xbec17f87730e22 0x244449e41dd91c6 0xed41f087bc83eb 0x1f2c11e871111c6)) (q (w 0x228c16a87f50842 0x826471813d0f12 0x1dc3de83ad03b9 0x12443d741dd9382) (w 0x18a433e85a103ba 0x1ac447188b10ac6 0x1e2410482150eb6 0xe4c016804883bb)))) (q (q (q (w 0x1dc47f84fb0722 0xb61d782fb0442 0x22b2024c8f307d1 0x8260ee87ed005a) (w 0xb440afc15f0295 0x16840668291052a 0x158c222860b027a 0x200c1e583648953)) (q (w 0x1ef43e583f50d06 0x168405f80d107d2 0x1c444718563088a 0xb3c2b64365847a) (w 0x228e0a381c90586 0x1a9c30881570cf5 0x158c2be842f1146 0x834168813c885f))) (q (q (w 0x22c42ed8637085e 0x1e741b2805d00be 0x1c44471873b0fae 0x55c0a54365847a) (w 0x158c22285a1019a 0xc3410682cf0ada 0x1cec3eb879d0622 0x238c31b823d0e22)) (q (w 0x334106815e8cf7 0x158c22284a90b42 0x1cec3eb879d0522 0x19ec11e871111c6) (w 0xbec3b988e30c6e 0x1dcc1b2805b1222 0x1ac43c488ad05f6 0x218c3de415f8412))))) (q (q (q (q (w 0x122c3ab4209893a 0x115426689cb0d92 0x804364436591be 0x1fca1b2c3650cf7) (w 0x24f414782990d0a 0xb5447185db0cfa 0x1dcc1b287f51162 0xd9645687ed05f6)) (q (w 0xa540318065085d 0xc3c18884a905a2 0x822254c8b10bb6 0x8f438888e306ae) (w 0x9f415b830c8413 0x267a342c1b50372 0x10843f986f10532 0x1f2c4ab87f50086))) (q (q (w 0x82c45984b30412 0x1d6c17d87730952 0x18bc2ed85a10c4a 0xd943f388b10ac6) (w 0x7743f6815f0f5e 0x238c39d87d70f3a 0x10e3c4823d0e22 0x25820afc3630895)) (q (w 0x20cc19041dd8302 0xb643e3420981a2 0xd9603b839285b3 0x13e2225c3ff0849) (w 0x10844fa46b18442 0x143e294850e8de3 0x16da2e4c16b0b91 0x2cc1fa45b7830a)))) (q (q (q (w 0x5c60b081708e23 0x10c22d7c45b0b5d 0xc5c1db443187ba 0x132e0c284ca876f) (w 0x5342cb85db061d 0x1c4605587108e77 0x112a3abc2990df9 0x200c00e477390d2)) (q (w 0x1e761d688288f13 0x24a419c80051089 0x14341f840bd817a 0x143650487148673) (w 0x102e16a840b1085 0x1c0c3d281150ef5 0x5ac1cf8a1c8f5f 0x1f2e0b6870e8f7b))) (q (q (w 0x1d823f3c7570e25 0xa643f745118a22 0xa6449e47ed8ee2 0x1a52414c7cd0fe7) (w 0x104a34ac70f042a 0x36405a48338302 0x1b7c172878c908b 0xdc426c48639142)) (q (w 0xb5411a87f489b3 0x1c2a162c2c5058e 0x10fa163c76d01a2 0x6fa075c42501d6) (w 0xe743c341bf86d2 0x45e2958116887f 0x15b2295c0d10ac1 0x6e42ac874103da)))))) (q (q (q (q (q (w 0x16da3fac30f061a 0xb0401f85b783c2 0x179c2c948a18586 0x87449f48a387fe) (w 0x23743f442198432 0x9a407c421d8ede 0x42c36f426981fe 0x42645b877f0212)) (q (w 0x1a72085c2d30dc5 0x3442cf87650696 0x1a7245bc6a70c5e 0x232c3b448dd82d2) (w 0x4e609c83229197 0x1bba191c21f135d 0x13a20b0c70f02c2 0x23f400e45798af2))) (q (q (w 0x23fe27e89ea91c7 0xdc61b88375093d 0x2ba488c3ab12fd 0x195c4e940af88a2) (w 0x5cc35b46578da2 0x11243c146b782ee 0x25543b746d18f0a 0x18421b859c92ab)) (q (w 0x53a21bc853073e 0x5a4387414f91e6 0x237437e48f38d5e 0x25861b3875891bb) (w 0x26be03780db02b5 0x1eda4e0c115082d 0x11643e187d70d1e 0x166c386468f88be)))) (q (q (q (w 0x22b23dbc70b0e0e 0xeac42347d780fe 0x2b405488f4908f 0x287427089569393) (w 0x85430549d3936a 0xc7402d820893af 0x27a61ff863c93c7 0x154e15082a30aa5)) (q (w 0x9dc3b587630bd1 0x84412981850136 0x4fc41285d10d4e 0x144a129c2d5136a) (w 0x56a136c5f704da 0x276a2f4c11f00d2 0xa2449383430672 0xa26244896f113e))) (q (q (w 0x26004873902a5 0x1ff20a9c4950735 0x17a219cc6290c02 0x11b41f8417d82fa) (w 0x11b61cb88ee8737 0x55a24ac4b512ad 0x17de0a6814900be 0x10a300c16913ad)) (q (w 0x57c4e8404385ee 0x23be09d810082bf 0x43c353809d082d 0xe1220bc62f0c4a) (w 0xe1620f834f1132 0xe1408188190295 0x10e021875a870b 0x30435382b904fd))))) (q (q (q (q (w 0x28723adc5630b9a 0x3241c04899873a 0xf8c1c34381877a 0x9321dec767073a) (w 0x253a493c1fb0912 0x97c418494f9256 0x942a081e9080a 0x176c0138811061a)) (q (w 0x101450948119162 0x8341d281930be2 0x22c42ed87350b1a 0xcec03f83949063) (w 0xae430849d186c6 0x20524ebc6a7027e 0x5a44da49eb8966 0x13ac42949fd842a))) (q (q (w 0x1afc4e344eb80c2 0x17e62fc80428d7f 0x10a504c4b312ad 0x1843b24885910a) (w 0x1843d84a0b8d3a 0x18fc0994a198d66 0x145628a8042943f 0xb0a423c345108d)) (q (w 0x10a16bc2d70462 0x17342b1485f90be 0x9be13780429447 0x4f2512c6950c15) (w 0x289e3c3883d02c2 0x1744184867d0a05 0x285c00445039162 0x5b410c4a1783f6)))) (q (q (q (w 0x1c5442686fe8433 0x28ae0f684c69453 0x1e0a1c0c10f0701 0x2282516c78712ca) (w 0x28be0dc82350522 0x28c61cf881910a5 0x10a029c06b00a5 0xf240214897912e)) (q (w 0x91612280428793 0x10a289c5130085 0x13f422b445188a2 0xf4e27e83d288af) (w 0x10a294c5290085 0xf3402143cf879e 0x93e27e824e879b 0x10a125c24b0085))) (q (q (w 0x23f402142498492 0x115627e845491fb 0x10a299c4fd0a65 0x13f44dc497592ea) (w 0x1a1e34380429373 0x10a4f0c4fd13c1 0x13f44ec43838706 0x1fe63fc804293b3)) (q (w 0x10a4b5c4fd12d5 0x944021462b8c56 0x229e453804284a3 0x10a448c8910085) (w 0x13f42984805900a 0x225644a80428a63 0x10a2fdc5fb0085 0x13f436c45e78bce))))))) (q (q (q (q (q (q (w 0x254e4a980428db3 0x10a478c8f10085 0x245c021404d809a 0x24264848042922f) (w 0x10a2d6c5ad0085 0x13f40ed46db8db6 0x63e0c7804283b7 0x10a4f9c4fd13e5)) (q (w 0x7402149ed93da 0x21f643e8042803b 0x10a2c5c58b0085 0x13f41a941b18362) (w 0x266e4cd804286a7 0x10a287c50f0085 0x1e24021489f913e 0x4e609c80428f13))) (q (q (w 0x10a471c8e30085 0x13f41624117822e 0x228e4518042858b 0x10a0dfc1bf0085) (w 0x2bc021440b8816 0x9b61368042815f 0x10a27ec4fd0d1d 0x285c02142898512)) (q (w 0x10e20a80428d1f 0xb4415f81e1061d 0xa5414882770ada 0x1e1a15fc57d0bca) (w 0xf24460430f907a 0x285e14b813e882b 0x28ce2ed85c510a9 0x25ce340844912e5)))) (q (q (q (w 0x13a251ac2d50aa9 0x188a416c70f105a 0xa5c1754a3788f6 0x28ee36787711473) (w 0x247251ec7670ee1 0x5dc3604a3f807a 0x17a441f871c9483 0x20ce01880df1066)) (q (w 0x17a40ee80b70e39 0x23842ae81c29487 0xd2446787750a8e 0x1a402b808f072e) (w 0xc408e8a4301ba 0x77208ec8330066 0x4744d780db026e 0x1b740bc869d05da))) (q (q (w 0x36e0ae8a4102e6 0x1bf408ec2ff0e8d 0x5ce0b986dc826f 0x5cc0ae88ef011d) (w 0xd260ae81008387 0x238401988cf0ee9 0xe5c0ae815b01be 0x47c06e80fe8a8f)) (q (w 0x5740e182ed0a8e 0x1bc38e41c382e6 0x2dc037c2ed00d2 0x70e0e181730692) (w 0x2dc09a89af0e39 0x15c0ae80dd01f2 0xbca09ac2ed02e6 0xbe40aa895903ee))))) (q (q (q (q (w 0x374034811f011a 0x5cc06d815d05da 0x3760e180f7026a 0xdac2bc84870d35) (w 0x56c3b0812105aa 0x1dc417682f90bd2 0xe5c1d683b10eaa 0x234047820b038a)) (q (w 0x70c14780db0eee 0x57406e8269026a 0x3e405b806f02e6 0xc40b9815d01ba) (w 0x1bc08e88dc80df 0xa3c305406f9482 0x1bf40618078811b 0x7d43bb40db80de))) (q (q (w 0x155206ec76100de 0x284a07bc5dd111a 0x134c4a040f987fe 0x47e1cb88ce823b) (w 0xfda09ac9cb0c99 0x196437f41558776 0x3443534173924a 0x191447c81308387)) (q (w 0xa542d385750cd6 0x219c22041f58522 0xa3c2d641f78bc6 0x9fc4ad827c85db) (w 0x1c84421808085e7 0x1bf21a4c05b0e5a 0xdae3b087690092 0xc40ae826704c9)))) (q (q (q (w 0x121e0b68a0684cb 0xecc1dd82450a25 0x994266855b090e 0x104c2388421141e) (w 0x271c0ae82430062 0x211c04584f8848b 0x9a405481411006 0x134c2af836f001e)) (q (w 0xec4210800b099a 0x22e4808031016e 0x88c1468267001d 0x240404584fb09e2) (w 0x2dc12183b102ba 0x252045c245138e 0x13e2111c22300b2 0x3c1128245892e))) (q (q (w 0xec4018808b0446 0x27d40ae8243138e 0x22e0b58010801f 0x1cc03885090105) (w 0x254049813b00ae 0x1ce11088ac80e3 0x271c1d8803100e2 0x5b4007815d0486)) (q (w 0x8f44e3400f93ea 0x2214055890880e3 0x1c9c0484083914e 0xe741cf87710d3a) (w 0x24419c84408123 0x1d94025804500de 0x94438e831d068e 0xd3c48b85e70ff2)))))) (q (q (q (q (q (w 0x2214125889111fa 0x179c40240918106 0x2460488083025a 0x4a41cb837b0df9) (w 0x2724081871d008e 0x1bc4c4845311ea 0x2fc2f380910792 0x216c49b40479212)) (q (w 0x223431482db0eee 0x158425985990b2e 0x1d8437e86dd095e 0x20dc09481bf009a) (w 0x1bc20d80a90e3a 0x1d9448480bf0bce 0xf24023834d0782 0x18c2b9886a809b))) (q (q (w 0xe24212839900ca 0x165c30186290ffa 0x101c43740958b3a 0x19f422084250922) (w 0x1ddc45880a98c52 0x1d842b086dd0842 0x1dac04a874705ee 0xc7403787630e36)) (q (w 0x1fe43b2849b017e 0x1b0404b834f008e 0x64407286fd01b2 0x219428985170122) (w 0x242402688fd06d2 0x155a023c3c90bce 0x114a026c599111a 0x11c3fc80910666)))) (q (q (q (w 0xe740378a1c808f 0x114426681348123 0x1bc2258774812b 0x18bc43380470066) (w 0x1534147893c825b 0x1794096849300de 0x2443b887770ac6 0x14a4430413b8ec2)) (q (w 0x1dc409d812d02d7 0x28f43b240918122 0x9ac004412d80de 0x87c10d886d12de) (w 0x86e14c830c8277 0x23da111c38b0c5d 0x1dcc10d424b9226 0x99e25a897284cb))) (q (q (w 0xc42134c47f0a81 0xffc1aa426b90d2 0x14b450e428d8532 0xe9c10a84e885b7) (w 0x90c03689fe8673 0x1b41d6838e869b 0xdbe3ac88ac86d3 0xe521bdc7c10fed)) (q (w 0x3c4011802b0832 0x2b41e889e7015a 0x1cb41a789188057 0xeb43ce8807071a) (w 0xac1f780ad0766 0xe2e03d88ac81e3 0x5341a7891b0b31 0x644396808b0962))))) (q (q (q (q (w 0x22b4040807b031a 0x3c405683b3017e 0x20602d802b01c2 0x22c03c88d70e41) (w 0xe541b385d90e5a 0x2b405f80e10102 0x206078802b07de 0xe5c07881751439)) (q (w 0x204077802b0b76 0x22b2040c0ad13ce 0x64425840f192c2 0xd8c01180f1031a) (w 0xfbc056808111b2 0x27fc0a640818056 0x2fc02d80230bb2 0x18bc2cf8395015a))) (q (q (w 0xfbc1b7802b07de 0xbdc3bc40f18056 0x3c620c80f086cf 0x2b42ec80231229) (w 0x20401580f107de 0xecc30a841086df 0x18bc312870707de 0xdbc1c5802b01e2)) (q (w 0xe2e14c89d686df 0x1124013823512f9 0xe3632986090e42 0x16c1c983970881) (w 0x2fc45884450c52 0xe3e01583ef06de 0x1b41b480451401 0xe3c0ae8243075a)))) (q (q (q (w 0x279c056800501de 0x5d2002c02b07de 0x2452036c08b01c2 0x2fc036844500b6) (w 0x20407883ef015a 0x16015800506de 0x141d683ef0725 0x8c1a640058056)) (q (w 0x8f41c780ad000a 0x14d40538512800b 0x8e0a080f50176 0xdea015c3d30039) (w 0x1b62a085450a32 0xf540508995078d 0x19418f89970446 0x20622286a70072))) (q (q (w 0x22e3c880d11055 0x2864c480051191 0x191c3fe8341136d 0xc4c317804f0c0a) (w 0x1e7a053c49b062a 0x21c25980b91316 0xe243fe89b7072e 0x18bc02786050c8e)) (q (w 0x1a8424d83150626 0x22b4053820b0442 0x28404540878f1e 0x21c31786190e02) (w 0xbfc38040a785f2 0x149c15c830c815b 0x1e7a05dc97b02da 0x2ec147829910da))))))))) (q (q (q (q (q (q (q (q (w 0x186c2f285a10b9a 0x1c0405dc0d10ad6 0x29e0538779047a 0x21c05380a10f21) (w 0x29e0688222810f 0xb5449e8a2f13e1 0x199c2f2857d01df 0xc6434382350a16)) (q (w 0xbdc3bc83170f2a 0x258a078c0870f32 0x1b2207ac4cd0276 0x50614c83110416) (w 0x1b2410088cd112d 0x1e7c0a085db1176 0x3c43d084cd01ea 0xc5c18c82f70ef2))) (q (q (w 0x2332078c0870f32 0x1de407ac3170632 0x1fcc491879e82eb 0x5d404a87a10762) (w 0x1a8411082f70ef2 0x184c03085e50cc2 0x3442b582090c36 0xc4c0b680f10f22)) (q (w 0x3c60438799062e 0x1e3c05080bb0f21 0x270205dc36701e2 0x3d2078c317062a) (w 0x2ec3a540f58562 0x1e6422881348177 0x257c17a4135810e 0x133c26684510bf6)))) (q (q (q (w 0x66424589d482eb 0xbfc09a838302ea 0x114405d870104e6 0x21e07a80870f32) (w 0x1c0404382f90ef1 0xd8c0fe40878176 0x1de424e87928177 0x82402d82f70c9e)) (q (w 0x1e4a09ac3170626 0xbdc3bc80f10c9e 0x5a435041758e02 0x226c09a817500ee) (w 0x20ac30d86130b42 0x1e4417f870101a2 0x5a635886a0826b 0x1194030839708f2))) (q (q (w 0x180c41a83890ffa 0xc4c068882b0c2e 0x1e5c3c88319062a 0xfb41c44175810e) (w 0x1e3c0ba80ac8403 0xe5c0b44135826a 0x1e3c1c487fd00c2 0x189407887930176)) (q (w 0xc4c34086030c5e 0x1de417f8701062a 0x18623c813505ee 0x119205dc2ab01e1) (w 0xc6418980610a96 0x2b2030c0870f2e 0x3d43bc413581e2 0x186030874a82d3))))) (q (q (q (q (w 0x9c31d890308c9 0xc6418982990f3e 0x5d614780870f2e 0x11943fe846d093d) (w 0x1a0431d86030c92 0xc6418a8313004e 0x1843cc80870f2e 0x5d40bc83108413)) (q (w 0x13cc10585630bca 0x11e427883af0d42 0xc4c013863b08ca 0x1a04324849f0966) (w 0x1e5c03087990632 0x8243c78315010e 0x21e0b6870080c3 0x1de412880bb0f25))) (q (q (w 0x1d2a05dc74b05ee 0x1894078417585ee 0x1d2c05d80ac81e3 0x82617f874a8177) (w 0x1e4410480a70e01 0x29e18b83130176 0x29c05dc17502d1 0x22e04580ac814f)) (q (w 0x137444f89570f41 0x11943fe879f08f2 0x1a0431d860312ca 0xc6418a8313004e) (w 0x1e5c07a80a70f1e 0x5d43bc80610f36 0x267c21086e0814f 0x1d2c14c82ff0e02)))) (q (q (q (w 0x4f42708a1c815b 0x254c17f82cd010e 0x26dc25980ad0f3e 0x158c34085e50c92) (w 0x1e6c3a581750ef2 0x3c4380408780c2 0xbdc17f862f0ef2 0x1e4c041808a815b)) (q (w 0x18bc3128619026a 0x2ec17b877908a2 0x22e139874b014e 0x1e8404380ad0f25) (w 0x1e6434086491242 0xc6418a80bb0116 0x1863a580610f36 0x21e22882f70105))) (q (q (w 0x1d2c03082fb0ec5 0x18c089814a80c3 0xfdc4d986108117 0x2b61d884f6814f) (w 0x2ee23281c70a15 0x1c12078c36311f9 0xb6a07ac17904d6 0x1a6209ac061060e)) (q (w 0x1fcc3c3416982de 0x5be3f887710fde 0x55612a825f02a9 0xe408780190651) (w 0xeec22286a70446 0xbc40ff417580c2 0x6244c6872e838f 0xffc21141ff8306)))))) (q (q (q (q (q (w 0x9fc44381488413 0x9ae27f87308293 0x1042155c3ad0bd9 0xc3c09f42b187aa) (w 0x6e44c8888085b7 0x289c2cf823103c2 0x1a9c2e8882505b6 0x1c3c3ea87370c5e)) (q (w 0x58418786ef0f0e 0x9dc2e842f180c2 0xc3c3c386a705b6 0x40c45682fb0ee2) (w 0x48c0b0870f0256 0x202c1e24127824e 0x1b3c3f7829d0fde 0x5860b3870e8257))) (q (q (w 0x217c45880a90fe1 0x230424d81610256 0x144c28b862b0f5a 0x39406c80ab0d9e) (w 0x49c3ea800b1212 0x284a054c061079e 0x2ae3b880a90802 0x4ae03085f7121d)) (q (w 0x4040e281f91359 0xc4049808f050a 0x2dc09586af0302 0xe5c1fe805b104e) (w 0x284c22286a70b3e 0x1f5439b862f143a 0x1c3c068870f0f0e 0x2a43dd80ab047a)))) (q (q (q (w 0x8f43e540938ee2 0x1fc2049c0930157 0x99418782d50842 0x1eec3c3870f02da) (w 0xc3a080c7ef0152 0x1dc40b782650842 0x1fbc22586330bca 0x1dc405487bb0257)) (q (w 0x58621082290126 0x114434086030e2d 0x16c03a89751182 0x5e406b86af02b6) (w 0xd3c005815d138a 0x4fc09383cf083e 0x1fb40b087f105aa 0x1eec08082730f0e))) (q (q (w 0x267428940a98152 0x35e3f883cf0492 0x24e3b880930151 0x284a054c0d70f0d) (w 0x27b4054885f1386 0x2a61e780930492 0x24c05482fd0f95 0xdfc394409391ae)) (q (w 0x209c2e440a99042 0x1abc3d682ff0e1e 0x1c3c0688a3081af 0x3ec0ae80d702f6) (w 0x3f43b887ad0d5e 0x1c0058865014a 0x22b4049824f04c2 0x3aa052c7bb13ce))))) (q (q (q (q (w 0x1eb445886290802 0x2c43283f5014a 0x15c2003c0b3000e 0x25ec141825d0346) (w 0x24c4052c06101a2 0x22b428382ff0e1e 0x73c0e686610aee 0x17f4224804f004e)) (q (w 0x8ac39b80970fbe 0x24c47a87e50f0e 0x2cc20f834f0f76 0x5b409540d7824e) (w 0x1eec4f3870f067a 0x115c06b88ad05fe 0x2cc093800711ea 0xbc2003c7110126))) (q (q (w 0xbdc00340b3904e 0x106440140d7915a 0x111207dc05b01d7 0x3ac03b80fb11e6) (w 0x1c3c17d877101a2 0x22b41e587bb05fe 0x193c4f1890a81d7 0x5c0b6844481f7)) (q (w 0x55c01385770506 0x1cdc14a82910ada 0x1843c3870f0faa 0x1f940e6823505d6) (w 0xb0c160878711ea 0x24c11a80bf12e2 0x10843f882d5047a 0x4063c3812701d6)))) (q (q (q (w 0xa5c060816510fd 0x40405a80b70d9e 0x8f438787870126 0x3ac21087f1000e) (w 0x25c11e80b3024e 0x279c3b840078126 0xfd2003c007016b 0xbdc00340eb81b2)) (q (w 0x21c439e4007915a 0xe6450e41018b32 0x2a42b988d10257 0x1a9c222811100ca) (w 0x25c0b6816180c2 0x1c3d687d50e6e 0x1eec06888d70f0e 0x40433f41658e1e))) (q (q (w 0x2d60b280b48203 0xf2c00580e707e9 0x30451d400b816a 0x3063b8870f0d9e) (w 0x30442280b70165 0x1e1c09380970016 0xf2c06b809311ae 0x1a62005c23d016a)) (q (w 0x1d40ad40939466 0x7dc49e407582fe 0x2ce06c826e812f 0x1e1c4d282350291) (w 0xd5c4dd8678816b 0x1641d68a008183 0xa02cc0770302 0x1842b8400380c2))))))) (q (q (q (q (q (q (w 0x39e030857281af 0x223a093c0610be1 0x1842f9416580c2 0x5ee030856482cf) (w 0x1a220bfc0610ad1 0x1842bf41c580c2 0x7e6030848483ef 0x902114c0610df1)) (q (w 0x1843a9422b80c2 0x92603084ec8483 0x13ba127c0610e31 0x1840e4426580c2) (w 0x55e03081568393 0x21ba08dc0610235 0x18411f426f80c2 0xa1603086a4847f))) (q (q (w 0x10ba14ec0610995 0x18425442f180c2 0xbe603088d085eb 0x1612183c06108dd) (w 0x184296430f80c2 0x96e030825a8627 0x17da18ac0610aa5 0x184408431780c2)) (q (w 0xca603088308633 0x1c3a030c0610101 0x1ec313408185fe 0xb617b802c8683) (w 0xf42084c1430211 0x58c183402b8056 0xc1e083882482c7 0x1a7203dc07b0839)))) (q (q (q (w 0x1fa21a6c7710e0a 0x1fac3b787850fe6 0x1ee03d88ac86cf 0x3ec19083971031) (w 0x97c0f485ae81f7 0x18b401289990c16 0x5b438a436982da 0xdfe0bd816486df)) (q (w 0x11121c1c54b0c45 0xa8c2b640a98152 0x1cd409e860b05c6 0x95a1c7c8b10bb6) (w 0x724040425786b6 0x1f543c382cf0ada 0xfc16140818e6e 0x9dc353435b8582))) (q (q (w 0x198c0fa43998ba2 0x182c22482d1106a 0x26d409e8681004e 0x1cdc3ea87e50172) (w 0x73c34282f0875f 0x269c02485db0b9a 0xebc1e0c8b10ac6 0x1f9439b87d50fbe)) (q (w 0x1eb41e082f4878b 0x1cdc3ea83c50142 0xb4409f43c18fca 0x2d406687c90782) (w 0x8d44d2865d0b26 0x13fc44f43c18f0e 0xf1e0bd856c878b 0x1bfa197c32f0041))))) (q (q (q (q (w 0xec412243d182da 0x80210fc21f0486 0x21243b84201863e 0x239c42b821a848b) (w 0xf562d7854087a7 0x266409e859504b5 0x96e21a8a13143a 0x742112c2250919)) (q (w 0x3520e8c14b00ca 0x203403280d582fe 0x5921f4c08b07d2 0x22c0e48a13080a) (w 0x7420b2c62f0b3e 0x74631786250b3e 0xb3c16881b5042d 0xfb610d80b91096))) (q (q (w 0xfbe1e5812311e9 0x271a200c23d0485 0x22b2203c23d107e 0x8d447581cb00a6) (w 0x27fc12183d113ea 0x1ac4564053880e 0x1bc0718851011e 0xc402b815d00a6)) (q (w 0x1ec4718243138e 0x27d420389ff024a 0x36405b81dc80a7 0x90c4fa89c700a6) (w 0x1ae210836e80a7 0x27d2029c9f500a6 0xd0c37d406b80d6 0x15c0258031011e)))) (q (q (q (w 0x90c4fa89c702ba 0x15e01884128097 0x101c0ae804b13fe 0x14c12189f5138e) (w 0x14e07288928097 0x23e1c4831d13c9 0xd3c3ff81bd0719 0x62c3178605011e)) (q (w 0xfd4392805b0766 0x3a417f807502b6 0x20c03780110d7e 0x64417e817902ee) (w 0x12c0ae8053080e 0x22fc46189428023 0x115407f86c711b6 0xc741998347070e))) (q (q (w 0x18bc4f285330c0a 0x16c351842109fe 0xbf4484815b02fa 0x57417f807b01be) (w 0x5f405f8a3880eb 0x114a047c6bf0162 0x23c04181bf0362 0x1d44ef82fd00de)) (q (w 0x18c2008c04b0022 0x252c06f815b00d2 0x14c20380110d6e 0x18c2008c04b02ba) (w 0x14c00881290242 0xbaa008c4070096 0xfc2025c037060a 0xae00883430056)))))) (q (q (q (q (q (w 0xd0c01580d907f1 0x90a015c23d138e 0xae015823d075a 0x22b2029c00507e1) (w 0x104c4ff406980ee 0x5744fa8031120e 0x8f40158243080e 0x28d203ac23d138e)) (q (w 0x11544c0408f8a32 0x19f41b7808f0966 0x4415a80751162 0x1ba058c23d07a2) (w 0x8d406fc8ad05f6 0x198450884490a0e 0x2c415a8519009e 0x8f41e889fb06de))) (q (q (w 0x146c2ba81668163 0x8d414585070a3a 0x259418e860d00de 0x200422484b70972) (w 0x1174013863b08f6 0x3962248357093e 0x28444c084b31271 0x283c22a847b01ca)) (q (w 0x191c4588655056a 0x27e44fd804f0cc2 0x8f403a807107a2 0x3c11e87cb0022) (w 0x1d400e823d0162 0xc448340718022 0x90c4fa89c702ba 0x1d405989fe80eb)))) (q (q (q (w 0x1d64e38407003a 0x38c14782eb00dd 0xd144f9854d017e 0x1d401889b90826) (w 0x5744e3824313ea 0x8f401583d10022 0x276400e402b80e2 0x4601580110142)) (q (w 0x42015c2191159 0x49c192401191ae 0x14fc28f88b50492 0x1954339829b0526) (w 0x13c4588025111a 0x8f4508407187fe 0x1a9c46a830880eb 0x1e443981648163))) (q (q (w 0xbe2071c8b10c52 0x19412740e581ce 0x3fe05f890881d3 0x48639482cb0049) (w 0x11e427184f90fc9 0x4961cb820b0a82 0x140423389db0fb9 0x158c2e684571096)) (q (w 0xffc3dc80270c76 0xe9410b41298a72 0x1f9409481b50632 0x49429c851d026a) (w 0x87409f81e9143a 0x9cc3e98733080a 0x14dc45886730bb6 0x5c00c81aa824b))))) (q (q (q (q (w 0xfc02080ec8253 0x56e11a8282807f 0x5de06483e30389 0x1f120bec48f113d) (w 0x285a0c5c72b00c2 0xe5c2ef41bd85aa 0xfe01f814a838b 0x7760d380d70b65)) (q (w 0x141411a83bb0efd 0xc0c51742198a0e 0x53a124c855043b 0x16c40bf80630222) (w 0x2154141829b034e 0xa4e2b185cd046a 0x207a14dc2ad11d9 0x35c0bd819305a2))) (q (q (w 0x16842c6814d019e 0x43408886330bca 0x1a741cf865b0846 0x1d9438d876b1416) (w 0x56e068815a855b 0xb2e3b685c10d55 0xbae34e8a0b0865 0x34421b86a902c1)) (q (w 0x18ec0ff82cb05d6 0x9c086859f0c0a 0x1c3a165c8b70c5e 0xbae38987e706aa) (w 0x1c5217ec705061d 0xc2638782ff93a6 0xbe406480cf01cd 0xc6650981751046)))) (q (q (q (w 0x18fa192c28f0c01 0x176c077434382f6 0x3be02788711162 0x1f3c3bb849d0f19) (w 0x12217bc2f7068f 0x1d844658319147e 0x1984502862f0c4a 0x5d218cc3bb009e)) (q (w 0x13f4502831901a2 0xcc1dd804f0cc2 0xc66445812c82eb 0x1c21c3c5270e9d) (w 0x12541b7407188f6 0x2b611080ac8713 0x1d8444582ad0ee9 0x12fc35942ad8b26))) (q (q (w 0x1dc21f1c78b0e26 0x101e3b0876f092a 0x60422080311111 0x34404887648063) (w 0x124422587b08123 0x104e1ff80a88823 0xbe20e0c1c105e5 0x283438a417782ee)) (q (w 0x113407386388833 0x1b740b187688837 0x58e3b5871b0ec2 0x107650e837d1171) (w 0x52a0b4c2a502d1 0x226c152c59f083a 0x89a20ec04f0c5e 0xb242d485310332)))))))) (q (q (q (q (q (q (q (w 0x66626686d90d92 0x1114202806506fd 0x182c10581650242 0x1e0438f85110f16) (w 0x45408788cb10e6 0x18bc2cf808b10ce 0x1e2c0b28760844f 0x18bc43388730f02)) (q (w 0xa96152862e82cb 0xf521bfc23507d9 0x89c15243d585c6 0x22b4027889b05f6) (w 0x22e41be88ce885f 0x45403780d1029e 0x50c15a804f1136 0x22b417d801108e2))) (q (q (w 0x1be0a1842f07a2 0x275c05f836d0f69 0x1dfc4f387690532 0x1bc0a18a0f0f9a) (w 0x1fdc16a88e680df 0x1dac2db414f8eea 0x10be16a83d286fb 0x2fc068836d0b25)) (q (w 0x6d40e782f08867 0x269c32c80cd05a2 0x1e402483d30172 0x1ec43d587651346) (w 0x1e9c391877b0f5e 0x10de2b185cd0286 0x1ec43b287f30f65 0x14f43c644418ef6)))) (q (q (q (w 0x9ea226c78b0a22 0x133436481990406 0x214419980208333 0x275c05f80d10b26) (w 0x1dec4f387651346 0x95411f402180de 0x1a9c308805d00be 0xcba101c13f088a)) (q (w 0x8601089e70756 0x1ed213dc3e10b25 0x50c4fc432f8142 0xb601688ac88db) (w 0x50c121806f08da 0x274c3d940218042 0x7242b6406f8f5a 0xb3c01d821308db))) (q (q (w 0xbd4024807905a2 0x1fbc11a85d10d16 0x4543ec873f0eea 0x107608a841c88df) (w 0x11fe3d288990f91 0x110e10a83a70885 0xd52242c0a10ef9 0x1214243c78b0a22)) (q (w 0x279c0718770890b 0x1f5439b87870f5a 0x226401087ef0f92 0x1dec2198078891b) (w 0x11fc4f3848d0eca 0x12143c344338042 0x864f384330042 0x8421980a104f5))))) (q (q (q (q (w 0x1fe03f83408043 0x275a1a0c28d0b25 0x1f343b48299065e 0x10cc4f380210efe) (w 0x1ef43bd402182da 0x1ef43df432f8d3e 0x279c219c60b1346 0x121626688b30416)) (q (w 0x21cc2c081e500a9 0x219c0e482c10112 0x178c08885cf0b12 0xf8c39d85db0bc2) (w 0xe7c0b882d513e2 0x1acc50c87f7046a 0x1560a1873f0eea 0x2264da80b90eed))) (q (q (w 0x2243d8405580aa 0x72418b405580aa 0x174c2b6859f03cb 0x844106821d0522) (w 0x1f406b85b8862f 0x21fc42c80cd00fb 0xf8c088810d062e 0x28643fb8235041a)) (q (w 0x1f6439f87750d66 0x181427543178286 0xf8e2b1862f0b42 0x16cc14f88c705e5) (w 0xfd41e58874853f 0xa7c06b803503a6 0x164c05f80c7019a 0x8341088439089e)))) (q (q (q (w 0x1f6c35a82350532 0x74e23087770e86 0xab444582a10b0d 0x13442980bf06da) (w 0xcbc16a89e70d3a 0xa64462404d8a32 0x74c16a8519009a 0x121402a83170042)) (q (w 0x13624d89e7065e 0xa64217814710fd 0x50c0268a0b0a1a 0xcbc2428055062e) (w 0x1eca026c49b13ce 0x1343d3876501de 0x121419789e70936 0xb5428c88c4809b))) (q (q (w 0x74e26685a880ab 0xf52108c0b90f15 0x22c409f867305be 0x1e3428c85110e3e) (w 0x1d840e982110f16 0x1344f384db08c2 0x1f6424d80ee8423 0x1752150c7750fee)) (q (w 0xf92156c5dd111a 0x24f40dc821703da 0x1464156873513e2 0x1dac38d877705aa) (w 0x2fc1358592855b 0x212c42a897b033e 0x8d418885db0b8a 0x288c32c42f38532)))))) (q (q (q (q (q (w 0xb441678217036a 0x1d0c14c808509b6 0x35c14f43178fb6 0xb0400d81b503c2) (w 0x17142e7884b10aa 0x43418b821b0bb6 0x8d424d84610222 0xa7e3ed87430532)) (q (w 0x52c162806300f9 0x172c2e3859f10e2 0x33410b81b50cb2 0x52416882cf018e) (w 0x1f6c179829f07a6 0x21426d849b0e86 0xa6402a8299046a 0x8440e982a1055a))) (q (q (w 0x136c4f3804d010a 0xa7e16a88c48293 0x5244d183530f66 0x279c026821103a6) (w 0x1e1c44c877a809b 0x4fa0e9c04d0293 0x198410e81eb059e 0x13c10782130afa)) (q (w 0x1fbc11a82f50ac6 0x7ae3ec873f0eea 0x8460a18421104d 0x8441e984211079) (w 0x153c0f580210ee2 0x279c44c84610936 0x1b8a0f5c1d3009a 0x173c39e82118842)))) (q (q (q (w 0x108408542a1846a 0x1d9415085db0436 0x7ac3d888ad05f6 0x1fda0f5c1d30042) (w 0xa863ec877501de 0xa843f680550fe1 0xc543bb40558936 0xab614c853b0e36)) (q (w 0x1d0c3ed82cf0381 0x37449e813f046a 0x17341078213055a 0x22420285db0cfa) (w 0x1543b388b10ac6 0x126c23089e70542 0x1360f581d3009a 0x22b417d80ef0ec9))) (q (q (w 0x7ac02687a70f66 0x702026c1d30936 0x15616882cf0426 0x1df44f3851106d1) (w 0x13423084db0d0e 0x19c20e9c78b0e3e 0xe7445682fb010e 0x13401081d30f0e)) (q (w 0x93c43982f8810f 0x22c435380650c52 0x1cfc054c4450152 0x279c04884130fb2) (w 0x13401086870b26 0x19417841d3810e 0x1114107821300c6 0x1dd43f781eb85ea))))) (q (q (q (q (w 0x24420987d90e7e 0x74c4f380830b26 0x21c02684510042 0x28543b9893c810f) (w 0x25434387b30b26 0xd0204ac7b10ef6 0x1eb44f387650106 0x114404387b1012a)) (q (w 0x3ea026c021009a 0x193c20f805b0766 0x34408086f30246 0x51431a80a10b26) (w 0x1e2c3ba8235115a 0x164a043c07b06c6 0x3e6050809581f2 0x8402689e7010e))) (q (q (w 0xf3c05788f4810f 0x1b6c0af81af031a 0xd8c03d808708a2 0xe2a026c021009a) (w 0x194149408781a2 0x5b402640af821a 0x284c4ed877c809b 0x14ac37940fb88ae)) (q (w 0x167c509844b1116 0x164c458862f0c52 0x115c07d89db0203 0x1b7207dc9e7009a) (w 0x281437986e3015e 0xecc33f86a7088a 0x167c1fc83f1017e 0xccc01386630c5e)))) (q (q (q (w 0x279c07d81490202 0x217445640af88c2 0x113207dc4570916 0x34405441018efa) (w 0x1f6439f87750247 0x18a4220844b028b 0x164c08088b10bb6 0x13422b89db01f6)) (q (w 0xccc0d688ac81f7 0x112c20887ee8203 0x22c431481010b26 0x12440b7410188ae) (w 0x22c42ed86290882 0x2bc21080fb0202 0x2be0b6804d0042 0x1cf207dc2f90849))) (q (q (w 0x1e2c3ba86f3046a 0x5be1cf83e28203 0x1ddc3a187db06fd 0x116c22e8938831b) (w 0x15602a821a835b 0x21cc0b384050849 0x2fc441863482cf 0x67c05e8283035e)) (q (w 0x2f63ba807b1252 0xb440d7c1cd0581 0x44400b829505e2 0x56c293832112f6) (w 0x15dc2be80bd0b26 0x9c2b182350b3e 0x1fa44f387750c5e 0x843ec873f0f16))))))) (q (q (q (q (q (w 0x1d0a05ec04d08ae 0x2f20e9c18711d6 0x2be0b680af01f2 0x1acc50c839f0709) (w 0xe644cf40bd8f62 0x22c42ed810705a6 0x105402280308527 0xe6432b810311fa)) (q (w 0x10843fb82d5127a 0x18a42ed83c9017a 0x1cfc17a820b1162 0xa4c37987b10fb2) (w 0xc40a285928063 0x50c15a80af0042 0x1ec44f387750f16 0x24242c94031809a))) (q (q (w 0xdd40fc40bd81a2 0xb5450e89570aae 0x284c1fe88b10cfa 0x51606889d70522) (w 0xa4c37984210fee 0x1dd43c580a10b26 0xad44f380310042 0x1a7a018c0af0286)) (q (w 0x2e40b7820b0b56 0xda2156c7610ef6 0x1c7c28882ad0efa 0x136c4f3803108c2) (w 0xa6407f89d6855b 0x3340a642f3808e 0xab41798094862f 0x84057803113ce)))) (q (q (q (w 0xe740d88670855b 0x2bc010877b0f0e 0x21c18c432f855a 0x8419782f30b26) (w 0xab44f38031015e 0x3e4018402182da 0x1a9a010c16d0042 0x159a018c44501d2)) (q (w 0x27c187408780ee 0xcfc3bd40af8072 0x279c3b040e98efe 0x1d9446582a481f3) (w 0x18bc31289e70ed2 0xbce1698306855b 0x7ca183c4210db9 0xb5c17981e10696))) (q (q (w 0x1b743468107133e 0x18bc2cf88b10bb6 0x1dac3b285630afa 0x279c210871b0eea) (w 0x7ce26d82ad01f2 0x1b2410582210865 0x11540ed81f304e6 0x1ba407142ad8042)) (q (w 0xa4c08581850dce 0x3a408088e7134e 0x18bc31282730212 0x175a071c5630afa) (w 0x1a44145861103c2 0x1b440b280b90436 0x1e2c3c285110f06 0x1dfc3c0871f0ef6))))) (q (q (q (q (w 0x18ec45885db04e6 0x840278647004e 0xfb2071c0e3025e 0x1cac3e187cd0f7a) (w 0x15dc45885db083a 0x1e92074c235004e 0x38c074810b886e 0x21cc09340e384e6)) (q (w 0x141a074c2dd0326 0x3a4173851d04aa 0x284c14581e9080a 0x1e0c36880b90436) (w 0x1e0438f877b0f16 0x22c431485db0a9e 0x3a601386630c76 0x68c12b80c7078d))) (q (q (w 0x275c16782d10342 0x187c10d884b0892 0x1bac37686d70dd2 0x22c42ed82730202) (w 0x158c2be80270aee 0x10843718293046a 0x191c07180e90526 0x840f982ad009e)) (q (w 0x237a074c4db0a9e 0x8422a81db0cf6 0x12cc12c849e83b7 0x284c105877d1166) (w 0x191c4f387610172 0x1e2c3c286d1009e 0x7ce0ed80e90042 0x3b424f84170539)))) (q (q (q (w 0x96603c8049002a 0x9641a783ab0721 0x13c411805b0c8e 0x1fa408a80490892) (w 0x136c01087cd0fc2 0xd3c4a28390853b 0x13c411864704b2 0x1dbc4aa836b00b6)) (q (w 0x50c4f387691196 0x3a426d854f0042 0x22b212cc1f303b6 0xab64d3805b1352) (w 0x2ea16bc1150092 0x1f1416c84490a72 0x164c0cf812505ae 0x2fc068884b0242))) (q (q (w 0x15dc31d86630416 0x8d401380b913ae 0x153c010829d0532 0x7cc12c81db01d2) (w 0x9660838a028243 0x1d74080c4210201 0x1dba14ec5630afa 0xecc48f42dd93ce)) (w 0x2fc4f3895507e6 0xcb41c9805b029a 0x198c317859f0756 0x2e7804e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,14161666199),(3,1080984320984899696),(4,9187564043223227007144),(5,131956093378672),(6,68727262290027),(7,139104395444257),(8,1761313),(14,119861197521010),(16,136354945515551),(17,188591442872195216207427061292494920106301537737867378),(18,66527433523256),(19,420),(20,1040418382992457758),(21,810745250310135841),(22,16174932113),(23,9187239745015581425809),(24,123615579906890551083130902),(25,14362787926),(27,517946946456313882),(31,86442144147048117584379915),(33,136901345615986),(35,986406528108871734),(36,409860003831472142),(37,4243016879569996300310),(38,1117021915707818015),(39,416),(40,139104932995150),(41,118211393142935),(42,29233489526839273614888698357685578835960189435936),(43,7932820613957418115217),(44,7637740271568837353617),(48,2312449737668424247267662166745110),(52,13892722831),(53,120407127457825),(54,931007081019790585770514645048),(55,9298239990315115569184),(56,309521583996816497658714054690),(57,16174686353),(58,15704342561),(60,409860003831472150),(61,14698537099),(62,32038157726939636452900870),(63,8855369496720516964464),(64,39880612835046621321395870992745816074),(65,8338914727845095194738),(67,127007485976721),(68,9297978734806208741408),(69,10551947481160811274251),(70,12415533088),(71,14020088512500852424763),(72,542280003749715227038449917975),(73,34758794281953104350126102),(74,117660227412000),(75,562993937846304800),(80,15503909071),(82,421969577030705656456758333513648002187274),(83,9186996507748172447766),(84,247614304908503967882344128534),(85,16107044897),(86,132506990272657),(87,23575935203518019092471814),(88,968323949811458074),(89,118207768846450),(90,39881261899389527615064919489227513878),(92,66524144861216),(93,7505377983404543734616880419979314),(94,66195551488298987227963415),(96,7383693401798483610300884095459404),(97,963870386419859479),(98,711652309847171095),(106,212942008510136900825406062598),(107,1823976541990764550),(109,64684246675877801239207990),(110,1135009372893020214),(111,442401),(113,337598992326523045656825698608656568025119),(114,247614909666638241569009909766),(115,1841990940500246534),(116,626472622171477013421330006047),(117,118211594100883),(118,58830449360938),(119,37783175091530654948974624),(120,8670956121173276180594),(122,62126165458961),(123,1445724207648178236),(124,12482723894),(125,15054128486197249015840),(126,828746454143238289),(127,120410952581143),(128,6369303088167984243319423779102751),(130,2515308503280075520234416035397666),(132,981886983817388059),(133,41210814492983770222041689563295121439),(139,136904365744242),(141,222846737750257574251306500102),(142,16980517037),(143,14026743895),(144,626472622171531056616858451999),(145,247614304908503979427350446111),(146,579392512634829878631049125920),(147,222657816199244),(148,517972787932028935),(149,5302231072),(150,1080977172481114166),(152,921139219441970303187357696050),(153,891425031574052344718489354278),(154,34155844131263923389603874),(155,12214255646),(156,1139547607003398258),(157,1121528813869998255),(158,4026925088),(159,4026990624),(160,96723400707168341942788128),(162,309521281802183002012665511967),(164,1080977172749303840),(165,1288047087694594062),(166,1288047087694561294),(167,777502516148259315945191202842),(168,113808983597131),(169,136905372598441),(170,517963990765641781),(171,14351832620417824284678),(172,1612398074918617126),(173,93695994163116321102151711),(175,8670987648569691291822),(176,2028456385810464504892163100950546),(177,8043618185734082969631),(178,41209840848156351547838317052777717783),(179,15054128497742993547296),(180,1441218405171699737),(181,139104932995186),(183,968317352741691409),(184,2176931990524217401358),(185,767579045237236939775961128998),(186,36225803781362843976263949142540419103),(187,55497297285360226941985524556241297431),(189,1751918947952836614),(190,139104932913266),(191,1769933346462318598),(197,4665493985154719288114523450630166),(198,435612942355255766498880383385895665139728),(199,74962293205176722878677106),(200,124804368777350),(201,14905419600110310195234),(202,2312442299146564760276648040136722),(203,9298280541963685331113),(204,76473708761182573554008179),(205,9335174029561348718773),(206,1135044011470176463),(210,1058466322915647630),(211,1324114368224616454),(212,3691380761),(213,517972787932479526),(214,202317723639887),(215,11585037196439035723821),(216,127008291610738),(217,9298276032309361516649),(222,562982392705581081),(223,8670956121169920614514),(224,51509653890049997393332488773183012898),(225,391843406298734618),(226,72846488039968137544138784),(227,76473265746556739791331473),(228,14351814606019314769930),(232,284756435538791053435712299034),(233,138542424866851),(235,1058472916629209118),(236,1058470171944280203),(237,76473708761182570533511199),(238,30829084315358019092299782),(242,7890565455356656166736593024065546),(245,2292159897098957734867316498489366),(247,61146921975063847792675913575528988706),(248,98967926169768),(249,626472622171386902392294604831),(250,33801217365467661710479232388333880489371964375074),(251,940872213216484013513196118092),(252,4427745561524495286324),(253,1121528813870252205),(254,132505581248714),(255,1612415116274950179),(256,463918595677175822),(257,282267860447734166629275320337),(260,1585333595127021600),(264,1139531116073041948),(267,277328793864097631546246447120),(268,916141522391061676920597569591),(269,1441218405239021600),(270,777461105199692869254003482673),(271,1085463728806412321),(273,47834259308566),(274,1085494517749325969),(275,41210956469844951006652784098117148699),(276,6774587281134452704862012097265734),(277,37783101318056362429972514),(278,11585325462549315379253),(285,11289668611578937106450),(286,159),(287,34456525915544701768908806),(288,14942272545964605792262),(289,10604380193),(290,8855274924974552252467),(291,1080977172481056822),(292,6369444173131509922946491580030998),(293,68727060914236),(294,127558852821201),(295,15089702383366206349318),(296,120410953343090),(297,450647957179610338971116322833),(299,13355924648407215857675),(300,76473708662040148289249307),(301,30225359252794556111101978),(302,1819518574713471015),(306,299613227610234533879222730786),(307,4612203994514123972650),(308,13872496542763081728041),(309,127008022773910),(310,74961149299900563212877938),(311,940872213068901052624753295441),(312,792729752825061391),(317,7896044183110117752863),(322,1825612476385536330874805383479311),(323,1558295503815794719),(324,1121528813870309490),(325,13208413748962376736809),(326,544997683157721120),(329,265742616732360733),(333,9187293788211378331798),(334,76473708662076436267294751),(335,563013729055604768),(336,623996739915803103572584259616),(338,12765556770005957468186),(339,9187311814154826997899),(340,9335174030106943537182),(341,129206508986507),(342,53198860900022551690035215),(344,1558295504822640714),(345,12987588794061976715296),(346,136350046027809),(349,114852565058373784709718043),(351,71952335094390630085134960507564015639),(354,94909974516707936260407322),(355,8486322015906839584791),(356,1139544862318485692),(357,4665464295147507620796584285175839),(363,435805068493128860833813889055),(364,916146359274931756155043266610),(365,8855274910680699306016),(366,15704342582),(368,132506654728337),(371,270902575947371450929600505849945403310379610946134043),(372,8634058098081557733406),(373,74962256073004388922425374),(374,139104931954745),(376,136122750940485778154724214206602305159174),(377,32438411845661),(378,247611886318976968973818789919),(379,5801393134317350144945693674176543),(380,1837523629521952844),(382,7139687978509574490378925498253318),(383,9297870644017105207326),(387,1139531114462232604),(388,9298239963925561212958),(389,4026990640),(391,23575307942155871548686342),(393,34155844131274918505881634),(394,940872213253386511607575027746),(395,10551785325735635435527),(397,9298240006267967594703),(400,10551929453568162258958),(401,9335137998015349252265),(402,101712409124881),(403,1468220762757849094),(404,309521583517102044509360095249),(405,96768433111182),(408,136904701190297),(411,12617969311018801094687),(412,202317723697169),(414,136904701657295),(417,1625818158386462726),(419,5801393134317497750423480742182943),(420,5801308951070280309111458366570630),(421,10551893412126692425745),(422,12987588791867315503136),(426,544997683224838176),(428,247615514018881117781284241414),(429,1414163272303001611),(430,12175256455500821782538),(431,12175328513094859710474),(432,1072108970797892674968132771862),(434,936862535235526801),(435,792357796619918102712984354848),(437,65893320177534707198853134),(438,15503909014),(439,138549069316129),(440,1630361895557537869),(441,13429788193594314154028),(443,950361788171845811),(445,1135043459901522009),(446,450642212826580781818586660874),(448,856757880895007686586643243027),(449,517972787999858726),(451,470998320466051795553780915749505871372314),(452,9297870644020326653985),(454,4746653355892999837050313785360439),(455,117270416733627991049125920),(460,18136064266755552825303066),(461,9187577554025263587538),(464,193519885656144),(471,4868357695575536308212293714706464),(474,968323951623405599),(475,284756435391235138334423597062),(476,1139543212648169648),(478,100949475293838794884833294),(480,39881586497192807100286866479332458527),(481,12470404365078758055954),(482,1139547609352028274),(483,247603725516224686323537100806),(484,120410953375858),(486,118211661160562),(488,102265185058849),(493,16174686381),(496,409875398806208543),(499,56826525286097205461726659307928371206),(500,389298149470488493894053819065873750753298),(501,1540279456911376406),(502,435612939698086789559169020407340656230416),(503,8670956121173276205203),(507,63779392602162),(509,136351656902713),(512,1179681),(513,12618090908207934595091),(515,8855491099960185692214),(516,1085496716705276043),(517,4612199478816646881294),(519,199018785882147),(523,409868250168680467),(524,76171477040524195503800350),(525,34458297014635613919461382),(529,193519952724000),(532,68727262109756),(533,1540278906819895321),(534,7584022607),(536,846816880043695580120248672326),(538,3506207),(541,29922832695026112912244742),(542,517972787127312463),(543,1080966170586767418),(544,792357796619792001923417751584),(545,1855549574513688593),(546,17594266599438),(549,193522167373856),(550,76171477058551791911370810),(552,129208120270962),(553,15705358563),(554,15436898419),(555,15705333875),(565,108202661326179745518772275),(566,2028377149487147582856308617043978),(567,41210936098283714778547633101478297631),(568,14362001441),(571,63228026216474),(575,1080983771161509920),(577,931043344219167655751412285492),(579,74960263824619689279438880),(584,193521630437408),(586,68727060914235),(588,16711614633),(590,86441553801713007995387935),(609,9335137998015014060238),(611,277331515939561726010775109666),(612,13429788191944845393964),(618,9335151511563211866284),(620,32040223946949319195189258),(638,1666451723256750181),(639,15638126742),(641,4612203982416341590042),(647,1139547610090717298),(648,1116994974383554617),(650,124258908258418),(657,13724918087124272185396),(658,13724936103172250435636),(659,10551929453568162258970),(660,139104933027954),(665,138555177107571),(670,563016481593032760),(676,1121530463808970936),(680,1053962174002225302),(689,432),(694,14315123789751604543522),(695,2312442300355490579888528234397714),(698,15089887040847405711394),(699,3449143),(701,136905372328081),(702,3547451),(709,9335174026808475754610),(710,1441218403963764753),(712,3318043),(713,14362820694),(717,111829881547431942942285874),(719,3514655),(720,3547423),(721,14499591230488700059682),(722,139104932503705),(723,14794739135668052885538),(726,139104932528242),(730,1751932143837470730),(733,118211460325511),(734,3186995),(737,3350835),(738,3383607),(742,3547447),(744,32989308665882),(754,3547457),(755,120410952753266),(757,12064621012759039246370),(759,3219787),(762,3285329),(764,9335174026812032729202),(767,12212194965348715659298),(768,62126165319697),(770,3514703),(771,1010267275345448851108805279782),(773,3758489632),(776,30790016974870),(780,3514711),(782,226506979254304),(783,1116992773615460380),(784,3357640720225304567830),(786,3514715),(787,1080944184179867760),(789,118211392725106),(790,66528238829624),(791,428),(794,1116972981198831736),(795,1441182120080048145),(797,3449191),(798,544997684231733304),(800,63475173277808086433841299),(801,118210788769875),(803,3416427),(807,129207314800782),(812,11437499272096421175334),(815,563016477901586463),(816,3416435),(817,3449203),(826,139104932995279),(827,139104932528309),(833,118211392749703),(834,792375319070627035314632597536),(839,9187564043225106022514),(841,1080949682140225564),(842,1080950781651591198),(844,1441184320109936669),(851,17594266632214),(862,1585329197348552721),(866,1080977170870444062),(868,139104396075184),(872,8634112156672665083962),(882,1121498023584948377),(888,139102919049249),(904,14429872275),(912,837749804301860922),(922,1441220608355901472),(924,124806650757288),(926,1414162721943052317),(928,1711543788650274848),(930,1135006073687965820),(932,1116994972370288672),(934,2312474499490454489182211777249312),(936,7600896314770914394139),(939,819742001720664094),(941,18438295717155610491609113),(943,1044962122311000233),(958,1117010367815032890),(964,981902929823907954),(974,118211392708743),(977,2312442301262406305528384630046738),(983,8043708259925788049435),(986,8043744286519219970071),(987,7505070978810781734718419558088734),(997,131951999451169),(1003,13892706439),(1011,1116992773749678110),(1014,1117024661197946937),(1017,11806479223651947700256),(1018,960756330244797695200460029984),(1020,120410953269362),(1021,37783396492985339040170016),(1024,196819561537571),(1025,13893189774),(1028,63779392733266),(1031,86447346669393529881427990),(1033,544999334170386520),(1034,68727597850732),(1035,8486484160886587252763),(1037,931005871798895159290219675704),(1038,563012083009732650),(1041,50032946708506),(1042,32989308600346),(1044,792356586586802898517040226336),(1046,111230030553349177867632670),(1047,1085496717980590253),(1052,14430126287),(1053,190229135450194),(1056,9150404802557564420126),(1061,1396182408629731366),(1062,1441220604195176496),(1063,8486430102296889712670),(1066,11437499272096421175318),(1069,1139543212648366288),(1073,138550948626493),(1074,98416425255046),(1075,3514721),(1076,2892097),(1078,136905372786872),(1080,3416379),(1081,193519348719648),(1082,1134987379708313724),(1083,13651113095330338922551),(1084,616564261504849560192244039702),(1085,9187500967539139477657),(1086,8338896710697806643314),(1093,1117010367546597430),(1098,1139547610090455154),(1100,7583948832),(1102,118211392708750),(1103,139104932921458),(1104,6368939089060312379133258705018920),(1105,8080511648040630501465),(1106,136905372311697),(1108,8633787858466026315806),(1109,132506990543021),(1110,174),(1111,132506722033840),(1112,413),(1113,16175169712),(1118,9298244509318241452204),(1121,833263249520951440),(1125,8043618185727237677083),(1127,8120885328),(1129,9298275992726473170974),(1131,187),(1135,1139543212648317098),(1136,16711819448),(1138,75264524642109965081100456),(1140,13355960682153647882282),(1141,68723436568618),(1144,1139547610493157490),(1147,1711436585461702716),(1149,14430101654),(1150,986406529451376754),(1151,138555177181299),(1154,16710967353),(1156,120410952876146),(1157,1058466322915647686),(1158,16712106153),(1160,136905372590256),(1162,8634058125027579117706),(1164,6107578442),(1166,12765664862997775466522),(1168,13356005721448725102666),(1169,1121528813870252208),(1170,11437373169657520111647),(1171,1121528813870399661),(1173,15089999657227509891106),(1174,9335137963375833579550),(1175,16174686377),(1177,837768498281513018),(1178,136905573982418),(1179,12987588791862953426976),(1181,1441184869798633497),(1182,1441220604195176480),(1183,810742502202261534),(1186,1712160),(1187,1139539913509036205),(1188,14430027799),(1190,1139547611097325726),(1191,1012672735531866478068896120864),(1192,1139543212648366256),(1193,1139547610761625714),(1194,8634112154473641828406),(1195,8389492795),(1198,136904768422005),(1201,1121528814205984944),(1202,13208413754460270772294),(1203,136904701657257),(1204,8670956117324985655441),(1205,119861197529203),(1206,252569993078367505851036745734),(1207,136905574195431),(1209,517973337956999210),(1210,1135043460707532914),(1211,62126433763345),(1212,1693419987324821559),(1213,11437373169657520209951),(1215,136905372598448),(1217,32438814507037),(1218,136904701657303),(1219,12322934004626561294410),(1223,6107627552),(1225,139104932921525),(1228,4026990623),(1229,8043744285425212391538),(1231,1441184320109928477),(1232,30225285546889652440727562),(1233,1117005969499996217),(1234,8855419042361449373723),(1235,517946396431958042),(1237,3357667741823068790806),(1240,16711614581),(1242,68723436552224),(1246,111829881506892948957519927),(1247,708177872841491411418101317646),(1251,10604445729),(1253,16175169735),(1254,1116994972370542650),(1255,1135043455740772441),(1256,8670956121173276352647),(1257,68727060520992),(1259,2176968032515577339926),(1260,127008224501875),(1262,9298140900131283918875),(1264,1135044011470151795),(1267,183),(1268,544997684231725112),(1269,130300517490803),(1271,14020966784797604536352),(1272,1441220604195110944),(1274,10604478497),(1275,1139547610493149365),(1276,113260301500449),(1277,126454441230369),(1278,563012079787958289),(1282,203417369329699),(1284,15905824827),(1287,119857371365409),(1288,128653464518689),(1289,720928),(1293,11437526317883373985814),(1294,655392),(1295,960749673774033640112840310822),(1296,1080983771161509969),(1298,8855148803290304872478),(1300,96723363565939879458504734),(1301,277331515939561726011110653986),(1302,886437612163849164542370693178),(1307,108203325485551235583762470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf40b4823901a9 0x255407681cf060e 0x1a9c0a5801513ce 0x22c42ed83dd05ce) (w 0x158c2be862f0b3e 0x112c2c940d5881e 0x22c431480d502d3 0x7f40b440d585ba)) (q (w 0x22c431480d5069e 0x128c0e7843a81ab 0x12cc0fe834f093e 0x22cc09280c70b26) (w 0x275c4bd801b036a 0x82c16782d11426 0x2e410d82991096 0x15dc32380d5046a))) (q (q (w 0x22c4013804f0bb6 0x7cc090829d0042 0x4d206ac0e903b6 0x86c40d84050a3a) (w 0x1d8428884870172 0x176c33989e701d3 0x1c7c3c587871162 0x48606a80210f02)) (q (w 0x1d920edc9e70ee9 0x22b417d81f3926e 0x7f6458862901aa 0x8e63e6846f0f61) (w 0x26940ab81ad0ad9 0x269a14ec1430f5e 0x6d414e814b04e2 0xb440cf81830036)))) (q (q (q (w 0x212c10589d7059e 0x8e405c82990436 0x7f41398235115a 0x22c432a85db01aa) (w 0x9c2bb862f0b3e 0xec168807c83fb 0x1dd44d38037018e 0x454024801513ce)) (q (w 0x50c39f87cd101e 0xa1a11cc62f0b3e 0xf63178625007a 0x105c2c185ef06bd) (w 0xf4033c30f00ce 0x1e44118443002a 0x1da446587710092 0x15b201ec8b10e36))) (q (q (w 0x9c608a81570f86 0x6d413882ad0295 0xb440cf81830036 0x212c10589d7059e) (w 0x8d405c82990436 0x176c11c89e7007a 0x15dc317859f1162 0x3540fe8379004e)) (q (w 0x52a00dc1210936 0x15b40e4815700c6 0x84c066813f059e 0xbd40f5821d041e) (w 0x1ec445682fb0eea 0x1fbc3c5873f0fb2 0x158c2be862f0b3e 0x48617d8774807b))))) (q (q (q (q (w 0x12c412c81cb134e 0x1e2c01e815f06c6 0x52201ec49b08aa 0xe5c4b441fd81aa) (w 0x195422184e50d3e 0x3d610a80f48473 0x12ac25988b10471 0x11ec0fe815f06c6)) (q (w 0xf422a87870f06 0x7f601080d50036 0x6841a581110101 0x275c32c83ed05a2) (w 0x1fb412288ad0436 0x1f543ef89e70ee2 0x22c42ed87ad0e6e 0x9c2bb862f0b3e))) (q (q (w 0xb3c4b642398042 0x212c1078213019a 0x8d405c81eb0436 0x1ea43e8872f0eda) (w 0x9c2bb88b10bb6 0xb3c2028134850f 0x268c05c821b06aa 0x200424887a70eca)) (q (w 0x22b417d828708f6 0x35400d803d0472 0x18ec45886290bb6 0x8e601081fd004e) (w 0x1fe003807f0c9d 0xa7622a82fb02bd 0xab635580770c9d 0x69403b84210d25)))) (q (q (q (w 0xab423d84e5072e 0x72c179807f0886 0xd8c25584b10966 0x22c432a823902be) (w 0x6c01e845503fa 0x1dc200dc02101aa 0x6c06a854f01c6 0x18a44f3810b0922)) (q (w 0x1e1a01ec01b1162 0x1e0438f878b01d2 0x1de45886730bb6 0x73c187863705e1) (w 0x33406389a7039a 0x203c3ba81150092 0x1f6439f87cd0fd2 0x167c45885db0286))) (q (q (w 0xf043b8407f8c5e 0x105c18740e38fda 0x24541ca8035069e 0x4a418e805b06f2) (w 0x1da44aa836b12ca 0x50c3b7876d0e36 0x38c22180270c76 0xde44f3807700fe)) (q (w 0x8400d88b1007a 0x73c187403581aa 0x49413889a70296 0xb3c0c180cd018e) (w 0x9fc107821306aa 0x2e414c821b1096 0x38c2218035046a 0xde44f3807700fe)))))) (q (q (q (q (q (w 0x167c45885db007a 0x6c01385770c5e 0x1ec201ac02101aa 0x22c431487ef0922) (w 0x95c1688080807b 0x11244eb813f0516 0x1f7c3f287ed0ee2 0x191c013863b0f5a)) (q (w 0x1de01088ad009e 0x22c431484910ec9 0x49422480ba80ff 0x2061aa8593017e) (w 0x8d414c828d04fe 0x1dc143847b00fe 0x15dc4f38149007a 0x6c01386630c76))) (q (q (w 0xc9a01ec02101aa 0x7c107825f0bd6 0x2e410d828d1036 0x14445168a370516) (w 0x1e1c3c186d10ec2 0x1e0438f878b0f0a 0x18ec45886730bb6 0x15f4080401f804e)) (q (w 0xa6402a40778ac6 0x1cbc3b682350172 0x22c42ed87df0fa2 0x164a02ac0270aee) (w 0x275c4bd80bf0d06 0x1fb412287710c4e 0x1ec0138577000e 0x25141b288ac80ff)))) (q (q (q (w 0x1a744aa8965063a 0x18ec02a88b10886 0x275a071c021004e 0x8d414c828d0102) (w 0x15403f847b01c6 0xde44f3801f00ee 0x9c331863b007a 0xd401080d50036)) (q (w 0x1444134894e8037 0x14640b389e70ec2 0x1e2c3c687830ef6 0x19cc31487810e3e) (w 0x7e010801b1162 0x85c2b681570695 0xb3c16881a3036a 0x1d0c11a821b1096))) (q (q (w 0xd63f187770fb6 0x155438d82a31455 0x21cc16a893d0e6a 0x22401a85190fe6) (w 0x7c4f384410542 0x19f431485db09b6 0x15dc317859f1162 0x8424d801b004e)) (q (w 0x1f3408a8502803f 0x3bc09040358fee 0x1fdc16a803502be 0xd624d87d90f16) (w 0x28744c7840504dd 0x12aa01ec8b10cfa 0xf43bf836313d6 0x11543c0878d0a32))))) (q (q (q (q (w 0x1a14236403d8936 0xb1416782d10076 0x279c04487770436 0x1f6c3a189bf00f2) (w 0x176c0a187cf13ba 0x15dc317859f1162 0x1562b1857d004e 0x15403bc2d50cbd)) (q (w 0x2060ab856c80ff 0x163410682cf019a 0x63410d8249058a 0x23c3ed87430eee) (w 0x12c404484b30396 0x1fc1b1829d0956 0x126c22a8035007a 0x15dc458867d0bb6))) (q (q (w 0x842b1857d004e 0x7e00f84db0036 0x1ec1f789d10e41 0x101418a8540806b) (w 0x22c440986730cfa 0x1e343c1847b0a32 0xf638f878b0f0e 0x12443d9831b00a9)) (q (w 0x1fdc3f888b10c52 0x76a02ac03d08aa 0x15403b87d901de 0x126c00d8021007a) (w 0xca41d4401f803e 0xe3c40a8a1d0976 0x170c2de85f502ce 0xdc450e40558b7e)))) (q (q (q (w 0x1504171840504ca 0x9cc14c821b089a 0x141c05180550476 0x19cc33186470e6a) (w 0x13c26d85e510ce 0x18bc40488b1004e 0x1b4401e85630a32 0x1e2c3c2878d0f06)) (q (w 0xf0a01ec7810e3e 0xf5c2ba82d70c1e 0xb3c168819f018e 0x18444bd850b0a0e) (w 0x86c32c828b0416 0x1ddc04482350532 0x173431d866313ce 0x158c22480270bca))) (q (q (w 0x1fdc3ed87430fd6 0x6c00f803d0fc6 0x12f425040558042 0x79410b407f839a) (w 0x53c14881110ada 0x1fc45682fb0eea 0x167c2be86470372 0x158c02789b5027e)) (q (w 0x1f843f4862f0892 0xb5426d87d90e7e 0x6c00f803d00aa 0xf402a80770042) (w 0x156010801b003e 0x142c03680bf0c85 0x1ddc11a82990c22 0x6cc4b2831d13ce))))))) (q (q (q (q (q (q (w 0x1fdc3f587f10892 0x18ec45886730fc6 0x1fba036c0270cc6 0x22c433e87e911ee) (w 0x15403682d50cbe 0x7c00d8021007a 0x12841b980ec8037 0x19443378131056e)) (q (w 0x198c16782d10aea 0x7b4250401f804e 0x6d41c1403d839a 0x4fc305801f0376) (w 0x3dc18640558892 0x50407c406d8966 0x1c8203bc8b10bb6 0x604155879d00ae))) (q (q (w 0x1df44e6869f0ef6 0x269450984430922 0x1e2c08489dd00ee 0x89a02bc8b10c52) (w 0x1de3bf877b13ce 0x1df443e80050aa1 0x6c03b89e71426 0x4d203bc02108a6)) (q (w 0x2e410d881b04be 0x10144f387610a22 0x1e0403b89a51426 0x19cc2ed878b0e3e) (w 0x15e01080571162 0x212a03bc9e71195 0x334138808f8342 0x275c0f482cf0572)))) (q (q (q (w 0x1cac05c82990436 0x15dc45885db022a 0x1f343e28077004e 0x15e0108057022a) (w 0x284c22980830ef9 0x6c4f387610282 0x8445885db0f16 0xcb4248877a80ef)) (q (w 0x1e1c509877d0ff2 0x1e34458862900ee 0xeac1c940778036 0x35612c87f68147) (w 0x11c041814108a5 0x18a42ed89e702d2 0x3444eb40e39162 0x6c01080e281d3))) (q (q (w 0x3ac0df818e81c7 0x25d44e788a308a6 0x284a075c3c91426 0x38c37a80eb06f6) (w 0x15c03b80d5020e 0x1b8a071c0210036 0x1084377849104a2 0x41c0b488b10c52)) (q (w 0x1dc06a88b10c52 0x3ae071801b00ae 0x60413680450045 0x23f406c89e710ea) (w 0x228c35a83c91212 0x284c221837b139e 0x51c03040238fe2 0x8c37a40458402))))) (q (q (q (q (w 0x35445880e301d6 0x6c02b8077020e 0x22bc1fc40238206 0x82c2c9805789fe) (w 0xbec3b080b90a4e 0x2fc317859f115a 0x97c08240778d4e 0x18f440d8213041e)) (q (w 0x1d8428880b9027e 0x19cc03b878713ce 0x1e04011801b1162 0x843c1878b0e3e) (w 0x15d4337848280ef 0x189415287b081ab 0x28a071c7cd0c5e 0x12402d80e3065a))) (q (q (w 0x1a9c06885930f9a 0xbc2051c9e70eea 0xbd40318213041e 0x1740e482be81c7) (w 0x3ae35385630c02 0x1acc3d8805b1139 0x28c3f780e301d6 0x12406880cd0b26)) (q (w 0x1f344f387750d4e 0x1dc01187d90e7e 0x2e4105805680ef 0x222c41183e680af) (w 0x1c6c3b2831f00c6 0x1ed429382c70ed6 0x18640a1801d0b26 0x18bc2cf814b002a)))) (q (q (q (w 0x8400d89e70d4e 0x28c47d81688147 0x22c43538629017e 0x23ea03bc02300ee) (w 0x2f43ba40a3817e 0x242404a40bd817e 0x2fc00d8077017a 0x8e01189e70d4e)) (q (w 0x4fa03bc0ad1159 0x4544f387750732 0x8c3c582d50f9a 0x2b61bc801c812b) (w 0xf3406c87110c81 0x1a7c3c38409031e 0xe5c19485bb0626 0x263c50e8749080a))) (q (q (w 0x40c45885db0e6a 0x1dfc38f87810212 0x2e43f980ad0f5e 0x22c42ed81431196) (w 0x1c7c0b2877e815b 0x2094151837c817b 0xb54044893d0fe6 0x1cd424d8063017a)) (q (w 0x52c35388b10bb6 0x167c00d8095015a 0x8c2a789e70c5e 0x2f40518440817b) (w 0x22c42ed80ad0d4e 0x6c011854f13ce 0x68c11f40ad812a 0x149c492897b0226)))))) (q (q (q (q (q (w 0x1e0c3bf87610a22 0x65205ec01b0042 0x1a9c2e888250192 0x1fcc15188cb0ed6) (w 0x2f416a8089127a 0x167c2bb873513ce 0x22c431780270bb6 0x6c04a80ad0b26)) (q (w 0x9fa044c0230a9e 0x15b204aca1b0f46 0x3340e4823f011e 0x2c4089810f012a) (w 0x144439a821b05c6 0x1e2c3c1877f0ec2 0x9c2bb87810e3e 0x8c01088b10bb6))) (q (q (w 0x20a2047c01b13ce 0x1da204ac8cb022a 0xec00a830f07d2 0x52c1cc81870136) (w 0x94c35385d1104a 0x24f41fd80f3012a 0x167c1ee808f05aa 0x22c42ed83670c5e)) (q (w 0x279c04480230a9e 0x1e2c39a80bc8113 0x149c1f08768811f 0x2242c9808f012a) (w 0x9c2ed859f0aee 0x8c4f388b10c5e 0x46c17287f48113 0x10404c80cf02f6)))) (q (q (q (w 0x176c206804500c2 0x1552020c8b10cfa 0xa12022c45f08ba 0x4bc3088445013e) (w 0x1d8438f854f084e 0x114c078877b017e 0x8c01080831212 0x144400d8089081a)) (q (w 0x1e8a047c10313ce 0x15dc171809f1436 0x344013813f0c22 0x6c011808f0b26) (w 0x1e0c3c5871f0f02 0x279c28887610042 0x6c07f86a7011f 0x70c2c940958112))) (q (q (w 0x1d8404780950133 0x36431a408f93ce 0x187c0df890901c2 0x20c14987f308a6) (w 0x176c16a813f008e 0x5143ba40479162 0x4fc1fd80470b26 0x8c4f3808f05aa)) (q (w 0x112c00d80890042 0x11c2c988b10c52 0x23c16a813f07f6 0x6c011808913ce) (w 0x6fc213401b8042 0x11e02d864e8047 0x54431040898642 0x279c048408f9356))))) (q (q (q (q (w 0x6a048c40d00c2 0xa3c470401b82da 0x216c4a8820b0c16 0x25600d848913c2) (w 0x230a04dc9e10035 0x249c491886d0276 0x25422b8489049a 0x27dc472409f8036)) (q (w 0x248c11280090442 0x26c1d8848903f6 0x6c04a8457013e 0x6c0a9868e812b) (w 0x27e09d88ac8137 0x26e04a89450135 0x1eb439b87d503a1 0x2c2056ca21134a))) (q (q (w 0x50c056839d0f5e 0x2b205ec09b1442 0x22b417d8175073a 0x26c05e84611442) (w 0x84c18840ad943a 0x1dc416a8036817b 0x3664d287f10f0e 0x9ea070c43f0ef5)) (q (w 0x7404c40f3803a 0x91c51080e1022a 0x3864f38099943a 0xc5a05ec2950179) (w 0x2b407040f780ca 0x16d432540e18136 0x22c24f80c103ce 0x167c076864710e6)))) (q (q (q (w 0x18bc1ab804f0c52 0x1dec36887851162 0x115426188fe8183 0x28141ac876481f3) (w 0x247450983fd0192 0x164c27e83bb01a2 0x12408a83b5002a 0x3e40a4847f00f2)) (q (w 0x18bc01386250cc6 0x1264f380e10036 0x1dec0b7857b0d3d 0xe040728a128193) (w 0x22c07b80c90b26 0x167c30c862510e6 0x1d84458862f0c52 0x1e0438f877f0ef6))) (q (q (w 0x3963da818a8193 0x3e600e859307c2 0x34407fc0b10b25 0x1e943d7876500f2) (w 0x50c18080c901f2 0x12400d89e701c2 0x1264f380490132 0x1dfc060854f11fd)) (q (w 0x3fa03cc4db0036 0x18942cf8115070e 0x30603c80998c5e 0x292064c3b31269) (w 0x145c0648593077e 0x95c01e82d90a16 0x1f1c17a82350892 0x1cac3e187a50ed2)))))))) (q (q (q (q (q (q (q (w 0x15dc03c80c10f8a 0x13c32380270cc6 0x26423f40798036 0x279c07080790292) (w 0xbe41f540798092 0x742c9831f01a2 0x21cc04580f701ce 0x18a42cf8619082e)) (q (w 0x1e14458862f06ae 0x1c7c3c1877b0ec2 0x266079808b8f02 0x1e9400e80e50b25) (w 0x12403c80998132 0x3ea024c9e701c2 0x2a443980cf049e 0x284a03cc7370faa))) (q (q (w 0xef422240c185f2 0x302064c62f0c0a 0x324067824f0faa 0x167c09584450296) (w 0x4ac06040c98c5e 0x18c07388990faa 0xc7c20180c900ca 0x1d42060c62f0c32)) (q (w 0x24d2064c1430842 0x258a067c3c90a52 0xb54147851700da 0x1ddc436896f0276) (w 0x3861d883b880db 0x5bc34f857b1159 0xf40fa40e58ef6 0x1ab401ec44900aa)))) (q (q (q (w 0x1a5c17a820b0d92 0x5bc34e86ab0d52 0x9c331863b09b6 0x14dc2bd80510a9e) (w 0xeda073c0e5115a 0x3dc111806310e6 0x1d8418f80d10642 0x1e0438f87830ef6)) (q (w 0x18bc2cf88b10c52 0x154482846480c7 0x1dac3b78955063e 0x18ec0ff85370eda) (w 0x116409840f3804e 0x434148866f02c2 0x344293897b0062 0x15dc317859f046a))) (q (q (w 0x3cc07cc0270cc6 0x7fc165822101c2 0x9c31d84db0a6e 0x18c02888ad0a9e) (w 0x13c32380e70b26 0x25600d89e7012a 0x39e3e980ef0fd5 0x3e416a80450151)) (q (w 0x3ce458867d01a2 0x25600d809511fd 0x2fc0cf83b310f1 0xccc1b6847507e2) (w 0x2540a440f9891e 0x22c431481f281f7 0x145c1d9839a81ff 0x261422385070a16))))) (q (q (q (q (w 0x3fc0138663046a 0x6c04a89e701f6 0x6dc00b81dc8203 0x56c4eb810d0306) (w 0xc8429380390292 0x167c2bb80ff01a2 0x4042c9862f004e 0x40604a89e708c2)) (q (w 0x189c12483351291 0x15dc3ea800b05ea 0x12442b1857d004e 0x119a005c8b10c52) (w 0x6243978659120a 0x9c31d85770306 0x126c0ec800a820b 0x1f9401e83ae8017))) (q (q (w 0x2c44c87df0faa 0x18ec2a78537115a 0x13c32380270cc6 0x414108801b08aa) (w 0x25407f80fb0526 0x6c08089e70092 0x1d9438d80c08017 0x3cc064403d8eda)) (q (w 0xf4293815b0306 0x15dc005859300c6 0x40431780270b3e 0x279c024801b0a6e) (w 0x123c299400b812a 0x22c431482b2807b 0x1ccc40e874280c7 0x1dea060c1850312)))) (q (q (q (w 0x21cc0bb406f80de 0x1c6c09682470152 0x18a43b2876b0ec2 0x2a631786051162) (w 0x1d843bb89d30ee1 0xa440f080808193 0x24f44758037052a 0x1f543f882f505aa)) (q (w 0x3dc45885db0e6e 0x226411a862f0b3e 0x20603780c900c6 0x3ce4f380950016) (w 0x12207dc5e70321 0x267a07fc0f30362 0x10842d686dd051e 0x2a605485928203))) (q (q (w 0x6b4071818503a5 0x1114032806300f2 0x195431480d10d4e 0x2a40be806f1162) (w 0x279c07f85930136 0x1d82031c01b01e6 0x27bc3bb40658202 0x19f42ed876100ca)) (q (w 0x60c0ee40659162 0x21540868283036e 0x219428a406f846a 0xa3c4bd4005800a) (w 0x26e15d826680f3 0x27412f847d078d 0xb0c28585070176 0x15f401386630c76)))))) (q (q (q (q (q (w 0x26a04ec0bf0ac6 0x27204dc8b10cfa 0x78c0e7850708be 0xdc11a89a70892) (w 0x1a9c06680270cc6 0x22c431482fc813b 0x454030810d0222 0x38e1d18a1c8153)) (q (w 0x61401d81e300f9 0x5401b89a7018e 0xee05887c4802b 0x11c203ec1890835) (w 0x1dfa038c01100e2 0x3442c980830116 0x23ea045c4530ec2 0x242a07fc32d00a6))) (q (q (w 0x1af43c34101928a 0x242a082c77f0d3e 0x41e1d584cd1396 0x1c3a084c6c51439) (w 0x143a085c7030922 0x164a08dc89506ee 0x2fc05d41218106 0x1734454823510aa)) (q (w 0x9c331863b0ac6 0x22a446988768177 0x22b2092c6ff0e16 0x81c456412b83aa) (w 0x4ee10288ac825b 0x22b20a3c82f1159 0x251c456414f86c2 0x5863af88ac82bf)))) (q (q (q (w 0x22b20b2c9d11159 0x16445641678692 0x5a617b88ac80b3 0x22b20b7c21f1159) (w 0xb8445641778646 0x1b603688ac82f7 0x22b2043c0871159 0x442384035806a)) (q (w 0x1bdc03887148023 0xeec05340718e12 0x111c4de8450814f 0x83c12f81928313) (w 0x150410d80e3024e 0x442028311017a 0x27a431e85db0ce6 0x11ec38486f71162))) (q (q (w 0x1c2c13987e70e1e 0x502071c01b0e26 0x38c45885db001e 0x4fa071c01b0e26) (w 0x1bfc38a82d500e2 0xe5c50484f480e3 0x82c4bc8479119e 0x4fc18586730022)) (q (w 0xb54038870f1162 0x1c2c3f380e30e2a 0x6c13986ff0e26 0xb3c06a4071847a) (w 0x4fc3398213041e 0x2e614c88b10172 0x3561ff81c50411 0x9423c811f10b5))))) (q (q (q (q (w 0x540a540e387fe 0x162c0218138823f 0x193c09684b0824f 0x4b622a896b06c6) (w 0xc844bd81a3015d 0x1e0c3c386010a4e 0x158c2e685a10dfe 0x1b9424c40af8306)) (q (w 0x1a414d832b127e 0x2fc06286950302 0x1a6442a897b0daa 0x5cc0cf80af046a) (w 0x22c42ed860b0416 0x3161bc85630b9a 0xeec111801905f9 0x16c327877f021e))) (q (q (w 0x149c19080d10072 0x18a438f86ff0f0e 0xde42b185a11162 0xce2087c2730066) (w 0x9c44d282f9098a 0x93c18784fd1426 0x16c0c180170c9e 0xc840ad8039021a)) (q (w 0x9cc01983790a4e 0x118c0d284308297 0x20b4273839700d2 0xbe409884c90846) (w 0x169c2ba866b0ca2 0x87430e813d05a2 0x1bdc384870b0e1e 0xa4408782350296)))) (q (q (q (w 0x4b401980c5052a 0x126c139845502be 0x1984438854f0a6e 0x22c432a8629009e) (w 0x18642b185cd0b42 0x59a062c0710c5e 0xf1431582a70fae 0x129c2d681390f12)) (q (w 0x4e6128895309a2 0xb340b3c2ed027d 0x17e42b185a10272 0x1e1c057874c8273) (w 0x4d2057c71f0f02 0x1c3c509818187fa 0xb3c07486f70e12 0x2be09f860b015e))) (q (q (w 0x31409c803305da 0x316038827306f2 0x42a0c5c00b0dfd 0x42e45886290016) (w 0x33c00e418d818a 0x28741ce82da803b 0x16b41478421015e 0x7401981090092)) (q (w 0x1c413980c5031a 0xa6c017893e803b 0x1bc40538a0e805f 0x440ae802f017e) (w 0x11540b6815f046a 0x27d41e889c70486 0x27d40938071003a 0x8f4038801d138e))))))) (q (q (q (q (q (q (w 0x117c22c8506803b 0x29e11e86fe805f 0x180434f80691139 0xe9c1d18066815f) (w 0xe43278a1d0efe 0x68c22286a700b6 0x1e0c38f849b04f2 0x11e44ae406786f2)) (q (w 0xc741d9846907ee 0xa0c05f83f907ea 0x9c31d85630b9a 0x193c44e8104818b) (w 0x31413b844500b6 0x43c057828f00ce 0x18bc43386ff01e6 0x8f43c3878300e2))) (q (q (w 0x15b40ab811e80cf 0x275c0f482cf019a 0x158c2d089990c16 0x8d40138663005e) (w 0x68c0ab86a6815f 0xb44062856d04f2 0xa4410e814b027a 0x3cc05e80af051e)) (q (w 0x1c543a187e30fe2 0x15f4331802f01de 0x176c32a85a10b9a 0x126c4588563004e) (w 0x19c11a801d00e2 0x28242564067847a 0x3161b788eb0396 0x115400e83d1046a)))) (q (q (q (w 0x1a9a033c23d00ce 0x1c544df89dd002a 0x1684331802f01de 0x5611a8563004e) (w 0x218c36f810304b5 0x1e0438f803501e2 0x3c60448032819f 0x19c13980cf819e)) (q (w 0x40e00e862f0b3e 0x7dc115834f0561 0xe5c1d187410722 0x1dfc0348a1d131e) (w 0x19c29b8103020a 0x219c31287810e3e 0x19f400e878d0c5e 0x1c445885db017a))) (q (q (w 0x40e37f81490f0e 0x1ec1f7816510e9 0x1c5414986f501e2 0x3c62b185a104e6) (w 0x402023c0470889 0x9dc023870b02b2 0x6e414888a104ea 0xb544da893d008a)) (q (w 0x126c18d844701e2 0x15f4458867d0bb6 0x11e013863b0ac6 0x3ac019889d0d69) (w 0x26fc4ee834700b6 0x1c543a187db0fe2 0x158c2d08273003a 0x6600c846881d7))))) (q (q (q (q (w 0x25dc4ab830f09be 0xe6401c89a5102e 0x26d4013863b088a 0x22c42ed893d05aa) (w 0x43e4e9870e8203 0x9d413b82330202 0x6e414888a1030e 0xb544da893d008a)) (q (w 0x126c1bc804701d6 0x19f42ed8103003a 0x11e2b1857d1162 0x18a43f884910f65) (w 0x643d440eb9162 0x255c0f5830f09be 0x26d4013863b13fa 0x444222867d008a))) (q (q (w 0x22c42ed893d0732 0x1f4303401985aa 0x1f7c3d680f70062 0x16841cc81110032) (w 0x9d40c380270c76 0xa44450823304ee 0x26d40dc85630afa 0x19f402285db127a)) (q (w 0x3ac08782d51162 0x12408440198936 0x14dc02380188063 0x40c0338071003a) (w 0x1a43274019847a 0x24fa023c23d0486 0x10a428b890d00b2 0x283c16a804302da)))) (q (q (q (w 0xf441b78243138e 0x11c038801d13ea 0x11e11e80670032 0xe844ab84c10451) (w 0xc7c0b687cb0d8a 0x103416a80450022 0x22c433e86290936 0x27ec1b7862f0c0a)) (q (w 0x8b40fc405993f2 0xd3c1a884b3095e 0x10a44c389570742 0x440b687cb0d8a) (w 0x158c2be88b10c52 0x283c16a862f0c0a 0xf441b789f900b2 0x19c00e853713f6))) (q (q (w 0x8f402380710032 0xd443185588033 0x12ac25980890066 0x9cc08383630f1a) (w 0x1684458867d0032 0x1bfc4b5801d8ac6 0x44c26c403588aa 0xeec29383fd1232)) (q (w 0x28744c780350066 0x1e0437f801d0efe 0x16841bc849b04e6 0x3c200ec4550ac6) (w 0x54077837900a2 0xbc00c86750936 0x1c40138663046a 0x27ba00ac23d003a)))))) (q (q (q (q (q (w 0x76458867d0bb6 0x1442b185a1019d 0x9cc038801906f2 0x7b409e40358dfe) (w 0xe940fb84c705c6 0x1dfc50e898f0e82 0xb434f8637006a 0x176c26d85370936)) (q (w 0x1e0438f88b10cfa 0x6403880510f1a 0x5600a823d06f2 0x5a435380a30065) (w 0x168438a80f113ba 0x641bc80510ac6 0x244201ac27300e2 0x6401a89b50416))) (q (q (w 0x5611e801500e2 0x244201ac4cf1155 0x1532023c64f0276 0xe5c01a40598926) (w 0xa3c15780971336 0x23a01ac04300b2 0x1002033c40b00b6 0x5600c8015005a)) (q (w 0xb22047c0950dfd 0x24bc0f882cd0a5e 0x237c0e586c90582 0x11542b1857d11fe) (w 0x54038808f046a 0x38406240958032 0xf44121823500e6 0x8f422a8019012a)))) (q (q (q (w 0x3940488032812b 0x1c7c3c1877b0dfe 0xa3c02c4091847a 0x176c00a87b3127a) (w 0x1c400c816b1162 0x8c05980fa812f 0x1d12011c16b0106 0x16414782af127a)) (q (w 0x28e0b58117028e 0x1c543f180d100c1 0x186013863b03fe 0x2284385884f08d5) (w 0x11414a82910246 0x18416a89b5127a 0xcc0ff80a3088e 0x19f42ed849b0046))) (q (q (w 0x18ec2b1857d1162 0x24404b840d004e 0x8f4139816b002a 0x8e04a80710032) (w 0x1164da81a90da5 0x1b4c14b875b1275 0x28e45885db0e2a 0x55c03e8275143d)) (q (w 0x3dc4508111021a 0x1ae414a82910732 0x24f436686bb0d96 0x11405181bd05aa) (w 0x136c29b849b0046 0x15f42d088b10bb6 0x25c013863b0ac6 0x9cc0b580150122))))) (q (q (q (q (w 0x2540388019047a 0x47402482a88047 0x1f600e8714808b 0x8c02280490dfe) (w 0x1c400c823d002a 0x464001858e8047 0x17441ad80cb01a6 0xe2b1857d0c22)) (q (w 0x8f408b8147127d 0x164267887a808b 0x111c232847909e6 0x8f40b6816f008a) (w 0xc7c013863b00e6 0x27ec12189c713f2 0x25411e80230022 0x5600a80710032))) (q (q (w 0x6638983ff05d5 0x540268033047a 0x8e00a80a104e6 0x8f400a804d0211) (w 0x60c0e040238046 0x196416882cf036a 0x158c2e6813f0c16 0x8d40138663005e)) (q (w 0x168c168835a808b 0x5cc0d385b102fe 0x34c06584810a3a 0x9431688710b9a) (w 0x8d402785630c22 0x44230802587fe 0x9cc38987570046 0x1c2437b86ff0e1e)))) (q (q (q (w 0x8e11e8015009a 0x24fa038c86901a9 0x4740bb819905de 0x1c54469829e80e7) (w 0x9cc389875700e6 0x1334038814080e7 0x1c61ff87fb0e2a 0x1714425819f04d5)) (q (w 0x1a6404985db017e 0x1c401980730daa 0x8d413987130eae 0x38c29e871480e3) (w 0x1d5c038801107fe 0x13437f82730e26 0x8e11e8023002a 0x54026823d03ad))) (q (q (w 0x167c04440238046 0xcc026c4350016 0x8c00a898500e3 0x11437f407384e6) (w 0x5423080730113 0x54050800a80e7 0x1dfc0aa81808123 0x182c509871f0f02)) (q (w 0x5423080451332 0x34405a82730066 0x24e13980910066 0x5423080730112) (w 0x24fc2d286b880e7 0x259c4c28033009a 0x9cc011801502be 0x5d40a5877e809b))))))))) (q (q (q (q (q (q (q (w 0xde432a85cd0cc6 0x22c42b180270b3e 0x11841398435015a 0xa540488089802a) (w 0x19dc49f40918522 0xa3c14b804d0122 0x544b3815f00e6 0x3e4011404d8046)) (q (w 0x1c2039c447002a 0x1c6026807304e6 0x1532039c4610089 0x1ce039828f091e) (w 0x8c00a80710dfe 0x5405080ac80e3 0x176c05e89a48123 0x34445880890d4e))) (q (q (w 0x24c14882730066 0x12ba044c0710122 0x1ce4268812b1076 0x10ac35c85a50662) (w 0xeec33286190c4a 0x1c1c4ec80330312 0x13403880890dfe 0x1361398023002a)) (q (w 0x4740bb89930011 0x54011804d0912 0x5b449f404d847a 0x259c0af89c70b4a) (w 0x13400a8023047a 0x134409581c680e3 0x169401583310e72 0x8f412189c713ea)))) (q (q (q (w 0x1c402680150046 0x9c33182188057 0x1c607986fe809b 0x8c00a802b0079) (w 0xf61e880708057 0x248a044c23d07a1 0x24650e8397013e 0x8c049c4510679)) (q (w 0xa403180150056 0x8f400a802b0936 0x126c0b680288047 0x8f401180150056) (w 0xcc23d80ba802b 0x1bfc3f380190e1e 0x9cc00d87130e16 0x138c2324019802a))) (q (q (w 0x284c36a83df1306 0x1c3c31d8421143a 0x9c33188a90a16 0x1a0c19d80528047) (w 0xae03488028053 0x541d983cb0719 0x21d44e9862680a7 0xa40298838812b)) (q (w 0xa444d0402980f6 0x127c0e584b9029e 0xe4401834f01da 0x344190852700b6) (w 0x1e143c386ff017a 0x22c42ed87810da2 0x13c32385630b42 0x9cc0148033002a))))) (q (q (q (q (w 0xa3c4bd8a248073 0x158c2e683ad11c2 0xe4c1a2854c80a7 0xc844bd805b051e) (w 0x1c2a04bc2730066 0x168402980970046 0x6400a85630b9a 0x8d413980290066)) (q (w 0x73447440238072 0x200c178806f069e 0x56c02d8111002e 0x168406883210a4e) (w 0x13c32385630b9a 0x8d401782730066 0xbfc029c0270cc6 0x1c06080e7017a))) (q (q (w 0x1ec45885db012a 0x112403f8130800f 0x1bc148866905e2 0x149c4bd81570222) (w 0x17342d080d10642 0xbc02786470ac6 0x1be0138663046a 0x176c06080bd05fe)) (q (w 0x1ba04bc0e71162 0x1c3c1d788eb0d0a 0x25c39b87df0fe2 0x173445885db01ce) (w 0x1a04bc2350ac6 0xe401180970026 0x5413980290066 0x202003c0190a6e)))) (q (q (q (w 0xf4085830904e6 0x4d43054007800e 0x90433685248047 0x8bc19b83d90252) (w 0xeec02683210a4e 0x153c4b580330b36 0x18642b185a104e6 0x14dc01386630c5e)) (q (w 0x1e1436887830e3e 0x542014c77f002a 0x41450e892100d2 0x1e1c37f80290f1a) (w 0x22c431486d10f0a 0x6400a804f0c8e 0xc0c01b4029800e 0x1f941d789a500aa))) (q (q (w 0x13c32387370fbe 0x9c3318235005e 0x1bc3e34039802a 0x56c24e80170306) (w 0x2f44b580330642 0x22c42ed82730072 0x542b185cd0b42 0xca00bc54f0a6e)) (q (w 0x9cc00b87b712d6 0xa411a80070032 0x5e00a80270cc6 0x30404e809b13b9) (w 0x205c01d4019802a 0x30405e80530032 0x176c13980e701b2 0xa400380151162)))))) (q (q (q (q (q (w 0xa400b8309002e 0x12a003c0070062 0x56c0c180a50222 0x442b185cd01a2) (w 0x12543874017846a 0x13c323807f002e 0x112428583bf0a0e 0x4411a80270cc6)) (q (w 0x11244de8a0f00d6 0x4450889fb0112 0x540138663000e 0x840534007847a) (w 0xcf40384019800e 0x8f4003801508ae 0x8f43f340198032 0x118402282730042))) (q (q (w 0x66003801900e6 0x1f9c37b80250e1d 0x11841398021056a 0x8d40178011000e) (w 0x9c33180190112 0x540038457067a 0x10f43788a0e800f 0x64008807513f2)) (q (w 0x1e11e8007002a 0x5403a83890f95 0x8f400c8089000e 0x6600d80a6800f) (w 0x225408d82630335 0x86003801504e6 0x2842d680790065 0x44d0402584e6)))) (q (q (q (w 0x77c12a87a30942 0x254c26a80250966 0x1c7c0318167059a 0x158c2e687850f02) (w 0x176c05e804f0c8e 0x114c22385291162 0x543c380190042 0x148a000c0a7000e)) (q (w 0x19bc0068a1307b2 0x14dc12582df1256 0x2f43c0871f0032 0x1e3400388b10bb6) (w 0x543c287870002 0x11ec05c40018112 0x1c2c38986f70e12 0x42a7801b047a))) (q (q (w 0x8f4387400d800e 0x34012c01b0033 0xad43f389e8801b 0x9cc11e80110e16) (w 0x6c00c800d0036 0x10141678022801b 0x1f9c38986f70e12 0x6c00082eb1082)) (q (w 0x8e012823d04e6 0xffc043842d13f1 0x8f40088243056a 0x6c00c8023001a) (w 0x840be8452801b 0x360068007002a 0xe22010c23d0e29 0x340118075047a))))) (q (q (q (q (w 0x8c05580150002 0x277405887ce8047 0x114c00382730106 0x3f2012c015001a) (w 0x25400286b5016e 0x1ec054801300be 0x3a42938347051e 0x94019832101a2)) (q (w 0x1684229800704e6 0x1fc43a187e30ac6 0x50c05182930dea 0x1600a800d0002) (w 0x103404180610065 0x9cc00280490f66 0x54229800d000e 0x51409040058286))) (q (q (w 0x24f41cc89d3134a 0x1c139800505aa 0x114c01185370002 0x1600a88b10bb6) (w 0x4e002800d0041 0x400989d30031 0x7bc09e4005800a 0x21c35a8215074e)) (q (w 0x28401980e90522 0x14dc000827300c6 0x1d0c00284610046 0x22c42ed80bd0caa) (w 0x34010800d0fe2 0x14dc00381448027 0xcc00c80010046 0x144e982730142)))) (q (q (q (w 0x62003c0010026 0x144e9800700c6 0xdba002c0010026 0x12540554007847a) (w 0x340028075000e 0x1842000c001002a 0xba405f84a3056e 0x3fc381842100ae)) (q (w 0x22cc36a80330966 0x191c16983ff0416 0x13c4208a130c16 0x1f9c386871304e6) (w 0x6c00a82730dfe 0x3a002c23d0002 0x160008005047a 0x437f894d00c5))) (q (q (w 0x62a003c23d000a 0x360028001129a 0x225408d82610b59 0x3c11e800c801f) (w 0x1400a827308a6 0x1540574007800e 0x196402281830342 0x13c32385630b9a)) (q (w 0x9c3318235005e 0x4e0d781f4801b 0x474496894d0015 0x2e00080050a6e) (w 0x15f4224801f0025 0x13c323863b0ac6 0x9c3318235005e 0x8f40054013852a))))))) (q (q (q (q (q (q (w 0x541398453001e 0xa3c2a4400b800a 0x240cf852f0cb2 0x47422b896708e6) (w 0xa2401940198912 0x8f4147892d01d2 0x2c244801911e2 0x14dc08e801504e6)) (q (w 0x400385630b9a 0x14bc4b74007800a 0x5422b81610012 0x40028489023a) (w 0x2e04480068013 0x4744bd823d0551 0x142b185cd0002 0x2c11a80070022))) (q (q (w 0x61400989fa8033 0x6418282c1047a 0x158c2be800b046a 0x14dc2a7800109b6) (w 0x1c00a8075000a 0x541398453001e 0x227c0048007800a 0x400280070912)) (q (w 0x6c11e8124800b 0x5400280270cc6 0x168402e803e800f 0x8dc30840098ac6) (w 0x4cc0d180d70392 0x24ac0c9856d0c8a 0x176c18682df05c6 0x2e013863b1162)))) (q (q (q (w 0x198c00cc9b10a0d 0x4a41a1401f804e 0x9dc13a814d0266 0x2c147801f046e) (w 0xb434f86370012 0x176c26d86ff011e 0x18ec2b185a11162 0x40038537004e)) (q (w 0x1b443c287810e3e 0x143c68783002a 0x3438a400b847a 0x3645885db127a) (w 0x743a180130fc5 0x14dc26d80e7001a 0x14000800b047a 0x224003c007002a))) (q (q (w 0x9742c881188017 0x5c00181ab006e 0x7fc12b831f05aa 0x141c28589f9077e) (w 0x166c097802d00fe 0x27ec4fa82430892 0x44000823d06de 0x198c31d800700ea)) (q (w 0x140278647004e 0xe0058235002a 0x64c3bf82410161 0x33401981b50106) (w 0x9cc308897b04fa 0x1c7c2b185cd08a6 0xb7c30580030f02 0x22c42ed830d05c6))))) (q (q (q (q (w 0x1e002878d002a 0x18dc10180c70add 0xa02005c8b10bb6 0x85c01681a10116) (w 0xb8c003800b0d3e 0x9cc186860b05be 0x22c42ed800309b6 0x1c7c00a85630b9a)) (q (w 0x143c687830f02 0xf6c4bf40078002 0x2c02189328017 0xa5c36183ab02a6) (w 0x6c0008003000e 0x20c0208032800f 0x22c04c877b0d4e 0x542298273000e))) (q (q (w 0x1e0c3c0871f0006 0x1e05380050f1a 0x14139801b0831 0x10c0058744801b) (w 0x65c04180990756 0x182c074820b0066 0xc00a845304e6 0xe0028001000e)) (q (w 0xc14780590001 0x1c00680050146 0xc00e80068007 0x3403e8007001a) (w 0xe11e8007000a 0x12f44ab40078112 0x6ec3168521042e 0x2144bc83ff109a)))) (q (q (q (w 0xad43f386f70e12 0x136c139824306de 0x4445886730bb6 0x14000823d00ea) (w 0x1c00d8003002a 0x1dc45284d6800f 0x14000823d0486 0xe0038003002a)) (q (w 0x8f400d800d0dfd 0x85c0ef88bc800f 0x11e40dd85430a42 0x136c0bc897907fe) (w 0x82c00888b10ce6 0x1bdc38487151452 0x6c13987e70e26 0x1400088b10bb6))) (q (q (w 0x1611e8007002a 0x2003c17b0801 0x1c00180050122 0x1bf2000c0010006) (w 0x6c001c00113ce 0x322003c23d000b 0xac34e400b8002 0xd8c25584b30672)) (q (w 0x11dc019400d8ee2 0x344658769025a 0x437e88b10caa 0x3611e89e708aa) (w 0x232008c0690699 0xd14232854d09be 0x4e013863b063a 0xeb447083250d39)))))) (q (q (q (q (w 0x127c0098392802b 0x13c3238803069e 0x1dbc3b880150022 0x1db4317886712aa) (w 0x1bf4003800d0002 0x364f3823d0002 0x1da40b1812701b5 0x1bf43b081390c9e)) (q (w 0x4006800f08a6 0xbb407a4011800e 0x3400880690d3a 0x2c0008771000e) (w 0x692005c23d13ce 0x27c43bb400d928a 0x18cc36e85e50842 0x1a741a6821502e2))) (q (q (w 0x1dc4006805b00d2 0x3422b833c801b 0x340ba8768801b 0x43b086fd0142) (w 0x2c230800706f2 0x5f4006c23d13ce 0x1dda008c0070016 0x340498011080e)) (q (w 0x279c00080070016 0x2e00080de800f 0x1e00080df000d 0x6c1bc805111fd) (w 0x3600086fd000e 0x1da401a80c300cd 0x1d8400680ff008e 0x6c1bc80510eee)))) (q (q (q (w 0x8f400080070dfa 0x46028806c801b 0x17fa009c01b026d 0xb0425d835d0462) (w 0x5603f8973094a 0x45400a82bd0031 0xb54129828f0372 0x15f4331864713e2)) (q (w 0x242ed877701ba 0x1442b18027009e 0x1c6c3b089551162 0x43b6876f0ed6) (w 0x3c0ce40098036 0x6c016869d0012 0x4229800706f2 0x260008137001a))) (q (w 0x1c1bc80110025 0x279c00480010ec2 0x192003c00101be 0x44f3804901e6) (w 0x2c0018005000e 0x8d7047a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u95 Z1157 95),(R u48 Z2230 48),Z3680⟩,⟨Z346,(R (R Z1366 u31 31) u59 59),Z2665,Z3875⟩,⟨(R Z617 u108 108),(R (R u95 Z1600 95) u96 96),Z2921,Z3967⟩,⟨Z814,Z1971,Z3372,Z4057⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R u110 Z2365 110),Z3735⟩,⟨(R u1 Z424 1),(R u32 Z1407 32),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨Z648,Z1764,Z2978,Z3986⟩,⟨Z926,Z2021,Z3467,Z4101⟩⟩,⟨⟨(R u1 Z212 1),Z1265,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3794⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z2767,Z3923⟩,⟨Z718,(R Z1798 u97 97),(R (R Z3093 u59 59) u64 64),Z4014⟩,⟨(R u82 Z998 82),Z2083,Z3560,Z4123⟩⟩,⟨⟨Z309,(R u82 Z1316 82),Z2594,Z3835⟩,⟨Z547,(R u32 Z1514 32),Z2875,Z3947⟩,⟨(R u32 Z780 32),Z1877,(R (R Z3225 u125 125) u128 128),Z4034⟩,⟨(R u18 Z1077 18),Z2174,Z3617,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1178 u119 119),(R u48 Z2242 48),Z3692⟩,⟨Z377,Z1370,Z2678,Z3883⟩,⟨Z622,(R u32 Z1623 32),(R (R Z2935 u59 59) u61 61),Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u55 55),Z3395,Z4062⟩⟩,⟨⟨(R u65 Z128 65),(R Z1230 u96 96),(R u63 (R u48 Z2385 48) 63),Z3758⟩,⟨(R u65 Z443 65),Z1429,Z2736,Z3910⟩,⟨Z659,(R Z1769 u36 36),Z2992,Z3996⟩,⟨Z950,(R Z2034 u36 36),Z3493,Z4108⟩⟩,⟨⟨(R u65 Z232 65),Z1277,Z2499,Z3806⟩,⟨Z525,(R u95 Z1487 95),Z2778,Z3930⟩,⟨(R Z747 u31 31),(R u100 (R u98 Z1837 98) 100),(R (R Z3119 u123 123) u128 128),(R Z4018 u23 23)⟩,⟨(R u82 Z1009 82),Z2102,Z3575,Z4129⟩⟩,⟨⟨Z328,(R u82 Z1328 82),(R (R Z2619 u55 55) u59 59),Z3842⟩,⟨Z556,Z1533,(R (R Z2883 u55 55) u64 64),Z3953⟩,⟨(R u32 Z785 32),Z1898,Z3319,Z4040⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3632,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1199 32),(R (R Z2297 u46 46) u61 61),Z3716⟩,⟨Z402,(R u32 Z1395 32),Z2682,Z3895⟩,⟨Z632,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3447,Z4081⟩⟩,⟨⟨(R u100 Z185 100),Z1242,(R u63 Z2394 63),Z3763⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R Z694 u46 46),(R u100 Z1779 100),(R (R Z3015 u106 106) u114 114),Z4006⟩,⟨Z964,(R u100 Z2056 100),Z3500,Z4112⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2525,Z3817⟩,⟨Z531,(R u32 Z1502 32),Z2788,Z3938⟩,⟨(R u95 Z753 95),Z1854,Z3195,(R Z4024 u23 23)⟩,⟨(R Z1044 u23 23),(R (R Z2112 u97 97) u106 106),Z3591,Z4141⟩⟩,⟨⟨Z332,Z1337,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z564,Z1546,(R (R Z2906 u119 119) u128 128),Z3958⟩,⟨(R u32 Z791 32),(R u34 Z1906 34),Z3325,Z4046⟩,⟨(R u82 Z1103 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3639,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R u110 Z2307 110),Z3722⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),(R u100 Z2693 100),Z3899⟩,⟨Z640,(R u34 (R u1 Z1669 1) 34),Z2966,(R Z3982 u23 23)⟩,⟨(R u82 Z907 82),(R u48 Z2013 48),Z3462,Z4093⟩⟩,⟨⟨(R u1 Z205 1),Z1254,(R u63 Z2401 63),Z3774⟩,⟨Z488,Z1453,Z2757,Z3919⟩,⟨(R u110 Z713 110),Z1789,Z3085,Z4010⟩,⟨(R u18 Z981 18),Z2070,Z3524,Z4119⟩⟩,⟨⟨Z287,(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨Z542,Z1507,(R (R Z2805 u102 102) u114 114),Z3942⟩,⟨(R u95 Z767 95),Z1867,(R (R (R Z3201 u46 46) u61 61) u64 64),(R Z4030 u23 23)⟩,⟨Z1065,(R u34 Z2131 34),Z3613,Z4149⟩⟩,⟨⟨Z341,Z1349,Z2647,Z3866⟩,⟨(R Z613 u108 108),(R u127 (R u95 Z1595 95) 127),(R (R Z2910 u119 119) u128 128),Z3962⟩,⟨(R u48 (R u32 Z797 32) 48),Z1958,Z3335,Z4051⟩,⟨(R u82 Z1114 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3651,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1160 95),Z2233,Z3684⟩,⟨Z352,(R (R Z1367 u31 31) u59 59),(R Z2670 u36 36),Z3880⟩,⟨Z618,(R u32 Z1617 32),Z2922,Z3969⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u55 55),Z3384,Z4059⟩⟩,⟨⟨(R u65 Z125 65),Z1224,(R (R u110 (R (R Z2376 u102 102) u106 106) 110) u112 112),Z3737⟩,⟨(R u1 Z426 1),(R u32 Z1412 32),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨Z651,Z1765,Z2989,Z3993⟩,⟨Z937,(R u48 Z2025 48),Z3488,Z4103⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3799⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2768,Z3924⟩,⟨Z724,(R u100 (R u98 Z1826 98) 100),(R (R Z3094 u59 59) u64 64),Z4015⟩,⟨(R u82 Z1000 82),Z2086,Z3561,Z4125⟩⟩,⟨⟨Z315,(R u82 Z1319 82),Z2597,Z3837⟩,⟨Z548,(R u32 Z1515 32),Z2878,Z3949⟩,⟨(R u48 Z781 48),Z1892,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4036⟩,⟨(R u18 Z1081 18),Z2179,Z3618,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R Z2247 u36 36),Z3697⟩,⟨Z382,(R u95 Z1372 95),(R u100 Z2679 100),Z3884⟩,⟨Z628,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,Z3424,Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u63 (R u48 Z2388 48) 63),Z3759⟩,⟨(R u65 Z446 65),Z1430,(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨Z663,(R Z1770 u36 36),Z2995,Z3997⟩,⟨Z952,(R u100 Z2043 100),Z3495,Z4109⟩⟩,⟨⟨(R u65 Z233 65),Z1280,Z2511,Z3810⟩,⟨Z528,(R Z1498 u125 125),Z2779,Z3932⟩,⟨(R Z748 u31 31),(R u100 (R u98 Z1841 98) 100),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4020 u23 23)⟩,⟨Z1023,Z2103,Z3578,Z4130⟩⟩,⟨⟨Z329,(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨Z557,Z1535,(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨(R u48 Z786 48),(R (R Z1900 u97 97) u102 102),Z3321,Z4042⟩,⟨(R u18 Z1088 18),(R Z2195 u59 59),Z3633,Z4161⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1200 32),(R (R Z2299 u46 46) u61 61),Z3718⟩,⟨Z404,Z1398,(R u100 Z2690 100),Z3896⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3452,Z4083⟩⟩,⟨⟨(R u100 Z187 100),Z1247,(R u63 Z2396 63),Z3764⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),Z2753,Z3916⟩,⟨(R Z695 u46 46),(R u100 Z1780 100),(R (R Z3016 u106 106) u114 114),Z4007⟩,⟨Z967,Z2064,Z3505,Z4113⟩⟩,⟨⟨Z244,(R u18 Z1290 18),(R (R Z2537 u97 97) u114 114),Z3823⟩,⟨Z532,(R u32 Z1503 32),Z2794,Z3939⟩,⟨(R u95 Z758 95),Z1855,(R (R (R Z3198 u46 46) u61 61) u64 64),(R Z4026 u23 23)⟩,⟨(R Z1046 u23 23),(R (R Z2115 u97 97) u106 106),Z3595,Z4143⟩⟩,⟨⟨Z333,Z1341,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z565,(R Z1548 u96 96),(R (R Z2907 u119 119) u128 128),Z3959⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1911 34),Z3327,Z4047⟩,⟨(R u82 Z1107 82),(R (R Z2218 u108 108) u111 111),Z3641,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,(R u110 Z2311 110),Z3724⟩,⟨(R u1 Z420 1),Z1403,Z2700,(R Z3900 u23 23)⟩,⟨Z643,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2968,Z3983⟩,⟨(R u82 Z910 82),Z2014,Z3463,Z4095⟩⟩,⟨⟨(R u1 Z206 1),Z1256,(R u63 Z2402 63),Z3787⟩,⟨Z497,Z1455,Z2761,Z3920⟩,⟨(R u110 Z715 110),Z1790,Z3087,Z4011⟩,⟨(R u18 Z983 18),Z2076,Z3546,Z4120⟩⟩,⟨⟨Z300,(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z543,Z1510,Z2859,(R Z3943 u23 23)⟩,⟨(R Z772 u111 111),Z1868,(R u110 Z3220 110),(R Z4031 u23 23)⟩,⟨Z1070,(R u34 Z2132 34),Z3614,Z4151⟩⟩,⟨⟨Z342,(R Z1362 u31 31),Z2652,Z3868⟩,⟨(R Z614 u108 108),(R u127 (R u95 Z1597 95) 127),(R Z2911 u128 128),(R Z3963 u23 23)⟩,⟨Z804,Z1959,Z3337,Z4053⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3661,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1163 95),(R u48 Z2235 48),Z3686⟩,⟨Z353,(R u95 Z1368 95),(R Z2671 u36 36),Z3881⟩,⟨Z619,(R u32 Z1618 32),(R (R Z2933 u59 59) u61 61),Z3970⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),Z3385,Z4060⟩⟩,⟨⟨(R u65 Z126 65),Z1227,(R (R u110 (R (R Z2377 u102 102) u106 106) 110) u112 112),Z3739⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨Z653,Z1766,Z2990,Z3994⟩,⟨(R Z938 u23 23),(R u48 Z2026 48),Z3489,Z4104⟩⟩,⟨⟨(R u65 Z227 65),Z1271,(R (R u48 Z2460 48) u64 64),Z3800⟩,⟨Z522,(R (R Z1471 u31 31) u61 61),Z2769,Z3928⟩,⟨Z726,(R u100 (R u98 Z1828 98) 100),(R (R Z3096 u59 59) u64 64),Z4016⟩,⟨(R u82 Z1007 82),Z2088,Z3572,Z4127⟩⟩,⟨⟨Z318,(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z551,(R u32 Z1516 32),(R (R Z2880 u55 55) u64 64),Z3950⟩,⟨(R u32 Z783 32),Z1893,Z3317,Z4038⟩,⟨(R u18 Z1082 18),Z2185,Z3619,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1196 32),Z2276,Z3703⟩,⟨Z400,(R u95 Z1384 95),Z2680,Z3885⟩,⟨Z630,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2946,Z3976⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),Z3445,Z4064⟩⟩,⟨⟨(R u65 Z130 65),Z1236,(R u63 (R u48 Z2390 48) 63),Z3760⟩,⟨(R u65 Z447 65),Z1436,(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨Z664,(R u100 Z1777 100),Z2998,Z3998⟩,⟨Z961,(R u100 Z2044 100),Z3496,Z4110⟩⟩,⟨⟨(R u65 Z237 65),Z1282,Z2512,Z3813⟩,⟨Z529,Z1500,Z2781,Z3934⟩,⟨(R Z749 u31 31),(R (R u100 Z1850 100) u108 108),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4022 u23 23)⟩,⟨Z1032,Z2106,Z3579,Z4131⟩⟩,⟨⟨Z330,(R u82 Z1332 82),Z2623,Z3848⟩,⟨Z558,Z1536,Z2897,Z3956⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1901 u97 97) u102 102),Z3323,Z4044⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3635,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1202 32),(R (R Z2300 u46 46) u61 61),Z3719⟩,⟨Z405,(R u32 Z1399 32),Z2691,Z3897⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z3980⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z3456,Z4087⟩⟩,⟨⟨Z194,Z1248,(R u63 Z2398 63),Z3765⟩,⟨Z455,Z1447,Z2755,Z3917⟩,⟨Z702,(R u100 Z1781 100),(R (R Z3017 u106 106) u114 114),Z4008⟩,⟨(R u18 Z971 18),Z2065,Z3517,Z4114⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1293 18),(R (R Z2538 u97 97) u114 114),Z3826⟩,⟨Z536,(R u32 Z1504 32),(R (R Z2802 u102 102) u114 114),Z3940⟩,⟨(R u95 Z762 95),Z1860,(R (R Z3199 u61 61) u64 64),(R Z4028 u23 23)⟩,⟨Z1053,(R u34 Z2119 34),Z3596,Z4145⟩⟩,⟨⟨Z335,Z1343,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z593,(R u127 (R u95 Z1592 95) 127),(R Z2908 u119 119),Z3960⟩,⟨(R u48 Z795 48),(R u34 Z1917 34),Z3328,Z4048⟩,⟨(R u82 Z1109 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3642,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,Z2320,Z3730⟩,⟨(R u1 Z421 1),Z1404,Z2706,Z3901⟩,⟨Z645,Z1746,Z2969,Z3984⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2019 48),Z3464,Z4097⟩⟩,⟨⟨(R u1 Z207 1),Z1259,(R u48 Z2453 48),Z3789⟩,⟨(R (R Z510 u66 66) u106 106),Z1464,Z2762,Z3921⟩,⟨(R u110 Z716 110),Z1791,Z3091,Z4012⟩,⟨(R u18 Z985 18),Z2077,Z3553,Z4121⟩⟩,⟨⟨Z302,(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨Z544,(R u32 Z1512 32),Z2871,Z3944⟩,⟨Z777,Z1874,(R u110 Z3222 110),(R Z4032 u23 23)⟩,⟨Z1074,Z2170,Z3615,Z4153⟩⟩,⟨⟨Z344,(R (R Z1363 u31 31) u59 59),Z2654,Z3873⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1598 95) 127),Z2912,Z3964⟩,⟨Z805,Z1962,Z3339,Z4054⟩,⟨(R u82 Z1121 82),(R u48 Z2224 48),Z3663,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1169 95),(R u48 Z2236 48),Z3690⟩,⟨Z362,Z1369,(R Z2673 u36 36),Z3882⟩,⟨Z621,(R u32 Z1620 32),(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),Z3390,Z4061⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),(R (R u110 (R (R Z2381 u102 102) u106 106) 110) u112 112),Z3756⟩,⟨(R u65 Z441 65),Z1424,Z2732,Z3908⟩,⟨Z657,(R Z1768 u36 36),Z2991,Z3995⟩,⟨(R Z940 u23 23),(R u48 Z2031 48),Z3491,Z4106⟩⟩,⟨⟨(R u65 Z231 65),Z1274,Z2488,Z3803⟩,⟨Z524,(R (R Z1473 u31 31) u61 61),Z2776,Z3929⟩,⟨Z735,(R u100 (R u98 Z1829 98) 100),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4017 u23 23)⟩,⟨(R u82 Z1008 82),Z2089,Z3574,Z4128⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z554,Z1525,(R (R Z2881 u55 55) u64 64),Z3951⟩,⟨(R u48 Z784 48),Z1894,Z3318,Z4039⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3620,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1197 32),Z2294,Z3706⟩,⟨Z401,Z1394,(R u100 Z2681 100),Z3886⟩,⟨Z631,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z3446,Z4079⟩⟩,⟨⟨Z184,Z1239,(R u63 (R u48 Z2392 48) 63),Z3762⟩,⟨(R u65 Z449 65),Z1440,(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨Z671,(R u100 Z1778 100),Z3004,Z4005⟩,⟨Z962,Z2047,Z3498,Z4111⟩⟩,⟨⟨(R u65 Z238 65),Z1283,Z2513,Z3816⟩,⟨Z530,(R u32 Z1501 32),Z2783,Z3936⟩,⟨(R Z750 u31 31),Z1852,Z3177,(R Z4023 u23 23)⟩,⟨Z1043,Z2109,Z3589,Z4132⟩⟩,⟨⟨Z331,(R u82 Z1334 82),Z2630,Z3849⟩,⟨Z559,Z1545,Z2898,Z3957⟩,⟨(R u32 Z789 32),(R (R Z1903 u97 97) u102 102),Z3324,Z4045⟩,⟨(R u18 Z1094 18),Z2211,Z3637,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1205 u23 23),(R Z2302 u61 61),Z3721⟩,⟨Z406,(R u32 Z1400 32),(R u100 Z2692 100),Z3898⟩,⟨Z639,(R u34 (R u1 Z1668 1) 34),Z2965,(R Z3981 u23 23)⟩,⟨(R u82 Z906 82),Z2011,Z3460,Z4091⟩⟩,⟨⟨(R u1 Z195 1),Z1251,(R u63 Z2399 63),Z3773⟩,⟨Z486,Z1452,Z2756,Z3918⟩,⟨(R u110 Z704 110),(R u100 Z1782 100),Z3071,Z4009⟩,⟨(R u18 Z972 18),Z2067,Z3521,Z4116⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R (R Z2539 u97 97) u114 114),Z3827⟩,⟨Z539,Z1506,(R (R Z2804 u102 102) u114 114),Z3941⟩,⟨(R u95 Z764 95),Z1866,(R (R (R Z3200 u46 46) u61 61) u64 64),(R Z4029 u23 23)⟩,⟨Z1059,(R u34 Z2125 34),Z3602,Z4147⟩⟩,⟨⟨Z336,Z1344,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z594,(R u127 (R u95 Z1594 95) 127),(R (R Z2909 u119 119) u128 128),Z3961⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1918 34),Z3333,Z4049⟩,⟨(R u82 Z1113 82),(R (R Z2220 u108 108) u123 123),Z3644,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1215,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R u1 Z423 1),(R u32 Z1406 32),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z646,Z1763,Z2977,Z3985⟩,⟨Z917,(R u48 Z2020 48),Z3465,Z4099⟩⟩,⟨⟨(R u1 Z211 1),Z1260,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3793⟩,⟨Z512,(R Z1468 u31 31),Z2763,(R Z3922 u23 23)⟩,⟨(R u110 Z717 110),Z1792,(R (R Z3092 u59 59) u64 64),Z4013⟩,⟨(R u82 Z997 82),Z2080,Z3559,Z4122⟩⟩,⟨⟨Z305,(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨Z545,(R u32 Z1513 32),Z2872,Z3945⟩,⟨Z778,Z1875,(R u110 Z3223 110),(R Z4033 u23 23)⟩,⟨Z1076,Z2172,Z3616,Z4154⟩⟩,⟨⟨Z345,(R (R Z1364 u31 31) u59 59),Z2656,Z3874⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1599 95) 127),Z2920,Z3965⟩,⟨Z808,Z1965,Z3341,Z4055⟩,⟨Z1126,(R u48 Z2229 48),Z3665,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

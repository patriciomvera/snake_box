import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2209417 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 62129722712109) (lf 1015843)) (node (lf 7674638256168252850312) (lf 14832771277) (lf 8658034785) (lf 827482)) (node (lf 1319057) (lf 14832803989) (lf 3178821) (lf 1319057)) (node (lf 1360112928808026126) (lf 1843297) (lf 3219847) (lf 1360112928808026126))) (node (node (lf 79187223900077411688054791) (lf 47834057990151) (lf 13577380161131920359472) (lf 12214362166)) (node (lf 3691175955) (lf 1712209) (lf 3522823) (lf 15705350250)) (node (lf 1876137) (lf 53332287348761) (lf 3342675) (lf 1876137)) (node (lf 16174686353) (lf 106993846205060452603936802) (lf 9664151568) (lf 16174686353))) (node (node (lf 5033385995) (lf 14027399367) (lf 8121131093) (lf 15033172026)) (node (lf 101715094462601) (lf 123709085573265) (lf 3522847) (lf 101715094462601)) (node (lf 11879653543) (lf 123709622493337) (lf 3162467) (lf 11879653543)) (node (lf 1499191) (lf 1044962122311188646) (lf 10201096216) (lf 1499191))) (node (node (lf 5301723143) (lf 99740291179273090748661770) (lf 13872528070710125068344) (lf 123159127523406)) (node (lf 2214813719) (lf 5839151123) (lf 3424565) (lf 2214813719)) (node (lf 58827831861259) (lf 68725718605909) (lf 3441009) (lf 58827831861259)) (node (lf 11511025036863824265240) (lf 8855486620552901755048) (lf 475171) (lf 11511025036863824265240)))) (node (node (node (lf 1204363) (lf 630857) (lf 68727060930605) (lf 113261375242286)) (node (lf 1812127763) (lf 44535523139599) (lf 3195139) (lf 16107044954)) (node (lf 15100813465) (lf 12617996333166656897094) (lf 3293509) (lf 15100813465)) (node (lf 96218677297294) (lf 106390194929471084095537184) (lf 3359103) (lf 96218677297294))) (node (node (lf 13355835527) (lf 98531217785703672605851654) (lf 132506990739664) (lf 123157516910646)) (node (lf 5838921751) (lf 53331750412305) (lf 3457297) (lf 1015909)) (node (lf 30239724199943) (lf 53332287332377) (lf 3490135) (lf 30239724199943)) (node (lf 3691421747) (lf 893029) (lf 123154966773776) (lf 3691421747))) (node (node (lf 13624500363) (lf 14564335817) (lf 112434676557187076642734132) (lf 15704342586)) (node (lf 7969822190145161576584) (lf 132506252353737) (lf 3326245) (lf 7969822190145161576584)) (node (lf 11879653513) (lf 9150562459341049888920) (lf 3424615) (lf 11879653513)) (node (lf 30239992635415) (lf 62129454243881) (lf 123155503644696) (lf 30239992635415))) (node (node (lf 113811198713999) (lf 113263389532298) (lf 70926889558125) (lf 136353267253326)) (node (lf 1812127759) (lf 1744981) (lf 3506487) (lf 1812127759)) (node (lf 128654337392778) (lf 15101305045) (lf 3391859) (lf 128654337392778)) (node (lf 16711622825) (lf 1630362445917470794) (lf 737315) (lf 16711622825)))) (node (node (node (lf 1105927) (lf 1876169) (lf 130307833233612) (lf 11677769774)) (node (lf 1220629) (lf 12322848423588720590862) (lf 3326211) (lf 15369764960)) (node (lf 417827) (lf 14564384967) (lf 3342663) (lf 417827)) (node (lf 62125695672337) (lf 123709890961569) (lf 3473791) (lf 62125695672337))) (node (node (lf 92919001325703) (lf 118211393151111) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 819738705199775878) (lf 62128917192721) (lf 3490073) (lf 136354877866086)) (node (lf 100617059377319) (lf 123709622509781) (lf 3490139) (lf 100617059377319)) (node (lf 3959873587) (lf 1941733) (lf 131951059927056) (lf 3959873587))) (node (node (lf 1140973575) (lf 14564270217) (lf 2039991) (lf 14362001475)) (node (lf 6107127827) (lf 8265082710607389065360) (lf 3309867) (lf 6107127827)) (node (lf 8560118009301034123400) (lf 12765570287955625001034) (lf 3391851) (lf 8560118009301034123400)) (node (lf 1396146124410372118) (lf 66528037642281) (lf 128653061865496) (lf 1396146124410372118))) (node (node (lf 82209907429036952849072140) (lf 6241755211) (lf 1711438235534524508) (lf 14362124374)) (node (lf 1288081172219478030) (lf 6241853525) (lf 3359035) (lf 1288081172219478030)) (node (lf 7315267629) (lf 6510338127) (lf 3375481) (lf 7315267629)) (node (lf 172627285393450) (lf 130307900137643) (lf 1876003) (lf 172627285393450)))) (node (node (node (lf 2617368583) (lf 1630279) (lf 62129722695729) (lf 131953073193006)) (node (lf 1677910035) (lf 114363102478534) (lf 3482023) (lf 136354475212896)) (node (lf 1466531) (lf 53332287348821) (lf 3408207) (lf 1466531)) (node (lf 132503030849681) (lf 123709555343520) (lf 9663963152) (lf 132503030849681))) (node (node (lf 1812062219) (lf 7047028807) (lf 203417436569650) (lf 548922)) (node (lf 31337759301641) (lf 123709085573321) (lf 3408159) (lf 15704490090)) (node (lf 3825541159) (lf 123709622509721) (lf 3440993) (lf 3825541159)) (node (lf 3825639475) (lf 1612345848116297766) (lf 10939990040) (lf 3825639475))) (node (node (lf 43433863553039) (lf 58829979623499) (lf 2039929) (lf 16107044931)) (node (lf 10404369013426299748362) (lf 6107603027) (lf 3457327) (lf 10404369013426299748362)) (node (lf 58827831877675) (lf 1810525) (lf 3342701) (lf 58827831877675)) (node (lf 66524279136309) (lf 136905372803273) (lf 11677319203) (lf 66524279136309))) (node (node (lf 114910844559503) (lf 7315628109) (lf 8658067577) (lf 131955757547606)) (node (lf 6509830161) (lf 14564368595) (lf 3506491) (lf 6509830161)) (node (lf 25841409253391) (lf 778331) (lf 3473785) (lf 25841409253391)) (node (lf 1515697) (lf 129207784521898) (lf 16107044899) (lf 1515697))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 68726792478797) (lf 1335420)) (node (lf 7674638256168252833928) (lf 15906513101) (lf 8657969249) (lf 1876058)) (node (lf 15100813457) (lf 1761367) (lf 3195205) (lf 15100813457)) (node (lf 96768768688294) (lf 53332555800657) (lf 3375485) (lf 96768768688294))) (node (node (lf 10134560903) (lf 56630151012359) (lf 132507057856721) (lf 113261912113206)) (node (lf 5838659603) (lf 53331750412365) (lf 3211535) (lf 16108003440)) (node (lf 15302197410) (lf 66526426882121) (lf 3359063) (lf 15302197410)) (node (lf 1080961229026295952) (lf 126459139874978) (lf 113259361976336) (lf 1080961229026295952))) (node (node (lf 5033517067) (lf 14564270279) (lf 8121131061) (lf 827450)) (node (lf 6789122479188201341064) (lf 132505178595473) (lf 3178789) (lf 6789122479188201341064)) (node (lf 12416524455) (lf 136904298930377) (lf 3309923) (lf 12416524455)) (node (lf 31339772796967) (lf 1908841) (lf 113259898847256) (lf 31339772796967))) (node (node (lf 5301985295) (lf 99740291233316286277107722) (lf 13872528070709319761976) (lf 15369617486)) (node (lf 2214813711) (lf 6107586579) (lf 3408183) (lf 2214813711)) (node (lf 90067113590792198824411146) (lf 68725718605901) (lf 3457393) (lf 90067113590792198824411146)) (node (lf 12416639145) (lf 9150634525732254580904) (lf 1335354) (lf 12416639145)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 117659421818926)) (node (lf 5570224147) (lf 43435743043599) (lf 3227907) (lf 16643981402)) (node (lf 15100813457) (lf 12617996333166656897046) (lf 3342661) (lf 15100813457)) (node (lf 1450033) (lf 106390194929471084095471648) (lf 3383707) (lf 1450033))) (node (node (lf 13356032135) (lf 98531217821732469624815622) (lf 132506990739632) (lf 12214640694)) (node (lf 47832446984199) (lf 62127843434513) (lf 3178773) (lf 1876092)) (node (lf 56628540203047) (lf 66526963769417) (lf 3539287) (lf 56628540203047)) (node (lf 3959857203) (lf 958565) (lf 15369109520) (lf 3959857203))) (node (node (lf 13758472331) (lf 15638077641) (lf 16443539668) (lf 16107044922)) (node (lf 7969822190145161560200) (lf 123709085524113) (lf 3211559) (lf 7969822190145161560200)) (node (lf 15637815465) (lf 51133398278171) (lf 3457383) (lf 15637815465)) (node (lf 1396146674501828646) (lf 66527500755017) (lf 10201374744) (lf 1396146674501828646))) (node (node (lf 783705509597364358) (lf 128656552321162) (lf 68727329366109) (lf 13825441870)) (node (lf 1288081172622163990) (lf 5973385299) (lf 3522871) (lf 1288081172622163990)) (node (lf 3288703019) (lf 15101305037) (lf 3424627) (lf 3288703019)) (node (lf 16711622809) (lf 1630362445917470762) (lf 1335386) (lf 16711622809)))) (node (node (node (lf 1006706695) (lf 1745101) (lf 131957302001868) (lf 15369355310)) (node (lf 1243039680132456466) (lf 12322848423038629232654) (lf 3350935) (lf 126458870415456)) (node (lf 811043) (lf 14564384919) (lf 3162443) (lf 811043)) (node (lf 11879702697) (lf 123709823844560) (lf 3506559) (lf 11879702697))) (node (node (lf 92919001391241) (lf 1035945575462789254) (lf 7852417075) (lf 131953610063926)) (node (lf 963870385950048390) (lf 123709085573325) (lf 3522841) (lf 15436054630)) (node (lf 96218610196615) (lf 119311441764505) (lf 3318163) (lf 96218610196615)) (node (lf 3691405331) (lf 2007269) (lf 136349106503696) (lf 3691405331))) (node (node (lf 25839664226311) (lf 1663051) (lf 1892567) (lf 15033172035)) (node (lf 3959644171) (lf 8855378520966094717072) (lf 3359023) (lf 3959644171)) (node (lf 1400875) (lf 12765570287955625000986) (lf 3457387) (lf 1400875)) (node (lf 828762948696850582) (lf 136905372803303) (lf 131951596797976) (lf 828762948696850582))) (node (node (lf 82209907429036952849072136) (lf 7315497035) (lf 1711438235534458972) (lf 15369683030)) (node (lf 1318945) (lf 7852466261) (lf 3391803) (lf 1318945)) (node (lf 1433647) (lf 794719) (lf 3408249) (lf 1433647)) (node (lf 172627285393434) (lf 129758144512202) (lf 15436374118) (lf 172627285393434)))) (node (node (node (lf 4764852231) (lf 47834058006599) (lf 13577380161132188991568) (lf 136351119769646)) (node (lf 3691192343) (lf 114363102478478) (lf 3514795) (lf 15033401440)) (node (lf 1859747) (lf 66526426882133) (lf 3457359) (lf 1859747)) (node (lf 11879653521) (lf 1013430876934635680) (lf 10939924496) (lf 11879653521))) (node (node (lf 2885804043) (lf 7047094345) (lf 203417436438578) (lf 13825065018)) (node (lf 84628054252200188107210772) (lf 132505178595529) (lf 3440927) (lf 136355548954736)) (node (lf 3825606697) (lf 119311441666201) (lf 3490145) (lf 3825606697)) (node (lf 7852171315) (lf 1612345848116068390) (lf 95667712540696) (lf 7852171315))) (node (node (lf 3154239499) (lf 58829979639883) (lf 66528306077785) (lf 16643981379)) (node (lf 1220749) (lf 5704933395) (lf 3506479) (lf 1220749)) (node (lf 32438747488267) (lf 53332555817045) (lf 3285391) (lf 32438747488267)) (node (lf 31339772715033) (lf 136905372803241) (lf 11678277678) (lf 31339772715033))) (node (node (lf 114910844559501) (lf 14027432139) (lf 8658067569) (lf 136353804124246)) (node (lf 10805780625) (lf 14832804051) (lf 3522875) (lf 10805780625)) (node (lf 1360113478899417126) (lf 6376054863) (lf 3506553) (lf 1360113478899417126)) (node (lf 1515681) (lf 1941613) (lf 16107462768) (lf 1515681))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 68726792478765) (lf 100067235512366)) (node (lf 1812111379) (lf 15906611405) (lf 3162371) (lf 15435874394)) (node (lf 1843361) (lf 48934106488855) (lf 3227973) (lf 1843361)) (node (lf 96768768688270) (lf 53332555735073) (lf 3391869) (lf 96768768688270))) (node (node (lf 10134610055) (lf 56630687883271) (lf 132507057856689) (lf 117659958689846)) (node (lf 3691175943) (lf 53331750412361) (lf 3244303) (lf 16643981413)) (node (lf 1368103) (lf 66526426882073) (lf 3408215) (lf 1368103)) (node (lf 1466419) (lf 827491) (lf 117657408552976) (lf 1466419))) (node (node (lf 11476787339) (lf 15638012103) (lf 68727597867093) (lf 1876026)) (node (lf 7969714099905612644488) (lf 132506252353741) (lf 3195173) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 123709622395033) (lf 3342691) (lf 15637749927)) (node (lf 31339772796951) (lf 66528037642343) (lf 117657945423896) (lf 31339772796951))) (node (node (lf 81605370723237347941498886) (lf 129206509478091) (lf 16712016089) (lf 126457662455886)) (node (lf 6375612443) (lf 102157552558725185994768402) (lf 3424567) (lf 6375612443)) (node (lf 90068884532266470469812234) (lf 68725987057749) (lf 3482023) (lf 90068884532266470469812234)) (node (lf 12416639129) (lf 1925227) (lf 13825761358) (lf 12416639129)))) (node (node (node (lf 1335443) (lf 1679561) (lf 110016824881924623227781164) (lf 11677679662)) (node (lf 3422773267) (lf 12322848423588720623686) (lf 3260675) (lf 1015898)) (node (lf 319523) (lf 12617996333166656798742) (lf 3162439) (lf 319523)) (node (lf 26941189365777) (lf 106390194929471083827036192) (lf 3408255) (lf 26941189365777))) (node (node (lf 1122313) (lf 118211393167559) (lf 132506990543024) (lf 15369420854)) (node (lf 118207768879251) (lf 62128917192781) (lf 3277077) (lf 128658296356966)) (node (lf 56628540137479) (lf 53332287234073) (lf 3359067) (lf 56628540137479)) (node (lf 3557187603) (lf 1876195) (lf 126453501706256) (lf 3557187603))) (node (node (lf 1171471) (lf 14027399305) (lf 2040039) (lf 16643981370)) (node (lf 1269787) (lf 132506252353681) (lf 3309863) (lf 1269787)) (node (lf 12416524425) (lf 51133398212635) (lf 3539303) (lf 12416524425)) (node (lf 1396146674501828630) (lf 66527500754985) (lf 15369175064) (lf 1396146674501828630))) (node (node (lf 927820697673220230) (lf 1679437) (lf 14020102025498824900700) (lf 14362034262)) (node (lf 1288081172622163982) (lf 6241820755) (lf 3178809) (lf 1288081172622163982)) (node (lf 3020251149) (lf 123160135106764) (lf 3309941) (lf 3020251149)) (node (lf 1116994424628641944) (lf 1630362445917274154) (lf 15033172003) (lf 1116994424628641944)))) (node (node (node (lf 2617319431) (lf 1876173) (lf 1974385) (lf 126455514972206)) (node (lf 10268876947) (lf 114912858300615) (lf 3416479) (lf 128657893703776)) (node (lf 1368227) (lf 972895731106496662) (lf 3195211) (lf 1368227)) (node (lf 11879702673) (lf 123709823844512) (lf 3539327) (lf 11879702673))) (node (node (lf 900803498022609030) (lf 5436416071) (lf 6644457523) (lf 136351656640566)) (node (lf 1253401) (lf 132505178595533) (lf 3244315) (lf 131957099724906)) (node (lf 8486322021408760414342) (lf 123709622509769) (lf 3375457) (lf 8486322021408760414342)) (node (lf 92484965266054652776169490) (lf 1892455) (lf 9664692240) (lf 92484965266054652776169490))) (node (node (lf 3154255887) (lf 50033081294923) (lf 1892535) (lf 1876035)) (node (lf 6107127819) (lf 8855446076609772716176) (lf 3408175) (lf 6107127819)) (node (lf 32438747504683) (lf 12765570287955624935450) (lf 3178861) (lf 32438747504683)) (node (lf 1515577) (lf 132506789404873) (lf 136349643374616) (lf 1515577))) (node (node (lf 97316511015053) (lf 6241787981) (lf 1056863) (lf 126458199326806)) (node (lf 2214797329) (lf 6241820693) (lf 3440955) (lf 2214797329)) (node (lf 26941189349415) (lf 6376087639) (lf 3424633) (lf 26941189349415)) (node (lf 172627285327898) (lf 129758144512170) (lf 15704342563) (lf 172627285327898)))) (node (node (node (lf 4764917767) (lf 56630151028807) (lf 13577380161132188991536) (lf 11677958190)) (node (lf 5838675991) (lf 114363102445710) (lf 3547567) (lf 15436914790)) (node (lf 434221) (lf 53332287348809) (lf 3490127) (lf 434221)) (node (lf 16174686377) (lf 1859683) (lf 95667175669776) (lf 16174686377))) (node (node (lf 5033287691) (lf 5436416009) (lf 203416228479026) (lf 14362001466)) (node (lf 84628054252200188107210760) (lf 114912858284177) (lf 3473695) (lf 16107143280)) (node (lf 7046832169) (lf 136903762043033) (lf 3514795) (lf 7046832169)) (node (lf 7852204085) (lf 1612345298024710182) (lf 100065759117336) (lf 7852204085))) (node (node (lf 5301723147) (lf 50033081278475) (lf 13872528070710125199448) (lf 117661569302606)) (node (lf 1810581) (lf 6107619411) (lf 3522863) (lf 1810581)) (node (lf 58827831894059) (lf 53332555817037) (lf 3375473) (lf 58827831894059)) (node (lf 66524279136297) (lf 132506789159081) (lf 12214255651) (lf 66524279136297))) (node (node (lf 114910844559497) (lf 14832738507) (lf 8658067553) (lf 14362312790)) (node (lf 1319065) (lf 14832836821) (lf 3350935) (lf 1319065)) (node (lf 1360113478899417102) (lf 778327) (lf 3539321) (lf 1360113478899417102)) (node (lf 1450145) (lf 68727060930667) (lf 16643981347) (lf 1450145))))) (node (node (node (node (lf 1335431) (lf 811075) (lf 68727060930637) (lf 11677491246)) (node (lf 3422724115) (lf 1695823) (lf 3187075) (lf 15704342618)) (node (lf 10805780625) (lf 47834326425623) (lf 3260741) (lf 10805780625)) (node (lf 96768768655502) (lf 106390194929471084095537232) (lf 3416479) (lf 96768768655502))) (node (node (lf 11208351879) (lf 98530627489893313900199942) (lf 132506789224625) (lf 12214550582)) (node (lf 5838659591) (lf 62128917192783) (lf 3375377) (lf 16644874360)) (node (lf 30239724216359) (lf 66526963769429) (lf 3424599) (lf 30239724216359)) (node (lf 32439284441139) (lf 860261) (lf 9664413712) (lf 32439284441139))) (node (node (lf 13624270987) (lf 13490512009) (lf 68727597867061) (lf 15435874362)) (node (lf 7969822190145161576596) (lf 123709085556881) (lf 3309861) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 136904298930329) (lf 3359079) (lf 12416589993)) (node (lf 31339772698647) (lf 62129454243913) (lf 10201284632) (lf 31339772698647))) (node (node (lf 96216999387271) (lf 129206509461643) (lf 1121530463204868280) (lf 131955220676686)) (node (lf 2214780943) (lf 14228807826) (lf 3473719) (lf 2214780943)) (node (lf 95668988559498) (lf 68725987057741) (lf 3359091) (lf 95668988559498)) (node (lf 12416524441) (lf 59930565173291) (lf 14362632278) (lf 12416524441)))) (node (node (node (lf 89070240874630) (lf 1745097) (lf 132507057873101) (lf 123156980039726)) (node (lf 5570256915) (lf 12322848423588720623630) (lf 3293443) (lf 15033213024)) (node (lf 352291) (lf 12617996332616565440534) (lf 3211591) (lf 352291)) (node (lf 62125695688721) (lf 123709890961617) (lf 3441023) (lf 62125695688721))) (node (node (lf 13745036271623) (lf 127008023109831) (lf 132506722107568) (lf 126456051843126)) (node (lf 118207768879239) (lf 62128917192777) (lf 3375385) (lf 131956831289446)) (node (lf 88859811084653856798556166) (lf 66526963769369) (lf 3391835) (lf 88859811084653856798556166)) (node (lf 32439284424723) (lf 1908965) (lf 128652524994576) (lf 32439284424723))) (node (node (lf 1140973579) (lf 15638143177) (lf 2040023) (lf 1015866)) (node (lf 3959644179) (lf 8855446076609906966728) (lf 3162411) (lf 3959644179)) (node (lf 15637881001) (lf 50033349713947) (lf 3359083) (lf 15637881001)) (node (lf 1396146674501730326) (lf 66528037642313) (lf 126454038577176) (lf 1396146674501730326))) (node (node (lf 1187857) (lf 5436448843) (lf 1711438235534524524) (lf 123159664394326)) (node (lf 1288081172622131214) (lf 7852433491) (lf 3211577) (lf 1288081172622131214)) (node (lf 7315234859) (lf 6510338139) (lf 3252619) (lf 7315234859)) (node (lf 32439015923739) (lf 1630361895557480490) (lf 15033720928) (lf 32439015923739)))) (node (node (node (lf 1543626759) (lf 125358554317000) (lf 62129722695761) (lf 128654538260526)) (node (lf 1237015) (lf 114912858300559) (lf 3449251) (lf 131956428636256)) (node (lf 1400995) (lf 1777753) (lf 3342667) (lf 1400995)) (node (lf 16174686383) (lf 123709823778976) (lf 83572547584016) (lf 16174686383))) (node (node (lf 900812294115631238) (lf 5973286983) (lf 203417436569682) (lf 12214829110)) (node (lf 31338296188951) (lf 114912858316945) (lf 3359007) (lf 136355146301546)) (node (lf 1384489) (lf 136904298930391) (lf 3408225) (lf 1384489)) (node (lf 12013813906) (lf 1612345848116297798) (lf 10200834072) (lf 12013813906))) (node (node (lf 5301739535) (lf 43435877294091) (lf 1761463) (lf 15435874371)) (node (lf 6107389979) (lf 5839167571) (lf 3440943) (lf 6107389979)) (node (lf 58827026571307) (lf 12765570287405265141786) (lf 3244397) (lf 58827026571307)) (node (lf 31339772813337) (lf 132506789404841) (lf 10201563160) (lf 31339772813337))) (node (node (lf 114909770817679) (lf 7315529805) (lf 25636634718) (lf 128657222615126)) (node (lf 6509830169) (lf 7852433429) (lf 3473723) (lf 6509830169)) (node (lf 26941189349391) (lf 6376087631) (lf 3449251) (lf 26941189349391)) (node (lf 1414162721943142426) (lf 1062978719843958954) (lf 15704809578) (lf 1414162721943142426)))) (node (node (node (lf 4765048839) (lf 56630687948871) (lf 13577380161132188794928) (lf 12214288438)) (node (lf 47832447000599) (lf 113813011087502) (lf 3383707) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 66526963769431) (lf 3277139) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 7181492323) (lf 100065222246416) (lf 132503030800529))) (node (node (lf 2885902347) (lf 7047028745) (lf 8389599349) (lf 737338)) (node (lf 101715094462613) (lf 132506252353743) (lf 3490079) (lf 16644014200)) (node (lf 7046897705) (lf 136904298930389) (lf 3539297) (lf 7046897705)) (node (lf 11363716797751741530132) (lf 128108608413863) (lf 10201022488) (lf 11363716797751741530132))) (node (node (lf 3154239495) (lf 58829979607051) (lf 13872528070710125199416) (lf 13825163342)) (node (lf 990879889287708812) (lf 50033618214931) (lf 3277107) (lf 990879889287708812)) (node (lf 58827026554891) (lf 68725987057755) (lf 3408241) (lf 58827026554891)) (node (lf 66524279136281) (lf 9150666052579048063144) (lf 12215148598) (lf 66524279136281))) (node (node (lf 6493974569610265067656) (lf 15906480331) (lf 8658034801) (lf 15033172058)) (node (lf 15100813465) (lf 16443482325) (lf 3547567) (lf 15100813465)) (node (lf 1360113478899384334) (lf 778319) (lf 3187075) (lf 1360113478899384334)) (node (lf 12349472928) (lf 62129722712141) (lf 16644333688) (lf 12349472928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b061008207076d 0x151a361c249042d 0x162c25b45478b16 0x1b1606b80ea896f) (w 0x15d2363c2b70535 0x35c32045758aee 0xcee19d82168d93 0x14e2269c58b09a5)) (q (w 0xdcc1c645398aee 0x1b361e2845c8d97 0x1b3e34280d70c8d 0x11da368c4b70a69) (w 0x14d224fc49f0b12 0x162c2c446d38b16 0x11dc36bc5350dab 0x15c236dc38d0db3))) (q (q (w 0xf1436683b70a8e 0x13c62c584f08dbb 0x1b7e35782b10b59 0xef4370c4990a95) (w 0x1b5636a85708dc7 0x162c2ae46e588ee 0x11dc21086e78b12 0xadc15e82168dd3)) (q (w 0xaf624e84c0856f 0x102c282856f0aad 0x4ac0bd440b8416 0x134e269855c8dd7) (w 0x1652376c59308ed 0x13062608477093a 0x1bbe26c85650979 0x3b2378c2190539)))) (q (q (q (w 0xde433f46f381ae 0x5740be46f586e6 0x1be6160829c8def 0x1bee07b809b01dd) (w 0x14ea37ec2bf0731 0x159428d453b8a7a 0x1bfe0ce81fe8a37 0x1472380c2c90731)) (q (w 0x1c0e26d851d8a7a 0xe2a24bc49709c9 0x162c29644e58da2 0x13ca368c5350a5b) (w 0x17ac00747058b0e 0x1c1e301800e8bd7 0x3a2f7c5ef001d 0x124c28545e38bc6))) (q (q (w 0xa62384c4c90416 0x163c23b470b845e 0xcce199833a8b1f 0x73a19dc49909b1) (w 0xacc10b470d83aa 0x1c4624d84e88e1f 0x149a389c4bf039e 0x1c5e25d87158aee)) (q (w 0x148e2b8858b0a45 0x74238cc4970975 0x3a388c4bf0e22 0x15942c845df8bbe) (w 0x5fc38dc47709b2 0x137624e84dc8e3b 0x12fa38fc5870b09 0x180c091449b8936))))) (q (q (q (q (w 0x64c30e44bf8d56 0x179c0914603897e 0x140410545e78ce6 0x47c24984c88e43) (w 0x12542b4843a8927 0x1c8e38284e28993 0x7ca392c1d103e6 0x161c29747278362)) (q (w 0xa72292c5250e53 0x11e434c472b845a 0x12f4077472d88fa 0x1aa26cc4d90932) (w 0x1cbe14e8299008e 0x1cc61be83790cd9 0xeea399c3790d15 0x176c0074735878a))) (q (q (w 0x17962f2800e8bb7 0x5fa39bc39f0d29 0x92c1f1473989b2 0x61a39dc42d0856) (w 0x164a39ec1310326 0x130407745938a7a 0x924127842e8e7f 0x158e24c85628e83)) (q (w 0x1d0e1d882830825 0x15c42a7c58b0a9d 0x15ae2bb856a8e8b 0xa7414f827b04d5) (w 0x159e2c5856684f7 0x11c22c5c3fb0855 0x12542c28747887e 0x189c0958684892b)))) (q (q (q (w 0x1d2e2b884628e93 0x15ca3a6c3b10821 0x15fc242474f8e3e 0x47c00084c30ea3) (w 0x55e0ab815f0ea7 0x11820afc44108c1 0x161c2b44755865e 0x94612880368eaf)) (q (w 0x1d66226844f0ce9 0x121624384850001 0x157a243c2410465 0x10fc21d455f8e3e) (w 0x7c439181d08eb7 0x121c14d475d8362 0x161c26a4487853e 0x732279c4f30ebf))) (q (q (w 0x57430d47618362 0xaec10b47638c9a 0x127624e84fa8ecb 0xef227dc1df0ea9) (w 0xeb41d147558256 0x126427347678236 0x1da61fd846e8933 0x1dae022804707f1)) (q (w 0x1db6158818f0841 0x72a3b7c2b10841 0x113c31247238e46 0x6c421e477188a2) (w 0x1dd622683a28ee7 0x15a23bbc4550745 0x15942a945698ebe 0x5060a081848aa7)))))) (q (q (q (q (q (w 0xfb224cc4990a95 0x161c2a843ed82ba 0x154624e81f08a97 0x144a269c4d302f9) (w 0xafc1c945138afe 0x1de60c5841e8ebf 0x91e123824502a1 0x107a3bdc3fd08e5)) (q (w 0x15dc2a4477d87fa 0x1dfe17e82168a93 0x10a4216814b07c5 0xcc419a82168f03) (w 0x1e1615f842c8f07 0x85a1a1c343042d 0xc9423047878486 0x12640e74789887e))) (q (q (w 0x1c3e15c870e8933 0x3a3c5c2bf0531 0x62c0ff45b98b72 0x43a885008f1b) (w 0x6bc3a945018416 0xb2410b41af834e 0xe6414083948593 0x83410983490ea3)) (q (w 0x1c26384811e8ea7 0x9261cb82490729 0xe32123c2470465 0x1542cf478f8562) (w 0x27407547918c0a 0x161c25c479386fa 0x42c16383968f2b 0x11dc36a84608f2f)))) (q (q (q (w 0xe223ccc43f0dab 0x1ca42c6479b8db2 0x1e7e23b83510f3b 0x14021d1c4530745) (w 0x3ba12ac25504ba 0xb4a3d0c1cd0e32 0x83c1c983950206 0xa1420847a38426)) (q (w 0x1e960ce842a8823 0x10ba3d3c3fd07d1 0x1e5429747a987a6 0xd141a082168a5f) (w 0xd0e19f83428f2b 0x10a2164c2c50591 0xd7c1aa47ab8822 0x5060a081888f5b))) (q (q (w 0x1b461a986d10711 0x145a0a6c14d006d 0x4130849109fa 0xf1c157841a8f5f) (w 0x149c29c83888f63 0xc2c38b80ee8a4f 0x1ece152838c8a73 0x14a23dac19b03fd)) (q (w 0xc342c9c4770b26 0x1ee62c684768f6f 0x16323ddc35f0f35 0x11b423b85850b0e) (w 0x142e285820a8b0b 0xe1a2c3c58308dd 0x14a22c4c5890da6 0x2a43db45298a7a))))) (q (q (q (q (w 0xd601a81508b1b 0x7dc369c49d0b29 0x13fc27547b788ee 0x11dc0e6859509d7) (w 0xa6c01482988f7b 0x1efe0ea81fe8053 0x8ca3e0c4eb03a1 0x1b32119c2990052)) (q (w 0x2a407547c38dca 0x1b9e37384768f8b 0x82a3e3c3c5076d 0x157c23645058a0a) (w 0x35c0fb455f8836 0x1f2e06b83548f93 0x11da284c5090415 0x5c420547cd86f2))) (q (q (w 0x16262c484768f9f 0x11da298c53d0a61 0x1f0c30c46d38da6 0x12413447d18c2a) (w 0x7ca3e9c3f507e6 0x1b5c1c546d38da6 0xd4a36bc35f0f9a 0xe623cec4770f3a)) (q (w 0xa323e6c39705fa 0xf4c21447d5843e 0x1f6602b80ec8faf 0x112a08cc119036d) (w 0x45c0b341b78766 0x5a608b816882cf 0xf7a09ac1150269 0xebc1f043df875e)))) (q (q (q (w 0x104e1d8841287c3 0x1dd21f1c3af07c5 0x46c3bb444b8236 0xe8e08d83a28eeb) (w 0x8aa366c47f0d99 0x80c131422b8402 0x986101826084c7 0x11220b2c10f02c9)) (q (w 0x4440da44498756 0x10361d4840c836b 0x58a172c20505c9 0x4340974163821e) (w 0x8a61008228825f 0xe82113c201044d 0xdcc37d43a18226 0x13ee24084fa8df7))) (q (q (w 0x1eb2362c3790d89 0x11fc36e477786de 0x1e3e241878e8dbb 0x1eba3d1c3690f45) (w 0x43c0ab47ad8406 0x956101825482af 0x1b423d7c36f0f75 0xdcc36b46d186de)) (q (w 0x1eee07a86c48daf 0x2247c48f0001 0x122400044918922 0x122e24580008913) (w 0x82000c48d0001 0x130c08f40218942 0x1286262811e891b 0x6fa08fc4c7023d))))))) (q (q (q (q (q (q (w 0x140c10541bf89c2 0x82e283820a8987 0x11da262c59508ed 0x15dc0df44778b22) (w 0x12a62b284a8837f 0x12ca258c53d0961 0x13fc01044b389fe 0x131e2bf85408043)) (q (w 0x133a270c57f0a19 0x160428a44cf8afe 0x12262c0848889ff 0x130a250c5810941) (w 0x15bc24544c38b02 0x140e2b785048917 0x82a000c55b0001 0x14cc247420b8ab6))) (q (q (w 0x14162998508891f 0x3a248c4fd0921 0x46c0074115822a 0x45e08b800e8237) (w 0x3a27ec5f3001d 0x17fc00745078bf6 0x14362fb800e8a13 0x48a007c59b001d)) (q (w 0x2c0914007800e 0x3600681228017 0x48e1d282070741 0x1eba1d0c37d0f89) (w 0xdf42c6451588fa 0x14f623e86d68a67 0xc6e191831b0a09 0xa4a2a0c2190531)))) (q (q (q (w 0x146c1ab830f01d2 0x163c23b87290e2a 0x96c3ea455b8f72 0x146639485188acb) (w 0xa8415f85650c11 0x15be3a687808acb 0xf361e583cd0e11 0x148e23085230615)) (q (w 0xa64023c04704d5 0x1d34214426b853a 0x15fe08183968aef 0x176a2c0c36b0f2d) (w 0x1636005800d000e 0x3aa2c8c1df0da9 0x85a2cac6ed0936 0x176e309859b86d2))) (q (q (w 0xb742b2851906a1 0xafc304825b06ee 0x148e04f85228a33 0x159630981e90b19) (w 0x157a2f9c18b0f7d 0x1d9c1e287d307f6 0x1de22fbc43f0c2a 0x4141ca45fb87f6)) (q (w 0xc2a2edc5db0bff 0xc5c04e86ed0a52 0x182c16e83410b76 0x176c30982170662) (w 0x148e0ef85228bb7 0xc9404e80f50a71 0x1b343a287a68a73 0x1ca36bc43f073e))))) (q (q (q (q (w 0x75405c81ff0316 0xc3402686f08173 0x14e602b85388de3 0x18123a2c4c10fb1) (w 0x10fc3e8859108aa 0x176e2ed860c8ef3 0x176c3cbc3790c19 0x102420387088bb7)) (q (w 0x68e0d181fe8f5f 0x1cfa3dfc3fd0835 0x144411447c5813a 0x14e42dd45118922) (w 0x14e608180ff0b3a 0x1f562ed81050ea1 0x10a41e186e508b9 0x10ea372c43f081e))) (q (q (w 0x1c542b5830b038a 0x11542c787990c0a 0x1e7a0e2c43f0fa2 0x185c1ac843b84b6) (w 0x71416286e5072e 0x71630d85db05ba 0x115c2dd85910c09 0xc5c0e2860b0672)) (q (w 0x1874304861b087e 0x16320e2c7d50c1a 0xa9c2c4458d8c26 0x156624985588b13) (w 0x10fc3dc871f08e1 0x1b961fe846c8b23 0x186c30e835f0b21 0x1c7c3a3861c8f3f)))) (q (q (q (w 0x10ba3e8c61b0f72 0x6840ff47db8342 0x18323efc1010fbb 0x9e43e7479f8f3e) (w 0x1f3e1e2841b0842 0x3aa372c43f0dc9 0xb241cb44e589ca 0x183c29c861a8fc3)) (q (w 0x14e630582dd0f3e 0x7123f1c21f0611 0x183c143860d0a72 0x41430745398f3e) (w 0xd6423847e58f3e 0x14e43f282490fcf 0x1ee438f879f0c1e 0x14e630d861d087e))) (q (q (w 0xe523f2c0dd0195 0x1c023f4c7e10662 0x15da3f5c1c5066a 0x1fa21eac20d07aa) (w 0x183c29c8613020a 0xe443f547ed8f3e 0x14e414387d50fda 0x1c023eac79f0c1e)) (q (w 0x14e43ea8335020a 0x7123eac79f0c1e 0x1e7c3078287020a 0x183c0828248838b) (w 0x17da124c1c50f3e 0x114c08283990542 0x9241ac86e50c2e 0x1c7c0e2820d066a)))))) (q (q (q (q (q (w 0xa1c3ea86190f72 0x183c29c861d0c36 0x54c0f841c58f3e 0xfcc14284128493) (w 0x17de36c838a8a73 0x7fa36cc40f07e5 0xa04361479f83d6 0x103c21446c385fa)) (q (w 0x123426781628fab 0x163c2b584368fd7 0x1fbe227860a8fdb 0x1fc610782130bb5) (w 0x1bb429480a9061d 0x114430a8605043e 0x71430682dd089a 0x1f8a0e2c1c50fde))) (q (q (w 0xb243ea47e385ba 0x164e2c987e28fab 0x15023dfc2a70f7d 0x3841a947e384a6) (w 0x1fce29485310616 0x1fd614c82430465 0xb7437687f30f35 0x1fde06b83528fe7)) (q (w 0x144e390851304c1 0xa6410c80e1061d 0x10f40dd84488ff3 0xab42894449886e) (w 0xd4c3fc80410716 0xc6429a835104a6 0x127c38a8729063a 0x18642c787b90fe6)))) (q (q (q (w 0x71430486070c22 0x1f6c03547f985ba 0xa6c01483d9008a 0x714304823307f2) (w 0xfec0b383f48053 0xd44296858308e6 0x1824014825304ce 0xb74309844b038a)) (q (w 0x113c30583e50ff2 0x7fa014c61d089a 0x7ac07983f30bf6 0xd442dd838b04a6) (w 0x1ca42b183210a6a 0x1ee423b87f3093e 0x1872035c2dd0c32 0x94c1f983fb08e6))) (q (q (w 0x14dc296871f06a2 0x112c07c838b0a6a 0x1ac161859d0c26 0x71430480290542) (w 0x182c16e86130896 0x2ac1874029889e 0x97c3908485044a 0x10f41a881b304b2)) (q (w 0x15ac394831d0632 0x163c3dc87f30e2a 0xb740148617073e 0x18542ec86070c22) (w 0x182c2288605089a 0xa6307860d089e 0xc2c184801d0451 0x2ae13286d880d7))))) (q (q (q (q (w 0x1f42114c4c30a1d 0x70c22f40298052 0x96605480ee8467 0x1b1a1ecc27d0efd) (w 0xad43b244c384ca 0x1c2c023829c856b 0xf5c3d24047845e 0x6d626f81b4845f)) (q (w 0xa430e835f0c19 0xb7418540298c1e 0x14b616e830889bf 0x12e439482dd06a1) (w 0x1766305809d01de 0x186c2dd87db0ef1 0x176c1a18795049e 0x1c3c1cc8581062e))) (q (q (w 0x184c0e286090fe2 0x17ee01481030c3a 0x1fc43878105072d 0x184c0e286090052) (w 0x18341ac85d88c0b 0x1343c187950b76 0x90c14c8253053a 0x18141b585db0732)) (q (w 0x182401487f10e1e 0x16ec07a8613038a 0x1fc438783990f2a 0x167430981c50c12) (w 0xa4302836b0bf6 0xd44292830e8b3b 0x8b4305809d05ba 0xa6c14e82530432)))) (q (q (q (w 0x71430487f10e1e 0x16ec01485db0c26 0x94173831486a3 0x1766116872f000a) (w 0x1c3c2ec87c50c15 0x71430480290fe2 0x16ec1a8804d0c26 0x1674079839101fe)) (q (w 0xd641b585db0c1a 0xa62fd80290c0a 0x18720e2c24304d5 0xd46307824388fa) (w 0x11e430d83db0b19 0xe46014847b0c32 0x16322cec1050731 0x18641c8842f033a))) (q (q (w 0xe46014861d08f6 0x1f4c30b85190fdd 0x1d9c082839506b2 0x183421183d30c2a) (w 0x186c30982c9067e 0xd441c882c508f2 0xa430e847b0c32 0xbfc2b28466858b)) (q (w 0xcfc1628105072a 0x186430d83910592 0x184c30e847b08f2 0x1e82162c02906a2) (w 0x12740fa43518136 0x90e12180288723 0x9f414287d70fe9 0xd0c19b8105072e)))))))) (q (q (q (q (q (q (q (w 0xafc23c861b0c26 0xb14014847b0c32 0xafc2ce82430c1e 0x1874162847b0c32) (w 0xa6121860f0052 0x14da121c2b30685 0x1eba162c389092a 0x5921e9c447088a)) (q (w 0x1eba222c48d099e 0x18d21e8c3cf07a2 0x34c2484495887e 0x35424744cf819e) (w 0xdac2cd451981a2 0x3400585de8a6f 0x61a2b2c0070c5a 0x6640c2406780ce))) (q (q (w 0x50409a81888333 0x163601e87ac8283 0x6222cdc02b0311 0x1f541a145d982d2) (w 0x9fc13445db867e 0x1592134c3f907ea 0xb041cb45658c5a 0x66c0f381fe8bbf)) (q (w 0xa7413e87868bf7 0x1dc431a46058536 0x4d2303c32f0642 0x79c2b24609828a) (w 0x183e2a483b88c1b 0x134e3be815d09a5 0x622308c40508dd 0x72a309c117022a)))) (q (q (q (w 0x13cc0fa41cb8362 0x185639181f289e7 0x168230bc2190779 0x1d9c1fb4619831e) (w 0x80411482268c37 0x187626e817a8453 0x1a4a363c74f08bd 0x91414e46d98256)) (q (w 0x1c3a122c2bb0aee 0x1cbe1cc872386d2 0xfaa3a7c3d9072d 0x10e23b2c15d073e) (w 0x9fc1fc4779873e 0x1542d1477f87ea 0x87c148478780c6 0x1f4615584208f4b))) (q (q (w 0x18a23ebc0630e7d 0x2a418546d98db2 0x1e8605487a08fb7 0xfd23f7c2a7051d) (w 0x13123bfc77f0826 0x123c26845518aa2 0x1a0b1c1630fe3 0x1c2f147f38326)) (q (w 0x17aa2f1c6450016 0x60a2f5c00b000e 0x2c0038117022a 0x178e00685e2822b) (w 0x1d3208ac00d0229 0xa0e215842f0506 0x1fd60a381430305 0xaa615482b10ccd))))) (q (q (q (q (w 0x4d23fcc2c9085d 0x96c14647fb8286 0x1ffe21f85b48ffb 0x18ba293c52709bd) (w 0x7a40ff4801873e 0xd6418b83949007 0x19e0998066900b 0x4ce16382cb042d)) (q (w 0x5a2163c2a70715 0x50c3fa8187008a 0xf1420e4143828e 0x83c16483d4883b) (w 0x201e12d835487ab 0x5fa404c15d07d5 0xc9429147038e06 0x1a6c24086be8a47))) (q (q (w 0x1b8c23b472d8e5a 0xc942df46e3873e 0x115c2e2480b8c9a 0xc942de480d8b7a) (w 0xc942e4480f8c6a 0xc8434c4811863e 0x1712408c8110baa 0x7fa409c66f065e)) (q (w 0x204c33d481583c6 0xc842e848119022 0x1140c148138d2a 0xc405780c8902f) (w 0x205e40b81869033 0x206e10687950e01 0x207615f82cd0f0d 0x5160a58145030d)))) (q (q (q (w 0xa0a0a5c20d0489 0x6742b2424587b6 0x20860cd8564903f 0x208e1cb83310e1d) (w 0x16f2412c7830731 0xeb42254827813a 0x1dd61d687748897 0x6da1d1c3ad0745)) (q (w 0xec420841b785fe 0x10460f2860c85ff 0x1f2a2fdc1070bf5 0x11ec3be460d86f2) (w 0x1d1e23c87468efb 0x1f6a3bdc47b0ef5 0xdd426f47cb86fa 0x1f661bf87d889bf))) (q (q (w 0xa2379c3790de5 0xdf412c47db8dea 0xb1e24182c684b3 0x144a3dfc4830f7d) (w 0xddc2c945138406 0x181617e86048b27 0x1f0a0b1c10f02c5 0x11e43cc47c388fe)) (q (w 0x157e23d855e8f33 0x1eba2c4c4830b11 0xe9c1e847af8752 0xf4e1d483d287a3) (w 0x2e21e6c3a70799 0xdfc2ad40b7816e 0x156e24187b08173 0x1fba1bac3750a59)))))) (q (q (q (q (q (w 0xdc4163452d86e2 0x1b9623f86e4858f 0x10ea2c4c3710b11 0x11ec269443b86ee) (w 0x1ec623f87ce89a7 0x129624584a500c9 0xee22f1c6450bc5 0xffc38447cf873e)) (q (w 0xac1df860887ff 0xefe106874c8057 0x1c260268125030d 0xeb410a83b10fa5) (w 0xebc1d8842a8e9b 0x9408c81d28857 0xefc1f14005800a 0x128427781e0804b))) (q (q (w 0xbec16983928233 0x59a1dfc20f0426 0x12861fa83f30092 0x13be2d482ab0cc1) (w 0x1fcc005800d0c25 0x3427e46138326 0x1fbe0c987f30016 0x1c005800d0a11)) (q (w 0x99c24347f38d4e 0x137c33744878006 0x10fc33e48298cfe 0x20b612d83ee9057) (w 0x20be216829707e5 0x1e0a418c2dd086d 0x10fc355483386d6 0x10fc38346ab8d4e)))) (q (q (q (w 0x1c005800d0a12 0x3408d45098d56 0x46e1d680070016 0x1892355c43f0d79) (w 0xf1422f4707901e 0x20d619284de901f 0x1642012c0250505 0x6743c2459188f2)) (q (w 0x20de2c187688f0b 0xfe43b5829700d9 0xe540a487e487f3 0x11723b5c10903fe) (w 0x11e43d783d10646 0x79c08481fe8647 0x20e61bc85c68f5f 0x1734005800d0b71))) (q (q (w 0x14322dcc5cd000e 0x1a84006800b000e 0x3400381168a1b 0x2c00385e49077) (w 0x209a2f2c663001a 0x15a40bd48278152 0x10ac08a45698872 0x2a404d85c4907b)) (q (w 0x187c0ae8630907f 0x210e24085f69083 0x2c00680070bdd 0xa461bf8290908b) (w 0x211e2df809d0c79 0x20fc2de809d0c49 0x3d407b85a89093 0x2136005800e9097))))) (q (q (q (q (w 0x13f2422c6911089 0x1a74005800d000e 0x21463cb8028909f 0x1312379c49b0de5) (w 0x4ac358461d8c3a 0xb0c21748538c6a 0x215e23d847690ab 0xeac09c81bd023d)) (q (w 0x2b4057811690b3 0x2176294882890b7 0x1e5242fc3fd1011 0x218619c867306d6) (w 0x218e06b805501d9 0x142a432c43f08dd 0x1eca433c36706ca 0xff443247b38656))) (q (q (w 0x21a606b866c90cb 0xfaa13cc2790815 0xd7c1c5440b8aa6 0x20ae41587c290d7) (w 0x215a436c0d30909 0x10b242bc3fd0816 0xe44262486f859a 0x162e1e1858a8723)) (q (w 0x1b4a438c2c10731 0x4ca439c73110d2 0x21d61cc839506d2 0x21ca43bc5810f2a) (w 0x79c2f348798362 0x60a43dc0fd03fe 0x200c2f3487d824a 0x4243cf487f820a)))) (q (q (q (w 0x126c0cb86c51092 0x13e4337867b0cf2 0x7cc23e847908f6 0x21ce33680d710e6) (w 0x21ec440c1930bcd 0x18940d888729107 0x220c2e248738c7a 0x3943de488581ee)) (q (w 0x1c1433d81f308f2 0x21243b084e310fe 0x7fc0ea81b110f6 0x3cc442866f1102) (w 0x39631e862510e6 0x138e23d82b110d5 0x1e52435c0a50909 0xd7c27248738566))) (q (q (w 0xdce23e837301ae 0x21f2272c0270c11 0x3fc1ca460982a6 0x21f643c862490f7) (w 0xcfe3f0833f0729 0x203a43fc1b10da5 0x39433e488188fe 0x1c9e27c872681cb)) (q (w 0x10b43a08285042d 0x21560d088548e83 0x22160c080e903a1 0x19bc23e887d0c79) (w 0x33c43648878cfa 0x21ae050886a90db 0x56c0948127035d 0xd0c438488982aa))))))) (q (q (q (q (q (q (w 0x19742d2810b0986 0x19cc026806300aa 0x223639885509117 0x223e0d8867d08f2) (w 0xcec0c0812b0eb1 0xa6a3acc62509ee 0x52c08588710e9e 0x222c40e865d0b4a)) (q (w 0x1d64026806300aa 0x19cc33c886903ee 0x22320a5c6250362 0x223c33d814b08f6) (w 0x52e31281b10cfa 0x7de33e847910f1 0xe541cc83010591 0x3cc1a381eb018e))) (q (q (w 0x3c407680971092 0x1c140f9465d8ce6 0x19e4434865d0972 0x6c433e887d08f6) (w 0x18940fb867b1116 0x182c0a5815d0cee 0x39431e88870e62 0x52e1af847081cb)) (q (w 0xe620fbc15d0aa1 0xda41b5870f0686 0xe641b583428c17 0x131c0914625872e) (w 0x48c2218438898f 0x15fa32ec543023e 0x42c2ef457f859a 0x1d0617e87408bbf)))) (q (q (q (w 0x10ba3a7c3170725 0x5740f84759857e 0x874152828c903b 0x98e28b850b04c6) (w 0x10f228bc39f10ad 0x11440724857873e 0x15662ac840c90d3 0xfba374c3c50dd1)) (q (w 0x21e61cf87b90a96 0x20162c888050f85 0xfb21eec3dd042d 0xd0c1ca43ed84b6) (w 0xda416486248687 0x57427986f690fb 0x3940f185e689e7 0x7fc0cd85e6910f))) (q (q (w 0xd7c3454887910e 0x12d406c488b8d7e 0x1bbc0c040d98916 0x87c3aa448b81de) (w 0x168c15385b0896b 0x11ec34b42a98552 0x149e1af85268ddf 0xb0c1ed819f085d)) (q (w 0x1d5603180ee833f 0x1c7241dc00b1075 0xd2c185471d8256 0x1bb43cd85950a52) (w 0x223e15386da911b 0x1e92448c0d70b29 0x592381c12b0e06 0xe9c22e47f18fe2))))) (q (q (q (q (w 0x130443148938756 0x19b405486268983 0x225e0688500912b 0x17dc394826f06a9) (w 0x213244cc35d0f72 0x187a426c007001a 0x1bdc35a489b81ae 0x1d8c35b489d8c96)) (q (w 0x1c6e38d81808ec7 0x227e087810d0301 0x312450c3d10841 0x141a17ec2fd0602) (w 0x141e0058007001a 0x13c627885830e8d 0x228e35c835f0d0d 0x1f22452c2d70a01))) (q (q (w 0xff42af47c982ba 0x35412f8356914f 0x22a609587ce84bf 0x191c325880f0c99) (w 0x22ae07c85a0901f 0x22b6241847d0d79 0x22be325815d0d69 0x18ea458c1070fb9)) (q (w 0x186432548b380c6 0x199c0c785a28c33 0x22de1d8883a916b 0x127c41b48b98efe) (w 0x22ee07c8372906f 0x2236190809d1119 0x141a2f5c00d0bd5 0x35c32645078d46)))) (q (q (q (w 0x1a0c2f548bd8d16 0x16ae2d5884c8bd7 0x141a41ac09d1069 0x404401484d8342) (w 0x4040ff48bf8336 0x3e407b85969183 0x23160f186fe9187 0x231e32f80590b4d)) (q (w 0x169c463818f02fd 0x1c5437848c78d12 0x1b6c150858f0e7e 0x1b12464c0f70de3) (w 0x18ec32f84df0e2e 0x27419080f70fae 0x27419088c88e2f 0x149c34447178e2e))) (q (q (w 0x63c26945278d7a 0x221a269c0550562 0x66c46048878202 0x193c06b868c9183) (w 0x169c06b85a09193 0x232e07780eb00aa 0x19d228ac5150cd9 0x19ec40886791056)) (q (w 0x193c0ae86b89057 0x1d8c28b86ba919b 0x145e35f86b10d6e 0x16d42d083fd0ec9) (w 0x19ea3b2c5af0b62 0x233e197845708a2 0x2346283888f0bc9 0x1b7c2d887ff0d99)))))) (q (q (q (q (q (w 0x145433e47ff8b66 0x233c38b80f708ae 0x127c3a545158e2e 0x22cc06b865e8e2f) (w 0x3bc075874b80c6 0x234e1e28716919f 0x23560ce83d70505 0x16aa460c8c10b71)) (q (w 0x22e425048d781f2 0x228420f48b98236 0x3e426085c69143 0x130628a85bf0b2e) (w 0x12823b6c3c50ed9 0x67425f8509106e 0x20de0b980fd03fe 0x1140be84870f0d))) (q (q (w 0x62c3bf815302ce 0x1160b980fd03fe 0x1dd441b84c509ba 0x114422a84c108ae) (w 0x17ec45888b882cf 0x14540b981671182 0x1ab426985ac82cf 0x121e35786470d66)) (q (w 0x16bc2d883fd0839 0x1aac3bc44c18b6a 0x219435644d38d6a 0xf32355c6af0d66) (w 0x6e4139840505ae 0x20243f6843908ba 0xe7c21f879910f2 0x203440885d502ba)))) (q (q (q (w 0x16fc2eb85d10b9e 0x127c2b885b70b82 0x1dd63dc87570a96 0xe443c380e90de1) (w 0x235c18f815d0dee 0x1fcc2f3850d0bc6 0x227237bc4c509ba 0x121c26080550eda)) (q (w 0x5cc37b819d0a2e 0x131426e849f0aba 0xe7c35544878316 0x14342f184bf10be) (w 0x1f7c2fd884d0a2e 0x5cc07e81ff090e 0x1ee42a5849f0b06 0x59c22b84510eea))) (q (q (w 0x14541c081c108aa 0x7940f185b882cf 0x1ed20b3c1670a2a 0x1b7c3be4487820e) (w 0x1b7e3bd86888a2b 0x216237bc8130ced 0x704413476d821a 0x1dd60cd884c8383)) (q (w 0x1fba1eac21107a9 0xdec3d2469d8d3a 0x1dee1bb87fc86f7 0x1f5212fc37904bd) (w 0x9c002477d842a 0x1dae0f3876a800b 0x10723d2c3710f65 0xdbc271441d88fe))))) (q (q (q (q (w 0x138e215873a86df 0x1faa17cc2f9077d 0xdf43d043bf821e 0x9e61d4827886fb) (w 0x21da39dc1111111 0xea42ac40fb81f6 0x6be08881ae8753 0x1d122acc37f0fad)) (q (w 0x11e4450474586fe 0x846108881a8f43 0x52a3d2c4810f49 0xddc403414b88fa) (w 0x1ece1bc886286ef 0x98a3a0c42b0e81 0x134c357426386e2 0xac43ff43718d76))) (q (q (w 0x66e0cd881489a7 0xf323dac3d108dd 0x100c20282d70356 0xe7c40487ed0872) (w 0x15ac23b8553087e 0x1543e243cd8b1e 0x100e2d985d50cf6 0x274202c0fd0b91)) (q (w 0x20a23e2c0f30e7e 0x41c40885c9013a 0x14a43e280550b52 0x4140b3866f0dda) (w 0x63c2d747c588a2 0x10723eac15d115e 0xd2220ec3fd0dce 0x19da1a4c3990f9a)))) (q (q (q (w 0x19f433a8679083a 0x19d6405863c883b 0x1fcc2f383250da9 0x1bb233ec5b90a12) (w 0x20442e4809d10ba 0x3d420146e78cde 0x171a201c5b30baa 0x1e823e6c5a701ea)) (q (w 0x2743dd47a18542 0x1eee2eb864f0d1a 0x18f433680f50f65 0x192a3d9c5c50b4a) (w 0x19642fc86b5079a 0xe5418b86cd08ba 0xf362c8843f06b2 0x128435587650f76))) (q (q (w 0x15c40b984550ece 0x1ee42a5849f0b06 0x19f2250c6ed0936 0x128232cc1d503c6) (w 0x1d4c20187b30826 0x126c3e281670dce 0x20d42dc44038dda 0x1fcc2c787150bd6)) (q (w 0x1f14201819b0bce 0x6ac09b83228807 0x11bc1b086d3108a 0x190421f859101ae) (w 0x19bc34d86970cfe 0x15c432986990bda 0x13ca191c49f0b06 0x1a3435c805501ae))))))))) (q (q (q (q (q (q (q (q (w 0x1aac3b283cd0c9e 0x1d9c0228517083a 0x160c2b8817308aa 0xcec3dc854b093e) (w 0x7fc191818b08ee 0x59c20187c503ca 0x6ac3d08396808b 0xd641b085f10caa)) (q (w 0x35c2c880fb0da6 0x141c2f585e3097e 0x3ea1e6c49f0aba 0x1140cd83cd0d4e) (w 0x7940ff83230316 0x1160b384030f8a 0x1f820b3c7950731 0x14320cdc3950682))) (q (q (w 0xf9c0a9825307ee 0xfec3f6839106ae 0x17ac23782dd01ae 0x178c25f85090236) (w 0x1ca424f85830bce 0x1f1402288c50f72 0x7141a4404588a2 0xaac1bd411b8732)) (q (w 0x46e3a9811a838b 0xc8e02281930051 0x20a41c684d30a4d 0x12dc2ba87150a6a) (w 0x15421a4c0ef0976 0x25c42381d3034a 0x404408882b0692 0x60c026815301fa)))) (q (q (q (w 0x3cc3ed8131030e 0xc8c022810503c6 0xc7c32041a588aa 0x40da41d38c7a) (w 0x78e21f85d6836b 0x16e4468809d0de1 0x3f42f38811108a 0x69608281a501e6)) (q (w 0xd2012c02509c5 0xfc414c84230576 0x1b40b48247105e 0x1cf40c18817000a) (w 0x10ac08081150262 0xa422a876703fa 0x3f40d281fb008a 0x14243e1869c800b))) (q (q (w 0x64c40885070fe6 0xc7c3e1403588aa 0x21143f985090d3a 0x115401a88830a0e) (w 0x79432c40358326 0x1f6c01a813183fe 0x201201ac005008a 0x141c301869d0a12)) (q (w 0xa422a8193006a 0x64c3f98005008a 0x1409880450052 0xa40cb883c806b) (w 0x1140028035118a 0xee400f8228800b 0xa617c82e6803f 0x1201ac0f50b65))))) (q (q (q (q (w 0x74c326400588ae 0x4c60c981fe808b 0x1e3a0b4c1250bb1 0x1dbc26041a581f2) (w 0x145435641d3878a 0x197a0e9c1d30d66 0x30a0f2c63b1122 0x10f20fec0c704a2)) (q (w 0x215a088c1110226 0x9fc3c0424785ba 0x9ac14c820d042a 0x9ae1cf882c84a3) (w 0x197a13fc2e11149 0x1a1215dc37906fe 0xde434642e786f2 0xc8e22b873085f3))) (q (q (w 0x1a221a4c3790d05 0x1b5c173437b86f2 0xde4343437f86f6 0xf361bc85a6871b) (w 0xf321f3c125102d 0x15ba1e6c37b031e 0x1e041428577075e 0x10a2116c251045a)) (q (w 0x189a128c3af0762 0x1e02191c32306f2 0x15cc38f84530ed2 0xcd441c81df08c2) (w 0x11d43af83170672 0xd2415d87310dea 0xfc6399843f0646 0xaec1bf87e30db9)))) (q (q (q (w 0xb9c1cf837b087e 0x1bd41f884530e9e 0xdfe1c687330e62 0x15d41dc82330ef1) (w 0x15742b085470ace 0xb9c1e2839f0836 0xafc1bd845307fa 0x11d41c6837f0542)) (q (w 0xc8c15d87310dea 0x1e0a119c733087e 0x103c3c1437f84ca 0xcd41bf870b0f02) (w 0xc4414c43f18ebe 0xd2439886f506fe 0xde431f43118576 0x1bd4188839286f3))) (q (q (w 0x1bd2188c2f90466 0xdfe1a487310f06 0x20e21fbc4530e61 0xc8c37a81df0212) (w 0x4940e583788807 0x1e5c1f98297030e 0x10841fd818b079a 0x15e427585630836)) (q (w 0xe54201845f0afa 0x1d9c1bf832308ea 0xacc1fb82e7078a 0x10fc11982a10582) (w 0xafc1bd873305f2 0x113c15d86f50622 0x4242e642338e62 0x70c30b8298852f)))))) (q (q (q (q (q (w 0x159c3d3843904a6 0x11b42c185470a9e 0x70e1fe839f08ea 0x8b4385827d008d) (w 0x1cc411986f5057e 0x1b1a023c3490576 0x11d421f86e50386 0xc8c15d823306b2)) (q (w 0x70e1c682f9078a 0xa8417c843f114d 0x11c1bd83c50386 0x1ccc1198359071a) (w 0x11e398845305ce 0xd243c181050df9 0x2ac15d87310dea 0x70e39883a30576))) (q (q (w 0x117c2b9871f0e8d 0x10fc1ec83990806 0x1bd423a82f90a72 0xf141a4823306b2) (w 0xcd42ce422d86f6 0xe8c11686f50e62 0x114c17380470386 0xde2116c7330e62)) (q (w 0x117c2be84eb0ec2 0x25c42d883903be 0xa541fd831507ea 0x14e421f855f04ce) (w 0xe3c38782fb05f2 0xdec1e2822d0542 0x114c17380470386 0xd6437a84750746)))) (q (q (q (w 0xd2415d87310466 0x1cc422787330646 0x70e19285c2808f 0x1af2116c047093d) (w 0x1a1a119c47f08f2 0x11ec35d42678dbe 0x15c2d3427d88f2 0x79402388910e7e)) (q (w 0x11c3fb41e5808e 0x172214ac6c50a5e 0x211214cc8c31096 0x83c1b642b391ae) (w 0x67440142bb841a 0x11c095871a85cf 0xa04142878085f3 0xc461738844850b))) (q (q (w 0x1afa191c1050c49 0x79c09842338466 0x25405680c48263 0x8ce13e8232818b) (w 0x9f62d6812b0b3d 0xd26330847d0cd5 0xdb645686ef0d35 0x1d521bcc0570b41)) (q (w 0xdee04d80470e26 0x7ca1bfc0470f39 0x11c075438d89e2 0x3be02380ee81d7) (w 0xe22184c0470611 0x11c0764389808e 0x3c602380f081db 0xd4a1aac04706a9))))) (q (q (q (q (w 0x11c1c54353808e 0xe1e02383868717 0xc3a186c0470619 0x11c185430f808e) (w 0xd5e02383568617 0xa32147c047051d 0x11c149428d808e 0xe3e02384d88527)) (q (w 0x1ce21e6c0470e7d 0x11c3cd43d9808e 0xfde023879887e7 0x1b52201c0470f79) (w 0x11c262441d808e 0x11b6023858e88c3 0x1bb223ac0470f71 0x11c23b449f808e))) (q (q (w 0x1286023852288ef 0x1652260c0470f6d 0x11c03544c5808e 0x134e02386da80d7) (w 0x1fb226cc0470dc5 0x11c2fb44e3808e 0x13ce02387c289e3 0x164228ac0470b09)) (q (w 0x11c4214517808e 0x7de02381f68a47 0x1c72293c0470c39 0x11c381452f808e) (w 0x151e02388988a73 0x22321c8c0470721 0x11c1a8454f808e 0x1546023887e86a3)))) (q (q (q (w 0x122a2afc04711a5 0x11c465448b808e 0x159e02387168ac3 0x122b7c047119d) (w 0x11c1624005808e 0x15ce023888e858b 0x22422bbc0470dd1 0x11c0d24579808e)) (q (w 0x696294830c808f 0x51e0a382ff0861 0x4d60c280270269 0xbfe25c872906a5) (w 0x4522c2c10503fd 0x16462c2858f83d2 0x13960c184e50309 0x5f22cac44f10d1))) (q (q (w 0x11ec25f438f871e 0x17660f4859d8a0e 0x3ba2f8c0570389 0xcb428545f780ae) (w 0x1d041cc43298652 0xa8c1ae838a865b 0x26604c84908c07 0x14021c7c055071d)) (q (w 0x1402047c2ed011e 0xe1a042c2f5010a 0x120418f849f0a76 0xe1e15e846085eb) (w 0x574260461781e2 0x18f622880048c3b 0xdfa32ac4830a9d 0xb741ab437f85ba))))))) (q (q (q (q (q (q (w 0x19860c188508cb3 0x214209ac1350305 0x6c42b4467d8312 0xb7418745698256) (w 0x1aae02a80ec8d3b 0xc2a035c2dd00d5 0xc3a35dc325013a 0x132423a46bd8a52)) (q (w 0xd5c12f88968993 0x86c394836306c2 0x2e423a843b0442 0xe94271425f84b6) (w 0x44c1f746bf8756 0x80412f4113821e 0x44c16e80b90d7e 0x44e12d84750a96))) (q (q (w 0xd5c078828b061d 0xa2e28d847684bf 0x19ba35fc2c30859 0x19be44385a501f2) (w 0x19e423f800501c9 0xd04430867b0fc2 0x19bc0798673068e 0x169407a85c50ed6)) (q (w 0x162f3866f110e 0x66e10885370335 0x11da108c3d7085d 0x8b42c343418aa6) (w 0x16961fe847b0b0f 0x66a2e2c2b10715 0x8b42b8419b81fe 0x19e60ef841c8cdf)))) (q (q (q (w 0xa3a2c3c4790b0d 0x11e431b467b84a6 0x1f5430c46c78c6a 0x142a366c17f0302) (w 0x189a369c319063a 0xe1c07646d589be 0x1b5e3a08396870f 0x87c0d2c1a5093d)) (q (w 0x12ec38a86ba8db7 0xd041f746bb85ba 0xdd444a830c8683 0x1a2406b864a8dbb) (w 0x1b8e3e084608dbf 0x1302372c0a903a1 0x77c2d946e78362 0x11ec24f46e98b2e))) (q (q (w 0x1bbe04d85788ddb 0xf62167c7a3059d 0x1b0c3a043d980aa 0x183e307846c8de3) (w 0xd0a37ac7370d25 0xd0e29b85810206 0x1a5a34ec21f0d39 0x127a154c2a909de)) (q (w 0x74c1b844ef8de6 0x11dc23685630ad6 0xdc6155829083a7 0x158e311870f0c49) (w 0x1bce085819503fd 0x1c0e31e84510465 0x1c4e3f98479097d 0x18f238bc1050e59))))) (q (q (q (q (w 0x18f238dc4510e26 0x231408284510e5a 0x19a231ec7030e36 0x1a414e470388f2) (w 0x1c7615f82508e37 0x1df21eec3dd0ff1 0x120c2e247298426 0x1cc623c87888b8b)) (q (w 0x1eaa378c42b0de1 0x9443c0473384a2 0xfc615f83f08e6f 0x51a106c20d0509) (w 0x3dc2a74147829e 0xb1623c82c4850b 0x23a2a7c47f0aed 0xc0c36e408f840a))) (q (q (w 0x9fe102827e8aef 0x158a107c20f059d 0x12040e942cf8c5a 0x12062ec823283a7) (w 0x8322afc47f0abd 0x120c2b9420d842a 0x120e07b8654842b 0x74a107c213041d)) (q (w 0x79c00341d388b2 0x1a2c23c868c8427 0x16d423c85b288b3 0x15ce02b85aa8ac7) (w 0x176632684790c9d 0x169c34481c50d09 0xa2c0e246558cda 0x19b608587dc838b)))) (q (q (q (w 0x183e34986f50c1d 0x189a209c4130fa5 0x100a36ec5c70136 0x172434c81df0136) (w 0x197c06b863a8deb 0x1bd637a86288e73 0x188c31d86ef0b85 0x8641dd465f8cbe)) (q (w 0x1cdc19a83928777 0x494095867c8727 0x1bbe31e80e48cfb 0x4c239ec2a70c95) (w 0xa94433473f81e6 0xa623a0c3890d96 0x10fc2d2473f8e7e 0x189416583428e9f))) (q (q (w 0x4cc166820e8687 0x160441287830582 0x83e16e84a08267 0x160602c818f0a71) (w 0x92e125842707c1 0x17f432d83ff0d6d 0xe9c1e283c9078e 0xa3a1d3c421083e)) (q (w 0xbfc07543c784b6 0xf860ae839085ff 0xeda1ffc89b0c4d 0x4b41de401f803e) (w 0x9dc1f4441f844a 0x4e41dc426f84de 0xe7c3234277827e 0x200431844278c92)))))) (q (q (q (q (q (w 0x1d4e11e80848c4b 0x5923aac51d0525 0x88c280416589a2 0xb8c16c882d007e) (w 0xddc149826f046a 0x96c1e3843b073e 0x14c423b85530a36 0x35c1ab426f893e)) (q (w 0x93c37e429385ba 0x19c2127c3df07c6 0xeac1d286811062 0x182c121839485b3) (w 0x127c269885c8487 0xdde294830a85c7 0x16221efc47d0d71 0x19721f1c365064e))) (q (q (w 0xf8c3da443b8a0a 0x15c422e858303b2 0x6e432e43e3845a 0xd4e29283528373) (w 0x13461cb88730729 0x2122280c3370731 0x114c377452588a6 0x3ac028886c8c17)) (q (w 0x40c099465d81de 0x19c60ef837a8267 0x1bf21c7c09b071d 0xcb41cb46d78dae) (w 0x13140458356865b 0x22e24f853101a2 0x13423b2c2530eed 0x18141cc476f8212)))) (q (q (q (w 0xb7c051825e8c0b 0xa7c024827a84bf 0x26604c83288093 0xa7216fc0fd0261) (w 0x10bc015c1870056 0x1de638085368653 0x17da0b3c10902cd 0x35c078477d81ea)) (q (w 0x6b416d843c8f03 0x15542ab84850a06 0x4f420c840d0752 0x8e401e801b02e2) (w 0x13743e781810a4e 0x1d5c23b86e108c2 0xe7c1a0827308ea 0x17540f184f2827b))) (q (q (w 0x99438585cf02e3 0xcdc2e68783062e 0x15043e341ad8b86 0x1c3c23f84770dc2) (w 0x175419885cd0b86 0x10fc2c341e3866e 0x175439b85d707f6 0x62c0ba866085b7)) (q (w 0x5bc0928235074e 0xee43e383e902a6 0x1b842a9801f0682 0x110c22082530aba) (w 0x13cc0f1822d08ee 0xb6c2e9847f078a 0xc0c2e585cf073e 0xcdc2ea8335062e))))) (q (q (q (q (w 0x170c387878304da 0x114c2e883310b9a 0xb6e10683f083c7 0x1c2c16d81ad0ba5) (w 0x170c38781e304ca 0xcc42e68783066e 0x173c18b8170835b 0x103c1c94171866e)) (q (w 0x5c42e982c9041a 0xcc42e68783066e 0x11e4337845c82e3 0x175418b85d7087e) (w 0x1e0c39483c3066e 0x14140dc41e38b9a 0x11bc1b0840907a2 0x172c2e085b708e2))) (q (q (w 0x15ac1168583087e 0xf3c09f847f08da 0x8b42b8845d0b8e 0x9b418b843f07ee) (w 0xed41f285cd0f06 0xcdc2ea847f02e2 0x5c62eb81e30ba6 0x566200815907d5)) (q (w 0x1f1c10e850b0926 0x6f413b84410aa6 0x159c27984770a92 0xf141cf85bf08da) (w 0x17042db85d308fe 0x1e0c13683170b96 0x6b40b885d10b9a 0xcdc2ea84530b9e)))) (q (q (q (w 0x16ec02c852e82e3 0x18f42de818b032e 0x6e43b484308373 0x117433683c30b2e) (w 0x10742b8858303aa 0x173c0d68317045a 0xcc40b882c908a6 0x17542eb84790b9a)) (q (w 0x17542eb843f066e 0x1f9c2ff4171866e 0x11e40b8822d0b06 0x175c21f85d50bae) (w 0x1dea0b8c44f0baa 0x18240f841ad8516 0xd6c1ae87208373 0x83623e85d683c7))) (q (q (w 0x15e2cf80570c45 0x1a62106c20d0b91 0x18ca10ec5b301f2 0x1a2a132c5d3013e) (w 0xc3c16e85c7064a 0x21f419f428b861a 0xf7c34a86a1020a 0x11e446642c98d6a)) (q (w 0xb260b982c90ec6 0xb26164847b0d71 0x574320847d1199 0x48438942db8592) (w 0xcc6381866a861b 0x4ac04f84990969 0x159442785b9073e 0xcd631e81d503d6)))))))) (q (q (q (q (q (q (q (w 0x6dc233824b0731 0x113c07241b783fe 0x16d423d85b08497 0x18dc23d863286c3) (w 0xc5c37e43938c7a 0x14a425a84df0c76 0xe9e27384e90dc2 0x107c11280210a99)) (q (w 0x55c2d08053005e 0x75c0ed81b30cda 0xe9c0e781d103aa 0x57431c8643013e) (w 0xa8429c40218256 0x168431d839b00b2 0x22c40c586fd036e 0x16fc3cf81eb068e))) (q (q (w 0x176431f82e70042 0x109c125815d0c8e 0x176423d864b089a 0x57431e8841119a) (w 0x11f425f40218592 0x8416d402f908a 0x8408282da8043 0x1a4c23e86b28043)) (q (w 0x175c23c85d480a7 0x16d423e85a8836f 0x18a423e86368593 0xe6e227872c85b7) (w 0x175a16dc63d05b5 0x26c0b843a788f6 0x1acc23d86ae8753 0xf7e31e86c68773)))) (q (q (q (w 0xd24164819f005d 0x67e396806300aa 0xb26320847d0c9d 0x72a1a4c39b01c9) (w 0xcec24b86eb0be6 0x6c40f884f709ea 0x9641a4433b8256 0x3cc07b83108693)) (q (w 0x14c095819f0916 0x26c010872d089a 0xba106c2db041a 0x3cc1a44311833a) (w 0x60426d849b03fe 0x8340f58311033e 0xb6c22680530256 0x606010863d0e5a))) (q (q (w 0x836010833b07bd 0x8340f4833b0ac9 0x7ee0fd80210c7a 0x7ec2ec81e90bc5) (w 0x8360c0810503fe 0xc4621586f1067d 0xcee35984790d61 0x213a188c3110df9)) (q (w 0xfec150843107b6 0x199402c83ed078e 0x13dc28d85530622 0x1ab40d8868503e2) (w 0x11342d686470c5e 0x834010863d020a 0xafc36b43498302 0xcec46a87128737))))) (q (q (q (q (w 0x1aca106c20d0692 0x193c25f88d503f6 0x604106810b03fe 0xcd428080e48693) (w 0xc443d481ff0bca 0x42c31e87130a1a 0xc461068181059a 0xb9c35881fb0c99)) (q (w 0x604106810b03fe 0xc4446a834908f2 0x7ec0ce884e83f7 0x4ac40f420d889a) (w 0xc4631e81fb041a 0x96c10c878b0c45 0xfbc1de862704a6 0x18f4318862f0c4a))) (q (q (w 0x178c2348568866b 0x152c1cf83eb097e 0x1434106817b09aa 0x135c2a58549066a) (w 0x1134188817b09aa 0x7ec0c0818b033a 0x11e435b417b8042 0x1ccc1cb420d8d72)) (q (w 0x1162127c2bf049e 0x152c127833104d6 0x67419d86eb09aa 0x840c0818b020a) (w 0x5ec10681fb07be 0x35c05480f0841b 0x1fa4072845907be 0x5f426d849b0a6e)))) (q (q (q (w 0x62c082863d00b2 0x6842b1830d0042 0xf540bd85d903f6 0xe5a02cc181041a) (w 0x16419882bf0a6e 0x5ec186820d07aa 0xdb202cc181020a 0x1a220bdc059020a)) (q (w 0x27c1d3418188f6 0x7ee1c9863d04ca 0x836095844d0771 0x93e11988030b39) (w 0xe3a132c17b00b2 0x1dac0d1426b81ea 0x174c0d1c34703d6 0x840b9806f04d6))) (q (q (w 0x1641b683930466 0x1be132818b02f6 0x1a8c037834306c1 0x1640bd836d0466) (w 0x8cc45f859c80df 0x9ac0d185d6861b 0x1bc23d830d06c2 0x840b982650316)) (q (w 0x1641b683930466 0x11ec327402182f6 0x60434640598c96 0x35c106872480df) (w 0x1bc0fd83930362 0x18f422780e500b2 0x22dc005826880b3 0xb9c37e87510fa6)))))) (q (q (q (q (q (w 0x176a037c44d0ece 0x1d32037c06f08ca 0x1640378251057e 0xf6202cc1050042) (w 0x21ba037c09b01ea 0x1094196417b8342 0x16438941818846 0x146c33d861a8347)) (q (w 0x17dc24584bd02a6 0x158c150812b01ea 0x10b419887870676 0x843c2822f02f6) (w 0x26c0d18233033a 0x5ee02c81b707be 0x4ac1bd81d50b09 0x8cc0d1819d0676))) (q (q (w 0x7ee02c81b707be 0x63402181b10889 0x7440eb86a50bfa 0xdec338806f0916) (w 0x12ec24b802107ca 0x1fc2037c09b01de 0x7541a887610366 0x1c4016816d02a2)) (q (w 0x26c0ba804300e6 0x4a408681250406 0xf7c0d885d8805b 0x141412b848e8087) (w 0x10f41d5876d05c2 0x434101843906fa 0xb4135818d0086 0x114c1ce80e50436)))) (q (q (q (w 0x1bc09281290782 0xa8414782910432 0x158c0fd821107ae 0xba409b83e50c7a) (w 0x4840bd840f07ba 0x68c119819d0042 0x12ec24b84b90eae 0x3bc25e851b0952)) (q (w 0x1640db83df0136 0xb34085832c8043 0xafc082832c805b 0x3d402a80210662) (w 0x6740168563036e 0x8602c82330346 0x8cc389819d0f5d 0x374063402d8042))) (q (q (w 0x1f412680370046 0x1dac1ca83990fca 0x7ac1a381090f3e 0x1afa010c021005a) (w 0x1c4412c40238342 0x6c407e819f0382 0x3cc01082db0592 0xb9c22680530256)) (q (w 0x39401082db005e 0x7a4017402d8c7a 0xb6227802c805f 0xdb2021c0630f01) (w 0x843968021005a 0xb61d4883e8043 0xc5c19b84df01c9 0x7d406b845880a7))))) (q (q (q (q (w 0x65c0ff87f502a6 0x176401088510466 0x16625c87050e2e 0x134079802d01dd) (w 0x1d643c2802b0302 0x1ebc1ef863d057e 0x214411981970e5a 0x17da015c0590042)) (q (w 0x1bcc0798563005a 0x1cb43d783df03fe 0x844288233032e 0x1be015833100b2) (w 0xb342b1802d0ef9 0xcc4037814f085e 0x1ebc0db80590056 0x8cc0cb83df0e5a))) (q (q (w 0xae389802110a2 0xfe202cc58f03fd 0x10bc12280770896 0xac31e84e5026a) (w 0x65c0c28183004e 0xac226802110a2 0x9c01781fe804f 0x8442881970056)) (q (w 0x21440cb842b0b22 0x93c013c02b0042 0xbe013836d020a 0xbc037c1930b39) (w 0x9e013802110a2 0x65c21580590055 0x1d72017c02110a2 0x13e424d82590e12)))) (q (q (q (w 0x9c0a981b103e2 0x3cc0108851032e 0xbc08282db0152 0x18f422780e50592) (w 0xdb2013c02f020a 0x9c015402f8b0a 0x9c240802e804f 0x9c0cb806e804f)) (q (w 0x1602010c02110a2 0x18c1c340278556 0x6543cf402b8042 0x1660108558805f) (w 0xf32031c021093d 0x843a2406f8042 0xb7421f84e280e3 0x101c28a40738042))) (q (q (w 0xd5a03bc02106c6 0x97a03ec0d504ba 0x5e4371410b81a2 0x4d601086e70362) (w 0xe220a7c0210d95 0x8423141518042 0x5d6010845c82db 0x106a0bcc02108bd)) (q (w 0x84239417b8042 0x636010846e8303 0x10820cec0210715 0x840af419f8042) (w 0x68e01083f282bf 0x1b420dbc0210805 0x8429941c18042 0x2e601080b883eb))))))) (q (q (q (q (q (q (w 0x11820fdc0210459 0x8423642038042 0x8460108474841b 0x1282116c02108ed) (w 0x84260422f8042 0x93e01084c48467 0x134a128c0210b25 0x8426c42578042)) (q (w 0x97601084e284b3 0x13c212fc0210fa1 0x840fb42658042 0x9a6010889283ef) (w 0x151a135c0210a5d 0x841c842c98042 0xa16010828485b7 0x1542170c021101d))) (q (q (w 0x842b342e78042 0xc460108578861b 0x79217cc02105f1 0x8430141e58042) (w 0xcc6010837e865b 0x44a19ac0210db5 0x841a041138042 0xd0601086168677)) (q (w 0x183a0d2c0210349 0x8426443498042 0x71601081c486c3 0x18721b1c0210c21) (w 0x8433c436d8042 0xdf601086f486f7 0x1d021bfc02109dd 0x8432f43878042)))) (q (q (q (w 0x83e010820e8713 0x9ba1c5c02107c1 0x841f1426f8042 0xb8e01082e2871f) (w 0x4f2045c0210115 0x840d6413d8042 0x6b624b820c8043 0x6c40db439183a2)) (q (w 0x8b41cf840a8727 0xe9e0d886e4873b 0xea632482590c8d 0x1f3a1d5c1090059) (w 0x14a403143b9878a 0x191c454861e877b 0x85431d43c18c92 0xdb21e6c64b0c82))) (q (q (w 0x1aec3c9436d8362 0xf5e10a863287ab 0x9fc436805d01e1 0x8e411082d70e42) (w 0x14a424d81a50616 0x14a42bb40f180c6 0x13b41b184c684ff 0x9740d581e10232)) (q (w 0x9fc183821f0eb6 0x1dbc311861f01e2 0x18c31085dd0c56 0x4fc106856b0b06) (w 0x10fc0fd857102ea 0x39405a831707ee 0x9b41a285370672 0x3ba078c62d0f2a))))) (q (q (q (q (w 0x1e4420b80f5016e 0x20840c986330b3e 0x15940c681ff103e 0x5d407885bd020a) (w 0x129c2b885830936 0xfdc0fd806303aa 0x1b5205bc317087e 0x39442480630a52)) (q (w 0x2dc31a8337068e 0x137a05bc637062e 0xf432c40f1877a 0x18d43a386368233) (w 0x7fa0f0c1fb0b06 0x6ac21d426d903e 0x13cc3a783cf0812 0x634136863307a2))) (q (q (w 0x4fc31085dd0c56 0xd9c1b2817503aa 0x78431b849507ee 0x18d405b8629062e) (w 0x15ac0fd85830ae2 0x1e7a09fc61f041a 0x3e4314418d81e6 0x3cc41080808357)) (q (w 0x1ec07981fe8103 0x1ec410807e80f7 0x7fa03dc0f30102 0x1e6079807b00f2) (w 0x1fe07988210105 0x1d40c680f3027d 0x3cc065807900fe 0x36c041407580f6)))) (q (q (q (w 0x208403a807901e6 0xcc2b240758822 0x2dc1ca403380ea 0x167c07980f90c52) (w 0x104406540758066 0x3cc1698079849a 0xa0431686c30066 0x1e4168407b80ea)) (q (w 0xcc079807b0336 0x1d4140862d0d86 0x3cc37e81aa80f3 0xa0415d82d480f7) (w 0x167c31686c300f6 0xcc31680790e46 0xdac0b3407980ea 0x18b403a80790356))) (q (q (w 0xe5203ac0330b3e 0x18a403a80f301ba 0x2dc019859f01f2 0xcc2cf80f90c52) (w 0xb2c07a859e8067 0x18b41ca83990a6e 0x1d601985bd01e6 0x189c072870701e1)) (q (w 0x2dc03a40799092 0x1d407b862880eb 0x21d2019c0330b7a 0x18b405b80758206) (w 0x41441185fe80f7 0xdac15c882480ff 0x1fe082807f0a6e 0x92a03cc62d00f2)))))) (q (q (q (q (q (w 0x167c1b482cf0be2 0x18cc05b807b072a 0x18cc3c6825e8103 0x36e39783948107) (w 0x157431680830c46 0x15c444081d5078a 0x167a041c63303f6 0x18d424a808300f6)) (q (w 0x1bb428e80b70102 0x18dc082862f0c66 0x4143bc83948103 0x20605b862d0102) (w 0x167c2fb819b0a49 0x204019862d00f6 0x20e031849b0c46 0x10dc21e81bb0369))) (q (q (w 0xd3c28c85430246 0xa3c04480d5003a 0x1f641b8837f078e 0x17742cf80570bee) (w 0x126c31180330c42 0x8342b580630a3a 0x1ec311859f0556 0xed431380830c66)) (q (w 0x113403c401d8102 0x2dc1ca807981fe 0x7415c85370102 0x1e41cc407b8c5a) (w 0x7403d8081016e 0x4141218322803b 0x1ee02a826a80f3 0xc04063814d05f9)))) (q (q (q (w 0x187c1bf86268103 0x2260f3800a8107 0x3e2f780f9001d 0x18fa05bc1350681) (w 0x40e0db80f10362 0x4fe16e835309bd 0x536091876d0871 0x150c0f881f702aa)) (q (w 0x33c0958129091e 0x2dc0db81d101a6 0x80c24e84eb0362 0xb9a0c6c20d0ad6) (w 0x8ba0c6c18d01c2 0xf5c31441ab887e 0x8320dac0330c46 0xc406141e18ad6))) (q (q (w 0x7de18b80f08063 0x6aa117c88b0d31 0x1af403141ab85ba 0x6dc0d886448487) (w 0x173404f863d0c5a 0x18b422780e503d6 0xebc23381d508a2 0x3c434141eb8766)) (q (w 0xc5c1a385cd013e 0x1144072862d03d6 0x145c35341eb889e 0xd6409084bf03d6) (w 0x1f2c18b887a8497 0x1a9c16e820f0b9a 0x1424125868303d6 0x7ac090820d0e2a))))) (q (q (q (q (w 0xc5c14b8394841f 0x213c44084f303be 0x15d4107867308a6 0x1a9c0908509041a) (w 0x18b20f5c24b03d6 0xf1a0f5c1eb0c7a 0x1d3435086830ae6 0xa84331822d0a36)) (q (w 0x1a8c21482cd0e3a 0xec41d7812103d6 0x83e1fe839c83d7 0x84438f814b0d05) (w 0x12fc0f586910a12 0x91c341414b8242 0x7c40a983f50d42 0xec41d686450362))) (q (q (w 0x113c2f3844d109e 0x80c24e84510c5a 0x4840a5820d0ad6 0x1ee0c7807a8243) (w 0x169a0a5c05500dd 0x3dc2df418f81f2 0x1a4c07c814a83d7 0x1c340ff414b8b5a)) (q (w 0xe6417d870e845b 0x42609081090ede 0x2a123c1210015 0x1aca005c12105be) (w 0x1a1432385ad1176 0x22ac320424b8d26 0xcc09581d10362 0x18c24d814b0ac2)))) (q (q (q (w 0x187a0a5c20d092e 0x18da12fc6270622 0x18a4313861f06e6 0x17ec123426d8066) (w 0x214403f80970296 0x2cc22980b10016 0x2e090863d0006 0x2ca13fc7870681)) (q (w 0xa0631e80030626 0x3f414bc14903fd 0x18f400180b10182 0x22406540c1848e) (w 0xc05880fd0182 0x30609082810c7a 0x126c26e8043118d 0x18c1018619116a))) (q (q (w 0x114c125826b0256 0x1e1c1ca82a904da 0x3f404b863d10a2 0x2c07e80b30262) (w 0x18f400180b10502 0x121c06080dd048e 0x2c406080bf048e 0x2142005c63d0006)) (q (w 0x48409940b384fe 0x3060f386fe817f 0x2c4005824701fa 0x452005c63d0006) (w 0x48410b40b18242 0x37609083328197 0x3208ac1210e1d 0x484003400d8242)))))))))) (q (q (q (q (q (w 0x4ce09087e8800f 0x184a10bc1210569 0x48407d424b8242 0x9b6090883a81f7) (w 0x14da13fc1211065 0x4840cd42818242 0xaa609088248337 0x84a155c121056d)) (q (w 0x4841a142138242 0xade0908604856b 0xcfa165c12109a1 0x48443e42cf8242) (w 0x59e090816685a3 0x1fa03ac12100e9 0x48406d407f8242 0x1e6090807881b7))) (q (q (w 0x2112044c1210111 0x2112090c1ff0326 0x1a6a169c12103d2 0x1a5c16986990e9e) (w 0x50c42242d38d2a 0xb4e169819703fe 0x9160cb82451089 0x10fc1a481c702f1)) (q (w 0x126c2ba804d01de 0x18c10683c3028a 0x18a434d8283004a 0x18f40cb82d301e6) (w 0xb6a012c2450d32 0x2354422414582a6 0xe7c0ac4025804a 0x76c0eb812f091a)))) (q (q (q (w 0x132c0d8876103a2 0x16a432e80510912 0x33c07e81010b92 0x17b4127806f01a6) (w 0x18f4314868f0ca6 0x18c24d864101e6 0x8442a5820d092e 0x10120acc6950d2e)) (q (w 0x18f431481590136 0x96169802502e6 0x9d405d87530179 0x65c16f80b082b3) (w 0x814103877282f3 0x18820ebc63903c2 0x18820edc1d708aa 0x1b020f0c1d708ae))) (q (q (w 0x14a42a4830908b6 0x196c031825d041a 0x195c0f0865108a2 0x814103820103b6) (w 0x3b20ebc1d70c42 0xc2a0edc05d01aa 0x2fc2da41e1811e 0x80607b80f50d36)) (q (w 0xe4068801b0a21 0x1bc1278243063a 0x8160eb82dd01e2 0xefc05282770399) (w 0xcec1f4816f02c6 0x152c1cf8433069e 0x8342a484970422 0x5be0eb80d101aa))))) (q (q (q (w 0xf2c1db823702e9 0x90e1e2816c840f 0xba122c321029d 0x21ac0f1402f820e) (w 0x68c24d82a503b6 0x9760eb806304ae 0xe0c0f182370041 0x54c119427783ae)) (q (w 0x73438c80ea8507 0x60e1248182854b 0x36c16583450501 0x75c0ab40ff81fe) (w 0xb2e0eb831a82af 0x123a000c1d70001 0x75c24842d383ae 0xb5e0eb87b085ab))) (w 0x1c82105c1d70415 0x75c28542df83ae 0x5f7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(2,14362001441),(3,1376391),(5,10134634635),(6,1376403),(7,8264798949741574537249),(14,15100985398),(15,59485062437019639940397353020015870024),(16,481935193277063238),(17,132506990534801),(18,128657894269024),(19,34155954825249060334985233),(20,8855450581309045489808),(21,43433863675930),(22,123705259122711),(23,136900942962833),(24,55616823422429918951276679),(25,12214255649),(26,1116971880478416921),(33,10551947481162623344662),(34,1117015867252219962),(35,1585329197751664657),(36,1053956125547126926),(41,103372345069028727178616854),(43,927841588460568591),(44,43433863675926),(49,428),(51,792729753027223687),(53,846849518089044367295929499720),(55,2147663886),(56,43432856993809),(57,563016480452206679),(58,15101264017),(59,563013732679770189),(60,16711950543),(61,508963386433069073),(62,1558295504352829451),(63,15101255887),(64,4482947376886669760739649415938182),(65,100059182268430),(66,16617236399593237087901235419493253126),(68,12416393355),(69,50032745381907),(71,2028471242300489109506482273075206),(76,16617317561419301641822431885672923142),(85,1085496717980852429),(88,11812593832),(89,927837190413828118),(91,265742617738952726),(92,3357699279667998572614),(95,15101255825),(96,132502493855897),(98,7969961801733610037384),(101,14228750536),(108,222849156487367540645478612998),(109,123709555335328),(110,119311441690777),(114,14362787926),(117,157232310468630),(118,157232310468622),(119,157232310435854),(120,50033685356566),(125,15100747921),(127,15101190297),(129,396364599722958870),(132,1013428677575827609),(133,104584702257691367991533587),(136,24830951459),(137,563008783401017423),(138,123709286916303),(139,94018043199622),(140,12765556774403601195019),(141,614088989947994790009343574168),(143,14905419600110310195234),(144,1008907483346108512),(145,194620672491619),(151,10847144907794660253702),(152,96218610139289),(153,1085491220020125856),(154,2176963524517500731407),(158,168798166894700920821188868643951332343842),(159,3394610785512998518806),(160,8486322025257252274310),(161,128655277023401),(162,11476099098),(163,8892384607350803603625),(165,8486511180288146923542),(166,8195009662498192237714924686901287),(167,1585320401054597152),(168,1585320401323098144),(171,264949393471234821048244518918),(172,209530010150096005081521412084636491548285924710367238),(175,1693419986251063352),(177,163425616307353245215308726278),(178,14905446625006609326090),(179,123709018439833),(180,1053938529602715687),(182,1693419987324829752),(183,159269928232778628840763351407113437298715),(184,123709487775768),(186,1693419988130267224),(188,16174669977),(189,1657386792527921232),(192,208915598770268),(193,11585348008042423607346),(198,2435235960347399831585),(199,79171347496993),(204,1085463728873414798),(205,16175079577),(206,1585320401323032608),(207,1657386792259289136),(209,53332488683552),(210,48384350666774),(213,4612231004015917719577),(214,311),(215,2028404386284037923462673126735878),(218,8855446074959027961910),(219,30790016974870),(220,11585348008035242885159),(223,15532680958410100195348),(224,29319845736440270149648410),(225,7600743172038122463310),(226,4169428079254035374094),(229,1396148323836420134),(233,594281949503580846537998483504),(235,67),(237,1288079526508888075),(240,3813563557349565451057300626683036591835922438),(241,117269494288334069109948482),(242,927820692035207190),(245,83569393745953),(250,48384350666807),(251,119303119233046),(253,413),(254,455612715245090992391564951686),(256,118205821755417),(257,432),(258,252569087823042508302863040534),(259,113652235457531251960594505),(261,1805998431794724936),(262,420),(263,563012083009773610),(264,416),(265,12416393351),(266,508960090113040416),(267,132505379938511),(270,1117015862554853409),(275,12027664488512367419398),(276,247614002861602096447494873094),(277,12027736550504451858438),(278,11437774047198960730134),(279,136354475212893),(281,32438948806682),(289,13872496541113814548536),(290,12986944724889504055321),(291,1376395),(292,172634801659954),(293,11879702670),(295,2147696662),(296,463920795304517711),(298,2028466290842674116885172300431366),(299,53332220182560),(300,58830784872486),(302,2028481148239097785172451578347543),(303,100059182268438),(304,12175328513094859710474),(305,4549806655356813774617112663118893514687528970),(306,53332488618016),(307,14020606488581077958746),(308,206716307021912),(309,463901001410535438),(310,1401000),(311,2170472873465361624845278261821454),(315,960673812940915499691307376719),(316,307042076882487431396084695084),(317,1053956125546889354),(318,8486322008206566809616),(319,123709890961623),(320,15101305032),(321,94012204007450),(322,53332421566489),(325,12618689922693643943958),(326,1504246261309063238),(327,1504246261309063182),(328,1504246261309030414),(329,1558295504688332859),(330,3394610782212584636438),(331,101166412464265),(332,123155504037921),(338,2066283061724913549334),(340,1013428127618662560),(341,116562259992721),(345,123156577779745),(346,136904298463377),(347,8302030243050049241230),(349,15034196169),(350,3547423),(354,4612231007314788417568),(355,12987016787981905813536),(356,436899196801646618),(357,14942407690241203429452),(359,1121528813467697312),(360,1121528813467705504),(361,1823976541990764550),(362,1841990940500246534),(363,500916249596007452945182747866694723174472),(364,24832032869),(365,3959767066),(367,1747451636638908488),(368,113648177709826064551198776),(369,8265105163726017003542),(370,12470404365078758055954),(371,3959873562),(378,544988887400505424),(380,463901001343385614),(381,1837523629186318408),(383,3394610782210772647958),(389,1540279456911474710),(390,66527433523256),(391,1540278906820018198),(392,50031738748950),(404,72845455409661261185933454),(406,12986944727088460570656),(408,50583642497050),(410,463919145969901590),(413,58830449360938),(416,1745010702),(424,2066283061724913541134),(426,1558296054712582170),(427,1558295504352788506),(432,7785300018),(438,481917599413035034),(439,106390084321065885076029457),(442,1540281106246066246),(443,1932092624492707862),(444,79170139275279),(445,544999332492271641),(446,9150593966942228054066),(447,50031738748942),(451,8276094665860160089353458796740640),(452,927841588997636128),(453,58827831894042),(454,4612231004563794444314),(455,170161290386944796376435347350067836543010),(456,30239925518358),(457,32439351566358),(461,1085491219147391136),(462,59380809392170),(464,1288077325875019802),(465,1859799),(467,1396163717200535590),(468,1053968761339985958),(469,123705863102487),(476,13208413754460539248678),(477,1612398074985766950),(478,343),(480,108207494967663784039497775),(483,12322906976431257542670),(486,8855446074952719482912),(489,2535600817311215543840439949131810),(490,4464521941234705711129),(499,96768768434215),(507,68727597629496),(511,12214255643),(521,1080993118353473740),(531,128658296299578),(548,112443752373287389384835154),(577,508960090314432537),(578,14351864145614343323654),(580,14499438098204019736582),(582,14315123789751604543522),(587,3449143),(589,3514655),(590,3547451),(594,1582191371073917348503010435743750),(600,3514649),(601,3547417),(603,3383583),(607,1376380),(609,1058459725644046478),(615,15089733922307694616582),(622,3547439),(623,1540281106246066198),(624,3187015),(629,3547447),(637,13872496542762679066649),(638,1035908187906162790),(639,3219787),(643,16107503728),(644,16644374645),(646,15704850538),(649,262473514573395310948597170186),(651,8389599324),(652,14942272563556993163270),(654,3514703),(657,544988887400448032),(660,3514711),(662,12322934001327489499150),(664,3514715),(669,3514721),(670,563003285842821152),(676,3449191),(677,3416427),(679,544997684231667760),(685,13577312604388663763017),(687,544997684231733304),(688,1288108661419540502),(690,12215189558),(693,3449203),(695,1288142746280001558),(697,92368641056783),(703,132506252443793),(708,508960090381549647),(709,132502963200105),(710,262466865186225991416331493382),(714,2039894),(717,896312544523829383),(722,68727262290027),(725,11275468816),(738,12987016787981905428497),(751,123709823770769),(753,1376314),(754,13825802318),(757,1376346),(763,1288072926284922897),(765,11342651537),(771,819708464468508697),(773,1892438),(774,1558296054712582203),(778,2176968032516785356826),(786,1053968768856514614),(798,183),(810,827016490278277024780626026510),(812,1558295504688332826),(826,1117010365533331514),(830,765690008891220007),(846,12618036867212570648598),(853,1288055334098911249),(866,1288079525166710806),(868,123151745507355),(870,91282754871981364071415822),(871,15435874331),(873,123314123386405015691821122),(876,8486511180284925698087),(878,100065759412247),(879,16107044891),(884,9150269686871960772624),(887,1753174),(889,123707407589521),(891,8634085150470546735193),(892,1013423728900579470),(893,1288082823433101326),(894,1085491219751624864),(896,1085491219751575712),(900,96768767614991),(906,3449175),(909,936862535235526801),(911,3416445),(915,235299448217626),(917,968388282987126926),(920,13872514559909296537625),(922,13208413754460270542886),(924,13825064987),(925,247607957310063223079140941863),(926,1080917242319331386),(927,1008902535140999201),(929,16108069073),(932,1035927975893524519),(933,113252851998735),(936,123709555318944),(938,1932087675817869326),(939,3416435),(943,1085491220020134095),(944,1396148323836420118),(946,12766061198457352970266),(947,1884387),(952,16710811702),(954,11879456880),(955,12765709902292852490266),(959,131957167767722),(963,113259361722383),(966,12349341745),(968,819750799357165583),(975,136901010129049),(978,12987052816778052313120),(979,13356005721448725102666),(982,262466865186225991416331452422),(991,111225787599529900205940815),(996,11585037213481465954351),(997,1540279456911474743),(998,83572548124705),(999,1612347497450889254),(1001,1062978719843991756),(1004,1288072926284955665),(1007,16174743697),(1010,8154433759264942268552),(1021,1035929631335964806),(1036,65289927187896921448718471),(1038,1414189110826254383),(1060,117659959230487),(1063,15436415078),(1064,1425454),(1065,9150620988537844391975),(1066,132506722099345),(1075,123315045737123898500644930),(1077,14351864157160289263626),(1078,14351864159359312551942),(1080,1013428677307007121),(1090,767614100285683728870908674075),(1103,166029410197518),(1105,128649974784093),(1113,113253590360079),(1118,16643981339),(1119,16711491729),(1124,1015835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209417,get4 s2209417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x122217ec1d70909 0x75c28c430183ae 0xc260eb83d2860f 0x58a189c1d7099d) (w 0x75c433416383ae 0x98e0eb82628637 0x6ba190c1d710d5 0x75c43641af83ae)) (q (w 0x9e60eb82788647 0x362199c1d70e75 0x75c04240d983ae 0xcfe0eb86d2810b) (w 0xe1a1a1c1d70949 0x75c137434583ae 0xd1e0eb838e84df 0x78a09ec1d70279))) (q (q (w 0x75c04c41e383ae 0x6360eb818c8133 0x15920acc1d702b1 0x2400541d78c7a) (w 0x2e16882ce8013 0x1e442d7836d0b41 0x18c24d80ed0d56 0xbf416f42cf90a2)) (q (w 0x57e0e6815f0366 0x6dc031843306ed 0xb460ef809f06f6 0x6c11a8275011d) (w 0xe8412281a30072 0x7ec29a80f70df6 0x14a404f830b0936 0xc44345424580c6)))) (q (q (q (w 0x7c401f81f28617 0x4c1ae80848693 0x2ec0a8814f047a 0x13a4258853b017a) (w 0xd440e682a50072 0x562042c09b01ee 0x5440a7801301aa 0x14ec05e80eb0df6)) (q (w 0x26c07b84b10936 0xd7421981c08027 0x12b417e820b01aa 0x21c17b80930956) (w 0x2f405d823f002a 0x57a00ac1bb01ee 0x35400c835d0476 0x3ac37d8151029e))) (q (q (w 0x12bc25984b70a7e 0x13ec0b681cf002a 0x214009857b09d2 0x4e19780f70136) (w 0x5633481df0b85 0xe72042c1310b55 0xc6412a4087827a 0xb7408580b9063a)) (q (w 0x14a424d821f04a2 0x61a049c0630a62 0x18f40ca86f30ff6 0x87c3aa80628173) (w 0x1e9419081e28177 0x1aa424d853b03b6 0x99205ec35f0c02 0x1474151828f04e2))))) (q (q (q (q (w 0xbf40f1413d80c6 0xa34147801b046e 0x53e0ed80d1069a 0x54616f83270345) (w 0xc8412e832705bd 0x566031849b03b6 0xca0afc1d50725 0xe320b6c63d031a)) (q (w 0x175c06b81b106be 0xcc22785d50b7e 0x3de07b85c70c7a 0x1ba20b8c1710b91) (w 0x77c2af418d889e 0x5540ad81ae8377 0x80c24e81f305b6 0x7061c985a0835f))) (q (q (w 0x7020f9c54f0b59 0xcc07a809b031a 0x2fc07b81710c7a 0xe4c0ea8120831b) (w 0x3cc0c6809b0c82 0x3dc0b8863d0066 0x18f40d8837c8243 0x113436c8390831b)) (q (w 0x484428818d0362 0xcc07b81710136 0x2fc07b86410c7a 0x1b3428b8852831b) (w 0x113c26e87430fa6 0xaa438082010406 0xdac13f84530ece 0x18f407983590502)))) (q (q (q (w 0x3dc0b8807f0f0e 0x484428818d0532 0x806180850e8383 0xf3c094822b0082) (w 0x234148828f0abe 0x168c2d881cd039e 0x3d404d83410b32 0x18c28e81df061a)) (q (w 0x1e1c181820309d6 0xc5c19b82a1006a 0x7041ca83970266 0x21440c6829900fe) (w 0x3cc07b81710242 0x13f201ac63d0066 0x73c03681170cfa 0xc5404b80af0012))) (q (q (w 0x80c01481d509d6 0x90412680c50fca 0x1fc0cd828108a6 0xa619c83950732) (w 0x3cc01a863d0066 0x2dc4598340811b 0xd407d808c816f 0x3161908340811b)) (q (w 0x1dd43bf85a50a19 0xe4a07bc26d0342 0x2144095861501c2 0x3dc0ff80b103aa) (w 0x12fc2f185090362 0x213c31e803301e6 0x114c22783a30bf6 0xc8c06240e1806a)))))) (q (q (q (q (q (w 0x5540938129091a 0x13740be817f02b6 0x3e42d740c58406 0x84c018800681ef) (w 0x1cfc0fe4031815e 0x24007411781e6 0x2340708035015a 0x2b60f382b28013)) (q (w 0x23407081170069 0x38401a80ad0012 0xd40798031011a 0x4860f38296822f) (w 0x360798035001a 0x6bc02a80a50681 0x1682093c6410b52 0x9a409380f905ce))) (q (q (w 0x37c06681fb0ae2 0xcf406e821d0096 0x22409b80c7062e 0xcc006800f048e) (w 0x2408b88510c7a 0xd404680e10062 0x2b4061400d81e6 0xc4004800d0097)) (q (w 0x234070803501e6 0xaec0908036801b 0x234070803501e6 0x384004804b001a) (w 0xc40798035011a 0x3a006c03501e6 0x16d2003c007048e 0x22018c69b01f2)))) (q (q (q (w 0x91a004c035015e 0x25400781ff0292 0x32404680e1001a 0x2601a80f30012) (w 0x3cc0048819000d 0x38401a800d012a 0x111c0df4009811a 0x8340ec81a7001f)) (q (w 0x17b43478641018a 0x3404a8006806f 0x1e01a808d01c2 0xde2d48055006d) (w 0x39c07181350b41 0x764007404b81f2 0x8342d080c50666 0x13740be810f02fe))) (q (q (w 0xdc02580f90406 0x62c0fd857104d2 0x21440ff8317043a 0x18f401980f30262) (w 0x234070844f0122 0x1c00680350012 0x23407080ac800f 0x3840188035000e)) (q (w 0xe140c04007811a 0x5ea004c30902f6 0x2415782f508d6 0x15742b881dd02ea) (w 0x8440fd830d0e3e 0x17ec2864009863e 0x27c0788686801b 0x1bdc002863d0c62))))) (q (q (q (q (w 0x342e88381000e 0x79c286400d81ee 0x17ec06081d2801f 0x3c0ff818b0a1a) (w 0x1922007c6b701fa 0x18c4229800f0362 0x9aa007c44f0c7a 0x228c14a40318f1a)) (q (w 0x3434382dd0c92 0x18c400786770152 0x5a40e8400d8c7a 0x80c03784eb009a) (w 0x17d412281f4801f 0x19dc2e886310d3e 0x3422786f70c7a 0x4c34340358702))) (q (q (w 0x18c40ef869f0bea 0x174401a86b70c7a 0x344127400d801a 0x6400d82588027) (w 0xfc020833a806b 0xc9404e830a806f 0x137c398868c8097 0xfda044c52b0afa)) (q (w 0x9d40f0408d868e 0x14a411a801b0072 0x694127806f0346 0x1a04171867f00c6) (w 0x78a048c0f10bd2 0xdd411a806b09c2 0x18c0d182570a52 0x4bc16984cc80d7)))) (q (q (q (w 0x276364867e812b 0xb2432c858d01d9 0x27e03185310936 0xc0402e80d30681) (w 0x7440ee812f0996 0x80c27581b10ec2 0x2be2fb85a0815b 0xcfc05180a705a9)) (q (w 0x1ae03582050592 0xdfa053c2af04ad 0x187c1ff806b0232 0x44403185310c52) (w 0x1ae16e82110eae 0x2a41d082050139 0x1d5c16c811100d6 0xb7403182110936))) (q (q (w 0xf14004406b81ca 0x1a1402186468013 0x99414483548087 0x187c3d281588183) (w 0x14ec19686430c9a 0x2f431b40c380c6 0x93c060822f06be 0x2f6031849b01da)) (q (w 0x112060c0c30c81 0x8841ba40c388a6 0x48c2a182cb05a6 0x1cc03b810b00fa) (w 0x14a4298843f0226 0x80c031864f057a 0x190c2f0863b0c9a 0x2a4305407385ba))))))) (q (q (q (q (q (q (w 0xa8c1b3819c80ef 0x192c153852280fb 0x31631d864d0c82 0x1e9417d83270689) (w 0x29407740c780fa 0x3360f781d08193 0x10d42198207003d 0x18341ab823306b6)) (q (w 0x7ec2b8803d0076 0x8342a480630a62 0x128c27f8260803f 0xee1a180650116) (w 0xa4c05182710b19 0xb5a01ec0170662 0x8542ae83270656 0xa9c32181fb018a))) (q (q (w 0x2f2032c64b0c76 0x2f6031853101ae 0x316153814f058d 0x32e155872b0195) (w 0x346104827505ad 0x87c05d834f061d 0x37639e863a8177 0xbf2030c0610191)) (q (w 0x9dc111808b03b6 0x84132825b0936 0x374324806304ae 0x190c2f086470c76) (w 0x1d840ea86f28043 0x326106849703ca 0x18fc2d081f700e9 0x1ce442885f70192)))) (q (q (q (w 0x1bbc05483a10ade 0x74031849b08a6 0x2fc0f240dd8c7a 0x4e4086809481bf) (w 0x169c45f85ea812b 0x6405640e18d8a 0x22f439c80cf0bd2 0x93c188856f03a2)) (q (w 0x125c031849b00de 0xed403b81b1041a 0x78c0a84019889a 0x76c060801305fa) (w 0x18ec3d2832d00c2 0x178432686410c7e 0x126c22680190c86 0x18f40fd80630a6a))) (q (q (w 0x2f4314401981ba 0x18f430f86230c4e 0x37400c844d00c3 0x17e40bc85b68033) (w 0x165c07e8084815b 0x33c04a81d0810b 0x16fc04ac1b10ec2 0xa2c18b801b05a2)) (q (w 0x14a408280ff01b6 0xe4106849700c6 0xc7c04840bd917a 0x246377824f013a) (w 0x158414582190df1 0x1bbc04880bd01fe 0x14a402688bd08a6 0x18c037824f0936))))) (q (q (q (q (w 0x113403b8019076a 0x189c00e806a80ef 0x114c14383b50c7a 0x19a200cc0770032) (w 0x41408d406b8386 0x22203bc2bf0336 0xc940ef876109d6 0x22605480ff0b8e)) (q (w 0x3c2048c68b0cfe 0x5b205ec63f0186 0x125c060c3a7021a 0xcc0038005041a) (w 0x2f4061c63d0032 0x1431e80330152 0x36a06ec019000e 0x39631f80f1062e))) (q (q (w 0x2a407980dd0186 0x1c002863d0066 0x37622688510032 0x7fc0c981950565) (w 0x3be0ea80e781e6 0xcc05481b1036e 0x3de00380050c7a 0x2f4077c0ef0ec1)) (q (w 0xcc054820d092e 0x6400380050c7a 0xacc0ca80b0817b 0x372085c0f30262) (w 0x7e405840bd817a 0x6405e80e703d2 0x3fc3e640bd81ba 0x75406b86f3021f)))) (q (q (q (w 0x374054876105ce 0x141068497017a 0x18f400c8033000e 0xcc05480f301ca) (w 0x6400380050c7a 0xb0415b40bd817a 0x16fa034c0690bbe 0x3762d080f501fe)) (q (w 0x8843e58271011d 0x14a40fa85890436 0x112047c04100c6 0x14b404780e5889a) (w 0x190405b80630a3a 0x178431d864b1166 0xcc05480c30c86 0x6400380050c7a))) (q (q (w 0x10fc046408f817a 0x190432680450c9e 0x3dc2f0863b0c96 0x18f400c8033000e) (w 0x1d842f14045817a 0x125c07381d503d2 0xcc0548045041a 0x6400380050c7a)) (q (w 0x18fa022c08f10a2 0x1c00283b500e6 0x30c05e864b0032 0x91c0364073889a) (w 0x64c0f881530312 0x1bcc0ff81250022 0x34c0ea83a7012a 0xb9c0db8497093a)))))) (q (q (q (q (q (w 0x2a4079820d0406 0x6c44288007000a 0x641da863d0066 0x460398045017a) (w 0x16fc036c1310bc5 0x1d2046c0f301ea 0x1bcc0ea8103062e 0x2144008808d0b42)) (q (w 0xcc054804500e6 0x6400380050c7a 0xb4c2a2814c8023 0x7c4067831302aa) (w 0x6c4173881d0692 0x80c24e820d0ad6 0x2144022c129021a 0x125c0ea83a701ce))) (q (q (w 0x14054820d036e 0x18f401981b1000e 0x18fa039c3b50032 0x18f401980a901e2) (w 0x1c03980e5000a 0x1140db40738032 0x125c1d381b10152 0xcc0038005041a)) (q (w 0x65c0c140458c7a 0xe9c092804510a2 0x8341018497093a 0xcc0d88007000a) (w 0x35c09f40458c7a 0xc5c0d08359021e 0xafc37e839b072e 0x1c00280a901e6)))) (q (q (q (w 0x112047c63d0066 0x1160088019076a 0xc5c38082810729 0xcc05480f301e2) (w 0x44039863f0c7a 0x640038005008a 0x3740d0839a8023 0x63c04e401981e6)) (q (w 0x6e40e8404581ae 0x80c24e820d092e 0x2562fd85e280e7 0x1a5205bc31710e1) (w 0x304019400d801a 0x2f631e8007000a 0x30631e83ff0715 0x1f24061c7491109))) (q (q (w 0x127406081b106da 0x834101849709ba 0x340ae80110c7a 0x166c0a040c190a2) (w 0x1e7c31a40e5853e 0x65408083c50b7a 0x15c3df807d0132 0x94c0728623036a)) (q (w 0x83c3d3815302c2 0x304012800d0c4a 0x18cc2ee862b0c5e 0x7ec2ae85350c7a) (w 0x13400882110a96 0xc440418637002e 0xb9203ec63d0c4e 0x20e21e843905de))))) (q (q (q (q (w 0x7ec2c1831b04cd 0x1cd445e40998d02 0x1bc028801b01c2 0x26418980a5025a) (w 0x23242f483fd0ab6 0x3406b86cf0dbe 0x7ec2ae80c1004a 0x8342a480630936)) (q (w 0x1f4173801100fa 0x3f4098884e804b 0x1405480ee80a3 0x30431e8033000e) (w 0x96012820d092e 0x1d9c01282490efd 0x6c40088203093a 0x1cd203ec63d07fe))) (q (q (w 0x294096806f0036 0x99200dc20d0a92 0x9e204cc2ad01a2 0x5ec1ad832b0322) (w 0xdbc2e28047033e 0xa1c00f803b0562 0x113c31a8061078a 0x7ec2ae85350dde)) (q (w 0x1774315862f002e 0xb9c31486270592 0x93c031849b01da 0x18f41f281730022) (w 0x28c049809e803f 0x18a43198627003e 0xb9c317862b0bba 0x93c24d80ed002e)))) (q (q (q (w 0xf94008863d00c6 0xc200fc07d004a 0x3a436e81d5020e 0x1ec0e881cb0b4e) (w 0x35c36786df0e92 0x83424b88510c7a 0xb9c018c1b10022 0xcac053403b803e)) (q (w 0x144c04582d480c3 0x113c31a806105f6 0xf437780cb05d2 0x16c26186270592) (w 0x188c2cf804d00be 0xac355824f01da 0x18c24d853107fe 0x1774315885107ca))) (q (q (w 0xec314863d0c66 0x7e00f80250c7a 0x9642881ad0179 0xee09580cd05f1) (w 0xb9c03981950089 0x2a40d880bd10a2 0x83424b8033000a 0x7e31e801f000e)) (q (w 0x1201ec1450309 0x173a004c0070012 0x1484041839f02f2 0x29404d80ad0626) (w 0x6c400884150152 0x742022c0cf01ae 0x15ac022800f07ce 0x6c40cb820d092e)))))))) (q (q (q (q (q (q (q (w 0x11600f800d001f 0x3b402682830309 0x6c402287270936 0xffa022c01f032e) (w 0xc14114407d8c7a 0x95c17482730472 0xe7419d82590f9e 0x54c09282a1042e)) (q (w 0x15c0c281870652 0x3b43ec804d002e 0x126c2a4807d049e 0x18942cf8063041a) (w 0x18f4022862f0c56 0x7c0cb800d0022 0x1160bc86dc802f 0x3b402682830331))) (q (q (w 0x6c400787270936 0x1f7c0a181d6801f 0x22e2c5839c80af 0x7c00b800f00ad) (w 0x35c061400f801a 0x57431e836d0362 0x80c26e820d092e 0x188a00bc8510022)) (q (w 0x1f401582cf0046 0x21440ae839d07f6 0x18f400880170c5e 0x3600f800d001e) (w 0x35c00f863d0089 0x1bc38481d0801f 0x6c4007820d092e 0x3e173801f032e)))) (q (q (q (w 0xc0c3b8401780fa 0x181c0bc85bc8047 0x18d431b835f058a 0x7c313863d0046) (w 0x2122007c63d001e 0x3c127863d02f2 0x68a007c017003e 0xd8417282eb05da)) (q (w 0x55409d811f037a 0x4ac17c826b0396 0x148404183a50246 0x227c18982d30a8a) (w 0x35c0d880a501d2 0x15ac24b80cf01a6 0x5e10184dd041a 0x8e428874903a1))) (q (q (w 0x125c01180a9002d 0x21441f280d7041a 0x3400782e70362 0xa6a006c63d0022) (w 0x13416186270eca 0x1aac07686230b3e 0x126c29883ff0056 0x3442880630c6e)) (q (w 0x3600f863d001e 0xb9c314400f813a 0x36007800d0c7a 0x14054819700e5) (w 0x9431e8033000e 0x3e31e80330362 0x2c2006c01f001a 0x5e0cb80e70286))))) (q (q (q (q (w 0x294320802101b1 0x109c01b861f0142 0x89a00fc5e10c92 0x191c1d487cf0472) (w 0x58c19d40238c92 0x20c0b7834f023a 0x8c0e48439087a 0x147c287801f050e)) (q (w 0x29405080010602 0x191c2f086430152 0x8342b585490c3e 0x63248427006e) (w 0x3432080210c7d 0xcac224401f8022 0xdbc1a5835b03c6 0xd0c17e80470b8a))) (q (q (w 0x18fc18380130ada 0x1bc01a801f050e 0x190c21380370002 0x192432086470bc2) (w 0x8342b581fb0a6a 0x3432580110c7a 0x113c326400182e6 0x192432383b9003f)) (q (w 0x49412581868043 0x8342a480210047 0x187c1d086ef0c96 0x126c00080ed009a) (w 0x4431e800d00c6 0x28410082268003 0x21a010c0a9014a 0x6a40ab4025841e)))) (q (q (q (w 0x1bc0e8805f0366 0x165201ac20d092e 0x193401280350152 0xf041d483b90792) (w 0x152432485e10c86 0x18f430f812b041a 0x442880110c8e 0x55a000c00d0c96)) (q (w 0x6cc0d48025044a 0xf040e883a90792 0x191c2f086430256 0x152424b86490c3e) (w 0x243274025841a 0x94428802f0c9a 0x3e40f580a90b42 0x192c0008007000a))) (q (q (w 0x18f430f86470bc2 0x6008800d0c82 0x215401080d5059d 0x18f430f85e1050e) (w 0x9bc1c183c68013 0x2431d88b304ba 0x192432085e10c86 0x5cc00080630a3a)) (q (w 0x4ac1d482390786 0x15241e086470c3e 0x34008863d041a 0x8401b82ce8013) (w 0x19242f0828710aa 0x8e41e18173084e 0x191c30f812b0752 0x18f410685490782)))))) (q (q (q (q (q (w 0xdc06c40258022 0x24012863b0056 0x109c00086490bc2 0x187c05080a50022) (w 0x2142004c63d001a 0x26c2df800902f2 0x34000863d0c3e 0xf0c42a85a08013)) (q (w 0x18f41e088b300aa 0x22c3e740258022 0x61c0c2812502a6 0x1340128851032e) (w 0x1924323800900de 0x44006820d0a92 0x4ac11640098002 0x2a42d088510342))) (q (q (w 0x1c00280f9002e 0x125c000800901e6 0x187c0088647041a 0x600686410c7a) (w 0xfc0b582d302c9 0x29407482f904d6 0x18416f40098142 0xba422782c90c9a)) (q (w 0x130c19080cb0c7e 0x3b4026805b1166 0x190c03d85a10012 0xf9432086470bc2) (w 0x18c24d864b0002 0x187c05486ef0022 0x1cd200bc00d0c7a 0x8342a480610042)))) (q (q (q (w 0x9606a863e8043 0xa1c227864d0042 0x4432086470bc2 0x187c05486ef0c96) (w 0x98a01ac00d0c7a 0x314178804105aa 0xf34163852d027a 0x190c07480350c76)) (q (w 0xf9432086470bc2 0x7ec29a864b0002 0x44031851d0936 0x3430f80a1014a) (w 0x2542d040358c7a 0x113c3268021009e 0x190432385e1050e 0x16fc05486ef0c96))) (q (q (w 0xd4076861f0136 0x18f400680630936 0x31c03240218022 0x168416a802f0c9a) (w 0x8431d807100ba 0x1784321803501da 0x41f286410c8e 0x18c24d81fb0a6a)) (q (w 0x16fc05080a50022 0x3431e861f0136 0x262010c01710a2 0x168201ac1fb0aba) (w 0x1340278187032a 0xb7c190802501da 0x157c179843f006a 0x113c32682e100c2))))) (q (q (q (q (w 0x190432385e10c86 0x7ec2b8864b07ca 0x1bbc00880630936 0x400b88510152) (w 0x187c01081c7024a 0x8a00bc63d001a 0x6c3264021809a 0xdbc2d08343005e)) (q (w 0x190432385e10c9e 0x18fc00981730a6a 0x1bc1278039050e 0x187c008864b03f6) (w 0x4e00b863d001a 0x6e0ef801f0ddd 0x73c00985bf050a 0x125c320861f0042))) (q (q (w 0x34037863f041a 0x6a009c0170c7a 0x73c04a85bf0906 0x4c428812b0296) (w 0x190430f86470c7e 0x5c10684970c96 0x4e008863d001a 0x18ec1e680c50c7d)) (q (w 0x190c00b824f0026 0x14d432586410bc2 0x18c28e849b03f6 0x2540f54013801a) (w 0x190400980f90b42 0x16fc0bc8013801a 0x3431e861f0136 0x1ddc02d87ac802f)))) (q (q (q (w 0x18fc32780ed0592 0xa1c00b88510012 0xf9432086470bc2 0x18c298849b0002) (w 0x187c05080a50022 0xaa00dc63d001a 0x5c004c8510012 0x191c2f0801b0c76)) (q (w 0x18f4006861f0022 0x193a000c00107ca 0xca431f82a10a7a 0x1bc02681970c82) (w 0x4c000863d001a 0x17dc3ef85a0802f 0x73c0ea80170c76 0x187c0cb8187024a))) (q (q (w 0x125c031849b0026 0x4037804d041a 0xa7200bc63d001a 0x215416183c30776) (w 0x4ac45980550b42 0x1bc026801710a2 0x191c10685490002 0x18f4006861f0022)) (q (w 0x125c11640018026 0x21440d0812b041a 0x7ac08580a90b42 0x3cc003800501f2) (w 0x4432380130002 0x34320863d0c3e 0x3611880808003 0x187c00080ff0059))))))) (q (q (q (q (q (q (w 0x6ec2df40138c7a 0x1fc07f864d0cea 0x187c323800100f2 0x1b200bc0110c7a) (w 0x18f430f802d0756 0x17841f280090002 0x18f430f80110c8e 0x65403380b08013)) (q (w 0x13442885a10172 0x2403780590bee 0x18c24d80170c76 0x5e32580110002) (w 0xae408a800d0629 0xce41cc83950212 0xb41d586ef00d2 0x7404b80010152))) (q (q (w 0x2006c63d0002 0xc44048401b80fe 0x1bbc03c80010702 0x3400b80010036) (w 0x3631e800d04be 0x113c2d881f30b65 0x1aac07681770542 0x1bbc19c839910e2)) (q (w 0xb41d580310466 0x5c00081b10152 0x34031849b10a2 0x18f400e401f8022) (w 0xc400f824e8043 0x5c000800d0042 0x171c02581ba801b 0xc4436f86cf117a)))) (q (q (q (w 0x1d44209401f849e 0x1bbc1d5802d0672 0x443b380010152 0x431e801d001a) (w 0xffc06480308047 0x8c000863d049e 0x90a006c017001a 0x1994334801500d6)) (q (w 0x6ac46440158cce 0x187c00080790c9a 0x1d7a00bc63f0c7a 0x19341ac871500a6) (w 0x3ac1ea82ff0976 0x6c37782dd002e 0x18f405581670b7e 0x1d9c0068001057e))) (q (q (w 0x4e31f80130022 0xafc0b3802d0041 0x1bba00bc001001a 0x1e400d868b0112) (w 0x431e80d707fe 0x6c00b824e8037 0x443b380ab0026 0x2fc3774013801a)) (q (w 0x14a42fb869d0b42 0x18fc03180090936 0x4400086470c76 0x66c01640098026) (w 0x34009800101be 0x1d2c428400d8012 0x2a4064824f00de 0x4c000800d0dde))))) (q (q (q (q (w 0x18f4000801d0012 0x37405b80f08013 0x1c00280f30c7e 0xc4034810e801b) (w 0x2a400680f301ae 0x18f40198007000a 0x3417380010012 0x1c00280a90002)) (q (w 0x3631e80090066 0x191c31f869d0c75 0x35c32a87388027 0x214417386f301c6) (w 0x4c3b080bd03aa 0x80c28e852909d6 0x44000800d00c6 0xcc00380050152))) (q (q (w 0x62006c63d0012 0x5e0048001011e 0x5c00783bd0025 0x140548011001a) (w 0x18f40048033000e 0x3604685a08013 0x5418b83350085 0x126c05480fb00ea)) (q (w 0xad40fd857100c6 0x18ec01385a0801f 0x6ec32640138c8e 0x56323864b0b7e) (w 0xb0438d80bd10a1 0x1240018140802f 0x73a001c63d04f6 0x214402a827d0dd2)))) (q (q (q (w 0x35c1a0804d0006 0x5400f8017021e 0x80c0fa84eb0432 0x1fc01683170dde) (w 0x41403c80ff01b6 0x44000863d003a 0x7c00a40038012 0x1d43778849062e)) (q (w 0x41405f80fb056a 0x44000863d003a 0x2a401486ee802f 0x41431e801d005a) (w 0x2bc39c40198002 0x5c00c80eb03ca 0x5e031849b0006 0x214400a815f0de5))) (q (q (w 0xad403a800f062e 0x44082800301f6 0x5c00380050152 0x3e000863d003a) (w 0x192c006801310a1 0x4e00380050022 0x141c2f285730389 0x2d4098808500a2)) (q (w 0x1e1c01d86ce802b 0x80c27588510166 0x1f3406b82e68033 0x3c0098019002a) (w 0x5c00380050152 0x431e801d020a 0x7b2001c0030022 0x6842bf81ff028e)))))) (q (q (w 0x2c0cd863d059a 0x1fc03b400f820a 0xde2005c1050016 0x4e1c4806f03ca) (w 0x38c36780bb0e71 0x32002c007000a 0x1e1c4288197007a 0x1f340028341009a)) (q (w 0x2c03185290026 0x740cd802d001e 0x431e80090022 0x6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h78 h79 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2209417 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),Z2757,(R Z4015 u126 126)⟩,⟨Z404,(R u98 Z1942 98),(R u63 Z3270 63),(R Z4125 u109 109)⟩,⟨(R u96 (R u78 Z817 78) 96),(R u98 Z2161 98),Z3632,(R u96 (R u78 Z817 78) 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2435,Z3868,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z113,Z1764,(R Z2884 u55 55),Z4036⟩,⟨(R u15 Z524 15),Z2011,Z3349,Z4144⟩,⟨(R u82 Z909 82),Z2230,Z3706,(R u82 Z909 82)⟩,⟨(R u96 Z1228 96),Z2511,(R Z3902 u93 93),(R u96 Z1228 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1826 98),(R u57 Z2968 57),(R Z4056 u93 93)⟩,⟨Z599,Z2046,Z3467,Z599⟩,⟨(R u82 Z997 82),Z2262,Z3765,(R u82 Z997 82)⟩,⟨Z1341,(R Z2643 u119 119),Z3926,Z1341⟩⟩,⟨⟨(R u15 Z318 15),Z1875,(R Z3094 u59 59),Z4105⟩,⟨(R u15 Z725 15),(R u57 Z2080 57),Z3566,(R u15 Z725 15)⟩,⟨Z1043,Z2335,Z3828,Z1043⟩,⟨(R Z1415 u32 32),Z2696,(R Z3985 u93 93),(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1719 34),Z2768,Z4022⟩,⟨(R u1 Z417 1),Z1962,Z3319,(R Z4129 u109 109)⟩,⟨(R u96 Z822 96),(R Z2191 u59 59),Z3639,(R u96 Z822 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2458,Z3880,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),Z1769,(R (R Z2906 u119 119) u128 128),Z4041⟩,⟨(R u15 Z531 15),Z2020,Z3395,(R Z4151 u126 126)⟩,⟨Z934,Z2236,Z3722,Z934⟩,⟨(R u57 Z1239 57),(R u34 (R u18 Z2560 18) 34),Z3909,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),Z2991,(R Z4060 u93 93)⟩,⟨Z616,Z2054,Z3496,Z616⟩,⟨(R u82 Z1008 82),Z2273,Z3787,(R u82 Z1008 82)⟩,⟨Z1355,Z2654,Z3931,Z1355⟩⟩,⟨⟨Z336,(R (R Z1900 u97 97) u109 109),Z3188,Z4112⟩,⟨(R u15 Z735 15),Z2117,Z3578,(R u15 Z735 15)⟩,⟨(R (R Z1074 u86 86) u93 93),(R u78 Z2368 78),Z3835,(R (R Z1074 u86 86) u93 93)⟩,⟨(R u96 Z1438 96),(R (R Z2721 u55 55) u61 61),(R Z3997 u109 109),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1737 98),(R (R Z2804 u86 86) u126 126),Z4026⟩,⟨Z459,(R Z1983 u55 55),Z3327,Z4134⟩,⟨(R u18 (R u1 Z838 1) 18),(R u123 Z2204 123),Z3651,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1198,Z2474,Z3884,Z1198⟩⟩,⟨⟨Z175,Z1790,(R Z2911 u128 128),Z4045⟩,⟨(R Z559 u79 79),Z2031,Z3437,Z4156⟩,⟨Z948,Z2250,Z3739,Z948⟩,⟨(R u57 Z1248 57),(R u98 (R u82 Z2586 82) 98),Z3914,(R u57 Z1248 57)⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1840 98),(R u127 (R u123 Z3051 123) 127),Z4081⟩,⟨(R u15 Z631 15),Z2059,Z3524,(R u15 Z631 15)⟩,⟨Z1021,(R Z2297 u61 61),Z3803,Z1021⟩,⟨(R (R Z1367 u31 31) u59 59),Z2665,Z3935,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z377,(R u34 Z1910 34),(R (R Z3200 u30 30) u61 61),Z4116⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z2128 34),Z3589,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1089 18),(R u63 Z2390 63),Z3858,(R u18 Z1089 18)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z2736,Z4002,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1746,Z2872,Z4030⟩,⟨(R u15 Z513 15),(R (R Z2005 u111 111) u119 119),Z3335,Z4139⟩,⟨(R u82 (R u65 Z864 65) 82),Z2224,Z3682,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1218,(R (R Z2486 u111 111) u128 128),Z3898,Z1218⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1802 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4051 u93 93)⟩,⟨Z573,Z2042,Z3462,(R Z4161 u126 126)⟩,⟨(R u18 Z972 18),Z2256,Z3760,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R (R Z2616 u55 55) u59 59),Z3921,(R u18 Z1290 18)⟩⟩,⟨⟨Z310,Z1860,Z3071,Z4095⟩,⟨(R Z643 u14 14),(R u57 Z2070 57),Z3540,(R Z643 u14 14)⟩,⟨Z1032,Z2329,Z3817,Z1032⟩,⟨Z1398,Z2690,Z3981,Z1398⟩⟩,⟨⟨Z389,(R u34 Z1922 34),(R u63 Z3265 63),Z4120⟩,⟨(R u15 Z786 15),(R u98 Z2145 98),Z3595,(R u15 Z786 15)⟩,⟨Z1141,(R u63 (R u15 Z2398 15) 63),Z3862,Z1141⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z2752 u119 119) u125 125),Z4009,(R u96 (R u94 Z1643 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),Z2761,(R Z4016 u126 126)⟩,⟨Z405,(R u98 Z1943 98),(R u63 Z3272 63),(R Z4126 u109 109)⟩,⟨(R u78 Z818 78),Z2170,Z3633,(R u78 Z818 78)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2446,Z3873,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z116 65),Z1765,Z2897,Z4038⟩,⟨(R u15 Z525 15),Z2013,Z3384,Z4146⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2231,Z3716,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨(R Z1231 u86 86),(R (R Z2538 u97 97) u121 121),Z3906,(R Z1231 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1827 98),(R u57 Z2969 57),(R Z4057 u93 93)⟩,⟨Z612,Z2047,Z3488,Z612⟩,⟨(R u82 Z998 82),Z2266,Z3773,(R u82 Z998 82)⟩,⟨Z1343,Z2647,Z3928,Z1343⟩⟩,⟨⟨(R u15 Z320 15),Z1877,(R Z3096 u59 59),Z4107⟩,⟨(R u15 Z726 15),(R u57 Z2083 57),Z3574,(R u15 Z726 15)⟩,⟨Z1044,Z2337,Z3829,Z1044⟩,⟨(R u96 Z1425 96),Z2697,(R Z3986 u93 93),(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),Z2778,Z4023⟩,⟨(R u1 Z421 1),Z1971,Z3321,(R Z4131 u109 109)⟩,⟨(R u96 Z823 96),(R Z2193 u59 59),Z3641,(R u96 Z823 96)⟩,⟨Z1182,Z2459,Z3881,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1770,(R (R Z2907 u119 119) u128 128),Z4042⟩,⟨Z532,Z2021,Z3412,(R Z4152 u126 126)⟩,⟨Z935,Z2240,Z3724,Z935⟩,⟨(R u57 Z1242 57),(R u34 (R u18 Z2561 18) 34),Z3911,(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z282 78),(R u98 Z1837 98),(R (R (R Z3016 u90 90) u121 121) u126 126),(R Z4061 u93 93)⟩,⟨Z617,Z2055,Z3500,Z617⟩,⟨(R u82 Z1009 82),Z2283,Z3789,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2655,Z3932,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1903 u97 97) u109 109),Z3194,(R Z4113 u126 126)⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z2119 34),Z3579,(R (R u15 Z747 15) u31 31)⟩,⟨(R u18 Z1077 18),(R u78 Z2370 78),Z3837,(R u18 Z1077 18)⟩,⟨(R u96 Z1439 96),(R (R Z2722 u55 55) u61 61),(R Z3998 u109 109),(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u98 Z1739 98),(R (R Z2805 u86 86) u126 126),Z4027⟩,⟨(R (R Z484 u2 2) u14 14),(R Z1984 u55 55),Z3328,Z4135⟩,⟨(R u18 (R u1 Z840 1) 18),(R u123 Z2206 123),Z3661,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1213 96),(R (R Z2482 u111 111) u128 128),Z3885,(R u96 Z1213 96)⟩⟩,⟨⟨Z184,(R Z1796 u97 97),(R u57 Z2922 57),Z4046⟩,⟨(R Z564 u79 79),Z2039,Z3439,(R Z4157 u126 126)⟩,⟨Z949,Z2253,Z3756,Z949⟩,⟨(R u57 Z1251 57),(R u98 (R u82 Z2587 82) 98),Z3916,(R u57 Z1251 57)⟩⟩,⟨⟨Z306,Z1852,(R u127 (R u123 Z3061 123) 127),Z4085⟩,⟨(R u15 Z632 15),Z2060,Z3536,(R u15 Z632 15)⟩,⟨Z1023,(R Z2299 u61 61),Z3806,Z1023⟩,⟨(R Z1388 u95 95),Z2678,Z3936,(R Z1388 u95 95)⟩⟩,⟨⟨Z378,(R u34 Z1911 34),(R (R Z3201 u30 30) u61 61),Z4117⟩,⟨Z777,(R u34 Z2131 34),Z3591,Z777⟩,⟨Z1129,(R u63 (R u15 Z2392 15) 63),Z3859,Z1129⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4006,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1751,(R Z2880 u55 55),Z4032⟩,⟨(R u15 Z518 15),(R (R Z2008 u111 111) u119 119),Z3337,(R Z4140 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2226,Z3684,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1225 96),(R Z2487 u128 128),Z3899,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1811 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4053 u93 93)⟩,⟨Z588,Z2043,Z3463,Z4163⟩,⟨(R u18 Z981 18),Z2258,Z3762,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),(R (R Z2619 u55 55) u59 59),Z3922,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1866,Z3085,Z4099⟩,⟨(R u94 (R u78 Z714 78) 94),(R u57 Z2074 57),Z3542,(R u94 (R u78 Z714 78) 94)⟩,⟨Z1037,Z2330,Z3823,Z1037⟩,⟨Z1402,Z2691,Z3982,Z1402⟩⟩,⟨⟨Z395,(R u98 Z1932 98),(R u63 Z3266 63),Z4122⟩,⟨(R u78 Z814 78),(R u98 Z2148 98),Z3596,(R u78 Z814 78)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2399 63),Z3863,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z2753,Z4010,(R u96 (R u94 Z1644 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),Z2762,Z4017⟩,⟨(R u1 Z411 1),(R u98 Z1948 98),Z3317,(R Z4127 u109 109)⟩,⟨(R u96 (R u78 Z819 78) 96),Z2179,Z3635,(R u96 (R u78 Z819 78) 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2450,Z3874,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z125 65),Z1766,Z2898,Z4039⟩,⟨(R u15 Z529 15),Z2016,Z3385,Z4149⟩,⟨Z917,Z2233,Z3718,Z917⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),Z3907,Z1235⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),Z2977,(R Z4058 u93 93)⟩,⟨Z613,Z2051,Z3489,Z613⟩,⟨(R u82 Z1000 82),Z2267,Z3774,(R u82 Z1000 82)⟩,⟨Z1344,Z2652,Z3929,Z1344⟩⟩,⟨⟨Z323,Z1881,(R u123 Z3105 123),Z4108⟩,⟨(R u15 Z728 15),Z2086,Z3575,(R u15 Z728 15)⟩,⟨Z1048,Z2341,Z3830,Z1048⟩,⟨(R u96 Z1426 96),Z2700,Z3994,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1735 98),Z2779,(R Z4024 u109 109)⟩,⟨(R u1 Z423 1),(R Z1979 u55 55),Z3323,(R (R Z4132 u109 109) u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2195 u59 59),Z3642,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1185,Z2460,Z3882,Z1185⟩⟩,⟨⟨Z141,Z1777,(R (R Z2909 u119 119) u128 128),Z4043⟩,⟨Z542,Z2025,Z3417,Z4153⟩,⟨Z937,Z2241,Z3733,Z937⟩,⟨(R u57 Z1245 57),(R u98 (R u82 Z2577 82) 98),Z3912,(R u57 Z1245 57)⟩⟩,⟨⟨Z300,(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127),(R Z4063 u93 93)⟩,⟨Z618,Z2057,Z3505,Z618⟩,⟨(R u82 Z1010 82),Z2285,Z3792,(R u82 Z1010 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2656,Z3933,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z348 u79 79),Z1905,(R Z3198 u61 61),(R Z4114 u109 109)⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z2122 34),Z3581,(R (R u15 Z748 15) u31 31)⟩,⟨(R u18 Z1082 18),(R (R Z2376 u109 109) u126 126),Z3848,(R u18 Z1082 18)⟩,⟨(R Z1444 u90 90),(R (R Z2724 u55 55) u61 61),Z3999,(R Z1444 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z1740 98),Z2859,Z4028⟩,⟨(R u78 Z486 78),Z1985,Z3331,Z4136⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2218 u111 111),Z3663,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1216 96),(R (R Z2484 u111 111) u128 128),Z3886,(R u96 Z1216 96)⟩⟩,⟨⟨(R Z189 u66 66),(R u34 Z1800 34),(R u57 Z2932 57),Z4048⟩,⟨Z565,Z2040,Z3445,Z4158⟩,⟨Z967,Z2254,Z3758,Z967⟩,⟨Z1256,Z2594,(R Z3917 u126 126),Z1256⟩⟩,⟨⟨(R u15 Z308 15),Z1854,(R u127 (R u123 Z3062 123) 127),Z4088⟩,⟨(R u15 Z633 15),Z2063,Z3538,(R u15 Z633 15)⟩,⟨Z1025,(R Z2300 u61 61),Z3810,Z1025⟩,⟨Z1394,Z2679,Z3938,Z1394⟩⟩,⟨⟨Z382,(R u34 Z1916 34),(R u63 Z3235 63),Z4118⟩,⟨(R u15 Z782 15),(R u34 Z2135 34),Z3593,(R u15 Z782 15)⟩,⟨Z1130,(R u63 Z2394 63),Z3860,Z1130⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4007,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1752,(R Z2881 u55 55),(R Z4033 u126 126)⟩,⟨(R u15 Z519 15),(R (R Z2009 u111 111) u119 119),Z3339,Z4142⟩,⟨(R u18 Z894 18),Z2228,Z3686,(R u18 Z894 18)⟩,⟨(R u96 Z1226 96),Z2488,Z3900,(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1812 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4054 u93 93)⟩,⟨Z590,Z2044,Z3464,(R Z4164 u126 126)⟩,⟨(R u18 Z983 18),Z2259,Z3763,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),Z3923,(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1867,(R Z3092 u59 59),Z4103⟩,⟨(R u94 (R u78 Z716 78) 94),(R u57 Z2076 57),Z3543,(R u94 (R u78 Z716 78) 94)⟩,⟨Z1038,Z2331,Z3826,Z1038⟩,⟨Z1403,Z2692,Z3983,Z1403⟩⟩,⟨⟨Z398,(R u98 Z1936 98),(R u63 Z3267 63),(R Z4123 u126 126)⟩,⟨(R u96 (R u78 Z815 78) 96),(R u98 Z2154 98),Z3613,(R u96 (R u78 Z815 78) 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 (R u15 Z2401 15) 63),Z3864,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z2755,Z4013,(R u96 (R u94 Z1646 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),Z2767,Z4020⟩,⟨(R u1 Z414 1),Z1958,Z3318,(R Z4128 u109 109)⟩,⟨(R u96 Z820 96),Z2185,Z3637,(R u96 Z820 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2456,Z3875,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),Z1768,Z2904,(R Z4040 u109 109)⟩,⟨(R u15 Z530 15),Z2019,Z3392,Z4150⟩,⟨Z922,Z2235,Z3719,Z922⟩,⟨Z1236,(R u34 (R u18 Z2557 18) 34),(R Z3908 u109 109),Z1236⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1829 98),Z2978,(R Z4059 u93 93)⟩,⟨Z614,Z2052,Z3495,Z614⟩,⟨(R u82 Z1007 82),Z2268,Z3784,(R u82 Z1007 82)⟩,⟨Z1349,Z2653,(R Z3930 u109 109),Z1349⟩⟩,⟨⟨Z332,Z1894,(R Z3123 u128 128),Z4110⟩,⟨(R u15 Z729 15),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3577,(R u15 Z729 15)⟩,⟨(R (R Z1070 u86 86) u93 93),Z2343,Z3833,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u96 Z1437 96),Z2707,Z3996,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1736 98),Z2782,Z4025⟩,⟨(R u1 Z424 1),(R Z1982 u55 55),Z3325,Z4133⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2196 u59 59),Z3644,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,Z2472,Z3883,Z1192⟩⟩,⟨⟨Z146,Z1789,(R (R Z2910 u119 119) u128 128),Z4044⟩,⟨Z547,Z2028,Z3432,Z4154⟩,⟨Z940,Z2242,Z3735,Z940⟩,⟨Z1247,(R u98 (R u82 Z2583 82) 98),Z3913,Z1247⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u15 Z630 15),Z2058,Z3517,(R u15 Z630 15)⟩,⟨(R u82 Z1011 82),Z2294,Z3801,(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2664,Z3934,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z353,(R u34 Z1906 34),(R (R Z3199 u30 30) u61 61),Z4115⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z2125 34),Z3582,(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1083 18),(R u63 Z2385 63),Z3854,(R u18 Z1083 18)⟩,⟨Z1464,(R (R Z2726 u55 55) u61 61),Z4000,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2871,Z4029⟩,⟨Z512,Z1988,Z3333,Z4137⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,Z3670,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1217 96),(R (R Z2485 u111 111) u128 128),Z3895,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 Z1801 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4049 u126 126)⟩,⟨Z571,Z2041,Z3460,Z4160⟩,⟨Z970,Z2255,Z3759,Z970⟩,⟨(R (R (R Z1286 u90 90) u93 93) u121 121),(R (R Z2615 u55 55) u59 59),Z3920,(R (R (R Z1286 u90 90) u93 93) u121 121)⟩⟩,⟨⟨(R u15 Z309 15),Z1856,(R u127 (R u123 Z3063 123) 127),Z4091⟩,⟨(R u15 Z634 15),(R u57 Z2067 57),Z3539,(R u15 Z634 15)⟩,⟨Z1027,(R Z2302 u61 61),Z3813,Z1027⟩,⟨Z1397,Z2680,(R Z3939 u126 126),Z1397⟩⟩,⟨⟨Z388,(R u34 Z1917 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4119⟩,⟨(R u15 Z784 15),(R u34 Z2137 34),Z3594,(R u15 Z784 15)⟩,⟨Z1132,(R u63 Z2396 63),Z3861,Z1132⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z2749 u119 119),Z4008,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1763,(R Z2883 u55 55),(R Z4034 u93 93)⟩,⟨Z522,(R (R Z2010 u111 111) u119 119),Z3341,Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),Z2229,Z3703,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,(R u57 Z2499 57),Z3901,Z1227⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1815 34),(R u57 Z2966 57),(R (R Z4055 u93 93) u109 109)⟩,⟨Z594,Z2045,Z3465,(R Z4167 u126 126)⟩,⟨(R u18 Z985 18),Z2261,Z3764,(R u18 Z985 18)⟩,⟨(R Z1311 u30 30),Z2630,(R Z3924 u93 93),(R Z1311 u30 30)⟩⟩,⟨⟨(R u15 Z317 15),Z1872,(R Z3093 u59 59),(R Z4104 u109 109)⟩,⟨(R u78 Z719 78),Z2077,Z3559,(R u78 Z719 78)⟩,⟨Z1039,Z2332,Z3827,Z1039⟩,⟨Z1404,Z2695,Z3984,Z1404⟩⟩,⟨⟨Z400,(R u98 Z1937 98),(R u63 Z3269 63),(R Z4124 u109 109)⟩,⟨(R u78 Z816 78),(R u98 Z2160 98),Z3620,(R u78 Z816 78)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 (R u15 Z2402 15) 63),Z3866,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2756,Z4014,(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

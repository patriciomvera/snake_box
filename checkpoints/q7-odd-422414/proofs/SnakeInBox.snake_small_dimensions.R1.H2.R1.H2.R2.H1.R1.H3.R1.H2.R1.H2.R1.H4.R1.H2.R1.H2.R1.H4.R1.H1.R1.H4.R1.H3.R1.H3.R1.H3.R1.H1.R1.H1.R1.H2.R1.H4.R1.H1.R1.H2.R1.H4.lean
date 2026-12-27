import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2404215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354877866086) (lf 90119) (lf 90119)) (lf 1384585) (lf 696403) (lf 3260681)) (node (lf 10671497359) (lf 102816619585683) (lf 136903761928345) (lf 3359063)) (node (lf 100615985488007) (lf 68723839311931) (lf 7047274535) (lf 117657408552976)) (node (lf 53328528777233) (lf 14027399305) (lf 132506789224625) (lf 16107044899))) (node (node (lf 4765048839) (lf 7315365933) (lf 14832836821) (lf 3490079)) (node (lf 7674566190327676371080) (lf 1499191) (lf 8389369941) (lf 3490145)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 136905372803303) (lf 123155503644696)) (node (lf 864779649745617040) (lf 5436448781) (lf 8389566549) (lf 138550679928886))) (node (node (lf 900812294115631238) (lf 11409866894) (lf 999917878962176150) (lf 3359031)) (node (lf 12013756563) (lf 12282306713) (lf 1827031) (lf 3482023)) (node (lf 51129237069845) (lf 11953940565911115726914) (lf 16846184619) (lf 15435874332)) (node (lf 1482915) (lf 14966988943) (lf 16712114393) (lf 126456722931776))) (node (node (lf 13624369291) (lf 106114751766673) (lf 66526963769369) (lf 3506497)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 1013430876934635680) (lf 3219847)) (node (lf 999886538786652302) (lf 15503777927) (lf 15906480301) (lf 136350046027806)) (node (lf 15503646887) (lf 16174948557) (lf 1139544861982818492) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 1342096881098178570) (lf 14363033811) (lf 3277077)) (node (lf 10671480971) (lf 1482805) (lf 9150593986187708924056) (lf 3539287)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 13208337187768711561254) (lf 131951059927056)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 132506990543024) (lf 16912449571))) (node (node (lf 11208351879) (lf 11611234445) (lf 1761367) (lf 3227941)) (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 8389369885) (lf 3195235)) (node (lf 32437539397651) (lf 1441187618913386528) (lf 136904835915945) (lf 136349643374616)) (node (lf 319523) (lf 14832738507) (lf 139104933028021) (lf 123157785346106))) (node (node (lf 5033271307) (lf 62126769446953) (lf 1777753) (lf 3522871)) (node (lf 10182981059645284720658) (lf 16711688373) (lf 1585320401323098192) (lf 3506547)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 137454793015466) (lf 10603487262)) (node (lf 1482925) (lf 114362766901390) (lf 16980598971) (lf 14362001475))) (node (node (lf 112711552868493) (lf 132504104607913) (lf 119311441764505) (lf 3195205)) (node (lf 87421443301523) (lf 138001394393259) (lf 827491) (lf 3441021)) (node (lf 35736342749213) (lf 5973286983) (lf 925799) (lf 12482723875)) (node (lf 1384489) (lf 16175079633) (lf 3187075) (lf 131956428636256)))) (node (node (node (lf 89070240874630) (lf 12550758539) (lf 5973385299) (lf 3490073)) (node (lf 1171591) (lf 11363716799950764785684) (lf 190221686292506) (lf 3440987)) (node (lf 10330573015638421454868) (lf 106115557187765) (lf 127558852821190) (lf 86871619387416)) (node (lf 123705863954585) (lf 1663115) (lf 203417436569682) (lf 12214362166))) (node (node (lf 13356032135) (lf 15906250925) (lf 1540278906820018198) (lf 3309863)) (node (lf 3422724115) (lf 100617327796375) (lf 139103322218701) (lf 3178861)) (node (lf 2080595987) (lf 12953460897) (lf 8855486620552901755048) (lf 1335324)) (node (lf 1368227) (lf 15906513101) (lf 2039929) (lf 131953878499386))) (node (node (lf 2885902347) (lf 11879686289) (lf 66526963769431) (lf 3506491)) (node (lf 17044108140563) (lf 16711688345) (lf 123710025212121) (lf 3252619)) (node (lf 1288047087694594062) (lf 1630279) (lf 1941613) (lf 105563719991326)) (node (lf 1368103) (lf 1712209) (lf 1711436585663037500) (lf 16643981379))) (node (node (lf 17043571204103) (lf 1466419) (lf 136903762043081) (lf 3342661)) (node (lf 100615985504407) (lf 1126003273486450842) (lf 1876195) (lf 83572547584016)) (node (lf 53328528793625) (lf 7047159881) (lf 7584194641) (lf 1335363)) (node (lf 7046832169) (lf 123709085556881) (lf 3326211) (lf 15436914790)))) (node (node (node (lf 1543626759) (lf 4094009387) (lf 7852433429) (lf 3522845)) (node (lf 114908697059465) (lf 1548469) (lf 6510321749) (lf 3318163)) (node (lf 10805780631) (lf 139100906021037) (lf 1908841) (lf 102264782405656)) (node (lf 106113677861009) (lf 7315497035) (lf 2007157) (lf 15369420854))) (node (node (lf 9740205152083120300038) (lf 11476983951) (lf 119311441649815) (lf 3211569)) (node (lf 5570224147) (lf 16711606453) (lf 138553297895628) (lf 3211631)) (node (lf 102815008776331) (lf 680003) (lf 15906660523) (lf 548892)) (node (lf 368681) (lf 14966989003) (lf 206716307046488) (lf 117660629778496))) (node (node (lf 10403045515) (lf 16174686377) (lf 66526426882073) (lf 3375425)) (node (lf 47832447000599) (lf 1116992775226982552) (lf 1013431976714764496) (lf 3449251)) (node (lf 122606352326811) (lf 13490512007) (lf 16175177933) (lf 10604027934)) (node (lf 12282306727) (lf 53331750363153) (lf 1139548161054703836) (lf 15369683030))) (node (node (lf 9731956875) (lf 3959840787) (lf 123709622493337) (lf 3457353)) (node (lf 118209782161559) (lf 1548349) (lf 1892455) (lf 100065222246416)) (node (lf 18143888220177) (lf 14564270279) (lf 7583965233) (lf 15033720928)) (node (lf 15637749927) (lf 132505178546321) (lf 3514795) (lf 16644874360))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553901154406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1908905) (lf 712787) (lf 3211535)) (node (lf 10671497359) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3408215)) (node (lf 118208171532423) (lf 33539064504349) (lf 6913024071) (lf 123154966773776)) (node (lf 53330676293661) (lf 15638143177) (lf 132506990739664) (lf 16107462768))) (node (node (lf 9597689991) (lf 7315234829) (lf 16443449557) (lf 3522847)) (node (lf 7674638247921714299016) (lf 170427993702438) (lf 6241820701) (lf 3514795)) (node (lf 1269787) (lf 1581121) (lf 132506789404873) (lf 15369175064)) (node (lf 1008894837821472912) (lf 7315628109) (lf 8389566517) (lf 105565599039546))) (node (node (lf 900812294652502150) (lf 1450033) (lf 972895731106496662) (lf 3408183)) (node (lf 14161240211) (lf 16711606441) (lf 14967038111) (lf 3359091)) (node (lf 51131384569877) (lf 1679561) (lf 15235375275) (lf 16107044892)) (node (lf 1417385) (lf 14966939791) (lf 16712016089) (lf 131954281152576))) (node (node (lf 13624500363) (lf 132504104607917) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 47832447049751) (lf 1414163272303001626) (lf 1859683) (lf 3375485)) (node (lf 1318945) (lf 127008023044231) (lf 139104396091597) (lf 138549069316126)) (node (lf 15503515783) (lf 14027432081) (lf 2056415) (lf 15033213024)))) (node (node (node (lf 1204363) (lf 12550774955) (lf 14228807826) (lf 3211543)) (node (lf 1171595) (lf 4094074931) (lf 6241738779) (lf 3211609)) (node (lf 7895918115861830975622) (lf 68723839311917) (lf 128108608643239) (lf 136349106503696)) (node (lf 53330676293649) (lf 1663051) (lf 132506722107568) (lf 16912769148))) (node (node (lf 13355835527) (lf 15906218155) (lf 1540279456911474758) (lf 3260709)) (node (lf 1204243) (lf 12282388647) (lf 68725987057693) (lf 3309923)) (node (lf 32437539397643) (lf 175926222913568) (lf 136905372803273) (lf 138548666662936)) (node (lf 352291) (lf 15906480331) (lf 1135043461982748852) (lf 12483076154))) (node (node (lf 1812062219) (lf 62126769446929) (lf 53332287348821) (lf 3359035)) (node (lf 10182981059645553156114) (lf 16711590041) (lf 1585320401323098144) (lf 3539315)) (node (lf 1302559) (lf 1876173) (lf 129757540335786) (lf 10940039198)) (node (lf 1876141) (lf 122059750981774) (lf 2056379) (lf 15033172035))) (node (node (lf 112161729912970) (lf 132503030800529) (lf 123709622509769) (lf 3227973)) (node (lf 100615582834835) (lf 138001260044443) (lf 860261) (lf 3506557)) (node (lf 53328528793629) (lf 5973352521) (lf 24562761830) (lf 12483584058)) (node (lf 3288670247) (lf 15101206673) (lf 3195139) (lf 136354475212896)))) (node (node (node (lf 1006706695) (lf 1532075) (lf 7852433491) (lf 3522841)) (node (lf 1302671) (lf 1482931) (lf 190221686226970) (lf 3490139)) (node (lf 10330573011789929414664) (lf 106115557187757) (lf 127558852821158) (lf 10200834072)) (node (lf 106113677910161) (lf 1679437) (lf 203417436569650) (lf 117659958689846))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 122610110882003) (lf 3244331)) (node (lf 5570207763) (lf 100617260679318) (lf 123160135106764) (lf 3244397)) (node (lf 2080595979) (lf 106115489988768) (lf 9150634525732254580904) (lf 12214255644)) (node (lf 1400995) (lf 14027432077) (lf 1693419988130267224) (lf 136351925076026))) (node (node (lf 5033385995) (lf 16174686381) (lf 53332287348761) (lf 3522875)) (node (lf 17044108140551) (lf 16711491737) (lf 123710025212065) (lf 3375481)) (node (lf 1288047087694561294) (lf 12027736542807803314182) (lf 68727060930637) (lf 10603749406)) (node (lf 56628540153895) (lf 62128917192781) (lf 1711436585662906428) (lf 16912449603))) (node (node (lf 1215980696489771014) (lf 32439284441139) (lf 119311441666201) (lf 3162439)) (node (lf 118208171548823) (lf 1126003273486385306) (lf 1908965) (lf 9663905808)) (node (lf 35736342749201) (lf 7047028745) (lf 7584194609) (lf 14362001443)) (node (lf 11879653543) (lf 132505178579089) (lf 3350935) (lf 16107044965)))) (node (node (node (lf 2617368583) (lf 3020251149) (lf 14564368595) (lf 3359007)) (node (lf 114909770817673) (lf 1482901) (lf 6510321741) (lf 3375457)) (node (lf 10805780617) (lf 139101174472885) (lf 66528037642343) (lf 105563317338136)) (node (lf 123705863905425) (lf 5167996941) (lf 8389599349) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 11812552870) (lf 118211661586583) (lf 3162419)) (node (lf 10403111059) (lf 12953510057) (lf 15101321431) (lf 3244399)) (node (lf 86871821664394) (lf 811075) (lf 16846266539) (lf 14362001436)) (node (lf 10773348927599370633250) (lf 14027415695) (lf 1693419988130267224) (lf 123158187999296))) (node (node (lf 11476787339) (lf 12953460881) (lf 66526963769429) (lf 3408193)) (node (lf 30238650327059) (lf 1116998272919339160) (lf 1013431976714764448) (lf 3506553)) (node (lf 999887088878043286) (lf 127008023060679) (lf 16175177901) (lf 15369224222)) (node (lf 15503532199) (lf 62128917192721) (lf 1139548161054703804) (lf 126458199326806))) (node (node (lf 87420906365063) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3162443)) (node (lf 100615985488019) (lf 35738222026805) (lf 7047274595) (lf 102264245534736)) (node (lf 35736342732825) (lf 15638012103) (lf 132507057856721) (lf 1876131)) (node (lf 1450153) (lf 132506252353681) (lf 3547567) (lf 16912449637))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 679955) (lf 3178773)) (node (lf 1187983) (lf 819754100241744018) (lf 8265118743802991411352) (lf 3424599)) (node (lf 118209782210711) (lf 68723570860077) (lf 6913024039) (lf 15369109520)) (node (lf 35736342700049) (lf 14564270217) (lf 132506990739632) (lf 16643981347))) (node (node (lf 11208302727) (lf 11879686315) (lf 16443482325) (lf 3178789)) (node (lf 7674638256168252850316) (lf 170427993702422) (lf 8389369933) (lf 3539297)) (node (lf 32437673631771) (lf 175926223011888) (lf 132506789404841) (lf 126454038577176)) (node (lf 1008911880453079192) (lf 7315496973) (lf 112434676557187076642734132) (lf 12482797626))) (node (node (lf 1006739467) (lf 35737416605713) (lf 999917878962077846) (lf 3424567)) (node (lf 14161436819) (lf 16711606425) (lf 1826975) (lf 3391859)) (node (lf 85837127537679366701088780) (lf 1745097) (lf 16845988011) (lf 16643981340)) (node (lf 1482921) (lf 14966907023) (lf 136905574121688) (lf 136352327729216))) (node (node (lf 15944059559947) (lf 132503030833297) (lf 123709622509781) (lf 3547567)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 13060754226330580041762) (lf 3391869)) (node (lf 18144022470681) (lf 1035945575462789254) (lf 139104396091565) (lf 12214255651)) (node (lf 127005875298439) (lf 15101206729) (lf 2048222) (lf 15369764960)))) (node (node (node (lf 1335435) (lf 1417387) (lf 14363025554) (lf 3375385)) (node (lf 10671480967) (lf 7852171315) (lf 190221686292554) (lf 3359067)) (node (lf 7896026202252887867526) (lf 68723839311901) (lf 128108608413863) (lf 138548129792016)) (node (lf 88521357598865) (lf 1486229663507824650) (lf 7852417075) (lf 102266795671606))) (node (node (lf 11208417415) (lf 12685025453) (lf 1540279456911474710) (lf 3309861)) (node (lf 1543675923) (lf 12282388631) (lf 105181121531399715324264476) (lf 3342691)) (node (lf 1946378251) (lf 12953559217) (lf 136905372803241) (lf 10603446300)) (node (lf 417827) (lf 13758980237) (lf 1117027413064843444) (lf 15369453626))) (node (node (lf 2885804043) (lf 11216124826914660876304) (lf 48934106603545) (lf 3391803)) (node (lf 116560313360530) (lf 12953395353) (lf 1585320401323032608) (lf 3277173)) (node (lf 17044242358287) (lf 1876181) (lf 137454792818858) (lf 100066161770526)) (node (lf 1876149) (lf 122059750949006) (lf 2072701) (lf 15435874371))) (node (node (lf 1171471) (lf 132504104607889) (lf 136904298930391) (lf 3260741)) (node (lf 118207768879251) (lf 846779546229620890) (lf 893029) (lf 3539325)) (node (lf 18144022437905) (lf 7047094345) (lf 1974385) (lf 12885426211)) (node (lf 7046766631) (lf 16174948497) (lf 3260675) (lf 138553498501216)))) (node (node (node (lf 2617319431) (lf 1400971) (lf 6241853525) (lf 3391773)) (node (lf 44533509398543) (lf 12685058227) (lf 190221015138330) (lf 3539291)) (node (lf 10330573015638421454856) (lf 139101174472891) (lf 127558852591782) (lf 10939990040)) (node (lf 123705863954577) (lf 5436448843) (lf 203417436438578) (lf 123157516910646))) (node (node (lf 40133315338247) (lf 11879669903) (lf 119311441748167) (lf 3309867)) (node (lf 1812127763) (lf 12953510069) (lf 138553499295956) (lf 3309933)) (node (lf 3959676955) (lf 581699) (lf 9150666052578913616040) (lf 12482723868)) (node (lf 1466531) (lf 15906611405) (lf 206716307144808) (lf 138550948364346))) (node (node (lf 5033517067) (lf 12953460905) (lf 66526426882121) (lf 3277117)) (node (lf 30238650343447) (lf 864791196094234776) (lf 123709890896033) (lf 3408249)) (node (lf 1288046537603203086) (lf 14430052551) (lf 13429734148748914294828) (lf 117658348077086)) (node (lf 56628540137479) (lf 53331750395921) (lf 1711436585126035516) (lf 123159664394326))) (node (node (lf 87420906365067) (lf 3959873587) (lf 136903762043033) (lf 3211591)) (node (lf 100615582834823) (lf 9224218816401005428890) (lf 1941733) (lf 86871082516496)) (node (lf 53328528793617) (lf 99135754527527676485877768) (lf 7584161873) (lf 14362632278)) (node (lf 1384615) (lf 132506252353737) (lf 3416479) (lf 16108003440)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 14832804051) (lf 3408159)) (node (lf 114910844690577) (lf 2007221) (lf 8389402717) (lf 3408225)) (node (lf 14563942553) (lf 139101174472877) (lf 66527500755017) (lf 10201096216)) (node (lf 123708011454617) (lf 6241787981) (lf 8121131093) (lf 131953610063926))) (node (node (lf 110511187435657) (lf 11812552846) (lf 999917878962176198) (lf 3277107)) (node (lf 12013723795) (lf 12953510041) (lf 1843423) (lf 3285391)) (node (lf 102264984453258) (lf 630857) (lf 15906463915) (lf 15033171996)) (node (lf 1384611) (lf 14966988999) (lf 136905641238745) (lf 12885729344))) (node (node (lf 13624270987) (lf 16174817457) (lf 66526963769417) (lf 3440961)) (node (lf 47830836371475) (lf 1116998272785121432) (lf 1013431976714698912) (lf 3539321)) (node (lf 999887088878043278) (lf 15503909063) (lf 16980484301) (lf 126454441230366)) (node (lf 127005875314855) (lf 12396716465226405969936) (lf 1139548161054572732) (lf 131955757547606))) (node (node (lf 9731956871) (lf 102816619602099) (lf 136904298930377) (lf 3342667)) (node (lf 118208171532435) (lf 35738222026797) (lf 57731273482279) (lf 105562780467216)) (node (lf 53328528777241) (lf 14564335817) (lf 132507057856689) (lf 15435874339)) (node (lf 11879653513) (lf 8855446076609772716176) (lf 3383707) (lf 16913309820))))) (node (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 118211795902611) (lf 3227925)) (node (lf 10671480971) (lf 837768498751226002) (lf 9150562459341049888920) (lf 3490135)) (node (lf 118209782145159) (lf 68723570860061) (lf 6912794663) (lf 126453501706256)) (node (lf 53328528744465) (lf 15638012041) (lf 1085497268139327664) (lf 16644333688))) (node (node (lf 10134610055) (lf 12684992683) (lf 14832803989) (lf 3195173)) (node (lf 7674638256168252850312) (lf 170427993604118) (lf 6241755165) (lf 3162467)) (node (lf 2080612379) (lf 175926223011872) (lf 136904835915977) (lf 131951596797976)) (node (lf 1008911880453030032) (lf 14027432139) (lf 139104933028053) (lf 117660227125306))) (node (node (lf 2885787659) (lf 35737416572945) (lf 999917328870719638) (lf 3506487)) (node (lf 29139004497941) (lf 12953493657) (lf 1843297) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 137454793015498) (lf 16912449564)) (node (lf 1876137) (lf 122059750981830) (lf 2072827) (lf 138551351017536))) (node (node (lf 42333143965709) (lf 106114751733905) (lf 136903762043093) (lf 3178821)) (node (lf 84023517546404981246148614) (lf 1414162721943142426) (lf 126459139874978) (lf 3416479)) (node (lf 18144022470673) (lf 1646665) (lf 9298240007367613317292) (lf 12215148598)) (node (lf 8486322021408760414342) (lf 16174948553) (lf 3162371) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 12550774955) (lf 1744981) (lf 3424537)) (node (lf 10671480967) (lf 4094074901) (lf 1558296054108602394) (lf 3391835)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 127008828350631) (lf 10200776728)) (node (lf 106113677910169) (lf 1679563) (lf 6644457523) (lf 105565330604086))) (node (node (lf 13355901063) (lf 11879686285) (lf 1540279456911376406) (lf 3326245)) (node (lf 1812111379) (lf 12282290327) (lf 139103322218709) (lf 3359079)) (node (lf 3959660571) (lf 12953559201) (lf 9150666052579048063144) (lf 286748)) (node (lf 811043) (lf 14832771277) (lf 1135041811574325428) (lf 126456320278586))) (node (node (lf 5033287691) (lf 12953460909) (lf 53332287348809) (lf 3440955)) (node (lf 1237015) (lf 16711688361) (lf 1585320401054597152) (lf 3342709)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 137454121730218) (lf 102265185058846)) (node (lf 1026919682631073954) (lf 122059348295822) (lf 1711436585663037532) (lf 16107044931))) (node (node (lf 17043571204107) (lf 8855301943827363070096) (lf 123709622509721) (lf 3293509)) (node (lf 87421443301511) (lf 1126003273486450858) (lf 958565) (lf 3383707)) (node (lf 35736342749209) (lf 5436416009) (lf 7584194665) (lf 12886237248)) (node (lf 3288670217) (lf 132506252353741) (lf 3293443) (lf 15435874405)))) (node (node (node (lf 4764803079) (lf 12550758539) (lf 6241820693) (lf 3490077)) (node (lf 88520417992841) (lf 16443154611) (lf 1810525) (lf 3244381)) (node (lf 10330573015638421438472) (lf 139100906021045) (lf 127008761233574) (lf 100065759117336)) (node (lf 123708011454623) (lf 6241755211) (lf 203416228479026) (lf 12214640694))) (node (node (lf 40134926082057) (lf 11879637135) (lf 119311441748119) (lf 3326251)) (node (lf 3422740499) (lf 12282405017) (lf 138553499295948) (lf 3342701)) (node (lf 102815008776339) (lf 614467) (lf 15906660555) (lf 12885426204)) (node (lf 1859747) (lf 14027415751) (lf 206716307144792) (lf 12885450816))) (node (node (lf 10403029131) (lf 11879653521) (lf 48934106505241) (lf 3350935)) (node (lf 47830836387863) (lf 1116998272919437464) (lf 123709622460577) (lf 3424633)) (node (lf 88521357615247) (lf 15503794375) (lf 16980517101) (lf 123155906297886)) (node (lf 10847144904496058220550) (lf 62128917192777) (lf 139104664527069) (lf 14362124374))) (node (node (lf 9731956875) (lf 3691405331) (lf 136904298930389) (lf 3342663)) (node (lf 118207768879239) (lf 1126002723126591642) (lf 2007269) (lf 10939924496)) (node (lf 53330676293663) (lf 14027399367) (lf 7584161841) (lf 15033172003)) (node (lf 11342766217) (lf 123709085524113) (lf 3449251) (lf 16643981413)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 16443416787) (lf 3440927)) (node (lf 6493974569610265067656) (lf 16443220149) (lf 6510321693) (lf 3440993)) (node (lf 14563877001) (lf 864795044787683500) (lf 66527500754985) (lf 117657945423896)) (node (lf 123708011454609) (lf 7315529805) (lf 8121131061) (lf 136351656640566))) (node (node (lf 756688309946753158) (lf 11812520078) (lf 8191327264458147414166) (lf 3391797)) (node (lf 14161207443) (lf 16711688375) (lf 15101321375) (lf 3309935)) (node (lf 837756402512576650) (lf 696397) (lf 16846184651) (lf 1875996)) (node (lf 1417379) (lf 14027382927) (lf 16712114409) (lf 15369502784))) (node (node (lf 11476885643) (lf 16174686353) (lf 53332287234073) (lf 3473729)) (node (lf 47832446984211) (lf 1531963) (lf 1013431976446263456) (lf 3187075)) (node (lf 999887088878010510) (lf 14430036103) (lf 16980484269) (lf 131951999451166)) (node (lf 12282290311) (lf 15101206733) (lf 1139548160517701820) (lf 136353804124246))) (node (node (lf 9731956871) (lf 100617462112403) (lf 123709622395033) (lf 3244369)) (node (lf 118209782145171) (lf 35738222026781) (lf 7047274567) (lf 9664225296)) (node (lf 35736342732817) (lf 15638077641) (lf 132507057660081) (lf 15436374118)) (node (lf 15637815465) (lf 1728595) (lf 3211529) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf2a405c37d069d 0x1aba406c3cf06ee 0x1bbc30d46af8dde 0x53c407c6590c37) (w 0x204e23087249023 0x53a40ac6ef0cb1 0xf8c1e54817826a 0x198a40dc0851033)) (q (w 0x204c3f346638bf6 0x17e433048139002 0x1b5a40ec6210656 0x208632e881f8db2) (w 0x209619588238b6a 0x1b72413c1350f51 0x20a631185b70bf6 0x1a7a415c473069d))) (q (q (w 0x20be36b882d8db2 0x133a418c5b7099e 0x146c2d9483382ee 0x20d609a87ae8a37) (w 0x192a41bc61b0d35 0x20e634d864b8dde 0x20ee3ff83db0e0d 0x20f63af83db0de9)) (q (w 0xf3241fc1f90a69 0xe9c4054841804e 0x188a422c3cd1087 0x84c12046238bf6) (w 0x212624f8742908f 0x1d0a425c0e3102d 0x84c3a7484d85fe 0x214607b8444909f)))) (q (q (q (w 0x5dc429c13502a1 0x211642283ce90ab 0x215e0bb81730e05 0x57a42cc3eb0799) (w 0x1b7c31d485b832a 0x217608281608c77 0x217e1bd850d0a65 0x1612430c3010649)) (q (w 0x10a431c58b0762 0xdf42224865804a 0xf841a7486786ee 0x3540a9486986ee) (w 0xa4c141486b82e2 0x89c11585da8507 0x21be325865890db 0x21c625f819702bd))) (q (q (w 0x160a439c5570b05 0x1b44303487587d2 0x21de20d88428c0f 0xd0434b86d10cd5) (w 0x21ee0f0851290f3 0x54a43ec5570a8d 0x137a43fc329101e 0x1b9c34e488188fe)) (q (w 0xfa426f48838dca 0x221e079815e910b 0x42444c09302b9 0x17f4371488b8eea) (w 0x1a8635186a0911b 0x2246266888f8cc2 0x1912449c3f509bd 0x20dc26646458bee))))) (q (q (q (q (w 0x1b94373865a912b 0x2266377868c912f 0x17e4328489b8d36 0x1936373864c913b) (w 0x2274349489f8c3a 0x228644c86e2913b 0x42451c8910651 0x1dbc00848a58f16)) (q (w 0x1de63bc80108edf 0x19c23b5c76b0021 0x229e31783410be6 0x12c425783e5069d) (w 0x22ae26d84df1153 0x1372456c35d078d 0x11e41a784b107be 0x22be25e88ab08fe))) (q (q (w 0x22c625884af069d 0xc742ef82310665 0x20ae234882a9167 0xca245ac1e10475) (w 0xf7c1a748b7911e 0xd3c3bd80109173 0x22ee37786408ef7 0xca245ec8210b6d)) (q (w 0x22ec32c48bf8cc6 0xb8a461c2a71183 0x17e432348c584e2 0x13d427b85d8918f) (w 0x232e36c86849193 0x233e21788cd8c3e 0x1b4c340c6ef0d01 0x234e322861e91a3)))) (q (q (q (w 0xcca3b3c7670021 0xaca46ac31d049e 0x9d415448d783c2 0x1e4c228879e91b3) (w 0x1a0434d48db8f2a 0x237e37386e491bb 0x73a2fcc5f90c41 0x1f643ba831104aa)) (q (w 0x572310c22d0f4e 0x238e09c88e18112 0x23963cc88af0f41 0x73a473c0930479) (w 0xd023bac7d90eea 0x13dc2ed48e98cce 0x1e2c0e748eb89ea 0x17cc317478b8ffa))) (q (q (w 0x22c12045f38376 0x164120462f8422 0x304155801111db 0x23be10582f305de) (w 0x23c609b80e902b5 0xaca479c4bb0bc9 0x8ea47ac1b1036a 0x84c2a648f78426)) (q (w 0x13140b048f98b96 0x193432148fb8126 0xaa447fc2e311fb 0x240e13a82e29203) (w 0x22c2482c4bd0bc9 0x1b9c347490787ea 0x1244485c6831213 0x243e2018490921b)))))) (q (q (q (q (q (w 0x1452488c3e9100d 0x1372489c1db0a4a 0x24c1ef83cb0752 0xc741318332922b) (w 0x33621380cc922f 0x1452467c8cf02a5 0x784120491983c2 0xc0417f87469237)) (q (w 0x1624115823a923b 0x54a48fc3e904a6 0x23b41794921903a 0x42476c5e30422) (w 0x49c39e48f591ea 0x218e12988629247 0xe3c10685610a95 0x249620384408ac3))) (q (q (w 0xdfc299492788d2 0x1d02494c5890b0a 0x24ae3d7875d024a 0xc44496c27d05dd) (w 0xdf41c1858a925f 0xdf41d383fc9263 0x1fb2499c3cd079e 0x153249ac73d0952)) (q (w 0x159a49bc2270466 0xff249cc4f50762 0x16da49dc3450692 0x17dc36b893d8b36) (w 0xb6c0e282d6927f 0x70c0e482d885af 0x1b1e36c86c685b7 0x1bbc36149418c9e)))) (q (q (q (w 0x174a4a1c6590ddf 0x17d437289458b36 0xc9c372c65b0beb 0x252644b8326928f) (w 0x1b9c321494b8ba6 0xbba4a7c6c5129b 0x2234361495184e2 0x223614c83208d87)) (q (w 0x1b5c2e985f70dd1 0x1b5e1e883cc8bef 0x173c4a9c8df0da9 0x9742c249558b6a) (w 0xc9c43782e292af 0x179a4acc27510df 0xc312895b8dbe 0x16742db495d8376))) (q (q (w 0x258623085b692bf 0x1b124b1c59b0ec1 0x90c2c446c58dce 0x258e4b1876292cb) (w 0x179e2f485e70005 0xf322f4c37706c9 0x166c2ca4967805e 0xf3c2f483ca92d3)) (q (w 0x25ae13a82a48bd3 0x190632c85fd0c82 0x9024b6c301064e 0xd3a4b7c1b10366) (w 0x9d4173497187ce 0x17ee2fd865292e7 0x139e0db84f109cd 0x57a329c64b0dc5))))) (q (q (q (q (w 0x12ac2e74975811e 0x17c030854e92ef 0x25ee2ab854892f3 0x17724bec2130479) (w 0xa8a4bfc59905f2 0x155c2ec48fd91fa 0x260e13a85969303 0x17624c2c4230b59)) (q (w 0x8f24c3c5df053e 0x8f24c4c227045a 0xb40f3498b83e6 0x263611e824103e6) (w 0x160a4c7c3e70799 0x10942ef49918aa2 0x26562cc85b69327 0xd3a4cbc3e909b1))) (q (q (w 0x111c220835508ca 0x11ac1aa84449333 0x13641db84449337 0x26641a7841b083a) (w 0xd741e7499d9336 0x26861838736933f 0x11044d1c421069d 0xf2a433c3af10ce)) (q (w 0xd541e349a58126 0x21de43b8444934f 0x160c2c481ff0a65 0x1194235834e9353) (w 0x26b6116831e9357 0xd3a4d7c35f088d 0x253434749b188fa 0x26ce0e182dc929b)))) (q (q (q (w 0x16ba4dac41d069d 0x16da4dbc5c5053a 0x26ee2cd89b988b2 0x14c24dec41d0815) (w 0x9024dfc5c50406 0xf9445c49c1842a 0x270e04983ce9173 0xcca38ac7150021)) (q (w 0x1b8c2ea49c58532 0x256c33345fd8bfa 0x424adc3410006 0xfd41a741bd837a) (w 0x171427b89b6938f 0x272e03a815c9393 0x273626f83af09b5 0x273e1a18349090e))) (q (q (w 0x27460ae80bb10e1 0x136a453c8a70375 0x17624e9c4dd06fa 0x4bc39d49d58846) (w 0x1d40ca815c93af 0x276e45b84ca93b3 0x12d625a8349096d 0x214225bc3db099d)) (q (w 0x64447848519056 0x80c2e249dd897e 0x278641b84ca93bf 0x139a4f1c0d7029d) (w 0x1b9c30e49e58a1e 0x12444a682a493cf 0xb924a6c40304ea 0x27a609289e3113e))))))) (q (q (q (q (q (q (w 0x54a4f5c46d0881 0xc9a4f6c2a511a6 0x22f419349ef861a 0x12342fe868c917b) (w 0x27c6290858a8bfb 0x205c347c9e70d1d 0xe324f3c1350926 0xd0433386df0cf6)) (q (w 0x11fc23c834e8ccf 0x90c28c858a8cf7 0x27d619585b913e7 0x271a4d8c4771361) (w 0x20dc26749c787de 0x53a4fcc15113ef 0x59c38749fb824a 0xd7422349fd8de2))) (q (q (w 0x127424949ff8982 0x262e4c582409403 0x280e248889b0995 0x1a4c2c886a30d91) (w 0x281e1008040940b 0xe342f886570cf9 0x15742a34a098006 0x6340af4a0b871e)) (q (w 0x231e4638686941b 0x53c469c8d30549 0x1a1441684ca941f 0x20b603683c88d0b) (w 0x284621688cd02a5 0xd024fbc9f7029d 0x225c2ea46718ce2 0xc040c48327112f)))) (q (q (q (w 0x28560ce88ae9427 0x173a50bc57b0b89 0x1a8c3434a199106 0x286e33189ee8d0f) (w 0x19943244a1d8d4a 0x10f401784408c93 0x28861e883c6943f 0xac1e34a2386a2)) (q (w 0xc1c1714a258796 0x28a601783ce944f 0xd92515c3e91449 0x132a512c3c7144a) (w 0x11b44df4a2d8892 0x28c6071814e945f 0x28ce1da83b109b1 0x144a51aca1709b1))) (q (q (w 0x19ac1a041dd83ba 0x28de1b085168cd7 0x20fe288883f0a2d 0x289251cc5210b89) (w 0x7e42984a3b871e 0x28fe09a8492947b 0x2732337c66f0681 0x1a8c3494a41832e)) (q (w 0x1a3640a868c8d27 0x132a40ac0e30549 0x20841934a1d943a 0x137421084de9487) (w 0x291e28c8584948b 0x16ca4cbc4bd132d 0xf442674a498a32 0x29361ae843c9497))))) (q (q (q (q (w 0x160a527c6530ba5 0x48c17b4a518a42 0x29560b289e294a7 0xa1a432c1f710c9) (w 0x13dc2d64287836a 0x16be27b85ae8b5b 0x79a142c1b50509 0x13cc42f41e78362)) (q (w 0x16ae27b85aa90bf 0x14c2297c4f30a5d 0x13cc29a453189e6 0x159e27a85668a6b) (w 0xa0a299c4f30a65 0x13144d24283836a 0x22b626088ac934b 0x270a4c2c4f71309))) (q (q (w 0x12fc52049c3898a 0x8260d582089483 0x16921c6c3370719 0x6b413d45a589de) (w 0x9ee2768554835b 0xd4a0ebc1a903ad 0x6bc2724353866a 0x13960768926835f)) (q (w 0x266a2aac4c1135d 0x12fc4ec49278976 0x26be04389c09337 0x22aa4ecc4bd1455) (w 0x130c0b048ab897a 0x25be4b7898c9457 0x23ba4c6c3371411 0x17bc00148ef837e)))) (q (q (q (w 0x17c62f880028bdf 0xa2f5c5eb0005 0x18940dd40038bda 0x189631381ba8bdb) (w 0x6ea313c6290375 0x18b40dd46298c56 0xa4631f82908377 0xd02315c6690681)) (q (w 0x19e41ba43418cda 0x18b635d856a86eb 0x15aa31fc6b90ad5 0x1b9c30a456b8d7e) (w 0xa4637382908c2b 0xdd2307c6d90c1d 0x1a8c30843758d82 0x185e35186168c23))) (q (q (w 0x1862309c6650c25 0x1b7c35346198cca 0x19a636f86728ccb 0x17aa336c6e10d51) (w 0x1b8431245eb8dc2 0x18ae370862a8c4b 0x19aa313c6d10c4d 0x1af4300466b8da2)) (q (w 0xe35e80028c03 0xd02314c6bd0c51 0x1a642f743418d7a 0x19be34c866e8bdf) (w 0x17c231bc6570c6d 0x6c400845f18cae 0x7060e080108363 0x420dbc1b70021)))))) (q (q (q (q (q (w 0x6d400841b38366 0x6fe0df8010836b 0x4232bc7710021 0x1dfc00846738e96) (w 0x1a663c180108cf3 0x42351c7310021 0x1bdc00846a78f0e 0x2600481ce8023)) (q (w 0x73a006c00d039d 0xcec0d7400f801e 0x7e442f41af89d2 0x1aa625d8998839f) (w 0x267235cc16513d1 0xd441e346bb897a 0x1afe01881b08d7b 0xa0a360c12f144d))) (q (q (w 0x240da4283855a 0xbfc19342ad801a 0x1b661da85888da3 0x1b7e28e851f114d) (w 0x10b2370c68f02a1 0xa92373c5b711a2 0x49c51846f78c92 0x17ce18585f28e63)) (q (w 0x4bc2ea88a10925 0xca23a5c3070952 0x20842dc4771912e 0x90c28c877f8656) (w 0x4f23c1c5890b06 0x49c4f14787800e 0x1a5412188be90bf 0x1dc24ccc5510b12)))) (q (q (q (w 0x160c2c585510486 0x228424847718a42 0x27a6485842c933b 0x116406b8a098922) (w 0x3643734a278806 0x295e34784908dcf 0xc1c097899d0ba5 0x29662c68490933b)) (q (w 0x174a52dc5d30d82 0x9d45074a5d8b1a 0x174c50d86ec94bf 0x3642164a1b861a) (w 0x298e01481b094c3 0xc342fbc5f70b6d 0x16da532c59b0952 0x198c369832712fe))) (q (q (w 0x1ad2533c6890d02 0x884534c27b0cde 0x10ac281859094d7 0x29be03d815e94db) (w 0x29c6152858d0b6d 0x221a539c16d13c5 0xe644c64a758322 0x2676254899c94ef)) (q (w 0x29e613183130665 0x161253dc3ff0881 0x4bc52d4a7d8ab6 0x12a42484a5b8952) (w 0xa7c2ef4a7f824e 0xa7e14f85ac9503 0x1232541c6c70d21 0xa7c2ef4a05940a))))) (q (q (q (q (w 0xea42a3429f8bb2 0x2a1e0c189da950b 0x2a2626180f30881 0xa7c4eac42113a9) (w 0x2a360c483269517 0x111421e80bf0815 0x174c110827a951f 0x14644c84a918b9e)) (q (w 0x1792549c5b30b9e 0xddc2c14a958b96 0xdfc2c2437786f6 0x3cc2224a978b12) (w 0x2a6e136858a9533 0x132a54ec557053d 0x132a54fc5d31106 0x2a42550c327111e))) (q (q (w 0x144a551c66f0d6a 0x2a1a552c51706f6 0xd8c2224a8785fe 0xbcc14a8284954f) (w 0x22540a74aa985ee 0xdf41c188729557 0x2abe4e384dc955b 0x2ac6189820f05e5)) (q (w 0x12ec557846509b5 0xd141ad8a8e9567 0x237c40f8a9286b7 0x1a9433183269527) (w 0x1dc41e884cd156b 0x189c31982088ee3 0x2ade0818aa68c67 0x175255cc1030889)))) (q (q (q (w 0xa1a441c4cd1106 0x79455dc2b30526 0x15642a34abd8202 0x11c4233834e957f) (w 0x2b0e29385109583 0xd3a553c107154d 0x26da240c48108f6 0xebc4054ac5884a)) (q (w 0x14ac4db480b8842 0x15642c14ac7868a 0x157c49b85de9593 0x2b3618083269597) (w 0x1772567c3010651 0xa12568c5a9062e 0xa1617782f30182 0x1792569c2810565))) (q (q (w 0x7ec2c24ad58b8e 0x2b662ab852d15af 0x16be29881c50b5d 0x162a56dc89b0925) (w 0x271c5644add87a2 0x1dc618087709593 0x53a56fc2330bb9 0xf444c84ae181aa)) (q (w 0x1a6c37184c90b9e 0x15942ed4991893a 0x1af61c586bc95c7 0x123252dc30714b5) (w 0x1a0444c842b0d7a 0x2b961ae85108d7b 0x28961e383791449 0x263433b833d06a5)))))))) (q (q (q (q (q (q (q (w 0x7c02980b50be2 0x10b4215848d0922 0x9343128638867b 0xd7c4208444849b) (w 0x18e603c83ce8c4b 0x169233bc4e70a8d 0x21062c88597051a 0x2102573c55f0bb5)) (q (w 0x1b343558841835e 0x2982574c3410cde 0x7c1a94a6188a6 0x173a575c42d0856) (w 0x2bb62cd85b30ade 0x171c1a7855d053d 0xcf6201833c95df 0x2642578c5c71301))) (q (q (w 0x2a4c34f49919492 0x2a4e2658a498d3a 0x2bce34f881f0b6d 0x2bd61a28355151d) (w 0x120a57bc05b0795 0x120e2ab8aad13aa 0x29b24c8c6d31321 0x166c4c886810dde)) (q (w 0x13e433b4af98806 0x207c57646778716 0x132434e869f11be 0x16e42bb832a95db) (w 0x2afe1c78abe95f7 0x19d2417c82f0995 0xd142594afd8c56 0x173c4a985b295ff)))) (q (q (q (w 0x166c57685710aea 0x1a0444c833c95db 0x16341524b018d36 0x2c1607181529607) (w 0x123235ec4030d79 0x1a04201833d0cee 0x2c1e34d86779132 0xf2a584c3a91345)) (q (w 0xe441e54b0b80da 0x20661c78818961b 0x148445683ab0b05 0xe3c1e34b0f87c2) (w 0x25c61f089709623 0x28ea4d3c3e7134d 0x27541a74a3b8686 0x162a589c557155a))) (q (q (w 0x1840ae4b1583f6 0x26d258cc3cf162f 0x2c0426549b58752 0x1b8637084909603) (w 0xc2cb863d0359 0x7c28180e30b46 0x10ac21685510b9e 0x1a04377867711be)) (q (w 0x4cc09a869b0d3a 0x280c2658b010262 0xe544c640038806 0x18f62b48b008b47) (w 0x133a33bcb070995 0xd841e74b0788a2 0x2c7620d840a9637 0x171c58fc4c10bc9))))) (q (q (q (q (w 0x111405f8a4c9643 0x1452591c35d0982 0x2ec4ff4b2583e6 0xe0c41f4b278186) (w 0x19a45754b298a22 0x1a1c364466991d2 0xa7a574cae90cd2 0x2b0a595c3490ac6)) (q (w 0xec41a74ac386ae 0x2cbe201842c965b 0x2a661ae882b1531 0x22f2598c4030855) (w 0x100c50848bd8b36 0x3ec0ad4a1181ae 0x123448584309667 0xe3c4564b358806))) (q (q (w 0x2ce61c783ca966f 0x2b5259dc89d05c9 0x22c45774b3d897a 0x2cfe212834e95df) (w 0x22c25a0c16d1421 0x2d0e26f84dd08fa 0x160a4f6c0d513d9 0x25325a2c34f076a)) (q (w 0x9d44804b4781b2 0x17642de85829693 0x295c5184b4b8ac6 0x17d434e4b4d8806) (w 0x20c0af45f58996 0x132c49f869e969f 0xe0c0ff8534927f 0x2d4e097849096a3)))) (q (q (q (w 0x2d5601680bf0361 0x69a5abc35f0889 0x127c3994b59813a 0x2d7624e8b0096b7) (w 0xbca5afc7a10f26 0xbfc55a4b618422 0x2d8e2378444956b 0x280a50ec4ab1439)) (q (w 0x3cc38b4b658806 0x2da610982f696cf 0x2b3a5b5c05f0365 0x2d9a5b6c49d1122) (w 0x131c3cf88db08c2 0x2dbe12d823e96cf 0x21125b8c3070ba9 0x15541af84450836))) (q (q (w 0x225e44b8ace96e7 0x123a5bac4611541 0x1cca247c4cd1136 0x127c5434b7782d6) (w 0x2de617d8326950f 0xbda40dc38f1035 0x1d9a5bdc2f3052a 0x2df63cc800f001a)) (q (w 0x2bf25bfc0930799 0xcf457584a50942 0xcf620188990d02 0x126424d86810cd1) (w 0x12dc3c9869b0806 0x1be42f281750982 0x1e4404980850e9a 0x2ba2334c5690f2e)))))) (q (q (q (q (q (w 0x100c24c849b0b62 0x130429b8793053e 0x1e4433483cd0792 0x171c2b484970f2e) (w 0x15a43cd85110f42 0x12743d08aad0f3a 0xe0c1b383450892 0x1e4a14fc37d06f2)) (q (w 0x1d943c888ad1602 0x14fc2f243678f36 0x1be40ba83670786 0x1444049874d010a) (w 0x96c05343678f36 0x5d40bb86f90f1e 0x1d343c9867702c6 0x178c26284c10a6e))) (q (q (w 0x1e441b383cd0792 0xe141be84490eca 0xde41c18511053e 0x28fc3c643678f36) (w 0x54409387328cd3 0x5d426586a50c46 0x24c042874d0df2 0x11243cc884500da)) (q (w 0x19de14f8379068a 0x28040a8838b1059 0x226410982f30246 0x1a9434d878d0c46) (w 0x276c26582f90602 0x90c12e878f02ee 0x178c262858b0e9a 0x1e7443987a10cee)))) (q (q (q (w 0x112414f83670ad2 0xa7e1be83790706 0x1d340428b410df1 0x1e4c422806d0126) (w 0x11fc23584bd0e2e 0xd141bc829f0f2a 0x2a4a14fc4490f32 0x280a1b3c59b093a)) (q (w 0x245be4677893e 0x1e4c5bb8002905b 0x127426284c10e9a 0x1d943c884bd0f2a) (w 0x120a001c5e30892 0x1e6414f8aef0982 0x120e2f1855713aa 0x16f42738a851301))) (q (q (w 0x155c58984830a42 0x178c00187a110e6 0x120e2f280038f32 0x166c4c88af90679) (w 0x1be454d878e867b 0x20ac38b81870312 0x14641b6833d0f26 0x1324374881f0b66)) (q (w 0x12741b38a490b9e 0x1e5c3b287910f32 0x1b8a19ec59b0892 0x1cca4c8c5cf0d7a) (w 0x1e4c4c889db8952 0x166c19e87951356 0x15442ac85570f42 0x264600184490f32))))) (q (q (q (q (w 0x296c01b80cb0225 0x2a8c0d68627019e 0x1014200828b088e 0x6bc2c8859307fe) (w 0x1acc332863b0c0e 0xe4c38b8a910d62 0x1e443cc89ab08de 0x88422487970eca)) (q (w 0xde2cd85d30b9e 0x61c38b8b371531 0x9b45bb86f90e9a 0xc043ca878f06ce) (w 0x237c4ed85d3006e 0x184c2fd88990dde 0x16cc36e86d30daa 0x16244d4851909f2))) (q (q (w 0x16c44c8859b0b06 0x15b414f84490f32 0x1e342e387a10006 0x2b0201bc4830b96) (w 0x1e6401b879f1622 0x24c3a640378006 0x1af434d84cb16ee 0x171c3d0849d079a)) (q (w 0x2b242908a3a8227 0x44c3ca84771362 0x120c00184490f32 0xf32089c0370f26) (w 0x16442718517046e 0x14642d986d30dde 0x166c2c185891352 0x100c089879f1322)))) (q (q (q (w 0x171c3d080370f26 0xa7c22487990906 0x2d6c31e40038006 0x1e4404286f902ea) (w 0x1e54262874d0eca 0xde2608793097a 0x1c5c12d811f014d 0x5d40b8878f0df2)) (q (w 0x2d6c31e816302ee 0x1d343ca8793006e 0x1e4426284bd0982 0xc3ce84490eca) (w 0x44e5ad8b00806f 0x2d7201bc0370bc9 0x11dc3c9879502ea 0xd3c41f86f908ce))) (q (q (w 0xe3c29f80850e9a 0xf1c1e68b7f0f42 0x1e6c01b85e30b8e 0x1e64001879d0ad2) (w 0xa7c22487650f22 0xde18089448007 0xbca0d6c25f0479 0x120e2e583678426)) (q (w 0x2db4500878d0246 0xca417c85e10f42 0x1a9434d86631132 0x15fc3c7818b099e) (w 0x181e1e8824304ba 0x8f431dc5450bc9 0x24c4e1838b0c0e 0x1e54262880b0892))))))) (q (q (q (q (q (q (w 0x108c1f686f907d2 0xa7c00183e1069e 0x13142f2463d8f32 0x1c5c0c48b6c8d63) (w 0x90c12d847b0f1e 0x1e843c6823d107e 0x171c2e585450a7e 0xa7c26383fd0bca)) (q (w 0x15a43cd800307a2 0x24c4228349079e 0x13143cc863d0f3a 0x33c4f484948c7b) (w 0x5740af84030246 0x1e544d584d70f26 0xf3c1a4838b0c7a 0x1e642628093108a))) (q (q (w 0x1cca26bc0030892 0x10b4344862310be 0x1c5c0b680d70806 0x1be423284790f26) (w 0xc22483eb1172 0x18f626b874d0f32 0x127409a8adb0991 0x171c2e587a10f1a)) (q (w 0xf44224838b0bca 0x27fc4c08b5e8d67 0x54c3c680cf0b96 0x133c352862310a6) (w 0x1e441f686f902ea 0x217e27c83d10eca 0x1b442f808507f9 0xa7c22486b3079e)))) (q (q (q (w 0x1d343cc80031016 0xd2431e879509ae 0x153a359c41b0846 0x172c109885f89ce) (w 0xeec429878d1323 0x25f433449db80da 0xf3c1c5860716b6 0x1a6c311889913b6)) (q (w 0x1be40ba84cf0d4a 0x1e6c2b4879d07da 0x202c1e884490d66 0x135c3a687990006) (w 0x181e211863d0f2a 0x23e4334c57f0479 0x4d448746b38426 0x2264359878d13b7))) (q (q (w 0x5d424e84cf0d36 0xfb44c086f90f42 0x27a61e885690f3a 0x1c5c17c86b90e65) (w 0x14d42b3847b0bba 0x7e42bd822b040e 0x144428b85470a9e 0x1e64001880b053e)) (q (w 0x108c1a484d70e9a 0x1a9445f878e8af7 0x8f4267824304b6 0x177429c82f916ee) (w 0x202c1e8844913aa 0x124235cc4230f32 0xff2524c4c91136 0x12743d08b130d72))))) (q (q (q (q (w 0xa7c09a857b1492 0x1e6c201834907a2 0x108c1dc83c113d2 0x135c3a6863d0f2a) (w 0x112400187991016 0x181c26087930bc6 0x94435c85668847 0x1acc11e854f07fa)) (q (w 0x108c3c6821311f2 0x1e5426b874d053e 0xee42f183490c7a 0x108e00186070782) (w 0x374201898d0929 0x1c442284c10f26 0x205c09a806d00de 0x188c44c878d10a6))) (q (q (w 0x12dc352869b11f2 0xf8c3ce86f902ea 0x210c1c983e10762 0x11243b28799069e) (w 0x135c3a68003053e 0xe31e87950846 0xf3a1d8c2530479 0x79c12044238116)) (q (w 0x15ee10a84d79316 0x181e120850f0a9d 0x132214ac2950bb9 0x296c39944c9893a) (w 0x242446f86890bf6 0x112431ecb310d06 0x1e4a35cc00306a2 0x11243cd835d0c7a)))) (q (q (q (w 0x171c3d0800306a2 0x26a231ec5cb0f1a 0xfa451d855908da 0x26ac35c87929087) (w 0x178c14f87991086 0x172c3c685c70f42 0x18f42b4879d09f2 0x26a42a8833c9087)) (q (w 0xa7e3cf829f0f32 0xc0428c89570f1d 0x237c40f85d30b66 0x135c34e869f0a76) (w 0xa7c1e883bf0992 0x2b041af879f0b36 0x11243cc86b90f26 0x13e42e5878d0006))) (q (q (w 0x127431e85690f3a 0x171c3d088430f2a 0x152c11a8588853f 0xe3c1f085590796) (w 0x15a4273879d053e 0xa7e2f1863d09f2 0x15a43ce84e7157d 0x17843d0433d8f36)) (q (w 0xbe424b849d0b32 0x1b1417284910b22 0x1a2434185fb1212 0x1e5409a8b310806) (w 0x81c3c685e5097a 0x151c2a688f909c6 0x1d341ae879306a2 0xf1412044c9934a)))))) (q (q (q (q (q (w 0x18f629c850f0bca 0x1ae659884031219 0x12f43ca8135093a 0xd743c983510892) (w 0x84c3c685e50006 0x15743d0863d0a9e 0xe3c4d2874d0992 0xc14f8449067a)) (q (w 0x132646e8832867b 0xc19e83bd0bc9 0x295438b433d853e 0x1ae424f87950cf6) (w 0x1a243118733024e 0xd4422487931662 0x2c7c3cc833d0006 0x1ac43a64003853e))) (q (q (w 0x902001c29f0006 0x35c467429f8062 0x11dc56489b0867b 0x1ae612f823e8c7b) (w 0x1792419c1db0a25 0x22f2421c5890a76 0x226c24648bd8602 0x10aa467c4cb1137)) (q (w 0x20b246ec4951216 0xfac26e482d8f32 0x24360be873291f3 0x8fa4abc00309bd) (w 0x7e40f349e9810a 0x29560ed823a9493 0x2a1617980c105dd 0x2cba548c22d0b11)))) (q (q (q (w 0x2a6634d8a938d02 0x2a6e16382cd1059 0x1cb2551c12702a1 0x1fc1e64adb8302) (w 0x2b142e24ae986be 0x26dc2d789be958b 0x16444a782a68b5f 0x11124a7c5c50b32)) (q (w 0x24a221ec43d16aa 0x11124dbc1c304a6 0x40c3bc49bf963a 0x2bbe05e81b495d7) (w 0x270c43bc8770799 0x24ca57cc35f0aaa 0x207c2da493386ba 0x2c7e1088aa895fb))) (q (q (w 0x2cde0d981b10481 0x2be6049810315f1 0x2c625a0c25d034d 0x147c4ae4b198112) (w 0x2d7e13a82a296b7 0x2dde17f817f0651 0xd7c2aa841b0889 0x23f647e82e296fb)) (q (w 0x1c525c0c0fd02b5 0x145a5c1c71f01fa 0x26fc2234b8586ba 0x176c1da84b2937f) (w 0x9d42ca4b878bba 0x2e2e273854a9713 0x13c42798ae50fe1 0x267c43b89fe971b))))) (q (q (q (q (w 0x10d4422487786ba 0x8cc2b344358836 0x14005810c971f 0x254e4a985d09723) (w 0x144a1acc359131d 0xf9c1b2498f8a42 0x166c23085f69727 0x2e5658484dc8bef)) (q (w 0x160a5cbc37906c9 0xeac2a74b998a56 0x38c2164b9b8a92 0x1d440ba86fc973b) (w 0x4943a14b9f8f76 0x132a5d0c7b10ebe 0x156c2a44ba38956 0x2e9e25c84d8974b))) (q (q (w 0x2e6c2a48b8f05e5 0x9541278008971f 0x95412782ac9753 0x34004876a9757) (w 0x3bc4ba4bad8f5a 0x6cc0d8823a975f 0x280a5d8c00d0012 0x1645314bb388a2)) (q (w 0x2eb2531c23d0476 0x13144ba4bad801e 0x2ede5428a62976b 0xbca5d8c00f1761) (w 0x343394bb7976e 0x1d6c007875b0012 0x176c21285ac9773 0x254c2da4bbb8bbe)))) (q (q (q (w 0x34007876e92a7 0x1dba5dec7bf0012 0x166c4ce4bbf811a 0x2efa5e1c4031783) (w 0x4740af4bbf810e 0x16da5e2c4c31512 0x4e43b7482f905e 0x89c1784bc7826e)) (q (w 0xa641774bc985ee 0x7ec0fa823a9797 0x6360c68a6e979b 0x2eca5e7c3510a2d) (w 0x264c2d64bb38806 0x2f4610682409327 0x15225e9c565136d 0x2f562e3820d0abe))) (q (q (w 0x2f5e105898905e5 0x16aa5e5c2931795 0x127c3a345ab9326 0x4dc3bc4993893a) (w 0x57a5ecc7a90272 0x2f125edc4bf0322 0x12a43da4bc581e2 0x1d14230870e97bb)) (q (w 0x2f860ef8aba97bf 0x2f8e3d4849f0e69 0x2e025f2c5570b09 0x425c0c4c3026e) (w 0x2f9e0468081010e 0x23d25f4c08d02c1 0x77c1594beb820a 0x2fbe24e87a097db))))))))) (q (q (q (q (q (q (q (q (w 0x200a5f8c407069d 0x166c2cf87890dbe 0x273425c4bf389d6 0x1a1459749cd89b6) (w 0x29c1d9806a8d0b 0xbac12043b3813e 0x84c5e542eb8bca 0x2fde109854e97eb)) (q (w 0x2fe61a183450971 0x274a49ac9931269 0xfdc1a749d397f2 0xb411f4bfb87e2) (w 0x94c5dc4bfd804e 0x22c42594bff84b2 0x2e92600c425075e 0x8c411d4c03841a))) (q (q (w 0x9ac5dc4c058456 0x12ec5b14c0784ca 0x155c540898096c7 0x176c60085de9303) (w 0x300629085849503 0x176a604c06d0479 0x302e2e485a9062e 0x175c56b4c0d8aae)) (q (w 0x2c522ebc52d13be 0x1d6c4058ad78a5a 0x271c26c45d78bae 0x1a8456e84ce962b) (w 0x1c440c483270cc2 0xb4c0fd82f90ea2 0x14b42e485dd059e 0x17062eb85c10892)))) (q (q (q (w 0x1d5c4d883ef1695 0x17242eb875b0b82 0x7ec4b8858a87df 0x14b41f789df0b4e) (w 0xfbe3ad8c0d1772 0x28d22e0c5a90b89 0x22c42ee85e10bc6 0x28d609789588baf)) (q (w 0x2d2e3968add85fe 0x1d342eb87570312 0xb2c15c87510e22 0x16a43ad82990592) (w 0x2b645dc85c10a56 0x2bc22e0c3ef0e9e 0x2bc22ebc75b1162 0x171c2ed4c0f8b7a))) (q (q (w 0x1d444b28a869823 0xd3c2b18c110636 0x303c40584210e5a 0x16f45dc85d70eae) (w 0x1d3c3ad852d0a56 0xfbe2e0844907de 0x17043ad880b10e5 0x22dc267452b87de)) (q (w 0xbe44e387570316 0x11243ad8a8113aa 0x1d442e3837d07a2 0x301c134857f0dea) (w 0x2ee45f288730486 0x2bc21f7c3ef0b82 0xfbe29583ef0b52 0x2a52295c3f9069d))))) (q (q (q (q (w 0xe0c29a45bd897a 0x175e24e84ca8b83 0x1b9a45bc5290a25 0x125c2ef46e788b2) (w 0xfac04283ca92cb 0x116438c49c7897a 0x116438b49d58f66 0x100c5a94c078f3e)) (q (w 0x14018843c981f 0x4040ef80329827 0x11643904033811a 0x114c3f54c1588a2) (w 0x1c7a60bcc150e52 0x8f260cc7d508c2 0xdfe1bf85310b02 0x1f7a298c4030929))) (q (q (w 0x174260dcc171832 0x16c11d4c1d8d86 0x307e1278bb880b7 0x24a2610c41f0815) (w 0x89c119823b03c2 0x16c11f4c238386 0xd0c33d889280b7 0x9a41318bb8984b)) (q (w 0x30a61648bb8984f 0x7e411f4c2b859e 0x59457041f983fe 0x13cc24285c495c3) (w 0x12161a384f7069a 0x1d5a33ec6370cf9 0x215e42b86f50316 0x30b613082671059)))) (q (q (q (w 0x228a617c9ab09bd 0x1d9a451c2ff0306 0x28f2618c0e901de 0x172c5584a3d89e6) (w 0x2b462e48ad09563 0x267a42ec4c310b9 0xaf454d499f8982 0x215e42b8b9e9537)) (q (w 0x30c25cfcc151831 0x13045264c1581e2 0x29d62618a74949b 0x2ba24d3c4c1134d) (w 0x3c1564ae98982 0x2e661f38b98855b 0x6325bec4c116f9 0x72c5e9418d81de))) (q (q (w 0xec610683b097a7 0x2fb24c0c5c71301 0x13043124bed820e 0x2b1e1a38ac68c4b) (w 0x2b2a57ac4c115e9 0x130457c4acb8b8e 0x2c662628b1895f3 0x2c4a4dfc5e3137d)) (q (w 0x1c55e4b138b8e 0x199e19b8666957b 0x1b7a43bc4c110ed 0x16745f946df89d6) (w 0x2fce2388af48b3b 0x2c7a4dbc1cb136d 0x10cc21a4b1f8016 0x10d60c48b748867)))))) (q (q (q (q (q (w 0x1d1a5b9c4c116e5 0x2eb25bac7ed02d6 0x12fc4e84bad8f5a 0x127c0978b6493a3) (w 0x1e1e002878696cb 0x3066018850d1491 0x8f2618c2b51761 0x2e4c4e14c338a8a)) (q (w 0x13d42c24b93934a 0xefc28b4c3589e6 0x7840ec8928986f 0xd441c588dc9873) (w 0x5f439b4c3b8796 0x30fe02f8a62987b 0x14d62898aa50a69 0x2cda552c0f102b5))) (q (q (w 0x216a620c0fb0202 0x22c339485b8102 0xc1c4a24c438122 0x15245cd8566988b) (w 0x311e0078b369737 0x93c12a8ba9001a 0x3400786789893 0xad412a824f1752)) (q (w 0x1a9a5d4c7f10f82 0x1fe4004800d001e 0x141c885e89897 0x313e59787d4989b) (w 0x1f1a628c59b0fc1 0x84c5db4c539302 0x107c2204c558b96 0x316605d813a98af)))) (q (q (q (w 0x174a62dc20d0475 0x10a450ca7f1142 0x2140514387870e 0xc4c1888bb08147) (w 0x16241dd854698bb 0x318629c858498bf 0x2eea631c4bb1529 0x16ac5714bbb8b92)) (q (w 0x12a45134c658aca 0x3400781b6944f 0x14d2633c4f10012 0x9f41564c6983c2) (w 0x31b600781b098d7 0x1d12637c59b100d 0x18a432a4c718952 0xbcc030813a8cab))) (q (q (w 0x301c3c94c73950a 0x2c6e0488b1a98eb 0x31de49c850f0791 0x139a63cc3910a9d) (w 0x1f41204c7b9236 0x31fe0f084e698fb 0x1522640c5c90bb5 0xde44d14c838b96)) (q (w 0x2cba4d1c441088e 0x2f2c1424c8588b2 0xbdc02c8988990f 0x322e0ef82409913) (w 0x1522644cc8905dd 0x2512646cb9b0462 0x95452a46c38d86 0x319a648c213191f))))) (q (q (q (q (w 0x2e0a649cbcb179a 0x1c525c1c4290206 0x24391800d001e 0x240d94c958e46) (w 0x155c6084c97801e 0x25ee2e3897a9933 0x25ea64dc5c905dd 0x3c00680090366)) (q (w 0x1b1c30f4c9d98ce 0x326e18a8c9a993f 0x2ec2650c3151901 0xb2412e8ca3986a) (w 0x81c11d4ca5859e 0x171c5714ca783a2 0xc7413185850b7e 0x1c7a571c557194a))) (q (q (w 0x1de2654c0e301aa 0x32ae006800f0012 0x32b635181810021 0x32be0c0817d0de1) (w 0x1cb2609c5e31825 0x1cd2658c12f026a 0x35c3d34cb3824e 0x1e4a65ac7190e9e)) (q (w 0x32de654871701ae 0x32e60b681710e05 0x32aa65dc00d0021 0x2433c4cab8fca) (w 0x32f63f8800d001e 0x2b8265fc3ed0b15 0x38c15348299052 0x2b860928ae09983)))) (q (q (q (w 0x161a661c1930665 0x5bc1934cc587da 0xb8c0288208998f 0x3dc0d94cc985c2) (w 0x100c5c44ccb81da 0xe0404c80409713 0x13dc27985c48083 0x333612d83328133)) (q (w 0x333e17782ab0475 0x228618684a91141 0xcca668c0810359 0x6444404cd384c2) (w 0x26ce0e489b29103 0xaca59dcb3b0925 0x192c0a780cf118a 0xb7432c81f50c36))) (q (q (w 0x5bc14482fb16f2 0xb5e191810f05ae 0xdbc08bc0cb022d 0x17c42f386710c0a) (w 0x54417284cf009a 0x186c325860f0d42 0x198424f849b0932 0xc9c21a86590cba)) (q (w 0x231606980d102de 0xb741b681e9114d 0x17742cc829d0b76 0x133c24b849b0932) (w 0x198440f86a10996 0xc8c2d885e30cba 0x125c4ca85dc8b77 0x91c03948a78bc6))))))) (q (q (q (q (q (q (w 0x179c2f585ed0c06 0x28fc06880d3009e 0x188c44c814f02a2 0x5bc26586a50d36) (w 0x34e036823e80e7 0x188c16e815103ea 0x229c2ee86dd053a 0xcac1218073092e)) (q (w 0xc0417e87e10b76 0xc8c2d885e305f2 0x1f5c3e4816f021e 0x231440840738ee6) (w 0x1dcc3ea8073064e 0x2e7c0b787c90fae 0x16c409a82d7021e 0x1ddc1ea89f680e7))) (q (q (w 0x180431483410072 0xbfc17e80cb0c12 0xdcc00b80b30672 0xcac27581f10832) (w 0x444216842f064e 0x19642dc85b7022a 0x186c40f860f1196 0x1cc06b89e30c3e)) (q (w 0x16c45cf813505ae 0x297a00bc16f021e 0x3012039c793196e 0x65c0ae40b383c2) (w 0x1ad413d41f1897e 0x16ee18485f285af 0x75a2f6c1e3146d 0x84464441d7803a)))) (q (q (q (w 0x180610687748be7 0x8f2301c08102b9 0x78c445460f842a 0x1ad624e84cc8c53) (w 0x222a453c08b0479 0x77c11f48c58116 0x76c45b49958122 0x28de092873a916f)) (q (w 0x2de612c82530ee9 0xb8a5cfc3fb0b15 0xfac26f4a37946e 0x5a439d4c89897a) (w 0x192c32c832719ab 0x1e4c13a8301146e 0x28de3d387b90eaa 0x33c66bc12311f5))) (q (q (w 0x192c4b582e319b3 0x137a66dc2751176 0x337626283e90322 0x1c0466fc17f0e75) (w 0x17c4454ce18102 0x33960e882a899c7 0x338a673c6b1146d 0x338e05d823d17fa)) (q (w 0xc041938cdb0cb1 0x33a63c987b919b7 0xb8c327864512d5 0x57c0ae80cf0246) (w 0x9d4674816319c2 0xc0451b8ce70bc6 0x28de3d387930f72 0xa9a673c1d10475))))) (q (q (q (q (w 0x193432282e5194e 0x168a674c61d0c3e 0x133406d80e1009e 0x1a8440b88531402) (w 0xb8c32885f90d26 0x1cea2d1c49d026a 0x1dcc2d18ceb860e 0x22322d1c79304ea)) (q (w 0x6741998ced9312 0x2632677ccb700da 0x12a451f85d50aa6 0x36c070806f0e76) (w 0x1a4c371881710a6 0xb8c328864b0bf2 0x96c3ee8701026a 0x33c63c9877304ba))) (q (q (w 0x17e440b8cef10a5 0x168c17187d50ca2 0x1e4c13a85cd026a 0x9d43aa8cf10f4e) (w 0x1e9c67587a70f26 0xa8c1138ce68b47 0x28da673c333111a 0x5ac39d45a38b46)) (q (w 0x33be0b3873a99d7 0x23fa678c25b0e02 0x173439d8ce7024a 0x9d419982f90f4e) (w 0x1d5467887a70f26 0x168e51b85a302c6 0x4f448081d1135d 0x1cec06780e9060e)))) (q (q (q (w 0x63c44489d702be 0x23fe04984c50f4e 0x9d42fd86c10e75 0x1ad61ed86b499cf) (w 0xb428b85410481 0x2744438810d005e 0x1a9435a87d5032e 0x24c35888ff19ce)) (q (w 0x1f742d185690fb6 0x28dc12d870104ba 0x339e3d3879304ea 0x33ce327864516bd) (w 0x8fc10381d105c2 0x1cec1838093047a 0x168c3c987a704ea 0x1ac42d14ce799ce))) (q (q (w 0x2ec5c8813c99eb 0x24c47f815d02be 0x9d42f18ce702c6 0x1e4c51b85a319ea) (w 0x20438045a38f4e 0x28de1ef867a91ff 0x2b400c836b12b5 0x174c1d080450832)) (q (w 0x5440a784cb099a 0x1a843718149028e 0x194432586170bf2 0xc1c09284ab05c6) (w 0x4d424e8aaa808b 0x93c1498774815b 0x2f920a3c33304aa 0xa452443a18a4a)))))) (q (q (q (q (q (w 0x2e462b487da9493 0x1692673c49f16a5 0x302442944138826 0x30262b287748b4b) (w 0xbfc09289590f25 0x1d543d387b90e76 0x33d63dc875519aa 0x136a67bc4c51111)) (q (w 0x2ed223bcaaf08ee 0x338c0ae4aaf81de 0x11e45fd4ce382be 0x1f8223cc4db09ba) (w 0xb8267cc5a315aa 0x33e267dcb5f194e 0x240a67accf5098a 0x2a5a67ec6a50bf6))) (q (q (w 0x192c4814cff8aae 0x2f92680c3290cb2 0xb1c0394d038406 0x30266818c089a0b) (w 0x20a2683c55f0ee9 0x341c166871f1836 0x1e4c2ee85df0b32 0x1cec0928d050fbe)) (q (w 0x168c3f087d519d6 0x1cea414ccf50f4e 0x132c352862315c2 0x125c3c9871f1836) (w 0x171c5404d058faa 0x159454b85891a13 0x5940394d0b8fb2 0xc6c16687749a1b)))) (q (q (q (w 0x1cc3f08d0f863a 0x33ac414873b024a 0x168c67a8cf90bc6 0x1d52039c7d50f4e) (w 0x33e40398829898a 0x32dc6748ae080e7 0x1dd439d82cd0e3e 0x1e4c17c831b063a)) (q (w 0x33e425e807295c3 0x19c064814480e7 0x181451f898d067e 0x36c070806f0bce) (w 0x226409289fb02a2 0x1a6c39d86230c32 0x3414266810f0d4a 0x1e4c3b987c919e2))) (q (q (w 0x93c3ba8289092e 0x1f743ea83db04aa 0x20a412d870104ba 0xe4c47440c9897a) (w 0x54403785e70966 0x20c4311845d08b6 0x109435280db01c2 0x176c2668aab0b32)) (q (w 0x342c3ee8d0707b6 0xb1c16687010eea 0x49468783330332 0x1f246758d050e76) (w 0x178c3c987730fae 0x33e403980c9092e 0x1e9c2d187e119ea 0x33e441487df0faa))))) (q (q (q (q (w 0x275c5708332828b 0x51425f84d30eaa 0x1e9c67c80730192 0x1ce67a85a30fc2) (w 0x1c7a064c4c515a9 0x1cec4eb82d11a1a 0x1cc67a87a70eaa 0x1ce2d187e10192)) (q (w 0xd3a0a2c1830e75 0xcfe2c48931076a 0x174a1c9c4bd1109 0x26c426f45a3893a) (w 0x1dce33281ae8c33 0x165a3ebc5a712e1 0x1b3c0d785930826 0x155c2c444138d5a))) (q (q (w 0x1b3e65b87548d5b 0xcfa442c19f11f1 0x112426c433f8842 0x275e1f4858a91f3) (w 0x1dd24fdc8b109b5 0x1532570c2b90586 0x1a2c2314ce9841a 0x8c42a644638c56)) (q (w 0xfcc295468b844a 0x14ae067881687e7 0x226446f8a5b0e75 0xc9c32c865b0c96) (w 0x1ee43f087a70602 0x1f543dc814519d7 0x33d614c85da99e3 0x8ea67cc2591a05)))) (q (q (q (w 0x340e129820d1872 0x1dd467ac29d19e9 0x1f642e385571a06 0x25ea67cc07319f2) (w 0x33e46784d0389ce 0x127c2664cf98fba 0xbfc19386610d42 0x16241e8873b1a0b)) (q (w 0x1e9c15c8b791812 0x1f543ee8cf900e6 0x902604ccf10f72 0x1c7c03682b70c02) (w 0x1f6c0f0801710a6 0x196430d81fb0ad2 0x17943d382430656 0x179441480730b8e))) (q (q (w 0xb043ba46018b8e 0x8ec38f820d056e 0x15a43ed81e1002e 0x1f7c30080730f4e) (w 0x179441485c70bca 0x3ac44540178b8e 0x33c400b87b88c03 0xf0c48d40179812)) (q (w 0x8342a4854d09ce 0x171c2f28ae10abe 0x5e678801700e6 0x162a0eec20303b9) (w 0x5a1fcc52307f2 0x5e3dc87d5028a 0x5a0a2cad519d5 0x11e20a2c145097a)))))))) (q (q (q (q (q (q (q (w 0x33543aa44798336 0x5ec39d4829897e 0x1c0423c8ae18e3e 0x5c0a287d919be) (w 0x337c3dc4c098f72 0xc04372886099bf 0x1b9624b87b90f4e 0x338a430c2c515c1)) (q (w 0x1f7c372824319c2 0x33543aa8c0910c2 0x5140b187b900e6 0x1b9600b84bd0fc2) (w 0x5c3dc88291811 0xfdc4404829828a 0x1d5438f8701097e 0x1cec0b4817b02fe))) (q (q (w 0x1f6437288291162 0x5e0a280170f72 0x16520a2c49d1011 0x6c415945958806) (w 0x31ac0078009001a 0x20a604882408dcb 0x1d0a430c525197d 0x1652440c7410ad2)) (q (w 0x203c0a84ae18dde 0xcd419c84309813 0x1b40e8823e99ab 0x234c5184ce18486) (w 0x12745a648d381c6 0xc3e32a830e969b 0x31f232ac08b1315 0x8b46004c7d8426)))) (q (q (q (w 0x100c53f4ce38466 0x33c6639854c99d7 0x1a12294c5290a29 0x94411e4cf9893a) (w 0x32dc06c87109a0f 0x76411f4d0b8852 0x325a687c2571a1b 0x13d46404c97801a)) (q (w 0x232c5974c8189ee 0x127c4f04d118c3e 0x3409d4d138e62 0x157c6784d15801e) (w 0xc6426285e3041e 0xc6418b8caa99e3 0x39c2f5860a9a2f 0xd4e33a83529a33))) (q (q (w 0x44a33ac3910a99 0x1b92089c7650f22 0x19d268dc2c1056e 0x152210bc5e3042e) (w 0x19d62f18c67192e 0xd34259c4b31191 0x1d8a68ec5e30696 0x16409d4d1f893a)) (q (w 0x348e09387429a43 0x34961568c9705ed 0x178c64b8d1505ed 0x2d3609a8b4c9a4f) (w 0x250648189411711 0x240a694c3d10f05 0x237c52d4d2b85f2 0x34be32588991a5b))))) (q (q (q (q (w 0x34c627784eb0b65 0x28b2699c49f0e59 0xe7c5354a2d893a 0x2942535c5cf0ba6) (w 0x1c09d4d358ab6 0xab46934d37800a 0x240078cba9a4f 0x34e630580e69977)) (q (w 0x251a135c26b10c1 0x62c3794861861a 0x3ac3394d3b8306 0x34fe1658bb89a7b) (w 0x109e21084270241 0x34004800f0d45 0x28760c18a1c9a83 0x1a626a1c55914a1))) (q (q (w 0x35160068009001e 0x351e13a84030b2d 0x1b8c4a24d4989c6 0xfb42c44d4b8c96) (w 0x353e45f86ca9a9b 0x2f3a6a8c27511f9 0x188c0aa4bcf83a2 0x1cda6aac6cb1aa7)) (q (w 0x127c39b4d5782d6 0x356e11985849ab3 0x1cd26aec225192d 0xc746324d5f82d6) (w 0xbdc1898c969ac3 0x5426b1c5e305e2 0x22545514d65824a 0x5d43794895893e)))) (q (q (q (w 0x2dd43b14d6782d6 0x1ed4429876296eb 0x359c56d86f49ad3 0x359e183890295b7) (w 0x19e633c85690d31 0x344a6b5c1670e79 0xc4c6694d1382d6 0x19344848d2c99a7)) (q (w 0x5c438d4d2d8c3a 0x6243884d6d82ee 0x5ac3874d6f82ee 0x5f43964d7182e2) (w 0x35126b8cd710e22 0x11843d94d458fea 0x35d61308cc29ae7 0x32ea64dcc971935))) (q (q (w 0x61c3794cbb8e0a 0x3502657ccaf0e1e 0x35d26bbcc9502fa 0x13043ba4d75863a) (w 0x1cac23088089af3 0x35f62608c1a9af7 0x1c426b9cd730e31 0x114c3f04d7f88a6)) (q (w 0x48c5584d818e56 0x360e52d872c9563 0x36160ba81870e21 0x361437a81710de1) (w 0x361e22987249b0b 0x3626393817d0e85 0x35dc64a817d0e7d 0x1f7c62885d29aef)))))) (q (q (q (q (q (w 0x7246b04d8b8fc2 0x2cbc46688169ac3 0x1df43e68b5c9b1b 0x4d43da4b5d9006) (w 0x36461a484889b1f 0x364e07f8107036d 0x18e26cacb910fb9 0xd6c41f46398722)) (q (w 0x13e41ae8b8d1652 0x293420f8a8e86b7 0xd74222483f86ba 0x365e49c854c9653) (w 0x31b6006800918d9 0x157c2d5831d15cd 0x16b2573c5c7063a 0x32ca4c2c98518ae))) (q (q (w 0x350262bc15110a6 0x114c3ee4d418e7e 0x114c3d34d998e4e 0x114c39d4d9b8e32) (w 0x1d458b4d9d8e1e 0x367e0448876962f 0x356e1318d5b0665 0x27c05283810085)) (q (w 0x81610283868703 0x310a020c0230081 0x3cc5c143878126 0x310e1508d0a9707) (w 0x22125bfc4c516fd 0x2b8c6b04885897a 0x2b9e0e48ae69a17 0x24a2564c34b1591)))) (q (q (q (w 0x7246324929986a 0x29a62768a6898cb 0x2e3a41fc4c1107d 0x5ac0224b8f8b96) (w 0xd6e260835a808b 0x63c443c4c3110d 0x27460cb89d09ac3 0x309242dc4bf10b5)) (q (w 0x30d419f4c25868e 0x22560b58894867f 0x152417784f50559 0x325c177492f925e) (w 0x40407d81b29b43 0x1f7463789b89b47 0x1bca6d2c727100a 0x8ac64b4da7893e))) (q (q (w 0x326e1568c9a9b53 0xb8a33bc12f0ced 0x15a43f34dab8bf6 0x36be10e82e09b5b) (w 0x1ea4201899d0e79 0x1d0451387249b63 0x1fa2495c92b1006 0xad46554a278ad2)) (q (w 0x137c52284869b67 0x36d60808bb4890f 0x1d1a6dbc9d50f4d 0x12a439a4db9825e) (w 0x36f60b686f29b77 0x1d0a4fec9fd0e21 0x312a6dfc75f02ca 0x36f26e0c3130622))))) (q (q (q (q (w 0x36c26dec9fd02ca 0x33543e44db18b36 0x37161198b9a9b87 0x20026e3c12f0e81) (w 0x6d26e4c8050ad2 0x36b43f44dcb8502 0x172c109892e9b9b 0x2d762b48b5c925f)) (q (w 0x201c3a18c450f61 0x132c34e88df16ba 0x306c0b18dcf926a 0x11443d44dd19b2a) (w 0x373c6ca4dd38f4e 0x373c2288d949b9f 0x2f0e5e1873c9b9f 0x373c3f68db10fa9))) (q (q (w 0x2d7440f8da49b63 0x306c49a84cb0d3e 0xaf46e88dcc96bb 0x373e6e4833118aa) (w 0x14d42a083310475 0x373c198c1e10bca 0x93c62a4dcf8576 0x2a4c369492f925e)) (q (w 0x32d422c859b0a36 0x1e9c3da87b10f5e 0x1f6a28dc7b30e32 0x1e9e2b4875d1256) (w 0x1d7c3a18d2d14e5 0x1f7438487271742 0x1caa495c7a7100e 0x146a549c70f188a)))) (q (q (q (w 0x139c4978dc91256 0x67c0cb819d0576 0xcbc15d83311b9e 0x30d42ad8bb0865f) (w 0xaec12e82b51252 0x1622495c32f0a37 0x2ec41158541186e 0xad411d823f186a)) (q (w 0x24ac2f281e104ba 0x1a9a197c32f0576 0x15a46a2492b8116 0x95419182b51752) (w 0x32bc6d8492f849e 0x96c6e48ba19b9a 0x31a415a8c66986f 0x1d5a12ac24f04aa))) (q (q (w 0x34b656d87031ad6 0x30de12a82bd186d 0x37340408d7116b9 0x26246e48d951742) (w 0xc8415e8227116a 0x2a5461b89c50666 0x9544974b5d865e 0x2e860458c4c925f)) (q (w 0x24c3af8dbf1421 0x26243ee872700da 0x11645494c378ad2 0x36924eacd8b13aa) (w 0x2754374881f0ad2 0x30dc22484db092e 0x24c3d349d585f2 0xc844ea87ff1312))))))) (q (q (q (q (q (q (w 0x271454a8b5d1b92 0xcbc49782bd0666 0x17942a0823a8643 0xaec1908c6903c2) (w 0x27146514321925e 0xcca3d3c2bb04ba 0x1e9c0e582631846 0x1f82190c32f0642)) (q (w 0x1c9a197c7ed08a2 0x59439e47a79b7e 0x27565ef873c925f 0x8d65c582350795) (w 0x2a4e3d885690f5d 0x201c5aec5691005 0xabc35487e69847 0x12a411d83ff0bee))) (q (q (w 0xc1c1068561133a 0x1d0465e87250b36 0x30de27387f10f5e 0x17dc15786a90fd1) (w 0x2674254823b07fe 0x25124cec20d0ac2 0x2ea461b4ca39b76 0xaec15e82b50646)) (q (w 0xc1c127899c9753 0x1ec43a187271a8a 0x2ea42b487f518de 0xaf415a8a950642) (w 0x267661184e70576 0x204c5d4c49d15d9 0x32f261bc5690fce 0x26746e44d6b8ad2)))) (q (q (q (w 0x267415d8330933b 0x362e09282e28663 0x89c4464d95860e 0x954199823b05d2) (w 0x267419881e10bca 0xba62248a7a84ab 0x952198c4a91889 0x15045c2451b8a36)) (q (w 0x146c0f0823b0bca 0x2b54190825504ba 0x1cb40bc86f484ab 0x32aa190cdbd13fa) (w 0x146e3ba8c4b08a2 0x20143ee84510fd1 0x35c4658c84933b 0x374c3d949fd8c3e))) (q (q (w 0x5d60ba84b6988b 0x369635a883710a5 0xe02307c0770c1d 0x1d42114c23d0452) (w 0x1bf21c0cd6d1ade 0x15a43e14187830e 0x62c5f34d6f8f82 0x62438a4bbf977e)) (q (w 0x139c1098b8e97cf 0x84c6468a62971f 0x2e3e2738b8f0b96 0x15245cd82331509) (w 0x2e3e5c785cb0426 0x24e26d8c5690e49 0x8f45c583cb0462 0x36f610a83910116))))) (q (q (q (q (w 0x36fe4c9891d1541 0x30de2b48c371005 0x1c9c180849d0869 0x2a4c6b78c37100e) (w 0x30de54a8255098e 0x58c0788bbf02bd 0x373e07c88f4977f 0x200a506c0811419)) (q (w 0x2a7a6e8c5691752 0x60c3a14dd5893a 0x201c63783011baa 0x2a545498d6f1ba2) (w 0x31455d4dd184aa 0xadc0074dd78566 0x23d4272834f0ac2 0x15a46de83550fe2))) (q (q (w 0x375c0ec844509ce 0x30dc07c84490882 0x9546e88451002e 0x23ec3af48f5952a) (w 0x1a6424880c3026a 0x168c3718dbd1132 0x1ec46378301093a 0xffc47a87c3100e)) (q (w 0x114400b80f90882 0x30dc12a8dd10892 0x127c34248f5952a 0x37460418160986f) (w 0x2f1c6abcd570ea1 0xbc414081b29bb3 0x3e430042f185e6 0x376e09c872c8c03)))) (q (q (q (w 0x1a8a69ec0f11a79 0x61c38d4ddd826e 0x58c55289cb030f 0x19cc69e815a954b) (w 0x5f438d4d3d8e2a 0x58c0af873701e2 0x110400b4ddf80b2 0x1c526f0c44908a2)) (q (w 0x1c3a6f1c0bb0c02 0x373c38a4de581e2 0x84c14082f69b9f 0xf3434d8a4a9bcf) (w 0x237424a83511132 0x2bea46ec5e90716 0x1a9434f8663103e 0x15e42ba877e9497))) (q (q (w 0x23d22baca4b099e 0x43c16e477f95aa 0x23d66e781bd0382 0x355c0c181770e59) (w 0x1f040bb875c9497 0x34f60c48d3c95f7 0x19ca6abc5c70a9d 0x2f9a6e7c76f02ee)) (q (w 0x23ea5dfc76f177e 0x13c5ad4be781f6 0x205c24985b90032 0x188c44c881f10aa) (w 0x1a6c34f82fd05f6 0x4d426584350d4a 0x12542c7850896b7 0x81c1c5835105ce)))))) (q (q (q (q (q (w 0xf4411e83cb079a 0xcac267824319c2 0x17ec44c86af0d42 0x1b7436986db0cc6) (w 0x45a284c06d0b72 0x20c4352859f0c26 0x1bc01c83dd099e 0x19fc2ff86090be2)) (q (w 0x19ac31583410ce2 0x64284851f0a3a 0x126c09a8855102e 0x288a01ccb5b0932) (w 0x125421584cf0716 0x186c48488cb0d36 0x45e429861d0c3e 0x13944158af5069d))) (q (q (w 0x14262738c7887bb 0x372228ec08710b9 0x4e4353458f8efe 0x18c57b459f826e) (w 0x19fe20188ce8bff 0x152a357c49d127d 0xe4404583cb0cd2 0x19a62c784e7042a)) (q (w 0x1dfe2cd83011ba9 0x1dfc45248319006 0x16ca42ac76f0ed6 0x1a0440f8b3109fe) (w 0x1274265869b0d3e 0x11443d787b50b36 0x1bbc4b1859089ff 0x132c501869b026a)))) (q (q (q (w 0x24fe1c58a2090bb 0x242434d8495099e 0x1b4429861d0c36 0x217468f813511ba) (w 0x217620183510a06 0x35a409a806d11b9 0x1a6c265849d1a3e 0x2cc434486810c46)) (q (w 0x114442a8be710ba 0x5c201866909fe 0x1f0242aca9504aa 0x13fc22888551062) (w 0x13fe54a8255002e 0x9640ec8c5f047d 0x155c4c088c9001e 0x125c33f48318b8e))) (q (q (w 0x151c1c581b31062 0x2f4c2e3855712f6 0x95400b845109fe 0x139c2c78669152a) (w 0x19fe35787b489ff 0x205c00c804f1a31 0x1f4c6b48a3f16b6 0x166c4b187c70f12)) (q (w 0x10a41508be715e6 0x226435286230156 0x1a7c40f8d310d36 0xdc40148318996) (w 0x1a7446f88310f82 0x2ce201bc67f0996 0x1cac27283dd12e2 0x15b46b4803900da))))) (q (q (q (q (w 0x1e243fe87fb0156 0x16742dc40398fa6 0x163417182fd0157 0x16763e9838b092a) (w 0x2ac17e82450651 0x16741e580850e1a 0x133c2db83d10fa6 0x242440f86590d36)) (q (w 0x187430f861b0c9a 0x2f9c68f81350072 0x126c24e88030f8e 0x95433f8037093e) (w 0x23d42c78a9515aa 0xde27f82550cd2 0x2eb4129855b0b0d 0x1eb46b98869056e))) (q (q (w 0x166c180894a8073 0x15845de40ab893a 0x1efc38d82b707ba 0x1e2c43183dc848b) (w 0x2ac3fe8d7b056e 0x139c12a8461048a 0x73c01c8ad50b1e 0x11142038dd703b2)) (q (w 0x3fc01b84491bc2 0x2a5412a84ff11ea 0x8ea01bc58f0cd2 0x26da01cc25903b2) (w 0x2d8417842458ab6 0xa5614b829485e3 0x1f1a1eec0591899 0x1dfc33f44ff8d5e)))) (q (q (q (w 0x15846df87b48ac3 0x13fe12a8a9509fe 0x378c6f080c311e9 0x13fc2288461002e) (w 0x2a5401b82550cd2 0x13fe18385f4806f 0x17a201bcad5006d 0x1bc22b0c06100b2)) (q (w 0x272c2c3c18b0312 0x16760b18aa501e2 0x56c2ce8d3d0edd 0x16760b1814b1666) (w 0x376409c81831bb9 0x60c0c48de48cd3 0x58c02c8ddf02be 0x167412a8a4a8cff))) (q (q (w 0x1bf22cec255006e 0x1abe69d87370302 0x2efc05d815f0102 0x373a33fc1630cfe) (w 0x214053477f987e 0x11042728869023e 0xd9208fc25f088e 0xf340538831807a)) (q (w 0xe040b1808507da 0x2156263885704be 0xacc0e784f51989 0x215412f8447023e) (w 0x1dfc06080bb0186 0x19fc1c0885704be 0x58c26382550b3a 0xc9a01bc58f006e)))))))))) (q (q (q (q (q (q (w 0x102c2aa411f8cc2 0x2cda205cb7d000e 0x84417b459d8126 0x1dfe2b38b8a8cff) (w 0x1aa242ac05d0799 0xb7242ec92717e2 0x6c40da82b301e2 0x160a0dec1c1037a)) (q (w 0x2c32431c4f309ea 0x6dc5c248698112 0x10f61ae8b23087a 0x1642464c9490ba1) (w 0xe3c4d548dd9286 0x26a42ac89aa91eb 0x265c23588f5115a 0x1b3e62186ce924f))) (q (q (w 0x189445683910879 0x25260bf86f09287 0x1bca4dbc10314dd 0x1c3a510c17b030a) (w 0x8bc03549499292 0x252a117c0a1014e 0x2ae2511c5c50b32 0x64426d4a6f86be)) (q (w 0x4dc09c8698954b 0x2bce4d588aa9573 0x10742128a4d145d 0x21c2212c46d0132) (w 0x2232438c9d1021a 0xd3a16dc33305b6 0x9cc14849d18fea 0x4e44cd40c7818e)))) (q (q (q (w 0x40c0478a2a84e7 0x252651089488523 0xae01580270889 0x1bce0b981690de5) (w 0x1a3c515c1350921 0x32e43ab4af5902e 0x2b3a57bcd850e42 0x5943a84b0d8cc6)) (q (w 0x1c3a591c7370e36 0x3544084b5b82de 0x6143814b61998e 0x2ee22c3c5870e42) (w 0x162c2c4852d0ab6 0x1b661d786d896fb 0xed61d783b51351 0x2efe1d4868b0db1))) (q (q (w 0x1c1a05ec0bd0505 0x130c55b42838496 0x2d6e0b48b5a956f 0x137a5e9c3f709bd) (w 0x1d5a5f8c3f70336 0x292c3dd873d02d2 0xfe612f83f89887 0x1a9257fc34315fd)) (q (w 0x61c3dd4c4d9b56 0x67c5e941878b0e 0x161e65882e2833f 0x1bc2426c84d0f85) (w 0x5ec0bf871504e6 0x376c4cd8a2097a7 0x52c5e9870f0d46 0x1c440bd872c9337))))) (q (q (q (q (w 0x57c03d89489443 0x2e0425d899b0206 0x2c8c5ad8a209337 0x2c8e23784de9443) (w 0x145a294c1db0a51 0x2eda1b1c36303c6 0x2f4e193824305f2 0x31e61fb819509bd)) (q (w 0x32e6396817f0de9 0x1fa25e9cbd30655 0x1d82662c7430306 0x26a2663c7eb02ee) (w 0x346647585571502 0x1b02379c6f31971 0xb8a198c3310ca6 0x3fc0d946539a96))) (q (q (w 0x21ba65cc2b317da 0x21be0f082b304e2 0x34c62f18bcb0dc9 0xac40da80270481) (w 0x9c6454d3d8502 0x32dc367874c9917 0x240618389008d9f 0x2cea65bc16d0df9)) (q (w 0x23342184b3b825e 0x1d0418387ae919b 0xa601481e69a97 0x2ec26c2c89d16a5) (w 0x8f26d5c2cf0592 0x32ca524c23b1492 0x3492659c14f102e 0x31cc2a74d159a2a)))) (q (q (q (w 0x20dc4354d258426 0x1304015843c906f 0x376614e82d49b7f 0x376e429880f1599) (w 0x10961f284251171 0x2dde0928c0916ed 0x2d5a492c0ff1249 0x11025abc4c1020e)) (q (w 0x2c0854c098982 0x2bc4ad4ddf800a 0x15945484417882e 0x6960d280a692b7) (w 0x3002548c5a71471 0x13045944de38ab6 0x444057814e9653 0x2c61f40af81a2))) (q (q (w 0xe3c2ae854c81a3 0x12742464c3f8b8e 0x37a60ef88469bcb 0x6d6414808b0369) (w 0x37ae14080bb05ed 0x26e26f6c0370f89 0x26e6642859b11a2 0x12325b4c5cb16d1)) (q (w 0x145a6f7c6831212 0xbac0b04df183c2 0x40c07e876e85d7 0x37d646681549be7) (w 0x232c1548bcf0861 0xee449b4bcf8c8a 0x4944694df78bc6 0x9d44694df984ea)))))) (q (q (q (w 0x177614c85dc9bf7 0x12526fec5e30b52 0x18f451c468f8d1e 0x246234dff8a42) (w 0xec61d88c47801a 0x380616982cb192d 0x25c41a78a511475 0x16fc6084b999732)) (q (w 0x239a2dfc6ad0afa 0x9d43d84c118486 0x115c43c84ac9c07 0x38163118cb290f3) (w 0x381e38d80d90f1d 0x886110821d05c9 0x10c2595c4b11655 0x31e44fd4e098806))) (w 0xe0b832a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14564114486),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,117660630597718),(20,1035927981128999055),(21,999917878961627271),(25,891813342204723335),(27,74961887318280646809296993),(28,132503433461929),(32,114910240563337),(34,2535548817783202240660741470543901),(45,11812520075),(57,117660227911766),(76,16711983320),(81,936845489248239752),(85,4612231007312976240672),(86,37782510891627869292978198),(87,86448526675461624815624211),(89,130307631538349),(94,12483715223),(99,1032477053826651004975223906329),(100,2072735),(102,121508115685522),(104,11812429963),(105,11812519951),(137,55009888365154212403134496),(139,36888044494666713761447073433597984782),(143,235299850911776),(162,1135043453593067613),(163,7896075761641877405782),(186,12987016787981636984849),(195,1008911879848984609),(198,999886538719502471),(207,8302034751047320739985),(210,4543774792309250200227002212008072),(214,132502560841870),(215,23757373539),(216,91819019944070),(217,94018043199622),(218,806237802928947343),(219,124804368777350),(221,14905419600110310195234),(222,74960485190077466081837190),(223,95117554827398),(224,99515601338502),(231,136355079839911),(235,1324114368224616471),(238,127008761110697),(243,1035927981128999046),(248,1013416029702013070),(252,15637749902),(258,128103306305670),(260,163830185680906),(267,129757338886283),(272,1414190210337841178),(276,435807186068978857755702050950),(279,62871669612198455084662920),(282,8707899152764954558641),(290,136355616964781),(294,277328793864097631546246447120),(298,136354341593271),(309,132506654679185),(313,1013412731167056011),(317,1639371844329504812),(321,8486150854381987700785),(322,9224218816401273946282),(323,102266662445202),(328,118208171556999),(330,1139548159443640499),(335,109412816633991),(342,1026919683100868776),(363,1819515829424324652),(365,623996740321928747607938826392),(372,999917324843294803),(373,8191196633127495843982),(376,9224218816401340842118),(391,2515266397298923014271456770277404),(400,86871620321313),(407,9298167937122211668057),(408,563016477834625053),(414,26599578080260235488075790),(415,1085489020795486384),(416,14794739153262386675778),(425,1765467133854670854),(428,1085489569477017735),(429,1117024664487215319),(433,127008761372807),(435,137451571470490),(442,128452205653182433972502536),(443,132506990485703),(447,8597218681173321253006),(448,864778000075071521),(451,9799065630),(454,181424519471114),(457,132506252411040),(464,1139543212379472041),(472,1085492866602827918),(473,53199082463660704275710088),(474,74962293182703810289180872),(494,1035949974448464011),(503,9335174030106943537182),(505,1085492868750647441),(508,132506654941329),(517,14429634695),(521,123324084749819052225364018),(523,16617236399593237087901235419493253126),(529,122059348295819),(530,75264487735110471641653457),(531,8154420235271450837128),(537,1026940026482221198),(538,4464548965583463874585),(542,8523395679932774432902),(561,2434136767347830231678982132613144),(571,75264524628598619127906464),(572,8412728729588269785233),(576,1121521666105114777),(577,12617998490),(578,1121522216330772632),(579,614086269754220192650973413528),(583,29319845695903474919931930),(601,9335178527112991244492),(602,16913268957),(603,12987016787981636993041),(612,12654903332112488210463),(619,1035927981263011974),(626,999917329071677587),(627,1884387),(639,309521583406471141105158324253),(644,137454389903499),(653,74961665921321318558793817),(654,968374535870169227),(660,136904701427881),(661,1288112510515544095),(663,1117024664621465768),(664,190221350682650),(665,1117020816129196200),(666,9150666051479267508390),(682,118211594076295),(688,8486502190681817178246),(691,1135039063399170220),(693,27112898662),(698,4464621025927824416800),(701,1035927979383939206),(707,1414217148439945266),(711,74962256289212361784475745),(714,203417436479538),(718,87420973432966),(719,9150427321111833264248),(721,1711436585662947388),(722,10552330337158728777759),(725,9224489064268377325748),(726,136355885252788),(727,623997044287575777868986876104),(733,123617277192009961460531234),(734,1843387),(735,9335174030111037587644),(736,1117024664621359272),(747,1585335794821431328),(750,1139548161054572725),(755,14351864145614343323654),(756,8486502190684971319430),(757,14499438098204019736582),(758,15503999111),(759,14942159955973048975366),(760,15089733908562725388294),(761,1126002723126616203),(762,37783396411922746716946464),(763,4612231007314788188185),(764,3514655),(765,3547451),(766,4612172457770182328380),(767,122059750727819),(768,6752197464743073595478),(769,999887088878043281),(771,9224412479432728854670),(775,11812348043),(776,3514649),(777,3547417),(778,3416349),(779,3514653),(780,75264044999740253590356128),(781,3383583),(784,7896075762191498395706),(785,3547423),(786,118761685909639),(787,14647165183078376472610),(788,8523359624193090076758),(789,14499591248083033849922),(790,26576027750),(791,12550717579),(793,30225064149931420949954570),(795,3350827),(796,122059079426187),(797,14899830955),(798,9187564043776204480729),(799,26307592294),(800,176475576131606),(802,3449143),(804,3547447),(805,3383611),(806,3416379),(809,37783396389387154447810586),(810,11409891467),(811,80273610948675),(817,3547457),(818,3187043),(819,3689727158897085054986),(820,58035339139943329654644769),(821,14647165200672710262850),(822,3219811),(823,14942313105852063088706),(824,15052993570294320398402),(825,711649014735487006),(826,8707890146113576337576),(827,3579064712150798041117),(828,1080990364205138054),(829,1026944424662892697),(830,2711851),(831,1126002723126460555),(832,3383639),(834,3579082729849721454614),(835,3514711),(837,137452510912685),(838,2842945),(839,157785422118938),(841,3514715),(844,1080944184179867760),(848,3514721),(849,80273610948636),(851,1116972981198831736),(852,8412728725739308417174),(854,139104395854000),(855,105562780737569),(856,2048159),(857,1085482422718914702),(858,12987070839973862440977),(860,132502292406414),(861,8412728725738905755798),(862,15238010518356749910103),(863,109412615340170),(864,1414199006430904349),(865,1670904189352116284),(866,3416435),(867,3449203),(871,963870386419859479),(872,1441187618846146589),(875,122059079401553),(876,132505983885488),(879,2454431560583041301546289728946210),(880,3394570222326268510222),(882,68915671624575129729958038),(883,4464634531228745654297),(887,3383667),(889,86871082803233),(891,238047958810646),(906,684627416971264024),(920,10551929453568162258973),(933,563009332015751197),(947,819735405792378934),(949,837749804301860922),(951,864771402066083904),(952,5050916748228279694518374927654944),(953,26106183779),(954,963869287847886934),(956,1008886590141939808),(957,7822338331537795268742),(959,76171182108817096629911722),(961,72846488431799447537066016),(963,12483518599),(965,1135006073687965820),(979,1080950782188978209),(1003,9335174032310597877969),(1029,125359158403281),(1030,122059348320398),(1031,2629919),(1032,1445673074652561430),(1033,9150621011629736509529),(1034,1396163716932059167),(1035,1288061931168718870),(1036,122059549188238),(1037,14899847313),(1038,157784281055264),(1039,3449209),(1040,3088705),(1041,176479737380968),(1042,4464634540573453582368),(1043,1008908577555079195),(1044,11409866887),(1045,1026940026482163865),(1046,819754099772031030),(1047,4464634536726975152160),(1048,69521130730605173451858054),(1049,127558852821161),(1050,1035930175721955355),(1051,13023838195441448722446),(1052,2892091),(1053,8855473062466563088465),(1054,8855148803293056737310),(1055,134705678319831),(1056,921139227927490594241308688466),(1057,1085489569947058347),(1058,8412715216040072102030),(1059,12550717582),(1060,131948912320605),(1061,10551929455768729026591),(1062,1080969471201878075),(1063,94018847850526),(1064,68916963040788673358667911),(1065,1288061931168718862),(1066,999913480110260363),(1067,1008911880251637793),(1068,1013431975237787790),(1069,123705729663121),(1070,8412728725738905321619),(1071,137454390165674),(1072,4612231004564196950045),(1073,16175112400),(1074,109962371203209),(1075,68916963067816319242608790),(1076,122059750629515),(1077,10551974489564368805902),(1078,1139548161054187691),(1079,571983612040409045366091284506),(1080,557137702331033461370897154182),(1081,139104396050640),(1082,132506990739681),(1083,1040456872677785742),(1084,168796671290074395025922142542957067337753),(1085,127558852821175),(1086,1139548160853295306),(1087,19647258394216945615552526),(1088,16108011548),(1089,37782916796576829731733536),(1090,123709823656081),(1091,968361891486441614),(1092,122056529404058),(1093,963850593868234838),(1094,138551150198956),(1095,2892097),(1096,1445708812874547232),(1097,8892344075504450085024),(1098,436893146400661518),(1099,309517654212968340240143351840),(1100,3383643),(1101,194069976989770),(1102,2842939),(1103,2580767),(1104,4612208481068501950493),(1105,29319845686888028321480733),(1106,1134987379708313724),(1107,11812552843),(1108,1139536065151606993),(1109,1139536065151565984),(1110,127008023118026),(1111,1139536065151107225),(1112,1139536065151606984),(1113,9335178522163108225184),(1114,127005875372202),(1115,136904701657257),(1116,125359426797777),(1117,3383607),(1118,4612231002365173915680),(1119,1950094376806252576),(1120,2629943),(1121,176475307556886),(1122,963850594203779158),(1123,2810167),(1124,4612208495362153349152),(1125,3449175),(1126,1292580927314640918),(1127,3579082729849386254368),(1128,3088727),(1129,3209981194294905790490),(1130,139101174341792),(1131,127005875388566),(1132,1396148323769171990),(1133,9150593984536427307062),(1134,176479401689170),(1135,3416445),(1136,999887088878043275),(1137,999901932352168075),(1138,8301854576272678551606),(1139,11812552863),(1140,14315123807345938333762),(1141,139105000005820),(1142,1004406083547349131),(1143,9224218816401340997766),(1144,8191196629828960985235),(1145,16779059415),(1146,1026944424662982859),(1147,12550799526),(1148,1013431976714698841),(1149,10671571094),(1150,2213875031463086571546),(1151,963857741028966416),(1152,309502843506551433487194472470),(1153,1414163272303042586),(1154,2048225),(1155,9335137994166656278737),(1156,3416411),(1157,2842967),(1158,819708462119526425),(1159,190221686333466),(1160,1135030815182258288),(1161,132506654916777),(1162,1013431975707672735),(1163,1139543209829310624),(1164,127558852591799),(1165,127005875323022),(1166,138542827675707),(1167,132506252058790),(1168,2398292919958622093326),(1169,123151745015835),(1170,8191327264458348617875),(1171,74962293173694961699971280),(1172,9150670557827942449320),(1173,1116972981534376056),(1174,9224218816401341063338),(1175,1008859095303970841),(1176,132505715417264),(1177,594281042588206540237015482510),(1178,16913268829),(1179,137452511010989),(1180,1135039063399211180),(1181,1080987070167130256),(1182,206716575621208),(1183,122059078901835),(1184,4280036471257505914906),(1185,1040453574210543824),(1186,1711436585998450748),(1187,4612231004564197179424),(1188,83572547919905),(1189,4612208486566060326944),(1190,3394592755169422950422),(1191,616564265231091863081573466134),(1192,1126003273486385203),(1193,4612231017761222754364),(1194,4612231017761222754396),(1195,8302034746647998890038),(1196,2398346977999168208922),(1197,1139543210836074669),(1198,2028404384168011861222355525255174),(1199,206716306915413),(1200,1693419988130209817),(1201,1135043456143368222),(1202,1139548160517439581),(1203,999913476620140679),(1204,1666400589724663858),(1205,170428262178838),(1206,4611978784842451255318),(1207,1035927981263085710),(1208,132506453704913),(1209,1414162722278686746),(1210,999887088878010503),(1211,14020088509751603503133),(1212,137454121345163),(1213,139104396001450),(1214,12550799502),(1215,1139548159443116093),(1216,139104395952309),(1217,1666385743700254775),(1218,9150688564528863936662),(1219,1139548160517701813),(1220,12684992654),(1221,11409891470),(1222,2804242887868810346502),(1223,1121528813870399654),(1224,15436693691),(1225,16912228445),(1226,12282364039),(1227,132506252443864),(1228,104883207119021259148984352),(1229,557138004341028356951873429537),(1230,9150666047630171045977),(1231,127008023068814),(1232,864759852227338299),(1233,68916963067816319242567830),(1234,13960298655),(1235,132505581207753),(1236,74962293209726508034818248),(1237,1026944424662982860),(1238,864795044787683505),(1239,11141374091),(1240,1121521666642092236),(1241,136352328163480),(1242,1026942225236975816),(1243,8191322730618527293575),(1244,563016479713468438),(1245,1693422187488927769),(1246,14832787602),(1247,1130521717258764434),(1248,11141234827),(1249,13557612703),(1250,106115020226720),(1251,15101149329),(1252,1135044010866049236),(1253,8191075032088930558091),(1254,9298172445126060310688),(1255,74961702850856956909060248),(1256,1080980472493310064),(1257,1135030816055304352),(1258,1117015863091470364),(1259,132506722246832),(1260,132506252296327),(1261,1558296054444023839),(1262,1013412731167121555),(1263,136905573990569),(1264,1292586425544015904),(1265,10551929440923711389721),(1266,15235342503),(1267,3394534208372723671062),(1268,11812520081),(1269,9187491980683735875734),(1270,2029367045683685826574),(1271,1441220604597633053),(1272,1121528813870252208),(1273,132505110650929),(1274,931027632500442595834974445600),(1275,29319698112917294823981078),(1276,29319698112917294823981070),(1277,76472970819354883301900448),(1278,1292599619347537945),(1279,127008023134358),(1280,1558314197057093658),(1281,3579082729849385910298),(1282,522471439019425866),(1283,109960827576454),(1284,3394597274164025049110),(1285,139104999981261),(1286,999886538719543441),(1287,2029367045683685834774),(1288,3247018787734728941582),(1289,37782916796576828725092377),(1290,1139536065151377561),(1291,9187577559523492823249),(1292,1589839395724034140),(1293,4612208486566060097565),(1294,563003285641371677),(1295,999917878962176135),(1296,105563720712225),(1297,616564265231213465769741877280),(1298,8486502192335044608202),(1299,131956428562528),(1300,999910178085257351),(1301,1558296054108479519),(1302,1585386374235430944),(1303,616567892894588977933727752392),(1304,10551929453568162258970),(1305,1067476821644869837),(1306,2398346977999168208925),(1307,1026944424662933657),(1308,1121530463808970968),(1309,1035949974448898253),(1310,1080992019110232231),(1311,1558296053571608607),(1312,1013428677173059743),(1313,207262304403488),(1314,1013431976244936864),(1315,132506990280809),(1316,1049465169229775018),(1317,105563720261665),(1318,127008090284242),(1319,1418702609883824188),(1320,1121528814205984976),(1321,1126002723126591515),(1322,127005405561001),(1323,157786093273114),(1324,1558309798674849818),(1325,14021083914122044071965),(1326,14020088496555785945139),(1327,2176963516271499100182),(1328,12618009843415447429145),(1329,96768433021074),(1330,563016479780904989),(1331,849303340732224389175256293408),(1332,33853944717761840547381292),(1333,63140865388219903148654454255768895554),(1334,111838256409773803523727442),(1335,999917878961758343),(1336,113650464570084781338320918),(1337,10551929440373620023313),(1338,1013428124329910414),(1339,4021727996733640753158),(1340,1085473625619144864),(1341,999917878961684563),(1342,132506721845421),(1343,1558314196050108445),(1344,76473782525637020488368316),(1345,3039579),(1346,1126003273486385299),(1347,3579064702804949336093),(1348,972895731106177177),(1349,9335178537559157080281),(1350,1441205211435073561),(1351,999917878962192582),(1352,9335174030110903435477),(1353,131956831895610),(1354,1818811),(1355,132506990485680),(1356,194069708595222),(1357,106114416058422),(1358,9335178537559492624596),(1359,37783211944482009621430304),(1360,3579082729848245288992),(1361,1288047087694618638),(1362,8302034753247350349977),(1363,8523395679932774801543),(1364,9224214310052061986962),(1365,29319845686869884500394006),(1366,139104395927753),(1367,87971601784967),(1368,106115422855195),(1369,8892357587952868188320),(1370,1589806406549372957),(1371,1040450275608092807),(1372,8855279415932480438384),(1373,837770147146154130),(1374,1040433780786192519),(1375,137455128559821),(1376,1121521666105204940),(1377,136904701657289),(1378,9298280537015480721624),(1379,1135044011470029001),(1380,1085495068646342861),(1381,139102986518701),(1382,1441220604597854240),(1383,11806479192865622065184),(1384,1139547609687875765),(1385,842273746773524627),(1386,2072798),(1387,136905372598441),(1388,139104932995241),(1389,86871083065377),(1390,292766415063351325),(1391,9335178535360200933549),(1392,227056936476722),(1393,139104932995265),(1394,127558852821207),(1395,139104865493165),(1396,118211459817607),(1397,67707778714526292569571424),(1398,4612231016111217016920),(1399,98416425255046),(1400,139104597450972),(1401,9335079445721561792672),(1402,3394570237169742635030),(1403,1008893188151312417),(1404,125358755274887),(1405,8486367051903113371681),(1406,231455318769768),(1407,15034196169),(1408,252569087859940504999859339296),(1409,1396180211485564950),(1410,10551929453568162258958),(1411,12987052816778589241376),(1412,1026942225639629000),(1413,122059750981647),(1414,15975443353523980730400),(1415,1121528813870309581),(1416,122059751006406),(1417,1139543212178481356),(1418,72846193360510996046348500),(1419,8191268687422998847627),(1420,108862389870731),(1421,127008492830855),(1422,14564352146),(1423,1126002723394896011),(1424,2072791),(1425,8302034750498034417817),(1426,1044962120431968425),(1427,127008022683795),(1428,127008090284182),(1429,9335178537559492665549),(1430,1067478470241165512),(1431,188022394642454),(1432,188022394642502),(1433,8191178615430451511443),(1434,414378999440523286),(1435,80273879416966),(1436,122059751006350),(1437,3394534208924291514397),(1438,2072801),(1439,1103507267864068296),(1440,8892339547162119700624),(1441,76473745596118427655340192),(1442,72846340947973834312122568),(1443,3394592755169422950425),(1444,2213875031462281166870),(1445,5829463893707281661982),(1446,37782510923153068228083743),(1447,999887088878010513),(1448,1117024664621359281),(1449,1558296054108479517),(1450,116009685147786),(1451,118761685704839),(1452,8265082702908995412120),(1453,83567246057503),(1454,138553901154417),(1455,170428262178854),(1456,19647258425742143007178777),(1457,1013428126947156118),(1458,3579064714899577110557),(1459,74960116147105199498666038),(1460,12550815898),(1461,94018647244934),(1462,37782510891631169639940128),(1463,106114013339790),(1464,14020088505352482938909),(1465,1026938922607952007),(1466,1135030262003892257),(1467,160950038533970314825782403086),(1468,1085485170021507158),(1469,1126002723327918234),(1470,75264524538501884481355806),(1471,13960265887),(1472,968376734960574611),(1473,968361341193633816),(1474,127008761372838),(1475,9335178535359328452796),(1476,1666395639640449079),(1477,129757808771242),(1478,15369691238),(1479,1135039062929588411),(1480,126458199416918),(1481,8892366589103600558214),(1482,564568668182818492454092210336),(1483,1035947225669755014),(1484,75264524664629065414262996),(1485,9298285045013019984042),(1486,12617969311018801094687),(1487,1085495068646047889),(1488,126458737115275),(1489,12987070831177165439005),(1490,1126032413161791658),(1491,76170628670472686065549516),(1492,563016481458888792),(1493,8412584591307698479250),(1494,837768498281513018),(1495,999887088878035079),(1496,1026919682899542184),(1497,4464548965584940040218),(1498,87971601760391),(1499,1126003273486434474),(1500,810742502202261534),(1501,9335169523759611076788),(1502,864790096045736000),(1503,1126032412826509485),(1504,563016479378202653),(1505,8264704361502197080123),(1506,7933045808232840503438),(1507,7084391984856363483200),(1508,1126002723126616218),(1509,137451504312490),(1510,1392809),(1511,1042415336882693115867868577814),(1512,11611193486),(1513,11807042209896701894688),(1514,16980394157),(1515,1126002722790916238),(1516,8264857502583775559738),(1517,1013397337601654926),(1518,1135009366920347677),(1519,1116976276981882908),(1520,837770146072379527),(1521,123157785321530),(1522,139104396050608),(1523,100615985512595),(1524,999886538786652295),(1525,7932924197847889428614),(1526,118209782366343),(1527,1135007168165814326),(1528,8302034751047320412305),(1529,16711868617),(1530,16778748085),(1531,137454121730235),(1532,16913244361),(1533,1026944424327389329),(1534,11812397191),(1535,1085466478122352670),(1536,1121528814205984944),(1537,137455128559789),(1538,15906218150),(1539,9150404799260976144438),(1540,118761685926038),(1541,1139547610761617589),(1542,1139547611097161909),(1543,1558296054444023837),(1544,11409809457),(1545,1130522268155568263),(1546,716156463526002742),(1547,1117015863091470423),(1548,128106460790951),(1549,1117015867252736089),(1550,1670904189016703036),(1551,7121253957702868254750),(1552,16443400338),(1553,138554573111420),(1554,8892344075503443116185),(1555,8892199937224012447774),(1556,9187347838004714782750),(1557,1121502421631352862),(1558,7121262966551994310710),(1559,68917073752784360993030304),(1560,8412584592956764553384),(1561,138002333827214),(1562,16175112368),(1563,3579064714897765146646),(1564,74962293209725405503029415),(1565,549708248927772503640134795290),(1566,864744459064320025),(1567,16980222122),(1568,824246153117810826),(1569,123158188507169),(1570,9150593984536695742522),(1571,1026919682631073934),(1572,1026926829993599118),(1573,1116991675178483832),(1574,1589803657770450970),(1575,12618581870388051640342),(1576,1135024761962668118),(1577,8892321541011289374784),(1578,12617998512),(1579,1288131750157082638),(1580,86871821705354),(1581,11812577446),(1582,8412584596256037666984),(1583,9224457534122512220303),(1584,1085495068780265643),(1585,15101255867),(1586,9335178537559492362413),(1587,124806650757288),(1588,9150666051479267631272),(1589,8412557571359201657000),(1590,1026919682631073959),(1591,1135039055613829232),(1592,136347831435357),(1593,9224286370945775779998),(1594,9150548930945954291766),(1595,5111761502976456159723668949491854),(1596,8302034751047320461457),(1597,124806852067470),(1598,102815478456455),(1599,15235211431),(1600,139103590383803),(1601,129757540212906),(1602,1540297598852866070),(1603,1126003273486483626),(1604,123709554950289),(1605,100616723685511),(1606,9298285045013020025002),(1607,127006546411689),(1608,127006546550953),(1609,1126024713963143338),(1610,810742502202212376),(1611,1026919682631098536),(1612,139104597450940),(1613,76472970675220451356410024),(1614,9335137994163635978408),(1615,3039519),(1616,1139544861982597307),(1617,14020363234277547540538),(1618,136905372475564),(1619,11811512359),(1620,963853886832238615),(1621,1008905284121591904),(1622,5387097863744826122273),(1623,83572548182049),(1624,10603683867),(1625,1288131750157082646),(1626,7896044219949998620695),(1627,7084198277837396107289),(1628,7932924208294927843466),(1629,810742502202146832),(1630,1035926881885814886),(1631,132506721845393),(1632,1396163716931960863),(1633,869298093987979409),(1634,1080987063387955233),(1635,9150593953745940783137),(1636,11585897383967863488556),(1637,968367938397724810),(1638,106115489857681),(1639,9224218816401341022378),(1640,132502560956561),(1641,869297544030847121),(1642,188022327369750),(1643,10671538203),(1644,10670530583),(1645,5866627601131146502176),(1646,1085491219751231641),(1647,963875879145185297),(1648,3288653839),(1649,1121528813870096557),(1650,1396207697397170198),(1651,1558298802887548957),(1652,137454792818861),(1653,1558314196385652765),(1654,138551150198926),(1655,963817601472126993),(1656,139103187722413),(1657,173177041248294),(1658,139105000063157),(1659,10738720922),(1660,4612122915975593197590),(1661,94912114613740613862350898),(1662,1589803657770491930),(1663,139104395796656),(1664,19647258443769187041280026),(1665,139104396034218),(1666,3579028674007930241053),(1667,95119165497486),(1668,9335115476167445512380),(1669,1139548160853024941),(1670,100617126486158),(1671,100616656527502),(1672,157785824878614),(1673,3579064714899308666909),(1674,75566276283484032883556510),(1675,9335061411529963667552),(1676,76473782579687364251680956),(1677,8412557571358731739286),(1678,139103590678751),(1679,1134993974026280990),(1680,86871821664399),(1681,131948911779867),(1682,1126024164274561182),(1683,68916999808162835327156382),(1684,72846488039968137544212512),(1685,1414234190803034138),(1686,123155906691105),(1687,1878228102153723933),(1688,564568062428483457799081492630),(1689,86867928915998),(1690,1121528813870252205),(1691,10604470407),(1692,118477903405421912725274630),(1693,79171347292193),(1694,6899906540716881535114),(1695,9187253260212845617182),(1696,98967590600732),(1697,1121528813870252237),(1698,1080962878159519856),(1699,1666385744035799095),(1700,1666456662535790647),(1701,1035930177266040893),(1702,132506990280849),(1703,1670871199909281824),(1704,270248416926547994),(1705,1950075682826665998),(1706,1670852505929695246),(1707,139103389171882),(1708,105559626588224),(1709,1085495066498539680),(1710,1026919682966642856),(1711,837722860897443871),(1712,968380033428299918),(1713,564568062649862405480688976026),(1714,10551803340134145040398),(1715,11585118260682303971354),(1716,86447494099215536036773902),(1717,1035926881885814897),(1718,864774697848676383),(1719,131956831944768),(1720,86871619936289),(1721,9150422813660022513722),(1722,1139516820207952017),(1723,6641602578040524382241),(1724,1004401684494221398),(1725,9298275989428407902297),(1726,1117015867856715865),(1727,5829855727767865974814),(1728,9298122867041077305433),(1729,114860719424505931408826398),(1730,1418684465659994141),(1731,8486186877131357364311),(1732,1080947480969617441),(1733,11584825526706189361181),(1734,3247018802578203074582),(1735,1135009369000501275),(1736,9150593986187239162008),(1737,1022435325195247754),(1738,11585118260681968443421),(1739,76171551088737315873718442),(1740,8855401009271242760281),(1741,7896044216647773003834),(1742,963853889651286044),(1743,8523422700977024843915),(1744,619038935351226215125623341224),(1745,824252750724522122),(1746,309519165554683262270900936718),(1747,79171347521552),(1748,1067478468093370536),(1749,1121521664494272684),(1750,126458870505568),(1751,11585046203638290464813),(1752,126454038667288),(1753,8265010640366819672160),(1754,100616052662407),(1755,9150548933144977547322),(1756,138546787082267),(1757,102262970753082),(1758,1135039062929555595),(1759,1040450275607961738),(1760,9150454359204419666040),(1761,188030850195478),(1762,76171551088752710647259306),(1763,126450682781723),(1764,136355549855864),(1765,842273747645841542),(1766,131956832206944),(1767,58034269170230913495998497),(1768,999886538786652305),(1769,8265105217604838694970),(1770,4612208489316382900256),(1771,950361788238839958),(1772,1103487474037227672),(1773,4611978784840907743246),(1774,6899798441129537486876),(1775,963857191877664907),(1776,549708853132626086393535012953),(1777,1121528813869990061),(1778,1558314197057159242),(1779,1126002723462004883),(1780,102816619282567),(1781,9224214310601817776275),(1782,614087780911395617997314596928),(1783,188572418850890),(1784,127008761233591),(1785,7932964730244871307328),(1786,26297162157915291007500302),(1787,122609573798061),(1788,3209999211442194341917),(1789,3209999211442194341914),(1790,1139547609889472693),(1791,9187577559523090268385),(1792,1121521663084945561),(1793,1080966172666945587),(1794,1950160895380545558),(1795,7084369463005371957271),(1796,188022327394326),(1797,76472970819354883301564561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404215,get4 s2404215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a449c89313f5 0x17824fdc1350d1e 0x2b0c3bd4e0d942e 0x3c00680090ac6) (w 0x25c469a8a5118ce 0x2a4456c84f70b52 0x218c64e477b9472 0x340a296c8730a5a)) (q (w 0x155c2c4852d044a 0x89414c85be844b 0x232c704422590e6 0x8963bd82248a5b) (w 0x1a842668df71955 0xfa41e883270cc2 0x26245de45bf85f2 0xfb41f488570b7e))) (q (q (w 0x2a042ec84970782 0x169c4ef8a1719ea 0xf9c2f1809912e2 0x90c61a8d148b4f) (w 0x2ef418f83290b92 0xbe41f683e910ae 0x2a46113897a8b7f 0x133435286630b7e)) (q (w 0xfa41f6885707a2 0x2a4465545bf89ce 0x8941f484e70b7e 0x1b4439e45bf8ef6) (w 0x34223bdc7bb0f52 0xf9e1f381cb0aca 0x494172820712f5 0x2a466338bad05fe)))) (q (q (q (w 0x172464082ad1b41 0x133435285fb1522 0xfbc5de8cab1a82 0xfa442b83d107ce) (w 0x2b6411285bf07da 0x32cc50b8c0a87cf 0x133435286230b52 0x219c36745bf87a2)) (q (w 0x30343d44867819e 0x1c844918b6105fe 0x16fc3dd873d0f2a 0x107416582b910ce) (w 0xfbc4b882991c1a 0xf9c0e481cd0b52 0x169c1f683e910ae 0x13dc3eb43e7844a))) (q (q (w 0x1c844918b608b4f 0x2bc22dfc7bb0f2a 0x8941f384970b4e 0x169e2ab8a8087cf) (w 0x177a1f3c0c907cd 0x15944bd8bbf044e 0x219e25f8e0a8faf 0x325a491c21317a5)) (q (w 0x1a1c6424a17841a 0xe3433e82089523 0x86402a8397071b 0xb9c1718a2b092a) (w 0x1b2c36485fb0d26 0x341a10cc1350b2e 0x312411f467d841a 0x2b660b789e29587))))) (q (q (q (q (w 0x311a5b0c5e31791 0x1f640f982371796 0x1d523ecc22d0426 0x23fe0b4817f11fe) (w 0x186c55180930ea9 0x1b447f83290cb2 0x84c17c87d90482 0xb7c31087b90486)) (q (w 0x1dd247fc73b0fb3 0x8ec52a850b14fa 0x29a53ec21316f2 0x3172551c07d0076) (w 0xaf40394bbf859a 0x9cc4454bc9802e 0x1d5425f89dd031a 0xaf438f418d8faa))) (q (q (w 0x9ce39d807302ca 0x1cec0be8bc90e3d 0x95615f825493bb 0x1d544ee87d5097e) (w 0x2712139c07304e6 0x7c24eec16304b6 0x1f540b287550106 0xb3438f873b02fa)) (q (w 0x9cc66989dd0eea 0x1ec04f4bc982c6 0x4e409b806b1116 0x1d5425f89cf1792) (w 0x1c7c0be81650faa 0xb3c16682010e76 0x334c4ee877504ce 0x1c7a03dc16304e6)))) (q (q (q (w 0x5ec0c18169031a 0x1cec03d87b9002e 0x1f540c0873a80f7 0x1d520c6c07b0e02) (w 0x58c39d8167155e 0x1cea139c07b0e02 0x1c04139871f02f2 0x33bc3aa427380f6)) (q (w 0x23c4471888a939f 0x59c0bc87550e3e 0x58c12a80730e76 0x9ce139807b0e02) (w 0x1c0413984bf139d 0x1c0466f818d00f6 0x20740a8407b80f6 0x9ce628882e831b))) (q (q (w 0x9ca380c5250b15 0x3532139c7e1093a 0x93c5db481d84be 0x1dd2478c20b0626) (w 0x17124e7c3110626 0x8c462a49dd9bb2 0xa411d4bc98466 0x6444574029847a)) (q (w 0x11fe23f8bf097a7 0x25425f8c4791162 0x254645d82a30426 0x124a605c6591245) (w 0x1ec6054c0d893e 0x302e03987b90b92 0x84c3ec8a551721 0x254418c83170eea)))))) (q (q (q (q (q (w 0x1e4c2e4873b1816 0x78c41447d980e6 0x12a452c8a1a92a3 0x9c45b481230e76) (w 0x196445d88990546 0x1f8403d85cb1246 0x1cc3c987b90fb2 0x2e6c64884e68fb3)) (q (w 0x23c41098315139e 0x31dc10b49cf8b96 0x222c639808b11da 0x2a142f2815912a2) (w 0x2e6c177814706ce 0x172c47882130ada 0x172c4788b9b09ce 0x1cc2b689cf0426))) (q (q (w 0x18a412042178fb2 0xf220abc13902ae 0x17942698b871276 0x2edc12d88470a1e) (w 0x84c2e582ef028e 0x31cc2a78ca10a6e 0x2a142b681571a42 0x172c177814706ce)) (q (w 0x56454a41578426 0x55c273854f18e6 0x51c14b8217052a 0x273c1b382ef050a) (w 0x15b43ec85cb0426 0x20a4445414780e6 0x18841b38a8500b2 0x172c10988470476)))) (q (q (q (w 0x51c0e8807305be 0x5661e1854e82af 0x84c11d85cb11fd 0x85e0a381d100e6) (w 0x7140e48c7d04dd 0x2a1414280591116 0x172c0ab856d06ce 0x1cc109823b108e)) (q (w 0x51e10b814703a2 0x222c138821105dd 0x55e0e881e30546 0x85e12088291189) (w 0x275a14ac21312f5 0x162a14bc8b10a46 0x1ca0e7c1cf077a 0xd9e0a387dd052a))) (q (q (w 0x300c1098bcb0ee9 0x1f743ef88b70b96 0x254a1dec073028e 0x14642be8bb705f2) (w 0x15440a387dd00e6 0x15fc1dd897c89a7 0x172c10985490a9e 0x2a140ab82168a47)) (q (w 0x22ec46f85d105f2 0x1ee419586590cb6 0x1e4c03d824304ba 0x172c10985490aa2) (w 0x55e0a387dd00e6 0x55c26985230b15 0x1cc2e582130a92 0xef462881470fba))))) (q (q (q (q (w 0x153a0abc3670fc2 0x8f42c585cb0776 0x172c5e542179492 0x1f741098b7906cf) (w 0x1f7410b8072877b 0x1cc1de8213028e 0x29f20abc157028e 0x51c3ee84e706ce)) (q (w 0x1ce03981570426 0x160c12185191049 0x2bf430f41478b12 0x20c26283cc82af) (w 0x1924071896a842f 0x1b4c4fa43678d2a 0x49439943bd8cb2 0x114c54c84ce89a7))) (q (q (w 0x1e742b4879a8a47 0x18860978c0c8a6f 0x136a19fc33f09b9 0xa3c4ae46298006) (w 0x4440f78013043e 0x54c08a832b015e 0xf341bc8b08815f 0x46c01f41ef8796)) (q (w 0xf340fa80970046 0xd5c26f83890a2a 0x8e25e847d0a4e 0x1a6201fca7b0921) (w 0x17240f08a850a12 0x351204bc21303be 0x76404b83170632 0x76414c8d44812f)))) (q (q (q (w 0x89c2738c828237 0x46e0f0811b0466 0x46c0ef85cb05e1 0xaac2e582ee8467) (w 0x286a08dc11b0416 0x1e9c3e1880518de 0x201c15b82b50572 0x46c6a284a90e86)) (q (w 0x2ae404b880703b2 0x25e0ef82330e86 0x18ba08dc6930a61 0x2444234233812e) (w 0x8cc1408699012e 0xc9a04bc0970566 0x2ae433f40af815e 0x25c07d81010d32))) (q (q (w 0x90403b826e8467 0x2044193428f80b6 0x322c02c869885e3 0xca21c4c0970482) (w 0xc443e181691022 0x26245318c470486 0x48c3af82f90fea 0x77c34c80590e86)) (q (w 0x8cc17b838903b2 0x76604b8deb019e 0x1f0c3af817310fd 0x90c5d580870e12) (w 0x8ec69e806d00ee 0x76413e82b10482 0x37ac06787f505f2 0x16469e4077812e))))))) (q (q (q (q (q (q (w 0xbbc17982b10482 0x84c2e5809700ee 0x3fc083869880ef 0x2140f78c88812f) (w 0x37ba0ecc4bd07d6 0x1372119cb310806 0x76625e83eb03b2 0x1eea158c1350f61)) (q (w 0xc4c66743899ada 0x11f62f1824f0416 0xf9a284c8c712d5 0x15141e545279626) (w 0x18be26285e50126 0x8fc60c8545079d 0x1794049862f0b02 0x30645bf4581898a))) (q (q (w 0xae42c0824106fe 0xdfe0e280930a42 0x1ea438c80d90a45 0xdf61be83fc8b03) (w 0x2aaa317c5591731 0x19fe09a89e7127e 0x1e4e1c882150a9d 0x1e6e35681ff10e5)) (q (w 0x1f6606784491651 0x84c11e81f3108d 0x180607a860083e7 0xf22408c0c11a41) (w 0x664054453d8a7a 0x209612982ac8153 0x1d743f381710e49 0x1d5c0b783889117)))) (q (q (q (w 0x148a1c0c3810e42 0x2cbc3dc438987a2 0x23b62e58ba4918b 0x1d5a47fcd990fd1) (w 0xaac120493f9a3e 0x1212108c2110116 0x15a43f842ab858a 0x25761098c8292a7)) (q (w 0xaec1568c6709ea 0x30d213ec47d04fa 0x15a43fa497d84ba 0x13cc43d87f112fa) (w 0xcb417749cf89e2 0x178c23e8c31192e 0x9f44e782bb056a 0x16ac2f18cf484fb))) (q (q (w 0x2ec223ec5e30bb6 0xc6c15d8d1d065a 0x19e2196c47d063a 0x319c12e81b10a6a) (w 0x240078bb1001a 0xcb427a82bb056a 0x1d82196c32d0abe 0x163454f447d829e)) (q (w 0x16ae183849d0cee 0x31324e7c2bd1af9 0xc1c4e78ba30b56 0x1ecc3a2812f1012) (w 0xaf439445ab84fa 0xcb43a285ab02fa 0x2046768ccc8b57 0x58c15e8caf1ae2))))) (q (q (q (q (w 0x4d44f18d78939f 0x132c35286231772 0xaf42628c9508c2 0xaec5d6878b093a) (w 0x1a942fd8d82857b 0x1a7446f869b1132 0x273c15a82bc93eb 0x9f613e832d0b56)) (q (w 0xad6127820d0479 0x78411c83c310bd 0xad41278c5b0bc6 0x78462d423984fa) (w 0x8e615f823884fb 0x2b0c11e822b1871 0x1fa413e8dac8457 0x8aa13ec239049e))) (q (q (w 0x8ae12781cb0392 0x8ac12783c10b11 0x9f42ad82bf04fa 0x9f60f089c08457) (w 0x8ae11582bb1b65 0xad6201849d15e9 0x10ba115c2390455 0xaee229823981b2)) (q (w 0x131444480bb02bd 0x9f45d042bd8126 0x24c26281051882 0x96c0688888857f) (w 0x10be2628193065b 0x158602f891b0ac1 0xe9e1e783a70799 0x2bd22d5c193169d)))) (q (q (q (w 0x2ab4458485f8806 0xfa443188ab09ba 0x28ac2c685a29157 0x242446f82e30b47) (w 0x214c09a861d0c9a 0x2141e649cf893a 0x95425e822a94b3 0x9562868a3c8457)) (q (w 0x1a22286c4f51b51 0x59c37e4a3d9aa6 0x29ee37987370ea2 0x377253ec3491591) (w 0x2b8c1f34a998272 0x8e1f2802287cf 0x23b254fc5cb17ed 0x172c6f348ed841e))) (q (q (w 0x2b2625f8c789587 0x76257ec4c517d1 0x2f244ae419b8336 0x22ae25e88aa83b3) (w 0x2b12431c8631351 0x23ac54049a98132 0x10f6260843c9503 0x266a493c3e9124d)) (q (w 0xc0c063499b82c6 0xc0e1a183b4818f 0x30ba0d5c1ab0c65 0x5a45bb43b58976) (w 0x149e57185268c67 0x16ba2b0c0590ac1 0x70c11440998132 0x16be2e589228453)))))) (q (q (q (q (q (w 0xfac04184c50795 0x21a626288689247 0x1f5a01bc5b1006d 0x13044a147d78b8e) (w 0xc0e1a58302958b 0x34622b0c0050ac1 0x171c2d34b778b8e 0x2de62e58d248b4f)) (q (w 0x22114c2510451 0x2fa25c3c2cd058e 0x299c2164b9181de 0x87c0f5830e94cf) (w 0x90c069421f8516 0x203459683ca81a7 0xc3e097873c8517 0x203612789890665))) (q (q (w 0x326a596cc711011 0x9525ccc3151902 0x12746c0425586f6 0xdee21484cf099a) (w 0x24be6b8892f0e41 0x1d3c3b18b6d0ea1 0x2b7e56f85d89737 0x1f125d2c20d0051)) (q (w 0x92c37a4bab998e 0x2e6c5dbc7510ebe 0x2f260f3823e9737 0x247439a830d0f69) (w 0xef61de880697d3 0x902412c2591049 0xc0444b41b5836a 0x2dc029898c912f)))) (q (q (q (w 0x14342a7401f803e 0x41a940538a8e 0x10c422b86670c56 0x24244658495165e) (w 0x187430f84a1094a 0x609a881715ea 0xfac4918b951911 0xb9a315c4c513a6)) (q (w 0x100c13a8495113a 0x1ee410387a313a7 0xb40818241108e 0x270c58c838b0ede) (w 0x1e3c0ae8123057a 0x1314049815f057e 0x9d448087c69633 0x1cdc0e8850f1aae))) (q (q (w 0x17c4d787a309ae 0xbc3b78bc700c2 0xaf415f878f1632 0x57c067815d0246) (w 0x10c2480c4c50126 0x1362463c2a9118e 0x37fc31e8023167e 0x148425e83e914fa)) (q (w 0x18f613888d68047 0x1afe42381370d7d 0x262c5c5823104dd 0x7ec1374a7d8126) (w 0x27453e820d1633 0x8ac04984c502be 0x34401881b294fb 0x2cfe04988e7047e))))) (q (q (q (q (w 0x24c35f87870cf1 0x41453e46bf8186 0x21a41c88ba109ae 0x2cfc35f800500be) (w 0x4160618093098a 0x4144e183910279 0x202c5a246bf8186 0x8ac03944218842)) (q (w 0x5fc3814017802e 0x1abe357873d0f76 0x269a147c215051d 0x21561aa897110aa) (w 0x8ea434cccd1441 0x1d7a4d3c1f5109e 0x2cfe3ae8a7d8ad2 0x2ee25a2cd710ead))) (q (q (w 0xc44189825b134e 0x58c4348a2105be 0xc441898bb890d3 0x269e12d82cd0666) (w 0x322423c847f1611 0x310a5c5c4bd138e 0x269c3ad8b958336 0x1b62434c16310d2)) (q (w 0x136451983a9046a 0x11b451d43a98bc6 0x26321d4c5e30752 0x124c202839b0092) (w 0x1a4c36385970292 0x193c28281d50c2e 0xc1c36088fd0ca2 0x172c3a782751962)))) (q (q (q (w 0x125c0b187630e5a 0x26c426c8393044a 0x1d243ad874d0752 0x2df2024c75d0bc6) (w 0x12415c81d597fe 0x1cb451089ee8093 0x34bc32d42258ea2 0xb14112839b8cb2)) (q (w 0x1cb425e8a950e9e 0x1d6c45887630456 0x1bcc5cf875e844b 0xc9c28c82430aee) (w 0x198c40f85b5064a 0xc964a286ed0dd2 0x8ac3a8830d12c6 0x8943b087630e5a))) (q (q (w 0x8963ad88b1092e 0x26d445c88ad0811 0x11b452643a9883a 0x15de44e89028813) (w 0x22761838cb116a6 0x1d542de84030e9e 0xcc2204c72d0812 0x2a543a7433184ea)) (q (w 0xea420487610662 0x1d343968497097a 0x1d6c4588763044a 0x14642a889548753) (w 0x1b9a204c58b0b12 0x97420448fd8806 0x1d843b1849709aa 0x10263ad88b112c6)))))))) (q (q (q (q (q (q (q (w 0x271416c820313ad 0x286a204c40904ba 0x255639687511442 0x125c4aa840914f9) (w 0x258c1d4875d0ec6 0xcca204c75b1162 0x25560ce82c7184e 0x255418882cd1771)) (q (w 0xe4a4aac19d14f2 0x299450d844902c6 0x15a43af89550ea2 0x1d34198874f0812) (w 0x1d743968763092e 0x22c44b187610752 0xc3419244098eb6 0x258c204822b0ea2))) (q (q (w 0x22c43b184970ec2 0x2892192c75b0e5a 0x1344236880b1612 0x102619283a90eb6) (w 0x2de2268c3a9167d 0x23b456b8bb90622 0xc941d484e707d2 0x12447948ed89a2)) (q (w 0x2274201807307d2 0x1d8c24b88ed0e9e 0xea43ad872d1162 0x1344112874d064a) (w 0x134420483928093 0x213c5e581d48753 0x135426883250b96 0x1b420eac2df0752)))) (q (q (q (w 0xc96481864b0cb2 0x58c0ea874f1962 0x1243a8830d0752 0x22c43b182250e9a) (w 0x2cc2024c75b0e5a 0x15a414141d58892 0xa0e25f8aa4844b 0xbba14dc29b0241)) (q (w 0xcaa186c2f31022 0x32c439a43a982d2 0x1efc4584409824e 0x135639f88b089a3) (w 0x100c408ca57029d 0x1c061348700913b 0x1934481897f1711 0x2fc20648ed8d8a))) (q (q (w 0xe8612c83a0881b 0x23ce0038d371551 0x25563af81690e85 0x1cca4bfc0e30f3d) (w 0x25a4271827510f6 0xd7448c49a78b22 0x17724dac5690e82 0x242c5a945dd853a)) (q (w 0x10b2485c403165e 0x286e34088bb1606 0x1c6a317c3490c5d 0x289638787210306) (w 0x1d5a519c17b0e79 0x105a52bc79511a6 0x3dc3b74a6586de 0x293c1724a7981da))))) (q (q (q (q (w 0x2ebc0748b6a949f 0x2a96506860319a2 0x2aa620183671455 0xd74581c3910845) (w 0x166c5c44b6b887a 0x21ce2d38872973f 0x145c2a183890791 0xe0406b8d6f06c2)) (q (w 0x97c6ae82b70e36 0x77c414823f1a1e 0x131425e87510f76 0xe2603f822b0f7e) (w 0x3d438d83810a45 0x8ac3dd814b019e 0x79463e8aba81eb 0xfb41f580f51ade))) (q (q (w 0xe2403f83cd07a2 0x35ba07ac22b0ede 0x7961b080310d72 0x1ee43b7807f01ea) (w 0x1fc0f240f58456 0xf3404d803283cb 0x3d43a88db503ca 0x1ee43b7838900fe)) (q (w 0x4d424a40338456 0x2bf204dc40300ff 0x48c09a87510202 0x4f447d40f58456) (w 0x406115876f0202 0x1c6c16082b71ab9 0x8ac3df862314e6 0x79434a853083cb)))) (q (q (q (w 0xe2c07a81010ea2 0x24411f87a30dfa 0x8ac3b781df1052 0x125c24e8c5286c3) (w 0x9bc4ec87bb13b6 0x7ec11587bf1aba 0x834048823f0f46 0x8ac3b781df1052)) (q (w 0x1d440f2869506c2 0x8fc41486fd0202 0x8ac3b7809103be 0x8ac3d1876f01ea) (w 0x4060488de881eb 0x1ee401980f50ede 0xe0c1c940338456 0x10aa07ac52f0a66))) (q (q (w 0xaac00441e588a2 0x7ec04881df17a2 0xae404881df047e 0xac456c87268013) (w 0xb140d042ab8ebe 0x2b34407881686c3 0xe260038be08707 0x24141c485451451)) (q (w 0x12f404881df1052 0x259a297c1010a2f 0x14bc0044533804e 0x41c58e85548013) (w 0x26003800916ae 0x1cfa2aacceb0e6d 0x259e3df875b02d2 0x2e524ecc4bb1645)))))) (q (q (q (q (q (w 0x276e53d8a2112ce 0x12f45f84a298456 0x1cfc0b18b8a94e7 0xc8c6218b5b0de6) (w 0x7843a046f38e5a 0x84c4a84ad98ad2 0x144c1018534963b 0x7dc01b81e68a6b)) (q (w 0x2dac3a04025804a 0x30744d341f78ad2 0x1d042cd85190ade 0x173449a49a78ad2) (w 0x130407b81f696b7 0x2e562b487411652 0x11244ea84510e76 0x2d6c576873d0e8a))) (q (q (w 0x2e524eac7450e7a 0x7c2484b5b88de 0x100c2468b2f1662 0x7e397873b0b2a) (w 0x23d423288b91159 0x138c2c883ff149a 0x173c2a9801f06b6 0x1a0444c86ef11be)) (q (w 0x220449e86d30daa 0x166c4ea856d0e7e 0x1024408401f8e8a 0xfac423872d0642) (w 0x78c0138af907fe 0x7dc5268ac5019e 0x12f439f8b5b1652 0x1cda2a9c5690e82)))) (q (q (q (w 0x1b8c11585d317d2 0x28ac1b388990e66 0x2a542cd85cd0e6a 0x11242a9873b097a) (w 0x174e4ea8745003e 0x48c54c894d0e69 0xafc0ae80cf0e66 0x24c0c88bdb01de)) (q (w 0x1c3c25e85d30e5a 0x11242a9873b08b2 0x100c00f874513aa 0x11244ea85530e76) (w 0xd7428a401f803e 0x7dc5a8823a81df 0x318c48285170a82 0xd6c25e8ad9136a))) (q (q (w 0x7de2b487410ada 0x1b4c4b587d90b6d 0x164c36586ef0c92 0x1ccc54a873504ea) (w 0x1d141ad84e303ee 0x15a43a0856d097a 0x14564dd870e83ef 0x14540c888150e59)) (q (w 0x1b2c37786490da6 0x154e5cf873a8a2f 0x136c26e8a370a29 0x154c37785170da6) (w 0x145639d873f04ea 0x161c0b181231111 0x198c2fd832705c6 0x2b3228bc5950d96))))) (q (q (q (q (w 0x235c15f86f31046 0x100c4d3851704e2 0x1cdc2b487410b36 0x8ac39b8be90456) (w 0x173439a85150e66 0x152228ac73b097a 0x2a5428a45179b8a 0x7c24b84bd03ee)) (q (w 0x7e3a2859b13aa 0x7de26e8a3709b5 0x14562b985791105 0x154e08180fd0d4d) (w 0x263a2b9c88f1599 0xd3a2c3cc6d18ce 0xe9e1ae8b8d074e 0x180a2dbcd870fcd))) (q (q (w 0x1e1c0b045d3832a 0x2ec2301c4c30206 0xcca36acc35058e 0x26040a247d9977e) (w 0x323462a4815892e 0x145e2e582130a2e 0xe4a047c08f0c05 0x11842ba433f867e)) (q (w 0x8fc35c8b409047 0xb401388469103 0x22262e582849107 0x24f66ca889f1ac9) (w 0x82413d86370d6d 0x86c02380670413 0xe3213dc1490baa 0x124c10d804700ce)))) (q (q (q (w 0x1934484814905ca 0x116411c40478c2a 0x12f40ce81f680cf 0x12f40f784de83ef) (w 0x86e67f85a683df 0x8e62f181590479 0x2b4a1c6c29311ad 0x78401b45a783c2)) (q (w 0x30641e6463783be 0x86c35646b7847e 0x8c42bf89388437 0x26944f28d570a96) (w 0x1adc2c542319386 0x7fe0ff8b248aff 0x324a35bc3df1621 0xe641044939845a))) (q (q (w 0x225c249821d00aa 0x82656786591132 0xbba2bec57d1491 0x24e60f0823b1272) (w 0x84c0f082810369 0x322c4bc876e929b 0x235c5b489390176 0x8ac10985cb129a)) (q (w 0x246c045876e9273 0x24242aa494d8456 0x1f1c09a81550c3a 0x27ea0aac22b0b8e) (w 0xe2c37e816d0806 0x1d44036868b04a2 0x231409a8a3c8aab 0xae43e2845912f3))))))) (q (q (q (q (q (q (w 0x1c6c0aa8555177a 0x3fc07587510f72 0x2f34036894d01f6 0x1e8c0f0891b0476) (w 0x235c067822b1272 0x114c48287ba81f7 0x1e8c4bc822b0f72 0x78465c80cf1272)) (q (w 0x3ac38d8da30ea2 0x235c07d82150ede 0x22aac06d0456 0x100c3e3808514f6) (w 0x1ef43db85550b8e 0x33c49c87a309f2 0x1d440f08cb90f72 0x1dbc075871b1b46))) (q (q (w 0x8ac46b80fb042a 0x188c51088168003 0x11643a888c50d12 0xae43e287b90e36) (w 0x411f81fb192e 0x32e43b78da301d6 0x1efc07d820d042a 0x8ac49c87a303c2)) (q (w 0xca000c8d7019e 0x4002800717da 0xd44510833c8003 0x80c11f891900da) (w 0x8ac13f82dd03f6 0x52c087800103c2 0x2aec6ef803281d7 0x24e40f0814b01d6)))) (q (q (q (w 0x16c4087822b0f72 0x6f406088fa8067 0x1d4455e89af15de 0x40f085b10066) (w 0x25e2019c22b1272 0x1b4049875101ae 0x9fc1618bbd17a2 0x1ee400087a303c2)) (q (w 0x8ac01987c51272 0x3ac15c828681d7 0x24e400080330f8a 0x35c0aa40338456) (w 0x1b404989050ea2 0xae41618bbd17a2 0x114c22c87bb0f8a 0x1ee43d181e10066))) (q (q (w 0x862019c22b1272 0x24c3a880eb8806 0xb1429a891b09c6 0x1efc13f88251aba) (w 0x413887a303c2 0x3ee115893903f6 0x407d82b7050d 0x24e4019871b0f72)) (q (w 0xb0450b40fb8456 0x1c6c07d823b0526 0x40f087bf0066 0x375c4ff40338456) (w 0x401980bd01f7 0x1cda000c1e11272 0x46b74033825e 0x22b46d840bd8ada))))) (q (q (q (q (w 0x55639189ab071e 0x1c9a0dec303124d 0xe3c45681bd02aa 0x1c8c4d5846d1172) (w 0x2664249415588ca 0xc04254874b025e 0x1ca4198870e837b 0x318c38c872b0e2e)) (q (w 0xa1e1a2885484ff 0x5541c98163128d 0x8ac38d83010e52 0x318c38c872b04fe) (w 0x9fe0aa8997092e 0x237c2e58a5b0e31 0x196432d864b1132 0x247c64a429393de))) (q (q (w 0x1c6c11582c903ce 0x189425d85e50526 0xfa456b839302c6 0x1cac13f870f02aa) (w 0x12ec1f4894284ff 0x2cf40aa827f0527 0x15a45b5872484ff 0x55425d800505bb)) (q (w 0x582181c27f0e4e 0x12ec1818b830126 0x1c5455b8104867b 0x2e0c22284410186) (w 0xcf425d81550606 0x9d410c410584fe 0xd8c1ff871709c6 0xb743928a1f154e)))) (q (q (q (w 0x1c9c0aa84bb0ad2 0x1c64082871104fe 0xc0e2b48726820b 0xac19ec88316e5) (w 0x1c9c082872305ba 0xae25d815504fe 0x9d432485fb19f5 0x9fe12f8cbe820b)) (q (w 0xb7622489dd182d 0xd8e24c849b11d1 0x298a2aac3231449 0x1d40ae805f04b6) (w 0x2d3a38ac9b70e2a 0x58c6b8871501fa 0x1c5639085550e36 0x8ac2e48213190d))) (q (q (w 0x3643ce4315862a 0x13142d548258e4e 0x12dc6d384ca8b57 0x1c8406c8c4e896f) (w 0x2094424868490ab 0x16642ca49198fd2 0x247e06a802a8b2b 0x27aa49cca810b11)) (q (w 0xfa419f494787fe 0xfa41e5494d897a 0x231e20188c692f3 0x23b6476849715e9) (w 0x351a08dc11b0c8d 0x263e07181351aaa 0x12e248fc91f1951 0x18ac442834b069a)))))) (q (q (q (q (q (w 0x9c467281b49333 0x32446e082ef150a 0x1914115879f0b96 0x18421149a78c3e) (w 0x2c9c260835d0d4e 0x269e10989a6936b 0xcf24ddc5691009 0x4fa19ec0910ff2)) (q (w 0x24400380050c06 0x31c4249413f867a 0x25ec54f88090716 0x187448484e7067b) (w 0x180e3b0806d02a2 0x139c194868d0679 0x8f411582430f8a 0xbe44dd860309ae))) (q (q (w 0x13e400385cb150a 0x1c2a19ec1370246 0x59c39487eb1716 0x1fe40b1816502d6) (w 0x1d8419e86038e8a 0xc5c5d8433d826e 0x90c404893714aa 0x14c41948a7f0716)) (q (w 0x172c54282f90806 0x242432c87c50ff2 0x28c430e861b134e 0x235c3ef879f01c6) (w 0x180c19e8801164e 0x30409b87610e8a 0x187a19ec1230176 0xd440718a310a5a)))) (q (q (q (w 0x1f7c30183cf0f3e 0x1d8404580610ac2 0x25442cf86a7136a 0x20543f5452d8246) (w 0x124c40283b107d2 0x18741c585691212 0xc451883cf079a 0x244414879f1316)) (q (w 0x10a41ee86a70202 0x14b440081230ff2 0xf7603089908203 0x1a9c09f81010fbd) (w 0x1f12080c52d07ba 0xbbc17c8dc10652 0x191432c82a904e2 0x1d821eec61f0c36))) (q (q (w 0x1586036809302a6 0x90c0e888c30651 0x1f1417c823d0482 0x29fa346c79f1b82) (w 0x17244048c7114ba 0x744154827105ee 0x1914121823b0e8a 0xcf443f890911be)) (q (w 0x1a9c3b0861d0c3e 0x22c04980910ac2 0xbe43cf868d00da 0x2b0a2b0cdc10f8a) (w 0x22c04886a7067a 0x48c2cf847c8d1b 0xca432c861b16d2 0x262412181df18d6))))) (q (q (q (q (w 0x1584346823d0482 0x1fe417c8dc10f8a 0x172c49683b08ac3 0x20043fc8569100a) (w 0x20062b0868d9236 0x1a9c19e828105d9 0x1584400808b0122 0x120e2b0848285db)) (q (w 0xbbc138811b0551 0x15841e785cb0716 0x74409182ed0f3e 0xc419e8a63046e) (w 0x46e241813f0fbe 0x178c26283dd08f9 0x14b408d84d687bb 0x1e7c0e8823707ba))) (q (q (w 0x298c121812305da 0x90208dc483067a 0xcf408d88291256 0x38c3ef411b8906) (w 0xa430189ff0236 0x1e7c47d822d0ec2 0xa0457780c51896 0x172c54282f716f6)) (q (w 0x2f34003800b067a 0x229c04881be818b 0xbcc625822d1312 0xa060628bcd16f6) (w 0x1304698897f0fbd 0x180c08d8101019e 0x298c5e687f9045a 0x13043ef42ed818a)))) (q (q (q (w 0x2f3408d810101c6 0x1e7c3018101818a 0xbbc5e687f918d6 0x1e7a179c28105da) (w 0x1c2c0b981010d1a 0xbcc47882510f8a 0xbb417781b5046e 0x3141408a63179a)) (q (w 0x127c201848e8203 0x3643948bdb0fd6 0xe2c1e881630236 0xf343ef8bb50f3e) (w 0xc40ef8745079e 0x1314120813f005a 0x4043b083870b3e 0x3145e682810246))) (q (q (w 0x2e2c53d40c58b96 0x11e2080c16312ce 0x24ba08dcc250092 0x178c478413f8296) (w 0x77e224842c836b 0x1bc211bc2ab0f85 0x1c42140c6f502de 0x616140818502e6)) (q (w 0x2222140c4e3179d 0x178c0e48937041e 0xbb600f87428557 0xbce30d86590b5d) (w 0xbde09a830105c5 0x136a19ec25318b5 0x13cc28943dd897a 0x1ec2156c2ad18ce))))))))) (q (q (q (q (q (q (q (q (w 0x254c1a7447d909a 0x120e029838f13a2 0x21da296c0830d5d 0xc44df45618126) (w 0x1c26185e505d6 0x239a018c08d0206 0x3f447d42eb84ba 0xc409c859c8b3f)) (q (w 0xc42ce4139826e 0x1d9a018c1390b3e 0x147458f468d97d6 0xc62e580310272) (w 0x158209ccd850d81 0x367a28ecdf30f7e 0x1b0439b46a78f7e 0x193401887a30f8e))) (q (q (w 0x1a9c06782a90c86 0x74401887a304ea 0x15ea28ec51d135e 0x239a002c005010e) (w 0x24c4cf859d00c6 0x15ee41c84cc810f 0x1fac3e28d050e89 0x67448f46a78f66)) (q (w 0x20060c485548ecf 0x364240ac9fd13c5 0x29cc37c43438686 0x95c040823e9073) (w 0x5f43ca425783b6 0x21fe3cc88b10e66 0x1be43a680031591 0x1e54399817902ca)))) (q (q (q (w 0x21fe38b887f121a 0x1e52444cd751535 0x222437c818111ca 0x229e43f85cd02c6) (w 0x5fc41cc8390f29 0x20e2461c7990306 0x20e63cc816b02ce 0x1e3c41c88a70e99)) (q (w 0x21fe399887f1186 0x20e43c788890e99 0x219a41cc7331186 0x5f43a687950006) (w 0x1c5c3cc873302ca 0xc14148399072 0x60438b874d0f2a 0x1be4399817902ce))) (q (q (w 0x290241cc87f1072 0xc270487f8006 0x1d340b386f907e2 0x1386399816310fe) (w 0x30b403480830149 0x5ac3a682c71536 0x5f438b81810df2 0x58c39984e10f2a)) (q (w 0x1e540c086f907c6 0x2a6a034c73309c2 0x89c473426184c2 0x9861308cc31536) (w 0x1e540b184bf0c51 0x1ccc130871702fa 0x1e5433d828284c3 0x1be40bc81810e2e))))) (q (q (q (q (w 0x1a4399879904c2 0x1be425e847880d3 0x5ac0b387170f2a 0x1e64034874d02ca) (w 0x20e425a40698e66 0x58c4cc426180d2 0x239a141c2611072 0x305454d824f00be)) (q (w 0x1be40bc871717b6 0x1ccc13081f10506 0x98425f895683e3 0x22460a447982c6) (w 0x10441c89cd084e 0x202c0f884bf059a 0x5e438b879908f2 0x1a413082830df2))) (q (q (w 0x1be2020c1630e66 0x58c13081671912 0xc020874d0e66 0x5a4315874c8083) (w 0x5fc37c81631072 0x1043c781830f2a 0x3532020c7990e66 0x3534357406984ca)) (q (w 0x1a43574089845a 0x72418c8bba80d3 0x12f40448c6483e3 0x159448b8ad50bc6) (w 0x5fc008408982c6 0x99626a85e084c3 0x1e8c39a81830f51 0x11dc4838b428507)))) (q (q (q (w 0x2b8c034447782c6 0x11da034c5650112 0x72c0448069097a 0x11de1298c0080d3) (w 0xb640ce8aff1271 0x15940e181c90bbe 0xc7448b826315c6 0xd3c36c85e088f3)) (q (w 0x2a5c0e581c90b5a 0x37e43a244b58aca 0x295a270c7610f66 0xa8413a8cb11766) (w 0x374c689874e8b5b 0xa8403987350f52 0x295c4698d328c53 0x18a413a8cb10b5a))) (q (q (w 0x1386150807309c2 0x11042f0841d0969 0x63c08c84e1130a 0x172416c819d023a) (w 0x98c48b84790bc6 0x7241508ae3063a 0x46603485650386 0x4760e587d70a4d)) (q (w 0x98e27385c71805 0x2bfa192c2ff0649 0x338c43985df07ea 0x15940e5852114a2) (w 0xa5c26687a887eb 0x16d42cc85d9092e 0x1974330881f0d42 0x14643d987a3064e)))))) (q (q (q (q (q (w 0x133418744798b0a 0x198432586a11206 0x4bc67e44b58cb2 0xc9c3bd8737099a) (w 0x11e424b8297096a 0xbe4116895b07a2 0x98c1fa81f118ca 0x159403481190b8e)) (q (w 0x290c2da42978396 0xc9c5708658896b 0x20fc03989410066 0xa5c5458adf0b32) (w 0x256c1e8847904ea 0x31940f882f9045a 0x72c150826307ea 0x171c08c80690aca))) (q (q (w 0x466097874480d3 0x86a0f8ca07084d 0x75c151422d84ba 0x21435c41d7854a) (w 0xb1c166800e84c7 0x1d6c0b5873e852f 0xf405443f58fca 0xf613683f3069e)) (q (w 0x1622054caa90e69 0xebe1368563075e 0x2241fa8297125d 0x35c21f9cc4315c6) (w 0xfd41f98757052e 0xa5e6218ae30112 0x3616382cd0019 0x1d5c6b88b870ce6)))) (q (q (q (w 0x2b8c04483f5052e 0x5ac35143f39886 0x9c1d944798ef2 0x11e401d803d084e) (w 0xfcc497800d00d6 0x2b8c13683af0112 0x58c6218d2d07ea 0x3dc3bc400d852e)) (q (w 0x5944858718807b 0xc840cf84490152 0x8ac41c891f097a 0x288418a807b125e) (w 0x24bc24b88b10296 0x59439f40a98296 0x2fec1da419f8e46 0x12bc258819f0152))) (q (q (w 0x52c0b18321125e 0x67e07e8aea8153 0x1eea14bc1891465 0xa5e5128297187a) (w 0x2b245fd8379042d 0x1c6c26881790dfa 0x12bc51087bf0e6e 0x5ec39f4217852e)) (q (w 0x15c0ae43798e46 0x58c041822f0142 0x219c1c28bfb097a 0x252414b8a2106f2) (w 0x12c410b83791162 0x2d1a10bc297095e 0xc543a7822f825e 0x1cb41fb83b500f6))))) (q (q (q (q (w 0x1243ad87110642 0x125c0b184b10192 0x85c11588390152 0x58c18d8ccc86f3) (w 0xebe07e85aa870b 0x35dc1338201013d 0x1d40ae8057070a 0x130c4db83af0d46)) (q (w 0x15e0be8d7502c6 0x1cd403ac509165d 0x1ec18a8d9d01b2 0x8ac41c817d00ae) (w 0x85c0548379168a 0xc5411787a880af 0x8ac41c849700f6 0xde402b873d042e))) (q (q (w 0x5760cf85aa813f 0x15c04f84c3065a 0x2a41bc8b4502c6 0x130c38a4057842e) (w 0x33342fd8d2a813f 0x100c5a9812f0d2a 0x27c03d83150e32 0x125c0b180570e1e)) (q (w 0xde45a2822b1072 0x1cf202bc2170152 0x32bc381872102f2 0x32aa02bc37900ae) (w 0xb3416882c715ce 0x6046a040a980ae 0x60437d419f9976 0x2b9c0cf42018e6a)))) (q (q (q (w 0x2a416682d1058e 0x2a659e80570d5e 0x1ec0cfc46f1911 0x72c5cc8bad1552) (w 0x125c1668a73039a 0x1344115883902c6 0x15c23f84d502d2 0x12f423f8049097a)) (q (w 0x2822054c0a900ae 0xc6c65542178806 0x5ac66688d5059a 0xc6c6a0422f82c6) (w 0x8bc66688d5059a 0x130c4db422f82c6 0xcb60fc8c4684cf 0x25aa1bcc59b0dcd))) (q (q (w 0xe163ca87a901b2 0x2e7a1d7c2cb1759 0x19dc3a143b38d86 0x78c12043f38f62) (w 0x15dc673408d811a 0x1a1424b8a6687eb 0xe163248384884f 0x94c51c829d0b0d)) (q (w 0x132c42a447f84b2 0x2982257c6870d42 0x5143f544d18806 0x13862628a9489ab) (w 0x26bc10a80610461 0x1dac2b1c0d10a13 0x15962628baf057a 0x1e7c4048d670e89))))))) (q (q (q (q (q (q (w 0xb44596457785a2 0x15dc3288693121e 0x1e2c1988d408aef 0x4f22d6c2c71536) (w 0x16b42bb45098a12 0x159416681230b8e 0x1f1a2b2c4e1002e 0x243a2bbcbe91342)) (q (w 0x198c56645ad8952 0x16b42f0c6950b93 0xbfc13287fc8c53 0x13dc1a382f90602) (w 0x13c44ae426589ea 0x21d43fa44f789ea 0x18ae27a84f30ad2 0x72c0e681c7197a))) (q (q (w 0x19ee27984f110f6 0x1eb413281351691 0x38c27a84f112ba 0x71c0e681cb0eea) (w 0x7340e38bbd15ca 0x74433d87990396 0x1fc427884f30a26 0x144c3f846c38c56)) (q (w 0x144e27984f10c56 0x354236cc46f1511 0x33dc3d6812304ca 0x7345de816309c2) (w 0x1b0c3ad87990396 0x71c33d851303a2 0x2d7c46083268dcf 0x1e6427087ad04ca)))) (q (q (q (w 0x1d6c0e581cd177a 0x19ec28981d10d86 0x2db2132c6e7038e 0x90c12f87050316) (w 0x13cc2c18c3507a2 0x9943f28bbd09ea 0x7340e581c70f16 0x14a0c5c4f70f5a)) (q (w 0x73456a85c70772 0x13cc2c181c709e2 0x15d20c5c18b09ea 0xc7c47544e188a2) (w 0xe2218fc1cb039a 0x41c2054389820e 0xc7e2e3831e89eb 0x71c0c58d6b0fe9))) (q (q (w 0x1cfa0c5c1cb039a 0x19ee3ba84030272 0x1e6413a849d171a 0x1f9427984f110f6) (w 0xc7c3c587ad04ca 0x13e40e681cb038e 0x12ca0c5c4f70316 0x131c1a6834b0b8e)) (q (w 0xc7e4be818a84cb 0x1fc424e8ae50cf5 0x13c418f87f50ad2 0x72c132878b09e6) (w 0x1e6413a81c7039a 0x172c3d6818b0456 0x1214168818a863f 0x10a46bc85e48697))))) (q (q (q (q (w 0x72c0e381cd0696 0x120a1a5c31f098e 0x13cc1a6834715ca 0x7340e384f1063e) (w 0xc7c28d8aec863f 0x1fd43c584c7093a 0x1fe40e381cd0396 0x62c4be82650696)) (q (w 0xd4407188c684cb 0x2e340e885110eea 0x9d431585130fe2 0x13cc2788a950f5a) (w 0x12f40c5822b0f32 0x71c5dc82650fca 0x21c20e3c1cd0396 0x1fc45c681e30aca))) (q (q (w 0x241467b862b0a26 0x65c11581cb0126 0x9943f2818b038e 0x1de20e3ca730317) (w 0x2fc1c341cb9b9e 0x10b446885b8839b 0x9f61c3827c84cb 0x130414380491629)) (q (w 0x250c3ae8a7d0316 0x2d5c33984c11172 0x62c05f840d086e 0x265c13e8b3e850f) (w 0x2d5c3398287083a 0x9f605f840d086e 0x1332143c8230ec1 0x1cb424f831f9136)))) (q (q (q (w 0xf3c1e6838b07a2 0x10ec26083ff039a 0x8ac13e83810eae 0xf3a0e6c40d01f2) (w 0x108a13ec0850982 0x90c49043478982 0x1dbc0c2834b8476 0x1b41a38b550366)) (q (w 0x2d5c11580bf019e 0x73413e80f9086e 0x1a3a13ec4c1079e 0x32dc0154347826a) (w 0x205a1a6c857030a 0xe4459b4347868e 0x2fc21b8b5704fa 0x6cc1a5876e8847))) (q (q (w 0x108c036805d16aa 0x8ac05f80cf069a 0x3e421b8b57039a 0x2d5c59b405d84fa) (w 0x17404280bf086e 0x1e4157824081f3 0x3e403180f900ba 0x1ea202ec40d04fa)) (q (w 0x5dc3e14063868e 0x3e621d840c80f3 0xcbc404405d80ba 0x15dc5f487a2839b) (w 0xf441c5831e84fb 0x9c0178533079e 0xc7e264842c855f 0x30ca197c49d055d)))))) (q (q (q (q (q (w 0x2aaa1a5c5e504ba 0x1d3a1a6c0630812 0x1d443a6876312da 0x220c1a58935069a) (w 0x9c57b83ff019e 0x3084578838b0212 0x347c157434d817e 0xd3449d42af8eae)) (q (w 0x9c31283cf07a2 0x107405f805d0212 0x130421b843b151e 0x130454a434d881a) (w 0x1dac24e867e8847 0x108c5818779114a 0xe4433c44238982 0x120e49d8943078e))) (q (q (w 0x13042118b030ce5 0x108c57884828847 0x33c1a680f71a5a 0x2a3c20e80bf1842) (w 0x103426084370876 0x108e5788678869b 0x15441c582f90bf9 0x172c2a4854f05ea)) (q (w 0x204457a81230ed6 0x1de421188a5093a 0x19cc0db8aef087a 0xffc06780f71996) (w 0x2a3c20e80bf1842 0x103426084370876 0xcbc44187b485eb 0x18a197c0cf068e)))) (q (q (q (w 0xabc067832f1106 0x9c1e7838b07fe 0x2fc02e82f50212 0x2c8420684c10876) (w 0x11e4339405d881a 0x2fc206805d01ee 0x1d3c0b887188213 0x1740848d70855f)) (q (w 0xbd4497875685eb 0xd3431c805d0212 0x176206843b0982 0x1e32084c3470f69) (w 0x26f426c42f5868e 0x17420684370982 0x355c3bf432f817e 0xcbc1f483df0776))) (q (q (w 0x36fc0d981bf036e 0x103421b80bf004e 0x18ec120402780ba 0x9c26083cf0982) (w 0x9e206843b16aa 0x7dc26f841d1171 0x9a02ec18b033a 0x1034260843b1606)) (q (w 0x6fe26288e2804f 0xe4420681030b39 0x270a05fc027017e 0x9e01380bf01f2) (w 0x130421c84691089 0x166c0e640bf8316 0xd3a07cc5b50b72 0x62c457432f8316))))) (q (q (q (q (w 0xd3e0c588b0869b 0x1aa2206c18b1055 0x62c35d44238316 0x10e60c588b8886f) (w 0x26aa21dc18b10a1 0x62c42244798316 0x12160c58a2e8907 0x3a259c18b1361)) (q (w 0x62c560400f8316 0x13660c58b128993 0x202a278c18b1565 0x62c24044f38316) (w 0x13de0c58af88903 0x21da288c18b16e5 0x62c50a45138316 0x10ce0c584328a37))) (q (q (w 0x2c222bbc18b12e1 0x62c5d846258316 0x18e60c58c5c8c57 0x1b9231dc18b1345) (w 0x62c33a467b8316 0x19fe0c58d268ceb 0x358a347c18b192d 0x62c42e46a98316)) (q (w 0x1b0e0c589268d77 0x2bca372c18b11e9 0x62c1d846e78316 0x1c160c58e008763) (w 0x36aa38ac18b188d 0x62c44947238316 0xed60c583b48e7f 0x35723adc18b17a5)))) (q (q (q (w 0x62c293477b8316 0x1dfe0c58c6c8a4f 0x346a145c18b0515 0x62c21047998316) (w 0x8e0c580228843 0x7ba317c18b0c5d 0x62c3ec41ef8316 0x161e0c585868f5b)) (q (w 0x7da0cdc18b0335 0x62c08d41f78316 0x18660c586188237 0x86a212c18b0849) (w 0x62c2b0421b8316 0x1efe0c588a88ac3 0xcb2116c18b0459 0x62c23f432d8316))) (q (q (w 0x11fe06c82a68317 0xe740888a650229 0x1d445db8328873b 0x172c4788c2a8faf) (w 0x2b4449f47d98e9e 0xeac20647e5892e 0xeae4a188ad0b12 0x9e52680271651)) (q (w 0x21e2b080fd010d 0x2c3c3f8c4c9004d 0x188c39887388feb 0x1f240718cd50d12) (w 0x5ac39c47318982 0x318441947318e62 0x1f2a292c52514aa 0xcfa398c4bd0e62)))))))) (q (q (q (q (q (q (q (w 0x2b343d247f984be 0x378c39147fd8b5e 0xbe410d480b84ba 0x208e19583270486) (w 0x20ae19c833b1305 0x1fa31cc63918a9 0x1a4c03fc339066e 0x2a52419c82b0d92)) (q (w 0x1cc641987a50e62 0x1ac639886b10ea5 0x155c26c8b0f1515 0x1b0439c4731804e) (w 0x17ec35885c70fa6 0x20ae13a882b0d96 0x20ac3d285cb0d61 0xce419b8de48d63))) (q (q (w 0x125466b87529057 0x1fe19c833700fe 0x792419c46d004d 0x12520f2c339066a) (w 0x11e241cc8fb0246 0x4bc39c46b78d6e 0x20fe19c8337092a 0x319a422c55b19d1)) (q (w 0xe6422854f0072 0x1c72422c259047d 0x5cc37f471d858a 0x17fa0b9c75313f6) (w 0x16c02f88e116b2 0x78448d8c4101e2 0x8ac262809311ae 0x2202078c6b10f22)))) (q (q (q (w 0xae43e845ff856e 0x1f3c3e585ff0c6e 0xafc049815f0ad2 0x17fe26286b10f22) (w 0x17fc1d882591a19 0x1e442b487cf0126 0x3c43e645ff8d62 0x1c743e840f18bfe)) (q (w 0x1f2421581e508a6 0x1ac43c88339066a 0x1a4c15f883883cb 0x3c413885970d92) (w 0x1e4419c833b066e 0xbfc6c540f18d62 0x1a5433187fc8857 0x5dc56a87d31056))) (q (q (w 0x8ac3db80f10ea6 0x17fe35887910f96 0x1f2c2ff84c103c9 0x1fc2d787a48dff) (w 0x1edc078875302ee 0x1ac43c887cb0456 0x1a2434186631212 0xa543e9407f8dfe)) (q (w 0xd1c59a849d0f4a 0x33c2ff84c10f92 0xcd42b487cf00fe 0x1d4c0bb8339066e) (w 0x1e4411587b701e2 0x139c3e687cb0d62 0x9c27988ac80ff 0x112428c85b8866b))))) (q (q (q (q (w 0x13ce0f0802701de 0x3bc27985c30fa1 0x1a1c36981e5004e 0x9c42cb86c90dde) (w 0x7843e583390676 0x9c6358879100fe 0x188c19580d302a5 0x1b449040d38cc6)) (q (w 0x85402d891b0486 0x7945f680ff0cae 0x235c06780d30d12 0x3c43a9817704e2) (w 0x7843e5822b0f6e 0x16e03f86b10f22 0xd7401384650905 0x2f0439c407f897a))) (q (q (w 0x3c619c8ad50fa6 0x16a07fc6e51159 0x12f402d41538b7a 0x1f440a987a501e2) (w 0x165c067863c81e3 0x1a4446586c71b86 0xcec6f8835d107e 0x54e35887910672)) (q (w 0xcdc4e3809302e5 0x1e4411587b70672 0x246c036805b0d62 0x1e440a985410a7e) (w 0x12f43d285e50d62 0x6144fd415380b6 0x1b404980850ea6 0x8ac3db8339066e)))) (q (q (q (w 0xec20b9c6b10f22 0x2b5c0b981e58572 0x15a43e782c507d2 0x1ac43c880f100b6) (w 0x16f40a987cd0f4a 0xc543dd405b80b6 0x114c46240f18fda 0x187c26088cb0f72)) (q (w 0x76c4224153902e 0x1de03b87b082e7 0x8ec03682430319 0x7840008213108e) (w 0x2f940fc892884e3 0x211c0f981e6866f 0x2f5c5bd87148673 0x2ba219dc21303e6))) (q (q (w 0x70c5d2446587da 0x1bf40b687508907 0x2e6a0b6c1850e36 0x28642eb4597907a) (w 0x5ec36845bd893a 0x16de2db87da82f7 0xcf22e1c3c30761 0x17fe2f18c0318fe)) (q (w 0x1df43ae80450e81 0x16c3f388030fde 0x13fe25584fe8c7b 0x28c403681230675) (w 0x27bc403433b960a 0x54430d86590e86 0x17bc16b46578ebe 0x641cc804f0446)))))) (q (q (q (q (q (w 0x124c0a485d50172 0x185446f814f14fe 0x196432d861b1132 0x25b2027c05b0952) (w 0x1b4205cc0d502de 0x3a447d42d78c82 0x60c6f08aa08c83 0x11f43e187431092)) (q (w 0x243a0c1c8050456 0x11f43e1811f0d26 0x48c0038ab90456 0x5fc0418708823f) (w 0x1d0c36c87dd023e 0x1fa45ed822b0f86 0x30c55c82c50306 0x47e07480070c82))) (q (q (w 0x47c254834d100d 0xb140c187e90322 0x1c55c80c301d2 0x1fa208fc6410e86) (w 0x12a442488070eb6 0x100c09c417f8e86 0xd363d882750307 0x1c22348c1910579)) (q (w 0x33140c087c30b56 0x35820c0c7e90e86 0x2b743d846b18126 0x1ac43e1879d0e86) (w 0x1a440c080071572 0x47c3ee864101d2 0x1a461038c108303 0xd34358cad5100d)))) (q (q (q (w 0x1d0c0038ab90302 0x5fc08f879d0c82 0x12fc2e9411f898a 0x5fc05d885a82ff) (w 0x33c09b8dd08177 0x3624262868507e6 0x2ec3f488ff1092 0x2ee3ee8403023e)) (q (w 0x4dc11581a71665 0x23fc26283f31232 0x5e43ee84030fd2 0x1d0c08f87270e12) (w 0x1a1c0ef83dc826f 0x25ac5a38647092e 0xb5c3e181970806 0x1e743848179025e))) (q (q (w 0x1ec425f8a948303 0x4dc5f388250302 0x1c9c3ee87430176 0x2a543d841df823e) (w 0xa8406c8180869b 0xca434882e48303 0x1ac22e9c6630bf6 0x11f42e986950b5a)) (q (w 0x6043ce822b0f86 0x77c0918ab90f62 0x1c240bc8137097e 0x1c3ee87430176) (w 0x2ce205dc11f0e4e 0x3f435d83df0126 0x206c26441378986 0x30c2c78441034e))))) (q (q (q (q (w 0x24c0af81610a26 0x47c00381370fd2 0x2ec11584c301fa 0x1d0c23e8a34823f) (w 0x1ec40b181970f86 0x12744488acc826f 0x6062618ad482c3 0x19443508a2d0881)) (q (w 0x201c09c86c107fe 0x1fa43a188490302 0x3f416f8275026e 0x47c3ce80bb0986) (w 0xc405d411f82c6 0x1ec408f82bc8177 0x113443c40bb8176 0xd1c4658397085a))) (q (q (w 0x8dc06b861f15ea 0x1ec43af87f30806 0xcea08fc05b0e4e 0xac452f41378b96) (w 0x140c2b541818f62 0xc542d787c283bf 0x1b40ef898f0f62 0xda425e866f079e)) (q (w 0x128c253838b06a2 0x14c45978431100e 0x1fcc20185ad121e 0x232c30e89090e86) (w 0x53c30d86590c3e 0x16c05d875f1a46 0x201c52d834c83bf 0x24243268743167a)))) (q (q (q (w 0x348c0a7861d11be 0x1f7425d80bb0ebe 0x85c3ee41df83be 0x12a4644844908de) (w 0x59c38481c7100e 0x1d0c0ef81630f4e 0x77e05d875f1a46 0xcc409c89471009)) (q (w 0x8de25484bb04ea 0x201c11b8b8f0f61 0x139c07187dd019e 0x11bc21e8743167a) (w 0x38c3ee800b123e 0x1c05d875f03be 0xe3c585865683bf 0x1d7c69186bb07be))) (q (q (w 0x2ec11587c312aa 0x1e7425d800b012e 0xb14402400b83be 0x228406b8c6f0e4e) (w 0x2c3ee84031022 0x348c3a188070952 0x8ac3e189550ebe 0x2cf405d81df0f3a)) (q (w 0xed425884dc8017 0x16c2f74097897a 0x8de02d85f083bf 0xd0219dc05b0cd5) (w 0x16c337434180b6 0xed602d88e8869b 0x179a21ec05b0ce1 0x16c2f544a380b6))))))) (q (w 0x12fe02d8b008963 0x29a2261c05b0dbd 0x16c022456b80b6 0x16b602d8a6a808b) (w 0x20bc05b082d 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15503646784),(1,14564114486),(2,126456052310155),(4,16711606407),(5,131956496031856),(6,9335137991967364071457),(7,98967590600851),(8,657604719695413264),(11,14362820694),(15,136347831377948),(17,136905372786913),(18,8486502164842085818465),(19,15503917271),(20,1035927981665894568),(21,123709487775768),(24,14429937823),(25,105557411717147),(27,8486502173637977514081),(28,9224457515427928899754),(30,67707778687504694805348448),(31,104580274723929877732098074),(32,12214255649),(34,309515236545769524621889232925),(35,1032469800271733304554181312529),(36,1013431425616298014),(39,53337808909386909800810381959885963279),(41,1126024165214027944),(43,139103053217825),(45,67),(46,8302034751047991828633),(49,554653356192606641417187745814),(51,12618117929805699014681),(52,139104395567159),(57,14362787926),(58,396364599924285462),(59,131953677172794),(60,8855301908088200896543),(61,14362001441),(63,127008694263950),(67,1040449723235033222),(68,1139547061341233185),(70,127005002817671),(71,118209983537287),(75,1139534415212970144),(76,76171514195260714266558664),(77,1558293304792539167),(79,67707778714526842257416216),(81,936845489248239752),(84,1139534415615213601),(85,4612231007312976240672),(86,37782510891627869292978198),(87,29233222134314316329596799642261265991261227237386),(89,130307631538349),(92,4611978784842451247129),(93,131952066846832),(94,105565398114368),(95,977399326908276878),(98,136351992594552),(99,126034796605192810220724249),(100,2072735),(102,121508115685522),(104,11812429963),(105,15975628001106890842134),(117,441400596197949471),(119,127558852731046),(120,1008909129190473792),(122,9150634525732052992160),(124,113648325319804159288877160),(125,8523364138240561168534),(127,1040455223545094352),(128,1013415479879082017),(130,1950155399701684279),(132,623977999425605604939273592854),(137,55009888365154212403134496),(139,36888044494666713761447073433597984782),(140,136347495391259),(141,596755109203981646931562733598),(142,1139547611097481389),(143,326702977488919184181170635867130343718940),(155,10552379831124628865055),(156,4612100394677042561053),(159,123155503128607),(162,1135043453593067613),(163,72846488431799449416114208),(169,4523452739908220665191962891198486),(170,1013429227599626264),(171,157788039708776),(172,1126024166623232143),(174,67707778867653077879570528),(176,4612122911576070512672),(182,864778000075456545),(185,132506654679182),(186,12987016787981636984849),(189,1441187618846122009),(191,123705729695889),(192,72542411870106567418568726),(193,4612100397425821630493),(194,711652313672458273),(195,1008911879848984609),(197,1121528813870317745),(198,2398292919958622126094),(205,15100747921),(207,1013428124397019281),(210,4543774792309250200227002212008072),(213,3689583026114675408906),(214,132502560841870),(215,23757373539),(216,91819019944070),(217,94018043199622),(218,122608500039853),(219,124804368777350),(221,14905419600110310195234),(222,596749967690192573756363505693),(223,102815075917963),(224,99515601338502),(227,139103321661585),(229,67706930159792552986853409),(230,9298276029016866521177),(231,9150670550679036493991),(234,188031051685958),(235,11438305440069153341480),(236,15168135341),(238,127008761110697),(239,1823976541990764550),(242,1121528810648699022),(243,1035927981128999046),(247,1013431426153185422),(248,547233880043450850055872970886),(249,12550742158),(251,123709823656089),(252,15637749902),(255,127006882013353),(256,837748702038147105),(258,128103306305670),(260,2535578526832950921779806254399514),(264,102816619585675),(267,414379550068391958),(268,441397847418880031),(269,139104395690160),(271,2515266397298923009770605854867484),(272,1414190210337841178),(274,1035907086716248113),(276,6383294109016499798150),(277,1581239),(278,139104395731132),(279,76472823101249167632375839),(280,909824442917773471),(281,414379550068785222),(282,8707899152764954558641),(283,1841990940500246534),(284,124259780657322),(290,136355616964781),(294,277328793864097631546246447120),(298,131957033328807),(299,127004935708817),(304,44131105699797613446176797),(305,16174596241),(306,4464580488583308787734),(307,968361891486376071),(309,132506654679185),(312,8523238035791592808474),(313,76170222387174072826642464),(317,517276387849255355810583870719605722005521),(318,138551351525437),(319,16175136913),(320,1042415332197220121145642467350),(321,1008911882129981473),(322,9224218816401273946282),(323,614066016224824439760855744537),(325,1067475171706224782),(327,8855301941078315548811),(328,118208171556999),(329,1085494518890561751),(330,139104396001467),(331,123158188458017),(333,7969808679346279465096),(335,109412816633991),(341,1004413780128874669),(342,8523206508404574322854),(343,6862900447730471485473),(344,1080966172666748955),(346,37782510923153066684571670),(349,12618009843414642122777),(350,10738720915),(351,12282224791),(363,2398342472198974054422),(365,623996740321928747607938826392),(366,574471885158684338592804446295),(372,999917324843294803),(373,132504104550559),(374,136355548995612),(376,2398346963154150572054),(377,157792468475936),(378,460568703764553252039676911638),(379,11585118263981107462175),(385,131951596724248),(390,9224218816400468459663),(391,123151745245211),(394,16980123835),(399,240186967199498103152007438358),(400,86871620321313),(402,2398342472198974054426),(406,128105185640590),(407,14228750536),(408,563016477834666013),(410,127008425828554),(411,76473708761183123242614926),(412,1035930730847387782),(413,1787984033285242952),(414,16174653606),(415,8892344075503913009312),(416,1805998431794724936),(417,1117015867454496920),(419,3025599326898532638742),(421,1085489569611653262),(422,1824012830304206920),(423,139103322218696),(425,1765467133854670854),(428,1085489569477017735),(429,1117024664487215319),(432,9187343340451931603088),(433,14315123814493904764994),(435,1562796903413243935),(442,128452205653182433972502536),(443,132506990485703),(444,4612231001816558919705),(445,106394769969700992501547040),(446,8855446081008154804368),(447,1121528814004248735),(448,1008911880251703329),(449,4611978784840907743254),(450,130874484952398222733271065),(451,9799065630),(452,118209983733895),(454,127005875413142),(457,132506252411040),(461,176480005349405),(462,25577393817150391245302900099447035596349722673158),(464,139104396042409),(467,69823657405504043420336230),(468,1441187618107940893),(469,72846304027460790325215385),(471,9187316312807323148346),(472,132503232118926),(473,37783396389401997921968183),(474,1747451636638908488),(478,8356976741353006003812947211067424),(494,123709823844512),(499,139104932995288),(503,9335174030106943537182),(505,72542411870129660921266208),(506,29319476661931262779564058),(508,132506654941329),(516,102265184837659),(517,14429634695),(518,119311441690777),(521,123324084749819052225364018),(523,2028471240184721180087657007497222),(528,1085495068377948360),(529,1013428127752880278),(530,9187559536327816569041),(531,42041906268709686603395381602063482902),(533,11584848044704326213661),(535,106113543577739),(537,119311441748110),(538,4464548965583463874585),(539,1013428127350218902),(540,15101231313),(541,8191322754810400415879),(542,1837523629186318408),(561,2434136767347830231678982132613144),(562,132505580740743),(571,1121528814205984941),(572,123709622509772),(574,1080969476168351805),(575,1396163716931960857),(576,136903761952921),(577,126456052449453),(578,75264635363109005894017224),(579,614086269754220192650973413528),(583,29319845695903474919931930),(593,1751918947952836614),(599,8701708381787306036197144228454432),(600,1769933346462318598),(601,136904298930380),(602,4464634540573453680672),(603,12987156408366782939168),(607,30831187482902893676478496),(609,299613227610234533879222730786),(612,136903762043084),(616,1540284404713578521),(617,819687571398582299),(618,1135043460572577885),(619,1035927981263011974),(620,139104395927756),(624,4464621025927757307936),(626,999917329071677587),(627,1884387),(632,1085491220020125856),(633,1693480467914219641),(634,14429905031),(635,14429708423),(639,37783396411920545747304477),(644,837766848141549714),(646,130304208887976),(648,118207567478919),(649,127008022642830),(650,37783101264017565484982304),(651,138554573078715),(653,139103321989273),(654,76170849999863175491092535),(657,3579060207449847046166),(658,132506654736553),(659,139104932995276),(660,136904701427881),(661,1288112510515544095),(662,1008911880318738465),(663,15100993671),(664,190221350682650),(665,122059750563975),(666,1117024664487215270),(667,131956831862838),(670,1067467474185052302),(681,9150553421901131235448),(682,1008889883777048600),(688,127008022716566),(689,10671579275),(690,5091414707190769605124212363845785),(691,1135039063399170220),(693,4132561611054912176172),(697,1589839392301080608),(698,4464621025927824416800),(699,16174973137),(701,1418687215110324256),(702,8892398124748231852202),(703,8892330557006704672910),(704,554653358258664498971074289696),(707,9187564043223227007144),(711,74962256289212361784475745),(714,203426093522994),(715,5111761489374380171312191714361374),(718,87420973432966),(719,118208171557011),(721,7708172341677331189921802071990303),(722,10552330337158728777759),(723,1040434330541932691),(725,106113543618705),(726,7707625169460437396075983185518664),(731,8486511197880870289497),(733,123617277192009961460531234),(734,4612208495364301062176),(735,554655172754491308109415579679),(736,1117024664621359272),(737,1085490119367360680),(740,1950127362490720288),(747,1585335794821431328),(750,139104999932085),(752,1562817794536857632),(756,8486502190684971319430),(758,15503999111),(761,1126002723126616203),(762,37783396411922746716946464),(763,4612231007314788188185),(764,3514655),(765,3547451),(766,4612172457770182328380),(767,132506117922989),(768,824242854582894678),(769,136347495178271),(771,9224412479432728854670),(775,11812348043),(776,3514649),(777,3547417),(778,3416349),(779,3514653),(780,9187491980683266064544),(781,3383583),(784,1558298802350678045),(785,3547423),(786,121510599155912),(787,14647165183078376472610),(788,37782141889192400691372058),(789,98967859069096),(790,26576027750),(791,1121528813266321613),(793,19647221500728248306376718),(795,999899733798363233),(796,106115422879912),(797,8191349782456284315798),(798,76170813146888729195405362),(799,26307592294),(802,3449143),(804,3547447),(805,3383611),(806,3416379),(809,37783396389387154447810586),(810,11409891467),(817,3547457),(818,3187043),(819,3689727158897085054986),(820,58035339139943329654644769),(822,3219811),(825,711649014735487006),(826,1062972119686938792),(827,3579064712150798041117),(828,1080990364205138054),(829,6899906541266771706006),(830,11611021454),(831,8228090128972368904350),(832,3383639),(834,3579082729849721454614),(835,3514711),(837,137452510912685),(838,7932816104309470052406),(839,98967590625448),(841,3514715),(844,1080944184179867760),(848,3514721),(849,80273610948636),(851,74961665822245421801144352),(852,67404735729000126688329882),(854,139104395854000),(855,123158188392481),(857,1085482422718914702),(858,12987070839973862440977),(859,1013431976513429702),(860,132502292406414),(861,1013428127349784723),(862,15238010518356749910103),(863,8855473099305840271515),(864,1414199006430904349),(865,1117025213840326871),(866,3416435),(867,3449203),(871,963870386419859479),(872,1441187618846146589),(874,8892199935024653729945),(875,122059079401553),(880,3394570222326268510222),(883,1139534415212937376),(887,3383667),(889,86865780940828),(891,238047958810646),(896,1085494517749522601),(898,136900741783705),(906,98967590600846),(913,136902151110828),(920,9335178533710530838743),(927,9335137992517187469472),(933,563009332015751197),(941,139103321710745),(947,8301904116411758010391),(949,837749804301860922),(951,864771402066083904),(952,5050916748228279694518374927654944),(953,26106183779),(954,963869287847886934),(956,1008886590141939808),(957,98967926169768),(959,98967590600871),(961,72846488431799447537066016),(963,12483518599),(965,1135006073687965820),(969,16779067531),(972,842273747176202390),(973,139104395853993),(982,869297544232173721),(991,139103322218705),(1003,792354167776081625900378226718),(1004,1121502420691009566),(1010,75263897254628334729142302),(1016,136904701567180),(1018,136905372786903),(1020,8892344075503912878225),(1024,1008889885924794401),(1029,136905372786881),(1030,106114483224718),(1031,2629919),(1032,3394570222326268510230),(1033,9150621011629736509529),(1034,4464503896599559356441),(1035,1288061931168718870),(1036,122059549188238),(1037,14899847313),(1038,16175169681),(1039,3449209),(1040,3088705),(1041,1441290985153241120),(1043,1008908577555079195),(1044,11409866887),(1046,819754099772031030),(1047,4464634536726975152160),(1048,69521130730605173451858054),(1049,136904701649111),(1050,1035930175721955355),(1051,13023838195441448722446),(1053,8855473062466563088465),(1056,921139227927490594241308688466),(1057,1085489569947058347),(1059,12550717582),(1061,10551929455768729026591),(1062,1080969471201878075),(1063,94018847850526),(1065,1288061931168718862),(1066,846818694612989590738297348151),(1067,1008911880251637793),(1068,1013431975237787790),(1069,123705729663121),(1071,3394592755167879487510),(1072,4612231004564196950045),(1073,9150670557827942711496),(1074,109962371203209),(1076,842260001467932702),(1077,10551974489564368805902),(1078,1139548161054187691),(1079,571983612040409045366091284506),(1086,1139548160853295306),(1088,8892339541114805747854),(1090,123709823656081),(1091,968361891486441614),(1093,8486511167094544711713),(1094,138551150198956),(1095,2892097),(1098,436893146400661518),(1099,37782916774043986778521632),(1100,3383643),(1102,3394592740324405362710),(1103,2580767),(1104,4612208481068501950493),(1105,29319845686888028321480733),(1106,1134987379708313724),(1109,139104395993248),(1110,127008023118026),(1113,9335178522163108225184),(1114,127005875372202),(1115,136904701657257),(1117,3383607),(1118,4612231002365173915680),(1119,1950094376806252576),(1124,4612208495362153349152),(1125,3449175),(1126,1292580927314640918),(1127,3579082729849386254368),(1129,3209981194294905790490),(1130,139101174341792),(1132,1396148323769171990),(1133,9150593984536427307062),(1134,176479401689170),(1135,3416445),(1139,11812552863),(1142,567633029930309882286298955865285592301590),(1143,9224218816401340997766),(1144,137451907014829),(1145,9224214310052062019719),(1147,12550799526),(1148,1013431976714698841),(1149,10671571094),(1150,544999332425162777),(1151,8855446079355061403737),(1152,105563854987328),(1153,1414163272303042586),(1156,3416411),(1157,3394597274162481569814),(1159,190221686333466),(1160,1135030815182258288),(1161,132506654916777),(1162,1013431975707672735),(1165,127005875323022),(1166,138542827675707),(1167,1013393482733314071),(1168,2398292919958622093326),(1169,123708615418001),(1170,8191327264458348617875),(1172,9150670557827942449320),(1176,132505715417264),(1177,594281042588206540237015482510),(1178,16913268829),(1179,137452511010989),(1182,37781108803955435071840270),(1183,1135030262003638302),(1184,4280036471257505914906),(1186,1711436585998450748),(1188,83572547919905),(1189,4612208486566060326944),(1190,132506252083360),(1191,616564265231091863081573466134),(1194,1080950779504238625),(1196,2398346977999168208922),(1199,206716306915413),(1200,1693419988130209817),(1201,1135043456143368222),(1202,1139548160517439581),(1204,1666400589724663858),(1205,170428262178838),(1206,4611978784842451255318),(1207,1035927981263085710),(1209,1414162722278686746),(1210,999887088878010503),(1211,14020088509751603503133),(1212,1085491220154237070),(1213,139104396001450),(1216,139104395952309),(1219,1139548160517701813),(1220,12684992654),(1221,11409891470),(1222,2804242887868810346502),(1225,16912228445),(1226,12282364039),(1227,132506252443864),(1229,68010010295535137878188065),(1230,9150666047630171045977),(1231,127008023068814),(1234,13960298655),(1236,1135044010866090200),(1238,864795044787683505),(1239,11141374091),(1241,136352328163480),(1244,563016479713468438),(1248,11141234827),(1249,13557612703),(1250,106115020226720),(1251,15101149329),(1252,1135044010866049236),(1253,8191075032088930558091),(1255,37782510801555876745568270),(1257,3210066767637171748890),(1259,132506722246832),(1260,1013428127618302105),(1261,12886196257),(1263,136905573990569),(1264,1292586425544015904),(1265,10551929440923711389721),(1267,3394534208372723671062),(1268,11812520081),(1269,9187491980683735875734),(1270,2029367045683685826574),(1272,1121528813870252208),(1273,132505110650929),(1274,1589857538269470750),(1275,29319698112917294823981078),(1276,29319698112917294823981070),(1279,127008023134358),(1280,1558314197057093658),(1281,3579082729849385910298),(1282,522471439019425866),(1285,139104999981261),(1286,999886538719543441),(1287,2029367045683685834774),(1288,3247018787734728941582),(1289,37782916796576828725092377),(1293,15237537574424842526742),(1294,563003285641371677),(1296,105563720712225),(1297,616564265231213465769741877280),(1298,1008911879848075288),(1299,131956428562528),(1300,12282216481),(1301,1558296054108479519),(1304,10551929453568162258970),(1308,1121530463808970968),(1309,1035949974448898253),(1311,1558296053571608607),(1312,1013428677173059743),(1314,1013431976244936864),(1315,132506990280809),(1316,1049465169229775018),(1317,105563720261665),(1319,37783211921946417352228890),(1321,1126002723126591515),(1322,127005405561001),(1323,554652149554246349470814175258),(1324,122059750949009),(1325,14021083914122044071965),(1327,2176963516271499100182),(1328,12618009843415447429145),(1334,111838256409773803523727442),(1335,999917878961758343),(1336,113650464570084781338320918),(1338,1013428124329910414),(1339,4021727996733640753158),(1340,7932964726946336424000),(1341,105563720646689),(1345,3039579),(1347,3579064702804949336093),(1350,1441205211435073561),(1352,1932110766434099222),(1353,131956831895610),(1354,1818811),(1357,106114416058422),(1358,9335178537559492624596),(1359,15168258235),(1361,7674638256168789745799),(1362,8892330530616881914001),(1364,414378998433767455),(1366,139104395927753),(1367,87971601784967),(1368,106115422855195),(1370,1589806406549372957),(1375,137455128559821),(1379,1135044011470029001),(1381,139102986518701),(1382,1441220604597854240),(1383,11806479192865622065184),(1386,2072798),(1387,136905372598441),(1389,86871083065377),(1391,1139548161054572717),(1393,139104932995265),(1398,4612231016111217016920),(1402,3394570237169742635030),(1403,1008893188151312417),(1405,8486367051903113371681),(1406,87421510402183),(1407,15034196169),(1409,14899789963),(1410,10551929453568162258958),(1411,12987052816778589241376),(1414,15975443353523980730400),(1416,122059751006406),(1419,8191268687422998847627),(1420,1080969475564863632),(1421,127008492830855),(1422,15503679623),(1424,2072791),(1425,8302034750498034417817),(1429,9335178537559492665549),(1431,188022394642454),(1432,188022394642502),(1435,80273879416966),(1436,122059751006350),(1437,3394534208924291514397),(1438,2072801),(1439,131956831666206),(1442,1008893188150403102),(1445,5829463893707281661982),(1446,37782510923153068228083743),(1454,138553901154417),(1455,170428262178854),(1456,1004405533187612826),(1457,1013428126947156118),(1458,3579064714899577110557),(1459,74960116147105199498666038),(1462,37782510891631169639940128),(1463,106114013339790),(1464,14020088505352482938909),(1466,1135030262003892257),(1467,9335169526511208825020),(1468,124257431937182),(1470,75264524538501884481355806),(1471,13960265887),(1472,968376734960574611),(1474,127008761372838),(1476,1666395639640449079),(1479,1135039062929588411),(1480,999886538786676871),(1481,8892366589103600558214),(1483,1035947225669755014),(1486,12617969311018801094687),(1487,13651153631024781942839),(1488,126458737115275),(1489,12987070831177165439005),(1491,76170628670472686065549516),(1492,563016481458888792),(1493,9150593972440189042721),(1494,837768498281513018),(1495,999887088878035079),(1500,810742502202261534),(1502,864790096045736000),(1504,563016479378202653),(1505,8264704361502197080123),(1506,7933045808232840503438),(1508,8486322025806873870470),(1509,137451504312490),(1511,1042415336882693115867868577814),(1514,16980394157),(1516,8264857502583775559738),(1518,1135009366920347677),(1519,1116976276981882908),(1521,123157785321530),(1522,139104396050608),(1524,138550947881021),(1527,1135007168165814326),(1529,16711868617),(1530,16778748085),(1532,16913244361),(1534,11812397191),(1535,1085466478122352670),(1536,1121528814205984944),(1537,137455128559789),(1538,15906218150),(1539,9150404799260976144438),(1540,118761685926038),(1543,1558296054444023837),(1545,1130522268155568263),(1548,128106460790951),(1549,1117015867252736089),(1551,7121253957702868254750),(1553,138554573111420),(1556,9187347838004714782750),(1561,138002333827214),(1563,3579064714897765146646),(1565,549708248927772503640134795290),(1567,16980222122),(1569,123158188507169),(1570,9150593984536695742522),(1573,1116991675178483832),(1575,12618581870388051640342),(1579,1288131750157082638),(1580,86871821705354),(1583,9224457534122512220303),(1587,124806650757288),(1588,9150666051479267631272),(1593,9224286370945775779998),(1594,9150548930945954291766),(1597,124806852067470),(1604,123709554950289),(1606,9298285045013020025002),(1607,127006546411689),(1608,127006546550953),(1610,810742502202212376),(1612,139104597450940),(1615,3039519),(1617,14020363234277547540538),(1618,136905372475564),(1619,11811512359),(1621,1008905284121591904),(1622,5387097863744826122273),(1623,83572548182049),(1624,10603683867),(1625,1288131750157082646),(1626,7896044219949998620695),(1632,1396163716931960863),(1636,11585897383967863488556),(1638,106115489857681),(1641,869297544030847121),(1644,10670530583),(1645,5866627601131146502176),(1646,1085491219751231641),(1648,3288653839),(1649,1121528813870096557),(1651,1558298802887548957),(1652,137454792818861),(1656,139103187722413),(1657,173177041248294),(1659,10738720922),(1660,4612122915975593197590),(1664,19647258443769187041280026),(1669,1139548160853024941),(1671,100616656527502),(1672,157785824878614),(1673,3579064714899308666909),(1675,9335061411529963667552),(1679,1134993974026280990),(1684,72846488039968137544212512),(1686,123155906691105),(1689,86867928915998),(1692,118477903405421912725274630),(1693,79171347292193),(1695,9187253260212845617182),(1696,98967590600732),(1697,1121528813870252237),(1699,1666385744035799095),(1700,1666456662535790647),(1701,1035930177266040893),(1702,132506990280849),(1703,1670871199909281824),(1704,270248416926547994),(1708,105559626588224),(1709,1085495066498539680),(1711,837722860897443871),(1716,86447494099215536036773902),(1719,131956831944768),(1720,86871619936289),(1721,9150422813660022513722),(1725,9298275989428407902297),(1727,5829855727767865974814),(1728,9298122867041077305433),(1729,114860719424505931408826398),(1734,3247018802578203074582),(1735,1135009369000501275),(1737,1022435325195247754),(1739,76171551088737315873718442),(1741,7896044216647773003834),(1742,963853889651286044),(1746,309519165554683262270900936718),(1751,11585046203638290464813),(1755,9150548933144977547322),(1756,138546787082267),(1757,102262970753082),(1758,1135039062929555595),(1763,126450682781723),(1764,136355549855864),(1765,842273747645841542),(1766,131956832206944),(1770,4612208489316382900256),(1773,4611978784840907743246),(1782,614087780911395617997314596928),(1784,127008761233591),(1786,26297162157915291007500302),(1789,3209999211442194341914),(1790,1139547609889472693),(1793,1080966172666945587),(1794,1950160895380545558),(1795,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a057c05b015d 0x16c1b1446380b6 0x16e02d839c86c7 0x1a621cec61b02a1) (w 0x12ec4f545af8116 0x172e16f80168977 0x102205ec22b0179 0x4fc5a244098296)) (q (w 0x179e26388008ba7 0x28a22f5c4bd0e7d 0x1dfc15645ef8296 0x17c62e3887c855b) (w 0x1092320c6691495 0x178c01f442587d2 0x27e04f85d2807f 0x1f522dfc13f0b7d))) (q (q (w 0x8ac16d465790aa 0x12be21484ae85b7 0x19a607188cd1461 0xed2335c4ab1295) (w 0xa944af82770946 0x1e4c0458c7a876b 0x49c44e466f842a 0x1372338c747126a)) (q (w 0x1a4625e891103de 0x1caa068c23101a1 0x1f435c469985ee 0x8fc0fd871480fb) (w 0x41e08385108d63 0x146170805105c5 0x5a288c9550f85 0x234c369c0cf0a26)))) (q (q (q (w 0xac43d882750302 0x1b6602681aa8303 0x1ec223ec32308f9 0x11f623e82b112b2) (w 0x1b7e18282210ba9 0xdbc009849b082d 0x45408884cb099e 0x12c32386110d42)) (q (w 0x5c44f682a5141e 0x4cc02d404b81aa 0x21ac26584cf0026 0x17e43508115029e) (w 0x4e06a81710c22 0x4cc24d858d1405 0x181430484a30682 0x5405884190196))) (q (q (w 0x5c408a811106e6 0xdb41da4015851a 0x133c099801b0936 0x1a940a7886b0996) (w 0x5430686130c36 0x191c4b085b9054e 0x35402580130db6 0x18aa009c46102e2)) (q (w 0x80c16c4015938a 0x6e12e89c50b16 0x1672025c10f195d 0xaf421785ab005a) (w 0x6240be81630e6e 0x96c480404b8096 0x32bc0b18081047e 0x12e08781890096))))) (q (q (q (q (w 0x5202dc25b13d1 0x43c0f181db0452 0x6a058c25b010a 0x1d7c1f689c516fa) (w 0x16c058888b0ad2 0xe0457b822b04b6 0x43c26381630096 0x3444e0401b82e2)) (q (w 0x33dc656806100be 0x58c0498aaf057a 0x2832025cadb195e 0x183a02dc0e9098a) (w 0x26bc10a8b170462 0x95c5d787150382 0x28940b182bd0cfa 0x12c04184c70036))) (q (q (w 0x1e43af405f898a 0x1e8c0bb874e80c3 0x1d8c0bb87c680f3 0x32e63380528163) (w 0x1e72068c0cf0551 0x177c49f41159c06 0x13f42c94171892e 0x70606a8a0e82fb)) (q (w 0x329c17341db84ea 0x80e32386510546 0x35cc417422984ea 0xc644d642318f66) (w 0x178c43685db116a 0xa360f08c050456 0x34e216cc1350f45 0x93c42b43198962)))) (q (q (q (w 0x3b401e436d84a2 0xdbe12d8ada807b 0x1d3a1b9c1630666 0x32c46a843b59abe) (w 0x89c11d81d1076a 0xbe43d689c50c56 0x8ac0208163059a 0x27c657436f86de)) (q (w 0x1c8204fc01b098e 0x272c3bc44178056 0x130416f8b8117b2 0x96c307426784ce) (w 0x105c39e81790e06 0x5e4381815d013e 0x57604f84170e7a 0x189413488ad01e9))) (q (q (w 0xcfc235846d0842 0x13041f4839309e2 0xaf46de859c81eb 0x3d43738027011e) (w 0x5740b184c11482 0xcc400f40318062 0xc448a8478803f 0xc60ae81630982)) (q (w 0x96c16d846d1911 0x35040fa88f682bb 0x5744348cd302ca 0x96c018809f082e) (w 0x27e0b18ccd0532 0xfdc23c834f09b5 0x130404f809707e2 0x174c018832102c6)))))) (q (q (q (q (q (w 0xbb43a340318062 0xcc454a86fa812f 0x25c0b3870b0e1a 0x137c5fc8049084a) (w 0x130423784db0152 0x58c11580410062 0xc40cf816301ea 0xb34018409f82c6)) (q (w 0x2ee40b58caa8153 0x21433e415d9a82 0x27c054815c82cb 0x2a601882c702ca) (w 0x1fa43af816b0e85 0x144c05f802682bb 0x27c0548d2c817f 0x27c0498886813f))) (q (q (w 0x25a2018c1630062 0x25d204fc4911506 0x2a608181630982 0x252437e81790e6d) (w 0x5ae57d87e68207 0x29ea03cc0790f51 0x28820bcc0a90062 0x2a401881790076)) (q (w 0x2a40188a208077 0x9040fd877a82f3 0x33426d4269847e 0x3dc237829b0242) (w 0x1c0b184c102f2 0xc40548c430076 0xee05887ec800f 0x14b2054c0311885)))) (q (q (q (w 0x13040b1815f0062 0x2c6018829701e6 0x28405281fd0085 0x286081802a8087) (w 0xc4237810302a9 0x28601880a0814b 0x58c26080a509bd 0x30c1df8442819b)) (q (w 0x29d40ad8059027a 0x33405280a101e6 0x16605881630982 0x137a050c163033d) (w 0x10a052c1630982 0x58c2358479075a 0x20c49184df000e 0xfac05081630982))) (q (q (w 0x182021c0590162 0xc4013816b0ad2 0x1034013816b144e 0xe0442b83e307da) (w 0x29ea02cc0430062 0x10c018805907d6 0x5b4591885680b3 0x20e01881630982)) (q (w 0xc462180590149 0x130440d40a58086 0x20c2398469065e 0x288402180a500b2) (w 0x2762021c0430062 0x43c510405982c6 0x16401540838062 0x2a41f580a90106))))) (q (q (q (q (w 0x982015c03114f6 0x1dbc4cd86a30142 0x2e040038031037e 0x1660b180430056) (w 0x3cc133864102b5 0x58c26082970d5e 0x10c01580070062 0x10cc223400780b2)) (q (w 0xb92015c4c1088a 0xb3c0f3403184f6 0x240a021c22b1826 0x193408881410286) (w 0x25ac32386430c22 0x130415c807280b3 0xf6c0b286f08107 0x138c02940a18e42))) (q (q (w 0x100c24685910716 0x2264260871f0bc6 0x1c84266869b0dde 0x16a424b8057014b) (w 0x130460d80a10386 0x22cc51240578b32 0x1c3a054c5e302c6 0x1c8405280b1893e)) (q (w 0x306c05081c30b52 0x15c05485990982 0x15e26087211b02 0x112426083e71835) (w 0x13046c0805711fe 0x131438840578e42 0x2e2436586231096 0x2892050c4c10e3e)))) (q (q (q (w 0x130460d80a1059e 0x20440938d9c8143 0x289426287110d9e 0x1c840508d9b062a) (w 0x100c60d82c30e2e 0x1c8405884c10e3e 0x16642d48057192a 0x1c842608d811836)) (q (w 0xcac2bc84cc80af 0xf9c331869b11fe 0x1c4451586951132 0x130460d87211b02) (w 0x28638d8a250892 0x8ac6b886cf1021 0x1c8426080a1026a 0xa3464a40a18e22))) (q (q (w 0x16dc1098bcb05aa 0x366c47f83150ad2 0x178c26280a107ce 0x15c4ef87211b02) (w 0x1c7c20184491836 0x2b7c64a40a18982 0x2964ef85e31bfa 0x15c05284970141)) (q (w 0x130460d87211b02 0x178451540578892 0x2961088dca8143 0x2541e881a50de1) (w 0x1a6c195837b0486 0x1b434a88990cc6 0x2d8409186e10922 0x277c10282b9192a))))))) (q (q (q (q (q (q (w 0x1c44390871f0b8a 0x294115871b144a 0x1c3a04ac4c10012 0x366c04a85991142) (w 0x8ac512871b0142 0x12742e68c1b0892 0x1c7c20180570e42 0x25626084c50e22)) (q (w 0x127440881270e1d 0x1c7c20180570e42 0x130404a86cf0e22 0x1c842628d71098a) (w 0x1304678801680af 0xf0c2738052812b 0x4ec62c89890b4e 0x178c10585f305de))) (q (q (w 0x1dd45b084c500e6 0x2405284c1002e 0x1cc00b80830586 0x15c2608c1b08a6) (w 0x130415c8c1a8107 0x2b340bd84ac8143 0xe5c32c833b0d2e 0xd1c40b8af50c36)) (q (w 0x1f8c3dd838101ae 0x295c3ea40a98eae 0x9d43ab81350982 0x2a411585d30f2a) (w 0x1314201844d08ae 0x130404187d500ae 0x178c68b88ee819b 0x40e2608c1b0586)))) (q (q (q (w 0x2d8409189351021 0xe046558103014a 0x8ac16180a10012 0x1d5c06b84031836) (w 0x13043ea8057098a 0x15e04180cd0f52 0x1ea4050c5e317e9 0x16fa052c083019a)) (q (w 0x83c14282f90626 0x40e26287570bc6 0x1f54088c2f3026d 0x1e5426084c50eae) (w 0x20c06687a900ae 0x48416787ba8243 0x306c05281031956 0x20c06687a90982))) (q (q (w 0x15e26285d300ae 0x20e4258c9f173d 0x29633485030431 0x1aaa02bc4bd00ad) (w 0x166464c40cd869a 0x127c21a882f05f2 0x15d43ee82730e76 0x13043ea822b0f72)) (q (w 0x1d12081c4c10fbe 0x13143b080d7186e 0x48602b81030fd6 0x49e2f18403084d) (w 0x198c3118613015d 0x1d440a987a28277 0x50e11581270283 0x26e434083d10779))))) (q (q (q (q (w 0x15d402b8b2f0a46 0x50c0a0815380ae 0x506262822b00ae 0x32d420186770e59) (w 0x1304090814101ae 0x50626280570206 0x1e0c1e083b90d65 0x15c09341438aae)) (q (w 0x139c14a8d6e82ab 0x40c11581550002 0x5560a0812100ae 0x5540a98cf90f8d) (w 0x48402b81030456 0x258c49f882e82ab 0x1d44143875f0286 0x40c115815501ae))) (q (q (w 0x13140a0812100ae 0x4cc09d86888283 0x100c06b8815085a 0x1f8c26287570f76) (w 0x8ac09081410eee 0x1d12081c0570206 0x1e7c26287611a26 0x1304081807300ae)) (q (w 0x130409380728243 0x1b3c039805702a6 0xb6440a413b8982 0xbd43b480128283) (w 0x994245813509d6 0x100c3428c37102a 0x1d3403a874e82a7 0x30dc009415382a6)))) (q (q (q (w 0x1d443b6878f0f7a 0x1e243fd801282ab 0x4e61b89b90f42 0x4c3a6896311f9) (w 0x4ec0a98155062a 0x40c03980570d9e 0x4e26281210982 0x183431180af01e1)) (q (w 0x286c34487a90cb2 0x195c1bc81350266 0x100c40a88fd0d9e 0x13143ab87eb0f2a) (w 0x15c00987770fc6 0x4e260810300e6 0x342c10d831b1059 0x1a2407883848207))) (q (q (w 0x35c1158c4f1372 0x1d5c3f5838102de 0x4c03d801b098a 0x175a009c0570982) (w 0x5043a8401b8ae6 0x1e34658881481e3 0x3c6078822b0e9a 0x1c3a009c4bd0025)) (q (w 0x1c9c0a187190cee 0x1ca402b84030aea 0x1304009871b0e3e 0x166c53684be8243) (w 0x1bbc340849d0806 0x1cac09dc5d70d36 0x15c39085550242 0x1ca4260871f0e26)))))) (q (q (q (q (q (w 0x48625e80130e36 0x19144658a710859 0x1c3a0a0c61f103e 0x15c25e87211a26) (w 0x130438f84c50e22 0x4c090822b0e2e 0x1f5450e873a8027 0x13043f08057097a)) (q (w 0x50e67c87b48243 0x7840698689165d 0x50a069c00100ae 0x1ea42738a93023a) (w 0x278c09980ae823b 0x1eac33186230c26 0x363434487a30ed2 0x130400b80d7165e))) (q (q (w 0xae400940af80ae 0x3c085867a82a7 0x2426081530586 0x254090410b8026) (w 0x25406b80d2812b 0x2560a580010216 0x762069c14b0215 0x2bc04a80d309ce)) (q (w 0x34e05080ae812b 0x19fc29483c51315 0x4c06980d78426 0x1c52085c14b015e) (w 0x48654f83c303e6 0x42c27380af01a6 0x7240e182d4815f 0x1d3a04ac095015e)))) (q (q (q (w 0x1a2432487e512d6 0x1d343678a610d0a 0x1d5420187570572 0x9a41e18ce8815f) (w 0xb0c5dc81e10166 0x34e26280130bc6 0x25ac152821f054d 0x198c32483270656)) (q (w 0x1a1461b8689093a 0x34c3a686cf14c2 0x12f43ab8403015e 0x1d543ac87490ea2) (w 0x4c02b84c1098a 0x2b343a740af812a 0x1a941c58663153e 0x1d8c49f85d7119e))) (q (q (w 0x15a43af8c0307de 0x1d543a8875d0806 0x139c25e84c50eae 0x15c26085e3015e) (w 0x120a04ac0950026 0x13141c040af84a6 0x32ca04ac4bd012a 0x2cbc3448623062a)) (q (w 0x1304115807300ae 0x130411586cf1852 0x34e00982cf0026 0x1a22085c2c90025) (w 0x8ac0398b2f1c0a 0x157c0b841538982 0xc740a987570d0a 0x1cc02b85e301a6))))) (q (q (q (q (w 0x130418a822b0d9e 0x54e0a187a881a7 0x54c08582ad0d51 0xb3c6c689e30246) (w 0x1a24311801301a6 0x1cc3678057165e 0x55626080950456 0x56e3ab8d1f0d09)) (q (w 0x278c0aa8ab102a5 0x1a24311815b1b1a 0x1b3c0398057165e 0x254069822b0982) (w 0x42c04a40d3898a 0x4746c6815a8217 0x974014862b0416 0x4c02b8ae3059e))) (q (q (w 0x8ac26086cf00e6 0x2a4c6c68b3e823b 0x139c03980570242 0x474260822b0d9e) (w 0x5561278482823b 0x42c262822b023a 0x174c25e80d3012a 0x55204ac4bd098a)) (q (w 0x2c425f40d38456 0x2894390871300ae 0x13e404a84c10e3e 0x4d454f87188163) (w 0x42e4678a030716 0x2afc24e85270e55 0x1c8400985e30216 0x1c7c20184c50e22)))) (q (q (q (w 0x2c427380570982 0x1c941818095144a 0x1caa009c0950162 0x363424e8719062a) (w 0x35c4367871f0d0a 0x15c26084c50e22 0x4c11580950e42 0x50409b4013897a)) (q (w 0x28e414e83b080af 0x178c2ae8986812b 0x5c30087988163 0x2eb2085c0130982) (w 0xe208ec0130582 0x47410988470786 0x1eca01cc5e30bfe 0x5062608c450aea))) (q (q (w 0x84c1388dcb14a5 0xe403b8141163a 0x42f1866f056e 0x1ed201cc01303c2) (w 0x1e3409d80e3024e 0x31143d987a30ed2 0x15a03bc4c100e6 0x314228811301c6)) (q (w 0x1cc27c80770426 0x32a01cc4c10072 0x17fc15b82c10b86 0x33a202bc0130bc6) (w 0x9a463383c30166 0x178c15b82c10a6a 0x31a2059c1e10026 0x15c05940c583ba)))))))) (q (q (q (q (q (q (q (w 0x1fdc1b1881080af 0x113c0718403026a 0x2ce2e588db08a2 0x172c065c0e31b19) (w 0x50612c8524824f 0x55620186770e65 0x100c4258bcf0c3d 0x172c46d80e304ea)) (q (w 0x138c10c415b8982 0x236c0ad82750806 0x29520adc4c10b96 0x16640ff85d90a72) (w 0x1b1c598859106a2 0x5e627185e31196 0x32c26081550b95 0x15c26085cb02b6))) (q (q (w 0x56c6c640398072 0x1e5407181110f52 0x1eec02b84c10faa 0xb1400940398072) (w 0x62c1e089f080af 0x350a04ac141012a 0x25423d84810aee 0xb2c00940958026)) (q (w 0x744285894e8223 0xf0c345417b89c6 0x8342f1823b0482 0x2f546468238833f) (w 0x8340cf817b034b 0x100c0718111175a 0x1cc04a85e30f1a 0x4c22482d30982)))) (q (q (q (w 0x6fe1e1898882f7 0x28414280d7126e 0x178c0bd80d78426 0x1b34420417b898a) (w 0x1b141b183410cca 0x127418f868307ae 0x38c5ce849b0932 0x1e343d88403097e)) (q (w 0x70e3d187ab0ed2 0x44e260811300e5 0x44c0718d11026d 0x16c427c817b0386) (w 0x254260805700e6 0xa140df82aa8227 0x44c06b87a8826f 0xe402b84c50bc6))) (q (q (w 0x28144c4896481af 0x17141c583c30b32 0x157c271850b0a9a 0x67c10685e317aa) (w 0x145458686948227 0x1e8424e83011456 0x100c088882d0226 0x15c039878f0f3a)) (q (w 0x4c16980950982 0x864140861e82f7 0x9d407184031096 0x15c001817a833f) (w 0x130402b8073033e 0x5ec0cf879482f7 0xe402b807301ae 0x34cc25f40398982))))) (q (q (q (q (w 0x1d54228874909f2 0x131401c87570982 0x35e26280390ec2 0xb4c05081371771) (w 0x1d3c162884f0bc6 0x165a050c013098a 0x2ee4089813782ca 0x100c3ab82d30222)) (q (w 0x4c04a84c10eaa 0x35c05082df098a 0x193c17040958072 0x5c42a382f902f2) (w 0x2c42ae82071772 0x125c49f8acb187e 0x112424084bf071e 0x15c3a68275012a))) (q (q (w 0x13e400985e30142 0x1d5420187570e92 0x35c26284c10072 0x9fa01cc4c51886) (w 0x73c29e40578a42 0xfb41318d4d035a 0x1ca04ac08504be 0xec2050c4c10216)) (q (w 0x2c600982b70582 0x4c15b82c10c55 0x42e07188d881af 0x4c088c2d3075d) (w 0xb4c38280288227 0x7ec62541658026 0x5c600982b701ae 0x5e62ab89810ce9)))) (q (q (q (w 0x2c62f883c30161 0x47600982b70239 0x5ee00982b70f15 0x4ec6ea83010ed9) (w 0x35a0dfc4510b36 0x5c20bdc17b03f6 0x47400981bf058a 0x7ec655411d8142)) (q (w 0x5ec08e82b701ae 0x139c60187930162 0x2c62f180130072 0x1e6c4318aff02f1) (w 0x155c2f883b90a4e 0xe42738c03157e 0x1dc3a740d78bc6 0x2d343b04077898a))) (q (q (w 0x47646d8451039a 0x4d40938bef1405 0x5c609d8762824f 0x47409387490ec2) (w 0x131426080770806 0x139c3c98c030142 0x35c05885e30072 0x47613a80a480ef)) (q (w 0x4d420188030f42 0x1a542e4878e824f 0x127415a8a2b01c6 0x49e2018039024e) (w 0x28426282d31a7e 0xe427387931806 0x4820bcc0130bc6 0x139c60180b1056e)))))) (q (q (q (q (q (w 0x2c62f180130072 0x35c03b81790225 0x178c01c84e71806 0x100c08e40778162) (w 0x209c3f387a90f2a 0x28426280770eae 0xe427387931806 0xce203bc0b10bc6)) (q (w 0x84c54f83c311e6 0x178c26280b100ee 0x4a03bc03909ce 0x8340d240b18582) (w 0xf0c38a40d78bc6 0x4c15b80b100a6 0x15d43af40538bc6 0x1872058c7510ec2))) (q (q (w 0x14dc42580e311da 0x100c0298135024e 0x1e4c03b80d70142 0x2cfc2f1803909ce) (w 0x2a4c01c8077098a 0x1dc6e6803900ee 0xc5c5bc40a18072 0x35c05081210a2e)) (q (w 0xe427384c500ee 0x21433e805280ef 0x1dc01c84e710ae 0x59404a4053898a) (w 0x256042867d04be 0x12c57d856900c2 0x14c03b8039098a 0x15a404a87e880c3)))) (q (q (q (w 0x1843f384c510ae 0xe601c807700a6 0x1cca029c4b106a5 0x1861808bc112b2) (w 0xe203bc59b1281 0x264c5014039897a 0x178c3ca88db0206 0xe411580730806)) (q (w 0x2f8c40840958982 0x2540718a5f0143 0xe411580730806 0x18e404ac4090982) (w 0xe4405825d0282 0x19dc168815a81af 0x130403984030026 0x1ccc01c822b0f2a))) (q (q (w 0x44e01c822b0f1a 0x67c050c4090141 0x1cc201811301c6 0x44e26080390456) (w 0x31cc3038d970791 0x324433f8311061a 0x178c18a821311e2 0x35c0a581130072)) (q (w 0x271433e871481af 0x4c166825b010a 0xe406b81631a5a 0xe206bc4bd0296) (w 0x71404a4113836a 0x974069822b02ca 0x18aa04ac0d70072 0x35c0698095059a))))) (q (q (q (q (w 0x256009803904ba 0xa428682d11251 0x2714009825d0456 0x4c12e82cd0332) (w 0x4746968094823b 0x25606b814b0072 0x81c0e881590481 0x193432282e70216)) (q (w 0x28c413a861d0c3e 0x178c2048a930a6e 0x139c01c822b00e6 0x256260809501ae) (w 0x271401482270c55 0x34b4166825b199a 0xa6009822b02c6 0x97436a81c50241))) (q (q (w 0x4c089803909ce 0x139c18a8b8e8217 0x52c01480950216 0xa625e803901ae) (w 0x19dc22882cb0ec1 0x1d5c3a7872d0806 0xa4260822b00e6 0x25626280130072)) (q (w 0x1d8411482d3183d 0x19dc67384510d26 0x1d3c39684031962 0x1cc26287570e9a) (w 0xa426080390456 0xdca04ac0950026 0xa401c875706de 0x25426280138026)))) (q (q (q (w 0x1d84228813a812b 0x1d5c3a487d90ec6 0xb7c014822b00e6 0x130401c8095062a) (w 0x4e25e84c50026 0x9a2014c0af1525 0x240a01cc1e1071a 0x1f143cf88090602)) (q (w 0x35e067886e812b 0x2562085c4091966 0x35c1c141138602 0x218206bc1350602) (w 0x4c56a411d9b76 0x2ab431283348243 0x49e2e380270e62 0x3fe1f480ff0525))) (q (q (w 0x4c2018135022d 0x103406a8728822f 0x50622487eb13ee 0x236c228827514ad) (w 0x4c61d83cc82b3 0x59622880ca82b7 0x11243d4849d105d 0x3fe3d9802701fe)) (q (w 0x5c20188a10e69 0x1ed43d9859b01fe 0x202207fc1210f46 0x1e2a0bcc7c501ae) (w 0x35c19e8d93071a 0x7846f889131606 0x5ee000801306ba 0x9f4085880f064d))))))) (q (q (q (q (q (q (w 0x67e5e087368217 0x5c201810b0f8e 0x48407f817902f6 0x5ee03686d28217) (w 0x17e442988171096 0x4d43cf80950ca2 0x10342bb8b10834b 0x4c39581b588d2)) (q (w 0x44c0da871a8387 0xd7400181db0386 0x1e82089c013004e 0x100c09a80611bf6) (w 0x1e3c04187c6836b 0x44c041c017036a 0x42c07f8135034a 0x6c45c240ff8242))) (q (q (w 0x102413e82f08217 0x2b3c41085b28227 0x16242c182430a32 0x27cc2d941b18b36) (w 0x1ba4331881f159e 0x6c42a885d10dda 0x3fa0d8c59b0602 0x260465541b58bde)) (q (w 0x224455826b001a 0x5dc0a58a7b02c6 0xc0403b400d81fe 0x1e45d5803b104e) (w 0x5dc003807b0296 0x1de24b8aa88077 0xec0cd84dd0e32 0x1ec0b1816f001a)))) (q (q (q (w 0x52c53d83ed000e 0x4c07f81b50082 0x1b41a88df4801b 0x14c41c583cb078e) (w 0x3416c87a306ce 0x52c53d83ed0806 0x1ec0da804101c6 0x3600980ff000e)) (q (w 0xee22480271889 0x1ecc3d887a90aea 0x2142a1891a8113 0x5a07fc9c7018a) (w 0x207c2c884f30806 0xcac32c865d0dde 0x1bec3da824b0b36 0x31407f8b3d09c6))) (q (q (w 0x343d987b10112 0x6d603689f88337 0x1b430d852b0071 0x4d4195818d0cb2) (w 0x4c56a81788387 0x35c090880682f3 0x11440138016838b 0x73e2ba81c98892)) (q (w 0x70c12581d98e06 0x246c2a085e483bb 0x71406281dd010a 0x4c0cd800d02f2) (w 0x1c3412581c282f3 0x71406b80ff167a 0x35e00681790336 0x63431682470c4d))))) (q (q (q (q (w 0xbec042806d0e12 0xac44ac818105fa 0x1e743d887810fe6 0x5e606b800d09f2) (w 0xec3d985750f51 0x283c0bd818c8303 0x9d409a824b11a6 0x8643b980b282f7)) (q (w 0x1fac00b84030196 0x502059c79f04ea 0x2cc013835d0dae 0x5ec38580851032) (w 0x60409a84f90f3e 0x50600980d702f2 0x56407181750f29 0x205c0678513002e))) (q (q (w 0x1984036861b0d42 0x92c195818d0cb2 0x60409a814b03b2 0x55646d815482eb) (w 0x144c00180cf14bd 0x15d43ca419b804e 0x66c00b81590196 0x4d40a08175010a)) (q (w 0x35c0a581790302 0x1e7c0bd87b28283 0x5d648f8a0e82b3 0x9d40ac870b038e) (w 0x1ecc3cf81a5026a 0x9c1ae86b682b3 0x115402941818026 0x4cc09884310042)))) (q (q (q (w 0x28c40718cc1173a 0x1a040c080170806 0xcac32c861b1176 0x863b484f90496) (w 0x5c20184090cd1 0x2141e6807f06a2 0x1e3401086fb07d6 0x35c0a0817902b2)) (q (w 0x9d40ba40218026 0x14e013800308de 0x11c29884a71319 0x196432d80dd1132) (w 0xea4178807100de 0x1ccc12582ff0c66 0x37ec09a87650df2 0x14e09a8053002e))) (q (q (w 0x18460381c70f41 0xd44201815b0cd2 0x21403f8859002e 0x8409a805307d6) (w 0x50406b817902b2 0x52c37940218026 0x6d2010c02102d2 0x14e01380bf0892)) (q (w 0x14c20683d11621 0x59400b802706ba 0x2f43c781db0e36 0x4c3d182d90f76) (w 0x604469801680a7 0x14c05e878f04ea 0x1f0c4ed87a305b2 0x340a580210f8a)))))) (q (q (q (q (q (w 0x8604885ae801b 0x124a029c0131635 0x2cea030c40917c6 0x218a038c49f05fe) (w 0x2a742218345076e 0x1254067849707fe 0x17e4349814f147e 0x274c17380170ca2)) (q (w 0xe2c4bd8207026a 0x171c55f855709b2 0x1fe13a84e70be2 0x6342fc82430405) (w 0x74c36c40bd90a6 0x22ec32582a305ce 0x4c0838036817f 0x4c1c4803681af))) (q (q (w 0x125c2ee86b081bb 0x5c22884031406 0xdc31b80dd0122 0x2f2083c013026a) (w 0x171c50540bd826a 0x5060098a588263 0x226446f85a305ed 0xc0432c865b0c96)) (q (w 0x5140adcacd02b3 0x4ea0a2c7b31012 0x4ee3b48017188a 0x1a7c40f8a470b69) (w 0x173c2d68551099a 0x20bc22e845b0ada 0xf541264165893a 0x13342da851f0986)))) (q (q (q (w 0x1bac37486a1103e 0x116c2b6824302ca 0x13320b2c49d105e 0x198446f86a10b5a) (w 0x11740b2832b0cb6 0x20bc184830b08b6 0x1eac2b6849d1296 0x5963d7859b0ed2)) (q (w 0x4840a2800d0f6a 0x90c543874682eb 0xdc06e8995039a 0x338415141798026) (w 0x25cc3278645017a 0x2f613a854f040e 0xa8c4b981eb0db1 0x188c32485fb10a6))) (q (q (w 0x256417e82fb04ea 0x112401f80bc8337 0x1a9451f84cb0716 0x196205ec19b0d2a) (w 0x2fe0c6832b017e 0x1c3404284651791 0xd340dd81e9048e 0x126426185b908ba)) (q (w 0x66c05e86dd0936 0xbf406780bf0486 0x9d44ac8a0f05f6 0x1e240bc80830f42) (w 0x139c4018d8f0ff6 0x5d40908145001a 0x5d409081450156 0x188c12185a48107))))) (q (q (q (q (w 0x293c37682070412 0x24d4180859b128a 0x1ea43f587ed104e 0x20e090856d0106) (w 0x308c00680ab1b91 0x20c090800d1526 0x20e00680831b9a 0x43c07340bd967a)) (q (w 0xe2c0d0860b0136 0x25e434884b1035a 0x6413c8207009a 0x35a421582e500da) (w 0x196430d864b1132 0x4944ac832705e2 0x1ed43c4827d0e8e 0x20c2b6814b017a))) (q (q (w 0x213454940bd8026 0x2fc2b48740817f 0x48461140bf85fe 0x1d1205ec00d017a) (w 0x1ecc05e8acd0736 0x43e2a888c881cf 0x17341f4827d028e 0x2f4073859b0106)) (q (w 0x4c47c81b08107 0x516237801681cf 0xdc42b581350441 0x192c40f85b50ade) (w 0x105432c865d0746 0x22f4566894b1192 0x37242cd8a930602 0x20e00680bd0106)))) (q (q (q (w 0x1e3c0838b3d0f75 0x342e3824500fe 0x20c3e387c50f46 0x1fe00680831ade) (w 0x29da05ec08305b1 0x28042e780e1009a 0x1b8c0a7815105ce 0x1bbc31185fb0d26)) (q (w 0x13624e86cb0d92 0xd7c173820709ad 0x1124376843f0bf6 0x4c24e85bd0b9e) (w 0x132c1b585ac820f 0x19245af4147899a 0xdac2b541758d4a 0x1334265839f02f3))) (q (q (w 0x33c036810702ea 0x13ec0ab814f02a2 0x100402685930a0a 0x27c18283ff080a) (w 0x3743c782750ca6 0x1db424e81bf002e 0x1f042b4859b0f46 0x20c3e2807f017a)) (q (w 0x296c39b404d801a 0x2f6326890911be 0x100c00b863b0d85 0x187206ec01307fe) (w 0x3740cf40bd817a 0x33c0368979071e 0x1e8c05e814f02a2 0x1eec16c87c500fe))))))))) (q (q (q (q (q (q (q (q (w 0x20c0068d6f009a 0xcc439b404d8026 0xd641e8886280ff 0x20e0098037160e) (w 0x2f627784ed0ba1 0xc9c32c804f0739 0x1ed43b4827d0e6a 0x124417485d6809f)) (q (w 0x187430d89090d36 0x35a06ec013093a 0x35e00980370122 0x29c55188310281) (w 0x373412f83ed010a 0x340a5838110ae 0x1340bb800702c6 0x5060b48740820f))) (q (q (w 0x5b439383eb0ff1 0x4020abc01302c6 0x5042b481570296 0x5bc006814b020e) (w 0x943dd4101809a 0x97c35c833f014e 0x35bc53d83ed010a 0x1340b181010f8a)) (q (w 0x96009814b001a 0x1c52026c2490655 0x1792053c67d1a1e 0x11c456341018026) (w 0x16640878c00820f 0x1e8451c818b0602 0xb1c315410f8006 0x66416688d504b6)))) (q (q (q (w 0x42e0db810a8283 0x13e40138467074d 0x8ac0aa41578026 0x11440594169898e) (w 0x8ac00b81690196 0xffc10c40b3898e 0x3dc085416993fe 0x2141be40ed81da)) (q (w 0x3de013899f115a 0xaa432385f9102d 0x323c2e080ef03a2 0x3b41a180f70a86) (w 0x9d45818169019e 0xd741ad800309c6 0x13e411580b3004e 0x1ed2059c013098e))) (q (q (w 0x1ec456a80ed9752 0x131c05987b30076 0x24d44f040b38026 0x1e32077c4c71966) (w 0x5c263822b02aa 0x42e2048a5e81ef 0x5c07b815581c6 0x1c044c08bac82d3)) (q (w 0x125c34d84cf07a2 0x2cbc34280690d02 0x38c0b4803b0286 0x2cc263801701ee) (w 0x3be06780ee81ef 0x106c2bb83ab0911 0x4c013893113fe 0x49c12e80ef02d3))))) (q (q (q (q (w 0x9c22480b3098e 0xcc439e40b381ee 0x3de3f580ef8fda 0x1c5c5e0851b0f41) (w 0x5c07887330806 0x1e343cf8795004e 0x3c611583230006 0x6bc1cb84150199)) (q (w 0xd1c57a836909d2 0x100c06586690432 0x5b613a80e3026a 0xffc390803d13fd) (w 0x604413821903b6 0xd741ad8b0309c6 0x13e413a816d002e 0x4c0a580b301e2))) (q (q (w 0x125c2048810807b 0x102440a416f83ee 0x38c201816f0e32 0x1ecc3d48181002e) (w 0x52c05980f1007a 0x5a45b18416807b 0x4d452f80cf01aa 0x3c40aa801706ba)) (q (w 0xf412e814b0166 0x20540c0801681e3 0x25340ce87190812 0x97407887b30f52) (w 0x1b3a01ec0b3007a 0x5c15a80b385a2 0xc3ca87a1004e 0x8ac01e8ad50296)))) (q (q (q (w 0xad433840f18026 0x3340d7415581c6 0xe5c20a80cd86d2 0x18c57a86690432) (w 0x209c3f184030196 0x9d400b80e302aa 0x55609a89f880c7 0x5543f6893d0e79)) (q (w 0x1124588806d07a2 0xd743f88bf302ae 0x3c413a8063004e 0x4c01e8ad509f2) (w 0x38c20180a080c7 0x8ac3c680170143 0x175c41b871881e3 0x55c224847500da))) (q (q (w 0x1ed4078802717e6 0x2b54031878d0f52 0x18e009803d0456 0x1ccc25480b315e9) (w 0x52c11587a10806 0x5c27c8ad502da 0x4c01e80631066 0x1cd45ee88108167)) (q (w 0x100c0718ad50812 0x20cc00b80b30f1a 0x4c01e822b00c6 0x1e5415a87a0807b) (w 0x2ce254813880c7 0x180c117801f16e9 0x52c2e98d2d02ba 0x3b2078c22b0082)))))) (q (q (q (q (q (w 0x1ea4157804b0282 0x3c43d9803b0f62 0x4fa01dc03d0296 0xee01e803b05a2) (w 0x21444283eb03dd 0x38c224807481db 0x3c6020800700f6 0x58c078807707b9)) (q (w 0x8ac020800700f6 0x1bec0b3873480ef 0x58c076807701e3 0x1d1201dc03d0076) (w 0x356c671851901f2 0x81c647862b00d2 0x193448182e1024a 0x25ac08286430dba))) (q (q (w 0x97419989c505f2 0x104071816304ea 0xf4003807b0456 0xed43d440f98076) (w 0x3e601e814b01f2 0x112424b8135042d 0x58c1f4839309ba 0x104003807b01c6)) (q (w 0xec01e80130456 0x9b44a6410581f2 0x3e4082816301e2 0x135a01dc03d0076) (w 0xf600983cf053e 0x3c60a585690c79 0x1fcc40380450e85 0x37342e380f10f02)))) (q (q (q (w 0x1794115853704ea 0x15fa022c03b0026 0x3c600983ed010a 0x10e00980430bc9) (w 0x10c49a8557066d 0xf4426784cd0892 0x544036823f0afe 0x38c2fc86a1002e)) (q (w 0x9741158a5f0452 0x4c204803b008a 0x3e411584d281f3 0x2dc2308318820b) (w 0x27c501801900de 0x110406e83ff02a2 0x4c24e80cf0852 0x1e7c00187650f42))) (q (q (w 0x7e200cc22b194a 0x171c0818be518be 0x27e12e822b0aae 0x1542d6858d05cd) (w 0x1004333864d11be 0x279c1ec83d50c3a 0x1274056814f15ea 0x1be404f87a10032)) (q (w 0x11412e856d01e2 0x41407c879701a6 0x6601d822b09ce 0x52c1158a9b0d9d) (w 0x6400b812100c6 0x8ac01d80f901a6 0xb9a02ac8270033 0x8fc10381d119e6))))) (q (q (q (q (w 0x17e40a8806d047a 0x1e5413a825d0452 0x15402280190456 0x15644683328033) (w 0xec12e812101a6 0x11400c806382c6 0x11601d8a930033 0x51a04fc59b12ed)) (q (w 0x17c423187b50b36 0xe2c1ca836b0822 0x18444a84910996 0x237c34d840917c6) (w 0x315c30e861b1212 0x15b427387a90f56 0x1e3406a873501c6 0x6401d80450456))) (q (q (w 0xe6404f87b4815b 0x124c1c5898d0be2 0x1a6c34e889911be 0x10c3d98be3099a) (w 0x8fc1e8857708d2 0x1b40a6806f0afe 0x5c38c8735015a 0x38c07080d501b6)) (q (w 0x139c3d4878d0ed2 0xec12e80f10df6 0x4c00c822b008a 0x166c39187b280df) (w 0xe2c030409f8b9e 0xec27380190be2 0x154404f4061808a 0x127426683d10b12)))) (q (q (q (w 0x237c34d80610f6a 0x1ea430e861b1212 0x64014804504ba 0x1bc659822b0076) (w 0x643d4814b076a 0xa61af81f08033 0x110a022c03b1525 0x1741f284390052)) (q (w 0x3b423784df09b6 0x38c48f8767002e 0x14dc00980cf0032 0x114085803b0456) (w 0xa601d822b0a6e 0x1c9c23f850700cd 0x210c52440458ad2 0xfa4115825d13ae))) (q (q (w 0xa400c805d8026 0x1dc54940298076 0x6601480190076 0x6600c80630051) (w 0xa648f80e30289 0x19f44e281f50e29 0xee042825b047e 0x1bec3da86b50f61)) (q (w 0x1d7c35a876280c3 0x142ce40638dea 0x97402a4067857a 0x27d4031405581a6) (w 0x1c42037c7630076 0xbe43b082cd0bee 0x271419987231772 0x1cb203bc0d304ba))))))) (q (q (q (q (q (q (w 0x643a7809f8662 0x12fc1688d7e815b 0x2b43b087f5002e 0x1d8c3a4807709f2) (w 0x24fc00c874f00de 0x1be00c87570242 0x33dc15e80050279 0x267a056c22b00ef)) (q (w 0x4c2f2835b0a7e 0x2342a085ec816f 0x2dc0808565021a 0x203415e8cf70456) (w 0x236009809302be 0xb3c38a85091389 0x24c15e880d011a 0x2de056808d99ee))) (q (q (w 0x19c12e8bfd02bd 0x36e009822b0126 0x2dc41d2822302f1 0x1b8c0a484cb099a) (w 0x192c20086170d42 0x371c36081390ca2 0x12743d787411a96 0x20340b9801481bb)) (q (w 0x1ea200ac09304ba 0x5405640e181ee 0x1d32037c06f016e 0x2de1158019016e) (w 0x2dc00c80db0e99 0x1c5a05bc06f0456 0x12fc46d845305a2 0x1d9409087a1093a)))) (q (q (q (w 0x9c00b84f90f2a 0x2dc115806f0006 0x2de0408b6e80df 0xfa06dc45109fd) (w 0x7c3b0403f8246 0x18c40d87f0803f 0x194420186a1002e 0x7c39686c10272)) (q (w 0x1d7409087631a3e 0x1d5c3af82750ad2 0x7e00980190e9e 0x1ed43d984ab15d9) (w 0x204a031cd730f62 0x200a076c449004e 0x226435285fb14b6 0x3de34e88df0d36))) (q (q (w 0x12dc07b8933004d 0x4c2b4809701da 0x1a6c44c8c0e81db 0x3b400b8c1b096e) (w 0x25c03189930126 0x2014198880681db 0x18e04b806301da 0x5c04bcbf302ad)) (q (w 0x2a4c37d83db0b02 0x1d0407b84cc81db 0x360207bc9931076 0x3e64c98d9d0306) (w 0x303c081c72f097d 0x3e425b869b1132 0x9d407b8097002e 0x264c2b4809301da))))) (q (q (q (q (w 0x19422f866681db 0x18845d18b71074a 0x1a4c35086e30292 0x1004328864b0c2e) (w 0xc1c09c812f0d82 0x1c9c3848743100e 0x3b43d887f3022a 0x8ac090899300c6)) (q (w 0x1bc00f8193031e 0x5c049809680c7 0x4e43f584031b9a 0x3243f689350662) (w 0x18c3d4873d04ea 0x4c537401f803e 0x19604f876280c7 0x68c03282d10ec1))) (q (q (w 0x3c4090874f00de 0x8ac00c801f04ba 0x32622984be813f 0x4843a780650ec1) (w 0x60c00b40658032 0x24c19640ed8fea 0x8b412e831b17ca 0x27c00f80f780d2)) (q (w 0xb841e8857a820b 0x239c04982070afe 0x9d4255830704ba 0x8ac6b98d7b17be) (w 0x4c037818f003e 0x12ac2cd82308217 0x4363da87350f66 0x20242dc850116bd)))) (q (q (q (w 0x207c35286491006 0x48c2cf41158d3e 0x1447382290366 0x43411586a104ba) (w 0x264c2654125811e 0x140c5984125824a 0x1b2434080dd1a8e 0x132c257869b022a)) (q (w 0x42c09280171326 0x43413a801f0ada 0x1bc04f818f020a 0x45652d870e8217) (w 0x2202092c21d0ad5 0x10e02181398126 0x4fe224818f1b36 0x5a021c18f0085))) (q (q (w 0x4fc13a804301f2 0x27c0c7801f0892 0x10e085810500de 0xb3c04781e70271) (w 0x27c0c7801f0456 0x50a07cc10b00de 0x1caa085c71901b2 0x141c154413f89a2)) (q (w 0x37408a80d90576 0x1bac3408899027e 0x12bc34d86470ca2 0x42c13a89930996) (w 0x15b402180f9002e 0x1bc04f818f003e 0x9740434043820a 0x2d940814087811e)))))) (q (q (q (q (q (w 0x43404380171836 0x4844c984f9031e 0x7c04f806f0086 0x10e00f80431016) (w 0xf32043c01309bd 0x4c26e408f8026 0x37600983ce813f 0x139207cc01302bd)) (q (w 0x4c21d41038026 0x42e00986bc820b 0x2c42086c0131475 0x4c40d41158026) (w 0x50e0098a948283 0x2e9a0a2c01306b1 0x4c2f441478026 0x52e0098a448293))) (q (q (w 0x8d20a6c013090d 0x4c01b41518026 0x55e009858e806f 0x2e820aec0131b79) (w 0x4c6f6415f8026 0x5a6009892482cf 0xa2a0b6c0131721 0x4c317416f8026)) (q (w 0x5d60098aa482e7 0x46a0bbc0130a65 0x4c30c411b8026 0x60e009897882f3) (w 0x18da0c5c0130afd 0x4c1a5418d8026 0x6660098b028327 0x24520cdc0131671)))) (q (q (q (w 0x3dc3ab40138026 0x34c39140f78032 0x34e07b80e104ba 0x166c5af817d0b69) (w 0xcc43f540e184ea 0x24d407640f78f52 0x9d409087ed01ee 0x10c3d4873d01a6)) (q (w 0x65c056401f803e 0x1ecc52d88088087 0xfa412e86ac815b 0x27c08684b881a7) (w 0x65c1f480f50296 0x1560cb805481db 0x1ea07ac1970119 0xec025407b800e))) (q (q (w 0x643ab801f02c6 0x3de2a281008077 0xb4017824101ba 0x8ac049806701f2) (w 0xb601d801f02c6 0x2dc4e2880d0efd 0xbe12b825b0102 0x3ba040c2010f51)) (q (w 0x20402587eb0242 0xec0b1802d005e 0x202c046402f803e 0x7c0b1803b005e) (w 0x30642c2401f805a 0x9740c980dd0a76 0x24c09c82eb0202 0xb60c7822b0a6e))))) (q (q (q (q (w 0x13e401380c900e5 0x1c5c3b28003005a 0x1ccc3ca849f031e 0x643a6804100de) (w 0x1d8a00fc01f0456 0x1cc201872d0166 0x9d43ae81810242 0x8ac3a7875f0ad2)) (q (w 0x7a016c01f0032 0x3d400f402f8086 0x3b2016c02d005e 0x194016801f01a6) (w 0x7c0cb8014805f 0x194016802f002b 0xbc011805c805f 0x14dc016c01f005a))) (q (q (w 0x17ac02a402f8456 0x643a681970006 0xbc115802d003e 0xb43a680f5005f) (w 0x5400f822b0032 0x8ac01780190e9a 0x9459f4015805a 0x1c43964019802a)) (q (w 0xe2c10387510eae 0x1d3c27385f10a92 0x155c2e38015004a 0xecc03d401f8032) (w 0x1d8c180893f1296 0x1d443a7802d92c6 0x540128761003e 0xbe00a8d6e803f)))) (q (q (q (w 0x22ec340804500e5 0x48c32c829102da 0x2fc1508959064e 0x542b480bb0cf2) (w 0x48c05f89588077 0x1cc40980f311f6 0xec3ff84e10aea 0x545498dcd000a)) (q (w 0x179a01dc01f0542 0x58c6e68067155e 0x7c017803b0087 0x19a01dcdc90542) (w 0x34a45834045955e 0x5d469d404b88a2 0x1560b181890aaa 0x48402ec07f0f8d))) (q (q (w 0x2562032c0150f46 0x1d1c48e82d719b2 0x19409087b500cf 0x59401d406f803e) (w 0x1bc055806f00ca 0x207c070406f80ca 0x196432e88bb0dde 0x1f9c3f68071959a)) (q (w 0x484032806f0f52 0x58c0ba86ae80cb 0x54032806f852e 0x252032c03b003e) (w 0x196432588fb0246 0x1f144048301064e 0x15403980050aa6 0x4843d987eb0076)))))))) (q (q (q (q (q (q (w 0x1943e282a1003e 0x46436f407f802a 0xdac225839f0ad6 0x13540b085d70baa) (w 0x198432588df0d42 0x1fac19386590cb6 0x15403f88090602 0x1fac01d856d003e)) (q (w 0x1943e281210f66 0x1c43b1401f802a 0x1d743a7801f167a 0x276c00a80250ea2) (w 0x2cf400f403b802a 0x19610e81aa80ab 0x1d046e384a9008d 0x201a038c8030e0e))) (q (q (w 0x654038856901c2 0x22ec377881f00ee 0xc9c32c865b0cba 0x545498d6f17d2) (w 0xddc43140718542 0xe2c39b874b0aa2 0xfa4049818316fe 0x1fe00a87a30f8e)) (q (w 0x328a040c1ef013d 0xcac32d88df17d2 0xfa4049818b0486 0x1a42046c2a10f6a) (w 0x24c04040958126 0x12a4018408187d2 0x15b40ba87071b8e 0x7b403240318e82)))) (q (q (q (w 0xb8446484b5018e 0x9d42cd8b5f00a2 0x2f432c864b1176 0x1c94193865b11be) (w 0x3843a0803100cb 0x1964377864b1176 0x207c32d88df0c2a 0x15b404a83270cba)) (q (w 0x38403287408063 0x207c32c86ef1176 0x64403383270cba 0x1fc0468be90062) (w 0x7c01d805500e2 0x58c15080768063 0x202018c03b0062 0xc46e4403b82c6))) (q (q (w 0xe2c0de874480cb 0xec3e283e9134a 0x1ecc00f80551012 0xc400a80250ec2) (w 0x15a4288401f80ca 0x371c680403182d6 0x14546804055844a 0xc042b48835093a)) (q (w 0x11f45ae80151ade 0x546e68d6f167e 0x2db2032ca930242 0x145444b80718ae2) (w 0x15a44018301093a 0x1fc66d880680ff 0x2a4c0328dcd1ade 0xc2032c121002a))))) (q (q (q (q (w 0xa0a018c065002a 0xa84021407f802a 0xc60328031005e 0x19342b482f71005) (w 0x4840a7861d08fa 0x262021c13504ea 0x2fcc25d8485083e 0x33c071802900e6)) (q (w 0x4841508b3f0086 0x2a4c017801f0062 0x3f41a486ba8053 0x18c5f9859d0132) (w 0x15a402a404388da 0x201c059874280ab 0x1dc201819500aa 0x54021807304fa))) (q (q (w 0xbc00f80310242 0x9d401482a1000a 0x544ed40299526 0x58c03b8029005f) (w 0x149a014c2a10052 0xd7c08240318262 0x156081876b0087 0xe4404582150079)) (q (w 0x1c6406a8112807b 0x543d1832f00aa 0x5442c440558e9e 0x18e2ac83e1071e) (w 0xa84083803d00a9 0xa403184e70062 0x2840394055803e 0x156150874f00aa)))) (q (q (q (w 0x19608180431149 0x1946c781c10e55 0x29e420540658ec6 0x196456640778ede) (w 0x2e434c80818c96 0x15ac3258dae811b 0xc0403689ce812b 0x1dc59b86730ef2)) (q (w 0x1c6a021c1030086 0x23400a82d90382 0xe7c04a407784ea 0x6c509865908be) (w 0x1c441808a8d02c2 0x1dc3a887571a3e 0xcbc20780650086 0xc42b68015020e))) (q (q (w 0xa4031805504ea 0xa84273803d003e 0x363c20180a48087 0x19613a87631006) (w 0xbda03bc2b50f75 0x1da046c84b113e 0x23203bc75101c6 0xf54092409584ea)) (q (w 0x1bd45b6889707b2 0x15f4524881d0486 0x1a1204fc2070ada 0x1cc22484810d9e) (w 0xcbc207809e8143 0xb840508ac71446 0x2543ab893f0102 0x1cc03280770602)))))) (w 0xa8400a80630086 0x7c01484e70062 0x21c05504ea 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503646784),(1,14564114486),(2,126456052310155),(3,1761313),(4,16711606407),(5,131956496031856),(6,1117019714067316767),(7,98967590600851),(8,657604719695413264),(9,123708816752799),(10,1581242),(11,14362820694),(12,1117024664419778718),(13,4612122915974117023776),(15,136354878406711),(16,131951194398832),(17,136905372786913),(18,136352328269855),(19,15503917271),(20,131956831895607),(21,118210788769934),(22,5111781306085382109968876291153950),(23,12483543073),(24,139104932995298),(25,105557411717147),(27,1035928528602734689),(28,127005875159182),(29,132506251943969),(30,15436529803),(31,104581344635086153222111324),(32,12214255649),(33,8486511182488109768736),(34,1035927980592062617),(35,1032469800271733304554181312529),(36,1013431425616298014),(37,871582634144947686614732644384),(38,1441214007527940128),(39,5111642645314489508378899915202586),(40,1414163272303001611),(41,15503802503),(43,136905372786833),(44,230283445852075769244445515798),(45,87421443268753),(46,9298023770802818080823),(47,1040437077709955105),(48,871585958838818339249612865568),(49,16175120589),(51,76168193258819169525620768),(52,139104395567159),(55,1085490668384804897),(56,309519165997576274969591414816),(57,14362787926),(58,396364599924285462),(59,4543735167950241713634381253763104),(60,8265006138415519318049),(61,704545),(62,132502292406407),(63,123157785034785),(64,1418702606461001760),(65,479158783581195780647073512693667570835488),(67,123709555343520),(68,614090803558130164729735757856),(70,309511306356264159109512953887),(71,13960265870),(74,37782141889192402234900511),(75,136904701567118),(76,76171514195260714266558664),(77,1558293304792539167),(81,936845489248239752),(83,100617394725006),(84,304924905438056781410469804782925245800473),(86,940939013525975996094567350301),(87,132506587676845),(88,614090802118986840478260133918),(89,562995037357883421),(95,72544035543945044275208251),(98,1117024664487215287),(101,3247018802579746586655),(102,30831298194893082880213063),(104,1396198901304148006),(107,1035946124077113441),(109,37783396411919995991490589),(110,13557612686),(115,4888617853996325480650738185494560),(117,441400596197949471),(120,132503366402193),(123,1663147),(124,87971601760398),(125,8523364138240561168534),(127,9150666051479200522385),(128,250),(129,118211795427475),(131,1135044011470020809),(132,623977999425605604939273592854),(133,1860101001488040023),(135,5111783787106088913445938946031648),(136,1121498573340614714),(137,76169411023151209440862230),(138,13960323270),(139,29319698144457335689699342),(140,136347495391259),(141,72846082387277389140992030),(142,56219662843069976944050205),(143,326702977488919184181170635867130343718940),(144,253),(147,139104396042455),(155,5111761489374380238873882706313246),(157,5030592243527608216696634311393312),(159,103372455420679263642902583),(160,1679505),(161,187),(162,132504641192071),(163,9298172441827256959180),(164,1035945575596540038),(166,74961702814824861019668632),(169,623989486508315237802752344086),(170,29319698112932138298105870),(171,9150666050926625734753),(172,97020909146992164410449951),(173,37782510945674365168255007),(174,138554573111435),(175,15436791947),(179,74961887183172657987985472),(180,972895731307700371),(182,87421510426759),(183,130306356625550),(184,5111558445746220235059005881581598),(185,136905372647629),(187,13959880839),(188,1121520016233693344),(189,4685697166292702775979550680801297),(191,123705729695889),(192,15503990999),(193,132506252296334),(194,711652313672458273),(195,1008911879848984609),(198,100616522113121),(204,1622155),(205,13960323214),(215,23757373539),(216,596749967690404255583636512800),(222,596749967690192573756363505693),(223,58033051572509514838532128),(224,2029367045683685834777),(225,69822217883842227128762399),(228,1040433776624935001),(229,67706930159792552986853409),(231,69822328816537938621374496),(234,188031051685958),(235,11438305440069153341480),(239,1823976541990764550),(242,1121528810648699022),(268,441397847418880031),(274,1035907086716248113),(281,414379550068785222),(283,1841990940500246534),(298,131957033328807),(299,127004935708817),(318,138551351525437),(327,8855301941078315548811),(350,10738720915),(351,12282224791),(363,2398342472198974054422),(364,864793387331739675),(366,574471885158684338592804446295),(391,123151745245211),(402,2398342472198974054426),(406,128105185640590),(407,14228750536),(432,9187343340451931603088),(433,1747451637511462984),(438,1008903634921177121),(442,128452205653182433972502536),(447,1121528814004248735),(448,1008911880251703329),(451,9799065630),(464,139104396042409),(494,123709823844512),(505,72542411870129660921266208),(506,29319476661931262779564058),(508,132506654941329),(516,12482502683),(521,123324084749819052225364018),(529,1013428127752880278),(539,1013428127350218902),(542,1837523629186318408),(571,1121528814205984941),(576,136903761952921),(583,29319845695903474919931930),(599,1062220259160979273055004450848),(601,136904298930380),(605,1121520016703504534),(607,30831187482902893676478496),(612,136903762043084),(619,1035927981263011974),(620,139104395927756),(624,4464621025927757307936),(627,1884387),(634,14429905031),(635,14429708423),(650,37783101264017565484982304),(654,76170849999863175491092535),(659,139104932995276),(662,1008911880318738465),(663,15100993671),(664,190221350682650),(667,131956831862838),(688,127008022716566),(689,10671579275),(691,1135039063399170220),(707,9187564043223227007144),(714,203426093522994),(715,5111761489374380171312191714361374),(718,87420973432966),(733,123617277192009961460531234),(757,1139543211977146528),(758,15503999111),(762,37783396411922746716946464),(764,3514655),(765,3547451),(766,4612172457770182328380),(781,3383583),(785,3547423),(788,37782141889192400691372058),(799,26307592294),(805,3383611),(810,11409891467),(817,3547457),(818,3187043),(819,3689727158897085054986),(820,26297162157928485549760538),(821,37783211944467164335177757),(822,3219811),(827,3579064712150798041117),(832,3383639),(835,3514711),(838,7932816104309470052406),(839,98967590625448),(851,74961665822245421801144352),(855,123158188392481),(863,8855473099305840271515),(872,1441187618846146589),(880,3394570222326268510222),(887,3383667),(891,238047958810646),(906,98967590600846),(941,139103321710745),(949,837749804301860922),(951,864771402066083904),(952,5050916748228279694518374927654944),(956,1008886590141939808),(957,98967926169768),(963,12483518599),(991,139103322218705),(1003,792354167776081625900378226718),(1016,136904701567180),(1018,136905372786903),(1032,3394570222326268510230),(1041,1441290985153241120),(1043,1008908577555079195),(1044,11409866887),(1046,819754099772031030),(1049,136904701649111),(1065,1288061931168718862),(1067,1008911880251637793),(1069,123705729663121),(1071,3394592755167879487510),(1074,109962371203209),(1095,2892097),(1099,37782916774043986778521632),(1100,3383643),(1105,29319845686888028321480733),(1106,1134987379708313724),(1110,127008023118026),(1115,136904701657257),(1117,3383607),(1118,4612231002365173915680),(1119,1950094376806252576),(1134,176479401689170),(1135,3416445),(1139,11812552863),(1149,10671571094),(1152,105563854987328),(1153,1414163272303042586),(1157,3394597274162481569814),(1159,190221686333466),(1165,127005875323022),(1168,2398292919958622093326),(1178,16913268829),(1183,1135030262003638302),(1186,1711436585998450748),(1189,4612208486566060326944),(1196,2398346977999168208922),(1201,1135043456143368222),(1205,170428262178838),(1206,4611978784842451255318),(1207,1035927981263085710),(1216,139104395952309),(1222,2804242887868810346502),(1226,12282364039),(1227,132506252443864),(1230,9150666047630171045977),(1234,13960298655),(1236,1135044010866090200),(1239,11141374091),(1241,136352328163480),(1249,13557612703),(1251,15101149329),(1252,1135044010866049236),(1261,12886196257),(1287,2029367045683685834774),(1288,3247018787734728941582),(1297,616564265231213465769741877280),(1328,12618009843415447429145),(1339,4021727996733640753158),(1341,105563720646689),(1352,1932110766434099222),(1353,131956831895610),(1370,1589806406549372957),(1379,1135044011470029001),(1382,1441220604597854240),(1383,11806479192865622065184),(1387,136905372598441),(1406,87421510402183),(1410,10551929453568162258958),(1420,1080969475564863632),(1424,2072791),(1429,9335178537559492665549),(1435,80273879416966),(1438,2072801),(1439,131956831666206),(1445,5829463893707281661982),(1455,170428262178854),(1459,74960116147105199498666038),(1467,9335169526511208825020),(1471,13960265887),(1481,8892366589103600558214),(1483,1035947225669755014),(1494,837768498281513018),(1502,864790096045736000),(1505,8264704361502197080123),(1506,7933045808232840503438),(1529,16711868617),(1532,16913244361),(1535,1085466478122352670),(1540,118761685926038),(1548,128106460790951),(1553,138554573111420),(1561,138002333827214),(1573,1116991675178483832),(1594,9150548930945954291766),(1612,139104597450940),(1624,10603683867),(1625,1288131750157082646),(1626,7896044219949998620695),(1636,11585897383967863488556),(1645,5866627601131146502176),(1646,1085491219751231641),(1659,10738720922),(1664,19647258443769187041280026),(1700,1666456662535790647),(1703,1670871199909281824),(1708,105559626588224),(1716,86447494099215536036773902),(1719,131956831944768),(1729,114860719424505931408826398),(1741,7896044216647773003834),(1746,309519165554683262270900936718),(1755,9150548933144977547322),(1756,138546787082267),(1757,102262970753082),(1766,131956832206944),(1773,4611978784840907743246),(1795,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2dfc1c583d1091d 0x48c3c383651726 0x5b4074859c80ab 0x54a02ac05511f6) (w 0x1cc38c8d9b01b2 0x1bda032c7a90542 0x4fc395868901b2 0x1d1c6dc83f4813f)) (q (w 0x543f6840304fa 0x3f42038c088143 0x41c264859d065e 0x2843da40a589ee) (w 0x120456380548143 0x1ea4032849d0806 0xa8405280730142 0x81c4b788fa80ab))) (q (q (w 0xc0448182e10246 0x24c15087370102 0x15413a84030166 0x18c05280730142) (w 0xc41508015000a 0x10c00f802909ce 0x215c0228186800b 0x97c078403182c6)) (q (w 0xa8401480310087 0x217a002c005002a 0x32ca018c75101c6 0x12432880e30bf2) (w 0x1166588bf91206 0x102400a804f0f45 0x1cc06784ba809f 0x13c13a8045141e)))) (q (q (q (w 0xcbc13e8409083a 0x15b41508ac70092 0x58c25989970a4e 0x141f4806302f2) (w 0x11600a801f0052 0x13e0bb878715f9 0x2fe402780a506c9 0xa8401e804516fe)) (q (w 0x12cc4cb852707d2 0xa4002801f00c6 0x7e06c896c800b 0xa600a80890f45) (w 0x2cda01ec0b10ead 0x24c27b856101fa 0xd742248199007a 0x356425f403d804e))) (q (q (w 0x1db43e287bb08a2 0xbfc2bc8d00808b 0x26743a281190d4e 0x1d1202ac0150392) (w 0x1541f9867709c2 0x15615080730806 0x15439e830f0649 0xa427c8073008a)) (q (w 0xf400a82a1000a 0xa600a8005001a 0xf601481810009 0x343a78b4b0ea1) (w 0xa2022c015000a 0x4743da4055967a 0x1ecc39a80550103 0x242a02ac0150f46))))) (q (q (q (q (w 0x381c39b845900b2 0x1f1448081910e36 0x20a202cc2a100e6 0x167402981e301ee) (w 0x48c1924089857a 0x33c06c88fb0e1e 0x191c548870e814b 0x1d6c052896b05ae)) (q (w 0x1ca2033ccdb00ce 0x1d143ad82d701b2 0x16466d80671012 0xa400a804500aa) (w 0xa6150803d00e6 0xa2016c02d0ec1 0x158c044403d805e 0x58c002803d19ee))) (q (q (w 0x223c02540298052 0x155c093882300e6 0x1d44090802c807b 0x75c0dc8cc8805b) (w 0x1160ef86310c6a 0x22ec32582a3003a 0x256432c812b0252 0x1cb417f86d105ae)) (q (w 0x12e13a874909f2 0x6141fd83f90299 0x29ea003c00702c6 0x12c0b180070236) (w 0x343a78751005a 0x1e0148015000a 0x1cd2006c2a10079 0x1ed42cd827d0cd6)))) (q (q (q (w 0x1ea43d987a3001a 0xb60148015000a 0x5417c803305c5 0xcc2ca8c988067) (w 0x1a9434d85fb0dde 0x260422884970996 0xe845908bbd00e6 0x14150801500d2)) (q (w 0x36c039403384ea 0x1cdc019851d0f8e 0x1415087c50f76 0x1c0168029002a) (w 0x39406f80448067 0x192c17f82d700a2 0x1cc3bb873d1176 0x208c590800d0cb2))) (q (q (w 0x3613a84f90542 0x6a400e80b50089 0x192c5af896b00a2 0xc9c4ac86591176) (w 0x13e4006827d003b 0x9d40148015000a 0x104a006c033005a 0x192c3778051046e)) (q (w 0xb5c32c80e501be 0xf617f8275064e 0x340908cdb1011 0x1bc003802d0066) (w 0x360038029002a 0x125c3df8db70215 0x1cc2f589810322 0x2c8426c8bad0cb2)))))) (q (q (q (q (q (w 0x1a459583a11046 0xa400282a10b8e 0x543d1800d000e 0x1ecc3d187350102) (w 0x116403a402d802a 0xce150871b1c0e 0x196445d80a512d5 0x17ac0c880331046)) (q (w 0x2cac59084d900e6 0x172019c2a10b8e 0x13e4019827d003a 0x340168275000a) (w 0x7600a8029000e 0x312c03982890079 0x173403483a11642 0xce3c284f90542))) (q (q (w 0x192c44c88df0159 0xbfc19386590cb6 0x743e287450066 0x1400a8029005a) (w 0xa4003800d0076 0x1423a8026800f 0x209c0e08721000e 0x1672006c7a904ea)) (q (w 0x16ec194401d857a 0x112c1e98579087a 0x13425f84cd089e 0x17c03c4029893a) (w 0x2264331869b0052 0x1274201848d0d2a 0x1e8c3d887a90f6a 0x13e400a87690f56)))) (q (q (q (w 0x1f1a016c121000a 0x3ac3b1403380ee 0x1d7c28a8d4e8077 0x1cc046849d1a92) (w 0xf618082750542 0xec01e808d0ead 0x9d415080730066 0xd4406e403d89c6)) (q (w 0x1a04582843100da 0x1334352869b0c46 0x2044099866707a6 0x44438c404581c6) (w 0x1fc4039840314c2 0x1400382a10f52 0xa3c287854a8097 0x85432a83910332))) (q (q (w 0x1a6c03f8028809b 0x12c34486810cc6 0x1e8c3d887a90f6a 0x13e400a87690f56) (w 0x1c3f880730242 0x422014c2a1000a 0x12e3b180e30806 0x24fc2fe851500e1)) (q (w 0x100c04687570ebe 0x54019804b0602 0x8ca028c2750242 0x24d41a8825505ba) (w 0x9bc04e805b011e 0x167412088e7057a 0xb2c00740558126 0x15402881cb0702))))) (q (q (q (q (w 0x14fc2a288b70bda 0x1c3f880730716 0x159c080804d0542 0xa400a80050242) (w 0x15604f87ec80a3 0x15400f808d0e21 0x22dc2a5868f0596 0x1cc2b3803d0066)) (q (w 0x7e13a82a10fe2 0xb8416e84af0ca1 0x8f411f820704aa 0x95c04e827d126a) (w 0xd5c1fe82bd00b6 0x270c04989a50b3a 0x1c3f88073003e 0x4842b3804d0542))) (q (q (w 0x14c0148275002a 0x1c5200fc00500a2 0xe0404282d30596 0x7c0b1801d10ae) (w 0x54026805100a6 0x4842b38007000a 0x198c13e8328803b 0x1bec030824b0d4a)) (q (w 0x543d187b10f52 0x542cb8756803f 0x1b41e881548053 0x25c456800d0892) (w 0x360038005004e 0x234403817b0e19 0xa400680730066 0xe3c00282a1002a)))) (q (q (q (w 0x740a0801f04ea 0x2c6411f403d8242 0x50400a85470a1e 0xd24049816f1386) (w 0x1a1c0ea404d871e 0xb8460c86511392 0x152c1378207047e 0x902028c351116e)) (q (w 0xc0402885410a1e 0x13420180b30e6e 0x25c0b780730142 0x9d401e80931386) (w 0x1c1508015003e 0xe3c0a083490242 0x5043578005003a 0x19200ec01d002a))) (q (q (w 0x743fa81210222 0x1dc201ec005000e 0xec04a8757127e 0xcc31f866d035e) (w 0x15b409084f9002a 0x7400387f500e6 0xf413a82a1000a 0x2cc66d87368067)) (q (w 0x9d401980a10806 0x1cc0908015007a 0x1400e80070fea 0x5402b86af0542) (w 0x76003801d000a 0xe3c006c00d0051 0x143f8851d0282 0x543d18121000e))))))) (q (q (q (q (q (q (w 0x100c05987368067 0x9d40198073007b 0xa8400a87a30f8e 0xe2c02240338242) (w 0x12fc016844f0896 0x1fc43a780730806 0x1274128814111ce 0x1ec43d487b5003e)) (q (w 0x13e415087690f56 0x8340908007000a 0xeec006401f803a 0x1fc408a8093010a) (w 0x1c002835d012e 0xd8a006c01f0242 0x38c3328811089e 0x100c0d781350196))) (q (q (w 0x9d43fd803b0ec6 0xa8404a8072805b 0x13e401681370077 0xcc1508073003a) (w 0x14090800d003e 0xec3ab402d802a 0xcc090802d0fda 0x23ea016c00d003e)) (q (w 0x196409188bb01a2 0x90c0e88acf1a02 0x28447382410602 0x34039802d0126) (w 0x834019801f04ea 0x3600e81210542 0x3400fc55b08ed 0x3600e8005000e)))) (q (q (q (w 0x215c1b680850479 0x1cf2016c05f041a 0xb43f684030166 0x1400a807f04ea) (w 0x3403d801d0242 0x1e8c0718112801b 0x20cc0398121002a 0xa840028007001a)) (q (w 0x3940968a76803b 0x243c24685d501be 0x22ec44c88df054a 0x100c19386590cb6) (w 0xdd422b8718805b 0x1bec0c88351006a 0x33dc06e898d0cce 0xe642b7857102fe))) (q (q (w 0x1754091812d0716 0x226446f890f091a 0x196c32f85a104ee 0xc9c4a5802d0cb2) (w 0x24c13e8dbb0e6a 0x1ed4201801d0e9e 0x1da43d587a30f62 0x20cc0398121002a)) (q (w 0xa840028007001a 0x12940668668803b 0x32c16c82190942 0x1f1c3a880310806) (w 0x48427c80150f7a 0x1c006883300e6 0xb613a82a1000a 0xe2c018c9c70e19))))) (q (q (q (q (w 0x201c3b1804b02f6 0x3441980730242 0xb41508005000e 0x2cc3964033803a) (w 0xb4019808d0806 0x1c006883300e6 0x7413a82a1000a 0xce01e87c6805b)) (q (w 0x90c1258c330061 0x336c4038db91a02 0x24c080827d0066 0x5400e8275005a) (w 0x3441980730242 0x761508005000e 0x6644d78c191351 0x33dc259813d07ba))) (q (q (w 0x58c0178013057a 0x1c0068121003a 0x1c00280230542 0x944b14005801a) (w 0xc043eb4007802a 0x15c4451400d8ec6 0xc042558515112e 0x1eec3c381668027)) (q (w 0x55c6e6401d802a 0x8e15f88fb0f0e 0x8c016c0050a6d 0x8e00a8025167e) (w 0x1d843a881cf0ead 0x8c00a80250ebe 0x1cc0df87a08063 0x1e7c00180270242)))) (q (q (q (w 0x1400a878d0f2a 0xd615f80388067 0x8c01880930066 0xc624e815a8047) (w 0x2cfc5498d6f1846 0xe66e68121002a 0xb1415c80a7034d 0x24c01682bf01f2)) (q (w 0xe601180150072 0x22943bc8da50021 0x22c042806d0042 0x1ccc00987a08023) (w 0x14540ac8ace8027 0x4843d08301093a 0x1e343ce87950e9a 0x8600280150f1e))) (q (q (w 0x246c11f82b90ef5 0x32d201dc1e10586 0x92c49080cf01f6 0xf63d8874f0df6) (w 0x83411d82430385 0x40f08011001e 0xb1415c803d0052 0x2401d806d010a)) (q (w 0x840f082c30002 0x3e09080230072 0x1e743ca81210025 0x1400a878f0f1a) (w 0xe400780930076 0xadc053400f8046 0x4642b8381010a 0x14b4009c2bf01f1)))))) (q (q (q (q (q (w 0x1040b180150022 0x262007c005001e 0x462368bf302d2 0x2cfc32c88990135) (w 0x30cc1218d6f0656 0x4400b81490716 0x14bc00a8b371526 0x3c080812102ba)) (q (w 0x308a008c02d0032 0x2a4c00a8d6f1bb6 0x2cfc090801100da 0x108c1ef819a8023) (w 0x89445f86948033 0x16741c5800b0a62 0x6400b815f0292 0x2a4c6b780bf0d7e))) (q (q (w 0x216c049852f002a 0xafc47d8123001e 0xbc005c011005a 0x4e04980128023) (w 0x2c0b180410022 0x4bc314400b800a 0x60400b8b3d0f42 0x1e3400a878f0016)) (q (w 0x46002800f0e66 0x138c006840311b9 0x314003874f01fe 0x2cf40008015004a) (w 0x440078181002e 0x92c08f400d8016 0x1b44566832b0e1a 0x214c6c14019802a)))) (q (q (q (w 0x192c44c88df1ad2 0x6432c865b0c36 0x1b404282c5007a 0x4263800d0076) (w 0x3c0c08017167a 0x36005801103c2 0x34007c0930069 0x276a005c0110016)) (q (w 0x1040b180150026 0x2e002800b001b 0x18c29380310f41 0x1e34005874d004a) (w 0x143ca80150f1e 0x2bc165882c8023 0xfa404381a115ae 0x9402180630966))) (q (q (w 0x4400580150e9a 0xfc47d4011800a 0x1cc3718b671132 0x1e7c0df89450bea) (w 0x1e3c3c683010006 0x6624e8005002a 0x64511837f0659 0xc049800b093a)) (q (w 0x543c7878d0602 0x151426b4019800a 0x1e541f48183009e 0x4843d080af0032) (w 0x1400880930202 0x149c08740118016 0x1e3c00587f502e6 0x44002878d002a))))) (q (q (q (q (w 0x337463a81b08033 0xc019802707d2 0x1e7c3a681210f42 0x2c0088019004a) (w 0x143c680150f1e 0x1cb465880468007 0x20c17c84970d3a 0x5142ab8b771302)) (q (w 0x1bd44ca8bff0122 0x1d840c6803700fa 0x35c00b845102e2 0x1d3c3b080030016) (w 0x4600a80250e92 0x1d8c0738bf90091 0x443ab83e90242 0x943b087510e9e))) (q (q (w 0x792008c00b002a 0xc00580198586 0x13240b4832e8043 0x10243704023820e) (w 0x1dac01180170806 0x1274010806d0116 0x243d4874f0f6a 0x2c00880630242)) (q (w 0x376c45240218006 0x2401183870ede 0x2c00a808b00da 0xb1439540098006) (w 0x45c3708453093a 0x6a011c1350806 0x1d8c162871108a6 0x2400b80230ea2)))) (q (q (q (w 0x1b40318121002a 0xc00882c303ca 0x2a200dc0210016 0x100c5088457089a) (w 0x2416280170e42 0x54010801b0eae 0x79403680630242 0x2c00180110586)) (q (w 0xfa41b081788013 0xb0c0f280850012 0x2c00a801100c6 0xfb405140098006) (w 0x26cc0d3806b04be 0x30408182b310ca 0xcbc47d80130b3a 0x24c15f802b06aa))) (q (q (w 0xafc47d856309ea 0x1ea409d87b48023 0x2ad43a240138f66 0x1fb200dc037099a) (w 0x6f2010c7eb1786 0x6c404874507a2 0x24d400e8021006e 0x24c00581490716)) (q (w 0x4c00b82bf11f6 0x1e1c00181210012 0xc00482bf11f6 0x2f142448c088027) (w 0x441aa80c30692 0x4c27a802b0d1a 0x24c0058005002a 0x2415f88fb0ac6)))))))) (q (q (w 0xd140a340118006 0xe3c21b8b9706ca 0xfa4297818316fe 0xc00582bf0022) (w 0x6409080090126 0xc00580090126 0x125c4cb893e8013 0xc0445e894b0892)) (q (w 0x1d843a780070ec6 0x48400a80250002 0x3c00180090016 0x161a000c0090006) (w 0x415c82c3003e 0x3400180090016 0x143000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h87 h92 h95 h97 h103 h109 h117 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4156,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u57 (R u45 Z2070 45) 57),Z3355⟩,⟨(R u87 Z334 87),Z1273,Z2269,Z3716⟩,⟨Z555,Z1504,(R u55 Z2601 55),Z3907⟩,⟨Z792,(R u98 Z1838 98),Z2904,Z4009⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1094 18),(R u98 Z2154 98),Z3465⟩,⟨Z401,Z1341,(R u45 Z2335 45),Z3762⟩,⟨Z613,(R Z1551 u78 78),Z2678,Z3931⟩,⟨(R Z824 u78 78),(R u34 Z1918 34),(R u57 Z2971 57),Z4049⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2219 u123 123),Z3572⟩,⟨(R u65 Z449 65),(R u92 Z1428 92),(R u127 (R u103 Z2425 103) 127),Z3830⟩,⟨Z678,(R u34 (R Z1729 u2 2) 34),(R u117 Z2744 117),(R Z3955 u78 78)⟩,⟨(R u82 Z903 82),(R u103 Z1993 103),(R u92 Z3113 92),Z4073⟩⟩,⟨⟨(R u65 Z238 65),Z1222,Z2242,Z3618⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),(R Z2487 u128 128),Z3868⟩,⟨(R Z776 u95 95),(R u103 Z1791 103),(R u117 Z2789 117),Z3979⟩,⟨(R u87 Z961 87),(R u103 Z2040 103),(R Z3229 u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1046 u23 23) u53 53),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3417⟩,⟨(R u103 Z341 103),Z1288,Z2275,Z3724⟩,⟨Z559,Z1513,(R Z2618 u59 59),Z3914⟩,⟨Z796,Z1850,(R (R Z2909 u119 119) u128 128),Z4015⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1108 82),Z2170,Z3491⟩,⟨Z405,(R (R Z1367 u31 31) u59 59),(R u45 Z2339 45),Z3767⟩,⟨Z624,(R (R Z1630 u31 31) u64 64),Z2682,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3004,Z4056⟩⟩,⟨⟨(R u1 Z201 1),Z1200,Z2223,Z3579⟩,⟨(R Z483 u2 2),(R u92 Z1433 92),(R (R Z2456 u47 47) u64 64),Z3840⟩,⟨Z695,(R u98 Z1739 98),(R (R u117 Z2748 117) u119 119),Z3961⟩,⟨(R u82 Z910 82),(R (R u103 Z2007 103) u119 119),(R u127 Z3154 127),Z4081⟩⟩,⟨⟨Z289,Z1226,Z2253,Z3633⟩,⟨Z539,Z1482,(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨Z780,(R u34 Z1801 34),(R u63 (R u55 Z2811 55) 63),Z3985⟩,⟨Z970,(R u103 Z2045 103),Z3318,Z4137⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u87 Z1063 87),(R u34 Z2119 34),Z3437⟩,⟨(R u103 (R u87 Z345 87) 103),(R Z1311 u28 28),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3737⟩,⟨(R Z588 u28 28),Z1527,(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨Z810,(R u117 (R u103 Z1894 103) 117),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4036⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3505⟩,⟨(R u1 Z414 1),Z1381,Z2369,Z3810⟩,⟨(R u45 Z631 45),(R u92 Z1649 92),Z2696,(R Z3942 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3071,Z4061⟩⟩,⟨⟨(R u1 Z211 1),(R u87 Z1211 87),Z2229,Z3595⟩,⟨Z513,(R u92 Z1439 92),Z2462,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z2753,Z3966⟩,⟨Z917,Z2011,(R (R Z3199 u61 61) u64 64),Z4099⟩⟩,⟨⟨Z305,Z1235,Z2257,Z3641⟩,⟨Z544,(R Z1496 u95 95),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨Z784,(R u34 Z1813 34),(R u55 Z2862 55),Z3991⟩,⟨(R u18 Z983 18),Z2052,Z3327,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1081 18),(R u34 Z2137 34),Z3458⟩,⟨Z386,(R u92 (R u82 Z1325 82) 92),(R u45 Z2330 45),Z3756⟩,⟨(R u92 Z597 92),Z1535,Z2647,Z3924⟩,⟨Z820,(R u34 Z1911 34),Z2965,Z4043⟩⟩,⟨⟨(R Z164 u2 2),(R u87 Z1167 87),Z2205,Z3546⟩,⟨(R u1 Z421 1),(R u92 Z1424 92),(R (R Z2380 u78 78) u109 109),Z3820⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),(R Z3947 u78 78)⟩,⟨(R u18 Z890 18),(R u103 Z1986 103),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z231 65),(R u87 Z1215 87),Z2233,Z3614⟩,⟨Z522,(R u92 Z1444 92),(R Z2482 u128 128),Z3861⟩,⟨Z754,(R u103 Z1779 103),(R u117 Z2782 117),Z3973⟩,⟨(R u87 Z948 87),Z2029,(R Z3224 u128 128),Z4117⟩⟩,⟨⟨(R u103 Z330 103),(R u57 Z1254 57),Z2262,Z3656⟩,⟨Z548,Z1500,Z2594,Z3901⟩,⟨Z788,(R u98 Z1827 98),(R u55 Z2869 55),Z4000⟩,⟨(R u82 Z1000 82),Z2056,Z3337,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4157,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u92 (R u82 Z1011 82) 92),(R u57 (R u45 Z2076 45) 57),Z3384⟩,⟨(R u103 Z335 103),Z1282,Z2270,Z3718⟩,⟨Z556,Z1506,(R u55 Z2606 55),Z3909⟩,⟨Z793,(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z4010⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1095 18),(R u98 Z2157 98),Z3467⟩,⟨Z402,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u45 Z2336 45),Z3763⟩,⟨Z618,Z1606,Z2679,Z3933⟩,⟨(R Z825 u78 78),(R u34 Z1922 34),(R u57 Z2972 57),Z4050⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R Z2220 u123 123),Z3574⟩,⟨(R u65 Z450 65),(R u92 Z1429 92),(R u127 Z2427 127),Z3833⟩,⟨Z690,(R u98 Z1735 98),(R u117 Z2745 117),(R Z3957 u78 78)⟩,⟨(R u82 Z906 82),(R u103 Z1999 103),(R u92 Z3117 92),Z4075⟩⟩,⟨⟨(R u65 Z239 65),Z1223,Z2247,Z3619⟩,⟨Z531,(R (R Z1470 u31 31) u61 61),Z2488,Z3873⟩,⟨Z777,Z1792,Z2793,Z3980⟩,⟨(R u87 Z962 87),(R u103 Z2041 103),(R u127 Z3255 127),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z1051 87),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3424⟩,⟨(R u103 (R u87 Z342 87) 103),(R u18 Z1293 18),(R u45 Z2285 45),Z3726⟩,⟨Z560,Z1515,Z2624,Z3916⟩,⟨Z797,Z1852,(R (R Z2910 u119 119) u128 128),Z4016⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),(R (R Z2191 u47 47) u59 59),Z3493⟩,⟨Z406,(R u92 Z1369 92),Z2345,Z3773⟩,⟨Z626,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2690,Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R Z3013 u121 121),Z4057⟩⟩,⟨⟨(R u1 Z205 1),Z1202,Z2224,Z3589⟩,⟨(R Z484 u2 2),(R u92 Z1436 92),(R (R Z2458 u47 47) u64 64),Z3841⟩,⟨Z724,(R u98 Z1740 98),(R (R u117 Z2749 117) u119 119),Z3962⟩,⟨(R u82 Z912 82),(R (R u103 Z2008 103) u119 119),(R u127 (R u117 Z3165 117) 127),Z4085⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1227,Z2254,Z3635⟩,⟨Z541,Z1493,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z781,(R u34 Z1810 34),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3986⟩,⟨(R u18 Z971 18),(R u103 Z2046 103),Z3319,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u117 (R u87 Z1064 87) 117),(R u34 Z2125 34),Z3439⟩,⟨(R u103 (R u87 Z346 87) 103),(R u92 (R u82 Z1316 82) 92),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3739⟩,⟨(R Z589 u28 28),Z1528,(R (R Z2642 u119 119) u123 123),Z3920⟩,⟨Z811,Z1905,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4039⟩⟩,⟨⟨Z139,(R u82 Z1120 82),Z2197,Z3521⟩,⟨(R u1 Z415 1),(R (R Z1393 u95 95) u123 123),(R (R Z2377 u78 78) u109 109),Z3813⟩,⟨(R u45 Z633 45),(R (R Z1656 u95 95) u128 128),Z2697,(R Z3944 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64),Z4063⟩⟩,⟨⟨(R u1 Z212 1),(R u87 Z1212 87),Z2230,Z3596⟩,⟨Z517,(R u92 Z1440 92),Z2465,Z3858⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1769 u39 39),Z2767,Z3967⟩,⟨Z926,Z2025,(R (R Z3200 u61 61) u64 64),Z4101⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1236,Z2258,Z3642⟩,⟨Z545,(R Z1497 u95 95),(R u98 (R u82 Z2583 82) 98),(R Z3896 u78 78)⟩,⟨Z785,(R u34 Z1815 34),(R u55 Z2863 55),Z3995⟩,⟨(R u82 Z997 82),Z2053,Z3328,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1082 18),(R u98 Z2145 98),Z3460⟩,⟨Z397,(R u92 (R u82 Z1328 82) 92),(R u45 Z2331 45),Z3758⟩,⟨(R u92 Z608 92),Z1539,Z2652,Z3925⟩,⟨Z821,(R u34 Z1912 34),(R u57 Z2966 57),Z4044⟩⟩,⟨⟨Z172,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2211,Z3553⟩,⟨(R u65 Z443 65),(R u92 Z1425 92),(R u127 Z2414 127),Z3821⟩,⟨(R (R Z666 u78 78) u109 109),(R u34 (R u1 Z1669 1) 34),(R u117 Z2735 117),(R Z3950 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1988 103),(R (R Z3097 u28 28) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z232 65),(R u87 Z1216 87),Z2235,Z3615⟩,⟨Z524,(R u92 Z1445 92),(R Z2484 u128 128),Z3863⟩,⟨(R Z773 u95 95),Z1780,(R u117 Z2783 117),Z3974⟩,⟨(R u87 Z950 87),Z2031,(R Z3225 u128 128),Z4118⟩⟩,⟨⟨Z331,Z1256,Z2265,Z3661⟩,⟨Z550,Z1501,(R u55 Z2595 55),Z3902⟩,⟨Z789,(R u98 Z1828 98),Z2897,Z4004⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2057,Z3339,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u57 (R u45 Z2083 45) 57),Z3412⟩,⟨(R u103 (R u87 Z336 87) 103),(R Z1285 u121 121),Z2271,Z3719⟩,⟨Z557,Z1509,(R u55 Z2607 55),Z3911⟩,⟨Z794,(R u98 Z1840 98),(R (R Z2907 u119 119) u128 128),Z4013⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u98 Z2160 98),Z3488⟩,⟨Z403,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u45 Z2337 45),Z3764⟩,⟨Z621,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2680,Z3934⟩,⟨(R Z826 u78 78),(R u34 Z1924 34),Z2991,Z4051⟩⟩,⟨⟨(R u1 Z195 1),Z1196,(R Z2221 u123 123),Z3575⟩,⟨(R u65 Z452 65),(R u92 Z1430 92),(R u127 (R u103 Z2428 103) 127),Z3835⟩,⟨Z693,(R u98 Z1736 98),(R u117 Z2746 117),(R Z3959 u78 78)⟩,⟨(R u82 Z907 82),(R u103 Z2002 103),(R (R Z3118 u123 123) u128 128),Z4077⟩⟩,⟨⟨Z249,Z1224,Z2250,Z3620⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),(R Z2511 u53 53),Z3874⟩,⟨Z778,(R Z1796 u97 97),Z2794,Z3983⟩,⟨Z963,(R u103 Z2042 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 (R u87 Z1053 87) 117),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3432⟩,⟨(R u87 Z343 87),(R u18 Z1297 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3733⟩,⟨Z562,Z1516,Z2630,Z3917⟩,⟨Z808,(R (R Z1875 u39 39) u53 53),(R u57 Z2922 57),Z4034⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨(R u1 Z408 1),(R u92 Z1370 92),Z2355,Z3774⟩,⟨(R u45 Z627 45),(R u92 Z1643 92),Z2691,(R Z3940 u78 78)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),(R Z3015 u121 121),Z4058⟩⟩,⟨⟨(R u1 Z206 1),(R Z1205 u23 23),Z2227,Z3591⟩,⟨(R (R Z510 u66 66) u78 78),(R u92 Z1437 92),(R (R Z2459 u47 47) u64 64),Z3847⟩,⟨Z735,(R u98 Z1742 98),(R (R u117 Z2750 117) u119 119),Z3964⟩,⟨(R u82 Z914 82),(R (R u103 Z2009 103) u119 119),Z3177,Z4091⟩⟩,⟨⟨Z300,Z1228,Z2255,Z3637⟩,⟨Z542,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨Z782,(R u34 Z1811 34),Z2859,Z3987⟩,⟨(R u18 Z974 18),(R u103 Z2047 103),Z3323,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u117 (R u87 Z1065 87) 117),(R u34 Z2128 34),Z3452⟩,⟨Z363,(R u82 Z1319 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3741⟩,⟨(R Z590 u28 28),Z1530,(R (R Z2645 u119 119) u123 123),Z3921⟩,⟨Z812,(R u34 Z1906 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4041⟩⟩,⟨⟨Z148,(R u87 Z1158 87),Z2198,Z3524⟩,⟨(R u1 Z417 1),(R u92 Z1421 92),(R (R Z2378 u78 78) u109 109),Z3816⟩,⟨(R u45 Z634 45),(R u34 (R u1 Z1663 1) 34),Z2699,(R Z3945 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u1 Z213 1),(R u87 Z1213 87),Z2231,Z3602⟩,⟨Z518,(R u92 Z1441 92),Z2476,Z3859⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1777 103),(R Z2776 u53 53),Z3970⟩,⟨Z937,Z2026,(R (R Z3201 u61 61) u64 64),Z4115⟩⟩,⟨⟨Z328,(R u57 Z1248 57),Z2259,Z3644⟩,⟨Z546,Z1498,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z786,Z1824,(R u55 Z2865 55),Z3996⟩,⟨(R u92 (R u82 Z998 82) 92),Z2054,Z3331,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),(R u98 Z2148 98),Z3462⟩,⟨Z399,(R u92 (R u82 Z1329 82) 92),(R u45 Z2332 45),Z3759⟩,⟨(R u92 Z610 92),Z1541,Z2655,Z3926⟩,⟨Z822,(R u34 Z1916 34),(R u57 Z2968 57),Z4046⟩⟩,⟨⟨Z185,(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2217 u123 123),Z3559⟩,⟨(R u65 Z446 65),(R u92 Z1426 92),(R u127 (R u103 Z2416 103) 127),Z3823⟩,⟨(R (R Z669 u78 78) u109 109),(R u34 Z1719 34),(R u117 Z2736 117),(R Z3952 u78 78)⟩,⟨(R u82 Z901 82),(R u103 Z1989 103),Z3111,Z4071⟩⟩,⟨⟨(R u65 Z233 65),(R u87 Z1217 87),Z2240,Z3616⟩,⟨Z525,(R u92 Z1446 92),(R Z2485 u128 128),Z3864⟩,⟨(R Z774 u95 95),(R u103 Z1789 103),(R u117 Z2787 117),Z3975⟩,⟨Z952,(R Z2034 u39 39),(R Z3226 u128 128),Z4120⟩⟩,⟨⟨(R u87 Z332 87),Z1262,Z2266,Z3670⟩,⟨Z551,Z1502,Z2598,Z3903⟩,⟨Z790,(R u98 Z1836 98),Z2898,Z4005⟩,⟨(R u82 Z1008 82),Z2063,Z3341,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2094,Z3415⟩,⟨(R u87 Z340 87),(R Z1286 u121 121),Z2273,Z3722⟩,⟨Z558,Z1510,(R u55 Z2613 55),Z3912⟩,⟨Z795,(R u98 Z1841 98),(R Z2908 u119 119),Z4014⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1107 82),(R u98 Z2161 98),Z3489⟩,⟨Z404,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u45 Z2338 45),Z3765⟩,⟨(R u45 Z622 45),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2681,Z3936⟩,⟨(R Z829 u78 78),(R u98 Z1932 98),Z3003,Z4054⟩⟩,⟨⟨(R u1 Z200 1),Z1199,(R Z2222 u123 123),Z3578⟩,⟨Z471,(R u92 Z1432 92),Z2435,Z3837⟩,⟨Z694,(R u98 Z1737 98),(R (R u117 Z2747 117) u119 119),(R Z3960 u78 78)⟩,⟨(R u82 Z909 82),(R (R u103 Z2005 103) u119 119),(R u127 (R u117 Z3152 117) 127),Z4078⟩⟩,⟨⟨Z262,Z1225,Z2252,Z3632⟩,⟨Z536,(R (R Z1473 u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3875⟩,⟨Z779,Z1799,Z2805,Z3984⟩,⟨Z967,(R u103 Z2043 103),Z3317,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z1058 117),Z2117,Z3434⟩,⟨(R u103 Z344 103),(R u18 Z1305 18),(R (R u45 Z2298 45) u47 47),Z3735⟩,⟨Z565,Z1525,Z2636,(R Z3918 u78 78)⟩,⟨Z809,(R u117 (R u103 Z1881 103) 117),(R u57 Z2932 57),Z4035⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨(R u1 Z411 1),(R u92 Z1375 92),Z2367,Z3784⟩,⟨(R u45 Z628 45),(R u92 Z1644 92),Z2695,(R Z3941 u78 78)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R Z3016 u121 121),Z4059⟩⟩,⟨⟨(R u1 Z207 1),(R u87 Z1210 87),Z2228,Z3593⟩,⟨Z512,(R u92 Z1438 92),(R (R Z2460 u47 47) u64 64),Z3849⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u117 Z2752 117) u119 119),Z3965⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u103 Z2010 103) u119 119),(R (R Z3198 u61 61) u64 64),Z4095⟩⟩,⟨⟨Z302,Z1234,Z2256,Z3639⟩,⟨Z543,(R Z1495 u95 95),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z783,(R u34 Z1812 34),(R u55 Z2860 55),Z3988⟩,⟨(R u18 Z982 18),Z2051,Z3325,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u117 Z1069 117),(R u34 Z2135 34),Z3456⟩,⟨Z384,(R u82 Z1323 82),Z2329,Z3745⟩,⟨(R Z591 u28 28),Z1533,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨Z813,(R u34 Z1910 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4042⟩⟩,⟨⟨Z161,(R u87 Z1161 87),Z2200,Z3525⟩,⟨(R u1 Z420 1),(R u92 Z1423 92),(R (R Z2379 u78 78) u109 109),Z3817⟩,⟨Z656,(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),(R Z3946 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1985 103),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z225 65),(R u87 Z1214 87),Z2232,Z3613⟩,⟨Z519,(R u92 Z1443 92),Z2479,Z3860⟩,⟨Z752,(R u103 Z1778 103),(R u117 Z2781 117),Z3972⟩,⟨(R Z940 u23 23),Z2028,Z3220,Z4116⟩⟩,⟨⟨(R u87 Z329 87),(R u57 Z1251 57),Z2261,Z3651⟩,⟨Z547,(R Z1499 u95 95),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨Z787,(R u98 Z1826 98),(R u55 Z2866 55),Z3999⟩,⟨(R u82 Z999 82),Z2055,Z3333,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R u98 Z2151 98),Z3463⟩,⟨Z400,(R u82 Z1332 82),(R u45 Z2333 45),Z3760⟩,⟨(R u92 Z611 92),(R Z1547 u78 78),Z2656,Z3929⟩,⟨Z823,(R u34 Z1917 34),(R u57 Z2969 57),Z4048⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R u87 Z1180 87) u95 95) u119 119),Z2218,Z3564⟩,⟨(R u65 Z447 65),(R u92 Z1427 92),(R u127 Z2418 127),Z3824⟩,⟨(R Z670 u109 109),(R u34 Z1723 34),(R u117 Z2743 117),(R Z3954 u78 78)⟩,⟨(R u82 Z902 82),(R u103 Z1991 103),(R u92 Z3112 92),Z4072⟩⟩,⟨⟨(R u65 Z237 65),(R u87 Z1218 87),Z2241,Z3617⟩,⟨Z528,Z1447,(R Z2486 u128 128),Z3866⟩,⟨(R Z775 u95 95),(R u103 Z1790 103),(R u117 Z2788 117),Z3977⟩,⟨(R u87 Z960 87),(R u103 Z2039 103),(R Z3227 u128 128),Z4122⟩⟩,⟨⟨(R u103 Z333 103),Z1264,Z2267,Z3691⟩,⟨Z554,Z1503,(R u55 Z2600 55),Z3904⟩,⟨Z791,(R u98 Z1837 98),Z2901,Z4006⟩,⟨(R u82 Z1009 82),Z2064,Z3352,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

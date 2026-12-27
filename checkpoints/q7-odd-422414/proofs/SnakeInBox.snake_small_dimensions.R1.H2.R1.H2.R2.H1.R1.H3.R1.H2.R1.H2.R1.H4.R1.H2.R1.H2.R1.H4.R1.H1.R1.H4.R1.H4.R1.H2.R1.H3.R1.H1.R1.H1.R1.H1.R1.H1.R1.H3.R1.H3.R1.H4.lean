import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1863060 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11584825526706189451290) (lf 16443662547) (lf 15033172058)) (node (lf 10403094675) (lf 14027399305) (lf 3391773) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3506553) (lf 8117414155484147122316)) (node (lf 11745419407) (lf 8929260084949279064226) (lf 12483584058) (lf 11745419407))) (node (node (lf 11208417415) (lf 12685058205) (lf 136905641074869) (lf 11208417415)) (node (lf 100615985504407) (lf 14027432139) (lf 3342661) (lf 100615985504407)) (node (lf 53328528777233) (lf 1777753) (lf 95667175669776) (lf 53328528777233)) (node (lf 133603213631667) (lf 127008828350631) (lf 11677679662) (lf 133603213631667))) (node (node (lf 13624500363) (lf 811075) (lf 1121530463204868280) (lf 13624500363)) (node (lf 119309428007061) (lf 114363102445710) (lf 3408225) (lf 119309428007061)) (node (lf 127005875314855) (lf 1558296054712647706) (lf 15369175064) (lf 127005875314855)) (node (lf 16443220149) (lf 9150666052579048063144) (lf 12214640694) (lf 16443220149))) (node (node (lf 113811198697611) (lf 1630279) (lf 3162371) (lf 113811198697611)) (node (lf 102815008776331) (lf 123709085524113) (lf 3375473) (lf 102815008776331)) (node (lf 58827831877675) (lf 1135028616360984732) (lf 13087522846) (lf 58827831877675)) (node (lf 66524279021593) (lf 68727060930637) (lf 128655343566906) (lf 66524279021593)))) (node (node (node (lf 1597575) (lf 12550824091) (lf 16309182643) (lf 126458870415456)) (node (lf 12013756563) (lf 58829979623499) (lf 3227941) (lf 12013756563)) (node (lf 87421510402190) (lf 14564368533) (lf 3375485) (lf 87421510402190)) (node (lf 1433745) (lf 893029) (lf 15033720928) (lf 1433745))) (node (node (lf 22541666230281) (lf 16980091037) (lf 2039929) (lf 22541666230281)) (node (lf 10671546515) (lf 14027432077) (lf 3359055) (lf 10671546515)) (node (lf 1368227) (lf 15101272277) (lf 113259361976336) (lf 1368227)) (node (lf 1482805) (lf 1044962122311188646) (lf 126455514972206) (lf 1482805))) (node (node (lf 42334217707533) (lf 1859779) (lf 2072811) (lf 42334217707533)) (node (lf 972878684850667656) (lf 53331750412305) (lf 3514795) (lf 972878684850667656)) (node (lf 8486285992611741450374) (lf 68725987057755) (lf 100066027552796) (lf 8486285992611741450374)) (node (lf 101717107957911) (lf 59930564976683) (lf 131953610063926) (lf 101717107957911))) (node (node (lf 113811198828687) (lf 15503794375) (lf 3482023) (lf 113811198828687)) (node (lf 33537319477275) (lf 8855446076609906933904) (lf 3482023) (lf 33537319477275)) (node (lf 8633913990596238000266) (lf 1585320401323032608) (lf 15369224222) (lf 8633913990596238000266)) (node (lf 12416639145) (lf 1974385) (lf 138550948364346) (lf 12416639145)))) (node (node (node (lf 1335443) (lf 33539064438813) (lf 66528306159701) (lf 136354475212896)) (node (lf 46731190542357) (lf 129206509478091) (lf 3162411) (lf 46731190542357)) (node (lf 87421510402190) (lf 14564352151) (lf 3473789) (lf 87421510402190)) (node (lf 1384593) (lf 2007269) (lf 16241680498) (lf 1384593))) (node (node (lf 5033287691) (lf 483359) (lf 1693419988130267192) (lf 5033287691)) (node (lf 12282224791) (lf 1504246261309063238) (lf 3539279) (lf 12282224791)) (node (lf 10773348927599370633250) (lf 15101272217) (lf 85772107743256) (lf 10773348927599370633250)) (node (lf 12416622771) (lf 66528037642343) (lf 136351119769646) (lf 12416622771))) (node (node (lf 43431850270727) (lf 1679555) (lf 1925307) (lf 43431850270727)) (node (lf 50029725442067) (lf 62128917192721) (lf 3342691) (lf 50029725442067)) (node (lf 7046897705) (lf 68725987057693) (lf 123155772080156) (lf 7046897705)) (node (lf 101167352135846) (lf 15772442795) (lf 12482797626) (lf 101167352135846))) (node (node (lf 9346855575561) (lf 15503777927) (lf 3457297) (lf 9346855575561)) (node (lf 85837127663781805736280084) (lf 16309199059) (lf 3391859) (lf 85837127663781805736280084)) (node (lf 1417387) (lf 15101296856) (lf 133051511095326) (lf 1417387)) (node (lf 16711622837) (lf 202317723664464) (lf 1876163) (lf 16711622837)))) (node (node (node (lf 9597689991) (lf 12685107373) (lf 112434676543674628493180980) (lf 16108003440)) (node (lf 954862087519248530) (lf 1053954476615417994) (lf 3178821) (lf 954862087519248530)) (node (lf 53328528793625) (lf 118761350283414) (lf 83572547584016) (lf 53328528793625)) (node (lf 102816619602099) (lf 1612345848116297766) (lf 102266258800686) (lf 102816619602099))) (node (node (lf 10403045515) (lf 1548473) (lf 136904835801273) (lf 10403045515)) (node (lf 84628054144109948558278664) (lf 114912858267791) (lf 3473755) (lf 84628054144109948558278664)) (node (lf 1482925) (lf 136904298930377) (lf 100065759117336) (lf 1482925)) (node (lf 12685090997) (lf 108807456308923179341512744) (lf 13087719478) (lf 12685090997))) (node (node (lf 96217938927759) (lf 1876169) (lf 1711436585663037500) (lf 96217938927759)) (node (lf 102815008792731) (lf 123709085573265) (lf 3359083) (lf 102815008792731)) (node (lf 1515689) (lf 139103322218701) (lf 95668115193886) (lf 1515689)) (node (lf 1515577) (lf 1941613) (lf 123157785346106) (lf 1515577))) (node (node (lf 9731956873) (lf 14564270279) (lf 3408153) (lf 9731956873)) (node (lf 846763051944411276) (lf 7852433491) (lf 3408249) (lf 846763051944411276)) (node (lf 1433647) (lf 63229100089443) (lf 11678277678) (lf 1433647)) (node (lf 9150418326558640242840) (lf 1666395641519816786) (lf 16241942642) (lf 9150418326558640242840))))) (node (node (node (node (lf 1138823) (lf 103916399648923) (lf 16443662515) (lf 1876058)) (node (lf 10403111059) (lf 15638143177) (lf 3522845) (lf 10403111059)) (node (lf 990895282651824268) (lf 14295916693) (lf 3539321) (lf 990895282651824268)) (node (lf 96218677297294) (lf 8929278099347788546210) (lf 1597603) (lf 96218677297294))) (node (node (lf 13355901063) (lf 16980091061) (lf 9150688575524852891828) (lf 13355901063)) (node (lf 10671562903) (lf 14832738507) (lf 3211591) (lf 10671562903)) (node (lf 53328528744465) (lf 66526426865689) (lf 100065222246416) (lf 53328528744465)) (node (lf 133602945163411) (lf 127558852821190) (lf 123156980039726) (lf 133602945163411))) (node (node (lf 15944059559947) (lf 1630403) (lf 136904768684216) (lf 15944059559947)) (node (lf 828746454143238280) (lf 113813011087502) (lf 3440993) (lf 828746454143238280)) (node (lf 100617059360903) (lf 1558296054712582170) (lf 86871887822876) (lf 100617059360903)) (node (lf 1499191) (lf 8855486620552901755048) (lf 15369420854) (lf 1499191))) (node (node (lf 96217938911367) (lf 56630151028807) (lf 3187075) (lf 96217938911367)) (node (lf 711654513434574986) (lf 132506252353681) (lf 3408241) (lf 711654513434574986)) (node (lf 90067113590792198824411146) (lf 1843297) (lf 113260301500446) (lf 90067113590792198824411146)) (node (lf 11511308765289750364200) (lf 68727060930605) (lf 131953878499386) (lf 11511308765289750364200)))) (node (node (node (lf 1204363) (lf 846779546229620890) (lf 1099011914909499570) (lf 128657893703776)) (node (lf 14161240211) (lf 58829979639883) (lf 3260709) (lf 14161240211)) (node (lf 10671571094) (lf 16443482325) (lf 3391869) (lf 10671571094)) (node (lf 1974447) (lf 958565) (lf 15436374118) (lf 1974447))) (node (node (lf 40133852274697) (lf 9298010295745849426076) (lf 66528306077785) (lf 40133852274697)) (node (lf 12282159251) (lf 15906611405) (lf 3408207) (lf 12282159251)) (node (lf 1400995) (lf 16711885013) (lf 123154966773776) (lf 1400995)) (node (lf 7852171315) (lf 127558852591782) (lf 128654538260526) (lf 7852171315))) (node (node (lf 918828891648401546) (lf 630857) (lf 2072763) (lf 918828891648401546)) (node (lf 972878684850651272) (lf 62127843434513) (lf 3539297) (lf 972878684850651272)) (node (lf 8486322021408760414342) (lf 53332555816989) (lf 102265050841116) (lf 8486322021408760414342)) (node (lf 101717107859607) (lf 1630362445917470794) (lf 133053121708086) (lf 101717107859607))) (node (node (lf 7600770206283894702214) (lf 15503843527) (lf 3547567) (lf 7600770206283894702214)) (node (lf 33537051025421) (lf 1728595) (lf 3506545) (lf 33537051025421)) (node (lf 1417261) (lf 1585320401054597152) (lf 126454441230366) (lf 1417261)) (node (lf 12416639129) (lf 1657386792527921232) (lf 13826023502) (lf 12416639129)))) (node (node (node (lf 873787397950750854) (lf 68723570860061) (lf 66528306159669) (lf 138553498501216)) (node (lf 10182981059645284720658) (lf 113813212455051) (lf 3211577) (lf 10182981059645284720658)) (node (lf 18144022470681) (lf 14564253847) (lf 3506557) (lf 18144022470681)) (node (lf 1974441) (lf 1892455) (lf 16644333688) (lf 1974441))) (node (node (lf 5033517067) (lf 450607) (lf 1693419988130136120) (lf 5033517067)) (node (lf 12282159239) (lf 1504246261309063182) (lf 3359067) (lf 12282159239)) (node (lf 1417385) (lf 16711885001) (lf 86871619387416) (lf 1417385)) (node (lf 12685058227) (lf 66528037642313) (lf 138550143057966) (lf 12685058227))) (node (node (lf 43432789811215) (lf 1745091) (lf 138554707361978) (lf 43432789811215)) (node (lf 50031738724379) (lf 123709085573325) (lf 3359079) (lf 50031738724379)) (node (lf 1384615) (lf 68725718556701) (lf 138548935098396) (lf 1384615)) (node (lf 101167352135830) (lf 129207851638955) (lf 13087752250) (lf 101167352135830))) (node (node (lf 10035389081661512728588) (lf 8486430125394151096454) (lf 3490065) (lf 10035389081661512728588)) (node (lf 85837127663781805736280076) (lf 16309182611) (lf 3309941) (lf 85837127663781805736280076)) (node (lf 1548461) (lf 15101296848) (lf 136350046027806) (lf 1548461)) (node (lf 12416524441) (lf 16175145169) (lf 15436636262) (lf 12416524441)))) (node (node (node (lf 10134610055) (lf 12685107357) (lf 139104933028083) (lf 16242221170)) (node (lf 1237015) (lf 1679437) (lf 3195205) (lf 1237015)) (node (lf 53328528793617) (lf 14497235094) (lf 85771570872336) (lf 53328528793617)) (node (lf 100617462112403) (lf 1612345848116068390) (lf 11677491246) (lf 100617462112403))) (node (node (lf 11476787339) (lf 1540280) (lf 136905574121688) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 114363102478534) (lf 3539291) (lf 84628054252200188107210772)) (node (lf 1026919682631073954) (lf 9150593986187708924056) (lf 102264782405656) (lf 1026919682631073954)) (node (lf 12416622741) (lf 136905372803303) (lf 113261912113206) (lf 12416622741))) (node (node (lf 113810124972175) (lf 1745101) (lf 1711436585662906428) (lf 113810124972175)) (node (lf 102814874558611) (lf 132506252353741) (lf 3457387) (lf 102814874558611)) (node (lf 1384585) (lf 123709890863261) (lf 100066161770526) (lf 1384585)) (node (lf 66524279136297) (lf 68727060930667) (lf 12483076154) (lf 66524279136297))) (node (node (lf 1204243) (lf 15638012103) (lf 3473689) (lf 1204243)) (node (lf 990878240020267148) (lf 7852433429) (lf 3424633) (lf 990878240020267148)) (node (lf 3154468903) (lf 106993846205060452603936802) (lf 12214255651) (lf 3154468903)) (node (lf 1531963) (lf 1666395641519816754) (lf 16644595832) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 12685107379) (lf 134706483585203) (lf 16912449626)) (node (lf 12013723795) (lf 1663051) (lf 3178789) (lf 12013723795)) (node (lf 1302559) (lf 14832836821) (lf 3187075) (lf 1302559)) (node (lf 1433773) (lf 827491) (lf 13825761358) (lf 1433773))) (node (node (lf 13356032135) (lf 12684992669) (lf 9298262528114529304756) (lf 13356032135)) (node (lf 12282175639) (lf 14832771277) (lf 3162443) (lf 12282175639)) (node (lf 352291) (lf 66526963769369) (lf 102264245534736) (lf 352291)) (node (lf 8929043885775664726162) (lf 127558852821158) (lf 11677769774) (lf 8929043885775664726162))) (node (node (lf 24740957921293) (lf 1663171) (lf 1121530463204868280) (lf 24740957921293)) (node (lf 972861642219094152) (lf 1712209) (lf 3473761) (lf 972861642219094152)) (node (lf 127005875364007) (lf 1558295504352788506) (lf 10940022812) (lf 127005875364007)) (node (lf 3691405351) (lf 9150666052578913616040) (lf 126456051843126) (lf 3691405351))) (node (node (lf 113810124955783) (lf 12027736542807803314182) (lf 3350935) (lf 113810124955783)) (node (lf 837755303000948874) (lf 8855378520966094717072) (lf 3441009) (lf 837755303000948874)) (node (lf 102816082665643) (lf 1585320401323098192) (lf 10603937822) (lf 102816082665643)) (node (lf 12416639157) (lf 110016382146554406048989228) (lf 133053390143546) (lf 12416639157)))) (node (node (node (lf 1335435) (lf 1548349) (lf 2007157) (lf 131956428636256)) (node (lf 14161436819) (lf 50033081278475) (lf 3309861) (lf 14161436819)) (node (lf 10671571086) (lf 14832803989) (lf 3416479) (lf 10671571086)) (node (lf 1417361) (lf 1876195) (lf 15704809578) (lf 1417361))) (node (node (lf 900812294115631238) (lf 483383) (lf 66528306077753) (lf 900812294115631238)) (node (lf 100615985488007) (lf 14832738445) (lf 3440975) (lf 100615985488007)) (node (lf 1466531) (lf 15101272265) (lf 15369109520) (lf 1466531)) (node (lf 4094107701) (lf 127008761233574) (lf 131953073193006) (lf 4094107701))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 1990891) (lf 1171471)) (node (lf 1269787) (lf 62128917192781) (lf 3162467) (lf 1269787)) (node (lf 1384489) (lf 68725718605901) (lf 13087506460) (lf 1384489)) (node (lf 100617327796375) (lf 1630362445917470762) (lf 136351656640566) (lf 100617327796375))) (node (node (lf 7600842263877932630150) (lf 13893165191) (lf 3383707) (lf 7600842263877932630150)) (node (lf 85835946946058649289785356) (lf 63228026200147) (lf 3539313) (lf 85835946946058649289785356)) (node (lf 4094009387) (lf 123709890961617) (lf 128653464518686) (lf 4094009387)) (node (lf 16711622839) (lf 202317723697256) (lf 1597530) (lf 16711622839)))) (node (node (node (lf 1105927) (lf 68723570745373) (lf 68727597867093) (lf 15436914790)) (node (lf 99516339626131) (lf 129206375243915) (lf 3522875) (lf 99516339626131)) (node (lf 53328528793629) (lf 14161600663) (lf 3539325) (lf 53328528793629)) (node (lf 1080959579624636560) (lf 57731273252903) (lf 16912769148) (lf 1080959579624636560))) (node (node (lf 9597722763) (lf 450591) (lf 1693419987324829752) (lf 9597722763)) (node (lf 6715326495144419672198) (lf 1504246261309030414) (lf 3391835) (lf 6715326495144419672198)) (node (lf 1482921) (lf 16711884953) (lf 10939990040) (lf 1482921)) (node (lf 12148170901) (lf 66528037642281) (lf 102266795671606) (lf 12148170901))) (node (node (lf 87420906365067) (lf 1679561) (lf 2072701) (lf 87420906365067)) (node (lf 87421711769747) (lf 123709085573321) (lf 3408231) (lf 87421711769747)) (node (lf 12416524455) (lf 139103322218709) (lf 10603487262) (lf 12416524455)) (node (lf 101167352037526) (lf 15772246187) (lf 113262180548666) (lf 101167352037526))) (node (node (lf 10035389081661512728584) (lf 7047028807) (lf 3522833) (lf 10035389081661512728584)) (node (lf 103914386186389) (lf 1089987672217763986) (lf 3252619) (lf 103914386186389)) (node (lf 1417357) (lf 15101264080) (lf 138549069316126) (lf 1417357)) (node (lf 16711622825) (lf 132506990739664) (lf 15705071722) (lf 16711622825)))) (node (node (node (lf 11208351879) (lf 16980091067) (lf 136905641320629) (lf 16644874360)) (node (lf 87421443301523) (lf 7315497035) (lf 3260741) (lf 87421443301523)) (node (lf 18143888220177) (lf 14497136790) (lf 86871082516496) (lf 18143888220177)) (node (lf 133602945179827) (lf 128108608643239) (lf 13087653934) (lf 133602945179827))) (node (node (lf 11476885643) (lf 581699) (lf 136905574121656) (lf 11476885643)) (node (lf 84628054252200188107210760) (lf 936862535504150670) (lf 3318163) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 51133398278219) (lf 13087473688) (lf 1368103)) (node (lf 16443187381) (lf 136904835915945) (lf 12214550582) (lf 16443187381))) (node (node (lf 96217938911371) (lf 1876181) (lf 1711436585126035516) (lf 96217938911371)) (node (lf 102814874558603) (lf 123709085556881) (lf 3244397) (lf 102814874558603)) (node (lf 1908905) (lf 139103322218653) (lf 102265185058846) (lf 1908905)) (node (lf 66524279136281) (lf 62129722712141) (lf 15369453626) (lf 66524279136281))) (node (node (lf 5570207763) (lf 14564335817) (lf 3490073) (lf 5570207763)) (node (lf 990895282651873428) (lf 14564368595) (lf 3449251) (lf 990895282651873428)) (node (lf 11745452199) (lf 106994141352965631956762658) (lf 12215148598) (lf 11745452199)) (node (lf 4094124083) (lf 1666395090623021106) (lf 16913031292) (lf 4094124083))))) (node (node (node (node (lf 1335431) (lf 12685107371) (lf 16309313715) (lf 15369764960)) (node (lf 14161207443) (lf 50033081294923) (lf 3195173) (lf 14161207443)) (node (lf 87421577519247) (lf 16443449557) (lf 3219847) (lf 87421577519247)) (node (lf 1433769) (lf 860261) (lf 1335386) (lf 1433769))) (node (node (lf 13745036271623) (lf 16980091053) (lf 9298276040562678857908) (lf 13745036271623)) (node (lf 100615985488019) (lf 15906513101) (lf 3457357) (lf 100615985488019)) (node (lf 811043) (lf 66526426767385) (lf 13087408144) (lf 811043)) (node (lf 8929061900174174208146) (lf 1044962122311188646) (lf 15369355310) (lf 8929061900174174208146))) (node (node (lf 42333143965709) (lf 1728707) (lf 2072819) (lf 42333143965709)) (node (lf 972878684850667668) (lf 62128917192783) (lf 3490145) (lf 972878684850667668)) (node (lf 127005875298439) (lf 1810525) (lf 95667980976156) (lf 127005875298439)) (node (lf 101717107957927) (lf 1925227) (lf 128655075131446) (lf 101717107957927))) (node (node (lf 113811198697607) (lf 13893181639) (lf 3449251) (lf 113811198697607)) (node (lf 1286173) (lf 8855446076609906966672) (lf 3457393) (lf 1286173)) (node (lf 129204361715851) (lf 1585320401323098144) (lf 123155906297886) (lf 129204361715851)) (node (lf 136901614297269) (lf 9298226494919463764140) (lf 136351925076026) (lf 136901614297269)))) (node (node (node (lf 1597579) (lf 33539064504349) (lf 68727597867123) (lf 133055940280416)) (node (lf 15944596496403) (lf 99740291233316286277107722) (lf 3326245) (lf 15944596496403)) (node (lf 10671538318) (lf 16443416725) (lf 3441021) (lf 10671538318)) (node (lf 1974445) (lf 1908965) (lf 16107462768) (lf 1974445))) (node (node (lf 1138699) (lf 483375) (lf 1693419988130267224) (lf 1138699)) (node (lf 10671546503) (lf 1695823) (lf 3457359) (lf 10671546503)) (node (lf 1859747) (lf 16711950553) (lf 131951059927056) (lf 1859747)) (node (lf 3825639445) (lf 1908841) (lf 133052584837166) (lf 3825639445))) (node (node (lf 43431850270731) (lf 1646787) (lf 1990843) (lf 43431850270731)) (node (lf 50029859676187) (lf 62128917192777) (lf 3309923) (lf 50029859676187)) (node (lf 3825541159) (lf 68725718605853) (lf 10469720092) (lf 3825541159)) (node (lf 828762948696850582) (lf 1630362445917274154) (lf 138550679928886) (lf 828762948696850582))) (node (node (lf 1187857) (lf 127007486173319) (lf 3375377) (lf 1187857)) (node (lf 85837127537679366701088780) (lf 63228026183699) (lf 3359091) (lf 85837127537679366701088780)) (node (lf 7315234859) (lf 123709823844560) (lf 131951999451166) (lf 7315234859)) (node (lf 12416622745) (lf 202317723697232) (lf 15033983072) (lf 12416622745)))) (node (node (node (lf 4764852231) (lf 12685107381) (lf 68727597867061) (lf 15705350250)) (node (lf 954862087250813074) (lf 129206509461643) (lf 3547567) (lf 954862087250813074)) (node (lf 18144022437905) (lf 14497235142) (lf 3383707) (lf 18144022437905)) (node (lf 1466419) (lf 1612345848116297798) (lf 100067235512366) (lf 1466419))) (node (node (lf 10403029131) (lf 385055) (lf 136905641238745) (lf 10403029131)) (node (lf 1253401) (lf 114912858300615) (lf 3440987) (lf 1253401)) (node (lf 1876137) (lf 136904298930389) (lf 95667712540696) (lf 1876137)) (node (lf 16443154611) (lf 62129453998121) (lf 12214362166) (lf 16443154611))) (node (node (lf 87420906365063) (lf 1745097) (lf 1711436585663037532) (lf 87420906365063)) (node (lf 87421711769739) (lf 132506252353743) (lf 3342697) (lf 87421711769739)) (node (lf 15637749927) (lf 123709890928797) (lf 10940039198) (lf 15637749927)) (node (lf 100617260679318) (lf 1062978719843958954) (lf 12482986042) (lf 100617260679318))) (node (node (lf 10035389081661512712200) (lf 14027399367) (lf 3277077) (lf 10035389081661512712200)) (node (lf 121508719730837) (lf 1744981) (lf 3375481) (lf 121508719730837)) (node (lf 1941677) (lf 1859683) (lf 11677319203) (lf 1941677)) (node (lf 16711622809) (lf 64329148424243) (lf 16107724912) (lf 16711622809)))) (node (node (node (lf 13355835527) (lf 139100906021021) (lf 139104933028021) (lf 16913309820)) (node (lf 87421443301511) (lf 100344827939109294114947084) (lf 3293509) (lf 87421443301511)) (node (lf 53328528777241) (lf 14094483606) (lf 10939924496) (lf 53328528777241)) (node (lf 102816619585683) (lf 128108608413863) (lf 113261375242286) (lf 102816619585683))) (node (node (lf 13624369291) (lf 614467) (lf 136905573990584) (lf 13624369291)) (node (lf 119309428007063) (lf 114363102478478) (lf 3375457) (lf 119309428007063)) (node (lf 100617059377319) (lf 1558296054712647754) (lf 123155503644696) (lf 100617059377319)) (node (lf 12685058197) (lf 136905372803241) (lf 123157516910646) (lf 12685058197))) (node (node (lf 113810124955787) (lf 1026937276964864194) (lf 1139544861982818492) (lf 113810124955787)) (node (lf 102815008776339) (lf 132506252353737) (lf 3285391) (lf 102815008776339)) (node (lf 15637881001) (lf 1135030266232471756) (lf 10603749406) (lf 15637881001)) (node (lf 66524279119897) (lf 62129722712109) (lf 126456320278586) (lf 66524279119897))) (node (node (lf 10134659219) (lf 15638077641) (lf 3522841) (lf 10134659219)) (node (lf 990895282651873420) (lf 14832804051) (lf 3473785) (lf 990895282651873420)) (node (lf 11745452175) (lf 8634112179769926238370) (lf 12482723875) (lf 11745452175)) (node (lf 3959775259) (lf 16443662563) (lf 131955220676686) (lf 3959775259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a310c27d04bd 0xec430846238a2e 0x13f427d46258c12 0x13ec27e84e48c4f) (w 0x13ec27e84c28c53 0x18ae1d8842e89fb 0x18b623384fb0865 0x4c424f84bd0919)) (q (w 0x55c1e2462f849a 0x18ce00d82c08c63 0x1382150c2a10c41 0x132423946218a2e) (w 0xb44091836a88e7 0x18de05881108c6b 0xc7231cc1bd084d 0x134a31dc27704fa))) (q (q (w 0x18a41f644d38c42 0x18f61ed83b1086a 0x130231fc1ef0275 0xdd2320c50b0a1a) (w 0x28c08542d785ae 0x432322c5590c87 0x1a42dd464780d2 0x17400946498b2e)) (q (w 0x165c2dc857d0c97 0x17f432585b28c9b 0x11b4284464b8b2a 0x193e26484c688db) (w 0x1572257c4e9095d 0x145c2594651845a 0x4a329c4bf0967 0x14222c3c5ed0b0e)))) (q (q (q (w 0x17f400945ed8966 0x17bc00945fd8b2a 0x160400945898b12 0x5cc11546558ba6) (w 0xb5412f46578476 0xdc41ba835906aa 0xaee13582ba8cb3 0xd661ac835504bd)) (q (w 0x97a31fc1f30c7d 0x15f4009465b85a6 0x284061465d8b72 0x1434285465f83d6) (w 0x85c0c3813a8a17 0x16d42e1857d0b2e 0x61409d457d82e6 0x187c2ca85b30cc3))) (q (q (w 0x8cc0c285988cc7 0x16042ee85b50c7e 0x198c0c385b28b03 0x198e24c824c8c7f) (w 0x165630f85950275 0x19960f781f30896 0x199e2e782330c7d 0x11960988465091d)) (q (w 0x42a247c05d0219 0x10fa334c0df013a 0x61c330466b8836 0x19b610e823a8cc3) (w 0x19be094812d03ad 0x19c607080df0b0d 0x19ce1218247063d 0x12a233ac0690221))))) (q (q (q (q (w 0x145c254446d88da 0xad433cc4bf0cef 0x12d628684b48cf7 0x19f6094812d03a1) (w 0x6fc18680f70131 0xc360d981d081ef 0xdc403fc07f01ed 0x166207bc0cb0192)) (q (w 0x157233fc5590462 0x19fe33f8237045e 0x19f40a2830d0cc1 0x20407a80988cfb) (w 0x3dc0858309037e 0x7ac11d80a10cbe 0x3de0a283aa81eb 0xc2612182490759))) (q (q (w 0x15ac2b783b10735 0x1a0426983f08d03 0x134e2b5856f0762 0x15e62bc859d0025) (w 0x19be339866f0025 0x16162f585850025 0x17ae2b883790ad9 0x522269c4d30ae5)) (q (w 0xe4421e41498252 0x11a42734681871e 0x184c1a7860088d3 0x145c26c44e78aa2) (w 0x180631484348aa3 0x1a0e099813903f1 0x13ba26cc62109b1 0x145e27084ef8a2e)))) (q (q (q (w 0xf3a342c1b90455 0x143a1e7c3ef09b2 0x119e27d845b08ce 0x118226cc50b09f1) (w 0x424284fb8a0a 0x104421946878262 0x1a2e19284328d13 0x1352346c40f0ae5)) (q (w 0x15d2278c4f10a1a 0x1184000468d8d1a 0x18b4287446188c6 0x18b628584e288c7) (w 0x5a2347c0230581 0x11ac24a416982e2 0x12560ee868a88d7 0xe06097838d0701))) (q (q (w 0x12a2345c065021d 0x18041f844a98c42 0x108e18384228c03 0x136a310c18b0add) (w 0x141425244db89d2 0x1940348578894b 0x1a4e1d784348d23 0x97a34ac3db08b9)) (q (w 0xc7c18d82670652 0xcb4133831c8d2f 0xdbc15b831c8d33 0x1a5c12f82fd05fe) (w 0x6f422f42b78d32 0x1a6e1ed83ee8d33 0x43234ec26b0585 0x1a415f469f807a)))))) (q (q (q (q (q (w 0xca4196825e8d43 0x1a96136831e8d47 0x10ea353c33904bd 0xf0a354c3af081a) (w 0x1aae21d843f02be 0x60a356c15d0885 0xb5432d46af82ce 0xb6402d82bc85ab)) (q (w 0xb6603482c2857b 0x14d629e85350025 0x14f609a81390329 0x93400084fb0931) (w 0x23c01580270003 0x47405d80bd0122 0x13ee0d9823a8933 0xdc232dc2df04bd))) (q (q (w 0x43a358c375054a 0x1ad608686b38106 0xdc235bc1730475 0x65235cc37304fa) (w 0x1aee21e86b702ba 0xdaa1bfc38d06fd 0x132427546bd85a2 0x10ec0af843e8d7f)) (q (w 0x1b0e0f286608d83 0x1b0c362c19b03a5 0xb741b946618cc2 0xa40f080bc8d87) (w 0xa1c1468000817b 0xaae15583e68003 0x1a9a1f3c3db0795 0xb6c32d4337866e)))) (q (q (q (w 0xa2c06783428cb7 0xfd40bb82aa8d4f 0xfd6135831e8557 0xafa363c1530305) (w 0xd9a364c03f0072 0x131a365c3410ca6 0xc941b344c78d7e 0x1b360a981488d7f)) (q (w 0x151a367c2290475 0xd241a585b3043e 0x1286250824c843f 0xc6a368c2350b2d) (w 0xc5a369c3170046 0x52236ac6d304e6 0x1b5e0e881d30042 0x19fc11a81a10b2d))) (q (q (w 0x194e32983688db3 0x115a36dc08703a5 0x1b7e1f586dd8c5a 0x18c61d186310759) (w 0xf0a370c3bb0875 0x103422b46e382ae 0x127e24f824c8dcb 0xda2373c32f0da9)) (q (w 0x19e602982b30cf2 0x156233dc67b06d5 0x8b42cc46d98db2 0x1b4636885588dd3) (w 0x43a375c26b062d 0x1bbe08586ed8072 0x10fa378c1ed0b2d 0x9241c046f383da))))) (q (q (q (q (w 0xdfe097837e8703 0x10920d3c12d034d 0x4bc1c144258722 0x69609681a48707) (w 0x52a17ac24705e9 0x90c139414b8252 0x18e61c8863884e7 0xa62213c391084d)) (q (w 0x9141504299848a 0xf061c783c08543 0xf121e1c38f0785 0x17c34843c5871e) (w 0xe461c884228d23 0xee20b4c12b02d1 0xe2c20c43b9870e 0x8f611e82648717))) (q (q (w 0xf92132c23f051d 0x4940b1428f8712 0xdf6093837c82c7 0x1602093c12706f5) (w 0x8e433e437b83d6 0x1066008866087cb 0x2211c6730d2d 0x19cc15b4001847e)) (q (w 0xade2428130847f 0x4c2242c4870261 0x122c09844878912 0x4c624681308913) (w 0x932245c49b0499 0x129c14f424d893a 0x12062868480853f 0xa7a238c4e908e1)))) (q (q (q (w 0x132423e429f89d2 0x11d624b847488fb 0x120a23fc49708fd 0x14142664483892e) (w 0x12462828490891b 0x122a242c5070909 0x13d4243448b8a0e 0x122626f8488890f)) (q (w 0x127a126c4df0499 0x4a40094497897a 0x4be09780128253 0x4a095c12b0025) (w 0x155c009412d825a 0x12762c580128937 0x4a24fc5910025 0x151400944a78b1e))) (q (q (w 0x13262c98012897b 0x4a266c58d0025 0x1c09d40138a3e 0x36006813a800f) (w 0x4ea008c0110275 0x9041be413b8b06 0x49e120812686fb 0x49a120c38506f9)) (q (w 0x9241bf4127870a 0xe0e1c6838286fb 0x4ea097c249025d 0x158424d413b8be2) (w 0x126e2f9849c870b 0x129a24ec5f9093d 0x153425e449f8bee 0x12f62fd84c8894f))))))) (q (q (q (q (q (q (w 0x4a264c5f50999 0x12d425540138a4e 0x137e11686f0899b 0x13a611680b10b2d) (w 0xca418d84f58db2 0x166420585a704be 0x11342ce837f089e 0xc1c18583708a0b)) (q (w 0x16742d3825f0a0a 0x16742d3825f05e2 0x1a4400f82728a0b 0x68c27a810f063e) (w 0x1b642cc822d0b2e 0x16741bf840b089e 0x42c33f437f889a 0x141e043808b089e))) (q (q (w 0x165c2bc801d03ad 0x43c116810b0072 0x113c20485990cfe 0x1ac41bf85070622) (w 0x1c096437f8a0a 0xcbc3584507801a 0x8ea28fc5050a1b 0x111c21386390382)) (q (w 0x147c1bf850504b6 0x109e18881d286ff 0x1baa282c0cd0219 0xdd228fc2f10652) (w 0x9841588527858a 0xd0c25c84af062e 0xd5c17f854701a6 0xa2c2cc8347060a)))) (q (q (q (w 0x11742f683428a8b 0x1536109834f01a6 0x4a22abc2610c61 0x75c01c80d5028e) (w 0x3ea2c0c10f0216 0xd606b810d006a 0x160405680a7025d 0xca41b840fb880e)) (q (w 0x11342d5859f0a8a 0x113c2ce85a704be 0x97c1bf851f0b42 0x1a9a28fc59d0b4e) (w 0x18b422c4545869e 0x167a2c1c3ef0b03 0xaee142828b0576 0x3400880070af1))) (q (q (w 0x7cc0f7818f0b17 0x3922c6c5a70476 0xaec2d5458f800a 0xaee152837f089a) (w 0x189c0ec86930555 0xf6c25b81d30b5a 0x3942a683430346 0xd6c15282bb0a8e)) (q (w 0x11342d585a7068e 0xc842d884470b66 0x33408780390d62 0x8b42cb80b10216) (w 0x113c33f851f0b32 0x39407d8630854b 0xb4c0368005003e 0xa941b986c305b6))))) (q (q (q (q (w 0x2c4087810b0072 0x167433f822d0b2e 0x166428f837f0b4e 0x29c0e940fb889e) (w 0x143407d42a58346 0xc7a07dc5a10a3e 0x7ac29b427184e2 0xaee17780008557)) (q (w 0xd02177c50b09a9 0x11b4158437f8bda 0x11b61ed828b08ae 0x162a25bc1d90475) (w 0x13562d381f103ea 0x116c288846907e1 0x16ac22885990426 0x16a41d886df07b6))) (q (q (w 0x11b2286c5ad081e 0x16742d583830aae 0x16bc2d8840f0b4e 0x13a433f446d8b5a) (w 0x11b422884e98b32 0x1434375831b0b3e 0x16bc2d88347058a 0x11442cc446d81f6)) (q (w 0x84c1ed85ab0a1b 0xdd228fc45b08ae 0x151c17f830508da 0xd542d985a106ae) (w 0x11b62ce85a704be 0xbfc18282d70da9 0x11b42ce85a704be 0x43402680728a9b)))) (q (q (q (w 0x156406680e901d6 0x142c2a2834308b6 0x12c42558475096a 0xb1417185210562) (w 0x16ac1ba828b068e 0x167c13084e908a2 0x153437583170636 0xd5c2a382ff060a)) (q (w 0x16bc2d8840f0b42 0x97c1aa85b301f6 0x3a6236859d0b4e 0xac2075c4df0b31) (w 0xa2c29383eb0952 0x3ac22885ab07b6 0x16b435586eb0b3e 0x10ec1d7843f0b4e))) (q (q (w 0x1b9a171c31704c2 0xbfc17186e105ae 0x3a42d083550b66 0x169c12f83050616) (w 0x29c2bc40e98b3a 0x3642cc42d7815a 0x3a6074837085c7 0x3a2182c4670865)) (q (w 0x16742d3825f0652 0xca602b810e81d3 0x18ba1abc0830af1 0x65221dc3e307c2) (w 0x8ea233c23b02e6 0x7b4221446d841a 0x33c1a78340896b 0x149e23f849889bf)))))) (q (q (q (q (q (w 0xc5a2a6c01f063d 0x162a2abc26105d6 0x1646111858b8b4e 0xee200bc0170479) (w 0x128c00b415182a2 0x8f624582b30562 0x16aa1dcc3db08ad 0x21c17a45938892)) (q (w 0x9a42f6c31d062e 0xa3e26e828e8be3 0x137622483830745 0xac22f9c1ef0b15) (w 0x16ba00bc2b3002e 0x54421945f5889a 0x8842c54151885e 0xac401882648bf3))) (q (q (w 0x2cc1384031856a 0x546125815084cb 0x92e22d864106cd 0xe92138c40f0771) (w 0x74a1dcc3ad04f6 0x1fc06545fb8112 0x17b203fc23b0192 0x17c2065c25704ee)) (q (w 0x6840e8427784ae 0x18b619680fa8be3 0x117231cc4a907dd 0xd4410983690c82) (w 0x7540d881a68c83 0x2b40a3866183ae 0xa8617e82a08cfb 0xcae199832b04bd)))) (q (q (q (w 0x10f2349c39f03a9 0x58a20fc41f03ce 0xfaa0b1c2b70922 0x131423484570d52) (w 0x10fa1f5c4c10a16 0x96c074449183ce 0xbb415d425b84ae 0x1a4e349831e8577)) (q (w 0x40a248c41d0921 0x5741e1469782ea 0x1aa613583a28d4f 0x42a355c1230a6d) (w 0xc72361c0a901aa 0xda2319c26d0c66 0xfba36ac2d10242 0x83425b46df898e))) (q (q (w 0x1b86207845a896f 0x164227ec4fd06cd 0x7b411d4591844e 0x1bc61d783aa8dcf) (w 0x1bd617980ab0635 0x17ca161c2850585 0xd242d045f3831a 0x1be617e82f48def)) (q (w 0x9ac18e80870dd5 0x22c04183f4810f 0xe8c14186308df7 0x131e26383f08dfb) (w 0x14da37fc2d10d7a 0x29c08545f38be6 0x1c0e2c8823a8e03 0xdd41b9833906b1))))) (q (q (q (q (w 0x1c1606583588673 0x74a19bc2d3066d 0x8b42cb870789d2 0x162c10b81b30b32) (w 0x10e411d815d02e6 0xa0c0ae83c48873 0x147a21cc4390e13 0x1092385c43d081a)) (q (w 0x165a386c43d060e 0x156436c823503a2 0xb4436f86bc8db3 0x1b7e0e0843c8d7b) (w 0x7440ea80a7034d 0x19fc116870f8b2e 0x142c38547118b32 0xd4409083670982))) (q (q (w 0x1c44290821b0a8e 0x5cc2c581530322 0x1b7c19085b30b5a 0x1c461a8824a8e17) (w 0x165c0e884f503a9 0x48412544f5845a 0x13d42cc424b86a2 0x148412585470436)) (q (w 0x5cc2c581530322 0x1b7c385843d081a 0x168c2d9823b041a 0x16aa21cc4390642) (w 0x1c2e1ed84f588a2 0x63429081230d7a 0x3ac26a81f70a6e 0x16cc2d684390e27)))) (q (q (q (w 0x1c3a21cc3210b46 0x19fc2c5822d02a6 0x5cc10d82210b32 0x165c050810e8e1f) (w 0x14dc116805b0e2b 0x47c2cc867f0b3e 0xd941b38217058e 0x144c0c8864f0b16)) (q (w 0xd44125845b0a42 0x16bc207870f0a8e 0xc842268173041a 0x28435586bc8e1f) (w 0x6442cb81d50a42 0x19fc2c5822d02a6 0x5cc10d82210b32 0x9bc36483568d57))) (q (q (w 0x16c160810d021e 0x16a42cf85210ab2 0xb1416382d1022a 0xfb41f783670762) (w 0x144428984690c9e 0x1aac2a3835108ba 0xc8438785ab07b6 0x16c42d1823b041a)) (q (w 0x8b4286426f8b5a 0x40a1abc1e50b2e 0xd9429b83470182 0x5d429082d10c6a) (w 0xd5c060c58b031a 0x147a1abc1590642 0xd5e1ab854706a2 0x13e428586f704e1)))))))) (q (q (q (q (q (q (q (w 0x14360ec840f0866 0x193c28683570b55 0x10cc27c85010a16 0xd5e0ec8321081e) (w 0x113c1e681610b31 0x128424684650482 0xb3420b84150cc6 0xfbc21983b50766)) (q (w 0x1544234862707da 0x169425f84c50986 0x18f41ed85770b36 0x113c2cc41618b5e) (w 0x3040f28597045a 0xc8422685ab02c2 0xd5c2d7815903b2 0x16c05f810e8183))) (q (q (w 0x167c29085590a6e 0xb1c1688115023e 0x47c2f98520817f 0x16ac0b083670242) (w 0x3042a38351089a 0xc840ac83570b5e 0x7a42cb40c183b2 0x8942cc858b045a)) (q (w 0xc12166c1b90436 0x2fc1b24305881e 0x1174289864f06ce 0x16bc22685ab07b6) (w 0xb342a38351060a 0x76419080c1041a 0x16b421c85b104de 0x10ea05fc5a30b66)))) (q (q (q (w 0x14da060c417082a 0x76c02d826f8e2a 0x10ec2cf852103c2 0x10d416382cf05a2) (w 0x166c2d283f107da 0x10d20edc3b50aee 0x165a166c3b503c2 0xaae11a81190556)) (q (w 0x16c420786d90b5d 0x162c0ae8153088a 0x8ec0b9867f042e 0xecc1f84357881a) (w 0x76c06042cf859e 0x16c420b8415059e 0x11742068357087e 0x11a4285862708b6))) (q (q (w 0x169426284c10986 0x8ec10685770b36 0x16c08f826e83b7 0x166433f8547045a) (w 0x6442c582170442 0xb1c168859f0a42 0x5cc0ed836706ca 0x10fc2d841db8476)) (q (w 0xfc422d842b081a 0x131426084690a16 0x45429082d106d2 0x86c2c585470322) (w 0x5cc2ac867f042e 0x8ec37b81db041a 0x704356858a822b 0x9be11d8173087e))))) (q (q (q (q (w 0x43c0ad807908cd 0xc9429b80a30192 0x76c08a826f0b62 0xd0203cc5ad0dee) (w 0x1e42d9411581a6 0x1af203cc0bf0b46 0xb3c21985210182 0x11a4313818d059a)) (q (w 0x1314261858b0a6e 0x165c1b381e503d6 0x166c2d282350556 0x76e0ac81d90aee) (w 0x16bc22681610b55 0x130c3138433081e 0x8b4171854682c3 0x79429b8597023e))) (q (q (w 0x634086858b03de 0xb442cf852100b6 0x5841b38365058e 0x1c4c2d881db0ab2) (w 0x16b437b81d902b2 0xda438583ea80b7 0x14dc29082d10246 0x3ac26a81f7031a)) (q (w 0x314181809882c3 0x15e400f80190632 0x19a408780d901c2 0x16642ac80a30c8a) (w 0x7ac2cb822d046a 0x16c4192853703de 0x6437b81608033 0x16cc03c85ad00b6)))) (q (q (q (w 0x197200cc0bf0b46 0x35432e405b8152 0x14e205fc03900f3 0xf409540c58146) (w 0x173419280c482c3 0xecc1da843a818b 0x9be057810e83b7 0x197203cc0d700f1)) (q (w 0xaae2e18011001a 0x1b2a171c44709b9 0x1c15543038696 0xc7c057805a8557) (w 0x1b1c0a5818280b7 0xd9e0b4818286af 0x19721f5c4490b9d 0xaaa215c0e101be))) (q (q (w 0x88411d42ab8b86 0x89411082aa8873 0x3fc0408102888b 0x86410b82aa8103) (w 0x1724165852281ff 0x20c364865c88bb 0x7bc0f982aa89bb 0x144e09e81828a1b)) (q (w 0xc72278c4f107f5 0x9b4352851f8df2 0x17ce042812c8ab3 0xb6416082a10639) (w 0xd5a136c26d0d4a 0xfc01e82d904d6 0x9ce13c82728543 0x752322c31f0636)))))) (q (q (q (q (q (w 0x4a40c146a5828a 0x91416c46ab8256 0x2bc13642438486 0x2a42c3426d80d2) (w 0x2a408546c7815e 0x5540d381d28d97 0x1b663308149026a 0x185237bc6810c39)) (q (w 0x1c2e1c6838f0d52 0xc7c18d801f04e5 0x1b6400e866084e7 0x7400f83ac8db3) (w 0x1c4e212843c8e1f 0x7540e880ad0be5 0x136626c84588e2b 0x74c0e880ad0d99))) (q (q (w 0x118e23182708e2f 0x1a1a38cc40b08a5 0x3c2021c043008a 0xfc2068c0d1011e) (w 0x8cc2ad471b8596 0x9fc220471d846e 0x194c1a1427d84fa 0xe5415844418696)) (q (w 0xe5623484af07e2 0x186c00680070939 0x61c0c28006893b 0x61c0c28506895f) (w 0x3400386548ca7 0x8b432a471f8bba 0x27c031810e8e43 0x1c86390865c8e47)))) (q (q (q (w 0x1c962eb822d0b79 0x1ba2328c6510ab5 0x133415946e98466 0xa2c16584cd8686) (w 0x864119858a8e4f 0x8c42da40ff81fe 0x4438f4729846a 0x14340c285968e57)) (q (w 0x1cb60f5822d045e 0x5fc02e812d0415 0x19a409d8723021a 0x1a439385848e5f) (w 0x114435584c9009a 0x127c00984a7069e 0x36407080cd0ce2 0x19a439787230e63))) (q (q (w 0x61409d81890316 0x3400883848e5f 0x8d43978569095e 0x7ac0c282ab0cca) (w 0xdec11c81f303de 0x1c7436846658e5a 0x82c22781a48da3 0xd3c393859e834b)) (q (w 0x18fc2d5804d0d22 0x27c2258451021e 0x3642d085790a8e 0x1b440d280cd01c2) (w 0x1484334858d0b5a 0x1b442c58171031a 0xde41ca83988b1b 0xb2c14586230762))))) (q (q (q (q (w 0x16ec28485110b8a 0x1941a782710e1e 0x199c2e385cb0706 0x112c228844f021e) (w 0x16f42a4809f0b72 0x19a40d280d90856 0x63c0c685c90a46 0x8cc28685cd02e2)) (q (w 0xdec33286d10b1a 0x7bc0f582390e5a 0x19420f7c1f303ee 0xbfc17a41f38e52) (w 0x1c006838483ef 0x12a4159437b8ad2 0xe56165828b0d36 0xdee2b4801106f5))) (q (q (w 0xf6c1d884d90861 0xa2c16484408953 0x13f627e843289b3 0x143600e80690291) (w 0x16360eb80890e01 0x17fe16482d10bfd 0x154e1a4834b0aa5 0x14942a584d90bad)) (q (w 0x384332c5e10baa 0x37c3324669819a 0x13643384665819a 0x13242c284a70caa) (w 0x33433486650026 0x38406f858889b3 0x99413946658bb2 0x37c2ee801084cb)))) (q (q (q (w 0x1c3e058810e8cd3 0x1c76139814500d9 0x152a1fac3f50a19 0x19a2286c53b023e) (w 0x6342c54727831a 0x1c740f28727045e 0x5541fa8273028a 0x22c04481d70e1e)) (q (w 0x2c437680b10cde 0x9ce01480428113 0x42a1fac2c90cf5 0x992044c0b10112) (w 0x1984345810f0812 0x2c4044800503ae 0x19ec00e810e8cf7 0x1c82044c0890162))) (q (q (w 0xaaa33dc06300ba 0x614376c71f045a 0x1c7604481f103ea 0x44155822d0bb9) (w 0x7d438e81850e3f 0xaaa38ec08903e2 0x8bc2da4727830a 0x22438e86e901d6)) (q (w 0x30417185ce8e3b 0xfc421982cd0766 0x11f4234850107de 0x1a8c14d849908f6) (w 0x170c19083130e12 0x15ec2dc85c10b6e 0xb8e2e4809b0b9a 0x95c13b844706c1))))))) (q (q (q (q (q (q (w 0xdc4358837505ca 0x16ec165854905c6 0x132a171c5230b92 0x110431a82870a4e) (w 0xb2c17185bf064a 0x16dc0a5869d0b76 0x26c2e6857b0b82 0x1524291811d0b92)) (q (w 0x1c940c581890306 0xbc01e803f02b2 0x2bc06680790e42 0x764087810d0152) (w 0x165c38e81ef0a72 0xa1e1168089045e 0x10a171c6770565 0x1cc03a82cd004e))) (q (q (w 0x12c425684750c4e 0xc6c1308321056a 0x62c2e482cb00b6 0x15ec2e085b70352) (w 0x174026871d0b9a 0x474045807b0c92 0x2a408580bf0a92 0x7bc29c80630c9a)) (q (w 0x165c14380590a46 0x16e044822d045e 0x16c05fc18703f1 0x8bc2cb871d03de) (w 0x18ba02dc22d0112 0x17941ee83df0d12 0x17a422484470bc2 0xb3c24a82cd0182)))) (q (q (q (w 0x131426184690c4e 0x178c0d486350d7a 0x7640ac818b03f2 0x1ba42bf85db0ba2) (w 0x179c19280890b6a 0x7bc02d853b0e3a 0x434054867a850f 0xd0c17580cd0636)) (q (w 0x1c942f08289067e 0xd1c2da86e9089a 0x174c14d86a306e2 0xec42f142cf8bba) (w 0xd6413b82df0bbe 0x17742e9837106ea 0xecc145823c85bf 0xb4c2f185d50762))) (q (q (w 0x176c2e882c505b6 0xdc41a38694847b 0x8f41e686a302da 0x19dc2a8850b0482) (w 0x138427184cf0262 0x17442e9869b092e 0xb342bf85db0bba 0x4c616283b30762)) (q (w 0xf9c23284d10481 0x12e414f84db0092 0x4c4167834d0512 0x1c942bf85db058a) (w 0xb342f2844d0bc2 0x18e400b40498762 0x175425182cb0516 0xa8c14d86a10916))))) (q (q (q (q (w 0x1241ba83730d46 0xb341d883b30182 0x1c942f0818b0bc6 0x103c20a85e5089a) (w 0x17742e885d3082e 0x7bc29d857f0bb6 0x10cc04485b50dd2 0x16c2f381d9086a)) (q (w 0x6e422f40178e3a 0x5541b981f9054e 0xcb435183a506b2 0x111c22482df0706) (w 0xebc2f385dd0ba6 0x4c60c585e28093 0x17a402485df0762 0x10d4219840d002e))) (q (q (w 0x1c742f381ef03b2 0x22402d85b50dd2 0x111c1c882de802f 0xec42ef8049037a) (w 0x1262f3818b0bc6 0x1754165828b0561 0xe0c1d186a904c2 0x111c22487250bc2)) (q (w 0x1a7c0c141bd8ba6 0x2a4057867b0e42 0x7141fe82eb063e 0xe5c1cc8261027a) (w 0x1ba422485e106f2 0x179427786230b6a 0x62c2f181bd0bbe 0x6f633b85b50dd2)))) (q (q (q (w 0xf041e2870904ed 0x111c0de815f0316 0x1ba438e81ef0092 0x6f6044805b0b6a) (w 0x113417b827704bd 0xec42f081db0bbe 0x6a41f8869b07de 0x176c2ee85d10ba6)) (q (w 0xdd416280bf0afe 0x1c742f381ef0d62 0x17a404485b50dd2 0x1c7405f41c580b6) (w 0x16c2da86e903de 0x9c34340bf8112 0x1d414683b507c6 0xacc39283f107de))) (q (q (w 0x19ec2ea807b0596 0x176c2e8804d00d2 0x8f62da86e90afe 0xbc06b84990a95) (w 0x26c05480af0caa 0xa6c11e810f021a 0x174c0ec81c50d46 0x15fc2ed85dd0ba2)) (q (w 0x1c742f381ef0a76 0x19dc281847f08ea 0x6a42f484ff08d2 0x5c27b81bd017e) (w 0x22402d82870bb2 0x16c2da86e90262 0x1bac17240178112 0xd840a5825705fe)))))) (q (q (q (q (q (w 0x195401e80d70306 0x43c08680a9015e 0xacc0008724805f 0x1d42ea807b004e) (w 0xbc02680690cf6 0x13b427084750cee 0x4d40c585e3038a 0x1ba42bf85db017e)) (q (w 0xc9c191806f0b6a 0x7bc29d871d0bce 0xdd416286b106e2 0x176404480170642) (w 0x1c120a5c05b050e 0xdc41ba814b088e 0xa1c2ec80170642 0x5e02d85dd0ba6))) (q (q (w 0x13dc1b883210869 0x76402481bd06ba 0x16d4374871d0bce 0x48c2ec811d0a96) (w 0x16c0f7853b002e 0xaa408140498112 0x3e20a5c35b06e6 0x17433d804b01aa)) (q (w 0x1a8c1b88375005e 0x6ec0dc818b0296 0x152c02480bf026a 0x5c091811d0bb2) (w 0x17742e9871d0d06 0x16d437481ef0a76 0x5e037808900b6 0x1ba400b81890a49)))) (q (q (q (w 0x5e044805b0b6a 0x2bc07081890025 0x5c087810d0152 0x12606f86ca805f) (w 0x18c02c805d0025 0x5c024802f00b7 0x2fe058866e805f 0xb941b9844b06c1)) (q (w 0x93c12982510486 0x90c22884d90b12 0x129c0c5811d0d56 0x2bc07080d90a6a) (w 0x7ec0f7810f021a 0x5c024802f00de 0x17f40c587308297 0x1bc083844b0ce6))) (q (q (w 0x52c02e8063005e 0x127a037c0170092 0x1324363818b072a 0xbc22584510bfa) (w 0x18c0348585009a 0x5c024814b00ba 0x692017c06f0216 0xc12037c20b0362)) (q (w 0x16bc2d18325043e 0x16c429b85b30b42 0x52e10681ef03b2 0x2c402a80570cdd) (w 0x7c28f826480ab 0x15e070866f00ca 0x7b4155823309a9 0xbd2032c1f503e2))))) (q (q (q (q (w 0xc7c18e82fd089e 0x124057810f003e 0x10ac11985788363 0x5c40d280e10362) (w 0x8640f881ed0092 0x19600b802f00ca 0x6962d082330b79 0x6f62bc82330cb9)) (q (w 0x154c2a783510c09 0x87e05f81bc838b 0x6211ec44b002d 0xd3c18242418c5a) (w 0x16cc2d885af04a7 0x6c400b42658a8e 0xdc435883608363 0x172a144c25b050f))) (q (q (w 0x15242e685cf04a6 0x1722129c2650466 0x171420784a90326 0x17342e785cb0b8e) (w 0x8cc144814a84cb 0xe94129832104ca 0x86c0fc815f02aa 0x8f40ec820d0372)) (q (w 0x11441c181ef00ca 0x2c40d2800f089e 0x6c410f80e10216 0x1bc01780170092) (w 0x42c08680b10076 0x1240d8821f01c2 0x16b201dc017005e 0x1b42037c5c90466)))) (q (q (q (w 0x85c07f414b8076 0x1b4402481bc81ff 0x2bc08586d082ab 0x10f42e6415f8da2) (w 0xe5422885c68363 0x13403785230b76 0x64c0c8810d00be 0x85c10e866701fe)) (q (w 0x1b440af8155034a 0x167c1ca84f483f3 0x17c0fc82330a42 0x644037810d009a) (w 0x69436886670326 0x85c10e815f02aa 0x17e0a5823b01fe 0x15ec15d844d0b95))) (q (q (w 0x17320aac5bb0b82 0x1034060815f8d76 0x11a428483ef08b6 0x5541a084b90966) (w 0x171c2e0857b0b6e 0x148c16584cd072a 0x43c02685bb00de 0xeac2e241558da2)) (q (w 0xecc0af41f984c6 0x138422d83f1081a 0xad425586770a16 0xd3c165815503f2) (w 0x1bc2a485230b76 0x556368810f009a 0x13ac15a827507e1 0x1d423784730cee))))))))) (q (q (q (q (q (q (q (q (w 0x16ba0afc2cb0056 0x15dc2d282bb0482 0x116c17d800083f3 0x120c28480d101e2) (w 0x7e41a084bb0966 0x30c29b811d02be 0xb2c04c8287099a 0x14842cf834f04b6)) (q (w 0x16942bb85470032 0x13400f81550466 0x694368810f0d16 0x2bc0378667002a) (w 0x56c0c9819102ba 0x364066814b02a6 0x1b4407080df037a 0x17c10b821d041a))) (q (q (w 0x52c11d80ff029a 0x56031826e8003 0x202fc2170475 0x15f411d406f802a) (w 0x30e29c81ef0133 0x346000817903f6 0x7bc2b4805f095d 0x1bc06882350a66)) (q (w 0x17c1bd40d18002 0x14cc0f78187030a 0x8d406140d98002 0x40bc81fb01b2) (w 0x366070810c8187 0x1aaa07fc1870275 0x61c0c282170276 0x52e00080d90476)))) (q (q (q (w 0x52c06f809d0211 0xe542c3409d83de 0x87432584510992 0x62c24f823b009a) (w 0x1a42c2805b02f2 0x19b4325410980ba 0x127c22884c9072a 0x161432186710316)) (q (w 0x1340f7817900b6 0x124000806900ba 0x12429a405b813a 0x30c02d800100ba) (w 0x37c086409d81a2 0x16c06c8534829b 0x53404e80d10186 0xaaa02dc0c3013a))) (q (q (w 0x12a04ec37b046a 0x30e07c80fd055a 0x4031802f0211 0x5426440d1821a) (w 0x344070800108a2 0xa2c16583ce802b 0x3e601d823a81b3 0x4083802f0295)) (q (w 0x192a017c0d100de 0x1a42c283950896 0x4c24f810f009a 0x40bc81890316) (w 0x3840378587002a 0x4e024802f01a2 0x5612a825706c1 0x1ae2017c1c509cd))))) (q (q (q (q (w 0x8d42b7406f802a 0x76c26340d18b92 0x92c35e8635082a 0x30a084c11d05a2) (w 0x15b20a5c00b01b6 0xd3c138414d88a2 0x142c228856d0aca 0x32c172415589f2)) (q (w 0x15ac04383750d62 0x10c42b383210762 0x150c0aa84950866 0x113c2b8868d0296) (w 0x7640f881bb0ae6 0x85c0c581850312 0x34402d823b0aea 0x61c04e82170316))) (q (q (w 0x4c000855b030a 0xc8437585c4810f 0x10cc17585bb0762 0x189c26f854507da) (w 0x144428784b308d2 0xf6c1a784570a12 0x103c22885c70b7a 0x113c0a585cb0a92)) (q (w 0x7640f881bb0b9a 0x8d42e7821701a2 0x61c04e844b010e 0x4c0c481850316) (w 0x21c11a80990002 0x40bc81fb0896 0x5e40fd8098810f 0x1af204cc2350002)))) (q (q (q (w 0xd1c23140cb864a 0x103c1ba83730642 0xd1c19083708297 0x142c31382710866) (w 0xb141f784e309ca 0x103c06585bf0296 0x113c2e385cb07b6 0x17340ec805b08a2)) (q (w 0x3440c4852303e2 0x32e00980010316 0x45c065844b0b9d 0x16c00081890a46) (w 0x27204cc099046a 0x404c8185030e 0x18a421940998026 0xdc4162832107de))) (q (q (w 0x1af2065c3db0296 0x2d20aac3250246 0xdb40fb831b0da6 0x15c4346814b0196) (w 0xf6c0aa8567089e 0x21c02d80b70ada 0x15d406881890a3a 0x15cc0ec818b0896)) (q (w 0x27410b823b03e2 0x4c0008185030e 0xe92000c4510132 0x4e228844f0706) (w 0x16e16e82e104bd 0x21e1eb844d0701 0x10f421f82830dc5 0x95c3718442813b)))))) (q (q (q (q (q (w 0x2d604e8425060e 0x346173825505d1 0x10fa0aac3b107d9 0xd242b241a583e2) (w 0x7160f681d0837b 0x110a063c1ef018d 0x1961ba827f00ca 0x1b0421f81f10e4d)) (q (w 0xdc4032825f0616 0x1962dc85c30d62 0x7040ae81730555 0x5c21f84430476) (w 0x8b40fd81f30642 0x86e13f83c483f3 0x4341ab80a902c1 0x9b403484230dd6))) (q (q (w 0x5412f82e505fe 0x62422282ab0446 0x8ec0c3818b02e6 0x5c358837506e2) (w 0x7e42e683250b7e 0x16e42cb853903e6 0x8bc0fd83210b86 0x6040ea4017845a)) (q (w 0x2260588089021e 0x58600b80a983f6 0x134c1bd813d0619 0x8ec0c5817307ca) (w 0x6141bd41f98ad2 0xc5c13081f903ca 0x97c18582ff0de6 0x8c40b085610ad2)))) (q (q (q (w 0xb141b886b1002e 0x520b0c32106ea 0x79411d82210446 0x584044818506f6) (w 0x8c40fd832106e2 0x4a438a4015802e 0xdec09d800d0022 0x8ec0e08173095e)) (q (w 0x5860f68681087e 0x14ca0fcc0890ae5 0x7e40448567064a 0x7ec190801502c2) (w 0x560c380170462 0x16320b0c0b103a9 0x2340d341f9814e 0xf0a10fc1b7080a))) (q (q (w 0x1c6a11ac27f07e6 0x87c18d423d88d2 0x6dc0e8424183a6 0x95e177839884a7) (w 0x7540e88085034d 0xac42ab834484cb 0x18ea136c6770966 0x1ac41ba825f0162)) (q (w 0x169c2ce832104b6 0x1bcc058824084ff 0x168c19285b101d6 0x5433f853704fe) (w 0x8bc0fd8321002e 0x6fc0ad858a802b 0x31c064823b02e6 0x7bc19085970142))))) (q (q (q (q (w 0x31c21f80c4802f 0x16fc15581bf0382 0x61c11d83210112 0x7ec00b81ef030a) (w 0x5e00a822d045e 0x61c0c482810059 0x1c8c1ba837100fe 0xa041ba407f83de)) (q (w 0x96c35880f504be 0x1fc2ce85a70b2e 0x8b41178321002e 0x2940634017802a) (w 0x61c0c2837b037e 0x5419081ef0476 0x5c33f82310ca2 0x2940ea401583f6))) (q (q (w 0x894110837b02a6 0xdea00bc1eb0476 0xdea044c2250442 0x742062c193031e) (w 0x19ba064c265040a 0x2c431b80e101be 0x4a412185848483 0x196c02d819484ff)) (q (w 0x926124838280b7 0x7da04cc0990e51 0xe3c37141f78116 0xa1e00885068503) (w 0x7ca04fc09f0651 0x1c7c37642898cf6 0xa9e002867c853f 0x10ea04ec6810139)))) (q (q (q (w 0xe1c0ed42a98712 0x3061c480c083b7 0xa62143c13b050d 0x17743954299807e) (w 0xab600d854c8557 0x173c37083530551 0xfc2158c2230a92 0x19215dc1810de2)) (q (w 0x1a6c2e74065865e 0x172422684470b8e 0x8b411785970316 0x88415842cf89c2) (w 0x6a42bd85b7041a 0x10f42e683b3076a 0xec1d7823b0382 0x61c1f883ef053e))) (q (q (w 0x172c0c585c9030a 0x8b41178597059e 0x7ec0f9850909c2 0x9341db84888563) (w 0x1f417c809308ee 0x54069830301e2 0x17242e0857b0b6e 0x61c14f81a90316)) (q (w 0x6242918121030a 0x8b4117859703f6 0x120c23483f10e4a 0xf841b584cb098a) (w 0x484320835107c6 0x88c2a485cf0496 0x7bc11d820d088a 0x6242918015016e))))))) (q (q (q (q (q (q (w 0x61c14f818b0b92 0x8b41178597030a 0x4240d8407d83f6 0x70411185490b9e) (w 0x16dc1068239088a 0xa7c0d485c10af6 0x5429c8185030e 0x62c2e481890a46)) (q (w 0x8b40fd822f0b2e 0x11a41f883af01f2 0x1f429c8635098a 0x6240c585230b92) (w 0x7cc1178597002a 0x8b42df822d03f6 0x7ec146872480fb 0x9c01486868127))) (q (q (w 0x13b41f1847500ea 0x21c22482bb0b9e 0x15ec2db817f0126 0x17240c485230b82) (w 0x61c14f81a90316 0x8b41178597030a 0xa1415a826103f6 0xf6415886770566)) (q (w 0x25406a80c28127 0x9ca04ac00b0442 0x11d403a8073004e 0x171c04983ef09da) (w 0x16dc15985bd0516 0xac433b85c10af6 0x1ec0d4818b0b92 0x2542a4811d0d6a)))) (q (q (q (w 0x7cc0c28187053e 0x165c0fd81890a46 0x1ad4026822d045e 0xb92013c1fb03e6) (w 0x1ae41b986630536 0x3b401583470122 0x11d4241807701e6 0xfac2e34073823a)) (q (w 0x13b41f783df07c6 0xadc021821100e6 0x148c2e0857b0b6e 0x6a40c585c90312) (w 0xabc0c28187053e 0x9c144810d019a 0x1f4116822f0b2e 0x8ea021c1fb03e6))) (q (q (w 0xebc2e681f10dbe 0x13b428183f1059a 0xa7c0c585c9002a 0x8bc2cb8185030e) (w 0x1732039c1fb045a 0x1cc23f80bd00ca 0x16dc00a84610086 0xa24087809b0af6)) (q (w 0x14403e81f3004e 0x624291811d009e 0x8b4117859703f6 0x1cc23f80b88087) (w 0x62429180150052 0xa6116822f0b2e 0x1c40ec846d01d9 0x11fc24180b90176))))) (q (q (q (q (w 0x3040f1404f823a 0x12141a9849308b6 0x88c2e783e30552 0x16dc0ec823b041a) (w 0x62c2e485c10af6 0x6140c3829f0352 0x7ec116822f0b2e 0x8ec34c85ce80a3)) (q (w 0x3b41a3820d0426 0x2ec23c848101de 0xa7c015807100a2 0x145408e8185030e) (w 0x165c0c48523009e 0x540fd822d045e 0xec0f9402b87b2 0x9d4250405183f6))) (q (q (w 0x1a6c1a783530062 0x83411180f10b9e 0x119425280510476 0x1dc0238045056e) (w 0x11ec23c84710902 0xfbc1f8802b0172 0x23c014804f09da 0x16dc00a811d0086)) (q (w 0xac433b85c10af6 0x62c2e481890a46 0x6140c3829f0352 0x434066810f0136) (w 0x8bc2cb80270512 0xa60fd81f3045a 0x43411680af00f1 0xae0fd81f3021e)))) (q (q (q (w 0xc60fd80f903e5 0xc142c181e10551 0x11342e5840f05da 0xa2c1a785c7022a) (w 0x16dc00a85cd0b7a 0x57c0d484b30af6 0x17240c48523023a 0x88c2e7820d0316)) (q (w 0x152401482b30062 0x9c33b82890056 0x61c14f82b10a72 0x7ec1178597030a) (w 0x8bc2cb8065045a 0x8b40fd81f300fa 0x2bc1508720804f 0x1924087810d0d6a))) (q (q (w 0x8bc2cb80270b76 0x9e0fd81f3045a 0x165c013833100fd 0x7cc03e822d045e) (w 0xf74317402783f6 0x1041ea81688053 0xae16282bf0306 0xc60c4818b08b9)) (q (w 0x8bc2cb802b0b76 0xae013822d03f6 0x8bc2cb8031004d 0x13740864043845a) (w 0x16ec1608025021e 0x7ec0f9802b0086 0xae01382c5045a 0x9c01580310c91)))))) (q (q (q (q (q (w 0x8bc0fd81f30b2e 0xec0e94027845a 0xc605386c48057 0x7640f684350b61) (w 0x7a40f2858a8087 0x11e1e48200808b 0x522027c1b30e0d 0x752028c1a7000a)) (q (w 0x51414040658036 0x6cc21e827d03a2 0x35438040718382 0x1d60a2809c80e7) (w 0x75203bc0b1004d 0xee41e2407980ea 0xc4008407b874a 0x29c2fd870080fb))) (q (q (w 0x23e224868c80ff 0x752049c5710bd6 0xfec2fa409589d2 0x6b415b848d024e) (w 0xf8c22d85ab03fa 0x8bc2d285770d36 0x18ba04dc3ef0726 0x3c429b81af0122)) (q (w 0x14840ea81210142 0x16442a3819102a6 0x16942bb823b0452 0x42a048c1d90b36) (w 0x8bc0fd867f09d2 0xf741ef8091019a 0x120c01381fb0cfe 0x12dc11785b30996)))) (q (q (q (w 0x10b4277850b0136 0x11a41f783b50766 0xd9426084bf098a 0x26c2d98593002a) (w 0x12fc277822f085a 0x131423484c10a16 0x2461da801506ca 0x83c0d580470b55)) (q (w 0x8bc2d7838b089a 0x8440b78200808f 0x11c20983f708ca 0xa74250849709e6) (w 0x15dc08a834305f2 0x34c117859b0b4a 0x132c23585470b42 0x10cc06084bf0966))) (q (q (w 0x11a41f784c30c4e 0x15dc00a8365098a 0xa2023c22f0b36 0x16bc2d584110826) (w 0x114223844902d6 0x3042d980470d9e 0xed41d980910866 0x166c2d28577004e)) (q (w 0xfbc2618627045e 0x541b284c508d2 0x9940a087028053 0x10f400c841f0836) (w 0x7ec01485b101d6 0xfa41d78027045e 0x11411d402986c6 0x6440c68591008f))))) (q (q (q (q (w 0xb4429080918032 0x24204dc36307d2 0x54c04a409186c6 0xfa40228195012b) (w 0x2de117802703f6 0x2040f7830f012d 0xd2c2a386cf0206 0x641a3845f0b42)) (q (w 0x4e40b9817502ee 0x26c0148091016e 0xfa4117802706c6 0x19fc0b980f88053) (w 0x2542c8408183f6 0x8bc0fd823b004e 0x1bc0a085f88123 0x8ec07d82790756))) (q (q (w 0x1be1628375008a 0xa9c2bc84e90ddd 0x144423483ef00de 0x1fc2d583db0d2a) (w 0x7ec33f823b041a 0x9c02280910b66 0x13c115406f845e 0x8bc013804503f6)) (q (w 0x162c0a980c8816f 0x1bc22680b70442 0x9c02280910476 0x54c132406f845e) (w 0x3a4128805b026a 0xd1c1b986b901f6 0x96c040804500de 0x169c0fd80290b46)))) (q (q (q (w 0xa61d78027045e 0x13e0fd804f0475 0x64c2c58027008a 0x8bc01485ad031e) (w 0x9c117804e8053 0x5cc048822a809f 0xfc202dc1fb0476 0xa411780270136)) (q (w 0x9c00a80428103 0x13c02d4043845e 0x13e0fd867f0076 0x1b3c27286270085) (w 0xa42d180190102 0xa611785ad009e 0x25c1a3803505ad 0x54c07a806f03aa))) (q (q (w 0x5cc2c5815b02ba 0x9c21c807f0476 0x7ec33f85ad009e 0xec117802904b6) (w 0x162a014c1fb0cfe 0x63c0c980450872 0x8bc013804f0052 0x8ec0d987168053)) (q (w 0x10e0cd81ce806b 0x9a01ac1e50069 0x13e11781fb012a 0xd402786b70b15) (w 0x8bc013867f0052 0x7ec33f803b03f6 0x2b413f87148053 0xd6086810f007e)))))))) (q (q (q (q (q (q (w 0x13e38a81430251 0x10433a81cb0305 0x1aaa02dc6a10d92 0xd2037c0a7015a) (w 0x61c0c2802700fa 0x14a412180690a5a 0x8c401481890a3a 0x16c037810e806b)) (q (w 0x1a412186a1006a 0xb1c0c4851d0a52 0xa4013823105a2 0x2a40134035858a) (w 0x164087405b8052 0x19c03083848103 0x19e033868e80c3 0xe1415f8293047d))) (q (q (w 0x75420c81810286 0x6141bd81e50ad2 0x73438c4091830e 0x60c1b783550616) (w 0x9ac189837d04be 0xa4c020831504ce 0xb0415f800f052e 0x2ac0338061070a)) (q (w 0x147416585630122 0x16c2b485670312 0x8c40fd82c5006a 0x134a01ac029004e) (w 0xf0c25a80410a26 0x99c1358313070a 0xfa401382310156 0x9840148187006a)))) (q (q (q (w 0xa403382c1057e 0x24405580608123 0x24601382310052 0x604030819b03a1) (w 0x61c0c2837b03ca 0x25601382310052 0x26e21e81b703a5 0x4f40db809d09a5)) (q (w 0xd41f481d503a6 0x6141bd81e50d4a 0x9c0148231030e 0x2a604882c104c2) (w 0x2a40c0804300c1 0x6141bd81e50122 0x9c1188029030e 0x150c044823a8087))) (q (q (w 0x79400a83650696 0xa40c3818506f6 0xf5a030c0270462 0x7442b6817d052a) (w 0x6dc19583db0702 0x10f425a8575083a 0x15ac1d88573083e 0xf641f883af01ee)) (q (w 0x48c26286bd08d2 0xe14299800f0c6a 0x5405980ab014a 0x62428e8569006a) (w 0x61c0c2837b03ca 0x3e01382310052 0xebc1d8843d0ae5 0x193c03085648113))))) (q (q (q (q (w 0x6dc04483f109d6 0xd435281d30ad6 0x61c0c2837b03ca 0x18601382310052) (w 0x744357819d0491 0xec42b58145074a 0xfc41d784b50ae6 0x13141fa8469009a)) (q (w 0x98418986350246 0x29400783850a66 0x5403080b30156 0x7940c4851d006a) (w 0xa40c3818506f6 0x8ea044c0270462 0xdec0f2856907ca 0x8c40148187030a))) (q (q (w 0xcbc25a4091804e 0x15ac1d885730153 0x2242b380270122 0xebc11880430ac6) (w 0x24c0ce81d08167 0x7941cd8397027a 0xa40c3818506f6 0xd12049c0270462)) (q (w 0xbac14580d903fe 0x102c2b2856d0182 0xb341bb844d0aea 0x4f42998399088e) (w 0x6740e981d1014a 0x62428e85550abe 0x9c0c2837b03ca 0x24c131840d0966)))) (q (q (q (w 0x15cc3158029030e 0x188c00a84e50c4e 0x2cc01a83f109c2 0x24e11880430ac6) (w 0x1a3405bc2230475 0x15cc31580930ae2 0x6141bd81e5002a 0x13943138027030e)) (q (w 0x8c401480b307e2 0x9ec2f64093806a 0x1bcc24883c30842 0xe4c049832f096a) (w 0x6141bd83e9004e 0x2242b38029030e 0x24e11880430ac6 0x92205cc32f0de5))) (q (q (w 0x15cc03d842f011e 0x6740db85710172 0x24c2b5814503a2 0x2cc1f884e50c4e) (w 0x10c2b180890ace 0x79401a83e9002a 0xa40c3818506f6 0x9b2021c0270462)) (q (w 0x158c14580d903fe 0xd418882f105aa 0x10c0c4851d0ad2 0x8c42b282470052) (w 0x11342b683db03a6 0x4f41cc83770816 0x1a342b8819d03a2 0x10bc20680b70aea)))))) (q (q (q (q (q (w 0x138427286230c4e 0x2442b583b107e2 0xdec0f28035002a 0x9c0148187030a) (w 0x3a044c2310ae6 0x4f40a284d304c2 0x6740e981d1001f 0xdec0f2803507d2)) (q (w 0x9c0148187030a 0x23e11880890ace 0xfa4014800f004d 0x14ca007c231006a) (w 0x147400a8635014a 0x6241188567004e 0x1abc1c240918052 0x1ec07b82490046))) (q (q (w 0x11a41f883b10ad6 0x7440cd8091098a 0x79401a8095001e 0x15cc013818506f6) (w 0x3442b381870436 0x10c1f481890112 0x159c03082310052 0x3e04780890462)) (q (w 0xfa400780710475 0x61c0c2837b03ca 0x10c01382310052 0x3400886aa801f) (w 0x6140c3813b095e 0x34008849a8087 0x1860c38185095e 0x5601a80150c01)))) (q (q (q (w 0xd630a81e500c1 0x1c00680110979 0x7940f680718c3a 0x3a044c159030a) (w 0x29c2fd408f8076 0x13c03786750123 0x12f2037c24300d2 0x187403e804f0012)) (q (w 0x24e05886728013 0x1a0403e8095809e 0x23c00780270012 0x260148187030a) (w 0x3203bc077001d 0x61c0c2861d09f6 0x1dc0e980290012 0x3203ec08f004e))) (q (q (w 0x1f43408075036e 0x2403b81d503a6 0x9c0478185030e 0x43a004c3e90052) (w 0x1de007802900ba 0x75c1d2838d050d 0xebc1d88035028a 0x2401381d9002a)) (q (w 0x260148187030a 0x13c0c080910221 0x9c09d800903aa 0xa40c38185001e) (w 0x79401880948013 0x3c01380770012 0x3c01380b10052 0x2402d86208013))))) (q (q (q (w 0x38a004c2310052 0x8dc2c5400f8106 0x79411d4015818a 0x19fc10b86d1004f) (w 0x2940e940298316 0x63c0c9801480b7 0x16ca00ac0290316 0x13f2014c575046e)) (q (w 0x1a6a03bc32506a2 0x16bc03ec14b058a 0x11a4228844f0b56 0x19fc00a85ad09fe) (w 0x18ec0e58012811f 0x16a41ba86b101d2 0x10c419083af0762 0x16b433f808f0866))) (w 0x1b442ce8029002a 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1532086),(3,1026919682631073927),(4,59),(6,1026919682631073931),(7,711654513434615946),(8,1026919682631073939),(9,5111724349057138703707931547205678),(10,1974430),(11,824245603764740126),(12,1135039062526509102),(19,12617965749),(20,138550143336572),(21,100617260621974),(23,138553498763357),(24,828762948898119827),(26,1035929631403139174),(29,1515679),(33,125356406595726),(34,833266548055834670),(35,846777346937946158),(36,12550660243),(39,58639691477383589835980938),(40,599232499111751435999570624679),(42,824246152782291087),(43,599219503048415525505760116879),(45,101167352135833),(47,12550865077),(48,1035953270701809766),(50,828762947891355783),(51,936862533691826311),(55,7637780809464249835658),(56,1116991675178483832),(57,100615985537171),(58,75264635363083714307678375),(59,309521584107469916310260129817),(60,75264635363083714307678358),(61,9150666051479267508390),(62,911191875603624222428635160632),(63,101167351980179),(64,96217938968721),(67,1062978720112394410),(68,101717107925112),(72,828762947421692051),(73,13087727775),(76,1490975),(77,9187523484988258820246),(78,9187577558973266985127),(79,87421443252359),(84,136904768757943),(90,5111783787408652626005323712725159),(91,16980050101),(92,136905574064311),(95,824246152782233734),(99,118757524684948),(100,8929075413172348158118),(101,4564086892222307910212872852824120),(124,1540255),(127,107214464737452),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,102266326351930),(157,107214464712872),(164,1035923583082487942),(165,557135886433272101633493131320),(166,102814941265950),(168,931039717331005828323848421453),(170,1657391190910009447),(176,101167352037535),(177,2028384577127457100133599765872650),(180,128655344099466),(210,136905573990581),(211,1089973376486105234),(222,711637467111596062),(226,136901480038566),(237,2535600816102142132265419658395682),(247,1515673),(249,12483739806),(251,133055739748507),(252,100616455315603),(271,134704335896755),(282,128108541386920),(286,1914091971019399185),(287,8412728721340859244694),(288,842273746303697030),(289,113812541137055),(292,16242262243),(293,37783211944479808718872593),(297,1103483076057931942),(299,1715928639545819174),(301,123709353738286),(306,8929061902373466046630),(311,10671472775),(312,114852565094406983399596124),(315,133056410878153),(320,1080992019110232231),(323,1026919683100868776),(324,837769597994287247),(327,14610325769466728251436),(332,128656552321179),(335,837769598330044584),(338,1094475876803010707),(339,8929264565456209174663),(340,2535581007851665260734022372622370),(341,837768498281513018),(342,14094033031),(350,8301967189356127182993),(353,113812742193227),(363,6752292044734167334958),(364,932356186829086879),(369,1860030631871332366),(378,133055135768722),(388,15503745190),(411,75264044999737504878420162),(412,9335174022963675136194),(427,8486322025257252274310),(435,8633913992245169733770),(445,810742502202261534),(447,1715922041670615066),(450,711649014735487006),(458,37783101309053013277679630),(481,1080992019110232232),(498,1040456870933225647),(499,13356005721448725102666),(530,1135041812513849524),(531,977397129965658290),(540,12349513885),(562,15089887040847405711394),(563,1080965077316993168),(564,3481969),(566,1507389),(579,14647165183078376472610),(583,96217939001483),(589,1035908187906162790),(590,8929034874177625145458),(591,1080944184179867760),(599,125356406595719),(601,3383643),(602,136904768684215),(606,1116972981198831736),(611,194071386456144),(612,1053922586415644778),(623,12765709898993713274909),(631,3383667),(632,1616856045618741298),(642,10671472667),(645,3416445),(646,6862891440531216744481),(651,3039601),(666,684627416971264024),(670,131953543463056),(674,104576695564619044209549341),(680,3383659),(684,1089984919344660615),(700,783706608773414958),(704,1661896989761962044),(705,4612208498113818263612),(708,1008886590141939808),(709,810743601982406702),(711,837755303000883335),(714,1135006073687965820),(760,1094477526137757862),(761,873796744135131270),(766,1134987379708313724),(767,1080977166776803345),(785,3383655),(786,9150621011627119288416),(787,3449209),(789,13872496542763753201752),(792,74962256293719262832951494),(793,118761216139399),(795,100615985512590),(798,37783396483988588098945080),(799,138550545711150),(802,1035943376841785478),(803,113811198828698),(809,8412589094907325833362),(810,837749804301860922),(811,1135009373028253852),(812,9335079445721628926146),(815,824246153252077704),(816,8929061901822569136274),(818,8264857502583775559738),(820,54408008319311827923263546),(821,1139547611231617208),(823,824241204979908742),(827,3383631),(828,240188175867049786649616834577),(831,12483674270),(832,16711983288),(834,9298010295746184970396),(837,113810125013127),(838,9298275992726473170974),(840,932332543839166510),(841,8597223185323644084374),(842,14020088508102268911676),(843,990895283725639828),(845,1657393389933256784),(846,127007486197902),(849,1026944424662892738),(850,1040432681274695830),(851,131957033582792),(853,7158124910807975280774),(854,136903694680233),(856,15101264077),(857,87421577486478),(858,10671513742),(863,12987052816778924392473),(865,10671595667),(868,114363102093451),(869,10671571091),(870,126455515504774),(872,12215238814),(874,12987016787981905403921),(875,8486331036855090659496),(876,599232499111764944048062873743),(877,950360688727310483),(878,1661896989761962076),(879,1121523863249158325),(880,14020088512500852293692),(882,1711502556964683868),(883,16711647415),(889,136905573990583),(890,133605159788691),(891,15369437304),(892,133055471313042),(893,127007485812883),(894,74962256293719262833090758),(895,4169432588351824986129),(901,15369625702),(902,76171514204269013099806900),(903,12282224782),(904,37783211944479808718897181),(905,76171514204269012764262580),(906,7158165463547197513866),(909,1657386792259280913),(912,837769596048064646),(914,12483739738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1863060,get4 s1863060 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1863060 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x162c0a985f10191 0x19fc11d8173042e 0x4e009808f8da2 0x2560f682190475) (w 0x54c0ae85f10e25 0x17c2c540a7826a 0x7b412d8095014e 0xde412b8458812b)) (q (w 0x76404740b387b6 0x1b4404a85b10026 0xcf413840138cfe 0x11402f408f87f2) (w 0x1160c8818d0b16 0x16c4207844f0b5d 0x103c2d7405f83da 0x54c05385f10b62))) (q (q (w 0x4c022805f08ce 0x19fc368802904b6 0x103c30f4013802a 0x1272014c61d0c36) (w 0x4425e85fd081e 0x1160148007001a 0x7a40f681e5030a 0x4a02fc013089e)) (q (w 0x23c1f34095830a 0x13e42a884ef0a16 0xec41bc843109ee 0x187c30186150c2e) (w 0xc5a047c6190c36 0xae4105832103ee 0x4ac31e814b0196 0x18424e849f0992)))) (q (q (q (w 0x4431f82390086 0x23c0038287001a 0x113c0ec801508a2 0x7a40f2813b00be) (w 0x29e00980950112 0x10a047c451011d 0x1c006818900d6 0x76400a8089011e)) (q (w 0x113c05381e903ca 0x17e04a805f0026 0x1c0068011025d 0x51403d406b871a) (w 0x4c00a805f011f 0x7a404a806b03da 0x664143401383ca 0x256008812880bf))) (q (q (w 0xec41fd851707d9 0x5b40b140a786f2 0x2f634e83568177 0x7ca060c3b10861) (w 0x11b434a40c38002 0x3160f784c10a16 0x86410b819106f5 0x1b5428e80c98476)) (q (w 0x7bc004855d018a 0x24228855c818b 0x159c29980c50ada 0x31400a856e818b) (w 0x14cc00b80c2818b 0x53200bc0c50a86 0xda426284690d36 0x542b782d10246))))) (q (q (q (q (w 0xdea062c0090aba 0x6340c880c903ca 0x157406180c50a3a 0x5e00b85670012) (w 0xdea062c0ab03a5 0x8ec0b881e503d2 0x742064c0c3040e 0x15a41bd805f03ce)) (q (w 0x34618983ac8197 0x9c41a4807d0acd 0x13e427f850b08d2 0xdc203ec0150ade) (w 0x72c105831b03ee 0x159c2b5807b038e 0x10c419083250762 0x1a342b2807d0866))) (q (q (w 0x112c2b682490aea 0x764227857108a2 0x542b781ef0a66 0xdec10c81ed0ae6) (w 0x5c4004855d03ca 0x40f481e506f6 0x157203dc0090aba 0x19203ec0090002)) (q (w 0x1ec11d401d803a 0x242ae821d00cb 0x159c0de801681a7 0x5e0698575065e) (w 0x3560d081990849 0x1a9a06cc1430305 0x13c41cc40e38506 0x1f40ae84b481d3)))) (q (q (q (w 0xd3c36e40eb802e 0x4041ed854307da 0x1144104856d0aca 0x864185830f02ea) (w 0x15740e880cb01aa 0x34c2ba807b0012 0x1bcc20680150ade 0x5c03e84b5075e)) (q (w 0x73418c40cb81d6 0x2d41058301073e 0x15a409c8219084a 0x34c03d80090aba) (w 0x1f425a86f3002a 0x85c10540d5802e 0x15a406a837b00be 0x3ac03e80090aba))) (q (q (w 0x150c1a7845681ab 0xe1427180dd0a16 0x8240e9802107da 0x15b42b283db01aa) (w 0x242ae8451089e 0x15bc069857500f6 0xebc379840d002a 0x32c00b807d096a)) (q (w 0x5c0cf80c4802f 0x1f403d80090aba 0xd3c1bf86e0802f 0x29e1ed80a68197) (w 0x15ac059c3b10165 0x85c2b7837b0282 0x242ae80150432 0x103c09e820d00fa)))))) (q (q (q (q (q (w 0x2ce20780b281a7 0x15b42ba80d30ae1 0x112c227820503a2 0x1ec004855d08a2) (w 0x19400b857300fa 0x1960a281d0802f 0x74c0ea814100bd 0x1574064801680f7)) (q (w 0x1c3425a40178012 0x24000853a80fb 0x3400885348193 0x34e2a080070a82) (w 0x4400680070991 0x1c09540d58c2e 0x242cc40eb8022 0x3be00482aa81db))) (q (q (w 0x16d2078c41b0879 0x3ce07680090466 0x162207ac1e501dd 0x3de0068011000e) (w 0x3ee090811f0a31 0x40c07e80370095 0x45c08c852a806f 0x3de30380f68097)) (q (w 0x63c0c9844b01e9 0x44003849a81eb 0x3ca07ec615001a 0x3d6225818b01ea) (w 0xaaa080c0090bb1 0x4424e4103816e 0x112c00481028213 0x3d60c7819301ea)))) (q (q (q (w 0x5a081c0b103a5 0x42ea4111846e 0xd241b441158012 0x476243828e822f) (w 0x69201bc1bb006d 0xb4408b411f883a 0x49e0f8823a822f 0x4ae04e81b70169)) (q (w 0x38e33580e301e1 0x4be0d981b903a1 0x1b5a0a5c13f04c9 0x5360f683bb0316) (w 0x17fc29482c70a5d 0x4ec00680ea82b7 0x42630d810881d7 0x9920afc12903a1))) (q (q (w 0x4b40af41638282 0x1c008849e825b 0x107421e415f801a 0x178c06085e682d7) (w 0x407940c18bbe 0x57e30c815e82db 0x146a0b7c3250bcd 0x3ee07d85310246)) (q (w 0x1f20b7c16f0a75 0x4d40a9815d0be2 0x48c299417183d2 0x46428c41238236) (w 0x99208cc1230a3a 0x1bdc1434123825e 0x10f419983c282eb 0x102421386f282ef))))) (q (q (q (q (w 0xe74205417d8802 0x10dc1d14195887a 0xe7c25a419b862e 0x6541ff819b0626) (w 0x6560be81d3038a 0x10f434981cd01a1 0x65420384030de6 0xc1c20540d182fa)) (q (w 0x656097823a82fb 0x1f60f6809b00f9 0x1c2c37e82770c61 0x19ba0cdc39304d6) (w 0x58a0d2c661028e 0xb241714163826a 0x1c04a41ab897e 0xcea04ac00d0276))) (q (q (w 0x6be18d831f04f2 0x712068c1ed01a1 0x1b9a094c0110252 0x2d413241b18382) (w 0x940a441bb8d02 0x1b5c0288264804b 0xa1c12e81ae80a3 0x2c40e9819d0812)) (q (w 0xd8c0c980d1031e 0x64c07740d18222 0x6f621c823b044a 0xc00e80e50c6d) (w 0x2c40ea8149038f 0x3440de8179054a 0x40a068c1930222 0x40e0398439034e)))) (q (q (q (w 0x6f61dd80b100f9 0x73e12282970259 0x119408e84d702a1 0x7840ef821508ae) (w 0x1dc388850b0c4e 0x1afc20784c10986 0x152c2f285e702de 0x14ec2bf85db0bd2)) (q (w 0x3ec01781bd0012 0xfa41b183c70206 0xbe06881110726 0x114a07dc0b10215) (w 0x142017c0d1005e 0x71a081c4390326 0x75402881490062 0x5e408181930162))) (q (q (w 0xbe01780d10222 0x444233815302c1 0x1c3a017c179005e 0x44403f803180aa) (w 0x74337402f805e 0x43c01c82a500ab 0x197a068c0a10216 0x6d41278163005a)) (q (w 0x7409686d9034e 0x43c01c807f03a6 0xb606880a10216 0x43c01c807f0cdd) (w 0x284016809f0216 0xb60888179005e 0xbe0888073017d 0x1a5a04fc0d701f5))))))) (q (q (q (q (q (q (w 0x9641af8007044a 0xbc419d809704aa 0x7941b1831d055a 0x1cc0f481ed03d6) (w 0xbc056810f003e 0x7e088802d013e 0xc7c0d783a102f9 0x1b437d866e805f)) (q (w 0xe42c7806d8072 0x5e4058810b021e 0x7e204bc01f0222 0x39204fc0050292) (w 0x2c4085810f0072 0x5e400f8097013e 0x7e01681e90222 0xbcc37a802f03f1))) (q (q (w 0xd8c05880310346 0x7c01681ed03d6 0x27c018402f8222 0x4440bc801f005e) (w 0x1da00fc02d03d2 0x17942f3854b081e 0xbe004853b0bd2 0x2c4085806d021d)) (q (w 0x4440bc8077854e 0x1b640874097803e 0x25c04fc0b1013e 0xb40f4811102f2) (w 0x14340174097803e 0x1cc018402f8012 0x7b400f8097005e 0x44401681d903d6)))) (q (q (q (w 0x1ce1518298803f 0x182015c0b10055 0x79c04d40618c2a 0x26e1df814c812f) (w 0x2ea009c1110025 0x1a0405a40a1824a 0x2ee340812a816b 0x1240858057021d)) (q (w 0x113c08880b1003e 0x79405b401f803e 0x1b640f4807e8093 0x15e058810f013e) (w 0x7ac0d7825d0021 0x1fc045818d0322 0x15c15381a500da 0x43c01c80490896))) (q (q (w 0x152036c0b10216 0x42c087803900fe 0x111c03640558162 0x44400f805503da) (w 0xe6200fc17906c6 0x15441bc83cd02f6 0xf6c0aa84e10c46 0x1fe234815480db)) (q (w 0x22e2eb834f0a95 0x27e10c821700e1 0x2de10c82170211 0x5d4003800d0251) (w 0x10a410b81710276 0x1e0b981ed0d02 0x6cc0e0809b0879 0x29c30a400d83da))))) (q (q (q (q (w 0xa430f861b0c32 0x17c30b819700be 0x26e19382a88053 0x3b410b82190b15) (w 0x1ac1f28026814f 0x6140c3808f071a 0xf6c2c08154804f 0x834030845101aa)) (q (w 0x5cc10b818702be 0x62c053804680c3 0x189403640478326 0x182430886130c16) (w 0x442035c60f0c1a 0xec009406d80aa 0x7c035806d017f 0xcc0d680a080d7))) (q (q (w 0xf3422c8431029e 0x142c31383990796 0x138c27286230aa2 0xde420783ed09c2) (w 0x16bc2d583b107b6 0x16942d885b30b52 0xce0fd806b0b5a 0xca035c03b0221)) (q (w 0x902019c44f08a2 0x754027814300ba 0x2c4015803b033e 0x176019804f8126) (w 0x182036c07f0a21 0x61c31f809f008a 0x5e40c2823b042e 0xc9431e40618066)))) (q (q (q (w 0x3540af80d301ee 0x61401a80890c7e 0x7a40f281d902f2 0x17401980610026) (w 0x67c0cc86528027 0x114422780128067 0xa40c684668027 0x8ec04f81a102a6)) (q (w 0x16c05281d502a6 0x3a2014c01303d6 0x17c30a83b106f2 0x354084815f008a) (w 0xa40c2813f00e2 0x75409e8199032e 0x7ac02d81a1014a 0x142009c4510026))) (q (q (w 0x3ba014c26502a6 0x1160c28035830e 0x19fa028c01308a5 0x15433f405d8076) (w 0x1c6009804500c3 0x15141a182c30ba9 0x175c2a5808b019e 0x188c1cd82610872)) (q (w 0x6040aa84e10966 0x5c09e83db0762 0x1c40ce81d10056 0x242f485e100a2) (w 0x177a028c01300c2 0x14600980510012 0x4c02880090bc5 0x4c022805c80a3)))))) (q (q (q (q (q (w 0x146028807183ca 0x14403fc0090bcd 0x131c08b40518026 0x175c0c4852505a2) (w 0xb61d8802d01da 0x226043817f057d 0x8fc31980ab039d 0x175404482910d46)) (q (w 0x17741f8871b058a 0x78404d40898ba6 0x137c060862b05da 0x138427284b30c4e) (w 0x15fc2e883d90112 0x178c2ef83b1081e 0x1b422b40898bae 0x61c15581a90112))) (q (q (w 0x103c2ef85e3030a 0x149401685d90116 0x1b5c29d81890226 0x54c11581b300b6) (w 0x8ec2ae812302e6 0x178c2ef854b00aa 0xb600980510bca 0xb202dc2e506e9)) (q (w 0xb6028844d0012 0x4c01680090bd1 0xaac0c2805c805b 0xb40f481e50012) (w 0x4d40a5402d8026 0x88401a802880db 0x4c016823b044a 0xa6028844d00e2)))) (q (q (q (w 0x4e014801300fd 0x58a014c0bf0031 0x1ac402d402d83d2 0x1ec1d482690626) (w 0x119c09b814102ba 0x29c0c8823b02e6 0x66c088823b0032 0x15400984510492)) (q (w 0x1ac014403580c2 0xa601a805d006a 0xa4227805d00c1 0x152009c013004e) (w 0x63c023801500d6 0x1b2009c013004f 0x112c009402983d2 0xd402b867e806b))) (q (q (w 0x112023c013088e 0x4c02380350092 0x11e00f8100808b 0xc40c680090cd1) (w 0x12405880770216 0x19fc022802d0026 0x4c22380130896 0x924014808e8063)) (q (w 0x112401884470896 0x4a018c013008a 0x3aa009c03101ea 0x684015403182ca) (w 0x14604686da808b 0xc60c181590061 0x202002c0050ab1 0x2bc39040558146))))) (q (q (q (q (w 0x14fc025856680af 0x884093404b8232 0x1760d5836880b7 0x8ea030c1f50d59) (w 0xb2433c406b8392 0x38a036c28b0236 0x6c06c407182b2 0x1de0ce81748037)) (q (w 0x10fa03dc32f087d 0x1a03fc1e704a6 0xb2402e4007843a 0x2060dc86de80bb) (w 0x16d2044c1f102d5 0x74a046c0090002 0x61402f815f03ca 0x127a02fc13f0c32))) (q (q (w 0x57a047c0db01ba 0x24e0dc815902e6 0xce2fb86190065 0x57a02fc05f03ae) (w 0x3a04dc1e503d2 0x82c083808f0072 0x186401880930036 0x4e402f81c90396)) (q (w 0x742007c09b02ca 0x1b9a007c00f0066 0x4fc0c2815f042e 0x1d2007c035001e) (w 0x8d436440318362 0x1a40f3806f0c6e 0xa0c1e14033826a 0xd60dd843d026a)))) (q (q (q (w 0x17e32c83370671 0x1be421f830105e9 0x1ae003806a80df 0x1c60a9807104c9) (w 0x8c355803d0179 0x70c323810f0106 0x5c16c80690486 0x1d60e18000807b)) (q (w 0xa5c32a80210d15 0x8432a40838012 0x24323810f007e 0x88401b402180d2) (w 0xa4432380e50872 0x840c1804102d2 0x1a42ee8043030a 0x191a010c0090312))) (q (q (w 0x8201bc0690d66 0x179a010c0690d6a 0xe9c2ef83b100b6 0x19c16283f1075e) (w 0x43c1e984690046 0x20c1a181830972 0x1cc2eb80e50caa 0xdc32380cd007e)) (q (w 0x10c2f18021068e 0x177414280690316 0x5c01e80750012 0x840e181148043) (w 0x2400085988043 0x8601082330386 0x16640cf86910c6d 0x12015c02b0012)))))))) (q (q (q (q (q (q (w 0x38416b8579008a 0x242cc859701be 0xac2cb4005802e 0x8400b859f000a) (w 0x1b9c1018654800b 0x244004801d0072 0x7b40e9810f03da 0xe7c15e402b8026)) (q (w 0x3404081490a7a 0xfc32b8135025e 0x175432a805f01ae 0x199437380070ba6) (w 0x24048802b015a 0x4c0f684290dee 0x1e00386e6801b 0x23400f800d01f5))) (q (q (w 0x160108017000a 0xca006c0210119 0x10c05880970d4a 0x3400981ed0d02) (w 0x86002801700d2 0x34010804f0ba9 0x160048017000a 0x162c0ab80a90025)) (q (w 0x41400a82370032 0x85c10c821d000a 0x354059809e801b 0x2d42ca80fd016e) (w 0x51409f8451089e 0x86410b800d001e 0x41400a820d043a 0x8ec0e5813d000a)))) (q (q (q (w 0x714009400d8396 0x5e0358012801f 0x3600b800d001d 0x214329812f0dcd) (w 0x242ee85d3001e 0x414009800d0cfe 0x7b4018400f800a 0x5e33f8013002a)) (q (w 0x5c010c1850555 0x19fc004800f027e 0x30c0028105001a 0x12006c005020a) (w 0x1c009800f8132 0x4fc0104017801e 0x1e40ea81d3036e 0x5c33f801303da))) (q (q (w 0x41400a800d001e 0x48a002c009000a 0x6440c686e700ee 0x360e281ed0852) (w 0x2e2007c32f00c1 0xa0c14040158382 0x67408f8089038a 0x860f28194802f)) (q (w 0x752015c39f0501 0xc60f681c500d6 0x32019c05d0009 0xe54002400d800e) (w 0x4c0f68070806f 0x3c40164039826a 0xb600981ed077a 0x1bdc0ba809503a1))))) (q (q (q (q (w 0xf600981ed0852 0xaa016c02d0071 0x5401e402b84f6 0x3c00986e702e6) (w 0xf441b3400f8026 0x4a00ac01b075a 0x89c373401b800e 0x4c0168049007a)) (q (w 0x73418f402d8896 0x2d436b8025080a 0x27401681390266 0x2ea012c01303da) (w 0x7b421486d700ee 0x940a9802d0026 0x1c5411b8566804b 0x17bc00981ed004a))) (q (q (w 0xb40078019003e 0x4c0188100804b 0xb40078019003e 0x1f4015831e8073) (w 0x14401681cd0346 0x1624062801303da 0x7c0128039028e 0x3c00981ed0032)) (q (w 0x8c00a4025805a 0xc418485f3003a 0x7b40a280650d4a 0x5dc03f40158026) (w 0x7b40dd8029036e 0x7140128015005a 0x12ba00ec0130062 0x5c0f684290dee)))) (q (q (q (w 0x4c0128015003a 0x4b40c280fe8047 0x21400e80170046 0x4c0f681c503aa) (w 0xf200ec025002a 0x4fc0098017030a 0x5e0128015003a 0xb400b81b10169)) (q (w 0x4c00a81ed013a 0x27200ac025003a 0x74c0ea8645043e 0x7b400282af0162) (w 0x5e00a80030026 0xd200ec00f0201 0x21c18b83d90dca 0x11340b3826100de))) (q (q (w 0x142c14285e1056a 0x1304019806d0cee 0x175c08b8349097e 0x54005801303da) (w 0x178c007801f0032 0x14029802d0bd2 0x56c00485250aba 0x5c00282af003a)) (q (w 0x624005c013000e 0x7e0068012803b 0x7400f81910291 0x2e00a80030016) (w 0x1b340c081c10085 0xc21486f7013a 0x5c19a804a8007 0x34010803d00c2)))))) (q (q (q (q (q (w 0x1c37381730006 0x3c00981ed0016 0xf943734003802a 0x7b421486f70072) (w 0x62003c0030026 0xc0038145008e 0x9c00d800f005a 0x1e0e0807a8007)) (q (w 0x7ca005c0030185 0xc000400d8006 0x8841128010801f 0x123c03186548023) (w 0xc0b64013821a 0x3240ee802e802b 0x5e00485e70b6a 0x14941258321018d))) (q (q (w 0x28c02a820d037e 0xc00b823b0cae 0x1154005803b01ce 0x242f285e7081e) (w 0x48419086fe802f 0x178c292843f075e 0x62c0c481c10102 0x2400b823b0cae)) (q (w 0x2c01d80e7002a 0x5e228844d08aa 0xa2406b8057021d 0x11442a586c30026) (w 0xc0058009002e 0x76c11e4013802a 0x32c2c1851105da 0x17442bf840f0dc2)))) (q (q (q (w 0x5e00282cb0012 0x70400b807b0bcd 0x6a407c820d0d0a 0x62402185e30a4a) (w 0x35c2a5808b0316 0x61435a85dd0caa 0x11342f2810d019a 0x3c00485d90016)) (q (w 0x9bc22a80150026 0xec00540198016 0x5c06686ca8037 0x440d4854b0116) (w 0x61410685e30556 0x6c11d818b030e 0x179429285dd0bce 0x1640018289089a))) (q (q (w 0x3c00480190016 0x1c11d4011802a 0x61c0c282ab03e2 0x4c00785d90022) (w 0xd0a003c0150012 0x12cc21c808b0a0a 0xdc34d804d09c2 0x62415585250596)) (q (w 0x540058187030a 0x2400385e10516 0x2400a8131000a 0x1c942f4800b0076) (w 0xec00640058012 0x88c0c3829e800f 0x140c280030476 0x400180f3000e))))) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h88 h95 h96 h107 h109 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1863060 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1472 u61 61),(R u125 Z2944 125),(R Z4124 u109 109)⟩,⟨(R u65 Z437 65),(R u98 Z1838 98),Z3452,(R u65 Z437 65)⟩,⟨Z722,(R u98 Z2151 98),Z3863,Z722⟩,⟨(R u88 Z1161 88),Z2538,Z3986,(R u88 Z1161 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1538 96),Z3007,(R u65 Z128 65)⟩,⟨Z544,(R u98 Z1932 98),Z3641,Z544⟩,⟨Z792,Z2223,Z3900,Z792⟩,⟨Z1274,Z2636,(R Z4024 u109 109),Z1274⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1669 1) 34),(R Z3121 u123 123),(R u65 Z239 65)⟩,⟨Z607,(R (R Z2009 u111 111) u119 119),Z3759,Z607⟩,⟨Z952,(R (R Z2299 u47 47) u61 61),Z3933,Z952⟩,⟨(R u82 Z1332 82),Z2695,Z4042,(R u82 Z1332 82)⟩⟩,⟨⟨Z342,Z1746,Z3317,Z342⟩,⟨Z658,Z2055,Z3826,Z658⟩,⟨Z1032,(R Z2380 u109 109),Z3968,Z1032⟩,⟨Z1414,Z2767,Z4060,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u125 Z1492 125),(R u125 Z2957 125),Z4135⟩,⟨(R u65 Z449 65),Z1860,Z3491,(R u65 Z449 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2158 98),Z3873,(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u34 (R u18 Z2560 18) 34),Z4000,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨Z158,(R u96 Z1542 96),Z3071,Z158⟩,⟨(R u107 Z551 107),(R u98 Z1944 98),Z3680,(R u107 Z551 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2250 107),Z3906,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1288,(R Z2644 u123 123),Z4028,Z1288⟩⟩,⟨⟨Z263,(R u98 (R u65 Z1695 65) 98),(R u127 (R u125 Z3152 125) 127),Z263⟩,⟨(R Z616 u80 80),Z2020,Z3763,(R Z616 u80 80)⟩,⟨Z966,Z2332,Z3944,Z966⟩,⟨Z1370,Z2710,Z4046,Z1370⟩⟩,⟨⟨Z346,(R u107 Z1780 107),Z3335,Z346⟩,⟨Z674,Z2062,Z3830,Z674⟩,⟨Z1074,(R (R Z2459 u47 47) u64 64),Z3974,Z1074⟩,⟨(R u96 Z1425 96),Z2859,Z4064,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1508,Z2968,Z4139⟩,⟨Z472,Z1881,Z3517,Z472⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z2200 107),Z3877,(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R u98 (R u82 Z2587 82) 98),Z4012,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R u31 Z1569 31) 63),(R (R Z3093 u59 59) u64 64),(R u1 Z207 1)⟩,⟨(R u107 Z557 107),(R (R Z1979 u47 47) u55 55),Z3688,(R u107 Z557 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2256 107),Z3918,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1316 82),Z2652,Z4032,(R u82 Z1316 82)⟩⟩,⟨⟨Z307,(R u98 Z1731 98),(R u127 (R u125 Z3165 125) 127),Z307⟩,⟨Z625,Z2031,Z3774,Z625⟩,⟨(R u18 Z985 18),Z2345,Z3952,(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u125 Z2744 125),Z4051,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z354,(R u107 Z1792 107),Z3395,Z354⟩,⟨Z694,(R u107 Z2093 107),Z3835,Z694⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3978,(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u96 Z1433 96),(R (R (R Z2884 u24 24) u55 55) u64 64),Z4090,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1528 96),Z2990,Z4146⟩,⟨(R Z510 u66 66),(R Z1903 u109 109),Z3632,(R Z510 u66 66)⟩,⟨Z784,(R (R u107 Z2218 107) u111 111),Z3895,Z784⟩,⟨Z1262,(R (R Z2616 u55 55) u59 59),Z4018,Z1262⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u88 Z1643 88) 96),Z3117,(R u65 Z231 65)⟩,⟨Z587,Z1991,Z3738,Z587⟩,⟨(R u82 Z910 82),Z2266,Z3923,(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),Z2670,Z4037,(R u82 Z1325 82)⟩⟩,⟨⟨Z334,(R u98 Z1737 98),(R (R Z3199 u61 61) u64 64),Z334⟩,⟨Z647,Z2046,Z3801,Z647⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2369,Z3963,(R u88 (R u82 Z1007 82) 88)⟩,⟨Z1394,Z2753,Z4056,Z1394⟩⟩,⟨⟨(R u88 Z385 88),(R u98 Z1827 98),Z3433,(R u88 Z385 88)⟩,⟨(R Z718 u80 80),(R u34 Z2125 34),Z3859,(R Z718 u80 80)⟩,⟨Z1129,Z2499,Z3982,Z1129⟩,⟨Z1444,(R (R Z2933 u59 59) u61 61),Z4098,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1479,(R u125 Z2945 125),(R Z4126 u109 109)⟩,⟨(R u65 Z443 65),(R u98 Z1839 98),Z3458,(R u65 Z443 65)⟩,⟨(R Z723 u80 80),(R u98 Z2152 98),Z3864,(R Z723 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2539,Z3992,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1539 96),Z3015,(R u65 Z129 65)⟩,⟨(R u107 Z545 107),(R u98 Z1936 98),Z3644,(R u107 Z545 107)⟩,⟨Z795,Z2239,Z3901,Z795⟩,⟨Z1277,(R (R Z2641 u119 119) u123 123),Z4025,Z1277⟩⟩,⟨⟨Z249,(R u98 (R u65 Z1689 65) 98),(R (R Z3122 u123 123) u128 128),Z249⟩,⟨(R Z612 u80 80),(R (R Z2010 u111 111) u119 119),Z3760,(R Z612 u80 80)⟩,⟨Z960,(R (R Z2300 u47 47) u61 61),Z3940,Z960⟩,⟨Z1341,Z2696,Z4043,Z1341⟩⟩,⟨⟨Z343,Z1752,Z3318,Z343⟩,⟨(R Z666 u109 109),Z2057,Z3827,(R Z666 u109 109)⟩,⟨Z1044,Z2435,Z3969,Z1044⟩,⟨(R Z1416 u32 32),Z2768,Z4061,(R Z1416 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1494 u95 95),(R Z2962 u123 123),Z4136⟩,⟨(R u65 Z450 65),Z1866,Z3493,(R u65 Z450 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3874,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u34 (R u18 Z2561 18) 34),Z4006,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z159,Z1551,Z3085,Z159⟩,⟨(R u107 Z554 107),(R u98 Z1948 98),Z3682,(R u107 Z554 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2252 107),Z3909,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),Z4029,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1719 34),(R u127 (R u125 Z3154 125) 127),(R Z296 u66 66)⟩,⟨(R Z617 u80 80),Z2021,Z3764,(R Z617 u80 80)⟩,⟨Z967,Z2333,Z3945,Z967⟩,⟨Z1375,(R (R Z2721 u55 55) u61 61),Z4047,Z1375⟩⟩,⟨⟨Z348,(R u107 Z1789 107),Z3339,Z348⟩,⟨Z679,Z2064,Z3831,Z679⟩,⟨Z1076,(R (R Z2460 u47 47) u64 64),Z3975,Z1076⟩,⟨(R u96 Z1426 96),(R (R Z2880 u55 55) u64 64),Z4080,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1510,Z2969,Z4140⟩,⟨(R Z483 u2 2),Z1882,Z3582,(R Z483 u2 2)⟩,⟨Z778,(R u107 Z2205 107),Z3878,Z778⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2594,Z4014,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u63 (R u31 Z1571 31) 63),(R (R Z3094 u59 59) u64 64),(R u1 Z213 1)⟩,⟨(R u107 Z558 107),(R (R Z1982 u47 47) u55 55),Z3733,(R u107 Z558 107)⟩,⟨(R u82 Z906 82),(R u107 Z2257 107),Z3919,(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),Z2664,Z4033,(R u82 Z1319 82)⟩⟩,⟨⟨Z309,(R u98 Z1732 98),(R u125 (R Z3175 u109 109) 125),Z309⟩,⟨Z628,Z2039,Z3784,Z628⟩,⟨(R u88 (R u82 Z997 82) 88),Z2348,Z3960,(R u88 (R u82 Z997 82) 88)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2745,Z4052,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u24 24),Z1795,Z3397,(R Z377 u24 24)⟩,⟨Z695,(R u107 Z2106 107),Z3848,Z695⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3979,(R u88 (R u82 Z1113 82) 88)⟩,⟨(R u96 Z1437 96),(R u88 Z2904 88),Z4092,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1529 96),Z2992,Z4148⟩,⟨Z512,Z1905,Z3633,Z512⟩,⟨Z786,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3896,Z786⟩,⟨Z1264,(R (R Z2619 u55 55) u59 59),Z4020,Z1264⟩⟩,⟨⟨(R u65 Z232 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3118 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z588,(R (R Z2005 u111 111) u119 119),Z3741,Z588⟩,⟨(R u82 (R Z916 u66 66) 82),Z2275,Z3924,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1328 82),Z2678,Z4038,(R u82 Z1328 82)⟩⟩,⟨⟨Z335,(R u98 Z1739 98),(R (R Z3200 u61 61) u64 64),Z335⟩,⟨Z650,Z2051,Z3806,Z650⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2370,Z3964,(R u88 (R u82 Z1008 82) 88)⟩,⟨Z1403,Z2755,Z4057,Z1403⟩⟩,⟨⟨Z406,(R u98 Z1828 98),Z3436,Z406⟩,⟨(R Z719 u80 80),(R u34 Z2137 34),Z3860,(R Z719 u80 80)⟩,⟨(R u31 Z1140 31),Z2511,Z3983,(R u31 Z1140 31)⟩,⟨Z1447,(R (R Z2934 u59 59) u61 61),Z4100,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z1480 125),Z2948,(R Z4132 u109 109)⟩,⟨(R u65 Z446 65),Z1852,Z3488,(R u65 Z446 65)⟩,⟨Z724,(R u98 Z2154 98),Z3866,Z724⟩,⟨(R u96 (R u88 Z1210 88) 96),(R u34 (R u18 Z2551 18) 34),Z3994,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1540 96),Z3016,(R u65 Z130 65)⟩,⟨(R u107 Z548 107),(R u98 Z1942 98),Z3661,(R u107 Z548 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2242,Z3902,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1285,(R (R Z2642 u119 119) u123 123),Z4026,Z1285⟩⟩,⟨⟨Z261,(R u98 (R u65 Z1692 65) 98),(R Z3123 u128 128),Z261⟩,⟨(R Z613 u80 80),Z2011,Z3761,(R Z613 u80 80)⟩,⟨Z961,(R (R Z2302 u47 47) u61 61),Z3942,Z961⟩,⟨(R u31 Z1352 31),Z2699,Z4044,(R u31 Z1352 31)⟩⟩,⟨⟨Z344,(R Z1770 u43 43),Z3328,Z344⟩,⟨(R Z669 u109 109),Z2060,Z3828,(R Z669 u109 109)⟩,⟨Z1051,(R (R Z2456 u47 47) u64 64),(R Z3971 u109 109),Z1051⟩,⟨(R u96 Z1421 96),Z2776,Z4062,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,Z2965,Z4137⟩,⟨(R u65 Z452 65),Z1867,Z3495,(R u65 Z452 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3875,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R u98 (R u82 Z2577 82) 98),Z4008,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u63 (R u31 Z1566 31) 63),Z3086,(R Z190 u66 66)⟩,⟨Z555,(R u98 Z1949 98),Z3683,Z555⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2254 107),Z3911,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),Z4030,(R u18 Z1299 18)⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),(R u127 (R u125 Z3161 125) 127),Z300⟩,⟨Z618,Z2025,Z3765,Z618⟩,⟨Z970,Z2337,Z3948,Z970⟩,⟨Z1381,(R (R Z2722 u55 55) u61 61),Z4048,Z1381⟩⟩,⟨⟨Z349,(R u107 Z1790 107),Z3341,Z349⟩,⟨Z692,Z2070,Z3832,Z692⟩,⟨(R u18 Z1081 18),Z2472,Z3976,(R u18 Z1081 18)⟩,⟨(R u96 Z1427 96),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z4084 u109 109),(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨Z88,Z1520,Z2977,Z4142⟩,⟨Z491,Z1888,Z3596,Z491⟩,⟨Z781,(R u107 Z2211 107),Z3879,Z781⟩,⟨(R u88 Z1231 88),Z2604,Z4016,(R u88 Z1231 88)⟩⟩,⟨⟨(R u65 Z221 65),(R u63 (R u31 Z1572 31) 63),(R (R Z3096 u59 59) u64 64),(R u65 Z221 65)⟩,⟨Z559,(R (R Z1983 u47 47) u55 55),Z3735,Z559⟩,⟨(R u82 Z907 82),(R u107 Z2259 107),Z3921,(R u82 Z907 82)⟩,⟨(R u82 Z1322 82),Z2665,Z4034,(R u82 Z1322 82)⟩⟩,⟨⟨Z328,(R u98 Z1735 98),Z3177,Z328⟩,⟨Z645,Z2042,Z3786,Z645⟩,⟨(R u82 Z998 82),Z2367,Z3961,(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u125 Z2746 125),Z4053,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u24 24),(R u34 Z1802 34),Z3399,(R Z378 u24 24)⟩,⟨Z703,(R Z2115 u109 109),Z3854,Z703⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3980,(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u96 Z1438 96),(R (R Z2906 u119 119) u128 128),Z4094,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1530 96),Z2995,Z4150⟩,⟨Z539,(R u34 Z1911 34),Z3637,Z539⟩,⟨Z788,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3897,Z788⟩,⟨Z1265,Z2624,Z4021,Z1265⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z590,(R Z2006 u111 111),Z3756,Z590⟩,⟨Z917,Z2281,Z3927,Z917⟩,⟨(R u82 Z1329 82),Z2682,(R Z4040 u109 109),(R u82 Z1329 82)⟩⟩,⟨⟨Z340,(R u98 Z1742 98),(R (R Z3201 u61 61) u64 64),Z340⟩,⟨Z652,Z2052,Z3813,Z652⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2371,Z3965,(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1404,Z2756,Z4058,Z1404⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1836 98),Z3437,(R u1 Z415 1)⟩,⟨(R Z720 u80 80),(R u98 Z2145 98),Z3861,(R Z720 u80 80)⟩,⟨(R u88 Z1156 88),Z2512,Z3984,(R u88 Z1156 88)⟩,⟨(R u31 Z1448 31),(R (R Z2938 u59 59) u61 61),Z4102,(R u31 Z1448 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z1482 125),(R u125 Z2956 125),Z4134⟩,⟨(R u65 Z447 65),Z1854,Z3489,(R u65 Z447 65)⟩,⟨Z761,(R u98 Z2157 98),Z3868,Z761⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u34 (R u18 Z2557 18) 34),(R Z3998 u109 109),(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨Z146,(R u96 Z1541 96),Z3017,Z146⟩,⟨Z550,(R u98 Z1943 98),Z3675,Z550⟩,⟨(R u18 (R u1 Z840 1) 18),Z2243,Z3905,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1286,(R Z2643 u119 119),Z4027,Z1286⟩⟩,⟨⟨Z262,(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3151 125) 127),Z262⟩,⟨(R Z614 u80 80),Z2019,Z3762,(R Z614 u80 80)⟩,⟨Z963,Z2329,Z3943,Z963⟩,⟨Z1369,Z2700,Z4045,Z1369⟩⟩,⟨⟨Z345,(R u107 Z1777 107),Z3333,Z345⟩,⟨Z671,Z2061,Z3829,Z671⟩,⟨Z1065,(R (R Z2458 u47 47) u64 64),Z3972,Z1065⟩,⟨Z1424,Z2804,Z4063,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1506,Z2966,Z4138⟩,⟨Z460,Z1877,Z3496,Z460⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z2163 98),Z3876,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R u98 (R u82 Z2583 82) 98),Z4010,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1568 31) 63),(R (R Z3092 u59 59) u64 64),Z194⟩,⟨(R u107 Z556 107),Z1958,Z3684,(R u107 Z556 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2255 107),Z3914,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1302 18),Z2647,Z4031,(R u18 Z1302 18)⟩⟩,⟨⟨Z304,(R u98 Z1730 98),(R u127 (R u125 Z3163 125) 127),Z304⟩,⟨Z622,Z2028,Z3773,Z622⟩,⟨(R u18 Z972 18),Z2339,(R Z3951 u109 109),(R u18 Z972 18)⟩,⟨(R Z1388 u95 95),(R (R Z2724 u55 55) u61 61),Z4049,(R Z1388 u95 95)⟩⟩,⟨⟨Z353,Z1791,Z3392,Z353⟩,⟨Z693,Z2083,Z3833,Z693⟩,⟨(R u18 Z1083 18),(R (R Z2482 u111 111) u128 128),Z3977,(R u18 Z1083 18)⟩,⟨(R u96 Z1432 96),(R (R (R Z2883 u24 24) u55 55) u64 64),Z4086,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1527 96),Z2978,Z4144⟩,⟨(R Z509 u66 66),Z1894,Z3620,(R Z509 u66 66)⟩,⟨Z782,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3881,Z782⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),Z4017,Z1235⟩⟩,⟨⟨(R u65 Z225 65),(R u63 (R u31 Z1573 31) 63),Z3111,(R u65 Z225 65)⟩,⟨Z565,Z1985,Z3737,Z565⟩,⟨(R u82 Z909 82),Z2261,Z3922,(R u82 Z909 82)⟩,⟨(R u82 Z1323 82),Z2666,Z4036,(R u82 Z1323 82)⟩⟩,⟨⟨Z331,(R u98 Z1736 98),(R (R Z3198 u61 61) u64 64),Z331⟩,⟨Z646,Z2045,Z3800,Z646⟩,⟨(R u82 Z1000 82),Z2368,Z3962,(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2749 u119 119),(R Z4055 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z379 u24 24),(R u98 Z1826 98),Z3417,(R Z379 u24 24)⟩,⟨Z716,Z2117,Z3858,Z716⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2488,Z3981,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u96 Z1439 96),Z2922,Z4096,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1536,Z3004,Z4152⟩,⟨Z543,Z1929,Z3639,Z543⟩,⟨Z790,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3899,Z790⟩,⟨Z1273,Z2630,Z4022,Z1273⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z601,(R (R Z2008 u111 111) u119 119),Z3758,Z601⟩,⟨Z948,(R (R Z2297 u47 47) u61 61),Z3931,Z948⟩,⟨(R u82 Z1331 82),Z2691,Z4041,(R u82 Z1331 82)⟩⟩,⟨⟨Z341,(R u98 (R Z1745 u66 66) 98),(R Z3229 u128 128),Z341⟩,⟨Z656,Z2054,Z3823,Z656⟩,⟨(R u82 Z1011 82),(R Z2376 u109 109),Z3967,(R u82 Z1011 82)⟩,⟨Z1410,Z2757,Z4059,Z1410⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1837 98),Z3439,(R u65 Z434 65)⟩,⟨(R Z721 u80 80),(R u98 Z2148 98),Z3862,(R Z721 u80 80)⟩,⟨(R u88 Z1158 88),Z2537,Z3985,(R u88 Z1158 88)⟩,⟨(R u31 Z1461 31),(R u125 Z2943 125),Z4110,(R u31 Z1461 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

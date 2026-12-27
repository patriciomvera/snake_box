import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133053390143546) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 1712209) (lf 3293443)) (node (lf 87420906365063) (lf 132504104607913) (lf 1126020867820175514) (lf 3293509)) (node (lf 32437673631771) (lf 1116998273120665752) (lf 130857454583974) (lf 3506557)) (node (lf 12953297041) (lf 581699) (lf 1099011914909499570) (lf 10604068894))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 1080978823225868432) (lf 3424537)) (node (lf 1812111379) (lf 133603213598867) (lf 123709890977997) (lf 3359067)) (node (lf 120407060603027) (lf 35738222026805) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 1466531) (lf 1876173) (lf 991347) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866342) (lf 5973385299) (lf 3326245)) (node (lf 14161436819) (lf 12685090997) (lf 8265136760400524181660) (lf 3342691)) (node (lf 1286173) (lf 106115557187757) (lf 1080994217999302828) (lf 15369175064)) (node (lf 1368103) (lf 1663051) (lf 16712106168) (lf 13087653934))) (node (node (node (lf 112710479126669) (lf 16643981413) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 66526963769429) (lf 3391803)) (node (lf 10268893331) (lf 35737953558569) (lf 860261) (lf 3457393)) (node (lf 10671546511) (lf 9298023808194401697948) (lf 1990771) (lf 131951865233436)) (node (lf 15637749927) (lf 7315628109) (lf 139104664527037) (lf 827446)))) (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (lf 783720904639398026) (lf 6510223377) (lf 3514795)) (node (lf 711647915559436422) (lf 8855234388183685070992) (lf 53332555817037) (lf 3342663)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 13282196222757233557544) (lf 85771570872336)) (node (lf 15100747921) (lf 1630403) (lf 68727597867061) (lf 138549069316126))) (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 63228026200147) (lf 3522845)) (node (lf 3422773267) (lf 3825639475) (lf 121510733455517) (lf 3539291)) (node (lf 102815008776339) (lf 33539064504349) (lf 68727060930667) (lf 85772107743256)) (node (lf 368681) (lf 1646791) (lf 2039929) (lf 16107044899))) (node (node (node (lf 9597722763) (lf 15369764960) (lf 9597722763) (lf 9597722763)) (lf 1071952929991475342) (lf 5973385237) (lf 3309867)) (node (lf 10182981059645553156114) (lf 16443154581) (lf 9298167940976408625308) (lf 3342697)) (node (lf 51131384569869) (lf 139100906021045) (lf 1958063) (lf 136349643374616)) (node (lf 11745435815) (lf 6107521035) (lf 16980599027) (lf 15369355310))) (node (node (node (lf 1171471) (lf 16107044970) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 66526963769369) (lf 3350935)) (node (lf 10671546503) (lf 35737953542169) (lf 1908965) (lf 3277173)) (node (lf 10671595665) (lf 35738222010417) (lf 64329148424243) (lf 10603487262)) (node (lf 15637881001) (lf 13758980237) (lf 1139548161054703804) (lf 16241279030)))) (node (node (node (node (lf 1335435) (lf 12885770304) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 132506252353741) (lf 3326217)) (node (lf 1187857) (lf 1466419) (lf 51133398229021) (lf 3457359)) (node (lf 50029859659787) (lf 102816351084699) (lf 16712016073) (lf 9664118800)) (node (lf 1008893188419813520) (lf 696393) (lf 136905641320629) (lf 1335350))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 16309199059) (lf 3473695)) (node (lf 10134659219) (lf 3825639445) (lf 139103322218709) (lf 3473761)) (node (lf 120409073901723) (lf 68723839311925) (lf 68727060930637) (lf 95667712540696)) (node (lf 1482915) (lf 7047028807) (lf 8121032793) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 62125695688745) (lf 14832803989) (lf 3457327)) (node (lf 954862087519248530) (lf 3825655831) (lf 193520556802128) (lf 3506539)) (node (lf 14832607389) (lf 106115557138589) (lf 1657386792527921200) (lf 95667980976156)) (node (lf 3288670247) (lf 112163810721930) (lf 16846315707) (lf 136351119769646))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 1558296054712647754) (lf 3473729)) (node (lf 10330428896601853558792) (lf 136902151184565) (lf 15638225095) (lf 3342711)) (node (lf 12953313433) (lf 175926223011888) (lf 138005152948435) (lf 102265185058846)) (node (lf 58827026571307) (lf 14832738445) (lf 2056431) (lf 12482797626)))) (node (node (node (node (lf 873787397950750854) (lf 138551351017536) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315267629) (lf 123709085524113) (lf 3522833)) (node (lf 14026940559) (lf 63225878437907) (lf 68725987057741) (lf 3277139)) (node (lf 87421711769739) (lf 1126003273486450842) (lf 9150666052578913616040) (lf 13087408144)) (node (lf 417827) (lf 1679561) (lf 139104933028021) (lf 12886237248))) (node (node (node (lf 9740205152083120300038) (lf 123159932829786) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1360113478899384334) (lf 14698569875) (lf 3195173)) (node (lf 12013723795) (lf 93091568025198314593337364) (lf 139103322218653) (lf 3162467)) (node (lf 8043492070650799079562) (lf 68723570810909) (lf 139104396091565) (lf 13087473688)) (node (lf 1482925) (lf 5973286921) (lf 66527500640313) (lf 11677384750))) (node (node (node (lf 1155085) (lf 16107044965) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 1720518) (lf 3473717)) (node (lf 30238650343447) (lf 3691307031) (lf 1859683) (lf 3285391)) (node (lf 157232243359758) (lf 139101174472861) (lf 1085498367919587504) (lf 13087506460)) (node (lf 7046832169) (lf 6241755211) (lf 1711436585663037532) (lf 548918))) (node (node (node (lf 2080497671) (lf 138554706460786) (lf 2080497671) (lf 2080497671)) (lf 106114751766673) (lf 121510733439131) (lf 3178821)) (node (lf 828746454143238280) (lf 136901614182553) (lf 15235342503) (lf 3375485)) (node (lf 15101075615) (lf 12953559217) (lf 133605898215603) (lf 119857371365406)) (node (lf 58827026554891) (lf 183623811153990) (lf 3195139) (lf 12483076154))))) (node (node (node (node (node (lf 286727) (lf 136351925076026) (lf 286727) (lf 286727)) (lf 102815948431499) (lf 6510223437) (lf 3326211)) (node (lf 96217938927759) (lf 132503030800529) (lf 1126020317460381850) (lf 3342661)) (node (lf 50029859676187) (lf 1531963) (lf 130857051930790) (lf 3539325)) (node (lf 15100780689) (lf 614467) (lf 1126033512673722546) (lf 131951999451166))) (node (node (node (lf 4764852231) (lf 1876163) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 1080987069898653840) (lf 3522841)) (node (lf 1812127763) (lf 837768498751226002) (lf 139103322218715) (lf 3391835)) (node (lf 102814874558603) (lf 35738222026797) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 1859747) (lf 1026937276964864194) (lf 991287) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 8781442908838841073806) (lf 7852433491) (lf 3162407)) (node (lf 1220629) (lf 12416622741) (lf 9298167940976811344028) (lf 3178857)) (node (lf 33537051025421) (lf 106115557187741) (lf 1135037413527748780) (lf 10201415704)) (node (lf 30239724216359) (lf 6107537483) (lf 136905574121656) (lf 119858445107246))) (node (node (node (lf 112711552868493) (lf 16644874360) (lf 112711552868493) (lf 112711552868493)) (lf 62125695639569) (lf 53332287332377) (lf 3506491)) (node (lf 10671562903) (lf 35737953558553) (lf 893029) (lf 3482023)) (node (lf 87421577519247) (lf 9298023808194401632412) (lf 7852679267) (lf 133051376877596)) (node (lf 12416589993) (lf 14027432139) (lf 139104664395965) (lf 1876022)))) (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 837764100167843978) (lf 7583965201) (lf 3547567)) (node (lf 783705509597364358) (lf 8855301943827497320592) (lf 68725987057755) (lf 3162443)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 16712081641) (lf 86871082516496)) (node (lf 15101075609) (lf 1663171) (lf 112434528969722038816768052) (lf 11677319203))) (node (node (node (lf 79187223900077411688054791) (lf 16107724912) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906349229) (lf 63228026183699) (lf 3359007)) (node (lf 5570256915) (lf 4094074931) (lf 139103053766861) (lf 3318163)) (node (lf 120407194820755) (lf 68723570860085) (lf 62129722712141) (lf 86871619387416)) (node (lf 10773348927599370633250) (lf 1630343) (lf 8121131113) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 15033253984) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 14832804051) (lf 3326251)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 1843297) (lf 3359083)) (node (lf 10478164998020038606868) (lf 103916399599773) (lf 1974385) (lf 138548666662936)) (node (lf 11745419399) (lf 99740291233316286277107722) (lf 16980599003) (lf 11677810734))) (node (node (node (lf 1140973579) (lf 16241279082) (lf 1140973579) (lf 1140973579)) (lf 132503030849709) (lf 12691900403601361141784) (lf 3375425)) (node (lf 711652314142883974) (lf 35737953443865) (lf 1941733) (lf 3309941)) (node (lf 12953313437) (lf 1441187618913452080) (lf 7718330419) (lf 10940039198)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 1139548161054572732) (lf 16643981366)))) (node (node (node (node (lf 1597579) (lf 131954281152576) (lf 1597579) (lf 1597579)) (lf 7315234859) (lf 123709085556881) (lf 3375377)) (node (lf 44533509398541) (lf 32439284441139) (lf 68725718605853) (lf 3490127)) (node (lf 50031738740763) (lf 138001260044443) (lf 16712016041) (lf 102264245534736)) (node (lf 1008911880117485712) (lf 11953940565911115726914) (lf 139104664576213) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 16644595832) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 14295916691) (lf 3490079)) (node (lf 10403094675) (lf 7852204085) (lf 123709890928797) (lf 3490145)) (node (lf 120409073868947) (lf 35738221912093) (lf 110016824868412175078228012) (lf 10200989720)) (node (lf 1417385) (lf 5973352521) (lf 8121032761) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 35737416622097) (lf 16443416725) (lf 3506479)) (node (lf 1237015) (lf 30239992635415) (lf 193520556769360) (lf 3539307)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 1657386792527724592) (lf 10469425180)) (node (lf 3825541159) (lf 119860392116362) (lf 16846119099) (lf 138550143057966))) (node (node (node (lf 2080514063) (lf 136355548954736) (lf 2080514063) (lf 2080514063)) (lf 106114751783057) (lf 1558296054712647706) (lf 3506497)) (node (lf 10330573028832560988180) (lf 136901614280857) (lf 16040927431) (lf 3449251)) (node (lf 15100797081) (lf 175926222979120) (lf 134706483716307) (lf 105563719991326)) (node (lf 58827831877675) (lf 15906480269) (lf 2048238) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 14630469699) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 132505178546321) (lf 3424531)) (node (lf 7674638247921714299016) (lf 92487031301390908245950482) (lf 53332555702301) (lf 3293523)) (node (lf 102815008792731) (lf 1126003273486385306) (lf 59930565173291) (lf 119856431841296)) (node (lf 811043) (lf 1745097) (lf 136905641074869) (lf 548899))) (node (node (node (lf 900803498022609030) (lf 14630559834) (lf 900803498022609030) (lf 900803498022609030)) (lf 1360112928808026126) (lf 16309182611) (lf 3227941)) (node (lf 14161207443) (lf 12416622771) (lf 139103053717661) (lf 3195235)) (node (lf 8043618172539944263826) (lf 68723570745373) (lf 132507057627309) (lf 119856968712216)) (node (lf 1876141) (lf 14027399367) (lf 136905641238713) (lf 102266258800686))) (node (node (node (lf 42333143965709) (lf 16108003440) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 1720470) (lf 3359031)) (node (lf 30238650327059) (lf 11437233557518980268054) (lf 13060808269526108487714) (lf 3375473)) (node (lf 157232243326990) (lf 139100905971869) (lf 1085498367919390896) (lf 119857237147676)) (node (lf 7046897705) (lf 7315497035) (lf 1711436585663037500) (lf 1597494))) (node (node (node (lf 3154370575) (lf 138555109113976) (lf 3154370575) (lf 3154370575)) (lf 132504104607917) (lf 1126020867820241098) (lf 3195205)) (node (lf 1269787) (lf 864792845361676440) (lf 130857454813382) (lf 3391869)) (node (lf 10537345169) (lf 12953526449) (lf 1126034063570518226) (lf 123155906297886)) (node (lf 58827831861259) (lf 183623811153934) (lf 3219847) (lf 15369453626))))) (node (node (node (node (node (lf 548871) (lf 138550948364346) (lf 548871) (lf 548871)) (lf 102816082649227) (lf 6510223433) (lf 3350935)) (node (lf 96217938911371) (lf 132504104607889) (lf 1810525) (lf 3162439)) (node (lf 50029725442067) (lf 33539064422427) (lf 1908841) (lf 3383707)) (node (lf 15101075613) (lf 680003) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 2617434119) (lf 868419) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1080987069898621072) (lf 3244315)) (node (lf 3422740499) (lf 1089970077883973778) (lf 123709890977949) (lf 3473755)) (node (lf 120407060603019) (lf 35738222026781) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 368675) (lf 1630279) (lf 942135) (lf 1876131))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 1071953480082866318) (lf 6241853525) (lf 3211559)) (node (lf 15944596496403) (lf 16443187381) (lf 9298167940976811278492) (lf 3211625)) (node (lf 51129237069837) (lf 139101174472891) (lf 1974511) (lf 131951596797976)) (node (lf 30239724199943) (lf 7181279307) (lf 16712007864) (lf 123156980039726))) (node (node (node (lf 112711552966797) (lf 16912449637) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 66526963769417) (lf 3522875)) (node (lf 10268893319) (lf 66524816023607) (lf 958565) (lf 3506545)) (node (lf 87421510402190) (lf 9298023808193998979228) (lf 7852679251) (lf 136349911810076)) (node (lf 15637815465) (lf 14832738507) (lf 139104127525053) (lf 868406)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 62128917192777) (lf 3383707)) (node (lf 783713206245908618) (lf 8855301943827497287824) (lf 53332555816989) (lf 3359055)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 16175145161) (lf 10939924496)) (node (lf 15101075601) (lf 1728707) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 12470512450370236071954) (lf 3408159)) (node (lf 5570453523) (lf 3557187605) (lf 121510733389981) (lf 3375457)) (node (lf 102815008776331) (lf 68723570860077) (lf 68726792478797) (lf 10200834072)) (node (lf 1384611) (lf 5436416071) (lf 8121131097) (lf 16241279011))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 35737416622125) (lf 16443416787) (lf 3359023)) (node (lf 954848893111279762) (lf 3825655859) (lf 1585320401323098192) (lf 3391851)) (node (lf 10478164998020038606860) (lf 139100906021037) (lf 62129722499121) (lf 86871887822876)) (node (lf 783718705347707014) (lf 120410282221707) (lf 16980598971) (lf 131953073193006))) (node (node (node (lf 17043571204103) (lf 16643981418) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 1794139) (lf 3408193)) (node (lf 1253401) (lf 66524816023577) (lf 2007269) (lf 3211639)) (node (lf 15100797085) (lf 1441187618913452080) (lf 7718199347) (lf 95668115193886)) (node (lf 1400875) (lf 15906513101) (lf 1139548160517701820) (lf 16912449590)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 132505178579089) (lf 3457297)) (node (lf 10035389090457605750796) (lf 63225878454323) (lf 68725987057749) (lf 3539279)) (node (lf 85231410240267290920763402) (lf 846779546229620890) (lf 136905372803273) (lf 105562780467216)) (node (lf 319523) (lf 1646787) (lf 139104664576181) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 133605361361107) (lf 3522847)) (node (lf 12013707411) (lf 4094074901) (lf 139103322218701) (lf 3514795)) (node (lf 120409073868939) (lf 68723839311917) (lf 110016824881924623227781164) (lf 102264782405656)) (node (lf 1482921) (lf 7047094345) (lf 8120901689) (lf 16912449571))) (node (node (node (lf 13624500363) (lf 868453) (lf 13624500363) (lf 13624500363)) (lf 62126769446959) (lf 1098999269653364884) (lf 3522863)) (node (lf 17044108140563) (lf 3691405351) (lf 15101305041) (lf 3244397)) (node (lf 1302559) (lf 106115557073053) (lf 1657386792259289136) (lf 102265050841116)) (node (lf 7046766631) (lf 1679437) (lf 1135045111048782010) (lf 12482723894))) (node (node (node (lf 3154255887) (lf 138554572243056) (lf 3154255887) (lf 3154255887)) (lf 132504104607919) (lf 1558296054712582170) (lf 3522881)) (node (lf 12416393367) (lf 136902151184553) (lf 15637995687) (lf 3187075)) (node (lf 12953313425) (lf 1441187618913452080) (lf 134706483585203) (lf 10603749406)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 3162371) (lf 119859250413626)))) (node (node (node (node (lf 4764803079) (lf 14631329882) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 132506252353681) (lf 3326229)) (node (lf 1204243) (lf 102816485367955) (lf 68725987057693) (lf 3342675)) (node (lf 120407194837147) (lf 1126002723126591642) (lf 59930564976683) (lf 123154966773776)) (node (lf 1368227) (lf 1876169) (lf 9298262528114529304756) (lf 1597603))) (node (node (node (lf 900812294115631238) (lf 15369715802) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 133605361344659) (lf 3260709)) (node (lf 12013756563) (lf 12685058227) (lf 139103053652125) (lf 3260771)) (node (lf 8043618172539944263818) (lf 95509714816837451367415836) (lf 139104127393965) (lf 123155503644696)) (node (lf 1876149) (lf 15638012103) (lf 16712106216) (lf 105564793733166))) (node (node (node (lf 95118293049483) (lf 16241279077) (lf 95118293049483) (lf 95118293049483)) (lf 62125695672337) (lf 1622166) (lf 3211577)) (node (lf 30238650327047) (lf 1515577) (lf 1089996469384528034) (lf 3408241)) (node (lf 10671579287) (lf 139100905906333) (lf 1085498367650955440) (lf 123155772080156)) (node (lf 11879653543) (lf 7315529805) (lf 1711436585662906428) (lf 14630469686))) (node (node (lf 87420906365067) (lf 132503030833297) (lf 990912328639266970) (lf 3227973)) (node (lf 17044376608787) (lf 1116998273120764056) (lf 130857454813350) (lf 3416479)) (node (lf 12953297049) (lf 106115490054320) (lf 1126034063570518194) (lf 10604027934)) (node (lf 90067113590792198824411146) (lf 183623811121166) (lf 3227907) (lf 12483117114))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837765199746654370) (lf 7584096337) (lf 3482023)) (node (lf 96217938911367) (lf 7084346957107568115856) (lf 53332555817045) (lf 3211591)) (node (lf 50029725442059) (lf 1414163272303001642) (lf 66528037642281) (lf 83572547584016)) (node (lf 12953264273) (lf 811075) (lf 68727597867123) (lf 136350046027806))) (node (node (node (lf 4764917767) (lf 1597546) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 1728595) (lf 3391773)) (node (lf 5570224147) (lf 1482805) (lf 139103053766869) (lf 3490139)) (node (lf 120409073885339) (lf 68723839311931) (lf 1941613) (lf 138548129792016)) (node (lf 434211) (lf 1468213065706651654) (lf 205616728391734) (lf 1335402))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 1071953480082833550) (lf 7852466261) (lf 3326247)) (node (lf 29138736029715) (lf 16443220149) (lf 9298154428528259072156) (lf 3309929)) (node (lf 51131384569883) (lf 103916399665309) (lf 16175194287) (lf 133051108442136)) (node (lf 10846928731713944436742) (lf 7181393995) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 918828892453732493) (lf 16913309820) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783085) (lf 53332287234073) (lf 3326269)) (node (lf 10671546515) (lf 66524279136281) (lf 1876195) (lf 3539313)) (node (lf 10671595673) (lf 1581121) (lf 7852679219) (lf 138548935098396)) (node (lf 12416524425) (lf 15906480331) (lf 1139548161054703836) (lf 16107044918)))) (node (node (node (node (lf 1204363) (lf 15369502784) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 62128917192721) (lf 3424519)) (node (lf 783713206245908614) (lf 8855301943827363070096) (lf 51133398294557) (lf 3408207)) (node (lf 32437673615371) (lf 138001394393259) (lf 16175145129) (lf 95667175669776)) (node (lf 864778000343957648) (lf 1859779) (lf 136905641320661) (lf 442403))) (node (node (node (lf 11208351879) (lf 16241942642) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 14698586323) (lf 3440927)) (node (lf 82814444134824463330082835) (lf 4094107701) (lf 139103053766813) (lf 3408225)) (node (lf 120407194820747) (lf 68723570860061) (lf 68726792478765) (lf 10939990040)) (node (lf 1417379) (lf 5973286983) (lf 8121131065) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 35737416622121) (lf 16443482325) (lf 3408175)) (node (lf 954862087250813074) (lf 3825655847) (lf 193520556802136) (lf 3457387)) (node (lf 14832345243) (lf 139100906021021) (lf 1657386792527921232) (lf 10940022812)) (node (lf 1384489) (lf 119860459299010) (lf 16846315739) (lf 133052584837166))) (node (node (node (lf 1140973575) (lf 16912449642) (lf 1140973575) (lf 1140973575)) (lf 97318524493969) (lf 51133398212635) (lf 3440961)) (node (lf 48932092846103) (lf 94300641405253634983526424) (lf 16040927459) (lf 3252619)) (node (lf 10671562897) (lf 175926223011896) (lf 138005152948451) (lf 10603642910)) (node (lf 32438747504683) (lf 15906611405) (lf 1139544861982818492) (lf 105565599039546)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 3288702989) (lf 132506252353737) (lf 3490065)) (node (lf 11879456911) (lf 32439284424723) (lf 53332555767837) (lf 3162451)) (node (lf 87421711769747) (lf 1126003273486450858) (lf 136905372803241) (lf 9664225296)) (node (lf 352291) (lf 1745091) (lf 139104933028053) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417102) (lf 16309248211) (lf 3178789)) (node (lf 10403111059) (lf 7852236853) (lf 123709890863261) (lf 3539297)) (node (lf 6862900449933387776138) (lf 68723839311901) (lf 139104396091597) (lf 105563317338136)) (node (lf 1876137) (lf 7047159881) (lf 66528306077785) (lf 16912769148))) (node (node (node (lf 7453250302387237781643) (lf 1876074) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688721) (lf 14161600663) (lf 3162419)) (node (lf 17044108140551) (lf 3691405335) (lf 15101296848) (lf 3260781)) (node (lf 157232243359766) (lf 139101174472877) (lf 1085498367919587536) (lf 105563585773596)) (node (lf 3825606697) (lf 5436448843) (lf 2072701) (lf 12885426230))) (node (node (node (lf 2080497675) (lf 136355683172466) (lf 2080497675) (lf 2080497675)) (lf 132503030849681) (lf 1558295504352788506) (lf 3547567)) (node (lf 12416393365) (lf 136902151184537) (lf 16040878279) (lf 3219847)) (node (lf 15100797073) (lf 12953559225) (lf 138005018599635) (lf 13087522846)) (node (lf 58827831894059) (lf 5436432399) (lf 3187075) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 1008921229187940496) (lf 3211543)) (node (lf 1543675923) (lf 133603213615283) (lf 123709890978005) (lf 3211609)) (node (lf 102814874558611) (lf 1548349) (lf 1630362445917470794) (lf 9664544784)) (node (lf 1400995) (lf 1745101) (lf 9298276040562678857908) (lf 14630469667))) (node (node (node (lf 1138699) (lf 14630600794) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 8929206032956583854226) (lf 3309861)) (node (lf 14161240211) (lf 16443154611) (lf 9298167940976811344076) (lf 3309923)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 1135039063399366828) (lf 10201374744)) (node (lf 1026919682631073954) (lf 15638077641) (lf 136905574121656) (lf 11677491246))) (node (node (node (lf 112710479093899) (lf 16242221170) (lf 112710479093899) (lf 112710479093899)) (lf 35737416572945) (lf 14094483606) (lf 3359035)) (node (lf 10256632912558071889926) (lf 35737953558581) (lf 827491) (lf 3441009)) (node (lf 10671579279) (lf 7084401006900703232156) (lf 1085497268139327664) (lf 10469851164)) (node (lf 12416524455) (lf 5436448781) (lf 1711436585126035516) (lf 15033172022))) (node (node (lf 96216999387275) (lf 106114751733905) (lf 1126020867820241050) (lf 3260741)) (node (lf 17044376608779) (lf 1116994424494424216) (lf 127558517047462) (lf 3473789)) (node (lf 15100780697) (lf 1597507) (lf 1126034063570387122) (lf 15369224222)) (node (lf 102816082665643) (lf 183623408467982) (lf 3260675) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1243ec43708b1 0x1ef243fc71d04ae 0x1c52440c25704ca 0x220e440870f04aa) (w 0x1162442c40707f1 0x1c411b4887874a 0x222e382862a9113 0x223e0ab888d8cd6)) (q (w 0xdc2448c7050cd5 0x44c0ab4893911a 0x19d63058674912b 0x18cc1b986090ce5) (w 0x226608987f6912f 0x1ab244dc7050c99 0x227e0ad889d9116 0x1c2a32fc7050cbd))) (q (q (w 0x18fa450c783081e 0x228e0d586810d56 0x224432648a58726 0x14660f085188c9b) (w 0x1b6a453c43708f5 0x2f42c148a98e0a 0x22b630586349157 0x18ec36ac6ef0da9)) (q (w 0x1b5433e463b8a66 0x185a299c3930a66 0x7b418d46178d6a 0x1b5644d86da8cfb) (w 0x1d82457c25506e5 0x18c2458c841091a 0x1d82459c6510dc6 0x103c26948b5864a)))) (q (q (q (w 0x22e6072845c916f 0x8da45dc11302b1 0x16e42aa48bd83ee 0x1ab436d837309a6) (w 0xa8400c45b98cd6 0x1bd432b48bf8342 0x6ac14d86370caf 0x230e193836c9183)) (q (w 0x1562462c2c50b3d 0x231e2f8855d07da 0x56a464c8b302b1 0xaec15148cb81b2) (w 0x88411185e8919b 0x234632f866a919f 0x234e193836f060e 0x17ca46ac58d0afd))) (q (q (w 0x22340ad48d78b96 0x1bf435748d986e2 0x237626888db8df6 0x11ae2fd869f08d5) (w 0x1aca2fdc60d0df1 0x237e339869f8d6a 0x238e1b888e189a2 0x1a4a348c6e30d21)) (q (w 0x239632986938d6a 0x19b2473c89d09a1 0xdc4474c6fb0dfa 0x484092801891d7) (w 0x23be38286a091db 0x182433148f18d5a 0x23d637e866091e7 0x23cc35348f78c5a))))) (q (q (q (q (w 0x1e5447687f491e7 0x1e8400c48ed8fe6 0x47c09187a1903a 0x1be240ec8ed024e) (w 0x20dc00c48ed91de 0x1e6400c47b78f6e 0x208400c47999012 0x1e5400c47a38f46)) (q (w 0x12c41d147958fe6 0x181c3284821896a 0x20de33882390ca3 0x13ac276835f0bd1) (w 0x4ea47cc1bb037a 0x4da09dc13d001e 0x6209ec013002e 0xe3423d47a58f4a))) (q (q (w 0x1c1432d48fb8716 0x23f614883088cb7 0x62315c8a90c55 0x19523c8c7db0f22) (w 0x80412246558c16 0x24062a485f291ff 0x1bea481c4ab0745 0x182431946fb8dfa)) (q (w 0x18ce0f081be8c13 0x17a2482c6790725 0x1e1a483c4eb09da 0x1902484c76f0b46) (w 0x228a302c1ab0c0a 0x17ca158c3930562 0x17342f946418ba6 0x242e2c685c09147)))) (q (q (q (w 0xd041be821f062d 0x13b42c88632921b 0x18ce0ce85c10b8a 0x1e82487c3450631) (w 0x2446098812d0252 0x4b4489c08502c9 0xe241c6845e922b 0x24662d18816922f)) (q (w 0x168c428491b8fae 0x9d41be491d8fbe 0x18ee31d81aa923f 0x1a32490c58d0af9) (w 0x20dc1b845fb8bf6 0x248e382868c906f 0x249e1fe89258d5a 0x16f2494c6fd0d45))) (q (q (w 0x1a44318492b8b1a 0x19ea497c3fd125b 0x15a235c39308d6 0x24c61f284a10276) (w 0x24ce19383250ecd 0x24d63b183251001 0x24de3a883370fa5 0x6249cc89702b5)) (q (w 0x15ea3c6c78d0f82 0x91249dc4e709da 0x22cc0ad493d840a 0xd740a9493f8472) (w 0x13b42df4941897a 0x181c370494389d2 0x214c2498838928b 0x1c1436549478eba)))))) (q (q (q (q (q (w 0xcbc0fb830a8d97 0xc040da82fc8e0b 0x6cc0dc82fe85fb 0xc06129837285ff) (w 0x150a4a4c5270ab1 0x7a42ae855907da 0x23a41b7494b836e 0x13ac2a1494d8bba)) (q (w 0x25464688308929f 0x1bd42fa495386de 0x6ac003863712ab 0x25660f881f912af) (w 0x156a4adc31f0631 0x7dc11d495d8496 0x8dc326837092bf 0x17dc2fa800692c3))) (q (q (w 0x17de37d86dc8beb 0x193a4b1c21f0415 0x1d22330c6610dfa 0xc2a4b2c2e305ca) (w 0x25a61b7896791a2 0x25ae40181f70fa1 0x19f24b6c13108fd 0x182c332467d863e)) (q (w 0x199629385de8c17 0x1be24b7c32f0eb5 0x12742ec49718cbe 0x1a36454868c92e7) (w 0x922303c6070ce1 0x181c37048a983da 0x1b8625389028c0f 0x912481c6e30d9d)))) (q (q (q (w 0x7dc291497583ba 0x1b3637e86cc92ef 0x120a36ac6d5046d 0x1a5a4bcc38b071a) (w 0x1a2a34bc6790dea 0x94c390468b8dea 0x8c412a897b8f9a 0x25ee441897a92fb)) (q (w 0x205a4bfc5290bbd 0x10dc24142e785ce 0x14a42a949818b9e 0x261625083a29307) (w 0x11724c3c32f0ead 0x262e0198989806e 0x25724c6c1b9051d 0xb142ce495d8a4e))) (q (q (w 0x26124c7c5bd0b8a 0x6cc1454985893e 0x16142de428b851a 0x14142e2428d8a0a) (w 0xaec17d499185ba 0x78c0f285c49327 0x91c1248201051e 0x1ce43978018932b)) (q (w 0x183437c85de8e5f 0x1c4aa86788c1b 0xa5c4ab46798726 0xb1c2cf42978526) (w 0x6b400c42c78bc6 0x178e20b83a2835b 0x25562de84ed131d 0x265e2f883410635))))) (q (q (q (q (w 0x130e261839f0989 0x116a262c6b50dc9 0x113c2bd46e5886e 0x16f40f485c09333) (w 0x266e038871083d3 0x133a4cec2730489 0x11fa4cfc157113a 0x18b24d0c48307ca)) (q (w 0x23dc0ac49a38dfa 0x19e24d2c3270612 0x14021e4c3c30792 0xf4233cc3bf0776) (w 0x269e23f847b00a6 0x10824d4c33706dd 0xe7c1cd84d70306 0x150e1f785429357))) (q (q (w 0x1836238860d0d41 0x147a4d6c2810ab1 0x142c2ae49af8a52 0x1a8e4d186a29363) (w 0x268e0898475112a 0x11d22f1c4110bc5 0x150a4d9c3c70206 0x150e2ae85570452)) (q (w 0x1b3e36786e30d49 0x26d61e3852508e2 0x72400c8201037d 0x227426949b78396) (w 0x55a4dcc159113b 0x17442f949bb8202 0x26fe2e485e6937b 0x9224e0c48b08e9)))) (q (q (q (w 0x220c1b9497592ea 0x131626286b29387 0x141e28382610aa1 0x1ace269892507f1) (w 0x153a44ec89d02ad 0x101426949c5880e 0x1a0e3418392938f 0xdbc4e4c8e90bbd)) (q (w 0x124c3a849cb864e 0x273e1978750939b 0x274622c803508b5 0x153a4e9c32f0611) (w 0xa041be49d58d1a 0x2766203855293af 0x135a4edc8f109a1 0x277e1f789dd87da))) (q (q (w 0x144c27e81df0b89 0x153c2fb85d893c3 0x13ec28c850293c7 0x279628585bc8a33) (w 0x13424f3c58d137d 0x44c18649e98d5a 0x5e449b87bc93d7 0x60c38749ed82da)) (q (w 0x27c6089847493df 0xe4a4f7c40b13dd 0xafc2cf46818d02 0x56a4f9c57b0b06) (w 0x18d633b80d30c6a 0x27d61fd892509a1 0xe4a4fbc40900e6 0x249c26946978d2e))))))) (q (q (q (q (q (q (w 0x1a9e35a86a6924f 0x1a8235ac1350905 0x22461b786a19122 0x26fa4fcc4a7137d) (w 0xd0c18c49fb8962 0x27fe4b885dc93fb 0x1c3a500c50b0aad 0x562501c7bd031a)) (q (w 0xe941fe4a0580e6 0x28261718372940f 0x24be039892f02b1 0x16720e6c19d0399) (w 0x68c26e459d89da 0xa960d082a489bb 0x81a21fc38d087d 0x67c1054207833e))) (q (q (w 0x8260cf82088417 0x2312151c1a10545 0x13b42cf48c589da 0x150627585408b3f) (w 0xf3a1e8c38b07a1 0xe2c1e943cf8716 0xf4e275853e8717 0x25ea29fc1a11199)) (q (w 0x67c4b148cd86ce 0xb1e22782c692c7 0xf2a1d3c381074d 0x138428443cb8706) (w 0x162e272858a8a13 0x14d214dc1990535 0xe14216453589c6 0x7f60cb81fc885b)))) (q (q (q (w 0x136a0e3c195038d 0x1944a044db8336 0x23060cc88c080cb 0x26da4a0c4b31355) (w 0x12dc498497b833e 0x25660cb89589263 0x26521e4c3830791 0x18040034995810a)) (q (w 0x180e30180068c03 0x1a2fcc5f9000d 0x17fc00345fd8bfa 0xae307802a800f) (w 0x6aa057c61b015d 0x18e40d545ff8c6e 0x186e31e81aa8c1f 0xae20d5c63f0355))) (q (q (w 0x19ec1c942b98cb2 0xe4e33f83928c6f 0x169a31cc6ed0b4d 0x1bf431345a78de2) (w 0x188637986208c4f 0x2ba015c6f30055 0x1b8c30a40af8de6 0x186633b86188c2b)) (q (w 0x18a2311c6770c45 0x1bd435c46298cee 0x18fe37a86848c7b 0x1aea321c6f50c85) (w 0x1bdc2fc46598dee 0x183e37b860e8bf3 0x17f231bc6f70c6d 0x1b6435e45fd8dde))))) (q (q (q (q (w 0x19ee36c86d68cef 0x186a003c6d9000d 0x1b641c9461b8db2 0x19fe355869a8727) (w 0x1a02300c6ab0c01 0x19a430846818d56 0x1876334861c8c23 0x192a323c6690c8d)) (q (w 0x19a4333464b8cd2 0x180e33486028ccf 0x620cec19d0031 0x68c00c41b18362) (w 0x67e0cf80188347 0x620d0c1a10031 0x1dac00c41af835e 0x1a163d780188cd3))) (q (q (w 0x6234dc7ab0031 0x1ecc00c46ab8e9e 0x1aee3d380188d73 0x6fa00cc70d0031) (w 0x440df400d801a 0x5600a81be8023 0x136a0dfc79d037d 0x1e9226dc4df070e)) (q (w 0x139c26e46bd9046 0xb1e27682c689bb 0x6fa0d1c38f0345 0x1ddc33441bf9046) (w 0x1a1641786848cd3 0x1aaa34dc82b0d35 0x20cc35c46ab8eb2 0x1aee41386ba8d73)))) (q (q (q (w 0x24c200cc7190031 0x24a434746d787e2 0x1b8e08489d28db3 0x17ca376c0b908b5) (w 0x340d046ef8b92 0xc941b746f18022 0x1bd61f7855a8de7 0x121425b89cf0bb9)) (q (w 0x1bf602882088def 0xc7418c82210411 0x1c6600780bf0e1b 0x154a182c3050a45) (w 0x1a8c0ac474f8c0e 0x1dae22589988eb3 0x1dde2be844d0b05 0xffc3cec92d02b1))) (q (q (w 0x1e9e2a285f28f4b 0x1eae22c84f70be5 0x155c2ae8229129d 0x1f442d187b88f5f) (w 0x1eac2bd858f0f67 0x1eae3e087c90746 0x1502411c6a308ed 0x27ec413c5eb0456)) (q (w 0xe8c21887aa9263 0xc623d5c7c10f92 0xcd430249998236 0x177c47684749357) (w 0x26de19784930212 0x14a44db89410ea1 0x1f0c1e387bb0f9a 0x17442e487d30b9e)))))) (q (q (q (q (q (w 0x1f043e483a30f56 0x163c4f247ab8f96 0xe8c3d587b31283 0xdc23d5c7c10f92) (w 0x26ca4e7c3270c0e 0x25142a949d38926 0x1bfc505c40b13f7 0x5dc2ef870f1106)) (q (w 0x27b62eb817913da 0x14624e6c16d139a 0xfe428f83a509b2 0x154c36d89230d96) (w 0x146620084131106 0x177c03983371405 0x23bc45686f902b2 0x1db408189b30d52))) (q (q (w 0x1d44242852913da 0x1e9c3e649ed896e 0x61444049ed93da 0x1b6c4e985530ea2) (w 0xfec34789231252 0x14a44e6876d00e6 0x104c208870f0f9a 0xf1c4f684d70802)) (q (w 0xdc2440c7cb0f56 0x27bc3a849c99392 0x27b626c8582939b 0x27be26d86030d81) (w 0x176a3a7c74f06e1 0x343c64a038bee 0x15fa506c011002a 0x1e741fd4a0f884e)))) (q (q (q (w 0x1e72508c0730f3b 0x27b2509c0730816 0x279a4f6c291084e 0x1f4c25a87b313ba) (w 0x1f2a440c7ab1102 0x16bc46149dd878e 0x1be42ad86f70496 0x1aa447787cd0cea)) (q (w 0xf1c4db84750a52 0xfac1f784850fa2 0x1bde25b87510212 0x1aa43e8c8ad1409) (w 0x1db438783c708ea 0x1bdc3de8179031a 0x121425b87510212 0x1f4c2f887cb0f56))) (q (q (w 0x22042e887bb0b92 0x28560898a128def 0x14644db81850ea1 0x10443e68529078e) (w 0x17c43e587ab0f92 0x17443dd85c90fa6 0x146637b84d71102 0x1d440b68a150ed9)) (q (w 0x1f3429483c7136e 0x1f2c20984110e1e 0x17242e887bb0fa6 0x150a37bc7ab1102) (w 0x92c4e4476d8a16 0x142c2ab855d0a4e 0x285629489b69393 0x12dc3b687510f9a))))) (q (q (q (q (w 0x135c3e987cb0f92 0x1eec28c86f713ba 0x22042f885c90ba2 0x173c45345198f56) (w 0x1eee1f184a10def 0x229a440c3450bd9 0x1eec3e148a787c6 0x135a3ddc7ab0a32)) (q (w 0x1eac28c87c30942 0x229c26b45198f76 0x117a3d5c4a10b9e 0x1bec2ee47bb8756) (w 0xf2621583c8914f 0xfe24eec8ed08e5 0x14a41e385d90bf6 0x14a41e3860c8bf7))) (q (q (w 0x285e35184728c1b 0x177c50cc5270ab5 0x27742ee4a1b8496 0xffa4eec32f0212) (w 0x19d41ba4a1d8d22 0x15a423943758e06 0xdba2b4c5dd0dc6 0x177250fc157111a)) (q (w 0x161c249833711d6 0x28861a785ea91d7 0x672511c0d308b9 0x2dc3c64a25805e) (w 0x11fc029845b13a2 0x124c4ee478d88f6 0x289e294854e93bb 0x15b42b289ff0dc5)))) (q (q (q (w 0x209c2f345658926 0x12022f3c5970adb 0x116a413c3c101f6 0x44c50249ff884e) (w 0xb742c285c09453 0x1f3c2d287b89457 0x278a517c519145b 0x4242b449e38b0a)) (q (w 0x181c2aa45698926 0xa342aa4a3186e6 0x40c24984729467 0x28de018845e946b) (w 0x28e61d2842708b1 0x84c29a4a3b88e2 0x1f2450642138a3e 0x1a5e34b842c8a6b))) (q (q (w 0xe9a506c3c708e1 0x1a7c2664a3d8046 0x2906071845a947f 0x12ee25d84bd0745) (w 0xfe2521c6750d29 0x176251ec3fb147a 0x28ec4424a458a52 0x116405d843e948f)) (q (w 0x143427d4a4988ba 0x11ca525c3a90a8a 0xea427d4a4d884e 0x29461d4845c949f) (w 0x1afa529c0ab0859 0x2ac26d842d0cfe 0x1b2c4e084710a3e 0x29562ec86f911de)))))))) (q (q (q (q (q (q (q (w 0x92c14283730f79 0x2704529847094af 0x156c52b870e94a7 0x1a4451e84010812) (w 0x294c35486a50cea 0x18dc1c986870d32 0x1efc3e38a550a5a 0x22e21c9c3c70a8a)) (q (w 0xa142ae452d8756 0x8c05589ee8f8f 0x11d4238851f0082 0xe4451e48b987f6) (w 0x17e434c8687085a 0x10401180ab000e 0xfe41fd847508e2 0x1334356892311de))) (q (q (w 0xfe402183ca800f 0x10dc3c6404387fa 0x181436443cb8b9e 0x27be2e787a68f1b) (w 0x133a529c3a908b1 0x13f252bc36f11be 0x82252cc503077a 0xc6a52dc31d069a)) (q (w 0xeac22e4a5d868a 0xc6c15e82a494bf 0x239c0ab4a61863a 0x2996091831a94c7) (w 0x28ba38cc0c10e31 0x2922533c4d7082e 0x294a534c39b0752 0x14343d74a6b886e)))) (q (q (q (w 0x1202536c3990a8a 0xf1c5094a6f8782 0x285e50b815694e3 0xdba4a4c24b1291) (w 0x12a41d14a7385ba 0x16fa53bc4ad14eb 0xdbc2ee82dd0b0a 0x1adc35786750df6)) (q (w 0x27264e4840109a2 0x272253cc0e914bd 0x1a2c48249c98a16 0x1a342a940438086) (w 0x236c2ef468b87f6 0x127419784d114f7 0x13ec01b81cc94fb 0x15143b6403789fa))) (q (q (w 0x100420387cd0edb 0xb741b94a7f8f92 0x11740348a069503 0x14541d14a0782ca) (w 0x293e2888a4e8a2b 0x263a540c6751501 0x142c4f28a83889e 0x2a1e17b85c4950b)) (q (w 0xdba544c9e1006d 0x1b1c2844a8b864e 0x2a3e090847e951b 0x1e9a548c32706e1) (w 0x77c0e64a938b96 0x2a5622e84ff0066 0x2a661d48a978b8a 0xc5c18d80bd0549))))) (q (q (q (q (w 0xe6c1df898e9537 0x2a7e0398938953b 0x153a550c50509f5 0x1ac44a285d9051a) (w 0x16f2146c6af0df6 0xe6c5174aa38b2e 0x2a964798472945f 0x1ef24e7c9cf0aa9)) (q (w 0xa3426849c39386 0x14d2554c529154f 0x29221adc35b06ba 0x23bc5234aab8b2e) (w 0x273624989cc948f 0x11621e4c4290791 0x10f42c14429877a 0x1adc54085be955b))) (q (q (w 0xa0c29a84cf0b22 0x15743de824b04fa 0x1f3438785450f8e 0x1c20084070812) (w 0x28b42b0878b0f7e 0xc9c44840078f66 0x14ec13e855e9123 0x2abe19389c89503)) (q (w 0x12342f5835b0ea1 0x248c523435b890a 0x153c558c6db148f 0x122c1e384070a52) (w 0x2ad628587cc9567 0x14143e587b31566 0x2ade26284d09567 0x23bc55cc44108e1)))) (q (q (q (w 0x176426686f914aa 0xf1c2038529051a 0xf1c0034abb8916 0x1e3e9848b0f96) (w 0x118c52a85270725 0xf1c516856108ce 0x252428f43938916 0x1ab433a86cb06e6)) (q (w 0x2a0438749498d6e 0x134420084090f5e 0x14d43de84d91292 0x1cc417c82f7006e) (w 0xf1c2a280070726 0x171416e85910916 0x16f42c28abb0f9a 0x15843e587d31566))) (q (q (w 0x1ab2003c7b3145a 0xf1c20384d1148e 0x16f43e58ab50727 0x1ecc51680070b1a) (w 0x16342e481e906b6 0x1f143d98a2d000e 0x162c1c88508800f 0x186c30786e90d8a)) (q (w 0x1ba606c815686b7 0xf9e1f783e708f5 0x1f342bd852913c5 0x141453f850b09e2) (w 0x116424287d30f96 0xf2c2428aa69293 0x278e3e98529080e 0xea43b683eb0745)))))) (q (q (q (q (q (w 0x278c3e685bd0b1e 0xf2c21b84591292 0x173c3e587c90f82 0x1b824a4c7b3145a) (w 0x1f041e584370852 0x25242c685bd0f92 0x1ecc51680070f86 0x101c51340078f8a)) (q (w 0x164414f857e8853 0x1c28885188f8b 0xdf24a4c7b3145a 0x1b2c45c49e38682) (w 0x176437c892311de 0x1f2c29483c70bf6 0x1f4c2b0878b0f7e 0x28b44a485bd0b0a))) (q (q (w 0x25322fdc7c30f66 0x14623c5c7bd126e 0x1c2fd8a2d14d6 0x60c0c6878a8bf7) (w 0x1f4c2fd840b0e1e 0x171416e85bd0b0a 0x17ee3d980071292 0x29b2387c1851385)) (q (w 0x17ec3e6878b8bc6 0x146451787c90f82 0x135a2fdc007145a 0x1c5168519077e) (w 0x135c20c870e877f 0x19c444189fa8e1f 0x135c3878419030a 0x171416e87cb0a52)))) (q (q (q (w 0x12143d989cd077e 0x1c28c84930ea2 0x17ec3e987c3145a 0x121453387cd0796) (w 0xefe0038a2d0bf6 0x16f21e5c00901d5 0xefc2fdc58d0a22 0x1ecc51680070a32)) (q (w 0xefe1978568800f 0xe8a2b4c59b0b81 0x2e418c45e78bce 0x1d4616e85c28e1f) (w 0x17723d9ca770901 0xe6c26047bd8b0e 0x96c13086048f83 0x1f2e15488c08f93))) (q (q (w 0x162e34086eb0b15 0x162a375c9ff08e5 0x15ea15bc2b7088e 0x1f36218858b8b1e) (w 0xade2ef82b70bb1 0x15723e9c43b08b5 0xaf415148b983c6 0x252628789ac926f)) (q (w 0x134a4d6c2a10639 0x297a4e1c54f098a 0x10f454749cd805a 0xbe42e249fb8b9e) (w 0x13142aa4a2d8a26 0x22de20788b7145f 0xc2a523c8bf0631 0x3644d148f391e6))))) (q (q (q (q (w 0x299e34986d094ab 0x13ea3acc75913a5 0x173c4c74a6b8a16 0x29fe17a85c494db) (w 0x134a540c2290bd1 0x7b42904a2f945e 0x2ace2828554951f 0x2ad601980bb0339)) (q (w 0x85c1ef84490561 0x85e0a6814b03ae 0x2a42158c2ed0fd5 0x1fb21efc48b11c2) (w 0x181c4c14449866e 0x2af61e387dc9577 0x2afe23482ed14ad 0x2b06085810f0c05))) (q (q (w 0x1772561c33106dd 0xace198836f0566 0x2b16126824f0bfd 0x2b1e19389671521) (w 0x2b2608681110c01 0x2b2e25b84b30745 0x6aa566c5d10f4d 0xc72567c24d049e)) (q (w 0x1e42568c31b057a 0x2b4e3f180150022 0x12dc25a84490ea5 0x2b4e0068ad28893) (w 0x912550c4d91541 0x94c1ef4ad584ee 0x91c4b1824895af 0x120405f847a92c7)))) (q (q (q (w 0x2b6e0e484fc95b3 0x2b7626788f108e1 0x2b7e09681290f21 0x2b4a492c92507f5) (w 0xa8418c4ad38fc6 0xd541a88ad295c3 0x1e4445f8aac86a3 0x16442be4aad8fb6)) (q (w 0x16dc2ec4ae3853e 0x2b960e482408b6f 0x2f618d80bd062d 0x562573c1090e09) (w 0x25c44bf4ae98206 0x16f24b8c32f0e0a 0xafc1524a839506 0x116455a845c95d7))) (q (q (w 0x1ad62e986b4956b 0x1b564c181f70da9 0xd92576c96706e1 0x2bbe1128365857a) (w 0xa8a578c0b90341 0x2bce2c1857b057e 0x176a455c43b1155 0x10dc2c14af58a5e)) (q (w 0x15ec15f858295ef 0x8444ab4af9886e 0x2be4151858295f7 0x8145304afd886e) (w 0x99455d8a9095ff 0x2c061e8847c9577 0x2c0e0cf819d0491 0x2c1607480e70f41))))))) (q (q (q (q (q (q (w 0x13ec28181e10399 0x2c26330830a960f 0xa92585c32506e1 0x174c18d831d067e) (w 0x19863308306961b 0xe8a587c0e70e5d 0x173c57e4b118752 0x17a41f784c095fb)) (q (w 0x95c3894b138bd6 0x16145018550962b 0x280e2e285c10a0a 0x28224a1c94310c5) (w 0x137c4ab4b1784aa 0xef422e4b19870e 0xb041bb82fa9637 0x15a58ec5c103d2))) (q (q (w 0x140a116c223045a 0xc6a017c02f0062 0x30422d4b1f8ba6 0x296e52d83189643) (w 0xc1a591c50b09f9 0x52a149c2930656 0x1c2a062c105018a 0x1552592c07500f6)) (q (w 0x101c4e14b278816 0x101c49284d29387 0x2ca612a8938924b 0x15ea595c3370eb9) (w 0x12742674b2d886e 0x2cc606c8938965f 0x1dca599c40707f5 0x18043244b3580f6)))) (q (q (q (w 0x1734440464983fa 0x4400686849103 0x99c0064b3790be 0x343ca4b3984da) (w 0xc7259dc7fb0022 0x91259ec1310ba6 0xf1c50a4b3f8a92 0x67c0ce82409683)) (q (w 0x2d0e0df8011001a 0x914120804b1449 0x289600a8b3a8097 0xc6c18a85d10549) (w 0x80c096831a9677 0x2d1e05e804a968b 0xc6a5a1c0151685 0x112c21f4b47968e))) (q (q (w 0x44334447988f2 0xfea5a4c77f001a 0x1a361e389830d1a 0x545a44b4b8816) (w 0xdd44bf4b498efe 0x1e625a6c3370926 0x203c0068011002a 0x253e1f6894e969f)) (q (w 0x9025a8c5590aba 0x21c0d84b53861e 0x4b43cc4b55810a 0x15244b14b578252) (w 0x2d6e1d2850296b3 0xf425aec34d1535 0x2d7e24183d19342 0x8241f785470a81))))) (q (q (q (q (w 0x17c446785eb0bd2 0x15042a38208919f 0xe7c22785ed0446 0x1202467c8cf0be2) (w 0x12343b34b618ba6 0x2adc2aa4b638916 0x2114234873a956f 0x2d9e2f1855c96cb)) (q (w 0xfea1bac3750f79 0x1b0426d47bd9246 0xf1c1fc4b698c0a 0x2db61e383fa96d7) (w 0x21c04180850031 0x3a4043816496df 0x2dce21c8b5e96e3 0x174c4bc8b71033e))) (q (q (w 0x1a925b8c2050262 0x287623883a5143a 0x2c7a5bac4f50b79 0xc40b24b1f8262) (w 0x22c0b24b7788ba 0x17445704b7995e2 0x1d6c24e884695c3 0x16342f44b6396c6)) (q (w 0xc5405c8b3a96f7 0x2dfe027898096fb 0x922332c6fb0cc9 0x15025c0c5f30626) (w 0x9b40df4b8387de 0x283e2c28a0e970b 0x2e1e1cc839b098d 0x1e024a3cb63128d)))) (q (q (q (w 0x2e0c2f54b898a52 0x151c5a84b838bd2 0x116c4e880ea9717 0x174426e84fc971b) (w 0x104c20c83a2971f 0x108c1cc84248833 0x10961cf841e8847 0x1e2a5c8c40709a1)) (q (w 0x15621cac39b072a 0x2e4e285878b8a8a 0x1162552c1091549 0x14c09b4b9589e2) (w 0x2e5e2d2876e80a7 0x178c26b4b998f0a 0x2e762e687a69737 0x16642f782c10b7d))) (q (q (w 0x2e861e38778973f 0xe8a5d1c3c708e9 0x174c23f4ba58836 0x7dc2904ba7824e) (w 0x2eae24587789753 0xe8a5d6c51309f9 0x6e41b14baf8a22 0x1724490436186c2)) (q (w 0xe6c1cf842086c7 0x263c490c4d70843 0x4bc0ce4bb19506 0x57422d412b8256) (w 0x2ed61e3886e9767 0x9025dbc0bf08b5 0x15042f74bb9809a 0x91a2a0c39f0962)))))) (q (q (q (q (q (w 0x142c48445ef9772 0x7940f082469773 0x2ef628b8b509777 0x2efe22c83bd0b89) (w 0x24f25bdc5c916f5 0x140e3493d810a 0x1b0c36286430c6e 0x1627081d50a12)) (q (w 0x2f06140827b15a5 0xb2a5e1c4070fcd 0x177406182910b0a 0x23d437d814b0612) (w 0x134a061c32f0c4e 0xc94471414b880e 0x1841af85ec91c7 0xe3c26e435f87e6))) (q (q (w 0x11e605f847889bb 0x2522500c5451401 0x173c57b49498a8a 0x27e62c989f895ef) (w 0x1bc24d6c5d11359 0x174457146f1802a 0x2b962a48ae495c7 0x2c625c7c5f1171d)) (q (w 0x23ec4d34b198336 0x27ce49d89f2934f 0x192234bc3850d2d 0x6cc5de4649832e) (w 0x2ab62e88aac977b 0xd7a498c5c91261 0x15144e4435f80c6 0x234004808e9393)))) (q (q (q (w 0x23e2e78af8811b 0x2972378c1bf0de1 0x172c5364a5d8b9a 0x2be60078afe94db) (w 0x2d322b2c32f0ac9 0xfc41af4aff84ca 0x2d3617f89e286bf 0x15f2512c7fb1449)) (q (w 0x28da3bbc7770b3e 0x2c09b4a37805a 0xcdc4a641378012 0xbfe17f837c978b) (w 0x1c9a5e3c69f099d 0x88c1054bc98812 0x1562105c2410bde 0x25fa5e5c4e909d6))) (q (q (w 0x1c2a5e6c6af0df6 0x102c5e7c77b031a 0x173c2f94bd1880e 0x1e363c6850897a7) (w 0x16fa5eac4dd09f5 0x102c38e4bd78a16 0x2f6e00a8b0297b3 0x9b40df8b390022)) (q (w 0x5435c426d84ce 0x2ce6431800d0022 0x14925eec3c708ed 0x122c40c4bdf878e) (w 0x2f8e2a388a297c3 0x2f961a0833f1685 0x1ef25f3c4a31101 0x540d14be9878e))))) (q (q (q (q (w 0x2fae273800d0022 0x16725f6c0150339 0x102c391459d889a 0x1d94249884497df) (w 0x2fce27a8ab497e3 0x2e425fac43713a1 0x35c3014bcd979a 0x174c093848097ef)) (q (w 0x25fc2fb898297f3 0x2fee2a38ad48bef 0x17a25fec407154d 0x14145934bff8b9a) (w 0x300e12b870a9803 0x260a602c0b70cd1 0x283c2ee4c078db6 0x144c2e24a0f88e6))) (q (q (w 0xbd42df4c0985ea 0x29ae2f88a6a9817 0x16fc60582f117d5 0x17341a483189817) (w 0x14402a8980981b 0x2c265848236981f 0x2c3a608c2fb0b81 0x543974b0f81d2)) (q (w 0x1d0400687410022 0x4400686ba9827 0x67a60ac857002a 0x1d6a60bc015001a) (w 0x56445d8c198202 0x30762e683169837 0x5459b85a51781 0x2f5c276858d0b32)))) (q (q (q (w 0x275e1be827b13ae 0x1bc41b185a5166d 0x16a44a1801517d6 0x2b4c4eb835306ae) (w 0x250e4eb835306ae 0xc240fb81010ebd 0x306c31688f5060e 0x16fc2f08948966f)) (q (w 0x17864a189d70a2e 0x20e24a1c58d0b7d 0x44c60c4949878e 0xe341c4845893af) (w 0x30662d28ad29783 0x4400a800d0d0a 0x13ac3788363183f 0xbd4178853917d6))) (q (q (w 0xf1c4d14c218bc2 0x30962a280369847 0x2ffa60ec3451839 0x142c6124bff868a) (w 0x2fac613c231184b 0x30a62f082f105ea 0x9d42a38bcb1685 0xbd41788c290a6a)) (q (w 0x151c00342f58bc2 0x16ec13d878a8a6b 0xbd41ab85e10bd2 0x7dc3f245bb9842) (w 0x142c2ac45e18faa 0xbd413d85bb0be2 0x16943ee42f59842 0x17a62d287de8b77))))))))) (q (q (q (q (q (q (q (q (w 0x4400a800d0f45 0x21dc2d287ea8f17 0x16842d187e89843 0x44c3a64c219842) (w 0x40c3aa4c298212 0x30b65b687e49857 0x30be11b88b31175 0xfea3c5c8490f15)) (q (w 0x30ba472c23711ca 0x151427e4c2f80e2 0x30ce1de887c9863 0x21f261ac3bb10f9) (w 0x30cc1d1876b09e2 0x173c23f89a112f2 0x1ec44f4c33886e 0xdc261bcb91113f))) (q (q (w 0xb8c1b74c3984aa 0x30f60ea85089877 0x24e249fc07b127d 0x16f261fc25300e2) (w 0x204a620c4ed09d2 0x27ca621c97d1106 0xe5e1c7838d072e 0x11d256ac08315a9)) (q (w 0x125434048f391e6 0x26ae19889aa988b 0x311e24c84950d05 0x31124e3c465138d) (w 0x198411a4c458932 0x161c2c48b688cc3 0x8dc01081c68b0f 0xedc2694021846a)))) (q (q (q (w 0x1332206c40d0a9e 0x101c4c145898b6e 0x16de1b88671128a 0xc325b4c0ab0d2d) (w 0xf842994c4983da 0x312e24584d08a67 0x31363018689074d 0x253438085b5178d)) (q (w 0x16b452b4bc78bba 0x149252bcbc70b5e 0x197c365830b104e 0x43e08785f4904f) (w 0xdc25d6c1c91759 0x2d424aec5df12ba 0x2c9a5e3cb930446 0x147423a4c4f84ca))) (q (q (w 0x7b44ce4c518bbe 0x314e4a085e2933b 0x283e37d8929141d 0x2e4262ac5470be5) (w 0xbc42e04c578d5a 0x103c6254c598b22 0x316e06e85f49897 0xdba62ec0790be9)) (q (w 0x92c1b84c5f85a2 0x44c2458a6298c3 0x319635189b298c7 0x16342f54c67940a) (w 0xb341844c698b92 0xb541834c6b86de 0x31b644d865f046a 0x230c16682cf0cc1))))) (q (q (q (q (w 0x19861938c6d0cd6 0x316a085c10b021d 0x122c2ee410f81b6 0x31b62938b9298b7) (w 0x154c2a883b50a11 0x13fa637c2150436 0x22cc11b44ff89ba 0xc9c12a85b69167)) (q (w 0x157429d85148b6f 0x10545d245158ab6 0xc1a28ac5150a77 0x2a43e54ba583ee) (w 0x1552054c30b060e 0x31c64a287cb880e 0x106e286841b0ab9 0x260a286c07b1175))) (q (q (w 0xf1c4bb4c7384ca 0x2c260fb8b0892ef 0x31d61298075046d 0x31de43d848b1089) (w 0x177a532c20514c9 0xb7c567868107ba 0x2b3e507862c87bb 0x229a63cc247000d)) (q (w 0x8945c948a78b0a 0x2645fd42258456 0x31ee28587e68133 0x31f620484070e41) (w 0x14024cfc103133d 0x10242694c7f8a26 0x7fc13482449903 0x321603d876e9907)))) (q (q (q (w 0xac64b282b10e65 0xb9e4b282e70e6d 0x56a4b2c50b0b89 0x4460b4c8780f6) (w 0xbcc2e04c17837e 0x4409c4c898b32 0xd243c54c8b802a 0xb3c11c478b869a)) (q (w 0x323633a86550602 0x25824cfc48d133d 0x1c42647c25300ea 0x94c648c72505ca) (w 0x2762649c37106de 0x1d438a49d984aa 0x27642628b90992b 0x2e4426289c4992f))) (q (q (w 0x2cc22980d09933 0x3462038ab68167 0x1c6a229c3c71381 0x1e2255bc7270916) (w 0xb6411c4bab9756 0x21d264dc66b1136 0x210264ec761066e 0x22ba64fc7610206)) (q (w 0xc72650cb9111be 0x1c92651c6f1182e 0x168c3ee4ca58b46 0x168c3f64ca7908a) (w 0x31945744ca990f6 0x32b62d187649957 0x2ba2657c48509a1 0x102456b4cb1915a)))))) (q (q (q (q (q (w 0xbba56bc7110fda 0x32943884cb38cba 0x32b66568752994b 0xe261c7838909f5) (w 0x4e6004800b0271 0x32d61b788af1939 0x1d8a65bc9ab188d 0xcdc43d4cb9893a)) (q (w 0xc7c1174cbb8eca 0x32fe08987d4997b 0x21b2660c5970b81 0xb4449f4cc392d6) (w 0x326c49c493f859e 0x331649f83731937 0x37a539c66b14e5 0x122c52b40df8c3e))) (q (q (w 0x65c0ca823a8c3f 0x23d43358c6a832b 0x1e92635c62d1116 0x452663c3810706) (w 0x2ae05585fd0c4a 0x1d7a08ac6a108e1 0xf2423945fd878e 0x16442e043c988ea)) (q (w 0xa7c18c462585e6 0x2ace36d8ab29993 0x332e17c85130b7d 0x4400680150d35) (w 0x1e7c40d88a4999b 0x8ac5a848a59076 0x122c41f4ccf8ab2 0x16442df4cd190de)))) (q (q (q (w 0x335636c89f099a7 0x28024f5c1f713d5 0x23b42ec4cd78a6e 0x336e10f8c1699b3) (w 0x1aa266ec10102b1 0x40c5094cb19962 0x9ec5f54cdf878e 0xd5c1a98bea99c3)) (q (w 0x200c0fb886c86af 0x12344738ae899c7 0x339e289835699cb 0xd4e0dc83531705) (w 0x2112601cc030f05 0x21b443d876515ce 0x4043824ae79006 0x200c43d87650f0e))) (q (q (w 0x1ffc0fb886899d3 0x201445d878899d7 0x2f6403a86d499db 0x32c44e94cef8e3a) (w 0x33c603d87709963 0x1dc43c486d50f05 0x2c5658a87fe99e7 0x2c9a332c6650ab5)) (q (w 0x168c4014cf584ae 0x7aa67cc7d519ef 0x1be44bf41eb8382 0x1f9c2d1887299f7) (w 0x4400687a099fb 0x216c6664cff802a 0x2114089880290b7 0x33fe41e8cfe999b))))) (q (q (q (q (w 0x102439284690e0d 0x21ea680c4cf09a2 0x1d92681c74b08d2 0x122c5e44d05893a) (w 0x1d82683c4d3099e 0x340a684c875093a 0x216a681cd010916 0x21ea685c279050a)) (q (w 0x340c6834d059a0a 0x1d9c03d8ae89a07 0x343603a871a9a0f 0x343e0ac86a31745) (w 0x21f2688c6f106c5 0x2d946404d1389ee 0x32066808d03156e 0x211a676cced108d))) (q (q (w 0x12fa68ac8050226 0x1740a94d1787d6 0x143c5a8405d86aa 0x143e674886c86ab) (w 0x2492674c4090e45 0x7dc437492580f6 0xf1c4354d19900a 0x227e44f814a9a37)) (q (w 0x347635684090f79 0x2fb268fc5450ddd 0x2fb600881bf001a 0xd52540ca811705) (w 0x1fd2690c1b30502 0x1d22691c7550206 0xf1c4794d258b42 0x26ec44a875a9a4f)))) (q (q (q (w 0x232646482369a53 0x1c92695c97f1081 0x1d43914d2d80ea 0x2ce16480b29a5f) (w 0x310a164c5cf1659 0x38c5874b2d8462 0x30ce2748c32961f 0x29b213fc27f1a15)) (q (w 0xe741ca4a6d9882 0x1f162e887c4872b 0x106a56ac54715a9 0x12c4498441b8a8a) (w 0xe761ce8a9c9263 0x1e3252dc5cd14b5 0x66c2c3478d89c2 0x14ce27185328337))) (q (q (w 0x31ba2c3c9790f65 0x66414b47b38352 0x14560dd8514852f 0x66a498c5931261) (w 0x9f428a419b89ca 0x14562a28aae84fb 0x109254ec40907f5 0x87c4cb44258736)) (q (w 0x88c60b4aaf93c6 0x31be294884a9887 0x1c7a685c38d0af5 0x34c60fb8ceb04ae) (w 0x1d52699c1090ecd 0x2ba269ac7f50926 0x1c9c423876700e2 0x34bc45e4d378f12))))))) (q (q (q (q (q (q (w 0x1b5620586d49a73 0x213269dc10912e1 0xe945114d3d90fe 0x1b5612b86d49447) (w 0x300c385840b19e5 0x283a679cb250f02 0x4041844d3f8926 0x34ea6a1c32f1a83)) (q (w 0x1e043a687790926 0x211a6a2c7830ee2 0x1d9c3c4872719be 0x1e0a6a3c87510de) (w 0x294c1d14cf399e6 0x5140a185f694a7 0x22b430c8a05012a 0x95c20589830dce))) (q (q (w 0x1d943c38b250e4a 0x35260c28179031a 0x127c25083950745 0x27ce3b589f29a97) (w 0xcbc61484931a4d 0x1e243c0877903ee 0x71a693c7710e9a 0x183c46086450002)) (q (w 0x138c5d446458332 0xaac0e8864509be 0x27ac185823b042a 0x1b3432881f7117a) (w 0x44c316863111ea 0x8560f6830683a3 0x12345c888f11745 0x1de2183c1090557)))) (q (q (q (w 0x211226fcc2913ae 0x1e1c3b2872519be 0x744286464590da 0xf1c47241d180f6) (w 0x1c2c60187790816 0x2dfa6a6cb250f06 0x2dfe60782450096 0x1aaa6a7c40716d5)) (q (w 0x22ba6a8c1290236 0x1adc2d98d538cea 0x28be12a84d3145e 0x15546aac607115d) (w 0x355e12a85b10b6a 0x15fa6acc48d1721 0x29c34b4d5b8862 0x1b645b540a78882))) (q (q (w 0x4a409686b89abb 0x35861938a569abf 0x68452d4d638916 0x359e5d187809acb) (w 0xc726b4c1f7158d 0x164c6ad4d6b840a 0x9b447f80109ab7 0x23fe218845a84db)) (q (w 0x354a6b6c3cd08f5 0x9144664d5385ba 0x13ac2ab4d6f8496 0x4d424044eb89d2) (w 0x35b44d34557879a 0x35c612a85509adb 0x2c0600780b71601 0x1f546b9c40b1575))))) (q (q (q (q (w 0x1f9c3f687e50e22 0x1b5603a86d49aeb 0x1f5403a83251611 0x1d4c3f287110f72) (w 0xe7c21a89a69aef 0x39c3e94d798b9e 0x35ee13285f68fa7 0x2c426bec33712fd)) (q (w 0x2532588c87d1782 0x17142de82dd0b0a 0x170429f85809aff 0x15f26c0c58f0862) (w 0x264e2e081e91326 0x360e3888c4f0fcd 0x1ff43ff8d7d1009 0x7745de4d858eaa))) (q (q (w 0x30942858c31177b 0x166c17d85c49863 0x15144f289e10a16 0x163458e8c689b0f) (w 0x112c22785809b13 0x4a4096869a9b17 0x9941718a309b1b 0x35ee19b8d7a9b1f)) (q (w 0xe3c1c6801715e5 0x171e17d85c69b23 0xc226c9cc351309 0x330c5634d9581f6) (w 0x9242d1887b1006 0x150c2ad84f50496 0x35be2f88d6e9b2f 0x19ac4778473194d)))) (q (q (q (w 0xb9c6cb8d6f06e6 0x35da6b7c5f1090a 0x156c27a824b0492 0x17442e485f10a86) (w 0x17446b78d7508ba 0x131c1d0842708ba 0x246c2e4845b0896 0x20fc68688bc9adf)) (q (w 0x23bc37d84731b0a 0x3436335866d1136 0x34344578c9d06d5 0x20644b888129a1b) (w 0x34343f787571022 0x13d44ca8007165a 0x27942e085bd05ba 0x131c02889df1ade))) (q (q (w 0x10ec2258571027e 0x57422d845d084e 0x5cc0bb817902be 0x17242f8848502da) (w 0x23ca028c0fb0ba2 0x1c4c1e381f7064e 0x94c38f871b0e4e 0x4fe1258245000e)) (q (w 0x2c22686c5a30fc9 0x2c226b7c86d1a5a 0x168c3f2871100ea 0xcbc6544b099ade) (w 0x2e8a6b7cb09195a 0xb9c3eb4d5d9aba 0x21cc4b887649aef 0x1f9a6c2c86d10f6)))))) (q (q (q (q (q (w 0x1fb43f2875312e2 0x21bc5d1884692e3 0x36142d189709b2f 0x14626a80509b0b) (w 0x424003813f1ad1 0x2c0c3cc86bb0f6e 0x2c143ca819f0d56 0x1aae0b080e701d2)) (q (w 0x1e563c885a30d71 0x11740b2843b0062 0x17242f886ab08b6 0x1e660bb81790ba2) (w 0x17040f481b105f5 0x59421d85710062 0x1e64355845b08ba 0x12140b9817702f2))) (q (q (w 0x1442e885c90be2 0x7b44b3403182da 0x156c02b824b06e6 0x13544ef83f107ca) (w 0x25441b946ab9266 0x362c2f782910496 0x112c22c84f109ea 0x13ac2a186ab098e)) (q (w 0x172449984d50be2 0x15411682068d57 0x2c24125813f0ab6 0x121449986ab000e) (w 0x13542e885c90be2 0x211a116c5d119f2 0xa4410a47999a66 0xf9410ac2cb00ae)))) (q (q (q (w 0x3c26380cd07e2 0xf3c0338214819b 0x44066839f08a2 0xf3a066cbbb04d6) (w 0x87c02b421587ca 0x7940668287044e 0x1bec2ef85270ab6 0x1614335866d0cbe)) (q (w 0x24cc3cc894d06de 0x13ac2a18215090a 0x17c4158822d19f2 0x17442e4836109aa) (w 0x89c12240cd85fa 0xfc45848067000e 0xc2c0f68057027e 0x19e4998215090a))) (q (q (w 0x19c65381091959 0x24cc1b7866b0cbe 0x1d5457f87fe80cf 0x1fd43fe8713100a) (w 0xac40668067045b 0x17242f881611236 0x5e40b981770ba2 0x22f46868ae680cf)) (q (w 0xdac335889b0cbe 0x25f2066ccf91266 0xac4066824b0ab6 0x146426389df1236) (w 0x594489844b00d2 0x17442f8806708b6 0x13542e48b8702ee 0x1db2033c17902e6))))) (q (q (q (q (w 0x310426a82878b92 0xd86028803100ce 0x9144ba8227051d 0x34ac41f422780ae) (w 0x11c408485fc86d7 0x19b447786fb06d6 0x1164213836f0cd6 0x16f44b484f50f32)) (q (w 0x18cc0ef82fb0b22 0x265411381ed0402 0x1640a641df9266 0x7dc02b875f044f) (w 0xf3e499896903da 0x4243af897f0ec1 0x1bec1e7879906d6 0x23341b6866d0c4e))) (q (q (w 0x5dc49981df0a32 0x1cd20efc177045a 0x1d2c3a287071ae6 0x35d40ef82e30e86) (w 0x17442f8848506c2 0x17245c38177042a 0xc4033817902e6 0x89c02b41df80a2)) (q (w 0x23cc35481ed0c52 0x42419783c71746 0x202c3ab88111032 0x172424281df0fde) (w 0xc402882150ba2 0x2c9c38f41df82f2 0x25844a281f719d6 0x8b4499836d0ce2)))) (q (q (q (w 0x206469d8812844f 0x1fbc40587571022 0xb742828b2d044e 0x15c42e085bd13ca) (w 0x584042845b0a32 0x174424281df00d2 0x5e42e48b8702ee 0xc6028803100ce)) (q (w 0x1461e381f711c9 0x365c033c47306d5 0xc20efc6fb1252 0x3843ca403182da) (w 0x35ba113c18f01ca 0x23144eb837d0496 0x16046938d8b058e 0xd422b84f115e2))) (q (q (w 0x140a116c5d10b92 0xd862f884590aee 0x150c003822d044d 0x172426a85f109d6) (w 0x33403d8788844f 0x246c1588933129a 0x1c2428227050a 0x6c407085850ba2)) (q (w 0x362c22b85810b3e 0x17c4275854309e2 0xd42e48af109aa 0x277c2ad8cf90496) (w 0x2bc42788d8b098e 0x150c5f98361006a 0x13542e485f109d6 0x1e52066c5d10062)))))))) (q (q (q (q (q (q (q (w 0x89e22d843b14be 0x22404b820b0ab5 0x89c01a80cd12c6 0x2fcc2e8803106c2) (w 0x17242f884eb0a86 0x17c4275876d09aa 0x32a201ac4d50b92 0x25e1588933129a)) (q (w 0x275c31680c31959 0x1c9a061c9091a52 0x211c43a879914e2 0x634061878910de) (w 0x23142cf80971236 0x16046c58585058e 0x116c0698af101c2 0x262c0ce843b09f2))) (q (q (w 0x17c42428963156a 0xd42e880310b92 0x24244eb8d84812f 0x17242428097000e) (w 0x186a04bc0350062 0x83c272869903ae 0x110c2168a910566 0x365c061c36f0bba)) (q (w 0xc2418580ad0332 0x24a437d81df0cd6 0x306c316888b11ea 0x1584499890913ae) (w 0x3362e485d119f2 0x246c0c689cd0111 0x33e404b8069019a 0xd401885d1090a)))) (q (q (q (w 0x222c286883e812f 0xdc4563866b03ee 0x33ac17189688333 0x25f412a81890e8a) (w 0x35144eb89710332 0x35fc5f98963000e 0x317a0ccc9330be2 0xf1c35489a30cea)) (q (w 0x21bc42387991b2e 0x24cc0cc87890fda 0x20445a088188333 0x82e40987571016) (w 0xcbc3ad8ba30ebd 0x18b447a89290616 0x1e0a113c9d71a52 0x1de43c0874d1682))) (q (q (w 0x34c0f68226845b 0x10ec1bd845b048a 0x262c5f9819d0b8a 0xd862e885f112c6) (w 0x20fc3af82970dc5 0x7bc0fa8cc710aa 0x232445e81c50386 0x18b447a89d70472)) (q (w 0x71660d86310ca2 0x8ec11382d30619 0x23d432881c51a62 0x25c460d862d0c62) (w 0x275c1b08007164a 0x351c2e885c9045a 0x17240cc820b031a 0x2b406141998ba2))))) (q (q (q (q (w 0xc2c0ef8309032e 0x19ac37d88f51266 0x275c60d862d1116 0x1a8c67640c3845a) (w 0x30c0cbc7991b2e 0x2734044818d0416 0x17242b0819900d2 0x1ba439a41998ba2)) (q (w 0x1c4c3548189115a 0x40c66f89b3038b 0x1fd43fe87550ffe 0x25c0cc87710faa) (w 0x17440188485006a 0x2a440f6813e806b 0x222c47a866b0616 0x281464840978c5a))) (q (q (w 0x306c59280070d56 0x4ec2f88485012e 0x24cc48489d70ba2 0x1b5c263413b8b92) (w 0x25a4225813f83da 0x4ec0c482b1171a 0x1724499890913ae 0x81a09dc00f0ba2)) (q (w 0x1b5c2ad821f04ea 0x2e3422584c713be 0x66600784d50316 0x66448d813b1951) (w 0x4ee2e885c90be2 0x222c37d866b12b9 0x24cc4848c1b0c5a 0x17ba0ccc5c90be2)))) (q (q (q (w 0x23422e827509ea 0x17c40c5818d01d6 0x65a046c00f0012 0x1a4046891b0332) (w 0x150c2e884850276 0x13542e485f109d6 0x17c42758286811b 0x4ec0468cf88277)) (q (w 0xd42e8803109aa 0xdbc0398c90811b 0x116c21381df0cda 0x275c04b8d2901a6) (w 0x77c33641979266 0x2e341b784270333 0x3340cb81890562 0x17442e485f11266))) (q (q (w 0x25ba0cbc22d13ae 0x7be49481df08e6 0x197c35386f900cd 0x1c22033c30b0cc6) (w 0x306c033832f00e6 0x1b5c0f681ef0c5a 0x2e34213844b098e 0x65c48d818b031a)) (q (w 0x3c2e885c9090a 0x2e320cbc22d13ae 0x18b40c581ef084e 0x1a40668c1b1236) (w 0x121411689d7032e 0x1724654800f0b92 0x13d44548066819b 0x34c22d845d084e)))))) (q (q (q (q (q (w 0x25c5928d29000e 0x25e499822d13ae 0x109c225813f00cd 0x35fc04b8189171a) (w 0x158424289330186 0x3c2e885c90be2 0x19e11689d7019a 0x306c2f78b25000d)) (q (w 0x16f427a862d06f6 0x15c422e81ef0b82 0x6345c680eb084e 0x242e485f10316) (w 0x25e11689d7001e 0x82c061806900cd 0x17242b08485012e 0x6243a54067819a))) (q (q (w 0x337c4d1872701b2 0x211c3b38875078e 0x19c3c487ed10de 0x712033c5c9090a) (w 0x1ffc66f89d30206 0x1fd43fe88050eaa 0x23403387710faa 0xc42e885c9006a)) (q (w 0x360405c8d8a806b 0x11642e885bd09e2 0x2b2a033c44b08b6 0x1354275808d872a) (w 0x25e01a85c90be2 0x3104061c5a310c5 0x4fe2f180cd8fc6 0x1e0c3858d730ee5)))) (q (q (q (w 0x308c42b41978f02 0x168c43641c5907a 0x268c6ba83c703df 0x293a0facca71236) (w 0x7d41d484590aee 0x121406981c51596 0x65c2e885c90be2 0x25c01a81850306)) (q (w 0x3643a041c58062 0xea456542078fc6 0x12140fa8207043f 0x16f41de8aca83eb) (w 0x11742b881f51882 0x60c0cb81c508b6 0xd42e4818502fe 0x65e04b85d10062))) (q (q (w 0x1c9a0e2c11308e5 0x1c9a0fac1831426 0x44c0fa420780e6 0x21bc4238875078e) (w 0x172404b81970f12 0x23204bc031006a 0xb8c54f408d8ff6 0x1cd4389826501b2)) (q (w 0x6140bf81830fde 0x1f5404687ff032f 0x17442e480970ee2 0x2472018c0350062) (w 0x2a44339869f1902 0x92c332866c806b 0xc9c158803506de 0xd62e485f11236))))) (q (q (q (q (w 0x204438f840907bd 0x1db401a408d9096 0x5a42f8848509d6 0xc4261816b02ce) (w 0x109468b40358b92 0x130c0b48035012f 0x230a01ac5c90062 0x17c433586f91436)) (q (w 0x168c38841f5864e 0x22f403a8d2d044f 0xf1c23886a90caa 0x7be0f787e4850f) (w 0xa1e0f78287194d 0x2daa14bc1f70cc1 0xf1c49188ef1476 0x2f241b0c9e905a7))) (q (q (w 0x211c4378853090a 0xc4261803502d2 0x1f4439240358b92 0x44c4f88d630d52) (w 0xf1c48e891b1212 0x281444581f4877b 0x21b438f811305ca 0xef43c087e51022)) (q (w 0x1214275876d194e 0xc401a85c90be2 0x252452a877a85cb 0xef63ef884b0e7a) (w 0xf3e1e389f11771 0xf3c3c08a290e3d 0x1adc35688ad11de 0x4ec65383bd1a02)))) (q (q (q (w 0x130c24282e502fa 0x25c2758543006a 0x25e2e485f10062 0xf1c0398cd51539) (w 0x1e2443788470e4e 0x1724242809710a6 0x1faa04bc0350062 0x246c6b181f505a2)) (q (w 0x308c5d1891d11de 0x242465381ef0226 0x17c424284eb0eda 0x4ee01885c9006a) (w 0x7d66118c631095 0x34c0338909194e 0x12fc225844f08b6 0x121409d840107d6))) (q (q (w 0x19e01885c9006a 0x1bd209dc1131ab9 0x1c20084bf04ee 0x116c28684d10896) (w 0x23bc06988ad0d5a 0xf1c4f889a30d52 0x214c3c4886f108e 0xd404b818100ce)) (q (w 0xc426185f1090a 0x2f6455d40358b92 0x19e406884d0e3a 0x19e0338c7d06c1) (w 0x21a438f82650119 0x2aea033c0671022 0x1c6c420880b18fa 0x5a40338839107e))))))) (q (q (q (q (q (q (w 0x2361698cfa80cf 0xd4261848500cd 0x25fa033c0310b92 0x1dec19389f111da) (w 0x213441c884b1292 0x2a2c4094097901a 0x27c435482d10cea 0x101c3c187e71846)) (q (w 0x329a169c3c706c2 0x101c5c88529051a 0xb4e16982e59082 0xef6294832714f5) (w 0x1abc06989ff03bd 0xc9c2038b9114c6 0x20fc40888690226 0x25c2e482d30f02))) (q (q (w 0x236203808c812f 0xd42428067012d 0xe4c43a40678062 0x25e429886f108e) (w 0x1724018848500ce 0x109c0e24067806a 0x34c356845b11de 0x1a0efcc6309a2)) (q (w 0x14342918069133a 0x22b4481871d1176 0x44c35486a51426 0x25243bd852913e2) (w 0xb4e42688391096 0x12141b0818118f9 0xb9624282e50986 0x20fc434840703bd)))) (q (q (q (w 0x5ac16982e50f02 0x172426185f1090a 0x121401a8067012e 0x33da01ac5c90062) (w 0x10043fd87d50eda 0x1ff43fa848506c2 0x172401a80310fee 0xe4c3ff40678ba2)) (q (w 0x1fdc3fa87fd00ce 0x17442428031006a 0x23bc37d8c508063 0x19e3508ba2806b) (w 0x23bc37c897f19f9 0x82c4078aca812f 0x42419788f283bf 0xc9c1b542d3878e))) (q (q (w 0x28fc38042e59016 0xd8642082e5080e 0x23921e7c2651411 0xc145d1444380ea) (w 0xc1636588ef078e 0xc2228c26b000d 0x178c3b640319782 0xc43d344579282)) (q (w 0x13ae29a85f289cb 0x115a27cc1f705a5 0xa4456744579882 0x306a148cb370a1a) (w 0x275c03d870511ee 0x30ec06c888e8a87 0x186e47e8a0e8bfb 0x12fa319c0310be5))))) (q (q (q (q (w 0x11c2332c3990736 0x7dc5d2852513da 0x1b2c477865f078e 0x1a9e68e84d08d43) (w 0x2792355c40900ea 0x197c30d46d78b22 0x2a2a30dc66b0cda 0x281237ac30911a2)) (q (w 0x27ca380c40911ce 0x25c5d1470589b2 0x1e5649d8a52812f 0x87e49d821f08b1) (w 0x18344db8427195a 0xc9c0f783c70a52 0x1394242891b19fa 0x240400347d18062))) (q (q (w 0x1f463e88ca68ff7 0x247467e808d03dd 0x246c1938485011b 0x25142d88428901f) (w 0x211441f83610dfe 0x203c41c884105ca 0xd8627284850fa2 0xf1c4db81851959)) (q (w 0x13940f78cfd0a52 0x1ec43c6436186c2 0x260c1db81d90b12 0x1b6c37c84cd0a9e) (w 0x101c29483050d5a 0x33f40f7832b065a 0x25da046c08d123a 0xd8404641d99206)))) (q (q (q (w 0x23665384e5090a 0x16f21b0c43b0545 0x12cc25b8c41175e 0x1d8467582d28fa3) (w 0x2a42407c30310d2 0xc9c30d880f04aa 0x25fc35086f88c37 0x4243af8761107b)) (q (w 0x2e1c0ef83270c36 0x15cc54b41df890a 0x2b2c3ca85110752 0x77c25984b70fa2) (w 0x13940188901000e 0x2a520efc08d1882 0x186e2e284fb0a92 0x17744258c710dfd))) (q (q (w 0x280c2c285050a52 0xdb416e85c10b8a 0xb74545485784aa 0x223e2ee85850b82) (w 0x21a4350866b0df2 0x28ca454c901000e 0x251442585dd080e 0x19b433886a10df6)) (q (w 0x22a412a88570cd6 0x2042350c901000e 0x1c3508813107a 0xedc3c646a19202) (w 0x260c266854f04a2 0xc1420386ad0db6 0x204c408880d0a52 0xc9c195832d0f2e)))))) (q (q (q (q (q (w 0x16a448080070d42 0x10a41d28aa0860b 0x1b2c4a28b6b0a3e 0x101c37c86ff1246) (w 0xcae1e3897f0a52 0xc424281df0609 0x14fa0efc08d09ca 0x33645d143058172)) (q (w 0x23b45d144cd8a52 0x5e40ef46a192fe 0x1e5c0b584c28f2f 0x1ec148479783be) (w 0xc42428901000e 0x1a92116c22d1852 0x1d7c5d1852903b2 0x30a4116832f101e))) (q (q (w 0x1c3cb84e5090a 0x77c0c280311202 0x16f4278857a83b3 0x21a4203884a845b) (w 0x116c0698ba303ea 0x18b449481c5084e 0x33cc59281131176 0xc0c48080070302)) (q (w 0xa4606c8c3683eb 0x130c018848503e9 0x203e5c4878283eb 0x77c27281d903e9) (w 0xbc41b041d98f2e 0x77e2e0857b0afa 0x7d654882550ff5 0x113c3cbc22d08b1)))) (q (q (q (w 0x19d40fa483d8896 0x210424282e50e06 0x76427280311016 0x215e34f8b9083eb) (w 0x20fc0bc85431a89 0x614480875b000e 0x76427283030062 0x2aa441f41f583ea)) (q (w 0x20e4203808d090a 0x13940ec884103ea 0x1fb4166836e811b 0x1aa433a860b0612) (w 0x12143cc89331b2e 0x152452741d9811a 0x15cc0fac5c5152a 0xea465487d10a22))) (q (q (w 0x12cc25b8acb0f2a 0x234433803103b2 0x150e4ed89f083b3 0x19d41b982e30fd9) (w 0x1d2c39386b704ca 0x1e240b3816909a2 0x101c43783c70a86 0x764261884710a6)) (q (w 0x23443a8819090a 0x63469b41d989ca 0x365c35488ad02f2 0x240400384850f32) (w 0x7640468031030a 0x2ccc03d87fa83b3 0x214c1c9886e8f33 0x21d4423848503b2))))) (q (q (q (q (w 0x2132046c08d09ca 0x28343c041d998de 0x230e29489769153 0x2102462c549000d) (w 0xf1c4d748c9880e 0x20e4286877a919b 0x23b61928c8e8a1b 0x109c0038b2d050d)) (q (w 0x13940bb87951202 0xc425884b5090a 0x308c4844287811a 0x11740698ca703de) (w 0x208424282870752 0xc418184b911f2 0x13a401b4287811a 0x247201bc4e7036e))) (q (q (w 0x33f465681ef060e 0x42419288f2836f 0x23ce6ab8a2e89d3 0x33f40f783931239) (w 0x1d2247cc4850727 0x23e465348fd8b46 0xa1e272828712a3 0x116c57980b90b05)) (q (w 0x7160e288a892bb 0x1f02454c2770835 0x101c3c147c18732 0x259e288882092c3) (w 0x25a62c685bd1882 0xd8c27880f508b9 0x2c4c16082fb0a7e 0x7a43cb843b0896)))) (q (q (q (w 0x25a42c685bd1216 0xc0c018808d050e 0x14fc28884ba8a7f 0xa1c2c685bd1882) (w 0x23bc62b4287811a 0x24ec1b0857c8a7f 0x6f641081bd09ce 0xa8a1b0c393194d)) (q (w 0x139e22d857f01c2 0x139418181bd12a1 0x26d20dec031011a 0x24ee65381ef03ee) (w 0x15fc27380b901d5 0x24ea273c45b13a2 0x10ec151857d09b2 0x240400384e7084e))) (q (q (w 0x1f040bc83530606 0x23424284e5037a 0x23e20dec031050e 0x23427281bd0972) (w 0x6dc65341bd994e 0x13940de84ed1042 0x5e43e044e7811a 0xd82273c28709ce)) (q (w 0x13b404684851042 0xfea1b0c4e5037a 0x25dc03d82370a9a 0xf1c480800703ee) (w 0x240c0f7890919fa 0x1aa435286550d22 0x109c6538c2908e6 0x139c1b083990f2a)))))))))) (q (q (q (q (q (w 0x164c018848509ca 0x1e621b0c08d037a 0x7bc4848cfd078e 0x7143528691123a) (w 0x15cc0b58a4b194e 0xa1c2428795084e 0x12f425c85930062 0x13b404683610976)) (q (w 0x2fa435641bd837a 0xd8628289c4838b 0x13c41d1844b08b1 0xd5c5bd83ef0a22) (w 0x31042de81e903be 0xc414381bd0b1a 0xdb2046c08d0606 0x22d440941bd8496))) (q (q (w 0xd5e1588372850f 0x319a046cbc10119 0x35f4656436d8206 0x1bec65481ef19fa) (w 0x246c158836f0cda 0x11242d18cba897b 0x112624284bd1236 0x21bc3c48c651a0d)) (q (w 0x112426344bd8ece 0x32a2224c4e50986 0x25c0f744e7866e 0x40c65640979952) (w 0x32b204bc909012e 0x121448d809709ce 0x139422484c302e6 0x116427b8632812f)))) (q (q (q (w 0x25c225876b0893 0x240428c40978062 0xcdc2618b871872 0x19d440588470eb6) (w 0x1394420836b0e06 0x1d6c19b8031090a 0x25e04b880b108e 0x89a273c08d19f1)) (q (w 0x32b44848d4919be 0x63425e81ef19fa 0x240428c848502f2 0x13945c384c30062) (w 0x1ba204bcca7012e 0x288c1ff42278206 0x1d7c51a878089db 0x130a2a6c471078e))) (q (q (w 0x35ea22bc09708ae 0x1ffc38986338816 0x1ff440287550fde 0x22d620584428f33) (w 0x204c38a893b878e 0x1c224b7cb2d1022 0x2f1464e875f1276 0x15c0f6896f129a)) (q (w 0x17142c18b7905ba 0x13cc27b816102ba 0x1e5c22c845b0b0a 0x24ee2f98b2d14f2) (w 0x1c7c4348c010b79 0x11c42ee83c70b0a 0x19c447786fb128a 0xcdc1b8866b0cda))))) (q (q (w 0x25bc33e860c92e3 0x25c44088b571026 0x454457467d965a 0x1d8439483c705c6) (w 0x19f43af87570ea6 0x45653c893b084e 0x102c03a87bd0cd5 0x1d2c39383c7162e)) (w 0x206443788750fda 0x5cc0bb8799022a 0x1159202 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,91284746309640615218200616),(21,127242025229758921382625287),(23,130857051480199),(24,138005018550490),(26,8458787380978076171463203540525082),(27,15973785774),(33,55497419007053436558229601451265015874),(37,71938244396500788295458962),(40,32342123342433154566053902),(41,7490215850328657715346),(46,66498041301226114029617291),(50,9334975834338937225364),(51,1445714310432776218),(70,133605495619643),(71,133605831172277),(75,9298276039462697517212),(76,1085482420906836113),(83,34458075608697675058839575),(84,52174511276858908223245567086349860904),(85,1683603422718953213516427619811334),(87,127242468005662085500534803),(89,134700644655253),(94,1126003273486385299),(97,16644874295),(98,85837127803408787347546131),(102,229),(104,508963939007823920),(111,14462490561363849658374),(133,117570471193471488694116358),(135,117570471175457090184601610),(138,12656169780426534281306135669081174271449423151696840443248687),(149,8080547694432385982598),(155,837756402579759239),(156,981871590655615111),(157,32342160285472444234817567),(158,878304192523108507),(159,1085491219483205826),(165,193521630584920),(202,166029410197518),(203,68008940249245578827325471),(204,794833676403268848805634080794),(205,4612231018310374096936),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(213,14905419600110310195234),(214,873791246241448070),(215,873793445264703622),(216,873797843311214726),(219,9150666047626278559803),(222,1441249191900184632),(223,107214464712872),(226,1589829498441433102),(227,1324087979945549830),(230,95668787273862),(232,34458333872108710631170079),(236,1080987064260730976),(239,75567051303474945685201082),(244,16712106153),(245,8560118009301033877543),(247,2031722),(250,1121523865732325574),(254,10994520702001000833034),(259,1134986279256317967),(260,95669055742090),(261,76171182054767300943806523),(265,7383693401798483610300883088785451),(266,14832845003),(267,25942769225122153660684405521167855167062856146970),(271,75566829856965572548903069),(274,136905372442797),(275,10551947467966604615705),(278,9224493567318718824647),(310,589328374592813001318297878667),(318,75264524673627466696597649),(319,869293696008462448),(323,8855301932278463569979),(325,1080969475564880016),(326,106696890622551815101317200),(328,34155733486824979280683033),(329,11585118260682304167978),(331,37782879758955350617096239),(333,11289920813158069854226),(337,102266662445202),(338,133052988022930),(341,4169446099150908399642),(344,136349642924089),(345,14020966716625669070901),(347,517249969341432039186687935647780430217282),(348,128150416794022560659816468),(355,136355885326525),(356,134156727894235),(361,37782879880570133010530333),(370,940906973449711062665287909435),(371,1116998270905163831),(378,139104932995265),(382,136352328261784),(383,9150454358653925695640),(384,1441187618644942865),(386,102266997989527),(387,4169446099150908645405),(405,589297241801150067164668715068),(424,869298643206905910),(425,9335178535360402038965),(426,9298244511513506578601),(427,1441288230401482800),(429,2434178864865653355518960026845218),(431,626473225306158197038409457805),(432,1657452763561164897),(433,1139547611231699122),(434,9298023808193931870364),(437,114856808282398596600119356),(438,3948017612969421807633),(442,309521584070553915114385768496),(452,15973810371),(453,14631395466),(457,1117024664016355419),(458,138554640179401),(459,1135044561695826115),(462,1135044011537080521),(467,179225227747334),(478,106692315775975039995224123),(479,940939013525403965817992208413),(484,7017998479299053705291418459914246),(485,711652314142883979),(487,11806425149669824995345),(488,9224358440635515224202),(489,138554573168812),(494,2329486767356351424437063343924869841002446768916767563810),(495,37782510941179012280967216),(499,1126030213669077197),(518,13578388967448719925321),(524,8412728724089973784721),(525,132504641470609),(528,131955691233424),(529,131956429430928),(530,123159598211216),(532,13577366650333239771233),(534,1522279351851835410),(543,1089990970819895442),(545,2951812344557387202577),(548,1094499518853628114),(552,132503030833198),(553,12765709907790813421594),(555,76171292838830481711055004),(565,297135835857880420980431011864),(572,133055739748507),(605,9335079443521531822237),(606,76168156509478647990280239),(609,1135030266232520860),(610,3023201),(614,37783212016547850265255962),(621,23757471843),(622,1982691),(623,981871590654828571),(626,133606837821658),(627,1117026313083502778),(628,27808651491859996669722653),(629,16779190318),(630,183623408082958),(636,37782879880570133010571293),(639,133056477839526),(643,13577348635934797078569),(644,1621361843598065704),(646,86446461225662594498912303),(647,777502516148277351237173575727),(650,75264524164657480039145531),(652,1094498417932353582),(662,1253511),(665,307042076882487431396084695084),(666,16175194158),(669,8892357580805304238225),(671,190772851515484),(672,76473561182720885484126380),(673,29319845736435871566487583),(678,104577913270422983351689298),(683,9224362949183079407755),(690,4612203982417885093917),(692,136903493353653),(694,9335178535360402260172),(707,75566276427611317466275994),(708,7708187196958688130282974519984208),(709,9224493566767822184658),(718,1135041812513841332),(719,1135043461982617780),(723,224308426063926),(731,37783101309056310873382959),(732,124523824041332732282282032),(733,14630674522),(739,75264635327059315133841560),(752,102258205646891),(753,8892357587952331268290),(755,5132068675008003042503825859084482),(756,15033327712),(759,1071953480082833547),(762,14351864145614343323654),(763,37783101309053563100954672),(764,14499438098204019736582),(765,139104933011657),(766,2398346975798534291481),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,3023169),(772,3514655),(773,3547451),(774,37783101309053563839332412),(775,14499591230488700059682),(776,3350793),(778,3481873),(779,3514641),(780,3547409),(781,136904768766150),(782,3350805),(783,4612231007314721120316),(784,3449113),(785,3547417),(786,136905506594969),(787,3416349),(788,3547421),(789,3023135),(793,37783101309053562094067729),(794,238054401105934),(795,14499591248083033849922),(796,215512333041718),(797,2515288693821595256373964144181282),(798,3187043),(799,3187015),(800,15973703867),(801,3186983),(802,74961444308177658892451953),(803,3350823),(804,163425616307353245215308726278),(805,3350827),(806,2629935),(808,3481903),(810,3547439),(811,3186995),(812,3219811),(813,3383607),(815,3383611),(816,37781330205429361757511722),(818,1135030266232520905),(819,3350845),(820,711649014735487006),(826,3547457),(827,3285347),(828,130855911104678),(829,3285357),(831,3318099),(832,14942313105852063088706),(833,15052993570294320398402),(834,1089951383434608754),(837,4169450593403546238990),(838,37783101309053013345042446),(840,3481935),(841,3514703),(843,34458075586179676921987090),(845,1080944184179867760),(847,3514721),(848,37783101309053563839152154),(849,2842911),(851,3579082725450802405390),(853,436899746356256785),(857,436897547735875654),(858,986403780672577675),(860,1116972981198831736),(861,80273610948714),(862,125903880405126),(869,3383659),(870,3416427),(871,2974043),(874,4612194984013112664081),(875,136905507086517),(876,2842959),(880,9335079443522806939842),(881,11585118278274758623261),(882,16309248150),(884,1288059732078313497),(885,1558327940617035802),(886,14094327955),(887,16980533486),(888,1026919683100868776),(889,1441187618846343197),(890,37781330209935160945033242),(891,133605428519114),(893,3416445),(894,95669055742107),(896,436899743470403601),(898,76171551124784805865734243),(902,9224214307853307166858),(903,9224218816399394660499),(908,1126015917870137491),(919,684627416971264024),(935,4169450593402942357552),(936,136905574121529),(940,37782879876033546020929550),(949,1126033512673812693),(950,9298280541963283046608),(955,76171551124784806201032882),(965,9335061411529963667552),(966,36271648728982117673140258),(968,80273610948662),(970,9224466528126553915586),(971,1126036812416835794),(974,360328654200455182),(976,981864992377716826),(977,1008886590141939808),(978,333304857412976654),(979,2048241),(981,133605764063437),(983,9298244511517264969932),(985,13578425000094364835885),(987,1134987379708313724),(989,14094090375),(992,1008927827197239452),(994,1121529911972421813),(995,8892402627796627103889),(996,123616834470152191827386402),(997,1657386792259428400),(998,1126036812349587669),(1000,9187577550726325878941),(1001,16308756627),(1021,2048046),(1031,1080950780377014302),(1038,707150362641645626),(1040,9335079445721964413122),(1041,1292583126337929242),(1043,8377254202826782809875593961103402),(1051,2398346971951317434382),(1054,1126036812349546709),(1067,235852828254300),(1069,1080962878159519856),(1086,16309248198),(1087,8264925050529462878257),(1088,1139540462862344379),(1089,864786795631353905),(1090,1504264404458881094),(1091,1720391),(1092,11142049619144025038865),(1093,3383583),(1094,2629919),(1095,940931153109499728499986366523),(1096,1562817794536857656),(1097,157784281153584),(1098,1288079525166702614),(1099,157784281120816),(1100,8264979067335235330075),(1101,3383599),(1102,3579064711049407315990),(1103,4169401058203879596054),(1104,8855148803293056737310),(1105,16980492475),(1106,539769061058762446553242501160),(1107,1878135743177261116),(1108,132504641462417),(1109,1126033512673271955),(1110,3547423),(1111,1441214007528063023),(1112,8855419025868775497821),(1113,1292559484488859662),(1114,4169297453422217609233),(1115,4169432588351825117201),(1116,8892402627796627038377),(1117,1288079525166702606),(1118,11142315338119512449038),(1119,8965991420966902775942),(1120,282280554095039643588122443794),(1121,109412398870107955571154991),(1122,1957934),(1123,1130536013192077488),(1124,1080983763846643793),(1125,1288059732078305294),(1126,13356005721448725102683),(1127,9335128978718580891786),(1128,2629947),(1129,4611978784842518511658),(1130,9335178538109382574258),(1131,16980492507),(1132,2398346971950243561486),(1133,3121505),(1134,209463475404880),(1135,2892097),(1136,176478126571600),(1137,29319845686888028321480733),(1138,2951812344557387202574),(1139,157786428899408),(1140,3121473),(1141,37783396492986988710199325),(1142,2398342467801598631953),(1143,3383643),(1144,2892123),(1145,4464621025927287545903),(1146,3416379),(1147,2580767),(1148,1117024664017412187),(1149,137453719216323),(1150,136349642842136),(1151,16309198998),(1152,2048175),(1153,3481963),(1154,14315123807345938333762),(1155,139105000005820),(1156,16644292638),(1157,139104933011640),(1158,9224241334399545000109),(1159,9335178507319298637978),(1160,842260551895662682),(1161,788217356300238987),(1162,842269348257251467),(1163,1597590),(1164,136352327270455),(1165,16644571200),(1166,16644833376),(1167,1085473625686343855),(1168,1080987620392738960),(1169,3383631),(1170,4169401058205691666463),(1171,436897547735842830),(1172,3416411),(1173,139104933011688),(1174,2744607),(1175,360326455177199633),(1176,9335147007962980720844),(1177,1134992872366907451),(1178,8929061886975671803965),(1179,103916332540050),(1180,2398328957551734079502),(1182,8781492448984833450123),(1183,256735418551492639),(1184,136905507086549),(1185,1139547611231748280),(1186,3481969),(1187,1135030266030686301),(1188,1008926170479853643),(1189,76171219038323593962684585),(1190,4612208486566060326968),(1191,138554371612844),(1192,1117024664017412314),(1193,2398346977999235465242),(1194,1135044011537268948),(1195,2028404384168011861222355525255174),(1196,2170465435547780508135207559380998),(1197,1126002723126460477),(1198,1126033512673722554),(1199,11142315338119445266446),(1200,1080950778497736734),(1201,8781487944834846146698),(1202,16712081592),(1203,76473745618638075261067458),(1204,9335174031210012451010),(1205,9150422825756194070571),(1206,9224362949183414952095),(1207,72542633375170433365958698),(1208,41377089503674896585696000637179133981),(1209,14020088509751603503133),(1210,1071952929991499918),(1212,137453651910810),(1213,68915929865478613935382674),(1214,1080943079768596527),(1215,14020088508102268911676),(1216,133605361270938),(1217,13577366650333239574576),(1218,8412728729038447247554),(1219,7084252354570109820987),(1220,11208409223),(1221,1368199),(1222,8855301946026721869968),(1223,9298280542513307353300),(1224,16710967353),(1225,75567051303474945685192856),(1227,8818412964777196601498),(1228,9224218816401005338781),(1229,648548036309671951),(1231,3579078226246335963158),(1232,1126020317460406426),(1234,37781330205426611837419534),(1235,1126020867820241100),(1236,1441220604597829661),(1237,123617277192009961460531234),(1238,1094477525197996179),(1239,13356005721448725102666),(1240,1121528814340014256),(1241,12765628834750780399645),(1242,3948044635120968810538),(1243,4612172457219889520669),(1244,3579064711049407315982),(1245,1288061931101593622),(1246,16309403835),(1247,1139544862452711644),(1248,12765709902292852490266),(1249,508966138500882520),(1250,1657386792527921249),(1251,193522167455817),(1252,75264524164657480039145532),(1253,4612172457769041354808),(1254,1171591),(1255,37783101295536166142435376),(1256,1720455),(1257,12765709907790410276893),(1258,1508768004824694864),(1259,981870484633411611),(1260,13577312604388260847663),(1261,190771777732688),(1262,4612208486017445355549),(1264,136905171419305),(1265,869297544769175725),(1266,16712106225),(1267,1139547611231781084),(1269,94904624852840169098043423),(1271,16309428443),(1274,436899746759131150),(1275,436899746356125713),(1276,1139544312226996437),(1277,1094495670428213395),(1278,9224241334399142174874),(1280,136905372827856),(1282,157232243359761),(1283,1504289697052147792),(1285,1914091971287580689),(1288,360328654200455185),(1289,508947441903681553),(1290,37783101309053012942479389),(1291,3394610782210705539094),(1292,1085498366040080493),(1294,7342218522535402225678),(1295,2398346976348290105366),(1296,9335178535359059812509),(1297,581655),(1298,837768498281513018),(1299,13577366650333239771216),(1301,16711065657),(1302,16711491737),(1304,4169432579004432842800),(1306,12765709898993713274909),(1307,14094033031),(1308,680007),(1310,1504381501306388552),(1312,14094164121),(1313,2744641),(1314,14020088509751939129436),(1315,619043469044415206315850285190),(1316,133055538430150),(1317,16175087817),(1318,1558361475721682970),(1319,136905171419337),(1320,1646742),(1323,4612231007314788229180),(1324,130857051955366),(1325,9334894772295564476554),(1326,1139516821147566234),(1327,1228935),(1328,9224462010780346433682),(1329,3579082725447916797974),(1330,9224218816400803995787),(1331,2974031),(1332,16242131145),(1333,1130540411842740422),(1334,1130540411238703316),(1335,1126020867819782219),(1337,226511810994236),(1338,68916926165314924583600285),(1339,8412710713539151020189),(1340,1302663),(1342,4612172460518827057181),(1343,136904768495785),(1344,9335178535360401998001),(1345,9298280542513307353309),(1346,9298280542513911333085),(1347,136904768495769),(1348,1121527164670066862),(1349,1441220604597854264),(1350,1819520227202367528),(1351,1630397080600928354),(1352,1441220604597854256),(1353,16980517083),(1354,1044959371652964526),(1356,1121523865732325550),(1357,9224462011331243311274),(1358,1504255606821888014),(1361,139104932921557),(1362,11621863147636018077725),(1363,75260244465995231544442960),(1364,75260244465994681788629072),(1365,9335174032310664904902),(1366,73450582456301171074187318),(1367,8818412964777934823578),(1368,13614206086488030666826),(1369,1855611147165237296),(1370,108864671637642),(1371,9298140877039728304144),(1372,12765561280206480253002),(1373,37783101309046965024546833),(1374,119853948690486),(1375,4464548965583463874585),(1376,123615100291544634567647238),(1377,1441220604597829685),(1378,117269494144196338226946082),(1379,4611978784841981575194),(1380,122407096840658888262115334),(1381,8412728729037172129949),(1382,16309428411),(1384,1126002723327918234),(1385,98967590600758),(1386,1085463728873529489),(1387,623965304708415998803279527983),(1388,1126020867820175507),(1389,1071984269831037097),(1390,3579082731499056414794),(1391,842260551895662646),(1392,1094478076094660755),(1393,1121529913046163637),(1394,96768768688297),(1396,1288079523287638030),(1397,134706416214162),(1398,2398346977998698528794),(1399,9298023808193931911324),(1401,9224466535823135162514),(1402,14020088509751536091181),(1403,133605831172274),(1404,9224462010780681977995),(1405,16616688737389691836617105506075492358),(1406,1094498968963334290),(1407,309519165923762277076787503121),(1408,8117553796213009211539),(1409,71938244391981243870298246),(1411,1071980969417097350),(1413,1441187618846277661),(1414,73148092629886893682802834),(1415,87421308977176),(1416,1094500068475175116),(1417,626473226745148367570164220060),(1418,8855274904080005603375),(1419,11806425149669825175577),(1420,29922832695026112912244742),(1421,15638012054),(1422,136905573769368),(1423,986391685037899935),(1424,12013715603),(1425,1121528814340161702),(1426,86871082655759),(1428,34154552733070276163715086),(1429,8264843975289668640829),(1430,1080969473349263407),(1431,1585335794821431325),(1432,19647110851798349423779854),(1433,1504264404458881038),(1434,864777994169081871),(1436,1116991675178483832),(1437,6936818043812565958802),(1438,986391134678106271),(1439,96768768688270),(1441,71939498793112749145948328),(1442,9224218816400669794443),(1443,619041957887140688030858600618),(1444,810742502202261534),(1445,37783101309053011197304846),(1446,9150454358104169881752),(1447,864790096045736000),(1448,9298244511517264707756),(1449,75868876682280212182196390),(1450,7158151948349799022735),(1451,7084391984856363483200),(1452,837765749099577482),(1453,130857051668551),(1454,76473782552636076317843626),(1455,1126020317459988618),(1456,990912328102273178),(1457,1135026963334570077),(1458,9150566928848098377817),(1459,596759038582136557562832109744),(1460,34458075586179676921987099),(1461,1504261105521393734),(1462,1504261105521393678),(1463,788217355763310608),(1464,986391134476787871),(1465,1126020313701834890),(1466,136905573851303),(1467,87421510402183),(1469,1139547611231781052),(1470,6936818043812565958807),(1471,601710798259509583418131366027),(1472,8781492448434473623694),(1473,9335178535360401997996),(1474,7195099482442733838508),(1475,1135028616763613340),(1477,9298244508214971719852),(1478,115459325362322),(1479,1130531062839468198),(1480,193521630584924),(1481,136905372827824),(1482,15638225106),(1483,10604142622),(1484,16241639454),(1485,8892357587952868163778),(1486,16980517051),(1487,9335174027362191507637),(1488,981871587366625310),(1489,1558304301117038618),(1490,11585037196439035723823),(1491,990912328639144093),(1492,13355929156955920621615),(1493,9298140884736309698590),(1494,1121527164266995881),(1496,623997044361407792359927455888),(1497,14094164123),(1498,138546787344459),(1499,10403102867),(1502,9298280541963953709223),(1503,136903292166328),(1504,195),(1505,131947905556534),(1506,4612208486566060294173),(1507,76171514199768713013887147),(1509,132507124932784),(1510,4612194984015663169596),(1511,869281595943796752),(1512,869281597085065246),(1513,16309403867),(1514,133056880771270),(1515,136905574195384),(1516,1008885488952279121),(1517,39549157744366023161490262293113553030),(1518,1558304301049856026),(1519,1630361895557619754),(1520,9298023757610624966720),(1521,139104395681967),(1522,589328374592853540312551121064),(1523,9335115474518849102011),(1524,1860045476083662862),(1525,124806650757288),(1526,1026919682631073959),(1527,1089950282312196177),(1528,9150566931049000927325),(1530,16309248135),(1531,1012654900665982928595003260938),(1532,990912328102273181),(1533,1085463728873414798),(1534,9187041560790433538140),(1535,1139544861982597307),(1537,8855148803289835233310),(1538,5829869268256850755614),(1539,15200680128819680116784),(1540,16711688361),(1541,9187577554575019221164),(1542,1139513522210095258),(1543,133605361016971),(1544,9187577532581632344216),(1545,810742502202212376),(1546,98967590600810),(1547,1026919682631098536),(1548,98967590600819),(1549,10552519480646496935950),(1550,1139516821147631786),(1551,1089996466230231208),(1552,2031858),(1553,3948017612971300872214),(1554,1121528813534429352),(1555,1121528813534380079),(1556,711654509138894875),(1557,6862891406993494630427),(1558,1504252308689960974),(1559,27505239328232134907518993),(1560,9298280541963954176174),(1561,133606300934298),(1562,133605361328329),(1563,4169401060402902851606),(1564,1441214007528095791),(1565,1441187618913443865),(1566,1621361843598065703),(1567,2398328957001978265617),(1568,2040037),(1569,1067478468093370536),(1570,122408351372412926619615298),(1571,123315045737123898500644930),(1572,1414224295198343194),(1573,12987070839973862924305),(1574,21763284487978060213207046),(1575,1657386792259166225),(1576,7708172341677700124820318760296474),(1577,75264598474123358590607554),(1578,16779190447),(1579,226506979418204),(1580,136905506693301),(1581,14020088509750865256508),(1582,117570471080879847869898762),(1584,175933739245628),(1585,37782510941179011878084630),(1588,1139547611231649980),(1589,10588723865274370416666),(1590,136905372336237),(1593,111225787599529898595065873),(1594,1360122824748253201),(1595,9298276025712023183453),(1596,1071953479478657070),(1597,136904834940982),(1598,131951059804241),(1599,1121527162387898534),(1601,8781492448434943303822),(1602,86865042857999),(1603,157233317142550),(1604,139104932503705),(1605,564566551012904980684949651611),(1606,130868618297737561342353422),(1607,292766964282376209),(1609,11807033179050900684847),(1610,864770297587687439),(1611,4169450602750603173935),(1612,508966138500882524),(1613,794777152332065934835735322638),(1614,9298239962829606625341),(1615,8855419025868774957083),(1616,4169401060404111015983),(1617,75566276283484032883556506),(1618,16644177936),(1619,16644784218),(1620,16913465468),(1621,3948017612969421807630),(1622,16644276252),(1623,193528878342224),(1624,4612167953617376223246),(1625,118479157797546218477649944),(1626,96723363809133160428929071),(1627,20771215915288153484462613428554760226),(1628,8928926761944420720733),(1630,8707655931444491026493),(1631,837719562094108699),(1632,139104932765880),(1633,1116994973847191595),(1634,2398324453953180524558),(1636,9224466514930870689946),(1637,136905573605529),(1638,9150566947541339070491),(1639,9298244511517264814256),(1640,1135026959979126877),(1641,1121529913448792245),(1643,1139547611097333965),(1645,1026919682966642856),(1646,1288061931101593614),(1647,4169446095848346984465),(1648,8892353066758370107560),(1649,1116994970222714923),(1650,3579078221848289452046),(1651,9335174025712588300477),(1652,1089950282312065105),(1653,1080966172666880043),(1655,4543616315732389673539115950669871),(1656,837756396002205711),(1658,1657386792259018769),(1659,136351924568119),(1660,16644522042),(1662,16644964464),(1663,981883686357368922),(1664,12987624804171660402780),(1665,106394770402076797124223067),(1666,9298275991627162722397),(1668,9298239962829606887517),(1669,1126034063570518211),(1671,3948017612969421783054),(1672,626472924476817994559859818664),(1673,133606703653083),(1674,9298140900131283918875),(1676,1135009369000632363),(1677,133048558116939),(1679,16980533489),(1680,1135039613222002857),(1681,8043618171433854951451),(1682,136349643333656),(1684,10552519480646496935958),(1686,1116971880478531599),(1687,1089950282311655439),(1688,72542412014223955658661931),(1690,8043618171438351753274),(1692,747788929053632133517843759151),(1694,8855446057364291846193),(1695,8458383848191200402402401539301402),(1696,11584825526706189361181),(1697,11585118260681968443421),(1698,594277112177051979172974813214),(1701,76171218993309590941819074),(1702,594277111143971233707187322910),(1703,12322934006826255736902),(1704,6899798441129537486876),(1705,1950160351060828207),(1706,1661890389269217327),(1708,1585329197751689245),(1709,1139548160987406514),(1711,9150427321111833264248),(1712,4612231007314788229179),(1714,626456299680519723188659241094),(1715,12765858518331776286746),(1717,9224214307853374275723),(1718,1126020867820241035),(1720,13577312604388730609711),(1721,4612194984013515415569),(1723,1116998270905221177),(1724,133605428519125),(1726,114852565058373786924490781),(1727,9187523452546557943868),(1729,13577884581332615962678),(1731,9187564040476662694040),(1732,1139547611231649944),(1734,8855279415932480438384),(1735,34155991687204313780920337),(1736,137455262523578),(1737,73450656270317760810721474),(1738,1414215499172503602),(1739,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc43cb88a70cd9 0x19f64b88337084e 0x1d7c3b08b4b0e11 0x204c66f87148f33) (w 0x1e6433e88110ee6 0x19f625e8b2d164a 0x1f9a3dec1030bf9 0x30e44d4874505c6)) (q (w 0x16143cb48a7866e 0x1bec2a685dd084e 0x229c335866d11de 0xb8c59448a7866e) (w 0x1d84394807b01b2 0x229e453874d0ea6 0x20443b98b351961 0x62425e88a70eae))) (q (q (w 0x240428c81150cfa 0x8545c3808d090a 0x20f426383f108ae 0x25e01884c3012e) (w 0x146408ac8e91871 0x210448083371afa 0x211c3ad880b107e 0x2e1c0188485012e)) (q (w 0x1c4a04bc4570986 0x1d543ff877119be 0x327c3ac42158ffa 0x26b21f8c8690f06) (w 0x3ec6a68b8d03da 0x15345d189b3084e 0x2ba45e883fa898f 0x1aa435288ad0d22)))) (q (q (q (w 0x2c941f883c7098e 0x1164213854c898f 0x24bc31683a51252 0x1e04205810302b2) (w 0x2c941f884c70e3e 0x1c2412b8798898f 0x85459284c70ec2 0x50c04a4215897a)) (q (w 0x1b9c456861902b2 0x102c12b85530bee 0x21043bc871b0a52 0x854423875b107e) (w 0x6344808519164a 0x115c04b81790316 0x2e1c0468031090a 0xf1c35540978986))) (q (q (w 0xa7c0ff86f08287 0x115e3768b8c842b 0xd562a281b306a9 0x2aa25eca65148d) (w 0x11c45d1804100de 0x1ab449188ef07f6 0x2ae1e3840909a2 0x1e043ba87690e16)) (q (w 0xc6c10a8318898f 0x146645f870c842b 0x116c22e84271439 0x1764283819a8a9b) (w 0x251448186f9119a 0x11c419a86a511de 0x66e29483c70c1a 0x1b6c37c85890851))))) (q (q (q (q (w 0x14a436886cb0d3e 0x1c144664335880e 0x109c10f87f7066a 0x1fbc3ff88030336) (w 0x66e24287fd100a 0x87e35289031199 0x246c11b864d06ad 0xc6c5968b2503da)) (q (w 0x53c0b6817f0306 0xcd6480800702a2 0x21a2283c14f0631 0xcd41c94589880e) (w 0x23401884850336 0x7d20cdc4e5012e 0x15cc56585110752 0x12dc3e887951882))) (q (q (w 0x215c36841f58966 0x15240e48c7e866b 0xeac0e585028727 0x67c18b44b38a92) (w 0x12f425bc8bf023e 0x15245d644bd94ca 0x19f601889008c9b 0x1ffc3fb83351199)) (q (w 0x162219ac7fd100a 0x16261ff83fd078e 0x141a368c1d910a5 0x136419a84490af2) (w 0xc404b819b03ea 0x544242808d09ca 0x2ac44c14335812e 0x1c1e38255080e)))) (q (q (q (w 0x20143f787ff0fee 0x4544bf44498ffa 0xf1c5ec8442822b 0x110e425884d0e3a) (w 0xdcc11a82dd03d5 0x134435b86750caa 0x305c289844318fa 0x22fc0f6820312de)) (q (w 0xc6c1458b2d0076 0x46c0b381690632 0x48c25b403b800e 0xa2e2ba899283d7) (w 0x80c60b8a2d171a 0x2b8418c831b117e 0x7ae57183a103d6 0x7aa25bc2cf06e5))) (q (q (w 0x7d42248ae30076 0xc6201dc3a1090a 0x297c072814f0516 0x7d4224803b13a2) (w 0x321a01dc151090a 0x1e0c3a281eb81b2 0xb64616428b8fce 0x1dac01d84be8743)) (q (w 0x7d4332867d066a 0x25c04680310336 0x141464c403b89ca 0x12f41d581cb0a02) (w 0x1364547419b8a92 0x72432686cb0482 0x17dc67f86f90496 0xc7c1a3834b06d6)))))) (q (q (q (q (q (w 0x20fc29485490336 0x1f0a0cdc841080e 0x7d441c819b192e 0x20fc4208529194e) (w 0xec42387f51016 0x25c0468031090a 0x61447c403b89ca 0x329c04b803b09ca)) (q (w 0x2a1c36d83608337 0xa4459987351246 0x1f540b5877119e2 0xf1c2948901000e) (w 0x1ff440287ff0fee 0x213443f84428393 0x8ec1d08c868483 0x1ab432a88ad1246))) (q (q (w 0x2c9426384d10d6e 0xc6c0f68240866b 0x9061a1814f0302 0xc6c63e81ed0669) (w 0x504242814f0302 0x5ac00382410686 0x7d424281c91202 0xa440b587788393)) (q (w 0x240439d87c30fba 0x724420883902fa 0x121401d819b03ea 0x139404b808d0062) (w 0x25e102819e8077 0xdbc125831f168d 0x7261718ca08337 0x113c3e281e91821)))) (q (q (q (w 0x264406841f58896 0x25a467b42419942 0xcd6046803b0faa 0xb743ff8ca10ff5) (w 0x1fdc242890b13ca 0xc467c858d0fde 0x23604683350076 0x1bbc2de84ef03bd)) (q (w 0x139c01d80310b1a 0x1ec687408d811a 0xcd60b9835683bf 0x1ec1a1c93f1271) (w 0x1aa433a83350f0e 0x21cc1e3825508e2 0x168c422886d102e 0x1e5422e842701a6))) (q (q (w 0x121406188210752 0x1c27284b1096a 0x30e018803b1202 0x22b419a8c870edd) (w 0x34c23886a90cea 0xea43ca845d084e 0x1f9c1e3882104aa 0x1f743f187e50fae)) (q (w 0x121448080070186 0xec25884b50062 0x99449c40c389ca 0x2b34046433580e6) (w 0xd5c061895086af 0x66e0cd83728187 0xd145c18a811699 0xc43d3895086af))))) (q (q (q (q (w 0x30c1a289071042 0xd86018803b011a 0x3ac2ba81390631 0x5e40c5834506ae) (w 0x1e9c3ca845d0876 0x1f041cc839b0752 0x30c046803106c2 0x15d422b43618076)) (q (w 0xd141ab814f0632 0xd840b5817d0f4e 0x23401d80310186 0x53e5d087808187) (w 0x7a21abc3c713ed 0x72460943618b1a 0x2d3c3c58ad310b6 0x28041b0834d0692))) (q (q (w 0x2c4c26085e507d6 0x1634046848503ea 0xc401d80c312d2 0x34420fac67d000e) (w 0x2c4c1a6836b97d6 0x7a417987970896 0x25a40fa8c411216 0x30c2c6808d0062)) (q (w 0x3ac58d41f58076 0xe860bc88210272 0xe84589844b0f2d 0xbdc6218a5d017a) (w 0x242c2de81e905e2 0x7d41a28bff120e 0x30c2c6808d0062 0x17ec25d41f58076)))) (q (q (q (w 0x30c0fa834f120e 0xc601d8031011a 0xc201dc88d1871 0x169443b40319782) (w 0x1074391408d8b46 0x7d65348aca8187 0xe8642f8a8509ad 0x1d4221c245000d)) (q (w 0x145c53f444980d2 0x12d617885688963 0x1d5a1c7c38f1a15 0x4f44bc44bf82da) (w 0x55c44a8c2a8983 0x13966458ca2898f 0x34e2273c07302b5 0x21c43e7886b04ae))) (q (q (w 0x140604885450a92 0x17142ec837b18d9 0x279428588790b0a 0x1904421450785ea) (w 0x152408081031002 0xa44203800714c6 0x2e643b1874701b2 0x5d40c08187109e)) (q (w 0xcbc4bf4569831a 0x174c43c880110d6 0x17962a4890111ae 0x8dc2a9851d10d5) (w 0x17942fbc7cf04ae 0x2f522fdc16b0ec6 0x17ec43885450a16 0x2341fd83fd074a))))))) (q (q (q (q (q (q (w 0x179428388708bf7 0x2342fd8d2f000e 0x141e0b587630122 0x19060bc8c4b109d) (w 0x19f612a8c9b115d 0xff42e28d530d29 0x34bc40a83a509e6 0x5bc0b8845d17de)) (q (w 0x1514438808d01c6 0x19f2376c5490f9e 0x2a1c2e2881505ba 0x1ec2a28871011a) (w 0x15243e786ed1732 0x95449f867c8e0b 0x33d4391467d80f6 0x251433e8815030e))) (q (q (w 0x11740698c870c62 0x2e64382850509e6 0x152443887cf0dda 0x40438046ed8a8a) (w 0x21e42e9849d1002 0x339442188d70be6 0x213c5cc876300e6 0x5c40be872317de)) (q (w 0x259443881870316 0x1c16376808d05ee 0x281c01e80b301f1 0x1e1453c80e302ce) (w 0xb44456892309ce 0x313c51886e70db6 0x20543918bef04ca 0x2344b288710e0a)))) (q (q (q (w 0xdc40a38156807b 0x1b9c1688675115a 0x101c2aa80d11462 0x210c46b88788167) (w 0x177207cc48d093a 0x3f462e4147866e 0x55c0ad85ff01fe 0x8ba07ec2d105be)) (q (w 0xdbc18f893503fe 0xe8c60f806301fa 0x51c43c85970b32 0x251437d854f0a4e) (w 0x1ac43578675115a 0x98407c8b910d6e 0x101c059824b04b6 0x6245cc8763109e))) (q (q (w 0x217c01e816f02f6 0x1eb4416885d105e 0x28b438288150dda 0x17042c2896510e2) (w 0x2342e285110a0a 0xb5c1688952807b 0x40463589bb00c7 0x2ce4008763126a)) (q (w 0x19433a8a8b10f1 0x10bc1fe83a30d2a 0x117422d83a50752 0x20bc42f88bb1086) (w 0x2cea032c705102a 0xd2c0ff83151642 0x281407d80651002 0x1114235406580e6))))) (q (q (q (q (w 0x134c26883af07b2 0x1a4435683fd07f6 0x1cc03286311116 0x213c3918ce91732) (w 0x21740bf817b02ce 0x19607685a3105a 0x26a40cd85cd10f1 0x17345ae40fd905e)) (q (w 0x210c4e9886a81ff 0x3fc43c89010ba6 0x7fc07e866b11de 0x1c1440a86ed0166) (w 0x217c0468a2d183e 0x7fc22440fd8ec6 0xdbc1fe824b126a 0x1ab433a892306e6))) (q (q (w 0x102407c84d10d6e 0x1174391884f074a 0x3f43c2816f02e6 0x3dc60f80650ec6) (w 0xf416e82f301ea 0x1c1440a86ed10be 0x1a5201ec08d145a 0x102412983fd191a)) (q (w 0x1c8c697884f074a 0x38c0b7817308ba 0x3092032c705102a 0x19f443880f589ba) (w 0xf43e780651732 0x1c1440a808d145a 0x19651183fc807b 0x27944b282c50b39)))) (q (q (q (w 0x3f62e6890081ef 0x14f45c9826b01e9 0x16642cb8c1f0746 0x234417885f13ca) (w 0x66e25281f481eb 0xff20fac82f10be 0x1a44226822f910e 0x21c431889e51736)) (q (w 0x1c8c039833509ce 0x7d426b81830802 0xb8c06c882f10be 0x7d6046803d0e8e) (w 0x21e442183370f79 0x1d8c48080fd0ba6 0xf43a381f50166 0x157461f80c28167))) (q (q (w 0x24e42a2850b0496 0x1f3c33e807b10e2 0xb8c06c808d0166 0x21e2059c03d0e8e) (w 0x27942cb8467196e 0x10041d184d109a6 0x2e4c2ae8c3b07da 0x93c33586ad0836)) (q (w 0x222c2a2850b0496 0x321c43889390e46 0x217c33e807b187e 0x1eb4416885d105e) (w 0x1d1c17180d9011a 0x30e059884f007a 0xe8c0fac4dd1b0d 0x9dc5c9855d07da)))))) (q (q (q (q (q (w 0x20bc42f850b1152 0x152401e8367011a 0x11265cc80c3000e 0x180c01c80c701e1) (w 0x119c34186110f92 0x134c03b807908c6 0x222c310869f1196 0x364335866f0ce6)) (q (w 0x1bb6130840705c6 0x1c1623184670d05 0x1e415a80a112ad 0x188c46580f300ee) (w 0x227426986b7115a 0x3f440040f381b2 0x1f244d5832110f2 0x1a040e78a8c856b))) (q (q (w 0x118c233862385f6 0x2e4426982c507c2 0x1a7c2e285bd0aa6 0x19c43398505128a) (w 0x101c1b383731462 0x1c1415a8c3a8eb3 0x30c00387ad0dda 0x2cc427875904c2)) (q (w 0x168c01e874705c6 0xad642e882d011a 0x1524376c4dd13c1 0x14c45534785811a) (w 0x27123c5c9ab188e 0x248c4a28a3d07b6 0xf6e20386ad0d62 0xf641f089d51479)))) (q (q (q (w 0x1b2428483db1722 0x3fa1edc4070d12 0xc8460f880103fe 0x30ec3c2878b10f2) (w 0xa9c20380c3000e 0x1eb413083db0f92 0x213c438885f0eb2 0xf43a382e30166)) (q (w 0x2174416808d0b46 0xe405080f081ff 0x55c03b80790c06 0x19bc44586211196) (w 0xf6c30880ff0cd6 0x3643d68467056a 0x2cc427875904c2 0x168c01e874705c6))) (q (q (w 0x21c442e882d011a 0x1adc33a8c3a8073 0x98401c84d301e6 0x21c4203875904b6) (w 0x20b442e80910892 0xb8c2d1808d0f5a 0x2cc427803d0e8e 0xb1417d40399732)) (q (w 0x27944b283930143 0x18c434883fd074a 0x1cc19a84e710e2 0x1c01c872319d2) (w 0xb8c059884f0186 0x2e6406c808d06ce 0x2f5201cc03d0e8e 0x151420483fd074a))))) (q (q (q (q (w 0x8ba059c08d0a16 0x213c1d080f70802 0x56c31886910166 0x1d1c06c808d00e6) (w 0x26461240b3807a 0xe8c25a8c4309ba 0x1f1c20d8b93082a 0x12c40598723050a)) (q (w 0x217c2a2850b05ea 0x15a204cc08d105e 0x63442781811972 0x205404c887110f2) (w 0x2ce3918b990072 0x3ac343801b074d 0x119c22e8ad90c6e 0xfec26983a50782))) (q (q (w 0x222c34886ad07fa 0x1f3c03d8c870c62 0x101c42185cb1202 0x121424d848d092e) (w 0x6042b4884f0ec6 0x364416885d031a 0x264438803d0e8e 0x2cc5cc8039102a)) (q (w 0x137425940b38e46 0x116422e80bb01d6 0x18c434883fd074a 0xf43a380d902b6) (w 0x21c4059840b00e6 0x2e6401c88150132 0x194434883fb0bee 0x102c0ad8631128a)))) (q (q (q (w 0x26443880b300e6 0x2e6406c8039102a 0x29b201cc03d0e8e 0x1204214842f0a0a) (w 0xe9c1e0804308fa 0x210c343811d147a 0x126424586370ec6 0x118c2338485093a)) (q (w 0x1adc37384d31722 0x1d1c046882d10ba 0x2662038039007a 0x1d8c13281690e45) (w 0x1d1c17189a906e6 0x2c62059c039007a 0x9741318339020a 0x25fc5d183c70a3e))) (q (q (w 0x210c43585291306 0x15a4391806b0a0e 0x23bc36589450df6 0x134435686b10d5e) (w 0x20540b58763093a 0x26433a86550166 0x1d8a035c4070072 0x30e24e809982d2)) (q (w 0x3ce05981751029 0x30c26886b70cea 0xe4035806f0e46 0xc1c04c406b880e) (w 0x200443585cb1086 0x1712037c0fd1202 0x149c2338b9f0c46 0x1a7c28289d909a6)))))))) (q (q (q (q (q (q (q (w 0x121424b849b128a 0x72433886731462 0x20541718b1704aa 0x21740b481750ec6) (w 0xf43a385a3105a 0x26604684070072 0x1be01c806f0f9e 0x141407fcd8f1029)) (q (w 0xe943b184fb02d6 0x172c4218b6b060e 0x240440084dd10d6 0x34bc003854901fa) (w 0x1ac43c806f0e46 0xe401e8747080e 0x135c2108a4880d7 0x29a45b58821074a))) (q (q (w 0x217c2e5886b1086 0x5e407f406f905e 0x24040378bb10a0a 0x2442058075000e) (w 0xe401e874710be 0x234035884f0a96 0x1bc0bb872280df 0x1ae01c806b109e)) (q (w 0x19d401c80f310f1 0x1be391806b0d2a 0x2e4404c88c501f1 0x5dc0b4884f0ec6) (w 0x248c356803900de 0x213a037c72300d6 0x210c183809982f2 0x3f446b886b1002)))) (q (q (q (w 0x1ab432040f38a92 0x1d8c07988791246 0x1c1e7881502d6 0x1a5433a806f00ea) (w 0xe4035803d0e8e 0x179424e809881ff 0x3cc43c80ff1086 0xf3c40a816b0ec6)) (q (w 0x1bec0378075000e 0x1ac34a868f0cea 0x1ae01c803d0e8e 0x1ab44918d1b07f5) (w 0x1d8c035848d1722 0x213c0ba8bef02d6 0x17ea037c03902f2 0x195449189450df6))) (q (q (w 0x1adc35686b10d5e 0x2fbc391806b1722 0xe40bc884f02ea 0x12040ae845c8133) (w 0xff41fd83a50782 0x149c44040f38072 0x1b6c28085531002 0x3cc34a89230caa)) (q (w 0x17c42a487cf04ae 0x121424e80f910f2 0x213c03788430132 0x5e43b1872317de) (w 0x1ac01c816b02ea 0x2660b4893480df 0x1524041824516e2 0xdcc00387230496))))) (q (q (q (q (w 0xe458b836f079e 0x1d1c037881505c6 0x3e406440f3807a 0x3c416d85f1055a) (w 0x400e80290902 0x241430e863f074e 0x217424283d90e0a 0x119c23183c1105a)) (q (w 0x4bc069803d0e8e 0x116405d8a790d0a 0x2e4401c83a508ba 0x1bc40a82e309a6) (w 0x188432d803d0e8e 0xff4339869f0cde 0x3cc335892307f6 0x141430d400180d6))) (q (q (w 0x13740bb8723189e 0xff41d28001109e 0x20540358039011a 0x2514335892300de) (w 0x213a000c0f30ce2 0x765f7840702ee 0x2aaa014c1770071 0xff45d885bd074a)) (q (w 0x19ac51889230a0a 0xa439183cf04ca 0xb8c035854b10be 0xf43a3806f102a) (w 0x23401c801d0002 0x87424385328053 0x312c5c883b1078e 0xff41fd8553012a)))) (q (q (q (w 0x248c4a286150d3e 0x19ac33886731462 0x32617183cf04ca 0x122c5248aa310f1) (w 0x1a7c1fe8b91074a 0x1ac33586731246 0xe400e80011086 0x3c6014884f011a)) (q (w 0x2cc43c80fd0131 0xb8c58b836f000e 0xa442780c90e46 0x1bc40a80011086) (w 0x1d1c01c801d00d6 0x14ca04cc82d007a 0x122c243846704b6 0x2e442698a31078e))) (q (q (w 0x1a7c28283fb138a 0x19cc0788923128a 0x20b404c866b0ce2 0x1bc40a82e300d6) (w 0x4421803d0e8e 0xa44278039003a 0x231c0ba841e8003 0x309452582750aba)) (q (w 0x12c4285854509ba 0x23400088710072 0x320c5a8401d8996 0x2ac39182770106) (w 0x200426e886b184a 0x122c4e48515066e 0xe40aa87ad105a 0x4438850b0a8a)))))) (q (q (q (q (q (w 0x21e400e8815011a 0xf0407b847c8053 0x248c0618ce907f2 0xe9409584850cd6) (w 0x12cc27e85151516 0x13744008c2514d6 0x21e401488430ba6 0x2054171850b105e)) (q (w 0x21c42a285f3003a 0x1d1c01c808d0002 0x292c07a401d807a 0x4438801d09ba) (w 0xa62a286ec803b 0x74046800110e2 0x15145de8b8e803b 0x78c5b3406b8a16))) (q (q (w 0xb1417a859705f6 0x263c0bc81f480df 0x213c4f2896500de 0x21c42a2850b003a) (w 0x23401e80390002 0x2a2a000c82f10be 0x56a00ec8bb111a 0x1ec1fe403d80ca)) (q (w 0x100c24484d080df 0x26628288b6811b 0x180a059c92d1665 0x22cc0ad40c381aa) (w 0x8d2078c0710193 0x74c57d40f383a6 0x8dc0518045004a 0x19540ad81590472)))) (q (q (q (w 0x26c2012c2af115a 0x165c4f240458a8a 0x2804114804481eb 0x3fe0ed878c81f3) (w 0x19d41b9802506e1 0x600087e8804b 0x30e2095c407124d 0x95c444415d866e)) (q (w 0x7d60988b6083b7 0x2d7a10ec48b08e1 0x8a62e981330176 0x12fa10fc21f13a5) (w 0x8be245880d0926 0x59211bc4090d4d 0x2bbc59f42a79702 0xad635186e8855b))) (q (q (w 0x16642e082c10bd5 0xcd61e3886c85b7 0x36008800d17b5 0xbec58e81b90a81) (w 0xe4e07d847286cf 0xbe617c82f3182d 0x269a1d0c5c90af5 0x15141c443db8b96)) (q (w 0xac46bb43898a16 0x145c4958028882b 0x44c41188ba8053 0x135c20083fa8837) (w 0x343c31884850d22 0xc2a224c3c702b2 0x131c3fa449791ee 0x954518449b9a52))))) (q (q (q (q (w 0x12d613283708963 0x18ea25fc2650aa5 0xabc19981d300b6 0xdc411c80950aa6) (w 0x186436d815d115e 0x1a5449186750caa 0x57624584ce80b7 0x16f20e9c5450ab9)) (q (w 0xb3c11a433389e2 0x131e33a865506e6 0x334a27dc07b1989 0x2842e2450185e2) (w 0x122c5c840a18b7a 0x145606082a48a0f 0x11d22a0c40f09a1 0x17c45a94569891a))) (q (q (w 0x6e42cc8b828bcb 0xc6437e83168b33 0x17ee6c187d68bef 0x8e411d8d311629) (w 0x15a608485688c23 0x11fa20bc4171309 0x135a029c47b00a6 0xcec2ff46198802)) (q (w 0x13b4273433b8672 0xc2a276c88b1246 0x284230dc6fb18a2 0x1c844348c7d078e) (w 0xd241a6885a8c3b 0x47c091869a8c43 0x18ee486885a8c47 0x190643784930ebd)))) (q (q (q (w 0x1ffa32dcd450f11 0x8d2337c8410226 0x23dc6a1423584aa 0x1a2619087c88d0b) (w 0x235a303c60713b1 0x1c645af46a38a92 0x1c3a353c00f0266 0x181c61c46c9816e)) (q (w 0x1ba61718b308c0f 0x46e1a7811b0635 0xffa376c34f1331 0x2ccc42946fd80f6) (w 0x9944498a048e1f 0xfc61f888408e33 0x2c8a391c2551305 0x113421f47478a8a))) (q (q (w 0x21d412a8818887f 0x1d665d5877a889b 0x1d8e643892d0df9 0x21323c2cb2b1019) (w 0xd5a3c5cc7d17b2 0x13e43ae478d8916 0x1fdc41c884b10a6 0x14a440844f9928e)) (q (w 0x15542a7844d04aa 0x1e0c03d83f0889b 0x9f21f8c8750ec2 0x3e22a7c5451282) (w 0xff20ddc1bb18a6 0xed407f47958816 0x1e5e1e089ae876b 0x26ea3ccc3891055))))))) (q (q (q (q (q (q (w 0x169401c46858d0a 0x1eb60968d508073 0xe823dec5d312d9 0x173408d43a18b1a) (w 0x1bb62e686ec8237 0x34823e0c39f1261 0x17246ad47c38a8a 0x155e2e985568f8b)) (q (w 0x2b6a0ddc3890375 0x2f0455a47cf8a92 0x12f62e884bc8fa3 0xb4a10ac5d10429) (w 0x173403542d38926 0x8a6007822880d7 0x2c023f4cc411505 0x6fc00648018176))) (q (q (w 0x6fe2e986a6801b 0x2dfa2a7c3890a9d 0x174428c40138026 0x13b603984ec8a33) (w 0x1aa1b4c36907b9 0x3c009406b8712 0xf762a28c308027 0x2aa195c48b0655)) (q (w 0x224c0ac40ab86ae 0x1a1abc07104a6 0x153c4a746a780f6 0x35aa2a7cb93008a) (w 0x2cc0ad4815826a 0x20b62b984588167 0x21b2196c32d15e9 0x21ec3b2884513a6)))) (q (q (q (w 0x2fc41b6886c905f 0x21ec3b28725108a 0x81e103878886db 0x20f64298179031a) (w 0x2402421c0750e41 0x99c5c2484f8b9e 0x215e2948a7c84cf 0x44c508485d880e)) (q (w 0x1c9a42fc8391292 0x1ec03a878902ea 0x217e42f871c90d7 0x8b2438c3050afd) (w 0x3643ee422d8b1e 0x74440248778e76 0x21e63c4886f108e 0x7360e681dd06a9))) (q (q (w 0xd563a485a30e65 0x1f3e3e781e515c9 0x11ca443cc83000d 0x1874420453f8a7e) (w 0x22260898bdc8c3b 0x224e60d8d2302b1 0x229e21d82a10b05 0x106a454c89b1179)) (q (w 0x211c402886f078e 0x217c3fb48b38f12 0xe2a42fc77b1096 0x2ed4423438b809e) (w 0x1c3e43a870f116f 0x213438e8bd91421 0x122c0ef48c78ef6 0x77e6538ca903de))))) (q (q (q (q (w 0x20e442583c7118d 0x31a411589e6918f 0x7bc1e3851e919b 0x2ccc5ec48d7994e) (w 0x1ba439e48e987f6 0x147c53383fa8dd3 0x241e19385fc91f3 0x1a493ccc317bd)) (q (w 0x1ba43ef492d83a2 0x24c603d87828dd3 0x1adc33a83731235 0x24ee2138a34926b) (w 0x235a2dfc2f30b7d 0x24fe26886ad0d96 0x24cc3aa83371009 0x25465f0880a929f))) (q (q (w 0x1ffa4a9c4071025 0x10146234957880e 0x17fa4b4c4cf09a6 0x75c2ef82b30432) (w 0x1e1a10cc37106de 0x85a176c72b05da 0x301422d42178766 0x127c58843b393a2)) (q (w 0x1dfc01884a10bbf 0x25b64c280308eff 0x1d4c3888cdf0fc9 0xc4610496f8fce) (w 0x40c614875492e3 0x1f724bbc9d70fea 0x102c25f498f997e 0x264e12a8552897f)))) (q (q (q (w 0xc24caca691041 0x5a439249999302 0x8cc324499d8eca 0x8c0838105041e) (w 0x2dac5d185231306 0x248c47786cb128a 0x14a45c886ad0d62 0x127438b87210f16)) (q (w 0x1ab45f483c70e3a 0x1c843c58b91060e 0x17443d3871d093a 0x41638885a50002) (w 0x1c1c08182b513a5 0x4140bc818b0e16 0x149c4db41058e22 0x1a45b684010ab6))) (q (q (w 0x151c13a8691048a 0x2e8c00387210d4a 0x4240f681f70d42 0x41438982d3065e) (w 0x2e4a082c493078e 0x329438882cd037a 0x1c8433a860b0dc6 0x2e8c35085270d52)) (q (w 0x124c1e38109136e 0x41e0828715066e 0x6f65c983ed0089 0x252107c5b11879) (w 0x185c34f8541028a 0xb041b54145881e 0x31a448583611882 0x205c173836e856b)))))) (q (q (q (q (q (w 0xb9e3e18ce08583 0xad21b0c22f0a99 0xcfc66442b5919a 0x1042158c4c8a83) (w 0xfe45d184710046 0xf1c49188ef16da 0x173c2e489508047 0x204c59689828083)) (q (w 0x94c03880248c93 0xdbc1258cbc92a3 0x6d44c649a386e6 0x26366738c0a836b) (w 0x19742d080d705dd 0x6ac30788c10c02 0x2692177c0a50552 0x1f840fd82ef00e6))) (q (q (w 0x96412f87d90f1e 0x198c3048a048cbb 0x1976193865d0616 0xbbc2fc82eb01bd) (w 0x564184806d014a 0x7ec0f9888b0cbe 0x19741b88ac70cd6 0x1f643c787e1064e)) (q (w 0x19ac4458a0480db 0x7ec036836e83f7 0x2594610406d864e 0x16a431c41fb8ac2) (w 0x90a177c2dd03f6 0x35b43c881cb146e 0x11dc3ee85cf086e 0x176c2ee851d090a)))) (q (q (q (w 0x2b417787eb0b5e 0x7ec000829b013a 0x183c3f386570a8e 0x97c13282dd0bfe) (w 0x7b40f982a90496 0xc2c1848a9106de 0x23d449486fb0cd6 0x1b40ab862d1116)) (q (w 0xd5c00387e10f1e 0x18c0ab406d864e 0x18e193806d18d6 0x1b607480e70d71) (w 0x2bcc16482c70635 0x2b621b85cf08fe 0x303c0568d1317a5 0x1b94073806d025e))) (q (q (w 0x2b62d280010b46 0x20fdc90112d5 0x22ac0b2425f97a6 0x2b34000429b81ce) (w 0x1ae2163c5a50553 0xb0208bc119022e 0x5d40b78817064a 0x1ab426884090e4a)) (q (w 0x15a435488ef0cea 0x168c43683c7091a 0x1bca160c0ad194e 0x205c20a8bf100ce) (w 0x1bbc0bc81731952 0x45c65682c1123a 0x3ec53c8d5f1006 0x21b42d2800102ca))))) (q (q (q (q (w 0xbbe0568ca70b46 0x205c59684c70d51 0x109c0bc817708ee 0x200c6618af3036e) (w 0x21b41e385a50002 0x1c0568ca70b46 0x29e46af8117036f 0x17c42a485450536)) (q (w 0x40b280fb05de 0x2a7208bc5a30b4a 0x267448e8d2d0d22 0x5040b681690d4a) (w 0x21b41e381b708ee 0x15140568ca70b46 0x2bcc2138549000e 0x6de2d280010be2))) (q (q (w 0x4244ce82571169 0x1c6618873036e 0xf1c40185490a8a 0x2b465385a310da) (w 0xa6e46f8a8a836f 0x24743778ca91a06 0x5b40b48817082a 0x1694000876502d6)) (q (w 0x200c07180ad194e 0xbbe07381b70b46 0x10545f880671351 0x1bbc0bc8ca9102e) (w 0x50408482c1123a 0x169400081b705de 0x38c43680ad194e 0x168c401811701ce)))) (q (q (q (w 0x19e2d28001137a 0x5dc48e848d0391 0x329c2d18725133a 0x1d45b64141815a) (w 0x248c0a081b78816 0x2b46538b170cd6 0x1aaa0a0c5a310da 0x24743928cad091a)) (q (w 0x246c0bc817502d6 0x151400388730282 0x38c3a480670a92 0x168c4368117078e) (w 0x3402033c0ad194e 0x5a440b84150536 0xb043b2816b02ce 0x1bbc63b8ca90b46))) (q (q (w 0x2b42d280010a8a 0xb1c40141178b46 0x186a08bc5a3022e 0x19b4084865f11de) (w 0x26a419b88030cd6 0x10546568bf1159a 0x5e40b9816d102e 0x1bbc6548117123a)) (q (w 0x329c2d280010a8a 0x45e2d1886d015a 0x5064808141000d 0x1c9457f8ca90b92) (w 0x205c3a48415195a 0x5e40b9816d02ee 0x2b465385a50002 0x168c08b887310da))))))))) (q (q (q (q (q (q (q (q (w 0x21cc0a087488393 0x5062d18817022e 0x59465680fb0555 0x2b465380e302ce) (w 0x168c08b887310da 0x1a14dc1c9123a 0x32b4480848d0286 0x5040ba816b0e4a)) (q (w 0x329c2d280010b92 0x24742d1886d015a 0x24fa0a1c29b0392 0x168c4368529081e) (w 0x272c2e888028557 0x5d440b8141082a 0x31dc29482ab0e4a 0x247414d81431952))) (q (q (w 0x2b42d280010392 0x21cc03384d910da 0x1bba033c5a3022e 0x324c40b41418a92) (w 0x17b433a8881063e 0x14429386951006 0x102c12b88f916da 0x1c1e381770e4a)) (q (w 0x2b465389010062 0x19c03485a310da 0x50e2d280010b92 0x7b408d8d591959) (w 0x248c36686ad17be 0x329c1e38b330d1e 0x1a42d1886d015a 0x46e0a1891d00ce)))) (q (q (q (w 0x1a3c36681fb17bd 0x50c48e811b1666 0x21b403383c700d2 0x17240568ca70b46) (w 0x1ae208dc5a50002 0x169400085a30fa6 0x1a2c28d88e48287 0x1c94003840b04ae)) (q (w 0x1a403e80850393 0x12cc04081c883f7 0x46c26c81fb0286 0x21b403383c700d2) (w 0x46e0568ca70b46 0x408d8d1f19f9 0x1744453411b8b4a 0x26bc46184d91006))) (q (q (w 0xe941ff868f0d9a 0x1b435c843b08be 0x20c040807d000e 0x403383c700d2) (w 0x2b4653886d0b4a 0x45c439811b1952 0x5ac5f8406d8b46 0xe4404e842d08e2)) (q (w 0x289c04385090d72 0x246c003867f0d86 0x1afc31e89290db6 0x248c131826504ae) (w 0x1a2c26d81fb0d1e 0x1c9420588f916da 0x45c439852900da 0x1a41e3811b1952))))) (q (q (q (q (w 0x2b4653886d00ce 0x19e2d285a30f0e 0x1694036c7d30001 0x248c1258ab2815b) (w 0x15241fd8b4309fa 0x6740d781ad0816 0x1af45b781a316aa 0x50e48b808b015a)) (q (w 0xb3c0bc837306c1 0x312c4c182391096 0x1b6c356866b04ae 0x6b61fd86950caa) (w 0x1924082816b0e11 0x152c0d6871f0e46 0x135c3c541058db6 0x31cc38441ad8802))) (q (q (w 0x153411784930c82 0x248c36d817902da 0xc42a581ad07f6 0x175c2d2800108da) (w 0x91404281428393 0x136412581ed0966 0x15244d789830a46 0x1a3c366884b0da2)) (q (w 0x41400385d70db6 0x152c0d683fb1246 0x1694000846d0062 0x248c35685070392) (w 0xc42a581ad07f6 0x4162d2800108da 0x20620a1c48b0a99 0x5e400381c9962e)))) (q (q (q (w 0x1edc3a580fb1226 0x109c1d5817308ee 0xad422d845d10a6 0x19d42d280010fa6) (w 0xfec34789290d2a 0x11b4018854b035a 0x5920fdc5a50002 0x1a2c29383f50716)) (q (w 0x244c02f800704ae 0xe8c23b87b701f6 0x109c21883ab0752 0x1174393886716c6) (w 0x1f4c15a854d08b6 0x4140fd84cb0846 0xfec3478929122e 0x11b4018854b035a))) (q (q (w 0x41603385a50002 0x2d8c0b583cf1031 0xad4393874b1722 0x248c35686950cea) (w 0xc42a581ad07f6 0x7ee2d2800108da 0x201440c89330969 0x17cc2e8817902da)) (q (w 0x439388530a92 0x169400081410b4a 0x8be15a80008283 0x5e40e4429b8b4a) (w 0x1c14d88530e96 0x1a5433a81fb0282 0xc42a581ad07f6 0x5062d2800108da)))))) (q (q (q (q (q (w 0x8e41678cb51021 0x5e40b688831306 0x72600385d70a96 0x21fc0fdc9831095) (w 0x7262a581ad0392 0x171416e83731021 0xa6e4c185550a0a 0xaae38f82651021)) (q (w 0x14a429181ed167d 0x5e414d824b0556 0x31644bd429b82c2 0x91c122880d0583) (w 0x1524424824b04ca 0x1c743d1808503f6 0x16940008bc10536 0x39c074868f0d9a))) (q (q (w 0x195449186db0392 0x6b41fd86950cea 0x38c0a085070a96 0xfec49186ad020a) (w 0xc4033854b035a 0x4162d2800108da 0xad453c81cd0cf1 0xe2421283ed0746)) (q (w 0x315201bc545006e 0xe8c01b8a4b0ade 0x2e4c02281bd0a76 0xde4f780310712) (w 0xe8c1dd882d1495 0x2820a0c5450f5e 0x279417385731482 0x78c285892b0dae)))) (q (q (q (w 0x9ac5f641c992ca 0x78c0e484fd07ba 0x24ac36b89650a8a 0xda0e4cc410a16) (w 0x279462081c916ce 0x45c1c4850b1282 0xde2a285a50002 0x25044f2892b0281)) (q (w 0xe242a28bcb037a 0x2fac3a341178a16 0x15bc3d3414197da 0x78c0a0826b07ba) (w 0x279436b892b1882 0x18a0e4c50b12ca 0x72408b41fb8226 0x329a0e4c5a50002))) (q (q (w 0x17242e78ca903f6 0x20fdc5a50002 0xb1e2d2829b9a3e 0x268423f83a914e9) (w 0x1d94653843710fa 0x18c07d81010226 0x9d4392881703f6 0x20cc01b878704ee)) (q (w 0x1694000886d10c6 0x7241638ca90b46 0xbbe6178ca683f7 0x2c44332435794ee) (w 0xd5c1cc839b072a 0x218c41985a50002 0x22f432788f50a1e 0x168c436878700e2))))) (q (q (q (q (w 0xd5e18180370392 0xf041ab86f705dd 0x22f432786cd0a4a 0x246c142872500e2) (w 0x7ec0038cc3052e 0x136443682c71952 0x1e1c18185a50002 0x92c01b85a30392)) (q (w 0x30bc0478ca683f7 0xa0413d87251672 0x330c330891b050a 0x16940008d1f1952) (w 0x168c0e487870606 0x1c0fd824b006e 0x31ac1938ca88503 0x329c0898a051a3e))) (q (q (w 0x1c9459c8817011e 0x9dc138826b04ea 0x169400081fb0502 0xdc2d181c90f0e) (w 0x9de1938c6a83f7 0xdb43c681851239 0x281413b891b10da 0x1e1c65381130e4a)) (q (w 0x72465480370b46 0x168c0c0882e8503 0xb5c6248244850b 0x182c45d889500d2) (w 0x151414286a9115a 0x1e1c653811303f6 0xa1601b85a30392 0x225416b82d10de9)))) (q (q (q (w 0x205c163c32704ee 0x329c0898281050a 0x32a401b85a30f0e 0x437782818392) (w 0x2472142c5450b4a 0xb4c3b2818503be 0x44c181886d1986 0xdc3c38007194e)) (q (w 0x77e0e48ca90b46 0x1e1c08982771175 0x32a40ef85a3102e 0xa14003807b1a3e) (w 0x1e1c65385a50002 0x77e01b85a30392 0x10dc57e88ab08fd 0x169400081df0b9e))) (q (q (w 0x2dc37241df8606 0xa162e7843708fe 0x35b41428bf50d71 0x42d185cf086e) (w 0x2e449b42858b4a 0x31dc2c987c50bd6 0x116422d83a50276 0x1c9429d841d123a)) (q (w 0x20cc18184011422 0xf1c3c3811310c6 0x168c2d2800110da 0x72401b8285194e) (w 0x74e0fd81d28277 0x1e1c1428895194d 0xbbe01b85a30392 0x18b43668a1911ad))))))) (q (q (q (q (q (q (w 0x13c422f80d305de 0x13642a2813b03a6 0x7240fd81df050a 0xc0c14089268277) (w 0x329c2d1886d09b2 0x1b340e481df050a 0x409d85c90c5a 0x34c22d413b8b4a)) (q (w 0x44c09d815683a7 0x1e1c0e98285194e 0x4ee2d181c9006e 0x1c9446b853b1431) (w 0x106c35280731206 0x1e1c2a283c71112 0x21b426c88631066 0x77c1428ca70b46))) (q (q (w 0x109c0e4803703f6 0x1694000813b0862 0x2574278855c8277 0x7ec2a2830310fa) (w 0x4ec01884370b9e 0x298a0e9c5a50002 0x24740698cad0202 0x30d420b845b14ee)) (q (w 0xdc3c381d30802 0x4ec0188437090a 0x168c0e4883310c6 0x170201bc5a50002) (w 0xc142c0413b90e2 0x4ec22d41d38b82 0x116a09dc4310b1e 0x77e218858f03a6)))) (q (q (q (w 0x7ee28b88b90b89 0xe842be843b126d 0x2252140c58d0b92 0x4bc0d1428581b2) (w 0x1b944d080e901ce 0x1c9a177c5cf086e 0x2a2c1b9887504ca 0xa061408c68860b)) (q (w 0x10dc57e80e708b5 0xd86377885286af 0x5a43c58abb0e39 0x20e4426860d128e) (w 0xd84425880d064e 0x5a438d436d8a92 0xcac55d88570eb6 0xe2e1938549080e))) (q (q (w 0x1a404183c70209 0x20e0aa8b030f42 0x2ff45b1816b0081 0x40aa80670716) (w 0xd5c29489010b4a 0x1062d280010606 0x28410084f50491 0x29042c8826d001a)) (q (w 0x152422d845903a6 0x360428c410c9a 0x204c082cc5904d9 0x1aa416e86751516) (w 0x109c2b884710b82 0x122c04283c7001a 0xdc02088410d36 0xd5c2a487d314f2))))) (q (q (q (q (w 0x19342d280010606 0x5540338c411202 0xbec16181528083 0x17c0b3816b163a) (w 0x170418387670232 0x1edc00685710062 0xdc0208875108e 0x19341ab87d314f2)) (q (w 0xc0c0ef83a31202 0x19c2a48a4f1882 0x16940008bc102aa 0x91416088108083) (w 0x19d41258a8b0bde 0xb7428286b701a2 0x15c42e085bd1722 0x334435d8085001a))) (q (q (w 0x1f4c020886910de 0x152401b8bc114f2 0x1694000830306ae 0x5540338c411202) (w 0x1c6c08387088083 0x994155872700bf 0x10040b6820b1462 0x4141b684d702ee)) (q (w 0xd5c01b80850062 0x152462083030c9a 0x170416e84270082 0x42b885bd0a0a) (w 0x55403389010b4a 0x20e04186ba820b 0x29e43e98549020a 0x418183571782)))) (q (q (q (w 0x124c0cc41058b4a 0x1d8414383050212 0x5e40b681771026 0x41443a884d1082) (w 0x109c2b885c105ba 0xc0c4808357006e 0x1694000815500ce 0x20c34d40418082)) (q (w 0x1f4c2a48041001a 0x5540338bc114f2 0x41818357006e 0xccc22c400d8b4a) (w 0x24042bb856f0083 0x41643885c28107 0x152437780830019 0x1694000815500ce))) (q (q (w 0x10c45ca81de801b 0x2bf417780528107 0x116208cc4370b9e 0xdd20ccc3a3045a) (w 0xa9a0e9c7eb0562 0x173448741df9312 0x118c2338b68845b 0xf0424289f484db)) (q (w 0x11ea143c48308fe 0x222c1e086ad195e 0xa1c07d81590f3a 0x350c47b8cdc854f) (w 0x30e06187048557 0x72160c50b178d 0x1cc032401d80e6 0x35e420c406589ce)))))) (q (q (q (q (q (w 0x20cc242886317e2 0xb742d785c10587 0x289c37386751352 0xcdc29485db0b0a) (w 0x16f416143339afa 0x161419985050b56 0xcdc2948d7d0bb6 0xbb46bc882e8587)) (q (w 0x10640c4817709aa 0x175c4d4883310c6 0x2f0420c42ed91de 0xcce2de8c410b1e) (w 0xccc17685b31351 0x19d44a28a270a0a 0xb0c38186f90dfe 0x14142e282b08587))) (q (q (w 0x25141b78a2705ba 0x35f438186ff0cea 0xb0c26b84850312 0x19d463042b1866e) (w 0x11d429386a90ab6 0xc9c24989b70212 0x333c17f8b508587 0xc2176c54704ea)) (q (w 0x352c52442ff90fa 0x135c22c844b05fe 0x45428d2485ff 0xbfc1d489850062) (w 0xbfe39c874109ae 0xcce00085a50e65 0x178c199894106a9 0xbfe39c874105fe)))) (q (q (q (w 0x10bc4d343579a3e 0x128c26b8b9b0822 0xbfc39c87410b96 0x2e6c07a8d2486db) (w 0x1ce43a08a691042 0xd5c1b6800105fe 0xd5e2d2800085ff 0x1ccc1b6c9010ba2)) (q (w 0x4a453c872e86eb 0x594005808a8717 0xdd458780910716 0xe444e6872e8723) (w 0xe2e587838b02ca 0xe2e1c581770e0d 0x1b6c4c18d890e95 0x4491805b1332))) (q (q (w 0x1ccc2d28067140e 0x9540aa873f0e5a 0x13c0b0840b0e6e 0x8e202dc12d00d2) (w 0x226c3388161896e 0x102c04a86130c2a 0x1d4399873704aa 0xbfc3a2805700b2)) (q (w 0x19d432a816080af 0x102c03a83fb0d2a 0x1cdc12a80570782 0x15e39982ff0e8a) (w 0x102c03a8b6d0e75 0x131c00086951302 0x1d0c39982550b4a 0x16c02b81ed00aa))))) (q (q (q (q (w 0x5dc383816d0e52 0xdd4398838b025a 0x15e39b82ff0e8a 0x16615a89671255) (w 0x9543a182970e96 0x3403380010e62 0x1d1439c87410b4a 0x1cd40aa873705fe)) (q (w 0xc202bc73300ae 0x14444b6405b8bbe 0x58619384851afe 0xf0407d89810e75) (w 0x19ac2768719003a 0xb7420c836f0e0e 0x1d042de85c50b1e 0xccc02b872b0e72))) (q (q (w 0x1cd419382ff0e8a 0x1c1a00ec4d70e6e 0x20c4e7841904ca 0x135c200801d0a0a) (w 0x1d0402c874b02c2 0xccc39a87370e72 0x761aa82ff0e8a 0x1d0a041c327111d)) (q (w 0x55c31686fb12fe 0x1d14350874282c3 0x1d2c39d848505fe 0x117406981608667) (w 0x1d0419989850752 0x1cac17f87450e72 0x5863a5848500ae 0x15c199c0390e65)))) (q (q (q (w 0x1b941148b8c86eb 0x1ca4081873b086e 0xe2e00e80570e56 0xe2c1c8c4a50061) (w 0x1ca20b0c16106ea 0x1cdc0b083370722 0xcdc394819b0e96 0x1ce43a0874b02c2)) (q (w 0x1ce44ca41618e6e 0xc40b084a30e82 0xd520b0c1610946 0xad61ba8161056a) (w 0x1d140c182b10e51 0xad43a5873705fe 0x1d0c0b084d70802 0xf1c5fc873a8563))) (q (q (w 0x994039868b0782 0x14a41588707031e 0x1cdc17f87450e86 0x1d2c00e80570e56) (w 0x58415a84d70802 0x1cea00ec0570666 0x5e419940579276 0xddc3644161803a)) (q (w 0x10dc3728b8d177e 0xd5439c8741130a 0x5842e8801d02f2 0xc20c7c1610062) (w 0x1eac58842b19b26 0x10843a18cdf0e76 0x1ca4383872b02c2 0x61426b818d02f2)))))))) (q (q (q (q (q (q (w 0xbfc3a28741031e 0x21f402b4161803a 0x18b41d2892908b2 0x1cac0808a05125e) (w 0x5e4394874b0e0e 0xac40c28d89031a 0x1cd400e87390e82 0x1ccc1ab840102c2)) (q (w 0x4dc4cc803880af 0x117422c80bb01d6 0x1e7449783c1074a 0x1cac20580730202) (w 0x6340bc87290e0e 0x1d1402b84d7030a 0x1cd400e873305fe 0xe639988fd02c2))) (q (q (w 0x15e24384891209 0x2ee25684a91621 0x1cf209bcaf70001 0x1cc388418f8072) (w 0xad603987248563 0x58217fc5d10001 0x36401c41618316 0xd56251847e8667)) (q (w 0x142c1ee850109b9 0xdd62c1800086af 0x17da1bbc6ef0001 0x3c21c5c5cd068a) (w 0x16541a940f184ae 0xa5418443918b92 0x235400043298652 0xeee01889e6872b)))) (q (q (q (w 0x21e7c7770001 0x30459e44118afa 0x502060c5d316be 0x21a207cc0f90dae) (w 0xac46164417878e 0x12a616a830c8837 0x2256c1750e21 0x173c0004437886e)) (q (w 0xa7e14f8000896b 0x225bc5910001 0x15fc00044d58af6 0x143e45f800089db) (w 0x226ec56109b9 0x15dc00045178af2 0x156e2b980008a37 0x2152c5610549))) (q (q (w 0x163400045698b92 0x10c621880008adf 0x221ac4350001 0x10ec000443d887a) (w 0x15ce2ba80008877 0x17522b8c5710001 0x163c00045758ac2 0xa8615080008aef)) (q (w 0x25522bcc9810001 0x26f4000457b8ac2 0x15fe4f380008afb 0x22c0c9bf0001) (w 0x1eac00045838f82 0x163e2b08a488b1b 0x22c8c9410001 0x27e400045938ed6))))) (q (q (q (q (w 0x16ae3e680008b2b 0x22d7c56114d1 0x15841ce45c390fa 0x17264fd8000873b) (w 0x22e7cafd0001 0x2b8c000408f811e 0x17562b08b0c8ba3 0x22ebc56115f1)) (q (w 0x15843f445df955a 0x11e62b084788bc7 0x22fbcae10001 0x2fd4000436386c6) (w 0xb2616480008c1b 0x2309cb7b0001 0x250c0004397872e 0x186e60780008c2b))) (q (q (w 0x2324cc330001 0x31a400046578dca 0x198648580008cbb 0x3082009c0130001) (w 0xc400046638ac2 0x12f625e80008063 0x2332c6f70001 0x1b5c0004215842a)) (q (w 0x19fe58880008cf3 0x235ecd910001 0x158407b45198a32 0x13fe2b084fe81ef) (w 0x2361c5611535 0xe3c00043a18742 0x1b264958000871f 0x2baa36bcc590001)))) (q (q (q (w 0x15842ce46e58ac2 0x140628080008b3b 0x22a7c54f0001 0x6ec00046ef909e) (w 0x1bd669f80008377 0x10fa37bc56114c1 0x162c000443f8ac2 0x1bfe3bf80008b17)) (q (w 0x2383c8cd0001 0x229c000436b86d6 0xa0614080008e47 0x208cc1190001) (w 0x27bc00045418a82 0xd861b080008e53 0x20ccc1990001 0x4ec0004105820a))) (q (q (w 0x1cb647f80008277 0x228ac5610a29 0xbbc0004117822e 0x66e2b0819a85df) (w 0x202dc05b0001 0x2ec000405980b2 0xe461c880008177 0x21ddc3bb0001)) (q (w 0x189400040f981f2 0x21c07481de8003 0x179462a40878a92 0x2f2c5f28ccf03c2) (w 0x252a0efc54704ea 0xe7420f41e18366 0x15742ac82ed07da 0x151c0b8817502f2)))))) (q (q (q (w 0x142c33142ed84ea 0x247c0f0821505da 0x151c13a8bcb03be 0x25c18d41df97c6) (w 0x3020f0c2ff0bee 0x2dc42e985d50bae 0x85617f89008183 0x248c01183b116d5)) (q (w 0x134429486ad1932 0x1f743f387e50fda 0x16943ec878f0fbe 0x1e2c0b580c1128e) (w 0x77c07e817902ea 0x169456f4023842a 0x6c2060c023010e 0x68c1c885d1072e))) (q (w 0xc4459f41df85fe 0x99c48b837502c6 0x31540ef81a3071a 0x4a409680c105fe) (w 0xb1c0870046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136901345615986),(2,36271648783038509220282407),(3,1425454),(6,96217938223159),(8,1026919682631073931),(9,8781636564172909142130),(10,1026919682631073939),(12,657604719695413264),(14,123707944271896),(16,91284746309640615218200616),(17,869297544165056666),(18,8782530966338704686193726175043598),(20,139104932995241),(21,127242025229758921382625287),(23,130857051480199),(24,14832844914),(26,8458787380978076171463203540525082),(27,16173719607),(28,15100739608),(29,1292595219824869423),(30,1504359511073480718),(32,136905574080722),(33,55497419007053436558229601451265015874),(34,136905372598448),(37,71938244396500788295458962),(40,32342123342433154566053902),(41,619036518643388704525888225426),(43,117269494288334069109948482),(44,9335174022963675021426),(45,1026944424931328114),(46,66498041301226114029617291),(47,65892213201735360400810000),(49,37782879758955349006303249),(50,1504359511073480721),(51,16643448862),(53,1130540411842420905),(54,10671513714),(55,1504246260704862239),(65,114859759901061978576658491),(67,102816082550919),(70,193520556793933),(71,124259512262770),(75,7158178969948368552070),(76,8596691698438763839505),(80,1121523863450353816),(83,34458075608697675058839575),(84,52174511276858908223245567086349860904),(85,2170458015767001554963035999928337),(86,10671513655),(87,127242468005662085500534803),(89,4169401050506224386062),(93,1026942225773469810),(94,1126003273486385299),(96,869297544165056627),(97,136129065463146919049809389030130734678022),(98,85837127803408787347546131),(100,1771099123350428106766),(102,229),(104,508963939007823920),(111,14462490561363849658374),(120,4169175852932669816849),(121,11142090152090762821673),(122,139104932995285),(123,1135044011469987955),(124,9187564041575838580850),(126,16980074671),(127,36271648728984866989113378),(130,619045284278017206660703117426),(131,43525941674080269544693776),(133,117570471193471488694116358),(135,117570471175457090184601610),(138,37783101309053562094321711),(139,136905372336242),(140,66499000676049078054961266),(141,139104865214519),(149,508960090112966670),(155,124259512238194),(156,981871590655615111),(157,1126036810335993970),(158,878304192523108507),(159,1085491219483205826),(160,9187564041573959565480),(161,5534586225398708256782),(162,1062186709440144928164131512334),(163,14020088509750529499165),(165,193521630584920),(167,119857371242526),(174,1585335794821455960),(176,123708011667480),(177,878308042760118431),(199,10201333784),(202,166029410197518),(203,68008940249245578827325471),(204,619045283687622313812600307826),(205,8412728729036769173619),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(213,14905419600110310195234),(214,131956160462929),(215,873793445264703622),(216,873797843311214726),(218,1080969475833340048),(219,12322934006825852723217),(221,1121528813467312242),(222,136905372573872),(223,120409074024595),(226,1589829498441433102),(227,1324087979945549830),(228,16712081463),(230,1135039608926822534),(232,34458333872108710631170079),(233,5030413953260732049203506432098352),(236,1080987064260730976),(237,11142342353119804121105),(240,58639839069350577686233202),(244,16712106153),(245,1288059733152096281),(247,2031722),(250,990912328102273183),(253,1121528814340014249),(254,10994520702001000833034),(259,1134993977180651535),(260,95669055742090),(261,76171182054767300943806523),(263,1621353596187115559),(265,7383693401798483610300883088785451),(266,12550791282),(267,3166841946426044148030950735741819418986127386),(268,7870515857365382719099762832277538),(270,12765709902292852555850),(271,37783101309056862373797917),(274,136905372442797),(275,10551947467966604615705),(276,120409073836179),(278,1139516821147631770),(279,139104932823154),(282,11142342363015744405542),(283,436899746356011022),(288,75259801672071070236409903),(303,15973703794),(310,282280555681626284707690012697),(315,10588994084000791715866),(318,75264524673627466696597649),(319,869293696008462448),(320,9335174021863827783794),(322,10551947470167238500377),(323,75565944345659198856101902),(325,10552618560944052502575),(326,106696890622551815101317200),(328,34155733486824979280683033),(329,11585118260682304167978),(331,37782879758955350617096239),(333,16980516978),(335,102816485367922),(336,102816350888050),(337,102266662445202),(338,98968060182643),(339,75565944345627861633458190),(340,16174768242),(341,4611951758295274070030),(342,623979815212848661163731550350),(344,79168461332495),(345,14020966716625669070901),(346,1116971880478400527),(347,517249969341432039186687935647780430217282),(348,128150416794022560659816468),(352,9298280541963953766571),(353,4888650036807507129029536399187997),(355,37782289463144991911305242),(356,134155586986098),(361,4612167953619255377949),(365,1139548161390117045),(370,940906973449711062665287909435),(371,9298244505467333542065),(375,1022437525694963826),(378,139104932995265),(380,9187505471138766872729),(382,136352328261784),(383,16845856882),(384,1441187618644942865),(386,96723363809126563359187000),(387,4169446099150908645405),(404,11585073224685896048666),(405,71935698462054451558178876),(406,14020088509751536082989),(409,1013393482733314071),(410,136347495653451),(413,117270416639030957860732957),(417,19647073926784454857244686),(424,869298643206905910),(425,9335178535360402038965),(426,9335178524913632428186),(427,9298280541960933908654),(429,2434178864865653355518960026845218),(431,626473225306158197038409457805),(432,1071979864938922080),(433,1139547610090455154),(434,9298023808193931870364),(435,42041886290876556768955118503652032664),(436,284361177655804617240852458975203837999482091549876258),(437,76473745596093685287944306),(438,12550791223),(442,1126024165750882418),(443,16980492402),(452,16712081603),(453,9334921798841399623852),(455,137455329632370),(456,1139542660073562226),(457,1558330689396105298),(458,9335178538107167719538),(464,1139547610090717298),(467,179225227747334),(473,945842793569402910),(474,36271648769517263635447842),(477,1139547610761871474),(478,106692315775975039995224123),(479,940939013525403965817992208413),(484,7017998479299053705291418459914246),(485,711652314142883979),(487,76171551124775457265172594),(488,9224358440635515224202),(489,138554573168812),(493,1139531666702352588),(494,1135044011470110894),(495,37782510941179012280967216),(499,1126030213669077197),(504,76171182054748609246527535),(518,13578388967448719925321),(520,1126034062429274226),(522,136352327991353),(523,131948912271435),(524,8412728724089973784721),(525,12323073609617470046239),(528,131955691233424),(529,131956429430928),(530,123159598211216),(532,13577366650333239771233),(534,1522279351851835410),(536,14295916658),(538,120410819158130),(539,14698569842),(541,14161174642),(542,120410684416114),(543,1103501769634365555),(545,1071953479747092526),(548,8301516768359286521870),(550,911200040095977512602188775471),(552,132503030833198),(553,12765709907790813421594),(555,115460734697624),(565,297135835857880420980431011864),(572,121510196109427),(587,1292566082363932698),(589,10552519497145680912406),(596,11584821020907001929754),(598,106113542832144),(600,4169432579004432842799),(601,15168036999),(602,16846119026),(603,136905640812658),(605,9335079443521531822237),(606,58639839069350577887559794),(607,1657386792527601681),(608,9224358432388037197980),(609,1135030266232520860),(610,3023201),(611,15975173132048042156074),(614,37783212016547850265255962),(618,1126034062429536370),(621,23757471843),(622,1859699),(623,981871590654828571),(626,5071166967464188801415526418202780),(627,157232243326993),(628,27808651491859996669722653),(629,16779190318),(630,1126034061355532402),(636,76170591758953643703533615),(637,292764215570456607),(639,127556637737075),(640,1121523863517569138),(643,1585335795895246939),(644,1621361843598065704),(646,86446461225662594498912303),(647,7158178972145177116786),(650,116010557792371),(651,124808731189362),(652,58639802117304089165480050),(653,138003944726642),(662,1253511),(665,307042076882487431396084695084),(666,16175194158),(669,8892357580805304238225),(671,4169401060405856059418),(672,9224241334399343476850),(673,29319845736435871566487583),(678,675590527747964942),(679,9298280541959792762994),(683,990912328303599755),(685,134705409843314),(690,4612203982417885093917),(692,16980598898),(694,9335178535360402260172),(695,139104933027954),(696,138005152686194),(697,134704335839346),(698,1135045109437907059),(699,136905641074802),(700,120410080493682),(701,1135044010866016371),(702,15973441650),(703,1139547610761887858),(704,1139544861982818418),(705,1139542662221308018),(707,75566276427611317466275994),(708,12323505958480970825742),(709,9224493557421100908658),(710,123709756645490),(711,119860996128883),(712,136905372639346),(713,1126024166489366642),(714,1139540462795399282),(716,9335178538109181067445),(718,1135041810433212531),(719,1135043461982617780),(723,224308426063926),(725,1126036811208630386),(727,14631379059),(731,37783101309056310873382959),(732,124523824041332732282282032),(733,14630674522),(735,1121530463204581529),(737,14698463346),(739,75264635327059315133841560),(740,990912325082046578),(743,1017933924792418418),(744,1121520564580032626),(751,68312389324379838768627766),(752,102258205646891),(753,1135044010866090099),(755,5132068675008003042503825859084482),(756,15033327712),(759,1071953480082833547),(762,14351864145614343323654),(764,14499438098204019736582),(765,13577884607723579703350),(766,2398346975798534291481),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,4169450602748791193647),(772,3514655),(773,3547451),(774,14697947250),(775,14499591230488700059682),(776,91282754655808581957632014),(777,1139547610761625714),(778,1139547610493157490),(779,3514641),(780,15101296721),(781,120407999996018),(782,72543592605873813349195802),(783,4612231007314721120316),(784,9335133469124001595504),(785,8855279414832968810608),(787,3416349),(788,3547421),(789,3023135),(793,37783101309053562094067729),(794,238054401105934),(795,14499591248083033849922),(796,215512333041718),(797,5071196670469345295969488882434160),(798,3187043),(799,3187015),(800,1134992875118633051),(801,3186983),(802,74961444308177658892451953),(803,3350823),(804,128107802738802),(805,3350827),(806,136904365695145),(808,3481903),(810,3547439),(811,14698070130),(812,3219811),(813,623994323392626708839584358430),(814,1139547609687883890),(815,3383611),(816,139104932528242),(817,2031731),(818,120960977551474),(819,3350845),(820,711649014735487006),(823,8855419042361449373723),(826,3547457),(827,3285347),(828,136905372377202),(829,3285357),(830,508942495712141343),(831,1026941125792465010),(832,14942313105852063088706),(833,15052993570294320398402),(834,4611951758295274070038),(836,1012669107979486760398422941730),(837,4169450593403546238990),(838,37783101309053013345042446),(840,3481935),(841,3514703),(843,34458075586179676921987090),(845,1080944184179867760),(847,3514721),(848,37783101309053563839152154),(849,16980336815),(851,11677196303),(853,436899746356256785),(857,436897547735875654),(858,986403780672577675),(860,1116972981198831736),(861,80273610948714),(862,137452041224306),(865,9224218816401139646579),(868,139104932921458),(869,3383659),(870,3416427),(871,2974043),(872,1135039062525976672),(874,4612194984013112664081),(875,136902151151730),(876,2842959),(880,9335079443522806939842),(881,11585118278274758623261),(882,134702188085363),(884,67705454140998943064186894),(885,1558327940617035802),(886,1139513522008613021),(887,14698274930),(888,1026919683100868776),(889,1441187618846343197),(890,8458383828544200429253268336779290),(891,9224214303453918412915),(893,3416445),(894,1504242962169978911),(895,1013431422797365278),(896,436899743470403601),(898,123314123386405014953541657),(899,1139547609687761010),(902,9224214307853307166858),(903,100954604177821756203958286),(908,4169256927621567168529),(913,1126024164207124594),(916,16175030386),(918,14295416946),(931,136905372745894),(935,4169450593402942357552),(936,136905574121529),(940,9298167939323516395550),(945,333304858486759446),(950,9298280541963283046608),(962,8265006121920630620221),(965,131956428898385),(966,4612167956919937654801),(968,80273610948662),(970,1504264402646474766),(971,13356357008817132494946),(972,16711704688),(974,360328654200455182),(976,981864992377716826),(978,333304857412976654),(982,842260551895662620),(985,13578425000094364835885),(987,1134987379708313724),(989,14094090375),(990,990912328639144095),(993,138554639917225),(995,8892402627796627103889),(996,123616834470152191827386402),(997,1657386792259428400),(999,124256559382697),(1000,13288923274),(1021,2048046),(1024,990912328236195987),(1031,1080950780377014302),(1034,9224358427989453955211),(1038,707150362641645626),(1040,9335079445721964413122),(1041,1292583126337929242),(1043,8377254202826782809875593961103402),(1051,2398346971951317434382),(1054,1135013217291730959),(1057,1080943082922696719),(1067,37783101309056311880015901),(1069,1080962878159519856),(1070,4612194984015662899229),(1071,67707889516591772922019920),(1077,1135013217291329551),(1083,981868287690530839),(1084,623987673119901088177629610031),(1088,1139540462862344379),(1090,1504264404458881094),(1091,8781492447333552603182),(1092,12765628834200420835359),(1093,3383583),(1094,2629919),(1096,1562817794536857656),(1097,10552519497145680912398),(1098,1288079525166702614),(1099,157784281120816),(1100,8264979067335235330075),(1101,3383599),(1102,3579064711049407315990),(1103,4169401058203879596054),(1104,8855148803293056737310),(1105,16980492475),(1106,539769061058762446553242501160),(1108,15237492522483032907790),(1110,3547423),(1111,1441214007528063023),(1112,8855419025868775497821),(1113,76170370253894175802671118),(1115,138553095848011),(1117,1288079525166702606),(1118,11142315338119512449038),(1122,1957934),(1123,72543814300094362211319834),(1124,1080983763846643793),(1125,1288059732078305294),(1127,9335128978718580891786),(1128,2629947),(1129,4611978784842518511658),(1132,2398346971950243561486),(1133,3121505),(1134,209463475404880),(1136,176478126571600),(1137,29319845686888028321480733),(1139,157786428899408),(1140,12323433926726932578318),(1141,37783396492986988710199325),(1142,2398342467801598631953),(1143,3383643),(1144,2892123),(1145,4464621025927287545903),(1146,3416379),(1147,2580767),(1149,137453719216323),(1152,2048175),(1154,14315123807345938333762),(1155,37781330205429360616488985),(1156,16644292638),(1158,9224241334399545000109),(1160,842260551895662682),(1162,842269348257251467),(1164,136352327270455),(1165,16644571200),(1166,16644833376),(1168,1080987620392738960),(1169,3383631),(1170,4169401058205691666463),(1172,3416411),(1174,52592479492820366745059359),(1175,360326455177199633),(1176,1080950779504091151),(1178,1589907020788990000),(1180,2398328957551734079502),(1182,8781492448984833450123),(1186,3481969),(1187,1135030266030686301),(1188,1008926170479853643),(1190,4612208486566060326968),(1191,1135009371148263485),(1192,1072086299601892661338254336017),(1193,1080969470195408960),(1195,1080966171660525626),(1196,2170465435547780508135207559380998),(1197,1126002723126460477),(1199,11142315338119445266446),(1200,1080950778497736734),(1201,8781487944834846146698),(1202,16712081592),(1204,123323420671525002857349186),(1207,8855139796093399121951),(1208,16644808922),(1209,14020088509751603503133),(1210,1071952929991499918),(1211,8043618172539943247899),(1212,137453651910810),(1214,1080943079768596527),(1215,14020088508102268911676),(1217,13577366650333239574576),(1218,8412728729038447247554),(1219,7084252354570109820987),(1221,1368199),(1222,76473745668177119258583212),(1223,981886976972283931),(1224,16710967353),(1225,13577312604387119996975),(1227,8818412964777196601498),(1229,648548036309671951),(1231,3579078226246335963158),(1232,1126020317460406426),(1233,96722773211589328304087096),(1235,1126020867820241100),(1236,1441220604597829661),(1237,123617277192009961460531234),(1239,13356005721448725102666),(1241,12765628834750780399645),(1242,3948044635120968810538),(1243,4612172457219889520669),(1244,3579064711049407315982),(1245,1288061931101593622),(1248,12765709902292852490266),(1249,508966138500882520),(1250,1657386792527921249),(1251,193522167455817),(1252,75264524164657480039145532),(1254,1171591),(1255,37783101295536166142435376),(1256,1720455),(1257,12765709907790410276893),(1260,13577312604388260847663),(1261,190771777732688),(1262,4612208486017445355549),(1265,869297544769175725),(1266,16712106225),(1269,94904624852840169098043423),(1275,436899746356125713),(1278,9224241334399142174874),(1282,157232243359761),(1285,1914091971287580689),(1288,360328654200455185),(1289,508947441903681553),(1290,37783101309053012942479389),(1291,3394610782210705539094),(1295,2398346976348290105366),(1296,9335178535359059812509),(1297,581655),(1298,837768498281513018),(1299,13577366650333239771216),(1301,16711065657),(1302,16711491737),(1304,4169432579004432842800),(1308,680007),(1310,1504381501306388552),(1312,14094164121),(1313,2744641),(1314,14020088509751939129436),(1318,1558361475721682970),(1319,136905171419337),(1320,1646742),(1323,4612231007314788229180),(1324,130857051955366),(1325,9334894772295564476554),(1326,1139516821147566234),(1327,1228935),(1329,3579082725447916797974),(1334,1130540411238703316),(1335,1126020867819782219),(1337,226511810994236),(1339,8412710713539151020189),(1340,1302663),(1348,1121527164670066862),(1349,1441220604597854264),(1352,1441220604597854256),(1353,16980517083),(1354,1044959371652964526),(1356,1121523865732325550),(1362,11621863147636018077725),(1364,75260244465994681788629072),(1367,8818412964777934823578),(1371,9298140877039728304144),(1372,12765561280206480253002),(1373,37783101309046965024546833),(1374,119853948690486),(1375,4464548965583463874585),(1376,123615100291544634567647238),(1377,1441220604597829685),(1378,117269494144196338226946082),(1380,122407096840658888262115334),(1384,1126002723327918234),(1385,98967590600758),(1386,1085463728873529489),(1387,623965304708415998803279527983),(1390,3579082731499056414794),(1391,842260551895662646),(1398,2398346977998698528794),(1409,71938244391981243870298246),(1411,1071980969417097350),(1413,1441187618846277661),(1419,11806425149669825175577),(1423,986391685037899935),(1426,86871082655759),(1430,1080969473349263407),(1431,1585335794821431325),(1433,1504264404458881038),(1434,864777994169081871),(1437,6936818043812565958802),(1438,986391134678106271),(1442,9224218816400669794443),(1444,810742502202261534),(1445,37783101309053011197304846),(1447,864790096045736000),(1448,9298244511517264707756),(1451,7084391984856363483200),(1452,837765749099577482),(1453,130857051668551),(1455,1126020317459988618),(1457,1135026963334570077),(1458,9150566928848098377817),(1461,1504261105521393734),(1462,1504261105521393678),(1465,1126020313701834890),(1466,136905573851303),(1467,87421510402183),(1470,6936818043812565958807),(1477,9298244508214971719852),(1478,115459325362322),(1480,193521630584924),(1481,136905372827824),(1483,10604142622),(1485,8892357587952868163778),(1486,16980517051),(1487,9335174027362191507637),(1489,1558304301117038618),(1490,11585037196439035723823),(1491,990912328639144093),(1492,13355929156955920621615),(1493,9298140884736309698590),(1497,14094164123),(1499,10403102867),(1504,195),(1505,131947905556534),(1506,4612208486566060294173),(1510,4612194984015663169596),(1511,869281595943796752),(1515,136905574195384),(1518,1558304301049856026),(1519,1630361895557619754),(1523,9335115474518849102011),(1525,124806650757288),(1526,1026919682631073959),(1531,1012654900665982928595003260938),(1532,990912328102273181),(1533,1085463728873414798),(1537,8855148803289835233310),(1539,15200680128819680116784),(1540,16711688361),(1542,1139513522210095258),(1546,98967590600810),(1547,1026919682631098536),(1548,98967590600819),(1550,1139516821147631786),(1553,3948017612971300872214),(1554,1121528813534429352),(1555,1121528813534380079),(1563,4169401060402902851606),(1564,1441214007528095791),(1565,1441187618913443865),(1567,2398328957001978265617),(1570,122408351372412926619615298),(1573,12987070839973862924305),(1574,21763284487978060213207046),(1575,1657386792259166225),(1578,16779190447),(1579,226506979418204),(1581,14020088509750865256508),(1585,37782510941179011878084630),(1594,1360122824748253201),(1595,9298276025712023183453),(1596,1071953479478657070),(1597,136904834940982),(1598,131951059804241),(1602,86865042857999),(1603,157233317142550),(1604,139104932503705),(1607,292766964282376209),(1610,864770297587687439),(1611,4169450602750603173935),(1612,508966138500882524),(1614,9298239962829606625341),(1615,8855419025868774957083),(1616,4169401060404111015983),(1619,16644784218),(1620,16913465468),(1621,3948017612969421807630),(1622,16644276252),(1624,4612167953617376223246),(1625,118479157797546218477649944),(1626,96723363809133160428929071),(1632,139104932765880),(1634,2398324453953180524558),(1637,136905573605529),(1638,9150566947541339070491),(1640,1135026959979126877),(1643,1139547611097333965),(1645,1026919682966642856),(1646,1288061931101593614),(1649,1116994970222714923),(1650,3579078221848289452046),(1653,1080966172666880043),(1655,4543616315732389673539115950669871),(1659,136351924568119),(1660,16644522042),(1662,16644964464),(1666,9298275991627162722397),(1668,9298239962829606887517),(1671,3948017612969421783054),(1674,9298140900131283918875),(1676,1135009369000632363),(1690,8043618171438351753274),(1694,8855446057364291846193),(1696,11584825526706189361181),(1703,12322934006826255736902),(1706,1661890389269217327),(1712,4612231007314788229179),(1714,626456299680519723188659241094),(1715,12765858518331776286746),(1718,1126020867820241035),(1720,13577312604388730609711),(1721,4612194984013515415569),(1734,8855279415932480438384),(1738,1414215499172503602),(1739,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1edc2c284930999 0x25c0d08c1d0822 0xbfc62a8d8d02c6 0x24440d186bb0182) (w 0x3ec094812d0f5a 0x2b7a011c0870046 0x2d7a060c08706da 0x10ec22d4163886e)) (q (w 0x1f7c0b6875283bf 0xf1c2a6848b0926 0x174c3f687e50fba 0x594034890101fa) (w 0xdb43c880e70182 0x25fc3f34087810e 0x19b40e986fb1392 0x1fb43ef83710916))) (q (q (w 0xdb43eb87e50fba 0x173417f891501c6 0x24f412585d30046 0x74e04389010be2) (w 0x1bec4bf8c7b0141 0x23ac249866d0fd6 0x1f743f6875306e2 0x5b42d287d70fca)) (q (w 0x25d448a80e303a6 0x174c01185cd05fe 0x24042f8893d0496 0x2160438085040a) (w 0x5dc0da8bd70cc5 0x1b942f8893d0046 0x2cec15d890105fe 0x21418f8315001e)))) (q (q (q (w 0x21e0608087040a 0x1d4c0b480ab0e21 0x1fb43ef83370916 0x1e3c3eb87e50fba) (w 0x174c01183030fb2 0x21c04289010b9a 0x8e48082ff0b4a 0x21613782690021)) (q (w 0x54a043caa50dc5 0x8f416040c18196 0x2222065c5f10e8e 0x62c19941b5884e) (w 0x154c1da855083a7 0x1f742d2856884cf 0x101c359426f8b96 0xbb62d287d48583))) (q (q (w 0xc463f28d4f0fcd 0xe3619b849d1391 0xe5e0bc81730829 0x199421b83e3134d) (w 0x14602887e4873b 0xc21dac0b7176d 0x105454543e3894a 0x60c388441f8fae)) (q (w 0x222c49180648a8f 0x141428585fa8aa3 0x1f9c0148b8a8ab3 0xdcc18082650f72) (w 0x28416e81b303c6 0x19ac36d85590b8a 0x10043eb817f0aa2 0x66c26b8711030a))))) (q (q (q (q (w 0x1f6c3f186630306 0x176a0cdc16d0ede 0x1f922aec66d0df6 0x8ba2b0c40b1576) (w 0x66c2b087ed0972 0x1f5a2b0c1830e22 0x1f543f38561030a 0xf8c2c88b9a8ac3)) (q (w 0x66c2eac7db0fc6 0x60c15845618ac2 0x1f540b6876f1176 0x3ec50285468baf) (w 0x5b43b7843708fe 0x1f740cd84a5096a 0x5fc20f45478bae 0x15842a3888b0cd6))) (q (q (w 0x1f9220fc1850faa 0xe743ee81130892 0x60c15887d509ae 0x15a425c816d0ede) (w 0x107e20f87ed0336 0x19aa1f1c19b07c5 0x1ee420083010aa2 0xf8c17f890109ae)) (q (w 0x107c0b6876f082a 0x1f5c0c187110336 0x17541f1c17f030a 0x26442fd441f8336) (w 0x154433586db06e6 0x9940b6876f07c6 0x1f9c20581850fae 0xf8e0c18711083e)))) (q (q (q (w 0x309220fc03719f1 0x151e0d98b9304d6 0x158609b80b90cad 0x268433f45cf8b9e) (w 0x17563f18437096a 0x175e09a860d0bbd 0x164c2ea45df8b9e 0x11fa2eac5df096a)) (q (w 0x12d42e785d50bae 0x13dc12f45d5886e 0x31ea2eac5d50b86 0x1e422ebc5050852) (w 0x502092c121024a 0x9ac4b289e5058a 0x31dc428426b84e2 0x253c4c3881884e3))) (q (q (w 0x177e2528ba6858b 0x325a2f2c4851721 0x23ea2fbc48b0a52 0x208a09ec13d094a) (w 0x1fba252c8950226 0x1342162c2c5129e 0x1fb2312c71d156e 0x129440246b38b4a)) (q (w 0x215c40c44a5908e 0x203440888130fde 0x23cc3f546e38eae 0x260c2628c4a8dcb) (w 0x318c3f644c5881e 0x1dbc3ef87dd0faa 0x240be80ea8e5f 0xe8e06683a28e63)))))) (q (q (q (q (q (w 0x1b8239cc0cd1041 0x3343b646e1819a 0x5606680148e7f 0x179a008c0cd0021) (w 0x33453b45e7819a 0x12ee06684ba8e83 0x1062378c0cd0de1 0x33460b4419819a)) (q (w 0x161e06685868eb7 0x261233fc0cd0cfd 0x33417c476b819a 0x14ee066853a85f3) (w 0x336a272c0cd09c9 0x3345f6476d819a 0xdae066836a8eef 0x5020ccc0cd0331))) (q (q (w 0x33402c4141819a 0x16e066805a80b3 0x3e205dc0cd0175 0x33404240f9819a) (w 0x336066826a810b 0xd844db816b0eb9 0x15242d2825f1072 0xf1c3ef80230fee)) (q (w 0xddc41c81c90da2 0x24742d2854904be 0x45a0e4c7df1096 0x247413a87df0b4a) (w 0x9d62d2837684d7 0x1dfe38e807311d1 0x1d721b6c36d0fbd 0x26dc463875d8302)))) (q (q (q (w 0x76441c89490226 0x212c3bd836104be 0x1f7c1b687f70b4a 0x7262a4826b0392) (w 0x1a0c12fc9ab06dd 0x93c37c866b06d2 0x2e4c1ab82e684d7 0xdc3f842e787ba)) (q (w 0xd5c2d2857c86af 0xe0c10e43578a8a 0xcc4133421d870a 0x1b6c1b8837303e2) (w 0x1b4c3658675098e 0xe1c1c189af0a52 0xd5c41482550f36 0x34c32b43318b46))) (q (q (w 0x207c0bb871686c3 0xffc442877500ea 0xda61c183810dfa 0xeec2ca84ab0cfd) (w 0x1b3428f85270b02 0xe0c2b783690d1e 0xcc441a4369870e 0x168c418882506d2)) (q (w 0x20a43df88070b4a 0x63438b433186ae 0xffc4428075103e 0x20921b6c3830702) (w 0xe1634786cd135e 0xd5c41483870706 0xdb61ab882906da 0x168c41883691049))))) (q (q (q (q (w 0x20d41ab88290b4a 0xcc63df833106da 0xcc21b4c5691201 0x1b3c10e436d9202) (w 0x209441a881b135e 0xe0c1b68569096a 0x16941ab8829070e 0x10041c283f8843b)) (q (w 0xe0c1c0803109ae 0x20d41ab8829070e 0x168c41885a500b2 0x1bbc10e881f06fe) (w 0x179a10ec3310b4a 0x12146b64331894e 0xdb61928d4086af 0x1a3210ec21d0fb1))) (q (q (w 0xea41d1437f835a 0x1dc08881588703 0x87406a8bf68223 0xe0e20c84d681ab) (w 0x31321c2c031045d 0x28c01383b1008e 0x249444f812b1372 0x9e10e840700f6)) (q (w 0x30ea023c89702b1 0xe8a095c1eb111a 0x2c0c3534387885e 0x55a1ffc0690cd2) (w 0x198443a4497892e 0x12141178cd0894f 0x114212857a8a3f 0x204c64f85fc808b)))) (q (q (q (w 0x109618f8345069e 0x1f9c212865d19f9 0x3a43c180e50e8a 0xa2c00344258062) (w 0x572145c57d0a92 0x23424586371572 0x135c1d3884d0d0e 0x1bf45b68401075a)) (q (w 0x1ab448080071262 0x18c444589290d22 0x109443a828b0c5a 0x3a43c18031078e) (w 0xbfc420885901ca 0x297c10e88690036 0x1aac0ba87208517 0xf1c003816b1162))) (q (q (w 0x1a6a1d6c84110d2 0x15e2099c133026a 0x169425a843d07a2 0xed61da800f0fce) (w 0xf463c186850ec1 0xdb2212c0e108b5 0x21a221ec9bb11ee 0x2b43f3458196da)) (q (w 0xc0617183008b2b 0x1a9e24588e11515 0x77a367c5a50fcd 0xc7c2fe41df81c2) (w 0x15bc51085eb0cde 0x5fc3a285690972 0x241a25cc1851026 0x21d410a87ff0cde))))))) (q (q (q (q (q (q (w 0xccc61f80070972 0x16543c183b50fce 0x614409817f0e8a 0xbf416e81830e42) (w 0x129a17ec18502fe 0x222c27344a7864e 0x78418f8c3b0cd6 0x1c00b800b023e)) (q (w 0x204c3a282e3187e 0xccc0c18721030a 0x16543c1817f0fce 0x17f42538cfc802f) (w 0x1f9c00b87ff0cde 0x6143a2881305fa 0x16543c183b502fe 0x77a00bc7e70b4a))) (q (q (w 0x274c43a42fd8d9e 0x24a467e805910d2 0x21043f382270c5a 0x84c5ef44a78e8a) (w 0x44406a4213878e 0x1b4c45684b982ae 0x19dc33d84db0426 0x124421686990d3a)) (q (w 0x274c4d98477091e 0x327c3b087a9013a 0x165400b87450f06 0x21043678869078e) (w 0x89c3f34213876a 0x210410986a9115a 0x1d141da87830ec2 0x5e17e8595002e)))) (q (q (q (w 0x11d2109c5690729 0x18b434b892907ae 0x122c0ab8a1714c6 0x1d1443a846308ce) (w 0x34c05c80e10426 0x210442c809d08b6 0x5c42685950f06 0x84e67e83b50876)) (q (w 0xc7c1ac85fd1025 0x57424288750cba 0x222c3b086ad099e 0x89e06c8157133e) (w 0x84c11384250e89 0x21043f3843b19fa 0x21342ca8783076a 0x8744ac4213802e))) (q (q (w 0xbf610e8600844f 0x1a021acc21d0c05 0x87448243d7843a 0x11de10e868288eb) (w 0x17d2247c21d0c6d 0x8742fc4491843a 0xade10e82b68beb 0x2b22021c21d0085)) (q (w 0x87456045f9843a 0x180e10e8c448c03 0x42a087c21d021d 0x874299410b843a) (w 0x2ae10e80aa8a67 0x1c12012c21d0049 0x8742354637843a 0x85e10e821688d7))))) (q (q (q (q (w 0x254233bc21d12d1 0x87402b467b843a 0x30e10e80c280af 0x188210ec21d04d5) (w 0xc20f4c56f03d2 0x21d40f4865d08da 0x16f42ad845883d3 0xbfc2f984f709de)) (q (w 0x1d840c0881284d7 0x1b0431e833b1356 0x14943ad84db039e 0x1ea442c81ed0406) (w 0x1b2c17f88690636 0x122c20b86ab0e42 0xc7c4e080fb000e 0x109c26a858518b6))) (q (q (w 0xa2c34d841715ba 0xbfc13585d10e46 0x1ab4477848b08da 0x7a40ae86af0df6) (w 0x1c020e7c2ff1202 0x61c3c18721193e 0x7a623688b102e2 0x3ac498814310e9)) (q (w 0x21a41e383ad0cba 0xa2c00380310e46 0xbdc2f9854904d6 0x11b417f834113c6) (w 0x9ae604885a8287 0x6420a1c6d70286 0x9fc26581e91766 0x15cc1bc876d0636)))) (q (q (q (w 0x17140f2885b121a 0xdec2e082ff0dae 0x5ac5c641918286 0x2f42b9819102fa) (w 0x79442d876d121a 0xdec1bc85c10b8a 0x2f617f81430dae 0x1614245895b1299)) (q (w 0xb8c1ca84ed10ea 0x204c17f87e708ae 0x27443118745017a 0x84410e81fc8287) (w 0x26d41b7837316d6 0x23bc26d86750d22 0x192c35f86a90d4a 0xf1c31b83d708e2))) (q (q (w 0xea41d1886907aa 0x1ea442c845d074a 0xb8c23384631056 0x5a465a41918916) (w 0x1aac35487210cea 0x1c43483c708e2 0xfc0c880eb0046 0x10c421d84270d36)) (q (w 0x21d424587e705c6 0x1d142368031045e 0xa2c18180bd1026 0x15cc22c419188da) (w 0x7962e285c109e6 0x2f407581791099 0x170c22e88410516 0x36345c641e98542)))))) (q (q (q (q (q (w 0x16f410185730636 0x7a41d584f3035e 0x17cc60486f10682 0xa8414f82ff1056) (w 0x186c1d6884c835f 0x8c17f831b02f2 0x62c0d741e99b1a 0x10dc1e686b4835f)) (q (w 0x6bc42680bd1082 0x17cc27b85ab0746 0xeac0d083a905fe 0x6be67e882b0542) (w 0x84c0fec9fd193d 0x1a6c28780b7076a 0x18ea108c2ff1056 0x1b5c17b8c0903ca))) (q (q (w 0x3ac17f8cfd0be6 0x7963c18211001e 0x33f40f4834104d5 0x36342a085950d36) (w 0x5820f2c1e505fe 0x3ec0fe416181da 0x20ac34d850f0426 0x6bc22e41e985fe)) (q (w 0x79417f89fd035f 0x6be0f281ae83fb 0x8b404b83f1000d 0x3c0fe81af063a) (w 0xbfc415815503d2 0x33f20d7c1e50cae 0x5e40f4c84d017a 0x195c42081af0f06)))) (q (q (q (w 0x129c42641af83ca 0x21044158cfd017a 0x7a205ec7830ec2 0x188c6c680bd02c2) (w 0x79432b8841035e 0x2e320b0c28b017b 0x10dc32b80e501d2 0x2f605e800b02c2)) (q (w 0x171a072c0e50f75 0x19fc1b2844f0366 0x54455f88730d92 0x2c7c5688745063e) (w 0x2f440980e3167a 0x195c32489a1109a 0xbfc21b847f090a 0x4cc1da869b0c36))) (q (q (w 0x152400941518c1a 0x1d8c0038ad1010a 0x27dc3908459074a 0xf0424281510f06) (w 0x120c23f80d30c36 0x183409986570d36 0xed421b82ff109a 0x205415681e08027)) (q (w 0x1d8c30d804f000e 0x116430683a50d36 0x20ac24183550782 0x4c2ef83b505fe) (w 0x4ca042c0bd086e 0x21606980850c1a 0x36343de89a100b5 0xbfc042878301d2))))) (q (q (q (q (w 0x4e32b8013086e 0x1c8434a86750601 0x135c200841307f2 0x1f9c1e38215000e) (w 0xea443483a30062 0x2f4409882b0e8a 0x11741d280131082 0xfc202dc45b0862)) (q (w 0x2404003808582fe 0xbfc415817300b2 0x16e02d8cfd0026 0x17743b0831f0979) (w 0x24c42238007028e 0x6b4202816f08d6 0x23bc34886f916d6 0x122c238854d0d4a))) (q (q (w 0x8bc0c8887501da 0x204c42c85a9039e 0xc41d280bd109a 0xf1c41583a307aa) (w 0x116c213843110d2 0x4c420805b08ba 0xa2c22e83a919fa 0x290c5b6405b8026)) (q (w 0x5dc0b68843196a 0x1f9c3a280eb05c6 0x38c0424133802e 0x135c20088690266) (w 0x216018822f1082 0x11ac220841708e1 0x1ab404684d1080a 0x321c316888b1252)))) (q (q (q (w 0x216407680e30f06 0x84a099c48b01a6 0x1e0c0758143193e 0x8bc43a81330322) (w 0x21340e785a90062 0x1c67e828b010a 0x2f4409805b042a 0x1a5a0a1c0131082)) (q (w 0x1a7c23880c5011a 0x19b433988ef0c4e 0x1d8465a8c9d0cd6 0xf1c355872102d2) (w 0x118c233814310d2 0x73c099874505c6 0xa2c042884d0916 0x33f42d4822f10ea))) (q (q (w 0x21643f38215000e 0x16c42080bd1026 0x25da009c0130062 0xbfc2a0405b82aa) (w 0x2f60078730810b 0x1c42062c54b0899 0x1f5c3ea87ed1576 0x1f7a099c7e70fca)) (q (w 0x1f543a987ed10ae 0x10dc23f41438fca 0xcc5ac4147896a 0xb60048a5f005a) (w 0x1b1a019c437050d 0x334022415187ae 0x2f040cf40458a16 0x64620382a682c3)))))))) (q (q (q (q (q (q (q (w 0x1e420cfc5291931 0x239c45d41af8b4a 0x4f44bc41b38916 0x23ec25784c0827b) (w 0xabc1db80fe839f 0x1ab41b883730296 0x23742ec41e18cd6 0x199c0d3833c83cb)) (q (w 0x122c24486370186 0x18fc23a41a781ae 0xff41fd83a70786 0x69c26886ad1246) (w 0x3bc1b9836f04b6 0x44445d815b01ae 0x119c2318675115a 0x27120d3c40719ca))) (q (q (w 0x98412d85090a66 0x154c10d81e083d3 0x19ac0f483710aaa 0x5641d3888b0006) (w 0x122c237863f0d8a 0x2342688475091e 0x1b9c1fe83fb16da 0x118c0d386950d6e)) (q (w 0x154a001c40708ce 0x1a543738b6b0a66 0x3bc44a833c811b 0x22b41b8837305d2) (w 0x55a046c08d0cea 0x142408685550c56 0x6940d480d506b2 0x199c36283a7011a)))) (q (q (q (w 0x15c31b848f0c7e 0x118c245848d0912 0x1e403b840708ce 0x23c41e4408d8006) (w 0x2bc31740ef89a2 0x122c0f240af818e 0x2e4c20087ed0a4e 0x16140f181fb0052)) (q (w 0x31ec4f289650142 0x23241fe40c78fce 0x44c3f741a58b12 0x17d406f41a79016) (w 0x22ec44a807901bf 0x1b8402941a98222 0x170c32b83a901c2 0x6841e74053886e))) (q (q (w 0x78c3b640e18346 0x11f20f2c2470492 0x1a090c4390242 0x95414b41e995aa) (w 0x22243ac847083fb 0x2dac1e3868f1252 0x84e11583d28423 0x315a10dc437054d)) (q (w 0x1c7c3af8551093a 0x21a4203818702fa 0xbdc330896510de 0x1e043f285a503de) (w 0x1ec153421d82e2 0x262c4e689628457 0x1bba116c5f10012 0x318a123c7e50b4a))))) (q (q (q (q (w 0x1e0443480d9080e 0x1ff4437800d006e 0x16942a4857d06ee 0x1d0c3f28247107e) (w 0xe6c33f4247843a 0x265a13fc19904d7 0x1aec60a81310c36 0x183436b8c09171a)) (q (w 0x17cc3f285a5086e 0x91c10e81bf0ba6 0x1694177867e8517 0xa7c1158780853f) (w 0x10dc434813b080e 0x169401b85cf096a 0x1c3f2828b0ffa 0x147c148422b848e))) (q (q (w 0x1f941158247000e 0x1ff2145c21d0e86 0x1f942d280370552 0x1aec1a08b448543) (w 0x302453c86d7182a 0xa2c3c080ad05fe 0x1f942d282a110d2 0x42419786f4815b)) (q (w 0x4ec067805d0ebe 0x1c7a02ec2a30ffa 0x2c1a067c07502ea 0x17209dc5f10a36) (w 0x116409d84270726 0x23bc0678589074a 0x21bc35686af1246 0x8bc2688c150d76)))) (q (q (q (w 0x302453c806d0dae 0xa2c3c080ad0a3e 0xc41508869080e 0x1c10e87e50b4a) (w 0x176115883f048e 0x75c07940ad83de 0x3ce0ff8006819f 0x8bc36485110dc1)) (q (w 0x7fe19183708277 0x9f210ec4350b15 0x174425422b8b22 0x9f644c8838845f) (w 0x1d4c3f2885d0fcd 0x6d422d428b8faa 0x15a462a42a18fca 0xc9c30f891c855b))) (q (q (w 0xbbe48d87eb1952 0x107c33182ad19f2 0xc06331829a855b 0xcee3fb84530ff9) (w 0x20444368cd11ac1 0x21e419d81d11096 0x263c0ac862d1252 0xab4003807b0602)) (q (w 0x329c3318155083e 0x32b420e82c2855b 0x18c1f183c70e22 0xa6c48d8ca903de) (w 0x107c67c81130a8a 0x18e65382ad0cc6 0xab602d82c5143d 0x251462783b101fd)))))) (q (q (q (q (q (w 0x18c402383230642 0x994205892f0e32 0x44c15a87251176 0x18c67e40ff8f62) (w 0x101c0f08554856b 0x222451c8b6a83c3 0x18c4494869110da 0xc0667c88950c5a)) (q (w 0x1ab45b583af0295 0x222435288ef0d22 0xd6402b869d085a 0x1e742438077021e) (w 0x36c43683c70a86 0x1ec43f5830101ba 0x44c48e840710c2 0x1a2423b40db99f2))) (q (q (w 0x16d423285b9143e 0x227444584870912 0x43e089889514c6 0x22240a589c7014d) (w 0x18b444589290d5a 0xc8434882b8814f 0x29404f87c9110a 0x28c40d48477074a)) (q (w 0x16d4234846508ba 0x34c2d185b10b5a 0x150c2448487021e 0x6d422f409f880e) (w 0xb0435683a511de 0x1224053809f0296 0x34c3f283c70a86 0x168c3f0878f021e)))) (q (q (q (w 0x247467c840701b6 0x27e15a8663194e 0x60c20a86f30ec9 0x29e445866b0312) (w 0x29c14281890e91 0xe0a06dc7eb01fe 0x1fb207fc7db0b06 0x1c443a980ff142a)) (q (w 0x284c06d85a307c6 0x25c467c83c70226 0xad404f81ef194e 0x18e48d866300c6) (w 0x27e201849909a1 0x181406dc6370ced 0x78207fc09f05d2 0x19ac0ff810f8db6))) (q (q (w 0x138427189c48353 0x11dc2308676836b 0x1faa0f0c09f138e 0x14c3a441ff883e) (w 0xc9442b85fd1952 0x12d40aa87650202 0x101c3f588031066 0x35b44e886b880a7)) (q (w 0xad621b84b50b92 0x12bc5c883bd10f5 0x200c02982b5090a 0x7fc439886d10a2) (w 0x55a029c66300c6 0x1bbc00341ff84ee 0xae62d185d4856b 0x18a06ec0dd02b5))))) (q (q (q (q (w 0x14e02986630572 0x161429084d90821 0x7ce0f9832d0a5e 0x246a160c41f0ba9) (w 0xe7426b405380a6 0x128433f4301896a 0x198c3944321893e 0xd840ab432380c6)) (q (w 0x3ec5098725014e 0xc8433281470782 0x14c67c82b919fa 0x246c19180630cc6) (w 0x18e24684e880a7 0x44c085883b0bfd 0x42e2ae836e814f 0x2f743f243238a4e))) (q (q (w 0x35b40d0432d8fba 0x214219ec4b506ea 0x1baa1aac8730322 0xd96245862d1252) (w 0x3d61c480f50745 0x7745cf85470eed 0x6f466b853707d6 0x142c2a28a4f01ea)) (q (w 0x17ca07ac0530e8e 0x13742a280f50aea 0x15140fd80f881eb 0x6f625b85be81f3) (w 0x18920eec0f900a5 0x222c491869f00ca 0x92c1b9866b0ce6 0xa6c4b282dd022e)))) (q (q (q (w 0x14c07a81dd0802 0x14c07a80f880cb 0x7742c8853a83bb 0x14c1c480f500ca) (w 0x1ac44a2855880cb 0x1b6a07ac4d10b4a 0x7762ac87110aa2 0x7720fdc66f0c39)) (q (w 0x24ba0eec0530b4a 0x16941bac711131e 0x16f42cb858f074a 0x14c032878b03ba) (w 0x19540ca802483bb 0x21341938718832b 0x1fdc13e871d10a6 0x1f740d987d486f3))) (q (q (w 0xde42d287ed0562 0x776032878b03ba 0x17a41bcc5a51785 0x16944c7437b80ca) (w 0x10ac14c80ae8707 0x30c24884b90f92 0x234244805708ee 0x118c03b807901de)) (q (w 0x1f92001c4670006 0xc42046c79d078e 0x1224348846b075e 0x22545318631090e) (w 0x1e441008242815f 0x37c22e809d09ea 0x1dc03c80af01a6 0x3064134808d00d2))))))) (q (q (q (q (q (q (w 0xc3998c890a5a 0x15242d485a50f1e 0x16943f040038a26 0x34c47782a08187) (w 0x134c44e85a50d5a 0xe0c2dd80c30006 0x27421f400385da 0x27606980df08b6)) (q (w 0x1e404e80af1139 0x284076808d00ee 0x1e3c3ee85bd0b52 0x137432640778b4a) (w 0xbb41c180c300ee 0x7741bd86cf0006 0x1f52001c06500a6 0x1ec2d287dd00a2))) (q (q (w 0x17a4001800704aa 0xe032837b0d9e 0x2932028c26106e5 0x34c356845b11de) (w 0x44c2458c6309a2 0x23616f80a680ef 0xbb435980770b75 0x19400185e906f2)) (q (w 0xb4444889c08007 0x9dc45d889507ee 0x255c089840710ea 0x14203bcbc31192) (w 0x1ecc10c405185c2 0x17e424886c70356 0x37204ec10d0566 0x27419d40af80f2)))) (q (q (q (w 0x1bec0888051015e 0x19d445688ef128a 0x1adc35686b10d5e 0x1ffc3ea848b09a2) (w 0x1463fc8793100a 0xc9c24586a10fc9 0x27608987ed0fce 0x30e35382d118c5)) (q (w 0x22dc2528a3907f1 0x30c44a86310d22 0x109c1d2821081bb 0x34c437845b08ba) (w 0x274061815501ba 0xe1403b85a900a2 0x134446d82e480a3 0x1e401586de813b))) (q (q (w 0x29c1d783b9081a 0x30ec16f82cf08d6 0x11da015c3271516 0x2514057840d0c02) (w 0xac33586711116 0x2bc046402b89a6 0x1adc33a88ad1516 0x126424a81ff0056)) (q (w 0x1d3c130825b013a 0x14c2d4883f0a52 0xc9c420883b0f3e 0x2dd411f402b8fea) (w 0x1e842c281ed00fe 0x10ec125810b11a6 0x1c38d82d105ae 0x297c22d845d0e9e))))) (q (q (q (q (w 0x20fc29485b71576 0x1f74029802b01a6 0x211c3fa83271082 0xc1c2807700a2) (w 0x1f7a015c05300ca 0x20e413e8853058e 0xc1c2802b0fee 0x22b401e400380a6)) (q (w 0xae35689230d6e 0xf64f2859d08b5 0x155443281950dcd 0x14603d8255139e) (w 0xff434a863508b5 0x73c09d4065880e 0xe641354077896a 0x2762b789e4811b))) (q (q (w 0x2b4a053c3a50b85 0x2841798b930a72 0x142c0148965019a 0x16141918b92815f) (w 0x2794066832705ba 0x1694061c7ed12ca 0x37426e83dc81bb 0xc17680531526)) (q (w 0x37e351800681bb 0x3be13285510351 0x14740ab8a231109 0x1d3c576888b1246) (w 0x18dc659410d8352 0x227414a87c90c1e 0x984080843d143e 0x6ac14c82fc832b)))) (q (q (q (w 0x564194836d00f2 0x268c335888b0cbe 0x90c27a85c505ba 0x10e43c8803f00fe) (w 0x654069845b08ba 0x1d4c080810d04c2 0x17b418f835d0442 0xd7c10682690a7a)) (q (w 0x179c1ea82db1832 0x19342598a4f0dc2 0x3bc38887e10a92 0x1f942d4878f0fce) (w 0x5542e581cf09ba 0x6a201fc5a500a6 0x1c12a807b1152 0x1f9c5e187e5007e))) (q (q (w 0x14c2d485a50f1e 0xfe00180dd05da 0x2e441db84950009 0xac01388370a62) (w 0x1ec02882550c0e 0x5ec0754005864e 0xe8c217845b1002 0x28ac2ed40518e82)) (q (w 0x1b7433a86fb1516 0x15ec28284290dce 0x1441cf8529064e 0x293c25987e50286) (w 0x14003854909ba 0x1f9c5e180ef0e22 0x16a43ea878f0fda 0x2f0401f80dd0006)))))) (q (q (q (q (q (w 0x162d2815500a6 0x2dc53184850231 0x19fc4d080fb103a 0x34c27881050aee) (w 0x11b432b860d0b86 0x255c2e78437096a 0x253416683d0807f 0x41424280bb0b0a)) (q (w 0x34c0d184f11ada 0x12d432b860d0b86 0x21d419383b5086e 0x68a028c15500ee) (w 0x3ec05b8a6306ae 0x4142bb867f1342 0x195c2e180d309e2 0xb403cc437096a))) (q (q (w 0x1e63068078805b 0x101c33e802d000d 0x182c6ca402d80a2 0x19fc38182cd1342) (w 0x16142bb85db0216 0x195c2e184f1020a 0x1461938437096a 0x173c394802d007d)) (q (w 0x14c00280030baa 0x74c0c2849a805b 0x284c0c6872480ff 0x329c1e38ccd01bb) (w 0x107c0f785a319fa 0x32c40c682b081df 0x1c48085690fda 0xf8c3f2875303a2)))) (q (q (q (w 0x198c07787dd0faa 0x3ec1e080dc81df 0x10dc190847f08f6 0x12d420f82b919fa) (w 0x198c2ea80ef0cc6 0x159c04340dd81de 0xdd2043c9dd0926 0x63417a8739035a)) (q (w 0x109c1d280870fda 0x1f743ed845b08ba 0x3be3ea819b0ea6 0xdd421083a50b1d) (w 0xbd439c81ad09ae 0x1bec1df87ed031a 0x126c31688f51252 0x1d4c2d780ef01a6))) (q (q (w 0x66c3ed87dd0faa 0x3aa077c0dd0b4a 0x42e22e84590876 0x1c6c38f81071079) (w 0x41e1fe892f0e12 0x17c428d898b0a05 0x7dc3af410d88b2 0x22cc16a8685061a)) (q (w 0x2404003807b0c22 0x11640858427021a 0x74c2658107074a 0x10040aa8bc100b2) (w 0x62c0c2805b09ae 0x18b447a8031031a 0x1fc31886910ca2 0x41e01b80dd01de))))) (q (q (q (q (w 0x1ff440289d30ea9 0x18b449481070fea 0x2f0403f8059030a 0x1f9a03fc0ef01ba) (w 0x1a8403482b117f6 0xcbc2498cb103da 0x24042b487ed05a6 0x1f943a981d1000e)) (q (w 0x1f744c787d507c6 0x9fa03fc0ef00fe 0x3be25a84370b1a 0x3740aa84b5027a) (w 0x4362d2810780fe 0x10043ce851d0fc9 0x17742ed848509ae 0xaac1978567092e))) (q (q (w 0x4660cd87530202 0x1f9c00385e103b5 0x18c432882f50d46 0x4040c68711140a) (w 0x4f63ea819b0ea6 0x3dc1d281ad07f9 0x177422d845d090a 0xcbc08c856701a6)) (q (w 0x1a4409e87ed0556 0x281431686310df6 0x63408087110562 0x4340cd87d50ea6) (w 0x1fe06e807f020e 0x37602d894714c5 0x1e541d2817d0215 0xac31886250d22)))) (q (q (q (w 0x1c6a083c15502b6 0x41c039820718c6 0x5543c581fb01ba 0x308c46440738392) (w 0x1cc0c0894701ba 0x1ce11681c9048e 0x189402e86d503f5 0x1760aa878b10be)) (q (w 0x251c27c8c3707e1 0x1c3c02e818102aa 0x18c444586910d5a 0x1cc0038c8700f6) (w 0x11141d788a480bb 0xf140f984d309a2 0x10ec151894916da 0xff41fd83a508b2))) (q (q (w 0x27ac464827c80e7 0xb540e18073061a 0x8bc0fb895f0526 0x194434886ad0e1e) (w 0x222c47a86cd0df6 0x321c03d862d0c62 0x1fc02e8901000e 0x263202ec6d7006e)) (q (w 0x15bc140865d0e0e 0x1a4c0d2850c80e7 0x1ec4af86530c12 0xd9445d40dd82aa) (w 0x21dc3a580690226 0x170427a82f703ca 0x24040e485710b7a 0xe9406e80070a92))))))))) (q (q (q (q (q (q (q (q (w 0x34c36b845b08ba 0x17406c82d9045e 0xc4039807f006e 0x255c55487fe80bb) (w 0x30245128279022e 0x8bc3c687130dae 0x1fdc3fa88050916 0x174018807300fe)) (q (w 0x1ec5b681ee80bb 0x1a442b48901000e 0x55c531863104e2 0x37648e8407194e) (w 0xf1c50981870e49 0x37406c886d0e92 0x168c6538cfd199a 0x17602e807f083e))) (q (q (w 0x1cbc20080f91785 0x24b43f240dd8fbe 0x55406e85691202 0x32a206ec7d50fba) (w 0x1c245854906ee 0x37405681d11846 0x3763ea87dd0fbe 0x12e438881870e65)) (q (w 0x1f943f683650f1a 0x1f7401885a700e6 0x1f7c2d4878f131e 0x1fc02e80dd01a6) (w 0xd64052830c80e7 0x1ab412281e103da 0x1a400f82730c16 0x44438886a911de)))) (q (q (q (w 0xd943c689c11a1e 0x15241bb87ed0916 0x1f940e883c7000e 0x37406980730fd6) (w 0x263c3ee807f0fbe 0x1743c787d50fc2 0x1f9a02ec5a5003f 0x1fb407b848b0a7e)) (q (w 0x1b641884073884e 0x1cc17a87dd065a 0x116c22e8427074a 0x1f1c38840738fba) (w 0x2f0c20485450a16 0x60420d40a58802 0x294531848d0ea6 0x34c44a86310d22))) (q (q (w 0x263c3ea866300e6 0x7c02e87df0fba 0x1b84537401f80fe 0x172c1d283a90dfa) (w 0x1174217838080bb 0x1bbc00f407388b6 0xdc21b835481bb 0x1c03d82b919f2)) (q (w 0x169425a807f01ba 0xd8400f40dd803e 0x7645d440f78b4a 0x257a083c7f710a6) (w 0x64401f8ceb0952 0x8bc07d82e7020e 0x66426c89a107ce 0x10dc2e78077011a))))) (q (q (q (q (w 0x18c447a86cd0ca2 0x1ec07b815b0c5a 0x1c35e807f02aa 0x37400f84b51202) (w 0x1544388403f8b4a 0x10a42f786db04e6 0x1fb42828c7b09ea 0x240435187e514da)) (q (w 0x175c3f640778a92 0x12042e58a6d0fca 0x1b6c242815901f6 0x1a5449184d1115a) (w 0x1c642806f0056 0x10e43c883cd00ee 0x117422d839f074a 0x1f6c0aa8a5f00e6))) (q (q (w 0x7c0698077814a 0xfc03f87df0cc6 0x40424e8a6281bb 0x20041f4815281ef) (w 0x2f43c880b10242 0x1d4c09283510e82 0x8b43f68a4f01ee 0x152448086a309ba)) (q (w 0x2943ea87db02aa 0x6c07540bd9812 0x10e434380ed074e 0xf6422c848f08d6) (w 0x1bc1fd83a5075e 0x13442698691088a 0x3214643802b0c62 0x55403b80bd000e)))) (q (q (q (w 0x2942d487e1003e 0xfc03f87df0cc6 0x7c01f85d501ba 0x7e1d284fe8037) (w 0xa8a01fc0ad1095 0x1de1d083630876 0x203a03fc96f0fb9 0x2963c4852705ce)) (q (w 0x1c2c3c18c4b0f11 0x10e421240ad8ef2 0x37631f8a3c817b 0x19a07bc01b00cd) (w 0x1b22083c01b05ea 0x1dc086c37709de 0x4462d280f70722 0x44e3c1896110ad))) (q (q (w 0x1bbc5d5828d0159 0x1e243c186d5000e 0x1d340c088a10e16 0x1dc43c4880f0226) (w 0x13dc2e140ad8036 0x3436a80068227 0x4663aa87670e12 0x98c12e833906b5)) (q (w 0x289c4c1897312fe 0x1ac435789450df6 0x14a424e840f09a2 0x1fe43c988050e26) (w 0x12d409780328243 0x1edc183886b108e 0x1b4003878b10ae 0x464090800d14f2)))))) (q (q (q (q (q (w 0x2b40ba816b0b52 0x169401f80f70222 0x210409785788067 0x7dc35582d30782) (w 0x3453c80070d36 0x1c843b088751a12 0x5ac01985950ffe 0x169408880ad02ea)) (q (w 0x214a019c0f7007e 0x1c69e811119de 0x1fdc42681c902ea 0x6c01f80330ef6) (w 0x502056c1070067 0x1694280811704f6 0x1f0c00d80670a16 0x1a019c033015a))) (q (q (w 0x8c404540ad8396 0x41e11882088117 0x1a090c249000d 0x8f40034125840a) (w 0x4f61188288825f 0x2a220a1c2311529 0x8c452d41818462 0x12e0258006832b)) (q (w 0xf720cdc2311ac9 0x193400341a58462 0x70e118870c8357 0x1a0e4c2310a31) (w 0x3f400341cb8966 0x6fe11881be81fb 0x7320e7c215000d 0x1f3c00341cd8462)))) (q (q (q (w 0x36006800683a3 0x1a0e9c2310715 0x3340034097812e 0x32e0658006819b) (w 0x1a011c023000d 0x11400341d986d2 0x76e1188d3c808b 0x2920eec2311531)) (q (w 0x2bc00340a58462 0x1e0618006815f 0xc2a061c0330fc9 0x51404a8b910292) (w 0x194c47a86170d3e 0x1f9c12b88bd0c9e 0x37c2a285e100ea 0x5ac3a985cb0be6))) (q (q (w 0x1c4420480c30faa 0x1f7c00d876f02ea 0x309c02240958066 0x1ca43e184dd0cc6) (w 0x5ac04a87ed0516 0x1f7c00d876f02ea 0x276c5d140458066 0x1f74084848d012b)) (q (w 0x1c440618409008a 0x1f7c0b581750ea6 0x6c01987d50ede 0x1162d281d88067) (w 0x12d43bc814f136d 0x1d3436a87fb0b4a 0x1e244078185179e 0x6c3b887810f06))))) (q (q (q (q (w 0x30e01981110996 0x30e06181790065 0x142c0dd85010281 0x30c17a87c30b4a) (w 0x1a82061c0f70066 0x21a06fc1090926 0x5e43b740878aca 0x6e00d80330186)) (q (w 0x197c33586f90105 0x20e0b487148067 0x161a061c16d0589 0x112c02040f7823a) (w 0x7e0e0801e8083 0x6c3f7802d0fed 0x5161cd83308223 0x16620a4c8430b01))) (q (q (w 0x15a41b18077057a 0x16467b40778b4a 0x51a0e0c7f30b4a 0x1fd43aa811d823a) (w 0x2f341958485093a 0x1b9c33a837283c3 0x1cd413284bf05c6 0xb140b481670e26)) (q (w 0x1fdc088877103c2 0x14a400d87ef0b4a 0x1ff43ff8045100a 0x34d435041e1918a) (w 0x6c0cb82c500b6 0x16e3fa88050ffa 0x1c4c08c8d350c65 0x16c3b8817702da)))) (q (q (q (w 0x201467c81e101de 0x1ff43f985a5008a 0x1163ff801b0fde 0x149c34f85e50afd) (w 0x16e61c86070ce6 0x184c2428527192d 0x16e02d831f0cba 0x6c3f785a519ee)) (q (w 0x4663fb80450ffe 0x1214245811d0fe9 0x1dc43038c97058a 0x46440285290222) (w 0x1fbc3fe85a50fee 0x44602287ff0036 0x30c3a741198382 0x135c33e84010ee2))) (q (q (w 0x14a440180ef0062 0x44408c88050b46 0x1fcc2d2804504aa 0x1ffc00d87ef0ffa) (w 0x102c28e83fa808b 0x30e63a84bf00ea 0x44600d805300cd 0x1da08cc01b0059)) (q (w 0x1de2d28111021a 0x1dcc3bd805b0f05 0x1e603c85ce821b 0x202c0d3848b0129) (w 0x343b9895300f2 0x204408880450b4a 0x6c40680771032 0x1e40d9880a812b))))))) (q (q (q (q (q (q (w 0x2540aa8953166a 0x1dc0888819101a 0x1e600d85a5008a 0x254c36a80830dc5) (w 0x204c02280790ee6 0x203403b88191022 0x1e2203cc0950036 0x1e2041c01b005a)) (q (w 0x1442e740958232 0x203c5e6875900a3 0x20c19380950f02 0x1e408880770b4a) (w 0x1e0a041c045001a 0x6c0068083005a 0xa041c079008a 0x214c006877b00a2))) (q (q (w 0x169400d80830da2 0x1e40888077008a 0x8d40a8820e80a3 0x14ac44d83b7088a) (w 0x27640d4814b1722 0x131c35b86e70f96 0x21bc3da88651a32 0x4442d48077008a)) (q (w 0x20e028807904aa 0x125466880a70085 0x2e4404f83df076e 0x1a7c3e584070296) (w 0x19cc42a8923128a 0x2a4414b866b0ce2 0x1142d282550106 0x10e028807900ee)))) (q (q (q (w 0xa7c27885770209 0x173c21b86570b86 0x1d841698841096a 0x25f408c878302d2) (w 0x21d44348ceb052e 0x1dc02285a50086 0x10e02880790222 0x213442581fd10a5)) (q (w 0x1dc02280510086 0x16448d404380f2 0x202402185a500a3 0x6c48c40798036) (w 0xf1c50987148107 0x202c0d3820b0306 0x20c006877301de 0x2024409881100f2))) (q (q (w 0x10c02285a50036 0x1c9c45b8a1080f3 0x234418240838f12 0x25616b82d10612) (w 0x1e043858abb0f05 0x9dc04a8157014f 0x5fc16284df0106 0x1dc03c801b0312)) (q (w 0xc426b8401001a 0x10c5e0804501de 0x20a04ac1110b4a 0x1c6a041c7891a2a) (w 0x222c199828509ce 0xe417183050cd6 0x10c5e080ef012a 0x11403b81110b4a))))) (q (q (q (q (w 0x1e404180a700f2 0x135c200800d00ee 0x2f0402280ef0062 0x1de08885a50086) (w 0x115422d80b11719 0x1dc20c85770862 0x3bc01884d7012a 0x1694088800d1782)) (q (w 0x224a006c043008a 0x196c10584df04ee 0x6240bf8b250106 0x100402c800d0036) (w 0x114077803109ae 0x10c08885a51782 0x69c59a844880ef 0x6c40887731016))) (q (q (w 0x60c335830480f3 0xccc64382ad1116 0x1e417180590036 0x16945e0804501de) (w 0x1dc01c800d0222 0x7f43c440778086 0x1e403b87830f02 0x4445e080ef00b2)) (q (w 0x3402180450b4a 0x21bc061872680ef 0x2534320883e80f3 0x16f42c28079052e) (w 0x248c44d80c50a0a 0xdc433889450cd6 0x20c0a488408107 0xdc4171866b1246)))) (q (q (q (w 0x5b459682c50416 0x5cc200803902ee 0x164077803109ae 0x1dc0aa80671782) (w 0x1142d2801b001a 0x14d413a400d8086 0xa46134039801a 0xa426e809c8053)) (q (w 0xe6088800d0072 0x135a021c4b50439 0x1162c8813f0e7e 0x3400d80370fdd) (w 0x444066811680ef 0xbea041c5a5001a 0x19e40f1855b1482 0x1dc408b896513ca))) (q (q (w 0x6c01b87f7005a 0x20c0d284dd00ee 0xde0888039001a 0x1e6401c85a50089) (w 0xdc00681110a96 0x68c0ce8746801b 0xe60f680a8806f 0x4ca022c39f0289)) (q (w 0x1f9c00d8711081e 0xddc1774077801a 0xadc26740838fba 0x68c0d08410812b) (w 0xe2401b40a7871e 0x1dbc2ea8002806f 0x143ef40038fae 0x3400d87d70ede)))))) (q (q (q (q (q (w 0x3400d8002800b 0x8e400f83fc8007 0x2a621b8190803f 0x270a062c51103b9) (w 0x140014027804e 0x3400d87d68007 0x15c49180dc800b 0x99423380f50352)) (q (w 0x59c38887330142 0xc1c1e3875302d2 0x1e3c3ea85a90036 0xa2a02bc00d0fc2) (w 0x343f6807702d2 0x99404c40778006 0x5a40b387110142 0x9bc18380570ea6))) (q (q (w 0x6c3fd81ab00ee 0x1f9426e87d50cc6 0xc00287e71786 0x343ef4057801a) (w 0x209a02bc0570133 0x9bc5d284850ad6 0xc1c19288e30fba 0x31d438881690ea6)) (q (w 0x197c2f087e500ee 0x1e3c3ea81a91136 0x2f0c47982550006 0x1f9c00d87d700ae) (w 0x1da001c099001a 0x1b9202bc00303b2 0x75425840999786 0x226c0108235019e)))) (q (q (q (w 0x169c67181a90c8e 0x101c47988030f62 0xc006800504aa 0x16c03b402180ae) (w 0xc02b80050042 0x8600687e68007 0xe00687df0006 0x17a02bc00d0ba9)) (q (w 0x343b7405f9ae6 0x1fb2029c01b00a6 0xc943f287dd01be 0x198c3a982b503b2) (w 0x6c3eb87d507c6 0x343f38003001a 0x17840848aec80ef 0x1d4c2ea83250fba))) (q (q (w 0x1f541f1866304aa 0xc006801b0fae 0x1de00687e700ee 0x1cc3b5841309ad) (w 0x104c40040cf94a2 0x33c3b580eb09ae 0x165c1b340cf8312 0x1ce426b84191982)) (q (w 0x1f7404387ed0312 0x6ac0e58a4f019e 0x231403b801b09ba 0xc1f187530faa) (w 0x136c10f4087801a 0x18e402c86590fda 0x1f741f187530b52 0x1c4404387e500ae))))) (q (q (q (q (w 0x1d4c19281010e32 0x1f5c3ea83e30ede 0xc03b800d0036 0xc9401d8cdc80af) (w 0xf8c3b78c850ea6 0x3400d87d70faa 0x86010800300ae 0x25140d585590141)) (q (w 0x994585867109ba 0x1f5c3ea87110ea6 0x5cc0b6800d0036 0xc03b802102ee) (w 0x25142ac801e8077 0x19ac338889b1246 0x1d4c20580751616 0x6c3eb87d50e22))) (q (q (w 0x7e596816d001a 0x15e00181770041 0x1dc00d803b003e 0x1da00fc0210006) (w 0x8600f800301de 0xf8c3f2805f0fd9 0x3400d87d70faa 0x23b201dc7fb0ad2)) (q (w 0xf8c38887530bc2 0x3400d87d70faa 0x7c010803b00bf 0x343f3800300ae) (w 0x6c05740039782 0x36a00fc003001a 0xb43ef4021813e 0xb6002800d0036)))) (q (q (q (w 0xc00680070fa9 0x29ca002c01f000a 0xc9466e89651116 0x1f541f18c850ea6) (w 0xc006801b0fae 0x1dbc029802d000a 0x143314007801a 0x142c26e8180800b)) (q (w 0x198c00280030a8a 0x7e00685d5000b 0x6c3ea82c10105 0xc2a28005001a) (w 0x124c01a82d2805b 0xdbc3f6866b0cda 0x5dc02f839703b2 0x7c3ee87e50212))) (q (q (w 0x1f541f18753064a 0x1c006801b0fae 0x110a016c02d000a 0x92c0eb82590072) (w 0x8dc35383df00d2 0xcc0b487110812 0xf1c3f6848b064e 0x14d427587e50ad2)) (q (w 0x140168003000e 0x1f843ea801b0fae 0x3400f87dd0fbe 0x2740b48ad68067) (w 0xb400280070006 0x1f7c3ea801b0fae 0xcc006801f0fba 0x134404987108067)))))))) (q (q (q (q (q (q (w 0x1ab40f48371029a 0x7b42f086750c52 0x2e8c03186a911de 0x123408487e5078e) (w 0x1d4c192801f0fba 0x1c00187df0066 0x343ea801b0fae 0xd62c8813e8067)) (q (w 0x14d41bb82c30fd9 0x1d4c3ea801b0fae 0x1f941e3800702da 0xd4006801f0fba) (w 0xc002802d0066 0xc0bb805e8007 0x343ed80070066 0xa002c3030007))) (q (q (w 0xa7400140078026 0x4e19f8002801b 0xa00dc3490005 0x143c001401f868e) (w 0xce09a8002805b 0xa01cc1270005 0x4b4001403b8262 0x15e091800280a7)) (q (w 0xa02fc3130005 0x47c00140638252 0x20e18b800280ef 0xa043c31b0005) (w 0x173400140938632 0x33e1a78002815f 0xa06dc31d0005 0x174c00140dd862a)))) (q (q (q (w 0x3ae17f800281bf 0xa07ac30f0005 0x49400140f381e6 0x4161a280028203) (w 0xa084c3410005 0xd3400141118406 0x4761a580028233 0xa08fc0051039)) (q (w 0x243400141239222 0x49e4518002824b 0xa094cadf0005 0x2204001412d8552) (w 0x4ce35a80028263 0xa09aca5d0005 0x2c7c001413f832a 0x5265ab8002828b))) (q (q (w 0xa0a6cb7d0005 0x303400141519676 0x606443800282af 0xa0cacaaf0005) (w 0x155c00141978336 0x6863d680028337 0x2aa0d3cd8d0005 0x70c0014005800a)) (q (w 0x6a60e480028157 0xa0d9cbf90005 0x139400141c1973a 0x72636180028387) (w 0xa07ec0fd0005 0x8a4001406b80d6 0x75e0fa800283ab 0xa0dfc1bf0005))))) (q (q (q (q (w 0x1bdc00141cf839e 0x776376800283b3 0xa042c0850005 0x2b4400141e197ce) (w 0x74e0e9800283cb 0xa04bc0970005 0x274407040038046 0x37c21b8561011e)) (q (w 0x167c2c98d6c8047 0xb2421b80df0046 0x3ac2754023811e 0x15c03b81b0811f) (w 0x37c5b9809681c3 0x7a61f1896e8363 0x20320f9c663039d 0x206438a880b0f1a))) (q (q (w 0xbc41be41f59022 0x7ee27a85c483ef 0x163a0fec1f308ba 0x166c46285f301be) (w 0x3cc26e81ab0eb6 0x2c416581fb03e6 0x17cc07a800d03fa 0x13740d5875b118a)) (q (w 0x282058c1f301e6 0x2c417c87d109ea 0x17cc07a81f70202 0x13740d5875b118a) (w 0x1f7a050c1f301e6 0x1f9c3f287ed033e 0x18406084850b4a 0x1d6c00681570306)))) (q (q (q (w 0x3cc0f984dd0356 0x1f74658875280c3 0x2e5c3f287ed0163 0x1943ef40c18b4a) (w 0x16945cb84330fce 0x3040c180610746 0x14141d280690112 0x13f452c850318f2)) (q (w 0x17cc06f80f50142 0x340ab8101118a 0x13740d5875b012e 0x342030c0f303e6) (w 0x1fb43ee87df0916 0x19612585a50fce 0x2260c18185051d 0x40c050c5630999))) (q (q (w 0x1f743a9821f0926 0x2e5c060c7e50fda 0x19400b80890b4a 0x4bc27e85050362) (w 0x25c006815700c2 0x6ac3ad8101118a 0x3607981f309ba 0x3600684dd0395)) (q (w 0x36006805f0ff5 0x2e400bc51508b5 0x37c0f281d901b6 0x47460c405f801a) (w 0x53400b406182a2 0x18400a811d01ba 0x5600684dd03a2 0x25bc65880690301)))))) (q (q (w 0x1f943f687dd0ea6 0x5e2d28b971832 0x231400a84dd03a2 0x5602f800d01fa) (w 0x37415f82bb0b81 0x3400a81f3003e 0x2e5c06087e6802b 0x3f402f80150b4a)) (q (w 0x7e06f87fa802b 0xffc1e38b5b0f49 0x47c0ce86690d76 0x3ec462807700ae) (w 0x231426e81d1002e 0x3400a801f01fa 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136901345615986),(1,1302574),(2,32342344757422825855483921),(3,16107061360),(6,8855310947727142969390),(8,98967590600843),(9,12953559221),(10,8855310940580048953390),(11,72542707324313153127211054),(12,657604719695413264),(13,16980091061),(14,123707944271896),(15,1794094),(16,15054128499942016950297),(17,9298276030116714266738),(18,1072086299564922611997169934350),(19,34156139337730740969553951),(20,1139547611097481263),(21,194069171265550),(22,873796743262683250),(23,130857051480199),(24,14832844914),(25,14698111115),(26,9187564039926638461042),(27,1121528808165425286),(28,14698127515),(29,14698143899),(30,9298280541960061239411),(31,15033966698),(32,1121530462869364949),(33,1121520566727778418),(34,76473782584190413385146562),(35,2398328957551734112270),(37,71938244396498038509682734),(40,9335065917878705209408),(41,10671579275),(44,1139547610023477362),(45,76473745082646489094168623),(46,827020418881294876201508528159),(49,10671579283),(51,16643448862),(53,138005421367465),(54,10671513714),(55,1504246260704862239),(57,120410215039126),(60,7464753769373254538540397038673967),(63,8855419025870922629151),(65,137451571396778),(66,106115020046450),(67,137451571331226),(69,648596970684858415),(70,14698487922),(71,16174170158),(73,137451571396762),(74,517287686287239341286995271216470185050184),(76,74962255762222477985890351),(78,139104932995186),(79,193522435891277),(80,309519770608105089564041502746),(82,76171513983551942179545118),(83,9224470995437465157746),(84,75565943913291094639763470),(85,1125997773713391663),(86,11208286254),(87,2072827),(88,65892213116157068319121422),(89,4169401050506224386062),(93,121510732996722),(94,14698094739),(97,911224825362320089968539983889),(98,136904365908015),(99,616566077734620780362648477750),(100,1771099123350428106766),(101,76171588022775453735804974),(102,136905372344366),(103,16980091037),(106,15089589791725851959306),(111,2056411),(112,873797844049551494),(114,14094114951),(117,2056306),(119,1121520016971808882),(120,4169175852932669816849),(123,9224358436237267427485),(124,136905372598386),(126,2072622),(127,58488567363354081573105672748999655449),(130,16980123837),(131,94569476735023),(132,12953559213),(133,891799597839597682),(134,5132066196407250919636324225245214),(135,1020098864315142830951682637858),(136,11611234443),(137,131406875025522),(138,37783101309053562094321711),(139,136905372336242),(140,16980091053),(141,139104865214519),(144,1071950180943773742),(145,87421577379930),(146,1126006022064193709),(147,2072814),(148,87421577379894),(149,2398346975799608074265),(150,1974386),(152,139104060408001),(153,120410617757835),(154,139101174317210),(155,124259512238194),(156,981871590655615111),(157,1139547609620824178),(158,8855234387083904811055),(159,1139508572595503151),(160,1121528810447405224),(161,1044959371652964399),(162,120409141100703),(163,120960977158258),(164,864778550032515136),(165,193521630584920),(166,846775697401921687),(167,119857371242526),(168,846775697401921682),(174,1585335794821455960),(176,94018043199622),(177,1126020313701761138),(199,10201333784),(200,75565944345636658867331086),(202,1076466426163077274),(203,76471716120960510832197679),(204,75567051150331116133040242),(205,120960977576075),(208,87421577379868),(209,124804368777350),(210,1135044011470110767),(211,1080951332146298992),(212,7158030330817216921647),(214,131956160462929),(215,80273610948723),(217,120960977551517),(218,202317723639905),(219,12322934006825852723217),(221,1121528813467312242),(222,1121523862712033394),(223,14698045487),(224,2072817),(225,75565907317072962985902236),(226,1589829498441433102),(227,1324087979945549830),(228,1126003273016623219),(230,1135039608456790063),(231,933934),(233,1139516820543602735),(234,14698078355),(235,120960977551519),(236,1125993375666946163),(237,8855446040868395819055),(238,139100167594141),(239,10268860530),(240,1139540463198101697),(244,8855450544467687686175),(245,1288059733152096281),(247,2031722),(249,2031662),(250,76170591758956941432848415),(251,1121502422705283248),(265,138554573168829),(267,386577386038335467288713041540026365878298),(269,75565943913282297405890574),(271,37783101309056862373797917),(274,136905372442797),(275,264949393471234821048244518918),(277,75264524673617569682432114),(288,75259801672071070236409903),(303,1012731670813146649329471389730),(307,7464223873909382364845528995692578),(310,282280555681626284707690012697),(323,75565944345659198856101902),(328,34155733486824979280683033),(333,16980516978),(338,98968060182643),(339,75565944345627861633458190),(348,14697832562),(384,123709823869042),(400,123709890977906),(406,1558365323340988442),(409,1013393482733314071),(410,136347495653451),(414,559615396757690455727971287154),(417,19647073926784454857244686),(425,9335178535360402038965),(432,14697775127),(437,9335173996571838972018),(443,16980492402),(447,4868323042019628170178961472880654),(450,139104932806770),(451,986404330562715842),(454,9187563984943539822621),(465,116561924391106),(473,945842793569402910),(477,1139547610761871474),(485,711652314142883979),(493,1139531666702352588),(497,15100780598),(499,1126030213669077197),(518,13578388967448719925321),(522,136352327991353),(529,131956429430928),(532,13577366650333239771233),(539,14698569842),(548,8301516768359286521870),(552,132503030833198),(565,36271464338120168576712728),(572,121510196109427),(583,1769969634775760968),(598,106113542832144),(605,1139532215182966941),(609,1135030266232520860),(610,37783101309056312618123281),(622,1859699),(629,16779190318),(637,292764215570456607),(643,1585335795895246939),(644,1621361843598065704),(651,124808731189362),(662,1253511),(669,1085484072456175761),(678,675590527747964942),(679,9298280541959792762994),(680,227054520098833),(685,134705409843314),(694,9335178535360402260172),(695,139104933027954),(697,134704335839346),(699,136905641074802),(700,120410080493682),(701,1135044010866016371),(712,136905372639346),(713,1126024166489366642),(716,9335178538109181067445),(723,224308426063926),(737,14698463346),(746,14697775158),(753,1135044010866090099),(755,626473226929687867000272519362),(763,37783101309056312618262575),(765,13577884607723579703350),(769,14942425704640249831496),(771,4169450602748791193647),(774,14697947250),(777,1139547610761625714),(778,1139547610493157490),(780,15101296721),(781,120407999996018),(786,106394770294026689950908432),(787,3416349),(793,37783101309053562094067729),(800,1134992875118633051),(801,3186983),(802,74961444308177658892451953),(803,3350823),(804,128107802738802),(811,14698070130),(814,1139547609687883890),(817,2031731),(826,3547457),(829,130869909614858166656557073),(830,508942495712141343),(837,4169450593403546238990),(838,37783101309053013345042446),(840,3481935),(847,3514721),(853,436899746356256785),(861,80273610948714),(868,139104932921458),(869,3383659),(870,3416427),(871,16107069552),(875,136902151151730),(880,1139532216458084546),(884,67705454140998943064186894),(893,3416445),(894,1504242962169978911),(895,1013431422797365278),(899,1139547609687761010),(903,100954604177821756203958286),(918,14295416946),(924,1139534415615557826),(931,136905372745894),(935,4169450593402942357552),(936,136905574121529),(940,9298167939323516395550),(941,98967590625448),(942,1008912429134643228),(949,1013431426891710658),(959,100953570727747033158467615),(962,8265006121920630620221),(965,131956428898385),(966,4612167956919937654801),(968,80273610948662),(971,13356357008817132494946),(987,1134987379708313724),(1031,1080950780377014302),(1093,3383583),(1101,3383599),(1110,3547423),(1111,1441214007528063023),(1115,138553095848011),(1122,1957934),(1125,1288059732078305294),(1127,9335128978718580891786),(1132,2398346971950243561486),(1143,3383643),(1145,4464621025927287545903),(1156,16644292638),(1165,16644571200),(1166,16644833376),(1168,1080987620392738960),(1169,3383631),(1172,3416411),(1178,1589907020788990000),(1180,2398328957551734079502),(1186,3481969),(1187,1135030266030686301),(1188,1008926170479853643),(1193,1080969470195408960),(1217,13577366650333239574576),(1225,13577312604387119996975),(1229,648548036309671951),(1232,1126020317460406426),(1236,1441220604597829661),(1237,123617277192009961460531234),(1260,13577312604388260847663),(1266,16712106225),(1285,1914091971287580689),(1299,13577366650333239771216),(1302,16711491737),(1304,4169432579004432842800),(1310,1504381501306388552),(1314,14020088509751939129436),(1320,1646742),(1323,4612231007314788229180),(1327,1228935),(1340,1302663),(1374,119853948690486),(1377,1441220604597829685),(1378,117269494144196338226946082),(1385,98967590600758),(1419,11806425149669825175577),(1426,86871082655759),(1430,1080969473349263407),(1431,1585335794821431325),(1433,1504264404458881038),(1434,864777994169081871),(1444,810742502202261534),(1445,37783101309053011197304846),(1447,864790096045736000),(1448,9298244511517264707756),(1457,1135026963334570077),(1458,9150566928848098377817),(1462,1504261105521393678),(1467,87421510402183),(1478,115459325362322),(1480,193521630584924),(1483,10604142622),(1493,9298140884736309698590),(1504,195),(1505,131947905556534),(1506,4612208486566060294173),(1510,4612194984015663169596),(1511,869281595943796752),(1525,124806650757288),(1537,8855148803289835233310),(1539,15200680128819680116784),(1540,16711688361),(1567,2398328957001978265617),(1597,136904834940982),(1598,131951059804241),(1602,86865042857999),(1603,157233317142550),(1607,292766964282376209),(1610,864770297587687439),(1611,4169450602750603173935),(1616,4169401060404111015983),(1619,16644784218),(1620,16913465468),(1621,3948017612969421807630),(1622,16644276252),(1624,4612167953617376223246),(1634,2398324453953180524558),(1637,136905573605529),(1640,1135026959979126877),(1662,16644964464),(1666,9298275991627162722397),(1706,1661890389269217327),(1715,12765858518331776286746),(1718,1126020867820241035),(1720,13577312604388730609711),(1739,12766281925968196763674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d4c24980a1043d 0x1f9c3f287ed0fba 0x5c07085a5172e 0x3f400a80fb003e) (w 0x48426e802e802b 0x3400a88c5015a 0x2dc025400d839e 0x894228803d029a)) (q (w 0x32c03588c50282 0x13ac07e808f09ba 0x6e40668b50802b 0x2314006850b002a) (w 0xe00181f301fa 0x2bc0e982bf06a5 0x4c0fb400d8372 0x560488bce8027))) (q (q (w 0xe9402e8abd0df9 0x179a00bc00308ba 0x3ec19687910336 0x5c21380bf08f2) (w 0x1f940578a5f08b6 0x1a5400184dd018a 0x1ce42f640178d52 0x43c13387df0a4e)) (q (w 0x222c0f8831f055e 0x56c064893911b2 0x94373801701a6 0x1f843c780af04aa) (w 0xc26e80c50b42 0x5e3f287e70cc6 0x12ec3ee8cab0ea5 0x4c41d184850956)))) (q (q (q (w 0x7240888223119e 0x4140068c0915a6 0x31400b87d7024e 0x137405780030cc6) (w 0x16943b781c10fca 0x3600185a5190a 0x2f3a00bc2270475 0x1de40a781b71666)) (q (w 0x1d4a00fc7810006 0x12741e084850366 0x1adc34a8b331722 0x1344242819a804b) (w 0x297c039802b0f22 0x22b464380d30872 0xc5e18191004a 0x1d3a012c0df0fce))) (q (q (w 0x301a017c255066e 0x63438882570aa2 0x135c200802f0fae 0x1d4c33180c50ed6) (w 0xc01287df07c6 0x1f943f3852909ba 0xbe0158506804b 0x1d4c1f187df1786)) (q (w 0x1f9c01287dd1962 0x198a012c7e50fda 0x321426e8025034a 0x342d2876f0006) (w 0x35b40cd8386801b 0x1662012c0df0ed6 0x3fc12f401b8036 0x1ab4010824d049e))))) (q (q (q (q (w 0x7e411d403d8cd6 0x35c32380d5038e 0x190c0e380168097 0x2b0a00bc24f158a) (w 0x1adc33a801705d2 0x35c127804b0042 0x222c0ac8c870146 0xf444d807b007a)) (q (w 0x86202846a802f 0x13842718d7110b1 0x21140ae887a8097 0x1694094405790a2) (w 0x954246824080bb 0x1f7c3eb87530fba 0x17e36780030b4a 0x1b840cb819b0745))) (q (q (w 0x2bc00181bf008a 0xc26e80c500be 0x2c152813e808b 0x6c00180450012) (w 0x29e402e400b815e 0x179c1f985ec808b 0x12ec15280b502a6 0x11400581dd019e)) (q (w 0x6c26e8003018a 0x452005c0af001a 0x18624e805f866e 0x1d4c3f687e70fca) (w 0x5a42d287df0fae 0x196005800d0006 0x76415281b9020d 0x39c0d740698156)))) (q (q (q (w 0x34001808b02ca 0x131407b87dc80d7 0x1f9c38887e5018a 0x64c2d287df0fda) (w 0x154026816501c6 0x3c26e8b2d03b2 0x1f9426287dc80e7 0x1f7c3f687e70e22)) (q (w 0x1ac03980df0b4a 0xc596800b001a 0x1140068a7900ca 0x692005c663001a) (w 0x1374014c0030052 0x2dda005c6630016 0x1ce006806581d2 0x302409e80130eb5))) (q (q (w 0x4240a840778222 0x4c00840898372 0x302403b8089027a 0xc0ba806b0cc6) (w 0x198a009c00b001a 0x4e26e80130052 0x39c0b281750115 0x340018013001e)) (q (w 0x17400680650016 0x29e4006400b801a 0x22c0b2400b8016 0x1c4418f8c8e8027) (w 0xa942d280930fae 0x7640f680030036 0x5dc0938545015e 0x176331800b001a)))))) (q (q (q (q (q (w 0x19600581770019 0x37c03480c50049 0x9600584dd0006 0x1a62f189210af5) (w 0x31ec02fc49300bd 0x1d4c3ee87e50fda 0x9403485a50fae 0x1d1a012c00b0006)) (q (w 0xc26e8025039a 0x96331805d00ca 0x2c01285a507c5 0x39c0bb8012804b) (w 0x2c0068025001e 0x1e443a400f8006 0x3e039800e8027 0x3c00581790019))) (q (q (w 0x18ca005c00d008a 0x643db81a70926 0x48c0d081490d76 0x30a006c06300a6) (w 0x3e44d8923128a 0x2db41d285c31015 0x66005800300de 0x6420080f912a5)) (q (w 0x2044406800b1236 0x7ac3188691166a 0xc39b87d70ee6 0x95402d86e88033) (w 0x1ec005809d000e 0x26448e40258006 0xc012867d008b 0x4ea012c00b000e)))) (q (q (q (w 0x1961c2805d8016 0x64005829b0049 0x2f0c34687dc804b 0x1f943f687df0baa) (w 0x2c00382550cfa 0x1f72034c00300f6 0x13ec3ef85d5018e 0xc00581170496)) (q (w 0x232a035c5450a96 0x1d243d8803d1116 0x1ec2d184fb10c2 0x11a449a815c807b) (w 0x17543f580170fba 0xf43c787e10e66 0x105448e81ef1952 0xc005806900d6))) (q (q (w 0x58c0ea83ca802f 0x6201ec0eb0cae 0xa6a00bc025002e 0x27408640258016) (w 0x2762034c00b0006 0xc40780071aaa 0xcc1d9406b8016 0x11c201ec437007a)) (q (w 0x53c0ae8d6704da 0x27c01e87790eb2 0x19ac33988ef0d3e 0x1ac08b824b06e6) (w 0x2c48480690f12 0x1dbc171877b0efa 0x5e00b872b0032 0x6600b800b00a1))))) (q (q (q (q (w 0xc33e829b000d 0x40c224403d8016 0xf8c3ee875300a3 0x1ec01e87e50baa) (w 0x5c00c80030016 0x202c30c8b6c8033 0x18c407786910062 0x204459a891b03d6)) (q (w 0xf600580030fae 0x1c9419b81831959 0x1c12581171952 0x19f427d812b187e) (w 0xc19982e30b46 0xf8c05840698016 0x1f943f6806b8baa 0x2c001807b00d2))) (q (q (w 0x5c00e8019007a 0x1c6aa89928033 0x135c2008035101e 0x3bc02c80310f12) (w 0xb8c001800b1212 0x643b9876f0e56 0x2c0964017802e 0xf600580648033)) (q (w 0x12140a2831f1799 0x15e40a3816300aa 0x260a02ac0eb0076 0x2ccc032c5230466) (w 0x1ac449186cb128a 0x202c1e385070d5a 0xf440c852900aa 0xc005800712a6)))) (q (q (q (w 0x246c005812d1022 0x1a2a01ec80d002e 0x14a42008b2d192a 0x206426b83c702ee) (w 0x3bc02c80311016 0x2c40880031026 0xf400b800b025a 0x2040d4403d9236)) (q (w 0x78c04d815f00fa 0x144c0d6861503ce 0xdac1f983ed0e9e 0x17ac383856d063e) (w 0x1741dd80310a4e 0x954075856f0036 0x156001800b000e 0x12142bb87511941))) (q (q (w 0x51c32489a10746 0xc01d8437011a 0x1892034c00b01d6 0x251434f81690186) (w 0x33445b1889b1246 0x328433586710ce6 0x181a039c407115e 0x1fb42d385291356)) (q (w 0xbac3c787e10fca 0x2c003800305c6 0x1d0c2fb873a80ef 0x1a403980770e96) (w 0x2c00385a90006 0xec0a3406980aa 0x1e1408a8485128e 0x2514061871d02d2))))))) (q (q (q (q (q (q (w 0x19ac338889b1246 0x1f7c4258853162e 0x1c00180690e7a 0x5c01e80550016) (w 0x2d94479833480d3 0x1a1c51e83c103ae 0xf8422283b7091e 0x27640a58a31090a)) (q (w 0x248c12a84071942 0x12c339869f0cd6 0x24744578671128a 0x1054001803d002e) (w 0x64005800700d2 0x1a600580ee8097 0xc840a340738096 0x19c2ea40778016))) (q (q (w 0x1cc00b81550016 0x20fc3208bc480e7 0x16f44c185850ebe 0x248c4a285050026) (w 0x19ac3388a311136 0x2c5c200816d02ee 0x1c17184d704aa 0x2c001801d0062)) (q (w 0x5c01e804b00aa 0x2c02c401380e6 0x7402f87ec803b 0xf8c3a987e70fba) (w 0xc01e80130fca 0x2c096804b00e6 0x19c400787108027 0x22bc08d81ef0cd6)))) (q (q (q (w 0xc005800702ee 0x1054025803d002e 0x17c3a9400f8026 0x7bc6538ca907c6) (w 0x3c003815500ce 0xf400b800b0006 0x6400980730096 0x4e03d8190801f)) (q (w 0x2c32e805d0061 0x6fc21b8b8c802f 0x2ca00cc00b0006 0x1ec1e3874901b2) (w 0x247448485a3194e 0x11a4013403d807e 0x1e3c39987eb0fbe 0x4c4293803d0ede))) (q (q (w 0x1c00b80190062 0xddc08280030a8a 0xf6a013c00f0016 0x78421b84a307ce) (w 0x1fc3b7403d81d6 0x634025c6450b46 0x4142a28017000e 0x3c01e818506ee)) (q (w 0x1422013c0270016 0x180c2a986c704a2 0x6d42038429081a 0x1ab431889450522) (w 0x14a406c8c871116 0x1dfc658875c807b 0x1c3c01e89491072 0x16a401380070032))))) (q (q (q (q (w 0x2c07585f30a8a 0x321c318869100f6 0x3c01f80d90006 0x3c4513871e80ab) (w 0x145c0a181ed0a0a 0x4e40558195029a 0x117422c810b0012 0xfec08483a5116e)) (q (w 0x10040e1818d00de 0x302401884d7030a 0x151407780070dae 0x2c075800f0be6) (w 0x1a4402a800300f6 0xc6438631128a 0x1cea004c0d9004e 0x3ac01585070152))) (q (q (w 0x101c001807b0016 0x1d2c3a2818f00ab 0x17cc2a280270012 0x7a004c00b01d6) (w 0x248c365894500ca 0x53c28386ad0d62 0xc00780190ef2 0x101c01387890f02)) (q (w 0x2c94601837e8033 0x3bc00a80310ef2 0x17cc2a287830006 0x643bd800b01d6) (w 0x1e043c480a50f06 0x17cc2a280270006 0x5600580eb001e 0x101c2ea802f0fb9)))) (q (q (q (w 0x95c50540198016 0x63464387110c62 0x1d4c65887dd06c2 0x14a400c87df07c6) (w 0x32143f687e50fce 0x9c2a280150012 0x3ac00785f30006 0x168c01e40098016)) (q (w 0x1cf200ac91d1952 0x1c00a874b00aa 0x3c01f800b025a 0x5600480270006) (w 0x10dc26c879708f5 0x2c07580230642 0x32b40c18724803f 0x7c4228cb1036e))) (q (q (w 0x1c0f78ca90b46 0x1b3403d800b025a 0x321c31886910c5a 0x9c00a83330006) (w 0x1ac3ef40158012 0x1fb43f287e70032 0xc0138015190a 0x24484800b025a)) (q (w 0x10dc4d081988013 0x5600580eb011a 0x41400b40198076 0x440888088802f) (w 0xc6048a790352 0x46005808500da 0x7e268817518f9 0x109c12b84730e35)))))) (q (q (q (q (q (w 0xeac3c5845f1306 0x1614053817501d2 0x251437d8d97148a 0x1ab435886af11de) (w 0x3ec0298063003e 0x1c01f80030022 0x5ac00c8947025a 0x4600b800b01d6)) (q (w 0x76c38e80750d19 0x214c41c81750f16 0x1c00b80190022 0x2c096803f0006) (w 0x554033800f0012 0x5e400740118012 0x12b2008c0090022 0xc01f83c70d56))) (q (q (w 0x1f7c2ea87dd091a 0x24005816b0ea6 0x240bc8011001e 0x2c0ef8009801e) (w 0x254c59a821a801f 0x46001800b01d6 0x2f400a8033006d 0x5600580090c1a)) (q (w 0x2ec0a340118022 0x203200bc0390016 0x4c00140118022 0x10dc003800b01d6) (w 0x19f442640138016 0x4e00a80030026 0xcf409983e50991 0x10dc05e8137005a)))) (q (q (q (w 0x2c02180090c1a 0x460098010802b 0x153c115828317d5 0x142c0de80290a8a) (w 0x1752009c0090016 0x164a008c00b0022 0x1b2428883a30082 0x1c1c08c861307de)) (q (w 0x6c2b78ccb06d6 0x66005800901d6 0x254c59a802b09a1 0x202c40c848b0006) (w 0x1a00dc011101a 0x6c001800b0cfa 0x4c0fa401b8032 0x7e008801b004a))) (q (q (w 0x116c59280d30685 0x3e4125855b0a76 0xc08b859113ca 0x6c014801f0016) (w 0x1f9c005805a8037 0x17dc3f6401f8006 0x1f743eb87e7003e 0x1b2200fc0030fca)) (q (w 0x1e3438840278016 0x142c01387ed0026 0x1f7c3f287dd003e 0xa008c0110036) (w 0x6e008800b021a 0x1d3400b8bab192d 0x6c3c4880f00c2 0x1dec3b980030f06))))) (q (q (q (q (w 0x1200dc0110f02 0x1c2c00b87791756 0x1e241c6874d0026 0x2c3b4801b0536) (w 0x443c0877b0ee6 0x33f2008c91b000b 0xc00280110cfa 0x1f9c5e188f28023)) (q (w 0x443eb87df0fd6 0x94008c003000a 0x121429380948027 0x1bec32481470abe) (w 0x5e44586ad0c5a 0xcdc59782171351 0x3ec01c8cad1a0a 0x189c33586ad002e))) (q (q (w 0x2184654862d1116 0x100412582b90f62 0x5c1b08c86802f 0x1ec1538403080a) (w 0xc48d891d09f6 0x14008801301d6 0x2c2ea800b086e 0x27c22080208023)) (q (w 0x1ab423883fb00ae 0x18c444589290d22 0x5e430848b0c5a 0x5c64380d30a99) (w 0x3b4001807b078e 0x32a424585a30012 0x1448e81ef194e 0x1c4200bc0130022)))) (q (q (q (w 0x1f74004878d02f6 0x122c52b83370ea6 0x1f943f587ed0fba 0x4400b87d70fbe) (w 0x1448480050026 0x128c0058300800b 0x5fc0044011800a 0x202c03880508027)) (q (w 0xc40887150eae 0x1400980090312 0x2cb466240178022 0x2c001829b164a) (w 0x5c00280090312 0x16cc14d85fa8037 0x19ec08186e7008e 0x1d4c3f587dd04a6))) (q (q (w 0x1e3c3f087111336 0x7400880170036 0x240c4800b0006 0x2422008c0050026) (w 0x460028011003a 0x22009c0690009 0x2d2a00bc0050312 0x5c38a8b2d00e2)) (q (w 0x202c5a781bb1026 0x4400188111032 0x24516800b0002 0x1f7200dc013000a) (w 0xd45968cc503d2 0xc592803109ae 0x6c00b80050016 0xcc0d140138026)))))))) (q (q (q (q (w 0x8c296800f00ee 0x4400280090016 0x5fc656400f8026 0x7bc6538ca91962) (w 0x240018017164a 0x3c0098011000a 0x2c943468778801f 0x1e0c37f80ef035a)) (q (w 0x45168b490376 0x62438582530016 0x1e2448480030012 0x4400787730f02) (w 0x38c32b4001800a 0x1600080090016 0x1341fa8213010d 0x6a40b2804f0092))) (q (q (w 0x2944396800d0746 0x3ac00180e30a5a 0x400c80090016 0x59c261816f0846) (w 0x1400080190012 0x112006c91b000b 0x2c001800700ce 0x34002800102aa)) (q (w 0x22002c00b025a 0x6000800502e6 0x3ac0b0802d0105 0x186c09a40058016) (w 0x36000800b0066 0x10dc00680e50009 0x4140048003037e 0x12a002c0010016)))) (q (q (q (w 0x64003800502fa 0x2c0048187025a 0x400481710002 0x17cc0898014800b) (w 0x2400580eb02fa 0x2006c0050002 0x2472007c009030e 0x3940d18033050e)) (q (w 0x2407584370046 0xc59281bf000a 0x2c096800f0f16 0x15cc092400d801a) (w 0x302427981c308b2 0x5f42e285c10dae 0xbdc00580eb0be6 0x141a008c0090002))) (q (q (w 0x24746548ca7038a 0x34002800b000e 0xc5928001007e 0x34008800f0f16) (w 0x22001c00b025a 0x62c001800102e2 0x5e080010012 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,Z2011,Z3325⟩,⟨Z331,Z1226,(R Z2326 u111 111),Z3639⟩,⟨Z621,(R Z1445 u91 91),(R (R u115 Z2645 115) u123 123),Z3878⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1663 1) 34),(R Z2962 u123 123),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R Z2060 u103 103),Z3434⟩,⟨(R u1 Z411 1),Z1280,Z2357,Z3733⟩,⟨Z651,Z1501,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R u63 (R u59 Z3019 59) 63),Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1177 u95 95),(R u34 Z2119 34),Z3496⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2377,Z3774⟩,⟨Z671,Z1528,(R Z2802 u117 117),Z3933⟩,⟨Z917,Z1852,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4021⟩⟩,⟨⟨⟨Z288,Z4149,Z288,Z288⟩,Z1200,Z2235,Z3591⟩,⟨(R u107 Z542 107),Z1399,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨(R u80 Z755 80),Z1549,Z2912,Z3957⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3221,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u117 117),(R u39 Z2020 39),Z3337⟩,⟨(R Z348 u103 103),Z1231,Z2331,Z3651⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R Z2671 u51 51),Z3896⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1689 65) 98),Z2978,Z3980⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),Z2070,Z3458⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2362,Z3741⟩,⟨Z656,Z1506,Z2755,Z3918⟩,⟨(R u18 Z890 18),(R u115 (R u107 Z1780 107) 115),Z3071,Z4009⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1181 u95 95),(R u34 Z2132 34),Z3524⟩,⟨(R Z484 u2 2),(R u82 Z1334 82),Z2381,Z3800⟩,⟨Z691,Z1533,(R u127 (R u115 Z2850 115) 127),Z3938⟩,⟨(R u115 Z950 115),(R u39 Z1867 39),(R u127 Z3151 127),Z4027⟩⟩,⟨⟨⟨Z300,(R Z4158 u117 117),Z300,Z300⟩,Z1211,Z2242,Z3613⟩,⟨(R u107 Z556 107),Z1406,(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u80 Z805 80),Z1617,Z2922,Z3961⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R Z3225 u128 128),(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4074 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2051,Z3359⟩,⟨Z353,Z1235,Z2338,Z3684⟩,⟨Z633,Z1490,(R u115 Z2681 115),(R Z3901 u91 91)⟩,⟨(R u80 Z825 80),(R u34 Z1720 34),Z2995,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u107 Z2093 107),Z3464⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),Z2367,Z3761⟩,⟨Z660,Z1513,Z2767,Z3922⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R u59 Z3079 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1189,(R u98 Z2161 98),Z3540⟩,⟨(R Z510 u66 66),(R u59 Z1351 59),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3808⟩,⟨(R u80 Z713 80),Z1538,(R (R Z2881 u55 55) u64 64),Z3943⟩,⟨(R u18 Z971 18),(R (R Z1901 u103 103) u117 117),(R u127 Z3163 127),Z4032⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,Z1215,(R (R Z2297 u47 47) u61 61),Z3617⟩,⟨(R Z586 u16 16),Z1433,(R u115 Z2623 115),Z3857⟩,⟨(R u80 Z809 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2944,Z3965⟩,⟨Z1027,(R u98 Z1949 98),(R u127 Z3254 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4078,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1089 18),Z2055,Z3399⟩,⟨(R u80 Z388 80),Z1254,Z2343,Z3703⟩,⟨Z646,(R Z1496 u95 95),Z2699,Z3905⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z3004,Z3988⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4124,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2103 107),Z3489⟩,⟨(R u65 Z446 65),Z1311,Z2371,Z3765⟩,⟨Z666,Z1519,Z2794,Z3927⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),Z3091,(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z247,Z4145,Z247,Z247⟩,Z1196,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3568⟩,⟨Z518,(R u59 Z1361 59),Z2488,Z3823⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1542,(R Z2907 u128 128),Z3948⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4166,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1222,Z2309,Z3632⟩,⟨(R Z615 u108 108),Z1440,(R u115 Z2636 115),Z3873⟩,⟨(R u80 Z813 80),(R u80 Z1646 80),Z2958,Z3971⟩,⟨Z1039,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3319,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4063,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1057,(R u39 Z2013 39),Z3327⟩,⟨Z334,Z1227,(R Z2328 u111 111),Z3641⟩,⟨Z622,Z1447,(R (R u115 Z2646 115) u123 123),Z3879⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1666 1) 34),(R Z2964 u123 123),Z3977⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4090,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),(R Z2061 u103 103),Z3439⟩,⟨(R u1 Z417 1),(R Z1282 u91 91),Z2358,Z3735⟩,⟨Z652,Z1502,(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3025 59) 63),Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1178,(R u34 Z2125 34),Z3498⟩,⟨Z459,(R u82 Z1328 82),Z2378,Z3793⟩,⟨Z679,Z1529,(R Z2804 u117 117),(R Z3935 u117 117)⟩,⟨Z922,(R u39 Z1854 39),(R (R Z3121 u108 108) u123 123),Z4024⟩⟩,⟨⟨⟨Z289,Z4150,Z289,Z289⟩,Z1201,Z2236,Z3595⟩,⟨(R u107 Z545 107),Z1400,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z761,Z1550,(R u59 Z2914 59),Z3958⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z3222,(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u117 117),(R u39 Z2021 39),Z3339⟩,⟨(R Z349 u103 103),Z1232,Z2332,Z3661⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),(R u115 Z2678 115),Z3897⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1692 65) 98),Z2989,Z3981⟩⟩,⟨⟨⟨Z113,Z4096,Z113,Z113⟩,(R u82 Z1120 82),Z2083,Z3460⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),Z2363,Z3756⟩,⟨Z657,Z1507,Z2756,Z3919⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 (R u107 Z1792 107) 115),(R u59 Z3073 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4136 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,(R u98 Z2148 98),Z3525⟩,⟨Z491,Z1337,Z2435,Z3801⟩,⟨(R Z694 u16 16),Z1534,Z2859,Z3939⟩,⟨(R u115 Z962 115),Z1877,(R u127 Z3153 127),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u39 Z304 39),(R Z4159 u117 117),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1212,(R Z2247 u43 43),Z3614⟩,⟨(R Z559 u91 91),Z1411,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u80 Z806 80),(R (R Z1627 u16 16) u31 31),(R u59 Z2927 59),Z3962⟩,⟨Z1021,(R u98 Z1942 98),(R Z3226 u128 128),(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4075,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1083 18),Z2052,Z3392⟩,⟨Z369,Z1236,Z2339,Z3686⟩,⟨Z634,Z1493,(R u115 Z2682 115),Z3902⟩,⟨(R u80 Z829 80),(R u34 (R Z1729 u2 2) 34),Z2997,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,(R u107 Z2094 107),Z3465⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2368,Z3762⟩,⟨Z663,Z1514,Z2778,(R Z3923 u91 91)⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R u59 Z3080 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1190,(R u98 Z2163 98),Z3542⟩,⟨Z512,Z1355,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3809⟩,⟨Z722,Z1539,(R (R Z2883 u55 55) u64 64),(R Z3944 u91 91)⟩,⟨(R u18 Z972 18),(R (R Z1904 u103 103) u117 117),(R u127 Z3166 127),Z4033⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4163,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1216,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨(R Z588 u16 16),Z1436,(R u115 Z2626 115),Z3861⟩,⟨(R u80 Z810 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2946,Z3966⟩,⟨Z1032,(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u18 Z1094 18),Z2056,Z3405⟩,⟨Z402,Z1259,Z2344,Z3704⟩,⟨Z647,(R Z1497 u95 95),Z2707,Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z3007,Z3989⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4125,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u107 Z2106 107),Z3491⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2374,Z3767⟩,⟨Z667,Z1520,Z2795,Z3930⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z3112,Z4018⟩⟩,⟨⟨⟨Z262,Z4146,Z262,Z262⟩,Z1197,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3572⟩,⟨Z524,(R Z1362 u31 31),(R Z2512 u51 51),Z3826⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1545,(R Z2909 u128 128),Z3951⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R (R Z3199 u61 61) u64 64),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4167,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1223,(R Z2323 u111 111),Z3633⟩,⟨Z618,(R Z1441 u91 91),(R (R u115 Z2641 115) u123 123),Z3874⟩,⟨(R u80 Z814 80),(R u80 Z1649 80),(R Z2959 u123 123),Z3972⟩,⟨Z1043,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3320,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4064,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1063,(R u39 Z2016 39),Z3328⟩,⟨Z340,Z1228,Z2329,Z3642⟩,⟨Z625,Z1455,Z2647,Z3881⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1668 1) 34),Z2965,Z3978⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4093 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R Z2062 u103 103),Z3445⟩,⟨(R u1 Z420 1),(R Z1285 u91 91),Z2359,Z3738⟩,⟨Z653,Z1503,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u18 Z886 18),Z1746,(R u63 (R u59 Z3031 59) 63),Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1179 u95 95),(R u34 Z2128 34),Z3500⟩,⟨Z460,(R u82 Z1329 82),Z2379,Z3794⟩,⟨Z680,Z1530,(R u127 (R u115 Z2837 115) 127),Z3936⟩,⟨Z934,(R u39 Z1855 39),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨Z293,Z4151,Z293,Z293⟩,Z1202,Z2240,Z3596⟩,⟨(R u107 Z547 107),Z1401,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨(R (R Z776 u95 95) u111 111),Z1552,(R u59 Z2915 59),Z3959⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3223,(R (R Z4045 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2028,Z3341⟩,⟨(R Z350 u103 103),Z1233,Z2333,Z3680⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R u115 Z2679 115),Z3899⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1694 65) 98),Z2992,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1121 82),(R Z2088 u43 43),Z3462⟩,⟨(R u1 Z426 1),(R u18 Z1296 18),Z2364,Z3758⟩,⟨Z658,Z1509,Z2761,Z3920⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R u59 Z3074 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1184,(R u98 Z2151 98),Z3536⟩,⟨(R Z507 u66 66),(R u59 Z1345 59),(R (R Z2456 u47 47) u64 64),Z3803⟩,⟨(R Z695 u16 16),Z1535,Z2875,Z3940⟩,⟨(R Z964 u91 91),Z1887,(R u127 Z3154 127),Z4030⟩⟩,⟨⟨⟨Z305,(R Z4160 u117 117),Z305,Z305⟩,Z1213,Z2276,Z3615⟩,⟨Z565,Z1413,(R u98 (R u82 Z2587 82) 98),Z3852⟩,⟨(R u80 Z807 80),(R (R Z1628 u31 31) u64 64),(R u59 Z2928 59),Z3963⟩,⟨Z1023,(R u98 Z1943 98),(R Z3227 u128 128),(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),Z2053,Z3395⟩,⟨(R Z377 u16 16),Z1242,Z2341,Z3688⟩,⟨Z639,(R Z1494 u95 95),Z2690,Z3903⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2998,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),Z2096,Z3467⟩,⟨(R u65 Z440 65),(R u18 Z1305 18),Z2369,Z3763⟩,⟨Z664,Z1515,Z2779,Z3924⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R u59 Z3081 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4143 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1191,(R Z2166 u108 108),Z3543⟩,⟨Z513,(R u59 Z1356 59),(R u80 Z2476 80),Z3813⟩,⟨Z724,Z1540,(R (R Z2884 u55 55) u64 64),Z3945⟩,⟨(R u18 Z974 18),Z1905,(R Z3175 u117 117),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4164,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1217,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R u80 Z597 80),Z1438,(R u115 Z2630 115),Z3866⟩,⟨(R u80 Z811 80),(R (R Z1632 u16 16) u64 64),Z2948,Z3967⟩,⟨Z1037,Z1955,Z3317,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1095 18),Z2057,Z3420⟩,⟨Z406,Z1267,Z2345,Z3706⟩,⟨Z648,(R Z1499 u95 95),Z2710,Z3909⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z3016,Z3992⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4126,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,Z2109,Z3493⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2375,Z3771⟩,⟨Z668,Z1525,Z2799,Z3931⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨Z281,Z4147,Z281,Z281⟩,Z1198,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3582⟩,⟨Z529,Z1394,(R Z2539 u117 117),Z3827⟩,⟨(R u80 Z751 80),Z1546,(R Z2910 u128 128),Z3952⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),(R Z4040 u91 91)⟩⟩,⟨⟨Z328,Z1224,(R Z2324 u111 111),Z3635⟩,⟨Z619,(R Z1443 u91 91),(R (R u115 Z2642 115) u123 123),Z3875⟩,⟨(R u80 Z815 80),(R (R Z1654 u95 95) u128 128),(R Z2960 u123 123),Z3973⟩,⟨Z1044,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3321,(R Z4060 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u117 117),(R u39 Z2019 39),Z3335⟩,⟨Z343,Z1229,Z2330,Z3644⟩,⟨Z627,(R (R Z1469 u31 31) u61 61),Z2665,Z3895⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1669 1) 34),Z2966,Z3979⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4094 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1114 82),Z2064,Z3452⟩,⟨(R u1 Z421 1),Z1288,Z2361,Z3739⟩,⟨Z654,Z1504,Z2753,Z3917⟩,⟨(R u18 Z887 18),(R (R Z1770 u43 43) u51 51),(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1180 u95 95),(R u34 Z2131 34),Z3506⟩,⟨Z462,(R u82 Z1332 82),Z2380,Z3799⟩,⟨Z681,Z1532,(R u127 Z2841 127),Z3937⟩,⟨(R Z941 u51 51),(R u39 Z1866 39),(R (R Z3123 u108 108) u128 128),Z4026⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4152,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1210,Z2241,Z3604⟩,⟨(R u107 Z551 107),Z1404,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R u80 Z804 80),Z1606,(R u59 Z2916 59),Z3960⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R Z3224 u128 128),(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2031,Z3343⟩,⟨(R Z351 u103 103),Z1234,Z2336,Z3682⟩,⟨Z632,Z1482,(R u115 Z2680 115),Z3900⟩,⟨(R u80 Z824 80),(R u98 (R u65 Z1695 65) 98),Z2994,(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,(R u107 Z2091 107),Z3463⟩,⟨Z429,(R u18 Z1299 18),Z2365,Z3759⟩,⟨Z659,Z1510,Z2762,Z3921⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),(R u59 Z3075 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1187,(R u98 Z2160 98),Z3538⟩,⟨(R Z509 u66 66),(R u59 Z1350 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3806⟩,⟨(R u80 Z701 80),Z1536,(R (R Z2880 u55 55) u64 64),Z3942⟩,⟨Z970,(R (R Z1899 u103 103) u117 117),(R u127 Z3162 127),Z4031⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4161 u117 117),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1214,Z2285,Z3616⟩,⟨Z575,Z1418,(R u115 Z2621 115),Z3854⟩,⟨(R u80 Z808 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2943,(R Z3964 u91 91)⟩,⟨Z1025,(R u98 Z1948 98),(R Z3229 u128 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1088 18),Z2054,Z3397⟩,⟨(R u80 Z387 80),Z1247,Z2342,Z3697⟩,⟨Z645,(R Z1495 u95 95),Z2691,Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z3003,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2102 107),Z3488⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2370,Z3764⟩,⟨Z665,Z1516,Z2793,Z3925⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z3085,Z4016⟩⟩,⟨⟨⟨Z244,(R Z4144 u117 117),Z244,Z244⟩,Z1192,(R u107 Z2211 107),Z3553⟩,⟨Z517,(R u59 Z1357 59),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3814⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1541,(R Z2906 u128 128),Z3946⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z3177,(R Z4035 u91 91)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4165,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1218,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R u80 Z603 80),Z1439,(R u115 Z2632 115),Z3868⟩,⟨(R u80 Z812 80),(R u80 Z1644 80),Z2955,Z3968⟩,⟨Z1038,(R u39 Z1962 39),Z3318,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R Z2059 u103 103),Z3424⟩,⟨(R u1 Z408 1),Z1268,Z2356,Z3726⟩,⟨Z650,Z1500,(R (R Z2721 u55 55) u61 61),(R Z3913 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z3017,Z3997⟩⟩,⟨⟨⟨Z194,(R Z4128 u117 117),Z194,Z194⟩,(R Z1176 u95 95),Z2115,Z3495⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2376,Z3773⟩,⟨Z669,Z1527,(R Z2801 u117 117),Z3932⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z282,Z4148,Z282,Z282⟩,Z1199,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3589⟩,⟨(R Z536 u43 43),Z1395,(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨(R u80 Z752 80),Z1547,(R Z2911 u128 128),(R Z3956 u117 117)⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),(R Z4041 u91 91)⟩⟩,⟨⟨Z329,Z1225,(R Z2325 u111 111),Z3637⟩,⟨Z620,(R Z1444 u91 91),(R (R u115 Z2644 115) u123 123),Z3877⟩,⟨(R u80 Z816 80),Z1659,(R Z2961 u123 123),Z3974⟩,⟨Z1051,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3323,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

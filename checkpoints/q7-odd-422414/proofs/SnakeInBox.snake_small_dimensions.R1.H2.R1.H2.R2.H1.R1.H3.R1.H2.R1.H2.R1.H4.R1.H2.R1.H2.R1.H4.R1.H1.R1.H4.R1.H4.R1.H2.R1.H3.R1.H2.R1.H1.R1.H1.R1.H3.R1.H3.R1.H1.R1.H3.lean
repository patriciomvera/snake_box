import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2533017 : Store4 := (node (node (node (node (node (lf 90119) (lf 614467) (lf 3342663) (lf 90119)) (node (lf 1220629) (lf 133055538421906) (lf 9664659472) (lf 1220629)) (node (lf 10805829789) (lf 66527500755017) (lf 126456051843126) (lf 10805829789)) (node (lf 133602945179827) (lf 2072701) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13355835527) (lf 13893197963) (lf 3506535) (lf 13355835527)) (node (lf 10330428900450345598996) (lf 120960977617050) (lf 983064) (lf 10330428900450345598996)) (node (lf 1482925) (lf 1941613) (lf 13825065027) (lf 1482925)) (node (lf 1396146674501730326) (lf 1056881) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 15944059559947) (lf 1062970472298791052) (lf 3252619) (lf 15944059559947)) (node (lf 120407194820747) (lf 6376087583) (lf 102265185058846) (lf 120407194820747)) (node (lf 12416524425) (lf 13577380161132188991568) (lf 14630559834) (lf 12416524425)) (node (lf 33539064422427) (lf 3490079) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 113810124955783) (lf 16174948559) (lf 3441023) (lf 113810124955783)) (node (lf 10551960966121102983182) (lf 893029) (lf 14631067738) (lf 10551960966121102983182)) (node (lf 2886000655) (lf 134156727763122) (lf 131957099724906) (lf 2886000655)) (node (lf 4094009373) (lf 3359035) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 1335431) (lf 1630279) (lf 3277139) (lf 1335431)) (node (lf 12080873621) (lf 1728711) (lf 286744) (lf 12080873621)) (node (lf 352291) (lf 132506789404841) (lf 12214796342) (lf 352291)) (node (lf 8929061900174174208146) (lf 14020102025498287898684) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11275411590) (lf 129207314800843) (lf 3457387) (lf 11275411590)) (node (lf 50029859676187) (lf 68725718605909) (lf 100066027552796) (lf 50029859676187)) (node (lf 6912663591) (lf 68727060930605) (lf 16107044931) (lf 6912663591)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577))) (node (node (lf 43432789811215) (lf 12322848423588720623686) (lf 3449251) (lf 43432789811215)) (node (lf 6862900449933387776138) (lf 1712289) (lf 126454441230366) (lf 6862900449933387776138)) (node (lf 7181131819) (lf 132506990739664) (lf 133055537627226) (lf 7181131819)) (node (lf 12685107371) (lf 3309861) (lf 12685107371) (lf 12685107371))) (node (node (lf 927828394321764486) (lf 132505178595473) (lf 9663873040) (lf 927828394321764486)) (node (lf 10805829787) (lf 1612345848116297766) (lf 15704809578) (lf 10805829787)) (node (lf 166029074677774) (lf 66528306159701) (lf 133057014022256) (lf 166029074677774)) (node (lf 851282596235411612) (lf 3350935) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 89070240874630) (lf 127007486173319) (lf 3318163) (lf 89070240874630)) (node (lf 30238247673863) (lf 52233044189259) (lf 548888) (lf 30238247673863)) (node (lf 1400995) (lf 1630362445917470794) (lf 119859250413626) (lf 1400995)) (node (lf 16443154611) (lf 139104060407996) (lf 16443154611) (lf 16443154611))) (node (node (lf 2885902347) (lf 1712331) (lf 3375473) (lf 2885902347)) (node (lf 32437673615379) (lf 14832853149) (lf 126454307012636) (lf 32437673615379)) (node (lf 819747502366670982) (lf 132507057873069) (lf 119860592590926) (lf 819747502366670982)) (node (lf 8120639543) (lf 3482023) (lf 8120639543) (lf 8120639543))) (node (node (lf 2080497671) (lf 936862535504150670) (lf 3219847) (lf 2080497671)) (node (lf 85837127663781805736280084) (lf 106993846205060452603936802) (lf 10604183582) (lf 85837127663781805736280084)) (node (lf 7315365933) (lf 1666395641519816786) (lf 16241279077) (lf 7315365933)) (node (lf 1548349) (lf 3359023) (lf 1548349) (lf 1548349))) (node (node (lf 1204243) (lf 16174948497) (lf 102264245534736) (lf 1204243)) (node (lf 18144022470681) (lf 127558852821190) (lf 983075) (lf 18144022470681)) (node (lf 1466419) (lf 112434676557187076642734132) (lf 138554706460786) (lf 1466419)) (node (lf 1532063) (lf 3473729) (lf 1532063) (lf 1532063)))) (node (node (node (lf 4765048839) (lf 1663051) (lf 3342691) (lf 4765048839)) (node (lf 12282159251) (lf 12765570287955624935450) (lf 15435874328) (lf 12282159251)) (node (lf 1417379) (lf 129758144512202) (lf 131953878499386) (lf 1417379)) (node (lf 31339772796967) (lf 8658067569) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 13624270987) (lf 1941713) (lf 3539313) (lf 13624270987)) (node (lf 120407194837147) (lf 1810589) (lf 10469965852) (lf 120407194837147)) (node (lf 15637749927) (lf 16980517101) (lf 131955220676686) (lf 15637749927)) (node (lf 8120639513) (lf 3424537) (lf 8120639513) (lf 8120639513))) (node (node (lf 87420906365063) (lf 1712209) (lf 3441021) (lf 87420906365063)) (node (lf 1302559) (lf 133056343859362) (lf 12483584058) (lf 1302559)) (node (lf 15906218155) (lf 134706483716307) (lf 131956831289446) (lf 15906218155)) (node (lf 8389107771) (lf 3522863) (lf 8389107771) (lf 8389107771))) (node (node (lf 10403111059) (lf 16309248211) (lf 126453501706256) (lf 10403111059)) (node (lf 18143888220177) (lf 1908841) (lf 102266795671606) (lf 18143888220177)) (node (lf 32439284424723) (lf 1693423836756607080) (lf 32439284424723) (lf 32439284424723)) (node (lf 1441222253529727008) (lf 3195205) (lf 1441222253529727008) (lf 1441222253529727008))))) (node (node (node (node (lf 9518817198302440800262) (lf 680003) (lf 3359055) (lf 9518817198302440800262)) (node (lf 15944596496403) (lf 6241820755) (lf 138548129792016) (lf 15944596496403)) (node (lf 10805829777) (lf 66527500754985) (lf 128655075131446) (lf 10805829777)) (node (lf 133603213631667) (lf 14020102025498824900700) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7305658333200028598407) (lf 15772377291) (lf 3359083) (lf 7305658333200028598407)) (node (lf 10330428900450345598984) (lf 120960977551514) (lf 16912449560) (lf 10330428900450345598984)) (node (lf 98967590600866) (lf 68727060930667) (lf 14630469699) (lf 98967590600866)) (node (lf 1396146124410372118) (lf 3162371) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 24740957921293) (lf 1695823) (lf 3375481) (lf 24740957921293)) (node (lf 120409073901723) (lf 6375989279) (lf 10603749406) (lf 120409073901723)) (node (lf 15637881001) (lf 1657395039200706664) (lf 126458467762266) (lf 15637881001)) (node (lf 1414163272303001626) (lf 3522847) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 711647915559436422) (lf 14027448465) (lf 3473791) (lf 711647915559436422)) (node (lf 10551960966121102950414) (lf 958565) (lf 15435874339) (lf 10551960966121102950414)) (node (lf 20267221030) (lf 133605831098546) (lf 133056611369066) (lf 20267221030)) (node (lf 8389107757) (lf 3391803) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 1204363) (lf 12027628456416746422278) (lf 3359067) (lf 1204363)) (node (lf 1237015) (lf 1728663) (lf 1335320) (lf 1237015)) (node (lf 417827) (lf 15638249640) (lf 138550679928886) (lf 417827)) (node (lf 3825639475) (lf 139104597410012) (lf 3825639475) (lf 3825639475))) (node (node (lf 11275468937) (lf 120410416439435) (lf 3539307) (lf 11275468937)) (node (lf 50029725442067) (lf 68725718605853) (lf 102265050841116) (lf 50029725442067)) (node (lf 6912532487) (lf 13429788191944845590572) (lf 16241279043) (lf 6912532487)) (node (lf 3825655861) (lf 3326211) (lf 3825655861) (lf 3825655861))) (node (node (lf 5301739535) (lf 12322848423588720623630) (lf 3473785) (lf 5301739535)) (node (lf 8043618172539944263826) (lf 14765654176) (lf 128653464518686) (lf 8043618172539944263826)) (node (lf 7181000715) (lf 132506990543024) (lf 14630715482) (lf 7181000715)) (node (lf 103916399648923) (lf 3326245) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 97317584773263) (lf 1974481) (lf 85771570872336) (lf 97317584773263)) (node (lf 10805829775) (lf 1612345848116068390) (lf 16107462768) (lf 10805829775)) (node (lf 132503030833297) (lf 66528306159669) (lf 16107110512) (lf 132503030833297)) (node (lf 1135011022429913244) (lf 3375425) (lf 1135011022429913244) (lf 1135011022429913244)))) (node (node (node (lf 1543626759) (lf 15503777927) (lf 3514795) (lf 1543626759)) (node (lf 30238650327059) (lf 52232909840411) (lf 13825064984) (lf 30238650327059)) (node (lf 1466531) (lf 1630362445917470762) (lf 12483076154) (lf 1466531)) (node (lf 16443220149) (lf 1056863) (lf 16443220149) (lf 16443220149))) (node (node (lf 9597722763) (lf 1810635) (lf 3441009) (lf 9597722763)) (node (lf 50029859659795) (lf 16980353243) (lf 128653330300956) (lf 50029859659795)) (node (lf 3825541159) (lf 16980484331) (lf 13825253454) (lf 3825541159)) (node (lf 66524279136281) (lf 3514795) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 43432789794823) (lf 114363102478478) (lf 3375485) (lf 43432789794823)) (node (lf 85837127663781805736280076) (lf 106994141352965631956762658) (lf 138549069316126) (lf 85837127663781805736280076)) (node (lf 11068532865973856059404) (lf 1666395641519816754) (lf 983141) (lf 11068532865973856059404)) (node (lf 4094124085) (lf 3408175) (lf 4094124085) (lf 4094124085))) (node (node (lf 1812127763) (lf 1728595) (lf 9664225296) (lf 1812127763)) (node (lf 2214846493) (lf 127558852821158) (lf 1335416) (lf 2214846493)) (node (lf 32439284441139) (lf 139104664576181) (lf 16912449656) (lf 32439284441139)) (node (lf 1499295) (lf 3522881) (lf 1499295) (lf 1499295)))) (node (node (node (lf 13355786375) (lf 58829979639883) (lf 3359079) (lf 13355786375)) (node (lf 10671546503) (lf 12765570287405265141786) (lf 15704342552) (lf 10671546503)) (node (lf 1482915) (lf 129758144512170) (lf 133053390143546) (lf 1482915)) (node (lf 31339772796951) (lf 1056893) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 11476885643) (lf 1712269) (lf 3359091) (lf 11476885643)) (node (lf 120407060603027) (lf 16980353181) (lf 138548935098396) (lf 120407060603027)) (node (lf 12416589993) (lf 139104396091565) (lf 133054732320846) (lf 12416589993)) (node (lf 12416614568) (lf 3391773) (lf 12416614568) (lf 12416614568))) (node (node (lf 113809185431687) (lf 62127843434569) (lf 3359103) (lf 113809185431687)) (node (lf 18144022421519) (lf 133056612294818) (lf 13825064995) (lf 18144022421519)) (node (lf 12685025453) (lf 133605898215603) (lf 133056342933606) (lf 12685025453)) (node (lf 68723570860077) (lf 3359031) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 12013756563) (lf 14698569875) (lf 128652524994576) (lf 12013756563)) (node (lf 2214830105) (lf 66528037642343) (lf 12214362166) (lf 2214830105)) (node (lf 63225878470707) (lf 13872528070710125199416) (lf 63225878470707) (lf 63225878470707)) (node (lf 175930450870304) (lf 3293509) (lf 175930450870304) (lf 175930450870304))))) (node (node (node (node (lf 1138823) (lf 811075) (lf 3457359) (lf 1138823)) (node (lf 29139004497941) (lf 7852433491) (lf 10469212184) (lf 29139004497941)) (node (lf 10805813393) (lf 66528037642313) (lf 131953610063926) (lf 10805813393)) (node (lf 133602945163411) (lf 14020102025498824900668) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13745036271623) (lf 14698504331) (lf 3391851) (lf 13745036271623)) (node (lf 1269787) (lf 120410617757850) (lf 86871887822876) (lf 1269787)) (node (lf 1368103) (lf 62129722712109) (lf 15435874371) (lf 1368103)) (node (lf 12282388631) (lf 3187075) (lf 12282388631) (lf 12282388631))) (node (node (lf 1171471) (lf 44535523139655) (lf 3408249) (lf 1171471)) (node (lf 120409073868947) (lf 1810641) (lf 113260301500446) (lf 120409073868947)) (node (lf 1400875) (lf 1657395039200706640) (lf 128657491050586) (lf 1400875)) (node (lf 1414163272302936090) (lf 3178789) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 927820697673220230) (lf 16174948559) (lf 3506559) (lf 927820697673220230)) (node (lf 10551960965571011592206) (lf 1892455) (lf 15436374118) (lf 10551960965571011592206)) (node (lf 20267221006) (lf 2007157) (lf 15704457322) (lf 20267221006)) (node (lf 8389107741) (lf 3506491) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1335435) (lf 15503843527) (lf 3391835) (lf 1335435)) (node (lf 30238247673875) (lf 1630359) (lf 12214255640) (lf 30238247673875)) (node (lf 811043) (lf 16108036264) (lf 12482797626) (lf 811043)) (node (lf 4094107701) (lf 139104597409980) (lf 4094107701) (lf 4094107701))) (node (node (lf 1138699) (lf 129206509461643) (lf 3244397) (lf 1138699)) (node (lf 50029725442059) (lf 1810651) (lf 113260167282716) (lf 50029725442059)) (node (lf 88859811120682653817520134) (lf 139104396091627) (lf 983107) (lf 88859811120682653817520134)) (node (lf 3825655849) (lf 3350935) (lf 3825655849) (lf 3825655849))) (node (node (lf 2080497675) (lf 12322848423038629232654) (lf 3539321) (lf 2080497675)) (node (lf 8043618172539944263818) (lf 1859683) (lf 131951999451166) (lf 8043618172539944263818)) (node (lf 837764100167843978) (lf 132506722107568) (lf 138553095848026) (lf 837764100167843978)) (node (lf 12550824091) (lf 3162407) (lf 12550824091) (lf 12550824091))) (node (node (lf 7674566190327676371080) (lf 1712273) (lf 86871082516496) (lf 7674566190327676371080)) (node (lf 720663361889681550) (lf 1612345298024710182) (lf 16241279011) (lf 720663361889681550)) (node (lf 132503030800529) (lf 68727597867093) (lf 138554572243056) (lf 132503030800529)) (node (lf 1135011022429847708) (lf 3408193) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 2617368583) (lf 126457663250566) (lf 3162467) (lf 2617368583)) (node (lf 30238650327047) (lf 12765570287955625001034) (lf 14630469656) (lf 30238650327047)) (node (lf 1859747) (lf 1630362445917274154) (lf 126456320278586) (lf 1859747)) (node (lf 9002857885867424759956) (lf 25636634718) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 10403045515) (lf 1941707) (lf 3457393) (lf 10403045515)) (node (lf 32437673615371) (lf 14832853149) (lf 131951865233436) (lf 32437673615371)) (node (lf 7046897705) (lf 139104127639725) (lf 126457662455886) (lf 7046897705)) (node (lf 8120639541) (lf 3547567) (lf 8120639541) (lf 8120639541))) (node (node (lf 5301854223) (lf 114363102445710) (lf 3391869) (lf 5301854223)) (node (lf 103914654638235) (lf 133606435250403) (lf 12215148598) (lf 103914654638235)) (node (lf 11879686315) (lf 1666395641519685682) (lf 16912449637) (lf 11879686315)) (node (lf 4094124077) (lf 3440943) (lf 4094124077) (lf 4094124077))) (node (node (lf 3422740499) (lf 63228026200147) (lf 113259361976336) (lf 3422740499)) (node (lf 2214846489) (lf 127558852591782) (lf 16912449571) (lf 2214846489)) (node (lf 63225610018867) (lf 16443654324) (lf 63225610018867) (lf 63225610018867)) (node (lf 12483739806) (lf 3547567) (lf 12483739806) (lf 12483739806)))) (node (node (node (lf 10134610055) (lf 14698537163) (lf 3424615) (lf 10134610055)) (node (lf 12282224791) (lf 121510733439131) (lf 16107044888) (lf 12282224791)) (node (lf 1417385) (lf 129758144315562) (lf 12483231802) (lf 1417385)) (node (lf 1396146674501828646) (lf 8658034801) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 13624369291) (lf 1941725) (lf 3424627) (lf 13624369291)) (node (lf 120407060603019) (lf 16980353181) (lf 10940039198) (lf 120407060603019)) (node (lf 11879653513) (lf 1974385) (lf 13825409102) (lf 11879653513)) (node (lf 33539064487979) (lf 3359007) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 113810124972175) (lf 62127843434513) (lf 3383707) (lf 113810124972175)) (node (lf 17044242358287) (lf 827491) (lf 13825761358) (lf 17044242358287)) (node (lf 15906250925) (lf 134156727894226) (lf 15436021862) (lf 15906250925)) (node (lf 68723570860061) (lf 3424567) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161240211) (lf 16309182611) (lf 131951059927056) (lf 14161240211)) (node (lf 2214830097) (lf 62129454243913) (lf 113261912113206) (lf 2214830097)) (node (lf 63225610002451) (lf 1693423836756607032) (lf 63225610002451) (lf 63225610002451)) (node (lf 175930450837536) (lf 3342661) (lf 175930450837536) (lf 175930450837536))))) (node (node (node (node (lf 1204359) (lf 1459221260487163970) (lf 3490127) (lf 1204359)) (node (lf 46731190542357) (lf 7852499029) (lf 10603446296) (lf 46731190542357)) (node (lf 319523) (lf 66528037642281) (lf 133053121708086) (lf 319523)) (node (lf 6863008549520194945170) (lf 14020102025498824769596) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 40133852274697) (lf 15772246155) (lf 3441003) (lf 40133852274697)) (node (lf 32437673631771) (lf 1810525) (lf 10940022812) (lf 32437673631771)) (node (lf 6912548903) (lf 68726792478765) (lf 15704342595) (lf 6912548903)) (node (lf 828762948696850582) (lf 3260675) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 2080514063) (lf 52232104534087) (lf 3424633) (lf 2080514063)) (node (lf 120409073868939) (lf 1810593) (lf 119857371365406) (lf 120409073868939)) (node (lf 7181017131) (lf 1657395039200673872) (lf 131956025983066) (lf 7181017131)) (node (lf 1414162721943142426) (lf 3227941) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 927828394321764490) (lf 14027448465) (lf 3539327) (lf 927828394321764490)) (node (lf 88521357615247) (lf 1612345848116297798) (lf 15704342563) (lf 88521357615247)) (node (lf 20267188238) (lf 68727597867123) (lf 138554169589866) (lf 20267188238)) (node (lf 139100906021021) (lf 3522875) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1335443) (lf 13893165191) (lf 3490139) (lf 1335443)) (node (lf 30238650343447) (lf 14094483606) (lf 12482723864) (lf 30238650343447)) (node (lf 1368227) (lf 1925227) (lf 113262180548666) (lf 1368227)) (node (lf 12685058227) (lf 139104597278908) (lf 12685058227) (lf 12685058227))) (node (node (lf 5033287691) (lf 129207314768011) (lf 3285391) (lf 5033287691)) (node (lf 50031738724379) (lf 16980353243) (lf 119857237147676) (lf 50031738724379)) (node (lf 127005875298439) (lf 16175177963) (lf 16912449603) (lf 127005875298439)) (node (lf 3825655833) (lf 3449251) (lf 3825655833) (lf 3825655833))) (node (node (lf 43432789794827) (lf 114363102478534) (lf 3187075) (lf 43432789794827)) (node (lf 8043618171440365453450) (lf 63229100089443) (lf 133051511095326) (lf 8043618171440365453450)) (node (lf 4094009387) (lf 1990771) (lf 15435874405) (lf 4094009387)) (node (lf 12550758555) (lf 3391789) (lf 12550758555) (lf 12550758555))) (node (node (lf 7674638256168252850316) (lf 16174948497) (lf 100065222246416) (lf 7674638256168252850316)) (node (lf 1318945) (lf 128108608643271) (lf 16241680498) (lf 1318945)) (node (lf 97318323159184) (lf 68727597867061) (lf 16241328242) (lf 97318323159184)) (node (lf 1532087) (lf 3440961) (lf 1532087) (lf 1532087)))) (node (node (node (lf 2617434119) (lf 5436416071) (lf 3309923) (lf 2617434119)) (node (lf 10671546515) (lf 12765570287955625000986) (lf 827416) (lf 10671546515)) (node (lf 10773348927599370633250) (lf 1630361895557480490) (lf 128655343566906) (lf 10773348927599370633250)) (node (lf 1499191) (lf 8658067577) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 1810641) (lf 3482023) (lf 11476787339)) (node (lf 50031738740763) (lf 2072797) (lf 133051376877596) (lf 50031738740763)) (node (lf 11879653543) (lf 15906726061) (lf 128656685744206) (lf 11879653543)) (node (lf 8120639529) (lf 3383707) (lf 8120639529) (lf 8120639529))) (node (node (lf 113809185431691) (lf 113813011087502) (lf 3416479) (lf 113809185431691)) (node (lf 8117414157133615939724) (lf 128658297348258) (lf 12482723875) (lf 8117414157133615939724)) (node (lf 12684992683) (lf 1666395090623021106) (lf 128658296356966) (lf 12684992683)) (node (lf 4094124061) (lf 3457327) (lf 4094124061) (lf 4094124061))) (node (node (lf 5570224147) (lf 12470512450370236071954) (lf 119856431841296) (lf 5570224147)) (node (lf 2214846481) (lf 127008761233574) (lf 16912769148) (lf 2214846481)) (node (lf 63225878454323) (lf 16913440948) (lf 63225878454323) (lf 63225878454323)) (node (lf 175930450870328) (lf 3178821) (lf 175930450870328) (lf 175930450870328)))) (node (node (node (lf 11208351879) (lf 15772278987) (lf 3457383) (lf 11208351879)) (node (lf 12282159239) (lf 120960977617098) (lf 16241279000) (lf 12282159239)) (node (lf 1482921) (lf 129207784521898) (lf 138550948364346) (lf 1482921)) (node (lf 1396146674501828630) (lf 1056889) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 13624500363) (lf 1810573) (lf 3342709) (lf 13624500363)) (node (lf 120407194820755) (lf 6376087631) (lf 100066161770526) (lf 120407194820755)) (node (lf 15637815465) (lf 62129722695761) (lf 138552290541646) (lf 15637815465)) (node (lf 33539064487963) (lf 3473695) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 113810124955787) (lf 1712335) (lf 3408255) (lf 113810124955787)) (node (lf 10551960966121102983190) (lf 860261) (lf 14630469667) (lf 10551960966121102983190)) (node (lf 15906349229) (lf 134156727894194) (lf 138553901154406) (lf 15906349229)) (node (lf 8389107765) (lf 3522871) (lf 8389107765) (lf 8389107765))) (node (node (lf 7748434236364146507923) (lf 133605361344659) (lf 133050571571216) (lf 7748434236364146507923)) (node (lf 2214797329) (lf 62129454243881) (lf 119858981978166) (lf 2214797329)) (node (lf 63225878437907) (lf 1693423836756508728) (lf 63225878437907) (lf 63225878437907)) (node (lf 581699) (lf 3211591) (lf 581699) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef220dc45d0835 0x15d61f583bd88ba 0xfaa1eac44907a9 0x98c129457788ba) (w 0xfce1da83f28af3 0x1124223457b83fa 0x10ca2bfc3ef0afb 0xbc2223c4470892)) (q (w 0x11741e8458185aa 0x161617d83788b07 0xede1db845b0729 0x110a2c3c45d08b5) (w 0x161417385898836 0x11741f0458b85f6 0xfec20883c887c3 0x107a2c6c207022e))) (q (q (w 0x163e176841f8762 0xe542c3c5870885 0xf462bb83d08b23 0xc322c9c229053d) (w 0x9e414f45958272 0x166611882548b2f 0xf0a2cdc07b06c5 0x1104216459d876a)) (q (w 0x58a195c32b078e 0x160c21843c78252 0x11062328394885b 0xf0c1ca83b508cd) (w 0xf5c21b83be8787 0x11960eb84b4877f 0xd1a2cfc0b701c1 0x5240b245a185f6)))) (q (q (q (w 0x6722d2c4c10b47 0x7640fb45a78362 0xdfc22383428b53 0x16ae1cb832305f6) (w 0xd222d6c3e107d5 0x8c416545af865a 0x10dc20245b18546 0x101e2098406880b)) (q (w 0xfb21d7c3af07b9 0x102a2d9c45508ae 0xecc1f2440b88ba 0x16d622b83e287cb) (w 0x421f2c3e5081d 0x102c22944e189c2 0x13de27b80108b6f 0x93a26cc4d90021))) (q (q (w 0x11841ca45b9841a 0x16ee1d883d688c3 0x114a2dec3f102ce 0x2c06545bf8b06) (w 0x11741ed40cb819a 0xf6e2bf837c819b 0x17060d080cd07d5 0xa7a2e1c1710385)) (q (w 0xabc16585c58462 0x135626a80108b8f 0xe541eb843708c5 0xed41ec43d782ce) (w 0x172622b845487b3 0x81a1d9c3b30781 0xeb41e543c187ee 0xcac08b43ad822e))))) (q (q (q (q (w 0xf2e16a831a8657 0x1032201c45d0805 0xce41a5440d88ae 0xf561ea83dc8b97) (w 0x954127803900c5 0xb2c119824e87bb 0xa7a2e7c25f0b9b 0x75c25d45d18456)) (q (w 0x15dc22d45d383b2 0x79422dc39503f6 0x14540eb84b08aef 0x12dc0eb851a8bab) (w 0x1344160854a8baf 0x176e17d82ea8bb3 0x177626882c30a79 0x132a26ec4dd0021))) (q (q (w 0x38a2efc4cf059e 0xec421a45e18786 0xf418e82da8bc7 0x55c0af831c8bcb) (w 0x108e22e84228bcf 0x84412a45e98886 0x7740a481c48bd7 0xe4c2de81fc8bdb)) (q (w 0x10f6224843c8b7b 0xfac21dc45d0875 0x4ee09d816e88bb 0x7e22f7c1290b79) (w 0x17ce1c385f18b66 0xdec1c185c90889 0x7e42d681c28beb 0x5a41ea819c8bef)))) (q (q (q (w 0xe8a1eac17b0292 0xc1e285f9889e 0x51c0a585fb822e 0x17f61b4837c8297) (w 0x7ea2ffc43b0885 0x7641e8c16507a2 0xe8c00146018726 0xd9c1aa43a3874a)) (q (w 0xf8c22b83d2874b 0x6bc0d884a087a7 0x16b62d681c487c7 0x180e1c981d903f2) (w 0xf9a302c1490a39 0x4a417643b5876a 0xb6608a82d887cf 0xc7a303c3e108a5))) (q (q (w 0xc7a304c03b007a 0x7f2305c0370072 0xbec1bf460d8362 0xec61d883f08c1f) (w 0x17de1c981d70bed 0x7f41d8c3b10869 0xd940e8838e886b 0x17de0bd85f68c23)) (q (w 0xa7a309c17b06ad 0x31415046158566 0x10a621b8428818b 0x10de1c881930715) (w 0xc5a212c4570849 0x10b40b24617859e 0x18661b2837c885b 0x7f230dc3670a7d)))))) (q (q (q (q (q (w 0xe4c307461d8726 0x187e19183888c1f 0xd12310c2790549 0x112420e46238646) (w 0x18961068256883b 0x94a313c2ad0545 0xab414f4629806a 0x18b611982a08c57)) (q (w 0xd241a5813f0615 0x18be0ad81e88617 0xb2a318c20f051d 0x17fc1be46338202) (w 0x47608e81ba8c6b 0x94a0ddc289053d 0x8dc151463781d6 0x5942df83888c73))) (q (q (w 0x16fe1c981490646 0x18ee133805d04a1 0x4231ec265049d 0x17e41fb448b8916) (w 0x9c01282070006 0x28405180870106 0x5e42fd402581f2 0xafc2a5402782e6)) (q (w 0xafc27e40878a7a 0xafc24a40a189fe 0xb341af40a38926 0x5e60e8839082e7) (w 0xe4c19182ab0711 0x3b401e825687ef 0x8a4127425780be 0x18fe157838e8bf3)))) (q (q (q (w 0xd8a316c62d0549 0x161c1be46418306 0x190e1b38587872a 0xe5414a840d08bd) (w 0x57e0af838a852b 0x10361cd81e503f1 0xf6e1cf83db03f1 0xa2322c3230621)) (q (w 0x6e40fe401b8036 0x86c05482988053 0x1926106828e8c8f 0x192e12a801f07b9) (w 0xc62314c03d0c51 0x60c1af464d8666 0x193e22f83948307 0xe5422a845708bd))) (q (q (w 0x81a22fc38308ab 0x114c1c243fd87fa 0x37e1e180de8ca3 0xe521e1c5b30711) (w 0xed4233446388c6 0x71e1ca81c70b67 0xf7a303c6070711 0x67c23383df87ea)) (q (w 0x8412743f5872a 0x1956132865384a6 0x161232bc3df0345 0xa2412746598b22) (w 0x197617d82e68cb7 0xbda108c21105ed 0x18aa2cac2f10b2a 0xfec103462b8446))))) (q (q (q (q (w 0xd8c0c8837687f7 0x16441bf465f86ba 0x103e209840e8b23 0x104e0e185b30729) (w 0xf6a2d9c2b70715 0x45416b46618372 0x626089818885af 0xb6a098c10f0261)) (q (w 0x4440a642db822a 0x61e0898186829b 0xdc22c2c39d0b09 0x80c13b437185c6) (w 0x4b6083812c84ef 0xb4a105c1ff0415 0x43416842d3821a 0x162e1ce858a85a3))) (q (q (w 0x52a2f2c1150bc9 0xea4001414b8212 0xeae1d580028753 0x45a001c3a70005) (w 0xf2408b43a7878a 0x54e1e78152822f 0xe52103c3f9040d 0x115c1dd439588ce)) (q (w 0x54e22b81528777 0x10521dcc4490771 0x113c1e643c5889e 0x81e22882068793) (w 0xea2001c42f0005 0x10441fd43a98822 0xeae1f483aa879b 0x42087c10f0021)))) (q (q (q (w 0x454008411b8236 0x4460888010822b 0x42089c1130021 0x12f400841198232) (w 0xfa62728010879f 0x421fcc4ef0021 0x129c00843fb89d6 0x105627980108823)) (q (w 0x48a008c4e90021 0x3409140098012 0x3e0078122801b 0xb42091c20505a5) (w 0xb7409142d1840a 0xb4616e82d08247 0x1682169c39b0b51 0xec2f2442f873a))) (q (q (w 0x10be12c842e8893 0x7e2227c209049d 0x15f41bc445183ae 0xc2a22cc45908af) (w 0xc0c2c644678672 0xedc1f543018602 0x78e0f183ac8607 0x2bc1c485b70531)) (q (w 0x191a253c1dd0556 0x178c1a244bd8556 0x13a6166864489cb 0x106609183ab0831) (w 0x9b4275c1050595 0xc0c0fe44ef8572 0x15fe2bf837e89e7 0xd2417c85a183fa))))))) (q (q (q (q (q (q (w 0x16de13983608b53 0x5c40b945e582e2 0x191e11a839082e7 0xe44184815b02dd) (w 0x198e19c83490696 0x19961b281d107b5 0x9f414746678722 0x19ae109828e8cd3)) (q (w 0x1912336c30303f1 0xd9c16785850bd2 0x19be194858c8bd3 0x19c60dc81d907b5) (w 0x19ce0fe83b1068d 0xa3a0c9c19306e9 0x64c1c843758042 0x86c14a41938716))) (q (q (w 0xbe409282f2852b 0x19d60bd837f0b4e 0xe0a33bc2bd0721 0x102413b43838646) (w 0x102616a865e84ef 0xd7a33cc2d50631 0xc6233dc18106e6 0x19aa33ec32f0446)) (q (w 0xd9c1c1467f813e 0x1a0611986788707 0xb2a0e5c1cb0721 0x2942e1468384d6) (w 0x116a2e1c2a106c2 0xf14091468583b2 0x1a1e16883508247 0x64a344c2390325)))) (q (q (q (w 0x18440fc468b8672 0x8f418c46118b0e 0x1a3e19c838a8d1b 0x532348c32f0631) (w 0xc6418f83370076 0x1a4e1978348866f 0x179e19a85e70721 0xa8234ac1d903f1)) (q (w 0x7640fd46978176 0x1936111864c8d33 0x1a6e230843d06a1 0xd8a349c26b0d25) (w 0x8d414f469d84fe 0x864227469f847a 0x7260e4814c8d43 0xa8a0acc1590299))) (q (q (w 0xccc0c946a3856a 0xde01b82528d4b 0x1a42353c22d063e 0xd9c1c34691843e) (w 0x81e10383fe8d53 0x94a0ccc19906f5 0x87c2bc43ff845a 0x1aae11a83488af3)) (q (w 0xc2a356c21f049d 0x4bc10846af846a 0x1a5e13f86968423 0x4c2358c13705e9) (w 0x8d41274137826e 0x1ad61b383da8d67 0x1a921f2c3e50389 0xadc16546a5856e))))) (q (q (q (q (w 0x1ae61da81c48d6f 0x165235dc0af052d 0x6e428446bd85aa 0x1b0618182d28d7f) (w 0x19ba361c1e50a15 0x188a362c305060e 0x9bc2e543b18762 0xadc36184a884df)) (q (w 0x7c09b45cb8572 0x1b0e0458648826f 0x1b1e151807d053d 0x1b4037813d0035) (w 0x1b617d85a08037 0x1be1bf858905d5 0x17b209ec15b0695 0x504015415b815e))) (q (q (w 0x83c02d82548283 0x168615982a08b13 0x592364c2370c51 0x52421646cb87b2) (w 0x16b40fd442d8c46 0x17062e081fc8b5b 0xe122cdc27d0b35 0x8541474327864e)) (q (w 0x1b3e13c83628d9b 0x9e41ae819106c5 0x1b460a785fa8323 0x9e40c8818706c5) (w 0xec61d886988da7 0x4c22e0c1af0b81 0x4c617882f70272 0x7ea09cc3d30389)))) (q (q (q (w 0x1872178c1d701fa 0x9ec31643d381fe 0xc7c0ac83188dab 0x1b5e10682f682b3) (w 0x94a36cc20905d9 0x9e431646db8c72 0x1b7e10681308dbb 0x56c15581dd0c0d)) (q (w 0x49c2fd46078726 0x8f41c646e18256 0xb3c1a8438d871e 0x1b9611586da8dc7) (w 0x81e0ff82070415 0x1892373c3d902c5 0x17ea2ccc20d0b32 0x136216ec20505ba))) (q (q (w 0x2fc36a46e983b2 0x7c01082f68dab 0x18060a486008043 0x1bae2a483670a99) (w 0x51c021832502a5 0x10c2fd415383c2 0x20c06840418082 0xb3c1a940438156)) (q (w 0xc6c11a831e8157 0xc64113814c83c3 0x12c02a846c8bf7 0x131402384748ddb) (w 0x9741a346ed8dda 0x1bc602a85e08ddf 0xd72313c2230c4d 0x241fc46f384f2)))))) (q (q (q (q (q (w 0xa7414046f5801a 0xaac2f8861e853b 0x922f8c1e501fa 0x86c12440258122) (w 0x1bde13e86cc8123 0x14ea1aac43b06a9 0xd9c2b1461b8c36 0x120c1b3847e8df3)) (q (w 0x140616785008df7 0xd0a2dbc3650b6d 0x8dc1c846fd85f6 0x4f619d813c8dff) (w 0xa6219dc03d0191 0x50c18647018436 0x1c0e0a483128287 0xd7a382c2890cbd))) (q (q (w 0x8a4129470786ee 0x7ac09081ec8e13 0xb3c2c7846283d7 0x7bc0f984c083db) (w 0x1c2e19983908b1f 0x16c2386c2b90595 0x8e418e470f8562 0xd940ca47118462)) (q (w 0x70c1c3808102e2 0xeec2da85c901a2 0x8e437f408183ba 0x16d615680a0832b) (w 0xa72389c1030595 0xe6c34c429d80fa 0x188e1cc86228d33 0x187a354c3970d51)))) (q (q (q (w 0xafc25e461f8732 0x167e160859e897b 0x1bf2086c10d05b9 0xe841d842dd873a) (w 0x19661ce86588763 0x17ca321c3970c85 0xb8433745f38736 0x19be16f86c485c3)) (q (w 0xc02362c1070dc1 0xe842f8430185be 0x16a61cf85a88be3 0x1a2014c39f0051) (w 0xe0a033c067000a 0xafc14a4069873a 0xe0e1cd8684852b 0x10b2036c3a100d9))) (q (q (w 0x75c22d442d8732 0x7600e83748d0b 0x32600280070191 0xba21bac1e50be5) (w 0x8a436d46e1859e 0xc96192858c8dfb 0x16362af82fb0ae5 0x15922fdc5fb0635)) (q (w 0x105238ac55705f6 0x1c5e004800d001e 0x1c6623f825d0a75 0x1c6e2b683670ad1) (w 0x1c7625c82ab0a95 0x34404180850081 0x178c311404181a6 0xe5c22a86a88107))))) (q (q (q (q (w 0xa5c2db8386810b 0x11041db840f08a6 0x34e0bd819e81a3 0xc740a2813902c9) (w 0x77405785bf0936 0x11424e81f1091e 0x121c2dc82530616 0x8f415c84850582)) (q (w 0xa9c24a80a30466 0x128a09cc2ad058a 0xe3a09cc139056e 0x24088415f82be) (w 0x4a427e4009801e 0x29c25742978a6a 0x12c29d4455816e 0x13e40a485028b6f))) (q (q (w 0x2bc05b84a48b7f 0xafc16084c48d53 0x5941df859e8e3f 0x3e00786f4877f) (w 0xe521dfc047077d 0x4a42ae46e78dce 0x9a41a646f58a12 0x1c861cc8462869b)) (q (w 0x5ca21ac43505b9 0xdec2d382e906ca 0x5ce2be83af083a 0x168c28181290aad) (w 0xe6c1e143af82ce 0xe7c2b543c385a6 0x6c427947238742 0x476090811c8e4b)))) (q (q (q (w 0xefa1f2c3e50531 0x77c0f143bf8292 0x59400a812c83bf 0x561d383c902c6) (w 0x17aa096c27f0189 0xf7c0ce41e380b6 0x15c115825284ff 0x2d605a83a28793)) (q (w 0xc722f5c6b90729 0x88c18e46b9843e 0x2541d14727865e 0x1ca60ca82ca8747) (w 0xb2a142c28506e1 0x2c405a437184da 0xe8a05ac3a70163 0xa141ab43a38126))) (q (q (w 0xdac1a9428586a6 0xb4620b811705a2 0x1b6a1abc27109d5 0x105e18f860b0076) (w 0x5760aa815d0639 0x1a72305c0550b3d 0x20c1f8469d830a 0x12dc1b384ba8db7)) (q (w 0xd36184834c8e57 0x1232396c1ab074d 0x2235fc3e30d7e 0xccc35c4009801a) (w 0xf5e09483d6801b 0x15b21e8c04b07a1 0x149a35cc4b503ca 0xa561018523052a)))))))) (q (q (q (q (q (q (q (w 0x12b2291c1710825 0xde2397c531015e 0x59216fc2e305be 0x7942b941c18382) (w 0x18142b247318972 0x1c961cf87248c0b 0x116a1a6c16d0699 0x5ec20947338742)) (q (w 0xb5c09781148e6b 0x4fc0aa80088e6f 0x1b8609486e08013 0x15cc25c815b0a95) (w 0x11f20adc51d0aca 0x11c423d8483085a 0x143c02a84c08e73 0x134c21684cc8e77))) (q (q (w 0x182c243442d8982 0x14c402584768e7b 0x5623a0c1670e7f 0x2dc2a647438452) (w 0x8d41a547458a3e 0x27c08a47478b72 0x190c2b447498132 0x8342ca474b8ada)) (q (w 0x147c0a485668e9b 0x1d4611a82a28e9f 0x1b5a3a5c74b0ad5 0xc8c37c47538c96) (w 0x446088831e8df3 0xc7e240804b0a79 0x2422dbc5b708fd 0xe843774091857e)))) (q (q (q (w 0x1d5e1d081fc8eab 0x9a21ac3a10869 0xb0c37840278216 0x10607c80408217) (w 0xf0a378c2bf0e01 0xe7c30643c383b2 0x14d430d85848c1b 0xa0400e47018a72)) (q (w 0x1d6e05784ba8eb3 0x1d7628882ab0955 0x3c626680f10969 0x16123afc2af0595) (w 0x128a223c2dd088e 0x3c424e476186ce 0x1bbc22b843281e3 0xda4103445785f6))) (q (q (w 0x82e200820a86d3 0x102c0e185e50d75 0x9e4315440187c2 0x131412e842c8817) (w 0x133437684cb08da 0x17961558530885b 0x1aee10682650ea5 0x13122d2c5a50995)) (q (w 0x1344264846d08ae 0x6e40364457899a 0xfa41fd848b0ddf 0x139c29382e08ea7) (w 0x1d8e05e86a285c3 0xda1ffc05707fd 0x1abc1274037807e 0x1d961308466807f))))) (q (q (q (q (w 0x18461db83eb0c21 0x159a31ac1b90c69 0x157c2b8874f0c2e 0x44611481108c2f) (w 0x197a36cc41b0db1 0x9a41e4474f85ae 0x57c0f4838e8793 0x7a60f980c882bf)) (q (w 0x1c7c26382c30a61 0x7a238fc1f3098f 0x1a7c1c885c701aa 0x190415683770c5a) (w 0x64613c81910de6 0x7a612f821d0ca5 0xb0c29a84470a71 0xd942ee839308ae))) (q (q (w 0x32408280d50c7e 0x8e411a82cb0546 0xabc0f481930642 0x121a06ac2d70322) (w 0x111a22bc4cd0dde 0x14e430d853f0646 0x171e22b82c30a6e 0x18fe26482c30a69)) (q (w 0x10b437680f70e71 0x3bc165825904da 0xab431f85dd0b8e 0xb5c0c880d503d2) (w 0x1334161853881ab 0x7cc0f780d483d3 0x10b610e865481ab 0x1cec1b381490ac5)))) (q (q (q (w 0x58c0b3861706fa 0xfbc2c184230afa 0xe4c10c81fd07d6 0x41437685bc8b8f) (w 0x3bc2e382a30192 0x124a2dec2ad0d06 0x1ad22e3c4870586 0x134c252861783ca)) (q (w 0x47c0c44641899e 0x8c0a0802b034e 0x16f2011c09f000e 0x4140338023024a) (w 0xa8c0dc82890192 0x7bc18586af0d3e 0x1a2c341826b0bba 0xab42e382d70322))) (q (q (w 0x1802011c0d5085a 0x146c2b185710b6e 0x8e0f980228057 0x84c13c82db05ed) (w 0x8e011812f0cfe 0xb643138223066d 0x19e0f780230816 0xdf40b3804b0df5)) (q (w 0x15f41f585830e02 0x3261c981fd07de 0x47c0d381ef0311 0x53206ac30d0286) (w 0x7bc1a5831d02ba 0x88c06a832f04d6 0x19c097821305ea 0x1404f80230816)))))) (q (q (q (q (q (w 0x15fc30e4023800e 0x19e0dc839305f6 0x3562a182c10991 0x47e2a682c109a5) (w 0xb042a386ef0929 0x17642e780ef08ae 0x8c263820f01aa 0x150c15f85348283)) (q (w 0x64600387588313 0x16ca0a0c1f30281 0xafc29c430d8666 0x83c01f43378a8e) (w 0x115e15f8476885b 0x8c135842d0e3d 0xafc37541418282 0x11741d2442d8c36))) (q (q (w 0xbd40a181a688bb 0x27c38f86d706b6 0x8c1408213025e 0x50e0a0867f000e) (w 0x9ac0f1813b0e8d 0x69c0f9811d098e 0xa040a182f706b6 0x504097867f0426)) (q (w 0x8e0038023013e 0x8c08982ad0ba1 0x4be13c83630d3a 0x4ee1e782c309b9) (w 0xd8c09781a50d99 0x14fa097c2790046 0xb5a0a0c4d30586 0x50e13c812f0c56)))) (q (q (q (w 0x6961e782c109c1 0x78e2a382c10999 0xcc1208321088d 0x8841ae825106ca) (w 0x176412f828d0516 0x2640d284c701aa 0x50c04e81e30046 0xa3412f824e8067)) (q (w 0xcc120c2d7045a 0x8c04c81a5098e 0x952019c143013a 0xadc019428d8072) (w 0x111e145865e8067 0x134e24a82c1090d 0x131c1208033088d 0x2740118099034a))) (q (q (w 0x162c2ec40338286 0xa3c1b282cd0412 0x61413e836106c6 0x694110865a813b) (w 0xcc06a81e3013a 0x1442120c0230286 0x3bc37744dd8582 0xadc2bfc2cb09c3)) (q (w 0x6041bb85d909a6 0x78c120836306ba 0x134a0c0c14301aa 0xc7411e85d90afe) (w 0x60416b822d006e 0x354011809d034a 0x50c019825f03c6 0xce0a1871f03e6))))) (q (q (q (q (w 0x132426785e90999 0x122c07a8752813b 0x8c1e78023082a 0x1b1c10e86cc8287) (w 0xabc0a1809904f6 0x6e421a41438046 0xcc2ec81930642 0xb2c07781e301aa)) (q (w 0x131c15b825f09a6 0xe4c22c41438286 0x7bc374418185f6 0xe4c1b38181070a) (w 0x441fd84f70646 0xfe41f484150046 0x460a180330046 0x1b3410e82ad0d8d))) (q (q (w 0x8c008809904f6 0x27416085488023 0x2760f180d50bd2 0x6962a282c10995) (w 0x35426981b90b55 0x50c0d2811f03c6 0x4600885d90022 0x18aa088c1110275)) (q (w 0xb64011811104f6 0x562088c0110066 0x444263821f03de 0x4601982d90022) (w 0xa8c01a825f04a5 0x50e15781118456 0xabc145869f0325 0xb2c27085c68483)))) (q (q (q (w 0xabc2ee81930472 0x440a181e90c7e 0x44400841438066 0x1a60c080688223) (w 0xa7a088c2ad0221 0xa2e1458181844a 0xb3c1b1c2c30a75 0x10c421186450bbe)) (q (w 0xdde1c983230682 0xf3e26582c30a6d 0x1b8a1b1c363099d 0x10c414f843b04e6) (w 0xd9c1bb83410432 0xf3c191839305f6 0xa2c008437786c6 0x1b8c2ff85848517))) (q (q (w 0x9cc1f4c5dd06ce 0x7a4011828b0d9a 0xcc1b181430282 0x446088863f079e) (w 0x442034c36700d1 0x18241514111855a 0x444019822f05b2 0x444117868d0022)) (q (w 0x446008803305b2 0x354269825f0afd 0x4442ec84c703c6 0x78a117c2b70287) (w 0xa2e08f81a50b56 0xfee2a482c1099d 0x50c08f82a700d1 0x78c06a85d9045e))))))) (q (q (q (q (q (q (w 0x4440d2803307f6 0x50c12f86a68287 0xb640088111098e 0x1a842c540118066) (w 0x156c2ea86b48067 0x7cc00841118abe 0x1abc0dd863c8023 0x50e0088265058e)) (q (w 0x50c0ddc2ad0595 0x420a1c01104ca 0x13742c7422f8eca 0x1ad41fd443583de) (w 0xb2c14480ef0cbe 0xcbc11e82d7007e 0x1764269830b0372 0xc2a22cc11f04ca))) (q (q (w 0x76422c448b847a 0x50c117811f086a 0xf6a0a1c1f30022 0x31c151422f83ca) (w 0x18d43714435844a 0x11661c9869f04e6 0x19040ec82c30a1d 0xd8c0a081b90d6a)) (q (w 0xd8c1b384588993 0xcbc16b83cf025e 0x171c233830b0282 0x131c31f80110bba) (w 0xafc288412f8286 0xafc29f41438a1e 0x7cc09744598a9a 0x19a2008c01104d6)))) (q (q (q (w 0x4be16d81150e92 0x1d1c03581f30d75 0x1ab409785950d06 0x83412a80390466) (w 0x137600880230b72 0x10d409d827b0189 0xa2416d8594818b 0x744330443584f2)) (q (w 0x1a7c1c5839106ca 0x108c274865e89c3 0x1d5c05d83eb0992 0xa7c10c82250276) (w 0x13840a080c50542 0x6e401182cb01de 0x13a626e85c70bba 0x15fe28782c30981))) (q (q (w 0x441e7843509d1 0x1322274c4dd03d2 0x9e409d86a5017a 0x88c313862b0d8e) (w 0x3bc2e384e903de 0x8c26e85dd0596 0x45a264c1f3055a 0x148429b83cd028e)) (q (w 0xafc12e8476828f 0x17f41b5814689d3 0x1d042db8109057e 0xb7c1be816702c6) (w 0xe4c1bf8305060e 0x115c23a4147866e 0x1374264871e88af 0x12b415f84ae8993))))) (q (q (q (q (w 0x7bc338857e8b17 0xd8c345814106ce 0x171c34180ef0bba 0x163e26e81f30992) (w 0x197c35582ef025d 0x18ac270829f0302 0x3bc2e3858f04f2 0x132400886830bba)) (q (w 0x8c26e81f3098e 0x13740f984c7055a 0x11d4161846c8023 0x9b41b3867101fe) (w 0xd8c00885dd0b8e 0x502011c1ef0afe 0x44011812f8d12 0x8c13c85c48047))) (q (q (w 0x4416284c70022 0x460f9801104be 0x4425f82c309f9 0xdf42bd844c8047) (w 0xe4c345814106ce 0x6cc16580ef06c6 0xb0e01185dd0b8e 0x34c0ee808f0949)) (q (w 0x31409d857f0176 0x10d4109862d0302 0xe1422683df0b2a 0x6cc1be84450b92) (w 0xf3c19180230b8e 0x17741b3839303d2 0x10d434f40bb8282 0xb6c16180bb0326)))) (q (q (q (w 0x19f42ca40bb86c6 0x110c21d8351059a 0x9cc144836706fa 0x2ec352862b0282) (w 0x171c0d983630726 0xa7a05dc0230bba 0x10ec37182730d5e 0x5041b3837d0886)) (q (w 0x171c0d983930d16 0xd8c1e780230bba 0x14cc10340c58c7e 0x17a410b82450506) (w 0x641bb806907d2 0x110c20d82e90cba 0x8c2e381b30c1e 0xd8c1e782cf05f6))) (q (q (w 0x85c171836881a7 0xc441a086e3048e 0x64c147832104e6 0x6406981410482) (w 0x178c32e82e90412 0x112c20d84230876 0x7a417d860f0886 0xe4c1e782cf018a)) (q (w 0x17742e381b306c6 0x6605d863f0046 0x5ec2bf81cf03c1 0x183c221843b074a) (w 0x19f40a0827303d2 0x64352862b0c4e 0x6cc05d863f05b2 0x177401183630b8e)))))) (q (q (q (q (q (w 0x110c13983548033 0x2ee1c9837d0c56 0xfa414485950c7d 0xf3c1b181e904e6) (w 0x642e2826b05b6 0x592062c019025e 0x51422683d90dda 0xd9c0d9831d06fa)) (q (w 0x17742e3826d0472 0x8c1b183930462 0x8a062c0c50032 0x117416940d38362) (w 0x4ba0c0c1b102f6 0xa7a00cc019018a 0x97c00c821d0cb6 0x4dc1a540198032))) (q (q (w 0x16e436b8599046a 0x12fc16084fe818b 0x8241f3412f8022 0x31406a803f059e) (w 0x6cc1be84430836 0x131c008839309a6 0xfec2ec8367025e 0x73e16d8019034a)) (q (w 0xd9c26380330139 0xfec06a82cf03c6 0x176426381cf0e9a 0xce16d8019034a) (w 0x15f417481990155 0x10c4219841b0876 0x35417d82cf0682 0x9940f1874d0646)))) (q (q (q (w 0x69416d803304b2 0xd9c09784c70726 0xce00c83fb0bb2 0x16e404ec32f0615) (w 0x87c2dc40ab843e 0x73e09485da8333 0x93c22182090836 0x131c097821f0b0a)) (q (w 0x2ac0f1819901aa 0xfec2ec8367098e 0xce00c811f0066 0xca103c1b1025d) (w 0xce00c84c704be 0x31616d80c50e99 0x93c10bc2350325 0x110c20d865d0412))) (q (q (w 0xb3c3b281e30c1e 0x4410380c501aa 0x69401984c707f6 0x131c12f80190bb2) (w 0x6601986a50032 0x19aa019c0ef0b51 0x1ec0cf813b0116 0xdf41b2836102e2)) (q (w 0x10ac21383df0afa 0x8c2e381b30726 0x7a401986828277 0x171c0d9813b0c8a) (w 0xa8414f803d0432 0xb5c011801904f2 0x50434f865f059a 0x6413c83cf0bba))))) (q (q (q (q (w 0x6413c829f043a 0x8e00c82790b8a 0xe4407780d30cc9 0x171434f82cb0716) (w 0x6413c80230bba 0x6413c829f043a 0x8c20580188047 0x16e411a80328047)) (q (w 0x1d94382803e8067 0xce165803305ae 0x43c0d0827d0d85 0xbe417a8125003e) (w 0x109c1ef857d06fe 0xfe10683930856 0x47c069c6670715 0x884166803f0c8a))) (q (q (w 0x16642ca8219046a 0x6426385b9041a 0x4bc2ec84d30366 0x8c0f182cb01de) (w 0x93c10481ce807f 0x183c221841b098e 0x4bc2ec84d30366 0xa2c06a413b8046)) (q (w 0x6cc01981a5007e 0x642ec812f09a6 0x8d40698023098e 0x78c16580ef0276) (w 0x6cc019803f01aa 0x131c2ec812f09a6 0x97c01181a50032 0x1ba00cc023098e)))) (q (q (q (w 0x35410482fb0252 0x134c2dc824f0366 0x17640978393043e 0x6401fc0ab03c6) (w 0x131c12f8023098e 0x8e15680198046 0x122c037c2330b71 0x131c00c826501a7)) (q (w 0x1a406a412f8046 0xb6c09781e30e9a 0xfec2ec82a7034a 0x6426382b7023e) (w 0x8cc34640698046 0x1a40cc82d90032 0x641628023098e 0x16e4144874e80d3))) (q (q (w 0x131c16382330b9e 0x8c00c82b700d2 0x3561c985f480d3 0xfc00c82c500d1) (w 0x641628023098e 0x46405f862c8033 0x1aac1a5830902de 0xa2414f8235044a)) (q (w 0xb2c08180110262 0x62011c2db0032 0x6e42d4403f81d2 0x1a60088509091a) (w 0x3bc015831f07a9 0x14742b280190206 0x1a41f185a90057 0xfc15181f1046a))))))))) (q (q (q (q (q (q (q (q (w 0x8c10982f7024a 0xb6c00c82cb01de 0x180427c40238d16 0x446088855c80d3) (w 0x140a08cc03f0545 0x3bc008850b00d2 0x8c357811880d3 0x12c03440238596)) (q (w 0x40c00884fd08de 0x185c2af40698032 0x18b208cc55b0962 0x47e21a803f807e) (w 0x40c07781290191 0x1bd401540c98032 0x1a41f181110192 0x6408080ef0022))) (q (q (w 0xae00c811f03e2 0x11bc27c825d0761 0x141428584fd0a06 0x1c6c35c83da80d3) (w 0x32600c810101de 0xac0c980e90ea1 0x8e16580230032 0xb2c0118279007d)) (q (w 0x1164216822e8047 0x3bc19c85a88057 0x4940a3403f8596 0xfac2c182db05e6) (w 0xdfc17c860f0312 0xcdc30e83ef0afa 0x4042c5802b007e 0x21c1c9810301de)))) (q (q (q (w 0x4401180a107c6 0x1d7201fc0190596 0x6439f85a303e2 0xaac20683eb0b06) (w 0xe2415585450b16 0x17240f285a90642 0x162c22c840d07da 0x4a42d341118726)) (q (w 0xce4333868e823f 0x40c08080ef0222 0x1792088c0190596 0xe4c1a2838909d2) (w 0x49419182e0824b 0x4960f2836d06de 0xa441e081230621 0x40124123850e))) (q (q (w 0x2b420c83108003 0x10c00080410526 0x136c29885370246 0x7441a284e90a42) (w 0x11642d9838f0642 0xc1c1828365024a 0x183c1bf837d05be 0x17242be83b90bc6)) (q (w 0xfbc1f884230776 0xcdc30e83eb07da 0xf8c01f834f0222 0x21c2c580a308ae) (w 0x40408180230142 0x441c982cb01de 0x7c428f40238032 0x9600c85d303ca))))) (q (q (q (q (w 0x1bec1f8825d09c9 0xe4c1ed81f90c36 0x10607e8468807f 0x189a021c32f0b51) (w 0x1a92056c01901d2 0x2b416540e98816 0xa242c040ad8046 0x28c0d9802b0812)) (q (w 0xae04380110142 0xbe41b28189061a 0x15f41bf837d0c1e 0x10c19b83d307de) (w 0x404081858b08ae 0x641c982cb01de 0x28405181b30046 0x8e05680870022))) (q (q (w 0x183c17c802b0311 0x10341f7857d06fe 0x28c0d9839301f6 0x116404380110142) (w 0x2b600885b48057 0x1482088c2bf0a89 0x139a091c393052a 0xcda092c66f0c3e)) (q (w 0x8f409181250b52 0xe241ed836f06da 0x79415383ed0b92 0x10341f7857d06fe) (w 0x116415c858b01f6 0x21c0d98393056e 0x8c0568139055a 0xac02183368247)))) (q (q (q (w 0x21c0d980fb0246 0xae42c582b70272 0x8e01180ad055a 0xfa021c1110a6d) (w 0x3bc0f283db0df2 0xc9201fc0190206 0xdf42fe834506d6 0x15f42f18307060a)) (q (w 0x9741f783f10ce6 0x1554241853f07a6 0x15c42b384f50a5e 0x3bc1c980c9007e) (w 0x1b6a056c0190206 0x121425983d304ba 0x12d425d84ad08d6 0x3ec07f846a8223))) (q (q (w 0x44c08d87068247 0xa2412b825100c2 0xb5c223865f04fa 0xb1c11980190b72) (w 0x1afc206411b8046 0x46a092c01101de 0x1afc019411b856e 0x4be011811b0022)) (q (w 0x4c600c80eb0b31 0x47e282811f0ab1 0x155c25881e507ed 0x5c408f806d0a86) (w 0x15f41be836506be 0xfb41f780cd0b92 0x4c416b81fd07d6 0x3bc0118393025e)))))) (q (q (q (q (q (w 0x6416586bf0202 0x163208fc0110236 0xfbc2be837f0262 0x47c019856d0c3a) (w 0x1afc07780230726 0xce008811b0596 0xfac1f081f102b5 0xcc2b984b9024a)) (q (w 0x46c00c82cb0202 0x9f40f881868067 0xe3c1ae835f031e 0x4c416b80190022) (w 0x7c4302411f8596 0xd941be86f502c6 0xfbc2c1857d023e 0xcc09881fd07d6))) (q (q (w 0x46c16580ef0d7e 0x8c00c80110726 0x158c2f885488067 0x1cac1b386fb0e36) (w 0xc8c17d80d48237 0x79435c84b30962 0x18da06ac11b0be6 0x46e00c80230d5e)) (q (w 0x46408d806d0191 0x3bc08086bf018a 0xcc01180190022 0x18ec02e801a8193) (w 0x48c06a401b8032 0x4e4153823f0036 0x157c07d806c8037 0x1afc00d84bb0ada)))) (q (q (q (w 0x8cc15c81390022 0x32416580c501a6 0x6e01980230022 0xe2419080c50615) (w 0x17c41f6856b0b92 0x12041f181e5024a 0x40408184b90e3a 0xcc01180190726)) (q (w 0x15cc00885090a96 0x1472064c01b0aca 0x12e4191860703e2 0xb2c06982b90ad6) (w 0x152c2b985650192 0x6e01180190036 0x1141f586d904a1 0xe4c09485ef03fa))) (q (q (w 0xb3c10b80110a0a 0x3bc2b485610ab2 0x54c08b40c98596 0xc1c2fe836b079a) (w 0x138c23c855b060a 0xb7c1bf84b10a4a 0xfbc2be837d0c1e 0x34e1c981fd07da)) (q (w 0x34c24d86ef0aad 0x5d417f814a81a7 0x58c0ce82e9011a 0x1bd400082cf0b82) (w 0x128425c84810aba 0x14b42a985650ade 0x106c1dc850909e2 0xfbc0698583019a))))) (q (q (q (q (w 0x1afc06481fd07d6 0x40408180c50eca 0xe4c15b82cb01de 0xcc01180190022) (w 0x10424240018036 0x11f407f849c8037 0xfac09181fc8067 0xc740a281650b06)) (q (w 0xb2c3868139047a 0x94c022805d01d6 0x8c35f8393043e 0x600080110032) (w 0xa8c14480e704a1 0xab41658019053e 0x60008023043a 0x8e29d82bf0a91))) (q (q (w 0x5241e8872f0389 0x17b427c404183ae 0x202ec5030952 0x7c40a1408d858a) (w 0x18341f583e10082 0x115c07781010b16 0x641c982710d06 0x21c00880a10002)) (q (w 0x96436d83d28083 0x9b422b40c58002 0x2840d98001018a 0x10419b80870022) (w 0x11640518043011a 0x16cc07f86648083 0x9b411c84570dfe 0x4405081b30002)))) (q (q (q (w 0x15f433a4043810e 0xe4c1f583ef019a 0x28c02180408193 0x159403385568083) (w 0xe4c339858d018a 0x4435f800104b2 0x33612f80008087 0x102021c0ff0085)) (q (w 0x7942424041819a 0xfcc30e81fb035e 0x9641c986230872 0xb2400040d38002) (w 0x9e415685c481ab 0x46602080e78002 0xdd208dc2ad0d05 0x9b425a847d01fa))) (q (q (w 0x47e00082a70562 0x74435c80b901ad 0x9b411d80330d6a 0x15a40d8871b023e) (w 0x4408d85050ad6 0x10408c80010032 0x9ac2b6403381aa 0x442019c0010066)) (q (w 0x640818101007e 0x34c2b2403f867a 0x1afc0778069007e 0x6408181010022) (w 0xcc00c81f1067a 0x158c062849e807f 0x20c225406988fe 0x9641c9836706fa))))))) (q (q (q (q (q (q (w 0x6c403440838002 0x1a600885070ade 0x4428181810a2d 0x34e00886be818b) (w 0x20e06980830189 0xec2062c5b10081 0x120428e84b901fa 0x30c05c80830aca)) (q (w 0x9cc1368069018a 0x96400c808d0b8a 0x46401f80410002 0xab4020403f8066) (w 0x12ec05684a280d3 0x6c419e80190202 0x10a041c0110a16 0x9b424183d30192))) (q (q (w 0x15cc0d880010946 0x15c428f80110a16 0xcc08c803f05b6 0x10c06180c48087) (w 0x10400c80690106 0xfc2b981190066 0x171413c86888067 0x1040008033055e)) (q (w 0x19c0c44033819a 0xac19b403f81fe 0x162c01980d50d06 0x115c33c803e8057) (w 0x4118826d0472 0x1a0c19b803f8066 0x21c00c802b0202 0x9b407f84568057)))) (q (q (q (w 0x2840d980010d6a 0x21c22c81d90022 0x234051802b0046 0xae07380238286) (w 0x12ac28d80250d69 0x15c2012c6030a3a 0x142c25d851f0bee 0xc740918145004a)) (q (w 0x2e4118826d0472 0x6406a85b1014a 0x23401180330002 0x9600886bf0056) (w 0xd9c01986bf0175 0x44246817b0942 0x94251848f093e 0x640f880230056))) (q (q (w 0x1a240004011819a 0xfc04340198022 0x3540518683066e 0x62011c011056e) (w 0x8e0088023056e 0x62012c0330816 0x940118011055e 0x6a000c00104be)) (q (w 0x3ec25540118246 0x1d6c2a64019891e 0x8e07a84848037 0x405781dd07c9) (w 0x148c06840258436 0xe0a015c6a90002 0x1afc36040338002 0xfe1cd800103e6))))) (q (q (q (q (w 0xaa011c0f30045 0xae1cd81d9007e 0x6e407d83030d29 0xac2a58495095e) (w 0xae4000839b054e 0xfe10d86448057 0xfbc200857d0c31 0x6e407d81f907d6)) (q (w 0x153415385d3073e 0x128c000801b0976 0x6e01582b90ae6 0x6a015c001076d) (w 0x422d401b856e 0xe6c1cf85728083 0x172c39287308087 0x402181ef0082))) (q (q (w 0xfe166803e80cf 0x1292034c0010cd9 0x8e011848701f6 0x6400085770955) (w 0x66021801b0a3e 0x7c4011401b80ce 0x11ba00cc0190036 0x6200dc4790252)) (q (w 0x6c40b940198572 0x6615b801880cf 0x1c92041c00108c1 0x407140878002) (w 0x28600080e0811b 0xa62051c00101c9 0x414d40ad8002 0x2ee000824a815f)))) (q (q (q (w 0x932061c0010491 0x42f040c58002 0x33600086428193 0x161a068c00107e9) (w 0x41ca40d38002 0x35e000864e81ab 0x118a070c0010881 0x40e340e38002)) (q (w 0x37e00080de81cb 0x7b2073c001094d 0x434d40fd8002 0x44600086848203) (w 0x117a08cc0010cb1 0x4042411b8002 0x47e0008412810b 0x1b9a091c0010e41))) (q (q (w 0x41eb41258002 0x4c600085ea825f 0x1cd209cc0010e65 0x43a5413b8002) (w 0x50e00085908283 0x18420a3c00109e5 0x103c07040018002 0xd2a0a5c39b097a)) (q (w 0x2820a9c33102ba 0x29c178815b8aea 0x5ce02b825482bb 0x1b420b1c13302c5) (w 0x1cc01880170266 0x234050816702ca 0x5e0c6859d07b2 0x52018c27b0c91)))))) (q (q (q (q (q (w 0x5c0fd401582c6 0x35200bc3f303fa 0xaec39440738b3a 0x3fc277847e82c7) (w 0x5d624f80fb096e 0x1c5a0c0c14901c9 0xadc3454187873e 0x9ac17284668313)) (q (w 0xe7c2ae418f8086 0xc2409e81868333 0x10dc135818f0332 0x9ac1a480430722) (w 0x10c15b80430672 0x4f608183708087 0xd22021c0430e45 0x11c050418784d6))) (q (q (w 0x145409784f8831f 0x8c418c412f875e 0x67e2f180e28333 0x3520d0c2690695) (w 0x10a407141a5802e 0xe640158650838f 0xc8416e41cf8646 0x7a613f80d483c7)) (q (w 0x64a0f6c0ef0081 0x96c1fe41f9856e 0x46e1b3811a840f 0x85e14f833b0541) (w 0x35a112c0f308a1 0x71c18b422f8086 0x8ee0218146838f 0x8fe2a380b70a31)))) (q (q (q (w 0x392120c65701a9 0xc44293424582f6 0x50a123c201040a 0x10c09242498086) (w 0x8861108252824b 0x1340c681d50219 0x51c020812b024e 0xd2417c82eb02ca)) (q (w 0x5240e383150642 0x38c2dd8083083a 0x4343488562821b 0x133c021822f084a) (w 0x94c10c817503e6 0x156c28d82d90412 0x83c1fc8071041a 0x21c2b7407184aa))) (q (q (w 0x8840ba80710a0e 0x15c415e864680e3 0x4e401981d10bae 0x1c42b4810d8a36) (w 0x432038c17504a6 0x21a086c25302ea 0x15bc0f9850702ea 0xe440ab831a824f)) (q (w 0x76415d85708257 0x5d4020851b0bae 0x10c0d241578086 0x9642758718841f) (w 0x175c1c88321068a 0x1042b8843103a2 0x146c0ba80330056 0x83a110c1570086))))) (q (q (q (q (w 0xd1412c810d008a 0x10c40e883910642 0xcc01580410ae2 0x5d427685510a56) (w 0x10c28d8127099e 0x1522086c22102ae 0x133c05280b70dfa 0x9a40384157824e)) (q (w 0x167a038c10d0ad2 0x1c4022820f80e6 0x146c09384cf02ea 0x29c04040718086) (w 0x12dc0f583ed0352 0xa9c15a86990786 0x3c36383210ae2 0xd341fc83490b5e))) (q (q (w 0xb6402d82ef02a6 0x1d0c38485f90452 0x146c09384cf02ea 0x16e1e482690086) (w 0x10c06a83d90b45 0x15c415a84368103 0x444019800f096e 0xc840d0816d02d6)) (q (w 0x1141298219062a 0x52406b84250102 0x1c42a4805b0ac6 0x10c28d817504d2) (w 0x202007c10d0ad2 0x2d4050405b808e 0x2540d581ad03aa 0x3240a380410b3a)))) (q (q (q (w 0xe9a038c04301aa 0x3741d181c303a6 0x344058872c8103 0xed4013808101be) (w 0x158a013c04301aa 0x146c09384cf00b6 0x12da02dc00f08fe 0x29405382290d46)) (q (w 0x5d42cf80a10a92 0xfac1de8127099e 0x20609384cf008e 0x2560938047099d) (w 0x254039c0730141 0x49c267817502ae 0x3c23f805b0086 0xcb433b40958a36))) (q (q (w 0x7ec2b884b703a2 0x133c0ba869902ba 0x114021851b024e 0x11fc02d8081012a) (w 0x4342b4851b001e 0x14ac02a81a4801f 0x133c0ba84ed0aa2 0x16e29d8043024e)) (q (w 0x6b40278053004d 0x7ec0fe807103aa 0x9e021802b07d6 0x7ea007c00f00b5) (w 0x8a420b405382b6 0x1c602a80c480b7 0x18f2040c04301c1 0xa3a04ac261051a)))))))) (q (q (q (q (q (q (q (w 0x2c6106827d0132 0x7ea05ac17307b9 0xaac01240d18742 0x2ae13280aa804b) (w 0x2d206bc0f302b9 0xe7c03340b5800a 0x61cf800080cf 0x46a079c04303f5)) (q (w 0xb14344410d872e 0x14e02380528223 0x166208dc2130b29 0x94a010c6df0042) (w 0x76c19341278472 0xabc3a881f8828f 0x236045808c82af 0xe601a80390c71))) (q (q (w 0x6641a580090691 0x1472004c1e1065e 0x143a0adc48f0372 0x5762628531016e) (w 0x5ae28281b10ad5 0x1264246812903d1 0x133402a853882db 0x12ac0f2851e82e7)) (q (w 0x8ac3b141998ba6 0x121c0dc84d08343 0x6a60f38022834b 0x10c01583eb03ed) (w 0x6b60f280848357 0x144405486a90955 0x75c25640a988aa 0x4c60a481308387)))) (q (q (q (w 0x1bda0edc25d0689 0x4cc17441e1800e 0xcd40954133826a 0xe4415980188257) (w 0x140428141e58672 0x7a602180d483cf 0x18ca0f5c2610d59 0x9e400e41f98572)) (q (w 0x7f61d98080803b 0x7cc35f40a38146 0x8a607b84688443 0x67c1a3424b81ea) (w 0x9360238016833f 0x11e23e80470999 0x18c2128c24d01a9 0xdc18e409f813e))) (q (q (w 0x62c1684037845a 0x8b601584428317 0x19220a6c1530299 0x17c08a827d012e) (w 0x3a04bc59900c2 0x8ea007c50703de 0x6bc007415381fe 0x956021802a801f)) (q (w 0x127c00781750475 0x37c03b80ae801f 0x1de070840f0166 0x1ab2059c13f0d61) (w 0x1d8408c40e184be 0x12841a7813f8d4a 0xb3420f82e682eb 0x95e1c0865f01c6))))) (q (q (q (q (w 0x179c18e80370391 0x128c15b83330722 0xbec0ba800f04ae 0x16e410482890932) (w 0x12841ce821f0d5a 0xa2435940378926 0x4641b2835d0b66 0x1d9424e82d704be)) (q (w 0x5d624c84a10926 0x10c417d83230685 0x126c1cb82578056 0xc2c24e425b8942) (w 0x124c12f823504b6 0x96e0ba84a30932 0x5d412d8705049d 0x5d616b849304be))) (q (q (w 0x38c20f844f0cb9 0x1284249825f073a 0x6340a7830084b7 0x10a41bc83850626) (w 0x38c141844308a6 0x33408681010056 0x128c1908367072e 0x124424487650616)) (q (w 0x53e24c82cf0942 0x8cc11a81930945 0x127408c825b06ce 0x5d400782cf029e) (w 0x124c12f84a10932 0x7cc1ee414f8936 0x1d1c341813700d6 0xb6c0c8874d0dae)))) (q (q (q (w 0x1664119820d069e 0x97c0a785b9043a 0x5c24341378926 0x122434180ef01d6) (w 0x11411984970922 0x53c2dc80d50b32 0x1922075c49304be 0x17341ac80ef011a)) (q (w 0x191424384a30b66 0x12742ca82cd012e 0x38c2ce842901d6 0x864106849b01aa) (w 0x16e42cc8045046a 0x3c249825f029e 0x1272046c043026e 0x97c04680ab006e))) (q (q (w 0x10c416e40378926 0x12841ce83210056 0x10cc21782ca811b 0x4a4036806701de) (w 0x128417d848d0d7e 0xb2c2f1842e80cf 0x1b41bf80ef0896 0x81a036c2fb073a)) (q (w 0x77c08c819f06da 0x12240e883910946 0xbec1ce84970922 0x9b41148486812f) (w 0x7ec07782cb03e6 0x6dc06a83f3012e 0xe74046806700da 0x102c01b80190942)))))) (q (q (q (q (q (w 0x4fc00740678932 0x19e24c80670942 0x19c24e826b0139 0x7bc043848c80cf) (w 0xb541e581550bf6 0xde2036c0ef065e 0xd9c1cb808d845a 0x1b400786a50946)) (q (w 0x1a4c17c84a10d06 0x19c135832f0696 0x3c1b3808c80db 0xab42518019072e) (w 0x1a4c17c806d056e 0x6b4007406d8942 0x8f425184850d02 0x23615382b70572))) (q (q (w 0xe9c13a83c50d0d 0x25e1b381510cde 0x43415481df07f9 0x1244244818d012e) (w 0xe74041843d092e 0x62a04bc305026a 0xaa4194866f079a 0x122404b8387070a)) (q (w 0x114c1b384970922 0xe74041843d0056 0x165204bc305026a 0x9cc1448351059a) (w 0xde404b84950c56 0xac0418443087a 0xc3c0078367019a 0x12841ce806705ca)))) (q (q (q (w 0x102204bc06d093a 0xe0404b86bd0512 0x722036c06d00ce 0xc641e5812b044e) (w 0x1a94199839105aa 0x19c046806d0946 0x6a400040678942 0x128c1b282b7071e)) (q (w 0xe3a036c0cd01a6 0x34c00083650352 0x10c0f786bf056e 0xd82046c4a103e2) (w 0x25e13c862d039a 0x13bc234824b0499 0x1244244814b090a 0x3540f88487092e))) (q (q (w 0x19c24d808d0946 0x1252046c043006e 0x34c1b2808d012e 0x10c35f806d001e) (w 0x1b625081ef03e2 0x61a046c2790b85 0xe1417c849d0642 0x3a04bc379039e)) (q (w 0x25c1b28367011a 0xed4156848f0942 0xac229844301aa 0x764033849b00da) (w 0x1682046c06d091e 0x11a204bc15704f2 0xce4277849d03b6 0x75c1c884850642))))) (q (q (q (q (w 0xac218813103a2 0x1b424780370936 0x25c05282ad00ce 0x236021808d0946) (w 0x38c10484050121 0xcf41ce825d0b2a 0x1afc0f9873c8123 0x3542ce84a10002)) (q (w 0x88424340978086 0x11a40e8804903ee 0x96413681950176 0x101404b80ef0596) (w 0x123c06a80e307e6 0x23424a821b00da 0xadc033849b006e 0x13bc23440498086))) (q (q (w 0x52401283d1090a 0xe5c033849b006e 0x123c012c1d90942 0x128c046849500da) (w 0x25e34180ef0092 0x121400781dd0109 0x25c15382b90032 0x234036848f0942)) (q (w 0xfa04bc0490946 0xe5c07180910852 0x39c24284ef08d2 0xe5c04b849d0646) (w 0x125410d80490946 0x1284036848f011a 0xfe01b80670936 0xe7403382570935)))) (q (q (q (w 0x1b601f84990942 0x19ec23484ef02bd 0x1afc1b287550306 0xac0a181190862) (w 0xdc03684a3056e 0xbec1ce806705ae 0xfc24c84a1093a 0x7440f682ca806f)) (q (w 0x128c15b838d0222 0xe7408c836506ce 0xdc00784a1093a 0xe1a01bc03f0932) (w 0x5dc18081d90506 0x10f41bc814706a6 0x20c080844308a6 0x128c1cb83670056))) (q (q (w 0x122400782cf08ce 0x1b625084990922 0x7641c283210615 0x114c01b826b072e) (w 0xfc24783970056 0x3bc012402b8942 0x1bcc24a80190d06 0xb5c251802b06ca)) (q (w 0xdc135848f00da 0x119c033849b007e 0x9601b826b007e 0xe5c0f786bf01a5) (w 0x12401284a10946 0x5c435f816c8057 0xd9c007818306be 0x128c1cb802b06ca))))))) (q (q (q (q (q (q (w 0xfc16b80250092 0x3a012c4a100ce 0x994129402b8d9e 0xfe0f0800e806f) (w 0x146423280f10081 0x15403940498086 0xcc28740678086 0x10c0cf406d8a7e)) (q (w 0x11b407a846880e7 0x3fc07b8486811b 0x584120408d811a 0x246021824502f6) (w 0x25e00d804b052d 0x3a055c279001d 0xd8400740bb86e6 0x35616a800e81a7))) (q (q (w 0x3a073c34f05b5 0xd6400740eb86b6 0x43602181f681e3 0xdea08cc34f0501) (w 0x9f4007412b8086 0x4de0c2800e826b 0x1122064c0430191 0x1884007413f869e)) (q (w 0x51e1a782d88287 0x3a0a5c65f001d 0x10c041414f8812 0x38e02180e28107) (w 0x37a072c04301c9 0x1a5c00740df8086 0x55e369800e82ab 0x3f20afc34f0539)))) (q (q (q (w 0x10c08040fd8086 0x47e021811e8203 0x1020b6c6dd001d 0x4b400740418086) (w 0x42e021810a825b 0x50209dc0430275 0x102c0074141869e 0x5de34e800e82eb)) (q (w 0x4420c1c34f0321 0x166c0074111869e 0x6600c800e830b 0x6220c3c597001d) (w 0x10c00b4189869e 0x4be021812e802f 0x35a0c5c0430449 0x10c22840d78086))) (q (q (w 0x64602181c6831b 0x3a029c04300a5 0x10c03440b18162 0x64e02181da80d3) (w 0x83a0c0c0430301 0x79400741958086 0x6a60218250833f 0x3a098c0430261)) (q (w 0x10c03b400f803a 0x10e02185ac803b 0x11da03bc6bf0475 0x1b8427c41ad89de) (w 0x6020e3c5170a2a 0x8c40c3417b82f6 0x11bc07f848c8393 0x12a407d848c839b))))) (q (q (q (q (w 0x3bc16541cf89de 0x7360e781cc83b7 0x38a0e7c223030d 0x75c09d41dd883e) (w 0x24604880a28277 0x55e0ab818502d9 0xab434f81cb0c59 0x55c01580ab0296)) (q (w 0x84c11182d6830b 0x61c0c280ab051e 0x26c06f84be8397 0x2940e5808b039a) (w 0x4aa045c0ab0542 0x15f40618311067e 0xfac1f784030846 0x141428486bf031a))) (q (q (w 0x85428182ef0692 0x1a7c10e822309fa 0x34c10483650462 0x1ec27c828f0952) (w 0x1354096807902aa 0xa8410c803d0116 0xb3405581cd030e 0x20a045c2ad030a)) (q (w 0x30426c412b887a 0x101407140bf817e 0x5560e881aa825b 0x4940f480970d95) (w 0x8040a48190812f 0x130a0c2c50d040a 0x101c038818783e2 0x8040ff8081030a)))) (q (q (q (w 0x9941a4418d8a42 0x72c17c82488397 0x91c190852d0362 0xc3c0c6822f084a) (w 0x72e06a8690831b 0x77e10182050c25 0x8040ff812d00e1 0x78610681ea825b)) (q (w 0x14820f2c18d0a4e 0x61c0f2c1e5025a 0x2409085fa830f 0x63429380d5065e) (w 0x4ac0ef4009830e 0x1432004c0090243 0x794261800903e2 0x4a40ee82ec8013))) (q (q (w 0x4ae292820503fe 0x7fc1f340098012 0x3d42484187840a 0x21c0f884c3031b) (w 0xd941c640878a5a 0x77610182050202 0x80c10283670201 0x14bc0aa81dc8203)) (q (w 0x40629681b10202 0x96423981030ebd 0x96438984728207 0x130c06280c30096) (w 0x64071812d080a 0x40a071c20103fe 0x30c29784c30096 0x101c0918071018a)))))) (q (q (q (q (q (w 0x14940c38421083e 0x7fc071815701aa 0x2429481970402 0x48404381850a4e) (w 0x82004c0870a1a 0x14840cb812b01aa 0x61429381010012 0x7cc2614009810e)) (q (w 0x12e02285988043 0x14b424881b90475 0x13ec0c6802080e3 0x8ea004c0710012) (w 0x264018402181ee 0x1c606a864c8063 0x922043c2d702ad 0x14142b5849d0366))) (q (q (w 0x164c11b87088187 0x1e4015803f05ae 0x50201fc07d00f6 0x240d4407982d6) (w 0xe004800280f7 0xeaa03ec0090751 0x2436240c58012 0x5e004801681ab)) (q (w 0x282004c009004d 0x3640544027877a 0x2840e080f28153 0x3ce115814281c7) (w 0x7cc00586c9042d 0x3cc05e81ef0156 0x25610680948017 0x92c0d081990081)))) (q (q (q (w 0x17c0f483d90b4a 0xda079c3c9008a 0x7bc07980f78456 0x16c04a814681e7) (w 0x1332005c00b01e6 0x256060805b8272 0x294029813908f9 0x4e40244053812a)) (q (w 0x8c0cc80c10016 0x7cc01140958182 0x16e0cc805a81e7 0x146425a80d708f9) (w 0x15c02f805b0272 0x664079800b008a 0x7bc0d080950dca 0x8ac15982a28017))) (q (q (w 0x74402940578016 0x49c13082630dfe 0x7cc11580230c52 0x15c01a80bd0016) (w 0x8ac01c824e8017 0x8ac15282890dca 0x8ac093831c8073 0xee01c80350076)) (q (w 0x14e01c803501ed 0xe4063803b010d 0xacc1c840578016 0x714285832103a2) (w 0x16fc02e84f90e06 0x2f405281e70a06 0x8bc21281e9076a 0xec0058039018e))))) (w 0xb7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139531660124422176),(1,1805962143481282566),(4,30226060341671992343396383),(5,120410416275595),(6,139103993192618),(7,120406120915058),(8,10470162465),(10,6125540270296067348021251699720226),(11,15975330746489054158862),(12,14832844914),(13,1035927979517337616),(14,409868250168680467),(16,3758350353),(17,10604478497),(18,24),(19,1860004240370647054),(20,175929980878873),(21,124259512238194),(24,1040451924338860179),(25,8389091360),(27,132505044336782),(28,120410416038027),(29,129207314800779),(31,8486488647446805201010),(32,491552),(33,270248416054083610),(35,1080950781652107279),(36,1080966175754780784),(37,15503843343),(41,132505849684107),(43,1035948324711129202),(45,8486488676033570431030),(51,43432857034778),(52,4026990624),(54,1135020368277913632),(55,127008425771215),(56,1139539913844940914),(57,7584153680),(59,1490976),(60,1135039059707453552),(61,450378656582459409),(62,1823976541990764550),(64,428),(65,420),(66,563016481593065532),(69,120408737988662),(70,10604380193),(72,4243016879569862082582),(75,1035941176207867946),(78,132506923614416),(79,115462613950599),(80,1288047087694594062),(81,17044175241230),(84,981886983817388059),(85,14698569842),(86,1558296054712582170),(87,1558295504352788506),(88,1040445325658185842),(89,127006882013353),(90,936862535235387531),(93,139104664068210),(95,8080511661237051899962),(97,131953610063976),(98,1841990940500246534),(100,17594266599438),(101,981886983952629915),(102,68727597850680),(104,175929444237344),(105,134154512908402),(106,31133529438102815655477258),(111,17594266632214),(112,15772278982),(113,96725208690652785714389006),(114,32438948806682),(115,15705333875),(116,16980467931),(117,124808731189362),(120,134705409843314),(126,517972787932479526),(133,43432857034774),(134,21475328056),(135,91819019944070),(136,16980254835),(137,98416089710726),(138,124804368777350),(139,14905419600110310195234),(140,119860928594035),(141,131956899332231),(142,1515693),(143,32989308665882),(146,344102),(151,11142887389289694806030),(152,58827899101210),(153,1612345298024603689),(154,14161174642),(155,100617327632498),(156,7583793184),(157,517946396431851546),(158,14765252753),(159,1062974317032202355),(163,15436898419),(165,138553633423474),(166,72846451538355836916424842),(167,1135036314217496690),(169,3758301201),(171,1017933924792713330),(172,1058470170803519626),(173,12482723897),(174,8043708259925788049435),(175,121510196109427),(177,139100838690973),(182,14698102898),(185,1080977170870697999),(186,15772377202),(187,1017933924591100018),(188,139104060407869),(189,517972784979566618),(192,58827831918618),(193,119856365101171),(196,16980516979),(197,1441184320109928477),(199,1288047087694594065),(200,58830449360938),(201,1657386792527716369),(202,409860003831472142),(204,138550948626493),(207,139104395690098),(210,10603667486),(213,491576),(214,119857304256528),(221,14698545312),(225,927827290380279867),(227,886435798775119776134854410298),(228,120960977608818),(229,1085496718316396658),(230,12214255649),(231,129207382007922),(237,14765654049),(240,132506923622607),(241,1657454963121332327),(244,432),(252,13959946397),(254,287),(261,1837511533753065478),(264,1040455772629557383),(285,458784),(287,8855419042361449373723),(292,8121024568),(298,413),(311,139104395591825),(315,1801502528748806162),(322,921139219441970303187357696050),(363,15705358563),(366,1657391190910009447),(389,132506990723280),(405,307042076882518938999410982946),(427,132505916383377),(470,15089887040847405711394),(473,3514655),(478,3383583),(479,3948013091777675517969),(483,166033168457770),(492,3547439),(495,3547447),(505,3547457),(511,1058460275534078091),(519,3514715),(520,702641815480746012),(522,80273610948728),(526,3449191),(539,139104060407989),(542,3449203),(563,139104396034256),(620,837749804301860922),(631,1286289),(635,1134987379708313724),(700,129206508986510),(708,114363102011527),(710,1135033558256984169),(716,15503843470),(719,10551947470165694996494),(720,139102919475354),(729,16980541676),(770,128655343681579),(773,10551947481162623221791),(778,139102919475402),(785,1657393389933256784),(786,127007486197902),(790,14698561690),(791,851282596235452572),(804,127007687565462),(805,7674777888648898789520),(817,9335137995815588069520),(830,132506923581659),(831,127007687368839),(833,16175038624),(844,175930249535520),(847,15906595026),(855,132506587889867),(858,4612231017208245321760),(859,16980246688),(863,1491001),(874,14698143891),(875,127008761307302),(886,113260302041103),(888,12765628834750780792858),(901,139103993299132),(902,13959954589),(903,120407261946010),(904,15772295338),(906,1053968764226060393),(915,132506923524266),(923,8634098644228005576842),(925,927843788423381007),(930,9298140900131283918875),(931,1085494517749637296),(932,124806851911818),(939,175929444204576),(946,139104396034255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2533017,get4 s2533017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2533017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x31417e820b01f9 0x145426b81c70252 0x126c02ec17b0a32 0x4c02d8093011e) (w 0x37c1d9841d0142 0x90c02b80810106 0xec02980a5005a 0x16e0058039018e)) (q (w 0x132c260817b02ad 0x68a02fc2d7097e 0x144094805d02fa 0x24405185150a2e) (w 0x20c20e81e907be 0x14406d812e80a3 0x73402b81e907b2 0xec029805f00b6))) (q (q (w 0x294005802d0486 0x189401c80c1018e 0x2e1158039006a 0x19fa016c0ab0541) (w 0x37a01ac2d701d6 0x12aa01cc11f0336 0x12ea01dc47101f2 0x1202028c48301f2)) (q (w 0x12ca029c4b901f2 0x73a02bc47b01f2 0x3c00c405b856a 0x464147400f80ca) (w 0x444066805080bb 0x4f416586bf00a6 0x3b40af80b9004a 0x3fc240405181de)))) (q (q (q (w 0x9417c86bf0492 0x14402c801f05ea 0x26c109805d051e 0x120a028c1f3000e) (w 0x3fc0d5847103b2 0x46c11c80f10b66 0x13bc341870d0d7e 0x1c06780ef004a)) (q (w 0x640f9800503e2 0x144109828f0156 0x1cc06140538136 0x1a0c16582f904b2) (w 0x7c030800f05ea 0x14c07681f300b2 0x26c00280ef00a2 0xab40c1400f8426))) (q (q (w 0x51438882ca803f 0x7a41ec801f02ca 0x4ba00fc04501de 0xf640f8804503e6) (w 0x7e007801f03d2 0x1cc2c686230e29 0x1a0c12c811100f2 0x10c407782b903f2)) (q (w 0x6ec067405184aa 0x1c00284ef04da 0x15c0bd803a800f 0x734012800700a2) (w 0x3b405281f103e6 0x3c077809b003e 0x4411881f88077 0x51c002803b02b2))))) (q (q (q (q (w 0x7c400381f1001e 0x26c077801f01da 0x7c400380ec800b 0x1e04d80ef00b2) (w 0x4340ce81bd08e1 0x7e0b080ff035e 0x7c0b380ff0035 0x9541f581cd012e)) (q (w 0x7cc0f483df07b2 0x97c01281f1001e 0x641654007800e 0x3bc00380050037) (w 0x5d416b814a803f 0x1c35b801f0156 0x16077800f000a 0x1e01184ef0119))) (q (q (w 0x4f40084005800a 0x3ec012400f855a 0x18b406080b90822 0x73200fc6d5000a) (w 0x7cc05f84110276 0x1405280c10172 0x1600f80ab0daa 0x3bc002870f001d)) (q (w 0x58c2414005800e 0x43423881d103b2 0x4412a83eb01fe 0x7cc07780250d7e) (w 0x46077801a801f 0x3ec25c80850975 0x76c15382b90332 0x9400880ef0d6e)))) (q (q (q (w 0x1c007800504da 0x140f88006800b 0x1e00b81e8800b 0x5a2007c1d90d69) (w 0x5a008c109020e 0x2041d9859f0a26 0x7a41ec80550022 0x15400b4011800a)) (q (w 0x7a426b8513002f 0x7e0ad80cc8037 0x18ba011c0b700cd 0xce4277826f086e) (w 0x1a0c0cf82c90cc6 0xe00182768077 0x3d424a40518506 0x150426f801680a7))) (q (q (w 0x46008805303d2 0x192a00bc04b0329 0x1b5c106874700d6 0x1b2029c2650b32) (w 0x6240f080118022 0x14c037868280af 0x15c073805384ca 0x15e0c480d90022)) (q (w 0xee02b80190075 0x4202cc0330a7d 0xd40d340118076 0x5bc0318749023a) (w 0x2d439b80b300d6 0x166402986830e8e 0x2c410681cb04ca 0x15c00880d90032)))))) (q (q (q (q (q (w 0xd606c81f48023 0x58a008c0050022 0x374003403b820a 0x15e033810b00a7) (w 0x17628984d70a1e 0x3441f583bd0c15 0x70c27786ec80bf 0x7a40ca83f301a2)) (q (w 0x174011853901b2 0x64c0d640238022 0x153415d83910642 0x19c0e881d90152) (w 0xfcc2a3851101a2 0x14c412a843103d2 0x322011c0110046 0x135c28980530096))) (q (q (w 0x14c02580a080a7 0x11c2025c0810766 0x12c011405380f6 0x12c00b80228097) (w 0x11dc0dc8152802f 0x1534257803b092a 0x3440e881d903ae 0x151c2a581e907e6)) (q (w 0x46008804b002e 0x4200bc20d01c1 0x52400a4011800a 0x8e02a8058802b) (w 0x53a01dc0710021 0xee008803b0156 0x19f4393813f0299 0xab4151832f04d6)))) (q (q (q (w 0xfac02a80268097 0x15cc05281d901a2 0x15ac15680e90546 0x14f428e82230096) (w 0x21428f40278022 0xa9c15882af0332 0xa8c05280668097 0x42025c50f0096)) (q (w 0x19c29f4055855a 0x3a401281b9001e 0x12c02a82a3014a 0x441118011004e) (w 0x3e00280170076 0x2c36b8031021d 0x4407380178422 0x5c3a48648804f))) (q (q (w 0x62a00bc00b0156 0xfac05381d70072 0x2940b6403184aa 0xfac01480248077) (w 0x15c29e402984aa 0x92025c55309e2 0x12c15780010372 0x8c07140258022)) (q (w 0xecc1ec805d004a 0x95404081e907d6 0x3c0134025800a 0x440128017004a) (w 0x138c00a400f806a 0x492008c5570a9e 0x6242b9401581aa 0x12e415d870a802f))))) (q (q (q (q (w 0x4e428e81d103ae 0x4c017807c804b 0x6f406f80a10322 0x10fc142817f037e) (w 0x74c0ea83ad022e 0x20c21e80810766 0x13c42a981330082 0x8ec1678083083a)) (q (w 0x5c2b580250aca 0x3c2ae851d0ae6 0xb740a8832a802f 0x5a012c1b5036e) (w 0xcc28e40178052 0x9c00f8016804f 0x5e00b8033002e 0x200fc21f04a5))) (q (q (w 0x615d851d02b6 0x9e0e881e30721 0x63a280010151 0x1504277807b08ed) (w 0x2a400080b709be 0x5c05585a08003 0xa2017c51f0053 0xac40164029814a)) (q (w 0xbc05380290976 0x600b8001014a 0x740568051015d 0x11c413482530432) (w 0x3640c7873b009a 0x4c022840f09ae 0x37c04083b30142 0x10415b80268053)))) (q (q (q (w 0x954218851f0a2a 0x147428880290a32 0xa60078001002e 0x1fc06980bb0111) (w 0x105409b81350132 0x13bc2c483ff0196 0x36403d848104ce 0xb602584f10aa6)) (q (w 0x12040eb81050971 0x97c1df80430d6e 0x12c01685650c0a 0x66c010402d8a96) (w 0x15e40a2848101ca 0x18141e3400d801a 0x114004853d001a 0x7a406f819507b2))) (q (q (w 0x15cc2a5802d0a12 0x3c2a984f10aba 0x260148001002e 0x36196826b0615) (w 0x74c0ea80750029 0x5240988181009a 0x14d429b85330142 0x20406f80670766)) (q (w 0x3c3b2800d002b 0x14cc26d8024801b 0x19c06887570a6a 0x10c41f580d902e6) (w 0x7f4050802184aa 0x340078015061e 0x5600080290012 0x7e022825f003d))))))) (q (q (q (q (q (w 0x9602484ef008d 0x74c0ea80270021 0x9415b81390476 0x9542188197003e) (w 0xecc05081e907b2 0x3400780d90102 0x5400080290012 0x6e4251400d80ee)) (q (w 0x2600680090476 0x1362006c0d90e75 0x2c055803f013e 0x284022800d0023) (w 0x3c01780810766 0x3600b80090002 0x5615981c908cd 0x2ac04f81130055))) (q (q (w 0x12a012c1770016 0xecc050830f0042 0x5e408f40218102 0xb5c015869f02e2) (w 0x8605582b30042 0x8404f81150049 0x5b401f8615007a 0xecc05080450156)) (q (w 0x13da00ac0150102 0x2ac0b6809f007e 0x28402280230016 0x3400a80810766) (w 0x240008017001e 0xb5c11186148003 0x5c00480ab02ae 0xb5a005c00f0002)))) (q (q (q (w 0xc425d815700b6 0x4005851f0a16 0x60048017001e 0x6434182c90139) (w 0x2402f856a8013 0x152c00081d9001e 0x1a62004c0170a3a 0x282005c3bd07d6)) (q (w 0x14f4005800d803e 0x14742a580b70012 0xd5c02940098002 0x1252005c4d70a26) (w 0x76405b80690372 0x7c00340158036 0x540ae851309ae 0x19c003c03301b2))) (q (q (w 0x3200ac0010012 0x1c28780810766 0x2400080150066 0x2619182dc800f) (w 0x2a415c800b047e 0x10c428b85150a3a 0xaa4001400b84aa 0x86c378801d015e)) (q (w 0x284009840f009e 0xe06f80810766 0x1462006c6af006d 0x143c12f800d0012) (w 0x2c05080450006 0x95404084310766 0x147428a85110a2e 0x1c000800f09ae))))) (q (q (w 0xe0008033002e 0x1cea003c0170076 0x284022816d0022 0x5c04083b3000e) (w 0xcc00780d90006 0x1c06f40098002 0x1c047848e800f 0xe2003c00909f2)) (q (w 0x764034808b0076 0x40018009000e 0x1da000c005002e 0x69411d4003800a) (w 0x1400181f30002 0x303de 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h95 h96 h97 h102 h107 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2533017 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u34 (R u1 Z1666 1) 34),Z3651,(R u1 Z8 1)⟩,⟨Z459,(R (R Z2115 u97 97) u106 106),(R Z3916 u124 124),Z459⟩,⟨(R u112 Z807 112),Z2655,Z4044,(R u112 Z807 112)⟩,⟨Z1265,Z3177,Z1265,Z1265⟩⟩,⟨⟨(R u65 Z127 65),(R u102 Z1882 102),Z3791,(R u65 Z127 65)⟩,⟨(R Z588 u44 44),(R (R Z2325 u111 111) u125 125),(R (R Z3938 u76 76) u124 124),(R Z588 u44 44)⟩,⟨(R u82 Z910 82),Z2753,Z4079,(R u82 Z910 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u32 Z3273 32) 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z249,(R u102 Z1955 102),Z3854,Z249⟩,⟨Z659,(R u63 Z2398 63),Z3965,Z659⟩,⟨(R u82 Z1010 82),(R Z2880 u55 55),Z4125,(R u82 Z1010 82)⟩,⟨Z1455,Z3465,Z1455,Z1455⟩⟩,⟨⟨Z344,(R u102 Z2040 102),Z3883,Z344⟩,⟨(R Z748 u31 31),(R u34 (R u18 Z2560 18) 34),Z3998,(R Z748 u31 31)⟩,⟨(R u23 Z1141 23),(R (R Z2961 u123 123) u125 125),Z4158,(R u23 Z1141 23)⟩,⟨(R u32 Z1514 32),Z3589,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1746,Z3703,(R u65 Z26 65)⟩,⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R u108 (R u107 Z2198 107) 108),(R Z3920 u76 76),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2680,(R Z4048 u124 124),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1286,(R Z3201 u61 61),Z1286,Z1286⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1892,Z3806,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z622,Z2335,Z3944,Z622⟩,⟨(R u23 Z935 23),Z2768,Z4095,(R u23 Z935 23)⟩,⟨Z1394,Z3325,Z1394,Z1394⟩⟩,⟨⟨Z309,(R Z1979 u55 55),Z3861,Z309⟩,⟨Z665,(R u112 (R u108 Z2479 108) 112),Z3975,Z665⟩,⟨(R u23 Z1038 23),(R (R Z2906 u119 119) u128 128),Z4130,(R u23 Z1038 23)⟩,⟨(R u95 Z1475 95),Z3495,(R u95 Z1475 95),(R u95 Z1475 95)⟩⟩,⟨⟨(R Z351 u87 87),Z2047,(R Z3895 u76 76),(R Z351 u87 87)⟩,⟨(R u95 Z753 95),(R (R Z2616 u55 55) u59 59),Z4008,(R u95 Z753 95)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2968,Z4162,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R Z1547 u96 96),Z3613,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1791,Z3756,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z520,Z2278,(R Z3926 u76 76),Z520⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2721 u55 55) u61 61),Z4055,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1323 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u102 (R u98 Z1932 98) 102),Z3826,(R u1 Z211 1)⟩,⟨Z630,(R u112 Z2359 112),Z3955,Z630⟩,⟨(R Z964 u87 87),Z2783,Z4104,(R Z964 u87 87)⟩,⟨(R u32 Z1401 32),Z3335,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨(R u23 Z317 23),(R Z2006 u111 111),Z3868,(R u23 Z317 23)⟩,⟨Z694,Z2511,(R Z3979 u124 124),Z694⟩,⟨(R u18 Z1094 18),(R (R Z2933 u59 59) u61 61),Z4147,(R u18 Z1094 18)⟩,⟨Z1500,Z3536,Z1500,Z1500⟩⟩,⟨⟨Z406,(R u112 Z2057 112),Z3902,Z406⟩,⟨Z778,(R (R Z2641 u119 119) u123 123),(R Z4013 u124 124),Z778⟩,⟨Z1235,Z2991,Z4166,Z1235⟩,⟨(R u127 (R u95 Z1595 95) 127),Z3617,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1852,Z3774,(R u1 Z104 1)⟩,⟨(R u107 Z554 107),(R Z2300 u61 61),(R Z3934 u76 76),(R u107 Z554 107)⟩,⟨(R u82 Z902 82),(R (R Z2747 u119 119) u125 125),Z4061,(R u82 Z902 82)⟩,⟨Z1343,(R u63 Z3266 63),Z1343,Z1343⟩⟩,⟨⟨(R u65 Z233 65),(R u102 (R u98 Z1943 98) 102),Z3832,(R u65 Z233 65)⟩,⟨Z648,(R u112 (R u102 Z2370 102) 112),(R Z3959 u124 124),Z648⟩,⟨(R u82 Z1000 82),(R u102 Z2793 102),Z4110,(R u82 Z1000 82)⟩,⟨(R u32 Z1413 32),Z3434,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z331,Z2011,Z3876,Z331⟩,⟨Z724,(R (R Z2538 u97 97) u114 114),Z3986,Z724⟩,⟨(R u82 Z1109 82),Z2946,Z4154,(R u82 Z1109 82)⟩,⟨(R u32 Z1504 32),Z3543,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u107 Z2102 107),Z3912,(R u65 Z443 65)⟩,⟨Z788,Z2647,Z4034,Z788⟩,⟨Z1247,(R (R Z3092 u44 44) u59 59),Z1247,Z1247⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3633,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1668 1) 34),Z3680,(R (R u1 Z18 1) u2 2)⟩,⟨Z460,(R u34 Z2122 34),Z3917,Z460⟩,⟨(R u112 Z812 112),Z2656,Z4045,(R u112 Z812 112)⟩,⟨Z1274,(R Z3198 u61 61),Z1274,Z1274⟩⟩,⟨⟨Z139,(R u102 Z1886 102),Z3801,Z139⟩,⟨(R Z590 u44 44),(R (R Z2326 u111 111) u125 125),(R Z3939 u76 76),(R Z590 u44 44)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2755,Z4083,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3317,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z261,Z1958,Z3858,Z261⟩,⟨Z660,(R u63 Z2402 63),Z3967,Z660⟩,⟨(R u82 Z1011 82),(R (R Z2881 u24 24) u55 55),Z4127,(R u82 Z1011 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3467,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z347 u87 87),(R u102 Z2041 102),Z3884,(R Z347 u87 87)⟩,⟨(R Z749 u31 31),(R u34 (R u18 Z2561 18) 34),Z4005,(R Z749 u31 31)⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R Z2964 u123 123) u125 125),Z4159,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩,⟨(R u32 Z1515 32),Z3591,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1768 u43 43),Z3733,(R u65 Z28 65)⟩,⟨Z512,(R u108 (R u107 Z2200 107) 108),(R Z3921 u76 76),Z512⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2697 u100 100) u114 114) u124 124),Z4049,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1290 18),(R (R Z3224 u125 125) u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z1893,Z3809,(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z625,Z2339,Z3945,Z625⟩,⟨(R u23 Z936 23),(R Z2778 u38 38),Z4097,(R u23 Z936 23)⟩,⟨(R u32 Z1395 32),Z3327,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1982 u55 55),Z3862,(R u23 Z310 23)⟩,⟨Z667,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3976,Z667⟩,⟨(R u23 Z1039 23),(R (R Z2909 u119 119) u128 128),(R Z4131 u124 124),(R u23 Z1039 23)⟩,⟨Z1479,Z3496,Z1479,Z1479⟩⟩,⟨⟨Z387,(R u112 (R u102 Z2051 102) 112),Z3896,Z387⟩,⟨(R u95 Z758 95),(R (R Z2619 u55 55) u59 59),Z4010,(R u95 Z758 95)⟩,⟨Z1224,Z2969,(R Z4163 u124 124),Z1224⟩,⟨(R Z1549 u96 96),Z3614,(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u107 Z1792 107),Z3763,(R u1 Z99 1)⟩,⟨Z524,Z2291,(R Z3928 u76 76),Z524⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2722 u55 55) u61 61),Z4057,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3235 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u102 (R u98 Z1936 98) 102),Z3828,(R u65 Z221 65)⟩,⟨Z631,(R u102 Z2363 102),Z3956,Z631⟩,⟨(R u18 Z972 18),(R u102 Z2787 102),Z4106,(R u18 Z972 18)⟩,⟨Z1404,Z3337,Z1404,Z1404⟩⟩,⟨⟨Z318,(R (R Z2008 u111 111) u119 119),Z3873,Z318⟩,⟨Z695,Z2512,Z3980,Z695⟩,⟨(R Z1100 u24 24),(R (R Z2934 u59 59) u61 61),(R Z4149 u124 124),(R Z1100 u24 24)⟩,⟨(R u32 Z1501 32),Z3538,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u1 Z417 1),Z2064,Z3904,(R u1 Z417 1)⟩,⟨(R u32 Z780 32),(R (R Z2642 u119 119) u123 123),(R Z4014 u124 124),(R u32 Z780 32)⟩,⟨Z1236,Z2998,(R Z4167 u124 124),Z1236⟩,⟨(R u127 (R u95 Z1598 95) 127),Z3619,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1866,Z3784,(R u65 Z118 65)⟩,⟨(R u107 Z556 107),(R Z2302 u61 61),(R Z3935 u76 76),(R u107 Z556 107)⟩,⟨(R u82 Z903 82),(R (R Z2748 u119 119) u125 125),Z4062,(R u82 Z903 82)⟩,⟨Z1344,(R u63 (R u32 Z3268 32) 63),Z1344,Z1344⟩⟩,⟨⟨(R u65 Z237 65),(R u102 (R u98 Z1944 98) 102),Z3833,(R u65 Z237 65)⟩,⟨Z651,(R u112 Z2371 112),Z3960,Z651⟩,⟨(R u82 Z1007 82),Z2794,Z4111,(R u82 Z1007 82)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z3452,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨Z333,Z2017,Z3880,Z333⟩,⟨Z729,(R (R Z2539 u97 97) u114 114),Z3993,Z729⟩,⟨(R u82 Z1113 82),Z2958,Z4155,(R u82 Z1113 82)⟩,⟨Z1509,Z3572,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z449 65),(R u107 Z2103 107),Z3913,(R u65 Z449 65)⟩,⟨(R u32 Z789 32),Z2652,Z4036,(R u32 Z789 32)⟩,⟨Z1248,(R Z3093 u59 59),Z1248,Z1248⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z3639,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1669 1) 34),Z3684,(R u65 Z24 65)⟩,⟨Z471,(R u34 Z2125 34),(R Z3918 u76 76),Z471⟩,⟨(R u112 Z818 112),Z2664,Z4046,(R u112 Z818 112)⟩,⟨Z1277,(R Z3199 u61 61),Z1277,Z1277⟩⟩,⟨⟨Z146,(R u102 Z1887 102),Z3803,Z146⟩,⟨Z618,(R (R Z2328 u111 111) u125 125),Z3940,Z618⟩,⟨Z917,Z2757,Z4091,Z917⟩,⟨(R u95 Z1379 95),Z3318,(R u95 Z1379 95),(R u95 Z1379 95)⟩⟩,⟨⟨Z300,Z1959,Z3859,Z300⟩,⟨Z663,(R u112 (R u108 Z2472 108) 112),Z3969,Z663⟩,⟨Z1023,(R (R Z2883 u24 24) u55 55),Z4128,Z1023⟩,⟨(R (R Z1471 u31 31) u61 61),Z3488,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z349 u87 87),(R u112 Z2045 112),Z3885,(R Z349 u87 87)⟩,⟨(R Z750 u31 31),Z2594,Z4006,(R Z750 u31 31)⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2965,(R Z4160 u124 124),(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩,⟨(R u32 Z1516 32),Z3595,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z1789 107),Z3735,(R u65 Z29 65)⟩,⟨Z515,(R u108 (R u107 Z2205 107) 108),(R Z3923 u76 76),Z515⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2699 u100 100) u114 114) u124 124),Z4051,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1299 18),(R (R Z3225 u125 125) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z194,Z1894,Z3813,Z194⟩,⟨Z627,(R u112 (R u102 Z2357 102) 112),Z3949,Z627⟩,⟨Z941,Z2781,(R Z4099 u124 124),Z941⟩,⟨(R u32 Z1399 32),Z3328,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1984 u55 55),Z3864,(R u23 Z314 23)⟩,⟨Z668,Z2488,Z3977,Z668⟩,⟨(R Z1070 u87 87),(R (R Z2910 u119 119) u128 128),Z4132,(R Z1070 u87 87)⟩,⟨(R u95 Z1485 95),Z3498,(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩,⟨⟨Z401,(R u112 (R u102 Z2052 102) 112),Z3897,Z401⟩,⟨(R Z772 u111 111),(R (R Z2620 u55 55) u59 59),Z4011,(R Z772 u111 111)⟩,⟨Z1227,Z2977,Z4164,Z1227⟩,⟨(R Z1550 u96 96),Z3615,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1795 u97 97) u100 100),Z3765,(R u1 Z100 1)⟩,⟨Z529,(R Z2297 u61 61),(R Z3930 u76 76),Z529⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2724 u55 55) u61 61),Z4059,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1337,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z231 65),(R u102 (R u98 Z1937 98) 102),Z3829,(R u65 Z231 65)⟩,⟨Z632,(R u102 Z2364 102),Z3957,Z632⟩,⟨(R u18 Z985 18),Z2788,Z4108,(R u18 Z985 18)⟩,⟨(R u32 Z1407 32),Z3339,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z2009 u111 111) u119 119),Z3874,(R u23 Z320 23)⟩,⟨Z700,Z2525,Z3984,Z700⟩,⟨(R u82 Z1103 82),(R (R Z2935 u59 59) u61 61),Z4151,(R u82 Z1103 82)⟩,⟨(R u32 Z1502 32),Z3539,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨(R u1 Z420 1),Z2070,Z3906,(R u1 Z420 1)⟩,⟨(R u32 Z783 32),(R (R Z2645 u119 119) u123 123),Z4015,(R u32 Z783 32)⟩,⟨Z1239,(R (R (R Z3015 u106 106) u114 114) u124 124),Z1239,Z1239⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z3620,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u102 Z1880 102),Z3787,(R u65 Z125 65)⟩,⟨(R u107 Z557 107),Z2309,(R Z3936 u76 76),(R u107 Z557 107)⟩,⟨(R u82 Z906 82),(R (R Z2750 u119 119) u125 125),(R Z4063 u124 124),(R u82 Z906 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z3269 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u102 (R u98 Z1948 98) 102),Z3837,(R u65 Z238 65)⟩,⟨Z653,(R u102 Z2375 102),Z3962,Z653⟩,⟨(R u82 Z1008 82),Z2859,(R Z4112 u124 124),(R u82 Z1008 82)⟩,⟨Z1452,Z3460,Z1452,Z1452⟩⟩,⟨⟨Z335,Z2021,Z3881,Z335⟩,⟨Z735,(R u34 (R u18 Z2551 18) 34),Z3994,Z735⟩,⟨(R u82 Z1115 82),(R (R Z2959 u123 123) u125 125),(R Z4156 u124 124),(R u82 Z1115 82)⟩,⟨Z1510,Z3575,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z450 65),(R u107 Z2106 107),Z3914,(R u65 Z450 65)⟩,⟨(R u32 Z791 32),Z2653,Z4038,(R u32 Z791 32)⟩,⟨Z1251,(R (R Z3094 u44 44) u59 59),Z1251,Z1251⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z3641,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z3686,(R u65 Z25 65)⟩,⟨Z472,(R u34 Z2134 34),(R Z3919 u76 76),Z472⟩,⟨(R u18 (R u1 Z833 1) 18),Z2665,Z4047,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1282,(R Z3200 u61 61),Z1282,Z1282⟩⟩,⟨⟨Z159,(R u102 Z1888 102),Z3805,Z159⟩,⟨Z621,Z2329,Z3942,Z621⟩,⟨(R u23 Z924 23),Z2762,Z4093,(R u23 Z924 23)⟩,⟨(R Z1391 u123 123),Z3323,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u23 Z308 23),Z1969,Z3860,(R u23 Z308 23)⟩,⟨Z664,(R u112 (R u108 Z2474 108) 112),Z3971,Z664⟩,⟨(R u23 Z1027 23),(R (R Z2884 u24 24) u55 55),Z4129,(R u23 Z1027 23)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3491,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R Z350 u87 87),(R u112 Z2046 112),Z3886,(R Z350 u87 87)⟩,⟨Z752,(R (R Z2615 u55 55) u59 59),Z4007,Z752⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2966,Z4161,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩,⟨Z1536,Z3596,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z1790 107),Z3739,(R u65 Z31 65)⟩,⟨Z518,(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3924 u76 76),Z518⟩,⟨(R u82 (R u65 Z859 65) 82),Z2700,Z4053,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1319 82),(R (R Z3226 u125 125) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1898,Z3823,(R u1 Z207 1)⟩,⟨Z628,(R u112 Z2358 112),Z3951,Z628⟩,⟨Z963,(R u102 Z2782 102),Z4101,Z963⟩,⟨(R u32 Z1400 32),Z3333,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z315,(R (R Z2005 u111 111) u119 119),Z3866,Z315⟩,⟨Z669,Z2499,Z3978,Z669⟩,⟨(R u18 Z1081 18),Z2912,Z4141,(R u18 Z1081 18)⟩,⟨(R u95 Z1487 95),Z3528,(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨Z403,(R u102 Z2053 102),Z3901,Z403⟩,⟨Z777,Z2623,Z4012,Z777⟩,⟨(R (R Z1229 u87 87) u96 96),Z2978,(R Z4165 u124 124),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z3616,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1800 34),Z3773,(R u1 Z102 1)⟩,⟨(R u107 Z551 107),(R Z2299 u61 61),(R Z3932 u76 76),(R u107 Z551 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2726 u55 55) u61 61),Z4060,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1341,(R u63 Z3265 63),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R u102 (R u98 Z1942 98) 102),Z3830,(R u65 Z232 65)⟩,⟨Z634,(R u112 (R u102 Z2369 102) 112),Z3958,Z634⟩,⟨(R u82 Z997 82),(R u102 Z2789 102),Z4109,(R u82 Z997 82)⟩,⟨(R u32 Z1412 32),Z3341,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z330,(R (R Z2010 u111 111) u119 119),Z3875,Z330⟩,⟨Z721,(R (R Z2537 u97 97) u114 114),Z3985,Z721⟩,⟨(R u82 Z1107 82),(R (R Z2938 u59 59) u61 61),Z4153,(R u82 Z1107 82)⟩,⟨(R u32 Z1503 32),Z3540,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2088 u43 43),Z3908,(R u1 Z421 1)⟩,⟨(R u32 Z785 32),(R (R Z2646 u119 119) u123 123),Z4016,(R u32 Z785 32)⟩,⟨Z1242,(R (R (R Z3017 u106 106) u114 114) u124 124),Z1242,Z1242⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z3632,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u102 Z1881 102),Z3789,(R u65 Z126 65)⟩,⟨(R u107 Z558 107),(R (R Z2323 u111 111) u125 125),(R Z3937 u76 76),(R u107 Z558 107)⟩,⟨(R u82 Z907 82),(R (R Z2752 u119 119) u125 125),Z4064,(R u82 Z907 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u32 Z3271 32) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u102 (R u98 Z1949 98) 102),Z3849,(R u65 Z239 65)⟩,⟨Z657,(R u63 Z2396 63),Z3964,Z657⟩,⟨(R u82 Z1009 82),Z2871,Z4113,(R u82 Z1009 82)⟩,⟨Z1453,Z3464,Z1453,Z1453⟩⟩,⟨⟨Z341,(R u112 (R u102 Z2039 102) 112),Z3882,Z341⟩,⟨(R Z747 u31 31),(R u34 (R u18 Z2557 18) 34),Z3997,(R Z747 u31 31)⟩,⟨(R u82 Z1120 82),(R (R Z2960 u123 123) u125 125),Z4157,(R u82 Z1120 82)⟩,⟨(R u32 Z1513 32),Z3579,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z455,Z2109,Z3915,Z455⟩,⟨(R u32 Z794 32),Z2654,Z4040,(R u32 Z794 32)⟩,⟨Z1254,(R (R Z3096 u44 44) u59 59),Z1254,Z1254⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3644,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

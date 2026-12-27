import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577935 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241361010) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 132506252353737) (lf 8255266907)) (node (lf 9731956871) (lf 133603213598867) (lf 4501428942933745877018) (lf 3318163)) (node (lf 3246879176145877778440) (lf 35738222026781) (lf 128108608643271) (lf 737315)) (node (lf 53330676293649) (lf 14027399367) (lf 132506789224625) (lf 1876163))) (node (node (lf 4764917767) (lf 15906349229) (lf 5973385299) (lf 1007735)) (node (lf 1204243) (lf 31339772796951) (lf 123160135106764) (lf 15369109520)) (node (lf 3959644171) (lf 4362592315) (lf 136905372803273) (lf 105565330604086)) (node (lf 352291) (lf 15772246155) (lf 1126034063570518226) (lf 1876054))) (node (node (lf 900812294652502150) (lf 12953460909) (lf 9003002018649834406036) (lf 8658034785)) (node (lf 14161436819) (lf 35737953558553) (lf 4722803383716721328160) (lf 15369175064)) (node (lf 121508719730837) (lf 106115489988768) (lf 130307900137643) (lf 13087752250)) (node (lf 1876149) (lf 14966989003) (lf 1103514964915290292) (lf 15033213024))) (node (node (lf 13624500363) (lf 8855301943827363070096) (lf 48934106505241) (lf 3326245)) (node (lf 5838675991) (lf 138001394393267) (lf 63229100089443) (lf 126454307012636)) (node (lf 2214830105) (lf 1876169) (lf 130307900154029) (lf 123158187999296)) (node (lf 3825541159) (lf 53331750395921) (lf 4722911483303528431672) (lf 16644874360)))) (node (node (node (lf 1597575) (lf 15771984011) (lf 8855446076609772716176) (lf 16846315707)) (node (lf 97316511015053) (lf 1482805) (lf 53332555817045) (lf 3252619)) (node (lf 720660063086346376) (lf 106115557187765) (lf 127558852821190) (lf 1876131)) (node (lf 106113677893777) (lf 14564335817) (lf 132506990543024) (lf 15705071722))) (node (node (lf 11208351879) (lf 11476983951) (lf 7852466261) (lf 974911)) (node (lf 3422773267) (lf 4353710855362368126998) (lf 6510338139) (lf 133050571571216)) (node (lf 102814874558603) (lf 516155) (lf 9150634525732254580904) (lf 12214550582)) (node (lf 1400995) (lf 6241787981) (lf 9224471048769685307570) (lf 16241279062))) (node (node (lf 2885804043) (lf 11879653521) (lf 65426781003799) (lf 8657838145)) (node (lf 99516071190675) (lf 66524816023605) (lf 123710025212065) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 680003) (lf 138004481532075) (lf 12483076154)) (node (lf 10847144904496058220550) (lf 14966988943) (lf 8121147479) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 92484965266054652776169490) (lf 123709622493337) (lf 3309875)) (node (lf 3691175943) (lf 102816351084699) (lf 8929278099347788546210) (lf 136349911810076)) (node (lf 2214797329) (lf 1026937276964864194) (lf 1080994217999302828) (lf 128655746220096)) (node (lf 15637749927) (lf 15101206733) (lf 16712106200) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 50033618214931) (lf 4722929499901061333084)) (node (lf 114910844559497) (lf 12685058227) (lf 68725718605909) (lf 10939924496)) (node (lf 972865490711134344) (lf 103916399599773) (lf 127008761233574) (lf 16107044899)) (node (lf 123705863905425) (lf 14564270217) (lf 4501537042520553046098) (lf 16241942642))) (node (node (lf 13356032135) (lf 11812520078) (lf 16443416787) (lf 4722915986902753198142)) (node (lf 10403094675) (lf 100617260679318) (lf 778331) (lf 10939990040)) (node (lf 102264984453258) (lf 4722659250934311747632) (lf 61030076801099) (lf 126456051843126)) (node (lf 1384611) (lf 13758980237) (lf 66528306159669) (lf 827482))) (node (node (lf 10403029131) (lf 16174686353) (lf 4353854987594686316566) (lf 3285391)) (node (lf 99516339658901) (lf 1531963) (lf 123709890961569) (lf 100066027552796)) (node (lf 1812127759) (lf 1728707) (lf 1126029664986939562) (lf 131953878499386)) (node (lf 100616656707719) (lf 14966907023) (lf 7986896951) (lf 15436914790))) (node (node (lf 918828892453732493) (lf 100617462112403) (lf 136904298930329) (lf 3293509)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1876195) (lf 12482723875)) (node (lf 6509830161) (lf 12027736542807803314182) (lf 1974385) (lf 12885917760)) (node (lf 1044931881915957384) (lf 16174948553) (lf 2056315) (lf 131957099724906)))) (node (node (node (lf 1006706695) (lf 12685025453) (lf 133055135768770) (lf 1056891)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 68725987057741) (lf 13087408144)) (node (lf 6107144219) (lf 864795044787683484) (lf 132506789404873) (lf 16643981347)) (node (lf 1008894837687255184) (lf 58829979607051) (lf 138005152948403) (lf 1597564))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 14564368533) (lf 8658067569)) (node (lf 12013723795) (lf 12282282134) (lf 53332555800657) (lf 13087473688)) (node (lf 103914654638221) (lf 106115557105825) (lf 4501501008774590709802) (lf 136351656640566)) (node (lf 1482921) (lf 15906611405) (lf 136905641320629) (lf 16107044954))) (node (node (lf 11476787339) (lf 106114751733905) (lf 53332287348809) (lf 3244303)) (node (lf 954862087250813074) (lf 4501284810151336165402) (lf 1013431976714698912) (lf 10469687324)) (node (lf 423372451980984334) (lf 1679555) (lf 68726792478797) (lf 12885450816)) (node (lf 15503515783) (lf 122059750949006) (lf 2039929) (lf 16108003440))) (node (node (lf 1215980696489771014) (lf 133602810945683) (lf 1117012018828214424) (lf 3162443)) (node (lf 100065692762246) (lf 1126002723126591642) (lf 1892455) (lf 1597475)) (node (lf 35736342732817) (lf 1035937878814244998) (lf 62129722695761) (lf 1597530)) (node (lf 10994736873683535806474) (lf 16174948497) (lf 8389615675) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 16644014200) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 123709085524113) (lf 8255266875)) (node (lf 1187983) (lf 6863008549520194945170) (lf 4501428942933745811482) (lf 3285391)) (node (lf 119307280507029) (lf 68723839311931) (lf 128108608643239) (lf 1335386)) (node (lf 88521223381137) (lf 14564270279) (lf 132506990739664) (lf 15435874371))) (node (node (lf 10134560903) (lf 11879669927) (lf 6241820755) (lf 1007727)) (node (lf 1812111379) (lf 65424767508503) (lf 123160135106716) (lf 126453501706256)) (node (lf 6107127819) (lf 4362592311) (lf 136905372803241) (lf 12214362166)) (node (lf 417827) (lf 1053954476615417994) (lf 1126034063570518194) (lf 15435874390))) (node (node (lf 900812294652559497) (lf 11879686289) (lf 65426915254355) (lf 8658034753)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 4722803383716452892704) (lf 126454038577176)) (node (lf 121508719730829) (lf 12953452704) (lf 138004481728715) (lf 12482953274)) (node (lf 1026919682631073954) (lf 14027415695) (lf 1117027413064843444) (lf 15369764960))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 66526426882073) (lf 3309863)) (node (lf 47832447000599) (lf 103916399583387) (lf 133606435250403) (lf 128653330300956)) (node (lf 2214830097) (lf 1745101) (lf 132507057627309) (lf 12885729344)) (node (lf 3825606697) (lf 62128917192777) (lf 136905641238745) (lf 1015909)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 1728595) (lf 16846250171)) (node (lf 114909770817679) (lf 3825639475) (lf 53332555817037) (lf 3187075)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 127558852821158) (lf 15435874339)) (node (lf 123705863938193) (lf 15638077641) (lf 132506722107568) (lf 16107044931))) (node (node (lf 13355835527) (lf 96768433111182) (lf 6241820693) (lf 909407)) (node (lf 5570256915) (lf 4353710855362368028694) (lf 6510338135) (lf 136349106503696)) (node (lf 85772310036618) (lf 516151) (lf 9150666052578913616040) (lf 123157516910646)) (node (lf 1466531) (lf 14027432139) (lf 1126033512673722546) (lf 16643981398))) (node (node (lf 5033287691) (lf 16174686377) (lf 4353854988144777773126) (lf 3162371)) (node (lf 117108257235091) (lf 35737953443865) (lf 123710025179297) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 811075) (lf 1126029664987136202) (lf 15369453626)) (node (lf 12282306727) (lf 14966939847) (lf 8121147447) (lf 133055940280416))) (node (node (lf 112710479126669) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3326259)) (node (lf 5838659591) (lf 138001260109995) (lf 827491) (lf 10469998620)) (node (lf 4362346521) (lf 1630279) (lf 7584211051) (lf 131954281152576)) (node (lf 11879653513) (lf 16174948557) (lf 136905574121688) (lf 133056342933606)))) (node (node (node (lf 1597587) (lf 11879686315) (lf 102157552558725185994768402) (lf 4722929499901061333052)) (node (lf 114910844690577) (lf 12148170901) (lf 68725718605901) (lf 100065222246416)) (node (lf 972865490711117960) (lf 106115557138589) (lf 1908841) (lf 16107462768)) (node (lf 123708011454617) (lf 15638012041) (lf 4501537042520553046066) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 11409866894) (lf 14295916693) (lf 2056415)) (node (lf 12013707411) (lf 12282380454) (lf 778327) (lf 100065759117336)) (node (lf 3394471143134332141588) (lf 4722659250934311747616) (lf 61030076604459) (lf 128655075131446)) (node (lf 1417379) (lf 14832771277) (lf 68727329415253) (lf 1876058))) (node (node (lf 11476770955) (lf 106114751766673) (lf 1777753) (lf 3293443)) (node (lf 117108525703317) (lf 32439015923739) (lf 123709622460577) (lf 102265050841116)) (node (lf 6375563287) (lf 1859779) (lf 1126029114627145898) (lf 133053390143546)) (node (lf 127005875314855) (lf 122059750981830) (lf 7986798679) (lf 15704342629))) (node (node (lf 1171471) (lf 133602945179827) (lf 136903761928345) (lf 3342661)) (node (lf 83573018345606) (lf 1126003273486450858) (lf 1908965) (lf 12483584058)) (node (lf 6510092321) (lf 15503794375) (lf 62129856946257) (lf 704579)) (node (lf 1400875) (lf 14027399313) (lf 8389615731) (lf 133056611369066)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 116562394103954) (lf 1056887)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 68725987057693) (lf 9664380944)) (node (lf 50031738724379) (lf 864795044787617948) (lf 132506789404841) (lf 16644333688)) (node (lf 1008911880453062800) (lf 12175328511995280900106) (lf 134706483716275) (lf 737366))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 16443482325) (lf 8658067553)) (node (lf 14161207443) (lf 100617260679318) (lf 53332555800609) (lf 10201251864)) (node (lf 121508719763613) (lf 106115489988768) (lf 130307900334251) (lf 12214829110)) (node (lf 1876137) (lf 14832738445) (lf 134706483601589) (lf 16241279066))) (node (node (lf 13624270987) (lf 132504104607913) (lf 66526963769431) (lf 3178789)) (node (lf 954862087519248530) (lf 4501284809600976371738) (lf 1013431976446263456) (lf 10469720092)) (node (lf 423372451980951566) (lf 1745091) (lf 68727060930637) (lf 13087801408)) (node (lf 127005875298439) (lf 122059348295822) (lf 66528440393785) (lf 16241279077))) (node (node (lf 9731956875) (lf 102816619585683) (lf 51133398278171) (lf 3342667)) (node (lf 1253401) (lf 1548349) (lf 61029808136231) (lf 1597603)) (node (lf 53328528777233) (lf 5436416071) (lf 132507057856721) (lf 15033172035)) (node (lf 12550774955) (lf 132506252353741) (lf 8255332459) (lf 136355548954736))))) (node (node (node (node (lf 1204359) (lf 12550758539) (lf 132505178546321) (lf 8255135803)) (node (lf 1171595) (lf 8929043885775664726162) (lf 4501428942383386017818) (lf 3309941)) (node (lf 119307817394327) (lf 68723570860061) (lf 128108608413863) (lf 15033172003)) (node (lf 106113677893785) (lf 15638012103) (lf 132506990739632) (lf 15436636262))) (node (node (lf 11208302727) (lf 11879669903) (lf 7852433491) (lf 1007679)) (node (lf 3422740499) (lf 65424633258007) (lf 123160135041180) (lf 128652524994576)) (node (lf 6107389979) (lf 532543) (lf 132506789159081) (lf 13087719478)) (node (lf 811043) (lf 1679437) (lf 1126034063570387122) (lf 15704342614))) (node (node (lf 1138699) (lf 16174686381) (lf 48934106587159) (lf 8657969249)) (node (lf 1220629) (lf 66524279136281) (lf 123710025212121) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 581699) (lf 138004481728683) (lf 12482986042)) (node (lf 1368103) (lf 14966988999) (lf 8121147507) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 66526963769369) (lf 3244331)) (node (lf 3691175955) (lf 138001394393259) (lf 8634112179769926238370) (lf 131951865233436)) (node (lf 4362346525) (lf 1876173) (lf 1080994218402152620) (lf 15369502784)) (node (lf 11879653543) (lf 53331750363153) (lf 136905574121688) (lf 1876092)))) (node (node (node (lf 1335435) (lf 8633913990596238000266) (lf 50033618231379) (lf 138004951548090)) (node (lf 114910844559503) (lf 7852171315) (lf 68725987057755) (lf 83572547584016)) (node (lf 972865490711134356) (lf 106115557187741) (lf 1044962122311188646) (lf 15436374118)) (node (lf 123708011454621) (lf 14027399305) (lf 1990771) (lf 16107724912))) (node (node (lf 11208417415) (lf 11812552870) (lf 14564368595) (lf 909375)) (node (lf 5570453523) (lf 4353710854812276670486) (lf 794719) (lf 9664692240)) (node (lf 102265051635858) (lf 1581121) (lf 1925227) (lf 12214640694)) (node (lf 1859747) (lf 14832738507) (lf 2007157) (lf 1015894))) (node (node (lf 2885902347) (lf 12953460881) (lf 4353854988144777773078) (lf 3187075)) (node (lf 99516339626131) (lf 66524816023593) (lf 123710025113761) (lf 10201563160)) (node (lf 8117414155484147122316) (lf 1630403) (lf 1126029664987136170) (lf 126456320278586)) (node (lf 11342766215) (lf 13624729743) (lf 7986896999) (lf 136354475212896))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 136904298930377) (lf 3350935)) (node (lf 5838921751) (lf 138001260109979) (lf 860261) (lf 12214255651)) (node (lf 6509830169) (lf 56630687899719) (lf 7584211047) (lf 133053792796736)) (node (lf 15637815465) (lf 14027432081) (lf 16712007896) (lf 136354877866086)))) (node (node (node (lf 873787397950750854) (lf 12684992683) (lf 102158438002440724053245970) (lf 4722929499901061201980)) (node (lf 6493974569610265067656) (lf 16443154611) (lf 68725718605853) (lf 102264245534736)) (node (lf 1269787) (lf 106115557073053) (lf 66528037642343) (lf 16241279011)) (node (lf 123708011454609) (lf 1663051) (lf 4501537042520552914994) (lf 16644595832))) (node (node (lf 84122371432583) (lf 1450033) (lf 14832836821) (lf 2048222)) (node (lf 14161191059) (lf 12282380438) (lf 1843423) (lf 102264782405656)) (node (lf 103914654638235) (lf 4722659250934311682080) (lf 4501501009324950700106) (lf 131953610063926)) (node (lf 1482915) (lf 15906513101) (lf 112434528969722038816768052) (lf 15435874394))) (node (node (lf 13624254603) (lf 132504104607917) (lf 53332287348821) (lf 3326211)) (node (lf 117110136316053) (lf 4501284810151336230954) (lf 1013431976714764496) (lf 105563585773596)) (node (lf 423355958903881742) (lf 11953940565911115726914) (lf 1941613) (lf 136351925076026)) (node (lf 12282290311) (lf 114362766901390) (lf 7986798647) (lf 15705350250))) (node (node (lf 1140973579) (lf 102816485367955) (lf 1117015867454554312) (lf 3162439)) (node (lf 100065759912082) (lf 1126003273486450842) (lf 1941733) (lf 12885426211)) (node (lf 18143888220177) (lf 13490512007) (lf 62129856946225) (lf 1597526)) (node (lf 58827831877675) (lf 16175079633) (lf 8389615723) (lf 136355146301546)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 133055068520594) (lf 1056879)) (node (lf 7674638256168252850312) (lf 1098981675319574676) (lf 123709890928797) (lf 9664413712)) (node (lf 3959644179) (lf 851282596235411612) (lf 136904835915977) (lf 1335420)) (node (lf 1008911880453030032) (lf 15772262603) (lf 138005018599603) (lf 15033172054))) (node (node (lf 900803498022609030) (lf 62126769446953) (lf 14832803989) (lf 8658067521)) (node (lf 12013756563) (lf 35737953558581) (lf 4722803383716721393744) (lf 10201284632)) (node (lf 103914386137229) (lf 12953551024) (lf 138004616011979) (lf 105565599039546)) (node (lf 1482925) (lf 15906480269) (lf 136905641074869) (lf 16643981402))) (node (node (lf 11476885643) (lf 132503030800529) (lf 53332287348761) (lf 3227941)) (node (lf 1237015) (lf 103916399648939) (lf 1013430876934635680) (lf 123155772080156)) (node (lf 423372451578298382) (lf 1679561) (lf 132507057873101) (lf 12885606464)) (node (lf 8486322021408760414342) (lf 1712209) (lf 4722911483303528562776) (lf 16242221170))) (node (node (lf 9731956875) (lf 133603213631667) (lf 67626072694811) (lf 3277139)) (node (lf 48932092911641) (lf 35738222026805) (lf 4353927054535982596134) (lf 704547)) (node (lf 53330676293661) (lf 5973352521) (lf 132507057856689) (lf 15033983072)) (node (lf 11611234443) (lf 123709085556881) (lf 8255332443) (lf 16107143280))))) (node (node (node (node (lf 1335431) (lf 15772115115) (lf 132506252353681) (lf 16846315755)) (node (lf 1171591) (lf 8929061900174174208146) (lf 1810525) (lf 3342709)) (node (lf 119307817394325) (lf 68723839311901) (lf 127008828350631) (lf 15033720928)) (node (lf 123705863938201) (lf 13490512009) (lf 1085497268139327664) (lf 15704342595))) (node (node (lf 10134610055) (lf 11879637135) (lf 6241853525) (lf 974959)) (node (lf 5570224147) (lf 4353710855362368127014) (lf 121510263619740) (lf 131951059927056)) (node (lf 102814874558611) (lf 4228341815) (lf 8855486620552901755048) (lf 12214517814)) (node (lf 1368227) (lf 5436448843) (lf 1099011914909499570) (lf 16107044950))) (node (node (lf 1812062219) (lf 12953460905) (lf 65426915254295) (lf 8657969217)) (node (lf 86321931657363) (lf 35737953542169) (lf 123710025212113) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 614467) (lf 129207851638955) (lf 123157785346106)) (node (lf 56628540137479) (lf 14027382927) (lf 8121147495) (lf 128657893703776))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 136904298930389) (lf 3277107)) (node (lf 5838659603) (lf 138001394393243) (lf 8929260084949279064226) (lf 133051376877596)) (node (lf 6509830173) (lf 1876181) (lf 1067481769849749676) (lf 126456722931776)) (node (lf 11342766217) (lf 62128917192721) (lf 16712106216) (lf 128658296356966)))) (node (node (node (lf 1597579) (lf 1417261) (lf 63228026216531) (lf 68727329366109)) (node (lf 114910844559501) (lf 7852236853) (lf 53332555816989) (lf 85771570872336)) (node (lf 972861642219094152) (lf 103916399665309) (lf 127558852591782) (lf 15704809578)) (node (lf 106113677861009) (lf 15638143177) (lf 64329148424243) (lf 16241279043))) (node (node (lf 13355901063) (lf 11812552846) (lf 14832804051) (lf 778303)) (node (lf 10134659219) (lf 100617327796375) (lf 6376087639) (lf 85772107743256)) (node (lf 102265051635850) (lf 35738222010417) (lf 61030211084363) (lf 15369420854)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 68727597867123) (lf 15033172058))) (node (node (lf 5033517067) (lf 16174817457) (lf 4353854988144777674774) (lf 3227907)) (node (lf 117110136283283) (lf 66524816023577) (lf 123709890961617) (lf 10940022812)) (node (lf 8117414157133615890572) (lf 1663171) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 15503532199) (lf 14966939791) (lf 7986896983) (lf 15033401440))) (node (node (lf 918828892453707914) (lf 102816619602099) (lf 123709622395033) (lf 3178821)) (node (lf 100615582834835) (lf 138001260044443) (lf 958565) (lf 12215148598)) (node (lf 4362346513) (lf 56630687883271) (lf 7449960551) (lf 136352327729216)) (node (lf 15637749897) (lf 15101206729) (lf 136905574121688) (lf 15436054630)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 133604958691475) (lf 4722929499900524331068)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 68725987057749) (lf 105562780467216)) (node (lf 3959660571) (lf 864795044787683500) (lf 136905372803303) (lf 16241680498)) (node (lf 864779649611399312) (lf 58829979623499) (lf 4501537041969656250418) (lf 1015875))) (node (node (lf 92919001325703) (lf 35737416605713) (lf 16443449557) (lf 8658067577)) (node (lf 10403111059) (lf 100617260679318) (lf 1843297) (lf 105563317338136)) (node (lf 121506840682651) (lf 4722659250934043246624) (lf 4501501009324950700074) (lf 133053121708086)) (node (lf 1417385) (lf 14027432077) (lf 136905641320661) (lf 15704342618))) (node (node (lf 10403045515) (lf 132503030833297) (lf 48934106603545) (lf 3350935)) (node (lf 117110136348821) (lf 4501284810151336230938) (lf 1013431976714764448) (lf 13087506460)) (node (lf 423372451980984342) (lf 1646787) (lf 68727060930667) (lf 12483264570)) (node (lf 15503646887) (lf 122059750981774) (lf 7986667575) (lf 16107044965))) (node (node (lf 1140973575) (lf 133603213615283) (lf 1008925627771322520) (lf 3342663)) (node (lf 100065759912070) (lf 1126003273486385306) (lf 2007269) (lf 12886237248)) (node (lf 53328528777241) (lf 15503777927) (lf 62129856716849) (lf 737347)) (node (lf 58827831861259) (lf 15101206673) (lf 8389615707) (lf 15704490090)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 1744981) (lf 1056831)) (node (lf 7674638256168252833928) (lf 1499191) (lf 123709890863261) (lf 123154966773776)) (node (lf 6107127827) (lf 864795044384964764) (lf 136904835915945) (lf 102266795671606)) (node (lf 319523) (lf 13758980235) (lf 133605898215603) (lf 827478))) (node (node (lf 900812294115631238) (lf 62126769446929) (lf 16443416725) (lf 8658034801)) (node (lf 14161240211) (lf 35737953558569) (lf 4722803383716721393696) (lf 123155503644696)) (node (lf 121506572181645) (lf 12953551008) (lf 138004616011947) (lf 12482797626)) (node (lf 1876141) (lf 14027415751) (lf 1117027414004498644) (lf 1015898))) (node (node (lf 13624369291) (lf 132504104607889) (lf 66526426882121) (lf 3260709)) (node (lf 3691192343) (lf 103916399648923) (lf 1859683) (lf 15369207836)) (node (lf 1318945) (lf 1745097) (lf 132507057873069) (lf 12885639232)) (node (lf 3288670247) (lf 62128917192781) (lf 4722911483303528562744) (lf 16643981413))) (node (node (lf 9731956871) (lf 133602945163411) (lf 4501428942933745877066) (lf 3342675)) (node (lf 3246879176145877778452) (lf 35738222026797) (lf 4353927053985891008550) (lf 1335382)) (node (lf 53330676293657) (lf 5436416009) (lf 132507057660081) (lf 1597541)) (node (lf 15772000427) (lf 132505178579089) (lf 8255332411) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a402c38906d1 0x1f32403c3db0702 0x55a404c7c50a2a 0x5cc192880b824a) (w 0x20363de87550952 0x20c407c3ed07ad 0x204e08a82f49023 0x142240ac1250e8d)) (q (w 0x12b4261481789c6 0x1ed4092874c9033 0x2076192815a9037 0xa9a40fc56d0c61) (w 0x14aa410c3230586 0x172c2ef482383d2 0xf641d58804904b 0xfb41f98368904f))) (q (q (w 0xfce103823287db 0x3c4414c1d50571 0x5cc076880a9057 0xdac1ec482d8956) (w 0x20c606e82b4905f 0x1c82419c5130bb9 0x180c3a248358656 0x17243d148378c02)) (q (w 0x15bc3f448398b8e 0x174c3d5483b8ad6 0x56241ec8390fda 0x21060b9883f824a) (w 0x210e2e485d70e71 0x210c3d585cb0e4d 0x209e41383da908b 0x211e2e385cb0e61)))) (q (q (q (w 0x211c39c85d50fd9 0x12b425887ae908f 0x5cc0b7869e9093 0x6ac14080149097) (w 0x213e1fb83d8909b 0x21461c285050a51 0x214e117805b0aa1 0x21560ff82450abe)) (q (w 0x56a409c2fb1025 0xcac0b6885781be 0x216e181833290b3 0x160a42ec63b02e6) (w 0x75c285485f87ea 0x1d9c431c51710c3 0x21963b7876b0e42 0xd0a433c3250669))) (q (q (w 0xfd426d4869849e 0x1dd437f801490d7 0x21be190833490db 0x17ba438c2d30559) (w 0x13cc27b87e108e2 0x21d612d834290e7 0x55243bc40109b5 0x17dc3ab4879895a)) (q (w 0x18f43e7487b8e8a 0x1de4381801490fb 0x1d1409381290e07 0x1c743cc801490ff) (w 0x1d6c37b80149103 0x1c1c3be80148def 0x1d0437980148e0f 0xd0c10c831c8de7))))) (q (q (q (q (w 0x195c3394883867e 0x8b2442c66106aa 0x21e43b0488783ae 0x4bc005812c90f3) (w 0x4be1f48368825b 0xb5a384c7090029 0x2dc07c488984c6 0x1d742eb87209117)) (q (w 0x1c943778014911b 0x1c9c16187aa911f 0x175c39d48918eba 0x22560eb82ba9127) (w 0x1cac393845b0e71 0x22660f481c2912f 0x1cac3b082c30f99 0x1e742e487cc9137))) (q (q (w 0xc2412381c2913b 0x1c7c39786ef113f 0x1bfc44f46ef8432 0x227e10c87430f42) (w 0x1c74450c2410385 0x17cc30a48a38fca 0x9b43288666914b 0x91c45146518cbe)) (q (w 0x1e8437f81c28ccf 0x228e33783548dff 0x1c763f2871d0385 0x229e3a185c90ea9) (w 0x1982454c4711089 0x8ca32bc1af0cae 0x8ca330c205010a 0x91c45048ab80ae)))) (q (q (q (w 0xcf410982f29143 0x16e444c48ad8616 0x69c2f485ed09ee 0x13c427b85a29133) (w 0xbd402e82f2915f 0x22ce103822c9163 0x22d630582070aa1 0x22de3b785c50ed9)) (q (w 0x22e63ae85cf0ed9 0x153245dc24f0679 0x12d431a48bd89c6 0x18f431b876e917f) (w 0x230e20784809183 0x23163d385170f45 0x231e31d86370f99 0x232631f86450f99))) (q (q (w 0x232e0e7851b0a1d 0x17b414c81ed0385 0xd02466c2190bd2 0x18e436348cf84aa) (w 0x6ac15948d18d9a 0x21cc46688d3834e 0xcfc1a185d908e2 0x50406d48738326)) (q (w 0xde20a0c297087a 0xeb41b448cd869a 0x235626c83d3069e 0x1eda46bc2910565) (w 0x20de41b874f0c0a 0x23663c2856d0f19 0x50246ac3e911a9 0x235c4504141815e)))))) (q (q (q (q (q (w 0x1e82450c8d303ae 0x1e6a469c7e10b92 0x143a46dc4b30962 0x75c11948dd83ae) (w 0xf5c1bc806111bf 0x1ed2470c08507b2 0xc0437548e3881e 0x17cc31848e58606)) (q (w 0x23a6102823291cf 0x18243af840f0ed9 0xd341a9851091d7 0x81445582f691db) (w 0xa4c06d48ab8c66 0x13c427b85a091df 0x23ce102822e91e3 0x15842a748f5810a))) (q (q (w 0x160a47bc39d03fe 0x7a42c548f98ac6 0x16141c5852891f7 0x15b43f848fd8b12) (w 0x91c11848ff8ade 0x17343d449018396 0x45c37049038ba6 0x19043fd49058e9a)) (q (w 0xbca483c8c90f92 0x242e184890984de 0x243627984f70bcd 0x3bc487c27b0569) (w 0xe241c7858a9223 0xe241d584089227 0x1eba48ac3d907b6 0x245e36e87cf092a)))) (q (q (q (w 0x246610a82210aa1 0x246e27a83b50ad1 0x24761af83630811 0xcca48fc5af0bc1) (w 0x99c16b4921860e 0x14c02c80949247 0x249e2ab8536924b 0x1842494c4650bc1)) (q (w 0x98c179492b8aae 0x24be1ee83d8925b 0x192a498c4f50acd 0x432d89338d16) (w 0x144c2ef4935835e 0x24e621c80da926f 0x229249dc391007d 0x192c000493d860a))) (q (q (w 0xe04466464b8c9a 0x24a616289288c9b 0xf6249fc5570c2d 0x16b43094941805e) (w 0x251616282aa9287 0x19361ed864d07ad 0x251e11781f305b1 0xcca4a4c2130419)) (q (w 0x2244199494b82be 0x253e11a8334929b 0xcda4a8c1c50555 0xb0c3654953846a) (w 0x138429c49558582 0x256618e833c92af 0x256e0db81b904b6 0xda24aec2c50bc1))))) (q (q (q (q (w 0x13c4273495f87e2 0x126c30844e7835a 0x258e2aa861292c3 0x259602c805b0aa5) (w 0x8ba4b3c2c3066d 0xb0c3ca4969840e 0x99c2cb496b8eb6 0x25be13382a892db)) (q (w 0x8ba4b8c21d045d 0x8ba4b9c2150432 0xbec19a497583ca 0x19e6345867892ef) (w 0x7c24bcc3f509a9 0x14224bdc387070a 0xc1436a497d86e6 0x260621a836892ff))) (q (q (w 0x14a24c1c1bd04c1 0x26162c1858903da 0x16424c3c46d06d1 0x255c3b349898b5e) (w 0x262e133859492af 0x17b24c6c5e90edd 0x824119498f83da 0x4be1f7812e9323)) (q (w 0x152a4c9c3f507a5 0x1ac400a49958c16 0x24cc33746b18d72 0x52337c3550002) (w 0x10041b441b18362 0x24ce26f85a28803 0x135a4cbc27d0575 0xd8c23c84db0766)))) (q (q (q (w 0x9f417c499986ba 0x221644281ae9337 0x26761a18219067d 0x267e26c838909ad) (w 0x185a4bdc97b06f1 0x13c427249a1892a 0x18ec324877089cb 0x128c1b184a49347)) (q (w 0x12961f384c28947 0xad24d2c05f07b5 0x10ec2d049a784fa 0x26ae180886e9353) (w 0x1ee2328c651035d 0x172c49449ad8c0a 0x12cc07081569253 0x182413e85aa935f))) (q (q (w 0x26ce13882b49363 0x26d6194830305ad 0x18c24dbc5c50c61 0x230a4dcc4a90c76) (w 0x45c4d749bb8c0a 0x248631e8920937b 0x159a4dfc6430665 0xb4c2cb45678772)) (q (w 0x96c2c242d38a72 0x15ac2ab85348a73 0x12d44c949c18bea 0x270e28b858a9327) (w 0x4944e2c32902ad 0x186c22384be938f 0x27260c2833e888f 0x19ba4e5c1250905))))))) (q (q (q (q (q (q (w 0xda2206c411081a 0x261a208c46f08d2 0xfec200498788ce 0x160c10e856687f7) (w 0x7f40e144018b16 0x27360ec81cf002a 0x273e14a829905e5 0xca44e8c11702ad)) (q (w 0x2756304863493a7 0x275e34681630d5d 0xf5a4bac9750465 0x19ea4ecc05f00ae) (w 0x41cd86550cda 0x276e2e386308cf7 0x170a4eec27d0b45 0x277e2d085ab052a))) (q (q (w 0x55a4f0c0e3089d 0x3b422749e38232 0xcac076815693cb 0x27a6032806293cf) (w 0x27ae303820b1335 0x27b60e9851b0a15 0xd0a4f7c48d097d 0x64c07949f184b2)) (q (w 0x27d6246861093e7 0xad24fbc49b097d 0x74415c49f9816e 0x27f618689c893f7) (w 0x18c2339c67306a9 0x166c15949ff8bf2 0x280e30386349403 0x130a502c3dd0981)))) (q (q (q (w 0x17dc3184a0782e2 0xf601e81f09413 0xf4a0f8c1251369 0x2572505c3d70056) (w 0xbc1ed495d88c6 0x283e0c9833e941b 0x28461e98a0b06f1 0x113a1bcc37907a9)) (q (w 0xc0c16a4a1381c2 0x285e0928480942b 0x18c250cc4a908fd 0x97c1a14a1b8962) (w 0x287e05d82b4943b 0x142a510c51f0bd9 0x168a511c51f03a6 0x1442512c5b904e6))) (q (q (w 0x208c2884a2786ee 0x49416c48238a12 0x28ae28b85e49453 0x55a50cc48d1431) (w 0xe745084a2d81be 0x28c61b4812f145f 0x17b4519c1e90a4d 0x28de07882b4946b)) (q (w 0x28e62dc82730b49 0x286a1aac67106a9 0x18fc2ee46718bee 0x17a228ac5150b8e) (w 0x12342604a1b88a6 0x272e30289ca9477 0x53251ec9870bd1 0x10d426d4a3f80da))))) (q (q (q (q (w 0x12d44bc4a4189b2 0x290e28b858292f3 0xbe2522c6390c61 0xb3c4df4a47822a) (w 0x292e16083369493 0x293615a802d0565 0x139a527c5e91309 0x2cc47744e786a6)) (q (w 0x13960d684e491df 0x16fa143c1ab050d 0xd4420d45bf89ee 0x170627b85c08837) (w 0xa12274c1ad09d1 0x6a410642858356 0x10661a88418841b 0x77220ec3510839))) (q (q (w 0x13cc42841dd834e 0xa0e0d5828290a3 0xe8a2e1c4f70b85 0x13cc29343a3869e) (w 0x14ae279852a8a4f 0x15922b4c4f50ad1 0x13cc294456589ea 0x25260d489488a53)) (q (w 0x7e245ec6071179 0xd1c1cd41f98342 0x16d627785b48737 0x9aa136c1a304d9) (w 0x68c134426b8346 0x104e1a4841284d3 0x72220ac3490829 0xd141b841c9833e)))) (q (q (q (w 0x2166256885886e3 0x271a494c6411251 0x3c44fd4a518962 0x129632284a493f7) (w 0x2102223c4ab088d 0xcac4164841895a 0x25ee1a6897a905b 0x27324dcc5f71371)) (q (w 0xd1c33d49cd8352 0x2176192885c8cf7 0xab2470c00f11c1 0xcac1544a53864e) (w 0x26f619489bc94ab 0x12fa52bc5f708fd 0x17e44da4a598c92 0x296e25489ee936b))) (q (q (w 0x55a206c3490819 0x12a42404a5d895a 0x27962eb89e494bf 0x239a46ac35d11a9) (w 0x11744f04a618c7a 0x298e2eb863093c3 0x2532c16914a1 0x195400046538ca6)) (q (w 0x632780008cab 0x6ba327c65b035d 0x197c0d7465b8cba 0x19763458674835f) (w 0x196a000c6890001 0x1a0c0d7465b8d12 0x194e3408652835f 0x19aa1aac68106a9)))))) (q (q (q (q (q (w 0x19b432a465f8cda 0x69e0d380148cab 0x520dac1b50029 0x6a400a41ad835a) (w 0x6ae0d580148353 0x520d9c1b30029 0x1c5c00a466b8e1a 0x19d638980148cdb)) (q (w 0x52340c6cf0029 0x1c3c00a46838e36 0x5634880148d13 0x70a003c0070385) (w 0x440e1400d801a 0x70e37d81c28023 0x1392345c7810e11 0x13c427444e586a6))) (q (q (w 0x1a460f4885089d3 0x70a0d6c3530359 0x1e1433541c38f02 0x19b63c8866c8cd7) (w 0x1a0233ac78d0ce9 0x1e5434146818dae 0x1a263c486888d07 0x208200ac6990029)) (q (w 0x12cc4f346cf8b96 0x1c2619488408df7 0x2382386c4b11395 0x5844de470f8006) (w 0x1c5e31d8a5a8e27 0x235238dc4b313c9 0x12bc4dd482186ca 0x21462eb89e09083)))) (q (q (q (w 0x106a46ac36b07a5 0x15bc31848e18182 0x6dc294858a9377 0x17a24e5c931043a) (w 0x1c0d549e188ce 0x180431849e5801a 0x299e1dc858893cf 0xb5a534c30310dd)) (q (w 0x194c3344a6b824a 0x29b6071844c8cd3 0x26a2537c1190df5 0x10c42d549a9885e) (w 0x3b452a4a718b46 0xf4c02d83a294e7 0x8744984a7587b2 0xcca53bc5830b16))) (q (q (w 0x3844e94a79859e 0x268618289a094f7 0x106a53ec5b71455 0x76c15c4a7f8176) (w 0xff40c584d89503 0xc1c30b4a83893e 0x58c0ab4a85892a 0x254e4a98588950f)) (q (w 0x26ba544c40b0b49 0x98c4994a8b8232 0x2a360b589ae9267 0x1002547c1e7007d) (w 0x253c2c54a918a2e 0x3b40ad4a938a2e 0x29f62338a7c952b 0x230a263c4c70c69))))) (q (q (q (q (w 0x15542c44a978bfa 0x46c2404a998c2e 0xc46683d89537 0x2a7e1d18a9d80b6) (w 0x17f424a83070c29 0xa40d34aa18b5e 0x2a9613188309547 0x164248fc5c5123d)) (q (w 0x16bc28a4aa78b5a 0x113c039882e9553 0x2aae2fd8630905f 0x26ba556c5ff0c61) (w 0x155c3094aaf82d2 0x2ace0f683429563 0x24f20aac11902a9 0x16b42f4493d892a))) (q (q (w 0x2ade2c08342956b 0x56a55cc40f0b21 0x19dc1b84abb81c2 0x45437d46778caa) (w 0x2afe2af8584957b 0x1202560c5170bd9 0x18d2561c119092a 0x17f423f44c98992)) (q (w 0x20ce4198582958b 0xae2563c17d14b1 0x14642844ac983a6 0x2b3614a82f49597) (w 0x160a567c40b0901 0x277a1c0c3850702 0x152a568c60709c6 0x5cc1994ad389c6)))) (q (q (q (w 0x2b5e2f8863495ab 0x2b6628883850a15 0xbe417b82910509 0x2b7609482f695b7) (w 0x136256fc0bd0569 0x182c31a4ae187f6 0x2654101856895c7 0x50408949958aa6)) (q (w 0xbda0a0c33f0222 0x29da572c30b0406 0x129a573c35d0a32 0x3740ad4ae9831a) (w 0x2bb613e82b295d7 0x2a4a577c49b0981 0x19940fc4a05940a 0x15742a541f98cb6))) (q (q (w 0x199629083688cb7 0xda2549c51d0a11 0x2012578c47308d6 0x17b2402c4350766) (w 0x15742c14af38a42 0xbdc05e828495eb 0x9ec15d4af785e6 0x2bee2de85e895f3)) (q (w 0x2bf6187826f05e9 0x44257fc2990b81 0x6e42e04b018072 0xfec57a4b038a4e) (w 0x2c162dc85e895eb 0x2b9a583c3031409 0x3c45404b098712 0x2c3613e82f49617)))))))) (q (q (q (q (q (q (q (w 0x2c3e2dc82770b49 0xbca588c0690129 0x23842d14b138432 0xc2c19e48e18b42) (w 0x2c5e2368af2962b 0x112c23f839511a9 0x2c662ae836891ab 0x112a58dc5ad0bcd)) (q (w 0xe0c5084b1d881e 0x19e41cd4b1f87a6 0x1174536439b9146 0xf9c0bd84c08cf3) (w 0x2c862fd89ba94db 0xbd2591c0b905e9 0x2c9e14a8b258532 0x1134225802106e1))) (q (q (w 0xdc620788d48043 0x196a46ac05907ad 0x16bc452465b873a 0x8e411e8656914b) (w 0x12f42b986108473 0x1a142da423d8b5e 0xeb44c0435586aa 0xa3c21483548ae7)) (q (w 0xd562db85a0851f 0xa3e30b828f0c21 0x160a214c39d101d 0xfac4af4685875e) (w 0xfc42908a76901f 0xd74517495f86d2 0xd741b18474945f 0x2cae0768a509653)))) (q (q (q (w 0xa0a4e5c3af1395 0x1a1453b4b2d8522 0x272e4e589848d0b 0x56a29cc51b0a71) (w 0x14644be482f905e 0x25f614082f88a33 0x289a597c2630b2d 0xddc2874b3183b6)) (q (w 0xdcc5494b3383b6 0x2cd628f85e69527 0x18c259bc40f0899 0x213417a4b39907a) (w 0x173c0708b369677 0x2cfe1c18a74967b 0x9a6134865f0ce5 0x2b125a0c43b06d1))) (q (q (w 0xee42c14b43881e 0x290c58f4b4586d2 0x10ec2f44b478772 0x294e1338a529693) (w 0x261a5a5c5170a11 0x10ec57f4b4d87d2 0x17025a7c5e9067e 0x2d4e2f38b51886e)) (q (w 0x18525aac2990bcd 0x187c3094b578936 0xf9c25e4b598c4a 0x2d7630f88a496b7) (w 0x18525afc3b100d9 0x2ec0d34ab5956a 0x123439d4b61805a 0x2d962468a5896c7))))) (q (q (q (q (w 0x1cea5b3c2090aa1 0x81417b4b6993de 0x2db624d8a5896d7 0xbe25b7c2cf0e71) (w 0x119438b4b71840e 0x2dd6271855296e7 0x8ba5bbc3070e75 0x119439c4b7983e6)) (q (w 0x2df6246872896f7 0x2dfe22e84ab0985 0x24fa5c0c23f0669 0x253c117493f8bea) (w 0x127c24e83689707 0x2b1a5c3c4d5170b 0x17345564ac7891e 0x2e261ce8810955b))) (q (q (w 0xbe25c5c1650669 0x223a5c6c2f70522 0x2e3e3978011001a 0x12925c8cb770da1) (w 0x2df439d4b9382e2 0x20c5ad8692972b 0x162c39a862b0c3a 0x2d6e398850f044e)) (q (w 0x1a4c390824d0139 0x12fc0af817102e6 0x18ac30e845316b6 0xe3c5ca83910712) (w 0x5cc52c4b5b8706 0x1cd42c5824f0e42 0x114c5ca8b5b0ada 0x2d6e1c4838f0c56)))) (q (q (q (w 0x1c84070816f1039 0x162c041824f0d26 0x1cda5cbc0730c56 0x1cc440b8b99967a) (w 0x1ca45cb87350ada 0x1c9c4138a750c56 0x1cac23784b50d66 0xe3c1c1838916b6)) (q (w 0x1cbc392835d06be 0x89c2874b5b88a6 0x1cc42b587350b16 0x29d25cbc7330ade) (w 0x89c2c48b9b875e 0xd8c53a4b9d8a22 0x1c942748b9c973f 0x15bc398856b0e6a))) (q (q (w 0x2e7639983d907a6 0x162411a861d14d1 0x182439d871f02de 0x162412787210c6a) (w 0x2e745cf8369075e 0xf4c1ec80830d26 0x1cd45ad872f0e4a 0xf525cec7330ad6)) (q (w 0x2e5c2c18b9f875e 0x15ac39a8b290a2e 0x2e7425a856f0e62 0x18744f74b978e66) (w 0x123c52f4ba18c56 0x2e865d0873a9747 0x2e96041869302e2 0x944390884b1741)))))) (q (q (q (q (q (w 0xe8c030822f049e 0x1ca45cb8ba507aa 0x1cd45ce84b50e56 0x2e5e22987330ad6) (w 0x1c825cec007171d 0x5c40b98693143a 0x123425f8ba182be 0x187422984b50e56)) (q (w 0x2e9639d87290c56 0x27d21b8c48d06e1 0x27d62d786230c3a 0x10443598b3d0e4d) (w 0x157439d89f50e56 0x114c39787250aaa 0x27d639b8b970c56 0x20ce4fa85af1065))) (q (q (w 0x18ac313862306e1 0x145c51743718e76 0x1cac233898715ea 0x114c397872506e2) (w 0x1c9c5d28737172e 0xdc4419873886e3 0x189c30e84530e76 0x16821b8c7290e6e)) (q (w 0xdc2419c437085a 0x2da21b8cb971406 0x27d6315861d08a6 0x12d43958b699742) (w 0xd0a1b8c72906e2 0x1c843498ba1849a 0x12fc0af817302e2 0x187425a872b172a)))) (q (q (q (w 0x2e9e31a84530c56 0x119c395817113dd 0x20c1b488230d26 0x1cec394839d0a86) (w 0x2e9c31983d307b2 0xdc439a856d0e62 0x1874229872f0e4a 0xdc65cb8b5b0c56)) (q (w 0x2e5e35984110e55 0x18a5d3c07f0461 0x9441174ba98412 0x2eb610382f69757) (w 0x18742298b950979 0x280c5cc4b958c56 0x4bc23487270d66 0xdc43158453096a))) (q (q (w 0x2e525ccc7250e5e 0x2e64395837107ba 0x2e662bf822e972b 0x20ca5d7c207116a) (w 0x294438f4bb189c6 0x2e565ca87289767 0x281a5dac245045d 0xf74315861d08a6)) (q (w 0xfe434983f50e56 0x2ede2b58735140f 0xdc65ca873306e2 0x106a5cac08507b5) (w 0x2c7439b4bb9885a 0x18ac313845309c6 0x2eee1b8872706d6 0x2eec2a789711235))))) (q (q (q (q (w 0x15ac39887330412 0x1ca404287350ada 0x25d40ee823292e3 0xf5c50389709777) (w 0x29a439d4971810a 0x2e965d28970940f 0x2ef62a985070465 0x1cd42b587330412)) (q (w 0x18cc1e28379174a 0xdc45ad872512e2 0x29da4b8c0850006 0x1cd439882330a0a) (w 0x184399856b0ade 0x25c41df839f0742 0x1ca24b8c371010a 0x2efe39b8ba5963a))) (q (q (w 0x189c2298b1d0e4d 0x2f061b8836b0c56 0x2f0e39486070e6e 0x22fc390884b140d) (w 0x1c7c11a824f04a2 0xfac2ae88b50b12 0x1874398856d0e6a 0x2b4c5df48b5873a)) (q (w 0x1c9a503c72706d6 0xdac2718737174a 0x142c0e78010974b 0x1cdc47085e30b72) (w 0x12d43948b29163a 0x18ac31384530e5e 0x223c393836306d6 0x18d44b8837106ee)))) (q (q (q (w 0x189c5038561174a 0x114c45a839d0c56 0x8ca2b0c3711786 0x12c33d48b58a82) (w 0x1cdc5e087288cf7 0x1c9c50986b2940f 0x114c39787250822 0xdc41b5862b0c4e)) (q (w 0x15b45b487349427 0x1ca45038bb10e62 0x1c943978b5b06d2 0x22d25b4cbc30ac2) (w 0x261446683cd0062 0x12d44c383f51422 0x1cc42b6873506e2 0xda45e18a071762))) (q (q (w 0x1c943978b5b0ac2 0x15845b4872a8ac3 0x8c44a482328ac3 0x4640b18158916b) (w 0x204436880730d26 0x11d425a849f07ae 0xda41dc83ad1486 0x1cbc3928435100a)) (q (w 0x1cd45ad862b0c5a 0x1ccc2b787310ad6 0xcd2408c7290ac2 0x281e2c4823516ee) (w 0x281c2aa8a850e75 0x64c0c387210da2 0x11e425a8ae102be 0x1cbc39283631652))))))) (q (q (q (q (q (q (w 0x2d6c311862d0c3a 0x1584399856b0e6a 0x8b2503c8110e52 0x27d43944a85841a) (w 0x24c24faca130e56 0x1624282822d042e 0x2e5a509c24f0b16 0x1c844fa816b02e6)) (q (w 0x1cbc3928a071426 0x1cc42b5873506e2 0x27d62b087330ade 0x281e2b08bb70e65) (w 0x1c7c36881270299 0x2c1c17d83070192 0x12dc2468a0508ee 0x2d6c315862d0c3a))) (q (q (w 0x20443948971111e 0xdc41bb824b171e 0xef41b1873b048a 0x1a4c5218a7702de) (w 0x162c127872104a2 0x27d42b787310a2e 0x1ccc2b58735140e 0x1cc55d43718ac2)) (q (w 0x12d423883d70d66 0xebc0b783710e56 0x944390869314ee 0x145c521858b049e) (w 0x1cc43938a0713ea 0x1ccc2b5856f0e6a 0xdc6315862d0ac2 0x15862338af5130d)))) (q (q (q (w 0x142a408c2510461 0x14fc31a4971839e 0x10b453f49f58b12 0x284e1d583a2940f) (w 0x2e7253fc27705e5 0xfdc26c4b078e5e 0x2da6189833e96b7 0x10425bbc28105e9)) (q (w 0x49c0a44b8f9506 0xc541898b06972f 0x2e5e0668b96973b 0x2e960a580b1029d) (w 0x168a5dbc1e903b9 0x8b25dfc2770b72 0xc245834bc1839e 0x2f41794bc38616))) (q (q (w 0x173c59b4bc585ee 0x52410f806c966f 0x12c40ac4bc7828e 0x2c0c2f44bc98232) (w 0xa541424b038bda 0x2a9e55385e49797 0x6aa4a8c9510a21 0x23f25e6c0b9004e)) (q (w 0xaea5e7c1b7048a 0xa4418f4b2f965e 0x2f4e05c81aa97a3 0x16ac2d082950505) (w 0x284e50983d897ab 0x29a25ebc20515b5 0x75c15c4bd9847e 0x24a62d7892897b7))))) (q (q (q (q (w 0x8ca5eec1c50559 0x16125efc1a9034e 0x5e44d54be1842e 0x26ae063810c82f3) (w 0xcda5f1c3b90ad1 0xdac27f4be59122 0x2f9e14a85e689ff 0x1f825f4c9430bd1)) (q (w 0xecc2044beb921a 0xd2c275893497db 0x2fc612a8b1497df 0x14425f9c23514d1) (w 0xda2015c0290056 0xe141ec4bf59226 0x142a53bc3f114ee 0x12740974bf78a2e))) (q (q (w 0x25125fdc4db17f3 0x244c58c494581c6 0x2ff61d683a29633 0x23325ffc3851199) (w 0x13842c94c018706 0x301629085829807 0x301e2a683af0aa5 0x23824ffc63913fd)) (q (w 0x1c5c3af4c099066 0x3b42eb844c9817 0x1d840b88696981b 0x19e62eb8678981f) (w 0x30463a881170dc9 0x1e6a609c55f0a99 0x17a260ac7290bae 0x212c6074c099812)))) (q (q (q (w 0x303e32387fc9097 0x1d5250ac5f91429 0x1c7c39e874710e6 0x9343b64c178d6a) (w 0x1c3364c198d52 0x1a60dc7dd001a 0x279260ec2470482 0x83260fc2470482)) (q (w 0x1bca610c22d042a 0x308e3a5800d000e 0x309600680070e05 0x8b2613c5af1279) (w 0x3400381a9034e 0x15c5514c298386 0x297a551c22f045a 0xca438f4c2b881e))) (q (q (w 0x446114c2d8656 0xbc43048284985f 0x2f145514c3185ee 0x30a60088c289867) (w 0x7ec619cc3305ed 0x20d61928834986b 0x1bda2cac40f0b29 0x8140038c378022)) (q (w 0x30da61cc76503f6 0x30de3b28007001a 0x2d7261dc0f10575 0xed44984b5d8936) (w 0x30fe2c2858b187b 0xbd2620c2dd0b45 0xca621c2f9042a 0x138c2884c4586ee)))))) (q (q (q (q (q (w 0x3126271850a988f 0x30aa625c36b0a21 0x10bc20d4c4d8c4a 0x8cc0ff88b4989f) (w 0x7ec4b982f698a3 0x123424786ea98a7 0x315e2478c4c98ab 0x1a543a8862f0949)) (q (w 0x316e3128ba298b3 0x317631786250901 0x2c1a62fc3fb0b15 0x1b4a611cc23064e) (w 0x1d2a630c747091e 0xc9e0088b07064e 0x1792631c48d14bd 0x18245bb4c658a0a))) (q (q (w 0x1b6c24d87be96ef 0x31a625f8c6798aa 0x31ae35685af0d51 0x42262ec49518b9) (w 0xcfa49cc1111272 0x1bbc1a14c6d8612 0x91c0e146ef867e 0xc2413a82f098df)) (q (w 0x89412082470022 0x31ce195888e98e3 0x1b251dc3e71475 0x81c2a943bb8776) (w 0x2a262d68a8898eb 0x31de1ae835f094d 0x267a48bcc67122d 0xcac395499f98ee)))) (q (q (q (w 0x31ee195873498f3 0x16925acc55716b1 0x31f65bb8609017e 0xcac41a82d10ddd) (w 0x121c22984d68ddf 0x8b41038c3e98ff 0x320e0ec82309903 0x142a642c1cd174d)) (q (w 0x321e305860909d2 0xff61fe840306d1 0x3226013802d0461 0x181c2734c8b97a6) (w 0x304a646c5510a9e 0xe3c5194c8f83fe 0x28d2648c5e70bd2 0x32442e0843706be))) (q (q (w 0x324e11182b2946b 0xa644e7805d05e9 0x83264ac633052a 0x2b9a64bc23100b2) (w 0x2b9e1af835707f6 0x16121d5c3ab06d1 0x140c1164c998a2e 0x2a6e3028a9a9937)) (q (w 0x2a6a64ec3fb09a9 0x103c2cb4c9f881e 0x328e3248a4a9943 0x2f32202c40506d1) (w 0x8c415982b9010a 0x12dc4248b64994b 0xe3c1c1881696cb 0x329e28f850a902f))))) (q (q (q (q (w 0xf5a654c51d0bd9 0x32ae25a83f70106 0xc6618c81bd0635 0xc6e31c855717d1) (w 0x284446683ad14e9 0x19044014cad8c66 0x1d82463c8c70f9e 0x328a43ec9a310fa)) (q (w 0x118c35a49a382fe 0x118c3594ca38eaa 0xe2c2954caf8e72 0x116c23186be9963) (w 0x1b2c22e87cc9967 0x119435d4cb59966 0x91c1a14cb78f3a 0x149c2c0822e9973))) (q (q (w 0x32dc3d54cbb8716 0x123c54d4cbd996a 0x330614a82b2997f 0x2ec661c1d501e5) (w 0x1f1c22e86c4998b 0x1b2422e87ca998f 0x332e1108c289993 0x1641164ccd8b12)) (q (w 0xacc05c828680b3 0xe3401f4ccf8572 0x214e104885299a3 0x21da02cc0590461) (w 0x2c6243bc35d0822 0x17b461f85e7086e 0x334e3038c089633 0x335666782e10565)))) (q (q (q (w 0x335e0f681e90461 0x33665ff8cbb07b1 0x201a53bc35d14ed 0x30fa66dc35d0746) (w 0x5845164cdd8a46 0x114c2f68cbc945b 0x13940e78c2899bf 0x8145e94ce189e2)) (q (w 0x1d72671c2f505ee 0x2d1a672c7270646 0x9645834b478ae6 0x8c01f4ce784a6) (w 0xc1408b82d699d3 0x33b6068811299d7 0x31413185ad0539 0xc1409982d70c2a))) (q (q (w 0xd8c23b4cef8bf2 0xd4c2744cf186ba 0x2d861a88b6089d3 0x159a5afc05516bd) (w 0x13cc519456789ea 0x2b4e3038ad29467 0x2ec2572c60b15c9 0x6145b44bb18c0e)) (q (w 0x33d60c789f099e7 0x15ca659ccb3196d 0x18f45344573869e 0x25f6304897c996f) (w 0x27925cbc30f172d 0x18245df49e58022 0x30161f88c04977f 0x24fa452c6371149))))))))) (q (q (q (q (q (q (q (q (w 0x12cc606493f8c72 0x33de2578b36981b 0x308a67cc1ff1769 0x12c45614327864e) (w 0x20fe258883e9587 0x2a2a58ec5cf1639 0x12cc54a4a8b82c2 0x2fbe0d28bee952b)) (q (w 0x277a410c3631041 0x12ac42849df91e2 0x2a5e2578a9690a3 0x268248fc637123d) (w 0xd1c1cd49a18bf2 0x2f663238bd88737 0x32424cac60b1329 0x5f45b64c23921a))) (q (q (w 0x25762eb895c82fb 0x26da5b6c1b719b9 0x12d451849b78c6e 0x324631c86109463) (w 0x1852550c6371541 0x190453c4cdd8c7a 0x33ee257848494f3 0x130267ec4af08fd)) (q (w 0x12c459e4cff8952 0x292e1918a4a967b 0x2aea190c3211429 0x15ac52244b38966) (w 0x2aee32084c2942b 0xb4a4d1c3231345 0x18ac11e42d38bfe 0x340631b8630847b)))) (q (q (q (w 0x2fa24a9c64312a5 0x172c4a84be98c72 0x340e25484be92a3 0x3da553c5d1154d) (w 0x279207ac0f5000a 0x17dc56140f78386 0x12ae255867893cb 0x2c7233cc329107d)) (q (w 0xcac54a483f895e 0x2b0e1408c7c952b 0x2b1a410c4b51041 0x6fc5e74ac78952) (w 0x2f3e0058bd6963b 0x26da5ebc2911175 0x5fc53c49b78be6 0x31f62fa8a1494f3))) (q (q (w 0x2d0a590c5cd1641 0x187411e44af895e 0x2d0e4ba8cd8847b 0x2aaa502c6491409) (w 0x196403c4aab8b9e 0x225c55d4cd98002 0x341e10e8b149a0b 0x168a617c74b185d)) (q (w 0x2eda684ca710b86 0x332a685c0310a0a 0x332e2c5858909e6 0x3436317861f13ed) (w 0x184687c2170419 0x1646874d118a82 0x235c18e4d0f845a 0x31dc64e4d13867a))))) (q (q (q (q (w 0x345e1ae89309a2b 0x346600780130ded 0x113a68dc48d1899 0xad268ec62f0c52) (w 0x347e614833d0522 0x1612690c9730679 0x1442691c4f309ea 0x221c58e4d25878e)) (q (w 0xae2443c221042a 0x280c4984d27804e 0x14a2694c3b5099a 0x187c5ab4d179a2e) (w 0x75c6114b578c4a 0x34b605f85aa9a57 0x9fc61b81fd0365 0xae268ccd1904e6))) (q (q (w 0xe5467d4d2f9a56 0x2a8a699c3d71a63 0x15142744d3580ba 0x142c56c852a9a6f) (w 0x2f365e682b29a73 0x179a69dc57309b1 0x103c67d4d3d8a2e 0x2506043894099f7)) (q (w 0xaca69fc2710565 0x301c2b44d4184e6 0x445ef4d438a9a 0x70c60e800d17bf) (w 0x19aa6a2c241048e 0x90460e800d0022 0x443414c1d848e 0x351e3f08007001a)))) (q (q (q (w 0x352600183a10c99 0x1e726a5ca2304c1 0x1f2c6a6c7af19ee 0x169430384e49a9f) (w 0x354e2d787ac9aa3 0x133431a4d558f52 0x355e05b812a899b 0xbe40f4860b187d)) (q (w 0xb741594d59845a 0xaca6adc1cb045a 0xc240088d5d8396 0x93c691833d0616) (w 0xacc0e58c2e9abf 0x22ec1948313062a 0x7fc1164d618172 0x2e46af8d609ac7))) (q (q (w 0xca468687569ac3 0x1d1c22e8d610da6 0x357c35a874302be 0x358619480ef0172) (w 0x8b468781ff1a25 0x24c2689c24f0b12 0x18d429e8d65875e 0x22ec11084b51326)) (q (w 0x162468981d717fe 0xfd41278c890b16 0x2e46af8d61031a 0x356417288be9a27) (w 0x93c45d8b151786 0x2dc616832b1abf 0x1ce26b0cd130172 0x35641038b6d1a0a)))))) (q (q (q (q (q (w 0xf7445d8b151786 0x2e405b824f0c5e 0x35843958c2d02be 0x3432682c32b1a26) (w 0x2f0c39d8523112e 0x34326acc72b1176 0x2f0c39d852316f6 0x35642c54b7b9176)) (q (w 0xcac3688d611a0a 0x344c616815f049e 0x356618688ba9a0b 0x34166898c2d1a0a) (w 0x18bc30f8aef0e8d 0x27cc19486d302be 0xc54665875707ba 0xca40de81b70616))) (q (q (w 0x341445d824f1912 0x32244f94d1390d2 0x27ce4348d05049e 0x3ca6b0c3930081) (w 0x34326b3c24f1912 0x17a43aa8d6988b6 0x1d1c6b381050e86 0xc4c369875713e6)) (q (w 0x1640e58c2f0532 0x32240af83290de6 0x21a468288bb049e 0x356c61449f39a26) (w 0x22ec68989f30612 0x223a4f9c24f1a46 0x34144f98c2d11ea 0x21a4195824f1912)))) (q (q (q (w 0x139420b85a893e7 0xb74172880f0e6e 0x1ce411688a5040e 0x162429c852303d2) (w 0x185c2d685550b0a 0x348c312861f0c2a 0x126c47a8c730026 0x2f0c39d81850da2)) (q (w 0x64c39588bb05f6 0x93c1958869185a 0x16a604382308a73 0x2f0c29c8d05839a) (w 0xcac616824f1176 0x344e1278d048a73 0x22ea657ccaf0e4d 0xcac6168d131786))) (q (q (w 0xd741d183d49a27 0xfe41fa81989ab7 0x35ae04180989acf 0x31e26b6cd591859) (w 0x2dec17182dd1abe 0x1b446b3858b1176 0x21a40af824f1ada 0x30b419585390d66)) (q (w 0x30c45eb82f096f7 0x357e616800b00ae 0x342c4c98d071ac9 0x359c0cc858b0b12) (w 0x8bc6b6824f0106 0x21a41278b7b045a 0x2f0a5bdc539185a 0x31cc2c58bc503d2))))) (q (q (q (q (w 0x21a4195807b0116 0x8bc116860b1a26 0x93c6168b7b040e 0x7a4694858a9a0f) (w 0x2f3c42988551786 0x182c19580571abe 0x664127822f045a 0x2dec1038d6d1a0e)) (q (w 0x214e29c8869185a 0x2f146b388fb1785 0x8b46b6885318e6 0x344c5bd860b040e) (w 0xcac1278c2d0a72 0x346c440453990d2 0xc2461448538cda 0x23ee45d88558616))) (q (q (w 0x93c691822d0396 0x72c1584b7b8a72 0x2dec45d82dd10aa 0x14e44f9824f1a46) (w 0x93c6918d1e96f7 0x2f0e29c81cb13e6 0x187c07d8aef182d 0x1764194832d0c5e)) (q (w 0x1d5c3698d6707ba 0x6f444383151996 0x93c19488bb1786 0x2dec434815f0656) (w 0x152a443c5390396 0xae2577c5890786 0x221e4f98539110e 0x17b42f3843715fd)))) (q (q (q (w 0x27ce12d8523067a 0x16125bdc1191899 0x12544524bc38a76 0x31ce30482f2989b) (w 0x2a5a665ccd50c69 0x341e08c8a97892a 0x1f843ee85af0fc9 0x22042d78c1a9a27)) (q (w 0x1c00680110d06 0x140954d1b9a26 0x3400881ac9a3f 0x34e2694c4f1000e) (w 0x9bc07b4d5f83ae 0x35b600881a69acb 0x2c526b7c1c3001a 0x16bc3fc4b158482))) (q (q (w 0x12543de4d718ffa 0x88c19e4d738dd2 0x18a43128c029aeb 0x35e619586d09aef) (w 0x18bc30f8b7d0981 0x1a4c1f386ef02be 0x31e40c4888718f6 0x1bbc41a8d79031a)) (q (w 0x1ca25bec32b185a 0x10c414e4d798656 0x12546bc4d7b8866 0x91c19e4d7d96fa) (w 0xbdc02f812a9aff 0x230c3934d81978a 0x189419581190e6e 0x18246be8b7d0c5e))))))) (q (q (q (q (q (q (w 0xf4a5becc2d1af2 0x22fa58fcb1f069a 0x81c6194b7d96fa 0x1c9a6c1c60b1af3) (w 0x1a4c0c786b308ba 0xcac25f84c107ce 0x1bbc0af862f0c3e 0x20d44438c7b185a)) (q (w 0x2df65be8c791afa 0xd4c1a783591329 0x246c28383d4932b 0x31ee24a893e98f3) (w 0x29b26bec48d127d 0xbc2317c62f0c3e 0x8ca536c30f04de 0x16b45ab4d8580fe))) (q (q (w 0x31ce13e8c7296af 0xae26c3c12705e1 0xb415a4d89805e 0xad26c5c27d15da) (w 0xb40e88d8d9aca 0x3646305854c9b1f 0x33da6c9c27b0565 0xa46934d9588c6)) (q (w 0xe2c1c485ec9a4f 0x36661ba83d49b2f 0x366e2f681ed0459 0x17026cec47101e5) (w 0x25ca6cfc27d04de 0x34326d0c2f900ae 0x754119417782ee 0x368e0948a6c9a1b)))) (q (q (q (w 0x1626d0cda105e5 0x27e417c4da58432 0x9ec4fc82f09b4f 0x2d662d78b589b53) (w 0x36ae6a1821d0a99 0x30fa58dcb1b0b25 0x118c48f4d179a2e 0x36b60eb82b2923f)) (q (w 0xad415c81d31ac9 0x36c623185149b5f 0x2a262408a890c29 0x2f026d9cb530bd9) (w 0xf0c2a94db5848e 0x36e628f8db29b6f 0xd0a6ddc2071b69 0x17cc2c94dbd8326))) (q (q (w 0x182459289dc9b7f 0x3400886b0964b 0x1b0636080070d82 0x4400680070d11) (w 0x72c15c4dc18faa 0x37160fd8bc49b87 0x371e00880070351 0x1b6a6e4c32905b1)) (q (w 0x56433c8dcb822e 0x373e30182d89b9b 0x1b0a491c5ff1245 0x4946e54dd1935e) (w 0x374e0ee80589b97 0x37562ff85fb0e9d 0x375e07680df0d75 0x376613385d10551))))) (q (q (q (q (w 0x1a04383848f0e05 0x4400387069bb7 0x1440364ddd801a 0x8ba6efc14f0292) (w 0x37860018029041a 0x1d0a6f1c1190da5 0x1c9a6f2c6b501c2 0x379e6eb86b301c2)) (q (w 0x37a60b4816d0d3d 0x37726f5c00d0029 0x1c3354ddd8f86 0x37b63e8800d0022) (w 0x18c260dc0111835 0xfe42c54def910e 0x3c00981309be3 0x27fe19489fe9be7))) (q (q (w 0xb5a6fac0ed0555 0x16b44994df78652 0x13f62ef86cf09fa 0xcca499c20318e5) (w 0x1f3a6fcc2c102d6 0x1ac2504dfb8bee 0x1b726fec149028a 0x37ec3d74dff82ca)) (q (w 0x262e207898a9bf7 0x1a1a700c3290c61 0xa3413585b50cbe 0x17442eb87a884d7) (w 0x13dc27985e4851b 0x197e0b586c28b6b 0x277a343c24d0681 0x277e1a9835106b6)))) (q (q (q (w 0xd02701c27d0b49 0x379c0ab425384a6 0x1cc33c4e058652 0x38261108c329c0f) (w 0x239e3d4890311cd 0x125e24c84970ce5 0xae2705c48d0f35 0x16346674e0d81e2)) (q (w 0x289e0ec8a269c1f 0x34e2708c27505e9 0x3682709c50b19ae 0x49c4364da1840a) (w 0x385e1ca870c9c2b 0x1e8a70cccb70e85 0x17541468e1b89c6 0x387e092879a9c3b))) (q (q (w 0x23ca710c209045d 0x2141174e2380f6 0x389e04388b49c4b 0x38a604381d50461) (w 0x18522edc5db0665 0x28a22edc5db0c42 0x1e6c18185f90652 0x192a514c75d03e6)) (q (w 0x8d465b4e2b8242 0x38be23885e89c5b 0x138c653c1cf194d 0x38ce19483329c63) (w 0x52271ac3030c7a 0x252c26d4e3782be 0x326410b8c3e9297 0x38ee31389269c73)))))) (q (q (q (q (q (w 0x1bfa514ca290e85 0x1e9a71ec24b048a 0x17e47004e3f924e 0x236c721c63d1c83) (w 0x391e45f879c9c8b 0x1d744488e4990ba 0x28bc4c3894a9c97 0x21743ce83f5096a)) (q (w 0x18f419487750f42 0x1e8c2b687a70606 0x15741ce855090bb 0x17b42db86649297) (w 0x1aec4a58af10bd2 0x15b43d3885d0582 0x39143d187750f42 0x250c669485d8f4a))) (q (q (w 0x217445e84e30aaa 0x18f42fc87271c96 0x21763d2875d0606 0x334c2a685ad12c5) (w 0x1c9c42e88451c3a 0x1d74181863d0bf2 0x29ac3cd485d8f4a 0x17e44b1c3291297)) (q (w 0x1ea4133830314d7 0x382e7058a049c3b 0x38763938e1d0eb9 0x54e4b7815305ad) (w 0x18f42fc832911ce 0x1ea4133828d0606 0x12d41fb84da91cf 0x217642e8e1c92df)))) (q (q (q (w 0x12d44b78d3b1955 0x1e7434d8ae707ea 0x1e840af817302de 0x15bc3d18e351a77) (w 0x1d74296856b0f4e 0x158c12586fe9c3b 0x257c4078a430b16 0x34f446285b90b6e)) (q (w 0x1e9c3d18e1d1122 0x1dd43d0856b0ade 0x8fc34d495f8a5a 0x2e3e5c7896e9c3b) (w 0x12741fe4e4b896a 0x393e26d84d71c9b 0x1c9c3d185d51c89 0x2f624afc95f0eba))) (q (q (w 0x18f41994bd982de 0x1a6c5c786d89c8b 0x394e0b98e0a9ca3 0x8cc0418e1d10cd) (w 0x5cc2d185e70a06 0x394c3d385571286 0x17e419488490f3a 0x23124a1c3030c7a)) (q (w 0xc6e23885ed0636 0x224416086bb1286 0x1c9c4af84f91c92 0x21743ae83030bf2) (w 0x16cc33e84129287 0x4942c98597035e 0xc846fb81f5023a 0xaf40d7c3030bf2))))) (q (q (q (q (w 0x15bc27088e7057e 0x1d7437e879f0f46 0x1c9c3d48267051a 0x11c4705879c8827) (w 0xb0446286bb0bda 0x1e9c69d8e351122 0xc0c194862b0ad6 0x13e429687270eba)) (q (w 0x99c19481528b67 0xc0c31e85f91c02 0x1c9c3d4828d0eba 0xab400e815a82a7) (w 0x7d408e8bef01d2 0x37dc0d7817303ee 0x1e7c424879d0642 0xc0c2fc83290dfa))) (q (q (w 0xb0435d831b04ce 0x54c44882bf057a 0xa3420984f90b66 0x28a442e89430f52) (w 0x1d7418185f90e4e 0x124420a41538e86 0x195424184850cfe 0x39407480490a66)) (q (w 0xca452886791b9e 0x34ec072c1250bf2 0x15ac2b787a70f46 0xc0c39386fd0ee6) (w 0x3a63d2858d0eba 0x1b620d7c63d15a9 0x135c26d869b1c9a 0x57c0b7816508e2)))) (q (q (q (w 0x1e846fc83330d76 0x21140d7879d0eea 0x18f439383291c86 0x39443ce41af8606) (w 0x57c0b9816f02ca 0x55a0fbc7750f42 0x7dc1948df70542 0x3a40d782c10d76)) (q (w 0x181c3cd88db024a 0x1d7418185f90e4e 0x7dc35d40e98c66 0x99c4b141af82d6) (w 0x1c9c0a980e90f52 0x1d0c3ae83030bf2 0x16ac538841a81d3 0x7de24384d482a7))) (q (q (w 0xc6e0f98235045d 0x251a190c2c31c69 0x15b43d3824f1c0e 0x4942fc83290f46) (w 0x105656785aa8827 0x3943d244918c56 0x1dcc246849109c6 0x18ac2c685f90dfa)) (q (w 0x1e6c2098e47024a 0x39607487270e86 0x104e35d8de714c9 0xd040c481850d36) (w 0x1e8c2b687a7049e 0x4942fc84148923 0x15ac45d87a6882b 0x123420a84e30f4a)))))))) (q (q (q (q (q (q (q (w 0x18d431584b50f3a 0xc1436c879b0922 0x3a43a180e505f6 0x1cc6a2834081cb) (w 0x379c33c8cf3030a 0x294415282d6882b 0x17e4194863b1412 0xc5437f42a5824a)) (q (w 0x1c9c1528e4685af 0x1e8420a8a50854b 0x105617d83050db2 0xa963cd88db054a) (w 0x56416c807316f1 0x1cc11842d98652 0x14ce0c283428923 0x251a2d9cc971781))) (q (q (w 0x394152462b8652 0x1e9a072c0e90e86 0x123416c824f127e 0x104a152c1250bf2) (w 0x28544228be908e2 0x9343d3869b0aae 0x104e2fc8329049e 0xb6233ec3f51385)) (q (w 0x17e4152879d0826 0x181c3cd81250f4a 0x3943cd88db082a 0x1bfa072c0e90e86) (w 0x14cc67982470482 0xc1436c8e05054b 0x1e6c46d812514d6 0x1d0c3d4872704ce)))) (q (q (q (w 0xb5e18982d68827 0x104a20ac18d067d 0x1b62072c0e901ca 0x5a40b186bb19e6) (w 0x934120869b0dfe 0x7cc6e44413848e 0x57c20983428cff 0x39607480e50827)) (q (w 0x1e6a074c6391475 0x98c535485d892a 0x1d0c3ae830301ca 0xfa61f4841091cf) (w 0x250e2fc832919d5 0x271a4a3ca510f35 0x379c4a344ad895a 0x251e4738743054a))) (q (q (w 0xca44a38ceb0db1 0x39413187430bf2 0xcfc17d894a928f 0x17e4194894702be) (w 0x239c07282630e86 0x8c41e8851081cb 0xe4c1c6858a91cf 0x424012893a871b)) (q (w 0xcd249dc297021a 0xa45db49478c92 0x257e2b687a29297 0x1e924b1c12f09a9) (w 0x271e2b5856d1c36 0xa72504c56f0f45 0x2bc42f64a1581a2 0x28ee2908c5e9453))))) (q (q (q (q (w 0x248a072c0e50f59 0x11a41fe49238652 0xf5a535c4d709b2 0x28b2403c80717da) (w 0x3912567c1170652 0xee41b44ad58606 0x2dd21dcc5891226 0xca416a4b758c0e)) (q (w 0x38aa5bcc26705ab 0x6541a14be9823a 0x21ae25a886a97db 0x4bc5f7c98709b5) (w 0x261a64bc49d093e 0x33ae26c84db093e 0x268e57889a30d75 0x2d6a69dc0c10505))) (q (q (w 0x10d41dc4e05832a 0x382e1fa858a8773 0x17e424681251511 0xc0c24688a49c37) (w 0x38ae18188a49c3b 0xca409288891c35 0x8d416c48898bf2 0x1e6c0928cb705b3)) (q (w 0x1eb418185f91092 0x21263ce81730e86 0x154270dc1ff0aa1 0x1992721c213043a) (w 0x19962c4858b0ac6 0xffe33283ff0809 0x322a202c0690135 0x75c5ed82b300b2)))) (q (q (q (w 0x2126424875c9917 0x28d2556c3291559 0x3292722cc23052a 0xca45904e478396) (w 0x2a1602c8a849c93 0x21b2726c5c50f51 0x180c7004e5181de 0x229463f85149ca7)) (q (w 0x395611a8c8a98ff 0xc0c2fc82d91c31 0x1d0c70f875d0f5a 0x72c66742d991b6) (w 0x387e4c384d69c33 0x6ba535c19114d5 0xb644248e57896a 0x24467642d98eba))) (q (q (w 0x33b602d8e429093 0x1b6209fc13f0225 0x24ec1584e5982ca 0x161249dc2910372) (w 0x96416b4b199632 0x396e16c833f0686 0x397637385af0dd5 0x20ee41d88ff0fcd)) (q (w 0x397e2fa85f70f6d 0x1eea605cc0b0ee1 0x173c3ff4e618be6 0x19a41364e638b92) (w 0x200c24687bc84db 0xc3c1888b068cd3 0x399e0fd8c3e9ccb 0x18cc56ec20515b9)))))) (q (q (q (q (q (w 0x39ae48b84be9cd3 0xc7a736c6fb0e6d 0x39be17a82f9042a 0x29bc3de4e718c66) (w 0x88410b82f69ce7 0x2a262fb8a889ceb 0x39de1a2834908a1 0x8d403981c50461)) (q (w 0x68c054826c9cf3 0x9b6291858a8153 0x2db2641c0871905 0x1bec3944e7b840e) (w 0x39fe2298c0c9cfb 0x2144ba4e81881e 0x3a16029814c9d07 0x3a1e24685f70c29))) (q (q (w 0x2c62730c5f71cc1 0x3a2e12e8e898a46 0x1cea746c0bf1771 0x81c6c24e8f8df6) (w 0x3a462eb8a729b0b 0x3a4e11082191931 0xc7a74ac2491909 0x17f43df4e9784de)) (q (w 0x21c1194e999002 0x3a762b587b89d37 0xfa744c25b1d11 0xcac39d4e9f8726) (w 0x32540064ea196fa 0x39867308e98992b 0x22c2083c1070539 0x147c28748b18c66)))) (q (q (q (w 0x3a8e22d87bc9d33 0x1f22752c2951a79 0x174c3984ea78c72 0xe3c23b4ea98bae) (w 0x17a42f384351d57 0x148c12e858a9d5b 0x90c117425d87f2 0x8ba758c1fb1d5f)) (q (w 0x2dbc3594eb380f6 0x72c118495592aa 0x346e34b6f8492 0x29bc36a4dc78386) (w 0x3ade22284809d6b 0x3ae6008800d0255 0x3aee2fe86010fe5 0x3ad63908eb50ebd))) (q (q (w 0x1ba2539c2c314e5 0xe842a84e739ce6 0x3afe1b5883e9d7b 0x3af6319820b1d79) (w 0x3ade25f8eb702ad 0x12fc0ab847b0899 0x23c647887dc9d83 0x306a761c6010f8d)) (q (w 0xb0c3494c1b8fba 0x69c1594ec58d56 0x3b26003800d1d8f 0x1a7267fc48d19fd) (w 0x23ba765c6ad091a 0x18cc73a48ef887e 0x1b9418387fc9ceb 0x3b3e02b812a9d9b))))) (q (q (q (q (w 0x3b4637281190f71 0x2b36319830f1599 0xbe2769c5f30f51 0x3ae63198dc71d72) (w 0x1d5a76ac3071149 0x181475b4ed78cf2 0x2cac3a34ed9824a 0x1eba76dc72b0f5e)) (q (w 0x2cac3af4edd9656 0x189c31185949dbf 0x3b8e33c87ba9dc3 0x1efa772c5cf0dcd) (w 0x74c6674ee78bf2 0x13bc27685dc9dd3 0x3bae33c875e89db 0x1ca2776c1730df5))) (q (q (w 0x219a777c79b01da 0x47c3374ef18c92 0xd4c1a685089de7 0x101612b84049deb) (w 0x1cea77bcacd0bd1 0x1cc5e44ef98e2e 0x192419283369df7 0x17dc4014efd82e6)) (q (w 0x13041d384829dff 0x29bc37443a78916 0x362c0d681529e03 0x1eea781c63304fa) (w 0x3aee75d87b70bf6 0x3112100c20105ed 0xd4078808103b6 0x2bf63198afc988b)))) (q (q (q (w 0x1c5a70ac1291c29 0xc68f4f0588b6 0x3ae607b8eb89a3f 0x80631983110401) (w 0x37ae00380111bd5 0x4c2783c29501ed 0x1012784c003000a 0x49438f4f0b87f2)) (q (w 0x3c3e03581469e1b 0x44a788c5230bd9 0x3440844f13807e 0x3b2607b8ec89e2b) (w 0x3b9a78bc1ab1d8d 0x123476c4ee78c0a 0x3bf278cc7bd1006 0x3b9c43d4efd8586))) (q (q (w 0x3c6e2298cf690f7 0x3c7609481270e0d 0x18cc15a80ef02a5 0x3c865528df69e3f) (w 0x1eaa791cd9f0bd1 0x3242726ce631c9a 0x12343f74f258aae 0x1ff42fa87f09e4f)) (q (w 0x1efc30087f69e53 0x17dc3dc4e5f9cbe 0xc3c37f4f2b8ffa 0x3cbe14c85e89e5b) (w 0x3cc658382c31a8d 0x3cce374845b0db1 0x1eb279ac0d30225 0x175439348939126))))))) (q (q (q (q (q (q (w 0x1a02754cea90f46 0x3cde00680070022 0x240c3d185cf0fd5 0x3b9677286d89e73) (w 0x3a2a79dc55d1485 0x4433a4e8b921a 0x328279ec00d000e 0x1ddc4424f3f84ce)) (q (w 0x19ca442c7b10e02 0x30fa7a0c48b0912 0x1eda7a1c5850442 0x51a7a2c7f7091a) (w 0x168a10fc317043e 0x3d1e31985a11a76 0x15327a4c5b91a79 0x26e43b84f4b8442))) (q (q (w 0x3d3e300875e9e9b 0x179a7a8c16714dd 0x7146254f538b72 0x1d7c67b875c9897) (w 0x3d5e67b875e9eab 0x1b527acc59b0bcd 0x123c36a4f5b82ce 0x3afe2298ebe9ebb)) (q (w 0x11ac578880f1e75 0x161279dc5170bda 0xe642424f5f8442 0x1cf21ccc6010246) (w 0x4a437b4f618bfe 0x3d961098dc69ec7 0x3d9e2e885cd0e61 0x1fca7b4c1670da5)))) (q (q (q (w 0x37566ea87530c06 0x3dae3d485fb0f49 0x1fda7b6c0ed0559 0x54a7b7c5f30bf6) (w 0x29727b8c0f70022 0x7942854f73822e 0x1a3a7bac34303da 0x1ef27bbc16702e2)) (q (w 0x54a7bcc7f50c02 0xa642d14f7b81ee 0x1ff27bec6330522 0x1cca7bfc6450c76) (w 0x3b227c0c71f0c06 0x2872764c1c30022 0x17343f34f83831e 0x3e166368ddc8fcf))) (q (q (w 0x1b4c7c3cbc90e89 0x3e2e0768a5c9f13 0x3e3661785f90e39 0x3e3e2ff85f91001) (w 0x3e3c3ab85f30ea5 0x3e46185833e9f1f 0x69a7c9c1630db9 0xad41598a4d01de)) (q (w 0x3e5e53786e29f2b 0x4aa7ccc30b04a5 0x2f227cdc2f51162 0x5b435b4f9d82c6) (w 0x181438f4f9f82e6 0x3847604fa18e52 0x34a47bd4ec188ba 0x446124f7b8022))))) (q (q (q (q (w 0x5b40b386ae984b 0x3cf63ec8f3c9f47 0x18c27d2ca510ea1 0x1ecc6124fa79c9a) (w 0x3ea63508dea984b 0x2b4e5ba821715a5 0x1eb25bac49b0dd1 0xe8c6cc4fab891a)) (q (w 0x1b3422e87ac9f5b 0x2dd65ba88029f5f 0x29427d8cd670b11 0x6241a14fb381c2) (w 0x2bb46d94fb584b2 0x3ede0dc81e503da 0x1b343d68a8b0dd5 0x5c40b6868c9f73))) (q (q (w 0x1e6c2e987b49f77 0x3efe22e86c29f7b 0x3f063de85c90f35 0x3f0e3d385c90ff5) (w 0x33ba7e2c8d7199d 0x10f406c4fc7822e 0x1d7a06cc1450296 0x280459a4fc994a2)) (q (w 0x3f2e5f580f69403 0x1772129c18904a5 0x20ba2bcc6110af2 0x3092417c4c307ba) (w 0x1d3a7e6c3150626 0x3e943dc4fcf94a2 0x3f464b28d489f4b 0x3f4e3da8a5b0fdd)))) (q (q (q (w 0x3f563dc8b370ff1 0x297a72dc1891cb5 0x3b5c3df4fd7824a 0x94e18a82529fb3) (w 0x3d7e12a8f5f0679 0x3f6e3ab81250f7d 0x3f763a685c70ea9 0x1faa7efc5990c69)) (q (w 0x18d27f0c5c50b8e 0x17343ff4fe38c1a 0x200c4a186e89fcb 0x355428a4fe78eaa) (w 0x1eac65e87a70f46 0x3fae7f086309fd3 0x1fb2774c1b91dd1 0x1f427f0cfe11fca))) (q (q (w 0x351c6b28d1b0a2a 0x18c27f2c26f1e7a 0x17143fd4fed9d76 0x17343f44fef8ff2) (w 0x15427f9c7f91fe3 0x82c2a945519236 0x70c0038d6c9feb 0x49452e4d6d801a)) (q (w 0x26b64d687509fef 0x1d127fcc34f104d 0x146c61f4c6198c2 0x3ff60db825b1ff7) (w 0x3cf22bcc5790979 0x3b1a7ffccf3062a 0x3f7c2f34ec78022 0x1a846798dea9fbf)))))) (q (q (q (q (q (w 0xf6a6f5c1711eee 0xc5419f4ff99ff2 0x400e5ba84bea003 0x1aaa802cb690d81) (w 0x26ca803c7fb094a 0x28d466749b381de 0x35c46015009921a 0x1b6a601c7f90fe2)) (q (w 0x1ac2805c9d314a2 0x7b4285500d824e 0x3cda808c1d3201f 0x36042a94f378dbe) (w 0x40562e387d0a027 0x405e1a783a11e2d 0x4066363845d0f4d 0x1b62663ccc70f49))) (q (q (w 0x1d0a80dc6e10ba6 0x1b6280ec6b508ba 0x1af280fc6af08ba 0x126c452502188ba) (w 0x220434086832047 0xc5446750258cda 0x35860f78d60919f 0x802701c6091c05)) (q (w 0x396c16c42018252 0xb6e19482da9cb7 0x3072573c36115cd 0x18244ee4c1d8fa2) (w 0x373e1948dce93bb 0x3812587c609161d 0x12a465f4e05896a 0x325627b8c94997f)))) (q (q (q (w 0x2bd21ccc4b10731 0xd6451744b186ca 0x28b61958a2c945f 0x37d243bc35710ed) (w 0x6e46dc4af58bae 0x2c961378b249b73 0x25826fac3231bf1 0x12a407449618c76)) (q (w 0x23f669188fc81d3 0x262a4a2c5cb1289 0xca46e6498b8bfa 0x37e60c18e4a9b9b) (w 0x2e3a51dc35f1475 0x17f479f4b8f8306 0x3a2e0db8e8a9c97 0x177a79fc6410bc1))) (q (q (w 0xc8c4b350278c6e 0x259e25a8c968647 0xffa332c1bf0cc9 0x12a44f143ff837e) (w 0x2cde2548b3693c7 0x176a51ac90d1469 0x243472245db8c36 0x300e2e38c02992f)) (q (w 0x2c62677c32919dd 0x17cc5224b199a46 0x12a62548888948b 0x222627186070b41) (w 0x12c229cc5391069 0xd8443b44b186b2 0x2bd61958af490ef 0x3a1a6ecc3291bb1))))) (q (q (q (q (w 0x175c4c54e458c76 0x28ee1ab8a3a9317 0x8f2725c5d71c95 0x190c191423d8c46) (w 0xee669183b88647 0x278a12bc25707fd 0x59c5e443ff82ce 0x176e31485da93c7)) (q (w 0x300a743c1bb1d11 0x18ec2544c039e52 0xbcc27a80f68953 0x2582744c90b0a9a) (w 0x1c7468d8f370aae 0x258675d8dc11e7a 0x300e3fd8c030fd1 0xd143c7883f0ee5))) (q (q (w 0x1e3e10b8dc6868b 0x31625d1c11b1745 0x1aaa62cc6310652 0x1b82794c69b0b92) (w 0x24143da87ef152e 0x1ebc5288746952f 0x40ae1a885a0a053 0x290626d8a4108f1)) (q (w 0x1b4a816c3051899 0x1d52817c745092a 0x200c3de8d73193e 0x3ee43df4c9f8dd2) (w 0x1a740b486bc9ae7 0x40c60b4868e9f73 0x40ce18983151a8d 0x351a81ac1610dc9)))) (q (q (q (w 0x306a81bc30b0612 0x136a81cc30b0612 0x584818503b8822 0x11a4570503193ae) (w 0x34763446989ae 0x3edc0e18fcb000e 0x86448685d90612 0x3cf44ff8c2e9d8f)) (q (w 0x136c59f8a409f6f 0x39dc3b949999332 0x6e40e58cca967f 0x1c1a665c247067a) (w 0x40960778e77a04a 0x6aa81ec1cb1165 0x9044b0503f84f6 0x9046b2826f0f86))) (q (q (w 0x17c02b864c92c3 0xbc40958d1f2083 0x25864b08c931b52 0x1d143a18b7b0ea5) (w 0xca44b087470da6 0x3aec7268631122e 0x330c15a49619076 0x1f425bdcda90566)) (q (w 0x359468987dd1aee 0x324c5bd4cc384c6 0x1f2455487c496f7 0x2dea649c7cf0f96) (w 0x324c62c8cbd1fca 0x32f441d8ebb1c9a 0x316480387cc98b3 0x9344b08185197a)))))))))) (q (q (q (q (q (q (q (w 0x332c19e815f0482 0x359466187d492c3 0x13a46af896098b3 0x81c74449619996) (w 0x12943a34cc38c16 0x3a2619487510d2a 0x3f527e9c56d1fa5 0x3e9c7e986c701c2)) (q (w 0x3fa465e8f8f02be 0x32f47448c931fa7 0x116c3a34c9382be 0xca47448fd58e86) (w 0x116c4af87a69d13 0x257e7c78feb1cd6 0x1ebc3a38c270db9 0x257e4af87cf0f96))) (q (q (w 0x57c7448c931392 0x32d44e48b74984f 0x1aac1f384c30982 0x309c3e687ab0ff6) (w 0xcf4120824d1986 0x30ca613c4e702be 0x324e3058207132a 0x309e4b08ccb184d)) (q (w 0x349c69f80850359 0x237c11682411a52 0x75c31a8d390a8a 0x25866658961184e) (w 0x2dea613c5af1b61 0x18c419e8b1518b2 0x20ec75d8ccb1c9a 0x1d325bdc9610326)))) (q (q (q (w 0x1d5c3a98751184e 0x3804613c6b50e86 0x2aa262cc83b1d76 0x1d4c3a8874d1946) (w 0x32d619487430eae 0x1ba2735ce4d18b1 0x1eac365875514f6 0x6340af8b7b1cd6)) (q (w 0x330a53dc9610326 0x309c3aa4b7b962a 0x1fac54b87a2984f 0x2aba54bcf8f103e) (w 0x1e9c35386c71822 0x309c7268329152e 0x139c53d8b7b152f 0x6540c9818d1996))) (q (q (w 0x13a46af4a7b92c2 0x330e05c80f296f7 0x237c5ed82b31a4e 0x18d40eb8d5f0a8a) (w 0x25840c98a7b16f6 0x116c2bc45459996 0x346c38e8f3d0936 0xc2c6ee8f370dfe)) (q (w 0x15e6726830d0612 0x1d5c3a38d690da5 0x18c44b0c3290e86 0x20ec75d815f1c9a) (w 0xca4070882e94f7 0x32f46ee8c2f0d82 0x61416b8313062a 0x57c726857914f6))))) (q (q (q (q (w 0x2dd430b482f9d76 0x155c81988030f9a 0x20bc40187fb0fea 0x1b4a417c2fb1d76) (w 0x1d5c3a9874716ba 0xbec19486250af2 0xc2c1038d428af3 0x15e44af4a7b8c16)) (q (w 0xca47e9457982be 0xc4c18a8c271bba 0x3e9a2bcc579030a 0x15b47c787550652) (w 0x15e45aec7fb0fda 0x15e6273882f14f6 0x75c31a88d719a9 0x15146658579105f))) (q (q (w 0x1c745588f3c8af3 0xc241858dc11a36 0x3164558cebb05f6 0x274c3aa4c279c9a) (w 0x1ba436580e1206e 0x2a5a613cc270f56 0x2a5e2738c2714f6 0x309e0eb88ed1915)) (q (w 0x6340c98195152e 0x332c2a283390af2 0x400c3e6454582be 0x316645d85448af3) (w 0x332e3f9856f0fd5 0x35a63fb856f0fdd 0xac2504ca090f49 0x8b403982dd15d6)))) (q (q (q (w 0x221c42a81cb1202 0xce42a2815f1a46 0x345c47e4aeb98b2 0x1b4c0bb86b49a2f) (w 0x5de19487570e8e 0x185c309849b1cb9 0x1c4c3a34e5d9f1e 0x39743ce86bf0dba)) (q (w 0x3847b94e5d8aaa 0x1eb437586cd0eae 0x5dc2bc8e5d0f9e 0xce417d815f11fa) (w 0x3164575895b197a 0xfc401e41778a8a 0x2bbc2a083d30af6 0x164693820d12f6))) (q (q (w 0x72c4808cd5045a 0x62418983151852 0x139c19c8d2302ee 0x151462c8aeb105e) (w 0xac46939024807b 0x5de17d823100b2 0xfc611785410c99 0xfc404289b31ced)) (q (w 0x345c17d817703aa 0x20bc47e8221063a 0xe361c6803e82ef 0x88418e8bd702ed) (w 0xf40c2895b11fa 0x316419c8aeb105e 0x359c4e5403d8a8a 0xac4644897b1326)))))) (q (q (q (q (q (w 0x30fc116852505ba 0x2154417903d0396 0x64c0c688bb0616 0x34520bbc24f1a46) (w 0xd5c292c35f1226 0x348c6b3858b0a52 0x5dc62c882f12b6 0xf40c68193049e)) (q (w 0x29ec558403d8a8a 0xd0c2738247067e 0x151622d851482ef 0x13a46438ab31a71) (w 0x2b8c0eb88ed0c6a 0x3cf20bbc03d02ee 0x228419f45798ada 0x20be1238d5f09e2))) (q (q (w 0x23f67bb8f930d3d 0x2d7447e8e8912bd 0x18c24afc24d105e 0x257c1a1497b9076) (w 0x346c28a8c1c92bf 0xcfc1898f3d1a8e 0x904123895f197a 0x151460e4515905e)) (q (w 0x3ffc6ee8d471a36 0x14544e482a519e6 0x257c1238241105e 0xa9601e81770686) (w 0x40d440f81610dc1 0x3e3c7268a9713ae 0xcfc65a8247049a 0x145601e8177105e)))) (q (q (q (w 0x14543ff8c9f0f55 0x346c6d8451582ee 0x30743608f3d1a8e 0xcfc28a831305ae) (w 0xf44178241048e 0x1d4c554875085af 0x2146a445158eae 0x1a9c6088a868a8b)) (q (w 0x1454194881f0dca 0x334408945159f1e 0xca4543495f89b6 0x1b84351874d120a) (w 0x3c44af84530a2a 0xc7414b893b01ba 0xcfc120824d048e 0x346c63f8c1a8a2b))) (q (q (w 0xc4c7ff8667183a 0x91c1528e4d0a2a 0xbec0bb882f0482 0x145601e82d7067e) (w 0x1ba406e816313a1 0x1aac19483131276 0xcfc28a8c171a8e 0x93412082d701f6)) (q (w 0xf4196829f048e 0xd0c0bb82a5096e 0xf601e8869007a 0x3ee501883712f5) (w 0x19341ec85bb0755 0xdac27285a719b6 0x3474501800b0176 0xad411381d501e6))))) (q (q (q (q (w 0x379465182730566 0x1d2c3a18741185e 0x20f407d41778652 0x2754120824702ee) (w 0x3a2407d42a5807a 0x275441e824d02be 0x3ee1528193007a 0x2dd437483291f8d)) (q (w 0x1f3440187551a8e 0xa940c2819301f6 0x2754120824702be 0x167415940fb807a) (w 0x18d46af81d7054b 0xce401e824701f6 0xb5e501883a81f7 0x30ba1d5c0fb0679))) (q (q (w 0x258418983151c8e 0x55228ac3290e82 0x5564b9874500e6 0x235c15a8cc50b4d) (w 0x55418e829904e6 0x14540c686d31bca 0x3ec0af83290eaa 0xf44ea8a0309ca)) (q (w 0x20f456b86310756 0x1d520aac03d05ae 0x1eb21d5c32912c2 0x18c228ac7cf08b6) (w 0x5540c281930756 0x275456b883d05ae 0x3ec613815f007a 0x91c120817681f7)))) (q (q (q (w 0xf44ea80fb0686 0x5544178c8a82ab 0xf44ea83290e82 0x2b5c59c415581f6) (w 0x276c3f7415582aa 0xd0402c8c2082ef 0x3c4a1d5c82f03ae 0x169c20d8bb906be)) (q (w 0x9cc14b89b3146e 0x934123833f0532 0x3edc333482f8686 0xd0c1238241105e) (w 0x20f416b84e502aa 0x275450180fb0756 0x20f46f740fb807a 0x7a45424155906e))) (q (q (w 0x20be61f8d170757 0x24163a7856f0e99 0x24ee370856f0dc5 0x257e3da856f0f6d) (w 0xd040af89050cf2 0x8bc03981550442 0x93c4178b1d042e 0xf407d8a0313aa)) (q (w 0xf41278c26807b 0x58436e403d81f6 0x55627f83da81f7 0x13fe2d784e11b7d) (w 0x3b2a20ac3130829 0x12343da482f87ce 0x25ee2e38e0092c3 0xf5a4e8c0e90d29))))))) (q (q (q (w 0x38624ebcc8d044a 0x90419e4a378372 0x123411e4a7b862a 0x1b9a54bc7b5150f) (w 0x1d32558c6c902c2 0x1f12559c7510ada 0x1f22575c7c90ada 0x2bbe3fd87a708b6)) (q (w 0x1d525aec5ff0ea9 0x123c3de4b759faa 0x1d1c30187c6982f 0x308606e900a983b) (w 0x3cc00980b719c5 0xbca63fc2b518b3 0x359464fc2b30446 0x9ec1378c1e9947))) (q (w 0x32d60eb82b31916 0x33163fd856d0fd9 0x3346246840f1fad 0x1d443a68aa90ea5) (w 0x72c02c4d158eae 0x352603d8e209a3b 0x37b26d8c1a91a85 0x5798af2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,807172572689305748580954947656),(21,127008760782983),(30,9150584965792367902814),(44,11812520075),(84,282270278373146871828672757766),(108,465519862336850895076083253388),(114,12483739734),(116,4612194978517701885969),(122,12215058583),(123,1026919683100868776),(125,1008892084880678937),(131,73752481730196617297141913),(150,12483526811),(151,1026944424327389378),(159,66801121247810366739685512),(160,8154433764212744593544),(169,1126033512673460370),(170,549706433436006182998128738342),(187,569491108272844630549531967550),(188,4722659249284238778385),(190,4612122919274195460125),(211,873790146729820294),(212,873792345753075846),(213,873796743799586950),(214,124804368777350),(215,122051562577953),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(228,1324114368224616454),(238,1035927981128999046),(248,4612235507614068727858),(251,1013431976446263389),(252,262473513392650549699564290058),(256,1004405532851937419),(262,1053944578930204810),(271,4462605538907061055616509398958228),(284,123616834470152191827386402),(286,309521584070648515997811310680),(297,106114483200145),(299,9187564032778806075537),(302,136905372278929),(308,16617053857906804222975521130776256530),(309,36272091640008663909163026),(310,1121528812326486185),(321,837769598330101906),(322,1089971177462849682),(323,1089973376486105234),(326,16241319991),(327,1427417854162581457445396562946634865632149570),(338,1130537112367980710),(361,2393609092689340831520927024373787),(362,549472143847866410),(363,1094506666283221103),(364,12886425686),(365,549471593488007194),(396,105565801365660),(397,9529860139),(400,4612230989720387510304),(401,544971292731113504),(403,6863008549519725232191),(418,133047014588483),(426,9224493566767822184658),(440,119309226336310),(444,69520909383212929630978182),(448,132506990485703),(454,8892123369431062618246),(460,58829979664395),(461,32040223946946570214768650),(465,128656552321162),(467,316949525873647335261576888346),(469,8634125667475641434281),(476,8892326058356624605360),(477,995390085313699978),(500,8412728726838752854169),(502,1026937277300359313),(504,71637525817831393988821126),(505,129205166981262),(509,8892357587952331268290),(510,8412728724089973784721),(511,436899195794989078),(512,8892384613399460028624),(514,72845455256526777952116878),(518,2028466291749516060052333485178886),(520,8412728726838417309849),(521,12952715297),(522,123708011618461),(524,16242082003),(525,14228807826),(526,16242073746),(532,1058467971981254798),(547,4390761989290101833751),(564,596756016009306079610210091161),(584,11812519951),(587,123315045737123898500644930),(593,15034196124),(594,4169401061505165950993),(596,75566829406537432103878715),(597,436896998114123801),(598,436899195593687062),(599,517964540790104138),(600,8892389116998885998797),(601,391847254589382670),(611,137454054777041),(612,137454054776993),(614,137454054678689),(626,15705358563),(627,16242229475),(628,16242262243),(630,576527280676577368),(638,2787923925547077441186245571557500458430292006),(639,37783396506510984550866994),(650,123153624801369),(652,132506655146185),(658,596756016009306069164849758364),(659,1080992019110232232),(660,1117020816129196200),(661,1117024664621220008),(665,106114684526745),(668,16174727231),(674,129208053121163),(680,75566719221530528958480554),(688,616566986015765833424005963970),(690,131957302050988),(691,130307833176236),(692,131957301805228),(697,1026942225639629000),(700,8855473082262470590575),(714,36876591452328370083913778),(724,11812520071),(729,70730683680984159791423654),(730,16711983320),(735,136355885498580),(736,134706416484532),(737,136355885252788),(749,37783396511001936975593504),(789,6493893492167085088794),(791,4169401060403976577041),(805,14351864145614343323654),(806,1035949973643051142),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(813,1126032413766205645),(814,3187015),(815,1035911484024561697),(816,12550717579),(818,75264524556531677361733805),(819,106114953126012),(820,136347495702621),(821,1035908187906162790),(822,1089951383434608754),(823,2028448957264014187361744988487686),(824,4722929497701635285054),(825,15052993570294320398402),(826,1080944184179867760),(827,252561531298705554139634548742),(828,50031738748942),(829,32039338462675541940101126),(830,1121528813870391472),(831,770182610516664346),(832,702641815480746012),(833,1116972981198831736),(834,1085496168627699915),(835,106115489857681),(836,1053922586415644778),(837,125903880405126),(840,136355079839911),(856,684627416971264024),(864,810742502202212376),(871,544971292731129894),(887,102816552321087),(889,837749804301860922),(891,864771402066083904),(893,47832447057946),(895,98967590600790),(897,80273610948698),(899,1008886590141939808),(900,436899195996561422),(902,50583642390587),(903,999913479908810891),(905,47832715468825),(907,563003285842886688),(909,48384350666807),(910,98967590600828),(967,1067478468093370536),(1011,1053968764628787306),(1026,1026942225639678146),(1027,72543814318143399229784206),(1028,9150621011627119288416),(1029,3468397747512306565142),(1030,9150422796067836272662),(1031,1085492868750647490),(1032,132502292406414),(1033,1126002723125698587),(1034,1008908577555570715),(1035,1094503917571219657),(1036,576514084523606048),(1037,126456320278555),(1038,423374101248393230),(1039,38690127764709004070862910),(1040,123708817064096),(1041,74962256293719262832951494),(1042,4722911482203211235383),(1043,68916963049800270660255886),(1044,12282151047),(1045,12282175623),(1046,3579078225698862096439),(1047,648580475258642513),(1048,12282380311),(1049,1126033512673779925),(1050,12886392895),(1051,15704998011),(1052,15436030071),(1053,131957100691567),(1054,16644882551),(1055,517963990832963654),(1056,4243165518152532975642),(1057,136351656632407),(1058,16644489335),(1059,136354878374007),(1060,534853270023877722919169892497),(1061,123158188392481),(1062,8965991420966902775942),(1063,1013431975237787790),(1064,436896997308817433),(1065,4908704644288060514651163515674650),(1066,8412584596256037666984),(1067,3468267139273010126862),(1068,53330005139470),(1069,38690238206454625577926688),(1070,68725718564893),(1071,132506990739681),(1072,127558852821175),(1073,1121528813870399671),(1074,68311392898444387619962934),(1075,576496490458251296),(1076,16174817440),(1077,132506252411040),(1078,80273610948694),(1079,4722659249834732945440),(1080,292172589798517293947684085782),(1081,1121520015226888345),(1082,132504104542368),(1083,8892344075503443116185),(1084,67706929736391508334133262),(1085,1523835),(1086,15033958529),(1087,707150362641645626),(1088,80273610948732),(1089,869296994744795292),(1090,27203930336646697224339496),(1091,16174817343),(1092,1099011915513651410),(1093,100065961238662),(1094,105565331054656),(1095,819735405792378934),(1096,1116998272918667321),(1097,12214829175),(1098,127005875388566),(1099,1117015865104736310),(1100,1121529912374952103),(1101,9150593972441799458873),(1102,136354475204704),(1103,869298643810304058),(1104,8523422688884410474673),(1105,14315123807345938333762),(1106,563016481593065532),(1107,136351925067834),(1108,1013429225385042039),(1109,1004406083547349131),(1110,1126006022265520301),(1111,137455262802098),(1112,1004406083547447435),(1113,129205167063206),(1114,1053944578527314058),(1115,1117025761380720704),(1116,133053792837696),(1117,16174817468),(1118,1094504467595583658),(1119,2048225),(1120,136352327803005),(1121,36876480672772091640733722),(1122,1121524407836917846),(1123,16644833409),(1124,136354475286641),(1125,132506654916777),(1126,126457260597382),(1127,1085473624679514269),(1128,131951596937240),(1129,16644874359),(1130,999913480042930315),(1131,103916131229862),(1132,131956831969391),(1133,95),(1134,127558852591799),(1135,127005875323022),(1136,1126034063570518228),(1137,1035891143059628115),(1138,85766269542459),(1139,1040455773703241894),(1140,102815478431883),(1141,9261130318940826394688),(1142,15503745190),(1143,134702188167317),(1144,137454323122290),(1145,102816149520523),(1146,12550799499),(1147,129207784546477),(1148,1085495067505434797),(1149,8892357570358467231912),(1150,123155772473377),(1151,131957099716711),(1152,106115154387086),(1153,16241320039),(1154,1053968769125048378),(1155,136355549806721),(1156,9224218816401341063338),(1157,9224241334399477915818),(1158,2040037),(1159,102816619348115),(1160,102816619372691),(1161,132505715417264),(1162,72543814318141199938093198),(1163,15033663581),(1164,1126029113016426669),(1165,131957301846188),(1166,1080987070167130256),(1167,4612231017210057261081),(1168,4611978786491785805853),(1169,517946946456313882),(1170,6494024117452704669832),(1171,37783433377478385054007338),(1172,4612231017210728341529),(1173,38690238463189494776291420),(1174,1126003273486385203),(1175,122059079401553),(1176,130307833036972),(1177,8966176069101918019757),(1178,2028404384168011861222355525255174),(1179,8596759265629327753272),(1180,54407565543407564495143048),(1181,1053968767111782428),(1182,38690238436167345779466269),(1183,563012083009683516),(1184,122059750563975),(1185,68723436568605),(1186,4464503913093844484121),(1187,3578961118364319481888),(1188,1053944579265749130),(1189,1049465169229701263),(1190,5030513005691547397458282919985184),(1191,6530723898583773839392),(1192,571996609764109536384279568406),(1193,596758433233301061579059953696),(1194,1116992773347090489),(1195,4665429614691450528371359934316586),(1196,7121280980950436905116),(1197,1085473625552003228),(1198,4722911482202070376473),(1199,128658296397914),(1200,1035896640617848925),(1201,68917073752787110309036226),(1202,1126029114626662539),(1203,75264044999739702894657693),(1204,129205167063182),(1205,1116999922856960055),(1206,36876591447815424003498039),(1207,123709554950289),(1208,127558852821161),(1209,12684992654),(1210,11409891470),(1211,6973445756352802979872),(1212,132506252443864),(1213,38690127778218153685532731),(1214,1094477525197996179),(1215,7084252354570109820987),(1216,8412710712439907877058),(1217,8855301946026721869968),(1218,74962293209726508034818248),(1219,9187505493132019597506),(1220,37783433413511580656353362),(1221,4280162589091381600311),(1222,1098997069220085824),(1223,136903694622889),(1224,129203757498507),(1225,132506252296390),(1226,131957167513787),(1227,1094477526070509718),(1228,74962034905765480810938520),(1229,9224466514380846350490),(1230,12953428128),(1231,1013431975439237276),(1232,4722929492202801815581),(1233,41376846295522778549416637165172351024),(1234,999907979330437259),(1235,133603213631638),(1236,1126033512673812693),(1237,7969714102104837243027),(1238,131953878589552),(1239,391847254589390873),(1240,1094498968359362743),(1241,100617461899411),(1242,562985691509047322),(1243,4612231017211601076286),(1244,4612217503663067455550),(1245,38690127764705705535979582),(1246,391845605321973785),(1247,4464404833902378024992),(1248,563012083009732682),(1249,1121528813870252208),(1250,423370802713542678),(1251,1094499511604994134),(1252,106115489833113),(1253,614091105900292577526392905928),(1254,69823878671839741628178578),(1255,1126034609567867050),(1256,460557220555862567430465732640),(1257,423370802713567254),(1258,16309272763),(1259,71335294362927738843119793),(1260,122059750596747),(1261,38690127778218153685532734),(1262,1099011914909311159),(1263,137455598461123),(1264,136905574064341),(1265,436899195794989070),(1266,68725584314397),(1267,38689980154724318236598334),(1268,61057026490673648194666635),(1269,8966176068551893532811),(1270,1085494518957400233),(1271,38690238350587407987572768),(1272,106114214789265),(1273,1121529364297031849),(1274,8892389111500186714283),(1275,38690238350587407785787421),(1276,100617260589203),(1277,100616656593031),(1278,106115422724249),(1279,4612217505313207337019),(1280,75264598429086809742188710),(1281,16309379294),(1282,41377110001477604666076760561070604320),(1283,14564352151),(1284,128658296397910),(1285,122059750981767),(1286,999910178085257351),(1287,123708011675801),(1288,8486502187386436911298),(1289,8634076137227065344138),(1290,9002857884217955819673),(1291,4501428942933745877051),(1292,4612235510914348630090),(1293,16712106073),(1294,132504104468625),(1295,116010759110803),(1296,136904701575337),(1297,1121523315976364201),(1298,9224493566767821938869),(1299,15503999111),(1300,9187523509178924023961),(1301,1121530463808970968),(1302,423368603488960537),(1303,1058472371169132749),(1304,71032878431577794735046850),(1305,1080992019110232231),(1306,9187568551774012211367),(1307,133053390708905),(1308,9224493566766748197045),(1309,9187564041576979701936),(1310,9187577552375861838018),(1311,4462635249165255837419295248351370),(1312,74961702850853658038632600),(1313,1121528814205984976),(1314,37783285812534644101070910),(1315,1126002723126591515),(1316,4464404833902377828377),(1317,4722659247085215547417),(1318,12282380423),(1319,604187585659796511622575030472),(1320,50031738748950),(1321,4353949547791886106646),(1322,531455546046693398),(1323,4612109407376003186762),(1324,3579091739248066830368),(1325,4722929486155488100384),(1326,436883250863095830),(1327,4501442453732627988506),(1328,37783285812532993759649854),(1329,38690127728669760617431095),(1330,409860003361636369),(1331,1085489020191482032),(1332,4722929468561154244640),(1333,68917073752787108832157841),(1334,6899906541816393212058),(1335,409875398537773085),(1336,1126033512673747122),(1337,4464643538426859544626),(1338,1053964372555694278),(1339,1085496167956553870),(1340,4464548950739855573017),(1341,12953428125),(1342,9187573055923462873301),(1343,9224466514930870689962),(1344,127005875159175),(1345,1013431975707648145),(1346,1053944579198648486),(1347,309521584070648515997811302488),(1348,41543303934557652608089443189505097754),(1349,409875399007510553),(1350,391848905870098457),(1351,900811744359817350),(1352,75264524655623515829674192),(1353,136904701657289),(1354,47832447057934),(1355,4665263730423954846023865942679640),(1356,596749969572003696644192960572),(1357,3468402267056396263453),(1358,8486502187386504020107),(1359,70730646949643193291464904),(1360,4612231017210325770269),(1361,873795096142897298),(1362,12281339927),(1363,616564265231199967617458257975),(1364,4612231017211802476632),(1365,38689869474259875979255870),(1366,4722884457306845331515),(1367,391847254186729489),(1368,1089956881932107809),(1369,1080990366889271354),(1370,75263601840979988619952188),(1371,1085495617328259232),(1372,36876591452328370553708631),(1373,4464548966684519170080),(1374,85217990074400),(1375,1085496718383251629),(1376,136905372786904),(1377,1099011912359174291),(1378,4243174525901812154442),(1379,436899197540114461),(1380,127005875314838),(1381,1085494518957547718),(1382,9039909001651069100186),(1383,423370804257071129),(1384,74962366992199753001500882),(1385,1094503917571096749),(1386,4611978786491987329056),(1387,1818747),(1388,127008761258150),(1389,75566792792319196128297106),(1390,1126003273486278795),(1391,100615717044371),(1392,596756016009306079611418329248),(1393,15772401851),(1394,1058452027854921882),(1395,1085496168560730313),(1396,8302030245248871440545),(1397,1080990369439408224),(1398,133603213631654),(1399,1117024664016519257),(1400,9187505488733100589209),(1401,136905372664009),(1402,47832514355238),(1403,75566792796825545340256426),(1404,842273746773524627),(1405,136903694917813),(1406,8228090130622240235674),(1407,134706416484541),(1408,7969754636150751019153),(1409,75264561576132710451806408),(1410,136905506881717),(1411,819754099772031030),(1412,1085496168560664777),(1413,127005875183751),(1414,9224466514930870706330),(1415,1121529911972421813),(1416,53199119357155448965939336),(1417,9224214307853508649130),(1418,12953542829),(1419,136905372737737),(1420,9187564043773922377900),(1421,75264192109764900800970802),(1422,1117025214578606253),(1423,1035949974650224842),(1424,4722884455657577889854),(1425,9224218816399394660499),(1426,8966135536155247419546),(1427,1126034609567867034),(1428,136354476007629),(1429,409875398806396960),(1430,851282596369686674),(1431,453136230334535913870138818642),(1432,127008761110663),(1433,127558852468871),(1434,136905574113449),(1435,4243188036150737166358),(1436,74961886894908745120989246),(1437,619043469044415206315850285190),(1438,517963990832963609),(1439,64877494820886),(1440,9039931538342447481026),(1441,8597218688320146620550),(1442,596757225045801650684908077250),(1443,41377109994087748048263459373711950018),(1444,136904030486741),(1445,1121528813870399686),(1446,9187505493132019638466),(1447,9187568541327712329888),(1448,134706416525492),(1449,1121529363693248692),(1450,136904768463029),(1451,9039467599401643900957),(1452,37783396492999086156800060),(1453,1013431976714305681),(1454,1116994970424639603),(1455,111611974123661),(1456,116009685147786),(1457,819708464737247286),(1458,4612122917624928018464),(1459,1126029664986939531),(1460,106115020095645),(1461,1126003273486254219),(1462,1121528814071316649),(1463,100616656527502),(1464,1126029112009703578),(1465,4612231007314720849945),(1466,1117015865373171770),(1467,1094478076094660755),(1468,4501523500931586908202),(1469,74962330121231253187780776),(1470,12214837311),(1471,4722803379867624931353),(1472,38689795484596856615600145),(1473,51384586785435164030238752),(1474,8412728729037172129949),(1475,564568668182813988854263464093),(1476,129207516110993),(1477,4722659250934311682077),(1478,1126002723327918234),(1479,68917073752772812697968785),(1480,819740898450972726),(1481,508960090515767313),(1482,122059348295819),(1483,8117409665079062012051),(1484,1085497816351326350),(1485,8744810655310883152070),(1486,7121294492848293650486),(1487,1067467474655035534),(1488,12953321617),(1489,4501442453182268006429),(1490,8117414157133615882380),(1491,96768164503687),(1492,8670879526440144044171),(1493,132502560841870),(1494,1126029112076886170),(1495,8892389104352958570638),(1496,1094503917571219669),(1497,6863008500583537836054),(1498,132502762373262),(1499,1049465169229701254),(1500,14564352146),(1501,1035927981263011974),(1502,75566534736071544861442190),(1503,1121529913046163637),(1504,127005405561001),(1505,8892389116999019921579),(1506,1126003273486385299),(1507,544755278406032920444406988938),(1508,409861653098897422),(1509,1103514961828012178),(1510,7158160950600714543242),(1511,9224462010781151740043),(1512,864795044317855900),(1513,873796744135131270),(1514,75566829861463123251609746),(1515,132504104640691),(1516,563012080190840849),(1517,15503646870),(1518,6161743979463571816470),(1519,564559297457987292908827525254),(1520,1085495065357689003),(1521,131957301944492),(1522,5030513005691547397458282919886880),(1523,136904768397491),(1524,14351864159359312551942),(1525,1876088),(1526,123708011577489),(1527,616563056637872157412197679264),(1528,132504104689837),(1529,6530723931569323991072),(1530,72846193324476700395323568),(1531,1121528813870399654),(1532,8412728729037776109725),(1533,564568668182836511250043895965),(1534,128657693171850),(1535,128108541304966),(1536,126458401448070),(1537,74962330121231253120090162),(1538,136905372827849),(1539,1126029114627170474),(1540,1126036812416835810),(1541,864744460675186720),(1542,48384350765111),(1543,131950053392449),(1544,1080966175620202523),(1545,9224457533572756381866),(1546,12214788186),(1547,1116958684795871261),(1548,1089968424253653008),(1549,1089970077414260850),(1550,1053965470590263392),(1551,68915929924028158407221394),(1552,702644561306411040),(1553,1121530463741853863),(1554,98967590600794),(1555,15503646896),(1556,1026919682899542184),(1557,36876480686282890522845210),(1558,12483739711),(1559,837768498281513018),(1560,56826413423925238221193362),(1561,9224245838549129494698),(1562,9224245838549129494701),(1563,864790096045736000),(1564,7084391996402309595200),(1565,824256599484997767),(1566,130307833077932),(1567,1085496168627437740),(1568,75566866831521260630401195),(1569,1126002723126616218),(1570,1040432129505370247),(1571,1094503917571063974),(1572,1094503917638443174),(1573,127008760193063),(1574,4612231017210325729309),(1575,14832787602),(1576,837764649587949706),(1577,1126002722790916238),(1578,85768417288283),(1579,34760196392146287500435482),(1580,9224218816399260442758),(1581,3579078222949948563482),(1582,4612095891077683453978),(1583,72846340947976033335263408),(1584,1008908581582118970),(1585,4612235510914348630042),(1586,9187577554024525258919),(1587,10469777501),(1588,5755960665082306428960),(1589,1089950282781990928),(1590,106115422920864),(1591,878308042290372780),(1592,68915893003516762278486159),(1593,1094478076094898346),(1594,1126029114627145915),(1595,14832705692),(1596,594282856235212888961625415822),(1597,4612194984015260254237),(1598,4612217505313006010430),(1599,75564800543959785789390982),(1600,8892375581457703600294),(1601,15503589511),(1602,96768365830279),(1603,9261310487122358526118),(1604,11812397191),(1605,127006613627056),(1606,1062978720112394410),(1607,1126032413766205613),(1608,4612235521361185701980),(1609,1080993115803181232),(1610,9039909001650465210507),(1611,9187568551774012203175),(1612,1121528814205984944),(1613,1049465722005487786),(1614,596756016009306079611686912194),(1615,9224218816401341038769),(1616,36876591447815424607707186),(1617,619038935351226216774823674024),(1618,106664910258342),(1619,136904701657257),(1620,136904701575369),(1621,15101149329),(1622,621516630368206037592755945606),(1623,1116992773347287094),(1624,1117024664621293736),(1625,123155503849561),(1626,8523422689434434756791),(1627,562985691509030944),(1628,12953395360),(1629,8597218681173321253006),(1630,136354475475033),(1631,436899197137412125),(1632,134702456807590),(1633,98416492470406),(1634,1117024664419237999),(1635,1053965468308422745),(1636,8929233021562488823895),(1637,1089999768120082543),(1638,72846193283931657754509480),(1639,1089973376687440038),(1640,37783433386478436409335867),(1641,1121530463943221474),(1642,9261355500028149792934),(1643,15637749902),(1644,19948530483311984024567814),(1645,1053964372085424266),(1646,4612235521359776063548),(1647,127558382452825),(1648,8634098642579342327975),(1649,75565021909394467344015494),(1650,105565330784319),(1651,7121262966551994310710),(1652,900812294585450633),(1653,616563056637872157411526312093),(1654,9224430480085597937803),(1655,3813541178470973675411761162067994),(1656,123159866613912),(1657,106115020071065),(1658,106114214731921),(1659,517963990832963606),(1660,132506923147406),(1661,4501523517975896342554),(1662,4501419935184466886730),(1663,4722929486155488034848),(1664,37783433413511580320776254),(1665,4722803382617142657056),(1666,11812544647),(1667,563013181447528477),(1668,9224489063168194543794),(1669,128106460790951),(1670,100616723611783),(1671,1067481767030948006),(1672,130305752514731),(1673,136355684065397),(1674,73148867559770622651990074),(1675,74962293200719305290121384),(1676,601696894284350885131875041344),(1677,9150675030637351862389),(1678,100617126486155),(1679,10470252679),(1680,106114684657806),(1681,16175112368),(1682,1040455772763635855),(1683,12282093703),(1684,124806650757288),(1685,1121530463741468839),(1686,9224466535820987424915),(1687,1121530463741468822),(1688,7489927583114235363354),(1689,549708246824753608893965942810),(1690,873795095136190603),(1691,138004951490731),(1692,9150666051479267508390),(1693,950361788171845811),(1694,136905574195431),(1695,100617462005907),(1696,133602945179814),(1697,9224453029973129003178),(1698,1026926829993599118),(1699,1116991675178483832),(1700,129204428611723),(1701,5050914272351927793952714355212432),(1702,1008869544892760086),(1703,1089994261569142806),(1704,9003105609138784846002),(1705,66528306159702),(1706,133049028091990),(1707,85772310077578),(1708,132504104689821),(1709,8634013085732770529418),(1710,12282380457),(1711,9150666051479267631272),(1712,128103306305670),(1713,129204428841126),(1714,8412557571359201657000),(1715,1085482419967197336),(1716,128658296504431),(1717,936845489248239752),(1718,1026919682631073959),(1719,8412526040113757872262),(1720,1090003059340124272),(1721,85772108529726),(1722,106115489947815),(1723,4280162597888548397106),(1724,9224430489432453767344),(1725,959382731724595378),(1726,4612194984015663161404),(1727,12953551017),(1728,9224286370945775779996),(1729,1058452577677959344),(1730,1058448727910523015),(1731,6936818042713054355603),(1732,109413689245831),(1733,133603213631623),(1734,8412557571358731862166),(1735,8412557571358731853959),(1736,1062978719843836074),(1737,102816619479187),(1738,4464630029828476837910),(1739,16711819465),(1740,936859786657513607),(1741,1121515065880944806),(1742,9187491977930661314694),(1743,1103498469489172659),(1744,1126002723126616203),(1745,6899906541816393212043),(1746,103915460018315),(1747,9224214310602354802835),(1748,846779546565165203),(1749,9224453029973129044138),(1750,15503646898),(1751,8523422685585472848022),(1752,5071196683164505292992440641339526),(1753,136905439903924),(1754,127006546411689),(1755,9224430507026048958607),(1756,136905439895721),(1757,1058472918978617513),(1758,123708011577497),(1760,1053941280395296874),(1761,12282306710),(1762,1126003273486409875),(1763,1026919682631098536),(1764,549472143847800858),(1765,10469466139),(1766,702613222875987982),(1767,481918149437243418),(1768,69518842897454580157906970),(1769,8486322025806873845894),(1770,133056611958907),(1771,10200997911),(1772,517946396499173398),(1773,8264843986837359870045),(1774,1008905284121591904),(1775,544755279439118145865691332752),(1776,8633913992795328405639),(1777,837755298705260571),(1778,102264782405655),(1779,12215058455),(1780,123154966257689),(1781,58337017233056073467568161),(1782,1035926881885814886),(1784,132506721845393),(1785,13087752347),(1786,576496490458308633),(1787,549472143847866394),(1788,8412728714190879137937),(1789,15033393248),(1790,554661217604986372478236524689),(1791,1008892084880941089),(1792,4722915986902753198139),(1793,1099011913835569335),(1794,123709823656081),(1795,78621188775968),(1796,75566608356406405606252714),(1797,132506722246832),(1798,100616455266439),(1799,837770148085809267),(1800,9224218816401206624403),(1801,9150666051479267491982),(1802,842259452384034902),(1803,111606604980283),(1805,1126029664986939565),(1806,37783396492990288990052411),(1807,616563056637872164009267445920),(1809,102816149545099),(1810,11812552843),(1811,1053944578527281287),(1812,12282364039),(1813,4612231017210392879163),(1814,797205857883873312),(1815,136905574064281),(1816,1121529913650503849),(1817,4722659249834733010976),(1818,562985691509096480),(1819,8117414155484147122209),(1820,75264524655624065786445995),(1821,37783433404501632085671978),(1822,132503232192598),(1823,594249002290346497887880003626),(1824,4722929497701635309627),(1825,1126029113016328365),(1826,563013731606028348),(1827,106664910258345),(1828,4722884455657577889851),(1829,4243192539750297198647),(1830,16644980855),(1831,564568668182813981154997411985),(1832,6752197464743073595478),(1833,4722897968105995878459),(1834,127006613626929),(1835,123700830019617),(1836,85767678861345),(1837,102265118662742),(1839,1917051),(1840,1982587),(1841,136355683164247),(1842,6973711533059362496566),(1843,8892384613396708196523),(1844,1004406083547275403),(1846,8929043849485605928986),(1847,75564948117910726198395034),(1848,67404698835511979269128346),(1849,9150287688078343987232),(1850,1067475719784079514),(1852,3288653839),(1853,9187564019033702752425),(1854,819704616043413530),(1855,119302850756663),(1856,977344347165614135),(1857,11409891467),(1858,66497856824778177679360139),(1859,9187564022883134308521),(1861,1121528811386904721),(1862,14564352155),(1863,819723307741085722),(1864,47832514355250),(1865,1121528813870096557),(1866,11342585991),(1867,58035413053035810242527388),(1868,1121523314097201318),(1869,11409866887),(1870,131948845293658),(1871,1049431081818857606),(1872,1491007),(1873,1116946039942357079),(1874,1121528813870031027),(1875,1080987064529297504),(1876,15436529783),(1877,1049461873043996824),(1878,1121530462668038296),(1879,95119165497486),(1880,102815948218510),(1881,96768432939147),(1882,7084369465204395212832),(1883,21270122626719080242988136606743134234),(1884,68916999808162835327156380),(1885,16242262139),(1886,1062978719642509451),(1887,977390528264626263),(1888,2596440612436604687426138247790617),(1889,1053965466362183771),(1890,9150404794861318774800),(1891,9187347847351838892209),(1892,1026921332435419304),(1893,79171347521552),(1894,1080949679992610877),(1895,85772310036623),(1896,131951865233435),(1897,133049296576598),(1898,4612231017210392879133),(1899,837737706519003150),(1900,2596388618048186549767325765558304),(1901,8264979114614571327520),(1902,8264573738418822373408),(1903,7083941572660381016096),(1904,4280162600086766542898),(1905,1089933785946128398),(1906,133051376918556),(1907,1007675),(1908,1089998115900416169),(1909,864726316786909198),(1910,436896996973273114),(1911,12214550551),(1912,436884902009765920),(1913,16617195854582279560451134473835200518),(1914,15571148995),(1915,75263860491747876582695066),(1916,6715051742027816812576),(1917,644064778654056477),(1918,544988885588303920),(1919,136347697217627),(1920,74959156740739995114332192),(1921,8966122025356365021322),(1922,4612231007314721300512),(1923,1103507265045233832),(1924,12483518599),(1925,8892109854235006476430),(1926,837769592356388891),(1927,66498483964537087903039633),(1928,136905372663977),(1929,534850549461091679044518412422),(1930,6678442016945168629896),(1931,873798942822842502),(1932,5030354530627025002664665278799904),(1933,977344347165614102),(1934,8264983604474263158880),(1935,8966135555946456694937),(1936,6752057803121543561239),(1937,9187451442787652133043),(1938,4612235521361185693788),(1939,1035883995898552411),(1940,136349106495504),(1941,16107135088),(1942,6973711527561804357718),(1943,136903694721205),(1944,74960116241692341310070841),(1945,1116978476005138460),(1946,7969952794534623781000),(1947,810742502202245148),(1948,16242229367),(1949,75264524660127115456823449),(1950,1080962878159519856),(1951,4464643554371925901368),(1952,123314123386407214983479362),(1953,1085496168627544240),(1954,128649974784093),(1955,73753441132048326315131060),(1956,1121529914053157045),(1957,9224430507024706805930),(1958,58032793268552887272210494),(1959,105561371533376),(1960,436899197472923677),(1961,136905507012789),(1962,864754356279836694),(1963,7084067686645966045206),(1964,1121529913449144499),(1965,864776896872185889),(1966,7084252339178893434944),(1967,132506721984685),(1968,864793391291850816),(1969,58035339130936131205513280),(1970,1026919682966642856),(1971,126456051982451),(1972,837755299107913761),(1973,133056611442774),(1974,4353823448651587272742),(1975,15704481907),(1976,75566829870479118196637864),(1978,1040455771689918624),(1979,85771571437601),(1980,136355146326136),(1981,9224466536920633409704),(1982,1094498969231794357),(1983,16107184225),(1984,1053944579600900150),(1985,132504104411281),(1986,67706967183899385264341088),(1987,6862468050484835098638),(1988,6862891391050576035854),(1989,3579060197555785957402),(1990,837768498281513083),(1991,16241868923),(1992,106115422855328),(1994,873798944970449034),(1995,70727916309038398219673632),(1996,869297544030847121),(1997,75566091820550744108662930),(1998,409861652897472526),(1999,105563317608481),(2000,102266796204086),(2001,85772108308513),(2002,1080966172666757142),(2004,810742502202146832),(2005,53332555817046),(2006,70729835211835304326545543),(2007,83571206004825),(2008,8892393589807892365464),(2009,409875398806208537),(2010,106114214764689),(2012,83572548124705),(2013,83572548182049),(2014,15436013658),(2015,8486186877131357364311),(2016,16643973210),(2017,136355548946544),(2018,1089975026156232870),(2020,864726316786909206),(2021,810746350761476216),(2022,869298643206905946),(2023,8633913954306984509462),(2024,9224430509226213490827),(2026,1008908579233275962),(2028,102262903144462),(2029,12483264539),(2030,1117019163908300858),(2031,1121529913449103539),(2032,136355684073591),(2033,133056612253882),(2035,1116994972639232050),(2038,73148645739437192012087358),(2039,1117025764601946224),(2040,1080990362393010288),(2041,1090003066655006832),(2042,9224430507025579335819),(2043,3579078211954563874838),(2044,8412715216040072102030),(2045,8892384612846214152361),(2046,1085496168560468137),(2048,106114483224733),(2050,58337017233059922631131160),(2052,75264561576132708438302900),(2053,702613222875987990),(2054,56523075042764573104979992),(2055,1040455770616176806),(2056,1040455771018895529),(2057,75566534713545849337888924),(2058,126459206115447),(2059,1058457525144404102),(2060,1080947480969617497),(2061,126454307151900),(2062,837753100084912186),(2063,702645111263797276),(2064,684600475714789463),(2065,4612231017210728382493),(2067,4612231018861271253048),(2068,1008908577555087382),(2069,1126034063570518211),(2070,4612231017210325721117),(2071,837755300987248698),(2072,85772108693537),(2075,9150454359204419666040),(2076,8929093430319905046642),(2077,564568668182777957857818312857),(2079,7158178974346951868550),(2080,1035949970488909958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577935,get4 s2577935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db26dfcb370ed9 0x262554c7711552 0x1daa04cc09d0272 0xbc2554c7671552) (w 0xc945544def8622 0xc0c7224e19807a 0x1ff46b887b91c43 0x13945928d089ae3)) (q (w 0x2c9613e860913d6 0x2b8c7f0883b1fd9 0x31a60948c689c8b 0xca472ec3250e79) (w 0xf5c10e891a9cd7 0xe84042822f191a 0x15b43354e778412 0xc943ae4e898cea))) (q (q (w 0x391401e8e1908b6 0x2a5c3f54e1993aa 0x3f84318856d0fde 0xf470c8e6b1f1e) (w 0x386468a8aa91ae2 0x116c16c4a97807a 0x386401e8a971553 0x34564ed8766952f)) (q (w 0x176a6b8c7170e89 0xc0c31885c712c2 0x34540b981771ae2 0x2a5c7358ad705ae) (w 0x3864554803d1c32 0x2cdc3af42d7807a 0x2a5e22d875c92c3 0x3d8a554cf4f0ed1)))) (q (q (q (w 0x34560b386d5024e 0xbdc17a827b0351 0x1bcc30287029ae3 0x31c0c181089c33) (w 0x3d3e302875e9c8b 0xbe27b1c1830289 0x19327b9c20704f6 0x15dc19b4d319a62)) (q (w 0x3d3c39e44c38986 0x3d3e7ae875e8aef 0x3d6a261c4c30c61 0x5cc3b34f5b82e6) (w 0x34560b98d149ebb 0x15da7c9c1730ded 0xf9403c4fa782e6 0x195400086730cb2))) (q (q (w 0x25a000c01b01ce 0x381c69840798076 0x266e304899a8cb3 0x1dbc59cc3251671) (w 0x1fec3f6856d007a 0xa4c0a64d3185ae 0x195e17f86569f6f 0x34c416b8eff0f79)) (q (w 0x1d544f587fe85af 0x1ef47bc86050bfa 0x3ade75b87aa9a63 0xbe417b8c131d2d) (w 0x315a74bc60b0416 0x1db43ae86d50232 0x30ac5044c57864a 0x332c49d848f0232))))) (q (q (q (q (w 0xf474b8c570c62 0x3a5e59284e7107a 0x12fc32a836d1e81 0x33dc07580e7107e) (w 0x1d9c3b6875d08b6 0x1bd63ac87630dea 0x68e0d181a50b2d 0x39c1b686730caa)) (q (w 0x103c67b883f01d6 0x12fc2468d68834b 0x1bd459c8a0908b6 0xdb65928045007a) (w 0x13d4006824b045d 0x15344b28c131b46 0x3a5c1b6860b0416 0x82e59284e705ae))) (q (q (w 0xc943db895f1555 0x182c7e8436d8f36 0x82c3af87bb06da 0x82e01e8b2509ce) (w 0x1da2038c3eb00e1 0x42a1b6c7670ade 0x18446a46f58336 0x1d8e03d8baa8eb3)) (q (w 0x1efc36d89171da9 0x259654b84be91ab 0x165c1bd85b104d1 0x103c22580a10b22) (w 0x20043f7888109c2 0x12242458f450f5a 0x2aec38b834509da 0x12344b24269897e)))) (q (q (q (w 0x16c601e83250ee2 0xbe42a9834f0355 0x25963058f73040e 0x9a422d8a090c61) (w 0x15bc34442699fc2 0x16c41344a978cd6 0xb4410584e712ca 0x1ed22d8c9d5053e)) (q (w 0x25944af8b2593b6 0x1d7c105832509ce 0x82e4ea85b1007a 0x1c541b7837b0819) (w 0x1fac67b844f089a 0x433c440d99ee 0x6943a987150003 0x11425f848b0912))) (q (q (w 0x1c2c000874c834b 0xd14276840d034a 0x12fc55d84890916 0x616c845b008a) (w 0x20d2c19d0291 0x61058fe1007a 0x2141eb8b990a9d 0x176a1a2c2090742)) (q (w 0x26e2206c48d0606 0xf448287571cba 0x1c5c6b4817689db 0x13b416c832908b6) (w 0x10343f74177807a 0x5dc7ee85c70ece 0x34720bbc20b007a 0x280c0bb440d8496)))))) (q (q (q (q (q (w 0xebc4c240018002 0x29d41e9835d06ca 0xd96092865882ef 0x1bcc3368e1d1101) (w 0x27bc3ab44ed8dee 0xd922edc45b0b63 0xf416c85db081e 0x27bc40043658416)) (q (w 0x82c16c845b06ca 0x1c5c3ab4365807a 0x1c2e5b288008bb7 0x12342d7830319b9) (w 0x261638b88808e2b 0x31c061840b0cb1 0x245c4d786cd01de 0x12dc4f78125097e))) (q (q (w 0xca44c2827f05b2 0xd9410580010b62 0xf416c845b007a 0xca459240018416) (w 0xd144af43658e8a 0xb5c273870306ca 0x19660e5822c8b63 0x157c58e49ef8496)) (q (w 0x9c451b80f6963b 0x43c0c1803e964b 0x10641af842d021a 0x2c9415880c30396) (w 0x3bc30a8917018e 0xc0c4df82cf0d7a 0x1d7c25b87bf0b5e 0x1eec3a283290f66)))) (q (q (q (w 0x16c41b2895f163a 0x82c000803d05ae 0x25ec501895e86cb 0xd942d8c7450f6a) (w 0x656b820b0002 0x287a105cb6b1ae1 0xe1c08740c18182 0x3b4c3d643658706)) (q (w 0x25ee40783d2870f 0x287e1928c570ebd 0x21b258ecc690001 0x287a429c70310a6) (w 0x214e08a8853024e 0x1d7c3dd887f11a9 0x3aec25b885304d2 0xa7c58e826985a2))) (q (q (w 0x2982429c001007a 0x1d7450487a9143e 0x4a422d84b70a2a 0x214c7f08001007a) (w 0x401e829f04d2 0x13b438142699fc6 0x214e2078c6289db 0xb5a46acae304d1)) (q (w 0x9a62738269068a 0x13b450fc0b715bd 0x401e88d504d2 0x13b60ce8dde84d3) (w 0x106a1b2c3651199 0x18244d88a71017e 0x1394134800104fa 0x287c820898491ab))))) (q (q (q (q (w 0xf42d882d908b6 0x235441b82690002 0x16c605e8d2c8003 0x61348a030001) (w 0x30da134c1730eb9 0x3d343af48d582e6 0x171c7d38630930b 0xec2948c3e95bf)) (q (w 0x1d8c6a4892503fa 0x9447cf815f081a 0x249625b803d1096 0x1da43b884e11311) (w 0x5cc75d85c70eda 0x259413d80c30816 0x3e4c06380ef1eba 0x2c762738f5b1f3e))) (q (q (w 0x2b7e01e8e6b15bd 0xf641f88bff0b0d 0x2b7c1b6808307f2 0x2c7425b884b04a2) (w 0xb5c0008f5d124a 0xfc60008173007a 0x3bc1f8827f0569 0xf47cf89251f26)) (q (w 0x3e4a1f8c2d70002 0xec46645879a6a 0x37cc50f85868077 0xfc44258d1504a2) (w 0xb5c00084b7007a 0xfc60b987648003 0x34c41a289bb0fe9 0xf43b783250fda)))) (q (q (q (w 0x3f8427382d70d06 0x123475b42d78002 0x5cc19287bd024a 0x1dbc3aa88030bf2) (w 0xb5c4ea8001007a 0x1eac76086ca85af 0x1eaa1a2c911107a 0xd143aa81731e32)) (q (w 0xc940b982d70f7a 0xb5e000803d0ede 0x389a1a2c3031b91 0xd3c1e9458783aa) (w 0x13cc3424925869a 0x13d42c149bb9396 0x37c6ec49cb89e6 0x2b7e0d98db0943f))) (q (q (w 0x2c760d381b11a71 0x7da56fc1ad15bd 0x7945b641f788a6 0x10bc21d85a6964b) (w 0x2dae1028bba9673 0x2e663ec878d06d1 0x2f5262bc0e31bb1 0x2f561a983510026)) (q (w 0x18c2631c303127d 0x18dc3fe463191b6 0x236c6104c698c7e 0x343c2c44c2182be) (w 0x347646d900a9a1f 0x1fea696c8db1b99 0x1a3a698c6370c72 0x285a6d8c16f02ca))))))) (q (q (q (q (q (q (w 0x171c3da4a1791b6 0x3eec6f486be9b9b 0x33cc6f58ddc9bbf 0x1da26f4c25b1bbe) (w 0x38763e38df382e6 0x1ebc72ec1730ebd 0x1d840b586be9cd7 0xca442d4e979f3e)) (q (w 0x3ade0b286da90b7 0x3b4e36a81610d6d 0x27fa76ac16b0d5d 0x236c25f49ff91b6) (w 0x1ca4161885a897f 0x37c528485b8c7a 0xd741af84a09dff 0x3c662dc8a2a8943))) (q (q (w 0x299a7a0ce2d0b11 0x148c6124a678766 0x3de62ea87289e9b 0x3eee3b785c70ecd) (w 0x38027e3c40309b5 0x8fc3514e0191b6 0x18e431e876a9fa3 0x3f5e0c68cea9fa7)) (q (w 0x200a4c7c98f0685 0x236c2604c6998d2 0x3b560b28ed48983 0x34a27eec5c713fd) (w 0x61467990011972 0x3de67bc87b49fcb 0x136a240c8db0901 0x1d827f4c4030322)))) (q (q (q (w 0x55a6ffcf5b1bfe 0x3fae06e815791b6 0x1f82719c3011c65 0x181450b4feda02a) (w 0x271646d89c4942f 0x527ffc5d50e55 0x6547e3500382c6 0x57c3438dde9f8f)) (q (w 0x402e0c48686a00f 0x1dc280ac2c312a5 0x230646088030c86 0x31a2769ced51da5) (w 0x18f43af4c699a62 0x7ec07b4d318f7e 0x6dc7fd502584ee 0x2cee56e8b3a9ff7))) (q (q (w 0x409617b902505e9 0x2e9a819c9cb1521 0x6a45514ba783b2 0x56281ac129024e) (w 0x49c0d4415991b6 0x40f66398b0d00ba 0x410e39e81730e8d 0x1f1223fc8db08fd)) (q (w 0x49c0d64fff9ffe 0x411e68a8f1ca08b 0x3a62824c07302b1 0x6a41794e99839e) (w 0x2b7459d884d024e 0x411609490449677 0x1dc2825c2010019 0x6a2607cfd3181e))))) (q (q (q (q (w 0xbec6194fd3840a 0x13f2826c333046a 0x3a9c3e744fd8586 0x236c5164ea79efe) (w 0x215e46d8856945b 0xcda7bfc1650dbd 0x5cc3e6504da09a 0x41460b9872aa09f)) (q (w 0x31ca4f3c8db13cd 0xad2829cb0d00ba 0x17443ff5055940e 0x171439c50578b96) (w 0x56a82bd0570e6e 0x236c225415b91b6 0x57646d815c8897 0x12f2241c8db0905))) (q (q (w 0x236c22744bd91b6 0x114646d8450889f 0x1212226c8db0899 0x236c40e448591b6) (w 0x298646d8a60903b 0x296252bc8db14ad 0x236c2524a5991b6 0x26de46d89b6894b)) (q (w 0x298a4e9c8db13a5 0x236c6804a6391b6 0x2b1646d8ac49a03 0x2ab2502c8db1409) (w 0x236c0104aad91b6 0x5f646d817c8043 0x31f254dc8db1535 0x236c5904c7d91b6)))) (q (q (q (w 0x2aee46d8aba9643 0x394a555c8db1555 0x236c5674e5391b6 0x392646d8e48959f) (w 0x2912544c8db1511 0x236c7204a4591b6 0x3b6646d8ed89c83 0x3b021d3c8db074d)) (q (w 0x236c4ed4ec191b6 0x207e46d881e93b7 0x27da461c8db1185 0x236c59f49f791b6) (w 0xf646d803c967f 0x130a000c8db0001 0x236c40544c391b6 0x2e4e46d8b929017))) (q (q (w 0x363216bc8db05ad 0x368c82548db9b86 0x6ac0138232a0b3 0x343282dc27b055e) (w 0x36944554d0d804e 0x41762b786309b4b 0x2a7a82fc63b1001 0xfd42c48a11075e)) (q (w 0x187c54587a8953f 0x418e1ca8482a0c3 0x3bec1eb50658c32 0x21ac0af811920ca) (w 0x121c1fa84b50c3e 0x1e443dd8b850dce 0x2d1c4c34efb8fba 0x1e443ee8efb168f)))))) (q (q (q (q (q (w 0x12ca77dc3f5096a 0x1b9a832c3d700e6 0x1b243dd818d20c2 0x25e425a84d908e2) (w 0x200277dc3f51df6 0x2c5c77d876d0c7a 0x3bee5b48c1a962f 0x3c42830c11702b1)) (q (w 0x6e45a9c52316a6 0x40ae1a9902aa0cf 0x1d72518ca3109c9 0x28c2834c7ad0c7a) (w 0x40ac69e84f108da 0x41ae6f3844c9463 0x41b639d863d0e41 0x41be35b863d0d99))) (q (q (w 0x1b62518ca3111c1 0x1e6c570818d13ca 0x41c63d087ad0eea 0xcf426982210b11) (w 0x3f2a839c2550686 0x41542d3507584e6 0x148c839907520ab 0x41aa839c5d90bce)) (q (w 0x11c4229906b8c36 0x41c430384e520e6 0x1362838ca310c66 0x22ea55bc633156e) (w 0x134c1278bd7199a 0x24342f38523156e 0x1394838840b0b4e 0x2ade69e8a310c0e)))) (q (q (q (w 0x33363f2863d0ec9 0x41c63cc863d0eb5 0x199283bc0e3089d 0xc46c45079848a) (w 0x6ac69383d91b13 0x113a83dd05504fe 0x4283ec61b06d6 0x21c37b8279048a)) (q (w 0x4206205844ca0ff 0x41f41ec907f0b4e 0x148c83d872101c6 0x2c7c54f8a9d0d0a) (w 0x11b4229861b09ca 0x333483883fb20d2 0x41fe31e84710d6e 0x1a140af861f20c9))) (q (q (w 0x18f435b907f0a2e 0x41a4303863308e2 0x41fe666907107f6 0x187c28b868520c9) (w 0x57c666907107f6 0xf640398fd8a0cb 0x41ec83680e320fa 0x41942728b1f153a)) (q (w 0x2b840af907f0d9a 0x41a4666907107f6 0x18cc3038609156e 0x11b423884531462) (w 0x158c125871c9463 0xfec4c38c5f0b06 0x92c61b45638f32 0x2ade61f824f187e))))) (q (q (q (q (w 0x41c41fd88f9130d 0x158c31e8ab71ebe 0x178c2dc84f70c0e 0x12ca2b1c8bf1462) (w 0x16e47b844b382d2 0x88419e48f991c2 0x25e2518c2550b12 0x5a434b45638ac6)) (q (w 0x158c2db89e0956f 0xc5fe4563962e 0x181c5488cad1422 0x41c42b18b17117e) (w 0x278657984b5199a 0x158c4f0846d168d 0xfd425a8ccd20e2 0x159c127858893c3))) (q (q (w 0x181c2b189e11462 0x16d40e183fb162e 0x17a42db8b051e22 0x2ba41a14a31962e) (w 0x16dc518825514ce 0x2c5c2b189e10bd2 0x157c26385889463 0x95453e89a909ca)) (q (w 0x16d47888b051ef6 0x158c58b89e11462 0x131c46784a6898f 0x3dec12a8a670992) (w 0x2c1478885b51462 0x129e58b856313c2 0x18d2263cd2d1f11 0x13162b184a7098a)))) (q (q (q (w 0xa442d3840b20d5 0x39419f84531106 0x2e1418981c28993 0xd0c19f82550992) (w 0x100427285e320e6 0x18244e588751522 0x2c5c4f084c50c0e 0x133c23884d108da)) (q (w 0x772253c563094e 0x183426644c58052 0x85c0fd83410b12 0x23ec6f044c9842a) (w 0x774014822f0992 0x13365b6867d1a46 0x8b426488fb0419 0x348c5b684cd00b2))) (q (q (w 0x27d426985e88993 0x134626585e8899b 0x13322b1c5610bdd 0x63418e829909a2) (w 0x132410388bb0686 0x772266c4a70b1a 0x8b4117802920ce 0x129c2c6867d099a)) (q (w 0x8b44a5822e899b 0x157c0ff85850b6b 0x163433e84c9099a 0x157430644c9894e) (w 0x18d400983690b12 0x1344079846709a6 0xa6415a81d50bd2 0x2f5c51d84c91f8a)))))))) (q (q (q (q (q (q (q (w 0x24340c9824f1176 0x170421d8978899b 0x129c2c685e9099a 0x1b6c4de86bc899b) (w 0x13460af818d0326 0x243426585611fc5 0x3bd4253858d099a 0x29446f1467d8a2e)) (q (w 0x63430f88cf82ae 0x13443a248fb82be 0x1abc4f286cc89a3 0x134420788fb01c2) (w 0x13462538193031a 0x19f450884951c2d 0x11b43d686d90e86 0x12d41fa8925099a))) (q (q (w 0x13443cd84d1031a 0x134618488ba899b 0xacc6c780f30022 0x27cc4868d65056a) (w 0x93c264467d97e2 0x129c2c684cd0cfa 0x18e438e44c98326 0x341c3d344cd9e7a)) (q (w 0x1cd453787a68cfb 0x23ee31c87b90dca 0x57c47d861f1ae5 0x23ee0c984c9031a) (w 0x1b9a4a5c2072025 0x1940a349a9971e 0x28c60b4815a93eb 0x321a516c1191459)))) (q (q (q (w 0x29f628b860b164a 0x2b042b084e910c1 0xa3439b87910fba 0x55a548cf390a2e) (w 0x2d2426b4ae9822a 0x1e443ee8b4d025e 0x2a2c3dd4b17896a 0x33ac23886e70d92)) (q (w 0x1e443ee8b1709b6 0x56a58bc4b50c52 0x1c4c3a94b2580e6 0x1cdc3c887dd196a) (w 0x1b2479c87a9051a 0x2d1e146873710e6 0x1b9c62fc3071001 0x35ce72a8334999b))) (q (q (w 0x1b9c5a3876d199a 0x1cdc314861b0f22 0x3ce458b815f051a 0x34dc6a54b478f52) (w 0x1cc40e4ccd8426 0xa3439b88df1a97 0x37846668c8a9bc3 0x2a443b68791117e)) (q (w 0x1b24070828d0e6e 0x2d1c0c681870316 0x1ea479c8b1702be 0x2c5e66085e89523) (w 0x2d1e3a98cb71001 0x2002548ca911c99 0x333654887cb091a 0xf9c0b8861b0982))))) (q (q (q (q (w 0x2a443e58ac10ff2 0x378679c86a90f76 0x11fa6f1cb17199d 0x32442ab855b0736) (w 0x1f6c2f485ad1002 0x11456087f90c42 0x1cdc622866d199a 0xe5452b4045851a)) (q (w 0x110c02287ba8ab7 0x332422a8de11e72 0x2a443e584591cc6 0x60c4d5404588a6) (w 0x1140778bda8887 0xa3439b8cc91e72 0x325c15a40459522 0x295e15c8bdb1357))) (q (q (w 0x3ce40eb8cb51bc5 0xcfc0af84a49923 0x1f746458c191142 0x1db454887cb0f22) (w 0x114c79c828d0e6e 0x1e443ee8c90996b 0x32d414687370eda 0x322c79c4c919c9a)) (q (w 0x1db464887f9049e 0x324614687370f22 0x1ea4022870b0f75 0x2a443e58c9102e6) (w 0x1c2e59288de808b 0x34f2548c27b1b0d 0x151c2744c919982 0x3ca65ac3d50a22)))) (q (q (q (w 0x19ba660c0030016 0x19ba211c4230156 0x162a051c42b0146 0x8744e1442b8a42) (w 0x157c64c4cc99486 0x361e0228630999b 0x12f6320845b0979 0x37863b68c190685)) (q (w 0x37826f1c12502b9 0x37860b9815f02e2 0x2e1270bc63f0c61 0x53a72ac4d71f8e) (w 0xee426c4e63811e 0x27c0a183408773 0x37841fb87ca8287 0x50c12c8efa9ebf))) (q (q (w 0x3d7c52084d90722 0x2a0c72a898704a6 0x1f2c0af87910fba 0x17b401e41439bc2) (w 0x50c0b486a884b3 0x18c20a1cab10d92 0x4943dd4ab19cc2 0x3bee0af8cb89cab)) (q (w 0xcb437381631831 0x306a60cc15f0686 0x86460c8cf3048e 0x50c0af8343067e) (w 0x50c0b7876c8287 0x5944d446a98d52 0x1aa43c881430eda 0x1aa66f087cb0fba)))))) (q (q (q (q (q (w 0x1b224d4c00b1a69 0x50c3b686a902d6 0x1aa6070844c8287 0x1eea020c3910081) (w 0x3aec3184c198e2e 0x3d7e439803c9a6b 0x32d27c4c3d10461 0x1db265ac2250446)) (q (w 0xfca7e3c40b1c06 0x75474d4fd983aa 0x8041888dc50366 0x236c100c63303f6) (w 0xca439e875b0eca 0x1ec7584fe3906a 0x36846ab82f8a027 0x80631981fb0402))) (q (q (w 0x117414c8e031b7d 0x2d847ca86b718b2 0x3740ea875d0c66 0x1d7c1578201186e) (w 0x1d6c194873d0ec2 0x316a62cc8350396 0xca439e8b371f8e 0x114c22d898c98b7)) (q (w 0xbe436a811518b6 0x31641028c9520b2 0x1d9406e82af0402 0x18cc194873d0eb6) (w 0x72c3b0875f0eba 0x18bc34b4201906a 0x236c5da8eb10ed6 0x1cf43b28205010a)))) (q (q (q (w 0x1b5424788350652 0x243c0d3462f9fc6 0x1d6c0ea82010c5e 0x1d7c41a83290e7a) (w 0x2140d542018ec2 0x1132487ce9b0c5f 0x1db435b840f08ba 0x1d6c5e9827d1056)) (q (w 0x20d4194873d0c52 0x1d7c15980dd0eba 0x80433088350572 0x8063b083290e7a) (w 0x198613d80b705f1 0x1a5c4c6c1690d6d 0x316e13d8da698b3 0x34340794da78c66))) (q (q (w 0x80625a82009b7f 0x1bda509ca1307b5 0x81450980871b26 0x1cf441a81cb0402) (w 0x33543304d938652 0x1bdc13d8da90562 0x2bb40dc8e9b1d06 0xca439e88350396)) (q (w 0x364e1b58d9319ab 0x9ec15880dd08a1 0x103c31480870dee 0x81441a8aed0eda) (w 0x2cba158c3290e7a 0x23343b3802f09c2 0x335c66d8a1310c2 0x1da42748d930562))))) (q (q (q (q (w 0x103c66a8205040e 0x1db410086290c4a 0x1cf441a81cb15da 0xac63af875d0652) (w 0x368c0948def186d 0x8ca597c3290e7a 0xabc6b2822d19da 0x2a2266ac60b040a)) (q (w 0x3dcc2724a89892a 0x75c5b080b71362 0x18246c58aed0dee 0x14441ca895699db) (w 0x21c01781f307b6 0x18b431281d51d36 0x13a43b4876d0402 0xca439e883519da))) (q (q (w 0x20d41118d3e92af 0xac4194873d1872 0x364e2ec8d169873 0xacc5ff82291425) (w 0x8046c9876f1632 0xca439e81fb0562 0x364e3ad88351916 0x13846c989270ed5)) (q (w 0x7cc61c8c8b0ece 0x20d431686250eb6 0x1dc437b87690eda 0x308c14c8a34924f) (w 0x1db43b58b590ede 0x317261cc2fb0ee2 0x1cf453686d50232 0x21e262ec8350652)))) (q (q (q (w 0x3b4c2c4811907ea 0x86411080730daa 0x317461b8bb50622 0xacc3af81d71872) (w 0x249c3308da911d6 0x2f4c05b80ef0ee2 0x1d6c3b489570dee 0x1cf467680dd0562)) (q (w 0x21e641a875d0652 0x81c3308d0d0ded 0xca439e88790c16 0x80431a4879906a) (w 0x55402f82f091d7 0x1cf431686291872 0x1db427081c50652 0xc82041558ece))) (q (q (w 0x814042883511be 0x80443c83290e7a 0xf5c03880628c5b 0x1d8c122862d20c6) (w 0x1d7c08c849502aa 0x2b8c3b488eb0c12 0xabc59787710daa 0x23d4042823311be)) (q (w 0x1cf43128879040a 0xac410088350652 0x1dbc2d78d7680e3 0x2b8c3b48771192e) (w 0xad41318d65176a 0x8043b289d50eda 0x1c45ed87670562 0x8140428233106a))))))) (q (q (q (q (q (q (w 0x69a0aac3290e7a 0xae415a81d504f6 0x1d7c62686d48403 0x1c40aa82008563) (w 0x20d4194873d0eb6 0x5561888a9080e3 0x11fa316c60b16e1 0x75c2884835881e)) (q (w 0x23ae0188a1290f3 0x18c2493c3dd1575 0x312c22845fd8bfa 0x148c2f34957855a) (w 0x2cbe2078cbe9523 0x2a425b8caf11e21 0x16342f681b916a2 0x12d443e4a918a46))) (q (q (w 0x312e24a88c29873 0x28ae28b85611455 0x41a42298b3d13c1 0x303c460847120de) (w 0x230262ecd3110fa 0x12ba65fcc5d0bda 0xe5441a4ced872a 0x32fc2908a111a62)) (q (w 0xfd44bc84871582 0x27848388c390c32 0x317443e88c1181e 0x3b42284835a0d2) (w 0x23063058ff490fb 0x2786006800717bd 0x2f845da4bdf99f2 0x2cac3904be1848a)))) (q (q (q (w 0xda45218a2e981f 0x3a42521cc05101e 0xe5467d4c3984ce 0x32fe28b8ef498bb) (w 0x1c267cc2c11bb1 0x20d43184d31864a 0x364e2fd86309aef 0x233e68e88cf0e89)) (q (w 0x1d843958df50d7d 0x15bc3e34def906a 0xca42ff86309ee7 0x3e561228c348bff) (w 0x4132525c16b1495 0x49c0a94fc7840e 0x3fd60b18a6e9fc7 0x2f6a826c0ed02ad))) (q (q (w 0x11b4293505981ba 0x3abe0ff8eaea0c7 0x2a32832cd450461 0x5ac31983331026) (w 0x419e1a188349027 0x3c0a621c6331885 0x55a4fcc27d13f2 0x16c40a944498892)) (q (w 0x41a66988d769e07 0x18cc14c82910b49 0x18cc0ff8f4aa0d7 0x35fc651833c9e97) (w 0xc24651cb150c66 0xc34805506d8382 0x41be1fc8588a017 0x18c2838c6091619))))) (q (q (q (q (w 0x2afc37f5073908a 0x38f41168bc10a06 0xd404e4abf840e 0x3854708507b80fe) (w 0x2b7483d907d90da 0xe4722507f84a2 0x3e54671886d1b8e 0x1dd456e8c3320fe)) (q (w 0x94483d8e150f42 0x391431981ae9c8b 0x39640af86870eba 0x6be0af86870eba) (w 0x8b41de82071261 0x1bfc01c81e9013e 0x1d740b286d9061e 0x57c0d782210686))) (q (q (w 0x6be128858b0b12 0x9a2722c34305b1 0x6bc203879d143a 0x6be128815f1c8a) (w 0x57c0b583430eb9 0x6be0d786bb04a2 0x3d7a134c1730f39 0x5843ce86bb096a)) (q (w 0x18e436c80e502ce 0x6bc72d87a70f5a 0x27c463686fe835f 0x6be0af81af1f32) (w 0x3c3a50ec6710f35 0x395c3ae4e45893e 0x6bc3ae8269035e 0x21dc5c28468835f)))) (q (q (q (w 0x104c0b7875c84d3 0x4220d7c1af0d36 0x3cb2209c03701e2 0x371443644698622) (w 0x175c399487780f6 0x155c3d64e578f4a 0x396e0d789769cb3 0x3a6410283770351)) (q (w 0x182481282f716ee 0x224c229817c96ef 0xddc70a85ed0db2 0x3944228e990a3e) (w 0xf9c2604f0f9d52 0x2a8c121869b1e5b 0x3c3c37f81fb1b8a 0x6bc240840b161e))) (q (q (w 0x45430486210c36 0x2114393828d16ee 0x3943ba87a11d52 0x18a430d81af12ee) (w 0x270a5bbc79b0f3a 0x114c1ee8f191c7a 0x1e9c0d784bf0982 0x2114754861b16ee)) (q (w 0x2dde3ce8727051a 0x1e745bb8fab0f35 0x55c08a902496ef 0xcd415182fb1e1f) (w 0x1824314861b066e 0xa343d081af0a3e 0x3d7e5618bb88547 0xb042f684710d75)))))) (q (q (q (q (q (w 0x6bc5bb82a3066e 0x211475486290c36 0x30ca151c0e50e4e 0x2dde0fd830b0482) (w 0x73c74c83d120c9 0x1dd431a8b770dfe 0x3d4c7ccc6090f42 0x1c9c14682a30eba)) (q (w 0x3eae0728ea9108a 0x41fe184830b0dfd 0x40945878e8d1609 0x41fc30487a11f32) (w 0x3aa47d5851f2107 0x394393828d108a 0x38fa151c2a30eba 0x137c0f9889316da))) (q (q (w 0x38c46538bc11cae 0x211475486210c4e 0xa8c11a8727051a 0x2b0c45881b49c7f) (w 0x3eae2dc827716aa 0x224c72b8c7b1829 0xc4411086d9117a 0x7ec758887705f6)) (q (w 0x1a6c5d38fab0dfe 0xa8c11a8775047e 0x420c3ae86090c6a 0x2114393828d1c7e) (w 0x3e527d5c0e51d52 0x10b45fa50859d26 0x421437f8b0f1e32 0x1dd464c89c3076a)))) (q (q (q (w 0x8c25fac6090f42 0x3eac5df85030106 0x2fd43d3823f0d36 0xa3471f90830eba) (w 0x8d407288450e4e 0x39c2843cea90546 0x140c436884d0b62 0x21dc116807b0622)) (q (w 0x421c37f81fb1d62 0x8fc7d5869b174e 0x420c3ae8bf50f4e 0x211475487750c6a) (w 0x394393828d0c12 0xa3671f82a3046a 0x14da151d07f0679 0xbcc0f987ad0bea))) (q (q (w 0x271c26f82770c12 0x2efc27187a51cb2 0x17d4318453781ca 0x33945d3c7ad10ef) (w 0x1e9429b8309106a 0x3945df89c709c6 0x15ac5d34537851a 0x2e9e7cc88350f4a)) (q (w 0x138c1038f4b1a85 0x18d47cc8ce5174e 0x15c40728609051a 0x18e43184ba78a6e) (w 0x1eb25fac7ad0bea 0x18c43d28e3f8bea 0x271c6534e599c62 0xa3441a8ce51cb2))))) (q (q (q (q (w 0x1eb463e87a4938f 0x3947cc89c69cb3 0x191479649c78a6e 0x87445e8e588c8b) (w 0x3e640fd8aa319ca 0x271c37f90251b8a 0x1e843ba8537174e 0x14de0728609051a)) (q (w 0x385a4e3c32b0e4d 0x1eac71f87a50ad6 0x14dc4e3828d0f4a 0x3df478182f48a6f) (w 0x324a5d3c60904ee 0x2f02649c221043a 0x1bfc70bc1cf201e 0x2e9c10388bd1926))) (q (q (w 0x39429b84e31406 0x6bc5f245378ae2 0x38fe3ae8ce5106a 0x39661468ce50c61) (w 0x131611784c50459 0x1e8c2b686391439 0xcac29b828d0f5a 0x11bc7f445378e4e)) (q (w 0x39c629b87a8943b 0x3dac781c56b0c61 0x114c52d4f2d8f4a 0x326a52dc835035e) (w 0x2bdc37f8f4b0432 0x28842f485ed139e 0x22fc3cd879d14b6 0x18c42b687a30c6a)))) (q (q (q (w 0x81c30587ad070e 0x20d4072828d1e5a 0x39c4448858d19ca 0x56403983f294b7) (w 0x3dae0ec8e9a9937 0x1dd47ccc60b1f8d 0x163452d8f2d035e 0x20d4672875d1ce2)) (q (w 0x2fd252dc0e5051a 0x271c3d2856b051a 0x350c6dd84e697eb 0x182c5bb820720fe) (w 0x31e475e4e718eea 0x21b46c080851156 0x2f1431a8f6b1c2a 0x81c2b88d43175a))) (q (q (w 0x139c3ba860b16ee 0x182c3ba8b771a86 0x2fd429b8e71040e 0x14de52d80e50ae2) (w 0x8c42c583c70a19 0x296e0d783229157 0x1a4634883c50b15 0x18c25fac2291865)) (q (w 0x34f43d54c799412 0xf5c31982f29ce3 0x2c643428223044e 0x6f414c8295101e) (w 0x39c45608b51086e 0x142c3d0877501ca 0x14dc3d387ab0a2e 0x1bfc4e78d3c96a3))))))))) (q (q (q (q (q (q (q (q (w 0x2d443058c8f040e 0x14dc3d387ab194e 0x2f943ae4b5181ca 0x8d41278ce517cb) (w 0x41fc44890269ce3 0x394289857d1866 0x14dc3d3828d0eea 0xf2c2844f2d8bb2)) (q (w 0x81c30585530c6a 0x6bc7384fab81ca 0x14dc3d386370bb2 0x2f047968faa9ce3) (w 0x182c103854d1ce2 0x382461f4e7181ca 0x2b7483e4e098b0a 0xc8c3ae4f2d88d2))) (q (q (w 0x6bc7d5c235049e 0x3f1e29b87a70e4e 0xa347f4c8910bbd 0x22ea807c6370bb2) (w 0x1eb48079027a0fe 0x403e29b87a701ca 0x162c83ec3c70a11 0x8bc5e0900f0a26)) (q (w 0x6bc7d585370f4e 0x3eae29b87a70e4e 0x6bc3ae88911241 0x3a8481389218bb2) (w 0x3fec3d68f2d0db2 0x39429b87a71906 0x9a60c382689e5b 0x3cb417288bb1fd1)))) (q (q (q (w 0x1eb431b85d9051a 0x3fec37f8c3f0a26 0x3940fd85370f4e 0x35547388fab1f8e) (w 0x30fa5a8c7ad16a2 0x18dc10381fb126e 0x36da49bc24f0f5a 0x162c61f8db78c16)) (q (w 0x13142da822f036e 0x408c3ce4e71849e 0xbec1868dbd0db2 0x24dc162833d0d76) (w 0xa34393824f1ce2 0x1eb429b87a701ca 0x81c5048e58926f 0x39663d6863701ca))) (q (q (w 0x16d40db8f99187d 0x6bc3ba8e59098a 0x18dc29b87a701ca 0x22443ae8ce50f5a) (w 0x8d452d4f2d8bb2 0x1c9c49b875d1e5a 0x24de5a883870f52 0x158c2f789a30f39)) (q (w 0x301c2a689cf0afa 0x8d43d087750c16 0x158e63c82071c7a 0x162a4d1c7ab0f4e) (w 0x16d41178b6d1b6e 0x14dc3d380e5098a 0x296c1038c7894b7 0x33943ae89a314b7))))) (q (q (q (q (w 0x3941468727106a 0x1eac5a883870a6e 0x2db415149a3926e 0xa8e738824f040e) (w 0x39449b87ab1346 0x24de5a885370f4e 0x14dc3d382a301c9 0xa3452d80e48547)) (q (w 0x1eac1518ce5106a 0x1d742b187ad0b5e 0x1eac151883519ca 0xe1c5a889370b5e) (w 0xa3407287270f5a 0xa8e3d485370f4e 0x33722b1cfc70f55 0x11a43ae86d910ba))) (q (q (w 0x158c61982fb20fe 0x1dd43d683871aaa 0x273c69e87ab0372 0x1e9c2738abf0c16) (w 0xa8c27482070a6e 0xb0c4df42a381ca 0x158e28b8b18870f 0x132443a907f067d)) (q (w 0x18dc31d87ab0f3a 0x148c4a6485d906a 0x1e9c3d6885d035e 0x21d63ae80e50a6e) (w 0x81c3d28a0910ed 0x41fc28d88778b6a 0x217414682d1113e 0x39429b87a70f5a)))) (q (q (q (w 0x185c2978482913f 0x13142728c40926f 0xcd444882351a7a 0x6bc29688750666) (w 0x1eb442e82a30c12 0x39417d85370f4e 0x131243ac89f0eba 0x1eb442e81af129e)) (q (w 0x1d7417d85370f4e 0x21d43d28207113e 0x3df418f489181ca 0x224431a84e31e96) (w 0x394151860908d2 0x224643a87a5113e 0x224412581e90459 0x39443a87a5040e))) (q (q (w 0x1e9c29c85370f4e 0x248436c48758a6e 0x146c3d5907f08d2 0x1e9c07287a3118a) (w 0x21da448c7ad0a6e 0x1eb442e828d1c7a 0xa6407285370f4e 0x14e444884f910ea)) (q (w 0x8c2146c5370f4e 0x18d45d385032092 0x81c37f81151a2e 0x1dd47ca8c33204a) (w 0xa8c30487a1035e 0xa3407285370f4e 0x22ec72c4539938e 0xa8c30487751866)))))) (q (q (q (q (q (w 0x146c3d5828d01ca 0x14e629c85370f4e 0x14e42fa8d790f49 0x1eb415186090eea) (w 0x2efa29cc28d01ca 0x3e546bc86ff09ca 0x1dd429c85230a2e 0xa8c30485370f4e)) (q (w 0x139229cc28d01ca 0x2efc2fac2f3040e 0x21d63048e3d04ee 0xa3407282a30a2e) (w 0xa3629b87a70a72 0x8d4146824f17c9 0x21740d789c70a72 0x39429b87a70f5a))) (q (q (w 0x14e619187aa851b 0x3c642dc8f5f161d 0x38f412782351c7e 0x39415185370f4e) (w 0x1eb442e81af12ee 0x1d7467280e5046a 0x21de29b87a7049e 0x8d43d6885d1cb5)) (q (w 0x93c3ae8ce501ca 0x14e242ec5370f4e 0x1d7443b885d10ea 0x1e9c39381af049e) (w 0x8d407282a30a6e 0x1c9e7338e088a73 0x49c3cd89e30db1 0x21b4750879d05f2)))) (q (q (q (w 0x1cc47a8e0b109a 0x81c116822f0052 0xa8c304828d0e4e 0x14e429b87a70eea) (w 0xc3c614402981ca 0x1bbc38f40e58622 0x12c337428d8652 0x2a6c38680a70842)) (q (w 0x55c0ac801b074e 0x130425f837d022e 0x6c0fa8934814f 0x55c0ac8dcf0092) (w 0x1164339401b8652 0x33dc39441f588aa 0x32dc18d8dc88547 0x10861968d768637))) (q (q (w 0xf861f083e51145 0xf5c1ec83830ae5 0x1e346758c6887cb 0x267441a45378fb2) (w 0x19be2368ca88a73 0x1a9c372900b0ed5 0x1f240b8816702e6 0x1c363ec8d8c8ddf)) (q (w 0xb7c15a47278396 0x1ff441d8a6085bf 0x36446988ff30ff2 0x1dac16f899b09ce) (w 0x1c9c1858221042a 0x325c60142df83ae 0x1c340fd82f104c6 0x1e3410590710c16))))) (q (q (q (q (w 0xb7c0eb81d50396 0x2c8464b8c688417 0x19d4094894b0fe2 0x82c3f480bd05da) (w 0x75c27387f903aa 0x19d2176c2df18e6 0xbb2386c1270252 0x1f646c682b503f6)) (q (w 0x35d46d442ed8396 0x328c4d5803c8e4f 0x1c9c33a805d18e6 0x82c176861f1a62) (w 0x1f640eb81d505be 0x31a401e420b8572 0xbb601588de85bf 0x164119807b04c1))) (q (q (w 0x34c40b281568fd3 0x22b479e485d8ed6 0x1c34372885d0612 0x45415981cb03aa) (w 0x21d610580dd05f2 0x20d43b5816f10cd 0x1ec11a8c1f0d4e 0xabc119822d20b6)) (q (w 0x1e3417d887504de 0x219e10586610fb2 0xabc119805720b5 0x1e3443382f305ee) (w 0x217437248678416 0xabc17881150e1a 0x82c68680dd0466 0x34346d48675010a)))) (q (q (q (w 0x3b4442e48758416 0x3743ec80e50dca 0x3134372485d8416 0x217410c8f3d061e) (w 0xbec17082b30396 0xf43fc87b910ea 0x18cc30487fd18d2 0x18c242ec7fb10ce)) (q (w 0xb741038dad1076 0x219e42e8d31106a 0x75c5b084e51361 0x21de102820715da) (w 0x219c184890113c1 0x3fbc0fd87d90f1a 0x82c43b87f90bf6 0x219e42e82070fe2))) (q (q (w 0x219c11482251949 0x2f32433c85d0f1a 0x82c3c682050452 0x404441d90689123) (w 0x9ec1378d65183e 0x7ec3ec82310566 0x17ec2748fef0f1a 0x1fc410588770ff2)) (q (w 0x224642e8891040e 0x20ec33a872720d1 0x219c44881d703aa 0x1fe42fd8fef040a) (w 0x81c3f8820b10ee 0x198433a485d90ba 0x82c3048d8b10ee 0x1fc46c987f890cf))))))) (q (q (q (q (q (q (w 0xddc5e9489190ce 0x20ec0eb85110566 0x219c3c684e91122 0x343433a48918416) (w 0x82c103860b0cc2 0x20d46988890913f 0x1fe43d385cf113e 0xa6479e486790ce)) (q (w 0xacc0e58d2b0e4e 0x82c3c68bd30cea 0x8aa393c85d162a 0x359460f8d7f05ba) (w 0xb401382b304de 0x1e3458a8727000a 0x8ae433820b0fb2 0x1dac698816f02b5))) (q (q (w 0x1cc03d8c1f0d4e 0x1f643c68233045a 0x82c06e82050016 0x1c9e159826f0456) (w 0x8aa433c0850455 0x1b92433c86711e6 0x86479e8da31716 0x81417d8867046a)) (q (w 0x20d439381cb0456 0x81443a8d310ed6 0x410417848678456 0x34ac79e8c950612) (w 0x75c0e58867162a 0xc1028727055e 0x82e105885d0456 0x25ba115ceb70ebd)))) (q (q (q (w 0x12d41fb808307ca 0x1c9e25a83f709b2 0x219e41f8eef089d 0x21d63aa82c30e79) (w 0x18c2448c1190dc5 0x50c54a489f8b92 0x4943a848c58e6e 0x3e7c3b048f38f72)) (q (w 0x24862e88e009203 0xd0a49ac6211c75 0x2f024a5c33f1d8e 0x118c83b494d8496) (w 0xe261c4840892ef 0xd1c1a585350f0d 0x26761c785268a6b 0x268e80485e70372))) (q (q (w 0x12fa4d5c55d1485 0x290e3d489c788b6 0x296e1d082090aa5 0x18dc3fc84a70ffd) (w 0x37547814a618c72 0x1d4c19480450fe6 0x1f2c0c986c89537 0x2c8e05b8b22957f)) (q (w 0x81c11781e507e5 0x2e2e0788e5096a3 0x3b3a5e6c08316a1 0xe444c04be5817a) (w 0x398a1c8c109021a 0x116c40c49818126 0x301e2a083d49807 0x3ca619cb1501ed))))) (q (q (q (q (w 0x9bc6194c41820a 0xb741164c33921a 0xabc61982471afe 0xd7c1c78f229867) (w 0x9bc13e8db30a4e 0x31e612280f6989b 0x339613789ef045a 0x5ac3be8e2f0d61)) (q (w 0x34c40ad86f71f26 0x9ec0d580dd1866 0x6ac1ad8d9f00e6 0x7b458d46b184f6) (w 0x1a247b285fb09c2 0x240c63a82330462 0x98c31988ed0cd6 0x19b40d682af04de))) (q (q (w 0x6ac1a7868b04fa 0x1e620d5c6b104f6 0xbac11945fb8c76 0x1ac41578b1b8c6a) (w 0x20ec55841ab8356 0x20d4698824b1e72 0x34342748f652022 0x9f41f98e2920ca)) (q (w 0x6ac69382af04de 0x173c02241ab921a 0x2a0c0c58e1e8d63 0x182c6094a83970a) (w 0x30ce7d787ce9827 0x134e1ec84d31229 0x8ca6aad0190f91 0x2140d58205055e)))) (q (q (q (w 0x4a44fa41ab8356 0x27d60af8dff1096 0xf521f8c3f10f85 0x237c6264d79876e) (w 0x313610280851d06 0x10345da890d13c1 0x3c1378205010a 0x75c51a4c4d989a)) (q (w 0x367e0d582b89b27 0x2d4c15c8daf192d 0x6ac137827d01ee 0x3ea407487b296a7) (w 0x934123885d0f86 0x2c5413786671946 0x93c19e833f02be 0x348c42a485d867a))) (q (q (w 0x328e16e824f13de 0x17143e884ff1b81 0x34a47e58d5f1a86 0x18cc07b871d1836) (w 0x91c32c44ff84c6 0x328c137827d09fe 0x13fe58a885d05ba 0x1f5432cc2071b21)) (q (w 0x17645f58b5290bb 0x3b2227fcb1509fe 0x18cc456906d0396 0xacc2ec8beb1947) (w 0x328c1594d9189fe 0x408c36f4ca389fe 0x277460d82fb061a 0x18cc45681c109e2)))))) (q (q (q (q (q (w 0x1f8427b87e50376 0x22b464f833c915b 0x13fc3198ca30f86 0x93c69144ff9b22) (w 0x265e7f58996915b 0x1ef264fc2471c8d 0x40046a34ca39f66 0x1eaa6c8cb691972)) (q (w 0x57c0c286cb1946 0x328e27f87551b22 0x2b4212858f04d5 0x12342fc8ba30c2a) (w 0x1ba414f8fe7060a 0x231c40187bd1946 0x3dda056c4ff0eaa 0x9ae0af8343049a))) (q (q (w 0x15b438e89ff185d 0x3cf46af8ded0b8e 0x2da480088691a52 0x10960af8cb904d6) (w 0x123425f845b0dfd 0x277c6524ba38e3a 0x18cc12381cb146e 0x1b625d1cba31947)) (q (w 0x1bf4194879f014e 0xad237ec9c70ee6 0x33cc37e4d9184e6 0x13fc43d80ad118e) (w 0x231c65984be8dfb 0x10945d186fd015a 0x1bf627f88c7015a 0x49452e80e10f59)))) (q (q (q (w 0x123448b8cf30d9a 0x10945d183290dfa 0x1bf627f88c7015a 0x231c0568425097d) (w 0x13fc37e8757091a 0x1bf627f86fd16ea 0x123425f84ff16e9 0x2b421288c70eae)) (q (w 0x9046904ba389fe 0x7cc49a4d219c0e 0x1bf46908ba2926b 0x109627f80ad084a) (w 0x9aa5d1c81f0f71 0x4182135c15f2002 0x3e1c4b98d2180e6 0x1b4a6d1c97300e6))) (q (q (w 0x25cc0398da31a5a 0x13fc19e826b14f6 0x10943a2426b8482 0x368e135832909fe) (w 0x1b4c4438b571a55 0x29ec65282fb0eae 0xca43a08da3067a 0x9ae12084ff04d6)) (q (w 0x25cc36e815f1a41 0x90419e8a7b0686 0x13fc13587470652 0x171e2e3881e84d7) (w 0x93c2c481051acd 0x2d5e61185e910d2 0x2c5c4c8827316f5 0x40a24c8c1d71b5a))))) (q (q (q (q (w 0x2dee0af80dd09fe 0x1f143e6856d1fb9 0x235c14c88a11846 0xd0c19f87cf0f92) (w 0x1f0c27f874710d2 0x9ac3be8c9f1bba 0x15b446485fe9a43 0x1f2469787cb1206)) (q (w 0x2f5c14a82730f8a 0x34845bd82b517b6 0x1df43a38c9f1bba 0x18c2464c26b09fe) (w 0x1d125bdc83b1fc2 0x350c5bd8d218652 0x109448382231f1e 0x9cc697833d09ce))) (q (q (w 0x2f6c5eb82950522 0x13fc31982b9056a 0x1ee2148c8c904d6 0x37345d14b7b8ada) (w 0x241c690887b0f6a 0x232427f80ad084a 0x27fc80e40ad849e 0x1d12483cfaf1aaa)) (q (w 0x27463a8875713a2 0x20646338cf3120d 0x1a6a483cea70982 0xf9c417869d1db2) (w 0xca4753856d120e 0x20bc52887b8905f 0x2c12417c90313a2 0x18cc4178a39140e)))) (q (q (q (w 0x93c06e88c909fe 0x2b40af8291049a 0x1d3425687b4905f 0x37446484ff105e) (w 0x1b4a417c15f0522 0x34743ab8b7513ee 0x8ba481c8c702be 0x13fc4814907964a)) (q (w 0x20bc19e83131192 0x35aa481c29101ba 0x1bc6118b570af6 0x11dc0cc8cc106c6) (w 0x17a429081050082 0x9ac4818b551846 0xc4c71482910372 0x20bc19e829911ae))) (q (q (w 0x6d404289908083 0xa440dc882b020a 0x23b4645824f1a7e 0x3662037c04103ae) (w 0x32d22bdc52b1962 0x17a428e8477123a 0x237428885470af6 0x36fc693802f116a)) (q (w 0x6e427f80f31982 0x9cc14a824f1a7e 0x934148806f1b5a 0x1040eb88ed1916) (w 0x228461180ac8083 0xd0c19f88d70532 0x1060e0804110d2 0x9ac037c90d1d91)))))))) (q (q (q (q (q (q (w 0x1bc37e40ad8082 0x23241358cb9184a 0x328c612406f8082 0x232413584ff084a) (w 0x61407942918082 0xc7471482b90026 0x35fc12381cb193e 0x1040378291015a)) (q (w 0x1b72020c4ff04d6 0x1d1c35f879d137a 0x2944070879c80df 0x56a056c7470f5e) (w 0x11244f2426b9062 0x3b62148cd310232 0x75c5764425891a 0x6b40ed89968893))) (q (q (w 0x414c08a812702a6 0x9f43048311161a 0x36846ab457b8d62 0x34c42bd8e6f112a) (w 0x1ac413e81bd0c12 0x2c342728fe28af7 0x182480d83111266 0xa442bd86b104fa)) (q (w 0x1bf63048f0e8af7 0x20be12b85b71a79 0x6fc0db86fd0d61 0x34c414886d10622) (w 0x123422385d70af6 0x15ee2eb857b0e56 0x15ea37ec4b509ad 0x15ee3588609117e)))) (q (q (q (w 0x18245df8ca71ee1 0x1ac430488be9143 0x1234223815a9193 0x111e2eb88c90e56) (w 0x147c0e7824b1901 0x8cc49a87329193 0x22840e78b5109be 0x1cd4039872f0d62)) (q (w 0x172439c8ea91192 0x35ec20d48a18bae 0x16e413b8b0f1586 0x111c4508b071cca) (w 0x17242eb87390da2 0x112427244478d62 0x26c406081529143 0x237613e86091193))) (q (q (w 0x18b480d81d52089 0x9f445084e307e6 0x9aa450c0730d62 0x237445086b104fa) (w 0x1ac4698857b088e 0x3d4c694426b8522 0x3dea223c1d30a06 0x111c3a58d411402)) (q (w 0x2f4a152c447054a 0x84c3854447810a 0x1d342eb871f1916 0xae406e87410ba6) (w 0xa9469885d70e3e 0x174c3a685c90eaa 0x1ac413585d70e3e 0x1d342eb871f03ae))))) (q (q (q (q (w 0x237a152c26b0ba6 0xacc1098bd3010a 0xddc3a08c8b17b6 0x175c38f81d70a22) (w 0x2c122bdc5d30e9a 0x1c2e13985b920aa 0x288c358857b185e 0x175c38f85c90eaa)) (q (w 0x41522bdc5d30e9a 0xa942bd45e38bc6 0x6545d0426b84d6 0x3aa44398dd0832b) (w 0x18a421287c5024a 0xa9641e85d30c36 0x98c754883114a1 0xc0c09286211bee))) (q (q (w 0xa962e982a50ece 0x11da2bdccbf0f19 0x270c21b891307f6 0xfee6918d3d1582) (w 0x1d1a310c32b02b9 0x215419e46298982 0x17446f90409143 0x31045a1825891bb)) (q (w 0xcf401681d7044e 0x242c1848633067e 0xf2481cd310c3e 0x31cc319890b9b26) (w 0x10431a493385e6 0x24cc1738935917e 0x221c30f80b71206 0x242a173c2af1a62)))) (q (q (q (w 0xbe417886330612 0x221c30f82e71336 0x40da173c2af1a62 0x1c7481c8dc116b2) (w 0x72c3168877146a 0xc2c184820b03ae 0x34c444382fb05c6 0xb9c6ba82e7055e)) (q (w 0x12d402042e39a62 0x187c0d5803d0083 0xb8c15942e79a62 0x2d344a042e385ce) (w 0x12943a382e79b3a 0x1a5419f845302be 0x307c12688d7162e 0x1d041598ca50172))) (q (q (w 0xca444387510e96 0x34c430f803d05c6 0x2d0c60082589207 0x88c0eb802d07b2) (w 0x34ac14c833d044e 0x187c698803d110e 0x2c0c60089149217 0x9344858d97025e)) (q (w 0x16f414c833d044e 0xca43a587410b72 0xf469581d7005a 0x242e69888870c3e) (w 0x280c3a7902f1255 0x30bc53d87572012 0x72c69585ad1216 0x189401e890303ae)))))) (q (q (q (q (q (w 0xb8c19488870ea2 0x34c4020861f1a62 0x295c01e42e39d42 0x240e49a86330c12) (w 0xad458a81cb1ac9 0x221c481490b8572 0x187c6988ea105c6 0xa542cc90089207)) (q (w 0xf46978bdb056a 0x3a8448189350c66 0x187c698888705c6 0x325c2cc893485c7) (w 0xae415a8d2f17b6 0x72c5424887807a 0xa943f749039852 0x1d0a152c5d31f7a))) (q (q (w 0x18c4610874d0ba6 0x1394385890314f6 0x17c44868a031076 0xf41a18c27126a) (w 0x34ac14c90088e87 0x309c19e87431f8a 0x30044134743807a 0x19345a1834f04b2)) (q (w 0x40242de803d121a 0x75c6958223044e 0x310212cc03d005a 0x18ba413c4d3005e) (w 0x268c4768827004e 0x2e419f8b17052a 0x9641598fc5199e 0x351212cc24d007a)))) (q (q (q (w 0xacc69582270b72 0x91c120825920ea 0x176417188870e86 0xf6a12cc03d121a) (w 0x3a9a317c34d069e 0x3f7a0cac259032a 0x63418e833d03da 0xacc0dc8ccf036e)) (q (w 0x1d0e12c8ea70396 0x14de3c6812f0a6d 0x18e43cc812f1fad 0x263c44184670a6e) (w 0x6e412c8ea70e86 0x119e12c8c690376 0x25ca29bcc6904b1 0x3044120833d2092))) (q (q (w 0x3a9c29c815f031a 0x23341c185ec8e87 0x88c11383d91686 0xa642de833d025e) (w 0x243469581d703aa 0x3744e948278f1a 0x5d441382b91107 0x1b1c35384150dca)) (q (w 0x3a9c3a18f3d10e6 0x65412c82e30ea2 0x3b5a3a1c53708ce 0x57c3df897300e6) (w 0x1c743338539067a 0xacc1c78a328a73 0x209e1398b051ea6 0x1bac64b88830569))))) (q (q (q (q (w 0x268a441c827082a 0x220c1598b17052a 0x10543758175104e 0x21cc36687570a72) (w 0xb9c58b41759d4e 0x309c15986670172 0x24340ba81d717b6 0x18e435687991d4e)) (q (w 0x65423385370e86 0x18dc38e417584b2 0x9665308800832b 0x55a173c8c70079) (w 0x20c1ec44679e42 0x23346b381990a6f 0xad429085e9020a 0x2d5414c831303aa))) (q (q (w 0xd0c45d88d717ae 0x14e6173824f184e 0x1df438189e30d01 0x3fda333caf10026) (w 0x1d043be877901ba 0x16dc2cc880f056a 0x323433385e90c1a 0x16247d883eb0786)) (q (w 0x8840398085010e 0x30a453d821512e6 0x348c17386350a72 0xd0c0af8c271176) (w 0x27cc17343c3849e 0x6e40db89031406 0xf0e1278d230786 0x157451e85250a51)))) (q (q (q (w 0xfd42c48e0b1a46 0x18d42f1860c8a4b 0x14942728d170bd2 0x256c6148bd70532) (w 0x63449285890442 0x309c1e183f51c16 0x93c69188bb0686 0x10602082e302ea)) (q (w 0xcf41118ae905e1 0x72c0ea8d6f0612 0x242c5a980dd0566 0x24344a5815f162a) (w 0x10417184ff05ce 0x88c6d480f282eb 0x7546b78309067a 0x242c0d582b30396))) (w 0xb7c4868873162a 0x5d60ba84b50082 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614087780911355058662230925409),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,145657469730896578290034604044681839067154),(16,98531808189609219535290440),(20,1491030),(21,127008760782983),(29,8486398574354611904646),(30,1117014766332076160),(32,12953534647),(34,16241320050),(44,11812520075),(55,8264979100324678336544),(56,12885426239),(60,62871558931738411075223692),(76,62871116281940435107168392),(81,16617236399593237087901235419493253126),(83,1427413767118334867879931445742309715745177629),(84,282270278373146871828672757766),(86,1008908577555087385),(96,14161469587),(108,465519862336850895076083253388),(114,8412566580757278294173),(116,4612194978517701885969),(122,12215058583),(123,1026919683100868776),(125,1008892084880678937),(131,73752481730196617297141913),(150,12483526811),(151,1026944424327389378),(159,66801121247810366739685512),(160,8154433764212744593544),(161,133055806062625),(169,1126033512673460370),(170,6899906537418346700947),(171,34087008157718),(172,34087008157710),(173,34087008124942),(174,34086605471758),(186,16107708599),(187,74962293200719308377424070),(188,4722659249284238778385),(190,563003285641371677),(202,810742502202024057),(209,549504033443430435),(210,4543804502870635766708869174296720),(211,873790146729820294),(212,873792345753075846),(214,124804368777350),(215,704545),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(228,1324114368224616454),(238,1035927981128999046),(248,4612235507614068727858),(250,123314123386405015691821122),(251,1013431975908450393),(252,262473513392650549699564290058),(256,873801144329224330),(261,131953946189936),(262,1053944578930204810),(271,4462605538907061055616509398958228),(277,105563585986593),(284,123616834470152191827386402),(286,309521584070648515997811310680),(297,106114483200145),(299,9187564032778806075537),(300,133056007512178),(302,136905372278929),(308,72846193360510994301034649),(309,58033051563499017048899616),(310,1121528812326486185),(321,837769598330101906),(322,1089971177462849682),(323,1089973376486105234),(326,100066296062006),(327,1427417854162581457445396562946634865632149570),(328,58033051563499017048686621),(337,6715132805171774930966),(338,1035893341076021280),(344,58034195288669679358836796),(361,2393609092689340831520927024373787),(362,549472143847866410),(363,614087780911355069657749913697),(364,12886425686),(365,549471593488007194),(369,63),(374,1040455771018838151),(396,105565801365660),(397,351612754590209276183279042586),(400,4612230989720387510304),(401,544971292731113504),(403,6863008549519725232191),(418,4612235493320014774298),(426,9224493566767822184658),(434,8486398574354947539078),(438,1053968769527701568),(440,119309226336310),(444,69520909383212929630978182),(448,132506990485703),(451,4464404833902378016800),(452,8855446081008154804368),(454,8892123369431062618246),(456,564567458592812481988309205140),(460,58829979664395),(461,32040223946946570214768650),(465,128656552321162),(467,38690127670121315522838554),(469,8634125667475641434281),(476,596755109204238379600865263776),(477,995390085313699978),(496,117269494288329120636485649),(498,8412715218239430983822),(500,8412728726838752854169),(502,1026937277300359313),(504,125909115338785),(505,129205166981262),(509,9187564043224166563992),(510,8412728724089973784721),(511,436899195794989078),(512,8892384613399460028624),(514,72845455256526777952116878),(518,132503433453707),(520,8412728726838417309849),(521,6752269527285920596103),(522,123708011618461),(524,16242082003),(525,14228807826),(526,16242073746),(528,549504033107746878),(529,16617236416925606785221221818539524102),(530,316950432567998533234546139168),(532,1058467971981254798),(533,1121528812326690992),(545,7969700589106730524817),(547,873796744135172230),(548,133606166454455),(549,531473140380483654),(550,531473140380483606),(551,531473140380385302),(552,531472590289027094),(563,55312857532179436078891034),(564,851283145185796182),(575,549489738181656650),(576,549489738181656602),(577,549489738181591066),(578,549489187821797402),(584,11812519951),(587,123315045737123898500644930),(592,15034196169),(593,15034196124),(594,508960090112655377),(595,1121528813466951794),(596,75566829406537432103878715),(597,436896998114123801),(598,436899195593687062),(599,517964540790104138),(600,8892389116998885998797),(601,391847254119555086),(606,544988887400505424),(607,576514084792107040),(608,576514084792041504),(609,21270122678718304475071195484671901728),(610,1035927981665894568),(611,837755296758890510),(612,9187564039925564448897),(614,1080962878159519873),(616,132504104689845),(617,72543740508636459119542414),(626,15705358563),(627,16242229475),(628,16242262243),(630,37222846517228019213326997614924824720),(638,340322744817758476707305367621765192671270),(639,1008928925031030967),(650,123153624801369),(652,132506655146185),(659,1080992019110232232),(660,1117020816129196200),(661,1117024664621220008),(665,106114684526745),(666,1053909390396850243),(667,122059750949009),(674,129208053121163),(680,75566719221530528958480554),(685,914299450007707730),(688,616566986015765833424005963970),(689,9187564043224166564012),(690,131957302050988),(691,130307833176236),(692,131957301805228),(697,1026942225639629000),(699,105565599522880),(700,8855473082262470590575),(701,136904701403248),(707,1053944579668131975),(714,36876591452328370083913778),(724,11812520071),(728,1126033512673271955),(729,70730683680984159791423654),(730,1049465169229775018),(735,136355885498580),(736,134706416484532),(737,136355885252788),(739,4722915988552222040126),(749,6862625694617493258272),(762,9224407989576258773170),(765,13087285345),(766,4722897970854976249918),(767,576525631207882811),(784,30238314774542),(788,67706708663725988944232480),(789,6493893492167085088794),(790,129205167079578),(791,14899765390),(792,576527830432464958),(802,508960090381090833),(805,14351864145614343323654),(806,1035949973643051142),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,1012665177679282912195445588002),(812,129758144512187),(813,1126032413766205645),(814,3187015),(815,1035911484024561697),(816,9224214310601817776275),(818,75264524556531677361733805),(820,136347495702621),(821,1035908187906162790),(822,1089951383434608754),(823,136904701649097),(824,4722929497701635285054),(825,15052993570294320398402),(826,1080944184179867760),(827,252561531298705554139634548742),(828,50031738748942),(829,32039338462675541940101126),(830,8855000168563441623069),(831,770182610516664346),(832,702641815480746012),(833,1116972981198831736),(834,1085496168627699915),(835,106115489857681),(836,1053922586415644778),(837,125903880405126),(840,9150670550679036493991),(852,531473140380483609),(856,16241320023),(864,810742502202212376),(871,544971292731129894),(887,1080987068421505057),(889,837749804301860922),(890,4543794599349140874029354768793736),(891,864771402066083904),(893,47832447057946),(894,123709823844512),(895,98967590600790),(897,80273610948698),(899,1008886590141939808),(900,436899195996561422),(901,1121529913046130869),(902,8855279414832968810608),(903,999913479908810891),(905,47832715468825),(906,309521886523473348041890078779),(907,563003285842886688),(909,48384350666807),(910,98967590600828),(915,125359426371729),(940,122059750727819),(945,132502560841867),(967,1067478468093370536),(1011,1053968764628787306),(1012,72542633501314660621926539),(1026,1026942225639678146),(1027,72543814318143399229784206),(1028,9150621011627119288416),(1029,409861654910861334),(1030,9150422796067836272662),(1031,1085492868750647490),(1032,132502292406414),(1033,4523440384990936967945823099224089),(1034,1008908577555570715),(1035,1094503917571219657),(1036,576514084523606048),(1037,126456320278555),(1038,35736275566606),(1039,4722915986902954598462),(1040,123708817064096),(1041,74962256293719262832951494),(1042,4722911482203211235383),(1044,12282151047),(1045,12282175623),(1046,3579078225698862096439),(1047,75264598474125005777379473),(1048,12282380311),(1049,1126033512673779925),(1050,1572993),(1051,15704998011),(1052,15436030071),(1053,131957100691567),(1054,16644882551),(1055,517963990832963654),(1056,4243165518152532975642),(1057,136351656632407),(1058,16644489335),(1059,136354878374007),(1060,534853270023877722919169892497),(1061,123158188392481),(1062,8965991420966902775942),(1063,1013431975237787790),(1064,436896997308817433),(1065,37783433386478436409335834),(1066,8412584596256037666984),(1067,279253415614423054),(1068,53330005139470),(1069,55010737023469092134674464),(1070,1062975421308952682),(1071,132506990739681),(1072,127558852821175),(1073,1121528813870399671),(1074,68311392898444387619962934),(1075,6715146330814131396678),(1076,16174817440),(1077,132506252411040),(1078,80273610948694),(1079,4722659249834732945440),(1080,292172589798517293947684085782),(1082,9150449853946866901047),(1083,1094477526070550679),(1084,127008761233591),(1085,1523835),(1086,531472590289027127),(1087,707150362641645626),(1088,80273610948732),(1090,27203930336646697224339496),(1092,1099011915513651410),(1093,100065961238662),(1094,105565331054656),(1095,819735405792378934),(1096,1053928081825947675),(1097,12214829175),(1098,127005875388566),(1099,1117015865104736310),(1100,1121529912374952103),(1101,9150593972441799458873),(1102,136354475204704),(1103,4722915988552020582462),(1104,1026926830463353000),(1105,14315123807345938333762),(1106,563016481593065532),(1107,136351925067834),(1108,1013429225385042039),(1109,8892375605650314887334),(1110,16175112385),(1111,137455262802098),(1112,1004406083547447435),(1113,129205167063206),(1114,1053944578527314058),(1115,1117025761380720704),(1116,133053792837696),(1117,16174817468),(1118,1094504467595583658),(1119,2048225),(1120,1058470170803527819),(1121,4501523518525920698394),(1122,8929224030855908483086),(1123,16644833409),(1124,9224466535821591634098),(1125,132506654916777),(1126,126457260597382),(1127,837755296758890518),(1128,131951596937240),(1129,16644874359),(1130,7084360466806669582369),(1131,103916131229862),(1132,131956831969391),(1133,1026923531660001430),(1134,8191178612680531468422),(1135,127005875323022),(1136,1126034063570518228),(1137,1035891143059628115),(1138,85766269542459),(1139,1040455773703241894),(1140,102815478431883),(1141,8634076117432097915015),(1142,15503745190),(1143,134702188167317),(1144,137454323122290),(1145,131953878499355),(1146,12550799499),(1147,129207784546477),(1148,619045284241105712912612556968),(1149,9187491964738602279041),(1150,123155772473377),(1151,131957099716711),(1152,1008911879848329249),(1153,70730573000523566361739436),(1154,1053968769125048378),(1155,792726997066579990),(1156,9224218816401341063338),(1158,2040037),(1159,7158142938402234974351),(1160,102816619372691),(1161,132505715417264),(1163,15033663581),(1164,1126029113016426669),(1165,131957301846188),(1166,1080987070167130256),(1167,4612231017210057261081),(1168,4722915985253485469751),(1169,517946946456313882),(1170,14899871939),(1171,941318849084194848),(1172,4612231017210728341529),(1174,1126003273486385203),(1175,122059079401553),(1176,130307833036972),(1179,2596457951153568316700270065582106),(1180,54407565543407564495143048),(1181,1053968767111782428),(1182,38690238436167345779466269),(1183,563012083009683516),(1184,122059750563975),(1185,68723436568605),(1186,4464503913093844484121),(1187,3578961118364319481888),(1188,1053944579265749130),(1189,1121502422638190752),(1190,132506654687401),(1191,6530723898583773839392),(1192,571996609764109536384279568406),(1193,596758433233301061579059953696),(1194,1116992773347090489),(1195,4685796203007814641245713563271190),(1196,7121280980950436905116),(1197,1085473625552003228),(1198,4722911482202070376473),(1199,128658296397914),(1200,58032682529536701788323862),(1201,68917073752787110309036226),(1202,71032730672954526699438214),(1203,75264044999739702894657693),(1204,129205167063182),(1205,1116999922856960055),(1206,36876591447815424003498039),(1207,123709554950289),(1208,127558852821161),(1209,12684992654),(1210,11409891470),(1211,4464643538427195088921),(1212,132506252443864),(1213,72846193346994698397991106),(1214,1094477525197996179),(1215,7084252354570109820987),(1216,66498631664601462463430801),(1217,8855301946026721869968),(1218,7084081209540147150910),(1219,9187505493132019597506),(1220,37783433413511580656353362),(1221,4280162589091381600311),(1222,864774695634083857),(1223,1121515067424448672),(1225,132506252296390),(1226,131957167513787),(1228,74962034905765480810938520),(1229,1094477526070542490),(1230,1080992019110371496),(1231,1013431975439237276),(1232,4722929492202801815581),(1234,999907979330437259),(1235,133603213631638),(1236,106664440324235),(1237,616566986015747815726089085122),(1238,131953878589552),(1239,391847254589390873),(1240,1094498968359362743),(1241,100617461899411),(1242,562985691509047322),(1243,563016481593212990),(1244,4612217503663067455550),(1245,74962293200719307437859016),(1247,4464404833902378024992),(1248,563012083009732682),(1249,1121528813870252208),(1250,32437740716054),(1251,4722911471757045719072),(1252,106115489833113),(1253,16175112400),(1254,69823878671839741628178578),(1255,1126034609567867050),(1256,8855274904082622922784),(1257,32437740740630),(1258,16309272763),(1259,71335294362927738843119793),(1260,122059750596747),(1261,4722915988552020713534),(1262,1099011914909311159),(1263,137455598461123),(1264,8412589094906856013966),(1265,436899195794989070),(1266,68725584314397),(1267,4722897968105995853886),(1268,61057026490673648194666635),(1269,8966176068551893532811),(1270,1085494518957400233),(1271,132503433461929),(1272,106114214789265),(1273,1121529364297031849),(1274,67707963330605608711839777),(1276,8966122025356365095050),(1277,100616656593031),(1278,106115422724249),(1279,563014832191553595),(1281,16309379294),(1282,5050916748227246654317405447618592),(1284,128658296397910),(1285,122059750981767),(1286,999910178085257351),(1287,123708011675801),(1288,8486502187386436911298),(1289,1053964371884097674),(1290,9002857884217955819673),(1291,50583642456123),(1292,4612235510914348630090),(1293,16712106073),(1294,1013431975439179921),(1295,517946396499173401),(1296,136904701575337),(1297,1121523315976364201),(1298,9224493566767821938869),(1299,15503999111),(1300,9187523509178924023961),(1301,616567892931504985728752558274),(1302,50031470288921),(1303,1058472371169132749),(1304,279236922268852238),(1305,1080992019110232231),(1307,133053390708905),(1308,9224493566766748197045),(1309,9187564041576979701936),(1311,4462635249165255837419295248351370),(1312,74961702850853658038632600),(1313,73144734998166168299864096),(1314,4612217506412920422462),(1315,1126002723126591515),(1316,4464404833902377828377),(1317,576496490122706969),(1318,12282380423),(1319,604187585659796511622575030472),(1320,50031738748950),(1321,4353949547791886106646),(1322,531455546046693398),(1324,436899747295928352),(1325,137454725906571),(1326,436883250863095830),(1327,4501442453732627988506),(1329,4722915982503162921015),(1330,409860003361636369),(1331,132505983885488),(1332,4722929468561154244640),(1333,68917073752787108832157841),(1334,6899906541816393212058),(1335,409875398537773085),(1336,1126033512673747122),(1337,4464643538426859544626),(1338,1053964372555694278),(1339,1085496167956553870),(1340,4464548950739855573017),(1341,12953428125),(1342,75869282744861204879466665),(1343,9224466514930870689962),(1344,127005875159175),(1345,616563056637872153013479776401),(1346,1053944579198648486),(1347,309521584070648515997811302488),(1348,5071204093573932203134266942660634),(1349,409875399007510553),(1350,391848905870098457),(1351,900811744359817350),(1352,136905372278899),(1353,136904701657289),(1354,47832447057934),(1355,8634112134683976319087),(1356,596749969572003696644192960572),(1357,8929278076251399929969),(1358,8486502187386504020107),(1359,596757829582516454189864337584),(1360,4612231017210325770269),(1361,873795096142897298),(1362,12281339927),(1363,616564265231199967617458257975),(1364,128655746359360),(1365,4722884457307113709630),(1366,576523981604839483),(1367,391847254186729489),(1368,1089941486487584830),(1369,1080990366889271354),(1370,75263601840979988619952188),(1371,864770297587572761),(1372,36876591452328370553708631),(1373,544988887132012576),(1374,85217990074400),(1375,8929093414921842720792),(1376,136905372786904),(1377,1099011912359174291),(1378,517964540790063178),(1379,436899197540114461),(1380,127005875314838),(1381,1085494518957547718),(1382,9039909001651069100186),(1383,32439284244505),(1384,74962366992199753001500882),(1385,1094503917571096749),(1386,4611978786491987329056),(1387,1818747),(1388,127008761258150),(1389,75566792792319196128297106),(1390,1126003273486278795),(1391,75566719221522278862897286),(1392,596756016009306079611418329248),(1393,15772401851),(1394,1058452027854921882),(1395,1085496168560730313),(1396,85216312164374),(1397,1080990369439408224),(1398,133603213631654),(1399,1117024664016519257),(1400,9187505488733100589209),(1401,136905372664009),(1402,47832514355238),(1403,75566792796825545340256426),(1404,842273746773524627),(1405,136903694917813),(1406,8228090130622240235674),(1407,134706416484541),(1408,7969754636150751019153),(1410,136905506881717),(1411,819754099772031030),(1412,1085496168560664777),(1413,127005875183751),(1415,1121529911972421813),(1416,53199119357155448965939336),(1417,9224214307853508649130),(1418,12953542829),(1419,1121515066753458342),(1420,9187564043773922377900),(1421,999901933627293838),(1422,614090803558139176332473483398),(1423,1035949974650224842),(1424,576523981403512894),(1425,1126003273486229651),(1426,78619242397718),(1427,1126034609567867034),(1428,136354476007629),(1429,409875398806396960),(1430,851282596369686674),(1431,4243188036150669828125),(1432,127008761110663),(1433,127558852468871),(1434,136905574113449),(1435,4243188036150737166358),(1436,1094498969097773234),(1437,75566829717335840614752390),(1438,517963990832963609),(1439,7919394838),(1440,9039931538342447481026),(1441,8597218688320146620550),(1442,596757225045801650684908077250),(1443,8929061863882639147040),(1444,136904030486741),(1445,1121528813870399686),(1446,9187505493132019638466),(1447,9187568541327712329888),(1448,129205167005838),(1450,136904768463029),(1453,1013431976714305681),(1454,1116994970424639603),(1455,111611974123661),(1456,116009685147786),(1457,819708464737247286),(1458,4612122917624928018464),(1459,1126029664986939531),(1460,106115020095645),(1461,8486344547101800751238),(1462,1121528814071316649),(1463,100616656527502),(1464,75264524628587072376348825),(1465,4612231007314720849945),(1466,1117015865373171770),(1467,1126006572424061101),(1468,4501523500931586908202),(1469,131948845260890),(1470,12214837311),(1471,4722803379867624931353),(1472,38689795484596856615600145),(1473,51384586785435164030238752),(1474,8412728729037172129949),(1475,564568668182813988854263464093),(1476,129207516110993),(1477,824242854582894678),(1478,1126002723327918234),(1479,68917073752772812697968785),(1480,819740898450972726),(1481,62128917250065),(1482,122059348295819),(1483,8117409665079062012051),(1484,1080980472493310064),(1485,8744810655310883152070),(1486,7121294492848293650486),(1487,1067467474655035534),(1488,12953321617),(1490,8117414157133615882380),(1491,1094498969231777973),(1492,8670879526440144044171),(1493,132502560841870),(1494,1126029112076886170),(1495,8892389104352958570638),(1496,1094503917571219669),(1497,6863008500583537836054),(1498,132502762373262),(1499,1049465169229701254),(1500,14564352146),(1501,1035927981263011974),(1502,75566534736071544861442190),(1503,1121529913046163637),(1504,127005405561001),(1505,8892389116999019921579),(1506,1126003273486385299),(1507,544755278406032920444406988938),(1508,409861653098897422),(1509,1103514961828012178),(1510,129205167005841),(1511,9224462010781151740043),(1512,864795044317855900),(1513,873796744135131270),(1514,1126033510593151158),(1516,563012080190840849),(1517,15503646870),(1518,6161743979463571816470),(1519,72846451628423431014645902),(1520,132506721820814),(1521,131957301944492),(1522,98416760938639),(1523,136904768397491),(1524,14351864159359312551942),(1525,1876088),(1526,123708011577489),(1527,616563056637872157412197679264),(1528,132504104689837),(1529,6530723931569323991072),(1530,75565021909394468820541583),(1531,1121528813870399654),(1532,8412728729037776109725),(1533,564568668182836511250043895965),(1534,128657693171850),(1535,128108541304966),(1536,126458401448070),(1537,4722911471756710117408),(1538,136905372827849),(1539,8744815151213257777294),(1540,1126036812416835810),(1541,864744460675186720),(1542,48384350765111),(1543,58035154366220429804658720),(1545,8892389113697800659114),(1546,12214788186),(1547,1116958684795871261),(1548,8928787144307517358112),(1549,1089970077414260850),(1550,1053965470590263392),(1554,98967590600794),(1555,15503646896),(1556,1026919682899542184),(1557,36876480686282890522845210),(1558,12483739711),(1559,837768498281513018),(1560,56826413423925238221193362),(1561,123155503874137),(1562,9224245838549129494701),(1563,864790096045736000),(1564,517961789863297079),(1565,824256599484997767),(1566,130307833077932),(1567,1085496168627437740),(1569,1004405533187612826),(1570,1040432129505370247),(1571,1094503917571063974),(1572,1094503917638443174),(1573,37783433386475137605541914),(1574,1121499123834839179),(1575,14832787602),(1576,837764649587949706),(1577,1126002722790916238),(1578,85768417288283),(1579,4243142982560129671193),(1580,864774701003046945),(1581,1126002723462135955),(1582,7489927596308643373082),(1583,1089933786349019165),(1584,1008908581582118970),(1585,4612194984015327404091),(1586,9187577554024525258919),(1587,10469777501),(1588,16644964481),(1589,1089950282781990928),(1590,106115422920864),(1591,878308042290372780),(1592,68915893003516762278486159),(1593,1094478076094898346),(1594,1126029114627145915),(1595,14832705692),(1596,8892357563211104788648),(1597,4612194984015260254237),(1598,563014832191529022),(1599,75564800543959785789390982),(1600,8892375581457703600294),(1601,15503589511),(1602,96768365830279),(1603,9261310487122358526118),(1604,11812397191),(1606,1062978720112394410),(1607,1126032413766205613),(1608,9187564043223428407462),(1609,1080994218468925613),(1610,9039909001650465210507),(1612,1121528814205984944),(1613,8670811979037433659418),(1614,596756016009306079611686912194),(1616,36876591447815424607707186),(1619,136904701657257),(1620,136904701575369),(1621,15101149329),(1622,621516630368206037592755945606),(1623,1116992773347287094),(1624,1117024664621293736),(1625,123155503849561),(1627,562985691509030944),(1628,12953395360),(1629,8597218681173321253006),(1630,136354475475033),(1631,136905372786883),(1632,10201784459),(1633,98416492470406),(1634,1117024664419237999),(1635,1053965468308422745),(1636,1121528813870252205),(1637,1089999768120082543),(1638,9187564045425672847533),(1640,37783433386478436409335867),(1641,1121530463943221474),(1642,581900734135753303782293954699),(1643,15637749902),(1644,19948530483311984024567814),(1645,1053964372085424266),(1646,4612235521359776063548),(1647,127558382452825),(1648,8634098642579342327975),(1649,75565021909394467344015494),(1650,72846193189352766977687718),(1651,7121262966551994310710),(1652,900812294585450633),(1653,616563056637872157411526312093),(1654,914293952449568855),(1655,3813541178470973675411761162067994),(1656,123159866613912),(1657,106115020071065),(1658,106114214731921),(1659,517963990832963606),(1660,4243043903368260165654),(1661,4501523517975896342554),(1662,4501419935184466886730),(1663,4722929486155488034848),(1664,4612235524110300332094),(1665,4722803382617142657056),(1666,11812544647),(1667,563013181447528477),(1668,9224489063168194543794),(1669,128106460790951),(1670,100616723685511),(1671,8892384600202501554342),(1672,130305752514731),(1673,136355684065397),(1674,7084391982655930638369),(1675,74962293200719305290121384),(1676,601696894284350885131875041344),(1677,9150675030637351862389),(1679,10470252679),(1681,16175112368),(1682,1040455772763635855),(1683,12282093703),(1684,124806650757288),(1686,85765866651662),(1688,1572927),(1689,549708246824753608893965942810),(1690,8929278044364891603006),(1691,138004951490731),(1692,9150666051479267508390),(1693,950361788171845811),(1694,136905574195431),(1695,100617462005907),(1697,9224453029973129003178),(1698,1026926829993599118),(1699,1116991675178483832),(1700,129204428611723),(1701,78619443724310),(1702,1008869544892760086),(1703,1089994261569142806),(1704,9003105609138784846002),(1705,66528306159702),(1706,1080987066072694873),(1707,85772310077578),(1708,132504104689821),(1709,8634013085732770529418),(1710,12282380457),(1711,9150666051479267631272),(1712,128103306305670),(1713,129204428841126),(1714,8412557571359201657000),(1716,128658296504431),(1717,936845489248239752),(1718,1026919682631073959),(1719,8412526040113757872262),(1720,619028659481759492425294889094),(1721,571986937804181823986657099808),(1722,106115489947815),(1723,864758206584176702),(1724,923348987574075533),(1726,4612194984015663161404),(1727,12953551017),(1728,9224286370945775779996),(1729,1058452577677959344),(1730,1058448727910523015),(1731,8928800659505587011646),(1732,13356163207),(1733,133603213631623),(1734,8412557571358731862166),(1735,8412557571358731853959),(1736,133602945179798),(1738,4464630029828476837910),(1740,936859786657513607),(1741,1121515065880944806),(1743,1121499123834839206),(1744,1126002723126616203),(1746,1004405532852011147),(1747,1004405533523132563),(1748,846779546565165203),(1749,9224453029973129044138),(1750,15503646898),(1751,8523422685585472848022),(1752,85771571175457),(1753,136905439903924),(1754,127006546411689),(1756,136905439895721),(1757,1058472918978617513),(1758,123708011577497),(1760,1053941280395296874),(1761,12282306710),(1762,1126003273486409875),(1763,1026919682631098536),(1764,549472143847800858),(1765,10469466139),(1769,8486322025806873845894),(1771,10200997911),(1772,517946396499173398),(1773,8264843986837359870045),(1774,1008905284121591904),(1775,123155504037921),(1776,133048558166049),(1777,409861654910779406),(1778,102264782405655),(1779,12215058455),(1780,596754805902692155889630183457),(1781,58337017233056073467568161),(1782,1035926881885814886),(1783,8265006136216093720636),(1784,132506721845393),(1785,1053947873035296801),(1786,576496490458308633),(1787,549472143847866394),(1788,8412728714190879137937),(1789,15033393248),(1790,554661217604986372478236524689),(1791,123158188490785),(1792,576527830432464955),(1793,1099011913835569335),(1794,123709823656081),(1795,78621188775968),(1797,132506722246832),(1798,100616455266439),(1799,837770148085809267),(1800,9224218816401206624403),(1801,9150666051479267491982),(1802,842259452384034902),(1803,127008761004201),(1804,837749804301860987),(1805,1126029664986939565),(1806,1053965470992777249),(1808,4612208489316584267835),(1809,102816149545099),(1810,11812552843),(1811,1053944578527281287),(1812,12282364039),(1813,4612231017210392879163),(1814,797205857883873312),(1815,136905574064281),(1816,1121529913650503849),(1817,4722659249284775673885),(1818,562985691509096480),(1819,8117414155484147122209),(1820,75264524655624065786445995),(1824,576529479699906619),(1825,1126029113016328365),(1826,68009641239055374371422353),(1827,106664910258345),(1828,576523981403512891),(1829,4243192539750297198647),(1830,16644980855),(1831,564568668182813981154997411985),(1833,576525630872313915),(1834,133048557854747),(1835,128655075237994),(1838,105559626563617),(1839,1917051),(1840,1982587),(1842,6973711533059362496566),(1844,1004406083547275403),(1845,123158187950113),(1846,8929043849485605928986),(1849,9150287688078343987232),(1850,1067475719784079514),(1851,1080993118622040203),(1852,3288653839),(1853,9187564019033702752425),(1854,819704616043413530),(1855,119302850756663),(1856,977344347165614135),(1857,11409891467),(1858,66497856824778177679360139),(1859,9187564022883134308521),(1860,8855473063568490938479),(1861,1121528811386904721),(1862,14564352155),(1863,819723307741085722),(1864,47832514355250),(1865,1121528813870096557),(1866,11342585991),(1867,123158188458017),(1868,136904701427881),(1869,11409866887),(1870,131948845293658),(1871,1049431081818857606),(1872,1491007),(1873,1116946039942357079),(1874,1121528813870031027),(1875,16107962497),(1876,15436529783),(1877,1049461873043996824),(1878,1121530462668038296),(1879,129204227285134),(1880,102815948218510),(1881,96768432939147),(1882,7084369465204395212832),(1884,68916999808162835327156380),(1885,16242262139),(1886,1062978719642509451),(1887,977390528264626263),(1888,316948316947814207633490182169),(1889,1053965466362183771),(1890,9150404794861318774800),(1892,1026921332435419304),(1893,79171347521552),(1894,1080949679992610877),(1896,131951865233435),(1897,105563586494497),(1898,85772108046369),(1900,316941969902793790093227679776),(1901,8264979114614571327520),(1902,8264573738418822373408),(1903,7083941572660381016096),(1904,4280162600086766542898),(1905,1089933785946128398),(1906,133051376918556),(1907,1007675),(1908,1089998115900416169),(1909,864726316786909198),(1910,436896996973273114),(1911,12214550551),(1912,436884902009765920),(1913,16617195854582279560451134473835200518),(1914,15571148995),(1915,75263860491747876582695066),(1916,6715051742027816812576),(1917,12953395233),(1918,544988885588303920),(1919,409860005374984217),(1920,74959156740739995114332192),(1921,4722915986902954631230),(1922,4612231007314721300512),(1923,1103507265045233832),(1924,12483518599),(1925,8892109854235006476430),(1926,837769592356388891),(1928,136905372663977),(1929,534850549461091679044518412422),(1930,6678442016945168629896),(1931,873798942822842502),(1932,9187573055923462799541),(1933,977344347165614102),(1934,8264983604474263158880),(1935,8966135555946456694937),(1938,4612235521361185693788),(1939,1035883995898552411),(1940,136349106495504),(1941,16107135088),(1943,136903694721205),(1944,74960116241692341310070841),(1945,1116978476005138460),(1946,7969952794534623781000),(1947,810742502202245148),(1948,16242229367),(1949,75264524660127115456823449),(1950,1080962878159519856),(1951,4464643554371925901368),(1952,72846488431801645016768544),(1953,1085496168627544240),(1954,128649974784093),(1955,73753441132048326315131060),(1956,1121529914053157045),(1958,9187564044322738634842),(1959,864776896872423488),(1960,436899197472923677),(1961,136905507012789),(1962,864754356279836694),(1963,7084067686645966045206),(1964,1121529913449144499),(1965,105563586043937),(1966,1035933474257379361),(1968,864793391291850816),(1969,56825306493165181198278796),(1970,1026919682966642856),(1971,126456051982451),(1972,837755299107913761),(1973,15503540359),(1974,4353823448651587272742),(1975,15704481907),(1977,1053965465556934752),(1978,1040455771689918624),(1979,85771571437601),(1980,126456051982426),(1981,9224466536920633409704),(1982,1094498969231794357),(1983,125904550895649),(1984,1053944579600900150),(1985,132504104411281),(1986,67706967183899385264341088),(1988,122608902602918),(1989,3579060197555785957402),(1990,837768498281513083),(1991,16241868923),(1992,106115422855328),(1993,7084207325725359611937),(1994,9224457511030217990317),(1995,70727916309038398219673632),(1996,581890458266038818775526473760),(1997,75566091820550744108662930),(1998,409861652897472526),(1999,105563317608481),(2000,102266796204086),(2001,85772108308513),(2002,1080966172666757142),(2003,864793391291703329),(2004,810742502202146832),(2006,70729835211835304326545543),(2007,83571206004825),(2009,409875398806208537),(2010,106114214764689),(2011,66497856869826268782346380),(2012,83572548124705),(2013,1117019164310954048),(2014,15436013658),(2015,8486186877131357364311),(2016,16643973210),(2017,136355548946544),(2020,864726316786909206),(2021,810746350761476216),(2022,869298643206905946),(2023,8633913954306984509462),(2024,8486150854381987700785),(2025,873801143523885190),(2026,1008908579233275962),(2027,616563056637872157411526582429),(2028,1058448729051349127),(2029,12483264539),(2032,136355684073591),(2034,124807523049625),(2038,136354878759031),(2040,1080990362393010288),(2042,409875398537748497),(2044,8412715216040072102030),(2045,1085496168560328873),(2046,1085496168560468137),(2047,1035951071812313184),(2048,106114483224733),(2049,5387097863744825597981),(2050,58337017233059922631131160),(2051,1008912432020783137),(2052,75264561576132708438302900),(2053,106115422724241),(2054,56523075042764573104979992),(2056,1040455771018895529),(2057,102815948218507),(2058,596758433233301061579059945504),(2059,1058457525144404102),(2060,1080947480969617497),(2062,837753100084912186),(2063,702645111263797276),(2064,684600475714789463),(2065,4612231017210728382493),(2066,75566829870458227945439386),(2068,1008908577555087382),(2069,137455330025667),(2070,4612231017210325721117),(2072,85772108693537),(2073,9187564044875917402320),(2074,7158178970497184915590),(2075,9150454359204419666040),(2076,8929093430319905046642),(2077,564568668182777957857818312857),(2078,619043469044415206317796597894),(2079,7158178974346951868550),(2081,1008911882129981473),(2082,1022419930287661190),(2083,67706930290402990635401249),(2084,78619242397722),(2085,68916999808162835058630795),(2086,391847256132943898),(2087,1117015860943790113),(2088,1008906376451637281),(2091,136355683680375),(2092,15503646743),(2094,4722915986902551945278),(2095,133049564938337),(2096,279255614637711374),(2097,75264487757631218826027176),(2099,11812470913),(2100,105561304514670),(2101,1094497319091937461),(2103,132506990280849),(2105,9150404786069051392062),(2108,9187564032779745771693),(2109,7674638256168789745799),(2110,1044962122311278735),(2112,950324398467506198),(2114,75567051289957547585790125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa0d5cd9f0565 0x252c44c89d50996 0x1040ba8bf10356 0x27cc2688d6e85bf) (w 0x6ac5f88d8f05be 0xb7e0ba8041121a 0x6561848195206d 0x6544f782e50c69)) (q (w 0x5d40208bf11176 0x13fa01ec2df007a 0xf6020803d096a 0x10633082151645) (w 0x6a40d683511361 0x1a3c22e817c82eb 0x1a7c34b868d0d5a 0xb7e4d787a6832b))) (q (q (w 0x1e3a173cefd0ffd 0x180c3b443c389ea 0x114c22644cb8e7a 0x1b540b1869689a3) (w 0x3b0c3d744ff9b62 0x12c61b184b08a4b 0x20d229cc60b1759 0x182c63a44c98992)) (q (w 0x178e1018c128b33 0x26a2330c3611475 0xc945464667801e 0x1d0e0c58e448d1f) (w 0x23c7c32920c1 0x182459d40018c82 0x209e304903c8c83 0x28aa439c6092049)))) (q (q (q (w 0x6ec5b84883997e 0x1c9e0c88726910f 0x4212485cc930cb1 0x272c2004915997e) (w 0x24964928a108803 0x32fc79d492b953a 0x185631d86149267 0x27822fec5cf0bf9)) (q (w 0x23ec41a49358386 0x7e60d081f891f7 0x20ba4a5c5cf089d 0x15c46e482f997e) (w 0x26461948ed891bb 0x37a24cbc16d1d81 0x191c6b949a384be 0x108e1a484228c8f))) (q (q (w 0x204a261c6490985 0x190c27e4649864a 0x190e321863089fb 0xcd2053c329014d) (w 0x3002409c32d106a 0x176400049a9805e 0x26f665f8a7c8003 0x3a1a2f1c5e31215)) (q (w 0x18fc2e3490b836e 0x237600188dc8b8f 0x219a4d1c2551345 0x175427e48678b9e) (w 0x278625a8a9e89fb 0x30f24f9c6fb0051 0x20be64c89c3105e 0x18063bc86010f11))))) (q (q (q (q (w 0x12424fbc6fb0e71 0x38435e4a01846a 0x28ae4348c68940f 0xd0612089730681) (w 0x1b9251ac1630db5 0x6aa51dc6eb0c72 0x9046374a3d83ae 0x1f3c2fc874694af)) (q (w 0x32fc749856294c3 0x174c152874c8ac7 0x29f60ce8bc6854b 0x1c5a546c8191a9d) (w 0x123435e4a9d88ba 0x2064260845d1f5e 0x3e8c07d86be953f 0x2c0e6d5822e81f7))) (q (q (w 0x2c3635e80df0e51 0x4c40968051029d 0x4b610f814880a3 0x87e35a82cf0ea9) (w 0x1312591c1852001 0x7f41194b3b83fe 0x37fc4674b53916a 0x2a614580a896af)) (q (w 0x1dba5accfc90e79 0x21d438f4b71a09e 0x29e24780a690eb 0x1d545d1ca510f79) (w 0x2f1e3198f9a975b 0x3ac25ebc0df14b9 0x3e4468a884b00fe 0x170a5f8cc4302be)))) (q (q (q (w 0xf461645c3886e 0x17543a64c019a62 0x57c80045d58e3e 0x131e60084c69823) (w 0x16d2609ccb70f9d 0x14ee2c4858b0a76 0x3d6260fc1cb15d9 0xd4c72382b303da)) (q (w 0x66c49c4c218396 0x139467085b29273 0x1c5a2d9c247036e 0x2b0c5e34c2388a6) (w 0x1d5a561c2770612 0x239647286d3060e 0x31e20a4c0510291 0x243c1194bc78496))) (q (q (w 0x377c67988fc921f 0x2f4c104890e985b 0x2f6c6d681d701de 0x152c1e18552987b) (w 0x19bc5a084d49883 0xfd425888830ac2 0x1d9a258c517096a 0x3c5a441c76b0ada)) (q (w 0x1fba5a0c9b31056 0x31d63fe8c6f8ada 0x200263cccbd0899 0x372416d830304ce) (w 0x324e07687309917 0x2d1621a88051689 0xb6616c803d0051 0x325e3d986050e95)))))) (q (q (q (q (q (w 0x327e0af8cb91095 0x9b2651c0ed089d 0x16e4604426d8496 0x1fa2652cc411813) (w 0x8440fc47e98412 0x1366fb82d5009a 0xb5667584031505 0x25bc5358a1d0ae5)) (q (w 0x3c92201c4b51956 0xd45884a1d8b5a 0x2d145604cb580fe 0x15b47e84ccf8a2e) (w 0x33ae2b687d099c3 0x3c00990030d01 0x16042934d1d8012 0x15ac3a74d218716))) (q (q (w 0x46c2414d2b8ea2 0xbdc5f282f29a5f 0x6fc4e5826097cb 0x49436949cb8376) (w 0x35066e587450232 0x359e35281630dc5 0x35da600cc01119d 0xb043af4d6f807a)) (q (w 0x5bc3494d738d7a 0x5bc34e4d778e42 0x3c343944d7b8ebe 0x1468f8ada9b27) (w 0x1e54300889e9a3f 0x180669888350eea 0x227e5e48a950da1 0x1824369815f1a59)))) (q (q (q (w 0x6ac16c4d2d8dce 0xb62358c6b11c9a 0xed44e14d978df6 0xd8c4d54d9d9932) (w 0xda4407842a9357 0x138c30385b08857 0x368e37d872a9b3f 0x1132051c37f0145)) (q (w 0x265c35b437f88b6 0x36fe426862c9b6f 0x3a7a53fc30914fd 0x5bc3534dcd83de) (w 0x9a44c64dcf8ed6 0x26363b2875b0d2e 0x1a3434c86a104d1 0x26364c6816b02de))) (q (q (w 0x2e526e8c40f142d 0x99c7704dd58742 0x205c1b44de98b5e 0xdb431848179762) (w 0x12f624684bc9763 0x2132493c45b124d 0x21c0194c85990a 0x1292704c37703b6)) (q (w 0x1dac25a876108ba 0x2c2c35b8b330a2e 0x174c3b385c90ede 0x38240138a13007a) (w 0x2c2c35b804302d2 0x14741bb81db188e 0x174c3b38b330a3e 0xf434b85c90ede))))) (q (q (q (q (w 0x20422488b48087 0x76c1bb8c470086 0x1d7445c85d30ece 0x36da021c03d0dee) (w 0x8c45b78f651682 0x1d843af81d51d36 0x1d9441a82e3096a 0x76e040803d0eb6)) (q (w 0x3c435b8e9716fd 0x112601e8761106a 0xf43b082e31309 0x26145408882930b) (w 0xf741fc83f70892 0x1bdc0ed808107b2 0x1bdc0218d89007a 0x3a5a0edc03d0eba))) (q (q (w 0x4942424449807a 0x2aea540c40f130b 0x98c61d4db788b6 0xf455782db0d6e) (w 0x1d7c2bb812503e6 0x3a6c39e869705c6 0xb6e01e86f703aa 0x1bdc61dc0871fb1)) (q (w 0xf43ae81db05b6 0x13a45988bb09c13 0xf4554883505c6 0x76c16d8e091b16) (w 0xf43ae86f70086 0xd741c58fac8087 0x2ae43cf41db8006 0x13bc27587b10fb6)))) (q (q (q (w 0xf442542db9cc2 0xbc58d82ba8717 0x21c0ea8c3b1426 0x265c34f44eb8006) (w 0x1a6e34d869d0d1a 0x1e7e414802d0355 0x1f6e41d8e5f1add 0x2aa65988d8b09d1)) (q (w 0xf7410589cb178d 0x20d434d8a8d094a 0x29346a7826f007a 0x37465e883d1b16) (w 0x8c400480030402 0x21c554882b03aa 0x12d41c582e30f3e 0x1b2a100cc3b09d6))) (q (q (w 0x1eac3ff87bd167a 0x1a6e0b586ca89d7 0x1f6a0edc1db0a55 0x20440ed8b33107a) (w 0x2040ea8d8516de 0x76e3cf82e30402 0x76c628890d000d 0x80604381d50006)) (q (w 0x1e7e48b8a5900dd 0x23943cf8b811aa9 0x65616c8835032a 0x3645af8d7900d9) (w 0x67418b8f09032a 0x8041258b6f1b12 0x14021803d05c6 0x8c400181db18a2))))))) (q (q (q (q (q (q (w 0x366224808703aa 0x75406c8be70565 0x24c0478144832b 0x2c5c598899c833b) (w 0x9840ce83d50a8e 0x21c1188e9b007a 0xa4c6c488d70372 0x6920cec1d50566)) (q (w 0xf40ce88111d5a 0xa4c14a88d718a2 0x75445a8f090566 0x76c00180d9010e) (w 0x407c4e9901c81b3 0x65406c879f00de 0x37400284490086 0xc0ea81db0572))) (q (q (w 0x282a037c1d51c1a 0x304c3a340d9875a 0x6762ed8744832b 0x65a06cc3b301b1) (w 0x28320cbc43b1c5e 0x22fc41488b50a92 0xc04381d51d36 0x3f6c4d741a5896a)) (q (w 0x76c0d242018d9a 0xa9615282d8834b 0x2602037c1a500dd 0xfb4069810b086a) (w 0x2c440348219012e 0x34c1ba84748217 0x7442098b010066 0xfc478a810b000e)))) (q (q (q (w 0xe2c04080351bfe 0x1bc01e800902be 0x203c0bb403381e2 0x2060018586806b) (w 0x21ea019c0330891 0x9f4464410b83b6 0x6b42a38c5a834b 0x17c40d2810b0742)) (q (w 0x2c4fc41d19cbe 0x1af42fb86cc86eb 0x397c1ba862c8717 0x15a21bac9d504fa) (w 0xd7c1b18379175e 0x307c694906b0836 0x3af44f5822100ae 0xd4c1ba81ad1162))) (q (q (w 0x397c0d284e303a2 0x42c2f889d504fa 0x2d9a02bc87b1cc2 0x2145b5410b8742) (w 0x2edc02c41d18006 0x8541068b190006 0x22ec1278b6d098a 0xfc67bf876486eb)) (q (w 0x3b4c1f887271bfd 0x104e01e83f189fe 0x18a21ac1650d01 0x27641cf80670eb2) (w 0x10d437b406780fa 0x36c40af8402886b 0x37fc36b8ed50dbe 0xdac4284587865a))))) (q (q (q (q (w 0x18b45e885388d03 0x1b7e0dc89828daf 0x384a3cfc5c51489 0x14aa015c02b03b2) (w 0x7721c9c39303de 0x1f6e01281e70002 0x18c2458cf330db9 0x1b7448b88b1047a)) (q (w 0x1ba42f985c50c7e 0x18fe3cf86e8847b 0x1e7e36c8de90db5 0x16bc77082631b59) (w 0x1b4436d856d0dc2 0x2b8c36c86d30f3e 0x18fc2b584b50dc6 0x350a11ec6e9047a))) (q (q (w 0x135a31fc2070bc6 0x185a3cfc4d907d2 0x6a2bac63b0aea 0x294150872d0e46) (w 0x55c11d828b0342 0x32dc1998dc91bee 0x18f418186030652 0x35b46948bf6814b)) (q (w 0xa2e0b68bd68343 0xa7c150c5d70051 0x22c62468a168c7b 0xa0e1418b2d1f6d) (w 0x42464c3031af9 0x1f124c1c313062a 0x81446f499d9f7e 0x276613981529397)))) (q (q (q (w 0x25a24f5c33910a9 0x114c25249f980e6 0x29168008c2e941b 0x35145818a7f09cd) (w 0x81c3058969049e 0x85474985b492d3 0x29fe28b8374949b 0x22ea554cb15187d)) (q (w 0xa255ccd2313d6 0x2ae466b8073113e 0xb8c1a1815f030a 0x662580caa9007a) (w 0x2a62580cb011ab2 0x148c66b88c70116 0x245c45d82fb13d6 0x2aa41a18b012016))) (q (q (w 0x162045cd230bee 0x8541068d1703d2 0x278c3a34aa98b6a 0x18342c68d2d0cf2) (w 0x1cc2c483c90c6a 0xb8c53d89730442 0x22c45d834302be 0x1847be8b949603)) (q (w 0x8bc6858503041a 0x1f2c33c80730462 0x130436e87cd205a 0x231c3148917118e) (w 0xf7454c4629922e 0x57c17d85f70c52 0xc4c48b88c70686 0x3ff46918b011852)))))) (q (q (q (q (q (w 0xf40458f431552 0xc6e946299176 0x145c52684c5041a 0x22ec7a1862916da) (w 0x33fa314c08b007a 0x1dc5f44a4d8c76 0xca6194815b02ae 0x1aaa54cc3031005)) (q (w 0x2aa65b8869b171e 0x18fa580c2e30c61 0xcac39b463f8c16 0x361c581cd31007a) (w 0x2c6e1bb866c9623 0x2cb658180451561 0x1f2a599c2591621 0x1ea25b3d05f04b2))) (q (q (w 0xee44354b6b9cda 0x2ebe75d8b108773 0x2cb25d8cae30ea5 0x417c5884b2d906a) (w 0x207c3fc4bd19cc2 0x2d446a5876c903f 0x18b456d8cd5007a 0x81400580dd0fba)) (q (w 0x50c5818ae90c16 0x237c07c4ae981ba 0x2143188bd79996 0xc82f8b03008a) (w 0x2ba475d82050016 0x2f9e19a876c95d3 0x12345028a430ffd 0x40e440087bb0eda)))) (q (q (q (w 0x253405b82f105f6 0x3dac3fc866d17a6 0x1e445888ccb0ad6 0x1fcc75d905f1606) (w 0x73c12588aa97d3 0x93c04548ab8a36 0x2fdc1118c3e8117 0x1ea44e387ff0a2e)) (q (w 0x1fe440087bb091a 0x13a482f8ccb0ad6 0x50c5f481fb0fe6 0x2c0c022863115d2) (w 0x1fe25f4cebb20be 0x15ac4a0850d0b02 0xbc3f984e91996 0xfca286cc89005a))) (q (q (w 0x18b2609c02d004e 0x30ee3368bd3016e 0x1e445748be91826 0x304c3c88c3a95d3) (w 0x2b8c0428bd697d3 0x1f2c59982050016 0x2f5e5718ebb15d2 0x284c1eb85050d09)) (q (w 0x1fe41fa8b250466 0x2c0c5998ccb0ad6 0x2ba43e580dd0286 0x2f5c57187f31d76) (w 0x30ee08284789667 0x24c44bc84d906c6 0x8945fb85890ace 0x316e57383f50452))))) (q (q (q (q (w 0x145c5708c3b12c5 0xe8c3428363075a 0xfd45738c5b07ae 0x1f74665856b0ff2) (w 0x13a457487cb0f22 0x7ec5eb8ae30fe6 0x1f2c12c86311666 0x2b8c75d8b0315d2)) (q (w 0x2b8c2864963808a 0x9645718baf12c6 0x179a12ccae90f96 0x14363198207139e) (w 0x1fe24b1cb670c61 0x1fcc60d856b1156 0x2b8610381fb09d2 0x1fe445582451835))) (q (q (w 0x2b9e27487f30ad6 0x18aa574c60b15ed 0x3e3c3738117060a 0x2afa182c7531002) (w 0x1cdc6778acf0936 0x1db401e8d450672 0x45c11a87dd196e 0x93c5f3449b82be)) (q (w 0x200424d83048c57 0xc163a986e716ce 0xc1424dc0730f1d 0xc163a986e702be) (w 0x273a315c2350c55 0xc123c7c2070c16 0x56255fc7dd13d6 0x2c0c4a749f993f2)))) (q (q (q (w 0x27e43b6883505f6 0x253e08a815f1606 0x27e625a81930f3d 0x2cce25a83e509b5) (w 0x1db25b5c03d16d5 0xd162fc8b6b068a 0x2002315cb030c55 0xb3c3ff4b6b868a)) (q (w 0xeae0db83aa975f 0x2c425ebc56b1c01 0x2c463fc87eb0ada 0x1145818b671561) (w 0x1b9c072875296cf 0x2f9e3ee8119024a 0x86417b8e550ea5 0x30ee08a86330426))) (q (q (w 0x4945f38c350ea5 0x1e440db8c3b0f76 0x9d43364c3b8c66 0xbd46658ae11906) (w 0x23d43c88d8305ee 0x81c5708cca98b7 0x139c2cc8cca95c3 0x2b841178bc1079e)) (q (w 0x18cc62d8be7061e 0x464373811516ce 0x2b863dd81250ea6 0x3740768bdb0e6d) (w 0x13a458d851097cf 0x2f3c29c822304ea 0xc3c57e82f705ea 0x46409286e70ea6)))))))) (q (q (q (q (q (q (q (w 0x2c6e57081150c66 0x30ec1258c1b0f76 0xf442874c5b95c2 0x306c5a881e503da) (w 0x1eec0928b1b0ea6 0x316c3fc856b0fe6 0x2c6e5708c3b16ce 0x1b9c3a9830f0a71)) (q (w 0x306c3dd8119024a 0x332c2b687f90496 0x30ec5708b1b0fd6 0x1cda570cb67022a) (w 0x15f46c6850d05ce 0x296c3ee865917d2 0x1db411a84b50f96 0x323c1258c1b049e))) (q (q (w 0x18cc3f5856d0ff2 0xb9e2738b671996 0xb9c3a98a691001 0x187411a824f0eda) (w 0x1f2c6f0856d0ff2 0xb9e5b387eb096a 0x18cc11783cf0aa5 0x81c5b5875294d3)) (q (w 0x37841738a6903e6 0x139c66584b50f96 0x1ffa173cae116ce 0x2c6e229845b1582) (w 0x2f9e5818be702ad 0x7cc10383450ea5 0x1ea46f08be6868b 0x2b8417384b50f96)))) (q (q (q (w 0xf6c0308a1285cf 0x19340308cda95c3 0x1cc4624be9919a 0x3e6471a87529837) (w 0xb9c0a18b030f22 0x316e28b8e389877 0x266ac1d715f1 0xf62677c1d503ae)) (q (w 0x306a67fc2311a16 0x15fc48d4d2d85ce 0x246e67f858a8aff 0x2c02c81d701f1) (w 0x39545b54d599906 0x1ffc2468a4296d7 0x50c4008c5b0f76 0x15ac3fc905f05ce))) (q (q (w 0x290e5e88ccb0fe6 0x35be4e1851720f9 0x1cc17388c50f51 0x332c11681d7045e) (w 0x2b8a462ca4317a2 0x7cc5b54a4385ce 0x2dae1738143045e 0x1d4c5b580731dc5)) (q (w 0xb9c57182e70286 0x182c5a348c5918a 0x50c127876d0c6a 0x2316462823505ce) (w 0x200417381431831 0x50c5f387a8968f 0x15b43f58b6b85ce 0x23165e888c50ff2))))) (q (q (q (q (w 0x23141738e551761 0x332c58d87a8918b 0x23143f9856b0ff2 0x1ffa462cb4717a2) (w 0x7646c24b1ba02a 0x2ec61fa8588968f 0x290c3a98e5516d5 0xcb441a8df49487)) (q (w 0x20d45218a9a96d7 0x294254dc2d1065a 0x1ea407682e70286 0xf1c68747bb8f76) (w 0x1cdc0eb85110462 0xb4454d87f90f76 0x33fa1e3ca4309d2 0xfd43368cd51a5a))) (q (q (w 0x9647058c8311ea 0x1ea417383c70ea6 0x1fe212cc8c50f96 0x11412c83c79e06) (w 0x290c3f98ebb1606 0x2afa12cc32d106a 0x1f2c1a1833d031a 0x9643b681cf118a)) (q (w 0xcb460d8230865b 0x1db417387a9007a 0x1144b1425984b2 0x1fe42b58ebb1606) (w 0x290c3f98259049e 0x1145218d34865b 0x1ea619688351606 0x1b9c1968c5f0ed9)))) (q (q (q (w 0xb9c0a18b03066a 0xcb43b68835046a 0x292c36447bb84b2 0x23143e587bb030e) (w 0xcb43b68835046a 0x34fc33647bb84b2 0x75c5988ad90e1e 0x1fe41fa87bb0e6e)) (q (w 0xb9c3d4856b15ce 0x1fcc27488c50f96 0x29023ddc2591486 0x1141e383f517ee) (w 0x23143e582e71606 0xcb441a87f31d76 0x13a40eb8ad90f76 0x1c3c33643c79486))) (q (q (w 0x2b9c3fc89b307ea 0x2cc41e387a90ad6 0x1f2c17381d715b2 0x290c3f984e9118a) (w 0x159c58d43c784b2 0x21ac26c8b09199e 0x2b9c3fc81bd07ea 0x2c0c3c887dd0ad6)) (q (w 0x23143e582e70286 0x1db412c8a430fe6 0xf1c39b87bb065a 0x3aec19688350c62) (w 0x96658180451486 0x14e2196c1932075 0x2ffc1e943c7826e 0x162404385b50a82)))))) (q (q (q (q (q (w 0x1506127891b1c16 0xfd4665829f05ce 0x15b43fc88c50f96 0x19b612c87eb16ce) (w 0xb9c0a18e550689 0x1d4c40082591996 0x50c3158588868b 0x1f2c1fa861d05ce)) (q (w 0x2d9c2b687f9118a 0x16d23d4c2590fd6 0x2fcc2c547bb8afa 0x1f2c1fa829f0f76) (w 0x1fac2b687f9118a 0xd143d4861d04b2 0x19b43b688010606 0xb9c0a1875316ce))) (q (q (w 0x2d9c66582e715c6 0xf4596434584b2 0x20d412c8b108c3b 0x39841a28737007a) (w 0xb9c5178cca8cdb 0x261c30e87a984b2 0xd1439b87910fba 0x30ea30ec8c50f96)) (q (w 0x1ea420886c9059e 0x18743ff86311996 0x2c0c02287910fba 0x20d412c88c50f96) (w 0xd1439b803d0eda 0x19b230ece611002 0x23143e5861d07ea 0x1b9c1e387528c3b)))) (q (q (q (w 0x1db417d83070606 0x20041a28737007a 0x2d9c43589791996 0x23143e5861d04b2) (w 0x1b242158bae878f 0x1e443ee8269093a 0x332c400876d1876 0x20d41e3862b14ce)) (q (w 0x50c1a28737007a 0x9645b3897905ce 0x10ae46287cb0c3a 0xc1436b894f1b05) (w 0x18ac2c4855f0856 0x20d417381430f22 0x332c1a28737007a 0x9645b3886b07ea))) (q (q (w 0xf1c46287cb0c3a 0x20d412c87eb103e 0x1141a28737007a 0x36b2022ce611606) (w 0x75c01e876519ca 0x16bc0d5876e8287 0x137c6d682630b26 0x50c0eb85f30c7e)) (q (w 0x22dc3b8803d040e 0x75c13e80450356 0x1d7a0a1cdad007a 0x96601e80711bc6) (w 0x384022803d1ead 0x962173c03d0eba 0x2c628807301c2 0x2c5c5108287186e))))) (q (q (q (q (w 0xb9c22984630ede 0x1d746d6873d03ae 0x30f20a1c03d0286 0x50c35b882b0eb6) (w 0x87445e4143807a 0x309c0f68f65186e 0xf43b28c4904e6 0x50e0a18dad03ae)) (q (w 0x1d7212cc225184d 0x1764432856b1556 0x13e40388835053e 0x50c27480450ed2) (w 0x212c4054287807a 0x1c41eb84b50ebe 0xa1c69c82510b02 0x22d403082b901ba))) (q (q (w 0x1cf477482590462 0x50c274886103ae 0x40446444259807a 0xba46b282b919c6) (w 0x9640fd82eb05ba 0x13a40eb87650eb6 0x9666d6803d0286 0xa1e0ad8083156d)) (q (w 0x3bc3ae84b30d6d 0x3bc14386b685bb 0x374039803d00e2 0xa1c04286f6850f) (w 0x237c0a184e905da 0x9665ed803d04b2 0x1bdc13f82dd1129 0xf40388087010a)))) (q (q (q (w 0x9cc5e3407184b2 0x1a5a143cdad184e 0x17aa038c03d00e2 0x212c601876f141a) (w 0x1a5c41a876107ce 0x166c3ae88bf007a 0x40440f68dad0b3a 0x84c12c876b04c2)) (q (w 0x75c038823111be 0x9643b28287007a 0x2bb445a4071807a 0x2f5c3b542dd80e6) (w 0x1da43b28835050e 0xb7410284cb0e7a 0x1cc46f81d704b2 0x172401e814300e2))) (q (q (w 0x98216ec03d0eba 0xb9e01e8c371e92 0x1dbc1738c212021 0x237c109825905ba) (w 0x75c03880730462 0x9cc6d64071807a 0xf41218249186e 0x1c6613807104b2)) (q (w 0x34ba16ec5711106 0x171463e42e7892a 0x93c7a1833c85d3 0x10bc6a88b3885db) (w 0xc0c55a43058876 0xf1e1288df0868b 0x112215cc470089 0x122c451442f8bfa))))))) (q (q (q (q (q (q (w 0x5cc35f448b8912 0x12ce31d86cc893b 0x4012265ca030089 0x112129cfb504a6) (w 0xd3c2cc44a98952 0x1294349459386a6 0x187604181988b3b 0x1f32259c4b30d7d)) (q (w 0x1ca2315c6ab02e2 0x33dc3de466d966e 0x1af423187bc8d93 0x118e2278451081e) (w 0x1b5e35f80e31a9d 0x20d2373c58d169d 0x18e43534737969e 0x18e439a47538d5a))) (q (q (w 0x1db641a803d0e76 0x1e466ee863b0e39 0x1123d4c6090089 0xc243c847bb93aa) (w 0x1ce431b873a8f97 0x1cac31d873a8c6f 0x1fae07680288fbb 0x1f2e41a830b0f95)) (q (w 0x1f7641a803d0fb9 0x1bea3f9c4f71e0d 0x13241a147f99a82 0x20d401e86368fff) (w 0x1d1c31d87568c6f 0x207e30c8b789003 0x18ee375863b0db9 0x219625a83f50771)))) (q (q (q (w 0x11245bc3f507ad 0xd3c4c945ab8b56 0xe1401a48c5869a 0x1ee201ac52906be) (w 0x3bd43c243858c72 0x6ec0df84cc8f0b 0x18e43ab494f8382 0xe143df46398ea2)) (q (w 0x17ee2fd877c870b 0x33da4b1c49b045d 0x2ecc3944a0d9bce 0x28ae5158834945f) (w 0x1cc1fa84b51235 0x31a412788c7007a 0x28ac0af815b106a 0x36f430f86371bae))) (q (q (w 0x31a441a824f118e 0x13140db8b188c6f 0x93c31b803d0b6a 0x215c25948c7906a) (w 0x231c28b8d9d1452 0x1cc691863702be 0x20d430f824f045e 0x93c1a185fb0fba)) (q (w 0x20d412787ff106a 0x375c48344b38c6e 0x187c833815f0326 0x12cc3b68ea7106a) (w 0x215e47d833e8fff 0x3a9c31b803d16aa 0x91c2598241099a 0x23ea463c8350ffe))))) (q (q (q (q (w 0x18dc7538835007a 0x294c31c49078966 0x186c483833f0612 0x91c12084cd0eda) (w 0x3a9c2388de70ffe 0x20d401e86370966 0xe1453286388c37 0x234430d8045177e)) (q (w 0x133475384711bce 0x9343a982470482 0x20d401e87ff0966 0x18dc0e288c70a06) (w 0x2bec57f88568c37 0xf430d8b050bd2 0x12cc12084cd1d4e 0x18dc41a87ff048e))) (q (q (w 0x133420a8ea68c37 0x1ffc12384b30482 0x3e741c24415906a 0x28ec30d823300e6) (w 0x1ffc1268753082a 0xe16259861f106a 0x18dc7a990631609 0x12cc12084cd1d4e)) (q (w 0xe1441a87ff048e 0x9045aa84cc882b 0x18dc753846d0a4e 0xe1441a87ff048e) (w 0x18dc01e88570966 0x133625988351d4e 0x18dc30dc03d10ad 0x187e25988351d4e)))) (q (q (q (w 0x187c19c873709b9 0x105426688c71a42 0x3a9c3ff8247070a 0xce631b88350966) (w 0xd0c1238f2f1ec9 0xce44a78637106a 0x3a9c31b803d11f6 0x18dc753861b106a)) (q (w 0x21a441a4385906a 0xce410a88ba882b 0x13361c284b3906a 0x13245828f110f21) (w 0x186e31b8385082a 0x1f7419c81f3103d 0x187e31b84150992 0x200439bce7b0f95))) (q (q (w 0xbec30d80450c3e 0x93c19c84cd067a 0xe1420a84c9106a 0x1cdc19c43858c6e) (w 0x10542648835049e 0x41ac50144cd8c6e 0x148c266879106ea 0x12cc58c833d07f6)) (q (w 0x129c2fd8477085a 0xe1441a803d1226 0xd0a1bac6370b1a 0x3a9c41a803d11f6) (w 0x274c40043fb8c6e 0x3b419e863b099a 0xdd40af87dd030a 0x18dc1fd8415094e)))))) (q (q (q (q (q (w 0x20d401e80290b1a 0x28ec389863886eb 0xf401483130612 0x3a9c23888d1106a) (w 0x371c42b8637070a 0x91c1208ea7129e 0x20d401e8385849e 0xdd61ba83390c6e)) (q (w 0xbec2668b791001 0x105426487dd067a 0x7cc31b88350c32 0xfec1ba80450672) (w 0xf431b8339070a 0xdd68398339906a 0x1fd21c2c3390c61 0x41743fa43fb9642))) (q (q (w 0x129e1719048882b 0xf411a83350edd 0xb8c2538bbb045e 0x182c5e282fb0672) (w 0x233219ac4f9000a 0x5640398a1319b6 0x141718115066a 0x1aaa19ac4f90016)) (q (w 0x58c36587cd0806 0x1f840af816102ce 0xcd4259c6e90f2a 0x3d4439c4335824e) (w 0x1eac25a87cd1b4e 0x13263de81270dd2 0x1fb444a89f70f55 0x49c25984c9066a)))) (q (q (q (w 0x2f608a80b7017a 0x23743d584b313ed 0x4547b586830252 0x2c842cc87f4866b) (w 0x17c4ea804509ce 0x132619c87ed05c6 0x2e0a266c2e31649 0x40dc3b782fb05c6)) (q (w 0x2f7a2fdc4cd0672 0x1fd43fd860b1212 0x1e543f0856f0ada 0x18c430cc8df0fda) (w 0xce42fd805705c6 0x2f413d82f08c37 0x186c04280870d06 0x2f74119461b8bf6))) (q (q (w 0x186c39c82e3099a 0x17ee2fd82f104c6 0x186e04388eb1d35 0x45430fc2e302ad) (w 0x13322fdc5fb0c63 0x8b4638876f02de 0x21c34187e1017a 0x25d404186ab1d06)) (q (w 0x1fb42b68ab08c6f 0x92c3fd897d05c6 0x21c34180bd045a 0x18e619c89751d06) (w 0x1ce431dc0ed0f55 0x37431c8bdb0e27 0x18ec15646378c6e 0x71417182f904c6))))) (q (q (q (q (w 0x25d40438683017a 0x18dc0e587391d06 0x18e430583fa8c73 0x11431b81cf0fda) (w 0x21c34180bd12fa 0xce417189751d06 0xb8c305841487f7 0x17ea20ac3390be2)) (q (w 0x1eac259863781da 0x25cc6a3830f0c73 0x18ec2fd473787f6 0x20c355816f0c77) (w 0x1dbc6d687390e6e 0x1fb41fd903705c2 0x2aa42594415882a 0x3b43b785fb02de))) (q (q (w 0x9d46a387ab162a 0x10546d482f10e72 0x2f41fd87950fc2 0xc4431c44158c66) (w 0x2e3413d8d470e72 0x2f420a8bc505f2 0x21c0d9427b87f6 0x351c10c89731c4a)) (q (w 0xfec3ca8b8d05ee 0x3634389441584f6 0xc3c25985fb01ba 0xfec3f082191a8e) (w 0x17ee3ca827b1546 0x1aaa31cc3fb0c75 0x1a6c0b4876f049a 0xb401281090d96)))) (q (q (q (w 0x57c2598add0d06 0x359414987390c72 0x2a8c1fd87e11a8e 0x10542fd82f3121e) (w 0x10ba259c27b0f2a 0x1eac3de8c730c32 0x1aac0b786390e72 0x12cc5bb82430ede)) (q (w 0x17ec179890f044e 0x105455183fb05c6 0x105619c879504f6 0x1322217c61b0d05) (w 0x18cc305842f066a 0x1fb219ac27b082a 0x12ce19c82e31642 0x14241ec85811961))) (q (q (w 0x1f340c086368993 0x93c1fa86ab0ede 0x31f403187fb011e 0x75c39c82e3077e) (w 0x13a471284c90f56 0x8cc19a84b307f6 0x1fd413d842f010a 0x200c30480450c16)) (q (w 0x1f32031c4150c66 0x26e4225847f03ee 0xe5434287fb0ad6 0x1eac207806307ae) (w 0x75c264836b1a16 0x21471282330966 0x1143fa84e9085e 0x182430588030f7a))))))))) (q (q (q (q (q (q (q (q (w 0x9ec20a86330be2 0x3f82031c2e307f6 0x214422899b11be 0x25f434141f780c6) (w 0x18c42390571ed6 0x266c72641f783ee 0x20f20fbc06303ee 0x75c422427b9ed6)) (q (w 0x1a0c0428233107a 0x18c0fb80bd04f6 0x2f619c8b0080c7 0x18a0fbce5f1601) (w 0xf439c427b840e 0x1b2a19ac32b1a62 0x25f402243bf9b7a 0x3b457c873887f7))) (q (q (w 0x18c11487ab01ba 0x105604280870d06 0x5a431583bf0edd 0x10540ad86ab02de) (w 0xcd40318083044a 0xeec5cb433580e6 0x49c18780cd028a 0xd0c27f43bb837a)) (q (w 0x1daa1ddc15f0776 0xefe3b8876905d2 0x25ba20ac58d1171 0x3c640d0442f88e2) (w 0x10bc769444b9992 0x44a217cdff09fe 0xce433843938726 0x132619c89e68967)))) (q (q (q (w 0x1d7a2fdc249186d 0x13263b48d310992 0x22342e980710ecd 0x3d4439046098eba) (w 0x13241b680710ebe 0x18243b0875d0daa 0x1b547a8875e8993 0x18663b0875d0e42)) (q (w 0x7fc2af83cf1919 0x2c147888ec917be 0x1d6c229845b0ede 0x3d3c25f875d0eca) (w 0x186416e81430ed6 0x1d7a0a1c3390ec2 0x50c30487710966 0x34c41f884b50992))) (q (q (w 0x132619c89368287 0x17662ec82471f95 0x17662ec85fb1095 0x30dc3ad8e231909) (w 0x57c2ec83431096 0x400407d45d984ee 0x2dda2fdc15f1202 0x1866319834314ae)) (q (w 0x404c1218cb51099 0x18644258f5b0eb6 0x12dc0af85d90bf6 0x1ada2ecc17304ee) (w 0x31f43b545fb893a 0x1d6c3048c371d16 0x2fc40b98e1d0ee2 0x176425b82e31096))))) (q (q (q (q (w 0x3d6c1878a148c33 0x17662ec86190b72 0xd0c4fe824d11f9 0x176625b815f0bb2) (w 0x12dc7d1900b1bbd 0x176625b85d91d2e 0x3e8c6ef816d04a5 0x3e7c129c4b702be)) (q (w 0x1ca462a893e8c33 0xcfc39a82fb173a 0x32e472b8893049e 0x175c0af803d0686) (w 0x5cc304461b835e 0x3acc7c9461b8c36 0x3c7c01e827f1a32 0xf43ad882b1c8e))) (q (q (w 0x30da315c07109ca 0x289431582490486 0x18cc0b9807109ca 0xf4425803d0c32) (w 0x30446f5462b896e 0x12dc4258f77193e 0x92446a46198c32 0x3c0c3b546378486)) (q (w 0x12dc0b98e1d0c73 0x186c72f82510672 0xb8c0af86191742 0x16dc12b8c368c77) (w 0x102c26842578b72 0x139412b85a10bd2 0x18cc5ea882f16da 0x714438815c84af)))) (q (q (q (w 0x7cc117822d00e6 0x3b412b863889a3 0x18ec0b98e1d0e42 0x12dc0d78e5f05c6) (w 0x2e84315861b0bb2 0x95e19c815f0c32 0x24d20fbc33903ed 0x1d9a2ecc2490486)) (q (w 0x1a3230dc6a302de 0x1d12315c16f02d6 0x1efc34e87b917b2 0x18ee13389b48c73) (w 0x19c616c81a50051 0x1a8e41e84e31c99 0x2222389c30f1a51 0x1322ddcad10b76))) (q (q (w 0x78e0f18267057a 0x27a239bc2451ac5 0xce4490407b80f6 0x1d9663d8f368ea7) (w 0x17fa3b6c8bd0089 0x138c60445ff8672 0x9cc02247918c0e 0x9de13b804484e7)) (q (w 0x11213cc2790089 0x168c02245b98b72 0x16862d080448b47 0x1122d2c5a50089) (w 0x181c02245a78b4e 0x138e27180448c0f 0x17022dfc58d0b7d 0x213402245c18b1a)))))) (q (q (q (q (q (w 0x13a62c684e88f97 0x1122cdc59b0089 0xce419b459f8b3e 0xcc619c8330866f) (w 0x2062142c58d0509 0xce425f47dd8672 0x178619c85e0897f 0x177a2eec3390bb9)) (q (w 0x105c02245df8672 0x10662c68418882f 0x184220ec58d0839 0xce430b46118672) (w 0x184e19c86128c2f 0x1832260c3390981 0x9f4022460d8b1a 0x16de2db804484fb))) (q (q (w 0x112140c2810089 0xce4199427f84fe 0x1ffe19c886e8667 0x139a400c8990089) (w 0x26c402244e78b1a 0x207e19c8a629033 0x24f2417ca390089 0xce44ae48358672)) (q (w 0x215e19c8e00909b 0x2682437ca710089 0xce414748718672 0x22264708044851f) (w 0x2ab2446cb050089 0x20cc02248998672 0x22e619c8d029067 0x11245eccd30089)))) (q (q (q (w 0x16345e748c7977e 0x5e619c817891a3 0x31aa46ac3391641 0x342402248e18b1a) (w 0x23ee19c8aaa91d7 0x344a480c3391ca5 0x362c02249078b1a 0x24862c68d1a9213)) (q (w 0x11249bc9dd0089 0x2bb4022493d98e6 0x253e2c68d36927f 0x36e24aec9df0089) (w 0x380c022497d8b1a 0x26c658780449343 0x1124dac3391c91 0x54c02249d5944a))) (q (q (w 0x277619c8e4082a7 0x26424efce310089 0xce41d349918672 0x279e2c68e4c874f) (w 0x3ce24cbc339132d 0x163477249e98b1a 0x280e78f804493ef 0x11250acf470089)) (q (w 0x2b4c0224a259efa 0x276e19c89da9457 0x3f8251cc58d2011 0x16347c74a3b8b1a) (w 0x28de2c68a369483 0x3ba216bc33905ad 0x16c40224a438b1a 0x295e2c690568b63))))) (q (q (q (q (w 0x112320c6410089 0x21cc0224827904e 0x13f627e804490e7 0x17f2531cbd50089) (w 0x266c02245fd8672 0x29967bd80449337 0x292a533c58d15ed 0x23e40224a4b8672)) (q (w 0x29c6815804491f3 0x11254dc58d1795 0x21dc0224aa9974e 0x2aae19c8e3290ef) (w 0x2dfa556cc490089 0xce43244ab18672 0x2ad67a980448c93 0x112412c3391049))) (q (q (w 0xce47cc4ab7a0d6 0x29e19c80a6957f 0x10924e3c339138d 0xce454f44258672) (w 0x2b467a48044953f 0x36ca569c58d1cc1 0xce45444add8b1a 0x5d40224a89808a)) (q (w 0x269e4d3804482eb 0x11256dc58d15b5 0x1c2c02248af915e 0xd561aa80448e17) (w 0x347a358c58d0d61 0xce45c04ae78b1a 0x2bde2c68c8a95db 0x112561cac30089)))) (q (q (q (w 0x32940224af9983e 0x27664ec804495ff 0x112580cd9f0089 0x16345744817902e) (w 0xb6e2c682da95d3 0x112275c58d09d5 0x6940224b039b7e 0xce42c68a8c834b)) (q (w 0x9662c68258951b 0x112143c2870089 0xce41a24305860a 0xd162c686d68673) (w 0x112225c44b0089 0x50c022458d9b22 0x95e12b80448287 0x112338c6710089))) (q (q (w 0x1e4402245bb8b76 0x1a5e7628696808b 0xe745cc8ceb06d1 0x2d5a36bc83b1882) (w 0x158c45d47919a62 0x245c25f4563849e 0x2c2660b87cc960b 0x1b32587c5d10709)) (q (w 0x90c0064b118e2e 0xf742604b1b8492 0x2c9656983849643 0x1eba596c05d1d09) (w 0x2edc61f4b319d46 0xc01e824f00b2 0x2d3e066814c9673 0x2d5e5fb822318b5))))))) (q (q (q (q (q (q (w 0xe1206bc0d70299 0x13943854b678be2 0xd744664b7995a2 0x282c27a836312f6) (w 0x24c41f583af06b2 0xd7610b853f0c66 0x1b6406e8895113d 0x3bba4bdcbc902b6)) (q (w 0x56c5bfc0dd112a 0xf0c5a783bb12f6 0xb94175835d1ff6 0x20c11281a905de) (w 0xf5c505820d00e6 0xfac1d783bd0eb2 0x18cc2b3893106b2 0x159417182170a7e))) (q (q (w 0x1eda10bc53f042e 0x4c40a543599d3a 0x15ac39a414b974a 0x1cc497435d8e66) (w 0xef641d83848777 0x12fa0bfc17f0939 0x1b8a29fc74718c2 0x17f4394456582ce)) (q (w 0x24be22984be8acf 0x26da4bdc5550c25 0x3d9c1c249b786e2 0x3a841b885669417) (w 0x173c59245678052 0x26de5be89b69703 0x11c40148de70545 0x1cec22989b70e72)))) (q (q (q (w 0x12e0258cfa8547 0x122c325812302b2 0x3ac55d84bf06f6 0x1c824dbccf701ce) (w 0x5c43954abb867e 0xa34259872896fb 0x2e0e42283710e76 0x1cac34984b514d5)) (q (w 0x5840b381630d66 0x128c36887250e5e 0x22a64548384972f 0x2e5c0b1896f0d25) (w 0x22a25ccc6d102be 0x1ca42fb8b9906e2 0x2e5c36881610d66 0x5860af828d0e76))) (q (q (w 0xe461b1843d0721 0x4fe208813f09b9 0x41443908cf319cd 0x4144390443d82c2) (w 0x2e5e0688ce71153 0x274035813f0879 0x57c392872f012e 0xcec454409782c2)) (q (w 0x4f60b0815f027a 0x57c82883430e41 0x3cd41fe408f811e 0x1cbc1db808f0822) (w 0x23e0b0815f0e4a 0x22a41fec31319cd 0x1cbc08988051302 0x2e5c0b0815f0e4a))))) (q (q (q (q (w 0x25c0478095171e 0x5840af87250e5e 0xcec67a8b9c811f 0x23c04690510e42) (w 0x1c940af8161171e 0x1d0c208408d8e5e 0x27c1fe8f62812b 0x260a04bc16102be)) (q (w 0x25c044833b19ea 0x2dc04a90510e42 0x584392872f111e 0x4240138113011a) (w 0x3e2044c08f02be 0x42401380890016 0x4142044c08f02be 0x1cbc6738721171e))) (q (q (w 0x4f2047c1610e4a 0x1cbc04f806b027e 0x2340b0815f0e4a 0x344047408d8112) (w 0x226044808d02c2 0x2e3a046cb9d1151 0x23e39781610e4a 0x22401c808d02c1)) (q (w 0x414455d4089811e 0x226044815f011e 0x1cbc0b889f90e55 0x35dc04486930e4a) (w 0x2246bb408d8112 0x57c4358b7c811f 0xecc2508408812b 0x1cbc3928805012a)))) (q (q (q (w 0x1c943978bf90d26 0x256046808902c2 0x2545be849f0659 0x1c94397808d011e) (w 0x226044869302c2 0x33cc8008cb9160d 0x57c25a90510e42 0x2232044c08902c2)) (q (w 0x2fb4390408d88e2 0x23e04486b302d6 0x1c8204ac2d51705 0x1acc0478ce702d6) (w 0x5a4349408f8112 0x23e04486b3011e 0x1acc047816d0e55 0x5ac359408f8112))) (q (q (w 0x2da40b040978112 0x23c04b872102be 0x25e7548384811f 0x25204fc18b1c9d) (w 0x1c9425a809f0316 0x379c52840958e5e 0x33dc3dd413d811e 0x5867328538827f)) (q (w 0x379c09e813f0e3d 0x12d43948caf0052 0xa340c68d30827b 0xa365fd86fc827f) (w 0x4fc39a856d1649 0x1c7a196cf670e62 0x4f429c86611c5a 0x4ec505856f0e66)))))) (q (q (q (q (q (w 0x1cec4bc8b85026e 0x1cbc0c681870e42 0xa8c09f808f0e4a 0x21ac1968ad30e62) (w 0x2c9209bc2a3065a 0x19bc09e413b827e 0x1cbc26d8b87030e 0x12d409b82a30e4a)) (q (w 0x4ec2e78028826f 0x4de1fa81368277 0x379c0ab8ae31b25 0x1c94397828d030e) (w 0x12d4151813f011e 0x4de09d813706ba 0x4ee0478cb70e75 0x1a4a09fc1250e51))) (q (q (w 0xa8e39a809517b2 0x6347eb8b4d0519 0xa8c39d432d896a 0x1c94397832d0e42) (w 0x2bcc5c342a38e3e 0x2944d587328677 0xcec4c3813f0e76 0x12d419683f50e42)) (q (w 0x1cbc04a86930546 0x25638f808f0e4a 0x1e7c146846f1709 0x1c94397813d030e) (w 0x25604a813d896a 0x25409b87a9117d 0x18fc2718730812b 0x4fe39a835d0ada)))) (q (q (q (w 0x24c2151c4e30c7d 0x37c48378d0b173e 0xcee041823107f2 0x177a1d9cc610981) (w 0x3e4c3be43fd8b5a 0x10f6004800f0026 0xd1224fc2451931 0xe045654661897e)) (q (w 0x1d147a887468703 0x1d0e14f80290da6 0x14fe3aa8fd50a7d 0x13046db8b090dd1) (w 0x22a60fe8e2490d7 0x24c60db81fb0989 0x1ed24c0cf5d0f89 0x30b44254a0b966e))) (q (q (w 0x2b2e04188109577 0x5c638381710029 0xe12584c32b161d 0x5ec79b4b0f8656) (w 0x2d42d5417b9f52 0x10fc14d88ef01b6 0x2d142b084a0816b 0x86207802081b7)) (q (w 0x69a14dcef90e51 0x204483d809b00ca 0x335c49a44a184a2 0x23be21684188ac3) (w 0x21321a2c3450e55 0x3be4395484d8b5e 0x1cac62b8746968b 0x262e2d7898a969b))))) (q (q (q (q (w 0xd5e1ab852b0f09 0x1ff23c2c20709d1 0xd140144b7d8e2e 0x2e0e09d8720868b) (w 0x1f325cbc4e90a11 0x15ac1c24b998cd2 0x3dac3c28a26973b 0x35547928c328f0b)) (q (w 0x164c6c14b9f998e 0xac61588770974b 0x1dc21dfc3bf0edd 0x1f624bfc8e512fe) (w 0xcac3974ba7915a 0x234e48688d2975f 0x13d4278856f10b9 0x13c449b8ad3070a))) (q (q (w 0x37b44698d3109ee 0x2ece0dd81c1037e 0x13cc2b6885f0fb1 0x325c1c28bb789ea) (w 0x37b44698d311766 0x2ece0e081bb037e 0x217e27a84f310bd 0x13cc27888611765)) (q (w 0x7044868f309767 0x1f925ddc1bf0376 0x1e823f2c7b30bee 0x6ec61b8bbb15ea) (w 0x2ecc39781bf0382 0x1f842e590689777 0x2ecc3f2872f121a 0x2edc28587d08fc3)))) (q (q (q (w 0x1f845d9c4f309e2 0x41a23f0cbbb038a 0x6043504bb78fca 0x348c1ee8251149a) (w 0x30dc27a84f30b06 0x6ec38e87e10f86 0x6063d981c1037e 0x2350c5c517d5)) (q (w 0x34ec4784bbb8102 0x3db2478c1c1115e 0x142c5dfc6ff038a 0x70443086d69797) (w 0xd9c0dd836109e2 0xd860c0878109e6 0xd9e161845b0985 0x226236bc5ff0e95))) (q (q (w 0x6043ec8ded0ada 0x1d2c0df81c10376 0xa9c2f38f308f03 0x6ec6988c3709ee) (w 0x142c0e281c1037e 0x99c39784f109e6 0x13cc27888610e5e 0x2eda153c7810e96)) (q (w 0x142e0c087d90ad6 0x181c47883610709 0x34c4153850b0faa 0x1bc34542a78fca) (w 0x218413f82091fda 0x181c47888af1a86 0x13cc0df84f10d42 0x1eca153c2a70302)))))))) (q (q (q (q (q (q (q (w 0x1f643f087c31afa 0x30dc38e83030302 0x1d2c0df81c10376 0x24da153c2a70faa) (w 0xa9c27b84f10d42 0x1cbc2eb87a086c3 0x2e743ea436186c2 0x34c427a84f10cb2)) (q (w 0xa9c0c087d90fca 0x234c5b3418186c2 0x6ec0c0803d064e 0x2e9a153c1c1037e) (w 0x181c3ea82a70ad6 0x22b40c042a78302 0x15b45e587d086c3 0x13cc27883610fb2))) (q (q (w 0x7040df832711a6 0x1cbc15382670376 0xc9e3a58181007a 0x234c19386d7054d) (w 0x29344d1817a854f 0x160c69183dd04be 0x12dc0c084f509e6 0x6fc0dd871d0f66)) (q (w 0x2434490417b8382 0x12340bd87d91e4a 0x1ea430587b30faa 0x6ec38e85f1054e) (w 0x21720bdc1c1037e 0x97e27a84f10ad6 0x1f6412f87e50709 0x1bfa12fc8d305c6)))) (q (q (q (w 0x3e3446987b30b2a 0x99c0dd81c1037e 0x2434483874b0e5e 0x60401e825f11e2) (w 0x5ee0c088ad02f6 0x1f9401e8baf0709 0x60442f87d90ad6 0x97e469817b0f86)) (q (w 0xf45d788d30709 0x2eca153c7e50302 0x132c13382a7177e 0x97c3ea8ae30e96) (w 0x60401e8baf0e5e 0x234c0bd87c3096a 0x5ee0e081bf0376 0x1f40c0cf930e0d))) (q (q (w 0x10743dd41bb9096 0x1f41f683d4837f 0x57c0a384fe8383 0xa9e7b987c484bf) (w 0x20f445f8c7905b1 0x1bc0ed80810c0e 0x107420580dd01e6 0x294461743278176)) (q (w 0x6cc0da8703126e 0xc9c07881b1035a 0x37420d841d0862 0x202193c0bb06a2) (w 0x6b40ed841d0856 0x294445343618a22 0x2ec1b0832689e3 0x2ee404f432796c2))))) (q (q (q (q (w 0x3a5c769862b096a 0xd860bd80bb06a2 0x10d43838df90029 0x5cc0b7836101e2) (w 0x2ec1a88043064e 0x51a193c17b007a 0x6ec4258065134a 0xf41f8815f0006)) (q (w 0x15402f814686c3 0x57c26b8360886b 0x199c424800c86c3 0x1940a4814712e6) (w 0x212c4fa8b6f07aa 0x10d41b084b50376 0x313c20d843307e2 0xc01e815f1772))) (q (q (w 0x244089414982f6 0x371c27289d886c3 0x38944548d491ab2 0x2143198b6f06c2) (w 0x3c4a1b0c17b1982 0xc1b0891d081a 0x106c219835f1772 0x12d466080bb083a)) (q (w 0x4d45d44361864e 0x276414e84e50272 0x14a45f0800d04e6 0x24740cd840d050e) (w 0x5ec319835f007a 0xabc2728152826b 0x1646a48c270273 0xd842f481350126)))) (q (q (q (w 0x10c42198bb907aa 0x18cc05d841d0836 0x16619384b5010a 0x18446f81390465) (w 0x18cc04280590742 0x16605d841d064e 0x135c09ac187119d 0x32ec2f582d72052)) (q (w 0xb8c38788df1d06 0x33040a4800301ba 0x10c41af8c4f1772 0x2ec02c81bf0836) (w 0xc9c02f805b00c2 0x1661938059172a 0xb6202dc17b0381 0x13c43de405f9396))) (q (q (w 0x137209cc4310bd2 0x4e20a4c3f70322 0x10c401e85e916e2 0x52422885c91396) (w 0x17c205836b1772 0x106c1af88cd00fa 0x3ca4228405f989e 0x4e40b780708273)) (q (w 0x237a09cc2d90816 0x1cc0c3814700a6 0x55c0ad88cf022a 0x12d471781bf0272) (w 0x10c42198c4f05c6 0x167c6d640538836 0x1c3c1e881d71c26 0x5ec143835f123a)))))) (q (q (q (q (q (w 0x233402f80530bd2 0x106c20e835f0862 0x3cc1b580dd1772 0x14e02c80bb005e) (w 0xbc02983511e2d 0x200a029c0bb00b2 0x239439e40598a2a 0x12d448e405f92fe)) (q (w 0x44a09cc3d507b6 0x4c4036825f026a 0x322474d8c130426 0xb400180dd05c6) (w 0xe8c4fc84330046 0x3d45dc8c4f0272 0x106c1b1802706a2 0x2ec07c802f0006))) (q (q (w 0x1ed2011c17b00a6 0x294409ac7b90ada 0x2aec14188ce828f 0x2854098806d10de) (w 0x3a6c60982130a8e 0x8c20489411912 0xb8c09c83a30c0e 0xbc016800301ba)) (q (w 0x313c02980f9004e 0x10c41b1835f083a 0x293a011c0bb0836 0x10ac01383d51a22) (w 0x1b60bd802f005a 0xdfc09cc80d0edd 0x6440ca87608323 0x212c03685810bca)))) (q (q (q (w 0x322474d8235049e 0x25e4609802d01ba 0x106c1af8431189e 0x3aa420580291772) (w 0x8c20e802d0856 0x2ec02980f9005e 0x6fe2728aa880db 0x92c2c08f650a1e)) (q (w 0xf546448e9b1c4e 0xb400183a307b6 0x1b40bd8027005e 0x107402980f90046) (w 0x8e05d841b06c6 0x1fb2036c02d1595 0xdfc3d741c186fe 0x48c779425f8f7a))) (q (q (w 0x11fc242845f0926 0x1f043e785f7089a 0x1ebc3e687050ef6 0x7062b681c08507) (w 0x7044dc80590899 0x3aa401480dd04be 0x1fec25e87fc8383 0x37414181c10f72)) (q (w 0x10ac2f48ea90052 0xf6c1ee83950746 0xc20582e31282 0x9c017802d002e) (w 0x10c420f8363083a 0x313c0a4806d0836 0x3e407a80231772 0x389a00bc0530176))))) (q (q (q (q (w 0x6420dfc003037e 0x5ec2ec888d049a 0x1e4417d8e368323 0x1d84092833102ae) (w 0x6443a387af1136 0x143c0df8c130262 0x176444688450a56 0x322474a8235049a)) (q (w 0x8c0a4806d002e 0x106c20e835f0866 0xbc0138bb9189e 0xa407a8003005a) (w 0x102c06e82e301f2 0x5e0bd80530176 0x1ec43a283291145 0x123424c87770e02))) (q (q (w 0x1f742138ecb1fb6 0x154a011c4c102ae 0x5b435a40278ab6 0x14e2d78824805b) (w 0x25b2036ca5106b1 0x1a2433586f309c2 0x15403c83688177 0xfb403e805b073e)) (q (w 0xd8c20d405b82f6 0x181c27285a680f3 0x4c60bd8b8680fb 0x5263db8f451171) (w 0x4ba0c8c17b06d1 0x5ec4e6412f82f6 0x7060bd8822837f 0x261a12fc17b1ff1)))) (q (q (q (w 0x5ec208428382f6 0x460bd8010855f 0x1a006c17b0019 0x5ec402400782f6) (w 0xc9e0bd8af085af 0x327207bc17b01ed 0x5ec407436182f6 0xdfe0bd857286d3)) (q (w 0x3512204c17b1851 0x5ec6b2441182f6 0x109e0bd8d8e8837 0x36ba218c17b10a9) (w 0x5ec4b3443382f6 0x117e0bd8a6a886b 0x363225ec17b171d 0x5ec75c44dd82f6))) (q (q (w 0x13ce0bd8dc689e3 0x3b2227ac17b1265 0x5ec43944f782f6 0x14560bd904a8a17) (w 0x2f7a294c17b1709 0x5ec49a455b82f6 0x160e0bd8a648ae7 0x3922cac17b11f1)) (q (w 0x5ec13440e582f6 0xf960bd83e484d3 0x3d922cfc17b0e4d 0x5ec1f645a782f6) (w 0x19660bd88a087db 0x240a333c17b1505 0x5ec6b6468b82f6 0x1b5e0bd8ce48d43))))))) (q (q (q (q (q (w 0x236a382c17b1451 0x5ec258472782f6 0xb560bd82d48963 0x100a397c17b178d) (w 0x5ec4d5440382f6 0x1e060bd8b328e97 0x6823c8c17b102d 0x5ec4f541a182f6)) (q (w 0x1ece0bd89828f43 0x27e23cfc17b0f3d 0x5ec1f447c182f6 0x1f0e0bd896887d3) (w 0x176201ac17b0069 0x5ec5f745d982f6 0x16ee0bd85ba8fa3 0x112a143c17b050d))) (q (q (w 0x5ec58d444b82f6 0xe460bd83908fab 0xa3204fc17b013d 0x5ec196428d82f6) (w 0x36e0bd80da865b 0x5120bdc17b0ac1 0x2e743e4456181a2 0x22e04587ae8fb3)) (q (w 0x1cac19582a10709 0x15ac292803d0657 0x1f8643487c70f92 0x22ec7a187a114fd) (w 0x1f8401e877d16da 0x22c1d547e5849e 0x93c3e78f431a2e 0x8542da408b8fca)))) (q (q (q (w 0xf41278f430116 0x126c36e408b9176 0x2c5453d89730e8e 0x85645d87e102be) (w 0x1b7408b867f12c5 0x1e846ee87470626 0x1f840af85251ffa 0x22c45d82fb049e)) (q (w 0x2c3c395408b842a 0x1f1c3e4856b007a 0xa82045c08b0a4a 0xf4395808b007a) (w 0x1cac76e80288117 0x8563a3815f007a 0xe1a1d5c7d90f8d 0x3a4413182f505f6))) (q (q (w 0x28c0804325864a 0x6aa051c3a901fe 0x169207fc1bd084e 0x3b459f407d80fa) (w 0xd241a58988884f 0x1dcc31e84268937 0x14ce1278532884f 0x146c5e08bc312e1)) (q (w 0x19fe12883b88a37 0x2e9224dc5f30935 0x26143bb47d98862 0x1e5a3f0c349068e) (w 0x26122fcc7e10bf2 0x1e5a3f0c349068e 0xd1c50c449b8936 0x18143f047e58692))))) (q (q (q (q (w 0xff628983fc8fc3 0x642402c5b70bd1 0xd1c4e0480d8b6e 0x18141c2480f8696) (w 0x17e62fc873e902f 0x386a3f2c7e50f2d 0x1f943bb48238abe 0x209612582308fcb)) (q (w 0x1dea424c8331111 0x411418f47e58fca 0x1e5c2468cfc90ab 0x1eec25a80570ef6) (w 0x1ddc1a483470ee6 0x1cfa3bdc4270e46 0x1cfe3bb877b0fc2 0x296c2c183cd18a1))) (q (q (w 0x277c43c89d51882 0xf360eb860709c6 0x56a24dc5c50935 0x1f923bdc3371402) (w 0x1f86213872300ae 0x126e3c9849b0e7d 0x1dce39f85cf0ee5 0x2b8c3cb880f0f0d)) (q (w 0x1e4e3f084b50bf2 0x164423f860f0a69 0x1ddc1a4834b068e 0x17e457187730f2e) (w 0xd1e39f87e1096a 0xd1c2b788630f05 0x1e1c27487930f16 0x126c2fc84b515c6)))) (q (q (w 0x109c39187e10e7e 0x132a1a3c73f15a6 0x9fc0d34349896a 0x6421a5c35b10de) (w 0xc3c708437386e6 0x1ea430584e8884f 0x14d60e788248937 0x2b722c8c7130a15)) (q (w 0x41140a945f98a3e 0x242413e87a9024e 0x183e105875082a7 0x642389c1d71935) (w 0x2d440ee47238b7a 0x73f87e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1728663),(13,145657469730896578290034604044681839067154),(16,807172573168957124943756845128),(17,460557219522696266769185898518),(19,619041052373286498892597911634),(20,1491030),(21,1117024664487215239),(22,837753100084658209),(25,123157584338977),(26,614091105900306089425726095528),(29,8486398574354611904646),(30,1581239),(32,9224214310602019102867),(33,100615112966208),(34,1121525515335147634),(37,36876480659258539616886795),(38,2474716445159191657735386458103848),(40,66497856892333821424468114),(41,4612231017211198111799),(43,1499259),(44,136354475245657),(45,64080374224014834150809739),(47,105565599793213),(49,136351992594552),(51,999913480244043915),(54,8855491058720244498454),(55,16711606407),(56,15503646784),(60,14161649810),(61,7453250304037310570635),(62,1099004767009914994),(64,128655344197767),(68,100065826226209),(69,128657894416480),(70,1121520014421336178),(71,12214255649),(74,123707273224246),(75,1035927978041524286),(76,62871116281940435107168392),(79,8302034751046850683025),(81,9135422337762727841154466430157850411435349327878),(82,450647957179637375412354629649),(83,2474701588973169598122730388193309),(84,282270278373169389826809610246),(86,1008908577555087385),(90,9224475543018765721714),(93,318542514515766924616631700524071519928375),(94,8188248174),(96,14161469587),(107,66498779238556251163148428),(108,122060623421575),(109,75264524660127664743063746),(114,851283145722757277),(116,4612194978517701885969),(122,12215058583),(123,98968060395688),(125,123155772538913),(127,1121499123834855559),(131,73752481730196617297141913),(133,137454793089163),(150,544751652587908354480348020884),(151,123709286916290),(152,68010268680583500262817949),(154,131956831281242),(155,1013409982253522998),(156,9150449853951027978262),(157,819690870269198384),(158,1117016414861107254),(159,8855279428574112505910),(160,8154433764212744593544),(161,1004408280489803840),(163,8855473044321735016470),(164,1053900593431248928),(165,66497856892333821558620298),(169,842273746169585778),(170,6899906537418346700947),(171,34087008157718),(172,34087008157710),(173,34087008124942),(174,34086605471758),(176,71031291804390533081808950),(184,8264798949741574537249),(186,56524034345510701504708722),(187,74962293200719308377424070),(188,292766414593564689),(189,128105185640590),(190,563003285641371677),(191,1008889885924794401),(192,8265006116423945207841),(200,116561924391106),(202,8264979067333490638880),(203,616562149795892952655014887568),(206,837722862910914592),(208,9187564043223227007144),(209,549504033443430435),(210,1126024164207419506),(211,873790146729820294),(212,873792345753075846),(213,136901748514982),(214,124804368777350),(215,704545),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(221,8265006116424280752161),(223,8523269559349046206610),(224,9150666051479267770566),(225,107214464712872),(228,1324114368224616454),(232,126456388042891),(237,12550856839),(238,1035927981128999046),(241,20273059675297900876219773610457751601),(248,4612235507614068727858),(250,123314123386405015691821122),(251,15704440942),(252,32040223802813787805122570),(256,6862873410738873417760),(261,131953946189936),(262,1053944578930204810),(266,1008912431886639200),(267,16846266539),(271,9150422813657874776121),(277,105563585986593),(284,123616834470152191827386402),(286,74959156763271189135605788),(297,106113073422369),(299,9187532513623359103009),(300,127005874872384),(302,136905372278929),(303,999918428516565134),(308,8892344075502973329561),(309,58033051563499017048899616),(310,136905372598441),(313,100617462112370),(315,102816485367922),(316,99517816004722),(317,136355213959288),(318,102816619585650),(319,100617327632498),(320,102816350888050),(321,1121520016837673154),(322,819754100241612915),(323,132506654793842),(325,436883252406599705),(326,8302034751046850707613),(327,170161456621576387110593497139729249402946),(328,58033051563499017048686621),(333,819708464401399840),(336,12214788151),(337,1080993118688862322),(338,126456320417824),(339,1053968771675185248),(343,1013429226861772953),(344,7084252352374509142076),(361,2393609092689340831520927024373787),(362,75263934305749616066535569),(363,121510599205058),(364,1523798),(365,7919788133),(366,864791741353287744),(367,8854941592625858428953),(369,63),(371,4612235507614672707613),(372,4612231017211802509374),(374,132506856521921),(386,1035949424625729650),(396,105565801365660),(397,351612754590209276183279042586),(400,4612230989720387510304),(401,544971292731113504),(402,5071065437035718897287591499325472),(403,1121515617918664857),(404,117570471193471488761184273),(405,1008906380277301344),(406,1121520015294079133),(408,292768064666533936),(409,292768064666533920),(410,136351992373368),(411,292768064398032928),(412,75263601827467538456911931),(413,8892384585908179271825),(416,106114483224718),(418,8264961083724662571096),(419,67),(420,15772426354),(421,619038331810635589948493840498),(426,9224493557421100908658),(427,1117024662070820966),(428,131957099716698),(430,1080992565644091446),(432,72846082666534655126831298),(434,8486398574354947539078),(435,20273181399470013918718412642582978592),(436,132505379938498),(438,1053968769527701568),(440,119309226336310),(441,1040448075846967490),(442,1116992771334193214),(444,69520909383212929630978182),(447,121510599155912),(448,1085497268072366281),(450,67078129041470),(451,4464404833902378016800),(452,8855446081008154804368),(453,10201554968),(454,8892123369431062618246),(456,8154420253963618295958),(457,74962256302719860588355732),(460,58829979664395),(461,32040223946946570214768650),(465,128656552321162),(467,4501442453181932240922),(469,72544183261977641212444734),(473,67706708789829527289675808),(476,72846082666528056580374688),(477,122059078901775),(478,8855491124145414914110),(479,74962256307210263055564862),(481,130304208887976),(483,16175136913),(486,9187537021625865527410),(496,117269494288329120636485649),(498,999920627875446926),(500,1013429227197317273),(502,116562259886225),(504,12886179873),(505,129205166981262),(509,842266599142613106),(510,1103510009931546680),(511,436899195794989078),(512,1085496168627806416),(513,1013416579524927633),(514,72845455256526777952116878),(516,98967859069096),(518,132503433453707),(520,106114953126030),(521,12282200097),(522,105561103163456),(523,117112149532786),(524,14228807795),(525,842273747646120104),(526,14161166451),(528,549504033107746878),(529,2028471242300489109506482273075206),(530,37782510941182860370337824),(531,9224214309501433757843),(532,1058467971981254798),(533,1058472919313989746),(535,1121501871070216225),(536,869298644482130088),(537,1040434330542112918),(538,9187491980132570366109),(542,123158390112289),(545,7969700589106730524817),(547,873796744135172230),(548,123157584478241),(549,75264524642104469267742834),(550,531473140380483606),(551,531473140380385302),(552,531472590289027094),(559,8302034753245873905809),(561,74959009157793400322834454),(563,55312857532179436078891034),(564,851283145185796182),(575,549489738181656650),(576,549489738181656602),(577,549489738181591066),(578,549489187821797402),(581,117269494288334069109948482),(584,11812519951),(587,123315045737123898500644930),(589,16846184635),(590,1008889883777048600),(591,1121528814205984941),(592,4888575756175201206928011561148558),(593,15034196124),(594,508960090112655377),(595,9596829722),(596,75562475925396440748621883),(597,436896998114123801),(598,436899195593687062),(599,517964540790104138),(600,9187564045425673248962),(601,563014831990071358),(606,8302034738949739716753),(607,53332488683552),(608,53332488618016),(609,2474746159650508610282520186388512),(610,1035927981665894568),(611,102265050628110),(612,309521886154502435021900972058),(613,15772401778),(614,9596829718),(616,53197089773900695322583062),(617,72543740508636459119542414),(622,842273747176325270),(625,129208120270962),(626,15705358563),(627,15436898419),(628,15705333875),(629,1116976278525599832),(630,37222846517228019213326997614924824720),(632,8228090128972368904348),(633,98967590625448),(634,1121528814138876057),(635,100617394946216),(638,5070902016860869279157476447936550),(639,105563586428961),(645,846779545558401138),(646,9187537022178104402101),(650,8228090128972100378763),(652,132506655146185),(653,1085496718316142761),(658,128657893843040),(659,1080992019110232232),(660,1013431425616593053),(661,1117024664621220008),(665,132504104444057),(666,132506654679182),(667,122059750949009),(668,129205234262170),(669,72846451637448774090408112),(671,9150593969141519433760),(672,596758131813971357847694876854),(674,129208053121163),(680,75566719221530528958480554),(685,8892389096105144811662),(688,56826191963904516446953612),(689,136905372786881),(690,1053928081825996833),(691,119309226369078),(692,131957301805228),(697,98967590600846),(698,309521886228307428464094838833),(699,105565599522880),(700,8855473082262470590575),(701,136904701403248),(703,130306155094188),(705,1125998874433224818),(707,85766269313052),(710,100617461874802),(712,68613440120125278458691698),(713,15772180667),(714,75567051222393106338218098),(716,129207784521915),(717,134705409581170),(718,55011437963718945912832032),(719,15100747921),(720,1126034062429536370),(721,1126034062429274226),(722,1126034061355532402),(723,98967926169768),(724,11812520071),(725,1126024165750882418),(728,1126024162059640946),(729,8634098649726839062697),(730,1049465169229775018),(731,136905641074802),(732,136905640812658),(733,9150643533480057020530),(735,136355885252723),(736,134704402956403),(737,136355885293748),(739,549505682576826430),(746,1035930181091385402),(748,98967925956750),(749,6862625694617493258272),(750,545000433883349080),(751,545000433883349048),(752,545000433883217976),(753,129207784399021),(762,9224407989576258773170),(764,1121523312889241715),(765,1008911879848075288),(766,517974436394754110),(767,64878904459323),(768,1117021363536134254),(771,16846250098),(772,12885876800),(774,138004414283891),(775,131953677172794),(776,563017031416119388),(777,563017031416119356),(778,4612235521360111829052),(779,563017030879117372),(780,9664471073),(781,1035933477075992609),(782,1008894837687255183),(783,2147696662),(784,30238314774542),(788,72846414716920335061459035),(789,83572547919905),(790,129205167079578),(791,14899765390),(792,10402136086),(795,7084360469553905147937),(796,1080966174814715969),(797,4612203968122623287322),(798,974903),(799,131957167767739),(800,7158183480144126066802),(801,4501550554418610970686),(802,508960090381090833),(803,571986937804114269992246542368),(804,67404514327487710652465177),(805,14351864145614343323654),(806,1035949973643051142),(807,14315123789751604543522),(808,2312442300355490579888528234397714),(809,14942159955973048975366),(810,15089733908562725388294),(811,1012665177679282912195445588002),(812,106115422879912),(813,1126032413766205645),(814,3187015),(815,1035911484024561697),(816,554643081024161235566711988256),(818,75264524556531677361733805),(819,75263934305752916883120273),(820,136347495702621),(821,1035908187906162790),(822,55010367980500128851476502),(823,136904701649097),(824,137454121009238),(825,15052993570294320398402),(826,1080944184179867760),(827,252561531298705554139634548742),(828,50031738748942),(829,32039338462675541940101126),(830,8855000168563441623069),(831,72846082666528056580243601),(832,896269657999597593),(833,1116972981198831736),(834,1085496168627699915),(835,106115489857681),(836,1053922586415644778),(837,8633913996644156047532),(839,47833118097433),(840,9150670550679036493991),(843,9150449851753615007760),(845,1116976278525190177),(848,98967590600871),(849,136355214286967),(852,531473140380483609),(856,100616454987891),(864,810742502202212376),(868,9150125555743046950934),(871,544971292731129894),(875,8892172917275649982630),(879,1080969475833340048),(883,9187473962985214705779),(887,1080987068421505057),(889,837749804301860922),(890,4543794599349140874029354768793736),(891,864771402066083904),(893,47832447057946),(894,123709823844512),(895,98967590600790),(897,80273610948698),(898,1121523864255873177),(899,1008886590141939808),(900,436899195996561422),(901,1121520564311597170),(902,8855279414832968810608),(903,999913479908810891),(905,71032915140395257620070426),(906,309521886523473348041890078779),(907,563003285842886688),(909,48384350666807),(910,98967590600828),(913,9187582042779671871669),(915,102816619528342),(919,132503232209073),(923,132506923147430),(927,8671005645374336647302),(929,1008908581581832247),(933,9187564045425069105346),(937,549502383840256055),(940,122059750727819),(945,132502560841867),(946,3651259630811455218102576257654844),(950,1062978720179241074),(957,6124611800535969038358),(960,1013431426153185422),(962,127006143471731),(967,134705946517685),(968,8671010165468115255410),(975,8302034753245873963161),(976,869298644482064545),(980,16845856882),(985,869298643206906003),(989,14899699826),(992,1013430875458117785),(993,1058472369222803598),(997,7158178972145177116786),(1000,75263934305757315601023136),(1002,98967925956747),(1004,1058452027854946472),(1005,8486502164842085818465),(1006,53332220182560),(1011,1053968764628787306),(1012,72544220011378091702403211),(1013,12214263831),(1017,134702188298408),(1020,837755298436800544),(1023,292766965087731744),(1024,1121515066015146098),(1026,136903694917746),(1027,72543814318143399229784206),(1028,9150621011627119288416),(1029,409861654910861334),(1030,9187582042779671871602),(1032,132502292406414),(1033,292768064666468384),(1034,1008908577555570715),(1035,531485235276660795),(1036,1017928977057505394),(1037,126456320278555),(1038,35736275566606),(1039,549499633517707319),(1040,123708817064096),(1041,1126032413766009005),(1043,58639839069354975934070898),(1044,12282151047),(1045,12282175623),(1046,3579078225698862096439),(1047,9224493548622994382962),(1048,12282380311),(1049,1126024166220931186),(1050,4612208499212188868637),(1051,15704998011),(1052,15436030071),(1053,131957100691567),(1054,16644882551),(1055,517963990832963654),(1056,4243165518152532975642),(1057,136351656632407),(1058,16644489335),(1059,136354878374007),(1060,1126034062429593714),(1061,123158188392481),(1062,4612231017210057252889),(1063,1013431975237787790),(1064,436896997308817433),(1065,37783433386478436409335834),(1066,562082813248615678964707582086),(1067,67078129041467),(1068,53330005139470),(1069,55010737023469092134674464),(1072,127558852821175),(1074,1085491218274975904),(1075,819718360006320198),(1076,16174817440),(1077,74961665660066904733777952),(1078,80273610948694),(1080,563009333156601885),(1082,9150449853955188408377),(1083,842273747109077106),(1084,127008761233591),(1085,1523835),(1086,531472590289027127),(1087,707150362641645626),(1088,80273610948732),(1089,1080990367291924544),(1090,27203930336646697224339496),(1091,9187564028380759531673),(1093,100065961238662),(1094,136903694655602),(1095,819735405792378934),(1096,1053928081825947675),(1097,12214829175),(1098,127005875388566),(1099,1117015865104736310),(1100,63229301415995),(1101,9150593972441799458873),(1102,136354475204704),(1103,55011880586492023836770318),(1105,14315123807345938333762),(1106,563016481593065532),(1107,136351925067834),(1108,11812577419),(1109,132506655146153),(1112,563003285842837563),(1113,129205167063206),(1114,1053944578527314058),(1115,1085491220154237070),(1117,16174817468),(1118,1121530463406276722),(1119,2048225),(1120,1058470170803527819),(1121,4501523518525920698394),(1122,16175079619),(1123,1121520564580032626),(1124,37783101309056312618262587),(1125,132506654916777),(1126,126457260597382),(1128,9224214310050988122227),(1130,63229100089406),(1131,103916131229862),(1132,131956831969391),(1134,122058072875147),(1135,127005875323022),(1136,648584874647511056),(1137,1035891143059628115),(1139,1040455773703241894),(1140,102815478431883),(1141,9224489053819258683506),(1142,15503745190),(1143,14564352115),(1145,131953878499355),(1146,12550799499),(1147,129207784546477),(1149,517974437468495934),(1150,123155772473377),(1151,131957099716711),(1152,64878568890427),(1154,1053968769125048378),(1157,1121528811387101353),(1159,873796745410429074),(1160,102816619372691),(1161,132505715417264),(1162,9224493565668645888173),(1163,15033663581),(1164,1126029113016426669),(1165,8892330557006704672910),(1167,4612231017210057261081),(1169,517946946456313882),(1170,1035949974046195912),(1171,941318849084186656),(1172,4612231017210728341529),(1173,1035949974046179467),(1174,1126003273486385203),(1175,119303521927200),(1176,1035930730847666349),(1180,4543735174600477716932271952494728),(1181,1053968767111782428),(1182,846779546565165170),(1183,102816619479154),(1185,68723436568605),(1186,4464503913093844484121),(1187,3578961118364319481888),(1188,1053944579265749130),(1189,517962341498273814),(1190,132506654687401),(1191,138003944398963),(1192,571996609764109536384279568406),(1193,596758433233301061579059953696),(1194,1116992773347090489),(1195,4685796203007814641245713563271190),(1196,7121280980950436905116),(1197,1085473625552003228),(1198,137455598067826),(1199,128658296397914),(1200,58032682529536701788323862),(1202,71032730672954526699438214),(1205,1116999922856960055),(1207,123709554950289),(1208,127558852821161),(1209,12684992654),(1210,11409891470),(1211,4464643538427195088921),(1212,132506252443864),(1213,1067421839351775292),(1214,136904701190259),(1216,1035951072483262497),(1221,37783396492986990186684471),(1222,72846082666519258004062241),(1223,1121515067424448672),(1224,3579082731498989117472),(1225,132506252296390),(1226,131957167513787),(1227,4353868500592927162393),(1228,74962034905765480810938520),(1229,842273747041992818),(1230,8486511163792654278743),(1231,1013431975439237276),(1232,1098993770350174322),(1235,102816619348082),(1236,126458401448087),(1238,131953878589552),(1239,391847254589390873),(1240,1121511768487010418),(1241,100617461899411),(1242,63229100089403),(1243,11145299336279151955201227642920825373058387951648),(1244,4612217503663067455550),(1245,74962293200719307437859016),(1246,9261387053816064991401),(1247,4464404833902378024992),(1249,1121528813870252208),(1250,32437740716054),(1251,544988887400505376),(1252,106115489833113),(1255,1126034609567867050),(1256,8855274904082622922784),(1257,32437740740630),(1259,71335294362927738843119793),(1260,9224389950988023382130),(1261,549505682375499838),(1262,68727396483131),(1263,1121525515335049330),(1264,72846414743959526622904496),(1265,436899195794989070),(1266,68725584314397),(1267,16643973235),(1268,15436013683),(1270,1085494518957400233),(1271,132503433461929),(1272,106114214789265),(1273,100059249377306),(1275,85769893863452),(1277,100616656593031),(1278,106115422724249),(1279,563014832191553595),(1281,8338932724650881523826),(1282,5050916748227246654317405447618592),(1283,83568924221463),(1284,128658296397910),(1285,69517477838398624954507286),(1286,6715299453201663328343),(1287,123708011675801),(1288,8486502187386436911298),(1289,1053964371884097674),(1290,73752813929218680074698866),(1291,50583642456123),(1293,16712106073),(1294,9039467613148895076444),(1295,517946396499173401),(1296,136904701575337),(1297,1121523315976364201),(1298,1017936124017287282),(1299,15503999111),(1301,1058472919582482546),(1302,50031470288921),(1303,837769589873180694),(1304,279236922268852238),(1305,1080992019110232231),(1306,85767947034641),(1307,102266863689843),(1308,75264487744096227869229171),(1309,136354877857907),(1310,136904701337783),(1311,4462635249165255837419295248351370),(1312,12483256435),(1313,1040433780786274419),(1314,58337533795941580274901050),(1315,1126002723126591515),(1316,4464404833902377828377),(1317,35737819283481),(1318,563003285842821152),(1320,50031738748950),(1321,4353949547791886106646),(1322,531455546046693398),(1323,136351656632435),(1324,436899747295928352),(1325,137454725906571),(1326,436883250863095830),(1327,4501442453732627988506),(1328,123157785567328),(1329,1126007121710071922),(1331,75564800543959236167942259),(1332,1058470172212723882),(1334,6899906541816393212058),(1335,409875398537773085),(1336,137455329632370),(1337,4464643538426859544626),(1338,1053964372555694278),(1339,1085496167956553870),(1340,4464548950739855573017),(1342,37222846517228018069547797502592417930),(1344,4501523517975896342587),(1346,1053944579198648486),(1347,309521584070648515997811302488),(1348,619023821453862467264550510618),(1349,409875399007510553),(1350,8264659307362907324438),(1351,900811744359817350),(1352,136905372278899),(1353,136904701657289),(1354,47832447057934),(1355,8634112134683976319087),(1356,1116958682648125499),(1357,1103481976277581939),(1358,4612122917624860639257),(1359,684600475513389088),(1360,4612231017210325770269),(1361,873795096142897298),(1362,12281339927),(1363,616564265231199967617458257975),(1364,1017936123883069554),(1365,292766415130460189),(1366,1058473471284396146),(1367,391847254186729489),(1368,436896997979717657),(1369,1080990366889271354),(1370,136904768397426),(1371,1004418178309595250),(1372,8892199941072236118177),(1373,123157450194977),(1374,85217990074400),(1375,71031550081268931927408672),(1376,136905372786904),(1377,73752703113646798684782706),(1378,517964540790063178),(1379,436899197540114461),(1380,127005875314838),(1381,16174596241),(1382,9039909001651069100186),(1383,32439284244505),(1384,1121528813870030962),(1385,1007731),(1386,4611978786491987329056),(1387,1818747),(1388,127008761258150),(1389,75564763627946491797192819),(1390,136904768389235),(1391,75566719221522278862897286),(1392,1053964371884335246),(1393,15772401851),(1394,1058452027854921882),(1395,75564763627946491931320435),(1396,71031328720404376762794099),(1397,1080990369439408224),(1398,4169256928723025002513),(1399,1117024664016519257),(1401,136905372664009),(1402,47832514355238),(1403,36876480542149558088843290),(1404,102816619503730),(1405,136903694917813),(1406,8228090130622240235674),(1407,75567051262933201579212914),(1408,1058472916428152946),(1409,71031550081317865295757426),(1410,1008892084948238368),(1411,819754099772031030),(1412,67077927714871),(1413,127005875183751),(1414,100065759412247),(1416,5608247097605243535384),(1417,9224214307853508649130),(1418,12953542829),(1419,1121515066753458342),(1420,9187564043773922377900),(1422,614090803558139176332473483398),(1423,1035949974650224842),(1424,114905475416096),(1425,106114483200153),(1426,64878904459326),(1427,1126034609567867034),(1428,136354476007629),(1429,409875398806396960),(1430,8117414163180929843339),(1431,4243188036150669828125),(1432,1117015858930720855),(1434,136905574113449),(1435,4243188036150737166358),(1436,8892384612297599189131),(1437,8671005642625155178664),(1438,517963990832963609),(1440,873798945171775626),(1441,8597218688320146620550),(1442,8264961050187745640480),(1443,1058472918575620231),(1444,136904030486741),(1445,1121528813870399686),(1446,554653359365595252981252947993),(1447,66497856869814173953056908),(1448,129205167005838),(1449,1053944578997272718),(1450,136904768463029),(1451,9187564044875917443243),(1452,864793387331747862),(1453,1013431976714305681),(1454,1116994970424639603),(1455,111611974123661),(1457,819708464737247286),(1458,4612122917624928018464),(1460,106115020095645),(1461,35738154885145),(1462,1121528814071316649),(1463,100616656527502),(1464,1117015865776078881),(1465,4612231007314720849945),(1466,1117015865373171770),(1467,1126006572424061101),(1468,9187564044872695849074),(1469,131948845260890),(1470,8854941611871271845920),(1471,127005539123223),(1472,63229301284926),(1473,864791187973128240),(1476,129207516110993),(1477,824242854582894678),(1478,1126002723327918234),(1480,819740898450972726),(1481,62128917250065),(1482,122059348295819),(1483,1053969871657287795),(1484,136354475212893),(1485,8744810655310883152070),(1486,549504033309417534),(1487,594281949282255947001534054489),(1488,12953321617),(1489,1116958682245234710),(1490,129205234262192),(1493,132502560841870),(1494,1116994970222592022),(1496,132506990682288),(1498,132502762373262),(1500,14564352146),(1501,70730646949631097253601377),(1502,75566534736071544861442190),(1504,127005405561001),(1506,1126003273486385299),(1508,409861653098897422),(1510,129205167005841),(1513,873796744135131270),(1516,563012080190840849),(1517,15503646870),(1520,132506721820814),(1521,131957301944492),(1522,9224218816400468443279),(1524,70730646949638243274047622),(1530,75565021909394468820541583),(1531,1121528813870399654),(1534,128657693171850),(1535,128108541304966),(1536,102265050628118),(1538,136905372827849),(1539,8744815151213257777294),(1541,864744460675186720),(1542,48384350765111),(1543,58035154366220429804658720),(1544,106114483200033),(1545,129205166858375),(1546,12214788186),(1550,1053965470590263392),(1553,977349845126438944),(1554,98967590600794),(1555,15503646896),(1557,36876480686282890522845210),(1559,837768498281513018),(1560,56826413423925238221193362),(1562,9224245838549129494701),(1563,864790096045736000),(1564,517961789863297079),(1566,8671010152822321913990),(1567,1085496168627437740),(1568,9224430507025579278504),(1569,1004405533187612826),(1570,1040432129505370247),(1573,37783433386475137605541914),(1574,1121499123834839179),(1577,1126002722790916238),(1579,4243142982560129671193),(1580,864774701003046945),(1582,7489927596308643373082),(1585,4612194984015327404091),(1586,9187577554024525258919),(1587,10469777501),(1590,106115422920864),(1591,126452159619183),(1594,131956831387759),(1595,14832705692),(1598,563014832191529022),(1599,75564800543959785789390982),(1600,8892375581457703600294),(1601,15503589511),(1603,9261310487122358526118),(1604,11812397191),(1607,1126032413766205613),(1608,9187564043223428407462),(1609,1035927976699158551),(1610,9039909001650465210507),(1615,123156644888609),(1616,36876591447815424607707186),(1617,531473140380385335),(1619,136904701657257),(1620,136904701575369),(1621,15101149329),(1622,621516630368206037592755945606),(1624,1117024664621293736),(1625,123155503849561),(1626,53199119357155449502834823),(1627,562985691509030944),(1628,12953395360),(1630,136354475475033),(1631,136905372786883),(1632,10201784459),(1633,98416492470406),(1634,1117024664419237999),(1635,1053965468308422745),(1636,1121528813870252205),(1638,9187564045425672847533),(1640,37783433386478436409335867),(1642,1040434330541932691),(1643,15637749902),(1644,19948530483311984024567814),(1645,1053964372085424266),(1646,4612235521359776063548),(1647,127558382452825),(1648,8486150854382591680561),(1652,900812294585450633),(1654,914293952449568855),(1655,999899733798363233),(1656,123159866613912),(1657,106115020071065),(1659,517963990832963606),(1660,4243043903368260165654),(1661,4501523517975896342554),(1664,4612235524110300332094),(1666,11812544647),(1667,563013181447528477),(1670,100616723685511),(1671,8892384600202501554342),(1674,7084391982655930638369),(1678,107212853870625),(1682,1040455772763635855),(1683,12282093703),(1684,124806650757288),(1685,1080992565912526906),(1689,549708246824753608893965942810),(1692,9150666051479267508390),(1694,136905574195431),(1695,100617462005907),(1696,12483526683),(1697,9224453029973129003178),(1699,1116991675178483832),(1700,129204428611723),(1701,78619443724310),(1702,1008869544892760086),(1705,66528306159702),(1706,1080987066072694873),(1707,85772310077578),(1709,8634013085732770529418),(1710,12282380457),(1711,9150666051479267631272),(1712,128103306305670),(1715,1053928084376207393),(1716,128658296504431),(1717,936845489248239752),(1719,9187564043226314047631),(1720,619028659481759492425294889094),(1721,864774697379110967),(1722,106115489947815),(1725,105562780680225),(1727,12953551017),(1728,9224286370945775779996),(1737,102266795638811),(1738,4464630029828476837910),(1739,102258272632858),(1740,936859786657513607),(1741,1121515065880944806),(1744,1126002723126616203),(1745,8264961052936457420826),(1746,1004405532852011147),(1747,1004405533523132563),(1749,9224453029973129044138),(1750,15503646898),(1754,127006546411689),(1755,544988887064903712),(1757,1058472918978617513),(1760,1053941280395296874),(1761,12282306710),(1762,1126003273486409875),(1764,549472143847800858),(1765,10469466139),(1766,128102769434758),(1767,1080969473349779489),(1768,517964540790104123),(1770,129207516053643),(1771,10200997911),(1772,517946396499173398),(1773,8264843986837359870045),(1774,1008905284121591904),(1775,123155504037921),(1778,102264782405655),(1779,12215058455),(1781,58337017233056073467568161),(1782,1035926881885814886),(1783,8265006136216093720636),(1785,1053947873035296801),(1789,15033393248),(1790,554661217604986372478236524689),(1791,123158188490785),(1794,123709823656081),(1795,78621188775968),(1797,132506722246832),(1799,837770148085809267),(1801,9150666051479267491982),(1802,842259452384034902),(1803,127008761004201),(1804,837749804301860987),(1806,1053965470992777249),(1808,4612208489316584267835),(1810,11812552843),(1812,12282364039),(1813,4612231017210392879163),(1815,136905574064281),(1818,562985691509096480),(1825,1126029113016328365),(1827,106664910258345),(1829,4243192539750297198647),(1838,105559626563617),(1839,1917051),(1842,6973711533059362496566),(1844,1004406083547275403),(1845,123158187950113),(1849,9150287688078343987232),(1850,1067475719784079514),(1851,1080993118622040203),(1852,3288653839),(1854,819704616043413530),(1855,119302850756663),(1856,977344347165614135),(1857,11409891467),(1860,8855473063568490938479),(1862,14564352155),(1863,819723307741085722),(1864,47832514355250),(1866,11342585991),(1867,123158188458017),(1868,136904701427881),(1874,1121528813870031027),(1876,15436529783),(1877,1049461873043996824),(1878,1121530462668038296),(1879,129204227285134),(1880,102815948218510),(1882,7084369465204395212832),(1886,1062978719642509451),(1887,977390528264626263),(1894,1080949679992610877),(1896,131951865233435),(1897,105563586494497),(1901,8264979114614571327520),(1902,8264573738418822373408),(1903,7083941572660381016096),(1907,1007675),(1909,864726316786909198),(1910,436896996973273114),(1911,12214550551),(1912,436884902009765920),(1914,15571148995),(1915,75263860491747876582695066),(1917,12953395233),(1919,409860005374984217),(1920,74959156740739995114332192),(1922,4612231007314721300512),(1924,12483518599),(1925,8892109854235006476430),(1928,136905372663977),(1931,873798942822842502),(1933,977344347165614102),(1934,8264983604474263158880),(1938,4612235521361185693788),(1939,1035883995898552411),(1940,136349106495504),(1941,16107135088),(1950,1080962878159519856),(1951,4464643554371925901368),(1952,72846488431801645016768544),(1954,128649974784093),(1958,9187564044322738634842),(1959,864776896872423488),(1960,436899197472923677),(1962,864754356279836694),(1966,1035933474257379361),(1968,864793391291850816),(1969,56825306493165181198278796),(1971,126456051982451),(1972,837755299107913761),(1973,15503540359),(1975,15704481907),(1978,1040455771689918624),(1980,126456051982426),(1984,1053944579600900150),(1985,132504104411281),(1986,67706967183899385264341088),(1988,122608902602918),(1989,3579060197555785957402),(1993,7084207325725359611937),(1994,9224457511030217990317),(1995,70727916309038398219673632),(2000,102266796204086),(2002,1080966172666757142),(2003,864793391291703329),(2007,83571206004825),(2009,409875398806208537),(2010,106114214764689),(2012,83572548124705),(2013,1117019164310954048),(2014,15436013658),(2016,16643973210),(2017,136355548946544),(2022,869298643206905946),(2023,8633913954306984509462),(2025,873801143523885190),(2029,12483264539),(2034,124807523049625),(2040,1080990362393010288),(2042,409875398537748497),(2045,1085496168560328873),(2046,1085496168560468137),(2047,1035951071812313184),(2048,106114483224733),(2051,1008912432020783137),(2054,56523075042764573104979992),(2056,1040455771018895529),(2059,1058457525144404102),(2060,1080947480969617497),(2062,837753100084912186),(2063,702645111263797276),(2064,684600475714789463),(2065,4612231017210728382493),(2068,1008908577555087382),(2070,4612231017210325721117),(2072,85772108693537),(2073,9187564044875917402320),(2074,7158178970497184915590),(2079,7158178974346951868550),(2081,1008911882129981473),(2082,1022419930287661190),(2083,67706930290402990635401249),(2086,391847256132943898),(2092,15503646743),(2103,132506990280849),(2108,9187564032779745771693),(2109,7674638256168789745799),(2112,950324398467506198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577935 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d446298b8d0ae5 0x12fc8144773840e 0xcf44be8fcc8eef 0x4946e5856d0f6a) (w 0x1e0e16889c511e6 0x11453481ff0811 0x2cea3c3c9df09c6 0x105c0c8478b836e)) (q (w 0x17a42908bb90f27 0x1e5e2dc8b55156e 0x15b41ac89df0f69 0x108c22647e18f72) (w 0xb8c3f083848847 0x166c15947e18ae2 0x3ef451181d3166a 0x2be443d41d3982a))) (q (q (w 0x2a23f2c1d30fc2 0x2a541568af5008e 0x113c1b783470df6 0xb44312879b1dde) (w 0x7140e987e110f6 0x1ca40f485ed08a6 0x15c415187b50fca 0x74c3f08e5f10f6)) (q (w 0x1a7417d8aec8153 0x91c12482f30ebe 0x81c31f822d0b36 0x18942f385710c66) (w 0x1f8472f80a910f6 0x7b4459436f83a6 0x21ec72f80a906de 0x1f72054c1d30fc2)))) (q (q (q (w 0xed43d788872042 0x9b42c283dd096a 0x2a43dc85230496 0x3972054c79b0ef2) (w 0x12d43d7815f1972 0x18ac62c40a98152 0xdbe25a8e9683a7 0x32240dd45859df6)) (q (w 0x44405784b50462 0x17b40f781ed0226 0x57c0db898f1002 0x10f41f641118b0a) (w 0x92401c8083013a 0x11c465c815f193e 0x57c2c2811108d6 0x44617180968073))) (q (q (w 0xa941c241bb9076 0xe441d81bb127e 0x6ee0f28e5f05c6 0x114c1c28ca306e1) (w 0x182409d826a83cb 0xa40f288930bae 0x3a642cd836b1b5a 0x17b42f381bb194e)) (q (w 0x8d4125824703da 0x397c17180390152 0x73c7c48e988277 0xa940d28ea88377) (w 0x7be54a872483cb 0x13940f28b6d0779 0xb8c31980390376 0x35aa09dc13b1cbe))))) (q (q (q (q (w 0xfb41bc83270762 0x6ee239846b0106 0x6dc0dc8fe512b1 0x1f245ec874683cb) (w 0x29642c2c69f0f9e 0x1d82304c143122e 0x3e2c1b845858b0a 0x53408a8585070a)) (q (w 0x79418b8609018e 0xedc16b83b50a96 0x6ec58c839d06f2 0x114c23981a7064e) (w 0x21ec16c8a63054a 0x17b40f381cb039a 0x335c1188b510412 0x6dc0dc863312ea))) (q (q (w 0x4ec4ef82e30072 0x2e9442a8b02834f 0x6dc0dc85930b32 0x1c7c3a08e468377) (w 0x6ec16c8a950cf2 0x227a0ddc0390152 0xf41a18029030a 0xb8c01c80a90376)) (q (w 0x21404380730276 0x31d20d3c1a7079e 0x16141c2888316ca 0x6ee171887b054a) (w 0x166c581885505e5 0x81c31f8087010a 0x114c0dd859316a2 0x9240f685ed0bce)))) (q (q (q (w 0x277c0d3824b048e 0x6dc0dc86330276 0x4ee25a80390152 0x244c485835b08ed) (w 0x1f3a0d3c25b1e22 0x6ee2fb838b132e 0x7361718ab30709 0x21ec1718de71016)) (q (w 0x3aa40d380390152 0xf409d84b513be 0x2d44186861c83cb 0x4ec65c8d7f03ca) (w 0x337c25f41e5896a 0x245c045808319ae 0x4ec25a80391f6a 0xc340cc425b83ca))) (q (q (w 0x12d412d8cb91afe 0x20ec04b425b8276 0xf40dc85b3194e 0x4ec12d82e3034e) (w 0x25e0f28e5f096a 0x1caa0f2c6331091 0xa42eb88930e2e 0xc5e2298b4484b7)) (q (w 0xde605480391845 0x1f24291824b1631 0xe143be81b70ada 0xed62eb82e30f8a) (w 0x16dc23b83831d31 0xde41da851f0bce 0x4ec25a83170bee 0xde601480a90072)))))) (q (q (q (q (q (w 0xde43e789970d99 0xa417183170bae 0x12d409d80390152 0x9fc0798dc2862f) (w 0x357418b806f0276 0x2a743cc4317862e 0xb6472386b90efa 0x17b440081ed127e)) (q (w 0x4ec01c80a9036e 0x1fda1bcc317096a 0x15b42b587ef13be 0x21ec44987fd070a) (w 0x1d1c1608ad48707 0xed635f872b0ec2 0x26e21dbc3830e2e 0xc0c2eb89470aea))) (q (q (w 0x407422e86b70d66 0xedc1da8029091a 0x1d421dac38310f6 0xed43e4876b1c42) (w 0x17a42d68f110706 0x224c4cb80288707 0xde417187cf0d9a 0xed6054813b096a)) (q (w 0x1b0a1dbca9d0051 0x147e363856d0546 0x175c79286c51372 0x16b41db86b30d8e) (w 0x12342fb80290bd2 0xde417183831e22 0x4ec25a8097062e 0xede05483b50072)))) (q (q (q (w 0x6dc10388011b35 0x1cac2eb8f110756 0xe0c1da85f7076e 0xc5c1bc802905c6) (w 0xe409d84b5012e 0x130c3b840398152 0xb0c3fe87cf00b2 0x116c6058717168a)) (q (w 0xb8c4228e5f0052 0x1fd45ce87fa812f 0x25e01c80968277 0xc5e72f82e30755) (w 0xe0e1718e5f06e9 0xeae1b5871b0051 0x2d421dac4e311d5 0x16642f18583079e))) (q (q (w 0xd2472f43b79552 0x2ab41fe85a28a47 0x98c0e28e5f09c6 0x17c42e582a90556) (w 0x47c00f86768553 0x55c2288459008e 0x103c2e78cf702b6 0x109c07b4157868e)) (q (w 0xbd417b8c531fa6 0x11460768cf687fb 0x12ca2a5c0dd089d 0xbec61a44b385c6) (w 0x38d419982350e8a 0xb8c3bc8633066e 0x156424c86108b47 0xaf42f488850b5a))))) (q (q (q (q (w 0x1efc12b85a3057e 0x156672f87b7041e 0x15b43c582450f71 0x1db22d1c7b512be) (w 0x16ce3c381ff043a 0x15643af45cb8ab2 0xbcc2cd85e88ab3 0x15343dc83e70046)) (q (w 0x87412282190d3a 0x15640ff878b0486 0x2a47778c250b96 0x18cc394875f1cba) (w 0xa422c845505c6 0x160a011c453111a 0x18cc413830f0622 0x3c94277828e8153))) (q (q (w 0x112c6aa855707be 0x32f41ee837d0072 0x13042298cc71966 0x17dc038817f097e) (w 0x5fe1a3848d096e 0x407422e83390d6d 0x18cc27281a50ce2 0x12dc65e8453007a)) (q (w 0xa3e1228588843b 0xce62b690190abe 0x208a1bec99d0f45 0x15b419c90190782) (w 0x8741be84b30c66 0x32f444680390b06 0x12dc2fb863308a6 0xf3c2ad421d891a)))) (q (q (q (w 0x18cc3ad88831046 0x2ed219cc1b7037a 0x7fc3198823079e 0xf7e17184668783) (w 0x112e2f681e90355 0x1dca277cd3f1c1d 0x2a5437d8073022a 0x172e1718bc88ab3)) (q (w 0x178e188820315d1 0x1e9a0acc2e302b1 0xca41f046098df6 0x1ac7b14329868e) (w 0xf8617188d480d7 0x1eca308c2c1143d 0x18760c289c91972 0x207a312c83b0179))) (q (q (w 0xb146ec462b85c6 0x1a7e23785288cef 0xe123b6c2e3102d 0xb8c1c343859e56) (w 0xfdc1f28e04870f 0x5a43b586a7013e 0x1ee43638eff02d6 0x27e3dd87510026)) (q (w 0x1e7c14682d70f01 0x1e7a04fc013013e 0x375c51843e58d3e 0x1a9c14683e50d8e) (w 0x4c04f80730106 0x5ac16f409f85c6 0x1eec479803d0ed6 0x1b1c171809f0e6a))))))) (q (q (q (q (q (q (w 0xf961f2828c8d3f 0xadc25e846f151d 0x4c002810d0212 0x1a7c07780c704fe) (w 0xb7a04fc09f0e6a 0x57c47986c705c6 0x12d43dd809f030e 0x27c5698466813f)) (q (w 0x436171875111e6 0x43215bc18707c9 0xf43b587510606 0x12f2086c7fd0416) (w 0x5ac3638dcf0026 0x12d401e876b021a 0x43473f8734821b 0x1e9c3dc809f081e))) (q (q (w 0xa3625a828c8417 0x61c105c20b0026 0xb7e25a8b5a830f 0x29521f2c60b0ab1) (w 0x119e2e8875104ce 0x228c2498397095d 0x48c3f880770c96 0x28455783e5152a)) (q (w 0xd1c3dc87d70e22 0x118422b846705c6 0x62c35382c119ee 0x82c0af818d0ed6) (w 0x27c08687351bae 0x1e9c0c386c70f72 0x183431a40778ffa 0x1ee433e87fc813f)))) (q (q (q (w 0x1cd2050c0770dca 0x413439a410d94de 0x61e17184d702be 0x82e26588950779) (w 0xa440c3827f01de 0x57c0c987fd1e56 0x1b943dc87a709ae 0xb8c05080771da2)) (q (w 0x58c0864187896a 0x1eec4d6820a821b 0x1a9c086827f01de 0x1e9c7e184b508be) (w 0x1ee4009818708e2 0xb8c05080770dca 0x188c26487f0821b 0x132c3b58ecd0ffa))) (q (q (w 0xe142438ed10f72 0xb8c03b80a1021a 0x61c14887fc830f 0x1dc37287b907e2) (w 0x16dc09741878f4e 0x64c2388e2f09b6 0x1ee47fa86a68417 0x61c01e87350dca)) (q (w 0x136c1fb80770f4e 0x20820c9c1870326 0xdac1ea429186d6 0xdfc310871b00e6) (w 0x64c229846f05ae 0x61c01e873501da 0x1dc76880130f4e 0x1e9a086c4b5021a))))) (q (q (q (q (w 0x1b1c37287b91516 0x1de08682e300ee 0x436077827f0569 0x434363868f0f4d) (w 0x1b920c3c03d0ed6 0x59c3b586c70c3a 0x1f24304817302da 0x61e0c3873500ee)) (q (w 0x64e39a8eed0ed5 0xcda145c2e30515 0xb8c40942d785c6 0xcc61718330866f) (w 0x5720adc2e302b5 0xb8c155415d85c6 0xcce17183328557 0x26ba156c2e30559))) (q (q (w 0xb8c4df438585c6 0xef61718a5c872f 0x254a22bc2e31a01 0xd1c329445f85c6) (w 0x119e1a3865488c3 0x192a237c3470ce5 0xb8c5024493868e 0x15661718a7889af)) (q (w 0x31f2304c2e312a1 0xb8c47d460d85c6 0x192e17189448c3b 0xffa24bc347092d) (w 0xb8c4cb43ff85c6 0x195617189e28ca7 0x171a339c2e313b5 0xb8c26145c785c6)))) (q (q (q (w 0x190e17186428987 0x191a2fec2e30bf9 0xb8c4ab464785c6 0x6e1a3801a8cfb) (w 0x7d2210c2e30841 0xb8c55f41f5868e 0x29e1a380a68d3f 0x3362212c2e30849)) (q (w 0xb8c44f4711868e 0x80617182008f0f 0x292211ec2e30479 0xd1c245479f85c6) (w 0x134617184d08917 0xd9a174c2e305d1 0xb8c592436785c6 0x1e9e1718b808f47))) (q (q (w 0xefa1bac2e306e9 0xb8c4db43bf85c6 0xd1c05147b3868e 0xd1e171877a8147) (w 0x6ea389c2e30e25 0xb8c09d41bb85c6 0xaa617182a88277 0x266a0abc2e302ad)) (q (w 0x37430f415382a6 0x1dee0b9876a85c7 0x21433a47d78f92 0x29e30280a68fc3) (w 0xb723f2c2d105b1 0x385416c42dd807a 0x11a623482d88fe3 0x6923b9c60b0ee5)))))) (q (q (q (q (q (w 0x17244bb41a58f52 0xede31983b69003 0x13922f1c1bd0bc5 0x181c57f453b8a76) (w 0x118e2e784629017 0x29a1b3c5c906cd 0x18f405d40a782ce 0x203e2e780bc8177)) (q (w 0x13fa409c3e70d29 0x98240bc84b131a 0x2f240fc03d146e 0x100c76948219476) (w 0x100e0af8dff09fe 0xd72411c0ed14a5 0x15ac371482581da 0x21267b780bc8dc7))) (q (q (w 0x2f242ac8370179 0x3045dc485d90f6 0x139a060c88d105e 0x82452d808511be) (w 0x217e0eb8c90905f 0x54c13e88770569 0x25ca431c03d07e2 0x266a437c115094e)) (q (w 0xad406e88770c62 0x187a431c86304fa 0x163c52a48738232 0xef22f0c2c30bc2) (w 0x32a439143bd822a 0x221619388778bd2 0x2f2444c5d30179 0x75c565489f9ad2)))) (q (q (q (w 0x228e41e80bc9143 0x2f2456c23505ad 0x20f442e48af854a 0x233e4f480bc9173) (w 0x1fc40848d395a6 0x1bc10f834680ff 0x22b411848d583aa 0x200a456c1d51a4e)) (q (w 0x1bc65b86cd059e 0x37407888d5115a 0xfcc11882351052 0xc02181d51a4e) (w 0x213c0e94005800a 0xbc25a803d000a 0x16693882901e2 0xbe39a88f313e5))) (q (q (w 0x824721807b04c1 0x3c64798d9680f7 0x28a024c04903f1 0x12fc3ee80190246) (w 0x5b4080861f10b2 0x406232801981be 0x138a232c5130bbd 0x1dc22efc4df1c96)) (q (w 0x8a4317482982e6 0x6b453186330a22 0xab242cc1a9069a 0x23560e288ad81da) (w 0x144246dc2670ba2 0x6a40d688db069a 0xa7c379888f10b2 0x21e4392485985b2))))) (q (q (q (q (w 0x6a41a681ad10b2 0x1e36462878c90b3 0x6a41a681ad10f1 0x23962fe886c91b7) (w 0x14440fd81e90d41 0x1e320f4c34d1dea 0x25ac02948f18ad6 0x18342bd40538f2a)) (q (w 0x2aa42e8865900a6 0x18bc0dc8689035a 0x144428982290446 0x6b410381e91dea) (w 0x223c42c81a9069a 0x2f2029c88111b6 0x239438141e980ae 0x70c01c895c8a23))) (q (q (w 0x215a32cc63303f6 0x174c32c86f31c32 0x16ac2d0886d052a 0x19ac1a881ad0c66) (w 0x1d6a14ac1a900a6 0x57c0b782fb067e 0x1a640f986791b92 0x1de430281250352)) (q (w 0xa54317808300e6 0x1d6a0f9c6f30352 0x1a640af816f0686 0x19640f7886c8cb3) (w 0x89404181f302ea 0x6a414a862f00e6 0x298c384804282eb 0x81c37986070e06)))) (q (q (q (w 0x3a244c98707152e 0xd341a7805302ea 0xe43f940438352 0xf6c2d585a112ba) (w 0x181c0ff804300e6 0xd440d68175152e 0x6a4029834f069a 0x1c0c668886c8087)) (q (w 0x5d64c987070c46 0x1bca0f7c6790ef1 0x3a24440820702ea 0x14c1a7834d152e) (w 0x10c28880430352 0x2f2029c0130087 0x86417b41758b8a 0xe5a0d4c6330426))) (q (q (w 0x176411841f38606 0x47e08f861e852b 0xbde3af81250e79 0x7640728bf507f9) (w 0x212a1cbc633039e 0x1a1fec2430482 0x3e4c31b8e95196a 0x14460af8dff1096)) (q (w 0x18de12683fd1bd5 0xd0a069c0d30321 0x57c65c863702be 0x9e42dc85a48c6f) (w 0x19662e887a284f3 0x1b92335c30d1749 0x3aba11ec6eb047a 0x71415646998106)))))))) (q (q (q (q (q (q (q (w 0x3c00981708fe7 0x340b848db8012 0x181c1da4171800e 0x23967b38848876b) (w 0x1f3a47ccfa714c1 0xfb41eb48299052 0x240e0b286d291f7 0x1bde00a816f0ded)) (q (w 0x1f2483c16f0d49 0x15b405e49098b6e 0x1a6e34d876e9217 0x2436068830f0289) (w 0x20234bc16f0d2d 0x27c46e0491383b6 0x37cc0af8313062a 0xc540af8686862b))) (q (q (w 0xc562b286191be6 0x27f47cb41498292 0xf439987a5062a 0x3b418a8fcf0f6e) (w 0x1edc01e87330f4a 0x113c1bd87dc8acb 0x125e24c849703ea 0x52200ec01d0559)) (q (w 0x5262b284b7198e 0xe1a24cc36b1001 0x5f43d7456585f6 0x247636d875f0f7e) (w 0x17f42b58699198d 0x1aec1f3868d0d7a 0x130435f468d8d7e 0x24862b580bc8d33)))) (q (q (q (w 0x40fa499cfaf0d7d 0xa6463f4935989a 0x403462149378c66 0x6aa4a0c6c10a2a) (w 0x17e478885ed1466 0x24dc2e0835f1282 0x24d42f489e50d5e 0x114c0378a17203a)) (q (w 0x1afc24686b9197a 0x1af435d840f1266 0x250650d8cbc86bf 0x6a473a85891aa9) (w 0x1a6436083dd0d1a 0x407408a8941159a 0x187c08c86af14a2 0x379c49986bf091a))) (q (q (w 0x3372346c6bd06be 0x32f412e84ed05f6 0x2f3453e425d836e 0x9745cf85691d7a) (w 0x10fc1b185ad0d6e 0x250456685c10876 0x187c08a81190d5e 0x379c528901d0716)) (q (w 0x1afc35e8933091a 0x97634681b706be 0x1a3412e830d1afd 0x187c80e81190d5e) (w 0x379c35e86bf14a2 0x94c2fd425d86be 0x97635f825d04a7 0x109401e826b0965))))) (q (q (q (q (w 0x18ac359435f8d76 0x1af41c586bb06be 0x5fa1afc9330d7e 0x223410e85830b66) (w 0x1afc35e84530c66 0x32f412e80391266 0x1aea10ec35f0c4e 0x1af410e86b31656)) (q (w 0x32f41b49078843b 0x10fc28f8b9e887f 0x1ae42f485ad0b6e 0x40741af888d0b06) (w 0xe2c35f848d043a 0x18cc22986bd1266 0x94c12e8cbd0072 0x24dc2f4421d8d7e))) (q (q (w 0x1afa07fc0ff04de 0x191c6aa425384a6 0xb6407f802884bb 0xc1c26b825c81ff) (w 0x24d462187f1203e 0xb6465e89e900de 0xa401e875d0eea 0x87422e879b091a)) (q (w 0x3fc37f8faf017a 0x11745698453197a 0xa416c844b043a 0x114c65e821d08ba) (w 0x9743d3879c84bb 0x263c7c28b4c84bb 0x3a5c07d803d1822 0x3f40af8cbd08a6)))) (q (q (q (w 0x9740d7821d08ba 0x9765d08dde81fb 0x2a480f83071511 0x1d743ba863300de) (w 0x1bfc6218115007a 0xa413e844b111a 0x114c65e8faf05b2 0xd7e10e845d0f36)) (q (w 0x2b410e438b81fa 0x45434744b38716 0x9f43b08ddd1886 0x874229803d111a) (w 0x3f401c838b0f3a 0x223207ec4b3197a 0x18ac3ce44b388a6 0x3f439587cf0bee))) (q (q (w 0x310a07ec38b0f5e 0x18ac04744d78c62 0x1ebc3e785f70892 0x3f607e838b0f3a) (w 0xe2e4c78c111bb9 0xf3c2738c411411 0x4ac6ab897319aa 0x18cc0fd8da105e6)) (q (w 0xb6437f8c430052 0x1bc49a8c430fe2 0x1dd407f844b0dfe 0x114c22e802905b2) (w 0x3fe07e821d197a 0x3554579865b0321 0xdf415384e70ada 0x18cc57d8b1703ae)))))) (q (q (q (q (q (w 0x1df407e8cbd08a6 0x38474b8a508893 0x29440af825c8a3f 0x87407087af0a3e) (w 0x135a28fc0ff0f3a 0x1bc74b8ddd126a 0x114c01e844b0892 0x874070877d197a)) (q (w 0x3fc28f87470f3a 0x1b743188ef68893 0x1ebc65e8453145a 0x1d1c3ce821d01c2) (w 0x3fc224872b0a3e 0xbec1858dee843b 0x112e31981fb14ce 0x1f242b583e5198d))) (q (q (w 0x32f42298f110f3a 0x11242258ddd0e56 0x3fc07e851f0e8e 0x31b41c5421d843a) (w 0x8740af8e9701f6 0x114c07f851f0e8e 0x16cc3c540fb997a 0x32f207fc08b0482)) (q (w 0xe1210ec0fb0966 0x16cc1be438b822a 0x32f42b5856d198e 0x10fa07ec0fb01fa) (w 0xd7c229877d100a 0x8742c180fd1aaa 0x3ec65e80390c66 0x3f618183de81f7)))) (q (q (q (w 0x17a210ec9e70f45 0x17a21afc633164e 0x121c6e8443f8f1e 0x112e2e480bc8893) (w 0x1d7207dc4b501f5 0x3cfa259c7ab0c86 0xf43ae82cf1aa6 0x135e4f387ab0f3a)) (q (w 0x33da275c0fb09d5 0x247c3df451f81f6 0x2584167851f0bef 0x13ac07d84d7007a) (w 0x17ee07d84d701c2 0x17ec3d7840f0d51 0x135e07d84d713ce 0x19b22fdc36b10cd))) (q (q (w 0x190e6f38029058a 0x17da336c2f70709 0x3ec6f386431b2a 0xd1427584d70052) (w 0x1eb21a2c4d701f6 0x12cc41c86a302fe 0x19c43d5803d00ae 0x12ce1a2879b0c66)) (q (w 0x38401e85c90271 0x218c02b80bd0966 0xf409c44b3868a 0x16b44d0413981c2) (w 0x269c17d8615002e 0x76c41388030cd2 0x3841ff86e90272 0x188c3de87950f56))))) (q (q (q (q (w 0xb6401e866c8273 0x29445b9875689af 0x13ac07082d889d7 0x13ae1a284b30272) (w 0x17de3a28e350f7d 0x4e426b82cf09d6 0x268226bc3450966 0x3cfc52f85ad0816)) (q (w 0x1562247c48f0232 0x123c36c882705f6 0xf43ae879b059e 0x1922247c1a506a6) (w 0x123c275c2cf04fa 0x123e311862703b6 0x1c40a9820706d9 0xf426b848f0286))) (q (q (w 0x3ec1a284b30272 0xd1427580ad0273 0x4e43b087cd0f3a 0x2b601e8e97007a) (w 0x2b4014884310b9 0x54e27186088273 0x1f7c38c80190e71 0x664aa80fb0f7a)) (q (w 0x1d24080448f815a 0x2944080c71f0de2 0x123c6f385f70967 0x2e8a247c0ad12aa) (w 0xa439c875501c6 0x13ae1628a2e89af 0x12ca27dc4fb0c95 0x13ec3da44b389d6)))) (q (q (q (w 0x12cc428836b02a6 0xa46f384eb145e 0x4e4056834509ae 0x8c41e48d0e89af) (w 0x93c30482ed0a06 0xd644af885106d6 0x13ac51784b30ebe 0x2b40148de7175a)) (q (w 0x4e626b848f0272 0x1cea176c6530e51 0xeda247c72916e6 0x123c00c44b389c6) (w 0xef4192448f815a 0x18cc6f38019091e 0x2b44aa81390052 0xed446087ca8033))) (q (q (w 0x54c55483770796 0xf9401443b589c6 0x2b4014884305da 0x1a040a943bd8272) (w 0x194a247c2c501c6 0x135e05680291086 0xa442183bd03ed 0x19ac0cc43bd815a)) (q (w 0x1f0c434824f0106 0x1ed42b687b90333 0x1ef40148345091e 0x40d2247c0ad0e52) (w 0x93c3d0850b1906 0x12fc7fe891710d2 0x1d7c247835912be 0x641de84d70ef2))))))) (q (q (q (q (q (q (w 0x661a280fb0272 0x1ebc226847d0df5 0x12640a9413981c6 0x1cac071902882a7) (w 0x1df434f43bd8052 0x15b40cc87c888fb 0x11f43b083b50f8a 0x1f3439580bd0efa)) (q (w 0xc920ccc0291086 0x6640458761157a 0xb140718139077a 0x18cc00c87cd0e56) (w 0xa4421834501f6 0xc442854019815a 0x620ccc5910273 0x21a43e4416d82da))) (q (q (w 0x54c3e243258ada 0x2f40af8e97064a 0x1f3416280e31bf6 0x210c00c808f02da) (w 0x2b61a280ad0052 0x5b4056808b1d2d 0x341c36840198032 0x62056c7290e76)) (q (w 0x3ec5884019896a 0x127400c86bd02a7 0x12d400c86b70d7e 0xb162f0844c82db) (w 0x1af435d80fb1419 0xc9600c816d007a 0xbec18684a90d69 0x1c5c0af8ddf0d0e)))) (q (q (q (w 0x1af47a886af064a 0x1acc36684b50d7e 0x3ec319816d007a 0x20fa00cc0190d76) (w 0x14546b8416d8f66 0x1fc457e85f908d2 0x1bc3ce83ff13ee 0x27a400c8633096a)) (q (w 0x173c3ba82d90052 0xa2192c5cf0f36 0x1b621a2c2d90866 0x24d462187f102fa) (w 0x3ec25a806f0f3a 0x1dd416c80290032 0x3741a283b58f5a 0x27a42e78415064a))) (q (q (w 0x11c1d48422864b 0x56c25f837b003e 0x2a343d7894b0c3e 0xd1667b87010f62) (w 0x1b62192c3250f45 0x1e741ff806f0152 0x643cd8379096a 0x20c43ba82d90052)) (q (w 0xc9401482d904fa 0x30631980c08753 0xd2c21543bd8032 0xe741d083cb0322) (w 0x138c5158a93069e 0x8021e5c06f0c66 0x16dc1b4417f82fe 0x332420acd3d07ff))))) (q (q (q (q (w 0x36b46608bd28847 0x5fc3bc806f17b6 0xa9481480190796 0x38431983bd0b06) (w 0x6419283790752 0xe2c621417f896a 0xea431983bd0b06 0x5fc13e801906f2)) (q (w 0x84c686417f864a 0x309c6d680b901e6 0x1094135421397b6 0x175c394872b1126) (w 0x5fe1d4817f096a 0x1ec43d78467092d 0x1ddc7ed847b0e02 0x187c22680ab008e))) (q (q (w 0x2ae0ad844f003e 0x454055827d1885 0x18cc1de85830c3e 0x12d400c837901f6) (w 0xc941d480e102fe 0x10b475585e686f3 0x26c41c2811506be 0x16e407080fb0156)) (q (w 0xc9425a83bd8032 0x28a1e5c17f0752 0xbb438087b11ae6 0xcac32984bf0fba) (w 0x56c023844f003e 0x3840bf83790c3e 0x24b2023c0fb0752 0x5f436d8e910622)))) (q (q (q (w 0x1ebc39487bf1ae6 0x397c0dd82030ebe 0x38407d80ab008e 0x18cc2c1817f0752) (w 0xc9401c83790796 0xae2023c4b50032 0x28e350801101e6 0x36b20becb370e89)) (q (w 0x1bc0bfcbdb1986 0x88c2a642038032 0x26434e42b98afa 0x1ec438083dd0652) (w 0xae453482291562 0x10dc21c829d0632 0x35840c8841f15f6 0x1bc16c80e10a42))) (q (q (w 0x1de400c86330cb6 0x36c276891c8133 0x2bc2f68b5504a2 0x9c415a80991632) (w 0x29443bc87031a7e 0x5f400c806f0cb6 0x139c07d82d901c2 0x80c0a38633105e)) (q (w 0x1bc05180fb02fa 0x11c16c80e10032 0x5fc528895e8133 0x11c07d809902fa) (w 0x6403782d901c2 0xb6407080fb1a9a 0x84c04cc4b5146e 0x257c52889048147)))))) (q (q (q (q (q (w 0x28c2738a39191e 0x38402380190c66 0x26604c81bd05b2 0x257c3da8c8f16f5) (w 0x2be0be87468147 0x18cc06082130b05 0x2aca06dc0190072 0x1f220bfc9050782)) (q (w 0xa9c3e283c10ada 0x1ed41e08b7a8427 0x160c0bf8fb312be 0x6401c86330182) (w 0x11c04c82d901b6 0x1ca467c87448133 0x36e0708b3d0ebe 0xaae1a381c50555))) (q (q (w 0x98c1b882c114a9 0x113420585a50bd2 0x16e431380fb0c66 0x36c0708b590032) (w 0x3ec02382d90132 0xbb62d98d2a8573 0x2a4c18cc39d1019 0x138c5158a15064b)) (q (w 0x298c21182ed00da 0x6401c86330b06 0x6760ce87468653 0xca40ce8a510b45) (w 0xae4319858301c2 0xb6404c80db0072 0x12d400c80fb008e 0x10602080f28133)))) (q (q (q (w 0x81c52d8da710d9 0x36e03786331412 0x6764af8b37054d 0x330407980b712ca) (w 0x1bc07d826f056a 0x13da05bc4e70032 0x2dc079c1ab0396 0x2de00c84e701b6)) (q (w 0x2da137ca0b0f89 0x139c00c80db01c2 0xed43ae40b78406 0x18cc59e80a281b7) (w 0x80c05b80db09ce 0x12d404c804701f6 0x36e1f28566816f 0xa404c8019087e))) (q (q (w 0x9d406140e1816e 0x10c47784770872 0x18cc5c6835f11a2 0x13a454986310032) (w 0x3d46f3801901c2 0x80e04c8785016e 0x18fa15cc94d0341 0xf444ba43299a52)) (q (w 0x81c15c83291d32 0x329c59e8c248573 0x3ec10182b909d2 0x2dc01480990032) (w 0x3ec070819c8407 0x2dc6f38029008e 0xf3c5a8857281c3 0x2cf44af419d8b32))))) (q (q (q (q (w 0x11c07d80e1033a 0x139c05b80290132 0x13344b940e18406 0x379c31981fb14ce) (w 0x2dc04c80e1037a 0x1042c140b7896a 0x9f4060806f112a 0x10600c80390c66)) (q (w 0x6407d90811361 0x2c4a070cde70052 0x18cc6d2822d0f96 0x18c4285420383f6) (w 0xca648b8a5884fb 0xbec1888def0286 0x379c070858304fa 0x189c07d86330082))) (q (q (w 0x2dc01c8099008e 0xca410940418032 0x13942c180a90672 0x694060806f06a6) (w 0x6401c80fb0c66 0x18b4746843e8153 0x9dc4d888c709ca 0x6a455e813e8427)) (q (w 0x160c0fd84c5048a 0x18cc05480290426 0x2dc01c8099008e 0x10625a80410032) (w 0x122a00fc01f0e21 0x20fc1bd80210cba 0x102010c4bf0fba 0x173c1a2404186de)))) (q (q (q (w 0x243c5968948808f 0xcf419f8215160a 0x26c455b82790b4a 0x3ab423b842d0872) (w 0x794538851d0a06 0x22342dc8ab5008a 0x379c02380190c66 0x26607d803d0052)) (q (w 0xa4329803d04b5 0xc9445e40a9807a 0x397c27180b79456 0x2a43bc8c15017a) (w 0xe431980990b06 0xf40148de7008e 0x26607d80190082 0x175c054c1bb0655))) (q (q (w 0xa404c87af0e56 0x11a04cc041007a 0xf46f3802901f6 0x21ec1c58ae4827f) (w 0xef405e8c251cbe 0xf475480290ca6 0x26400c813f0072 0x2a43d7413f8082)) (q (w 0xf47548029027e 0x26625a80410132 0xf46f3851f0051 0x158c00c40a98082) (w 0x6245c9869c827f 0x2b3c36d8fcd067e 0x62601e87290f5e 0xbcc5e28503121d))))))))) (q (q (q (q (q (q (q (q (w 0x81c286863f0612 0xd643dc81890e8a 0x25f407d8633027e 0x26405487790032) (w 0x33345cb413f8082 0x145c6648255078a 0x2ddc3c1817c8313 0x4fc61281890482)) (q (w 0x25f405487790f5e 0xa400c80fb0c66 0x10401e8de70132 0x15ac479828a8153) (w 0x145c045814901c2 0x223455a804506e2 0x189c020803d0032 0x2f82070c0a90132))) (q (q (w 0x4fe28b8cc90792 0x294417641898032 0xf46f380190312 0x138c4ca80b68377) (w 0x5242b58b7c816f 0x18cc48a80b701fe 0x6ec01e801901f6 0x10431980e10b06)) (q (w 0x6405480390132 0x11428b8358816f 0x16cc1ac40e1956a 0x2dc07085830312) (w 0x6431980a90072 0x19841b840a98132 0xc4c14c89170bd2 0x6401480fb1176)))) (q (q (q (w 0x18fc7d240b7807a 0x9bc05b856d11fe 0xf401480fb1bce 0x2a404c804109ce) (w 0x102467b80a2816f 0x3ec31981a7049e 0x379c27380290032 0x91c3c140a3807a)) (q (w 0x640ce8ab30af2 0x20ec01e8de709ce 0x9043c540e18146 0x28c41d80e101f7) (w 0x26402080b7007a 0x1e5c45d40a38152 0x33c4538838f0a4e 0x18cc44685b9156a))) (q (q (w 0x35a205bc0190072 0xf42d1878b0c52 0x2a405b858304aa 0xe431980410132) (w 0x1312070c0a30032 0xf441d81ff0482 0xe405b858301c2 0x26402080190c66)) (q (w 0x6625a80a30152 0x640af825d0081 0xf407d4019896a 0x122c1cc84928083) (w 0x1af40a986be8133 0x12d400c82530032 0x75c35880bc8033 0x72423086628147))))) (q (q (q (q (w 0xd7c62985728153 0x3864078028816f 0x18cc05b40a38146 0x3ee40a87ae816f) (w 0xe9c67d867b02b1 0x364c0b0878681ff 0x14b407f811502a2 0x3b437680eb01ce)) (q (w 0x376419781e281ff 0x28e56980a282a3 0x169c274882f1681 0x237c5b782311a72) (w 0x6431981d71142 0x8e465b41538106 0xb645c5872682c3 0x40fc52341898032))) (q (q (w 0x383c3c282070e26 0x23b4319882f1682 0x2ba0d3c01903ae 0x37447482d916ea) (w 0x237c2d38bdb1682 0x21e447381ed07a2 0x23b40d384e910c2 0x2cda0d3c01903ae)) (q (w 0x1d145ba871f01da 0x116c14d41bb8052 0x78e1f2829a8393 0x6ec103806308b6) (w 0x2ba0ddc1a70052 0xa45ba871f01da 0x109c43986e88427 0x7ec7e98d470c62)))) (q (q (q (w 0x116c076879500c6 0xa431988971662 0x84c455829b042b 0x69c0dd84e9144e) (w 0x3d5416286c88473 0x8e412ac0ed04a7 0x289c01488ab042a 0x69c10981bb09d2)) (q (w 0x1fd211cc0a30c4e 0x94c577845b0ad6 0x6ec11c835d104a 0x28c31381a70052) (w 0x23b461e8018834f 0x32dc02c41bb83ae 0x6ec27488e7046a 0x6441581d700e2))) (q (q (w 0xdac2a58bda8473 0x1f940dd84e910f2 0x357a129c0191056 0x8e4129425b9486) (w 0x2cac59842398c4e 0x1f92129c7e5112e 0x92c28d425584aa 0x94c12a829a84bb)) (q (w 0x28c0d382390c4e 0x8e61b387b8834f 0x6ee00c882b0375 0x169c5a082050329) (w 0xf4411a901111be 0x6ec274887911ce 0x6563be801903ae 0x6ee3a3825319ed)))))) (q (q (q (q (q (w 0x1cac07687af07ca 0x109c0da42538f3a 0x279436e8f1d11a2 0x103c3be86330f9e) (w 0x3e52137c79d0f5e 0x18cc1378ddd0aca 0x22ac0dd872b0efa 0x1f1c513856b0f92)) (q (w 0x1cac076825309d2 0x1f343d78761032a 0x65605181a70f3a 0x217c58b8f1b06b1) (w 0x23b461e80dd05b2 0x2c2c5ed81ab1c1e 0x620d3c01903ae 0xe6c56241bb89ea))) (q (q (w 0x12341d2861f0246 0x1d0400c8757110a 0x140c55342538e92 0xf3c721426f89be) (w 0x7fc319822d0466 0x9f66d58a6884f3 0x30bc0ff827904de 0x1c7c20780ed04a6)) (q (w 0x6ec29686330e8a 0x2884014845908aa 0xf3c4b9425388a6 0x299c15c826f9232) (w 0x114c1298207087e 0x114438f42538c66 0x188c12981e30e8a 0x1caa0f1c1a70052)))) (q (q (q (w 0xa40f1874707ca 0x78e0518195034e 0x1cea129c5751de1 0xa4394840f1162) (w 0x5840fa428b834e 0xa2444287bf074a 0x1de43d887010032 0x30943f9827882c3)) (q (w 0x2cac3af87b902c2 0x288414580ed04ce 0x69c014862708a6 0x54465b41618376) (w 0x474090801e82a3 0x187c54a8867094a 0x2cac38087b901da 0x69c01481610516))) (q (q (w 0x2cac395401f8376 0x78c00f87af02c3 0x28c0ca81a70052 0x159c560835c803f) (w 0x78e318835e8377 0x299c18888910c3d 0x18cc0f18dc103f6 0x2e405986f48513)) (q (w 0x3714621803f0622 0x2dc33a8f3d0106 0x15ac31888d106be 0x18cc5608d2b0512) (w 0x13a46538a271526 0xa400f81bb01da 0x640518195034e 0x7c0dd80ed1e36))))) (q (q (q (q (w 0x28c0ca81a70052 0x142422985fa816f 0xd640ddc5171582 0xa400f84e9016e) (w 0x2de0518195034e 0xd74145cb2b06b1 0x2dc0dd82998052 0x69c014801f09d2)) (q (w 0x109a00fc0a3032a 0x2c2c61e40b7824e 0x1dca0d3c019032b 0x37fc5a38083208e) (w 0x19f20ddc01f1096 0x3b4133859709be 0xae67358089081e 0x640dd904302a6))) (q (q (w 0x6bc05186270c46 0xb1600f843d1096 0x9445659035072d 0x99c33e42ed8dde) (w 0x103c07682ed2086 0x54c5138e6b0112 0xb1470e84e90ad6 0x6bc05186270032)) (q (w 0x7c21e884b1bfe 0x410c0d382b88113 0x189c31180190376 0x7c21e81af0146) (w 0x69e28b83c682a7 0x54c70e856b0fae 0x7c42580a30112 0x2eac3488c06803f)))) (q (q (q (w 0x9441fc8acb20de 0x62401440898106 0x30bc0e58e0e8147 0x17a4290872282a7) (w 0xc9c61781898e0a 0x6ee00c8741110e 0x221c19381890811 0x2dd42ed41898032)) (q (w 0x54a162c7450573 0x54e00c87411682 0x6444089b30e39 0xbb600c882b146e) (w 0x1de45a08a3709ed 0x22c40a943138032 0x54e0518313081e 0x1df45a08a371bb9))) (q (q (w 0x323c52d82ed02a6 0x18cc00c801f09ce 0xbb6595889682a7 0x954189cb6314bd) (w 0x103c1768ad3024a 0x2cc412a872885db 0x28c4f4821305da 0x7c2738a5b191e)) (q (w 0x3a3a109c1530c66 0x95620788b1024a 0x139c52d8c8f0146 0x154a176c633003e) (w 0x24009834f0086 0x2d040ce43258c66 0x323c52d832502a6 0x18cc00c801f09ce))))))) (q (q (q (q (q (q (w 0x64457d8c2482a7 0x221c1938af305da 0x296c19282130376 0x7c2738c8f0cb6) (w 0x3b6c0a986330032 0x139c52d8c8f0146 0x6ee0a98633003e 0x9406880db021d)) (q (w 0x1cfc1f98ae71826 0x81c2cc819d079e 0x323c05181530376 0x139c319801914b6) (w 0x7fc13e40db803e 0xf3c2b941538c66 0x2d040ce8a371882 0x18cc52d83250032))) (q (q (w 0x2b4c4f481cc8377 0x28c0dd82548427 0x139c52d80db02a6 0x36c1098633003e) (w 0x15b42104213803e 0x84c3af87b50f72 0x7c06d8ad313d2 0x18cc52d80a31db6)) (q (w 0x139c06d81530376 0x139c06d863f003e 0xf843e240db803e 0x3ac23341bb8f8e) (w 0x55c1d381f501ce 0x3c9c52f40218042 0x1ed4471874d024a 0x7c46741f585b2)))) (q (q (q (w 0x285a109c0db1ede 0x257c207895f1e8a 0x7d4109856f120a 0xb6406d8f6f003e) (w 0xa9c2fe87ae83eb 0x36c00f82d903ea 0x3743188b8c83eb 0x1c9c1028e83001a)) (q (w 0x1622051c6330146 0x3e5411782210792 0x1dd4051824503f6 0x81403140a38c66) (w 0x10c4e742558d06 0x3c442f480f3192a 0x18cc229845b04aa 0x11c00c872701de))) (q (q (w 0x28c489872701ba 0x22044298778808f 0x88408a8f951b8a 0x8bc1e485891cea) (w 0x11c12281fb11ea 0x3dbc31989130146 0x36c00f81f50376 0x1fb42b787f4808f)) (q (w 0x3ce2b787328147 0x29440facc9301da 0x84c014890512be 0x886023801f01b6) (w 0x37b212ac2451261 0x3c44144856f03c6 0x954229845b0146 0x257c0fa82a70442))))) (q (q (q (q (w 0xa400f821301b6 0x257c0fa8b37008e 0x11c0148213054e 0x27a431280db003e) (w 0x11e06d8f6f003e 0x37cc00f83e11eb9 0x1284005820c81b7 0x645d583f91e16)) (q (w 0x7d600f88d283c7 0x196c12881890111 0x6260418eaf0c66 0x3d7421e856d0ef6) (w 0x7c27381f50c32 0x36e02380db008e 0xa9c2b681890f91 0x1df43e2884b03ea))) (q (q (w 0x7c273804701b6 0x11e54a8094803f 0x1efc39d8b2b0ead 0x6262fe81ae81b7) (w 0x248c0fac0950da1 0x7a109c303205a 0x319c52f401f896a 0xa42078ad30e56)) (q (w 0xa437d801f007a 0x8866a0801f007a 0x88477789c50e89 0x9743ec82219a82) (w 0xf400c8533049e 0x12c33c427d803e 0x1cac38f8d930042 0x2b4c2e7840f0346)))) (q (q (q (w 0x1bec0ab80fa8043 0xb6c0d1802101da 0xa42078ad30b9e 0x1cac59780288043) (w 0x2c1a025c01f007a 0x2c8c0c28fe51eea 0x1c7c02586d119e6 0x12e00f803d0032)) (q (w 0x6147f28f75185d 0x2cac6008cf31646 0xa400c804b01da 0xf52025c01f007a) (w 0x2f946c08bbd0aa2 0x36ec7f284f10612 0x164c31f820716ee 0x55e00f80190c66))) (q (q (w 0x7c01e8eef1801 0x3f947ba8c248347 0x68c6798b23030a 0x7c00c81570096) (w 0x440b8404b84fa 0x2aec47e8b2302af 0x2e8400c815f1972 0x7c025817182be)) (q (w 0x30ac014404b896a 0xf401489171cfa 0x3504025808b1ede 0x68e00f80190a66) (w 0x22ac0d18ab910d1 0x12c274801f049e 0xf414c8d2a8347 0x3dbc01e80e1003e)))))) (q (q (q (q (q (w 0x3860d1801f0096 0x8f410a8f511689 0x85600f803d0052 0x1cec13ec0e90d25) (w 0xa6601e82898e6a 0x2cdc08a845306bd 0x85414c80ed0c3e 0x31b40c7803d0052)) (q (w 0x1a7210ac01f0032 0x63c10a87b90c8a 0x7c48b801918da 0x85658a801e831f) (w 0x644fe818f09e1 0x91c473418f803e 0x38410a818f039e 0x22c2748a270346))) (q (q (w 0x22c31b801f0096 0x12d4025801f0032 0xf429982208097 0x62070c019003e) (w 0x23f4070418f9f06 0x6400f8533031e 0x187c2fe8eee81c3 0x350400f803d0052)) (q (w 0x1cd42b68730831f 0x35040c786fb0347 0x12c00f803d0052 0x3fc05d40e181c2) (w 0x1c583840f14a2 0x37740068c2f0022 0x2c8c0c28cb9184a 0xa456980e119e6)))) (q (q (q (w 0x64025801f007a 0x5ec4e38334800f 0x2a440ce808b187e 0x245c1a18ab90372) (w 0xf40148533049e 0x6410a801f09ce 0x139c31f86248177 0x12c0b880070176)) (q (w 0xf401485cf15a6 0xaca003c4b5003e 0x7e00381d704e6 0x1cac38f80a70da1) (w 0x3b4777872d0dda 0x12e6a082d90c3e 0x2f6a053c00715a1 0xa1a05dcd4105c6))) (q (q (w 0xc041ef40e1800e 0x63e3a1871e81ff 0x12a0cec6e30dc9 0xb8c2c640bb8176) (w 0x10a10acd41000e 0x27ec20689ef01de 0x6ca021c0191b86 0x257445488eb04fe)) (q (w 0xf0412284e50102 0x1c31980430b06 0x1b942e386e88087 0x8866a080ff0dc2) (w 0x88214cc0ff0db9 0x1c1a110c53f0086 0x1bcc6ed87031322 0x13944548a0304fe))))) (q (q (q (q (w 0x6400383c1048a 0x2acc44442db85b2 0x1baa176c2d90e9a 0xa6407f86db084a) (w 0xe42c182db05da 0x18cc10a822100de 0x12c6a082d9000e 0x2ee00381430176)) (q (w 0x2ec02b86fb1f41 0x36da05dc2d91a82 0x309c5e987d51026 0x183c5858dad17b6) (w 0x7c16c87470eaa 0x3fe00c81d711da 0x22747e08b991321 0x3fc16c81e90b92))) (q (q (w 0x4340d9421581c2 0x9e40408b53010a 0x7c00386330b06 0x43600c81d711da) (w 0x27ec06e8c3d00d9 0x3fc10a810d1592 0x6407081d711da 0x160c2238b5280db)) (q (w 0xe41e68dad17b6 0x7c476806d00de 0x7e003863303ae 0x113a036c2c50e8d) (w 0x38616c8a511662 0x3841b5857f07a9 0xe841048e2500da 0x374272810b010a)))) (q (q (q (w 0x16344ec882b035a 0x1c31981bd1366 0x7a2036c83d0032 0x6c2070c01f107a) (w 0x3bc159890f0412 0x646e189fb0396 0x405c72188a881ff 0x18cc07781e99d12)) (q (w 0x20ec13c81d50032 0xad413f81e8842b 0x9e40ea80070c66 0x160c0eac2151076) (w 0x38446c883b01fe 0x7c03680430c66 0x5fc4444043800e 0x160c02b82d90e9a))) (q (q (w 0x1c06086330072 0x15c152885680db 0x1b600f804300da 0x22a4501827f152d) (w 0x7541e0824509ca 0x160c03680070032 0x10c03780390182 0x7e0038633003e)) (q (w 0x289c28c87930369 0x138c2dd8a5b0cb6 0x2a12021c0070c66 0x30bc0e7825d0496) (w 0x38615c874680db 0x3a3a07fc82d112d 0x49416c80ff0e2e 0xb640b082d9181e)))))))) (q (q (q (q (q (q (w 0x14d41e888ca81ff 0x25c40f688e682c3 0x138c0a98583039e 0x3820a9c0070c66) (w 0x1efa070c01f01fe 0x1d143de80ff8642 0x7c070875f0e52 0x1ce40d1867281c3)) (q (w 0x4fc036417f8e62 0x114c055406d814e 0x75616c8007111a 0xafc0e286510559) (w 0x1cc1558b53057a 0x54c107811f02b6 0x18cc03681d50b06 0x1d243a280070072))) (q (q (w 0xb6407685d70de2 0xab40e3849280db 0x160c10786510c9e 0x48c15e82bf03aa) (w 0x1d3408f861f0556 0x1bc42eb80ed00da 0x1d1438f873d0e92 0x1c01c82d90c66)) (q (w 0x29c09f858280db 0x29e00380390c66 0x60c041805b1169 0x14042818a850dbe) (w 0x11423581e50bce 0x29c0de888d0b72 0x1cea022c019000e 0x15ac3fb405b884a)))) (q (q (q (w 0x2cac02d411f8ffa 0x1f1c2eb860c8247 0x4fe39587c90f9e 0x1ee43df860d0f6d) (w 0x54c09f8123182a 0x298c16c80a7008a 0x7c070806d0c66 0x2e0a05dc0070176)) (q (w 0x32dc7ed41838df6 0x162411a818305ee 0x1394293855d06d2 0x11ac19381e50bce) (w 0x6444685b908e6 0xe43198a6305b2 0x28520c1c06d000e 0xf0c272828f07fe))) (q (q (w 0x298c12284c50f16 0x1e2a0e3c633000e 0xb6409f85850486 0x3bbc01180aa827f) (w 0x160c0e3813f0246 0x1b405d8ea90306 0x18cc00f80e10072 0x14200fc00705b2)) (q (w 0x352403d8ab717c6 0x42c1d082090ec6 0x3445a0801709ca 0x6f44d9858d13b2) (w 0x8e00380190c66 0x26c272834b07d9 0x3abc454823100a3 0x8c2c185d900d2))))) (q (q (q (q (w 0x18cc0198b6f021a 0x10f400383f102be 0x78a011c84b0106 0x105c6fe40438086) (w 0x350c52d88591602 0x138c2dd8a27144a 0x3440de80070c66 0x24843bd406d8032)) (q (w 0x8d4268407b8b92 0x226c18183311b92 0x1b470e807b0ec2 0xfc40af80431052) (w 0x212c04188f9087a 0x17248218e6b024a 0x8c04780ed16e2 0xfb2021c2d9003e))) (q (q (w 0x53c04d888b0722 0x31c0348973028a 0x8c40df81cf0d42 0x10c2ec8c83045e) (w 0x20c21e83f102be 0x7c01180191096 0x1b604481e28087 0x17240b988830179)) (q (w 0x188473c84fc80f7 0xc0c404856d0662 0x1ec3b0889b0f92 0x3b45b880070c66) (w 0x1b44148981011e 0x57c16c80230086 0x20c47c843d07e2 0x410c73581251096)))) (q (q (q (w 0x121c6314023803e 0x95c0a581870ec2 0x25cc45481811052 0x160c70e8c8300d2) (w 0x29c02281530bb2 0x10f41f8815f0c66 0x39ac092884b0106 0x8c01c801f2086)) (q (w 0x94429d4043800e 0x7942f383ed0a4e 0x22342dc847308d6 0x1c01c80190182) (w 0x22a402881dc808b 0x8c465a80691d5e 0x10c02285d90b06 0x10f404180230072))) (q (q (w 0x7c0af83f11096 0x7e00380190c66 0xf400c8cf30095 0xf40254023803e) (w 0x32e42c14043803e 0x8c0218b23030a 0x7c00c80070c66 0x24fa00fc01f02e2)) (q (w 0x3c02011c00703ae 0x12fc598889708b6 0x8c48b80438052 0x14600f83f1008b) (w 0xa52022c045003d 0x120c59840698106 0x1772036c4bf0052 0x16b40368b9908b6)))))) (q (q (q (w 0xe541d180790b4a 0x1604289884b07aa 0x320c0ec850f04a2 0x190408a8377010e) (w 0x138c0cc8e5f1cd2 0x9dc05b830f06a6 0xa442186331552 0x584028801f0046)) (q (w 0x2af4447406d800e 0x3dac2858dc51f26 0x14542c181fb0622 0xa4319816100da) (w 0x14400f80070046 0x32c46ad852a80db 0xddc04381d90a1e 0xc3c1ab8e690c82))) (q (q (w 0x1c15184f90372 0xc447b5864080f3 0x18cc1ab858303f6 0x1ee03c84f9000e) (w 0x25c3af82390e51 0x1a44258e5f0276 0xa8c03c807b039e 0xa4421805100da)) (q (w 0x14600f80070046 0x1c0dc81991551 0x2234229832880d3 0x144003814307e2) (w 0xdb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8486502173637977514081),(2,129207717257351),(3,1826931),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1728663),(12,1826968),(13,17780452833154253255857309269333590034),(14,4353679326864226770951),(15,15034212538),(16,67706708906933014682624032),(17,127008559816887),(19,619041052373286498892597911634),(20,1491030),(21,1117024664487215239),(22,837753100084658209),(23,1080966177365032992),(25,123157584338977),(26,614091105900306089425726095528),(28,136904164319346),(29,8486398574354611904646),(30,1581239),(32,129208052883629),(33,74961665777192931309617184),(34,74961924220797985191895072),(35,8301854574618981171214),(36,32040223802813787805122575),(37,1008908583327465504),(38,2474716445159191657735386458103848),(40,9150625515234129346657),(41,107213860454534),(43,1499259),(44,136354475245657),(45,55009703870691325908533280),(47,105565599793213),(49,136351992594552),(51,999913480244043915),(52,1004405533388808346),(53,61964384938171274156474513),(54,69823731228498138886275169),(55,16711606407),(56,15503646784),(59,131956496031856),(61,74962256293716511436374173),(62,1099004767009914994),(63,132502292406407),(64,128655344197767),(69,128657894416480),(70,1121520014421336178),(71,12214255649),(74,123707273224246),(76,17780452924772093471477383784403451910),(79,128657760141427),(80,1080987615492989040),(81,1117021365884354671),(82,450647957179637375412354629649),(83,136905372786911),(84,30829084315358019092299782),(86,819740901806628918),(87,67706708605176995234922518),(90,9224475543018765721714),(91,1126002723327811731),(94,8188248174),(105,7527172408662136397973),(107,66498779238556251163148428),(108,122060623421575),(109,837769594571251744),(114,851283145722757277),(116,4612194978517701885969),(120,1080966172666945568),(121,1053942375812751414),(122,12215058583),(123,98968060395688),(125,123157785346075),(126,55312968482862604757499930),(127,4464517425542262612000),(128,460568705203502892923161608217),(131,73752481730196617297141913),(136,126456052007022),(143,131957099823215),(150,544751652587908354480348020884),(151,123709286916290),(152,68010268680583500262817949),(154,131956831281242),(155,1013409982253522998),(156,6899861498672421486706),(158,1117016414861107254),(160,8154433764212744593544),(163,8855473044321735016470),(164,128655813328993),(168,20771662172869205277412538938439237654),(170,6899906537418346700947),(171,8264952087524081270817),(172,2147696654),(173,2147663886),(174,1745010702),(176,132506655121577),(182,20273181392038444674110410492941189152),(184,123160269168673),(186,67078330409070),(187,74962293200719308377424070),(188,292766414593564689),(189,128105185640590),(190,56219293800114758026215446),(191,9150666050926558527542),(192,8265006116423945207841),(196,63229301317665),(199,1008908583327465530),(200,116561924391106),(201,72542633546318766293049370),(202,1058472919045693593),(203,616562149795892952655014887568),(206,1080992563899260956),(208,9187564043223227007144),(209,1080990366620835894),(210,124257364795506),(211,136905372786833),(212,1004405533120503962),(213,136901748514982),(214,124804368777350),(215,704545),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(221,1053968771675218016),(224,9150666051479267770566),(225,107214464712872),(228,6715159831717341478944),(230,8855473085557649621050),(232,126456388042891),(233,105563317993505),(237,12550856839),(238,1035927981128999046),(247,107206343393294),(248,4612235507614068727858),(249,4612230989720387518496),(250,123707272380444),(251,15704440942),(252,32040223802813787805122570),(256,837753101896835104),(257,67404772622484425011150962),(261,75263934305749618281095282),(262,1053944578930204810),(265,4563992808779322216795183530860570),(267,16846266539),(270,16643940462),(271,9150422813657874776121),(277,105563585986593),(286,1117024659453141020),(297,2535603291982294453977865255354400),(298,1085493966584332461),(300,127005874872384),(301,74962256293718160636829811),(303,999918428516565134),(308,8892344075502973329561),(309,58033051563499017048899616),(310,136905372598441),(311,1126029114425712813),(313,100617462112370),(315,102816485367922),(317,136355213959288),(318,450653700241579525231272706080),(319,100617327632498),(320,102816350888050),(321,1121520016837673154),(322,819754100241612915),(323,132506654793842),(324,72542264440292259521806368),(325,72544182753051637906333728),(326,1013428676434591901),(327,132506990543021),(328,123708816752711),(333,819708464401399840),(336,12214788151),(337,1080993118688862322),(338,126456320417824),(339,1053968771675185248),(340,69820004526785198222139414),(342,531454995955236886),(343,1013429226861772953),(344,7084252352374509142076),(347,1013431974969450649),(354,9150593969137560010784),(361,2393609092689340831520927024373787),(362,75263934305749616066535569),(363,35737886392352),(364,1523798),(366,100612898152512),(367,123709823385745),(369,10133700634),(371,4612235507614672707613),(372,563016481593237611),(379,105565599039515),(386,1035949424625729650),(393,55010626234918809717096474),(394,128649974784033),(395,1080992568462721120),(396,75264672234064310091399282),(397,351612754590209276183279042586),(400,4612230989720387510304),(401,544971292731113504),(403,1121515617918664857),(406,1121520015294079133),(409,35738154893344),(411,35738154827808),(413,8892384585908179271825),(416,106114483224718),(418,67704199847982970735689750),(420,15772426354),(426,9224493557421100908658),(428,131957099716698),(430,1080992565644091446),(432,72846082666534655126831298),(434,8486398574354947539078),(435,302093943761077187263253110816),(436,132505379938498),(438,1053968769527701568),(440,119309226336310),(441,1040448075846967490),(442,136351656657006),(446,1035951069798907993),(447,121510599155912),(448,1085497268072366281),(449,136355146809454),(450,47830903504921),(451,544971293066715168),(452,8855446081008154804368),(454,8892123369431062618246),(456,8154420253963618295958),(457,74962256302719860588355732),(465,128656552321162),(467,4501442453181932240922),(469,109413621497911),(473,67706708789829527289675808),(475,1058470172212813938),(476,72846082666528056580374688),(477,122059078901775),(479,9150666053126252814400),(500,1013429227197317273),(502,116562259886225),(504,12886179873),(509,842266599142613106),(510,123157181997089),(512,1085496168627806416),(513,106665514074145),(514,72845455256526777952116878),(516,98967859069096),(518,132503433453707),(520,106114953126030),(521,12282200097),(522,9187564043225173344370),(523,117112149532786),(524,14228807795),(525,842273747646120104),(526,14161166451),(528,67078129041473),(530,4612122917624860860448),(532,1058467971981254798),(535,1121501871070216225),(536,869298644482130088),(538,9187491980132570366109),(542,123158390112289),(545,7969700589106730524817),(548,995358745675096123),(549,67078330368087),(551,531473140380385302),(552,517963990832963639),(555,563017031751745646),(559,72846488431799445993488416),(561,9150269670931055558678),(562,1049405241550602296),(567,1837523629186318408),(575,549489738181656650),(576,549489738181656602),(578,549489187821797402),(584,11812519951),(589,16846184635),(591,1121528814205984941),(593,15034196124),(595,9596829722),(597,436896998114123801),(598,436899195593687062),(599,517964540790104138),(600,9187564045425673248962),(601,1058472920991883378),(606,8302034738949739716753),(607,53332488683552),(608,53332488618016),(609,302093037066712476841127903264),(610,1035927981665894568),(611,102265050628110),(612,309521886154502435021900972058),(613,15772401778),(617,72543740508636459119542414),(622,842273747176325270),(625,129208120270962),(626,15705358563),(627,15436898419),(628,15705333875),(629,56221765771889980041535510),(631,837770147146129523),(633,98967590625448),(639,105563586428961),(645,846779545558401138),(648,554655172680708862907230461985),(650,8228090128972100378763),(657,15100502130),(658,128657893843040),(659,1080992019110232232),(660,1013431425616593053),(665,132504104444057),(667,122059750949009),(668,129205234262170),(672,596758131813971357847694876854),(674,129208053121163),(685,8892389096105144811662),(688,56826191963904516446953612),(689,136905372786881),(691,119309226369078),(692,131957301805228),(697,98967590600846),(699,105565599522880),(701,136904701403248),(705,1125998874433224818),(707,85766269313052),(714,75567051222393106338218098),(717,134705409581170),(718,55011437963718945912832032),(719,15100747921),(720,1126034062429536370),(722,1126034061355532402),(723,98967926169768),(724,11812520071),(725,1126024165750882418),(728,1126024162059640946),(730,1049465169229775018),(732,136905640812658),(735,136355885252723),(736,134704402956403),(737,136355885293748),(739,67078330392679),(741,50029926785038),(746,1035930181091385402),(751,71032915320488666857955383),(753,8670811987840976789619),(762,9224407989576258773170),(766,63229301317719),(767,64878904459323),(768,1117021363536134254),(771,16846250098),(774,68727396507755),(776,517949695235383321),(777,563017031416119356),(779,563017030879117372),(780,9664471073),(781,1035933477075992609),(782,63229301448791),(783,2147696662),(784,30238314774542),(786,1080992568865407094),(789,67077591982135),(790,129205167079578),(791,14899765390),(796,1080966174814715969),(797,4612203968122623287322),(798,974903),(799,131957167767739),(800,7158183480144126066802),(803,69822624243666292723646496),(806,1035949973643051142),(810,53332421091342),(811,1012665177679282912195445588002),(812,7718420535),(815,1035911484024561697),(818,75264524556531677361733805),(819,75263934305752916883120273),(823,136904701649097),(827,4464630012234143309846),(828,50031738748942),(831,72846082666528056580243601),(834,1085496168627699915),(836,1053922586415644778),(837,8633913996644156047532),(843,74960485185565614680776737),(845,1116998270905679905),(848,98967590600871),(871,544971292731129894),(875,8892172917275649982630),(879,1080969475833340048),(883,9187473962985214705779),(889,837749804301860922),(891,7084207329024163233825),(893,47832447057946),(894,123709823844512),(897,80273610948698),(899,1008886590141939808),(900,436899195996561422),(901,1121520564311597170),(902,8855279414832968810608),(903,999913479908810891),(906,309521886523473348041890078779),(907,563003285842886688),(909,48384350666807),(910,98967590600828),(919,132503232209073),(923,132506923147430),(933,9187564045425069105346),(937,549502383840256055),(940,122059750727819),(946,3651259630811455218102576257654844),(950,64878568759355),(960,1013431426153185422),(961,5050914260865287486389604594221078),(965,1058472368484516013),(966,15101091952),(967,134705946517685),(968,8671010165468115255410),(975,544971293066526745),(976,869298644482064545),(977,7919788142),(980,16845856882),(989,14899699826),(992,1013430875458117785),(997,7158178972145177116786),(1000,75263934305757315601023136),(1002,98967925956747),(1003,1080987068757049377),(1005,8486502164842085818465),(1006,53332220182560),(1008,1080944184515412080),(1011,1053968764628787306),(1012,72544220011378091702403211),(1013,12214263831),(1017,752166012648308758),(1020,837755298436800544),(1023,292766965087731744),(1024,544983388365709337),(1027,72543814318143399229784206),(1029,9187537018878160076914),(1032,132502292406414),(1035,1085489568873054241),(1036,1017928977057505394),(1037,126456320278555),(1038,35736275566606),(1039,72542412189929220567335027),(1040,1117019159613300846),(1041,4353949563185317470246),(1042,8855491097756397395991),(1044,123158188228641),(1045,12282175623),(1049,1126024166220931186),(1050,4612208499212188868637),(1051,15704998011),(1053,131957100691567),(1055,517963990832963654),(1056,4243165518152532975642),(1058,16644489335),(1059,136354878374007),(1060,128650780237934),(1061,123158188392481),(1062,4612231017210057252889),(1063,1013431975237787790),(1066,128655343665262),(1069,55010737023469092134674464),(1070,12483215470),(1071,1121528813870047413),(1074,1085491218274975904),(1075,819718360006320198),(1076,16174817440),(1077,74961665660066904733777952),(1079,103915459928096),(1080,563009333156601885),(1081,50029926785046),(1082,9150449853955188408377),(1083,9187518998982226886837),(1085,1523835),(1086,531472590289027127),(1087,707150362641645626),(1088,80273610948732),(1089,1080990367291924544),(1094,136903694655602),(1095,819735405792378934),(1099,1117015865104736310),(1100,63229301415995),(1101,9150593972441799458873),(1102,136354475204704),(1103,1053968764964388982),(1104,132506654793873),(1105,136354877882478),(1106,563016481593065532),(1107,136351925067834),(1108,11812577419),(1109,132506655146153),(1110,531472588476923942),(1111,1035930177064779808),(1112,563003285842837563),(1113,129205167063206),(1114,1053944578527314058),(1115,1085491220154237070),(1116,136354878406766),(1117,16174817468),(1118,1121530463406276722),(1119,2048225),(1121,4501523518525920698394),(1122,16175079619),(1124,37783101309056312618262587),(1126,126457260597382),(1129,15435980910),(1130,752166014795833394),(1131,103916131229862),(1132,131956831969391),(1133,123158389719073),(1134,122058072875147),(1135,127005875323022),(1136,648584874647511056),(1138,1053968768856645742),(1141,9224489053819258683506),(1142,15503745190),(1144,123708145262699),(1146,12550799499),(1147,129207784546477),(1148,1008911882130513953),(1149,8191309242911738175630),(1152,64878568890427),(1153,837755296960430113),(1154,1053968769125048378),(1155,1053921484755968033),(1156,9187514493733734596722),(1157,67078129066087),(1158,56523960509000859153277068),(1159,873796745410429074),(1160,102816619372691),(1163,15033663581),(1165,8892330557006704672910),(1166,1008911880116977752),(1168,67078129066091),(1169,517946946456313882),(1170,1035949974046195912),(1171,941318849084186656),(1172,4612231017210728341529),(1173,1035949974046179467),(1175,119303521927200),(1180,4543735174600477716932271952494728),(1181,1053968767111782428),(1182,846779546565165170),(1185,68723436568605),(1189,517962341498273814),(1190,132506654687401),(1191,138003944398963),(1194,1116992773347090489),(1197,1085473625552003228),(1198,137455598067826),(1199,128658296397914),(1202,71032730672954526699438214),(1207,123709554950289),(1209,12684992654),(1210,11409891470),(1212,132506252443864),(1213,1067421839351775292),(1214,136904701190259),(1216,1035951072483262497),(1221,37783396492986990186684471),(1224,3579082731498989117472),(1225,132506252296390),(1228,74962034905765480810938520),(1231,1013431975439237276),(1236,126458401448087),(1240,1121511768487010418),(1241,100617461899411),(1242,63229100089403),(1245,74962293200719307437859016),(1246,9261387053816064991401),(1249,1121528813870252208),(1252,106115489833113),(1256,8855274904082622922784),(1257,32437740740630),(1259,71335294362927738843119793),(1262,68727396483131),(1263,1121525515335049330),(1264,72846414743959526622904496),(1266,68725584314397),(1268,15436013683),(1270,1085494518957400233),(1271,132503433461929),(1278,106115422724249),(1279,563014832191553595),(1283,83568924221463),(1284,128658296397910),(1287,123708011675801),(1288,8486502187386436911298),(1289,1053964371884097674),(1294,9039467613148895076444),(1296,136904701575337),(1299,15503999111),(1303,837769589873180694),(1306,85767947034641),(1307,102266863689843),(1309,136354877857907),(1310,136904701337783),(1311,4462635249165255837419295248351370),(1312,12483256435),(1314,58337533795941580274901050),(1317,35737819283481),(1318,563003285842821152),(1320,50031738748950),(1323,136351656632435),(1324,436899747295928352),(1325,137454725906571),(1327,4501442453732627988506),(1334,6899906541816393212058),(1335,409875398537773085),(1336,137455329632370),(1337,4464643538426859544626),(1338,1053964372555694278),(1339,1085496167956553870),(1344,4501523517975896342587),(1347,309521584070648515997811302488),(1352,136905372278899),(1353,136904701657289),(1354,47832447057934),(1355,8634112134683976319087),(1356,1116958682648125499),(1357,1103481976277581939),(1359,684600475513389088),(1360,4612231017210325770269),(1361,873795096142897298),(1362,12281339927),(1363,616564265231199967617458257975),(1364,1017936123883069554),(1365,292766415130460189),(1366,1058473471284396146),(1369,1080990366889271354),(1370,136904768397426),(1373,123157450194977),(1376,136905372786904),(1377,73752703113646798684782706),(1379,436899197540114461),(1385,1007731),(1387,1818747),(1388,127008761258150),(1389,75564763627946491797192819),(1390,136904768389235),(1391,75566719221522278862897286),(1392,1053964371884335246),(1393,15772401851),(1394,1058452027854921882),(1397,1080990369439408224),(1399,1117024664016519257),(1401,136905372664009),(1402,47832514355238),(1403,36876480542149558088843290),(1404,102816619503730),(1405,136903694917813),(1409,71031550081317865295757426),(1412,67077927714871),(1414,100065759412247),(1418,12953542829),(1422,614090803558139176332473483398),(1423,1035949974650224842),(1424,114905475416096),(1425,106114483200153),(1428,136354476007629),(1429,409875398806396960),(1432,1117015858930720855),(1435,4243188036150737166358),(1436,8892384612297599189131),(1441,8597218688320146620550),(1444,136904030486741),(1445,1121528813870399686),(1447,66497856869814173953056908),(1448,129205167005838),(1450,136904768463029),(1451,9187564044875917443243),(1454,1116994970424639603),(1455,111611974123661),(1460,106115020095645),(1461,35738154885145),(1462,1121528814071316649),(1463,100616656527502),(1464,1117015865776078881),(1466,1117015865373171770),(1467,1126006572424061101),(1468,9187564044872695849074),(1471,127005539123223),(1476,129207516110993),(1478,1126002723327918234),(1480,819740898450972726),(1482,122059348295819),(1485,8744810655310883152070),(1496,132506990682288),(1498,132502762373262),(1500,14564352146),(1501,70730646949631097253601377),(1504,127005405561001),(1517,15503646870),(1522,9224218816400468443279),(1524,70730646949638243274047622),(1531,1121528813870399654),(1534,128657693171850),(1535,128108541304966),(1536,102265050628118),(1538,136905372827849),(1542,48384350765111),(1543,58035154366220429804658720),(1550,1053965470590263392),(1554,98967590600794),(1555,15503646896),(1559,837768498281513018),(1560,56826413423925238221193362),(1563,864790096045736000),(1564,517961789863297079),(1566,8671010152822321913990),(1567,1085496168627437740),(1569,1004405533187612826),(1570,1040432129505370247),(1573,37783433386475137605541914),(1579,4243142982560129671193),(1582,7489927596308643373082),(1586,9187577554024525258919),(1590,106115422920864),(1591,126452159619183),(1594,131956831387759),(1595,14832705692),(1600,8892375581457703600294),(1601,15503589511),(1603,9261310487122358526118),(1616,36876591447815424607707186),(1619,136904701657257),(1621,15101149329),(1622,621516630368206037592755945606),(1627,562985691509030944),(1628,12953395360),(1631,136905372786883),(1632,10201784459),(1634,1117024664419237999),(1635,1053965468308422745),(1636,1121528813870252205),(1645,1053964372085424266),(1648,8486150854382591680561),(1652,900812294585450633),(1654,914293952449568855),(1655,999899733798363233),(1657,106115020071065),(1659,517963990832963606),(1661,4501523517975896342554),(1666,11812544647),(1671,8892384600202501554342),(1674,7084391982655930638369),(1678,107212853870625),(1682,1040455772763635855),(1684,124806650757288),(1685,1080992565912526906),(1689,549708246824753608893965942810),(1692,9150666051479267508390),(1696,12483526683),(1701,78619443724310),(1707,85772310077578),(1711,9150666051479267631272),(1715,1053928084376207393),(1716,128658296504431),(1719,9187564043226314047631),(1722,106115489947815),(1725,105562780680225),(1737,102266795638811),(1738,4464630029828476837910),(1739,102258272632858),(1740,936859786657513607),(1745,8264961052936457420826),(1750,15503646898),(1754,127006546411689),(1755,544988887064903712),(1760,1053941280395296874),(1762,1126003273486409875),(1764,549472143847800858),(1766,128102769434758),(1767,1080969473349779489),(1770,129207516053643),(1771,10200997911),(1772,517946396499173398),(1774,1008905284121591904),(1778,102264782405655),(1779,12215058455),(1782,1035926881885814886),(1783,8265006136216093720636),(1790,554661217604986372478236524689),(1791,123158188490785),(1794,123709823656081),(1795,78621188775968),(1797,132506722246832),(1801,9150666051479267491982),(1803,127008761004201),(1806,1053965470992777249),(1812,12282364039),(1813,4612231017210392879163),(1815,136905574064281),(1818,562985691509096480),(1839,1917051),(1842,6973711533059362496566),(1845,123158187950113),(1849,9150287688078343987232),(1851,1080993118622040203),(1856,977344347165614135),(1857,11409891467),(1860,8855473063568490938479),(1863,819723307741085722),(1866,11342585991),(1867,123158188458017),(1868,136904701427881),(1874,1121528813870031027),(1876,15436529783),(1879,129204227285134),(1880,102815948218510),(1882,7084369465204395212832),(1887,977390528264626263),(1902,8264573738418822373408),(1903,7083941572660381016096),(1907,1007675),(1909,864726316786909198),(1911,12214550551),(1922,4612231007314721300512),(1924,12483518599),(1931,873798942822842502),(1934,8264983604474263158880),(1938,4612235521361185693788),(1940,136349106495504),(1950,1080962878159519856),(1952,72846488431801645016768544),(1954,128649974784093),(1958,9187564044322738634842),(1959,864776896872423488),(1968,864793391291850816),(1971,126456051982451),(1972,837755299107913761),(1973,15503540359),(1975,15704481907),(1980,126456051982426),(1984,1053944579600900150),(1985,132504104411281),(2000,102266796204086),(2012,83572548124705),(2013,1117019164310954048),(2017,136355548946544),(2022,869298643206905946),(2025,873801143523885190),(2029,12483264539),(2040,1080990362393010288),(2045,1085496168560328873),(2046,1085496168560468137),(2047,1035951071812313184),(2048,106114483224733),(2051,1008912432020783137),(2056,1040455771018895529),(2062,837753100084912186),(2065,4612231017210728382493),(2068,1008908577555087382),(2070,4612231017210325721117),(2072,85772108693537),(2073,9187564044875917402320),(2081,1008911882129981473),(2082,1022419930287661190),(2092,15503646743),(2108,9187564032779745771693),(2109,7674638256168789745799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577935 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c621886f05e5 0x1c1f886330bca 0x80c281892f03f6 0x7ec7b583f106a6) (w 0x1c01c86330b06 0x7c028806d122e 0x18cc2d883fa80f3 0xfc49c4089800e)) (q (w 0x160c0fd808901f2 0x6400380390c66 0x20c758403f803e 0x3dac03c8a93007e) (w 0x18cc036858303f6 0x14401c801f147a 0x2ee4446403f800e 0x1c31989b1016e))) (q (q (w 0x29c42468a1c80db 0x1c3443f88810d12 0xa8c72f8f6b0c82 0x7ec28a82d1014e) (w 0x160c1888dc50a16 0x18cc00f803f00da 0xfe00380510072 0x5c09584dd03a1)) (q (w 0x1e3c31685a5017e 0x6f4554827709ca 0x14600386330372 0x69449e826f09c9) (w 0x1e60fd80070c66 0x6a410c8dc50255 0x7ec03c81d1098a 0x14400386330b06)))) (q (q (q (w 0x25e0038af88113 0x81c5a8831f17c9 0x6dc028863309ca 0x18040d8409b8112) (w 0xa0447540a7952e 0x92c68280a70157 0xedc04b81d10c66 0xe246cc40bb800e)) (q (w 0x2ca441984750746 0x5c2d080b50226 0x3a5401b819b1272 0xedc31981b1010e) (w 0x5e00c8007003e 0x12e42058c0d02fd 0xa0443580430b56 0x20ec30080171cbe))) (q (q (w 0x74404d83b70176 0x14404480970052 0x7c003863307e2 0x22400f4017807e) (w 0x1c00b8039006f 0xc3c2fa4017807e 0x1c3198aa904ee 0x1bec1448eee8113)) (q (w 0x45428882430c3e 0x37140148255098a 0x7ec18880790a16 0x22431985150b06) (w 0x6400f803f002e 0x411458140b5800e 0xd4c2728b51010e 0x92c41d83828177))))) (q (q (q (q (w 0xedc01c80a71a0a 0x2d404b81d10176 0x1c00f803f002e 0x25c0e880bb0156) (w 0x1c31980b50072 0x7c01f80170112 0x18cc09c8582802f 0x100c537403f800e)) (q (w 0x1ebc3be879d0dba 0x5c00f80230e56 0x944425861e814f 0x190408a807b1906) (w 0x1df4187806900da 0x1c011872b01da 0x29c00b879d003e 0x3c740fd8f6a80d3))) (q (q (w 0x7c034803f1bba 0xc5a034c0a7002e 0x175c03481610546 0x1e7400f80230e56) (w 0x2f2011c007002e 0xedc2928069854e 0x1c00f809b00db 0x1e7401187c50ba6)) (q (w 0xff437d407b802e 0x7ec03c84c50e56 0x1e7401f8ddd022a 0x1b201fc01f0112) (w 0xfc04b81d10176 0x8c3e285d300f6 0x5c3ce801f000e 0x2b0c2dc8044802f)))) (q (q (q (w 0x5c0b8801f000e 0x160c01c80428047 0x2c5401e86330046 0x5c48b8171000e) (w 0x1c2594023803e 0x10e4fe8018807f 0x10c01f80230115 0x43a011c01f002e)) (q (w 0x2c40f3807d0b86 0x18b44598d57017e 0x6c43e588eb09ca 0xe4123895d1a0a) (w 0x8c0e8803700a2 0x10c01e80070c66 0x1e00c801f002e 0x5e399860d0e69))) (q (q (w 0x2f2003c4b5000d 0x18ac0d7401984d6 0x8e29180bc803f 0x1c26540378bae) (w 0xfe22581ae8073 0x1d52021c8f916e2 0x18ec401404582ea 0x1af2028c76f0e72)) (q (w 0x1de4115816b04d2 0x2942036c0070ebe 0x4940284079a0b2 0x1ee07682d880a3) (w 0x1af203ec1251b2d 0x1ca2044c7bd0f3e 0x1b4735409781fe 0x26e5ba871680db)))))) (q (q (q (q (q (w 0x34ca053c45b1b45 0x1cc49380ab800e 0x29c228872b0cf2 0x1d1a053c40f024a) (w 0x37946ca409b8136 0x1b4c04d82b70d6a 0x1d0416c840f13ca 0x2c63ab80070eaa)) (q (w 0x84c74740b580f2 0xb646078125014e 0x2b4c05a80b100a2 0x117a053c28700a3) (w 0xd2404d40b1875e 0x264c0588a74816b 0x1ad2058c00707ea 0xdac60082691002))) (q (q (w 0x3b405a809b0162 0x1d543ab871f10ea 0x29c16c80510e7a 0x2cac39c409b800e) (w 0x2d6212872a8163 0x49474780b10642 0x14bc30b40b1981e 0x1b4424a82e7017a)) (q (w 0x2cac1818733012a 0x2c4607887b01b6 0x26c053884505b2 0x18ba028c0510072) (w 0x1c02887411c0e 0x3d042d7897a80a3 0x3d0204dc30300ae 0x29e2d7830312f6)))) (q (q (q (w 0x249c3a2809b0f79 0x26e16c87bd0f5e 0x26c053c3f5014d 0x1efc3a280570f7a) (w 0x25c028875f050e 0x1443a2875f0f7a 0x144450881680a3 0x262c4144097800e)) (q (w 0x26e0d7904316e2 0x167c26c84490d69 0x6bc0af816b0136 0x23c40b83f900da) (w 0x26e0038051012e 0xe541eb807302b9 0x2b4c04d82f719f6 0x3b440b83f900da))) (q (q (w 0x1440d78097011e 0x101419d406d800e 0x57c01c808304a2 0x1b404b83f107f2) (w 0x1460038051102e 0x2dd42618195043d 0x1d043a380451a56 0x1b63aa85c50ea2)) (q (w 0x20c274854711bd 0x87a04bccab04b6 0x8fc16b8741187a 0x34ac00280970d2a) (w 0x1443a8806d008a 0x253c31a404595a6 0x112036c08311be 0x13bc381404580f2))))) (q (q (q (q (w 0x207a04dc087010a 0x26c46f823103fe 0xd6412d806d03ae 0x1c0288045043a) (w 0x114028802e808b 0x21d42618746805f 0x11427c802080db 0x1b65ba806c8137)) (q (w 0xb62058c23f05ad 0x1ee43d7872906ce 0x2b4c028809b0f7a 0x103c43e409b808a) (w 0xf641b582d90177 0x2c434a83f70106 0xbc52b871f10ea 0x2c600380450136))) (q (q (w 0x1a4c11f81790da1 0x49416c86fb026e 0x30662e82d8817f 0x49433c807307ae) (w 0x2c405f83f7000e 0x26c0228ad3005e 0xb0c7778dd8805f 0xbc3a287bd0e52)) (q (w 0x30f470e402f808a 0x3a5c62281890ad6 0x5cc3e4884b087a 0x23c44d8c38808b) (w 0x1448218e6b008a 0x1160178173035e 0x26e6e7859f0d8d 0x25c47682b703a5)))) (q (q (q (w 0x114028841303ae 0x1ad204bc007005e 0x1c3a08695097a 0x23c34b8dd88163) (w 0xfdc04180aa817f 0x161c0588125017e 0x103c04b808f01da 0x5940b781af15a6)) (q (w 0x25e022802f02d6 0x25c6bd859f0d79 0xbe017816b008a 0x964022c07d0e41) (w 0x17f204bc73d0ebe 0x1d7c04b81af05ba 0x2c601780510ed6 0x2c4047898b0ee1))) (q (q (w 0x1cf43b78097035e 0xb62017c02f0ebe 0x1ec15440978b92 0x2fe01780388163) (w 0x25c3ca8a990c8d 0x25e0288fc3114e 0x15c06dcd2b0179 0xbc028803900f2)) (q (w 0xd6405e40e1812e 0x25c02b802f0072 0x211404bc05101c2 0x1d44058806c81c3) (w 0x1443aa871f10ea 0xbc1a480e1012e 0x14403e873480db 0x1ce2058c06d012e))))))) (q (q (q (q (q (q (w 0x1b404b80f980fa 0x2b1c22186d081ff 0xdc452880dd0b3a 0x226c44788970eda) (w 0xd2407082c312aa 0x3fc058806d012e 0x181c2718a5b144e 0x225c26140ff805e)) (q (w 0x18146cb810b8e56 0x1b405880ff024a 0x38404b802f0692 0x38402880da80db) (w 0xb62058c06d106e 0x25c02887c90326 0x6a06dc0b1024a 0xf8c073846f0cae))) (q (q (w 0x36dc52883a70912 0x1cb437687331322 0xb0c44d82c9059a 0x2cac08540ff824a) (w 0x36c07c82d901fe 0x1b441b80e1012e 0x21c3f040db8162 0xc04073801a81ff)) (q (w 0x25439986d114a2 0xb24166872d0dda 0x1b4200dc1250586 0x6c03e80951556) (w 0x2c406d80f905b2 0xd9a00dc09700da 0x1ec3d782d90552 0x1ef416187b90692)))) (q (q (q (w 0x20dc1ac842080db 0x38400d872900da 0x6e0178051012e 0x1d7c39e804500e2) (w 0x235c2b0401b8036 0x1f5402e80651982 0x8c445a88df17b6 0x211442a404583ae)) (q (w 0x2b64069839280bb 0x1b63c884e3155a 0x3872022c0830089 0x1f2444e80979242) (w 0x15c00d817300a2 0x167c34d40b1817e 0x5bc0d785c91e52 0x1ab2069c01b0162))) (q (q (w 0x1140b786a50c1a 0x2fc058809b01a6 0x5ac1f8815f00a2 0x71403640b18036) (w 0x1884039842915ea 0x3ec44d800701da 0xd2474b843d1096 0xbc1f8815f00a2)) (q (w 0x6bc058808f02e6 0x25c3e4402f8036 0x1b641b884502e6 0x17204bc16b0135) (w 0x1b1202ec0b1005e 0x1742b589070b3e 0x2c4017806d012e 0xbe00d805102d6))))) (q (q (q (q (w 0x2fc3b4856b007d 0xbc2bb876f0ed6 0x18d200dc0510036 0xe1c39d402f800e) (w 0x18445a403f914a 0x13bc78b405191be 0x15ac3fd405d83ae 0xd7430e40618fea)) (q (w 0xb7c0e9406d8e66 0x25e003815f056e 0x1fd204dc9050179 0x2c651d80a31202) (w 0x2eea05fc01b1041 0x3cc39840d3800e 0x38651d81cc81b7 0x3ce51d8b5d0179))) (q (q (w 0xc6a07cc0070a6d 0x49433c80730606 0x1d544018a410f7a 0x43624386168217) (w 0x121c1f582fb147d 0x1b3437587ff01a2 0x2b1c2b98a5f0156 0x8d4125840f070a)) (q (w 0xb6402c807f0e6e 0xc7848e29010e 0x1efc520800119de 0x122001c0071fb6) (w 0x19e43678af703be 0x248c17f82fd04ce 0x1f8c001873b0646 0x290400d87bf1fb6)))) (q (q (q (w 0xe162810b0a5a 0xb64782882b0111 0x12600383030002 0xc024871510b5) (w 0xb140858a410036 0x1c25383da8007 0x31c1b28a81072a 0x8d4714870701de)) (q (w 0x1afc16c8545196e 0x1cac7158917059e 0x6c3d780fb0c76 0xc3a387cd0f9e) (w 0x1f3c71a80071482 0x382001c0030e8e 0x242c3fe40499482 0x1665208a3b0fde))) (q (q (w 0x2f203fccc501e5 0x28ec38a8089826a 0x12402c801b00fe 0x1260018a410036) (w 0x1f243e7856d08ad 0xc02487cd0f8a 0xe520801b1476 0x2904024ca3b0135)) (q (w 0x290451d889e80b3 0x16203fc01b0006 0x6c001809b8162 0x2c619080da8157) (w 0x1fc05580d3017a 0xc02c8a411476 0x26d43e240598036 0xc02c87c70e8e)))))) (q (q (q (q (q (w 0x80416c40038036 0x166003879904d2 0x4cc06282e3021d 0xabc4bc8487022e) (w 0x382c2c48dcd0aba 0x1b342cf8337046a 0x1bac1fa8799059e 0x1cec19980050eae)) (q (w 0x17c37581171246 0xc401875700b2 0x16600d8a3b113e 0x6c02c8c75017d) (w 0x17cc05f405995a6 0x2a944a1405f80b2 0x121203fc6e913a6 0x184c0fc858f009e))) (q (q (w 0x8dc2f9804d1b92 0x16240c585550d56 0x49465b823510ca 0xb1c165807f0f7a) (w 0xc0c3ca87df0a5a 0x1b2c308873907ea 0xc3aa80591c6a 0xabc0868978809b)) (q (w 0x8d42c485550aba 0x167c37486ab02f2 0xc0c1fa804d04d2 0x1642f987950eaa) (w 0x382a026c0070006 0x87c16b823508ca 0x2a843a2404f8b5e 0x1c3a082690da6)))) (q (q (q (w 0xc00d8a3b009e 0x29a027c059009a 0x164027807f8be6 0x9a2026c04d0006) (w 0x26a027c007118a 0x12204dc04d0036 0x13404d807f0be6 0x12602c80030036)) (q (w 0x1d543fd8cc513fd 0x17cc070404d9476 0x32dc2cf8ce080ff 0x3a24050856d0d86) (w 0xb3c0d180051cee 0x1c41d804d0586 0x13403f805f03e6 0x6c00180590092))) (q (q (w 0xc7b080bc8007 0x1dc2024c01b1476 0x3c1416c404d8006 0xc3b7804d0ebe) (w 0x1cc06088b6809b 0x1d8417b8f6102b2 0x12400d8883009a 0xc3af80070006)) (q (w 0x2b5a024c0390007 0x26ec45b404d800e 0x1c1fa8a77000e 0x17e00d88b880b3) (w 0x6c48280030995 0x35a203fc00700be 0x6c001805f0072 0xa9c06980b08137))))) (q (q (q (q (w 0x17c00d80490146 0x16204dc07f0136 0x26c024895f1c0e 0x1fe00d805f00fe) (w 0x6c03f84cb1075 0xe003800300be 0x15dc024836d0179 0xe00d80031f76)) (q (w 0x27483d803b01f1 0x2bac12883f90106 0x186c2cf865e8077 0x1b1c1fb867e8093) (w 0x1c3c6815f03a6 0x26e2cf8dce80ff 0x212c01d80430005 0x5cc0af801b1d2e))) (q (q (w 0x6c451403b8006 0x1fc027809a8087 0x21ec02180490ada 0x5ac00d83f10076) (w 0x1f6c3b0403b8006 0x94440883b9013a 0x220c40b83f90106 0xec3ad876f00be)) (q (w 0x1c00d800302be 0xee55a81a08007 0x10e3a28a4d0ead 0x12608a812d1a81) (w 0x13e7578b6f0ae5 0x2f202fc2170b11 0x2bcc0c8407f9ece 0x2762b38ac08137)))) (q (q (q (w 0x2860f0819f0151 0x2a643d862b05b1 0xab2055c1491839 0x99c6ec811d0142) (w 0xeec3ee40a18ba2 0x2c61d5800702b6 0xb642e785ff0e3d 0x3e8205fc659007a)) (q (w 0xf41ba40c1807a 0x16c38f40c18182 0x82a02dc03d0e52 0x16c39540c5800e) (w 0x2fc16c8de7018a 0x16e060803d0e4a 0x16e02d803d145d 0x3b401e845b0161))) (q (q (w 0x1eba062c05b0183 0x29443de80c50046 0x3b401e8845017e 0xb62011c05b05b2) (w 0x8c3aa805b0182 0x30401b87468183 0x16c05f82d90046 0xde0c283408047)) (q (w 0x30ba060c6bd184a 0x304092901d006e 0x114c22e888d1442 0x18bc19680fb0162) (w 0x56c30f80731a82 0x2fc01e82d901da 0x8e003802300b6 0x28201bc1c51045)))))))) (q (q (q (q (q (q (q (w 0x2a5400e86fb0242 0xf444b829a803b 0x3b400e405b896e 0x189c16c805b04ce) (w 0x1d5a00ec02309f2 0x1d145ba8751150e 0x12dc011801d0eaa 0x16c265828a8143)) (q (w 0x1c050802305b2 0x16c2658d2a80b7 0x16e00380230142 0x1ca46c9840f0625) (w 0x5f2050c2d9007a 0x284076801d16ea 0x12dc011862305b2 0x1af449487be803b))) (q (q (w 0x2d439d40a18f7a 0xb6425b803d0e52 0x4947e6833c8163 0x3fec0768c010df6) (w 0x16c00e84cb049e 0x7616c80b1000e 0x14cc35a84eb0201 0x1d1438f818f01da)) (q (w 0xf416c801d0eaa 0x350200ec05b096e 0x40b439d405b8a66 0x1cac394813d0da2) (w 0x2c601e871f0e72 0x1f61ac807d1a55 0x1b6c15b86770d79 0x1c3bc80ed13a6)))) (q (q (q (w 0x2d659587bd0f5e 0x2fe00e80b105b2 0x30600382b71801 0x30435a884d0ead) (w 0x1d543a382d901da 0x7405880bf0e82 0x1cac1a4835c8163 0x2fc76e82d8817f)) (q (w 0xf4011801d0162 0x3041a4828a8183 0xf400e80bf05b2 0x1d1a05fc0230162) (w 0x8c05f8d2b0692 0x264a05fc0b1003a 0x343c2c485051736 0x132c04583f51c16))) (q (q (w 0x7405880bf049e 0x6341a1401d800e 0x27e003809e8163 0x1cec24688c305b1) (w 0x188c39587291b26 0x2a7a05fc03d0046 0x250c1f386db19e6 0x1ee43df869d184a)) (q (w 0x40a40768a5104ce 0x3b43c1824d0482 0x8c4be80bf05b2 0x33cc61740bf803a) (w 0x2bc80e8c011646 0xf438f82d901da 0x744be80bf0e8e 0x16b47178de6817f))))) (q (q (q (q (w 0x1cec368883514a2 0x30601e8729026e 0x1de419689d30db5 0xb6406080ed1656) (w 0x1fe2060c01d017e 0x3043a0871f065a 0x7401e80bf05b2 0x34aa05fc01d0ac6)) (q (w 0x132c01e835d0516 0xb640038023017e 0x23a00ec01d0ac6 0x33da011c01d003e) (w 0x2aec0ab40bf95de 0xd0c123824d0482 0x93420440c182be 0x40046798cb902ae))) (q (q (w 0x30400e40c582be 0x38141fb8780818f 0x58c11e40d18106 0x1de47dc869d056e) (w 0x32e40e140d3800e 0x1c80082b719e6 0x23c74081ae81c3 0x3cc22486fc81e7)) (q (w 0x3e601e81af02be 0x58c35a82b70da5 0x1c3a0869502d2 0x40407c80d28203) (w 0x74063815f01a2 0x4943bc832c81a7 0xcb451a410b9a82 0x1bf2086c7790d3a)))) (q (q (q (w 0x34c08680f30dce 0xf40af80c701a2 0x12ec67b40d3803a 0x2912079c1af1082) (w 0x1ad43698cb919e6 0x4360af816902c6 0x34c00e815f10d1 0xee4203869481a7)) (q (w 0x1f1a086c24f021a 0x180c0554117862a 0x476229896e8157 0xfa40a08ce90721) (w 0x1f040398781025e 0x35044cf8d1d0c42 0x23c07680e11972 0x31c068803d035e))) (q (q (w 0x386003801d02be 0x18840398b690821 0x3ee481881250162 0x6bc04780ed01c2) (w 0x57c06380d1007a 0x20dc01140b1803a 0xd240588d2b007a 0x1d0408680c701a6)) (q (w 0x740af80c70162 0x3d9c2ff401d800e 0x2c601e81108047 0x2ae055801d1076) (w 0x132c00e803d0045 0x4d4011c0070156 0x68a063c01d024a 0x8c063803d1b2e)))))) (q (q (q (q (q (w 0x740584023803a 0x2c657580b0818f 0x4d409280f30995 0x3b400e80ab018e) (w 0xf4011808f035e 0x3b9c00e80b1000e 0xf402d8b0c8047 0x25cc59c820c80b7)) (q (w 0x56c039822f1176 0x49402d801d049e 0x364a02dcd970046 0x14cc02540ab807a) (w 0x2ac30f803d1bce 0x246a025c02300b6 0x16e00383f90106 0x2845488fcd1175))) (q (q (w 0x8c0928d410a66 0x365c003804b0996 0x16a2055c0ab0143 0xa5c087838d004a) (w 0x14cc127895b063a 0x3746f38f831176 0x8c2b3861f007a 0x74050804b0082)) (q (w 0x12c26580ab007a 0x9607d8023800e 0x8c01e8d970e55 0x1d52011c0c1004a) (w 0x17540e640258b8e 0x106011803d003a 0x37c35a8533098d 0x8c020803d0e3e)))) (q (q (q (w 0x246c1ee83b28097 0x1ad4299804b00e6 0x93c3a3871f01be 0x1c011803d0082) (w 0x246c1ee80428097 0x93c025815b00e6 0x1040118747007a 0x3140164041800e)) (q (w 0x8c3a380411ed2 0x1c7a011c00715ae 0x92016c03d00f6 0x8c0168c01065a) (w 0x2b5c00e874d0e82 0x2f2012c0070ea2 0xf47b3807b0346 0x12dc05a402d803a))) (q (q (w 0x42c30f40418046 0x9401182d90082 0xf40168a2f005a 0x9643d80070996) (w 0x1c1fa803d0a81 0x9600e80250046 0x1d14080811d19ed 0x4d2016c1af02be)) (q (w 0x740168b0901f2 0x23c0d780ed0046 0x57c434803d004a 0x13400384cb004a) (w 0x246c11485b4804b 0xf41278d0f1c16 0x8c1fa8025003a 0x9442a4023800e))))) (q (q (q (q (w 0x10624a8f24805b 0x20ec01e8ea90059 0x760118025003a 0x1352011c00709b5) (w 0x1c1e94025800e 0x10e00383d8805b 0xf6a025c00709b1 0x1c1eb407b800e)) (q (w 0x2ae003870e8143 0x97a058c0070f75 0x1c50840b5800e 0x31e0038924818b) (w 0x2c7a069c0071255 0x1c5c440df800e 0x3ce003813081c3 0xd8207cc00715c5))) (q (q (w 0x1c53b4101800e 0x4360038cda8217 0x1932088c0071685 0x1c403411d800e) (w 0x48e00389988243 0x2095c00713ad 0x1c0bb4001800e 0x4c60038b94825b)) (q (w 0x1512099c0071ced 0x1c3ac4137800e 0x4ee0038a128273 0x199a09ec00704d1) (w 0x1c46e413f800e 0x50e003862e8283 0xb520a2c00709a5 0x1c3a54149800e)))) (q (q (q (w 0x36600380d88297 0xd2033c00700cd 0x1c5f44035800e 0x54e0038ae0829f) (w 0x1f420abc0070771 0x1c6ea415d800e 0x5a600382b682c3 0x23ea0b5c007109d)) (q (w 0x52c0ae4007800e 0x6b458e417187ea 0x24007805282eb 0x27747b3803880a7) (w 0x226438f41778e76 0x29620bcc1a30e62 0x74001417f88a6 0x12e3c0804a8307))) (q (q (w 0x2a20c2c2c118ad 0x123412941879566 0x220c181863d0112 0x2bac0788c6f003a) (w 0x2260c3887b0152 0x3c60d785fd1cd5 0x3c457581731105 0x51a044c089003a)) (q (w 0x21ec14f87530fd6 0x52434a40f1830e 0x57c3a0890302de 0x52621a8096828f) (w 0x524201416f82be 0x22400e865911b2 0x226078815f0306 0x3c600e81470e79))))))) (q (q (q (q (q (q (w 0xfc2044c0890071 0x4ac2c4414782de 0x4ae2ae83eb073a 0x13041ee8ced018d) (w 0x2bc246845315e6 0x1d5c01480ed0e8a 0x60c044829f0e8e 0x17b42de8f4c8293)) (q (w 0xd6c35e83270bd2 0x5ce122878a82df 0x1de4193816f0135 0x26e3088b2b0d7a) (w 0x4ac0148edf02e6 0x60c044829f003a 0x38c05741498292 0xa7c01486b5203a))) (q (q (w 0x52401c40af8e8e 0x16e128805a81c7 0x22407181499096 0x642071c01d053e) (w 0xa0c4bc8af31692 0x22407188c50256 0x57c0b840898306 0x6c04440e3918a)) (q (w 0x74821401b803a 0x17b4229886682df 0x3a6475f8a2082e3 0x61e65087be82e7) (w 0xa7c3d88eef02a1 0xa429685df02a3 0x174476f8187053e 0x137c133829f0052)))) (q (q (q (w 0x5cc43b8c2e830f 0x103c25586b5064e 0x1d043a387450052 0x5ce044801b053e) (w 0x5843f485070a9d 0x5861048e830742 0xd4c1a780530a9d 0x6261938afa80a7)) (q (w 0x61459586bd184a 0x6c00e8edf030b 0x24720c5c56900a6 0x624008418d907e) (w 0x6440c581811d2e 0x150c6538a271526 0xa7c00d802900a6 0x2242b4802f02c2))) (q (q (w 0x17a20b0c173003a 0x6140c8418b864e 0x61c76f8ca71526 0xa7c014856900a6) (w 0x5cc00e801b10f6 0x6242b941738112 0x20c00383271442 0x5840b9884b1d2e)) (q (w 0x14c00d8089003a 0x27443a340078ad2 0x2cac0a887be80a7 0xa7c00e80291dbe) (w 0x58643d81518a5a 0x212c00380e100a6 0x1e003801d01c2 0x13e414f80210e89))))) (q (q (q (q (w 0xc9c56040538112 0x1c65f814b015e 0x3b7a057c0890036 0x32fc0a5801d0136) (w 0x224003801b0052 0x69c42580af053e 0x6c0038089003a 0x21ec0a88052800f)) (q (w 0x26e2af849e80a7 0x212c1fe8083045d 0x14c003801d03fe 0x1ad411f8a4a800f) (w 0x300409f81690d2a 0x1cf43a0866f01da 0x6c0038029003a 0x5843a8829f0112))) (q (q (w 0xd3c65586f680a7 0x51c004800f0026 0x1c029801d0013 0x32fc25840538036) (w 0x1c00d808900a6 0x6e20b8354800f 0x14e45e83191015 0x6c2ca88f70321)) (q (w 0x277c5138a5b15be 0x6e2718a930c0e 0x1f1a003c0070071 0x1da2044c56b06ce) (w 0xa057c76b0ad6 0x38600e816f01e2 0x3c608b856b0fad 0x3c409fc0090005)))) (q (q (q (w 0x1c42a40f1803a 0xa7c150800700fa 0x52e478878880fb 0x1c41b801f00f9) (w 0x7e003807d01e2 0x35a441b81f112bd 0x2414133801d06da 0x131203ec0070152)) (q (w 0x55a02fc26d00be 0x1c22078c40704a2 0x84411d81f900ea 0x4941328dc9196e) (w 0x1f4c352895f03e2 0x24146b48303106e 0xa7c02d801d06da 0x1d600f80070152))) (q (q (w 0x257c40d848d0991 0xc0c41b80750ade 0x2a41b689051ad2 0x199203ac01d000e) (w 0x4960128245060a 0x1b1404684711b82 0x4946f6415184da 0x15bc361808d08e2)) (q (w 0x7c45b5826302a2 0x52c1fa826d12be 0xc0c41b8075054e 0x2a41b689051ad2) (w 0x60c00f801d000e 0x52c0a3407580fa 0x16c03a8619054e 0xa7c00e80a90306)))))) (q (q (q (q (q (w 0x13fa03ac01f000e 0x14c4553407d827a 0x114c246840f095e 0x1d1c076817d0e8a) (w 0x2a441b874f0eae 0x145c003829f0052 0x49600f80750306 0xde274803717ed)) (q (w 0x270c34282270141 0xdc092413d8a2e 0x60c01480a90c4e 0xa7c003801f00ea) (w 0x3324136803a806f 0x15ec01b84150a2e 0x1d400f85710306 0x189c6eb844e806f))) (q (q (w 0x11c422980290152 0x264c1b59033004a 0xdc1fa85170d0a 0x60c03a801f053e) (w 0x7240144007800e 0x7e003872b0e72 0x18e201bc00702f1 0xee03980830cf2)) (q (w 0xad40ff827109e5 0x12b411a80dd045e 0x3a2433c8073196e 0x2acc4418c75026a) (w 0x1bc00e82a510ba 0xdc0c18133146e 0x1f3c07d80fc80eb 0xdc03a87470ec2)))) (q (q (q (w 0x33ea01bc87b003a 0x217203ac40f05a6 0x185a054c0371076 0x155c43d87b5091a) (w 0x1d9c3a687ef0606 0x3fc42e687c5003a 0xe401b80a90fce 0x2a6454868a806f)) (q (w 0xdc07dc83b115d 0x3a400a403790f6 0x3fc38188810e0e 0x1ca200ac0850106) (w 0x1c01b84f90042 0x237c104805c8043 0x172074c1d711da 0x3a6074805d810a))) (q (q (w 0x840eb88ed00de 0x44a010c183006e 0x354048809308d6 0x33042d3881f07da) (w 0x22d411881fd0272 0x23b451b8bdb11be 0x8404f409183ae 0x1cec46487288043)) (q (w 0x1cd4395801b0e66 0x74390871f0e4a 0x840c18037000e 0x414024861e8127) (w 0x4842cd85eb0206 0x3dc3ea817b194e 0x7f46608dad04e6 0x8c445a805101ba))))) (q (q (q (q (w 0x6c00e8bdb11be 0xdc04981d711da 0x36b2024c1830042 0x1bc024801504fe) (w 0xdc04981830042 0x20c4d9804e802b 0xcc4258e970302 0x23c00e8021826e)) (q (w 0x39aa01bc007002a 0x138408e839500ea 0xcc42589810106 0x1260d785cf00ae) (w 0x22a4117814f0275 0x124385857307fa 0x1394425808316de 0xdc41d81170306))) (q (q (w 0x23c019816f003a 0x3a5a01bc007002a 0x75c4768033187a 0x212c0228dfe8067) (w 0x1c047803302be 0x5401b8033803a 0x1c7c0d18176802b 0x4442f64037800e)) (q (w 0x4741ce85490506 0x5401780050286 0x1b4a01bc0370306 0x56c2e58de502d2) (w 0x3baa022c7410e8a 0x114039801d0076 0x4fc00a803700e6 0x3de201bc015003a)))) (q (q (q (w 0x1cec00b855710e2 0x1cd439980950da2 0x1c00a80370e3e 0x4ec08688cc802f) (w 0xdc02b80fa8077 0x19e43794017802e 0x4fc00b40378e06 0x312a00bc015003a)) (q (w 0x17c4394873b0236 0x1c7c16c802f0072 0x1c00a80950da2 0x155c24a8616808b) (w 0x3e04399873b0e52 0x2543688301008a 0x74390871f0e6a 0x281a022c015000e))) (q (q (w 0x6a027c15b0cf2 0x54002818301d2 0x5c02281d711da 0x23b402e8090800b) (w 0x114002808103ae 0x1d5a00dc0170306 0x7469587450032 0x11c451085728033)) (q (w 0x22d466081fd011a 0x1460eb8bdb11be 0x1c0c13f8b7f1039 0x1cc042807100f2) (w 0xb6400d801900a2 0x5c02b80150306 0x1602280050102 0x1400a801d027d))))))))) (q (q (q (q (q (q (q (w 0x1ca420788b0800b 0x1cac38f873b05b2 0x31200ac039000e 0x1ca463b82e7072a) (w 0x9439d887b0e3e 0x1c9414183f50da2 0x1400e80030256 0xe0038015012a)) (q (w 0x138c4ef8a9300a5 0x1c3928005013a 0x29c00f40038006 0xbc01c85f10e76) (w 0x1c8400280030e72 0xe003871f003a 0x1a4c39d8d930149 0x74390800500b6))) (q (q (w 0xc00387330e3e 0x26cc80e84be8007 0x1bc2ad81370de6 0x1d142468741146e) (w 0x560018757000a 0xa3c80e89b3185d 0x1234017853d097e 0x31200bc7570e8a)) (q (w 0x2c8400b80df15e6 0x123400a80850de6 0x1d043a387450eae 0x140c18a3700de) (w 0x10dc0c840158006 0x44460285e70bda 0x50c08e85490a7a 0x5e017812b00de)))) (q (q (q (w 0x17046e680cb021d 0x17a44d980ef15ba 0x19e4381804f064e 0x4ac0f782d900de) (w 0x5c042808300e6 0x5400280030306 0x3cc0cb8190802b 0xa0c0ae8af312f2)) (q (w 0x20c00a83f5118a 0x740c1812b002e 0x5604f8003000a 0x103400682450151) (w 0x105c484400d800a 0x41e41368010802f 0x4c13f801706d2 0xdc009c03916f2))) (q (q (w 0x2de4006803b00e6 0x540c1806f0072 0x13a200ac003000a 0x5e5fb81a10136) (w 0x140c1885f146e 0xa1c001801503ae 0xe0028003002a 0x12200ac0e30041)) (q (w 0x244c08e1d0ade 0x1400e801501c2 0x1c001808f0306 0x75c42f8016802b) (w 0x140c18a37002a 0x560038003011e 0x2401980130301 0x1bc01c8b79001a))))) (q (q (q (q (w 0xc04780150306 0xe003801d000a 0x160e083ef0085 0xfb4021806706e5) (w 0x1a140504007801e 0x3e41d88e4801b 0xa009c2750005 0xc3c00140158612)) (q (w 0x663058002802f 0xa00dc2070005 0xbbc001401d8252 0x861868002803f) (w 0xa012c1270005 0xbe4001403385ea 0xe61788002806f 0xa022c7a90005))) (q (q (w 0x7ec001404985ca 0x1461028002809f 0xa029c30b0005 0xb84001405785d6) (w 0x19e188800280bb 0xa038c9110005 0x2064001407591ea 0x206058800280f3)) (q (w 0xa046cae50005 0x3204001409181f2 0x26e61880028127 0xa04ecc870005) (w 0x106c001409f962a 0x29e5368002814b 0xa054c9fd0005 0x3ac400140b18862)))) (q (q (q (w 0x32e78e8002818b 0xa06ac9650005 0x14e400140e19a2a 0x3a6316800281c7) (w 0xa077c9bd0005 0x39400140f382aa 0x3e6732800281cb 0xa07dcb770005)) (q (w 0x1b5c00140fd8356 0x40e56d800281ff 0xa082c7a10005 0x18fc001410d83a2) (w 0x44e0ed8002821f 0xa08bc27b0005 0x2e34001411b98da 0x18e0318002824b))) (q (q (w 0xa093cfd30005 0x2dc001412984aa 0x4ae24d8002816f 0xa099c5e30005) (w 0x25d42b94003921a 0x4de0e580fc826b 0xa9a060c0c11095 0x1e8a09cc0a30002)) (q (w 0x4ea09fc83b108e 0xc604385a90062 0x2b4c273810f0c49 0x51e04081439ece) (w 0x30fa03fcad300fd 0x7da0a7c1290b6a 0x28220a8c8470122 0x257a051c0a308b6)))))) (q (q (q (q (q (w 0x5446b480a30e2e 0x2c445d40a38122 0x4ea058c24f16da 0xba0a8c36b00e6) (w 0x103c504405f80be 0x894050839508fe 0x24ea0aac95f091a 0x1cc14e865501ca)) (q (w 0xda411885bd019e 0x17c54b81dd0026 0x4a45b680310812 0x1cba018c95f021a) (w 0x45401c814d0526 0xe8c5af861f075a 0x148401480c701da 0xbec18385ed1276))) (q (q (w 0x13041ee8155066e 0x4342298031046a 0x36c0408e5f00b6 0x123409480b106da) (w 0x35a438b895f1ad2 0x28c040807f12be 0x1a2018c091028e 0x24472f80311ffe)) (q (w 0x57c434884a8063 0xc60a3805b0062 0x6c089800100c5 0x9c207879c8003) (w 0x35406587cf122e 0x64018811314b6 0x43d784e70036 0x7da000c0810062)))) (q (q (q (w 0xc400081130272 0x116c0b640019476 0x7401281b4804f 0x6000808080b7) (w 0x50401c811116a9 0x15cc01d80a500a2 0x1bc09b8083018a 0x1a604180c480bf)) (q (w 0x1fe048883b11a5 0xf601e805f1095 0x1a842de818b198d 0x8cc5da8369097e) (w 0x42c02880d3073e 0x1bc09b803b023a 0x2447a2803d00fe 0x3f202fc0310002))) (q (q (w 0x29c6e040a38452 0x46449d80a301e6 0x2142408689022a 0x2f43d2840f00be) (w 0x2b4c09b87b71e8a 0xc4000809100de 0x2ac0388f1680bf 0x114c1be83dd15e6)) (q (w 0x15bc24687170982 0x17c3d1895f1ad2 0x24401e807f00de 0x6ec4f480310002) (w 0x382a000c0810122 0x494087872f0b6a 0x139c00c801b01d2 0x3e000800f0063))))) (q (q (q (q (w 0xf60148de708c5 0x8a41128bff0125 0xfd402c812d010e 0x13c0008031001e) (w 0x1a1406f897880bf 0x92c1fa80350802 0x17c007806f829e 0x7d2007c0010062)) (q (w 0x56454a8eef0232 0x202018c02902b6 0x7c017400f801e 0x1cd2007c00f003f) (w 0x1ce4399873b05d2 0x244037813e80bf 0x8b2007c00f0002 0x48a037c1eb03ce))) (q (q (w 0x25c1468169099e 0x22fc000407182be 0x74a007c00f008a 0x1f60af80f100fa) (w 0x13c08d8cb909e5 0x31c06c83a2810f 0xfd45798979195a 0xc40a8871a8127)) (q (w 0x159c229810d0052 0x3c08688bf0126 0x20404881430002 0x10ec29385ee8063) (w 0xfd409783ef1972 0x57c37e80230012 0x8e000800f0062 0xa0c6f382911295)))) (q (q (q (w 0x3c011845308e2 0xc40d7815f0002 0x1fc040400f8102 0x2ffc112858a8047) (w 0x3c08980510076 0xc600083f5025a 0x25e411389a90575 0x914052840100b2)) (q (w 0xc44f780350b16 0x41fa800f025a 0x278411380fc8063 0x44c01d809308da) (w 0xd60078001005e 0xd4042810b0155 0x401183f50062 0x1242000c091001e))) (q (q (w 0x13cc54a81cf048e 0x3e027801500be 0x8e0748a5703ed 0xc62748d751c25) (w 0x3c01882250679 0x225a007c0e90052 0xa44338b310176 0x22405f403194ae)) (q (w 0x1844128359015e 0x397c007802306ba 0x401a007c0e90052 0x59c11e80211392) (w 0x54a01ac0e90116 0x212c041803106d6 0x3a4000800f006a 0x8f40b486c4801f))))))) (q (q (q (q (q (q (w 0x103c08f89e51b2a 0x18441283590ad6 0x1dc07480290046 0x1c4201400f801e) (w 0x3c01581268047 0x204074800109d2 0x5402986a0801f 0xd61c380628063)) (q (w 0xee03380170d41 0xd401d81650479 0x17c69c8031077e 0x4ac02282fb1c2e) (w 0x3a400780370072 0x4240e9400f8002 0x3c02b802e8063 0x2340928d28806b))) (q (q (w 0x4201bc019021e 0x36d4092810301f6 0x2cdc1ac40458002 0x3dbc22d80bd104a) (w 0x141b5803c80a7 0x214029808b141e 0x3c02e8a5702ea 0xa403180450056)) (q (w 0x46da803709d2 0x27c0084005806a 0x46da80050026 0x1ca2002c00f006a) (w 0xae390873b1542 0x1f2439580890179 0x22b401440378ec2 0xac368403d94ae)))) (q (q (q (w 0x14c01b803d012a 0xa470b8d39038a 0x3c131800100c6 0x13a40028a57006a) (w 0xac2015c0911ede 0x34a4099823d02ca 0x38c087812505f6 0x34e201bc019022e)) (q (w 0x401b84e911aa 0x295c01a800f04c6 0xac04781af000a 0x2cc05c8030806f) (w 0x2f0403782850492 0xac0af80370372 0xd40078001000a 0x41419e40058102))) (q (q (w 0x3ff4007c869049e 0xae00d80050002 0x1dc43b08f4f1149 0x1caa01ac3870063) (w 0x1ce439d86d12046 0x245c01f8030806f 0x13cc05b80371ce6 0xa417d804f1156)) (q (w 0xcc45f801b09d2 0x451381270056 0xc6002801b09d2 0x6c118850502a5) (w 0xcc1148d248067 0x13c00d8c3f0b12 0x12bc598891c807b 0x11e201fc029122e))))) (q (q (q (q (w 0xfc0258101020e 0xd8c1d685bf169e 0x2841ca83a30762 0x894111809d0b02) (w 0x85c0248381007a 0x13cc01580510062 0x289c093804f1156 0x4002801b09d2)) (q (w 0x13cc51381270026 0x13c00280011156 0x522015c01b09d2 0xc60af886900fa) (w 0xda015c0050056 0x157c5d88dff006a 0xbec07b872f0266 0x3a40718125008a))) (q (q (w 0x144a68019022e 0x21a201ac02b0002 0x352c61b4037820a 0xec00b80ed0466) (w 0x1d7a01dc0f900ce 0x3b41c386d510e6 0xec031803d815a 0xe417d80370052)) (q (w 0xac0008005129a 0x144a6800e806f 0x1caa007c02b0002 0x1cb43948027804e) (w 0xa47b78a950dda 0x3dc5da8073008e 0x18c0148001129a 0x1bb40138028807f)))) (q (q (q (w 0x1ca404a80278e5a 0x4c48781c5115a 0x98c7b78a57007e 0x2e4201fc0630052) (w 0x295c01e8eb514e6 0xa41318063007e 0xac0028037001e 0x2040028031006a)) (q (w 0xa437d806c800b 0xae0028115001f 0x1bec39c80270e51 0x7c00240278052) (w 0xae048802a8063 0x4012801d02e9 0x9e7b78026803b 0x8cc02185050019))) (q (q (w 0x45401383f5094e 0x4018802b000a 0x104356400d8122 0x1a744708d670d4e) (w 0x59c045816301a2 0x3dbc0af801d047a 0x47b580630122 0x76002800d0062)) (q (w 0xfc407080230195 0x47b58091003a 0x760068031000a 0x2a8a011c07d1095) (w 0x8c6ff8251004a 0x57c00e886900fa 0x2040188005001a 0x357c8088c26800b)))))) (q (q (q (q (q (w 0x76095802e801b 0x360008005001a 0x13a44f680a51b59 0x14006801b009e) (w 0x3fc6d640238002 0x1400681d70046 0xa2002c0810002 0xcc09d836b02e2)) (q (w 0x6c000800500a2 0x30c2de8418801b 0x324011c013053a 0x1cc0ad80dd1bce) (w 0x13cc0178049001a 0x400d84e9194e 0x360938005009e 0x2a40c8806b0dbd))) (q (q (w 0x8c14e80f50b7a 0x8e02480cd0026 0x672012c5cf1091 0x941ae835914de) (w 0x49c0178023004b 0x2b640278ca709e6 0xa400d84e90446 0x36000800d000a)) (q (w 0x6c2748a270001 0x37f42de829c8047 0x37fc42580cd002e 0x57c00980050012) (w 0x340af8087004f 0x329c2798023024e 0x4002801b09d2 0xea006c01f009e)))) (q (q (q (w 0x2140d9401b8042 0x1d94612401f92e6 0x7c79e8dc10e3a 0x6404d82fb0036) (w 0x40c09580291c2e 0x35a00fc001001a 0x4c405a805506fe 0x2a6c2f385e90a0a)) (q (w 0x2a4c70b801b0072 0x21411981030256 0x17a428281448043 0x93401c8a9b0bce) (w 0x56119811b002a 0xa5c6f7817f0881 0x114c1a2402385f6 0x8c01c82930882))) (q (q (w 0x173c25189171d6a 0x8e6f385bd0052 0x8c0b5828318c9 0x1c1b185bd0316) (w 0x8cc010801504c2 0x6f40da8075010a 0x385c014841d003e 0x400281030256)) (q (w 0x20941564007801a 0x8b40e280bd06ba 0x1cec13e872a802b 0x56c0768eef0e6a) (w 0x5345fe812100e6 0x173c56980150436 0x6c01c826300d2 0xa404884e91c2e))))) (q (q (q (q (w 0x86c3f9822c802b 0x2542948de7029a 0x98c059801502d2 0x2a4c008801b0072) (w 0x173c04884e91c2e 0x3400080050052 0xa2005c0070016 0x2c0488011804a)) (q (w 0xe400b80108017 0x2c09280130032 0x3a003c00d000e 0x1e00381150122) (w 0x2e03480830269 0x40c43e084710dcd 0x2c0608009065a 0x3dac003815f000a))) (q (q (w 0xa005c001001a 0x60474b884b00ca 0x46c01380090806 0x1c005800502be) (w 0xe000800d1ed6 0x46c001805b085d 0x3dac003815f0016 0x2040008005001a)) (q (w 0x9146b78bb48007 0x13a45ab80ef0342 0x4048802f0102 0xfd40c68028800f) (w 0x3a9401c805b027a 0x2d540588ac108a6 0x2d5c1b581d9000e 0xbc2748b4b013a)))) (q (q (q (w 0xc04085170122 0x3f2001c001000a 0x4002800303ae 0x2001c3510003) (w 0xd3c0004005869a 0x2637c8000800f 0x1c92005c77f0001 0x42eb85cf00f2)) (q (w 0x2001c01d0006 0x1403d400d8eea 0x14016400f800e 0x1e240004005800e) (w 0x1cc00740078122 0x3e041800e8023 0x262002c3dd0009 0x1de407580e7088a))) (q (q (w 0x1f74260815b08b2 0x243ba88db0efa 0x44000800b000e 0x2002c00f000a) (w 0x600280910296 0x2f2001c0030019 0x1804d0002 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h79 h87 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577935 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4166 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,Z2054,(R u63 Z3138 63)⟩,⟨(R u103 Z333 103),Z1280,(R Z2299 u173 173),Z3756⟩,⟨(R Z590 u140 140),Z1503,Z2623,(R Z3997 u109 109)⟩,⟨Z797,(R u98 Z1826 98),Z2904,Z4090⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R u34 Z2119 34),(R u63 Z3237 63)⟩,⟨Z406,Z1344,(R (R Z2376 u109 109) u126 126),Z3911⟩,⟨(R u15 Z632 15),(R u63 Z1557 63),Z2690,Z4035⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1894 103),(R Z2959 u123 123),(R Z4117 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),(R u87 Z1210 87),Z2166,(R u63 Z3270 63)⟩,⟨(R u65 Z452 65),Z1400,(R Z2459 u176 176),Z3933⟩,⟨Z716,(R (R Z1656 u95 95) u128 128),Z2736,Z4052⟩,⟨(R u82 Z914 82),(R u103 Z1986 103),(R Z3016 u126 126),Z4133⟩⟩,⟨⟨(R u65 Z239 65),Z1234,Z2232,Z3496⟩,⟨(R u15 Z519 15),Z1480,Z2499,Z3955⟩,⟨(R u15 Z778 15),(R u98 Z1737 98),Z2789,Z4070⟩,⟨(R u18 Z972 18),Z2026,(R Z3094 u188 188),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u87 Z1065 87),Z2063,(R u127 Z3163 127)⟩,⟨Z382,Z1288,Z2330,Z3854⟩,⟨(R Z612 u92 92),Z1527,(R (R Z2641 u119 119) u123 123),Z4004⟩,⟨Z817,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z4094⟩⟩,⟨⟨(R u65 Z126 65),(R u87 Z1167 87),(R u34 Z2131 34),(R u63 Z3243 63)⟩,⟨(R u1 Z423 1),(R Z1364 u155 155),(R u63 Z2385 63),Z3915⟩,⟨Z652,(R u63 (R u15 Z1569 15) 63),Z2697,(R Z4040 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2963,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),(R u87 Z1214 87),Z2186,(R u63 Z3274 63)⟩,⟨Z488,Z1407,Z2465,Z3937⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),Z2746,Z4057⟩,⟨(R Z940 u23 23),(R u103 Z1993 103),(R u63 Z3024 63),Z4137⟩⟩,⟨⟨Z287,Z1256,Z2262,Z3560⟩,⟨(R u15 Z529 15),Z1490,Z2539,Z3959⟩,⟨(R u15 Z782 15),(R u98 (R Z1745 u66 66) 98),(R Z2805 u126 126),Z4074⟩,⟨(R u82 Z1000 82),(R u103 Z2039 103),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),Z2077,(R Z3198 u190 190)⟩,⟨Z398,(R u82 Z1319 82),Z2335,Z3899⟩,⟨(R Z616 u92 92),Z1534,(R (R Z2646 u119 119) u123 123),Z4009⟩,⟨Z821,(R u98 Z1840 98),(R Z2933 u185 185),Z4098⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2151 98),(R (R u63 Z3247 63) u191 191)⟩,⟨(R u65 Z437 65),(R (R Z1388 u92 92) u95 95),(R u63 (R u15 Z2398 15) 63),Z3921⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1628 u160 160),Z2712,Z4044⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),Z2969,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u87 Z1218 87),(R Z2196 u171 171),Z3324⟩,⟨Z497,Z1447,Z2474,Z3944⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1694 65) 98),(R Z2750 u119 119),Z4061⟩,⟨Z951,(R u103 Z2002 103),(R u63 Z3031 63),Z4142⟩⟩,⟨⟨(R Z299 u66 66),Z1264,Z2268,Z3639⟩,⟨Z546,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨(R u15 Z786 15),(R Z1769 u39 39),Z2859,(R Z4078 u126 126)⟩,⟨(R Z1021 u92 92),(R u103 Z2043 103),Z3124,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1113 82),(R (R Z2111 u107 107) u109 109),(R u63 Z3232 63)⟩,⟨Z402,(R u82 Z1332 82),Z2343,Z3905⟩,⟨(R u15 Z622 15),(R Z1549 u126 126),Z2679,Z4013⟩,⟨(R Z825 u79 79),Z1872,Z2945,(R Z4102 u126 126)⟩⟩,⟨⟨Z184,Z1197,(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨(R u65 Z446 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2446,Z3927⟩,⟨Z711,Z1646,(R Z2726 u181 181),Z4048⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2995,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2228,Z3385⟩,⟨(R Z509 u66 66),(R Z1471 u157 157),(R Z2485 u128 128),(R Z3950 u107 107)⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z1731 98),Z2761,Z4065⟩,⟨(R u87 Z962 87),(R (R u103 Z2009 103) u119 119),Z3071,Z4146⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1271,(R Z2273 u107 107),Z3661⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1499 u95 95),Z2594,Z3990⟩,⟨Z791,(R Z1796 u107 107),Z2871,(R Z4084 u109 109)⟩,⟨(R Z1046 u23 23),(R u103 Z2047 103),(R u63 Z3128 63),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4167 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,Z2055,(R u63 Z3139 63)⟩,⟨(R u103 (R u87 Z336 87) 103),Z1282,(R Z2300 u173 173),Z3823⟩,⟨Z595,Z1504,Z2624,(R Z3998 u109 109)⟩,⟨Z814,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4091⟩⟩,⟨⟨(R u65 Z116 65),(R u87 Z1156 87),(R u34 Z2122 34),(R u63 Z3238 63)⟩,⟨(R u1 Z411 1),Z1351,(R (R Z2378 u109 109) u126 126),Z3912⟩,⟨(R u15 Z633 15),(R u63 Z1560 63),Z2691,Z4036⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u109 109),(R Z2960 u123 123),(R Z4118 u107 107)⟩⟩,⟨⟨(R Z193 u66 66),(R u87 Z1211 87),Z2173,(R u63 Z3271 63)⟩,⟨Z455,Z1401,(R Z2460 u176 176),Z3934⟩,⟨Z717,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2743,(R Z4054 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1988 103),(R Z3017 u126 126),Z4134⟩⟩,⟨⟨Z244,Z1235,Z2233,Z3505⟩,⟨Z522,Z1481,Z2525,Z3956⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),Z2795,Z4071⟩,⟨(R u18 Z981 18),Z2028,Z3111,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,Z2064,(R u127 Z3165 127)⟩,⟨Z388,(R u18 Z1290 18),Z2331,Z3866⟩,⟨Z613,Z1528,(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨Z818,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R (R u87 Z1176 87) u95 95),(R u34 Z2135 34),(R u63 Z3244 63)⟩,⟨(R u1 Z424 1),(R Z1366 u155 155),(R u63 Z2388 63),Z3916⟩,⟨(R (R Z666 u79 79) u109 109),(R u63 (R u15 Z1572 15) 63),Z2699,Z4041⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R Z2964 u123 123),(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R u87 Z1215 87),(R Z2191 u171 171),Z3317⟩,⟨Z489,Z1411,Z2468,Z3938⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R Z2747 u119 119),Z4058⟩,⟨(R u87 Z948 87),(R u103 Z1995 103),(R u63 Z3025 63),Z4138⟩⟩,⟨⟨Z288,Z1259,Z2265,Z3561⟩,⟨(R u15 Z530 15),Z1491,(R u34 (R u18 Z2551 18) 34),(R Z3960 u126 126)⟩,⟨(R u15 Z783 15),Z1746,(R u63 Z2808 63),Z4075⟩,⟨(R u82 Z1008 82),(R u103 Z2040 103),(R (R Z3121 u92 92) u123 123),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1103 82),Z2086,(R Z3199 u190 190)⟩,⟨Z399,(R u82 Z1322 82),Z2337,Z3901⟩,⟨(R Z617 u92 92),Z1538,Z2647,Z4010⟩,⟨Z822,(R u98 Z1841 98),(R Z2934 u185 185),Z4099⟩⟩,⟨⟨Z139,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2152 98),(R u127 Z3255 127)⟩,⟨(R u65 Z440 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 (R u15 Z2401 15) 63),Z3923⟩,⟨(R Z694 u142 142),(R Z1629 u160 160),Z2716,Z4045⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),Z2971,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),Z1222,Z2223,Z3325⟩,⟨Z498,Z1464,Z2479,Z3945⟩,⟨(R u15 Z737 15),(R u98 (R u65 Z1695 65) 98),(R Z2752 u119 119),Z4062⟩,⟨Z952,(R (R u103 Z2005 103) u119 119),(R u63 Z3035 63),Z4143⟩⟩,⟨⟨Z300,Z1265,Z2269,Z3641⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1495 u95 95),(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨(R u15 Z787 15),(R u103 Z1778 103),Z2862,(R Z4081 u107 107)⟩,⟨Z1023,(R u103 Z2044 103),(R u63 Z3125 63),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),(R (R Z2112 u107 107) u109 109),(R u63 Z3233 63)⟩,⟨Z403,(R u82 Z1334 82),Z2345,(R Z3907 u107 107)⟩,⟨Z628,(R Z1550 u126 126),Z2680,Z4014⟩,⟨(R Z827 u79 79),(R Z1875 u39 39),Z2947,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z185,Z1199,(R u98 Z2160 98),(R u63 Z3267 63)⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),Z2448,(R Z3929 u107 107)⟩,⟨Z713,(R (R Z1653 u92 92) u95 95),Z2733,(R Z4049 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z3001,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1226,Z2229,Z3488⟩,⟨(R Z510 u66 66),(R Z1473 u157 157),(R Z2486 u128 128),(R Z3951 u109 109)⟩,⟨(R (R u15 Z749 15) u143 143),(R u98 Z1732 98),Z2767,Z4066⟩,⟨Z963,(R (R u103 Z2010 103) u119 119),Z3075,Z4147⟩⟩,⟨⟨(R u87 Z329 87),Z1273,Z2283,Z3670⟩,⟨Z565,Z1500,Z2613,Z3992⟩,⟨Z792,(R u34 Z1800 34),Z2897,Z4085⟩,⟨(R u87 Z1051 87),Z2051,(R u63 Z3135 63),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1063 87),Z2056,(R u63 Z3140 63)⟩,⟨(R u103 (R u87 Z342 87) 103),Z1285,(R Z2302 u173 173),Z3848⟩,⟨Z598,Z1510,Z2630,Z3999⟩,⟨Z815,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u87 Z1158 87),(R u34 Z2125 34),(R u63 Z3240 63)⟩,⟨(R u1 Z420 1),Z1357,(R (R Z2379 u109 109) u126 126),Z3913⟩,⟨(R u15 Z634 15),(R u63 (R u15 Z1563 15) 63),Z2692,Z4037⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z2961 u123 123),(R Z4119 u107 107)⟩⟩,⟨⟨Z194,(R u87 Z1212 87),Z2174,(R u63 Z3272 63)⟩,⟨Z459,Z1404,Z2462,Z3935⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),Z2744,(R Z4055 u109 109)⟩,⟨Z917,(R u103 Z1989 103),(R u63 Z3019 63),Z4135⟩⟩,⟨⟨Z275,Z1236,Z2242,Z3521⟩,⟨(R u15 Z524 15),Z1482,Z2537,Z3957⟩,⟨(R u15 Z780 15),(R u98 Z1740 98),(R Z2801 u126 126),Z4072⟩,⟨(R u82 Z997 82),Z2029,(R (R Z3118 u123 123) u128 128),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1074,Z2065,(R (R Z3175 u109 109) u126 126)⟩,⟨Z389,(R u18 Z1297 18),Z2332,Z3895⟩,⟨(R Z614 u92 92),Z1529,(R Z2643 u119 119),Z4006⟩,⟨Z819,(R u98 Z1838 98),Z2912,Z4096⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2145 98),(R u63 Z3245 63)⟩,⟨(R u1 Z426 1),(R Z1367 u155 155),(R u63 (R u15 Z2392 15) 63),(R Z3917 u126 126)⟩,⟨(R (R Z667 u79 79) u109 109),Z1606,Z2700,Z4042⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z2965,(R (R Z4123 u107 107) u126 126)⟩⟩,⟨⟨(R u1 Z211 1),(R u87 Z1216 87),(R Z2193 u171 171),Z3318⟩,⟨Z491,Z1412,Z2470,(R Z3939 u126 126)⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),(R Z2748 u119 119),Z4059⟩,⟨(R u87 Z949 87),(R u103 Z1997 103),(R u63 Z3029 63),Z4139⟩⟩,⟨⟨(R Z296 u66 66),Z1260,Z2266,Z3613⟩,⟨(R u15 Z531 15),Z1492,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨(R u15 Z784 15),Z1754,(R u63 Z2811 63),Z4076⟩,⟨(R u82 Z1009 82),(R u103 Z2041 103),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1107 82),Z2088,(R Z3200 u190 190)⟩,⟨Z400,(R u82 Z1323 82),Z2339,Z3902⟩,⟨Z618,Z1540,Z2652,Z4011⟩,⟨Z823,Z1852,(R Z2935 u185 185),Z4100⟩⟩,⟨⟨Z172,Z1182,(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z441 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 (R u103 Z2416 103) 127),Z3924⟩,⟨Z700,(R Z1630 u160 160),(R Z2721 u181 181),Z4046⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z2989,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1223,Z2224,Z3327⟩,⟨Z501,(R Z1469 u157 157),(R Z2482 u128 128),Z3946⟩,⟨(R (R u15 Z746 15) u143 143),(R u34 (R Z1729 u2 2) 34),Z2753,Z4063⟩,⟨(R u87 Z960 87),(R (R u103 Z2007 103) u119 119),(R u63 Z3036 63),Z4144⟩⟩,⟨⟨(R u15 Z302 15),Z1267,(R Z2270 u107 107),Z3642⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1496 u95 95),(R u98 (R u82 Z2586 82) 98),Z3987⟩,⟨Z788,(R u103 Z1779 103),Z2863,(R Z4082 u107 107)⟩,⟨Z1032,(R u103 Z2045 103),(R u63 Z3126 63),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R (R Z2116 u107 107) u109 109),(R u63 Z3234 63)⟩,⟨Z404,(R Z1337 u92 92),Z2368,(R Z3908 u109 109)⟩,⟨(R u15 Z630 15),(R Z1551 u126 126),Z2681,(R Z4016 u126 126)⟩,⟨(R Z828 u79 79),(R u103 Z1881 103),Z2956,(R Z4115 u107 107)⟩⟩,⟨⟨(R Z189 u66 66),Z1200,(R u98 Z2161 98),(R u63 Z3268 63)⟩,⟨(R u65 Z449 65),Z1395,(R Z2456 u176 176),(R Z3930 u109 109)⟩,⟨Z714,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2734,Z4050⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3007,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,Z2230,Z3491⟩,⟨Z512,Z1478,(R Z2487 u128 128),Z3952⟩,⟨(R (R u15 Z750 15) u143 143),(R u98 Z1735 98),Z2782,(R Z4068 u107 107)⟩,⟨Z967,Z2011,(R Z3092 u188 188),Z4148⟩⟩,⟨⟨(R u103 Z330 103),Z1274,Z2295,Z3703⟩,⟨Z584,Z1501,(R Z2616 u179 179),(R Z3995 u107 107)⟩,⟨Z793,(R u34 Z1810 34),Z2898,Z4086⟩,⟨(R u87 Z1052 87),Z2052,(R u63 Z3136 63),(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u87 Z1064 87),Z2057,(R u127 Z3161 127)⟩,⟨(R u103 (R u87 Z345 87) 103),Z1286,Z2329,Z3849⟩,⟨Z604,Z1516,Z2636,Z4000⟩,⟨Z816,(R u98 Z1829 98),(R Z2908 u119 119),Z4093⟩⟩,⟨⟨(R u65 Z125 65),(R u87 Z1161 87),(R u34 Z2128 34),(R u63 Z3241 63)⟩,⟨(R u1 Z421 1),(R Z1363 u155 155),(R (R Z2380 u109 109) u126 126),Z3914⟩,⟨Z650,(R u63 Z1566 63),Z2696,(R Z4039 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R Z2962 u123 123),(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R u87 Z1213 87),Z2180,(R u63 Z3273 63)⟩,⟨Z486,Z1406,Z2463,Z3936⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2745,Z4056⟩,⟨Z937,(R u103 Z1991 103),(R u63 Z3023 63),Z4136⟩⟩,⟨⟨Z277,Z1248,Z2261,Z3559⟩,⟨(R u15 Z525 15),Z1483,Z2538,Z3958⟩,⟨(R u15 Z781 15),(R u98 Z1742 98),(R Z2804 u126 126),Z4073⟩,⟨(R u82 Z999 82),Z2031,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1076,Z2076,Z3194⟩,⟨Z395,(R u18 Z1306 18),Z2333,Z3896⟩,⟨(R Z615 u92 92),Z1532,(R (R Z2645 u119 119) u123 123),Z4008⟩,⟨Z820,(R u98 Z1839 98),Z2922,Z4097⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨(R u65 Z434 65),Z1381,(R u63 Z2394 63),Z3918⟩,⟨(R (R Z668 u79 79) u109 109),Z1617,Z2703,Z4043⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z2966,(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R u87 Z1217 87),(R Z2195 u171 171),Z3321⟩,⟨Z495,Z1413,Z2472,Z3942⟩,⟨Z723,(R u98 (R u65 Z1692 65) 98),(R Z2749 u119 119),Z4060⟩,⟨(R u87 Z950 87),(R u103 Z1999 103),(R u63 Z3030 63),(R Z4140 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),Z1262,Z2267,Z3632⟩,⟨Z541,Z1493,(R u34 (R u18 Z2561 18) 34),Z3984⟩,⟨(R u15 Z785 15),Z1766,(R u63 Z2817 63),Z4077⟩,⟨(R u82 Z1012 82),(R u103 Z2042 103),(R (R Z3123 u92 92) u128 128),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),Z2100,(R Z3201 u190 190)⟩,⟨Z401,(R u82 Z1331 82),Z2341,Z3903⟩,⟨(R u15 Z621 15),(R Z1548 u126 126),Z2678,Z4012⟩,⟨(R Z824 u79 79),Z1860,(R Z2938 u185 185),(R Z4101 u126 126)⟩⟩,⟨⟨Z175,Z1196,(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨(R u65 Z443 65),(R (R Z1391 u92 92) u123 123),Z2435,Z3925⟩,⟨Z701,(R Z1631 u160 160),(R Z2722 u181 181),Z4047⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z2994,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1224,Z2227,Z3328⟩,⟨Z504,(R Z1470 u157 157),(R Z2484 u128 128),Z3948⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z1730 98),Z2755,(R Z4064 u126 126)⟩,⟨(R u87 Z961 87),(R (R u103 Z2008 103) u119 119),(R u63 Z3037 63),Z4145⟩⟩,⟨⟨(R u15 Z305 15),Z1268,(R Z2271 u107 107),Z3651⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1497 u95 95),(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨Z790,(R u103 Z1791 103),Z2869,(R Z4083 u109 109)⟩,⟨Z1043,(R u103 Z2046 103),(R u63 Z3127 63),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),Z2117,(R u63 Z3236 63)⟩,⟨Z405,Z1341,Z2370,Z3909⟩,⟨(R u15 Z631 15),(R Z1552 u126 126),Z2682,Z4034⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1882 103),Z2958,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1202,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨(R u65 Z450 65),Z1399,(R Z2458 u176 176),Z3931⟩,⟨Z715,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2735,Z4051⟩,⟨(R u82 Z912 82),(R u103 Z1985 103),(R Z3012 u126 126),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1228,Z2231,Z3493⟩,⟨(R u15 Z518 15),Z1479,Z2488,Z3954⟩,⟨Z777,(R u98 Z1736 98),Z2783,(R Z4069 u109 109)⟩,⟨(R u18 Z971 18),Z2025,(R Z3093 u188 188),Z4149⟩⟩,⟨⟨(R u87 Z332 87),Z1277,(R Z2297 u173 173),Z3706⟩,⟨(R Z588 u140 140),Z1502,(R Z2620 u179 179),(R Z3996 u107 107)⟩,⟨Z796,(R u34 Z1812 34),Z2901,Z4089⟩,⟨(R u87 Z1053 87),Z2053,(R u63 Z3137 63),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

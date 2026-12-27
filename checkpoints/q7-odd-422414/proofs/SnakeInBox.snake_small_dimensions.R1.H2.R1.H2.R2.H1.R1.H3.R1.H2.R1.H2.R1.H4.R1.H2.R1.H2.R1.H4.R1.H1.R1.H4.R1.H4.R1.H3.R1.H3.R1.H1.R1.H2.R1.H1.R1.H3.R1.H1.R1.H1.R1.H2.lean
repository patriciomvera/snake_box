import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568376 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 25841409253391) (lf 16309199059) (lf 4722911483302723125304)) (node (lf 13892722831) (lf 12148170901) (lf 9150593986187843141784) (lf 3293509)) (node (lf 101715094446217) (lf 12953559213) (lf 135805324288167) (lf 15033720928)) (node (lf 1859747) (lf 1679437) (lf 132507191877809) (lf 131955220676686))) (node (node (lf 13355835527) (lf 1450033) (lf 16443482325) (lf 8255332411)) (node (lf 97316511015049) (lf 35737953558569) (lf 15101305037) (lf 102264245534736)) (node (lf 102814874558611) (lf 4722659250934043246624) (lf 136904835915977) (lf 131953073193006)) (node (lf 127004935774343) (lf 4058707078566841499718) (lf 4501537042520552914994) (lf 868453))) (node (node (lf 900812294652502150) (lf 106114751783057) (lf 972895731106496662) (lf 1056831)) (node (lf 10403111059) (lf 1116998273120665752) (lf 6510338127) (lf 105563317338136)) (node (lf 103914386186381) (lf 1630279) (lf 62129722712109) (lf 12482797626)) (node (lf 15637749897) (lf 1071971074416623758) (lf 136905641320661) (lf 15637749897))) (node (node (lf 24740957921293) (lf 63225610018867) (lf 136904298930391) (lf 8658034753)) (node (lf 47832447000599) (lf 102816283967642) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 35736342732825) (lf 14564270279) (lf 7449927727) (lf 12885770304)) (node (lf 837765199679471754) (lf 132505178595473) (lf 7986798679) (lf 837765199679471754)))) (node (node (node (lf 1204363) (lf 4058562945234340462606) (lf 133605092909203) (lf 136905775456473)) (node (lf 113811198697611) (lf 16443187381) (lf 14832722075) (lf 3162467)) (node (lf 972861642219094152) (lf 7084401006900703232156) (lf 9076870068535266394310) (lf 16107462768)) (node (lf 1482915) (lf 14027432139) (lf 132506789224625) (lf 14362124374))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 52232641470487) (lf 16443482301)) (node (lf 936828446616682632) (lf 66524816023577) (lf 14832803997) (lf 117657408552976)) (node (lf 12550643867) (lf 12953551032) (lf 132506789159081) (lf 12885426230)) (node (lf 1035920284480454790) (lf 114912858300615) (lf 135806129692851) (lf 133056342933606))) (node (node (lf 5033385995) (lf 132504104607917) (lf 1777753) (lf 1007679)) (node (lf 14161240211) (lf 4501284810151336230954) (lf 3579091739248066953248) (lf 123155503644696)) (node (lf 990895282651873428) (lf 113812943986823) (lf 132507057627309) (lf 12483076154)) (node (lf 58827026571307) (lf 62128917192783) (lf 16712114389) (lf 58827026571307))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3162371)) (node (lf 10268893331) (lf 35738222026781) (lf 827491) (lf 131951865233436)) (node (lf 53330676293661) (lf 14027399305) (lf 16175194287) (lf 13825065027)) (node (lf 11611234445) (lf 132506252353737) (lf 16712130791) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 131403519221903) (lf 6241853525) (lf 136905641107641)) (node (lf 13892968591) (lf 31339772796967) (lf 14765670554) (lf 3178869)) (node (lf 972878684850651272) (lf 4228341815) (lf 9076870068535266164902) (lf 102266258800686)) (node (lf 98967590600866) (lf 14832771277) (lf 1085498367650955440) (lf 133055269191766))) (node (node (lf 92918464454791) (lf 62126769446953) (lf 4353854987594686316566) (lf 16376365244)) (node (lf 936845489248239752) (lf 106115288604825) (lf 15101305045) (lf 131951059927056)) (node (lf 1269899) (lf 614467) (lf 1117020816129196200) (lf 15033172022)) (node (lf 12416524455) (lf 131405666967695) (lf 1108019665061036210) (lf 16643981418))) (node (node (lf 10403045515) (lf 132503030800529) (lf 53332287332377) (lf 909407)) (node (lf 117110136283283) (lf 103916399648923) (lf 4722803382616941264928) (lf 133051108442136)) (node (lf 10403111055) (lf 118211393151111) (lf 7584211051) (lf 133053390143546)) (node (lf 58827831861259) (lf 123709085573325) (lf 2023543) (lf 58827831861259))) (node (node (lf 43433863553039) (lf 837768498751226002) (lf 136904298930377) (lf 3350935)) (node (lf 118207768879239) (lf 106115557187741) (lf 1892455) (lf 442403)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 1080995317645164718) (lf 868419)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 16577781975) (lf 15906250925)))) (node (node (node (lf 11208302727) (lf 1071953480082866342) (lf 14295916693) (lf 1121531563521802424)) (node (lf 2951695242168969052172) (lf 4353710855362368028694) (lf 1810525) (lf 85771570872336)) (node (lf 10537361555) (lf 2398355985748246003744) (lf 108807456308923179341512744) (lf 117659421818926)) (node (lf 56628540203047) (lf 14832738445) (lf 64329148424243) (lf 15033253984))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 118211661586583) (lf 1056891)) (node (lf 5570453523) (lf 864792845361676440) (lf 15101304989) (lf 10939990040)) (node (lf 51129237069837) (lf 1679561) (lf 4501501009324950700074) (lf 16107044918)) (node (lf 11879653513) (lf 131405532684431) (lf 2007157) (lf 11879653513))) (node (node (lf 13624369291) (lf 8855234388183685070992) (lf 123709622509781) (lf 2023663)) (node (lf 954862087250813074) (lf 103366643826858) (lf 15101296848) (lf 10469425180)) (node (lf 1261710) (lf 1035941177416278150) (lf 7449960551) (lf 117660629778496)) (node (lf 102816082649227) (lf 132505178595529) (lf 8121147447) (lf 102816082649227))) (node (node (lf 9731956871) (lf 7852171315) (lf 9150593986187843240136) (lf 3309861)) (node (lf 1253401) (lf 12685107357) (lf 4353927054535982366758) (lf 12886237248)) (node (lf 811043) (lf 13893214411) (lf 132507192107217) (lf 117661569302606)) (node (lf 8707709976289488486540) (lf 12470386349580669698066) (lf 66528306077785) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 4058562945784431853606) (lf 14295916691) (lf 136905775554793)) (node (lf 113811198713999) (lf 16443154611) (lf 9150593986187708924056) (lf 3162443)) (node (lf 119309428007061) (lf 12953559197) (lf 131407143526599) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 132507057856721) (lf 133054732320846))) (node (node (lf 11208417415) (lf 35737416622125) (lf 14832803989) (lf 8255266875)) (node (lf 114908697059465) (lf 35737953558553) (lf 1843421) (lf 105562780467216)) (node (lf 10537361555) (lf 106115557171377) (lf 136904835915945) (lf 133052584837166)) (node (lf 127005338427527) (lf 4058707078566841499662) (lf 4501537041969656250418) (lf 16241279077))) (node (node (lf 1138699) (lf 132504104607919) (lf 1108004270019068054) (lf 1007735)) (node (lf 12013723795) (lf 1531963) (lf 6376054863) (lf 10201096216)) (node (lf 121508719730837) (lf 56630687948871) (lf 13429734148748914294828) (lf 113262180548666)) (node (lf 8560118009301034123400) (lf 1071970524325265550) (lf 136905641320629) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 123709622509721) (lf 8657969249)) (node (lf 47832446984211) (lf 1548349) (lf 106994141352965631956762658) (lf 123155772080156)) (node (lf 53328528777241) (lf 15638012103) (lf 7449731119) (lf 131954281152576)) (node (lf 4094042157) (lf 132506252353741) (lf 7986798647) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 97318524510351) (lf 16309182611) (lf 136905775456441)) (node (lf 11745222791) (lf 12685058197) (lf 14161633435) (lf 3309923)) (node (lf 972878684850667668) (lf 4362592315) (lf 9076870068535266394278) (lf 16241680498)) (node (lf 1417385) (lf 14832738507) (lf 1085498367919587536) (lf 126458199326806))) (node (node (lf 13745036271623) (lf 62125695688721) (lf 4353854988144777773126) (lf 15906611389)) (node (lf 7674638247921714299016) (lf 106115288703129) (lf 1810637) (lf 123154966773776)) (node (lf 12550627475) (lf 12953551024) (lf 136904835670185) (lf 548918)) (node (lf 1035923583015338118) (lf 131405666967755) (lf 134706483585203) (lf 136354877866086))) (node (node (lf 9597722763) (lf 132503030833297) (lf 66526963769431) (lf 974959)) (node (lf 14161436819) (lf 4501284810151336230938) (lf 4722803383716721393696) (lf 126454038577176)) (node (lf 990895282651873420) (lf 127008023060679) (lf 15906480301) (lf 126456320278586)) (node (lf 32438747488267) (lf 53331750412305) (lf 16712114357) (lf 32438747488267))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 136904298930389) (lf 3187075)) (node (lf 118207768879251) (lf 35738221977629) (lf 860261) (lf 133051376877596)) (node (lf 35736342700049) (lf 15638143177) (lf 16040911055) (lf 14362001475)) (node (lf 15906218155) (lf 123709085524113) (lf 16712130775) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 96218744414351) (lf 14564368595) (lf 136904835801273)) (node (lf 7600842263877932630150) (lf 65424767508519) (lf 14765605018) (lf 3342709)) (node (lf 1269787) (lf 4228341807) (lf 9076870067985174806694) (lf 105564793733166)) (node (lf 1368103) (lf 15906513101) (lf 1085497268139327664) (lf 136353804124246))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 135804250415315) (lf 15839494332)) (node (lf 1204243) (lf 136902151184553) (lf 123709890928797) (lf 133050571571216)) (node (lf 1532059) (lf 680003) (lf 1117024664621220008) (lf 827446)) (node (lf 11342766217) (lf 131405532717255) (lf 1108019665060905138) (lf 133057014022256))) (node (node (lf 11476787339) (lf 132504104607889) (lf 66526963769417) (lf 909375)) (node (lf 99516339658901) (lf 103916399583387) (lf 123709890961617) (lf 136349643374616)) (node (lf 10335993998) (lf 127007486173319) (lf 7584211047) (lf 136351925076026)) (node (lf 102816082665643) (lf 132505178595533) (lf 8121147507) (lf 102816082665643))) (node (node (lf 43433863536647) (lf 1089973376486105250) (lf 123709622395033) (lf 3293463)) (node (lf 14429642899) (lf 12953559227) (lf 56631493189671) (lf 1335350)) (node (lf 319523) (lf 1663051) (lf 1974385) (lf 16107044931)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 1117028513516142806) (lf 12684992653)))) (node (node (node (lf 13355786375) (lf 1071953480082866318) (lf 14832836821) (lf 1121531562716496056)) (node (lf 2951695242168969052168) (lf 4353710854812276670486) (lf 53332555767837) (lf 10939924496)) (node (lf 10537361547) (lf 4722659250934311747632) (lf 136905372803303) (lf 123156980039726)) (node (lf 56628540137479) (lf 15906480269) (lf 63228563054643) (lf 131956428636256))) (node (node (lf 110512261243017) (lf 106114751783081) (lf 135804116164759) (lf 1056887)) (node (lf 10134659219) (lf 1116998273120764072) (lf 14832803997) (lf 95667712540696)) (node (lf 86322065875085) (lf 1745097) (lf 4501501009324950503466) (lf 16241279030)) (node (lf 15637815465) (lf 1071971074416656582) (lf 66528306159669) (lf 15637815465))) (node (node (lf 13624500363) (lf 8855301943827363070096) (lf 136903762043093) (lf 2015470)) (node (lf 954862087519248530) (lf 103366643826842) (lf 15101264080) (lf 102265050841116)) (node (lf 1228942) (lf 1035945575462789254) (lf 7449960527) (lf 123158187999296)) (node (lf 837765199746654370) (lf 114912858284177) (lf 7986896999) (lf 837765199746654370))) (node (node (lf 96216999387271) (lf 7852204085) (lf 8265118743802991411352) (lf 3326245)) (node (lf 101715094462613) (lf 106115557138589) (lf 4353927053985891008550) (lf 13825761358)) (node (lf 1368227) (lf 13758980235) (lf 132507192107185) (lf 123159127523406)) (node (lf 1433647) (lf 14430150867) (lf 4722911483303528562776) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 4058562945784431853582) (lf 16309215443) (lf 136905775554777)) (node (lf 11745222795) (lf 12685090997) (lf 14832787659) (lf 3162451)) (node (lf 119309428007049) (lf 12685058205) (lf 131407143297191) (lf 868387)) (node (lf 1384611) (lf 7315529805) (lf 132507057856689) (lf 136353267253326))) (node (node (lf 13355901063) (lf 35737416622121) (lf 9003002018649834406036) (lf 16443613405)) (node (lf 114910844559497) (lf 66524816023607) (lf 15101304989) (lf 9664225296)) (node (lf 102814874558603) (lf 106115490054320) (lf 136905372803273) (lf 136351119769646)) (node (lf 783718705347707014) (lf 4058707078566841466894) (lf 135806129692899) (lf 15435907174))) (node (node (lf 1812062219) (lf 132503030849681) (lf 1108004270018969750) (lf 1007727)) (node (lf 14161207443) (lf 33539064487979) (lf 1843297) (lf 113259898847256)) (node (lf 846763051944411276) (lf 118211393167559) (lf 16175177933) (lf 117660227125306)) (node (lf 1400875) (lf 1712209) (lf 16443662549) (lf 1400875))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 136903762043081) (lf 8657969217)) (node (lf 47832446984199) (lf 35738222026805) (lf 15436898466) (lf 126454307012636)) (node (lf 35736342732817) (lf 14564335817) (lf 16175194343) (lf 133053792796736)) (node (lf 11879686315) (lf 123709085556881) (lf 7986667575) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 131403519221931) (lf 1089988771796639890) (lf 136905641238745)) (node (lf 13892706439) (lf 16443220149) (lf 14765670602) (lf 3309929)) (node (lf 7969822186296669536392) (lf 4362592311) (lf 8781695141208057757862) (lf 16644333688)) (node (lf 1482921) (lf 15906480331) (lf 1085498367919587504) (lf 14362165334))) (node (node (lf 22541666230281) (lf 62126769446957) (lf 4353854988144777773078) (lf 16376496348)) (node (lf 936845489248256140) (lf 136902151184565) (lf 14832738461) (lf 126453501706256)) (node (lf 1269907) (lf 12953518256) (lf 1117024664621465800) (lf 13825065014)) (node (lf 1384489) (lf 114912858300559) (lf 135805995212979) (lf 16107044970))) (node (node (lf 10403029131) (lf 106114751733905) (lf 53332287348761) (lf 974943)) (node (lf 86321931657363) (lf 4501284810151336165402) (lf 4722803383716721328160) (lf 10201415704)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 131957301805228) (lf 12483117114)) (node (lf 58827831894059) (lf 62127843434513) (lf 16443416757) (lf 58827831894059))) (node (node (lf 918828892453732493) (lf 133603213615283) (lf 123709622493337) (lf 3285391)) (node (lf 10268893319) (lf 106115557187765) (lf 893029) (lf 136349911810076)) (node (lf 53328528744465) (lf 14564270217) (lf 16040911023) (lf 15033172035)) (node (lf 12685025453) (lf 132505178546321) (lf 16577880295) (lf 12685025453)))) (node (node (node (lf 9597689991) (lf 131403384971407) (lf 14832804051) (lf 1121531563521933528)) (node (lf 1187857) (lf 4353710855362368127014) (lf 120960373571738) (lf 3187075)) (node (lf 32437539397651) (lf 4228309039) (lf 1908841) (lf 11677491246)) (node (lf 30239724216359) (lf 14027432077) (lf 1990771) (lf 15033213024))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 119311441748119) (lf 134156258083004)) (node (lf 1812127763) (lf 136902151184537) (lf 15101305037) (lf 136349106503696)) (node (lf 12550627475) (lf 811075) (lf 58830516477995) (lf 15435874358)) (node (lf 15637749927) (lf 113813078204559) (lf 1099011914909499570) (lf 136355548954736))) (node (node (lf 13624270987) (lf 7084346957107568115856) (lf 53332287234073) (lf 778303)) (node (lf 117108525703317) (lf 102816351084699) (lf 123709823844560) (lf 10940022812)) (node (lf 10335993998) (lf 127008023044231) (lf 7584211023) (lf 12885450816)) (node (lf 96218878664843) (lf 114912858316945) (lf 8121147495) (lf 96218878664843))) (node (node (lf 9731956875) (lf 1089970077883973778) (lf 136904298930329) (lf 3178789)) (node (lf 14429642887) (lf 12685107381) (lf 4353927054535982596166) (lf 12482723875)) (node (lf 352291) (lf 58829174300683) (lf 62129856716849) (lf 16241279043)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 2039929) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 1071953480082833550) (lf 16443449557) (lf 1121530463204868280)) (node (lf 97316511015053) (lf 1515577) (lf 53332555702301) (lf 95667175669776)) (node (lf 12550643867) (lf 4722659250934311747616) (lf 132506789404873) (lf 126455514972206)) (node (lf 96218610196615) (lf 1695823) (lf 4501537042520553046098) (lf 133055940280416))) (node (node (lf 756688309946753158) (lf 97318524493969) (lf 135804116066455) (lf 1056879)) (node (lf 10403094675) (lf 1116998273120764056) (lf 14832738461) (lf 10200989720)) (node (lf 103914386186389) (lf 1745101) (lf 4501501008774590709802) (lf 16643981366)) (node (lf 12416524425) (lf 936862535504150670) (lf 13724918087123332661300) (lf 12416524425))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 119311441764505) (lf 8658034801)) (node (lf 1237015) (lf 103366643761306) (lf 1859683) (lf 105563585773596)) (node (lf 10335993998) (lf 7047094345) (lf 7449960495) (lf 12885729344)) (node (lf 783720904639398026) (lf 132506252353743) (lf 7986896983) (lf 783720904639398026))) (node (node (lf 113809185431687) (lf 12416622771) (lf 9150593986187843240088) (lf 3277107)) (node (lf 119307280507029) (lf 12953559221) (lf 131407277777123) (lf 14362001443)) (node (lf 1400995) (lf 13893197963) (lf 132507192074449) (lf 126457662455886)) (node (lf 26941189349415) (lf 133605092925651) (lf 4722911483303528562744) (lf 26941189349415))))) (node (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 14430134419) (lf 136905775554745)) (node (lf 13892706443) (lf 12416622741) (lf 14832787611) (lf 3318163)) (node (lf 828746454143238280) (lf 12684992669) (lf 135805189808295) (lf 1335402)) (node (lf 1417379) (lf 7315628109) (lf 132507057660081) (lf 123159664394326))) (node (node (lf 13356032135) (lf 35737416622097) (lf 1761367) (lf 16443613373)) (node (lf 792713258540826760) (lf 66524279136281) (lf 1810645) (lf 113259361976336)) (node (lf 10537361547) (lf 106115490054320) (lf 136905372803241) (lf 12482723894)) (node (lf 1035923583082487970) (lf 4058707078016750108686) (lf 135806129692883) (lf 131956831289446))) (node (node (lf 5033287691) (lf 106114751766673) (lf 1108003719927611542) (lf 1007711)) (node (lf 12013756563) (lf 32439015923739) (lf 4722803383716721393744) (lf 117657945423896)) (node (lf 990878240020267148) (lf 127007486189767) (lf 16175177901) (lf 123157785346106)) (node (lf 32438747504683) (lf 53331750412361) (lf 16443662517) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 119311441666201) (lf 8657838145)) (node (lf 10256777027746147745798) (lf 35738222026797) (lf 16242204834) (lf 10469851164)) (node (lf 53328528777233) (lf 15638077641) (lf 16175194319) (lf 136352327729216)) (node (lf 12684992683) (lf 132505178579089) (lf 16712130803) (lf 12684992683)))) (node (node (node (lf 89070240874630) (lf 97318524477583) (lf 7852433491) (lf 136905641238713)) (node (lf 113811198697607) (lf 9002857885867424759956) (lf 120960373571738) (lf 3342701)) (node (lf 972878684850667656) (lf 4362592303) (lf 9076843046387410583718) (lf 11677384750)) (node (lf 1482925) (lf 13758980237) (lf 1085498367919390896) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 4353854988144777674774) (lf 16376496316)) (node (lf 936845489248256136) (lf 136901614280857) (lf 1810589) (lf 9664544784)) (node (lf 12550627467) (lf 581699) (lf 1080992019110232232) (lf 14362001462)) (node (lf 11879653543) (lf 114912858267791) (lf 1108019665061036242) (lf 16241279082))) (node (node (lf 13624254603) (lf 132504104607913) (lf 66526426882073) (lf 974911)) (node (lf 99516339626131) (lf 4501284809600976371738) (lf 4722803383716452892704) (lf 131951596797976)) (node (lf 990895282651824268) (lf 127008023109831) (lf 1957999) (lf 131953878499386)) (node (lf 58827026554891) (lf 62128917192721) (lf 1117027414004367540) (lf 58827026554891))) (node (node (lf 1171471) (lf 133603213598867) (lf 136903762026649) (lf 3293443)) (node (lf 14429659287) (lf 106115557187757) (lf 958565) (lf 11678277678)) (node (lf 53330676293657) (lf 15638012041) (lf 16040714415) (lf 15435874371)) (node (lf 11879686285) (lf 132506252353681) (lf 16577880279) (lf 11879686285)))) (node (node (node (lf 10134560903) (lf 792729753094504590) (lf 16443416787) (lf 1121531563521933496)) (node (lf 44532435656719) (lf 4353710855362368126998) (lf 14094516378) (lf 83572547584016)) (node (lf 32437539397643) (lf 1581121) (lf 66528037642343) (lf 113261375242286)) (node (lf 30239724199943) (lf 15906611405) (lf 67627817787443) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 135804116164807) (lf 134156258083004)) (node (lf 3422740499) (lf 136901614182553) (lf 123709890863261) (lf 85772107743256)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 4501501009324950700106) (lf 868406)) (node (lf 12416589993) (lf 131405532717199) (lf 1108019114164240562) (lf 136355683172466))) (node (node (lf 11476885643) (lf 8855301943827497320616) (lf 66526963769369) (lf 4722915986902753198142)) (node (lf 810733705035423890) (lf 846779546229620890) (lf 15101296856) (lf 95667980976156)) (node (lf 1261718) (lf 963883583378350214) (lf 7584210991) (lf 113262583201856)) (node (lf 102815948431499) (lf 123709085573321) (lf 8121147479) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 1482805) (lf 136903761928345) (lf 3260709)) (node (lf 963853893275631750) (lf 12685107373) (lf 4353927054535982596134) (lf 12483584058)) (node (lf 417827) (lf 12175328511995280900106) (lf 132507192107241) (lf 16643981379)) (node (lf 15906218125) (lf 1728595) (lf 66528440164409) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 1071952929991475342) (lf 14564368533) (lf 8255332459)) (node (lf 114908697059469) (lf 35737953558581) (lf 15101305045) (lf 9664118800)) (node (lf 1286299) (lf 4722659250934311682080) (lf 132506789404841) (lf 11677810734)) (node (lf 127005338443943) (lf 44535523139655) (lf 4501537042520553046066) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 1108004270019068102) (lf 1056863)) (node (lf 14161191059) (lf 1116994424494424216) (lf 6510338135) (lf 102264782405656)) (node (lf 121506572230805) (lf 14228750536) (lf 1941613) (lf 105565599039546)) (node (lf 15637881001) (lf 1071971074416656526) (lf 16712114419) (lf 15637881001))) (node (node (lf 15944059559947) (lf 32439284441139) (lf 123709622509769) (lf 8658034785)) (node (lf 30238247673875) (lf 846779546229620890) (lf 63229100089443) (lf 113260167282716)) (node (lf 18143888220177) (lf 14027399367) (lf 7449927759) (lf 126456722931776)) (node (lf 837764100167843978) (lf 123709085573265) (lf 7986896951) (lf 837764100167843978))) (node (node (lf 11745239183) (lf 12685058227) (lf 9150562459341049888920) (lf 3178821)) (node (lf 119307280507017) (lf 106115557073053) (lf 128108608643271) (lf 14362632278)) (node (lf 1466531) (lf 113263389532298) (lf 132507192074417) (lf 13825294414)) (node (lf 61026184060967) (lf 118211795902611) (lf 4722911483303528431672) (lf 61026184060967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a3dcc405087d 0x1c4a3ddc6ab0456 0x1a8a3dec22b0466 0x1ef63de869d0452) (w 0xe823dfc5550741 0x1f061e485550982 0x1f0e2a985550ef9 0xefa3e2c365067d)) (q (w 0x13d23e3c3c306be 0x155c38e47c98baa 0x158439047cb8f4e 0xc823e5c7cb0aa6) (w 0x66427d47cd844e 0x1e5c28b879e8f9f 0x1e6c22b86ce8fa3 0x119c19f47d38f6a))) (q (q (w 0x145c2ea85fa8fab 0xc3c186870e8bf7 0x1f6615285fe8faf 0xa523edc5530cad) (w 0x14ca3eec30d054a 0x741e047df836a 0x1f8e1c487c48fc3 0xf6c19f47e58782)) (q (w 0xd0421547e787aa 0xeb41b480288fd3 0x1fae0cc82028053 0xc823f6c3c5099d) (w 0x3040ac47ef8452 0x3b40ad47f182b6 0xf3c0b684ce8fe7 0xc2c18687268feb)))) (q (q (q (w 0x17542eb878a8fef 0x15442ac87a68ff3 0x1eac2f087928ff7 0x175c38c47f98ff2) (w 0x179439e47fd8e4a 0x176439747ff8bae 0xf0a3ffc7ff0f26 0x176439a47e58fca)) (q (w 0x178c3d548018baa 0x812400c8010e7a 0x9bc0074803839a 0xd94222480582fe) (w 0x145c27c480786be 0x9c2404c5d50ab2 0x7ac317480b84fa 0x1d6a407c1e7101b))) (q (q (w 0xc0c0a548118946 0x205620987e29027 0x124c24884d709b2 0x2066234861a902f) (w 0x64240dc5bf0b65 0xf7426d481d8556 0x20862928614903f 0x56a411c5f10cb5)) (q (w 0x3bc0ab482581de 0x562414c719104f 0x1bfc007482b8122 0x1c3c048872c905b) (w 0x20c6042800e905f 0xc7a419c70f0de6 0xfa426d48358616 0x1cfc3338746906f))))) (q (q (q (q (w 0x20ee37c800e9073 0x3a41ec701001d 0xf5c19f483f8dee 0x136c420c4b50962) (w 0xd3c1dd484389ae 0x12d41e884d8908b 0x210c239846d067e 0x2126258833e908f)) (q (w 0x7c4195484b896a 0x2072426c3010c66 0xdf43ab481d8562 0x12ac1bc8492909f) (w 0x1f5622e87d490a3 0x214e20285ef087d 0x1dea42ac4a3102d 0x3a42bc83d010e))) (q (q (w 0x12fc37f8779010e 0x130c3c3485990ae 0x216642c885b8982 0x5640ab80e901de) (w 0x1dec048871a90bb 0x218614e829890bf 0x218e3ad84bf0eb1 0x12fc3bc80910e31)) (q (w 0x15bc389486590be 0xf4419f48678eae 0x3a435c75710d3 0x21be096886d8262) (w 0x18b2438c4c30dfe 0xcfc2e788738726 0x1e142ec872c90eb 0x1d642f2872890ef)))) (q (q (q (w 0x21ee379800e90f3 0xc0443ec2350655 0x1cbc152879290ff 0x12ac19f48818eb2) (w 0x1cbc225873c9107 0x11a430c48858e62 0x1d6c152879e910f 0x2440ae48898e62)) (q (w 0x223604381589117 0x211c396488f825e 0x224e11a81909123 0x1c9c37982ef1039) (w 0x225e048821a912b 0x207418a82350e21 0x19f244cc6f70e4e 0x9a633b82690cda))) (q (q (w 0xcda336c6ff0321 0x5fc16c46778cfe 0xcaa33ec81d02fa 0x11d43ff467f8602) (w 0x158428c481d88c6 0x19c433d45198aae 0x31424846718306 0x226e04281588cf7)) (q (w 0x20ec18a812f0e26 0x55a44ec73f0e52 0x2286095889f81d2 0x186244ec73f113a) (w 0x4dc16e48a38b7e 0x224e11d8892914b 0xbbc19381e505b1 0x22a617982da914f)))))) (q (q (q (q (q (w 0x1d12455c13302b9 0x20ea456c747097e 0x1d5c20388af810e 0x21c04287169163) (w 0x22d6042815c9167 0x1c4a457c8af0ead 0x1ca404888b7862a 0xc3441748b98eae)) (q (w 0x1cc245cc8b9061e 0x1d9a45dc75b061a 0x1e7a45ec7290bb2 0x196a45fc7310bb2) (w 0x90c19348c18ade 0x23162df85b09187 0x55c0ac80f31061 0x1aec04886c49063))) (q (q (w 0x23260968156918f 0x1852465c4a30921 0x1d9a466c5e70b7e 0x1e2a467c65d0cca) (w 0x1e7a468c78f0a36 0x1d9a469c65d0cc6 0x1e7a46ac75b0cbe 0x235646a86670cc2)) (q (w 0x235e0cf851f0a21 0x2366398865f0e79 0x1c6c0c888930cfd 0xe2c26c467f8e02) (w 0x15bc1e883bf1127 0x92419548db8122 0x186a46fc30111bb 0x50c06d48e18bd6)))) (q (q (q (w 0x2ec0a1c28b0846 0x2f409e80da91c7 0x23961be848c827b 0x239e37582e90ea1) (w 0x23a638985630ead 0x36a475c6ef001d 0x4fe05e8423027e 0x1eaa211c6fb001d)) (q (w 0x86a476c7970cbe 0x23c604488ef83b2 0x163c2c683670a61 0x15642a987ac91e7) (w 0x1e6c32f87b491eb 0xdac2c848d391a6 0x157439048f786ca 0x154438f48f98f5a))) (q (q (w 0x1c9247cc8f90aae 0x1e6247dc7190896 0x23fe38d88fd8aba 0x24061ec851d06e1) (w 0x240e19d833d07e9 0xaf415f81b70655 0xf02482c2890c0e 0x734166490786a6)) (q (w 0xb040c682bc9213 0x62c0c782be857b 0x195431f87cc8583 0xdcc1fb84969217) (w 0x243e22785fe921b 0xb6a488c2650595 0x16343cd49138266 0x245e0998826922b))))) (q (q (q (q (w 0x24660c5818f0575 0x124424b838b06fd 0x56248ec0911237 0x5a418e491f80a6) (w 0x69e0d881a69243 0x55a491c08d001d 0xfdc2ce492581e6 0x24a622b85fe924f)) (q (w 0x191c495c2650b3d 0x24be12e859e925b 0x3a498c2210409 0xdf4499c0f501e6) (w 0x1ea249ac49702ba 0x1e4249bc5f10bde 0x24de49b878b0bda 0x56406080f510d9))) (q (q (w 0xa1416d486d82b6 0x4cc0ac493984fa 0x24f607988c89277 0x24d60ae843b1269) (w 0x1d1a49fc2650535 0x6dc33649419276 0x25160e682089287 0x7724a3c6550ca2)) (q (w 0xb6c170894983ce 0x253609980871297 0x253e38084c30ef6 0xb6c17080531291) (w 0x254638081331293 0x433a86950cd1 0x7240e789538306 0x255609982e0839f)))) (q (q (q (w 0x2544137808d10ad 0x25462f7885b0ef6 0x20f409684071235 0xe7442d80850116) (w 0x247242fc85f0e36 0x22c211812d080e 0x167a4abc8b30e2e 0x10a414b49598c8e)) (q (w 0x256e32a86470b42 0x974132894f0e8d 0x1d14048894c92bb 0x12fc26086ff0ef2) (w 0x257e2ca85f2929b 0x258642e82a70d91 0x21940fd895d0f0d 0x179c3ce873110b6))) (q (q (w 0x191c21485a292bb 0x25843cf44298536 0x258e20f80da92c3 0x55a4b2c36d007d) (w 0x4b44164967803a 0x25a6046808710ba 0x25ae3d585f10f25 0x25ac2f485eb0f15)) (q (w 0x2564132894c92d7 0x23441685d10186 0x12fc2608779010e 0x1ec4152876092b3) (w 0x25be1b9853692db 0x25c62f385eb0f21 0x25c43db85ef0f25 0x1cbc2f7873a92e7))))))) (q (q (q (q (q (q (w 0x19ac334800092eb 0x19ae1af835a8cd3 0x25de001800901ed 0xc9a4bcc11f02b1) (w 0x7840ee82ef03ca 0x25f622b84d092f7 0xa6c153826512e5 0x14e24bfc5d10532)) (q (w 0xa9c494498189be 0x260e4bb815c9253 0x5724c2c0250781 0x260a33dc12d0cf6) (w 0x4b441e49878262 0x262e15382989313 0x19ae1e1866b077d 0x3a4076883d06fa))) (q (q (w 0x7940ef498d8cb2 0x2646011815a931f 0x8724c9c8810639 0x1c624cac21f131e) (w 0xa5a4cbc9370332 0xb8c18e499984ba 0x267611083209337 0x19640bd817d043d)) (q (w 0x267c32c8994933f 0xa8c15286d2932b 0x268e26f853c9343 0x1c924d2c00710d9) (w 0x1c4a4d3c753039a 0x1e0a4d4c70f054a 0x1cb24d5c79d0982 0x1e124d6c7310982)))) (q (q (q (w 0x12424d7c79f0982 0x137c49649b18266 0x26ce0cc8298925b 0xcfa4dac2a70bfd) (w 0x99416749b787b2 0x8224dcc6550c8e 0xa8c36349bb8332 0x3140ab49bd90c6)) (q (w 0x2706046815a937f 0x97413282e10e8d 0x17bc3ce87311387 0x271e4df8496938b) (w 0x27263bd84bf0ef1 0xc824e5c199040d 0x22a43a349cd854a 0xa524e7c25d04ca))) (q (q (w 0x16e42cf49d18332 0x27562dc862c93a7 0x275e0c981c5043d 0xc724ecc0270439) (w 0x195431f89db85d2 0x277e132829493bb 0x1cba4f0c36f0c39 0x279639e89e38bd6)) (q (w 0x168a4f3c731097e 0x8ac10249e984ca 0x27b6253888293d7 0x21bc24b49ef891a) (w 0x27ce21b834d13e3 0x26ea4e4c85b1391 0x20f24fac6550ca2 0x10f4012882d097e))))) (q (q (q (q (w 0x271e09689c693ef 0x27e60c785cf101d 0x27ee3ea80eb0881 0x27524fec199128d) (w 0x7724ffc59d0a7e 0x121c16e49f993f2 0xb7417a82749403 0x37414c4a039292)) (q (w 0x281e09a8490940b 0x10dc1a289ed11c9 0x282632c837d0786 0x1234505c34513d9) (w 0x26e2506c6590786 0x1e743a38a0f839a 0x18cc146862c9423 0x7ac0f8821a9427))) (q (q (w 0x7b410d4a158cb2 0x28543198a1783ce 0x6bc10d4a198cb2 0x6a250ec1a91437) (w 0x86c10f81af0046 0x10dc5064a1f8cb2 0x265402b821e941b 0x27cc19f4a218cb2)) (q (w 0x27ca511c70113e7 0x12ac51184c10df6 0x10dc506848d094e 0x18b414685ce886f) (w 0xcf41c689f38c66 0x17bc2f5837f0912 0x137c3e74a0d80b2 0x1c0c385899f0dde)))) (q (q (q (w 0xd4400787070de6 0x17c432885d1141a 0x16409683410bde 0x10de21e815d086e) (w 0x1074316853f0a6d 0x3d4511c4410fc6 0x28341e086510c8e 0x10dc1b984890916)) (q (w 0x267c4754a258cb2 0x1640968a25001e 0x1bdc4998a22944b 0x19443238a25141e) (w 0x28341e081330226 0xdcc02c84890916 0x1c7a513c659086e 0x77c2c381990436))) (q (q (w 0xa9c0fa854d052a 0x107436686310c5a 0x99422087d50fc6 0x1ec4514c74d1266) (w 0x19542e88a270e0e 0xf041bc81330bd6 0x164244848b141a 0x2892513c659086e)) (q (w 0x289c3d2874b141e 0x289609981130be2 0xb2a513c1cd0a75 0x1f8c20e863105c6) (w 0x1d2c49982650882 0x195432384df0e06 0xf0409981130be2 0x164244848b141a)))))) (q (q (q (q (q (w 0x28965128659086e 0x1c1c3d88a290f49 0x17ac32a85d1144a 0xf041bc81330be2) (w 0x164244848b141a 0x1c8a512c659086e 0x77c2c3821b144e 0x18b429f81f50a9a)) (q (w 0x11043f1841d0c62 0x1ebc38587511266 0x4cc2f786510c8e 0x122c50683c106f2) (w 0x10dc1b980590912 0x137c5114a298cb2 0x1cdc37987351266 0x28341e08a29144a))) (q (q (w 0x196402c84890916 0x10dc2f886510c8e 0x24d44d64a0d86e6 0xa9c4d94a238de6) (w 0x26bc3be86c50e2e 0x19542e884c1126a 0x288c07780dd0bd6 0x3cc007805b143e)) (q (w 0x17c4506815d01ea 0x27144b08296926b 0x1744007805b126a 0x3cc06e85eb0caa) (w 0x2834511815d01ea 0x1bdc0cc897e926b 0x267c35c82e111d6 0x2c0be817f0e06)))) (q (q (q (w 0x3bc07a8a23126a 0x28340ae80dd01e6 0x24d62f884270caa 0x26be0ae843b092d) (w 0x271641e84c10845 0x26bc098812d134a 0x10dc32c89350786 0x129c200848c886f)) (q (w 0x12342d3862c926b 0x24d419f84ab0726 0x28844848718926b 0x22b4318802705c6) (w 0x4c40998417105a 0x19ec249840d0226 0x1e3449a89ed091a 0xefc1af86550c8e))) (q (q (w 0x196421b89c90786 0x2426484871a941b 0x18c401382e31442 0x4cc20b800f115a) (w 0x124c20681130262 0x24d44f6848d0cf6 0x283425f87010f32 0x19641e183bf06be)) (q (w 0x10dc4e486550c8e 0x194432389a2941b 0x1e5c50683731447 0x1e64510871b039a) (w 0x10dc0ae8133115a 0x16d413f8270944b 0x1e74514c5c50c62 0xcfc099848b144a))))) (q (q (q (q (w 0xd4c1a4815d09ca 0x3c1bc89f7004e 0x27241be87010cf6 0xcfa4fbca0d086e) (w 0x574014848b1452 0xdf433d800f06f2 0x1b22014c6590782 0xa406e898d1316)) (q (w 0x17444ca871b0332 0x27dc4e4837d0caa 0x13942f3879f0e62 0x17b43cb8a0d0e02) (w 0x3c4c88437097e 0x10dc4e4837d0cf6 0xa625f8a0d0e02 0x18b41ec8a190a99))) (q (q (w 0x16b42d3833f1296 0xa409984910802 0x1c04506837d06f2 0x272425f89f70782) (w 0x1c6a014c659086e 0x289610d898d944e 0x7d40ef854d0b0e 0x191c318862d0a7e)) (q (w 0xdf41bc83730ca2 0xf043cc8701141a 0x22b432c89c913ee 0x105c2064a27886e) (w 0x161c0ef8a249453 0x191c32c853f0a8e 0x28341be83730ca2 0x22b43cc87011392)))) (q (q (q (w 0x147c2f94a25886e 0x644184824f0b1a 0x9944ad4a2b8cb2 0x28ac18087311112) (w 0x22b42e88a250c66 0x28a4248811f0b72 0x24ec51385c90b9a 0x19ec32c89f70782)) (q (w 0x1e7421b89c90e02 0x24224adc4bf0052 0x1e6432a86471432 0x934053490985c6) (w 0x1ac0c883090062 0x19ec00783791212 0x28344e4837d0e02 0x2632484c437115a))) (q (q (w 0x18cc29f854d142a 0x17344ad83f51212 0xdcc32886470676 0x47c08988ad0f32) (w 0x24ec5138a290922 0xde432c89f70782 0x19ec01484bf1392 0x1cc21fac437141a)) (q (w 0x153450a871b1422 0x10dc4e48a0d06f2 0x24b43cb49098f32 0xa342e785e90e62) (w 0xcfc1ec89090c66 0x28a4248811307ea 0x24ec4568a270b72 0x27dc1e080290f3a)))))))) (q (q (q (q (q (q (q (w 0xde432c85d10cf6 0x1e6421b89c9141a 0x12240ac4029897e 0xa6506802907eb) (w 0x1532484c3d90781 0x3a4007492d8b0e 0x26544cb495b81da 0x25fc14b819304ca)) (q (w 0x137c4b9498d8ba2 0x19544c6499792d6 0x1cbc06e893b115a 0xdf437f895b0d8e) (w 0xa421b8a0d1392 0x6644ca8718931b 0xa9c4b5897f0326 0x24ec4568655131a))) (q (q (w 0x256c363872f01ba 0x28344e4837d0dfe 0x18ca4bfc4370052 0x14ec171898d8a7e) (w 0x19543288647059a 0x6444968a1293ef 0x86c013819d0782 0x73438c8a211432)) (q (w 0x1bfc3c68659038a 0x4b4244800f13ee 0x22b44bf815d0226 0xa43c686ff1276) (w 0x28341b9837906fa 0x55a014c4371392 0x279c4b9899712b2 0x3c096878d0f0e)))) (q (q (q (w 0x272404386ff011a 0x191c2ce44378052 0x25fe28e858a92b3 0x1e1c31f85d11251) (w 0x143221bc72f086e 0x251c28e89298326 0x7d44a6833f0a9a 0x18c431680cb0806)) (q (w 0x219403786590922 0x4b4428885b0052 0x6cc28649979392 0x6ce480851d007a) (w 0x1e3c268c3cf09a1 0x129c4f6847d0366 0x18fc32c89970932 0x21c046800f0f1a))) (q (q (w 0x204354816d01f2 0x17a42dc80291392 0x139c3c38457086e 0x25ac3c586ff0bda) (w 0xd1c4f684928367 0x4b43c581b3076a 0x21c37f808d001e 0x27aa0d9c0291392)) (q (w 0x3a21bc6550ca2 0x21c37f808d138e 0x14f223ec0291392 0x55a480c6510c8e) (w 0x7344a689978186 0x1e343c3885b10ca 0x1bfc046800f025a 0x1bfe01489c9010e))))) (q (q (q (q (w 0x25d24a6c25d0529 0x219403784df13ea 0x6cc014878d10b6 0xdcc37f89010dfe) (w 0x27220d9c78d08fa 0x6cc363802912d2 0x11f6171831e8367 0x6ca37fc13302ad)) (q (w 0x248a42dc12d124a 0x1bce37989ad010e 0x1d1a480c5ef1405 0x21c48087430982) (w 0x248e014800f00a2 0x1bde0bf89550ded 0x248c260808d0e85 0x248e37b80290e8e))) (q (q (w 0xa449181331201 0x7ec42d86f78dee 0x24060e281cd0366 0x21c046885b001d) (w 0x1e6438384c10efe 0x1e9242dc0291202 0xa4037873713ea 0x1bc4fa49018be2)) (q (w 0x1e9a491c02910b6 0x814110822b0b22 0x196435689ed06d6 0xa403786550ca2) (w 0x248c511897492d3 0xdcc42d85f112d2 0xed422083ad0102 0x24248838b06fe)))) (q (q (q (w 0x101c07984970052 0x216c0d989010366 0x10843194901825a 0x25240c782749247) (w 0x14c0f081dd0266 0x1dfa0f0c5ef02fa 0x1e64260800f011a 0x1e5c260877c9293)) (q (w 0x2344f3c9fd12d3 0x17c40378949001e 0xa40f086f70de6 0x27d44b441e183f6) (w 0x17c4014806f010e 0x7844fa87028def 0x216c48086f30dee 0x6cc2f8802900de))) (q (q (w 0x1a1634a868483c3 0x1bbc47589331191 0x255c459808d0122 0x6cc0f0885f0982) (w 0x27f445641b38052 0x1e6403785f312a2 0x219427884bf03f6 0x6cc2618029084e)) (q (w 0x1e7426f842883c3 0x6640f085e712ba 0x109c43286550ba2 0x12fc3cc84c30052) (w 0x6cc25f87310366 0x10a634a868283c3 0x21940fd8997129d 0x1c04007812d0986)))))) (q (q (q (q (q (w 0xa44e48087011a 0x1a0e0d984bf084e 0x217436480e1052d 0x8141138863139e) (w 0x1bc32a86510ba2 0x20435584c310ca 0x17a44b085ed0f3a 0x234380800f025a)) (q (w 0x109c01489c9010e 0x12fc0f087970e62 0x1a0c45641e18366 0x130c4328799039a) (w 0x6cc25f84270052 0xf7426a402983c2 0x23404888ea8367 0x1a0e04687f283c3))) (q (q (w 0x252a37bc5150c01 0x2c2380c2e102fa 0xbcc318485b86da 0x217e048871290bb) (w 0x219639082270d61 0x2192459c1fb0452 0x16e42fe48658f7a 0x20ea4a4c6311203)) (q (w 0x123424980c90262 0x253e2b581aa9297 0xf5c1de83bb0122 0x252c24f84a1067e) (w 0x130c3ab88630df2 0x73410149518eb2 0x4cc3de873f12af 0x219c1ef815d0ec6)))) (q (q (q (w 0xf0c1de85670ade 0x19444a8808d0046 0x1d5c43181930caa 0x25463b087590986) (w 0xcfc1b083d709b5 0x21bc249849f0942 0x130c3ab8863004e 0x254637c89510eb2)) (q (w 0x255a4aec7bd040d 0x194438989578f7a 0xa9c3b349618caa 0x253e2b7894e939f) (w 0x1be44c8886f02b1 0x16444ae876293ef 0x6ac0d28501035e 0x64c37c86550ca2))) (q (q (w 0x204046809100de 0x27dc1db83ad10be 0x25443ac84c30eae 0x1d5c4fb83b70cb6) (w 0x25464a887590986 0x2576046802302b9 0x116422f8379067d 0x280e22c833e93ef)) (q (w 0x28362238443068a 0x57250ac86f02ad 0x101424b4a238916 0x5744588496944b) (w 0xd3c1e148b190de 0x15ac4224a278ad6 0x1d5c1eb886a908b 0x28a6250833e90d7))))) (q (q (q (q (w 0x28ae0118027088d 0xefa516c41b067d 0xef2517c0910ade 0x21b2518c01f004e) (w 0x1be44f8886d803e 0xd141dd49f192a2 0x1d5c04688ae9467 0x21b4251894a915f)) (q (w 0x255a51ac9510df2 0xcfc3b1876107aa 0x201c2b3856f10ce 0x8c0138a310786) (w 0xa40c986550ca2 0x101c45783fb0eae 0x27c451a875b0982 0x4cc4ae486792a2))) (q (q (w 0x13043ab88670e7e 0x572433ca350eb6 0x21bc4a783c30872 0x1d5c20388af10ce) (w 0x27c451a875b0982 0x1d92433c9510df2 0x4b40ae494f9372 0x3c4aec93312af)) (q (w 0x254437c821b00b6 0x6ac0d481af10ce 0x9c4a886f9069e 0x9c437815c93e3) (w 0x28740d54a318df2 0xcfc24f8490943b 0x16c1bd8a1d0696 0x21bc51884391266)))) (q (q (q (w 0x27c43ab84c10eb6 0x9c43389510df2 0x186c404876693e3 0x15a40d887610ec6) (w 0x6ac0d4836106c6 0x14141d9875f06b2 0x64c37c89f10cb2 0xece013834110ce)) (q (w 0xed41ac833906fd 0xcfa282c02700aa 0x110c22c87e31126 0x101c28285f10696) (w 0x3c260875b1266 0xecc1da80550eae 0x219c4a886f9004e 0x101c07984468767))) (q (q (w 0x15400783b312a2 0x25442f886f910ce 0x6ac09688308a0b 0x1be402a800f0a0a) (w 0x25420d5c86712a2 0x1be400781ab12ba 0x19642f88a1c8a0b 0x10fc24288169013)) (q (w 0xecc260875b08be 0x141402d880900b2 0x1be44a881ab10ce 0x20c62828867109e) (w 0x10fa427c4c1109d 0xdec19f83fb08b2 0xecc4a886f91012 0x1d6c418805b0356))))))) (q (q (q (q (q (q (w 0x21b44338505109e 0x14c20d5c6f912a2 0xece2c5858f0376 0x196a282c41d067d) (w 0x117c19f48098756 0xa9c394483188b2 0x219e1a88446909f 0x21b632a864d1315)) (q (w 0xcfa449c471067d 0x20c4220495186c2 0x27c6244815692bb 0x136250ec0cb0921) (w 0x27c60ad83ad13e2 0x28c62238407115d 0xed44f8802910c6 0x143a4f8c15b073a))) (q (q (w 0x6ac326863f0dee 0x137c4ea89588def 0x139c42786f70ebe 0xe3436087670ec2) (w 0x20c423184610eca 0xfdc20284850892 0x1be43268447088a 0x130c3ac84c10eb6)) (q (w 0x124237bc9f10eae 0x110c418884f8716 0x84437800f080e 0x56c02a86f90dee) (w 0x130c3ac84c10eb6 0x285237bc9f10eae 0x25660ad86f90042 0x27561c5848512b9)))) (q (q (q (w 0x27544ae838909b1 0x285421984d6942b 0x1d6437b895913aa 0x1d5c26084c30eb6) (w 0x20c426b443393e2 0x8140e687608def 0x22c39f87130f7a 0x1944249894b0266)) (q (w 0x1d8c03784330caa 0x56c26c83e307ca 0x27044a546f78dee 0x1bdc3ac84c30eae) (w 0x22bc0ad46f78866 0x1d6c22384c1080e 0x256637b802910c6 0xe44435841512b9))) (q (q (w 0x201c20a833e92bb 0xe444ae8029088e 0x1964518495d92b2 0x1d5c4ae83bd0776) (w 0x1304408495d8866 0x1ca24aec95912ba 0x1d7c3b187bd1396 0x217c040856b0ace)) (q (w 0xef41dd8a2f00de 0x130c3ab849f10d6 0x25644ae875910c6 0x217e21986550ca2) (w 0xc224acc4c51021 0x256426c495d84fe 0x1bdc1c8884892b3 0x1bde42f895906be))))) (q (q (q (q (w 0x10cc37c83511161 0x217c3ad84c10eae 0x2232219c6f710c6 0x1be449986f78262) (w 0x10cc3ad84c10eae 0x22c60cc84f690bf 0x217a4acc29d052d 0x16449949d58946)) (q (w 0x1be4202848d0922 0x24ca4f8c9d50866 0x124250ac4330df2 0x1642464a3193aa) (w 0x28564ea8a151462 0x193432389ff0a6d 0x1d843af84df0ca2 0x13540d583670a1e))) (q (q (w 0xdcc1bd833f09ce 0x217c37c81310926 0xfdc4f8876513aa 0xfec21984350872) (w 0x10cc37c8933142a 0x21b60cc886c90bf 0x14ba4eac27d0571 0x27c630a8619037e)) (q (w 0x28c24ffc1bb0c35 0x10ec37c80f510de 0x253a42fc43310be 0x6640e6875f0bda) (w 0x6ac51089610e26 0x54408987290ec2 0xf7c099873f0866 0x130c3ab83dd0ec6)))) (q (q (q (w 0x196c42f88630eb2 0x54426187570782 0x217c3ac886f004a 0x13620d5c4330df2) (w 0x218c24481ab0756 0x217c3ac84c30eae 0x124425f88108357 0x1be642f87590356)) (q (w 0x31445781ab02b1 0x217c3ac84c30df2 0x104c43541ab8866 0x9400e83bd09ae) (w 0x1d5c408894b091a 0x1d6426184bf0356 0x6ae219885f10c6 0x200a219c3d710d1))) (q (q (w 0x128c24646f98456 0x15bc04883c290bf 0x1ae635c800e90c7 0x21a619682850655) (w 0x21ae0c6818f04b2 0x2b412680410151 0x9fc194494b80ea 0x13924a7c80b04e2)) (q (w 0x98c4a949618ada 0x105426b4a1584be 0x6140074a318886 0xd942308874830b) (w 0x121c0c484d909ae 0x28d61fd840510de 0xcac19481b7057d 0xfa61f4833e946f)))))) (q (q (q (q (q (w 0x10d451cc4a309ad 0x56251aca3502ae 0xd7c19f4a3b80ea 0x127c32c84db087e) (w 0x28d425088310942 0xe241b28a02947b 0x28f424684d909ae 0x21ac43a4a03946a)) (q (w 0x121c26c883107c6 0x11842098157080a 0x13742d8487588be 0x111c43a8444946b) (w 0x56c04580790042 0x21d632c8a0301ea 0x280e26d839109ad 0x28f619c833d08fe))) (q (q (w 0xcfc20e854d0c59 0x29061158206947f 0x3040ad4a438d52 0xe2c1db837e948b) (w 0x56406284970922 0x291e004812d02ae 0x292621184c31059 0xca2525c2ef05b9)) (q (w 0x1e3a526c32d03da 0x19442b2878d0df2 0x66439746f98caa 0x1954328822b040e) (w 0x6643964a4f8f1e 0x7343bf4a518efa 0x1954328822b040a 0x1c5c099874300de)))) (q (q (q (w 0x108c03c86a70116 0x294e2618131148e 0x295626c836509ad 0x294c3c04a578946) (w 0x10743164a538986 0x1be4527878a94b3 0x1be63a287190d52 0xcfc1bf84130919)) (q (w 0x1be252dc3e3149f 0x291c416808b00f2 0x4c452d813300de 0x295c26c84d7102e) (w 0x4c452d8a5310ea 0x295c26c84d7102e 0x136237cca571096 0x1be41d88a538946))) (q (q (w 0x1224243885e8763 0x217c20984328df3 0x1be426c84d70756 0x1e3237cc3b102b2) (w 0x1c6242fc77f0986 0x1bea52dc7170986 0x1bee4ad80ed10e2 0x1034438c5bf0c59)) (q (w 0xe4c1c48a3d091a 0x1bec26c8a47067a 0x5640ad81310df2 0xd9452788750762) (w 0x56409884d909ae 0x1e2a1d8c6f90762 0x128c1d846f98332 0x1a9c11387168763))))) (q (q (q (q (w 0x185237dc8650ace 0xcfa43ac6590a56 0x13043cc40398072 0x31407b495b8efe) (w 0x293e24b8a25148f 0x133a52ec36106ad 0x17bc2214a5f879e 0x10842d74a61880a)) (q (w 0x2996174883494c7 0xc72533c61f0e3d 0x228a534c6490c72 0x113426548a38bce) (w 0x18c2535c6470c72 0x6fc30c4a6d8946 0xd842214a6f8c2a 0x9a40c14a71888e))) (q (q (w 0x125a134c2790b2e 0xf9426c4279909e 0xd9c1af85108b2f 0x123402c837e909f) (w 0x16ac2e74a738922 0x198418e4a758506 0x29e6332865694ef 0x164253dc24f0b19)) (q (w 0x17a430b4a7d8a36 0x11cc236833e94ff 0x224e23588929503 0xb621f4c3e307d1) (w 0x1802541c283051a 0x2a1e28b8a8588ae 0x2c405680150081 0x2a2e1a784469513)))) (q (q (q (w 0x286e2b78a1b043d 0x2a3602c8051077d 0xf02547c5d50cad 0x2040ad4a918102) (w 0x2a56070842e9527 0x10ba54bc07502a5 0x46c36b4a9981ba 0xf1c2674a9b82c6)) (q (w 0x2a7624c84ca878f 0x10ba54fc3030651 0x17ec3904aa18686 0x1f2628b87c88bf7) (w 0x1332551c16f0639 0x160c30a4aa5878a 0x17ee2fd871c954f 0x21ba554c05502b1))) (q (q (w 0x94221486f8dde 0x841dd4aab887e 0x113c4da4aad877e 0x2abe03580ac936b) (w 0x1644558c1bf0659 0x2ab2559c659049e 0xd6421f4ab587ba 0x20434e4ab79556)) (q (w 0xeec556835a9573 0x2af622484c69577 0x123255fc46109a9 0x131a560c397071a) (w 0x4cc3884ac38792 0xe5c1c984d4958b 0x2b2647d84ca958f 0x148c28581b10c35))))))))) (q (q (q (q (q (q (q (q (w 0x2b362f2870e9597 0x1424285802706ad 0x2b461a98512959f 0x1f7e28487df0a25) (w 0x24ca569c51b0c29 0x58c26546ef8dde 0x2b161888ac49267 0x198c38d884b10e1)) (q (w 0xcde340833695ab 0x2ae2340c1610639 0x3ac35d4ab982e2 0x3ae22484570886) (w 0x13d256bc137092d 0xc443884ad98686 0x2b76253862c95b7 0x136a56fc4b10c59))) (q (q (w 0x265a570c4d90836 0x212c3164997818e 0x2b962f6865a95c7 0x162a573c34f087d) (w 0x1440ad4ae98a36 0x2b143874aeb82ae 0x2bbe2fd872495db 0x1c92578c2a30641)) (q (w 0x139256acad50cba 0x5ec0d244e58302 0x139e0c084e6834b 0x76a13ac17f04e9) (w 0x5f40ef41db82fa 0x7760be81dc83bf 0x9ca0d4c17b0351 0x5fc138427382fe)))) (q (q (q (w 0x202e0bf880a84e3 0x782432c31710c9 0x5ec0d341e1810e 0x263e0be898e834f) (w 0x2b4a4b0c18112c1 0x17c45454ad38bd2 0x2b1618a8ac49517 0x16f21bbc33106ed)) (q (w 0x13b42a145bd89de 0xfe619983f88a87 0x1382271c17909c5 0x13ac28c417982f2) (w 0x13ae2b788f089c3 0x1fd228cc3170df5 0xbcc33e46fb8cc6 0x1fd60be897a8cfb))) (q (q (w 0x261a478c99f143d 0x5fc4a7497b810e 0x261e3318a5e929f 0x9a24cfc5e91595) (w 0xc4414d426989de 0x73e0ba81ce89df 0x132a50fc4bf085d 0x13042674a5f8cce)) (q (w 0x2bce33184c69597 0x2a1a4fcc17d13f1 0x113454a4a878cbe 0x2bd62f28656952b) (w 0x2268c66309a1 0x19d40c140018cde 0x60e33c81828cdf 0x19ca33ac6950d11))))) (q (q (q (q (w 0x1a1c00046738d0e 0xcde34383368003 0x3a0bdc17b001d 0x60400741898312) (w 0x5f60be800e8303 0x3a0bfc17f001d 0x1c0c0074187830e 0x1a1e385800e8cf3)) (q (w 0x3a344c709001d 0x1c3400746958daa 0x1c0e383800e8dab 0x642007c69b001d) (w 0x2c0c84007800e 0x3600681908017 0x5e20c8c33509c5 0x13a40c84179866a))) (q (q (w 0x5e627481788323 0x24b2271c41714e9 0x159c55a44e98726 0x1c1e2ec87dc8d37) (w 0x2a1a134c17704d1 0x179454a47098baa 0x1c362ac86568e17 0x13523eec3110e1d)) (q (w 0x1234539841d1012 0xcfc200849f0b5e 0x1c0bf480989ca 0xaa44ee492d8016) (w 0x29d61cb858e93bb 0x13641f183d10ae1 0x7407b4a878cb6 0x2ad63078326952b)))) (q (q (q (w 0x1c0257bc05703b9 0xc7a57cc0090192 0xdec2494afb8a32 0x2a1a57fc13315fb) (w 0x10b2404c8090942 0x2b543904a8781c2 0x2aea56ac39307c6 0xa9c4cc4b0186f2)) (q (w 0x107435d85b501c2 0x1744272884308da 0x1c942f787190e1e 0x2b1453984010bce) (w 0xcfc24f84010922 0xeca4ccc8090e1e 0x2b1440b4b038a8a 0xe2449a4ac58e1e))) (q (q (w 0x20244cc84a109b2 0x24d620a8a629013 0x26662d884170b6d 0x196a531c8f90cad) (w 0x156c32b4b058aca 0x2c262b5865a960f 0xe745394b0b8e2e 0xc72586c33f093e)) (q (w 0x2c345854b0f8552 0x1532586c8090bda 0x2c4e3188b1183ea 0x10045864adf95be) (w 0x940ad4b0d867e 0x2c5e52e8b158042 0x46c0ac804b028d 0x2c6e17f832a9633)))))) (q (q (q (q (q (w 0x52c05d828b01b1 0x165a58ec157028e 0x2bd43874b1f896e 0x2c8e02981dc9643) (w 0x56416d82e105de 0x2c9e4ce858e964b 0x23aa594c56515c9 0x2cae005800d000e)) (q (w 0xcac15882ab0492 0x152c57b4b2d8652 0x18cc597c2db05b2 0x28d612e8a349663) (w 0x18ca562c4a11589 0x188c32b4b3385e6 0x2b1438f81330e22 0x23e420287fd161a))) (q (q (w 0xe241f1848d0926 0x9523fecb0d0942 0x163c319851f03da 0x2b162b285450b16) (w 0x2c3459ac4a109b1 0x12323fec7fd166f 0x2afc2028b398712 0xe4c26c4abf8942)) (q (w 0x12843fe8b3b90e2 0x101452d47fd961a 0x12841c483d1091a 0x123420581e0967b) (w 0x296c2b58379077e 0x3d41aa8446967f 0x12341bd812d11d6 0x2cf459f840504f2)))) (q (q (q (w 0x17b458687fd0942 0xf7426c47fd9012 0x2c3456a8b369013 0x137c2ce47fd8ffa) (w 0x884171832a95ab 0x2cde2b3865a961b 0x2cf615682b31655 0xf023eec7dd0e21)) (q (w 0x2cfe02a800306b6 0x195a5a0c4170c61 0x7c0bd4b438aaa 0x2d1e0b58320968b) (w 0x17ea5a4c05511d5 0x212426b4b4b8b72 0x2d3e03c815a969b 0x2d342098aed0921))) (q (q (w 0x10aa576c849067e 0x137c29b4b5187ee 0x2d5630f865696a7 0x23aa5abc29d0641) (w 0x123424880c100b2 0x23aa5acc4431556 0x2d6e2458a8d155a 0x2c825aec6210cad)) (q (w 0x2c8638f88f90c3e 0x1c64590880914e5 0x2bb45a684590826 0x1ff43918849067e) (w 0x14cc0dd8ab095db 0x196c01185f30a1a 0x27743894b2182b6 0xea434e815f1642))))) (q (q (q (q (w 0x13641ef83dd0756 0xeae52d87250ffa 0x1b5a4eec98502b5 0x23ac38881e10756) (w 0x4cc096811f09ce 0x123424888e50d76 0x1164209846d14b6 0xcfc3fe8aed09ae)) (q (w 0x3740ad43ab9092 0xca40f6825895db 0xbbc1954b21865a 0x11ac5a64b5f8492) (w 0x18621d5c33f0756 0x2c4c3164b4d96ae 0x135a5b0c5c916af 0x17243164b6388d6))) (q (q (w 0x2c1e583871e96cb 0x2d9e0ab80fd028d 0x111a5b4c2210655 0x5a452f4b6b8042) (w 0x2db61e584c894bf 0x110a561cac30e41 0x12f419f4b6f81de 0x19c43474b718976)) (q (w 0x296620d8a588d1f 0x5bc35d4b7393e6 0x2dde08c88ea96eb 0x14225bcc3030655) (w 0xd2c2b285f10a3a 0x2df6129832a96f7 0x1a7436b8b7f8606 0x5bc0b681630e26)))) (q (q (q (w 0xac41558b2a9703 0x163c1b3858c9707 0x2e1e0778444970b 0x16ba5c4c2530b21) (w 0x2e2e2f785c507fa 0xdfa5c6c5c70b61 0x3144754b8f871a 0x124c0ab805500f2)) (q (w 0x2caa5c8c1590922 0xcb45c9c2fd049a 0x1c4c34e884d0652 0x16ba5cac16902ce) (w 0xfe25cbc42d07ee 0xfe62cf859d0172 0x2e661aa80f1088d 0xe941d0804706ed))) (q (q (w 0x1c4c5c186ba86ef 0x2e0e0b48163172a 0x1c9458385d90e1d 0xe1c1c18536960f) (w 0x10142f78b588707 0x2d660d781a4870f 0x1c8a021c0430cd1 0x173a5cdcb0714ce)) (q (w 0xd8c2854b9d8506 0xf245794b9f8a26 0x133a5d1c7211743 0x26c43884ba58792) (w 0x7725d3c71f0c46 0x2c1a5d4c2e105ee 0x16ac5d44ba7974e 0x122c1c6862d0c66))))))) (q (q (q (q (q (q (w 0x4cc2494ba986fe 0x188c3888ba91757 0xbcc16e4ba98e3e 0x4dc5548492975b) (w 0x1c7c31187111752 0x2e6c5d38b07073a 0x18c42d582da974f 0x12645828ac29753)) (q (w 0x2e6c47d85ed174e 0x2ebe311871e974f 0xd0c3218a9902ad 0x1c745d787110266) (w 0x2c1c38c88fb174e 0x17c41aa84449533 0x2ec613f8274974f 0x23aa5d9c2e105ba))) (q (q (w 0x10144d84bb581ea 0x2ee61688632976f 0x2e6c5d78bb70e21 0x132a5dbca99160e) (w 0x10fc23386bb1702 0xb72233c5ef0932 0x18a409b8a2500b6 0x13942db85af100a)) (q (w 0x10142f7834d0696 0x10fc22484669777 0x17bc20289ed1776 0x126455e843e88cf) (w 0x1efa55ec3c90bde 0x23ac09b8a2506e6 0xd041a68ac301d6 0x1c841e489ed157a)))) (q (q (q (w 0x2e6c20285ef08ce 0x2edc24c8baf0e22 0x3ae54c8b070e4a 0xd3624980c90819) (w 0x164a233c3e909b1 0x32c57c47bf8a7e 0x44255ec40d1533 0x238e194810f11c6)) (q (w 0x2b0e233845909ad 0x124a57cc3f70b41 0x240648b0786fe 0x1ff25d7ca73081a) (w 0x3ac38d8b9b14ae 0x44405d80da81d7 0xbdc5954b9b821e 0x2eee2f4865a976f))) (q (q (w 0x2e9a5dec2530659 0xf242664bbf81ea 0x1d40b6869c9783 0x20a40ac86ef0d76) (w 0x19da414c71902ae 0x1c3a1bbc3770852 0x156c32b84298bbe 0x47c5c84bc38e3e)) (q (w 0x2f0e5e187229723 0x6925e2c06f02b1 0x15143164bc7804e 0x142c5e385089793) (w 0x5a44268712978f 0x32c13a4b839706 0x1c8c5338bc29797 0x2f36292833e9787))))) (q (q (q (q (w 0x2f3e232845b067d 0x2b3a5e8c5210a11 0xcfa567c50906c2 0xcb25e9c47708de) (w 0xe443e24bd5856a 0xd3424647c58836 0x2f5e1428b2a869b 0x12425ecc2b50c35)) (q (w 0xbd43184bdb8246 0x31c13a4bdd8b96 0x2caa5efc2d905ba 0x2dd43894be18b96) (w 0xcec19e83aa96eb 0xc141838b2a8757 0x2f961b1843e97c7 0x1c3a5f3c99f178d))) (q (q (w 0x196a5f4c71d0bc6 0x102c2db4beb8bce 0x1524125859297db 0x2fc60fa863097df) (w 0x1b5c18081690e25 0x2fce1428be31656 0x16bc390851b09c9 0x11242f3860d1742)) (q (w 0x16bc59484e497eb 0x2fbc5954bf78bce 0xf2c2c9869d04a2 0x2fdc2e184c7078a) (w 0x11245fa8ba10e42 0x10140758bcf1582 0x12ac4384ba19786 0x2e8e28d8ba297eb)))) (q (q (q (w 0x2e84566cacd0e31 0x11245d14ba18e36 0x10145608bce9747 0x1b5c5ca84ce97f3) (w 0x148c3908be30792 0x2e5622486130a36 0x12644388bf91599 0x2e865e180eb1742)) (q (w 0x27b25fdc391067d 0x2f961c3840517ca 0x2e842df8615159a 0x2b360758bc30bce) (w 0x13941a18b510b5d 0x2fe45fa4b518e3a 0xabc5954ba1979e 0x164435d854704a2))) (q (q (w 0x1a742b28b810b16 0xf141e483cb0e42 0x2e8c30b84c70996 0x16fc224871b0bce) (w 0x1aea5d1c0eb1786 0x2cac38982b71546 0x185c14e8285167a 0x18c417181f5172a)) (q (w 0x179c5d1849910e2 0x3ac5e185bf0e36 0x16fc5d0871916a2 0x3ac5e185e70892) (w 0xabc5ba4aa3959a 0x562566cb2b167a 0x2fcc18e4b518252 0x13325bac29d05c6)))))) (q (q (q (q (q (w 0x12bc36b8b9582d2 0xad43898b750c62 0x1c64263844d0d76 0x29bc38d83c917ca) (w 0x2a8c2df86150c32 0x2dd60758bc30bce 0x2eda5d1c5470c5d 0x15144384bb7850a)) (q (w 0x10044f68be5867e 0x149427285af17eb 0x18545ba87210a36 0x2f0c2f38aa30b7e) (w 0x7d45eb4b7581d6 0x2dd424c88710c62 0x2a8c2df8a6f0c32 0x2a8e0758bc30bce))) (q (q (w 0x13525bac2ef064d 0x18541b38bd78946 0x1ff423885e70b7e 0x3ae55180eb1786) (w 0x14ba551c08102b1 0xd3c284452f8376 0x1bbc0ad4bc38ad6 0x20a434e8a9b0102)) (q (w 0x47c55146ef82da 0x5b436b869d1053 0xd8455d4a9b82c6 0x109c3774bf98776) (w 0x2ff61bc834c8ddf 0x1f861a887e10889 0x2ffe19d85c913e1 0x23aa600c417067d)))) (q (q (q (w 0xcfa601c07d00ee 0x11345434c058b92 0x2c2e0758b0a950f 0x2ff25b0cb61067d) (w 0x2d9419f4c07867a 0x59c2664b6593da 0x1c3630f870c9813 0x303638e8c0b8e3e)) (q (w 0x10a639184291616 0x21143f08b490781 0x2dc42494b49869e 0x30460dc8b9a981f) (w 0x7825c8c4af1721 0x17a46064c1381d2 0x305639184290ba2 0xd3c5a480c50889))) (q (q (w 0x14c1df4b4995ce 0x2d6e0648b5a982f 0xf0460cc01f0349 0x306e0da834f0ad6) (w 0x2caa60ec5d314c5 0x91c5c94c1f85fa 0x307a5c9c32d0652 0xbcc16c4c1f8602)) (q (w 0x174c2f88c0c9843 0x10a43918c150e4a 0xa745c989a8981b 0x308e60f86309727) (w 0x30965968ab3183d 0x564341805916ed 0x5a455c86d7077e 0xf1435d8c250e26))))) (q (q (q (q (w 0x307426584c71702 0x1c9439180eb0e2e 0x303447d84290cb2 0x1c8c533871b182a) (w 0x2d2423486ba8853 0x2a2533c56b0dde 0x10243178c0303ee 0x16bc5668bf306de)) (q (w 0x186430a8a6f13e2 0x299c34e846909ca 0x1bbc1e283cf0d76 0x3ac38b84cb098e) (w 0x10a439285bf0e42 0xe2c51646ef8e36 0x1214589887094cf 0xef255cc5bf06f2))) (q (q (w 0x32c6018ab90fd2 0x17842d785b107ee 0x1a74585871d09ca 0x1c6426383c5079e) (w 0x1c5c39285bf0dde 0x1c84214871b01d6 0x13945a585ae8ddf 0xcac123867c9573)) (q (w 0x2ae2566c2f30652 0x16e45cb4ab9880a 0x2bb438e85d50bf6 0x131c1e7869d0102) (w 0x2c2c55c871909ca 0x1c6c07587170dde 0xa522fdc7210852 0x2c2c5f446ef853a)))) (q (q (q (w 0x2edc50086309573 0x203c53186230e22 0x16bc2d8827d1656 0x1c7c55c8b0b09ca) (w 0x1c942df861914de 0x28062fd84490852 0x23ec3dc8a0b070d 0x17ec2248a010bea)) (q (w 0x10a438d80eb0e2e 0x1ee61c6858a8bf7 0xf4c2b3851b108a 0x26de1e989b69403) (w 0x2112505c3d91465 0xcf423c4a3386f2 0x1640ac4a638672 0x2cdc38b4ab98786))) (q (q (w 0x9c22fdc5fb01d6 0x147c53d4b1384fe 0x17bc2f38ac89693 0x1a745c986009593) (w 0x17bc47d85d1079e 0x17b438e87210a2e 0x1c8457985e70e4a 0x2bce2f385ef11f6)) (q (w 0x1c4c36b83031659 0x2e0435d817102ce 0x5a45c886d6965b 0x1a741f08c250e26) (w 0x2b245c086bb165a 0x1c5c21485fb15e6 0xfa214c71b01d6 0xd4c1e140a18142)))))))) (q (q (q (q (q (q (q (w 0x2b2620184908bf7 0x2bce2f4851b178d 0x74429e4b2d933e 0x2d2e06e815683a3) (w 0x7841e14b77885a 0x2e4e2058bda9723 0x2b9a5cbc1e10781 0xd3c2f88445018a)) (q (w 0x3240608a8a97b7 0x14241b587de97d3 0x16862dc85a08fbf 0x2fce19e854513e5) (w 0x17a429182b70c35 0x17c451581a49807 0xcfc1bc8b90981b 0x15ac60683fb080e))) (q (q (w 0x306c0da8367069e 0xd3c2738bc30a26 0x3ac38b856b0be2 0x15ac1a38bd09723) (w 0x303609681e097a3 0x21bc1a987ed0781 0x12442b5871b181a 0x1c5c214849907ee)) (q (w 0x30345bb486f81d6 0x1c5c2b583c10e2e 0x2e4438c85dd01d6 0x17743f4886f0e46) (w 0x21bc3918b910e32 0x2c223f4c71b0fda 0x2e443f488fb0bd2 0x1fa607587170e36)))) (q (q (q (w 0x1fa438e85db1815 0xe4c58847e98e46 0x2bba437c6310c5a 0x1532577c5b90b7e) (w 0x2fa45da4b11867a 0x3d42234b779516 0x120c063834511d6 0x2ddc2728b8b0b6e)) (q (w 0x239424883790faa 0xe1c2028ba1091a 0x1fa421484990bde 0x12321c3c0eb0e2e) (w 0x120e1bc885116b6 0x2c2a5bbc5ed1611 0x120a585c7e90bda 0xb4458944838726))) (q (q (w 0x2e4624885b5018e 0xdf44758349172d 0x102c5ad833f0926 0x1c5c2418b910802) (w 0x1fb4316863101d6 0x139421484990e36 0x3082241cb0b0fd2 0x17fc14e89a90fea)) (q (w 0x239432b86230e22 0x126432d85a70b52 0x156407587170852 0xe1c38c85e10e3e) (w 0x1c942dc8b0b0e3a 0x120e3f484830b7e 0xad45db81f50611 0x1aec3188be3055e))))) (q (q (q (q (w 0x16fc4388a6f0c32 0x112447d844d0bce 0x188c16547ed8e32 0x214408982d10e22) (w 0xb8c0fa825d0a9a 0x1c5c31686310b62 0x159c577871f01d6 0x1fb424184e50cb2)) (q (w 0x1c5c3f483871616 0x10a424c871b01d6 0x25e46098156870f 0x2a6c35d8483823e) (w 0x1fb63ea8b868fd3 0x196a3fac11902a9 0x1fa436b48fb8ba2 0x1c6c07587171706))) (q (q (w 0xe1e1c384290932 0xd32214c4a509b1 0x1fa644984610942 0xe1c1d5843314a5) (w 0x1862075c0eb0e2e 0x183461143878b96 0x172c31843ab8a4e 0x151c1278b2b183e)) (q (w 0xeae1d5858b0b22 0xcfc60f83970c5d 0x106c1b585270c1a 0x18c42a28c049353) (w 0x14942938c1f0c66 0x2cac2e5861c9537 0x16442a3824f167a 0x9245f04aef8b16)))) (q (q (q (w 0x2c2e60f858f0c5e 0x151c2c28b3d064d 0x2bbc2938c1f1616 0x18cc53d8c1e95df) (w 0x18bc210833e9617 0x149c54d8c1f0722 0x18ba5adc3670b06 0x92460f8b2b0b96)) (q (w 0xc9a5c1c58d14f6 0x2ad43174b878c4e 0x149c2bb857f183e 0x2cac2e58616956b) (w 0x2e46124824f167a 0x151c59e8b870c2d 0x1f1430a4b879722 0x11c44254b978c5a))) (q (q (w 0x196a5dac4db09b2 0x18725dbc62d0c0a 0x18c25f0c625167a 0x171c3174be38b8e) (w 0xcfc1cb858a97d3 0x18741598c1e9817 0x196a606cb5b0c62 0x2e1c2c94c138bd6)) (q (w 0x305632c8b879722 0x1a721d5c3ab1536 0x1c4c2248b8916da 0x11dc35d8b810cce) (w 0x198c390865f0e4a 0x12644f689a9182a 0x1c9433387130756 0x2db633187210cbe)))))) (q (q (q (q (q (w 0xcfc5c0c41314e5 0x2b5260ac5451713 0x123438e871f07ee 0xe242b287230b72) (w 0x2d945c188710c5a 0xd943e28b5b182a 0x1c4c392872116da 0x18e4333865f0cc6)) (q (w 0x2db638b80eb0c76 0x2dca60dc0cb0819 0x305625187fd182a 0x30765b68a530e35) (w 0x118423583890699 0x19743904c239126 0x1ff46118725182a 0x1c6c2518c1d06ca))) (q (q (w 0x1c725b6c0eb16da 0x17a460ac72316a6 0x2e4429f83730bce 0xd8447b858b0776) (w 0xeac38f89ed1352 0x198c38987210ace 0xeae31e86390cce 0x11ac25187fd17f9)) (q (w 0x1c6c238889308c2 0xeae5b680eb0756 0x30523fec3d11125 0x123453f837317ee) (w 0x1c7c20e8413167a 0x2d9419f853f0a8e 0x1c4c39083d31536 0x1ff438d86670cc6)))) (q (q (q (w 0x18e41d583650f8a 0xeae5b680eb0c7a 0x1c844d4c4a31011 0x1c9432f865d0e36) (w 0xeae0758b6d0756 0x2bbc32c8ab5170d 0x198c38987250e42 0x1c6a54dc6670cbe)) (q (w 0x3ac54d8ab589b6 0x127c26b4aef8756 0x2e1e159861a96db 0x18cc5858c1f0cb2) (w 0x2cf44708bae9617 0x172458585450a8e 0x23865ad8c0d0b7e 0x1c8c1af8927087d))) (q (q (w 0x1c6422684c8924f 0x1c7c39184df124e 0x15942dc85bf0e3a 0x2f6432d86150d76) (w 0x2d6c1e2863b0c72 0x12bc36b81670932 0x23844f683ed0d3a 0x2bbc1d586670e26)) (q (w 0x1c6c07586630e42 0x2e0c2a38be08993 0x2d6c47084c90cb2 0x199c33187130e42) (w 0x2bbc1d580eb0e36 0x1a761d58a388993 0x1a7438d44c98992 0x3ac26487250cbe))))) (q (q (q (q (w 0xcfc2e48c0c8993 0x1c841e983d913da 0x199c3318a9b0e26 0x10ca38ecab50d3b) (w 0x1a7438d871d16da 0x1c6c40f87208d3b 0x1a74392865f0cba 0x3ae07583ab0992)) (q (w 0x1514316860d0b15 0x132614483288757 0x56234ec1f10c5d 0x1c7e03a871d8262) (w 0x5ea1c7c38f00d1 0x124a390c023018a 0x156c39648e1953a 0x46443d49278e6e))) (q (q (w 0x2a7609987269537 0x2ad636c8a650e4d 0x125a577c6fb0d79 0x2c2e2038447076a) (w 0x1af2154c2a90e79 0x15c0be4b5b81de 0x221422b8b5a96db 0x8725adc4c50e7a)) (q (w 0x104c3f24b838482 0x2e464338351088a 0x133a54dc11b1535 0xc7a5ecc44d097e) (w 0x8943374be18452 0x12cc19f4bfd8446 0x176c5ae4c0d896e 0x3056099849696bb)))) (q (q (q (w 0x3076006800b10f5 0xb7260fc3cb0d3d 0x156c39b4c238252 0x309e59484e6984b) (w 0x83c2864c298a12 0x30a42f687e509ce 0x15742ac870f0e6a 0xcec2a7873711ee)) (q (w 0x3094396836106d6 0x7c1078b58984b 0x1544612873896b3 0x20bc1e04c258e6e) (w 0x156c396855d0a9e 0x90c10c4c298e6e 0x30b60038c1c9857 0x21ea617c5010431))) (q (q (w 0x104c2d74c318cf6 0x1ec10e4c33883a 0x30d6122821a80f7 0x111c07a80f310f5) (w 0x3a40ae4c378be2 0x1fcc43d4c39825a 0x2eec24047f39872 0x218c1be8c370fe6)) (q (w 0x1574387854f105e 0x104c1ee85590e6a 0x154439c83d3067e 0x156c3968c251852) (w 0x2fdc27344818e6e 0x1fce28d85e90a12 0xf4c19f841311c9 0x2241df87c5184a))))))) (q (q (q (q (q (q (w 0x154439b4bf78a9e 0x87a5fbcbf70e72 0x18c2614ca1b0352 0xdf45fb4c3784fe) (w 0x1c3c2ae873697ef 0x4b42484bf797ee 0x28a620d8a289877 0x30f610e898f043d)) (q (w 0x1cd41a98c3b10f5 0x12045fb87370ab2 0x30941bc833f0826 0x124c064848c987f) (w 0xd4c43d8c3f1883 0x120439b85590e6a 0xd4e61289ed17ee 0xd5a5fbc19f0a15))) (q (q (w 0x309432d85f1162a 0xd4c396855f0e6a 0x12421a9c54f0902 0xf02240c41b0826) (w 0x31448d4b158122 0x13942da85f2984b 0x4bc095887a987f 0x31161ef84d89887)) (q (w 0xcb2623ca9b1545 0x312e1268c498562 0x307617f82fb1839 0xd6c2f48b5b143d) (w 0x2a341e183db0682 0x3a4397887b00b2 0x5640ad882501ba 0x1b640b186bd0102)))) (q (q (q (w 0x311e32c85d1188e 0xbec626c2ab0651 0x2c6e1238b1a989f 0x1b62623c683188d) (w 0x311c35e81631052 0x314613782da988f 0x2a34060802510f5 0x2040ac815b0782)) (q (w 0x311c39883df0cb2 0xf041c58950988f 0x22124a8c659077e 0xca2629c5e90be2) (w 0x11344f24c5585f6 0x20c10e49e588ae 0x316628381a898af 0x316e0a580bd029d))) (q (q (w 0x2c40e0836f1511 0x7b40f8863298bb 0x9421e80f698bf 0x31860da81a8887b) (w 0x2fb643d880517d9 0x30b2631c19f0431 0xb62632c2ef05da 0x163a633c2dd018e)) (q (w 0x1fc60f4c6983da 0x1cb260fc70f105e 0xf3c1e4869f0102 0x5240f9806898d7) (w 0xf3434f4c6d828e 0x2a3443d4c6f8e72 0xac46164c718182 0xeb41b84c738556))))) (q (q (q (q (w 0x12ac24b837f076a 0xcfa63ac49113da 0x173a63bc851068e 0x196a63cc5a7082e) (w 0x73429c4c7b8052 0xd4403e83bc98fb 0x32064f6849098ff 0x1112641c28304e9)) (q (w 0x5fa642c43f0e42 0x1242643c0c3003a 0x73429e4c898836 0x62c11c88f29917) (w 0x323e0288492991b 0x125a485c2a31215 0xe241f84c91825a 0x3226644833e9927))) (q (q (w 0xc724abc0f312ad 0x195431f8c958546 0xa8c14b4c9785d2 0x326e07a883c9933) (w 0x2fea64ec0c302fd 0xd7c24b8493082a 0x6a40c581de97f7 0x9c264fcc3d1852)) (q (w 0x32862db85af0506 0x327e6148057193d 0x328e10f80571879 0x20561e088150889) (w 0xd461a8886710c6 0x56407a81311389 0x32964e4895702b6 0x214045893d1389)))) (q (q (q (w 0xd62653c9c9194a 0x32a6223844306c2 0x16da655c4050b6d 0x32b620285af0506) (w 0x101465682710b6d 0x31ec2b78ca6995b 0x32be0ec8bb2994f 0x326632686551931)) (q (w 0x32c6098812d1389 0xa6a644c2791911 0x5ec10f4cb38326 0x3d41a84cb582fa) (w 0x30a21a8c56f0122 0xf041df834f00b6 0x21c55c4cb78ade 0x144c0da81a49573))) (q (q (w 0x7343cc4cb98a12 0x32f61a084f89977 0x299264bc161192d 0x262265fc22702ca) (w 0x32ec3a349898262 0x1b241518b469977 0x195431f815701d2 0xe7404688570e62)) (q (w 0x1c6c04086ab044e 0x241a42bc159194e 0x325c36449078ad6 0x1b8c046815b01da) (w 0x4cc08f89890e8e 0x1aaa42bc8570e62 0x1d1c3718079197e 0x18fc099811f1962)))))) (q (q (q (q (w 0x32625a3cca70e36 0x14c51289ab1386 0x26b436489c500aa 0x37407a80ef01e6) (w 0x27246528b4702ae 0xbb413a485790ae 0x256a4e1c2dd05c2 0x279c4ad4b479006)) (q (w 0x1eec3cd865b0aca 0x1bc653871b0052 0x270c3a38075135a 0x27140298055144a) (w 0x55c0798ca501ea 0x279e42b875b1392 0x1c6c3288655168d 0x270c3a389e7194e))) (q (q (w 0x271402a8053144a 0x27240ab80f501e6 0x215c3ad8ca500de 0x25a44fe89ac93cf) (w 0x1eec3cd865b0aca 0x1d1c0378ca70e36 0xa465880790266 0x7341028ca513ce)) (q (w 0x329c38d86510caa 0x279c099874700de 0x1e7a4d6c799194a 0x240c436834d118a) (w 0x21b6653871b0052 0x2664481c9b90f39 0x21b41ed83d5067e 0x7340898029090e)))) (q (q (q (w 0x21b63cb8ca70e36 0x139443685b71205 0xef42b3856b129e 0x26b439880290786) (w 0x73409681330226 0x1e64653871b1282 0x1b2407a802501ba 0x56c0ac898901da)) (q (w 0x2842436c8570eb6 0x15ac4a784e50b6e 0x1cc4653871b0052 0x4cc0898799135a) (w 0x564436848b025a 0xa432d88570eb6 0x31ec1db849690af 0x20f44c48157018a))) (q (w 0x26b442b8087011a 0x6644a3883e90af 0x5fc3818679164a 0x1bc04381e10ad6) (w 0x436c157003a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(20,16577724511),(28,954875282531164297),(33,14352192925980401221638),(61,8781442908838572466311),(80,7379494858986439647366),(117,95663820357678),(158,954867036932235413),(159,121508115734677),(161,121508719665298),(188,194620672491619),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,194621209362531),(210,95668787273862),(211,126456253759655),(212,126455112851590),(213,12885680192),(217,1085491220020134095),(231,2170465435547780508135207559380998),(232,36876296263881447094837259),(237,102266259734699),(238,95669055742090),(239,102266125508746),(240,113809252540462),(308,37178785752499914044407826),(312,102266662445202),(313,133053390684339),(314,133052988022930),(316,14094540954),(340,1116928445541433369),(350,136352328261784),(352,136351858401432),(411,14942313105852063088706),(422,1089992070465749194),(424,1108003719726096519),(425,14563532854),(443,149741855744630792542147543385095925186626),(449,4501501008774590865485),(451,1121531561642492085),(455,914325292021031050),(469,75264524673631866286899405),(472,131406740594783),(473,74962293218737005958660296),(483,38689205319405182030258208),(500,132506252378321),(506,14832722062),(508,836884343148369394202361643092),(529,927821796849270862),(532,15101198493),(537,123709286916303),(539,4169392028464300826638),(542,1112498519569260690),(563,132506252443860),(574,6973445756352802979872),(576,14564368538),(577,113809990819886),(612,134703127953589),(616,4169401060405654323217),(624,13282155690358707970088),(625,136355885244595),(626,1884387),(627,1982691),(628,130306155094188),(629,932347939015483531),(631,4353697344013394558998),(642,134704738697416),(652,8818327372738400362545),(663,1080992019110232241),(673,1639371844329504812),(715,123709823754385),(720,9039454100151123722290),(734,1675405039931916340),(765,8781690624412679782535),(820,14351864145614343323654),(821,71939572733228475556675718),(822,963869287847886934),(823,14315123789751604543522),(824,15089887040847405711394),(825,3318039),(826,3187043),(827,14315123807345938333762),(828,1035908187906162790),(829,14765154446),(830,869297544836251801),(831,8265010638717283205166),(832,38688024583653881836445721),(833,13892788359),(834,3187027),(835,1089951383434608754),(836,1080944184179867760),(839,13466573562360965169186),(842,702641815480746012),(845,1085491219147604103),(846,134153036505261),(860,684627416971264024),(874,1116972981198831736),(887,6825826766117115674662),(889,1008886590477164598),(891,1695883),(892,8486466091509342396455),(893,4169401061505165893649),(895,1532054),(896,842270998531358858),(897,80273610948714),(899,544971292731129894),(900,4464621029226963206169),(901,3579091736498079719449),(902,38689980177242316977455166),(910,1163403),(911,1187979),(912,116009685147786),(988,8892402627796627202251),(989,8264925050529462878257),(990,864786795631353905),(991,1085495067505197165),(992,508960089509019718),(993,126457662546031),(994,14832836817),(995,1071970524325290126),(996,4464621033075656900678),(997,131956831797359),(998,38688024583651682209234961),(999,35667370426252419142180911),(1000,9150621011627119288416),(1001,9150666047626010296409),(1002,119311441690777),(1003,11677474879),(1004,38690090871222504912330807),(1005,38690127764709004070862910),(1006,102266258841646),(1007,614092617278964055144870387910),(1008,74357719529374510963351687),(1009,119311240405195),(1010,8781627576767011668110),(1011,116562259992721),(1012,9187568543526802849994),(1013,33249260347934903160397866),(1014,1108003719524958361),(1015,38689795484596856347287584),(1016,1204366),(1017,75264635367617003970511046),(1018,86321730314382),(1019,12482781247),(1020,136354878636151),(1021,131956831281259),(1022,1121520016837714127),(1023,16644751479),(1024,16644882551),(1025,33249407921889691860066318),(1026,1094477525801844870),(1027,1108003719860527254),(1028,132506252443855),(1029,102266997989522),(1030,134153036472491),(1031,16375980203),(1032,121508920557632),(1033,990898031430942860),(1034,4990062086944559027944035955425422),(1035,15101296794),(1036,9187586561773468582041),(1037,1121531563454644402),(1038,123709622001783),(1039,132506252411087),(1040,9187586568372283441353),(1041,15973802199),(1042,14429659278),(1043,14429667481),(1044,13892821137),(1045,13892968602),(1046,963850593868234838),(1047,78620316319790),(1048,123709622509772),(1049,657604169670508590),(1050,4722659249834732945440),(1051,132506252411081),(1052,1008911882130563130),(1053,864771402066083904),(1054,1008886590141939808),(1055,837749804301860922),(1056,123709890896079),(1057,15101264079),(1058,1040449725382910154),(1059,15101190297),(1060,123709890855112),(1061,15101305032),(1062,14765531309),(1063,9076870067984033980582),(1064,13893214362),(1065,133605160050886),(1066,1843354),(1067,15033172063),(1068,8265105195616082903135),(1069,8006823787225169404044),(1070,134155184119995),(1071,117661569466463),(1072,6825826766117115576342),(1073,113813011087535),(1074,1080959577744744497),(1075,9076766473647597731975),(1076,12953493680),(1077,1080970025589129360),(1078,4848008460786104335735326459551799),(1079,134156526518481),(1080,136905507045596),(1081,134155184251085),(1082,9187577558422571786409),(1083,136353267245134),(1084,117660630048832),(1085,80273610948662),(1086,106115489980589),(1087,12953444525),(1088,1117010368217661497),(1089,14832795848),(1090,1117015867252219958),(1091,9187586568370538348697),(1092,1117015865775882297),(1093,113811198787734),(1094,13892796555),(1095,13893066891),(1096,123705326420022),(1097,136904298930380),(1098,7121294494496553648182),(1099,1071970522580246698),(1100,58337533818464525743546426),(1101,11745312907),(1102,7084238848719030050874),(1103,10336018579),(1104,12550611091),(1105,136905506881720),(1106,103366643761291),(1107,869297544769192109),(1108,106115422896282),(1109,12550586510),(1110,1008923976758190138),(1111,864771402401169472),(1112,35667370430758769427669039),(1113,1080943079768596527),(1114,96217603424395),(1115,864786790262235191),(1116,105562713473087),(1117,123158187999295),(1118,136352327721024),(1119,136354475204704),(1120,16510476463),(1121,1085473625686343855),(1122,1121531563454775474),(1123,684625763676569624),(1124,1228947),(1125,15101214874),(1126,136905507012824),(1127,136352327802993),(1128,9187528005075795230806),(1129,136355549806721),(1130,136354475802753),(1131,74357830308926940444483753),(1132,136354475286582),(1133,123708951339183),(1134,132504104698029),(1135,16174817453),(1136,61056436064227560790884384),(1137,8154433764214355206280),(1138,120960373612683),(1139,8929061886975671803965),(1140,927847088032440384),(1141,783706608773414958),(1142,1117019166458519654),(1143,8781492448984833310859),(1144,9113727496545490886798),(1145,74962293218737005958398120),(1146,16107036775),(1147,1085498366644265136),(1148,16107552879),(1149,1949815),(1150,123152752181295),(1151,123156980162656),(1152,9039481123398356893752),(1154,1112523810752897176),(1155,1040445877024571527),(1156,8892402614052262035598),(1157,28714386540300845317300241),(1158,10335445067),(1159,38690090871222504845148185),(1160,36876480528639309231087642),(1161,12617998514),(1162,71939794175231497467723872),(1163,14429937817),(1164,136352328261805),(1165,115462546604170),(1166,945852139351171210),(1167,11476877451),(1168,38689205188786497910145053),(1169,134706013839548),(1170,14429667475),(1171,13825335350),(1172,8781695141208057757735),(1173,36876591452328370553446455),(1174,810746350761476242),(1175,6604483882421530288226),(1176,6530642832140206948366),(1177,38689205319407381657133081),(1178,1108019114164330709),(1179,135797337276502),(1180,102816753819802),(1181,1532046),(1182,1761427),(1183,35667554709024130031992854),(1185,7896039728446677811286),(1186,33249407921889691792883726),(1188,66497856631103600076849208),(1189,515043509754826765136007618694),(1190,6604465837232668205094),(1191,106115355795602),(1192,74659323799481612492202126),(1193,2028404384168011861222355525255174),(1194,12550815914),(1195,14429610126),(1196,6825826766117115674646),(1197,123159127605343),(1198,7084401006900636123292),(1199,1117028512710705267),(1200,16040878255),(1201,977380085656101010),(1202,977373487780929670),(1203,10335936647),(1204,1035951073422786655),(1205,135797739929686),(1206,1116998267818156087),(1207,7489927593561005318242),(1208,136905774481494),(1209,135797740027990),(1210,135797337145398),(1211,117657945956491),(1212,1286286),(1213,117661636952203),(1214,38690090776633718060875801),(1215,8892402629997193986249),(1216,36876480744838482845556778),(1217,963854992854335627),(1218,8781587041617827709063),(1219,4169401061505165950993),(1220,123155705282656),(1221,36574359754197344006119446),(1222,14765490285),(1223,102266461053066),(1224,11208343687),(1225,5030567478075590503226951418216480),(1226,9113529338161618075786),(1227,1466515),(1228,1108019114164265138),(1229,6973445756352803045408),(1230,6530723898583773806624),(1231,9187550532427432263849),(1232,1116976274834137143),(1233,36876480744837932821069866),(1234,14429569159),(1235,9150422825756194070571),(1236,16175079631),(1237,1089994268951330911),(1239,1112507319017750670),(1240,14765670587),(1241,35667111987164711735386134),(1242,38690090871222504845139993),(1243,132505379938511),(1244,4243179011357081419802),(1245,33249260347934903093248014),(1246,554661822215434069496056717367),(1247,14161232019),(1248,13892763783),(1249,8929093429219252453522),(1250,8265069166818728394847),(1251,1654931),(1252,123159665295455),(1253,33249260347934903160397838),(1254,38690090632502035633012768),(1255,9150449786876590481433),(1256,35667111987164711735410735),(1257,9039454100151123853362),(1258,864792845294567576),(1259,1071952928111419431),(1260,8781546492180361756807),(1261,38688024583653332080656413),(1262,1071971074416164999),(1263,35667554709024130099240998),(1264,9187577545777181294729),(1265,136905774252086),(1266,1112442440247590937),(1268,36876591447815424003498039),(1269,34156212967058508525740046),(1270,1810632),(1271,14094516424),(1272,75264709168105197135397064),(1273,1117025764334338260),(1274,3800457151388492054542),(1275,1013429227600077003),(1276,9150675048229672149130),(1277,7933045819780329840787),(1279,9187586552975295127721),(1280,9187564043225576104141),(1281,15101264077),(1282,5571448169104933314598),(1283,120960373448851),(1284,1112507319353196683),(1285,8892402618450711232713),(1286,74357239909522246041436310),(1287,34760565345026766501437466),(1289,15839494325),(1290,16616688732438838669006218255830958086),(1291,1071960626908471438),(1292,1112510065985036430),(1293,932341341543014542),(1294,120958292803731),(1295,4353868498943659786262),(1296,9113529338161618182286),(1297,116012101058702),(1298,133605092835482),(1299,1040449725315760270),(1300,123709890961608),(1301,1108003719927357575),(1302,121510599164104),(1303,114363102478511),(1304,9076811512942943707286),(1305,1040449725382910157),(1306,1108019665059995699),(1307,1116998823077904536),(1308,1843416),(1309,10335953035),(1310,1117016417008984216),(1311,8855428066609309745324),(1312,34156212967058508257304590),(1313,4340792216068984735397028978540558),(1314,10403078286),(1315,963886328935800966),(1316,7896134285344537362527),(1317,869297544030929050),(1318,12953518253),(1319,8966027431620168048774),(1320,1035941169227751463),(1321,1843408),(1322,15101296841),(1323,1843401),(1324,15839469781),(1325,963883581632667694),(1326,977398780709625990),(1327,3579091739248066830365),(1328,133605160050838),(1329,1117015867454570701),(1330,4722659249284238802973),(1331,121510599155912),(1332,553978492321464352),(1333,4538335941879778246681),(1334,16376406204),(1335,1121531563521802409),(1336,1108003719927636118),(1337,120960373604556),(1338,8892402621749313249456),(1339,4464404833902378024992),(1340,36876591438814822623879230),(1341,8892402629997260972201),(1342,9187564047074940551344),(1343,1121530463204991160),(1344,123709622419609),(1345,134702725243050),(1346,38690090871215908446470169),(1347,35666890770368059538858009),(1348,62871522110316104501043340),(1349,1040449725517127830),(1350,1071971074416271499),(1351,38690127778218153685532734),(1352,1071971074416623761),(1353,13892763793),(1354,963853893275631759),(1355,84672462856331),(1356,116011027513491),(1357,86322065752118),(1358,10402349110),(1359,12953518237),(1360,35667112131297494145032214),(1361,13892796561),(1362,7711315536895518933024),(1363,75264709168105747360973009),(1364,13624361099),(1365,1108004270019068039),(1366,1071971074416656519),(1367,515044718053547159299254501514),(1368,128106058088617),(1369,1112521613071884457),(1370,56220806572727744059539488),(1371,74357424381469331744735432),(1372,130855776862347),(1373,71939572733229025648525512),(1374,8929188018558074314926),(1375,1121529912979284173),(1376,15906521293),(1377,132506252443863),(1378,596756922519140291203741106320),(1379,130307229155533),(1380,120960574505107),(1381,4722803380417381130272),(1382,106115422691473),(1383,609138438975003871660796985550),(1384,74357719596934552620417159),(1385,1121530463808970968),(1386,36876591452328371157786706),(1387,115462278439051),(1388,35667370430758769427931215),(1389,837765192430837806),(1390,16376496341),(1391,9003092095590653927628),(1392,15101239504),(1393,134156258123976),(1394,16309403879),(1395,9076838534540707905743),(1396,9187564047075276284112),(1397,1228939),(1398,1163287),(1399,45943350546417413804965905),(1400,38688024583651132520529945),(1401,75264524673637914204553384),(1402,38690127728669760617431095),(1403,95669055742107),(1404,7785075503138941591602),(1405,4847926741932472767585087111266336),(1406,120960037634187),(1407,120960037904523),(1408,71939572733229025648550088),(1409,74962293218733705947357384),(1410,16510755047),(1411,990905181410640010),(1412,16510673103),(1413,74356870938581184680190095),(1414,12952510513),(1415,38690090632502035968426009),(1416,131957301878956),(1417,103916332540050),(1418,1071971074416623791),(1419,119311374598343),(1420,120956816359563),(1421,106114483200145),(1422,8117522241875204046988),(1423,123708816728209),(1424,8855306451275415355536),(1425,95669055742095),(1427,4888650045273050192476414616731680),(1428,16309428455),(1429,810743601982406702),(1430,75264524673637914204897454),(1431,8744680032228582244526),(1432,8117490733722457489582),(1433,129757137608891),(1434,15101198541),(1435,16510755023),(1436,120960373629133),(1437,1121529912979325133),(1438,9187347845151943131182),(1439,589328979830612178112788103307),(1440,120960574972092),(1441,38690127764709003466760254),(1442,91819019985034),(1444,8892402629997193863337),(1445,1261591),(1446,5050929131561038909086828715180064),(1447,10067517575),(1448,12550643854),(1449,36876480744838482845556810),(1450,38689980177243966513332286),(1451,134156526518476),(1452,11879637135),(1453,1116975727226069046),(1454,38689869474257676955795515),(1455,132504104689837),(1456,1121528263376208072),(1457,136904298954965),(1458,136905037021384),(1459,8117544759873340907660),(1460,12953550897),(1461,9076766473643772469383),(1462,94018647244934),(1463,1108004270019068057),(1464,14832697501),(1465,1117025764334338265),(1466,869297544769175725),(1467,16309346511),(1468,12953452701),(1469,1085494518957662409),(1470,132504104698001),(1471,132504104444049),(1472,990911229328998604),(1473,8781519470032237764750),(1474,1085498367919333552),(1475,9187586561773535764649),(1476,990911228859220168),(1477,133605831139541),(1478,1108019114164002994),(1479,130305953980554),(1480,74357719524866509396623495),(1481,133605428011155),(1482,38689205319407381120557085),(1483,9187586568371948028113),(1484,9076838533990616080519),(1485,65289816507438526236926088),(1486,1117027414004367539),(1487,9076870067985174831270),(1488,136905506889943),(1489,134156593365165),(1490,38689795628729638756933664),(1491,1040450275608019079),(1492,8966108527751958323354),(1493,14765605051),(1494,106115422830746),(1495,8929215041255417430220),(1496,133053592002706),(1497,1089973925570625682),(1498,16711950544),(1499,1121527164938453209),(1500,1062970470889316507),(1501,16712057063),(1502,132504104665233),(1503,127008090284167),(1504,38689795628729639025369120),(1505,9076843046387410723023),(1506,1261583),(1507,74357719601440902301991080),(1508,134156593627341),(1509,133055068405939),(1510,1121528814004502732),(1511,136903762043084),(1512,9187586561224451154121),(1513,136903761952921),(1514,136902151110809),(1515,15101264080),(1516,4722803379867624931353),(1517,1040450275608486035),(1518,136903963140277),(1519,1089974476467503274),(1520,38689795484596856615723040),(1521,133605428265141),(1522,9187573055922724569288),(1523,616568497283720817802066198702),(1524,133606502006965),(1525,16712098030),(1526,74357904041835846471565366),(1527,8892375593004521857169),(1528,134156325191853),(1529,1117025764669882573),(1530,1121529914052993224),(1531,74357719601440902301999273),(1532,71939572746743123132670154),(1533,114912522723482),(1534,117269494144196338226946082),(1535,9187586566172521988309),(1536,134704336044232),(1537,1121523315305160857),(1538,136905641001160),(1539,1089992070465708237),(1540,38689205319407381120262161),(1541,72846562326917117336223944),(1542,123709890822301),(1543,111064097464474),(1544,534854176828936418478844510361),(1545,16712057047),(1546,14094516411),(1547,8781587041621250498699),(1548,95668787273871),(1549,1089988771796639923),(1550,7121294485150973870134),(1551,644068078464188462),(1552,106115422896298),(1553,103366643761309),(1554,927826195768303754),(1555,16175128803),(1556,71939572701685683831554182),(1557,8892402606353935581350),(1558,98967590600758),(1559,74659951060848155867603114),(1560,990869992609202230),(1561,1108019114164297941),(1562,8892402596457995182222),(1563,134155184021683),(1564,10268860558),(1565,14765670547),(1566,8781487944834846146698),(1567,74962514606684188628893874),(1568,14765605011),(1569,102814740168758),(1570,123709823770769),(1571,1112502917145215009),(1572,106114684625049),(1573,106114214731921),(1574,106115490029721),(1575,106115020071065),(1576,1094478076094660755),(1577,1112516116586635318),(1578,106115221594269),(1579,8781582520977380917393),(1580,1112498520643133574),(1581,990895282651816076),(1582,8597119583838369095820),(1583,14765400237),(1584,128108541042822),(1585,8781690607368437842089),(1586,869298644482064438),(1587,103366643761299),(1588,8892402629995650326701),(1589,644076875631173686),(1590,66498447057536491931697290),(1591,1080943080842584118),(1592,71938761044935444219871286),(1593,869296444452053046),(1594,70125667476928928400097416),(1595,1040448076048294042),(1596,1117028513717313716),(1597,15973744735),(1598,36876296268389996135145519),(1599,7933036814230610911367),(1600,14094499994),(1601,134706416214162),(1602,9076770979995400331402),(1603,98416425296010),(1604,119311106113690),(1605,36876296263881447094837295),(1606,74962293218737005958389933),(1607,120959836217483),(1608,14094516371),(1609,8265082710607321956496),(1610,38688024583653881769361433),(1612,3505174138220519301142),(1613,8265109701964690702432),(1614,98416425255046),(1615,589328979572258664293644484742),(1616,9076892583233458749586),(1617,8781487944834846253198),(1619,15033819231),(1620,74357424376962983069401222),(1621,1108019114164281522),(1622,9076892583233794293906),(1623,8929066401023344656523),(1624,1008919576631623775),(1625,6161743979463571816470),(1626,8781438389294415822982),(1627,64987437582162320977649798),(1628,74357719596934552016502918),(1629,1008908577555210283),(1630,7342335626572550955046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568376,get4 s2568376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a42b289eb0f01 0x194432a81cd13ea 0x215c2608ca70e2e 0x1a9c4e1874312b6) (w 0x21b4211807500a6 0x31442c8a250de6 0x215c2608ca7092e 0x21b60ab801d00de)) (q (w 0x1543bc80f31389 0x55c00e886d076e 0x21b642b84c1097e 0x26ac3798a0f12b5) (w 0x1d0c0108447080a 0xa43bc87171962 0x215c26084bf194e 0x54409681330226))) (q (q (w 0x73421b490390da 0x3c41f87030d12 0x784040808d0ace 0x4cc098812d1206) (w 0x20fa21bc06f10da 0x1bca436c1331006 0x55c07786b91216 0x2164381817110da)) (q (w 0x194432a81e1001e 0x204043806f10ae 0xedc28c89c7011a 0x215c2608ca70102) (w 0x1d0a28cc4370356 0x26ac12e826505c2 0x1540298a251932 0x3bc21186f30d8a)))) (q (q (q (w 0x6ac0ab80dd003a 0x14643bc893d086e 0x1bce42b84bf0982 0x1e40b482e915f5) (w 0x47c65887430dbe 0x6ac28c86f30266 0x329c32a863f086e 0x6ae63d88570982)) (q (w 0x10de36380f30d71 0x56a28cc34f0a25 0x26cc3c5463f8356 0x193432a8c7b0ad6) (w 0x12fc65387191392 0x7343f5464d90ae 0x15ac456878d0f16 0xcb432d81330442))) (q (q (w 0x195414e89bd02b2 0x27240d580290ca2 0x215c25f8ca70e32 0x193606e80ed0c9a) (w 0x19461e18bfb077d 0x1c74416864d0e5d 0x18fc0d58857097e 0x7344dc86868c9b)) (q (w 0x44c099883f195a 0x21ec0c081590e06 0x1bce07a871d11d6 0xcfa42bc4af0295) (w 0x1bcc32648598696 0x6ac65380290c7e 0x32e2014c1ab0fe2 0x8a457841ab869e))))) (q (q (q (q (w 0x9d4141862e8c7f 0x289c40a8a8a8c9b 0x88410146f3869e 0x21b60cc84f8902b) (w 0xb22456c4df09ed 0x24342d14903839a 0x6e4086490b8a7a 0x7c0108512921b)) (q (w 0x110c1a58c889283 0x8a41024947888e 0x4b4062815c92b7 0x47c257849292d3) (w 0x103420a84929357 0x299437049ad95ae 0x26e61b9853a9367 0x1e5a4dec4150819))) (q (q (w 0x3b441e49c58332 0x159c1a48908938f 0xcfc2008c808693 0x129c5a08c809213) (w 0x146c28549c98676 0x262e070898a93cf 0x2ed2483c08d120d 0x1ff426c49eb8ffa)) (q (w 0xd6a4fac02909ae 0x46c0ac435b86c2 0x17c030895293fb 0x186292858a80bf) (w 0xd0c1d249538ace 0x1f5c45b8728941f 0x22de3318ba48faf 0x2a1a4e2c9c50e61)))) (q (q (q (w 0x4740ab4a118bca 0x2a1e0db861694cb 0xb7257dc4050b5d 0x9043b24b258266) (w 0x1c3434b418d66 0x8d40034b478016 0x79c0ef4ba58476 0x2c003883e97f7)) (q (w 0x3226188883e98f7 0x56407680851066 0x56a64bc1fb02ae 0x32960768c998116) (w 0x4c4644cc8910f5 0x32c664b8ca5194f 0x2b6a65cc12d113d 0xc4c3874adb862a))) (q (q (w 0x6a244acadb112a 0x32fe10d82170ada 0x1c0be817b0431 0x21465f4cc18016) (w 0x5fc4aa4cc383b2 0x22846528cc302fa 0x8640288b449987 0xac46614b458436)) (q (w 0xbbc18a8b2a9987 0xaac661832b18ca 0x22541954c658562 0x227c64b489598ca) (w 0x31946588894992f 0x319444a8c97025a 0x31960068c7a912b 0xc4c63982350e1d)))))) (q (q (q (q (q (w 0x82c6334c978622 0x330e074812b02a6 0x82c042817f05ad 0x4cc6618ca502b2) (w 0x225464b88990646 0x33160f28b249987 0x33146394cc79656 0x22646618cc7062a)) (q (w 0xaac44a8323192e 0x319c5a248958562 0x325e0068cc09133 0x74c44cc89905b9) (w 0x18bc21085ce9983 0x3441d4cc38c66 0x3232663c0070016 0x4d45a24c8d8ad2))) (q (q (w 0x332e045883a9993 0x2272666c5690431 0x1f5c3948311194a 0x4ac0ae4895912a) (w 0x22c0c4489d81d2 0x2146654ccf810a 0x754045817c9997 0x8e46668569043a)) (q (w 0x4ac097883a83ab 0x334e065849699a3 0x1ca266ac3cb0999 0xd0c3ac4cd78622) (w 0x335c39f4cd98ebe 0x336e14282d899af 0x33760db81b10431 0x2f7a66fc1eb1649)))) (q (q (q (w 0x248c2e74ce185ee 0x338e40781eb1247 0x7741cb85690a99 0x339640786310c5e) (w 0x32325f8cbf10c59 0x22c0ae4c8d8a8e 0x3a4419815899cf 0xc34187815701da)) (q (w 0x9f466d4ce9912a 0x6dc0d8821699b7 0xc341858a9c99d7 0x1e0244acce9112a) (w 0x20f254ec3cb079e 0x33a63a3812f0256 0x1aea676c131107d 0x1b6a36bc6d702c6))) (q (q (w 0x16c2677c6bf02c6 0xb402f4cf192c2 0x17e2b6865a805b 0x322266bc7f719ad) (w 0x30b2679c08b010a 0x1bea63dcc7b0622 0x3d46534cf588ae 0x56c0ac80f3194f)) (q (w 0x22c49e883299ef 0xc44189870f19ee 0x22c0d881a899ef 0x56267cc21b0432) (w 0x15c4784cfb9442 0x56407980f51912 0x24f46794c8982b6 0x196a644cc8919fb))))) (q (q (q (q (w 0x4644924cff8bde 0x3cc07a8cec9a03 0x2b6c67e815b02b2 0x53a67bccf70e4e) (w 0x33f625b84d9072a 0x33ac681c05703bd 0x10246544ceb82b2 0x249609589249953)) (q (w 0x22c03f8085001d 0x341e065891a9a0b 0x255a684c0f519cd 0x34240be8407123a) (w 0x1a4abc1d90266 0x20ca685c2ad0566 0x7ec0458ccb061a 0x343e4ab8cf69a1b))) (q (q (w 0x33da688c93b19ed 0x32741704d138266 0x22c0428d1302ae 0x343e67b8d0f1a22) (w 0x20c2688c1331a11 0x9d416d4d13871a 0xc5443d4d159272 0xc543984d1791d6)) (q (w 0x3d437f4d198e36 0x56402982dc9a37 0x15942724d1d825e 0x346e68d8cf69a3f) (w 0x9d2690c27505c1 0x225449c82e1149e 0x55c0ac805300aa 0x343c68d8d17025e)))) (q (q (q (w 0x1c62527ccf7124a 0x24e268bc72f062a 0x321c16d4d1b8266 0x16fc3174c8782b2) (w 0x349603883a49a47 0x1aa693c4df0e69 0x1e405380af072a 0x34ae02989c29a53)) (q (w 0x1f5a643cd1d190d 0x34760ab8c8705e6 0x3472696c0710d3d 0x258c0834d1d8266) (w 0x258e0768033021e 0xca2697c08b1275 0x34bc68e4d3185da 0x18bc1cb854c9a5f))) (q (q (w 0x34d61448d338c62 0x56269bc1b9020d 0x5fc1704d39825e 0x4cc19680850416) (w 0x228468e88951a1a 0x9ac16b4d0d9276 0x34ee612815685af 0x34f60958091010a)) (q (w 0x1ae269fcc9d02ad 0x343468e80851a7a 0x6c410e4d3d9a5e 0x350e09581589a83) (w 0x34bc6868d390d71 0x343669e8d431a7a 0x5140a4839900d1 0x55c68780f69a5f))))))) (q (q (q (q (q (q (w 0x343407c8d1d0116 0x30fa686c13302b2 0x24141944d0f8bda 0x350c68649058c62) (w 0x34ee0048d3a9a73 0x34e40488d0d0256 0xacc1964d0d9a3a 0x34e626e85389a3b)) (q (w 0x16d42d985ed09c9 0xca2628cc510192 0x350e1768d3d9a6a 0x135a6a2c1a30439) (w 0xfac19f4d4788ea 0x8c10e4d4987ca 0x27b43194d4b803a 0x353e19e83f09a9b))) (q (q (w 0x354610e805303bd 0x6dc0d8818b19ba 0x355617983269aa7 0x16324bfc56512fd) (w 0x86a6abc51b0aca 0x15942984d5980de 0x18ba298c58f0b26 0x24e26adc5cb05ea)) (q (w 0xfa426a4d5d95ee 0x35862b4865a9abf 0x18b26b1c5830c59 0x5bc5354d658b96) (w 0x35a61f6833e9acf 0x14ca6b5c1290921 0x148c2854d6d86d6 0x35c62b385909adf)))) (q (q (q (w 0x1afa6b9c8950215 0x32226bac753089e 0x1af2644c72f0be2 0x32246bbc73d089e) (w 0xc4c188870f0586 0x32d40118cfa9913 0x56c0ac89770182 0x20ba67dc5eb0cb2)) (q (w 0xf1467d806f141e 0x1af44f2873109b6 0x32242f489e30e6a 0x194c16184490e1e) (w 0x278e18883130caa 0x30b411a86290655 0x186c30a82b3055a 0x283e26d84d706ce))) (q (q (w 0x18542be856d13e1 0x24403f83f28afb 0x33e450b851b13e3 0x8d419581e70afa) (w 0x185430c82ad185a 0x283c19f842114de 0x15f650184db09ae 0x1134507ccf70e5d)) (q (w 0x1ca4224857d0e62 0xb0c189870f0616 0xd9c299430b8622 0xc2c6bb8a0e8afb) (w 0x278c18882c30d7a 0x112c22786c88617 0x1b4c226879e93c7 0x115c36349e393c6))))) (q (q (q (q (w 0x4c40ae4a0f8f0e 0xcec19e83f29913 0x4b4098817a99ef 0x278c507879299f7) (w 0x10fc1b18ab693c7 0x1e6422686cc941f 0x1b44226879c956f 0x8d418083269af3)) (q (w 0x35f60fa8c969af7 0xfa6bfc0530431 0x35cc0888b5b13c2 0x1cc4616828b051a) (w 0x90465288950892 0xca4196823b046a 0xc4c161870f19ae 0x278618588950622))) (q (q (w 0x9046b9c369007d 0x135c19688e30476 0x22546528cd709b6 0x11244f0870f1b03) (w 0xc2c18883130586 0x27860448cb68617 0x1a265bcd7f0439 0x53c319804d0736)) (q (w 0x2a0441b4d7f8292 0x179c2db4d838672 0x32ae2f78caa9b0b 0x1c0a6c3c2b50651) (w 0xab4685800b001a 0xd8c30d4d0b8566 0x23ba6c4c5eb087e 0xd0c50f48ef810a)))) (q (q (q (w 0xb740ec8c9c9b17 0xc343ac4d8d85b6 0x15b45724d8f8e5e 0x364e24c84909b23) (w 0x365612782491859 0x365e39c83c90e59 0x3666123824d1859 0x136a6cdc4a5102d)) (q (w 0x15744014d9d9062 0x215e08f88569b3f 0x36861748169063d 0x21ea514c45f1451) (w 0x13a26d1c0e901da 0xec401444e983e2 0xe3e027838e8763 0x2f425e1c5f11785))) (q (q (w 0x15945744bd18bd2 0x31660138c5895d3 0x2d22462c5e71189 0x171456e4b498aca) (w 0x2fbe1f38bee95bb 0x30ba46bc56511ad 0x344964c2f8cb2 0x254e1ec8952925b)) (q (w 0x2d3a631c56d18c5 0x19646784da581da 0x14662b5851899e3 0x32b263dc00d18f5) (w 0x130445b4cad8bde 0x25f632f897c916f 0x31f26d3c6631781 0x11946c44c7d8c46)))))) (q (q (q (q (q (w 0x1c2e25f870a9b13 0x30a2596c5651659 0xc4f04c298ade 0x254620d895093c3) (w 0x6aa31fc30d0c7d 0xc3c4ad41ab8ad6 0x350e0c78d4292b7 0x258a4dac5e51369)) (q (w 0x4b469d4963831a 0x252e001894a9b53 0x2d0a580c3391601 0x17a45f34b438cc6) (w 0x2c3e32f8b0e97cf 0x2bc26d5c30f0409 0x130c2154af1861a 0x36be32f84ce9b5b))) (q (q (w 0x327a3f4c46b0fd1 0xc3c3f74c9f8ade 0x1fce2b287f29b63 0x2b9a6d9c661164d) (w 0x159c5054ae78be2 0x14662f885189417 0x369a508c4bf1421 0x9bc6284da78982)) (q (w 0x31f62ae8c7c98a3 0x2542379c56b0de5 0x2465749518f8a 0x18fe332863e995f) (w 0x258a0d5c5f10355 0x13045a14963800a 0x2c3e0b78b0e9687 0x36c2386c5db0e19)))) (q (q (q (w 0x17745aa4db18cca 0x36d60f5854c96ab 0x1cd439685e11541 0x34926dbc56d0ade) (w 0x12fe25f83430796 0x2e72692c289064d 0x745b54b9d8b52 0x1f262a987c896d7)) (q (w 0x193c21683f71921 0x8ec60e4c918caa 0x1b6444a832d0652 0x133c0b681670d7a) (w 0x335c18586550c82 0x1c3c03f869f0116 0x307618882c30626 0x25dc0118bfb042d))) (q (q (w 0xcac44a8a4f01ee 0x56c0ac80c1065a 0xca26dcccd717f7 0x31ec44a8dbb85fa) (w 0xc4c38782350476 0x2bbc1618cd70622 0x904121869f0e72 0x1c3c66b830b0caa)) (q (w 0x2fec18882c30626 0xb0c189870f19ae 0xc443988c1d0622 0x33c08c8d2e95df) (w 0x3242067c00905f6 0x19541d183730616 0x3cc39780dd0ca6 0xac0164bfb8622))))) (q (q (q (q (w 0x1bc4395809b0132 0x2cc13b82210e66 0x31ec06786d902be 0x90434f82350476) (w 0xc4c38782c319ae 0xae3f8806f0622 0x36dc016c0231879 0xc2c21380f712ee)) (q (w 0x1954679815b01ba 0xc4c38786bd0056 0x1cba04dc3110586 0x5640ad809b194e) (w 0x1c3c35e802b19e6 0xae18882c30626 0xa2c08380e91961 0x32941948473007e))) (q (q (w 0x31ec01588951b02 0x335c12082350476 0x2bbc18883130e1e 0x2fec679402b8586) (w 0xac6dc882f00de 0xc44189870f0586 0xac6dc8cf31192 0xc4416183130e1e)) (q (w 0x26e51582168057 0x1362059ca0912f5 0xf3c39884db12a2 0x90c34f87390cb6) (w 0xf142b7821d0482 0x9041218c6e842f 0x1cb4185cdb904ef 0xc4c3878cd7042e)))) (q (q (q (w 0x85e01583110586 0xc4c387830b0055 0xc2e18882c319ae 0x9c0ad8c7102b1) (w 0xc2c396856f0782 0xc44189870f042e 0x35f210bc02b078a 0x15a42c78591037e)) (q (w 0x1ce4196832b10d2 0x1fc13b869f079a 0xac1e28217105e 0xc4c1618cd70e1e) (w 0x7ac0ef402b8622 0x57210bc219196e 0xd0c6d64277923a 0xc461fb8dac8617))) (q (q (w 0x2b2a189c05b0cd5 0x58c36e491d8792 0x25ee02b8b4492a3 0x14ce2858b9f0a65) (w 0x2a82504c0c702ad 0x27f2515c6550c9e 0x1440bd4aa1810a 0x2326464815702b6)) (q (w 0x2bf2565c12d1115 0x18ba484c90913da 0x2341a44aef8646 0x2fee1468616973f) (w 0x307635583cd0ef5 0xf02637c07f02b5 0x16c4c74c71997a 0x36a4667498f843e)))))))) (q (q (q (q (q (q (q (w 0x1ea428b87b69923 0x32c60068cb4994f 0x8d411d8ba50016 0x2c0068678997b) (w 0x33ce11d8235174a 0x1c005800d0da9 0x35f6042871c9a5f 0x5726c0c341143d)) (q (w 0xe243dc4dad81ba 0x36de09686888f73 0x29b26dcc4af0c61 0x31e45394dbd8512) (w 0x27b43184dbf8512 0xe6e1cd806a9b83 0xb6a041c0830155 0x2bdc16d4dc38182))) (q (q (w 0x371e2a386329b8b 0x248e2a389231745 0x6026e4c4a30c65 0x372e003800b001a) (w 0xf0a6e6c00d02f5 0xc9a4ecc08f13b2 0x37461598dcf8476 0x27626bbcd770e5d)) (q (w 0x334c16d49d98cb2 0x23c2fd4cd3826a 0x17bc57d45fb8cb2 0x17bc2028aaa95f7) (w 0x374e2b688229557 0x34d26eac9e30995 0xd845164d35831e 0x173a516c443088e)))) (q (q (q (w 0x2c466998cc31622 0x375e1b383650c35 0x16426c9c3f71b25 0x6e44714aa5954a) (w 0x29fa6ecc32d09ae 0xab46e54ddb8566 0xb6a6edca7f1bb6 0x16c5124ddd85ea)) (q (w 0x343435f4ddf80ae 0x128c0144de18056 0x379655484969bc7 0x10de21380f5086d) (w 0x231e2ab8555118d 0x1c005800d0d71 0x37a654c85b29bcf 0xac2498113059d))) (q (q (w 0x2c00387029bd7 0x1c0be4ded801a 0x1c2114def801a 0xb326f8c00d0016) (w 0x15146a64df38056 0x22c26fbc33f1beb 0x22c62ae84df0bc6 0x37e62b0855d0f49)) (q (w 0x367a3eec7dd01d5 0x132c3ce4dfb8056 0x37f601486390c3e 0x37b26ffc4df18f9) (w 0xac2b48b2b1206 0x240a700c2650c42 0x9943108e038056 0x38146158b2a9c0b))))) (q (q (q (q (w 0x31941718e011bda 0x23145a3817d05e6 0x1c0bd8dcb125a 0xbf4180800d0016) (w 0xbf41808c2d0652 0x19646154e018652 0x30ac4818b2a9857 0xb8c0bd817d1bda)) (q (w 0x319413286210056 0x240e17e82f30602 0x38162f385bf0c2d 0x14ea703c7e30699) (w 0x382631181cd0aba 0x1c9a705c6230599 0x2442706c02b062a 0x93c68e49118c42))) (q (q (w 0x3192700ce011c1f 0x137c16c8b3d18fa 0x19e40be89031856 0x37b46168b4702f6) (w 0x2c496800d000e 0xacc156853f0a8e 0x240e2f485e71c02 0x181c4818aef0b19)) (q (w 0x182e70086590c16 0x277a481c565178d 0x2bbe18a85e30332 0x23145a38c2118ca) (w 0xa740bf817d0cf2 0xab41598dcb185a 0xbcc3174b3d9c02 0xab40038b3c9857)))) (q (q (q (w 0xacc0058e010566 0xacc0068e01055a 0x240a59ece01055a 0x182c0fd8b3d0a36) (w 0x380415682b31b96 0x2cf62b48c968c17 0xab43058b2b0486 0x182e46f8e010566)) (q (w 0x1d32595c0710f05 0x1ea2700c6210c3e 0x177c14b4e118bc6 0x73439b4e1384ca) (w 0x1c41e4e158e4e 0x3a70bc00b001a 0x1a5a70cc69502ce 0x1a270dc16702c6))) (q (q (w 0x1a60a78149009a 0x387601585df13bd 0x86a4efc02b13bd 0x387e001801f03be) (w 0x6c40d38e218352 0x388e005800e834f 0x2c00680070cf1 0x389e32f86569c4b)) (q (w 0x26e25a3c00d168d 0x28b42484e298a7e 0x214a715c40504f2 0x214a1b1c36306d6) (w 0x283a716c35f06ca 0x13fc061817f06fa 0x24d455588530b66 0xd8c19f8a670842)))))) (q (q (q (q (q (w 0x9e42f78e2b144a 0xb2a717c4050922 0x16e451a42cb8056 0x28d62fe870709ee) (w 0x262a5c6c26d1719 0x98c14d4e318332 0x2e1a05ac02b016a 0x172c46a4b878a46)) (q (w 0x38d601586569c67 0x1e426dccdb90dc1 0x195a71bc5df0bca 0x28c01f4e398052) (w 0x1ef43b1403f86d2 0x6643d240a39166 0x81c6cf87370f7b 0x158c2ae877e9167))) (q (q (w 0x199433087b49b3f 0x1b8425b8a809c77 0x9041954e3d88c6 0xabc15b8df09c7f) (w 0xac68687429c83 0xec61d8865a9c87 0x30d2722c96103b9 0x91c1954c3580fe)) (q (w 0xd0c2af83a49c8f 0x6760ce821c874b 0x3294724c11b1059 0x392672481589c97) (w 0x474643cc8702ad 0xf1e22983c69c9b 0x2d42229c1a315a1 0x4745514ad180fe)))) (q (q (q (w 0x486090882c9c9f 0x281a44fc119113d 0x1fc0ac4e518816 0x395608d8a3a9ca7) (w 0xfe272bc37d0e41 0xdf41df43f98d0a 0x39661788e4c8d0b 0x20b272dc08b1059)) (q (w 0x179c4c94e5d8256 0x398628d8a7e9cbf 0x398e3c9888114ed 0xc726b7c19f1add) (w 0x33c432d4e658056 0x8fc11c866c9ccf 0x38e60158e389cd3 0x12ce26b84b31a91))) (q (q (w 0x2c7c5408e6b89b6 0x1b1c44f86e09cdb 0x1aa4416816b02ca 0x39be03f808b010a) (w 0x1fd2738c0571059 0x32e441647f581d2 0x1e1a739c08b010a 0x39d62248475116e)) (q (w 0x30410d8d4b1ce1 0x1b1c72586e09ce3 0x564060816b02ca 0x19b2725ce6f02b6) (w 0xcac19682ff0562 0x35446314e6f989e 0x8d43364e77833e 0x39be7378c4f0476))))) (q (q (q (q (w 0x39ce0898e7302b1 0xa43c989e31b5d 0xab430c4e798f0e 0x3742774e7b8b86) (w 0x39cc16544ef8326 0x39f61568c549ce7 0x39e63c383cb1cf1 0x196a73fc5e71101)) (q (w 0xf445404e5f9cbe 0x325664a86c69d03 0x3a0e354807f12f1 0x39e63bc8e790d51) (w 0x230a742c99704e1 0x3a12743c27f04fa 0x26dc2c84e8584fe 0x2a966308aa49d13))) (q (q (w 0x3182745cb8513d9 0x64c6664c61803e 0xe4c5404e8d838a 0x18c42df8e629d1f) (w 0x3a463338da09cc7 0x1e2a207c40f0b79 0x7d44ae45bd8ab2 0x12442dc8af892bb)) (q (w 0x329402a882c95f3 0x3a4e4d58cb912f2 0x399e2f385bf1ccd 0x1d140158e931929) (w 0x119a64ac7590e5e 0x1e4c3c78b6396c6 0x199c33086650f0e 0x32547258e829d2b)))) (q (q (q (w 0x267264ac7591d2a 0x39c40ac4e838056 0x46472d4e7182b6 0x38e272dc15702b6) (w 0x2ec0a44e398c42 0x2144168e5b0232 0x325417189790116 0x24460158910992b)) (q (w 0x1d643a28c951365 0x351c3c949b38442 0x26cc33386610f0e 0x11b46a449b38eb2) (w 0x1e1c6a3c4d709b2 0x392c0b486a91cb7 0x325437087591366 0x124400e8a469367))) (q (q (w 0x291e089815702b2 0x1b1c15181610631 0x1cbc01582211366 0x1d1464a86e105d2) (w 0x188c3c649b38eb2 0x397e2b48e5e9d2b 0x387c184818d0351 0x21c274bc1f5042e)) (q (w 0xac4c98e6712ba 0x1d1464a86e105d2 0x291c165495d8eb2 0x1e4431082651ce6) (w 0x1b84174872f12ba 0x25763ac8745192a 0x1b84174802b1cc5 0x25743ac8745192a))))))) (q (q (q (q (q (q (w 0x44c57c86309cc7 0x38dc13286210596 0x1cbc4ae8e630f22 0x1d1464a86e105d2) (w 0x180c2c6495d8eb2 0x3a5c3164af98c4e 0x15a432d85e915f2 0x398e2df863095f3)) (q (w 0x196c2e486051abd 0x1e3c2b48af90c62 0x198433287870f26 0x26cc64a87590cce) (w 0x1aa472d86c69367 0x2574725816102d2 0x325437087591366 0x1e1a4d9c4a312bb))) (q (q (w 0xf144258029172a 0x12642b4858f170a 0x264c3ac4af98dc2 0x25ac31087da9327) (w 0xac32d85d112e2 0x2f043bc4b958bea 0x264c5ca8bc18ade 0xac014878702d2)) (q (w 0x5bc74149938eb2 0x3a4c36384b90f0e 0x2b4c0d3861c992b 0x85c26589e30a4a) (w 0x23dc5c286250a8e 0xa45b884990ad2 0x325425c878702de 0x1cbc74986c70546)))) (q (q (q (w 0x69e3a2875912ba 0x1e1c0b780291ba9 0x38e264ac7590d8e 0x17444b8896b0aa6) (w 0x32545e0865b0bea 0x1b1c0b781a70f1e 0x12e474980290f0e 0x257424c87590e8a)) (q (w 0xac6d08786834f 0x1d643a281a70dc2 0x1e1a5e0c9b30442 0x1b84174802b1242) (w 0x22043ac8745034e 0x387c55249219366 0x17a457c8547042e 0x12645ca865b0f1e))) (q (q (w 0x24845e0874512ba 0x1d643c381690052 0x1e3a490c1a70dc2 0x12644c989210ad2) (w 0x69c37082e912ba 0x257425187590e8a 0x212c2388836834f 0x1e1c3c9878f1243)) (q (w 0x69c33386610cca 0x18520d3c95d0eb2 0xa74194495d8c4a 0xbf426486309327) (w 0x1b1c0b6897c9367 0x126435483cf1cde 0x25f460486e092fb 0x1e1c1e789b30932))))) (q (q (q (q (w 0x8d411d866d0052 0x1e3c32e82410d52 0xca24bec7930486 0x19b417e897d1b7a) (w 0x25f60d3823b046a 0x354a4d9c2890c61 0x26cc1934aa58ad2 0x2a941964af985fa)) (q (w 0x2be4180866d172b 0x24473c4bc1834e 0xcb473882b100fe 0x1e2a604c3010cda) (w 0x1e3c604856d0e12 0x58c3c982a71782 0xc043368c490d8e 0x1b844be872f15f2))) (q (q (w 0xcac3c381a70606 0x33aa384c97d034e 0x31245528a3d13e2 0x295426c83010cda) (w 0x1c24434832d0656 0x24ca384c97d034e 0x1b8462486c713c6 0xbf418083030cda)) (q (w 0x1e1c32f80290932 0x25f40d3832b0f26 0x1c2638484a30e12 0xbf41808d1d0cd9) (w 0x25f6180866c9267 0x19b4159852b0c39 0x11c417e83010c52 0x8ec33649f19096)))) (q (q (q (w 0x24ce17e83011266 0x19b457cc2ad0651 0x24cc1958dd1046a 0x195a0d3c1a70e12) (w 0x1c2601585e30ac2 0xb2a499c55d0f19 0x31f205ac263016a 0xe5c19f4bc18a7e)) (q (w 0x31f2604c58f11ee 0x31742c94c958322 0x11d41cb839918bb 0xfbc26d84d91126) (w 0x8a4113878f0d52 0xac14a43998442 0x36864ef879099d7 0x9946eac02b0591))) (q (q (w 0x65c0ca8a149c73 0x1e32725c1c70396 0x1bc4bc4e5b839a 0x39be701878c9ccf) (w 0x21824acc0dd12b1 0x8840ad832d01ba 0x2186104820300de 0x224a738cb290f1d)) (q (w 0x12de26c84db096e 0x380a739c11f02ad 0x231473cc78d04ba 0x145427b84dd1d07) (w 0x6642df85e70c2e 0x3a4e39785e30ac2 0x1e1c33380290e11 0x1c643a28e950e5e)))))) (q (q (q (q (q (w 0x39c2384c759034e 0x3a5e0d387190aae 0x39c0088e5b0411 0x88c12f81830ce6) (w 0xc6c3838299044a 0x1e2474b80b5161e 0x1cbc3a2802b0dfa 0x1e1c33381a70e32)) (q (w 0x2d639787451b42 0x19d40c8853d0f19 0x97c50a8bfd0092 0x88c0fe82c9059a) (w 0x1dac2ca8e970636 0x1d1401586fd0f12 0x65c3c587870cce 0x69c38c872f032a))) (q (q (w 0x19ce0fe831a81cf 0x39c3c882650592 0x1cbc3a2802b016a 0x1e1c33381a70e32) (w 0x1e4c3ff8e950f16 0x1d143ac88810e12 0x8a46ab878e816b 0x14e4101853f0442)) (q (w 0xac26e878d039a 0x151419f4b0f9d06 0x2c3e587878a9b43 0x1cbc07382911cdd) (w 0x1c643c58e97161e 0x26da073c745034e 0x103c2d14b0f8b92 0x1a4c0bc840f8b3e)))) (q (q (q (w 0xa7c33786710cea 0x19cc14a429f8542 0x380c16481c7053e 0x39c3c88e3704ca) (w 0x1d1401586fd0f12 0x199c0d387190e5e 0x2d474a85f50f0e 0x2d63ac87450e12)) (q (w 0xac073c9330cad 0xa414fc1a70e32 0x1d643a287870cce 0x66438342a18ffe) (w 0x1d1474a82a08593 0x19c62578e628543 0x12429d84af1319 0x19c471b80e68093))) (q (q (w 0x1e1c33380290056 0x39e17486e105c6 0x18846dc85bf0f21 0xb8c17482a101ce) (w 0x1cbc3a28759016a 0x36b205ac1a70e32 0x25f2073c06f0226 0x150463e42a185fa)) (q (w 0x1a2c59481910f1e 0x1b8408b8001142a 0x1e2c37e87890ed6 0x25fa338c2630b2a) (w 0x1e3c5b88565109e 0x31f429f85410c66 0x450a868b0322 0x1e3433883030092))))) (q (q (q (q (w 0x1dac1318e4b059a 0x165401586fd0f12 0x65c0c9878b0bda 0x16ec2cf4049832a) (w 0x5e6345818302f2 0x1ffc014829f0e89 0x60e3c387930cbe 0x1d12008c0111429)) (q (w 0xa7e0c182639d2a 0xa5412e84e51189 0x6642788e93053a 0x1506015872f0bc6) (w 0x15043c882651cdd 0x148c6ed45418e5e 0x19c618082a10b77 0x13743388bc11a45))) (q (q (w 0x16fc3c588c50ce3 0x16fc33846738f1a 0x1c6473c87448ce3 0x2d42a08673034e) (w 0xa7c3a281a70e32 0x150471b86568a83 0xa439787450056 0x198c0d387190aae)) (q (w 0x2d414f860b0f1e 0xa7e3a28e950f0e 0x15060158e270f25 0x63c339c0cb04e1) (w 0x1a2e2a688c50b5e 0x182c3c786630cad 0xac2f185610a82 0x69c38c872f0e8a)))) (q (q (q (w 0x150605a87870052 0x1e341cb86710d15 0x1d142df8d231cc6 0xa7c17181a70e32) (w 0x60c2f480b50c16 0x38d214fc5410f16 0x24cc01487450cc6 0x182c3c781a70e32)) (q (w 0x2d63c380b50306 0x1cbc05a829f1c6d 0x4205ac7451d2a 0x7347058209008a) (w 0xa6411282230f1a 0x1e243b5831b0e0e 0x1584330802b0dfa 0x89400840458332))) (q (q (w 0x80c1048299008e 0x1e34008c02b0a76 0x1dac16286330a7e 0x6642b086fd0f12) (w 0x1b8425c82e705c6 0x1362022c04505d2 0x114383404787de 0xac18d40458332)) (q (w 0x6445e0858e8307 0x1aa433a856507de 0x8a41138bfd0f1e 0x97c3c681830442) (w 0x198437e878904ca 0x1d6444080450f16 0x1c6405a87930ffe 0x39bc3a2872f034e))))))))) (q (q (q (q (q (q (q (q (w 0x6463a281a70e32 0x1bf43c4876b0021 0x19bc33a8c948023 0x14fc3c68011032a) (w 0xb143c88e970c66 0x1e2c37e878904ca 0x1e4c3ff8881008a 0xb8c39781a70e32)) (q (w 0x1b8425c82e505ce 0x1d643a2819105d2 0x26e46f54011816a 0x73425c86330a7e) (w 0x1b84008878d0aba 0x1d640c882e305d2 0x2d40d387190e8a 0x158474b878a8023))) (q (q (w 0xa62022c1a70e32 0x82401582cd01ce 0x1e42073c1cd0056 0x39c0cc82650092) (w 0x3022024c72f0f1a 0x218439740e78836 0x38d449b83b08323 0xac0c882238332)) (q (w 0x1cbc1328049058a 0xac40a832a8323 0x93c2c8425f85c6 0xfa419f866d0a3a) (w 0x151c2a285c50b8e 0x128c2b286330c62 0x1e3c12f81990f16 0xb8c16281910cba)))) (q (q (q (w 0x1e443ff87930092 0xcb2024c72f04ca 0x396c14e802b102a 0x1e4402280490522) (w 0x1c64397874504ca 0x12600880b5034e 0x1cbc01582230529 0x27443c541918b2a)) (q (w 0x64432e878f1652 0xb8c4c9872f0056 0x1c643a280451cde 0x443ff8793034e) (w 0x128c52340458092 0x1ffc675872e8323 0x135c7478b728447 0x212fc4a309b2))) (q (q (w 0x71c14b817901be 0x1dac6ea81cd0396 0x1cbc01586fd0f12 0x1b1c3c887ff0f26) (w 0x6dc6de866c8003 0xb8c194832b0582 0x65c0ca825f0002 0x1c6439782230332)) (q (w 0xa9c12f86c68003 0x4402480450002 0x69c39787450f26 0xfbc3544001816a) (w 0x4618c816b176a 0x316c31b85cb01b1 0x11ac67e83950726 0x12dc26b889308ea))))) (q (q (q (q (w 0xb8c17486e10972 0x12642584d6808b 0x1b1a06cc4751b06 0x19943c780d90022) (w 0x1c641cc802b0306 0x11d451c4011808a 0x4415186c7008b 0x69c39787450eb2)) (q (w 0x29b2008c001016a 0x3662df82b30542 0x23142d7840b04e1 0xbf4150852309ca) (w 0x381444984b51cc6 0x16fc2f380d91146 0x3660088001016a 0x11d46c389f109ad))) (q (q (w 0x18c430884d681bf 0x37c0c8891082f3 0x143a0c1c7910e5e 0x1e2c4b5819589ce) (w 0xd7c4ef81930332 0xca40bc884b06ce 0x2ed42fa818305c6 0x5e63c8872f1c6e)) (q (w 0x6440c1c2e31221 0x37c0bc829d0652 0x400880d90f22 0x69c38c872f0e8a) (w 0x63a28e95016a 0x2f32008c6671c69 0x2d62c785910a92 0x2d406cc3e71ad1)))) (q (q (q (w 0x37e0158b5c816b 0x5e614482850c5d 0x38d20c8cb851a99 0xdac29741978c46) (w 0x34ca0d3c8a31c0a 0x71e0c785cb04fe 0x16420e5c68f0a85 0x34ca111c51d07da)) (q (w 0x12646d342918b96 0xa864b78bf8853f 0x135a162c41309ad 0xb3626c83e51126) (w 0xb34173c3eb1095 0x1c46d54319976a 0x3fe07f80a88733 0xec63fd88f50f49))) (q (q (w 0x1e0a25bc2a50639 0x2732287c7af0ab6 0x15745aa452f844e 0xcbc19984308a77) (w 0x150e0478d448a83 0x186a2a4c3430f9d 0x355a338c33f0a56 0x87a33ac1f503da)) (q (w 0x158c3bd468b811e 0x156c2a887808d1f 0x1a9c1e486b08d27 0x15843be46fd953a) (w 0x178439a47098ac6 0xdac23d47898bca 0x1fee30c86170836 0xf8429382510b21)))))) (q (q (q (q (q (w 0x23d645b873890c3 0x24de3bf88b70f59 0xaa64d082a90d79 0x25be4d089cf0d81) (w 0x25f6362855b0d99 0x18624c6c00b1bdd 0x18ca4c9c5cb055e 0x26865b8833f0a8a)) (q (w 0x26e617b82f51c2d 0x2f1a4e5c5611395 0xa943f749cf835e 0x1dfc30f87828fdf) (w 0x277e6e282d893a3 0x371a1ccc2270731 0x155c3c049f185ee 0xa9434f4a158ac6))) (q (q (w 0xc741138a478d6a 0x1c43514a9d863e 0xc3c41d4b5d8eae 0x199c3ac48eb91d6) (w 0xd0c4364bc18f0e 0x2f1e0d7858c90db 0x186a5e6cb851925 0x7146d54bfd8a36)) (q (w 0x48609281209813 0x388a092c0650295 0x24b262dc007001a 0xb8c0fc4c958506) (w 0x496183812483f3 0x52606983050291 0x1fba4d3c9a70f61 0x3b421147ef8cc2)))) (q (q (q (w 0x5a40b8869899d7 0xa9422586009a8b 0x17942a44d698cce 0x361e3e281468a93) (w 0x1e243c585e30e5d 0x1c00686949b57 0x148c53f4dad8016 0xc3c18f4db9856e)) (q (w 0x2a5e08d8a96863f 0x2c003800d0d11 0x37160b486de9b7b 0x15226e3c11b0e05) (w 0x38126f5c56309be 0x2ffc3384def8a4e 0x382e45e86568ce3 0x2ba2711c5c30c2d))) (q (q (w 0x7d42c64e278a8a 0x39be0f2898c9cb7 0x2c00685df0d0d 0x1cd273ccc2d000e) (w 0x1cea741c5df0bb6 0x37b2708ce831c22 0x1eba747cc650c46 0x3a4e70087510c46)) (q (w 0x3a563c8861f0f19 0x319274bc3011245 0x182c3d84e99849a 0x188c3bf4e9b8f5a) (w 0x112c50f4e9d8e86 0xbf46e54a1f8686 0xbf47474e9f8602 0x188c3d84ea18602))))) (q (q (q (q (w 0xbf46974ea38ea6 0xbf46994ea58602 0xa342d84ea7831e 0x1c9c31187369d53) (w 0x1d3c0e687ac9d57 0x3abe17e8c4c9d5b 0x38366868e0d0fb9 0x3ac639385d90ea5)) (q (w 0x34ca759c3d30b1d 0x3ade0c78eb58b8e 0xc9a75cc2ef1c8d 0x17643da4ebb8492) (w 0x115c3c24ebd8e72 0x26346104ebf8d8a 0x1b1c0b686a89d83 0x1adc0b686989d87))) (q (q (w 0x58c6d64e1b9c36 0xc047234ec59bce 0x3b261268d1c9d8f 0x133475f83c90fa5) (w 0x1b7a3e9c4c50996 0x1ba275fc6c502c6 0xc92765c6cf02c6 0x24b44624ecd848e)) (q (w 0x2fc417e8e9f1d9f 0x11ea768c5bf1cc6 0x38144518c330a56 0x1eb4311874e9867) (w 0x3a5e0c78e969da7 0x3b563a586230f49 0x35ac16d89c91835 0x3b3260dc129095e)))) (q (q (q (w 0x1f7c2224d6b85fe 0x174c2ea87a89d9b 0x3b662ed87b69daf 0x1aca247c127091d) (w 0x3b3276dc7830796 0x395c4224ecd869e 0x2f0c3ef857d15ce 0x124a299c533069e)) (q (w 0x3b643d547df871a 0xd3c2224e579dae 0x3aee1808eba9daf 0x373276cc1cd1be5) (w 0x34ca6e6c00b000e 0x15ac3f2469d8d3a 0x105c5394edd869e 0x18c431985cf0a96))) (q (q (w 0x3b7e0f882588a97 0x223255bcab70f19 0x2d0c75f488d8236 0x4c47154ee19d96) (w 0x92472d832a9dc7 0x2b41b480409cb7 0x1540494041814e 0x237617f88dc9dcb)) (q (w 0x3b9e35a80710f09 0xe6a595cb2b0d65 0x5401f439b83ee 0x28e0fd80a2807f) (w 0x10da5c3c5e9170d 0xac167443781de 0x1bce2f886f2859f 0x206261ac5691869))))))) (q (q (q (q (q (q (w 0x130c1d248198bd6 0x34d61428d34874b 0x1a2a111c5650445 0x159c430468b8ade) (w 0x3a861798ea090c3 0x3b8a74bc60b1d2d 0x30c6e14ee38bde 0x12fe2b184be9b87)) (q (w 0x243a067c18f019d 0xac46ec490f8bae 0x38ae2f78e2a9bb3 0x1f321e3c4c1078d) (w 0x17646b444c1861e 0x15262af85488f9b 0x248a56fc4b115bd 0x21c0594923831e))) (q (q (w 0x262e2ec898a8167 0x380a6b4c26f1bd1 0x5dc7254de98c46 0x14be187852e82ef) (w 0xe624e5c3151395 0x157c4364e038ac6 0x1fbe18a87ee90db 0x251a0e5c4ed0395)) (q (w 0x197c2ff44ed8be2 0x392e2b18204928f 0xc6a459c02b1165 0xc344e64ee9861e) (w 0x3bb62ae89449dd7 0x306a777c5d50c01 0x19547064c1b85f2 0x2c562b78b148cab)))) (q (q (q (w 0xf1a706c02b1c25 0x171456f43c78cbe 0x2bce2b28af295bf 0x21b2297c6610a5d) (w 0xac748486d8bc2 0x22ce6fc88b29c27 0x2d2748c6611dd5 0x17c476640b58496)) (q (w 0x14ce2f885329d9b 0x353a775c3cb0749 0xcf45834d4f8676 0x2c1e48d840d082a) (w 0x2632778c1e51645 0x24b47604ef383d6 0x3bd61158dfa9d83 0x164a77bc1e503b9))) (q (q (w 0x1c41d24ef98a2a 0x3bf631086be9df7 0x188c35f4eff8da2 0x395441e4f018d9a) (w 0x136c570847e9e07 0x1d12570ca3d07e6 0xbb45a34d759aea 0x381c26c4f0585de)) (q (w 0x135c23684669e0f 0x3c2e2a0876a9e13 0x216e26d885b1511 0x2a263c6844f0d99) (w 0x1d1a786c4a31099 0x1e023a2c7450896 0x1f0e3e187a70abe 0x3c3e3d785590f51))))) (q (q (q (q (w 0x4422dec5bd0f19 0x21f26b9c4db1ae6 0x15643a5487d85fe 0x1eec3cd4f118e9a) (w 0x321e0998c869e27 0x3c563d3822b0d59 0x146476681b50a65 0x1232299c56b1786)) (q (w 0x20c45184ecd880a 0x1df2518c3e51a92 0x354410c4f178ab6 0x34bc2258e169aa3) (w 0x18845a34f198cda 0x18843ce4f1b98ca 0x18843a74f1d8e8e 0x1d163a287529e3f))) (q (q (w 0x35d475186231511 0x3c8611d832c9513 0x1d1c791c6230f31 0x3c9e0388dfa9e4b) (w 0x10610d81e90081 0x1a8a0f4c3c90749 0x4c42494f2982da 0x5c46824f2b86fa)) (q (w 0x5bc35f4d059996 0x49c6074f2d8e7e 0x3cbe0958156981f 0x2742798c2f91c99) (w 0x47434a4f33923a 0x4d43444f358256 0x17dc6d84f37826e 0x3ca436045f78cae)))) (q (q (q (w 0x3ce6096883a9e53 0x16ca79dc56f0785 0x15d41904f3d87fa 0x187c3b24575899e) (w 0x15d432b4f3f8ec2 0x3d0625784908aeb 0x25960858965020d 0x5326dbc1311b6d)) (q (w 0x4bc36a414d8502 0x15643b042818256 0x16c60b4f438ebe 0x1d5c25f86a2982f) (w 0x2c0e581833e897f 0x1c027a2c33d07a6 0x18ac7454f4782fe 0x30de1418c369d17))) (q (q (w 0x1e9266cccd90ead 0x187c3684f179e2e 0x187c3d24f498d9a 0x26dc1dd4f4b8f52) (w 0x15642af877e8777 0x18b278bcf171e9b 0x37fc3b24f4f89d2 0x3d463b0875f0e7e)) (q (w 0x20fa7a9c2850611 0x16da7aac7030c46 0x1a5a7abc0c70192 0x3cd27acc17102de) (w 0x3346668812f02d2 0x1a8a79ac1690d29 0x35166a286dd02ce 0x13524d1c3731345)))))) (q (q (q (q (q (w 0x210c01443d787ae 0x3d761bc88929eb7 0x3d7e047856f1879 0x3d862b780911969) (w 0x283279ec5c51e79 0x28361e8843307fa 0x26b600481371359 0x15340c781f50a95)) (q (w 0x128c53983fb13e6 0xdec246454b8052 0x2b260968ac89ec7 0x3d9619e838d0699) (w 0x118422c845f1605 0x2bf27b3c56707ba 0x2a342494afd8262 0x60428c4f6986fa))) (q (q (w 0x2f6e1a78bdb190a 0x29ca7b5c407140d 0x3b942494f639ec6 0xe4c5b94ee58ada) (w 0x29ca7b6c4611062 0x2b1c2a54b399672 0x152e1f4802913e6 0x26b2563c5f3166d)) (q (w 0x2b7c2194f6f86fa 0x26327b8c3dd07a2 0x9741644f738492 0x3bd60388ef49eeb) (w 0x2d3a7bbc1650d2d 0x46458e4b4f81ea 0x3dee24381569ef3 0x3df619e840114e5)))) (q (q (q (w 0x3dfe014884b09b1 0x3e060b0816b0d31 0x6027bbcf770d6d 0x27727c1c4e5120e) (w 0x6e401e49dd811a 0x29b27c2c59106e2 0x7bc0354f879336 0xa27c4c0a9015e)) (q (w 0x3a7bfcf7f14ae 0x21644294f8b82d6 0x29bc4ea85b09f1b 0x31627c7c5e70c32) (w 0x3e464ca81df0316 0x30a27c9c1931c39 0x179c5ef4f9583b2 0x3e6609886869f2f))) (q (q (w 0x10141fd8f6d0a95 0x3dfc01484a31672 0xf444188f5a8a97 0x152e2a58f7f0052) (w 0x152c2308de309ad 0xb8c76c454b8052 0x3294319874314b6 0x452483930986)) (q (w 0x4cc0968131067e 0x205c209847f0226 0x217c59c8a5509ae 0x152c7bf80290c8e) (w 0x343c2d944c39bc6 0x191e01189c08a97 0x2d5c219841d09ad 0x378c26183d107ba))))) (q (q (q (q (w 0x27d2261cf7f0052 0x3dfc01484c31082 0x217e1c988709083 0x135c24588930fd2) (w 0x130c7bf8b39102e 0xa642080290946 0x572261c12f1475 0x210607a87e9811a)) (q (w 0x1b6a4facf811eed 0x1cda524c6bf02c2 0xa432b4a5b8bb2 0x2ce64b787288caf) (w 0x343e34985550f59 0x392a6f1ce910ea5 0x85c2c74f5b839a 0x1c9c4e5874a9eef))) (q (q (w 0x8400e84449eff 0x382e0148e0a9f37 0x1dec3ab81710d4d 0x3e7e0b886ae9f3b) (w 0x3e863b0816f0d99 0x1ec27d1c0290995 0x3d464e4a5b94b6 0x3e7e7cf87989f4b)) (q (w 0x1aaa66ac02919a9 0x3d667ac86c902d6 0x3e9e3ab855b0ec1 0x1d7a53ac39114e9) (w 0x1dfa7d4c7570abe 0x136a349c6931a1e 0xa471a4fab87d6 0x3eb611589ca9c6b)))) (q (q (q (w 0x1cb27d7c0750e05 0x1cda7d8c77d0bc6 0x202a7d9c7a50bc6 0x13fc2d74fb58186) (w 0x178c39c44ff8c2a 0x27fc68e4fb78f4e 0x178c34f49ff8566 0x133601484cc9f73)) (q (w 0x3c827ddc23b1a39 0x38ec3b14f218562 0x3e843cc48cf919e 0x1f4e01487d29c77) (w 0x110c65080c30b6d 0x9141114fa18bde 0x4601480109f7b 0x1d8a732c2e91cc9))) (q (q (w 0x1d6a7dfc6630cce 0x1e02794cf591e52 0x1eb27e0c7850cba 0x1e127e1c7b10cba) (w 0x34ba7e2c77b0cbe 0x1e627e3ce170cbe 0x1f740e689a70cbe 0x1e9a7e4c0290586)) (q (w 0x36ca7e5c7ab0cba 0x37143ab4db3854a 0x1d8c0b486e89b8b 0xa42658dc51686) (w 0x3f362dd84e48997 0x59435c84c30d2d 0x28ec7c0469782c2 0x1a5c35b8695025e)))))))) (q (q (q (q (q (q (q (w 0x56c03c89f48d2f 0x1a5e492869701ea 0x164a5f0c30f17c1 0x1a7a298c5311562) (w 0x24b27c0c6ad0332 0xb7416d826d03a6 0x1ee0d1807a9f9f 0x29a7e8c8050e01)) (q (w 0x8fc0ce4fd3837a 0x3f5e08e88269fab 0x3ba27ecc1c51c95 0x68c2894ee98552) (w 0x35ba7edc56d06aa 0xa9451a4d6f8ada 0x1e9c0cc8738946b 0x37166e2877a9fbb))) (q (q (w 0x3dca435c86b146d 0x372c7674f73849e 0x17642ef87b69d9f 0x1cec2e9873c9fbf) (w 0x156c3d84fe19fbe 0xa42154fe38f0a 0x133e01484ce8857 0x131a37dc0290df5)) (q (w 0xa421744c78052 0x10c60148430885f 0xe8a216c0290859 0xa41d043a38052) (w 0xe9e01483a68743 0x2bd24c3c029130d 0xa41bb4af58052 0x37e01480de86ef)))) (q (q (q (w 0x1c32075c02901d5 0xa46d7470d8052 0x33d60148cf49b5f 0x65a5aac02916a9) (w 0xa452f41978052 0x1f7601487dc94bf 0x150229dc0290a75 0xa453c45418052)) (q (w 0x2a3e0148a8e94f3 0x3c2a3edc0290fb5 0xa42ba4f0b8052 0x17de01485f68aeb) (w 0x195a014c02911c1 0x182c3d948e18ab2 0x39f45a34fe58cc6 0x10b27f3ce0f11ba))) (q (q (w 0x3842164fe98c76 0xf747ae8bf89fd7 0x10aa5fcc4610ace 0x3842174f5d87ee) (w 0x3fbe1fb842c9fdb 0x179c2df882117c9 0x8400a83709043 0x39ee2f38e7a9fe3)) (q (w 0x6a27f9c4611e0d 0x3fde10d8ff5803e 0x325a7fcc343085d 0x86a7fdc2b3055a) (w 0x812630cccd18c2 0x242a7fec6410c7a 0x242e31e863b0c72 0x2f3c2738c850a31))))) (q (q (q (q (w 0x17441be834f06f2 0x3ffe7088e371fbe 0x1aca800cf9b17b5 0x1b441ea87b30df6) (w 0x11a45e7879d0776 0x3f7c224846108b6 0x3ffc422834f0ad6 0x40021eace371c22)) (q (w 0x3ffc51383d5010e 0xf567088e370ba2 0x55c0648bbf0d0d 0x17440778b6f15d6) (w 0x3f7c71b84691c22 0x3ffe63780ea95d7 0x1a1a801c2890571 0x27f40ad80f501e6))) (q (q (w 0x3d40798f98a00b 0x196a7ccc15b02b2 0x126434381311dca 0x1e72772cf99127a) (w 0x3e6c2248461130e 0x38442e880951dca 0x38dc7cc8fdf07aa 0x1c7c03c8686812b)) (q (w 0x3e6404a86b31dcb 0x1e0a04ace37127a 0x25604a83d51b4e 0x1e741eac4611471) (w 0x2567ef8e37012a 0x11847ccc4a509ad 0x5bc0b0879d0dd6 0x3f7c1ea8e36a00f)))) (q (q (q (w 0x3b2458d8e78a013 0x58c35986eb1cfa 0x1d94804879d02da 0x1b447ef8095200e) (w 0x384204ace3715d6 0x2543d985d1160a 0x2bae1f18e26812b 0x144a713c4a50dd5)) (q (w 0x1dc1e0451389ce 0x3b261c6833e9cf3 0x186c30c85251801 0x3f7e1e284cc9803) (w 0x29f2803c05b144d 0x151c6344a7d8aca 0x40262e48ad298d3 0x402e57481f114f9))) (q (q (w 0x193c31d85f7099d 0x1cea2fbc6430c96 0x4643434095812a 0x2a5c6d2900d82ae) (w 0x40462ab8656a01f 0x1bac0b8900f0d65 0x403e0b786d102d2 0x21b2809c0950cad)) (q (w 0x395434350158a2a 0x1acc80780e901da 0x5a40b886d10dd6 0x112c263500f82de) (w 0xad454f50178cbe 0x123a80cd0170f6e 0x126458c80d5081a 0x1b4407787912032)))))) (q (q (q (q (q (w 0x21c02a816d1db6 0x2472a89fd0d66 0x1a1a247d00f0eca 0x25e280cc0ed01d2) (w 0x1b440b686b31dca 0xcaa80dc48f2032 0x5641818145013a 0x1acc80d80bb0182)) (q (w 0x123c80c86d102da 0x4042247d00f0eca 0x1c7c80c500f8cc6 0x58c0b386d10d66) (w 0x2d1a247c48f0dd6 0xaac5a3501b849a 0x55a80fc2b1203b 0xf1480b5021891e))) (q (q (w 0x1acc0968ee4a047 0x56c08f86eb02ce 0x3b92247c48f2042 0x40860ad81570232) (w 0x2c6c62a901b0659 0x27419181449637 0x54477280bb16f2 0x197432b409d9636)) (q (w 0x408404e89788177 0x123c214879c813b 0x352c17d8cbc8853 0x56c20f80f700d2) (w 0x2441e884330fe2 0x1a643e87c50ade 0x21f473e8fbb168d 0xd940348ae09637)))) (q (q (q (w 0xe547bc868680d3 0x20c422c80850116 0x1e7458d8069200a 0x1f142b9809d091e) (w 0x47c58e40698852 0x1e744188459072a 0x2c6e21487c5091e 0x107c58c811f18d9)) (q (w 0x1e7451e847f197b 0x10a41b287c5091e 0x1eba58dcb1b013a 0x2c7408e87511bf6) (w 0x11ac3fe83951656 0x1f14247879d1126 0x1a4391822b0852 0x1a658d809d0d66))) (q (q (w 0x2b0c2338a3d1979 0x1e7403487b31fce 0x1e74252809d091e 0x12943ce4069891e) (w 0x1e7403484d7091e 0x34343a84069891e 0x10a6809809d8056 0x1e4439d809d15e9)) (q (w 0x136c26c8a290ffb 0x1ff258dc48f0f3a 0x352425884d708b2 0x1acc247879d1636) (w 0x1b4403486eb02be 0x3b947e947fd8aaa 0x1c7c564832d00d6 0xbf41798f1b049a))))) (q (q (q (q (w 0x12c426b841d0c62 0x123c3ce8d4907ca 0x1bac0af86b31d8e 0x1ff452980690da2) (w 0xf963c1848f0f3a 0x1e7432e83190f6d 0x128c62247fd891e 0x123c3ce87fd07ca)) (q (w 0x1a4375815f0d66 0x18ac2c943e58da2 0x216a3fec32d037e 0x21a43fe8b4703e6) (w 0x94c1f7804716fa 0x57c35983e50f66 0x1e7436880690dd6 0x5dc1034069891e))) (q (q (w 0x2cac2b182cb1be6 0x81e3ba87a30f06 0xf9608580ed1ae5 0x216e26b813f0211) (w 0x1a4247825f0f39 0x293403482b51637 0x50c05283e4997b 0x135c26d8dd911c6)) (q (w 0xcb40748b1b08ea 0x1a465e901f0652 0x238a052c48f0f3a 0x135c26d8dd9007e) (w 0x41c00a80a0807f 0x41a050cb470516 0x2840c681b9027a 0x55c01f847308da)))) (q (q (q (w 0xcb419480a502b6 0x123c3ce8cbd203e 0x3eac359403f80d2 0x212c375847302ca) (w 0x1d94247879d0972 0x155432b4069807e 0x296004897a8143 0x1a42478d470f39)) (q (w 0x1bac1ca8b66827b 0x2a0409e86b302ca 0x123c3ce806909ae 0x1e7426c803f0eca) (w 0x1bac08f8069091e 0x1d9409e86b302ca 0x12e40234069807e 0x1b440b08e26827b))) (q (q (w 0x1e7401f876500d2 0x47c7a04143891e 0x50c26c8d490826 0x58435986eb1cd6) (w 0x1d9403486d102d6 0xfe247879d007e 0x404a034c30f14f1 0x17c41ac41438056)) (q (w 0x1e721accb6f0882 0x30434343e589aa 0xf141e483e488eb 0xf2433284ce87cb) (w 0x1a62ab8068891f 0x12e632f8fe50f6d 0x1cfa4bdc1351849 0x2eea53cc02b1a1a))))))) (q (q (q (q (q (q (w 0x1544d64a818ada 0x2d9e1e28dae9637 0x18c265ec1ed1d15 0x7cc0584d73850a) (w 0x18e42ce4dd983da 0x25a42064e278c76 0x6462c83709cfb 0x1c65843718352)) (q (w 0x13c1cd400b8016 0x385a027c3bf0156 0x38cc055ccc70cce 0x254c29285470c2a) (w 0x1e6c332875a8737 0x10cc5eb4cb19f7e 0x210c6584bd79962 0x1d9457787289e37))) (q (q (w 0x2bbc3984f798ebe 0x3de27dfc7970f3a 0x3ac7bccfbf0cce 0x3c6e59b8f1a9f7f) (w 0x3c6c2308b371961 0x18bc17b80aa9fa7 0x33fc2894fe59ab6 0x15142c78ac5041e)) (q (w 0x212c19f834f1dba 0x116422f85671606 0x3f4c46a88cf07ba 0x3d9c40f420f9e36) (w 0x17c42f588d5119e 0x207c467420f841e 0x224189451391aa 0x2b160ed81df0006)))) (q (q (q (w 0xc4a581c5271fc9 0xc4e0ee8b230006 0x3c6e3cb86670ebd 0x3d9e3cc86670ec1) (w 0x20e47e9ccdb17bd 0x3f9e14e85e71ef2 0x3ac66e8ff71999 0x35c27fbc6411fce)) (q (w 0x2aa802c527036e 0x1e72809cc69050a 0x14e47a884df0cce 0x73478d863d0c72) (w 0x1ca229cc8391ece 0x3aa7a8c7310cce 0x408611f901b8a72 0x18cc5098c690155))) (q (q (w 0x36f43328cc6a04b 0x2fc414280ab0366 0x129c3188a6f0c32 0x14944ae50278b92) (w 0x186a4aec9ed12a6 0xcfc292839b200a 0x2574410834d06f2 0x2f5c813881f136e)) (q (w 0x28e4658439ba04e 0x20e46a98fbe97af 0x10927dfc29d0c82 0x35e09a848b01ae) (w 0x320438084031761 0x2eac1d6821d01ae 0x6c47df8c1b1ede 0x187414280ab056e))))) (q (q (q (q (w 0x179c32c85830b0e 0x18c4107839b0bd2 0xcf419d8b6517e2 0x2f5c40f85130b92) (w 0x149c802861c81af 0x2b14630901a9837 0x2ac30e8bdd0b0a 0x14fc06b8c1b2026)) (q (w 0x17245b2863117e2 0x1964320833b067a 0x83c1cd85e70bd2 0x35e5eb881f0a26) (w 0x406e71982af0c39 0x406c05590051219 0xed473e490d9ae2 0x14062890d1f0a))) (q (q (w 0x1964248840d017e 0x254c2a38525136e 0x179c1a68379067e 0x207c06b820f0736) (w 0x1d92486cbd70a26 0xd2280dc79d0cce 0x6140554ff19fe2 0x24340968ff10312)) (q (w 0xcfc4a985250a8e 0xd344db837906fa 0x144c1cd85e701ae 0x35e1078bd7103e) (w 0x2a3460b808900b9 0x28bc12a405d86fa 0x151c3128c1b1ae2 0xf64289852512a6)))) (q (q (q (w 0x24365eb80d713da 0x12241da89391879 0xabc7c2805d121a 0x1874055837104aa) (w 0x35c47f8806d1836 0xf6429285470c4a 0x27b425584af12a6 0x17a45eb881f01ae)) (q (w 0x83c289839b0cb2 0x233c2388cb080bb 0x128c1b284d880db 0x198466340d780ba) (w 0x2d4c78d439b9a5e 0x139c80d8bd10a27 0x18f431c8e63121b 0x159c1b5858b0a7e))) (q (q (w 0xd947b3837300da 0x28be02e80d711aa 0x14fc31e86391219 0x35c46a8f6706e6) (w 0x1b42b383650b16 0x2752486c05d06d6 0x38142f385b3200a 0x28bc2428625121a)) (q (w 0xd942b3836b0b16 0x35c46a847700da 0x4014809490d80ba 0x406a4eac8d50ace) (w 0x27547028a7f0a26 0x23547b3890d0c4e 0x18f431c837301ae 0x159c1b5858b0a7e)))))) (q (q (q (q (q (w 0xeec02e836500da 0xcec1b0806d0ace 0x61412a40d780ba 0x35c4564808d0122) (w 0x27b42b3837d0782 0x35c19f8a590a8e 0x3aa12ac05d06f2 0x20e45628e09168a)) (q (w 0xdcc3208ac91362 0x83c12a85871ece 0x29642a3853f0ace 0x104c3f9846b1902) (w 0xde419f841d13da 0x196a12ac05d01ae 0x159c12a85138c12 0x202446a425580ba))) (q (q (w 0x95606b89ed04aa 0x3aa3f9c4d911a9 0x20e40ef8e09043e 0x9c7b386411362) (w 0x11ac4ea8e6106b6 0x9541d483b50fe6 0x104c318853f0a8e 0x27b419f841d14b2)) (q (w 0x35c02e820f0ace 0x9e1be837906e6 0x9c46788931961 0x32c2013c05d06f2) (w 0x95602e88cf13d6 0x31042098bf50819 0x17410789ed13de 0x17612a802701ae)))) (q (q (q (w 0x61c0c281890735 0x128c34d8f691882 0x159c02e88d507ba 0x16ba013c02704aa) (w 0x137c713405d8bce 0x18e45e782a081af 0x137c2a2853f0c7a 0x30dc27288c52036)) (q (w 0x27547308f1b1ece 0x151c0558e330c62 0x32c44308567204a 0x83e26c88d5004e) (w 0x1f4027801b0781 0x109459f84030312 0x16142f5833f1576 0x83c30e86190a4a))) (q (q (w 0x2754182828b1cc2 0x15140558e330c62 0x159c43090250a8e 0x9c26c88d51962) (w 0xf841ef8cb0809f 0xc4c7f3420f804e 0x1894122861d01d6 0x2d42f48d710c56)) (q (w 0x129c4ae852512a6 0x83c013864113da 0x13c658856711aa 0x32c42b38c13041e) (w 0xb5c41c425591aa 0x1f459181891bf6 0x1f9473c848900de 0xcfc7b383610776))))) (q (q (q (q (w 0x2ac11085450c56 0x2354430841b016a 0x954073824501d6 0x9c107804f0ace) (w 0x162a013c6411962 0x159c12a80270a26 0x128c10788d51962 0x1dea013c20f009e)) (q (w 0x13e01387570cce 0x1f63ca86670eb9 0x39e4f683ab1711 0xb0c65886412041) (w 0x9561618538841f 0x10bc06e8c9102b5 0x18ec10780ab0543 0x9c0278f1b0686))) (q (q (w 0x11945e0825501d6 0x151c320844911aa 0x39c47b80610a7e 0x32c446a802717d6) (w 0x162c3068b02841f 0x22aa16bccb111aa 0x10bc06e8b251646 0x9c31d82a10c76)) (q (w 0x13c5e083430892 0xc1602d89ac8543 0x2f7c11f835b83ba 0x2ebc31582a10156) (w 0x2f3c2a380270bce 0xcec46a8cb10a8a 0x16fc3128bae8543 0x23dc150865a8737)))) (q (q (q (w 0x83c41c82d701ce 0x32c446a80271e36 0x2f3c6138ace81cf 0x17a428d8ae90a8a) (w 0x32c446a802701ce 0x174065880a81cf 0xa747bc88d5118a 0x159432c88d50c2e)) (q (w 0x32c42b480eb1a3e 0x3392107c8390c82 0x2ebc3158fd3060a 0xa8601388d50736) (w 0x83c1508f5d00b9 0x9c31d839b0c2e 0x347c32c88d50892 0x159478d8bc10686))) (w 0x150c04f1962 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,8781460923237484789902),(6,98967590600851),(7,657604719695413264),(8,4501537039220809932859),(19,13893107841),(20,7453178230496528367648),(21,516155),(22,71937949244078813296541831),(28,954875282531164297),(31,16241279009),(32,4827649293459813953034050209955974),(33,14352192925980401221638),(34,16711950489),(35,132506252443793),(36,15101264072),(39,123158188269646),(46,1121530463943147730),(47,16510673071),(48,9187564047075276095689),(52,549504033309073455),(54,1080983221070987393),(61,8781690607368437637255),(62,123158188269669),(65,62871780364736984255660168),(74,16241320050),(77,609131486839636622279615561863),(78,16241279039),(80,4722915986902954401854),(81,1080969473349263407),(82,1071953480082743435),(85,8265006135117924860033),(89,135803578810507),(90,9187564047073665196177),(93,4501550554418812665918),(103,869294244422115472),(107,4759782451802939383890),(108,132505379938449),(111,576523981604839483),(115,8781659104713249390721),(117,11677450286),(127,65591900248762061748813964),(144,7896048723000072126550),(146,990887036314665105),(158,132506251927697),(159,121508115734677),(161,8928800659505587011643),(164,990891434361176217),(166,66497856869826268782346380),(187,247607957310063223079140941863),(188,15839207605),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,851243555451494426),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,1085498367919227056),(202,9076888082933775646886),(203,576525630872313915),(206,8781442908838773768327),(210,95668787273862),(211,9187573055373639614641),(212,126455112851590),(213,8523413693780991524998),(217,1085491220020134095),(227,136905305268403),(229,33853944681719847509622818),(231,2170465435547780508135207559380998),(232,36876296263881447094837259),(234,1085463729074913426),(237,102266259734699),(238,95669055742090),(239,102266125508746),(240,113809252540462),(244,4169428084752130891790),(252,8707655931444491026493),(259,2698670585621126913788916468872985061093662746),(263,73753293585117884561440897),(267,8781717634463827353766),(273,1085494517279621265),(298,599232500513758001304804220975),(303,136355684032665),(305,117660227428438),(308,37178785752499914044407826),(312,102266662445202),(313,133053390684339),(314,133052988022930),(315,945852139351228554),(316,14094540954),(320,1116995522328051832),(328,1121528261228535980),(335,995357646566055968),(336,39715493879622313230057393083534278785),(340,136349642924089),(350,136352328261784),(352,136351858401432),(354,123709823819987),(356,4464575972337149952047),(357,549472143847866394),(358,136904298954897),(359,549471593488007194),(371,123709890896017),(389,4353895520541424107599),(392,7785057472245811241030),(393,71939572733228473677873323),(396,16711950481),(399,4722659249833994739744),(411,14942313105852063088706),(420,1085481323139809415),(422,1089992070465749194),(424,1108003719726096519),(425,14563532854),(428,534855084482648927517243785350),(429,8929188004811695816875),(433,133606300901577),(440,611612505590990670080905642151),(443,18279035125073978580615125630349525058),(449,4501501008774590865485),(451,1121531561642492085),(455,111611974123661),(460,4058639516323945988113),(461,75264672243077557465497804),(464,495439944778072134),(465,495439944778072078),(466,463918595744325646),(467,495439394686681102),(472,16108011631),(473,74962293218737005958660296),(477,8892402616801443791046),(483,544988886527975456),(490,16711950551),(491,1013430876934627529),(498,73148129626917696531210319),(500,132506252378321),(506,14832722062),(508,963154227155478182242072313940),(519,921064265893571236389594759218),(529,927821796849270862),(532,1089941486756053102),(533,531473140380483654),(534,531473140380483606),(535,531473140380385302),(536,531472590289027094),(537,123709286916303),(539,118207634554904),(542,1112498519569260690),(553,74357719596934552620490887),(563,132506252443860),(570,8928922272640055427186),(574,6973445756352802979872),(576,14564368538),(577,113809990819886),(583,4169401058206027358240),(601,1013428677441200273),(603,38690090632502035968614432),(604,1089977221353717857),(607,510089329938044392780948045871),(608,4722659247634904252433),(609,12550545547),(611,576514084792107088),(612,134703127953589),(613,326705303759601306392072420910147715137598),(614,576514084792041504),(615,576514084523606048),(616,4169401060405654323217),(624,13282155690358707970088),(625,136355885244595),(626,1884387),(627,1982691),(628,15906513073),(629,932347939015483531),(630,1040449725516693654),(631,6161892629037869097010),(639,616568497505131286281810755783),(642,134704738697416),(647,133054732320879),(652,1040455773166624934),(663,4464404830053214715921),(664,74962293209714411527741616),(665,9150666051479267893455),(669,4722884455656503885871),(672,64877025058838),(673,8781690624410935222407),(676,3800470679781707800623),(677,9150684072474041794738),(698,21270122678718304475071195484671901728),(702,1117024664621293736),(715,123709823754385),(720,9039454100151123722290),(733,75264635322574957832405161),(734,126458199400534),(763,299617459219596615550576746528),(765,9113732017739451981959),(773,16712081601),(799,4169256924873861890073),(803,13892903047),(806,1090000864813670546),(808,1071970524324905102),(810,1425471),(811,576527830432464958),(820,14351864145614343323654),(821,71939572733228475556675718),(822,963869287847886934),(823,14315123789751604543522),(824,616568497357498778649835798697),(825,116010960453811),(826,1121528813870096557),(827,14315123807345938333762),(828,1035908187906162790),(829,14765154446),(830,869297544836251801),(831,8265010638717283205166),(832,38688024583653881836445721),(833,13892788359),(834,1071971074416165003),(835,1089951383434608754),(836,1080944184179867760),(837,932341341542989959),(839,1008919573678522415),(841,16107815023),(842,702641815480746012),(843,7932942210597533524001),(846,134156526256305),(860,684627416971264024),(874,1116972981198831736),(875,6420169582762187407393),(887,6825826766117115674662),(889,1040449725315334286),(891,1695883),(892,8486466091509342396455),(893,508960090112598033),(894,1080977169931051089),(895,1532054),(896,842270998531358858),(897,80273610948714),(899,544971292731129894),(900,126457662529583),(901,436896997308817433),(902,576523981403512894),(910,1163403),(911,1187979),(912,116009685147786),(930,9150593984536695742522),(964,15436013655),(988,1085498367650930891),(989,8264925050529462878257),(990,1035886192102858791),(991,1085495067505197165),(992,508960089509019718),(993,131956832059503),(994,14832836817),(995,1071970524325290126),(996,544997684231815238),(997,131956831797359),(998,4464580493531110973495),(999,35667370426252419142180911),(1000,9150621011627119288416),(1001,614090802635468669987398058016),(1002,119311441690777),(1003,12886327359),(1004,38690090871222504912330807),(1005,4722915986902954598462),(1006,12483674158),(1007,130306893521050),(1008,74357719529374510963351687),(1009,119311240405195),(1010,8781627576767011668110),(1011,116562259992721),(1012,113809789468807),(1013,33249260347934903160397866),(1014,1108003719524958361),(1015,4464621008333423632416),(1016,1204366),(1018,86321931640974),(1019,12482781247),(1020,136354878636151),(1021,616568497505045712391198146712),(1022,72845935029516825448022185),(1023,16644751479),(1024,16644882551),(1025,33249407921889691860066318),(1026,1094477525801844870),(1027,1108003719860527254),(1028,132506252443855),(1029,102266997989522),(1030,134153036472491),(1031,16375980203),(1032,121508920557632),(1033,990898031430942860),(1034,6530642832140206948390),(1035,15101296794),(1036,1121523864993988761),(1037,1121531563454644402),(1038,123709622001783),(1039,132506252411087),(1040,9187573055922724602068),(1041,15973802199),(1042,14429659278),(1043,14429667481),(1044,13892821137),(1045,13892968602),(1046,963850593868234838),(1047,78620316319790),(1048,123709622509772),(1049,657604169670508590),(1050,4722659249834732945440),(1051,132506252411081),(1052,1008911882130563130),(1053,864771402066083904),(1054,1008886590141939808),(1055,837749804301860922),(1056,118211392782471),(1057,15101264079),(1058,1040449725382910154),(1059,15101190297),(1060,123709890855112),(1061,15101305032),(1062,14765531309),(1063,9076870067984033980582),(1064,13893214362),(1065,133605160050886),(1066,1843354),(1067,12617752716),(1068,1040449725651321031),(1069,68010047157495888950247560),(1070,134155184119995),(1071,1121529912643690701),(1073,113813011087535),(1074,1080959577744744497),(1075,9076766473647597731975),(1076,12953493680),(1077,74962256122560483270262928),(1078,3837386685927263756335),(1079,134156526518481),(1080,136905507045596),(1081,134155184251085),(1082,9187577558422571786409),(1083,136353267245134),(1084,117660630048832),(1085,80273610948662),(1086,106114617548957),(1087,12953444525),(1088,1117010368217661497),(1089,14832795848),(1090,1117015867252219958),(1091,9187586568370538348697),(1092,1117015865775882297),(1093,113811198787734),(1094,13892821131),(1095,13893066891),(1096,123705326420022),(1097,136904298930380),(1098,12416393279),(1099,1071970522580246698),(1100,8781496958631842013354),(1101,11745312907),(1102,102814606057614),(1103,10537345171),(1104,12550611091),(1105,136905506881720),(1106,103366643761291),(1107,869297544769192109),(1108,106115422896282),(1109,12550586510),(1110,35667554925223303713710118),(1111,864771402401169472),(1112,4243233079294842822703),(1113,1035860353109843982),(1114,96217603424395),(1115,508960090113040416),(1116,105562713473087),(1117,123158187999295),(1118,136352327721024),(1119,136354475204704),(1120,16510476463),(1121,1085473625686343855),(1122,136905506963634),(1123,684625766025912344),(1124,11208409222),(1125,15101214874),(1126,136905507012824),(1127,136355549544577),(1128,9187528005075795230806),(1129,136355549806721),(1130,136354475802753),(1131,9076883578782177681577),(1132,136354475286582),(1133,123708951339183),(1134,132504104575133),(1135,16174817453),(1136,4722915986902551945278),(1137,8154433764214355206280),(1138,120960373612683),(1139,8929061886975671803965),(1140,927847088032440384),(1141,7084333430913241235519),(1142,1117019166458519654),(1143,1071959527463968907),(1144,9113727496545490886798),(1145,74962293218737005958398120),(1146,8854874052928253378592),(1147,1085498366644265136),(1148,16107552879),(1149,1949815),(1150,123152752181295),(1151,123156980162656),(1152,9039481123398356893752),(1153,74357830281905344559300776),(1154,1112510067193118872),(1155,127007553347719),(1156,133604085809291),(1157,46548403833107027887276074),(1159,4722911482202070384665),(1160,517946946456313882),(1161,12617998514),(1162,71939794175231497467723872),(1163,14429937817),(1164,136352328261805),(1165,115462546604170),(1166,4722875442959758254112),(1167,11476877451),(1168,136905372737757),(1169,1117025764669620397),(1170,14429937811),(1171,13825335350),(1172,8781695141208057757735),(1173,36876591452328370553446455),(1174,98968060395688),(1175,6604483882421530288226),(1176,6530642832140206948366),(1177,117655193960495),(1178,1108019114164330709),(1179,8855364955184449650720),(1180,102816753819802),(1181,1532046),(1182,1761427),(1183,35667554709024130031992854),(1184,9076870067985174356103),(1185,7896039728446677811286),(1186,33249407921889691792883726),(1187,4464643554371925901368),(1188,66497856631103600076849208),(1189,62871522186868501603516555),(1190,6604465837232668205094),(1191,106115355795602),(1192,7084252339176946802713),(1193,1121528814205788361),(1194,12550815914),(1195,118210050777259),(1196,6825975415691614281778),(1197,4169459592354651783182),(1199,1117028512710705267),(1200,16040878255),(1201,828755250638954631),(1202,55616786497414924738887814),(1203,10335936647),(1204,14161174670),(1205,135797739929686),(1206,1116998267818156087),(1207,1116998270905163831),(1208,136905774481494),(1209,135797740027990),(1210,135797337145398),(1211,117657945956491),(1212,1286286),(1213,927844337710162058),(1214,113259899117592),(1215,1085497268072218825),(1216,36876480744838482845556778),(1217,963854992854335627),(1218,8781587041617827709063),(1219,508960090112655377),(1220,123155705282656),(1221,4464503913093844484121),(1222,98967590625448),(1223,71938576482931211188355214),(1224,11208343687),(1225,1121531561642467481),(1226,9113529338161618075786),(1227,1466515),(1228,1108019114164265138),(1229,6973445756352803045408),(1230,6530723898583773806624),(1231,9187550532427432263849),(1232,1085484071852146845),(1233,61357486868970853215559722),(1234,14429569159),(1235,1116994973847191595),(1236,16175079631),(1237,1654941),(1238,1089988771125354635),(1239,1112507319017750670),(1240,14765670587),(1241,120958897037493),(1242,4722911482202070376473),(1243,132505379938511),(1244,1008910232930549856),(1245,33249260347934903093248014),(1246,1089992620221554834),(1247,14161232019),(1248,13892763783),(1249,8929093429219252453522),(1250,1035951066040360999),(1251,8264830478787793731680),(1252,14295728282),(1253,463901001410535438),(1254,38690090632502035633012768),(1255,609138438975003871658112303271),(1256,133054732394574),(1257,9039454100151123853362),(1259,1071952928111419431),(1260,9113623928597871190151),(1261,38688024583653332080656413),(1262,130855844044935),(1263,846779546229653676),(1264,968388282986913931),(1265,1117015867252736089),(1266,1112442440247590937),(1267,75264709154593298808848550),(1268,36876591447815424003498039),(1269,136904298930383),(1270,1810632),(1271,14094516424),(1272,132505916629165),(1273,1117025764334338260),(1274,702645114417717281),(1275,1013429227600077003),(1276,9150675048229672149130),(1277,7933045819780329840787),(1278,10537255051),(1279,1121531561642565801),(1280,9187564043225576104141),(1281,15101264077),(1282,5571448169104933314598),(1283,120960373448851),(1284,12013715603),(1285,1085485721589465289),(1286,74357904037347644772311190),(1287,74357535124984718876623054),(1288,436896998114123801),(1289,15839494325),(1290,131955220668463),(1291,1071960626908471438),(1292,1112510065985036430),(1293,932341341543014542),(1294,120958292803731),(1295,36574359938868021761269782),(1296,9113529338161618182286),(1297,116012101058702),(1298,133605092835482),(1299,1040449725315760270),(1300,123709890961623),(1301,3800425643785434161174),(1302,9076793497994342793366),(1304,9076811512392784724113),(1305,1040449725382910157),(1306,334878226947023461291891373902856901287974),(1307,1116998823077904536),(1308,1843416),(1309,10335953035),(1310,1117016417008984216),(1311,8855428066609309745324),(1312,34156212967058508257304590),(1313,4340792216068984735397028978540558),(1314,10403078286),(1315,1116971876787626000),(1316,6862891440529069260833),(1317,869297544030929050),(1318,12953518253),(1319,14429921343),(1320,1035941169227751463),(1321,1843408),(1322,15101296841),(1323,1843401),(1324,15839469781),(1325,16643973226),(1326,977398780709625990),(1327,436899747295928349),(1328,133605160050838),(1329,1117015867454570701),(1330,12550643862),(1331,121510599155912),(1332,553978492321464352),(1333,4538335941879778246681),(1334,16376406204),(1335,1121531563521802409),(1336,1108003719927636118),(1337,120960373604556),(1338,1085498366912733360),(1339,4464404833902378024992),(1340,12885426239),(1341,8892402629997260972201),(1342,1121528813870252208),(1344,16711999663),(1345,134702725243050),(1346,38690090871215908446470169),(1347,9187586568371679142057),(1348,9150548933144977825881),(1349,1040449725517127830),(1351,4722915988552020713534),(1352,1071971074416623761),(1353,13892763793),(1354,963853893275631759),(1355,86321730297995),(1356,116011027513491),(1357,86322065752118),(1358,614061785537713993934566711328),(1359,12953518237),(1360,11745337483),(1361,13892796561),(1362,1085469777194246313),(1363,75264709168105747360973009),(1364,13624361099),(1365,133605160050823),(1366,1071971074416656519),(1367,515044718053547159299254501514),(1368,128106058088617),(1369,1112521613071884457),(1370,56220806572727744059539488),(1371,1008923974476578905),(1372,130855776862347),(1373,71939572733229025648525512),(1374,8929188018558074314926),(1375,1121529912979284173),(1376,15906521293),(1377,132506252443863),(1378,71939572733228474483179691),(1379,9150675064176349200591),(1380,14765695123),(1381,113811198754963),(1382,106115422691473),(1384,102816082534545),(1385,1121530463808970968),(1386,36876591452328371157786706),(1387,115462278439051),(1388,35667370430758769427931215),(1389,102266258841655),(1390,16309387477),(1391,1094506665947603148),(1392,614090803336724210853124178064),(1393,134156258123976),(1394,16309403879),(1395,1040450275608510671),(1396,1121528814205984976),(1397,1121528813870391501),(1398,1163287),(1399,4243215040154167599151),(1400,4722659247085215547417),(1401,9187564043226314031272),(1402,4722915982503162921015),(1403,95669055742107),(1404,136902151209141),(1405,134156727894231),(1406,14765629579),(1407,120960037904523),(1408,8781686124661746294989),(1409,5050924178894925745583086393319553),(1410,16510755047),(1411,8929188015255713890442),(1412,16510673103),(1413,74356870938581184680190095),(1414,12952510513),(1415,1121531013564604623),(1416,9150675063623774535852),(1417,103916332540050),(1418,114363102445743),(1419,119311374598343),(1420,120956816359563),(1421,1089988770118361227),(1422,8117522241875204046988),(1423,123708816728209),(1424,8855306451275415355536),(1425,95669055742095),(1426,12617998506),(1427,4888650045273050192476414616731680),(1428,16309428455),(1429,8929151952371149299727),(1430,9187564043226314375342),(1431,8744680032228582244526),(1432,8117490733722457489582),(1433,129757137608891),(1434,15101198541),(1435,16510755023),(1436,1116998270905221177),(1437,1121529912979325133),(1438,8892141388229699272872),(1440,8929021365024385925136),(1441,4501537040870077489214),(1442,8781442908838840983698),(1443,1089970077414260850),(1444,1085497268072095913),(1445,1261591),(1446,5050929131561038909086828715180064),(1447,14429593735),(1448,12550643854),(1450,4722884457307113709630),(1451,134156526518476),(1452,11879637135),(1453,1116975727226069046),(1454,7600923328665922953231),(1455,132504104689837),(1456,1121528263376208072),(1457,136905372737756),(1458,136905037021384),(1459,941318849084194848),(1460,12953550897),(1461,1108003719927160967),(1462,94018647244934),(1463,1108004270019068057),(1464,14832697501),(1465,1117025764334338265),(1466,869297544769175725),(1467,16309346511),(1468,12953452701),(1469,1085494518957662409),(1470,132504104698001),(1471,132504104444049),(1472,990911229328998604),(1473,8781519470032237764750),(1474,1085498367919333552),(1475,1121523315305357481),(1477,133605831139541),(1478,1108019114164052149),(1479,130305953980554),(1480,74357719524866509396623495),(1481,133605428011155),(1482,8892199940522480361641),(1483,9187586568371948028113),(1484,9076838533990616080519),(1485,65289816507438526236926088),(1486,1117028513717321907),(1487,132505044328583),(1488,136905506889943),(1489,134156593365165),(1490,869293696008708231),(1491,1040450275608019079),(1492,8966108527751958323354),(1493,14765605051),(1494,106115422830746),(1495,8929215041255417430220),(1496,133053592002706),(1497,1089973925570625682),(1498,16711950544),(1499,1121527164938453209),(1500,1062970470889316507),(1501,16712057063),(1502,132504104665233),(1503,127008090284167),(1504,1008923977161121878),(1505,1044962122311327951),(1506,1261583),(1507,8892402629997260775591),(1508,134156593627341),(1509,133055068405939),(1510,4888650045273640853155868172484752),(1511,136903762043084),(1512,1121523315976560841),(1513,136903761952921),(1514,136902151110809),(1516,4722803379867624931353),(1517,74357461274957478961954950),(1518,136903963140277),(1519,1089974476467503274),(1520,4722875425365692899360),(1521,133605428265141),(1522,9187573055922724569288),(1523,75264413966151874183364782),(1524,133606502006965),(1525,16712098030),(1526,74357904041835846471565366),(1527,1085495067303846033),(1528,16376365229),(1529,1117025764669882573),(1530,1121529914052993224),(1531,74357719601440902301999273),(1532,9187564042676491460815),(1533,9187586561771723751605),(1534,9187586566722344911032),(1535,9187586566172521988309),(1536,75264709154581202838585528),(1537,1121523315305160857),(1538,136905641001160),(1539,1089992070465708237),(1540,6309281904905026920462),(1541,72846562326917117336223944),(1542,123709890822301),(1543,111064097464459),(1544,534854176828936418478844510361),(1545,16712057047),(1546,14094516411),(1547,1071971074416402571),(1548,95668787273871),(1549,75264635367604907799077033),(1550,8265069165717538734161),(1551,644068078464188462),(1552,106115422896298),(1553,103366643761309),(1554,927826195768303754),(1556,8486434615247936536710),(1557,134156257861819),(1558,98967590600758),(1559,9113741038131101425834),(1560,990869992609202230),(1561,5050929131259176821492131644645528),(1562,132502896590993),(1563,14765433011),(1564,10268860558),(1565,14765670547),(1566,8781487944834846146698),(1567,74962514606684188628893874),(1568,14765605011),(1569,102814740168758),(1570,123709823770769),(1571,1112502917145215009),(1572,106114684625049),(1573,106114214731921),(1574,106115490029721),(1575,106115020071065),(1576,1099011912359174291),(1577,1112516116586635318),(1578,106115221594269),(1579,8781582520977380917393),(1580,135803042070695),(1581,810742502202146832),(1582,72846488431829688402452620),(1583,14765400237),(1584,72846562331425662349729962),(1585,1040428282691272873),(1586,837768498281513018),(1587,103366643761299),(1588,1085498366040187053),(1589,644076875631173686),(1590,66498447057536491931697290),(1591,11745280145),(1592,4827728531292590850953033294864422),(1593,869296444452053046),(1594,70125667476928928400097416),(1595,1040448076048294042),(1596,1117028513717313716),(1597,837768498281513023),(1598,486447590205251631),(1599,7933036814230610911367),(1600,14094499994),(1601,134706416214162),(1602,9076770979995400331402),(1603,1540283),(1604,10067493003),(1605,36876296263881447094837295),(1606,1117025214175502509),(1607,120959836217483),(1609,8265082710607321956496),(1610,134702188298408),(1611,8781460923787441963176),(1612,11745280135),(1613,8265109701964690702432),(1614,98416425255046),(1615,69520872417653441661354118),(1616,9076892583233458749586),(1617,8781487944834846253198),(1618,11745304711),(1619,9150675058121249792105),(1620,609139950058419345058776113286),(1621,133605831139506),(1622,1094498968694898834),(1623,1089973925906169995),(1624,131956429291649),(1625,6161743979463571816470),(1626,8781438389294415822982),(1627,1071953480082833547),(1628,1253523),(1629,1008908577555210283),(1630,1085498366912602285),(1631,6494042137350315819142),(1632,8781496958631842013357),(1633,1117025764334076084),(1634,103366643818669),(1636,8781492448984833540251),(1637,864787345521631296),(1638,1085464278964977830),(1639,99517547561103),(1640,7084391982655930638369),(1641,111063292403859),(1642,4722803382616336891921),(1643,12886425663),(1644,8486466157489234174016),(1645,102816753819818),(1646,1071958427885191337),(1647,130304745889965),(1648,1089973926241869994),(1649,9150675035035935285419),(1650,1099009713335787658),(1651,96217603424391),(1652,1008891537675518010),(1653,7600747692134249873486),(1654,837754752641056826),(1655,6862891440531216744481),(1656,1099011915781652655),(1657,8486371567602402451558),(1658,544997683828563985),(1659,1080981022584717456),(1660,8781686108716679946410),(1661,11208450182),(1662,1013422628717961364),(1663,16309403863),(1664,14429692051),(1665,102266125508763),(1666,7084337934513203847201),(1667,927839939864977546),(1668,118209245298823),(1669,1121502422503882858),(1670,1531967),(1671,131955220668495),(1672,118210050777223),(1673,1067476821309317323),(1674,8929070911222122234002),(1675,117659421818943),(1676,123156980039743),(1677,12550873269),(1678,136902151110825),(1679,16175194339),(1680,8929066403773197533330),(1681,136905507045564),(1682,1103488024195801264),(1683,1035891143395270710),(1684,53199082445646305497776263),(1685,73147133372155319469334667),(1686,648561780674912271),(1687,1116991675178483832),(1688,106115422945461),(1689,134156526256300),(1690,16107643061),(1691,6789199049178161004692),(1692,8375371309099063795754),(1693,13825687699),(1694,1080970026058948780),(1695,98416626581638),(1696,8781483441785578791054),(1697,131954348875957),(1698,864776900026572833),(1699,123709823328401),(1700,123709286916241),(1701,1071953480082710663),(1702,15839330492),(1703,1008923428546789520),(1704,8781487945385206186150),(1705,1071958978312134825),(1706,106115422945456),(1707,1121528814205984944),(1708,1071953480082866191),(1709,136905036882101),(1710,6899915549015916511403),(1711,1085491220020134100),(1712,16510754991),(1713,1099010815867715793),(1714,136905037152437),(1715,4538335941879778517017),(1716,9076897096177391354003),(1717,869295894763380881),(1718,1117024664621359272),(1719,9187586561224450891945),(1720,1085495067505451184),(1721,134155184054453),(1722,9150548933144977547322),(1723,1117010365533331510),(1724,8929233021562488823895),(1725,106115221545133),(1726,1433739),(1727,8117414163730685657232),(1728,7342335619424651501590),(1729,132506252288153),(1730,1121529913046352050),(1731,8006828266634064593036),(1732,1121514518809747640),(1733,35667112144808293027143702),(1734,6936818041062713122950),(1735,117660629778495),(1736,16309346479),(1737,10335526995),(1738,1085473625149415478),(1739,1080977166776803382),(1740,869293696008462390),(1741,15100780698),(1742,123709488234700),(1743,13825335343),(1744,132507057684680),(1745,84122774093878),(1746,10268844167),(1747,508960090381475872),(1748,1687699),(1749,15436791927),(1750,810742502202245148),(1751,544988887132012576),(1752,508942495779250208),(1753,4888650045273050160951217225130016),(1754,131957301805227),(1755,131951798304880),(1756,1121530463137374361),(1757,12953518261),(1758,1080962878159519856),(1759,74962514611182290161205433),(1760,16376201404),(1761,103366643605651),(1762,8265069192108703334433),(1763,707150363447312490),(1764,15839535292),(1765,124806650757288),(1766,98967590600871),(1767,869298094524981417),(1768,1121502422705234089),(1769,15503909039),(1770,549472143847866410),(1771,1121531561172869304),(1772,936852637952909448),(1773,75264635327080758764904620),(1774,102816485359770),(1775,133605092581515),(1776,10201063448),(1777,74960263297668294092652576),(1778,14094123147),(1779,810742502202212376),(1780,481918149437308975),(1781,34760565381070958293868591),(1782,98967590600810),(1783,1121529914052772009),(1784,927840490828922958),(1785,549472143847800858),(1786,132504910102716),(1787,132505379864764),(1788,15435948079),(1789,481917598943272974),(1790,73148276782031671162241056),(1791,4243237584543737667631),(1792,12483256435),(1793,355820107844632593),(1794,136905507012792),(1795,8929215042904819138769),(1796,486447588594638895),(1797,74960484942359143194820670),(1798,517946396499173398),(1799,136905372475561),(1800,16242229367),(1801,436884901942657053),(1802,102258205646891),(1803,1008905284121591904),(1804,47153494062834282639663137),(1805,702645114417979425),(1806,517946396499173414),(1807,71937949248595609076949127),(1808,589328978797450377202710675623),(1809,9187586567821923385525),(1810,1035926881885814886),(1812,8744670988740275822634),(1813,133605092442262),(1814,133605092892873),(1815,133606300901530),(1816,299617156619161784526542594073),(1817,1103505066894467201),(1818,576527830432464955),(1819,133055269232695),(1820,4501523500931586908202),(1821,1008911879848673313),(1822,8302030247994227081244),(1823,106115489980561),(1824,9187406391946964574286),(1825,13825065023),(1826,1076485117055426698),(1827,106115489964177),(1828,7895913608963064643670),(1829,2914864813214439653390),(1830,12617998493),(1831,113812004118673),(1832,133605428256915),(1833,11745312913),(1834,10537279627),(1835,136355684073591),(1836,12953542813),(1837,1085498367650832557),(1838,7896048721899419648086),(1839,330794507981436284128841764329844967440416),(1840,1121530463808970936),(1841,136905506914492),(1842,4722659249284775673885),(1843,1286159),(1844,8892294512816187367510),(1845,123709554925713),(1846,123705595469969),(1847,98967926169768),(1848,1094501717406253142),(1849,1286294),(1850,616559731685729046951346429984),(1851,71939609500598789167481001),(1853,1121529912375124149),(1854,1089988771796639886),(1855,9113786064782599307321),(1856,1013429227197423769),(1857,15436013683),(1858,12685099187),(1859,1085473625216540847),(1860,8892402627796895654064),(1861,1085498366912602288),(1862,1085464278963937319),(1863,837768498281513083),(1864,544971292731113504),(1865,16241868923),(1866,133055269265494),(1867,133057081778349),(1868,58337533795946528882434106),(1869,106110926061674),(1870,113262180917326),(1871,124807523311784),(1872,106115557032059),(1873,136351925100664),(1874,1116998823144915064),(1875,134156526297269),(1876,9076892583232049422514),(1877,12483256374),(1878,1080966172666880043),(1879,12953493657),(1880,136351925067834),(1881,8892402629995583348912),(1882,1094506663464313004),(1883,133606770442421),(1884,106115422855313),(1885,132504104665261),(1886,136355548946544),(1887,7600761203479598972961),(1888,869297544500707496),(1889,7895891089862395871265),(1890,54408008319310178454085665),(1891,12953428113),(1892,130306356633800),(1893,8855139800492855271457),(1894,133605428486346),(1895,1121529909959033000),(1896,1121529912643559592),(1897,131953878589552),(1898,126456320450662),(1899,9076838534540707881110),(1900,4501487472134567878682),(1901,8929151952371149709393),(1902,8523373161384681005198),(1903,8855504605810728960144),(1904,4868288383326301803093576500363297),(1905,133605092409483),(1906,1089951383904444530),(1907,9150512881256066572303),(1908,74959009202801906993725487),(1909,3800466176182080118798),(1910,3947882487389488463886),(1911,4722911475606074622008),(1912,97318457401487),(1913,130304208887976),(1914,4169446089253156413457),(1915,97318457401482),(1916,1085497266528452713),(1917,3800421136337515962385),(1918,837753101829955608),(1919,1089973374606598168),(1920,102264782938136),(1921,8264848490437457002592),(1922,8929093430319905046642),(1923,8929237562552424775892),(1924,132506252443801),(1925,117655663566870),(1926,15101075629),(1927,133056342933615),(1928,126456320352314),(1929,8855446057364291846193),(1930,8855473062466562695215),(1931,15436726383),(1932,74961665921321318558793817),(1933,1035951072483483750),(1934,1089994267609227360),(1935,1080966173405634672),(1936,106114617516185),(1937,123153557487675),(1938,123157785567328),(1939,3947959048583220944913),(1940,1008911879848984609),(1941,14765645963),(1942,7084387477404552478753),(1943,12550586515),(1944,1532061),(1945,599225243416754694206402527264),(1946,47153494035810483368894497),(1947,1080966725309087856),(1948,864776349868408896),(1949,932356186829086862),(1950,1108019113426067634),(1951,133053792870464),(1952,14094147738),(1953,126456723005504),(1954,74962293218733705880248520),(1955,6899865994574729134214),(1956,133051108515864),(1957,133056343007334),(1958,13825335399),(1959,134155184251057),(1960,123158188269622),(1961,7084401006901038776476),(1962,837749804301860987),(1963,1108019114163789971),(1964,1008889889078911009),(1965,32341680539510592244146190),(1967,7637789812264853913735),(1968,932341339932147846),(1969,120960373604491),(1970,1090001416717254861),(1971,123158188269674),(1973,120960708993171),(1974,8929237562552424784081),(1975,1089988771460898955),(1976,133605763981519),(1977,1085473625149415595),(1978,6604479370572142665775),(1979,72846562218811482409656486),(1980,599232500513758001301515862063),(1981,14832787606),(1982,133605428469966),(1983,8486339975326143471630),(1984,1035907082286850064),(1985,1022431478515122314),(1987,73752776607822039547838496),(1988,62871669594184056575180936),(1989,44131105699797613446176793),(1990,8966158070098450612428),(1991,75264635376617605148704920),(1992,74658512003110437374771338),(1993,752164363649351735),(1994,69520872422157040416284806),(1995,9187591041181961060522),(1996,15101264029),(1997,1108004270018519175),(1998,8265069192107898028065),(1999,1008885488482263073),(2000,8966135552100313743546),(2001,576514084792107040),(2002,118209513709706),(2003,113262583472192),(2004,1035941176878686272),(2005,123709555286161),(2006,4169428061659701846030),(2007,657605269786771562),(2008,126457662595150),(2009,15436013674),(2010,102266997989527),(2011,131956831346800),(2012,79172823998480),(2013,136902151102633),(2014,1085494517279613073),(2015,4908932453063903717585681672118401),(2016,1117024662808698958),(2017,136355549028458),(2018,1117015866715676750),(2019,9150593965844059193473),(2020,9150593962542637735979),(2021,1117024664419311718),(2022,9187577551823958278313),(2023,8965964399368870363290),(2024,8965959888621007880326),(2025,1089974476467544234),(2026,8892402596457928048775),(2027,118210050629785),(2028,6309142291667310993422),(2029,9076838540038265757831),(2030,1080990361922691111),(2031,941322697374924832),(2032,16644980855),(2033,136353267253359),(2034,616567892746987983952527294593),(2035,41377231693497733508295558160322666543),(2036,581012736281559062),(2037,4353827965996921970713),(2038,4353827965996116664345),(2039,950324398467506198),(2041,9187568543527004217556),(2042,126455112851599),(2043,2776779016243401624349483509414799169671217281),(2044,4353895520541424082966),(2045,75264413790486196592697516),(2046,580990743364321294),(2047,82473103376430),(2048,74357461274957478961995914),(2049,1103487474238554264),(2051,8523364149784627757195),(2052,1121528813870317781),(2053,1121528813870252205),(2054,8928931279289554354290),(2055,4501537040870077349935),(2056,4722915986902954262575),(2058,8596646656944328073263),(2059,544988887400505424),(2060,1089955232597753970),(2061,1089994268011929714),(2062,73147133363158017295720562),(2063,8929093428119875035250),(2065,941318849084227671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5e46a8a871fc9 0x15a40c5835b1649 0x331405543059962 0x16fc5d78629060a) (w 0x23540138d5b05ae 0x83a182c2a10cb2 0xc1441c82550b7e 0xdac23282a10b26)) (q (w 0x159446a83390676 0x32c4073856901d6 0x15dc10742558c82 0xa8665889ed0c5a) (w 0xa842df8dff2035 0x159478d88d51072 0x39c2b480eb1ece 0xa8612a86411962))) (q (q (w 0x27b457f81330e01 0x137c4978cb10ad2 0x17242df833f2036 0x235431d86390b72) (w 0x39c7b385651e36 0xc1615082551962 0x32c42bf857b05ad 0x2c0c2c942d78cb2)) (q (w 0x2e021d4ccb111aa 0xea42a2833f0836 0x954150830505ae 0x95665880e7004e) (w 0x18341b588830c59 0x296465888d50b26 0x83a150c2550a7e 0xb5e658857f05ae)))) (q (q (q (w 0xc1631d86391255 0x406c26f88391ea2 0x199c35543a99e36 0x3d421d5c07116ba) (w 0x15a4075863d0fd6 0x3c6c15082210c82 0xed665880e70aca 0x1cc5e783a51781)) (q (w 0x72c0e78381070a 0x167c19980b904c2 0x15cc31d86390b3a 0x406c26f807d009e) (w 0x3ac0e481751e36 0x2ac0d68f510c82 0xea41da81c519c2 0x15a47b385b90b7e))) (q (q (w 0xb5c2e58cb10aca 0x235407382550542 0x13c01383aa80e7 0x161c2c08bb680fb) (w 0x1cc46a8cb10f8a 0x3641f38b808173 0x1cc3e28cb1004e 0xfdc2dc8ad481cf)) (q (w 0x18e4246862d1ece 0xfc41c98c930c76 0x9c6a78be52036 0x3d9a0bac8d51962) (w 0x18e41718df3039a 0x5d478d41c99072 0x39c1f883931aae 0x32c446a80270172))))) (q (q (q (q (w 0x1ce03983650f8a 0x8e411f8d650155 0x29ca05cccb111aa 0x1cc1f184d3004e) (w 0x72e1f4807281cf 0x39e0e5841301cd 0x72e36080e10e51 0x24420e7c2a91671)) (q (w 0x128c5d7425585d2 0x1cc07384d884c3 0x1362073c0730946 0x12d47f942a19a92) (w 0x1b4467846b067e 0x1392154c07301ce 0x12d459d42d789fa 0x1b4467846b067e))) (q (q (w 0x1b6154807301ce 0x9c3ab86650f01 0x39e0368a3880e7 0x3eac02442a99962) (w 0xe1613282ce8703 0x18521d4c3430741 0x1221d5cad3141e 0xe245394049906e)) (q (w 0x2354251848d09aa 0x18ca1dac06d004e 0x9c53985450392 0x2f320e4c4910226) (w 0xc2463481ed016a 0x18b450986330b92 0x151453943e1804e 0x15a40e480ea87cf)))) (q (q (q (w 0x26c408f83e707c2 0x9c320848d0922 0x3ac14e8f788393 0x19642b285690c36) (w 0x14941f0c8cd0c82 0x20e403681c913da 0x11ae03e83a487e3 0x1b471981790c39)) (q (w 0x2f042358f1a891b 0x186c6c485e908d7 0x190411f81b701d6 0x144e154852500da) (w 0x2cb478d84df0609 0x406c03684e71ece 0x7b431785b9060b 0xfb428980ab0472))) (q (q (w 0x1845c28f51078a 0x233441c851387e2 0x27b4292848d00da 0xfdc1da80e70392) (w 0x16c69045398552 0x125c48d85778012 0x9c24685390266 0x7244f68525119a)) (q (w 0xfdc1da806d01ce 0x23c407545398552 0x16c02a8fe702ba 0x9c320848906fe) (w 0xdc410f457f8956 0x3fdc0758ccf0b0e 0x3efc0ef8f790156 0x4b409981311072)))))) (q (q (q (q (q (w 0x196414e857f092e 0x189456986150c3a 0x233429c85470c56 0x39c0e489ed0a4a) (w 0x1b432083f7076a 0x333c61e43b58552 0x3ac2c380ab06e2 0x83c7f38ff71f7e)) (q (w 0x77c56986150c3a 0x19042a3862b0c4a 0x23540368525119a 0x83c2468512841f) (w 0x7244f68525119a 0x4b446a806d0552 0x125c09988390262 0x88403e8e4a841f))) (q (q (w 0x7340308b8507da 0x27b4320883907e2 0x3d9c15488d50392 0x1494466857680fb) (w 0x724244806d13da 0x8fc005437191aa 0x1f45c280eb0472 0x1904246837107e2)) (q (w 0xdfc02a89ed0a4a 0xaa446a81c90956 0x187203ec20f004e 0x189456986150afe) (w 0x1494107807d0c56 0xaa403681c913da 0x16e406b407d91aa 0x17ac5bd86151e36)))) (q (q (q (w 0x406c7b3833b081a 0x235403688cd09ce 0x9c2a2837f0012 0x2ac2bb8fbe81af) (w 0x185430e82850cb2 0xcfc2e490091392 0x9c245837f01ae 0x1b446685450a8e)) (q (w 0x3d4c30e40d791aa 0x27b42e48bab0c62 0x26ac46a806d067e 0x103424389be8393) (w 0x9c30a85eb175e 0xcec46a806d119a 0x83e2a385450392 0x358478d8dff01d5))) (q (q (w 0x2eac2f58b7b1072 0xcec10786250736 0x406c27380d70392 0x1b40138641119a) (w 0x15142a3853f11aa 0x2b645e040d79ece 0x3c6c1fd901b09be 0x149428d833f17ea)) (q (w 0x15147b380d70a2a 0xed4154863d0c76 0x3d9a06bc07d11aa 0x2f2480d85b915aa) (w 0x2d944f68bf51e36 0x18ec31c85250a36 0x5d42c941c991aa 0x18cc33a81ed1e36))))) (q (q (q (q (w 0x235419c84ab17de 0x186c3f682b882eb 0x16341af8659175e 0x9c31981ed0b26) (w 0x62c246806d119a 0x23540ba8b650676 0x185432c858c804f 0xf82107c62903da)) (q (w 0xc121b8c8d500da 0xdc45c28f510472 0x9c107862f0b72 0x1b4466817516ca) (w 0xc12013c83911aa 0x18bc5c285b9047e 0x27b4257830906e2 0x9c0558f511072))) (q (q (w 0x2354246806d119a 0x9c2d0862c804f 0x18e441c8f5104ca 0x724466901b0c76) (w 0xaa41da807d01ae 0x3aa013c8d500da 0x2e42f485eb08d6 0x163432d83c501b2)) (q (w 0x172415486410b16 0x1c02055c8d50c5a 0x2ac2b48a991906 0x23343168bab0aee) (w 0x1f40e4848d00da 0x235406b82a9076a 0x3452055c0270266 0x185430d8a990c52)))) (q (q (q (w 0x2e646686590ad2 0x2af4065820b05c1 0x196c2f5840d1cfa 0x2ac25380b90b1a) (w 0x72446680270266 0xaa4036807d01ae 0x2ba2013c8d5076a 0xd04494407d87d2)) (q (w 0x39c01340ab8532 0x35e6a08c96804f 0x267a073c35b03b5 0x149c466856509ce) (w 0x1f6804807c82eb 0x3aa0e4cd630c39 0xa741618aef1aa6 0x1cc024804e83b7))) (q (q (w 0x1c5a013c06d004e 0x1a9c7ce82390982 0x151c05a807d1aae 0x402401387571be2) (w 0x2b4c2e581750aca 0x13e2f48bfd053a 0x372c2a28bd1067d 0x13c4db900b15d2)) (q (w 0x2b4c80481750b96 0x1b64598f7e809f 0x1f74039cdf90cad 0x2d6013865680fb) (w 0x22e4048807301d5 0x189460d4073804e 0x1c0a107c00d0cf6 0xaa634386790e1a))))))) (q (q (q (q (q (q (w 0x1c19f85c91835 0x23ac15443058692 0xdf41078305196a 0x2c042f38027077e) (w 0x83e2b38b370bd6 0x21ec00782271395 0x3a4a113c6791076 0x306c039862717be)) (q (w 0x3ac1898227001a 0x244043808d0102 0x159c107806f1172 0x2cdc2f585e70ba2) (w 0x27b4564420f809e 0x30a403e4227867e 0x335c0ef8e9300e6 0x89c292861d1272))) (q (q (w 0x17440138189025a 0x2cdc2f58b010bce 0x83c2e5804f0ace 0x1f6043868480e7) (w 0xa2c0128a230849 0xcfc4f68dc10782 0x1cc5cf8aad011a 0x17ac580820f0b96)) (q (w 0x159c0278b3700fa 0x1f64a98b6480e7 0x2c0403e854700e5 0x159c0278b370bd6) (w 0x1d1c4ed86e280e7 0x27b2107c0270eb6 0x2c3c31842a987b2 0x2d44aa8e92860b)))) (q (q (q (w 0x37e41e982271762 0x160c46683050fae 0x2a9c2f583130ba2 0x2c3c316854703f6) (w 0xc4e15483d90ace 0x35a1adc7d701d5 0x181c31685470b0e 0x2c3c0e482850cb6)) (q (w 0xd6a06bc5670122 0xaa418280d70626 0x386c7ac875a81af 0x13c06b80728553) (w 0xac310865680e7 0x15a411c8cc081af 0xc4e1f3862c860b 0x32c5d182f704e1))) (q (q (w 0x16bc2d889931c82 0x228c2df85e71f1e 0xc3432b437180e6 0x1cc3968fb10eae) (w 0x1cc78b8027009e 0xdc44e8439b809e 0x13c039839b09ca 0x18ac1698492809f)) (q (w 0x172c66d861880e7 0xe6e187865686e3 0x1b1a1dac7ff0cad 0x5940af8759189a) (w 0xfbc3fe804687c3 0xac436381630f0e 0xcb4178866d0dc2 0x94c75c8b7d10d2))))) (q (q (q (q (w 0x4f437043ef8002 0x1d640b781610f0e 0x2284416413d87de 0x20b21f7cda51caa) (w 0x44508da50986 0x4f609e83f18d8e 0x1e1c0b783ef0d8d 0xfc60b083f087df)) (q (w 0x109600082ed190d 0x2c406282e7140d 0x28ec03c806b105a 0x28f40de815902ae) (w 0x1b840b187871a3a 0xac4363832b05e2 0x1094336824d065a 0x29a173c0011d72))) (q (q (w 0x4ac035882d00f2 0x1e1c51e82e7025e 0x6f437086c702c6 0xcac19682f10562) (w 0x1094336824d1a3a 0x1d62173c0011d72 0x3ba21f8c2e707e2 0x370c38c842585c6)) (q (w 0x1e44498229105a 0x299458f8e6b0e32 0x2b447368b511476 0x4013813d0f1e) (w 0xfc437082e70eb2 0x41f886e1023a 0x1d641f886e107de 0x392209ec2e70002)))) (q (q (q (w 0x1aa40b386e10fea 0xb9e09e87871d86 0x4178c2f105b9 0xb9c416805100a6) (w 0x1d640b386e1113e 0x1e1c76186a902e2 0x47400042e7827a 0x1b8417380ed02ae)) (q (w 0x1aa43c381671d86 0x4cc00042e7827a 0x2d421f7c0ed02ae 0x1b84000811d12ce) (w 0x1aa41f786c702be 0x308c37043ef827a 0xab43638e6f02be 0x409e86a9056a))) (q (q (w 0xfc61958329036e 0xfbc45088a51059 0x6dc51b8e6f0002 0xfc61f8832b0652) (w 0x4840ab80cf01ed 0xfc415583e10dc2 0xfbc09e86a90652 0x33e00082f30002)) (q (w 0xf866c18c0d1e11 0x3e6471e80fd1631 0x4844508157105a 0x5ac0b286c70dc2) (w 0xfbc06780010eb2 0x33e09e86a905ce 0x3f630882890575 0x2bc09d801d0211)))))) (q (q (q (q (q (w 0x361a090c02f0162 0x15942c8413d813e 0x3340a342e78a3e 0x1e342f28736828f) (w 0xfc61428bfa87df 0x18ec19082930405 0x2d32149c64b0c9e 0x2c243bc446b819e)) (q (w 0x7745918982891b 0xb740e282928983 0xa4e000872f019e 0x193c31d80cf08f9) (w 0x12d4449846a88fb 0xa4a261ce630b7e 0xa4e000847d0266 0x3aa23ec3cf0999))) (q (q (w 0x193c14985139b22 0xa4e3978e371b56 0xd5a29cc2ad1c45 0xacc702457f8042) (w 0x38dc14987590ffe 0x71459245858e5e 0x1aa42d0c071040a 0x161433682ef1d72)) (q (w 0x3ac32d856b0ef2 0x193c2e885391b22 0x38dc3ff8dab0c96 0xa4c3ac80010e5e) (w 0x192c32785a08b0b 0xbb4177866c8b43 0x3ae42d086a885db 0x2be4336864f01d6)))) (q (q (q (w 0x148c24682ed1b22 0x1ffc6d585d10b0a 0x1d64000872f1c6e 0x34743ac42938526) (w 0x3ac594878f0452 0x8843978e370c9e 0x36446d587ff0526 0x12363978e371b56)) (q (w 0x161630a90030c35 0x36aa2d0c40b02f9 0x1a163978e371b22 0x1aa41148eb90eb1) (w 0x1a1407582930456 0x19b4738864f0002 0x12343978e371b56 0x23441f889de8d37))) (q (q (w 0xc9a370c26d031e 0x8a43ac82ed055a 0x1a14075869b0dc2 0x178c1498221091a) (w 0x174432787ff1c6e 0x34ca149c72f0002 0xbd42e1818f0ae6 0x2f843ac448d8002)) (q (w 0x364438c82f3004e 0x193e00080cf05c6 0x15cc342c5bf1a65 0x11f234dc64f0316) (w 0x1a74195447d8cc6 0x1b8632785730b7e 0x16fc4518bd30ff5 0x11ac5e982b88e2f))))) (q (q (q (q (w 0x348c26183970e2e 0x1d6411485bf1cc6 0x345c38c86e1004e 0x123434d864f0bda) (w 0xa4c32b446b9b22 0x130e6c88d16891b 0x2c92327c5b9128d 0x6dc144869b9cde)) (q (w 0xbcc19583290d3a 0x144a370c5730002 0x1d6426180cf1b62 0x11ae23586e11102) (w 0x862261c2e314d1 0xca2289c21b1fea 0xbb6196824d05da 0x1c5e037893b0001))) (q (q (w 0x36c23aecbd31145 0x8a44e54795819e 0xbb438c872f0eb2 0x2902176c7170002) (w 0xbb452147d78aae 0x345c39781990e2e 0x2152176c7190aae 0x1fce00087178266)) (q (w 0xa4c74a900f0e31 0xbb43c5846b1a2e 0x1b1a176c7f30f0e 0x1cbc44082a30eba) (w 0x369c3c347f38eb2 0x1ff606784990946 0x351c42584731f55 0xa743ca871888e7)))) (q (q (q (w 0x338c7e942ed85da 0x1d641798c868f2b 0xcaa176c00105da 0x345c246483785e6) (w 0x8b413485fc891b 0x1e4c28b83210462 0x33c12e80b7118a 0xa5414c80b78f22)) (q (w 0x1cbc14e84e50cae 0x363c01382930586 0x11ac3c585530eb2 0x2da116c0010f22) (w 0xa5414c878b09ca 0xb0c3c585530cae 0x1de473a88a2816f 0x39fc363865b0ade))) (q (q (w 0x8b405b88810546 0x1cbc067879108d6 0x9c00082ed0526 0x195a05bc7591b1e) (w 0x8b63c68e950aa2 0xa4c0138d8f0b2a 0x68c34540b7816e 0x21fc6a189428463)) (q (w 0x2134c3290656 0x15cc13480b705e6 0x2de05b800105da 0xa0c5888dd11319) (w 0xa42134c1d31a66 0x15bc62b4291831e 0x1de43fe89488bfb 0x88411986a90bfa)))))))) (q (q (q (q (q (q (q (w 0x33c18e832105c6 0x145c3ac80b70326 0x363c116846b0f16 0xbb414986e1004e) (w 0x2d5c16887de816f 0xb462df8e6310e2 0x196c2b787790ffa 0x2dc3c98973118a)) (q (w 0x154432b861f0ae6 0x363c116846b09ca 0xbb414986e1004e 0x12ac16840b78002) (w 0xa7444087f3118a 0x8b423584e5016e 0x9c00085730526 0x2de3c686e11b1e))) (q (q (w 0x8746b883af0a19 0x39a428f819f045b 0x3a42168c5690cda 0x330a176c72f019e) (w 0x16f44c043af82f2 0x3a543c687910f16 0x4cc6698b0688d7 0xc9c1d7854506fe)) (q (w 0xbcc44c81d90bea 0xb422fec2430ad2 0xc9c74b85fd1a36 0x14fc23582f30486) (w 0xc9c44c81c5075e 0x1d6412183af85e6 0x2dc3c7856905da 0x20da176c5f50002)))) (q (q (q (w 0x1e3c013846b8486 0xeba2fec001016e 0x405b878f0ad2 0xebe17682210bea) (w 0x427585fb1cb9 0xa2431884890cb6 0x246416882f51272 0x405b878f0ad2)) (q (w 0x1734068828e8bf7 0x151c16882f504d6 0x20b46b8858d136e 0x13ac2b481a30a02) (w 0x9ac09582da81a3 0x23c168882d05ea 0x344666821d03a6 0x2c2427585690bf6))) (q (q (w 0x405b878f0bea 0x3461d782ed0442 0x874286835f0afd 0x15a428f819f05ce) (w 0x1de42ad8656851f 0x3a543c6829301a2 0x3461d78d8f0bfa 0x344168c5bd0cad)) (q (w 0xa4c2fe83af1b1e 0xa4c16840d19d2a 0x1e3c3058d8f004e 0x3443c98bbb016e) (w 0x2dc3c785691d2a 0xb462808b0881a3 0x251a068c4e701a1 0xa9453b42ed854e))))) (q (q (q (q (w 0x13ae29786a8875f 0x1c6449980d10919 0xf02246ce9501a2 0x15fe286850196b2) (w 0x336a2dec55d0cad 0x3a5c06883291aba 0x2dc3c7800105e6 0x34522fdc48d004e)) (q (w 0x774193800900ae 0x17ec3368bdf049e 0x12340138e9705e6 0x2dc3c7800101a2) (w 0xbcc127832a81a3 0x2dc3c780010cda 0x1e3c5af8000891b 0x121c2a545fb816e))) (q (q (w 0x171c6ee885d0bfb 0x182c2fd848d04da 0x406880b70f1e 0x9b42fe8fce891b) (w 0x22c0ce45fb831a 0x39a444c81d9105a 0x18c462885fb0cda 0x2ea424a45fb8ad2)) (q (w 0x16444db837f0266 0x1514312833f0a52 0x39a444c81d90b8a 0x39a40c885690b8e) (w 0x3442fd85c70cda 0x2dc3c785690002 0x12542f38d60892b 0x125606880b70f1e)))) (q (q (q (w 0x9c06880cf1cbd 0xb8c24687591b1e 0x125624a80b70f1e 0x13aa2fdc0cf1335) (w 0x13ae0678b2701b2 0x1aa411080d90b21 0x14a42fec52f0642 0x22042758545067e)) (q (w 0x33c2df85c50f26 0x34405b878f0e5e 0x12343ac8d8f004e 0x17f2345c4950e32) (w 0xe5c19f8529019e 0x17f638c862f0c62 0x88414a82e70df1 0x9742668e91078a))) (q (q (w 0x12c420a87870a96 0x126406785f50bfa 0x196a2fec7190c62 0xa942fe46a992e6) (w 0x1d642fd85950d52 0x34424680271b1e 0x1cbc14980b70f1e 0xa746f788808bf7)) (q (w 0x19b434585fb0bfb 0x123406880b70f1e 0x2bdc16c45fb892a 0x17ec13682f51bba) (w 0x17ee24a800101a2 0x34405b85fd0f1d 0x25344ef45fd891a 0x363c00082930e5e)))))) (q (q (q (q (q (w 0x66433685fd1336 0x159468f878b171a 0x125438c85fb0cb2 0x2dc3c7872f019e) (w 0x363c013800101a2 0x16da24ac48d0eb2 0x6644a682db090e 0x19642b28d1f0f16)) (q (w 0x1c643c9888109d6 0xc1469186330b8a 0x125417b85471746 0x2dc3c782930e5e) (w 0x363c013800101a2 0x368205bc48d0eb2 0x6dc209858d11ee 0x149c70288cd0b66))) (q (q (w 0x15843f540d18b7e 0x2dd2246c1c50527 0x3aa44ef44958dde 0x9b40c786591a3e) (w 0x17ee15588c289d7 0x23622fec4a311b1 0x17f432e87391012 0x200c393466d8e7a)) (q (w 0x1c3c4ef869f00e2 0x36541218253186e 0x1a2e2a387370442 0x1cb43458dbf064d) (w 0x15142fe86310cda 0x197439c86410c7a 0x23646e480270e7a 0x19b6558858c8bfb)))) (q (q (q (w 0x36541808c2d0cb2 0x197439c85fd05fa 0xfa2345c0270e7a 0x15143158a73058a) (w 0x197439c85fd0d16 0x11fa162c8d90e7a 0x135420988f71062 0x312432c8a73058a)) (q (w 0xbf46ca8301185a 0x1ce42a2802711b2 0x1cf4345862b0cba 0x382438742c58bfa) (w 0x6d455d821706e6 0x35c447b883105ce 0x18ac16281b307ba 0x1cdc345853f0a8a))) (q (q (w 0xc043938d95185a 0x1ce42fe82f305fa 0x1cf401388d90cba 0x343439342c58cb2) (w 0x313c61645fd8056 0x1af436c8ab311ba 0x5b40b387290e72 0x311c34f8171079e)) (q (w 0x1a2e2638fa3078a 0x9d2354ca2916e5 0xdfa363c407080a 0x1a2e0ac80550d16) (w 0x37ec4d4822b0e71 0x1c0434587270e62 0x12646d18c9d1aee 0x17c42f482c50912))))) (q (q (q (q (w 0x1a7c048808d00de 0xdfc1ce882f0102 0xfd40ab87370716 0x1224554865b0912) (w 0xca40db8e6e8717 0x182c39c43f58656 0x32bc43d468b858a 0x1b862f780f501e6)) (q (w 0x76465785ed11e1 0x1be631489b08ddf 0x268a38cc5e70a96 0x196439a866b0ab2) (w 0x1cec30f82e1038a 0x327443d80c50e32 0x1bbc39b86e11b1a 0x19ae621888b0122))) (q (q (w 0x1b8632c838b0ca1 0x21ec062866b1362 0x244621888b0dde 0x17b4273850c8cd7) (w 0x4cc61e46ef8cb2 0xc01180910cb2 0x1c66048815b1056 0x19646148507043d)) (q (w 0x15c44d45078122 0x2442838f910e5f 0x6a2283c7190cd6 0x62c67d867b0dc2) (w 0x16c0ef887b187a 0x24432c85070786 0x19ea0d4c7190cd6 0xdf432c887b0716)))) (q (q (q (w 0x141c1e181a91852 0x6a638c80910cb2 0x26ba1c5c12d10f5 0x1c7443d450780b6) (w 0x2ad2370c7f10cd7 0x9c39481610266 0x88407686bd02b2 0x196436c86e11a96)) (q (w 0xbf425189048e33 0x3b46a58719174a 0x3f52370c6e10cb2 0x1b840ad47198cb2) (w 0x1d6618b80b48dc3 0x1b8404580850715 0x1de40d48d3a8ef3 0x1b84045808510f6))) (q (q (w 0x1b8408f8d9b0dc3 0x9c331868a8dc3 0x2c1a3bcc4cf0d17 0x4cc4558caf12f6) (w 0x91448e87388f17 0x1af40b18d4b13ca 0x3046d186d910f6 0x394c38f815b12f2)) (q (w 0x6a4396865900fe 0x1a2e37087310d16 0x1a2c34f83cb0ef1 0x6a439686e10e62) (w 0x329441989788353 0x59c35e86d91972 0x1b8439881fb02da 0x3294419866a8ef3))))))) (q (q (q (q (q (q (w 0x6a44f286bd1972 0x7ec345869f0ef2 0x55a0d4c6e10e62 0x22c3c5466b9536) (w 0x1b8604589a48d17 0x299a3bcc0dd18dd 0xf0426c84db06c2 0x2934013478b877e)) (q (w 0x1f7e1718df28f27 0x1cfa3f5c08b043d 0x95a3f8c753054a 0x1eda12bc187030a) (w 0x1fce39d87650fde 0x32fa3fec4051c21 0xd3c46b858900b6 0x17c44f08bc3144e))) (q (q (w 0x2ff2401c0850006 0x18a424848098bd2 0x16a42d382db105b 0x15643118656905f) (w 0xac3cc85ed0f2e 0x92447948338ba2 0x62c01388d30a8e 0x20e62f685e70cb2)) (q (w 0x23fc2a88c2f1229 0x2d54430c6590f32 0x1e642f887871176 0x1c6a440c0270f3a) (w 0x1cc428982651bd2 0xac30f8af49107 0x22e62f48cc2914b 0x22ee0138e9711a5)))) (q (q (q (w 0x23fc2a882390f35 0x63c5ef48cf8f32 0x35a46ac59511a3 0x1d1c2e888d79176) (w 0x16540f681e511aa 0xa4c3cb48eb919e 0x73447585e90e62 0x8843cc88d50e8e)) (q (w 0x195a46ac1e503da 0x174446a879d1072 0x22e43cb48cf919e 0x22e60c7859509be) (w 0x233e68c88cf0e35 0x1e7416c85a90c5d 0x2356311861f0e8e 0x3a440b28e4d0dc5))) (q (q (w 0x20cc3cf87310e8e 0x1d6c01382210bce 0x233c11b86ab046a 0x7b40f881e511aa) (w 0x79446848338f32 0x18ba467c83303da 0x1cc4132859f0b72 0x1e7446787471172)) (q (w 0x7c40f288d51066 0x7c62e8879903da 0x1c6a419c5d113a5 0x14fc0f585131bfe) (w 0x99426f88330c5e 0x62c2f487310f2e 0x7c446b88338cb2 0x22e62e885950f32))))) (q (q (q (q (w 0x22e42a889230f35 0x16540f887991066 0x1e1c45287309067 0x1e1e3cc85f110c2) (w 0x22ec3c388e10f2d 0x16540f885d10f32 0x20cc0f381f50056 0x1e1c2f488828f0f)) (q (w 0x62c41982e303ce 0x1e1e0f886590f32 0x2dd47cb86071019 0x20360c7802705de) (w 0x74c419cd190e19 0x2184289883290c3 0x62c2f48797101a 0x346432b480d8cb2))) (q (q (w 0x203445d88338ba2 0x16540f887870e8e 0x144c3cc87970ab2 0x21860f886590316) (w 0x2f7c0fa82ef1101 0x16540f8818f10c2 0x330a177c7870e8e 0xbbc0f381eb0b2a)) (q (w 0x63c3c38747101a 0x20ca177c1f10f32 0x38d43a347878ab2 0x62c3c3851303a6) (w 0x20e40f886590ba2 0x1e742f687970ab2 0x23ca177c79905de 0x337a3c3c18b0a8e)))) (q (q (q (w 0x2222406c18b1372 0x18ba419c29d064e 0x24040c589b9101a 0x1e1c3cd87d11066) (w 0x26e42f385ed0f3e 0x188c30f87470f3a 0x19640f882ef0c72 0x7c63cc818b0ba2)) (q (w 0x3fb2177c23f18c5 0x14dc3b847d1889e 0x3e8a406c331066a 0x7dc31948338896) (w 0x22062ae8e3490c3 0x1b443db8bd31011 0xc8414e82a3054a 0x229604a87589107))) (q (q (w 0x2bc058804b00d5 0xe8a45dc0351173 0x2a6448d43a38aaa 0x2d1a467c009026a) (w 0x2d1a468c249049e 0xcac19481b70512 0x235e22588b691ab 0x103406280bf0219)) (q (w 0xec5e982b71032 0xee295833b0672 0x3b5a05fc0f10219 0x320c615410d8be2) (w 0x238611c892c881b 0x23ae7d18d930859 0x210a480c5dd0129 0x15944f3490593d6)))))) (q (q (q (q (q (w 0x24562b38ab8921b 0x9c32b830f14f1 0x24ae480842e9253 0x1bf637e8c1d0f35) (w 0x1f6a36bc6d70e35 0x197c3a347db8baa 0x3f12497c9a71f92 0xfa423d49338c16)) (q (w 0x202453e841d11ee 0x27021f4c5651cc2 0x4b44a1c83f004a 0xac24b8c150262) (w 0x4c44a1494990c6 0x25a4686802b0ca2 0x244431856f1292 0x164011883e8ca3))) (q (q (w 0x244015882b02b6 0x250e048856f131e 0x25260488a451055 0x191c41f49439286) (w 0x86c02d821d0056 0x2524048856f1286 0x191e72186511a1a 0xc540158d0d0e21)) (q (w 0x2c8c0ac46478c8e 0x1c4677b8b248ca3 0x222a323c6470bf9 0x360443149438266) (w 0x904052882a90c7 0xe241e0494d8ade 0x16fc34e495d8786 0x36f432e8d2e9307)))) (q (q (q (w 0x267e0dd832c931f 0x1ad24d1c5cb1d4d 0xcb24d2c6ab0cbe 0xe3431949b98486) (w 0x224c1eb8260937f 0x572130c33f0946 0x12ac60343d7876e 0x2756047834893a7)) (q (w 0xa3416d81350d0e 0x276e2e78b9d067e 0x2fcc5398417175d 0x18a45ce891293c3) (w 0x2a0a4f2ce930842 0x29cc4f08c7912ae 0x3a4c6b089e517e6 0x276c60b8a8293c3))) (q (q (w 0x276e2b485cf136e 0x23c50c87190015 0x105c50388e50d0e 0x35845f989db0b9a) (w 0x12ac4ed400b8ad2 0x35844f0800b0842 0x8fc5a3400b9d26 0x18941828b85082f)) (q (w 0xc162b489ed0c52 0xc141a687b9175d 0x17242e5804f073a 0x17ac30586050c06) (w 0x15a47498d610016 0x32dc5c780728017 0x104c0e481b119ba 0x35842f58313175e))))) (q (q (q (q (w 0x16445e4862d0c62 0x1ce2b48527047e 0x12040e4c2d31991 0x1cc1ce89b7009e) (w 0x2d1c11f85270b22 0x15a45ee863117e2 0x151c20b43058c16 0x14942b480610b22)) (q (w 0x27b424c86391fbe 0x1e7425786eb02d2 0x1863058f3f0946 0xabc1a1870b1e91) (w 0x13c30e89711e96 0x1e743058ad30c2a 0x149439d85cb0946 0x11246fe448193da))) (q (q (w 0x5a424c87af0902 0x128c3ce84af0dd6 0xc14030860b1e7e 0x124a030c00b1d26) (w 0x67c169821d075a 0x15a417382ef051e 0x23c38c42ef847e 0x32bc249868706fe)) (q (w 0x3dac17785f2860b 0x8fc0e484e7060a 0x1845f98d610ad2 0x2c31882f7168e) (w 0x2c31841c99d26 0x2e74981c905ea 0xbd417b84171d15 0x9d448941c98ad2)))) (q (q (q (w 0x16444db837f19a6 0x2f7c11f852903b2 0x27b42558569168e 0x2c0e48923094e) (w 0x1a2a177c0611d26 0x334c34389d912ae 0x72444c81d91ac2 0xc1674985690016)) (q (w 0xb6c13589d502fd 0x764182848906fe 0x27b425585691132 0xbbc749800b0392) (w 0x90c4e68f3e8017 0x18e439d800b0442 0x18401f87b70c92 0x18661b82748017))) (q (q (w 0x2ecc0e4c05b0e02 0x26c40998bab1532 0x124c54c81c885df 0x248c0ee41c98922) (w 0xb4e0e4813705a6 0x2f7a182c18f19c1 0xc1431889df0506 0xb4e749800b05a6)) (q (w 0xb8c17984b71e7d 0x1924749863905a6 0xb4e3db803f0e76 0x39c0ee8b230a0d) (w 0x248c0998b250cb6 0x2c74982d31d16 0x2c942a380e685a7 0x27b474585eb170a))))))))) (q (q (q (q (q (q (q (q (w 0x2c16982ef0cb6 0x11a44e942d39d26 0x182c4e8804f17a6 0x2c1778e92875b) (w 0xdfc02d8bb2882f 0x31dc2bf4481919e 0x147424b848107b2 0x196c27385f3157a)) (q (w 0x27ec2128f3e8a0f 0x3bdc3438bad164a 0x282c1a2837d090a 0x12ac2838639173e) (w 0x129c32480eb0266 0x884749841713da 0x26ba212c00b05a6 0x233c2408bb31de2))) (q (q (w 0x196c0998507084a 0x12ac00582d31d26 0x109620b84a713da 0x1f47b7862b0e21) (w 0x17ac55e84970902 0x105c25584a7084a 0x3a4c16981330cb6 0x2f3c05c407d8016)) (q (w 0x3b9441240b98a4a 0x133422b8edb0da2 0x1e7401f86391bfa 0x305455e80b90f6e) (w 0x27b425384a30902 0x1ebc17784990956 0x1f40058567119e 0x1a1a005ce930266)))) (q (q (q (w 0xc142a6407d826e 0x63c13a40b99b6a 0x14001870103ba 0xb4c045815885a7) (w 0x1474981331766 0x105e4cd863485df 0x1409982d31765 0x2d5c27182e085a7)) (q (w 0x12442498aff00b6 0x21d2212c1370946 0x9d45a389df0c52 0x27b405c8bcf1ab6) (w 0x75c07381c90956 0x125a0e4c0091766 0x233c0618a9907ae 0x3a4c0e486870e02))) (q (q (w 0x72600581fb05de 0x2d1a2e4c13500f9 0x180c295862f05ee 0x18a42468c668be7) (w 0x123611486490c3a 0xa8c2468bd30da1 0x2e42f98db1053a 0x21445038c811e96)) (q (w 0x233c54c85e904d6 0x2c3d9865b0e02 0x72439d81fb007e 0xbbc3438e930b92) (w 0x27b457f8b60891b 0xbdc0eb82de8be7 0x17240e4865a85bf 0x26b20e4c2ef1d26))))) (q (q (q (q (w 0x7246ad85eb0aee 0xce417785c90a9a 0x3a4c005848d0be6 0x63c13a82de8393) (w 0x172424680090392 0xc5c3f98e9305de 0x72601f800b0f66 0x1e5430383d70cb5)) (q (w 0x233c1358b75101e 0x77477b8c9d19a6 0xb6c5d681fb0d0e 0x17240e4876505e6) (w 0x103216fce9305de 0x75c2498d330c4a 0xb6c16f800900b6 0x7243b282f3175a))) (q (q (w 0x3a4c17785c90016 0xbbc2e48cae8393 0x3a4c32481c901d6 0x196c10a896885bf) (w 0x19240e480eb05c2 0xb7c34384910196 0x85674982ef0b92 0x18147a583e50751)) (q (w 0x19144e882150bd2 0x124c1b9800b0f66 0x100c2e78f6b1d2a 0x1a1c24880cb1bba) (w 0x3a4c17785c905be 0x1e745088f48842b 0x214419f82610076 0xfdc2e7873b042a)))) (q (q (q (w 0x2d1c7b58e950806 0x32c16d82f71bba 0x172416f86870922 0x18b201dce9305de) (w 0x2c01d8b571eca 0xb7c3438e931ed6 0x22846bc403b85de 0x1a1c01f87af1bfa)) (q (w 0xec74a84a30932 0x85674982ef05be 0x3d244b78ca71509 0x27ec4b8897312ea) (w 0x246c2b783450cb6 0x85421384071ba6 0x12ac4f684a30f3a 0x1ecc32186390076))) (q (q (w 0x72407585c90016 0xb7c3438e930c92 0x9a416d403b85de 0xec10ac2f3175a) (w 0xbbc2e481c901d6 0x2e0058e930c92 0x1a0201dc5e91add 0xb8c32486390546)) (q (w 0xbe437382f31e7e 0x2c30f87371d26 0x2a642bb8f468393 0x4cc16989b11756) (w 0x5a412f879884c3 0x19243d882a514ee 0x1b9c1798f3f05c6 0x1b3439b8e9305f2)))))) (q (q (q (q (q (w 0x97e005861f0392 0x2fa134c5eb110d 0x17cc7b5870301b6 0x2ffc29581c10c52) (w 0x20646e982691ac2 0xadc17c85eb08d2 0x2fe17a82f71bda 0x196c3d6856f1e65)) (q (w 0x1b9c0b486391ac2 0x187c1798f3f05f2 0x20a0e0ce930016 0x8f401a8f6f00d6) (w 0xf14357877f180e 0x133c4c3891d0932 0x37b431c87ad1f46 0x1b9c0b482f505ee))) (q (q (w 0x2fc1798f3f05f2 0x2c30f81c90d9a 0x1ca035c25f1d26 0x3a2c2c6839d0c4e) (w 0x1ac293823f075a 0xbdc6f681c10cb2 0x7243668e9305ea 0x1ae12f800b0c3e)) (q (w 0x2eca039c62904c1 0xe7407388cf0266 0xadc29383ad1032 0xbd417b8ded04be) (w 0x724366806b1d26 0x1eb2041c00b0c3e 0x1ac075808317c2 0xb8c324863902d2)))) (q (q (q (w 0xbe437382f31e7e 0x1ae005861f1d26 0x97c03580450f31 0x2c30f81c90d9a) (w 0x20e31c84b680d7 0x61205fc4850881 0x39e0ae889d01da 0x39c04588a10e05)) (q (w 0xbdc6f68133195e 0x187c0e486cd05ea 0x1aba073ce930016 0x5a40b2879908e6) (w 0xb8c04141c18dce 0x1b340e086490e6e 0xbe41798f3f0392 0x20e005861f1d26))) (q (q (w 0xbd407389ed04c1 0x1cc30e41c19d26 0x1ec415b81c10a56 0x1ac22480e70106) (w 0xbdc6f681c90d9a 0x2c30f8e9305ea 0x1ce0998e9280d7 0x20e749806b1225)) (q (w 0x294c20e8f6d1e0d 0x159c1dd40e789ae 0xb4c4ab8b248383 0x1cc0358e93160e) (w 0x19320e4c0050006 0xd2412fc2db0172 0x3a4c00281c9011a 0x27b4255806b00e6))))) (q (q (q (q (w 0x1c0c6e1815c8393 0x1cc0358e931ede 0x9860e4800b0c3e 0x3cec05fc7e5017d) (w 0x1f1a134c56f1b1a 0x97a05fc345017e 0x19642b38a2d1532 0x27b425589c9017e)) (q (w 0x159c6e1825e817f 0xdf46e18702856f 0x9a405f82b70f8e 0x27247498261068a) (w 0x27b4255806b00e6 0x2fe0e4800b0c3e 0x72407980870e05 0x986005861f017e))) (q (q (w 0x70435787d70f59 0x2724324837d00ee 0x2fc037806b00e6 0x2c30f87370332) (w 0x17ac4fc82dc80ef 0x3d2c03b87031616 0x139c32480eb0356 0x1ac03989c91d26)) (q (w 0x27b41a280bf0392 0x244130800b0c3e 0x256c3d64077817e 0x7740f583b7170a) (w 0xb7466981c51dee 0x1bc4f6806b0c8a 0x3dbc381809101d6 0x72405f80771d26)))) (q (q (q (w 0x1924005861f00e6 0xb6c683870280ef 0x1dc46780bf995e 0x187c03580730392) (w 0x3d2a0e0ce930016 0x12044d68b7b1eea 0x34cc4f687030956 0x20c13a818f1906)) (q (w 0x2fc07584e70382 0x1ac03981c900ee 0x187c39b86491d26 0x2f3c60042618016) (w 0x2b5c13087b10bd6 0x9f46998481135a 0x20c13a8c83031e 0x1dc05f81c10e06))) (q (q (w 0x187c74984ab0392 0x1de039806b0016 0x124416d80cb00c1 0x1ac749807300ee) (w 0xb6c5e5849080c3 0xa0c48940778266 0x1d84035885d00ee 0x3a4c005861f00c2)) (q (w 0x2dec1498f4a80ef 0x3a1c305850701d6 0x97c61582210af6 0x71413582831aaa) (w 0x1cc5d682db1272 0x1cdc03584e70c92 0x12ac74980610ec2 0x187c03b84a713da))))))) (q (q (q (q (q (q (w 0x14a474440838016 0x2e47798ce51ee6 0x66424a40b98c4a 0x3d2c07581dd1dee) (w 0x330c4a98bd1042a 0x24669837f0172 0x192416d825d04ea 0x12ac39b84e70c86)) (q (w 0x2f7c03b84a713da 0x1843b0806b0106 0x1cc749800b0c3e 0x18622587b08017) (w 0x1ae39f86230ec1 0x42258f230e89 0x29ac10740738bea 0x190c21640778c92))) (q (q (w 0x2e629089ec8107 0xbf475b40bf97e2 0x171420085b28383 0x1a8431186ae8393) (w 0x100422c854a841f 0x61210ac00b0b8a 0x1ac750825f92c6 0x9862ff829d054a)) (q (w 0x2b8c57e811f0b72 0x310451e83930c66 0x8543f1833f1d9a 0x2c32186391d46) (w 0x135c2248a551d56 0x224a10ac4a3102e 0x128c26b821510be 0x23dc41042158016)))) (q (q (q (w 0x13a42a6833f1a3e 0x21c40e48bf10726 0x2c2f388c50b7e 0x7242f7854a84d3) (w 0x72600585c50802 0x1ac7808c491d41 0x364107817102da 0x13a41c9863116ae)) (q (w 0x29cc2d3865a84d7 0xcfc00583d90af2 0x2e6c78042838726 0x2134035891902de) (w 0xa0c2a681f710ae 0xda413585c70c4e 0x2c1c9833f06ca 0xac45cd426b9e4a))) (q (q (w 0xade1fb8a728507 0xa0c31c89b51e01 0xda41b28ea10606 0x1f640354283867e) (w 0x38b405b844b0506 0x2c3218639067e 0x18cc5098f251d56 0x982141c62d0b72)) (q (w 0x3c0432189ab0262 0x3a8c7558639136a 0x2dc7518f250896 0xe247668c410926) (w 0x18cc31685b90506 0x986751800b04d6 0x3694135c71f1ea9 0x9a40e482608507))))) (q (q (q (q (w 0x188c3734261842a 0x32e414142d38db6 0x83c0b18f010507 0x12bc13042df82ce) (w 0x85479282df05a6 0x934158832484c3 0x2c4080814e85df 0x3a3c12381f71ad6)) (q (w 0x18cc31885c705de 0x7de257800b0606 0x19c0318aa306fd 0x1e403a825680cf) (w 0x2c4054823d04a2 0x524747803500ce 0x7dc08f89ab024a 0xb4c257800b1726))) (q (q (w 0x3ec0ab41f785be 0x2a7c426811f1afe 0x83c0b8806b0606 0xb7c16984af03ee) (w 0x398c1448a3681f7 0x1ac1818a9f0c62 0x12bc07d8f0102de 0x3ee00582df05a6)) (q (w 0x98407d8a531e49 0x5f44158da881f7 0x564029801d1646 0xbdc09982e102ae) (w 0x1c0a07dc0fb1226 0x32e46d281f78e3e 0x95e1ce8d0e84a3 0x3f6a130c4b9004d)))) (q (q (q (w 0x16fc02e43458be2 0x13e305804e80bb 0x13aa1a4c56f112d 0x24cc01343698ad2) (w 0xeb619e8ade8753 0x2f821ddc4ab17e5 0x15b403d43d78cca 0xa4e18a829280f7)) (q (w 0x2fda1f2c56b0a85 0xac77644038ada 0xe5e1cb8f64881b 0x25ea20ec8e51ec5) (w 0x17c480044818012 0x12565158646891b 0x283225cc663099d 0x15844dd44eb8bde))) (q (q (w 0x14ae2b48c608a0f 0x1d622a1c02b1eb5 0x177421745778056 0x15e62f08ff8885f) (w 0x13fa2bdc5671e89 0x15a47bb44ff8bce 0xd6607783588b4f 0xa3a187c30f1539)) (q (w 0x15ac2bf428f847e 0x1726110832c8aff 0x15d22f9c5e71865 0x62c02045758cce) (w 0x180e0138e0a8083 0x132a302c2f70f29 0x179c06844cb804e 0x181e3308a3481a3)))))) (q (q (q (q (q (w 0x195a103c02b040d 0xac0ed46158cc2 0x18760fd865483b7 0x14e230fc5ef1e79) (w 0x19743ed45398bce 0x19362f88bda8c6b 0x102283c3150a0d 0x134c7b64041846e)) (q (w 0x134e53c8602846f 0x18121d5c5eb0755 0x178c3034603831e 0xac415580068c0b) (w 0x243c2dc854a8c0f 0x3b4673466187ee 0x199e5f5800a8ccb 0x128c31684e909a9))) (q (q (w 0x874216844913c6 0x109c005864319e2 0x70c19c852c89ab 0x196c2b7820d06fe) (w 0x26346c88d611756 0x76417b8629105e 0x152c1fb84d4841b 0x109c00582bd041a)) (q (w 0xb6c17982e11bba 0x57400b802301ba 0x2314722865a802f 0x2c00b820d8bce) (w 0xb840ec82db05ee 0x5e0ae842701ee 0x5c062882d0a95 0x764106842702ba)))) (q (q (q (w 0xb6c00582e105ee 0x22c2d0891a802f 0x76400580170122 0x130200bc13305c2) (w 0x4cc48982e105ee 0x194200bc427002e 0x4cc170891305ee 0x3a42058276841b)) (q (w 0x8340ec866502fa 0x5c005813305c2 0x83629184e4802f 0x9de32486391339) (w 0x26ac0a58067071d 0x19e0c5811f095e 0x22ec0a5c52f041d 0x62c7518a5314c6))) (q (q (w 0xaf63248ca501d6 0xaf410a836508f1 0x3b475580fb0212 0x130c03380db0392) (w 0x72400280fb04ee 0x19e7558ea3054a 0x36c257886110ad 0x130c0768005020e)) (q (w 0x3ec03382bb1d1e 0xa940e48317084e 0x19e00b8eab1d46 0x1ce2248a3900e5) (w 0x3ac11981d51da5 0x83c747852f0642 0x19c00c802f0066 0x1407d86490c72))))) (q (q (q (q (w 0x5c7518eab054a 0x192431c841680cf 0x7564f6800b0b8e 0x31bc678825b1689) (w 0xe342498db101d6 0xcfc5e48ed303aa 0xc5c07d864913da 0x3aac15280ed000a)) (q (w 0x77c00585c7031a 0x3b520eac003031e 0x190c21583431652 0x3a74005842700e6) (w 0xce40c7854d173e 0x128c7d18f2484b7 0x171c31c862d0932 0xfdc0ea825b0016))) (q (q (w 0x1cc03385c70a96 0x3ec0058ea30392 0x2b4a033c017084e 0x1ce2df8bf508ee) (w 0x123c1348f831d39 0x36c414e875d0956 0x3ac002800301f6 0x1cc76986491b22)) (q (w 0x16fc2d988c509ca 0x372a039c00b0bce 0x264c4668c03017e 0x11479280730892) (w 0x179c46285bf09ca 0x11600b800b00ce 0x3aac033ca111e01 0x3e1c792407387ee)))) (q (q (q (w 0x179c2df85b300e6 0x3ec00586490c72 0x3aac0228f010546 0x19842164073802e) (w 0x38400586430c72 0x3a8c7558f010546 0x11400b80731512 0x10c3374045884e)) (q (w 0x1ce37a883f0087 0x188c38280430e05 0x3ffc107404380e6 0x1ce324822f044a) (w 0x49c4d5805502a9 0xb94175883f05a6 0x1e843118748817f 0x20e2258082824f))) (q (q (w 0x7263b886230e81 0xc840f180730085 0x49c3248639063a 0x2fc18e40438392) (w 0x37407180e50086 0x18e41fb840b0106 0x10e152800b0c92 0x112c021864f0a95)) (q (w 0x109c07d800b0c86 0x3aac75182a5008a 0x8545294043802e 0x5c02180739e4a) (w 0x2f4c0338f248087 0xce429088cd08e2 0x102c0c081311212 0x16fc2d984e507ee)))))))) (q (q (q (q (q (q (w 0x11402185e7118a 0x10e00b8eab0016 0x3b442728bf10b75 0x11600588c50b7e) (w 0x19e00b8a111d55 0x3a8c2a582a70c9d 0x3aac213800b0c86 0x206a041c3f7089a)) (q (w 0xfdc04180bf8bce 0x19e00b800b00ce 0xad402284ab0eb9 0xaac74740458016) (w 0x261c76940838562 0xca41968ea1049e 0x12642688ed281c7 0x38c041884d11be))) (q (q (w 0x83c0228ea30896 0x3ec0338f010506 0x1cc00b804300d6 0xbd46e54017802e) (w 0x15ac539404385ee 0x5ec00f87e4808b 0xce420e8e5114e6 0x1394022851106c2)) (q (w 0xdac19c800b0b6e 0x3e8c3cf401f86c2 0x18e400f84990946 0x2c2e280bf01f6) (w 0x10c31840678892 0x1ce1aa81808087 0x27bc1bd80c10301 0x13941a58f8d1902)))) (q (q (q (w 0x32ac55588530886 0x2dc2f7861f080a 0x1ca041c00b002e 0x3b8c7158447025a) (w 0x277a039c4050bde 0x33fa071c6330a8e 0xb0445340e58ade 0x16cc37c891281f7)) (q (w 0x5c05b85ef080a 0x3b2431941278016 0x20c30f8ecd003e 0x5c05b85ef080a) (w 0x3d40c0401f8016 0x18a420e84910182 0x3b344df804483ab 0xbb47804045880a))) (q (q (w 0x12ac25187d51e4a 0x140c22381d5008a 0x16e40938eab0cb6 0x20c2d984e50892) (w 0x17bc32184051956 0x1160058017016e 0x20c03389ed003d 0x2fc75185ef0b66)) (q (w 0x2c00b80b7080a 0x2fc2d98ea30df2 0x5c05b85ef080a 0x321200fc0450016) (w 0x25041a780031dba 0x124a022c1ab0a32 0x19e25186a91a26 0x3752041c0710411))))) (q (q (q (q (w 0x7ac479412785c6 0x1ad432e86b083ab 0x119c1f18b8083c7 0xbf45f1421594a6) (w 0x8d450b832a844b 0x7cc0fa8c5c845f 0xcac2e7869c83e7 0x96e42683010962)) (q (w 0x9a63a7865d0ea5 0x16ca13bc0710d61 0x3cb43a342839f6a 0xb962e084fe857b) (w 0xbae28f8bc70a15 0x1ab2176c5d90cad 0x7d4496434b9f72 0x105e4628e6310e2))) (q (q (w 0x1ed223cc7f10e4d 0x12c639c8763054a 0x13060c5867d1b9d 0x130e39385e30e95) (w 0x7d673181f510e1 0x1346396863f0d89 0x238226acea50c61 0x26f424b44ff847e)) (q (w 0xdf460745118926 0x14be0988f388a5b 0x4cc29781310059 0x2442b7815902b6) (w 0x1c9c310873a805b 0x3c046b382628a9b 0x11dc232806b1e4a 0x2c30584a3119a)))) (q (q (q (w 0x302a131c5250932 0x27b220dc41b0f8a 0x384365426384c6 0xc2e185842d0e6a) (w 0x29ac00084051459 0x7c24c85e71f6a 0xb4c16f89ed0672 0xb7e00584a31e4a)) (q (w 0x179c70283630ff5 0x3c0416f84a30b7e 0x17216fc00b13da 0x9c4290840b09ca) (w 0xa4416f8477119a 0x2c4f68263003e 0x12bc1844263895e 0x5e40058ecf0566))) (q (q (w 0xa7403b42df8c56 0x1de232800108e2 0x1b02154cdd90551 0xc041548077063a) (w 0x11c41b682df060e 0x192431c847706ca 0xa7417189ed0932 0xc74035407784c6)) (q (w 0x1aaa154c6490c72 0x3514371875b02ca 0x128c1548dd905bf 0xdbc1b3829d05c6) (w 0x3b3c1808307119a 0x179c2df807714de 0x2c4f6862b02f2 0xdac451407784c6)))))) (w 0x2c4f680771c0a 0xef 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,1982587),(6,98967590600851),(7,657604719695413264),(8,4501537039220809932859),(11,11946385495),(15,1458299),(19,1572993),(20,7453178230496528367648),(21,516155),(22,113812339810368),(28,954875282531164297),(29,1121523315976298665),(31,16241279009),(32,71937543406702542388838534),(33,1099003118413635752),(34,609138438938087859467591475374),(35,132506252443793),(36,16175079640),(39,136905372663886),(46,136905506963666),(47,16510673071),(48,1116950988214444119),(51,9150675055379383771290),(52,549504033309073455),(53,105565599522880),(54,1035930172098207758),(57,1094501718279512214),(59,136904030240891),(61,1040428282691068039),(62,8929066390027691409522),(65,33248374904214966652682257),(74,16241320050),(77,609131486839636622279615561863),(78,16241279039),(80,4722915986902954401854),(81,1080969473349263407),(82,1071953480082743435),(85,39549238965625901218831920415021391894),(89,135803578810507),(90,864758206584176702),(91,1753174),(92,136904835915997),(93,4501550554418812665918),(95,136905506832562),(103,14362001441),(104,9187573055923932250281),(107,576525631207882811),(108,132505379938449),(111,576523981604839483),(113,8892321538812669214894),(114,133605092876463),(115,134706416591068),(117,11677450286),(125,9150454358104304099480),(126,1103501218603802792),(127,65591900248762061748813964),(134,1040450275608486038),(144,534852967607865303783185719431),(146,990887036314665105),(147,851247403742150698),(158,65591937160266257146192015),(159,121508115734677),(161,8928800659505587011643),(163,8117274542246364078220),(164,990891434361176217),(165,460557220482111602338044436512),(166,66497856869826268782346380),(186,1121528813870317737),(187,247607957310063223079140941863),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,851243555451494426),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,1085498367919227056),(202,9076888082933775646886),(203,576525630872313915),(206,8781442908838773768327),(210,95668787273862),(211,9187573055373639614641),(212,16577323062),(213,8523413693780991524998),(217,1085491220020134095),(224,133606770483381),(227,136905305268403),(228,12483256387),(229,864774697177841687),(231,136352327991353),(232,36876296263881447094837259),(234,614091106047866501526417924264),(237,71937912323549274286022711),(238,95669055742090),(239,102266125508746),(240,113809252540462),(241,1117024658647949328),(244,4169428084752130891790),(248,135804719833184),(249,72845455328593169156866193),(250,136905506914477),(251,80274080710762),(252,8707655931444491026493),(259,329427561721328968968299800909627850612762),(262,136904835883177),(263,102264246067216),(266,1085491220020142286),(267,8781717634463827353766),(273,1085494517279621265),(274,133605428306101),(275,13691846803),(278,4888650044064973364520012540666022),(279,1071962825931726990),(280,1040445325121503367),(283,1089994819446169809),(296,10268844138),(298,4243043903368260198426),(299,16107036751),(301,74962330121226302835294381),(303,6789163013234316427402),(304,133049564938337),(308,1117024661466521658),(309,837749804771623035),(312,102266662445202),(313,133053390684339),(314,133052988022930),(315,8855085735304879267855),(316,14094540954),(320,1116995522328051832),(321,74357941011897835161329815),(327,72846304045474638944657577),(328,136905305325749),(329,463901001410535466),(335,995357646566055968),(336,123709823811729),(347,120960105152595),(350,8265006138415116664865),(352,136351858401432),(354,136356018790454),(356,4464575972337149952047),(357,549472143847866394),(358,136904298954897),(359,549471593488007194),(360,128108608479399),(361,102265051373596),(363,16040927459),(367,1008911880117420065),(370,75264598429080764441837767),(371,1085494517749383337),(373,74357830308929691438563497),(374,4722915988552020377655),(375,869298093518168209),(376,869297543829495962),(386,133053457735850),(389,69518842969512725629780047),(391,74958714054896727640891424),(392,7785057472245811241030),(393,1099010814995218638),(396,16711950481),(399,4722659249833994739744),(411,14942313105852063088706),(418,1040455773166362759),(420,113811266068650),(421,126453501845520),(422,1089992070465749194),(424,1108003719726096519),(425,14563532854),(428,65289927305010855409819782),(429,12886327342),(433,133606300901577),(436,1094507216642728117),(440,9187586552975496487082),(443,18279035125073978580615125630349525058),(448,15101264017),(449,4501501008774590865485),(450,4501523500381562552346),(451,1121531561642492085),(453,85221413273654),(455,111611974123661),(459,133056813514957),(460,4058639516323945988113),(461,4722915986902752960559),(464,495439944778072134),(465,508950743660183566),(466,463918595744325646),(467,495439394686681102),(468,1085490669324083278),(469,75264635367604908268863694),(470,133606770745557),(471,4464404833902378016800),(472,16108011631),(473,74962293218737005958660296),(474,9150548901257127247934),(477,136355684163789),(483,544988886527975456),(490,16711950551),(491,508942496047685664),(496,132506251927705),(498,1040445325188653191),(499,1085497817089851598),(500,75264524642103368145567896),(503,14362271850),(504,1121531562716274869),(506,106115490021547),(508,963154227155478182242072313940),(513,9076843046387410395305),(518,481917598876090382),(519,921064265893571236389594759218),(523,9187573047676387098792),(525,8892402627797499715784),(526,14765670539),(529,927821796849270862),(530,1117024664084242571),(532,1089941486756053102),(533,531473140380483654),(534,531473140380483606),(535,517962341498273814),(536,531472590289027094),(537,123709286916303),(539,118207634554904),(542,1112498519569260690),(553,74357719596934552620490887),(563,132506252443860),(565,132504104689839),(569,15100747921),(570,8928922272640055427186),(572,1116998273186873401),(574,508960090381090833),(576,113262248255635),(577,113809990819886),(582,8523368657784717566090),(583,4169401058206027358240),(586,463919145969770518),(600,1117024661869035577),(601,1013428677441200273),(603,38690090632502035968614432),(604,508960090113048608),(607,510089329938044392780948045871),(608,7121289991997915209881),(609,126456320417850),(611,576514084792107088),(612,134703127953589),(613,39881018525341956125309573114901495870),(614,576514084792041504),(615,576514084523606048),(616,62265288029301453409869856),(617,1116998268892332096),(618,9150684059828248445048),(624,13282155690358707970088),(625,136355885244595),(626,1884387),(627,1982691),(628,15906513073),(629,8966131047950527881366),(630,1040449725516693654),(631,6161892629037869097010),(639,1085466478256726191),(640,8781587041620982112423),(642,134704738697416),(643,463901001343385614),(647,133054732320879),(648,1089988771125084306),(649,8781686103768810471592),(652,1040455773166624934),(661,8892380108696830992554),(662,113812876533899),(663,105563519238208),(664,74962293209714411527741616),(665,9150666051479267893455),(668,1121529913448865973),(669,4722884455656503885871),(672,64877025058838),(673,3947959048583220944910),(676,3800470679781707800623),(677,9150684072474041794738),(678,133053390217270),(698,2474746159650508610282520186388512),(699,549504033107746875),(700,463919145969901590),(701,9150670554527864299720),(702,1117024664621293736),(703,70126220951338424833982641),(706,75264709114048804916887704),(715,123709823754385),(723,8892267494516890919078),(733,75264635322574957832405161),(734,4722915986902551609391),(740,12953518129),(761,616567590146598210915469172888),(763,299617459219596615550576746528),(765,8892199941622327533721),(766,516150),(769,1117025761045717165),(770,4990074437931468414574363884838950),(771,869296444452053127),(773,16712081601),(778,4501550554418610970686),(782,516143),(794,549505682576826430),(799,4169256924873861890073),(803,639039),(806,8523368657784717525126),(808,95669055742106),(810,1425471),(811,576527830432464958),(819,16712056955),(820,14351864145614343323654),(821,86321730207798),(822,8892402629994643587241),(824,616568497357498778649835798697),(825,116010960453811),(826,1121528813870096557),(827,14315123807345938333762),(828,1035908187906162790),(829,14765154446),(830,869297544836251801),(831,8265010638717283205166),(833,13892788359),(834,1121529913985695916),(835,1089951383434608754),(836,1080944184179867760),(839,1008919573678522415),(841,16107815023),(842,702641815480746012),(843,7932942210597533524001),(845,846779546363895976),(846,134156526256305),(860,684627416971264024),(867,118211661430963),(874,1116972981198831736),(875,8264925057129149480993),(880,14429839495),(887,1112516666813104294),(889,1040449725315334286),(891,1695883),(893,508960090112598033),(894,1080987069696835665),(895,1532054),(896,842270998531358858),(897,80273610948714),(899,544971292731129894),(900,126457662529583),(901,436896997308817433),(902,576523981403512894),(907,1843387),(910,1163403),(911,1187979),(912,116009685147786),(919,11745452171),(930,9150593984536695742522),(956,11745239063),(963,9150670558927454077101),(964,15436013655),(965,1071980420332642446),(969,12349448321),(989,8264925050529462878257),(990,1035886192102858791),(991,1085495067505197165),(992,508960089509019718),(993,131956832059503),(994,14832836817),(996,544997684231815238),(997,131956831797359),(998,4464580493531110973495),(999,35667370426252419142180911),(1000,4464643538427195088921),(1001,614090802635468669987398058016),(1002,119311441690777),(1006,12483674158),(1007,851247403742085146),(1008,74357719529374510963351687),(1009,119311240405195),(1010,8781627576767011668110),(1011,116562259992721),(1012,113809789468807),(1013,1071952929991475335),(1014,1108003719524958361),(1015,4464621008333423632416),(1018,86321931640974),(1019,12482781247),(1020,136354878636151),(1021,616568497505045712391198146712),(1022,126458267328631),(1023,16644751479),(1024,16644882551),(1025,72846304045475188767580299),(1026,1094477525801844870),(1027,1108003719860527254),(1028,1121528813870317752),(1029,102266997989522),(1030,67077592154179),(1031,16375980203),(1032,121508920557632),(1033,990898031430942860),(1034,6530642832140206948390),(1035,15101296794),(1038,123709622001783),(1039,132506252411087),(1041,15973802199),(1042,14429659278),(1043,14429667481),(1044,13892821137),(1045,13892968602),(1048,123709622509772),(1049,4722911471757045719072),(1050,4722659249834732945440),(1051,12953542832),(1052,1112522713657090177),(1053,864771402066083904),(1054,1008886590141939808),(1055,837749804301860922),(1056,118211392782471),(1057,15101264079),(1058,1040449725382910154),(1059,15101190297),(1060,123709890855112),(1061,15101305032),(1062,14765531309),(1063,9076870067984033980582),(1065,133605160050886),(1066,1843354),(1068,1040449725651321031),(1069,68010047157495888950247560),(1073,512568233474929876468153114646),(1074,1080959577744744497),(1075,9076766473647597731975),(1076,12953493680),(1077,74962256122560483270262928),(1078,3837386685927263756335),(1079,134156526518481),(1080,136905507045596),(1081,134155184251085),(1083,136353267245134),(1084,117660630048832),(1085,80273610948662),(1086,106114617548957),(1087,12953444525),(1088,4722915986902551584815),(1089,329433378858583189892614528350620163112992),(1090,1117015867252219958),(1092,1117015865775882297),(1093,113811198787734),(1094,13892821131),(1095,13893066891),(1096,123705326420022),(1097,136904298930380),(1098,12416393279),(1101,11745312907),(1103,10537345171),(1104,12550611091),(1105,136905506881720),(1106,8928773633509507473470),(1108,106115422896282),(1109,12550586510),(1110,35667554925223303713710118),(1111,864771402401169472),(1112,4243233079294842822703),(1113,1035860353109843982),(1114,96217603424395),(1115,508960090113040416),(1116,62871669684270893469147272),(1118,136352327721024),(1119,136354475204704),(1120,16510476463),(1121,1085473625686343855),(1122,136905506963634),(1123,684625766025912344),(1124,11208409222),(1125,15101214874),(1126,136905507012824),(1127,113262248444051),(1128,8929309605300572397682),(1129,136355549806721),(1130,9039994573342993907826),(1131,4464621025927757422624),(1132,136354475286582),(1133,123708951339183),(1134,132504104575133),(1135,16174817453),(1137,8154433764214355206280),(1139,8929061886975671803965),(1140,927847088032440384),(1141,381324222079993291746180333590),(1142,1117019166458519654),(1143,1071959527463968907),(1144,9113727496545490886798),(1146,8854874052928253378592),(1148,16107552879),(1149,1949815),(1150,123152752181295),(1151,123156980162656),(1152,16241320023),(1153,74357830281905344559300776),(1154,16711950543),(1155,127007553347719),(1157,46548403833107027887276074),(1158,9187586566722344992934),(1160,517946946456313882),(1161,12617998514),(1162,132505044304011),(1163,14429937817),(1165,115462546604170),(1167,11476877451),(1168,136905372737757),(1169,1117025764669620397),(1170,14429937811),(1171,13825335350),(1172,864758206584176687),(1173,1089919494174326806),(1174,98968060395688),(1175,9150593969142727974955),(1176,6530642832140206948366),(1178,1108019114164330709),(1179,8855364955184449650720),(1181,1532046),(1182,1761427),(1183,35667554709024130031992854),(1185,113812004266134),(1186,33249407921889691792883726),(1187,4464643554371925901368),(1188,13892968595),(1189,62871522186868501603516555),(1190,932351237483012235),(1191,106115355795602),(1192,7084252339176946802713),(1194,12550815914),(1195,118210050777259),(1196,6825975415691614281778),(1198,1071970524526592142),(1199,1117028512710705267),(1200,16040878255),(1201,828755250638954631),(1202,55616786497414924738887814),(1203,10335936647),(1205,135797739929686),(1206,1116998267818156087),(1209,135797740027990),(1210,135797337145398),(1211,117657945956491),(1212,1286286),(1214,113259899117592),(1215,1085497268072218825),(1216,36876480744838482845556778),(1217,1121529913985695921),(1218,8781587041617827709063),(1219,508960090112655377),(1220,123155705282656),(1221,4464503913093844484121),(1222,98967590625448),(1223,9150666023438097121409),(1224,11208343687),(1226,9113529338161618075786),(1227,1466515),(1228,1108019114164265138),(1231,128106058154153),(1232,1085484071852146845),(1233,136905305366709),(1234,1117015862554927120),(1235,1116994973847191595),(1236,16175079631),(1237,1654941),(1240,14765670587),(1241,120958897037493),(1243,132505379938511),(1244,132504104665263),(1245,33249260347934903093248014),(1247,120960038035644),(1248,13892763783),(1249,8929093429219252453522),(1250,1035951066040360999),(1251,8264830478787793731680),(1253,463901001410535438),(1255,609138438975003871658112303271),(1257,133055269953741),(1259,1071952928111419431),(1262,130855844044935),(1263,846779546229653676),(1265,1117015867252736089),(1268,36876591447815424003498039),(1270,1810632),(1271,14094516424),(1272,132505916629165),(1273,1117025764334338260),(1274,702645114417717281),(1275,1013429227600077003),(1278,10537255051),(1279,1121531561642565801),(1280,9187564043225576104141),(1281,15101264077),(1282,5571448169104933314598),(1284,12013715603),(1285,1085485721589465289),(1288,436896998114123801),(1289,15839494325),(1290,131955220668463),(1291,1071960626908471438),(1293,932341341543014542),(1294,120958292803731),(1295,36574359938868021761269782),(1296,9113529338161618182286),(1298,133605092835482),(1299,1040449725315760270),(1300,123709890961623),(1302,9076793497994342793366),(1304,9076811512392784724113),(1305,1040449725382910157),(1307,1116998823077904536),(1308,1843416),(1309,10335953035),(1310,1117016417008984216),(1311,8855428066609309745324),(1315,1116971876787626000),(1316,6862891440529069260833),(1317,869297544030929050),(1319,14429921343),(1320,1035941169227751463),(1321,1843408),(1322,15101296841),(1323,1843401),(1325,16643973226),(1326,977398780709625990),(1327,436899747295928349),(1328,133605160050838),(1330,12550643862),(1334,16376406204),(1335,1121531563521802409),(1336,1108003719927636118),(1337,120960373604556),(1338,1085498366912733360),(1340,12885426239),(1341,8892402629997260972201),(1344,16711999663),(1349,1040449725517127830),(1351,4722915988552020713534),(1352,1071971074416623761),(1353,13892763793),(1354,963853893275631759),(1355,86321730297995),(1357,86322065752118),(1359,12953518237),(1360,11745337483),(1361,13892796561),(1362,1085469777194246313),(1364,13624361099),(1365,133605160050823),(1367,515044718053547159299254501514),(1371,1008923974476578905),(1374,8929188018558074314926),(1375,1121529912979284173),(1376,15906521293),(1377,132506252443863),(1378,71939572733228474483179691),(1379,9150675064176349200591),(1380,14765695123),(1381,113811198754963),(1382,106115422691473),(1385,1121530463808970968),(1387,115462278439051),(1389,102266258841655),(1390,16309387477),(1392,614090803336724210853124178064),(1394,16309403879),(1395,1040450275608510671),(1396,1121528814205984976),(1397,1121528813870391501),(1398,1163287),(1399,4243215040154167599151),(1400,4722659247085215547417),(1401,9187564043226314031272),(1402,4722915982503162921015),(1403,95669055742107),(1404,136902151209141),(1405,134156727894231),(1407,120960037904523),(1408,8781686124661746294989),(1410,16510755047),(1411,8929188015255713890442),(1412,16510673103),(1414,12952510513),(1416,9150675063623774535852),(1417,103916332540050),(1418,114363102445743),(1419,119311374598343),(1421,1089988770118361227),(1422,8117522241875204046988),(1423,123708816728209),(1424,8855306451275415355536),(1426,12617998506),(1428,16309428455),(1429,8929151952371149299727),(1431,8744680032228582244526),(1432,8117490733722457489582),(1433,129757137608891),(1434,15101198541),(1435,16510755023),(1438,8892141388229699272872),(1440,8929021365024385925136),(1441,4501537040870077489214),(1443,1089970077414260850),(1444,1085497268072095913),(1445,1261591),(1447,14429593735),(1451,134156526518476),(1453,1116975727226069046),(1454,7600923328665922953231),(1455,132504104689837),(1456,1121528263376208072),(1457,136905372737756),(1458,136905037021384),(1459,941318849084194848),(1460,12953550897),(1461,1108003719927160967),(1462,94018647244934),(1463,1108004270019068057),(1464,14832697501),(1467,16309346511),(1468,12953452701),(1469,1085494518957662409),(1470,132504104698001),(1471,132504104444049),(1473,8781519470032237764750),(1474,1085498367919333552),(1475,1121523315305357481),(1477,133605831139541),(1480,74357719524866509396623495),(1481,133605428011155),(1482,8892199940522480361641),(1483,9187586568371948028113),(1484,9076838533990616080519),(1488,136905506889943),(1490,869293696008708231),(1491,1040450275608019079),(1493,14765605051),(1494,106115422830746),(1496,133053592002706),(1497,1089973925570625682),(1498,16711950544),(1500,1062970470889316507),(1501,16712057063),(1502,132504104665233),(1503,127008090284167),(1505,1044962122311327951),(1506,1261583),(1511,136903762043084),(1513,136903761952921),(1514,136902151110809),(1516,4722803379867624931353),(1518,136903963140277),(1519,1089974476467503274),(1523,75264413966151874183364782),(1524,133606502006965),(1525,16712098030),(1526,74357904041835846471565366),(1528,16376365229),(1530,1121529914052993224),(1532,9187564042676491460815),(1537,1121523315305160857),(1538,136905641001160),(1540,6309281904905026920462),(1542,123709890822301),(1544,534854176828936418478844510361),(1545,16712057047),(1546,14094516411),(1548,95668787273871),(1551,644068078464188462),(1552,106115422896298),(1554,927826195768303754),(1558,98967590600758),(1559,9113741038131101425834),(1560,990869992609202230),(1562,132502896590993),(1563,14765433011),(1564,10268860558),(1565,14765670547),(1566,8781487944834846146698),(1567,74962514606684188628893874),(1568,14765605011),(1569,102814740168758),(1570,123709823770769),(1572,106114684625049),(1573,106114214731921),(1575,106115020071065),(1577,1112516116586635318),(1578,106115221594269),(1580,135803042070695),(1581,810742502202146832),(1583,14765400237),(1586,837768498281513018),(1589,644076875631173686),(1590,66498447057536491931697290),(1591,11745280145),(1592,4827728531292590850953033294864422),(1593,869296444452053046),(1594,70125667476928928400097416),(1597,837768498281513023),(1598,486447590205251631),(1599,7933036814230610911367),(1600,14094499994),(1601,134706416214162),(1603,1540283),(1604,10067493003),(1605,36876296263881447094837295),(1606,1117025214175502509),(1607,120959836217483),(1610,134702188298408),(1611,8781460923787441963176),(1612,11745280135),(1613,8265109701964690702432),(1614,98416425255046),(1615,69520872417653441661354118),(1616,9076892583233458749586),(1617,8781487944834846253198),(1618,11745304711),(1620,609139950058419345058776113286),(1621,133605831139506),(1622,1094498968694898834),(1623,1089973925906169995),(1625,6161743979463571816470),(1626,8781438389294415822982),(1627,1071953480082833547),(1628,1253523),(1629,1008908577555210283),(1630,1085498366912602285),(1633,1117025764334076084),(1637,864787345521631296),(1640,7084391982655930638369),(1642,4722803382616336891921),(1643,12886425663),(1644,8486466157489234174016),(1645,102816753819818),(1646,1071958427885191337),(1652,1008891537675518010),(1653,7600747692134249873486),(1654,837754752641056826),(1655,6862891440531216744481),(1656,1099011915781652655),(1657,8486371567602402451558),(1658,544997683828563985),(1659,1080981022584717456),(1660,8781686108716679946410),(1661,11208450182),(1662,1013422628717961364),(1663,16309403863),(1664,14429692051),(1665,102266125508763),(1666,7084337934513203847201),(1668,118209245298823),(1669,1121502422503882858),(1670,1531967),(1672,118210050777223),(1674,8929070911222122234002),(1677,12550873269),(1678,136902151110825),(1679,16175194339),(1681,136905507045564),(1682,1103488024195801264),(1683,1035891143395270710),(1684,53199082445646305497776263),(1685,73147133372155319469334667),(1686,648561780674912271),(1687,1116991675178483832),(1688,106115422945461),(1689,134156526256300),(1690,16107643061),(1691,6789199049178161004692),(1692,8375371309099063795754),(1694,1080970026058948780),(1695,98416626581638),(1697,131954348875957),(1699,123709823328401),(1700,123709286916241),(1701,1071953480082710663),(1702,15839330492),(1703,1008923428546789520),(1704,8781487945385206186150),(1705,1071958978312134825),(1707,1121528814205984944),(1708,1071953480082866191),(1711,1085491220020134100),(1712,16510754991),(1714,136905037152437),(1716,9076897096177391354003),(1717,869295894763380881),(1718,1117024664621359272),(1720,1085495067505451184),(1721,134155184054453),(1722,9150548933144977547322),(1724,8929233021562488823895),(1725,106115221545133),(1726,1433739),(1728,7342335619424651501590),(1729,132506252288153),(1730,1121529913046352050),(1733,35667112144808293027143702),(1734,6936818041062713122950),(1736,16309346479),(1739,1080977166776803382),(1740,869293696008462390),(1741,15100780698),(1742,123709488234700),(1743,13825335343),(1745,84122774093878),(1746,10268844167),(1747,508960090381475872),(1748,1687699),(1749,15436791927),(1750,810742502202245148),(1751,544988887132012576),(1752,508942495779250208),(1753,4888650045273050160951217225130016),(1755,131951798304880),(1756,1121530463137374361),(1757,12953518261),(1758,1080962878159519856),(1761,103366643605651),(1762,8265069192108703334433),(1763,707150363447312490),(1765,124806650757288),(1766,98967590600871),(1768,1121502422705234089),(1769,15503909039),(1770,549472143847866410),(1771,1121531561172869304),(1772,936852637952909448),(1773,75264635327080758764904620),(1774,102816485359770),(1775,133605092581515),(1776,10201063448),(1777,74960263297668294092652576),(1778,14094123147),(1779,810742502202212376),(1780,481918149437308975),(1781,34760565381070958293868591),(1782,98967590600810),(1784,927840490828922958),(1785,549472143847800858),(1786,132504910102716),(1787,132505379864764),(1788,15435948079),(1789,481917598943272974),(1791,4243237584543737667631),(1792,12483256435),(1793,355820107844632593),(1794,136905507012792),(1795,8929215042904819138769),(1798,517946396499173398),(1799,136905372475561),(1801,436884901942657053),(1802,102258205646891),(1803,1008905284121591904),(1804,47153494062834282639663137),(1805,702645114417979425),(1806,517946396499173414),(1807,71937949248595609076949127),(1808,589328978797450377202710675623),(1810,1035926881885814886),(1812,8744670988740275822634),(1813,133605092442262),(1814,133605092892873),(1815,133606300901530),(1816,299617156619161784526542594073),(1818,576527830432464955),(1820,4501523500931586908202),(1821,1008911879848673313),(1823,106115489980561),(1827,106115489964177),(1831,113812004118673),(1833,11745312913),(1834,10537279627),(1835,136355684073591),(1836,12953542813),(1837,1085498367650832557),(1840,1121530463808970936),(1841,136905506914492),(1842,4722659249284775673885),(1843,1286159),(1847,98967926169768),(1849,1286294),(1851,71939609500598789167481001),(1853,1121529912375124149),(1856,1013429227197423769),(1857,15436013683),(1858,12685099187),(1859,1085473625216540847),(1860,8892402627796895654064),(1862,1085464278963937319),(1864,544971292731113504),(1867,133057081778349),(1868,58337533795946528882434106),(1869,106110926061674),(1870,113262180917326),(1871,124807523311784),(1873,136351925100664),(1874,1116998823144915064),(1877,12483256374),(1878,1080966172666880043),(1879,12953493657),(1880,136351925067834),(1881,8892402629995583348912),(1882,1094506663464313004),(1884,106115422855313),(1885,132504104665261),(1886,136355548946544),(1887,7600761203479598972961),(1888,869297544500707496),(1890,54408008319310178454085665),(1891,12953428113),(1893,8855139800492855271457),(1894,133605428486346),(1895,1121529909959033000),(1897,131953878589552),(1898,126456320450662),(1900,4501487472134567878682),(1901,8929151952371149709393),(1902,8523373161384681005198),(1903,8855504605810728960144),(1904,4868288383326301803093576500363297),(1906,1089951383904444530),(1907,9150512881256066572303),(1909,3800466176182080118798),(1911,4722911475606074622008),(1914,4169446089253156413457),(1915,97318457401482),(1916,1085497266528452713),(1917,3800421136337515962385),(1918,837753101829955608),(1919,1089973374606598168),(1920,102264782938136),(1921,8264848490437457002592),(1922,8929093430319905046642),(1924,132506252443801),(1925,117655663566870),(1926,15101075629),(1927,133056342933615),(1928,126456320352314),(1929,8855446057364291846193),(1930,8855473062466562695215),(1931,15436726383),(1932,74961665921321318558793817),(1934,1089994267609227360),(1935,1080966173405634672),(1936,106114617516185),(1938,123157785567328),(1939,3947959048583220944913),(1940,1008911879848984609),(1941,14765645963),(1943,12550586515),(1944,1532061),(1946,47153494035810483368894497),(1947,1080966725309087856),(1952,14094147738),(1953,126456723005504),(1955,6899865994574729134214),(1958,13825335399),(1959,134155184251057),(1963,1108019114163789971),(1964,1008889889078911009),(1967,7637789812264853913735),(1968,932341339932147846),(1973,120960708993171),(1976,133605763981519),(1981,14832787606),(1982,133605428469966),(1984,1035907082286850064),(1988,62871669594184056575180936),(1989,44131105699797613446176793),(1990,8966158070098450612428),(1993,752164363649351735),(1994,69520872422157040416284806),(1996,15101264029),(1997,1108004270018519175),(1998,8265069192107898028065),(1999,1008885488482263073),(2000,8966135552100313743546),(2001,576514084792107040),(2002,118209513709706),(2003,113262583472192),(2004,1035941176878686272),(2006,4169428061659701846030),(2007,657605269786771562),(2008,126457662595150),(2009,15436013674),(2010,102266997989527),(2011,131956831346800),(2013,136902151102633),(2014,1085494517279613073),(2016,1117024662808698958),(2017,136355549028458),(2019,9150593965844059193473),(2021,1117024664419311718),(2022,9187577551823958278313),(2024,8965959888621007880326),(2025,1089974476467544234),(2027,118210050629785),(2028,6309142291667310993422),(2030,1080990361922691111),(2032,16644980855),(2033,136353267253359),(2036,581012736281559062),(2037,4353827965996921970713),(2039,950324398467506198),(2045,75264413790486196592697516),(2046,580990743364321294),(2051,8523364149784627757195),(2054,8928931279289554354290),(2056,4722915986902954262575),(2058,8596646656944328073263),(2059,544988887400505424),(2060,1089955232597753970),(2062,73147133363158017295720562),(2063,8929093428119875035250),(2065,941318849084227671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568376 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e63b183c90ead 0x422131c3f71421 0x310413842a9805e 0x29bc4388bd3071a) (w 0x7d400f8c37125a 0x2c2f385bf00ee 0xe4c52985f286cb 0x149c2918b6109ca)) (q (w 0x2e844388e0506d6 0x7c61b892d14de 0x179c2df807703ea 0xc221b2c3650016) (w 0xd94159880b1726 0x7d400f8c37125a 0x1de03b800b1cc6 0xc263c083a50f4d))) (q (q (w 0x2c7c6ce88310965 0xdbe28b886c86cb 0x12ce3a785510e99 0x18ba293c4a318bd) (w 0x4222d0c5ef0b9e 0x22e2087c10f050e 0x25fa01cc24d0072 0x148442542878a8e)) (q (w 0x187e2df8a6e8b9f 0x28da324c24f05cd 0x15f426d464f8606 0x154326457d9ada) (w 0x17c43f088450782 0x19961448d728cc3 0xfd2337c0051951 0xb6e16d82dd04da)))) (q (q (q (w 0x7a340c2ad1a61 0x262345c00b04da 0x2661e7847d0272 0x228c30f82851d9d) (w 0x117422141399cc6 0x5a4360428587fa 0x1b8a22ec6b70d92 0x137c3a546a982c2)) (q (w 0x349c39b46b78e9a 0x1be624c847c8deb 0x1362382c1cd0525 0x3a45b64711981a) (w 0x31bc7298c35194a 0x1d6680a85908e33 0x1d7603588111755 0xe9c28385350a91))) (q (q (w 0x133229ac3430aba 0x20ea3cac02702ce 0x1e54351807900ea 0x2ca40bc84990dba) (w 0xe743ae8bab1356 0x1ac00f826f06e6 0x154647475d8016 0x22bc0138cd48f2b)) (q (w 0x12bc03a86a305be 0x1e5424c88110946 0x17bc5b547958012 0x158427d47b9880a) (w 0x7d409c44fb8332 0x355c0d78af28273 0x5dc6f947c7921a 0x259c4bc41778596))))) (q (q (q (q (w 0x112c6d742cb823e 0x42620981088faf 0x7e2209c01d1309 0x7e6190831d0442) (w 0x3a6a084c4190211 0x3e523ecc0270cbe 0x136a3edc0030112 0x1c7c34a47e19462)) (q (w 0xe6e2fb839a8fe3 0x135a2fbc5510dcd 0x1b523f9c4d91d02 0x32b236ac0f501e6) (w 0x38ac039812d0266 0x2bec31482dc9023 0x206620284911942 0x2dc2ef8cff0129))) (q (q (w 0x10146f2481b8bca 0x176440886d50262 0x2dc2ef80951002 0x5b400746d58bca) (w 0x208607980f5086e 0x20b66e68dcb1219 0x140240dc5651035 0xd3c5e185190b12)) (q (w 0x8c5c845018aca 0x20be28c81ab1832 0x3e82428c95d067d 0x186242bc40509ca) (w 0xff42e084430506 0x2dc2b38cfe8507 0xff62ef80950bca 0x32846c280c30cdd)))) (q (q (q (w 0x2dc2e8840509ca 0xb0c2ef80950bca 0xff61fe881b1002 0x20041618ba110ad) (w 0x177c04a85e5016e 0x10240798a8a8b83 0x3b7404680870302 0x3cc09881809037)) (q (w 0x1014408827901ea 0x9c4589814c9023 0x1b544088bce829b 0x2dc2ef80950b82) (w 0x3cc27648578bca 0x13b62028cad025a 0x1702022c56b0089 0x254161885709da))) (q (q (w 0x215e2f280b70bbe 0x1702428c34f10a1 0x21762f280b71ba6 0x2f3c19f82e5087d) (w 0x226c045883e85cb 0x2b6c2fe443f82b2 0x19be2f7866e90bf 0x7562b481d50a55)) (q (w 0x8ec6978ea51a79 0xcb2430c243046a 0xac430815712b2 0x269c3a982c70226) (w 0xb1e39e86d50e7a 0x218671a882b1fc5 0x9c43086d50e79 0x44c4d38ea3058e)))))) (q (q (q (q (q (w 0x3d403e42c78ea6 0x1a1a03ec15b02b2 0x1bfc0a8801d1a56 0x1faa03ec92500fa) (w 0x4ac34347eb8346 0x22c04286868257 0x21b60618f2e90c3 0x2ec413a827d0651)) (q (w 0x1e74130865690eb 0x21b64368874910f 0x1f43c8800b15e9 0x1cec3918557013a) (w 0x2be41fa407d8f66 0x1edc61082f310eb 0x1ecc436807d0cba 0x1edc482879c80fb))) (q (q (w 0x2bda44bc65d04c2 0x1f461088a91d2e 0x3a5c4ef407d90da 0x25404e85bc90db) (w 0xa740bb82989133 0x5de195832d05c6 0x1acc5958099040d 0x2d1c468824d0f66)) (q (w 0x1bac17182fd0442 0x407c54f8329065a 0x1c8c01f873b109a 0x26624c807d0ea2) (w 0x21345a382ad070d 0x115c3db897313fe 0x112404c86d11af2 0xe7426684cf0932)))) (q (q (q (w 0x266130803f098a 0x6f40578da91dc9 0x1a1a0dec253065a 0x37640f9802f1972) (w 0x2df443481bd168e 0x3b6c3d9871f04a6 0xe7404c83c50792 0x212c78440998016)) (q (w 0x118c70341bd9b06 0x13646a384d719ee 0x7ce1ce84a3037a 0xfcc070824d02ed) (w 0xbf41cb8791168e 0x18b40898215046e 0x213440b84d714da 0x128c0738a5314aa))) (q (q (w 0x27404a87a30eea 0xe7400587510e76 0x2643ce81f30da2 0x2d8a03ec72300fa) (w 0x225c44c40999242 0x221a0bbc7af0016 0x2c04e87af0aba 0x5dc3d989a9012a)) (q (w 0x1f6391807d0f06 0x10a20bbc5bd0f5d 0x406480641f38016 0x9c0058176840f) (w 0x25404e872300fa 0x5de130842880fb 0x3c84194887f2039 0x2a84103438780fa))))) (q (q (q (q (w 0x8b2103c07d194a 0x8b628f819f047e 0x104c28685890f65 0x139c2878f0f0aa2) (w 0x352c01180250f5e 0x2240ac439780fa 0x226097807d0a1e 0x2242148bad004d)) (q (w 0x2c03e81d9025e 0x76645480268113 0x104e04484810d0d 0x1a1c06081d903e5) (w 0x1d920f9c089193a 0x1cec78287b7096e 0x1ecc6b0822d0bd2 0x15bc0f98f0f0aa2))) (q (q (w 0x363417181d90826 0x2243438c9d0182 0x139c01f807d013a 0x153c1cb40898f5e) (w 0x90c34e40898112 0xbcc43f832b11aa 0x2c214807d004e 0x374c3d440898112)) (q (w 0x8e45a341d980fa 0x143c2a887b3045a 0x1f42b684e70f5e 0x104e048807c83e7) (w 0x3c3a214c3dd0f15 0x16442d3850f05a2 0xf74168c07d0ad2 0x401c32644818a1e)))) (q (q (q (w 0x3c3c22583e50f22 0x104c027821b0f6e 0x112403e8569073a 0xb441e284cf0a1e) (w 0x18da168c4810f3a 0xf644db8b710b9a 0x1206441873a8827 0x2d1c2c384130a1d)) (q (w 0x104e03e823f0472 0x172c3db8db30e75 0x1f42b4809d0c6e 0x2dc44bf8f0e896f) (w 0x2d1c1218765096e 0x12de03e823f0472 0x12dc2a284811e1d 0x90c3b288e70826))) (q (q (w 0x37cc17182d10442 0x50c161807d013a 0x1f4121832a8287 0x50e0a187df004e) (w 0xb460c581b51aa1 0x38d20a1c00b0285 0x25400587af0aa2 0x104e01381430f66)) (q (w 0x8d45a382fd11a9 0x29b4209807d0476 0x8ec11a8b4705fa 0xe1c368448180fa) (w 0x2d040a187b319ea 0x18c42e587b7062e 0x8ec11a8b4705fa 0x1e7437c807d0826))))))) (q (q (q (q (q (q (w 0xc5c5a081430f66 0x104c240807d0826 0x1edc1578808870f 0x13142248d790896) (w 0x5de00581768827 0x1264795867b0d0d 0x1d943c8841314be 0x8c43d982430a02)) (q (w 0x3c3c2a8809103e6 0x1f427387af0a1e 0x2bc43b2423182ee 0x15443d982430e76) (w 0x98401f807d0f5e 0x986368822102ee 0x71411886eb040e 0x143a118c03f070e))) (q (q (w 0x5dc03e80891286 0x104c1be8862870f 0x25434388030f22 0x1ecc78781f309ce) (w 0xe5c06e87af0aa2 0x8c4089850f1116 0x153c03e83870ea2 0x3a413041f382ee)) (q (w 0x1f4287888b03e6 0x1d44118811302ee 0x44c41541f3870e 0xd240e2803f0286) (w 0x4ac445414380fa 0x4ae03e808911de 0x1ecc09581430ea1 0x1ebc787855107ca)))) (q (q (q (w 0x7cc0bb854f00fa 0x762095c1770a1e 0x35b20a1c79109e2 0x2954570417788c2) (w 0x1f4052847483b3 0x15b4109815b02b2 0x1eda0f9c07d0346 0x1f42b682a51776)) (q (w 0x228410388e68427 0xa6418e80e10da2 0x64c0f9821b10c2 0x15b401f809d012a) (w 0xc5c013814300fa 0x2446d4403f8426 0x15b401f821d10c2 0x3cba01fc73b00fa))) (q (q (w 0x21840f381df0112 0x15b410e8219196e 0x1f401f87650656 0xa6406e88c88113) (w 0xa7404481930346 0x1f404e8095065a 0xfe01f87650e76 0x8ec11a8dbb168d)) (q (w 0xa74044c07d007e 0x113c055892a83e7 0x1b443db857d01c2 0x7cc044901f055a) (w 0x8ec11a873b168e 0x1e7404e80950486 0x50c03e856d0256 0x10a201fc03f09ce))))) (q (q (q (q (w 0x154428787b30122 0x1e7404e80950cae 0x2c03e856d0256 0xfe01f80270f5e) (w 0x3532044c09d1149 0x8ec11a8b4705fa 0x1f427480890eca 0x18d43d940898016)) (q (w 0x2d1c68e8aa50f6e 0x1ea404e887f05e6 0xcb4434832b007e 0x2d4044800b00fa) (w 0x1f604e800b012a 0x1364095884b0f39 0x295c095879d00fa 0xfc787812b0f3a))) (q (q (w 0x1f62518492807f 0x117c42589f71d99 0x191c05d40898d8a 0x1b3c23086d30baa) (w 0x1564044800b0af6 0x20c4230845f0d96 0x20c451986cd0d8a 0x22622c86c50866)) (q (w 0x374c35d83150d79 0x10dc7158066812b 0x196c2b284250266 0x1af204ec4610be2) (w 0x2ae23086d30bb2 0x118403384051901 0x2ac32b406788be 0x25404486cd0ab6)))) (q (q (q (w 0x1b3a04ac09d1e02 0x1b4c04a865d160a 0x2ee204ac5f108c2 0x1a2c36380671582) (w 0x212c418801f1e02 0x1b342ad865708be 0x1b3c32e85d50112 0x25436584610da6)) (q (w 0x66420640679bc2 0x117c4258ac28113 0x124033c067012b 0x2ae21b86fe813b) (w 0x2eca05aca25007d 0x15402980bb944a 0x2ac097800902b2 0x4e42e788cc8157))) (q (q (w 0x50e716884a8257 0x1aec43285430d99 0x1d404380850d8a 0x1b0404e871d00de) (w 0x55a0f9c0ab0d7e 0x84e0f98207886e 0x15da10cca611dfd 0x10dc0ad42318ba2)) (q (w 0x32435c426183e6 0x231c1188f9b0886 0x10dc10c821304c2 0x19c05586bf03e6) (w 0x276360809d0d9e 0x27fc78683711d81 0x135a055c2f310ea 0x3752033c4a300ce)))))) (q (q (q (q (q (w 0x7ce1328e1d1d1a 0x84e08d811902f9 0x39545a78d010d71 0x8c64bb8a968433) (w 0x3d6418b882908b9 0x38740fe8dd484c3 0x309435c41fd84ca 0x3d6411882cb04c2)) (q (w 0xc5c22e811f02ae 0xc5c7ac845d0432 0x8c625788128433 0x1b3a130ccab007d) (w 0x197c33186d30c16 0x12e025823086e3 0x24f44bc811f0d72 0x8c610c86c10596))) (q (q (w 0x1c7c5a7893d0d71 0x8c636482311c36 0x38fc36785570d75 0x374c147438796fa) (w 0x180c15f8b11045a 0x3b02116c56d09ce 0x90c11d82351d6a 0x3b021cbc2f3106e)) (q (w 0xcac121823b1a86 0x74c18243e585e6 0x1cc21cbc39707ca 0x1b221f2c7390cc6) (w 0x31d40ae437186e2 0x146e18eb9007a 0x183c0eb818b1a2a 0x63c66182b50c22)))) (q (q (q (w 0x2af417981e5064e 0x203c0f58b330842 0xf60998397060a 0xf4179813305b5) (w 0xf41798684807b 0xbcc69941d78c16 0xfd45ef41e58c16 0xf417981e50b96)) (q (w 0x17a428541d783ae 0x1aac77d877a83cb 0x7ae37e871b0f2e 0xb6e36780e10e71) (w 0xca40eb8d1b146d 0x19f419441d785e6 0xf6179803d03ae 0x182c75686631975))) (q (q (w 0x28720ebc7dd125e 0x128c61b8271018e 0x198c3ec43f5803e 0x25604a8048881b) (w 0x26a402484a30429 0x1eb42068799042b 0x2f7c25181388827 0xf414885eb08c2)) (q (w 0x118458b442585e6 0x22cc2f48b87032a 0x6ec3578e0500e2 0xbf46f6824d035e) (w 0x172419687930652 0x15cc7e189050efe 0x6be013840d0f32 0x1d340d78f0d1a15))))) (q (q (q (q (w 0x3f0c01381c5084a 0x10343cc84130ae6 0x7ec0eb8026835f 0x73410a826883af) (w 0x21c41a641af835e 0xfcc23087e30726 0xb3452a84d719ee 0x2414166cbb50946)) (q (w 0x9c0d7860b069b 0x6dc2938ec0835f 0xca41958fd304da 0x9c0d782f31842) (w 0x1c418441af838a 0x3b02136c39d0d62 0xca41958cdb036e 0xc260138b5f05e6))) (q (q (w 0xa44195898317bd 0x75c18488d305e6 0x6be0e28027035e 0x75e39c865d0e79) (w 0x9a184cb29007d 0x1454458437186e2 0x103620687988827 0x3f1c13e8329004d)) (q (w 0x9c12782490c16 0x10a61108ffc884b 0x92464a8a6d0849 0x202a212c027049e) (w 0x19f222ecfb51412 0x9c1948a370a4e 0x17ac23080aa88bf 0x9f422e845f007a)))) (q (q (q (w 0x3bda055c0270652 0xa445ef8c830012 0x9ca13ec9830d3a 0x234c4c1827d0522) (w 0x2ae21281fb0156 0x24d213ec3391be9 0x18f431c833f1a72 0x104e20988ec884b)) (q (w 0x2ac22ec32b004d 0x190431e82088157 0x136425a803888bf 0x3a1223ac0271a92) (w 0x6c1ab448185e6 0x1204013401b8386 0x197c3a940ab8156 0x16ec6e541c38e8e))) (q (q (w 0x32c2df805d09ca 0xbcc1808b1304e6 0x9ce13f802711a6 0x38e213fce39007d) (w 0x18f44dd43578c72 0x173431844818c82 0x15147e3833f05fa 0x12de013860b0a8e)) (q (w 0x163c50981ed1f8d 0x1406013860b0c66 0x8946b884e70afd 0x12dc7e3851d068e) (w 0x182c32485010a8e 0x23b2280c567004e 0x18f4280850f9376 0x182c46c81af0c82)))))))) (q (q (q (q (q (q (q (w 0x15de10a83a9004e 0x143a2bdca131f8d 0x23640d786410c7a 0x182c5a4857a8a1f) (w 0x31c22bdc4b7004e 0x23b40cc857700de 0x18ec2c886490a2a 0x159c30588d90c7a)) (q (w 0x9c12782150752 0x18f431d88ac8aef 0xfc2e2862c8afb 0x160c47689c50afa) (w 0x9c30585150a3e 0x278c1fb8fea8afb 0x33fc2c1c54b016e 0x189c0e18dff007e))) (q (q (w 0x1034055863b05e6 0x159c013860b11b2 0x14fc10a83710752 0x17146ff803e8b0f) (w 0x161c4ef86310386 0x62c05581fb11da 0x15f42c6853f1892 0xf4c305833f0cbe)) (q (w 0x159c206857707b2 0x9c12782150752 0x1bbc0d081848b0f 0x10bc1a082270166) (w 0x2dc4f180e10167 0x161c57285f1007e 0x103432f857d166e 0x31241b8856711b2)))) (q (q (q (w 0x9c305833f049e 0xea42bb83d907a6 0x2cc4b5442f842a 0x49c19340b389e2) (w 0x278c07080b2824f 0x139c59b8bc312d6 0x13c428f8ae5007e 0xdc4305856711b2)) (q (w 0x2ce013824f1892 0x18e413281db024d 0x160a093c027049e 0x49c01f8cff0b8a) (w 0x182c1b888d90c76 0xbcc4ef4127804e 0x23b409381c303b7 0xf6419f842f0166))) (q (q (w 0x93c624857707a6 0x2ac0d781fb0316 0x182c10a83a90ace 0x171c01f40b3804e) (w 0x14fc2a38dff1f8e 0x182c75284d50c66 0x70c20688ed004e 0x2ac0598ea501c6)) (q (w 0x9c305821503f6 0x18cc1ec84b6824f 0x182c75281270a02 0x2cc10a83a9004e) (w 0x37fc28088ec824f 0x14fc25b803f07b2 0x7c47e38a13044a 0x9c305840d166e))))) (q (q (q (q (w 0x197c05982150752 0xaac7e34127824e 0x9c305832911be 0xf4e17e8fc683e3) (w 0x9c30581f111be 0x9c18083d283e3 0x38c09381c287a7 0x2ac0fd80b307a6)) (q (w 0x2ce013860b042a 0x282c26f84891215 0xeec2f8833f11da 0x10340d7865b094e) (w 0x16541d480b30ace 0x182c10a88d904ca 0x2b1c1d440e3804e 0x182c10a80e30b2a))) (q (q (w 0x6942864127804e 0xcfc483851d068e 0x49c25389d3136e 0x7ec2ca84e701c6) (w 0x85405983a90ace 0x171c7f78c3e81c7 0x278c41c80e11f8e 0x2b9467f8b37016e)) (q (w 0x159c46c80ab0c76 0xdc41d480270c16 0x277a093c21503e2 0xfc07181c301f6) (w 0x2ac0fd81f1024e 0x9c305821507a6 0xd1c2bf859081c7 0x129c4f689b70a3a)))) (q (q (q (w 0x33fc01e40fb8ace 0x18942c74127804e 0x159c4cc85b1136e 0x14fc1ec8424834b) (w 0x6942728b4905ce 0x159c1278a75081a 0x105474441a5804e 0x18941938c3f037e)) (q (w 0x93c2b3860b0c56 0x105461f42e7804e 0xb9c2c789b70842 0x159c67f81a50bda) (w 0x696013824f0c16 0x236453d8b490825 0x23b2173c0270c16 0x277c0e18dff01f6))) (q (q (w 0x1034173853f0c56 0x9c0c5860b0ace 0x38c0d284e7007e 0x2ac10a83a90166) (w 0x23b2059c1fb035e 0x20c4d240e39302 0x6fc2c9808381b2 0x18cc3178421064e)) (q (w 0x66412786410c7a 0x182c46c8b4911da 0x18f404140fb804e 0x20e46c81990c82) (w 0x20c2c985290a61 0x139412780ab1332 0x6bc0598b4911da 0x69632c80270c16)))))) (q (q (q (q (q (w 0x19b2173c35711b1 0x93c173803f034a 0x3ec17981c305c6 0x9c30581af0166) (w 0x16c4313832a81f7 0x3ec12780ab0cb2 0x3ee27884e5004e 0x93c305875911b1)) (q (w 0x278c18841a5804e 0x353c2e28c4b0b6a 0x2dc1a181a50106 0x6bc31d80fb19fe) (w 0xe74013860b0156 0x20e27884e50166 0x182c0418b2911d9 0x38e40e14083804e))) (q (q (w 0x236431c82e305e6 0xfc22e80270c16 0x9c0d7824f0106 0x35344f684b68107) (w 0x3ee013860b07a6 0x240c377819308bd 0x165424084e711da 0x3ec1af88d903f6)) (q (w 0x20c013860b035e 0x2b941d288ec834b 0x69401f8e2d016e 0x182c05983c501f6) (w 0xcaa0d2c083004e 0x3ec1b381a50b02 0x9c305808307a6 0x9c305850e81f7)))) (q (q (q (w 0x14744988590834b 0x3ec0d786410c7a 0x15ea07dc1a50aca 0x9c2ca89ed1d2e) (w 0x70e0d280fb0106 0x182c1e989991bed 0xfc2f68d39004e 0x18e40d280fb0386)) (q (w 0x103405581af0c7a 0x94c4d240fb8106 0x696013807108ba 0x6940e1c1af0851) (w 0x182c059808307a6 0x34947e342e7804e 0x182c1e98e970c5e 0xb02188c595004e))) (q (q (w 0x2fa47e38ebb03e2 0x14fc1738311007e 0x20c1e981a501f6 0x85405980270c16) (w 0x2ce572803e8107 0x3ee3a786630e8d 0x69637486630dc5 0xfa0e1c1c308b9)) (q (w 0x361401f41f19306 0xb061fb84dd0b36 0xb5e46282d71c09 0xb9e6ea8265007e) (w 0xc466de86631c2d 0x3ec18882b305cd 0x2ac0d7863907ca 0xc0417982e30106))))) (q (q (q (q (w 0xb9e01381c305fa 0x64c110801b0329 0x190431e8209040a 0x2e1c16b846108e2) (w 0x9c05581af0566 0x6e32c82e71612 0x3a7c61688c504fd 0x6bc31c801b18ca)) (q (w 0xc0417982e30156 0x6e01381c305fa 0x30b46f680891c49 0x8ac7ee408998ca) (w 0x18f410482051f02 0x311404181af0c82 0x22415986170c52 0x20c0fd801b0ae2))) (q (q (w 0xbf418082f30cb2 0x6e17380270386 0xbcc04482b3133d 0x9c0e182fd0602) (w 0x184c59040898036 0x212c5b08a030b2e 0x6c04485230a42 0x9c04181fb05ce)) (q (w 0x234c08988548037 0x9a4104cdf30113 0x70c17182f30036 0x20c0d780270c72) (w 0x78c0388fc08037 0x28fc469859707a2 0x295442684d709b2 0x20c469801b004e)))) (q (q (q (w 0x70e04188d30946 0x9c0f1c4c9131d 0x9c159832885cf 0x18a407343478386) (w 0x2ac0dd861705ae 0x70c01382b30cb2 0x9c1598347065a 0xe1401f42d78386)) (q (w 0x31946168dcb118a 0x56408989a31d82 0x6bc013863905ae 0x6c03780830156) (w 0x3c3401342d78386 0x93418842d785ae 0xc421a3c027048e 0x9c76383471a3a))) (q (q (w 0x2bbc489874e868f 0x13943d388c5007e 0x1ac403887810ad6 0x15ac149879686af) (w 0x1eec35580710ef6 0x6c0d781fb0cc6 0x9c4d1834707ca 0xd7e04181c305ae)) (q (w 0x2ac193829d06ad 0xd7c1a383e50036 0x70c16b80271346 0x38e407d43278106) (w 0xc9c17182f306af 0xfc1f281af0c72 0x15ac05584e5118a 0xd1c35880710f02))))))) (q (q (q (q (q (q (w 0x70c16b80271346 0x20541af80830036 0x1c43c0856b1fba 0x268c1a3835f0d62) (w 0x18f400d81c305ae 0x20c0d780270c82 0x1e5c33187a68037 0x17a44e781e48387)) (q (w 0x17a400d865a85af 0x8840d782930386 0x149c12c43278106 0x9c1a3c329036e) (w 0xc9e0fd8083064e 0xab41498bbb1c49 0xc9c123824d0652 0x6c0d780270442))) (q (q (w 0x2fac01f432788ba 0xc641a3845c86bf 0x7ec013832707ca 0x3c9c39643278106) (w 0xc6434f822b120a 0xf9439b87390e4e 0x9c19382f30106 0x135c2308e06868f)) (q (w 0x2ed467b8beb0946 0xd9e00d8083120a 0x23142df8fcd1d9d 0xfc1b38356870b) (w 0x2ac0d78639070a 0xbf418082e30106 0xd1c013832705e6 0x3ec1c2827e86af)))) (q (q (q (w 0x20c05581af0c72 0xbcc17e830105c6 0x3ee1a38027064e 0x3ee07d831906ad) (w 0x82213fc385007d 0x49c13481af0c72 0x82604180fb0036 0xb8c149822108b9)) (q (w 0x6bc2f68fcb0412 0x196c07d808303ae 0xb3a00dc01b007e 0x9940d786390112) (w 0x2ac0c581db04d2 0x75c00d802703f6 0x96a055c08301f6 0x9c19482e70512))) (q (q (w 0x9c195869d11a6 0xc0417e898e835f 0x16540d741db804e 0x3ec05581db0036) (w 0x93c624401b8106 0x2ae15683108107 0x2aa05fc0bf007d 0x19c2055c0270566)) (q (w 0x1e0207dc5eb179e 0x15a40c841af84da 0x6c07588d30486 0x22d20c8c0270c82) (w 0x3fa41fb891b12ee 0x85c0708e1f19f6 0x374c48980b713c6 0x27b428e859107b2))))) (q (q (q (q (w 0x3a1c2b4824311b2 0x151c7e385fb06e2 0x6c07580270322 0xa2431888d30c82) (w 0x6442a38fc71186 0x190400d80eb004e 0x388410b420991a6 0x96e320801b01d6)) (q (w 0x96c0938981007d 0x8244768513038a 0x90c206863d0c72 0x6c0758569004e) (w 0x6442a3853f0c82 0x8b4071420991a6 0x337409381c5007e 0x8240c68aa50982))) (q (q (w 0x230c20681910a7e 0x18f431c88d30ad2 0x9c320801b01d6 0x8d411d81e281c7) (w 0x6c075845d0486 0x38c53680270c82 0x6c43f80ea81c7 0xc42093c0270c82)) (q (w 0x3ac6e881270522 0x38c30586410036 0x18445364127804e 0x38c09383291472) (w 0x169401f40e3804e 0x9c6248370824f 0x294c2518f4e8323 0x33cc26f859f0b72)))) (q (q (q (w 0x18ec31c865b0bd2 0x76c5f5803f1bda 0x3ac121823b0622 0xbf418086410036) (w 0xfc132802701c6 0x90c11d81db17d6 0x38c320801b01d6 0x39c31641e3804e)) (q (w 0x2ed46eb84e91096 0x78c32c856d034e 0x8ec19181db0622 0x190400d80eb0486) (w 0x9c07182fd0602 0x18444398892834f 0x128c19684d709b2 0xcb20f1c027034e))) (q (q (w 0x76a104c027034e 0x190400d80eb167a 0x9c07182fd0602 0x29546558ae083b7) (w 0xbcc4058cf10c52 0x3ac2b78d9109ca 0x9c07186410036 0x3140648156845b)) (q (w 0x354c1d68475045a 0xc0c1808209154a 0x76c62480e305e6 0x6c07581a703c6) (w 0x762104c0270c82 0x11d43148fb50cde 0x15bc2d785b71942 0x2a946a983ad0cb2)))))) (q (q (q (q (q (w 0x38c17983030602 0x6c0758d9109ca 0x82419680270c82 0x9c0f181db1892) (w 0x22448841d9834e 0x190400d80eb154a 0x9c07182f305c6 0xfc0d381e303b6)) (q (w 0x69c013832d03b2 0xf4c55289b88113 0x22446980e305e6 0x9c320801b01d6) (w 0xe140c1803e83b3 0x22430582730602 0x9c07182fd03b2 0x19a4348840e83b7))) (q (q (w 0x18ec31c81730336 0x70c26f82650bea 0x6c07584e70076 0xe1401f840d0c82) (w 0xbf413983010622 0x6940ed8115022e 0x38c18181d90c16 0x18ec14d8089004e)) (q (w 0xe1401f864104ca 0xc440c880e104e6 0xc0404481d90c16 0x69c01380e305fa) (w 0x1dcc331876c822b 0x45413d8e0c822f 0x45c1398385007e 0x182c188819101c2)))) (q (q (q (w 0xbf4180808903b2 0x167c0d3802701c6 0x137c132863b0c72 0x3ac273803b0386) (w 0xfc20686410036 0x9cc1808311070a 0xbf40ec80890c16 0x61208ac02701c6)) (q (w 0x9e4249840706f6 0x2dc07d8d090956 0xec0ed8113022a 0xc44139838509ce) (w 0x2240ec860b0156 0xc04320801b01d6 0x22601380e305fa 0x9c30582c51ac1))) (q (q (w 0x2ae320801b01d6 0x8ec0558d1d03ad 0x6c0758089185a 0x38c17e83010c82) (w 0x15b473b4089804e 0xc047dd8c648157 0x190400d80eb05fa 0x9c07182f30112)) (q (w 0x3ec5ca826881f7 0xbcc0448c650476 0x3ac071830105fa 0x6e01386410036) (w 0xed2013cd91007d 0x366469640898036 0x6c32b40e38e5a 0x19643dc809a81f7))))) (q (q (q (q (w 0x246c06589548137 0x7c402800a822b 0x2c1a08bc009000a 0x86436041739636) (w 0x66e0b686b88323 0x1a82050c01b0141 0x1d0c6328071049a 0x1a6a0d2c2f30602)) (q (w 0x3a620d3c329036e 0x1d0c03886a11c8e 0xb0c0d281a7034a 0x3e040388a50834b) (w 0x70e13b8780834f 0x195a0ebc18f0349 0x285403881d7041e 0x38c18a82470492))) (q (q (w 0x195a0ebc01b031e 0x6c18a8a151d3a 0x38c12481d7034a 0x177c0f841d7831e) (w 0x38c0f681d70daa 0x35a0ebc249031e 0x1bec36240d78036 0x11a40e186a70ef6)) (q (w 0x93c126844908c2 0x39840e041c3970e 0x70c6f882ad0b86 0x3ec443b85e5016e) (w 0xd2a0e1c1d70e5a 0x14e40e082530a36 0x7020ecc1c300e2 0x76436a869f04a6)))) (q (q (q (w 0x38920ecc1c300e2 0x9346e581a509da 0x6ec0db8e04834b 0x1b5403881d718b6) (w 0x6940ec80e30386 0x38c2f285e3016e 0x12e20d2c1d703b2 0x5dc1e2873102c6)) (q (w 0x18641b5894b0892 0x21ec14683f1009a 0x56c19486bd0182 0x1b6439c8159169e) (w 0x1a7c62a8253104a 0x38c038818d055a 0x24042ef80b70e5a 0x17440d2803f1fc2))) (q (q (w 0x6c176404d80de 0x636202803e82ef 0xfa0d2c5ef007d 0x16cc01f41bb8bce) (w 0x75e2da803e8387 0x139a0ecc805007d 0x6c19041db8b2a 0x82600d831a83c7)) (q (w 0x133a107c59504e9 0x6c7d142198036 0x96e2df803e845b 0x17fa134c5c5007d) (w 0x6c300426d8036 0x9d6200803e84e7 0xfa13bc40b007d 0x16b401f427b8812))))))))) (q (q (q (q (q (q (q (q (w 0xace2d5803e8527 0x131a162c01b0999 0x17b401f42e78036 0xc462d4803e85db) (w 0xc72137c26f007d 0x6c41a431b8036 0xc86438803e863b 0xfa191c01b15e9)) (q (w 0x2afc01f4327875a 0xd2e2ca89f2868f 0x38d21abcb8b007d 0x2b7401f43678036) (w 0xdc6429803e86d7 0xfa1bdcba1007d 0x6c06f438597ea 0xea65c9803e81bf))) (q (q (w 0x2bc21d6ccad007d 0x16544e143b58036 0xf4e2ca8cae87a3 0x1c321eccbed007d) (w 0x231401f43e58036 0x65e00d81968803 0xfa202caab007d 0x1654491440995f6)) (q (w 0x1036691803e8817 0xfa207ccff007d 0x381401f441396ee 0x1086650803e882b) (w 0xfa212cddf007d 0x38b401f44299c5e 0x1176715803e885f 0xfa22fcd69007d)))) (q (q (q (w 0x398c01f436386c6 0x11d600d853a88e3 0xc7a240c01b0fa5 0x6c777431f8036) (w 0x12de00d8a8e8913 0x3a5a25cc5951cad 0x17cc01f44c18b2a 0x13262ca8f1c898f)) (q (w 0xeea014c01b0051 0x13ac01f43bb8b2a 0x8de2ca8236899b 0x3f82267cf57007d) (w 0x3df401f44d58b2a 0x13ae766803e89cf 0xfa276cf8d007d 0x3f4401f44f18c0a))) (q (q (w 0x6562ca81948a03 0xfa02ec05d007d 0x233401f450d8a96 0x144e73d803e8a1f) (w 0x3992068c0d1007d 0x6c187451d8036 0x147e00d8bd8861f 0xfa291c5950c05)) (q (w 0x6c419436986d2 0x14a600d88ea8a4f 0x274a072c0e5007d 0x16545d945318b2a) (w 0x39e2ca80e68a73 0xfa005c5950015 0x1654182407380e6 0x14462ca8510860b))))) (q (q (q (q (w 0xfa0fac1f5007d 0x89401f453b9d9e 0x105e20b803e844b 0x22022a5c5950a99) (w 0x187c01f454d8036 0x15ee40d803e8aef 0xfa2bec01b2021 0x6c1cd42e585ca)) (q (w 0x4e609c803e8737 0xfa141c283007d 0x6c2de4285850a 0x6e00d81f88aff) (w 0xfa0fccf71007d 0x206401f45819022 0x161e3dc803e8b07 0xfa0a1c143007d))) (q (q (w 0x1654436412b8256 0x7060e0803e8b13 0x5ca01fc09b007d 0x291c351409b8b2a) (w 0x163e2ed80fa82e7 0x240028bcf0c99 0x20408c82de8b2b 0x1bca2cdc15b02ae)) (q (w 0xc3453c459f8122 0x2eb22d2c0fb061b 0x2c07d45a792ae 0x16ae34980fa8b53) (w 0x3ea2d3c1330b4d 0x156c07d45ad8bbe 0x3d8421185a7061a 0x63448d45a79a22)))) (q (q (q (w 0x34442d387028b5f 0x374c33c45a7924a 0x34442d385e3124a 0x169c492887a8b4f) (w 0x2c2d745a79a22 0x34442d389251ec2 0x169e099889b0266 0x22d22d8ccd701f5)) (q (w 0x16c1a445b38236 0x16e0488a271ec2 0x16d63a1855b0e99 0x8840528a051169) (w 0x177c186856d03c6 0x387452440a58326 0x2940ad8aa101de 0x2960c980850b4e))) (q (q (w 0x15b4052872f043d 0x135407d40a5810a 0x169c18b85b08b6f 0xc5c2d381cf00ee) (w 0x1b3c2aa88b501de 0x1b1445a80ef0546 0x3bc18b80a50546 0x24fc35f45b1916a)) (q (w 0x177c18680dd01de 0x142c15181931912 0x15b42f88085014a 0x16c2285c5a7062e) (w 0x64c10f851900ae 0x142c132851b0536 0x73c35c86bf010a 0x3741a2856d0546)))))) (q (q (q (q (q (w 0x1fdc18b80ef01e6 0x20fa02bc5df0b4e 0xd1402b80a51c1a 0x169c18b80f301ba) (w 0x29632380fa80af 0xd16329855d01d5 0x1d343a588b10e4d 0x16c624c822c8a17)) (q (w 0x1cb22ddcb4f1e05 0x23e407d45bd916e 0x170e6d1866a8b7f 0x16c22e2c3530b6d) (w 0x171e51487310892 0x1af43948acd0d3d 0x171c0b1816902ce 0x171e36c8a290e62))) (q (q (w 0x8622e4c22d0e61 0x2cbc59945cd8796 0x83c59845cf85e6 0x176e5e78bdd1ed6) (w 0x1a439688451d05 0xe4c1c68739091e 0x6840ca43938a8a 0x3a0c07d419586aa)) (q (w 0xe4c316860d032a 0x1ca42ed82f7185a 0x2bfc107887b0b9e 0x3ac1a984491ed6) (w 0x2c5ee84610e62 0x171c0cacbcf0bd6 0x1cc40b185fd0b4e 0x1b6423486bd08c2)))) (q (q (q (w 0xe4e1a985a88343 0x171e26a848f8bfa 0x165c34f41a18342 0xeec39c45cf82be) (w 0x176e2a584d500d2 0x15143e38e830021 0x176c0ed87270a96 0xf5c39c45e781d6)) (q (w 0x5a42ed85eb0bce 0x1c9c36c82e906a6 0x179e2fe80eb0342 0x179c39884610bb5) (w 0x176e2fe80eb0342 0x3a0a2f3c3530021 0x152c39385e71ba6 0x173c18d45e78342))) (q (q (w 0x12d42318067039e 0x176c2f3873108c2 0x1b6417483170bfa 0xc6a25ac1a10e4e) (w 0x1f5439881cf02d2 0xc5c2fe8831179e 0x68439386d905d2 0x135406b44b5896a)) (q (w 0x1c9c1a984610b9f 0x17f42e245db8342 0x35a2e2c1a10a96 0x179e0d0872706a6) (w 0x112402f80450b79 0x1cc40b181db1d06 0x17ac22d86d90bb6 0x182c39c85e70b8a))))) (q (q (q (q (w 0x11625a87290b8a 0x11435e84690b9d 0x1161a981a10e4e 0x11405b85dd091d) (w 0x686239869e808b 0x17f4247c35301f5 0xe5458e44b5903a 0x4f46364395867e)) (q (w 0xcf422c841f12ee 0x13640ac8157072a 0x4f608f84a514aa 0x107e0058045096a) (w 0x15b411e807f0439 0x384c36c423d833e 0x16f625786d8896b 0x128c39845c582c6))) (q (q (w 0x171635e85c50b9f 0xcb419482fd1b31 0x173a2edcec718e6 0x17142ed869f02ce) (w 0x5940d087308b9f 0x173c39441a182d2 0x16f62de85c50342 0x55405480631b45)) (q (w 0x2a6c0a3887a8b8b 0x56404f807500f2 0x27c6d28a9a813f 0x18c40db80fc813f) (w 0x5046d182a9020e 0x17140318a9b0276 0x27c2ed80af0152 0x1d403c85c2813f)))) (q (q (q (w 0x524616409f813e 0xbc01a8a9b024a 0x1ca204fc5bd013e 0x27c36c81a10bb6) (w 0xa840228326813f 0x58c39880470702 0x27c35e85bd0db2 0xcac4d98d98815f)) (q (w 0x3e6207ec303153e 0x5bc3988125827a 0x1af42de80fd0e52 0x193a04fc0af013e) (w 0x33f430882890206 0x2be18184d70c62 0x3f635e884d18e5 0x3f40b680af0e61))) (q (q (w 0x2a7c04f869f0b7a 0x135c2828630815f 0x3f2081c30314aa 0x2bc081873102da) (w 0x27c34f85bd153e 0x11b43f189aa815f 0x1cc435e84d91f32 0x2bc394817102d6)) (q (w 0x2be04f869f0b7a 0x1c3c07185430e6d 0x30b41968f210442 0xf4426872718e6) (w 0x224426b84631d5e 0x1af439887290fe6 0x1b640af816702ca 0x16f404f869f015e))))))) (q (q (q (q (q (q (w 0x1d403c887a813f 0x38e08f8d9a815f 0xbaa052c39d0149 0xff475840fd8aca) (w 0x4ee47f80fa8207 0x40c5bd89ed13e1 0x177c204825b1002 0x103209ec5e5016e)) (q (w 0x51e2a381f5197a 0x27c44f6842f050d 0x347c0a388010206 0x177c2f280b7027a) (w 0x1d6c444801a827b 0x18bc093865a8037 0x151c68f8b8503da 0xc3400d412793da))) (q (q (w 0x2c943a9401b8a4e 0x6c3d88345032e 0x39bc0f681ef05be 0x63c12582490472) (w 0x126409e85470316 0x3baa00dc4a3095e 0x51e3c286b51dce 0x51c1f690150b25)) (q (w 0x1e7c39287ab0f0a 0x15942b48567016e 0x164a0a3c547170a 0x1c428a86ab07da) (w 0x27143cb853509e2 0x6863ad87990ef6 0x405c1e28ef909f1 0x153c24c813d0686)))) (q (q (q (w 0x2e142b4835b0332 0x8b20dbc9ed0a8e 0x1d7a0f7c44b1b8a 0x7bc0db86e514be) (w 0x237c1ad81a10896 0x159c2b48565028e 0x6c5c286590a9e 0x12bc24c8547016e)) (q (w 0x108200dc9ed0946 0x30c2c986290d36 0xd8c217840904c2 0x6c0d2818d145a) (w 0x62c0c789ed024e 0x1e1a00dc4ab0a8e 0x1242093c65905da 0x16920a3c421099e))) (q (q (w 0x63409e80b7002e 0x153c68f814709c6 0x27c45f883010f0e 0x6c31981ed024e) (w 0x164a00dc3090a8e 0x7b45b28525172e 0x7d412d840d0956 0x6e2a3801b0376)) (q (w 0x4f400d84c10b49 0x13a093c01b0016 0x8e43e2835b0ac6 0x49c2a78b850b16) (w 0x13042a389ed0a4a 0x183402741278036 0x153c78b858d073a 0x19d40f6807701f6))))) (q (q (q (q (w 0x49c31989f117e2 0x1304186813d0a8e 0x8543a341278036 0x1b6c23c831b02d2) (w 0xb243d2413d8e7e 0x37546f489a70ec2 0xd6c005813d04ca 0xb8c260830d191a)) (q (w 0x49c205830705ee 0x7f410441478036 0xc341ad89a7054a 0x68600582651baa) (w 0x102c17181ed03e5 0xb1a0dbc01b024e 0x37540d081b7054a 0xbdc17184c11222))) (q (q (w 0x99400581270816 0x30bc6b041a18036 0x6843b08de906b6 0x79c17184c104ca) (w 0x151c0a385650b1a 0x6c093840b03da 0xb8c260830d027a 0x49c205830705ee)) (q (w 0x594007401b8036 0x1b6c0b48746824f 0x1c143cb413d8e7e 0x59628a8272828f) (w 0x68601583970e95 0x1b944a48aa10cf1 0x1d7c4d4879702d2 0x5bc34186ca836f)))) (q (q (q (w 0xc5c0db89a90f2e 0x7be2a28eb2836f 0x7ce00083c50a3d 0xf142c886091ac1) (w 0x7bc44987970432 0x3c5c1a281b70a9e 0x1e942ad804f0892 0x1d7c151873483df)) (q (w 0x194c0f183b10c16 0x7bc1108f17036e 0xd141d8860b0ebe 0x26dc58041b78f4a) (w 0x1b2c2378bd308d2 0x3c5c2a7804f036e 0x6de3d2855b0762 0x4420f7c2fd16f9))) (q (q (w 0x20ea017c607005e 0x4466808e55169e 0x1aa20fac0f31935 0x25443ad41fd82de) (w 0x128c0fec19103fa 0x15f436b4209895e 0x7bc71f8ecb0497 0x364770428785fa)) (q (w 0xa1c76280390fce 0xf436d802b0c42 0xce40b1809f0bbe 0x24f434a42878676) (w 0x3b1c38f8287169e 0x58c10484af0946 0x2843cd428793da 0xe41ed83ed0ef6)))))) (q (q (q (q (q (w 0x38fc125879a8553 0xaa470b82fd03de 0xac25389ed0956 0x177c01e87470992) (w 0xa1c1048ec7013e 0x20f20f7c4af0946 0x92e5a7871f127a 0x7be251828703de)) (q (w 0xa1e6f0838701f5 0x347401c90230da5 0xa1c17e8ec5049a 0xf477e84a70956) (w 0x7bc3648231019e 0x27c2ef84991d8e 0xe610484af0946 0x1aac364815f0dc5))) (q (q (w 0x128c01c81ef9c36 0x1544e34039895e 0x32e4288815702b2 0xa1e2a687988413) (w 0x262465282a98e36 0x1d1c26485df0412 0x82604f8039007a 0xca42f585230cf9)) (q (w 0x1d1c67482f316d6 0xb1e0778157104a 0xac415582870cfd 0x34da143c6210bbe) (w 0xc0417e8e17027e 0xb1c1438329065a 0x8240778157090e 0x36b2104c09f0072)))) (q (q (q (w 0x3862143cc5b02ce 0x4fc08380e90262 0x21c37e82e6827f 0x55c0ac80e91c32) (w 0x93c4718449027e 0xbf414389630372 0x1264194832d0602 0x4fe16f82090072)) (q (w 0x1a820dcc00b0b59 0x1aba127c6db02ce 0xbae37382c782ce 0x6c43f88f90371) (w 0xac41558895050e 0xb7c04f8209027e 0x14e209fc4a30072 0x6e609783d30ca2))) (q (q (w 0x4cc53c8fd90a71 0x1d7c3ae83a28413 0x161c3b080b70a6a 0x15cc051806f0412) (w 0x1a8c1e68ccb0e26 0x82639488af00f2 0x29e42c388790af9 0x16b466587130412)) (q (w 0x158c53c87290412 0x8264578ccb0e26 0x82610487951075 0x117217bc09f0b61) (w 0xeb413084cf0186 0x2ee413c40c3834a 0x63441884a11582 0x26c4061430784c2))))) (q (q (q (q (w 0xc1c2e44363831a 0x4dc1ec84050892 0x126406181a5013e 0x101422482f6860f) (w 0x160a17bc4a30e62 0x9bc17b887b084a 0xc1c0d280c304c2 0xd5427242f786c6)) (q (w 0xbdc0c681a5088e 0x124402c838b01ea 0x1722183c18d09d6 0x1264224809f1452) (w 0x140c2724307860e 0xbdc1838371081e 0x14b4620887a85ef 0x13545e780b6860f))) (q (q (w 0x17f41a980fb0bba 0x187424743538016 0x1c3c00580b70bba 0xd8c2f58b0886c7) (w 0xdc642f83931d06 0xe241c68ae911e9 0xdc439689ab013e 0x11422483931d06)) (q (w 0x217c1a9841f0e62 0xde463f830686e3 0xf3c1e2872d0d3e 0xeec39c8219116e) (w 0x1cc404f844906e2 0x11425e8339083e 0x22da183c36306a6 0x27c0ca4371813e)))) (q (q (q (w 0x11425e830706c6 0x11241b8864706a6 0x268439c841f0e62 0x114183833d05f2) (w 0x6562e383530672 0x340443d42f98dc2 0x65402282f91542 0x368c54d815c85f3)) (q (w 0x8645508ca5183e 0x27c22482f908f6 0xce420f8731008a 0x6540fd8353067a) (w 0x22c682883c832b 0x155439c42f9810a 0xcf609783d2860f 0x20ea1a9cf351075))) (q (q (w 0xd8e007883d02e2 0x20b2019c033020d 0x8e44048ad30512 0x5d42c24107847e) (w 0xa2601e835a8473 0xc342d5437180be 0xe1c1478c96870f 0x32c08a8ddd0416)) (q (w 0x244099891b0136 0x2dc2ee833d0ada 0x24ec0ed800b007a 0x26e14483710352) (w 0x3ea08ac56d08a5 0x1954075420b8aa2 0xa260968cec81d7 0x21ea147c55901f5)))))))) (q (q (q (q (q (q (w 0x21c00e806f0a0e 0x1444176433d83c2 0xcf471285191612 0xb846328703039a) (w 0x61c0c481850302 0x7843908c9d02fa 0x1214062801d010e 0x7862258d80810f)) (q (w 0x214209cc1bb0271 0x10ec390848d109e 0x15ac21c84350cc2 0x20fc26f89e8867b) (w 0x1d1a1b8c7030cf2 0x130a1c3c7991bf6 0x1794218438b8b82 0x23424581588727))) (q (q (w 0xdc21d1c0c501ee 0x3d8443d8e830e02 0x122c005833d1f4a 0xfdc0c683fb06fa) (w 0xcf61d180f5018a 0x5f44aa8197107d 0x32747b08703068a 0x3b41be887b0bca)) (q (w 0xcf407780b7018a 0xdc63fe8daa867b 0xcf4249808702b1 0x7c61b8270810f) (w 0x15ac1b880a506fb 0xcf406283c30a9e 0x21c099848702a2 0x2dc1c9887a814b)))) (q (q (q (w 0x2941a08439004a 0xfdc06e80870262 0x21f464b4087818a 0x69c10240a58ad2) (w 0x4ea062c7090406 0xff40158f250486 0x3b6209dc7470e62 0xaa20a8c2e30226)) (q (w 0x325a0d3c73107fa 0xaa6434832d1aa6 0x69c0fd88690cfd 0x1d1c0d385691aa6) (w 0x4ec196813b1e4a 0x1cc442e80fa8277 0x4ec3cd85511e4a 0xe5c3a3802b0f32))) (q (q (w 0x112424c8138834f 0xdc6411803c867b 0xd1464543938aca 0x72419a83310fba) (w 0x27a401343978e82 0xe8e1fe8333066a 0x43657380870219 0x16e2cf80f300b5)) (q (w 0xe8e3a081c90745 0x14f40e28d59074d 0xe4c1d18396875b 0xcbc0e483ac8727) (w 0xe8e2ad83350662 0xcd4198832f0759 0x2c01343ad8ab6 0xeb62b283ad0787))))) (q (q (q (q (w 0x14fc7488ae90eed 0xe8440683c5012e 0x1d54198832f074e 0x13fa04bc55b0726) (w 0x25c0e4801f0d16 0xeb411082450d4a 0xa945768298812f 0xf1429f8ae90eee)) (q (w 0xe84406806f0402 0xcc4197853d074e 0x156c1868755066a 0x23ec1c9809706b6) (w 0xc2204bc7690aca 0x104a04bc0970016 0x432100c0970016 0xeb6500835b979e))) (q (q (w 0x17642f287770ed6 0xc3404b80fb079f 0x35841a282010726 0x6c04d43d385da) (w 0xf660fd83d31ba6 0x15942f880fd105d 0x1ddc225876c81fb 0x10ac2248ad3103e)) (q (w 0x203429f80fd0ed6 0xf641a2859d0b72 0xcd419783d303b6 0x25c1e782010666) (w 0x328c0d18cfa81fb 0x2442b280dd1116 0x150404b80fd072e 0x1b0a100c097079e)))) (q (q (q (w 0x3bc1ee8f59076a 0x167c58a8221048a 0x17c41a7835100b6 0x3f41cb82010ed6) (w 0x16e04b83930eaa 0x90c7908c4f0149 0x16e02d8770812f 0x29619a832f09f5)) (q (w 0x1c5207ec76f0bc6 0x11ac1d142018f9e 0xcce2b487710486 0x4cc32d82931235) (w 0x2c34584ff11de 0xc3414781c9003e 0x1dbc2f1839d0666 0xa3e2b4877100b6))) (q (q (w 0x6c047819d000d 0x2c34581d909fe 0x1da43ed8569003e 0x178c07d805b051e) (w 0x16c3b787710ab2 0x3ea0cec28f0c8e 0xa3c323819d0392 0x1dbc3b885590bc6)) (q (w 0x1dc42ac820100b6 0xcbc02d876f0bc6 0x1f243bb405b866a 0x6ec0e4c76f033b) (w 0x80619a832f05da 0x6ec3b782c90eed 0x2c12e865b05da 0x3ec147c755003e)))))) (q (q (q (q (q (w 0x16c3b983150aae 0x178c059876e85db 0xc5414785ad05da 0x1c5402d87730aae) (w 0x4cc5e283a6851f 0x1dcc2ab8331065e 0x1dbc2b5876900b6 0x2961478715014a)) (q (w 0xe843b683c51769 0x155c198832f0f82 0x1dbc3bb856b0ed2 0xa3c05285e30bb2) (w 0x29602d87730e2a 0xe04147ca2909b1 0x1c43b683c50d4a 0xcbc1d387c10742))) (q (q (w 0x16c3b985570662 0x1da42b580fc85db 0x72207ec03d05da 0xcbc01e8c1306e2) (w 0x3f402d8773066a 0x1dcc100865a81fb 0x3f438a41c980b6 0xe5c3b840a5814a)) (q (w 0x1dc0ce40a5814a 0x2942b781c881fb 0x1dcc2a985a8833b 0x6741ce864700b6) (w 0x1de4785419d8ede 0x154c1b341c9814a 0x3f402d87730ede 0x1dbc19a832f0e82)))) (q (q (q (w 0x29207ec05b0ee6 0x1a9207ec0fd0b4e 0xcbc1d083cd0392 0x1dcc3b785530662) (w 0x3f40ce876900b6 0x67600580b281fb 0x3f605283c301f9 0x7260158d0d0e81)) (q (w 0x1dcc07e820b0ee1 0x1daa02dc1c900b6 0x178c2f2876f1ba6 0xc7202dc0a500b6) (w 0x8fc10e40a585d2 0x43422c87e481fb 0x1caa0e4c56b069e 0x67c07e405b80b6))) (q (q (w 0xfdc22040fd8ada 0x80627a85a30682 0x27ba105c2e3063d 0x83a11fc33f07f6) (w 0x115c11642ed986e 0xc760f3898c862b 0x836263820d0829 0x27ba18fc5971061)) (q (w 0x31c1aa817f00b2 0x63422e8a71088e 0x111a02cc1a5003e 0x31e0d28355031a) (w 0x1f2c18b88011251 0x2a9463d417f83f6 0x90c00d8869065a 0x1954686802b0e4e))))) (q (q (w 0xcbe2d38654862f 0x128c529823709ad 0x8ee11d8c7a846f 0x35ec194832d05fa) (w 0xcbc52786550663 0x217c11a823a865f 0x347443f8c7a846b 0xcbc01e823510be)) (w 0x477 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362820694),(3,98967590600839),(5,1007731),(6,98967590600851),(7,657604719695413264),(8,4501537039220809932859),(11,11946385495),(13,16174653495),(15,1458299),(19,15503581298),(20,909811793634459680),(21,516155),(22,113812339810368),(23,65289115477105685801607303),(25,6789163011584847675527),(28,121506236358689),(29,1121523315976298665),(30,14362878139),(31,591800326289641298431027765362),(32,71937543406702542388838534),(33,1099003118413635752),(34,119307481538614),(35,132506252443793),(36,16175079640),(37,869281050081222795),(38,7600927850411183169551),(39,136905372663886),(43,571996610391542078202509271095),(44,1040449721489907826),(45,67),(46,136904365981810),(47,16510673071),(48,1116950988214444119),(51,123709487775768),(52,549504033309073455),(53,105565599522880),(54,1035930172098207758),(57,1040456322921971826),(59,16711630971),(61,1040428282691068039),(62,15101149338),(65,132504104542361),(67,14161666199),(68,1117010363520237630),(74,16175079639),(75,1085473624813707417),(76,16712081633),(77,8523359635189950996526),(78,1013428126544494616),(79,442401),(80,549504033309188158),(81,1080969473349263407),(82,292766414593589277),(85,8523233528353272463529),(87,80274080784438),(89,15973802098),(90,118211057238130),(91,1753174),(92,136904835915997),(93,7933009781635583000722),(95,136903291977842),(97,124259243868274),(98,69520835334951980304293930),(99,1040449721490006130),(103,14362001441),(104,9187564047071383462002),(107,64878904459323),(108,132505379938449),(111,63229301415995),(113,1843357),(114,118211392954482),(115,134705275699315),(117,1425454),(125,67078129041470),(126,1085494515534733454),(127,65591900248762061748813964),(129,1117025211222253623),(131,75264709154589449511116975),(132,959382729375531144),(134,127008090284239),(135,972877035583225992),(136,968379483538202688),(138,9076838540037728886919),(139,12550561915),(144,534852967607865303783185719431),(146,15100780696),(147,44131105699797613446176797),(149,9187586561224384118898),(156,136903963377778),(157,1085490668452135008),(158,8265006138415385100321),(159,995381289220464673),(161,1013431426623348850),(163,569520121865208955464736702511),(164,990891434361176217),(165,460557220482111602338044436512),(166,66497783073830679860101260),(168,6973567384881843363887),(178,1049405241550372920),(185,1116998270368292880),(186,1121528813870317737),(187,549505682375163959),(188,8855365002463449587776),(189,91819019944070),(190,94018043199622),(191,9150666050922531528751),(192,124804368777350),(193,851243555451494426),(194,92918531571846),(195,95117554827398),(196,99515601338502),(198,14430134386),(200,1008911879848075288),(202,14563565622),(203,64878568890427),(205,45944568216195854193926161),(206,15973802107),(208,1035934028912181311),(210,16577650802),(211,123158255755360),(212,16577323062),(213,8523413693780991524998),(215,594280739692317511422292131887),(217,1085491220020134095),(219,136904633606246),(220,842267698117304435),(221,16712130674),(222,16175079577),(224,131954348826738),(225,1108019662846050418),(227,136905305268403),(228,1040455223410811022),(229,864774697177841687),(231,136352327991353),(232,36876296263881447094837259),(234,614091105863399060789456642216),(235,1099002567986659442),(236,842271545871089778),(237,1859699),(238,95669055742090),(239,102266125508746),(240,7342349141769009684502),(241,292768064398032928),(242,9187550532977523703974),(244,4169428084752130891790),(245,594280740356679555341418758231),(247,1008892088639684641),(248,1121528261228503154),(249,7896147818130899730457),(250,1008924524165546080),(251,80274080710762),(252,123709085573234),(254,1008911880117485601),(256,294039691064741085631331072236610227290162),(259,118207835881496),(260,7084391977708732424256),(261,851216066922536992),(262,75263897376227174674268274),(263,98968060182643),(265,94018781536390),(266,1974497),(267,8781717634463827353766),(268,53332220182560),(273,1085494517279621265),(274,120959232548978),(275,13691846803),(278,53332488683552),(279,1071962825931726990),(280,1008924524231794712),(282,869296994744934463),(283,15101255795),(284,616568497394401282243652223128),(285,136902151143487),(286,127005338443921),(287,118211191849160),(293,123159731904608),(295,6862891436133170233377),(296,10268844138),(298,4243043903368260198426),(299,16107036751),(301,16712114290),(303,6789163013234316427402),(304,124259243802738),(305,950312853528043545),(308,16443416690),(309,837749804771623035),(310,545000433883217976),(311,102816350888050),(312,102266662445202),(313,545000433077911608),(314,14295916658),(315,14161174642),(316,14094540954),(317,118211661160562),(318,16174915772),(319,9187347842403432497266),(320,1116995522328051832),(321,75264709041990662532579442),(322,9076766475293241294962),(323,54408008319310177917214753),(324,102264984354874),(327,123709622509776),(328,136905305325749),(329,135803847467122),(335,995357646566055968),(336,123709823811729),(340,8781519476080223051948),(345,134704335839346),(347,120960105152595),(350,8265006138415116664865),(352,1121494170394583091),(354,53332488618016),(355,648576626967453725),(356,4464575972337149952047),(357,1286279),(358,136905305628878),(359,549471593488007194),(360,8781699620065317871785),(361,102265051373596),(363,75264413966151874183045294),(365,1080947480969535511),(367,1008911880117420065),(370,616568497025389828030118559858),(371,53332488683600),(373,702640713821331489),(374,120958292738163),(375,869298093518168209),(376,869297543829495962),(379,14429339702),(380,8265006132367400755233),(386,102815948423283),(387,131948845064246),(388,16175128690),(389,69518842969512725629780047),(390,12885418039),(391,9150233614644433772576),(392,135806129168498),(393,1099010814995218638),(394,544988887400054809),(395,16174817343),(396,16711950481),(397,292768064666533920),(398,103915929821352),(399,1013430877001801873),(400,136905037152370),(401,549499633517707319),(403,131956496572530),(407,14429986879),(408,869296995013353535),(411,14942313105852063088706),(414,136896848830553),(418,11677851755),(419,1121520016703463538),(420,113811266068650),(421,1117022464725647475),(422,16712073441),(425,58034195383254618657792033),(427,124259244089458),(428,65289927305010855409819782),(429,1121523315238363340),(431,16712056946),(433,67706930105748257946779681),(434,123709487816849),(436,1085498914386649202),(437,15839436914),(439,36574175471421786570547247),(443,18279035125073978580615125630349525058),(445,136903762042994),(446,120958762500219),(448,15101264017),(449,4501501008774590865485),(450,1121528812528009330),(451,8264979067332349779982),(453,126456320417847),(455,111611974123661),(458,66498742439654141279289496),(460,4058639516323945988113),(461,2474753587291223978450729214271520),(466,463918595744325646),(468,120956816351346),(469,75264635367604908268863694),(470,1121528813870309583),(471,4464404833902378016800),(472,16108011631),(473,74962293218737005958660296),(474,292764215570333721),(477,136355616759923),(483,544988886527975456),(488,7121285479051029528691),(490,16711950551),(491,508942496047685664),(496,132506251927705),(498,63229100089406),(499,1085497817089851598),(500,75264524642103368145567896),(503,14362271850),(504,1121531562716274869),(506,15101018235),(508,963154227155478182242072313940),(512,136904365719666),(513,9076843046387410395305),(514,118761685311602),(516,134155586953330),(519,15973671026),(521,15503843442),(522,136904768422002),(523,9187496483181502464114),(525,8892402627797499715784),(526,14765670539),(528,9076816013242089488498),(529,927821796849270862),(530,118208976740466),(532,128107534303346),(534,531473140380483606),(535,118211527385202),(536,531472590289027094),(537,123709286916303),(539,118207634554904),(542,1112498519569260690),(543,837765748294303802),(558,118207835979890),(559,9076897065390193139826),(563,132506252443860),(568,136903963148402),(569,15100747921),(570,517972786858672175),(574,508960090381090833),(576,74962256181087482048905248),(577,113809990819886),(580,544992736429408312),(586,463919145969770518),(600,1117024661869035577),(601,131953878491194),(602,5755821035899322810416),(603,549505682375499838),(604,136354877857907),(607,510089329938044392780948045871),(609,126456320417850),(613,39881018525341956125309573114901495870),(614,8302003222002040750194),(615,1108009763550158962),(616,62265288029301453409869856),(617,1116998268892332096),(618,16643973235),(624,13282155690358707970088),(626,1884387),(627,120960574931058),(628,15906513073),(629,120960709116018),(630,8523368657785053610098),(631,6161892629037869097010),(640,6899865994574192230514),(645,8486340006665983049775),(646,9150684056530854494322),(647,136904768684146),(649,1121515067424546930),(652,1040455773166624934),(654,292766415130460189),(655,436896997979717657),(659,544988887400505376),(660,46547997923662166885662742),(661,8892380108696830992554),(663,105563519238208),(664,117661637386355),(665,9150666051479267893455),(668,842266599142604915),(669,1121495274805854322),(676,3800470679781707800623),(677,102262836715574),(678,549504032906371119),(698,2474746159650508610282520186388512),(699,1121531561642369138),(700,463919145969901590),(701,69823841881953629843873906),(702,549504033309048879),(703,549504032906395695),(704,1040456322922422386),(706,75264709114048804916887704),(707,118207097659506),(708,72844901921773405892624499),(711,549502383840616510),(714,9187518998432672481427),(717,8265073695707928616993),(719,1040449725315539094),(720,74962514570647145138323636),(723,14429937839),(724,64878904459326),(726,549502383840280631),(727,968387179918213234),(728,121502545149984),(729,96217804750987),(730,113262180819002),(731,1116959785515597886),(733,8265109705263225643104),(735,1080959576268783678),(736,126451823632439),(742,436897547668422673),(763,85769491177500),(766,516150),(771,869296444452053127),(773,16712081601),(778,4501550554418610970686),(794,549505682576826430),(799,4169256924873861890073),(807,1116998822540845208),(818,14765465781),(819,16712056955),(820,14351864145614343323654),(825,116010960453811),(827,14315123807345938333762),(828,1035908187906162790),(832,136902151200949),(833,13892788359),(836,1080944184179867760),(837,12550840443),(839,1008919573678522415),(841,16107815023),(842,702641815480746012),(843,7932942210597533524001),(859,1035930176594927674),(867,118211661430963),(874,16643973175),(880,14429839495),(890,126451555524662),(891,1695883),(894,1080987069696835665),(895,1532054),(896,842270998531358858),(897,80273610948714),(899,544971292731129894),(900,126457662529583),(901,436896997308817433),(904,123709018407069),(907,1843387),(908,132502896451729),(911,1187979),(930,9150593984536695742522),(964,15436013655),(965,1071980420332642446),(990,1035886192102858791),(991,1085495067505197165),(992,508960089509019718),(993,131956832059503),(994,14832836817),(995,75264709154592199297220782),(997,131956831797359),(998,4464580493531110973495),(999,35667370426252419142180911),(1000,4464643538427195088921),(1003,544988887064903712),(1008,9076811512942943191185),(1009,119311240405195),(1011,116562259992721),(1012,113809789468807),(1013,1071983716652630151),(1014,1108003719524958361),(1015,4464621008333423632416),(1016,702641815950508060),(1018,86321931640974),(1020,136354878636151),(1021,616568497505045712391198146712),(1023,16644751479),(1024,16644882551),(1027,1108003719860527254),(1028,1121528813870317752),(1035,15101296794),(1040,7932780074412939157537),(1041,15973802199),(1042,14429659278),(1043,14429667481),(1044,13892821137),(1045,13892968602),(1046,75264709154589447095156904),(1047,609138438938087859467255660712),(1048,123709622509772),(1053,864771402066083904),(1054,1008886590141939808),(1055,837749804301860922),(1056,118211392782471),(1057,15101264079),(1059,15101190297),(1060,123709890855112),(1062,14765531309),(1067,119304998051895),(1068,1040449725651321031),(1069,68010047157495888950247560),(1071,12483674175),(1075,9076766473647597731975),(1076,12953493680),(1077,74962256122560483270262928),(1079,134156526518481),(1084,117660630048832),(1085,80273610948662),(1087,12953444525),(1090,1117015867252219958),(1093,113811198787734),(1094,13892821131),(1095,13893066891),(1097,136904298930380),(1098,12416393279),(1101,11745312907),(1103,10537345171),(1104,12550611091),(1109,12550586510),(1114,96217603424395),(1115,508960090113040416),(1118,136352327721024),(1119,136354475204704),(1120,16510476463),(1125,15101214874),(1127,113262248444051),(1131,4464621025927757422624),(1133,123708951339183),(1134,132504104575133),(1135,16174817453),(1140,927847088032440384),(1144,9113727496545490886798),(1148,16107552879),(1150,123152752181295),(1151,123156980162656),(1154,16711950543),(1155,127007553347719),(1160,517946946456313882),(1162,132505044304011),(1163,14429937817),(1165,115462546604170),(1167,11476877451),(1170,14429937811),(1171,13825335350),(1179,8855364955184449650720),(1182,1761427),(1186,33249407921889691792883726),(1187,4464643554371925901368),(1188,13892968595),(1190,932351237483012235),(1191,106115355795602),(1194,12550815914),(1199,1117028512710705267),(1200,16040878255),(1201,828755250638954631),(1202,55616786497414924738887814),(1206,1116998267818156087),(1210,135797337145398),(1211,117657945956491),(1212,1286286),(1214,113259899117592),(1219,508960090112655377),(1220,123155705282656),(1221,4464503913093844484121),(1224,11208343687),(1226,9113529338161618075786),(1227,1466515),(1236,16175079631),(1237,1654941),(1240,14765670587),(1243,132505379938511),(1244,132504104665263),(1247,120960038035644),(1248,13892763783),(1250,1035951066040360999),(1253,463901001410535438),(1259,1071952928111419431),(1262,130855844044935),(1265,1117015867252736089),(1270,1810632),(1271,14094516424),(1274,702645114417717281),(1278,10537255051),(1279,1121531561642565801),(1285,1085485721589465289),(1288,436896998114123801),(1290,131955220668463),(1291,1071960626908471438),(1293,932341341543014542),(1295,36574359938868021761269782),(1296,9113529338161618182286),(1300,123709890961623),(1302,9076793497994342793366),(1305,1040449725382910157),(1307,1116998823077904536),(1309,10335953035),(1310,1117016417008984216),(1317,869297544030929050),(1320,1035941169227751463),(1321,1843408),(1322,15101296841),(1325,16643973226),(1326,977398780709625990),(1330,12550643862),(1336,1108003719927636118),(1337,120960373604556),(1344,16711999663),(1352,1071971074416623761),(1353,13892763793),(1354,963853893275631759),(1359,12953518237),(1360,11745337483),(1361,13892796561),(1364,13624361099),(1367,515044718053547159299254501514),(1371,1008923974476578905),(1377,132506252443863),(1378,71939572733228474483179691),(1380,14765695123),(1381,113811198754963),(1382,106115422691473),(1385,1121530463808970968),(1387,115462278439051),(1392,614090803336724210853124178064),(1397,1121528813870391501),(1401,9187564043226314031272),(1404,136902151209141),(1412,16510673103),(1414,12952510513),(1418,114363102445743),(1426,12617998506),(1434,15101198541),(1435,16510755023),(1441,4501537040870077489214),(1445,1261591),(1447,14429593735),(1451,134156526518476),(1453,1116975727226069046),(1454,7600923328665922953231),(1459,941318849084194848),(1460,12953550897),(1463,1108004270019068057),(1464,14832697501),(1468,12953452701),(1470,132504104698001),(1471,132504104444049),(1473,8781519470032237764750),(1475,1121523315305357481),(1484,9076838533990616080519),(1490,869293696008708231),(1491,1040450275608019079),(1494,106115422830746),(1501,16712057063),(1502,132504104665233),(1503,127008090284167),(1505,1044962122311327951),(1511,136903762043084),(1513,136903761952921),(1514,136902151110809),(1523,75264413966151874183364782),(1528,16376365229),(1532,9187564042676491460815),(1537,1121523315305160857),(1538,136905641001160),(1540,6309281904905026920462),(1544,534854176828936418478844510361),(1545,16712057047),(1546,14094516411),(1552,106115422896298),(1558,98967590600758),(1560,990869992609202230),(1563,14765433011),(1564,10268860558),(1565,14765670547),(1566,8781487944834846146698),(1568,14765605011),(1569,102814740168758),(1572,106114684625049),(1573,106114214731921),(1575,106115020071065),(1577,1112516116586635318),(1580,135803042070695),(1581,810742502202146832),(1586,837768498281513018),(1589,644076875631173686),(1591,11745280145),(1593,869296444452053046),(1597,837768498281513023),(1598,486447590205251631),(1603,1540283),(1611,8781460923787441963176),(1612,11745280135),(1614,98416425255046),(1615,69520872417653441661354118),(1617,8781487944834846253198),(1618,11745304711),(1625,6161743979463571816470),(1626,8781438389294415822982),(1628,1253523),(1640,7084391982655930638369),(1644,8486466157489234174016),(1652,1008891537675518010),(1653,7600747692134249873486),(1655,6862891440531216744481),(1660,8781686108716679946410),(1664,14429692051),(1665,102266125508763),(1668,118209245298823),(1669,1121502422503882858),(1679,16175194339),(1684,53199082445646305497776263),(1687,1116991675178483832),(1689,134156526256300),(1690,16107643061),(1691,6789199049178161004692),(1695,98416626581638),(1700,123709286916241),(1704,8781487945385206186150),(1707,1121528814205984944),(1711,1085491220020134100),(1712,16510754991),(1714,136905037152437),(1717,869295894763380881),(1720,1085495067505451184),(1722,9150548933144977547322),(1725,106115221545133),(1726,1433739),(1733,35667112144808293027143702),(1739,1080977166776803382),(1742,123709488234700),(1743,13825335343),(1746,10268844167),(1747,508960090381475872),(1748,1687699),(1749,15436791927),(1752,508942495779250208),(1755,131951798304880),(1756,1121530463137374361),(1763,707150363447312490),(1766,98967590600871),(1769,15503909039),(1773,75264635327080758764904620),(1777,74960263297668294092652576),(1779,810742502202212376),(1780,481918149437308975),(1781,34760565381070958293868591),(1782,98967590600810),(1784,927840490828922958),(1788,15435948079),(1789,481917598943272974),(1792,12483256435),(1793,355820107844632593),(1798,517946396499173398),(1799,136905372475561),(1802,102258205646891),(1803,1008905284121591904),(1804,47153494062834282639663137),(1805,702645114417979425),(1806,517946396499173414),(1810,1035926881885814886),(1812,8744670988740275822634),(1816,299617156619161784526542594073),(1821,1008911879848673313),(1831,113812004118673),(1833,11745312913),(1834,10537279627),(1836,12953542813),(1837,1085498367650832557),(1840,1121530463808970936),(1843,1286159),(1849,1286294),(1857,15436013683),(1869,106110926061674),(1873,136351925100664),(1877,12483256374),(1878,1080966172666880043),(1879,12953493657),(1886,136355548946544),(1887,7600761203479598972961),(1891,12953428113),(1893,8855139800492855271457),(1897,131953878589552),(1898,126456320450662),(1900,4501487472134567878682),(1903,8855504605810728960144),(1914,4169446089253156413457),(1926,15101075629),(1928,126456320352314),(1929,8855446057364291846193),(1930,8855473062466562695215),(1931,15436726383),(1932,74961665921321318558793817),(1935,1080966173405634672),(1936,106114617516185),(1940,1008911879848984609),(1944,1532061),(1947,1080966725309087856),(1952,14094147738),(1953,126456723005504),(1955,6899865994574729134214),(1958,13825335399),(1967,7637789812264853913735),(1968,932341339932147846),(1973,120960708993171),(1981,14832787606),(1988,62871669594184056575180936),(1989,44131105699797613446176793),(1993,752164363649351735),(1997,1108004270018519175),(1998,8265069192107898028065),(1999,1008885488482263073),(2002,118209513709706),(2003,113262583472192),(2004,1035941176878686272),(2006,4169428061659701846030),(2007,657605269786771562),(2009,15436013674),(2011,131956831346800),(2014,1085494517279613073),(2027,118210050629785),(2033,136353267253359),(2045,75264413790486196592697516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568376 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c6bd8895057d 0x125405581a08667 0x312435f8d7501c2 0x8d411d833318f6) (w 0xf4393885f016e 0xc5c69a802b065e 0xcbc01e885f0662 0xac18685fc8057)) (q (w 0x3c5c055c0fb0057 0x8d63eb87848343 0x1d8a11dc02b052d 0xf1417342978482) (w 0xac78f80fa85cf 0xc5e2ef8738861b 0x1e3c2d782790b29 0x9dc39c8ebd0bca))) (q (q (w 0x3edc0968009062e 0x4b4079845c862f 0x96c69f81c2865f 0x4b413b8009000a) (w 0x126429341c38376 0x1e3c13b812d0922 0x70c197879b0f6a 0x128c765879a8387)) (q (w 0x4b42488cb91e82 0x232c0e1432f84ee 0x70e13b812d065e 0x2b2a13bc02b0b7d) (w 0x9dc0028009193a 0x9de0e183170016 0x7ec17081d30135 0xcbe4cb81c3025a)))) (q (q (q (w 0x2419782770e01 0xc5c2df4277825a 0x30f2197c1c30016 0xf943d343319966) (w 0xcbe015832e8667 0x222c04880dd0661 0x15bc09683170012 0x70c3a78265065e)) (q (w 0xec405540098056 0x260048738865f 0x243d682770665 0xcca004c02b0386) (w 0x76c00289490356 0xac00487ad0386 0x95c08b80fa8013 0xac0048781062e))) (q (q (w 0x3ec18b830c81f7 0xac19140fb8386 0x2434980fa8387 0x3ee0158e308013) (w 0x367213bc02b075d 0xac102430d966a 0x80e0158202840b 0xa620f1c02b03c5)) (q (w 0xac18d42998056 0xa560158294862f 0x2d0a14dc02b0535 0x16c19b431b8056) (w 0xcc602d86768647 0xdda199c05b0cd1 0xac4c5405b80b6 0xcde0158474866b))))) (q (q (q (q (w 0x18d21a7c02b096d 0xac2ba43518056 0xd9e015861486ab 0x5da1b8c02b0995) (w 0xac2be41778056 0xe4e015857e86ef 0x16da050c02b0141 0xac06243978056)) (q (w 0xe86015858e818b 0x2221d1c02b0b51 0xac4a240898056 0xae01585ac874f) (w 0x1a240c68aa915ad 0x2aa1d7c0091e6e 0x3d40ab43c38a9e 0xf3e12e823a879b))) (q (q (w 0xebc09980f508b9 0xf4e34980aa875f 0x15da142c1a50509 0x17a441643d98376) (w 0xbf617e8af887b7 0x1f421d0c5590741 0x17a408343e58bae 0xfb62f2829a820f)) (q (w 0x1f821fec5e90f8d 0x175450f440b8bd6 0x4ae0dd812a881b 0x3ea20fc5df0a99) (w 0x17ac2d040fb8baa 0xc2e3c4830a8857 0x2aa21ac2f30b11 0x177405544398ab6)))) (q (q (q (w 0x114e6fc80aa8877 0x1ce4398847d0d3d 0x3a0c0618daa88d7 0x11d603b80aa88df) (w 0x12420b2c1650b21 0xb8c18b4479831a 0x9b42cc823a88f7 0x8840f1426d854a)) (q (w 0x12166cf80aa88fb 0xa6a0e8c37503a1 0x5b4365437581ba 0x66c007448b8d5a) (w 0x16440df82be8337 0x90c2b4832d10d2 0x1fc04886a6837f 0x123e4c88f60891b))) (q (q (w 0x12343538949111a 0x23744348c5a892b 0x122c358819f0486 0x386c24a855f0aaa) (w 0x5b407c84c51e52 0x1ec10981588917 0x86c1ce88691f52 0x3e9a03dc07f0a9e)) (q (w 0x1e9a109c39d02de 0x67e0d8819f177a 0x67c64b88dd04ad 0x5bc2a7807b0426) (w 0x1ee2aa855f0916 0x1b9a0cfc245052d 0x156c2aa819f00f6 0x1ee245816f02c6)))))) (q (q (q (q (q (w 0x84e54980231ec1 0x1b7475f8949129a 0x9160b7816301f2 0x84e4a4888d0425) (w 0x29c0a9814116f9 0x68c00c80230f86 0x66109824100fe 0x21a40d88ffb057d)) (q (w 0x90400c8041065a 0x1d5a00cc07f0a9e 0x91400c8041805a 0x5bc07c848b00f6) (w 0x67c2aa80408033 0x153c03f821d0482 0x20ac08e8ca28083 0x5b42a7848d0d4e))) (q (q (w 0x5bc00c80411c36 0x156c357407b81f2 0x5b400c804100f6 0x20a43c0401982de) (w 0x3ac2ab856316fe 0xd140b186e70083 0xd1407c8e3b0032 0xd1435784c50032)) (q (w 0x1c0a00cc16d0032 0x223400c86cd113e 0x3d7a03dc2cb068a 0x56c7b0811d0046) (w 0x1ec04889491056 0x21a46f3407b911a 0x1b3c07e824311ba 0x157c2aa80eb0d96)))) (q (q (q (w 0x56a053c6c50ac6 0x3ac2b189fd19d6 0x25c34940f98fea 0x1a22053c0a701f2) (w 0x22c65c84230aaa 0x37c2042c097010a 0x285446e8c4f0106 0x25f404280eb0ac6)) (q (w 0x1ee00c807b014e 0xd142ad848d045d 0x1b7a042c54f0d5e 0x1b9c1a2855b0692) (w 0xcac0f3808502ce 0x20c15582870492 0x2452042c07b1c36 0x3bc70c80b703c2))) (q (q (w 0x259437680dd01d2 0x1b7c37286831cc2 0xa3414582c71c36 0x9242b18561050e) (w 0xcb419480eb068a 0x192c04180851372 0x1aba042c07b1c36 0x25e04286b10aa2)) (q (w 0x25c0b385f70dd1 0x3a03dc07b010a 0xb7c55082cb1972 0x3c074859a810b) (w 0x1a9c16f888d0d06 0x64404280eb0ac6 0x216262807b0032 0x23a204bce7305bd))))) (q (q (q (q (w 0x3a441d888d1542 0x2140b8809701da 0x131403d819105be 0x1fc65a407b8032) (w 0x153c211856301d6 0x1c1c4eb82ce810b 0x30c02a8180814f 0x25e41658e59092e)) (q (w 0x3e649e818d023e 0x3f65a7893d0fe1 0x50654f86650c9d 0xe8a0a9c45b0505) (w 0x3e607c816d8bbe 0x58c07e8019013e 0x56c4fe882081fb 0xb2c025819a833f))) (q (q (w 0x386c680819f023e 0x1346fd404b81fa 0x3f62ef80d6809b 0x12e262804b0461) (w 0x16ea0cdc0670d91 0x270441e419f9a02 0x786680888d03ea 0x1e6409d8ef50f35)) (q (w 0x3ac0cf86ab0e8e 0x47c0ab81f51542 0xbc402581e10ef6 0x55c0ac81f500a6) (w 0x20f20f0c04b023e 0xb0c4928ce91476 0x92c35541f5969e 0x66c0f086e302be)))) (q (q (q (w 0x28a418f41e18096 0x107c38142138702 0x604061821d8c42 0x2d3c04f893d0512) (w 0x158c07e80c28463 0x2040c0883f0846 0x8c40ab815901e6 0x55a07ecb4f013e)) (q (w 0x5f409989551f4a 0x3f45a789250463 0x57c36d40fd8e3e 0x1b5405542458d42) (w 0x1ac40af86e88493 0x10cc22c88428497 0x1b9a12bc1e1061a 0x91436f86991dea))) (q (q (w 0x95c025819b01fa 0x136c09f814284af 0x37a4357428389ae 0xc343f184eb04ca) (w 0x118443582e31452 0x95c0af828308b2 0x7840fd809f0ae6 0x12c0cd80fd048a)) (q (w 0x91404a824a848b 0x3f40f0804b0336 0x8c204ac1e1024a 0x2d207ec133079a) (w 0x3f4029805507a2 0x254492813302b2 0x1bb40af86b4812b 0x136c01c814281fb))))))) (q (q (q (q (q (q (w 0xa3c01cc1e109ae 0x1a4c0bb423183c2 0x8c41f185a707ea 0x118441880fd11b6) (w 0x66c04f81250072 0x25407581e10096 0x2aa01cc1e10426 0x50c26b404b942a)) (q (w 0x1a04ac46309b6 0xce07886070066 0xee4007827b088d 0x69407788250d06) (w 0x66e2c3809281fb 0x20f40b384bd0d29 0x3f422387ed04f6 0x209402886830772))) (q (q (w 0x69404a840f104e 0x30a0f0c03901de 0x7840cd813312c2 0xe4413882500a2) (w 0x2de4143419b881e 0x78679081a70422 0xcc3038a9f01b5 0x3eb43444033800a)) (q (w 0x3f427284cf0cf2 0xcc0498b370ad6 0x213411281e101d6 0xa1420780950336) (w 0x1bc077809f034a 0xe4413882500a2 0x272c58689108067 0x6ac6108679107e)))) (q (q (q (w 0x3ac0c0817d041e 0x31241588d36812b 0x252006c0bd001a 0x2094028806f0d06) (w 0x258a04ac8270226 0x24c3038007153e 0x144077800d012a 0x2134003c827104a)) (q (w 0x28b476f842a812b 0x237c25e84bb0656 0x121c09f818b0602 0x209c04f8095000e) (w 0xcc01c8eaf01de 0x386411b8988800f 0x21fc652800d1ce6 0x1440778033000e))) (q (q (w 0xe47578827104a 0x9c410e8260800f 0x3ac0068181107e 0x31bc5a78acd1d8e) (w 0x3bc04f8eaf000e 0xe4413882500a2 0x36231885a800f 0x1e416f80f51ce5)) (q (w 0x3404b4033800e 0x55c00a8079000e 0x118c019400d81ea 0x5407a800d021e) (w 0x1ab40b88796801b 0xe2c05540158ebe 0x3d4006815a8067 0x28a4561804a801b))))) (q (q (q (q (w 0x22c0468f2901d6 0x27c2ef815b00f2 0x3d45df800d000e 0xe407a80c68073) (w 0xe400580588073 0x3dec26b403981ea 0xe8a025c0f50882 0x1c2402584610972)) (q (w 0x840468f2901d6 0x3400380790116 0x8607a815b0072 0x2b0c1f9838909d5) (w 0x13340a181a5100e 0x345a78f2901ea 0x3ca41868021000e 0x36003800d169e))) (q (q (w 0x1a5404f82550185 0x47c29782890302 0x1c46581130262 0x27a010c93d001a) (w 0x14bc144869504aa 0x1c0898131023e 0x840c6893d001a 0x1a540b082068073)) (q (w 0x27d2025c93d001a 0x12e02588270e3e 0x19c0af871f0d45 0x12c36e883b104e) (w 0x12e49e800d000e 0x129452a83950e21 0x3bc7394067904e 0xe4033804a80f3)))) (q (q (q (w 0x39ca010c02107f6 0x20f441d816f086e 0x8449e800d000e 0x5b400c868e8073) (w 0x1bdc55080eb0322 0x13b41b680a88097 0x12b45b884e5085e 0x12c23c80c30952)) (q (w 0x3ca403a8063013e 0x84003803900f2 0x1d41a9883c8073 0x7f416f80ef02aa) (w 0x24f400680070072 0xd4c4c440398042 0x8401c8131023e 0x860068007127a))) (q (q (w 0x43201cc7e7077d 0x29c419f404b8892 0xd40c482ba80c7 0x106408483ff0216) (w 0xf7c1f58d4906b2 0x118c205800d000e 0xd623184db01de 0x2ea033c1130305)) (q (w 0x1540298021124a 0x1e6010812f02b2 0x61c0b588251bcd 0x3c0498189030a) (w 0x84492883b0b4e 0x1a5a007c00d000e 0x249441d803506ca 0x3c00680070042)))))) (q (q (q (q (q (w 0x3e2c21b400f80f2 0x223c41d8a651c9e 0x1c0108925001e 0xd40934079801a) (w 0x20ec03c86970d2a 0x34003800f111e 0x55a007c021124a 0xb7c07781f519a2)) (q (w 0x84006800703fa 0x5bc088400d801e 0x3f5c0c88f29033e 0x1c010800f001a) (w 0x5f47d28954800f 0x395453280f5124a 0x1047b08084801b 0x2d3c680887b01f2))) (q (q (w 0xa8c14c400f9caa 0x37421b81990043 0x3ac0ad85c10cf2 0x21ec7b080810356) (w 0xd65a78181107e 0x1060c0800b0185 0x60443d85df0185 0x44401a80850156)) (q (w 0x340472a8041001e 0xbaa006c00d169e 0xd672c800f8e3e 0x1c0c0ab80ed0d99) (w 0x1b9c01a813302c6 0x2c00f826f1cb2 0x1064cb894e806b 0xdf201ac01f006a)))) (q (q (q (w 0xb2c13540798752 0xb2c0fb40859972 0x1b9c042826f012b 0x1d8471d8f9f02d2) (w 0x131400f800b006a 0x55c0748094806b 0x46c08c8702810b 0x5a437382cb010a)) (q (w 0x13143b08e3b1f3e 0x25600e8fae810b 0x3643bf831b0f59 0x312c6f640978fce) (w 0x2a604282fb05fe 0xbbc0328c4f1bd9 0x3fa032c0850152 0x371a04aca93012a))) (q (q (w 0x1dfa017cd6b005e 0xbc3e280950636 0x34c3d68145029e 0x35ac1928ded04a6) (w 0xbbc00383ef006a 0xbe03280850152 0x2563e281050161 0x2b409080510e05)) (q (w 0x53c24c809505ce 0x1ec42258065028a 0x91c00380cf056a 0xbbc01782ab1bda) (w 0x2c204ac0850152 0x25406a8101012e 0xbc1558ded048e 0xbbc00383ef006a))))) (q (q (q (q (w 0xbe03280850152 0xbc06681230289 0x2aa017c0a900ca 0xd400c806587de) (w 0x6601786cd000e 0x64017c07b0155 0x6600383ef006a 0x367c0e1400f801e)) (q (w 0x3a45498c6f01d6 0x33c6d2800f0e06 0x1b340038737006a 0x1b9c0b386af02c6) (w 0x32e44a7400f8032 0x1bdc3814019803e 0xf2c3bf86831972 0x944357800f0432))) (q (q (w 0x1ee2e6877e806b 0x18644ff828d1bd9 0x24464f40858652 0x3c5c07586831056) (w 0x1843c640959bf2 0x1c0a030c5f10bd2 0x2e9c028c0510192 0x20940778b6f104e)) (q (w 0xca40f68084812f 0x1ec4042c2b517aa 0x18404b878d0896 0xb0c01a80950892) (w 0x209c7cd8050806b 0x112c3c6882516de 0x14622480850f62 0xb0c00c80350155)))) (q (q (q (w 0x37b44b187028033 0x6ec19481ed0372 0x228415a8bd50d02 0x245c3c640359cb2) (w 0x14401a87b10896 0x6437f874c806b 0x223c03d405181da 0xd402888a10e06)) (q (w 0x1abc00780190e9a 0x11a404b401984a2 0x17447d983ef14b6 0x44c29440198032) (w 0x1462d380c2806b 0xdcc14d84f30f81 0xfdc24980dd0b46 0x2c20e8131116a))) (q (q (w 0xd0424e805a80c3 0x3d408f84450dce 0x110a02dc7a11a12 0x16c381840701e6) (w 0x169c3a6826500c2 0xf2400782c50932 0x3ecc3d6877f00a2 0x153c2b789610f4a)) (q (w 0x1cdc6098dd31ac2 0x17ac22a84510892 0x115c3d884c5156e 0x1eb2028c0190d9a) (w 0x14400788b71ac2 0xf3c00f405b8efe 0x1e946c5877e80c3 0x1441af8a810ade)))))))) (q (q (q (q (q (q (q (w 0x1b343c680e107de 0x16a03dc7370032 0x261c357405b9182 0x3c12182410f5a) (w 0xe8c30583b0810b 0xfbc03d805b0bd2 0x35842b7893680b7 0x1442f5800f1826)) (q (w 0x2d9c6b8405b80b6 0xd443d680ab1e2e 0x1ec452d80850f4a 0x1ee007805100b6) (w 0x1e9403d85150911 0x6436687b1054e 0x374c028805b0e6e 0x6450886cc80f7))) (q (q (w 0x22c51040958e6e 0x30ec38181a30266 0x35f404a83f70922 0x16c402f807b0f1a) (w 0x2b1202fc051001e 0x25629582d103aa 0x163410b81930669 0x1eb43bf803d012a)) (q (w 0x1e9404283510af2 0x1ec3c680e100be 0x1ec452d80510786 0x1cdc00c86cd00b6) (w 0x1e34070823a80a3 0x6436682a700bf 0x1ee00f825d0e6e 0x39401f82d50b5d)))) (q (q (q (w 0x2e9403d818d081e 0x1ec46be868b03b2 0x2c00f805b14b6 0x30c02f403f80a2) (w 0x1ec41538a5b007e 0x1cdc00c86cd00b6 0x14400f825d0016 0x144005802709ca)) (q (w 0x1466098064807f 0x199c028860b11f1 0x3ecc1e14051807e 0x219a02dc0510ad6) (w 0x374070878d0d8e 0x1bdc0ec829b0e6e 0x196403b868b0016 0x1e940cc80190d9a))) (q (q (w 0x3ecc39b803f01d6 0x7c12e80510ad6 0x4cc554405180b6 0x1b1c2028c150e06) (w 0x1a2c00f8449156e 0x16e03b800b022e 0x292c5e78d0b0c35 0x4dc21282790852)) (q (w 0x7c363800b0376 0x16ba02fc0770d16 0x2c028805f0266 0x98c48d405f80ee) (w 0x1544bb88aa80cb 0x1e34099802900ca 0x131403b805b00be 0x643668737001e))))) (q (q (q (q (w 0x182c3d6402980a2 0x3c2628ab7116e 0x16e028877f0032 0x17d400788b71d35) (w 0x13b202fc0510efe 0x1965e782e50676 0x37b409984251495 0x10142898b870e06)) (q (w 0x2ac39b85df1f66 0x367c467805f0892 0x16c01f80eb00a2 0x144242405f8052) (w 0xa6014803f01d6 0x177c42b858109d9 0x177c7d980c302a6 0x17ac02f874d0052))) (q (q (w 0x37e2014c73700b6 0x2ac70688f90612 0xa4327405181d6 0x14202dc6e70032) (w 0x1ec41538a5b007e 0x1cdc00c86cd0052 0x2ac37b8d9e80a3 0x1d3409482dd03ba)) (q (w 0x296c01f80eb00a2 0x16c17d818f0052 0x12bc11240518dce 0x374739405f8016) (w 0x1b9c02d805f00a2 0x153c4118df880a3 0x1ec401f817701d6 0x1cdc070878d0052)))) (q (q (q (w 0x108202dc0190d9a 0x63427284cf0266 0x2c02c845d034a 0x374070878d00b6) (w 0x16600c86cd0e6e 0x2aa02dc2a700c1 0x17e191868d09c2 0x9cc02f835d0431)) (q (w 0x16e45f88ded035a 0x115c153803f01d6 0x1ec452d805900b6 0x1cdc00c86cd0052) (w 0x127424d87a1001e 0x251c0288499044a 0x1ec452d8457054e 0x1cdc00c86cd0052))) (q (q (w 0x17e1a083e480a3 0x1ec422b80510459 0x3c00c86cd0052 0xa418a87b080a3) (w 0x18600780190d9a 0x5dc176843511f1 0x38343a6803d1ed6 0x16c02880610932)) (q (w 0x1ec452d82a700b2 0x64366803f0052 0x8840b240198e6e 0xd9c1e281e30a9e) (w 0x3c1aa87ad0432 0x2c2ef80190ec2 0x128c0d98f4c8053 0x1460e980ea807f)))))) (q (q (q (q (q (w 0x16609c80b90a1d 0x152414d825d0581 0x3ec075405b8332 0x1ee75180aa80c3) (w 0x10b2042c5790ebd 0x7c4195409584da 0x15643d840978602 0x156439b40a98f56)) (q (w 0x1ce42a98734815b 0x1cd439e834f0163 0x369c29387848173 0x2f66d580aa8177) (w 0x9da063c21b01d5 0x12c00040c985d2 0x33650a839a8097 0x34e224810d0e89))) (q (q (w 0x112c06ac10d0001 0x8cc0f140d98892 0x39625980aa81b7 0x1cb2079cd6101d5) (w 0x28439c40f9860e 0x1d4c29387468143 0x149c05d87b481fb 0x3fe2b680ea8177)) (q (w 0x23c0d189950229 0x40601380ea811f 0x4163ff85d905ed 0x854073886f14a5) (w 0x7e452940e78946 0x42e1fa80aa8213 0x8fa087c00b07a5 0x2b439a41119416)))) (q (q (q (w 0x10b41fb88ca815b 0x4662b480ea822b 0x2d5a08dc9b70781 0x486159862d071a) (w 0x2aa091c8010155 0x10ec00041279e86 0x4be6e980ea8253 0xce419d846509d9)) (q (w 0x96c1bd83aa8273 0x151c6164143831a 0x41c2c282af1aae 0x17a40ca81751012) (w 0x5dc3a941078a36 0x6341a38064828b 0x69c07540658bd2 0x11141fd8858829f))) (q (q (w 0xe5a0aac5f10886 0x35c393415f8a96 0x5860f38d5081af 0x5961a2800f11fd) (w 0x1532007c00f0f31 0x59e00380cf0bca 0x1cd200cc0190f31 0x126423541698742)) (q (w 0x5be21c874282d7 0x66435f83350ea5 0x8b4293804a82e3 0x25242478ca28097) (w 0x6062b7882b0122 0x1434036862916d1 0xedc05f840f0166 0x23424b8491193a))))) (q (q (q (q (w 0x55c0ac808700de 0x1b637b818101d6 0x1d1c09d8f13028d 0xca40338156817f) (w 0x387414d829d01ba 0x21c210406784ca 0x51e0ac815b099e 0x100402e80cb129d)) (q (w 0x3ac05f80188197 0x5640a8832a817f 0xe9c101806f0442 0x10400f4151839a) (w 0xde41c884ea8083 0x177c000835b1466 0x60e1c586d50bca 0x6260c083450031))) (q (q (w 0x1040c180ab0dee 0x3104551816a8307 0x7cc1de416b825a 0x23401280f50d7a) (w 0x5ac43d86831382 0x2e2012c6f70e62 0xdcc29e86f50196 0x6402084e5004a)) (q (w 0x6040758e150312 0x241c61840258dee 0x86424c83c518d6 0x945848c53045a) (w 0x9639c86f70e62 0x35205cc4e508dd 0x104c06ac1950bba 0xdcc08840f58172)))) (q (q (q (w 0x1bd41dd895f0a7a 0x21ec1e289dc8223 0x1b44ba812d0fae 0x196c305873d0222) (w 0x1bdc0c080eb1c2a 0x14a2036c5670082 0x21ec096815701ba 0x22143eb83c5120e)) (q (w 0x65439e810d0002 0x9403684130c16 0x1bdc00c818901ea 0x2aa012c1830e62) (w 0x1fc5c1406d815a 0x55c64c8288815b 0xab41f8832881eb 0x383c28d8e5b07b6))) (q (q (w 0x941e941118bd2 0xa220b5c00b0bbe 0x60e49e843f0dc2 0x17e424c82b70b39) (w 0x6260058219058a 0x17e41c183f90661 0x2c10c82c50822 0x14dc12987be8323)) (q (w 0xf141e5839f0d42 0x142c3e785150322 0x1d2c3a4818301d6 0x2c2ef83c70d6e) (w 0x33e41964183884e 0x620c8c2430ad2 0x1d0c78b813b0306 0x37407a41838ea6))))))) (q (q (q (q (q (q (w 0x46f5840d01d6 0x1d0c3a587530306 0xcaa07ac13b0032 0x90c2b4819102c2) (w 0x107c03380eb0326 0x177c005801901ea 0x21a418e832a81eb 0x5ba0b0c2430322)) (q (w 0x3ac20f85df0016 0x6407a8e0f02c2 0x90c154400b8016 0x15940b683450036) (w 0x5ac00c80250016 0x2a7c15881408017 0x3d6112884d1a5e 0x10c20b5c4e50195))) (q (q (w 0x1264240405b80b6 0x1cc2c080ef14e6 0x1ce061818d09ca 0x1e120b6c6930065) (w 0x1a220b7c69302ee 0xf240bbcda50e3e 0xac460841838dfa 0x112478c80f51892)) (q (w 0x21340c182190fae 0x3b6207ac0bb0932 0xb8c3a782db006a 0x3d44f18a37116e) (w 0x5b401380eb02de 0x405d849909ce 0x70400c86d500e6 0x9e6d4894f003e)))) (q (q (q (w 0x253c013809704fd 0x2c0e080251b52 0x13f404b8dda804f 0xd7c065825b02d6) (w 0x1aac0388386806b 0x34a2039c0eb1e26 0x1c7c41e82cb0062 0x3b1c70b824d1b52)) (q (w 0x9c0d3877b00e6 0x9e012800b0382 0x20c0df80610d89 0xf1424c82251be2) (w 0x1e143be82350a4e 0x6c27280c30002 0x542018c60b0612 0x389407580618332))) (q (q (w 0x20c757816118ca 0xce41d940738036 0x10841f38a730cb2 0x8b41fb83c50932) (w 0x1cc4f1830b0432 0x36a44a7801f0062 0x182c00c80c30002 0x4ec1848f1709ca)) (q (w 0x2e012800b004e 0xb12013c5650221 0x2aa018c8b7067a 0x132041ceab01f2) (w 0x1a7c19580eb0456 0x30b4763830110fe 0x3a0c26a82fd170e 0x6439387390106))))) (q (q (q (q (w 0x99c199404d832a 0x13d419882010026 0xe0c4428b5b09ee 0xb1410c81890822) (w 0xf1c0ca86f10e66 0x74439a87310e7a 0x1cb449384d50dea 0x2bc1818aae8027)) (q (w 0x1a7c5be82530e3e 0x20e46f83c50796 0x4c4428b5b02a9 0x36a41dd80830432) (w 0x65400c872d0e62 0x3aac393804d0c16 0x2009c0250016 0xd439e87d705ee))) (q (q (w 0x1a7a026c7311b2e 0x3aac05540839dea 0x25e0058025124e 0x25c057c3090171) (w 0x940058013009a 0x1004339805c8017 0x9603b80328027 0x19a019c0e70211)) (q (w 0x142a026c41f0f7a 0x1d3c3a587530a2e 0xd2026c38b009a 0xdbc3a1403581ce) (w 0x19e3a7874b0ea6 0x1afa04bc24101d5 0x1d342bc807301c2 0x1b3205ccf170e86)))) (q (q (q (w 0x5c40a887b101f6 0x68c07540bb8332 0x22e04580ea8197 0x772049c1fb0125) (w 0x87c07540f583f6 0x4260fd87ca81f7 0x3aa03fc07f01d5 0x7ec2b840918122)) (q (w 0x4ee0fd82588223 0x3aa0aac1fb11f1 0x2584075416191e2 0x5b650b80ea82d7) (w 0x2f9a0b7ca1b01d5 0x7ec0d5417183f6 0x62644580ea8307 0x2bca0c8cb1501d5))) (q (q (w 0x7ec22f419b83f6 0x68e44d80ea833f 0x3aa0d3c1fb1e8d 0x7ec380403b8076) (w 0x6b60fd85008357 0x3aa0d9cfbd01d5 0x20ac07541b99ca6 0x6a60d480ea837f)) (q (w 0x3aa0e8c1fb119d 0x8bc07541d38806 0xb601680ea83ab 0x20ba0eec1fb07f9) (w 0x1c6407541e183f6 0x7b655080ea83cf 0x7aa0f8c1fb05ad 0x167c07541eb83f6)))))) (q (q (q (q (q (w 0x15e02b80ea83e7 0x3aa0fac23d01d5 0x3d8407541f78fd6 0x8062d380ea83f3) (w 0x3aa101c5b301d5 0x328c075420785f2 0x84e6a880ea8423 0x59210bca8101d5)) (q (w 0x7ec05f416583f6 0x2b605680ea817f 0x3aa0c0c18101d5 0x41c075408f811e) (w 0x29e05380ea820f 0xcaa067c007019d 0xc0c0c281870276 0x3ae341889f111a))) (q (q (w 0x7bc09dc4af0281 0x32e46d286788283 0x4ec37241858e3e 0xa2209dc6cb02c6) (w 0x5640ad86bf01da 0x7a41a1806f0e16 0x58e3a3874f0e86 0x1d2a0c0c6f70301)) (q (w 0x5c055416382c6 0x33c2f28da9129e 0x7a600581811e2e 0x3e2419f80370879) (w 0xe43f383791522 0x51c0eb865904d2 0x4b404089790e3e 0xde54980871546)))) (q (q (q (w 0xdc4af8b370099 0x104551812d129e 0x61409d403789ca 0x5c0a88061138a) (w 0x157401b8da9129e 0x33c00381e90032 0x2e43a540398016 0x5c01c80670e8a)) (q (w 0x1c01b8da9129e 0xde0f4800b019e 0x32e434180eb1c31 0x2c05f86f70282) (w 0x4ea01cc03703d2 0x2fc01c80730176 0x157400580cf0082 0xe601b801903d2))) (q (q (w 0x7340308f150189 0x5c0a0807302c6 0x33c01c8da9129e 0x640f4855d0016) (w 0x7a42ae8475006e 0x2c06785e50032 0x21a40ea8dcc806f 0x7d404b807f015a)) (q (w 0x6740a7802f01fe 0x2c06785e501fe 0x301430c402f806e 0x369441f40398a42) (w 0xb2c02a883e8083 0x102026c9ab12f2 0x32e4026824f0e3e 0x6419b80ce8083))))) (q (q (q (q (w 0x33ba030c00b005e 0x59c3a3804d0082 0x33c6d48271002e 0x104c005802f0032) (w 0x18401b83090382 0x55c54a8158805f 0x27c0054037800e 0xbe019800b805e)) (q (w 0x922019c1c3016d 0xd4020c00b07ea 0x10400580990016 0xfb2026c4b30083) (w 0x84405b80dd0326 0x2440df853302b6 0x9940aa869303b6 0x1041d8804d0a9e))) (q (q (w 0xec42a780b2809b 0x134482869280c3 0x854020800b00c2 0x3aac03640418016) (w 0x1c9a026c0411002 0x2c4030c73501be 0x13401a800a80cf 0xd6005804d0132)) (q (w 0x30b40988c7304bd 0xa84426881715c2 0x128c6d482f714aa 0x104c19381c101c6) (w 0x2c02080e7006a 0x159407380b2809b 0x13601a800b009a 0x2e1c17e8f0d1859)))) (q (q (q (w 0x402022c0e3008a 0xbc39683190106 0x9c39c8737008a 0x1043938035009a) (w 0x1f3405b400b8016 0x3740898188804f 0xb7a017ce0d014e 0x2443c54035913e)) (q (w 0x8841da404187ba 0x1363108248808b 0x1d5a036c9770405 0x2122039c76311ae) (w 0x27d451e80470366 0x13439f4047800e 0xe430d404d8016 0xf6a01cc5e917a6))) (q (q (w 0x2f4c4048c03055e 0x38042ef832e8107 0x29e700802a812f 0x3ca2036c48300d9) (w 0xd603f8207006a 0x6fc0ad84ef0421 0x1a4c25982650122 0x25c2ef80ff014e)) (q (w 0x25e0aa80aa80ff 0x1fe2ef8e0100fe 0x2b620081c70025 0x30c01340b180fe) (w 0x1fc76a84e50a2e 0x1dc751874f0e7e 0x1d1c07281010016 0xd443a5402780fe))))))))) (q (q (q (q (q (q (q (q (w 0x2e61fa87530202 0x139409584610065 0xfd405c80bb8162 0x2e63a784b300fe) (w 0x1794261812f016d 0x378a013c0b9004e 0x1cfc3a780270452 0x1dc1bb40b98016)) (q (w 0x30e2bd810c817f 0xf5c171829f08e1 0x2dc0a980c30e86 0x2c427280bf0bca) (w 0x1cfc03f80b90376 0x1d1c013874f0016 0x1fbc05d87528173 0x1cfc259807f07ea))) (q (q (w 0x2e4013874f0016 0x2e603280b6804f 0x33c2f284b30215 0xea40a482708177) (w 0x2ac00f84af023e 0x1fc00582bd027a 0x9c06785e50966 0x2fc05d8026817f)) (q (w 0x2ee36a832e804f 0xba4169811f0371 0x36c406d86af062e 0x3b4c31182a5001e) (w 0x2ec05fc06b1d46 0x40205dc00b004e 0x2ec36a809700fe 0x9c40c7838e812f)))) (q (q (q (w 0x26ac1d481b9029a 0x25a05dc4af023e 0x25e013800b017e 0x25c058821709c9) (w 0x139403f8412817f 0x162062c0970162 0x11241b840db90ae 0xc8402c89ab0932)) (q (w 0x31f429e853f06e6 0xddc3d6879b1d5a 0x9c00580c501b6 0x139426e807f00ee) (w 0x2fc0aa80970162 0x1b54080832e812f 0x2fe04b83f500fe 0x2fc058810109c9))) (q (q (w 0x42c04b40b180fe 0x1b52058c0b102aa 0x2c42f285c10172 0x9e04b802700fe) (w 0x1fe04882110311 0x2c026802d1f4d 0xb40808126805b 0x2c013806b0206)) (q (w 0x9c08187610726 0x2aa016c00b00d6 0x3804124404d8206 0x30e404781f880d7) (w 0x23e0ed80910dee 0x31a02bc05703e5 0x9c08c81df008a 0x2dc0708094808b))))) (q (q (q (q (w 0x34c04786bf00ae 0x40c0358f110b6a 0x1d4c0ed802d004e 0x256700814480d7) (w 0x64435f805f016d 0x16d41ee884700ae 0x1d4c03580951e22 0x17e0ed8027005a)) (q (w 0x2441528265005d 0x46401680a91e2e 0x29c02f8e01004e 0x6c7c98212805f) (w 0xa9402f80270232 0xb4152847d005a 0x11403686ec80d7 0x23c0e786d30a3a))) (q (q (w 0x1ac7f1809100ae 0x9c00d800b005e 0x29c02f81db005a 0x7b40f382de805f) (w 0x844011817b01ee 0xd40ad81590182 0x464005802f000e 0xf840924023804e)) (q (w 0x11b409f8466808b 0x124022804708e6 0xbc020802b1e2e 0x4640168e010046) (w 0x126407e4023804e 0xc4414981810626 0x40c3a98367003e 0x103c05b80f3005a)))) (q (q (q (w 0xae01381190046 0x64408d84e906d5 0x31c0b780fb18b2 0x40400d8091158a) (w 0x9c08c840f01e6 0x92405d801e805f 0x32416940418046 0xac020807b0492)) (q (w 0x3c5c013802d0206 0xae0118101005e 0x56c0ac8d0302c1 0xac08080f3006a) (w 0x8c013800b0036 0x40401781a08057 0xac1fa80230206 0x12bc03c4023804e))) (q (q (w 0xb2476a402b9c02 0x7c12e8023005a 0xd613b802c805f 0x88c11389ed06f9) (w 0xb423e802704fa 0xb415280230296 0x924017803505c6 0xb6013810300f6)) (q (w 0x1ec44b680290165 0x367c47e87b101b2 0xb42a78df90aba 0x4f2014c0230016) (w 0x3c005802b0c46 0x40c01481650156 0x132007c023004e 0xa6013800f07ea)))))) (q (q (q (q (q (w 0x8c01489a91b3d 0x94007c027001e 0x8c2f480f28047 0xfa2012c00f004e) (w 0x5d40d88039179e 0x7740cd81f10a8a 0xa628d856503ca 0x2dc015c3ad0285)) (q (w 0xa40ed80ab0bca 0x1dc01380250046 0xa747304025801e 0xf6c0c985cb1c3a) (w 0x6c0ed803b03ca 0x1fa016c51b0232 0x3874706819301ba 0xd7c78b8f111bf2))) (q (q (w 0x2f4a017c00f0a9e 0xa8c36684690a62 0x1564027835f005e 0x3d0c0db8f170abe) (w 0x153c00780270016 0x1c2c35f402f804a 0x2f3c05b802d0e8e 0xabc20d8d650a8a)) (q (w 0x172c5698e6106c2 0x14240e9834107b6 0x17a400d81db0052 0xb6013800f0a36) (w 0xbc012854f0202 0xa740ff81e2806b 0x14ea01cc51b082a 0x97436680d1055e)))) (q (q (q (w 0x6c14c829501c2 0x15743b08039053a 0x105401580b7006a 0x192c017851b005a) (w 0x9c00580250a9e 0x2fe401f4025801e 0x9c01181b71e2e 0x4a011c025001e)) (q (w 0x4e2518401186e 0x2bac44980830471 0x9401185e90a36 0x3c013801b0016) (w 0x1240658a5c8037 0x79401485091352 0x6c00381db005a 0xbc28d85650bd2))) (q (q (w 0x15940598027001e 0x602007c027005e 0x124200dcf171bf2 0x6a432d402384ea) (w 0x3c0304025801e 0x1cd42b08122804f 0x3aaa014c181001e 0xd2a014c029001e)) (q (w 0x21ec5648c411c52 0x12641e289070dee 0xa406c804b0432 0x6042ae800f0e7a) (w 0x4141c981808057 0x385475587370056 0x604007873d0e62 0x1cdc2ae81968057))))) (q (q (q (q (w 0xb60c0800f0e4e 0x116404680c30305 0x175c000810d0392 0xac01481810ba6) (w 0x27c007873d005a 0x3a0c0344029801e 0xa403b84e5015a 0x60439c800b0e52)) (q (w 0x354034402b801e 0x1dc015856b0166 0x1ce400587290052 0xd7a015c181001e) (w 0xa42b3807702d2 0x159c5dd800f0e6e 0x4a2014c02b0052 0x8a4052402b8aae))) (q (q (w 0x1ce4016c0e30db2 0x3c00587290e4e 0x3c07c815e805f 0x3e406b40358052) (w 0x3a0a01cc00f0052 0xd601a8039042e 0x12d201cc00f0e61 0x38541cc869f001a)) (q (w 0x8a43968727142a 0x2c3948029006a 0x152c015800f0e72 0xe401a800f0e72) (w 0xae00782f7001b 0x1cf201ac00f05ed 0x1cb46cb87d70062 0x40068029001e)))) (q (q (q (w 0x221445b40018056 0x439c400d8e5a 0x60078731001e 0x282015c00f00cd) (w 0xa4007872d07ea 0xac01a87f90002 0x5ac00980008063 0x4e015803106be)) (q (w 0x4e009802f0001 0x4e00980ff0049 0x2c394802d0e4d 0x1ce40098001001e) (w 0x38547014001801e 0x2c394872d0d3e 0x2009c029001e 0x41a000c00f013e))) (q (q (w 0x96000800f0016 0x249a015c00f02bd 0xac016c029001e 0xac01280268057) (w 0x9601580250036 0xa43968563004d 0x5c2013c025001e 0x6542b2851b03b6)) (q (w 0x940138001001e 0x3aac00840258056 0x1c9c00587290e62 0x73c18b4027801e) (w 0x1b641748001037a 0x200400d802701c6 0x3c393800b0e52 0x9e1e1865a8037))))))) (q (q (q (q (q (q (w 0x6c2b280250165 0x6e007809f0002 0x403b80af0021 0x2c39480250036) (w 0x3c398802d0e4e 0xc6400980f28017 0x6c00580250376 0x103c01e40018002)) (q (w 0xbd4000400b8002 0x460ec8000801f 0x2009c1370001 0x4cc000401b826a) (w 0xa608e8000804b 0x2015c2d90001 0xb84000402d85ba 0xc60288000805f))) (q (q (w 0x201ac2f30001 0x22ac00040399886 0xfe5d680008077 0x2020cb250001) (w 0x69c0004045833e 0x1261408000808f 0x2025c1ab0001 0x26c4000404d835a)) (q (w 0x1466438000809f 0x202bc7170001 0xda4000405f83a2 0x19e29c800080c3) (w 0x2034c3050001 0x10c000406b8d16 0xf601e80008087 0x2036c1170001)))) (q (q (q (w 0x334400040779e62 0x1ee100800080f3 0x203fc09b0001 0xebc00040838412) (w 0x27b44df89ee8003 0x1ce2031ca7100c6 0x1e44c4400d801a 0x8e24f802280f3)) (q (w 0x22c64e801f0341 0x6fc0d1815702b2 0x22e012807b1b56 0xb6048816d0059) (w 0x3fc01881f7030d 0x6e00d80130116 0xb405b85dd021d 0x1ec03f80310036))) (q (q (w 0x22c080808b01fe 0x1fc01880688037 0x6c184808b00f6 0x6d40f0401b8116) (w 0x15ac2f885191786 0x3e0078290805b 0x24a018c17d00cd 0x1a60ac8157003a)) (q (w 0x6c0ac8075008d 0x83c0c780f480eb 0x1d8a03dc04b00ce 0x1fbc297407f8106) (w 0xe602480391b6e 0x81417181c50081 0x247c018404987ae 0x84362403180ce))))) (q (q (q (q (w 0x17c018402194a2 0x1403d40318036 0xe00d80310006 0x6c37b8c9d0095) (w 0x12e04681588063 0xb7c794889f06c5 0x55c0ac801d0102 0xe4c00c40678dee)) (q (w 0x56400e803080f7 0xe012800302ae 0x1fec021c043082d 0x2040c25b041a) (w 0x126423c40838c7e 0x5e40038025058a 0xa7c23c408b8006 0x9741ba408d804a))) (q (q (w 0x664012826108ba 0x2463af85e3011f 0xc045830909ca 0x22e3ad87290036) (w 0x24e360851f0eb5 0x28ec01b80050099 0x6c0fe8f290052 0xc2404240058006)) (q (w 0xc002809302f2 0x2dc22681cb0eae 0x216360875b0116 0x22e0518b5d1395) (w 0xd7c00d80650221 0x347c04840658006 0xd7c00d80650612 0x336402d40658006)))) (q (q (q (w 0x72c16683090ebe 0xc03280b710f2 0x214394801b0eae 0x1fc297815880b7) (w 0x940c688ca80cb 0x452049c0030123 0x2dc0e5844f004a 0x22f404286c10126)) (q (w 0x302202dc05b0ece 0x6c0ae802f00de 0x1b2431f873080df 0x1c001808c810b) (w 0x6c04280030002 0x16c0018001000e 0xc000800709a2 0x16ba003c01b00b6))) (q (q (w 0x21601280b51552 0xae40c5847b1a65 0x96c0078081053a 0x1400181bb00b6) (w 0x94294408d800e 0x278c6d8879b05b6 0x1c05b87ff000a 0x16c00d808d039e)) (q (w 0x2360018084800f 0xfdc1ec84490615 0x6ec040805d0572 0x196c0308d1f016e) (w 0xc184808d0376 0x3840104061800e 0x6c03086c50e5a 0x16c0468dab016e)))))) (q (q (q (q (q (w 0x1e00380030612 0x9402084250b5d 0x84314804e8043 0x7c03586c70812) (w 0x13e17180508083 0x1c0e78005062e 0x2641a6800580b6 0x48400b4007800a)) (q (w 0x1f446580b7090a 0x1400180910946 0x1c3ff80250036 0x27404182f6802f) (w 0x1402d8003002e 0x9400d805f006e 0x25dc02a803a802f 0x357c23f833906fe))) (q (q (w 0x8c04884a300fa 0x1c00b8003004a 0x96c2044005800a 0xc2098004800f) (w 0x1bdc3f48046802f 0x114043801b004a 0x139400d825b00ba 0x1400b80030376)) (q (w 0x1bdc42080108047 0xde001801f004a 0x9437b804b0021 0x160018005003e) (w 0x8c002880108a5 0xb92002c01b002e 0x6ec09c818d04f2 0xdc04240178006)))) (q (q (q (w 0x8e002803d0006 0x5a01bc25d0535 0x157400bc033004a 0x8c00d80050032) (w 0x139400180068067 0x8c01980bd0066 0x6c00280190aba 0x6c03d8004800f)) (q (w 0x1601180070daa 0x5644bb801d0099 0x1e001801b02ae 0xc1af854f002d) (w 0x5c1ea80bc802f 0x5e001835f0a9e 0x1b5400181a5004d 0x940034017802e))) (q (q (w 0x8c0028017000f 0x1400182f6800b 0x12ac0214005800e 0x16412d8bd31b72) (w 0x1e0028003001e 0xe1423b85250a1d 0x3e002800300ba 0x1a00bc0ed0fd1)) (q (w 0x1ca00cc0030612 0x3bc07680b70062 0x1d9c03f80250076 0x7603680050eb6) (w 0x6c114820b00a1 0x8a432280488047 0x1c40b981e2804f 0x72013c229004e))))) (q (q (q (q (w 0x8ea00ec0190046 0x7439c84b11696 0x6400f825d0c86 0x660018309004a) (w 0x5e37b80170099 0xb2004c00902ed 0x64269401d8186 0x8e00d800702aa)) (q (w 0x22fc39e8d970199 0xa1400e83770daa 0xc00d80ef0002 0x2240038019000a) (w 0x1c0aa80190046 0x9400b40018036 0x1e00280030036 0x600183090001))) (q (q (w 0x36940128a3b0099 0x5e00280030036 0x66033868300f1 0xb7c6d2807900e9) (w 0x140008cb900ee 0xd7c00381108003 0x7600080030036 0x8e394808b0ebd)) (q (w 0x1bc01780e902f9 0xb60018011000a 0x369465c803900e9 0x1c1a018c0050036) (w 0x34013878514a2 0x97405b81eb035e 0x8c0bf801f0082 0x427280030dfa)))) (q (q (q (w 0x1c00d801d0062 0x260048004801b 0x3694012871f0059 0x1940048229000a) (w 0x4240028da51972 0xe92004c0010036 0xb7c7ce86fd1cce 0x33c00c8009002a)) (q (w 0x260008005001a 0x400484e5001d 0x1ca4047875e8013 0x200400d800309ca) (w 0x82006c0010012 0xc006830f05c6 0x36004801b002e 0x3e3ad84bf0ebd))) (q (q (w 0x3c00d804f061d 0x5c004800d016e 0x1e003801b0002 0x3740298037005d) (w 0x6640ab806902b2 0x27c00c85e10052 0x1c00a82df019e 0x1400d8001002e)) (q (w 0x44015400180ae 0xfa003c00302fa 0xf40018013084a 0x2e6400340098002) (w 0x6c02f818d0012 0x2c32c8035000a 0x1e000803d0006 0x98403180f10021)))))))) (q (w 0xd4002818d0012 0xc1ab800b0cb2 0x62728001007a 0x104c0004005800e) (w 0x3000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h125 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1141,(R u109 Z2096 109),(R Z3096 u188 188)⟩,⟨(R u79 Z335 79),(R u82 Z1322 82),Z2274,Z3639⟩,⟨Z605,(R u126 Z1541 126),Z2629,Z4000⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z2895,Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R u98 Z2160 98),(R u63 Z3137 63)⟩,⟨Z385,Z1399,(R u109 Z2357 109),Z3902⟩,⟨Z650,(R Z1631 u160 160),Z2681,Z4030⟩,⟨Z953,(R Z1979 u167 167),(R Z2935 u185 185),(R Z4143 u117 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1216,(R Z2218 u111 111),(R u63 Z3236 63)⟩,⟨(R u65 Z443 65),(R Z1445 u91 91),(R u63 Z2390 63),Z3925⟩,⟨Z705,Z1746,Z2757,Z4051⟩,⟨(R u82 Z1012 82),(R Z2009 u111 111),Z2994,(R u82 Z1012 82)⟩⟩,⟨⟨Z261,Z1239,Z2255,(R u63 Z3271 63)⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2511,Z3950⟩,⟨Z789,(R u98 Z1827 98),(R u63 Z2824 63),(R Z4074 u117 117)⟩,⟨(R Z1075 u117 117),Z2047,(R u63 Z3035 63),(R Z1075 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1155 u151 151),Z2106,Z3105⟩,⟨Z342,(R u82 Z1329 82),(R u109 Z2311 109),Z3765⟩,⟨(R Z613 u80 80),Z1547,Z2641,Z4010⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z2904,Z4116⟩⟩,⟨⟨Z139,Z1191,Z2183,(R u126 Z3222 126)⟩,⟨(R Z401 u80 80),Z1413,(R u109 Z2362 109),Z3907⟩,⟨(R u109 Z654 109),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2692,(R Z4035 u91 91)⟩,⟨(R Z967 u91 91),Z1985,Z2942,Z4155⟩⟩,⟨⟨(R u1 Z212 1),Z1223,Z2223,(R u63 Z3240 63)⟩,⟨(R u65 Z450 65),(R Z1469 u157 157),(R Z2457 u176 176),Z3931⟩,⟨(R Z720 u80 80),Z1779,Z2795,Z4057⟩,⟨Z1027,Z2019,(R u126 Z3003 126),Z1027⟩⟩,⟨⟨(R Z296 u66 66),Z1260,Z2259,Z3317⟩,⟨(R u79 Z539 79),Z1503,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨Z793,(R u98 Z1838 98),(R u127 Z2841 127),Z4079⟩,⟨(R u82 Z1108 82),Z2054,(R u127 Z3049 127),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1165,(R u34 Z2128 34),Z3113⟩,⟨(R u79 Z346 79),Z1343,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3842⟩,⟨(R Z617 u80 80),(R u63 Z1566 63),Z2645,Z4018⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1942 98),(R Z2910 u128 128),Z4121⟩⟩,⟨⟨Z173,Z1200,(R Z2196 u171 171),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R Z405 u80 80),Z1437,(R u126 Z2367 126),Z3914⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 (R u1 Z1666 1) 34),(R Z2697 u114 114),(R Z4041 u91 91)⟩,⟨(R u82 Z998 82),Z1994,(R Z2960 u125 125),(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1227,Z2236,(R u63 Z3244 63)⟩,⟨Z495,Z1479,(R Z2461 u176 176),Z3937⟩,⟨(R u79 Z761 79),Z1790,(R u63 Z2808 63),Z4062⟩,⟨Z1043,Z2039,Z3018,Z1043⟩⟩,⟨⟨Z310,(R Z1282 u91 91),Z2266,Z3328⟩,⟨Z547,Z1529,Z2594,(R Z3983 u91 91)⟩,⟨Z797,Z1850,(R Z2855 u117 117),(R Z4093 u117 117)⟩,⟨(R u82 Z1115 82),Z2059,(R u127 Z3061 127),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1177 u95 95),(R u98 Z2152 98),(R Z3120 u128 128)⟩,⟨(R Z377 u136 136),(R Z1366 u155 155),Z2329,Z3896⟩,⟨(R u79 Z645 79),(R Z1627 u160 160),Z2670,Z4023⟩,⟨Z935,(R u98 Z1949 98),Z2922,(R Z4136 u117 117)⟩⟩,⟨⟨Z186,Z1212,Z2211,(R u63 Z3232 63)⟩,⟨(R u1 Z426 1),(R Z1441 u91 91),(R u126 Z2371 126),Z3921⟩,⟨Z680,(R u98 Z1735 98),(R Z2722 u181 181),(R Z4046 u91 91)⟩,⟨(R u82 Z1008 82),Z2003,Z2965,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1231,Z2250,(R u127 Z3257 127)⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3944 u91 91)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1795 u97 97),(R u63 Z2817 63),Z4068⟩,⟨Z1063,Z2043,(R u63 Z3025 63),Z1063⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1297 18),Z2270,Z3495⟩,⟨Z565,(R u126 Z1536 126),(R Z2619 u179 179),Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),Z2888,Z4103⟩,⟨Z1126,(R Z2086 u45 45),Z3085,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1151 u151 151),(R u109 Z2097 109),Z3099⟩,⟨Z336,(R u82 Z1323 82),Z2275,Z3661⟩,⟨Z607,(R u126 Z1542 126),Z2632,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2897,Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R u98 Z2161 98),(R u63 Z3139 63)⟩,⟨Z386,Z1400,(R u126 (R u109 Z2358 109) 126),Z3903⟩,⟨(R u109 Z651 109),Z1643,Z2682,Z4031⟩,⟨Z962,(R Z1982 u167 167),(R Z2938 u185 185),Z4147⟩⟩,⟨⟨Z194,Z1217,(R Z2219 u111 111),(R u63 Z3237 63)⟩,⟨(R u65 Z446 65),Z1447,(R u63 Z2399 63),Z3926⟩,⟨Z716,Z1763,(R Z2779 u62 62),Z4053⟩,⟨Z1021,(R Z2010 u111 111),Z2995,Z1021⟩⟩,⟨⟨Z275,Z1247,Z2256,(R u63 Z3272 63)⟩,⟨Z528,Z1500,Z2512,Z3952⟩,⟨Z790,(R u98 Z1828 98),(R u63 Z2826 63),Z4075⟩,⟨(R u18 Z1087 18),Z2051,(R u63 Z3036 63),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1158,(R u109 Z2109 109),Z3106⟩,⟨(R u79 Z343 79),(R u82 Z1331 82),(R u109 Z2320 109),Z3773⟩,⟨(R Z614 u80 80),(R u63 Z1557 63),Z2642,Z4012⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z2906 u128 128),Z4118⟩⟩,⟨⟨Z146,Z1192,(R Z2191 u171 171),(R u126 Z3223 126)⟩,⟨Z402,Z1432,(R u126 (R u109 Z2363 109) 126),Z3909⟩,⟨(R u79 Z656 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2693,(R Z4036 u91 91)⟩,⟨(R Z969 u91 91),Z1987,Z2948,Z4156⟩⟩,⟨⟨(R u65 Z221 65),Z1224,Z2229,(R u63 Z3241 63)⟩,⟨(R u65 Z452 65),(R Z1470 u157 157),(R Z2458 u176 176),Z3934⟩,⟨(R Z721 u80 80),Z1780,(R u126 Z2799 126),Z4059⟩,⟨Z1037,Z2020,(R u126 Z3004 126),Z1037⟩⟩,⟨⟨(R Z298 u66 66),Z1267,Z2261,Z3318⟩,⟨Z542,Z1512,(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨Z794,(R u98 Z1839 98),(R u127 Z2849 127),Z4081⟩,⟨(R u82 Z1109 82),Z2055,(R u127 Z3050 127),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1167,(R u98 Z2145 98),Z3117⟩,⟨Z349,Z1350,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3849⟩,⟨Z618,(R u63 Z1568 63),Z2646,Z4019⟩,⟨Z917,(R u98 Z1943 98),(R Z2911 u128 128),Z4122⟩⟩,⟨⟨Z175,Z1202,Z2199,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z406,Z1438,Z2368,Z3915⟩,⟨(R u109 (R u79 Z660 79) 109),(R u34 (R u1 Z1668 1) 34),(R Z2699 u114 114),(R Z4042 u91 91)⟩,⟨(R u82 Z999 82),Z1996,(R Z2961 u125 125),Z4162⟩⟩,⟨⟨(R u65 Z232 65),Z1228,Z2240,(R u63 Z3245 63)⟩,⟨Z497,Z1481,Z2472,Z3938⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1791,(R u63 Z2811 63),Z4063⟩,⟨Z1051,Z2040,(R u63 Z3019 63),Z1051⟩⟩,⟨⟨Z319,(R Z1283 u91 91),Z2267,Z3428⟩,⟨(R u79 Z551 79),(R u126 Z1530 126),Z2610,(R Z3984 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2859,Z4095⟩,⟨(R u82 Z1119 82),Z2060,(R Z3068 u91 91),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1179 u95 95),(R u98 Z2154 98),(R Z3122 u128 128)⟩,⟨(R Z378 u136 136),(R Z1367 u155 155),Z2342,Z3899⟩,⟨(R u79 Z646 79),(R Z1628 u160 160),Z2678,Z4025⟩,⟨Z937,(R u98 Z1950 98),Z2932,Z4137⟩⟩,⟨⟨Z187,Z1213,Z2212,(R u63 Z3233 63)⟩,⟨(R u65 Z434 65),(R Z1442 u91 91),(R u126 Z2374 126),Z3922⟩,⟨Z702,(R u98 Z1736 98),(R Z2724 u181 181),(R Z4047 u91 91)⟩,⟨(R u82 Z1009 82),(R Z2005 u111 111),Z2969,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1234,Z2252,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3945⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1796 u97 97),(R u63 Z2820 63),Z4070⟩,⟨(R Z1071 u117 117),Z2044,(R u63 Z3029 63),(R Z1071 u117 117)⟩⟩,⟨⟨Z332,(R u18 Z1303 18),Z2271,Z3496⟩,⟨Z594,Z1538,(R Z2620 u179 179),Z3994⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1887 109),Z2889,Z4105⟩,⟨Z1129,(R u109 Z2091 109),(R Z3092 u188 188),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1153 u151 151),(R u109 Z2102 109),Z3100⟩,⟨(R u79 Z340 79),(R u82 Z1325 82),(R u109 Z2307 109),Z3697⟩,⟨Z611,(R u126 Z1545 126),Z2639,(R Z4007 u117 117)⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z2898,Z4112⟩⟩,⟨⟨(R u65 Z129 65),Z1187,Z2166,(R u126 Z3220 126)⟩,⟨Z398,Z1401,(R u109 Z2359 109),Z3904⟩,⟨Z652,(R (R Z1653 u80 80) u95 95),Z2690,Z4032⟩,⟨(R Z964 u91 91),(R Z1983 u167 167),Z2940,(R Z4153 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1218,(R Z2221 u111 111),(R u63 Z3238 63)⟩,⟨(R u65 Z447 65),Z1452,Z2435,Z3928⟩,⟨(R Z718 u80 80),Z1777,(R u126 Z2793 126),Z4054⟩,⟨Z1023,Z2011,(R u126 Z2997 126),Z1023⟩⟩,⟨⟨Z287,Z1248,Z2257,(R u63 Z3273 63)⟩,⟨Z532,Z1501,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3955⟩,⟨Z791,(R u98 Z1836 98),(R u127 Z2837 127),Z4076⟩,⟨(R u82 Z1103 82),Z2052,(R u63 Z3037 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1159,(R Z2114 u97 97),Z3111⟩,⟨(R u79 Z344 79),(R u82 Z1332 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3799⟩,⟨Z615,(R u63 Z1560 63),Z2643,Z4014⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R Z2907 u128 128),(R Z4119 u117 117)⟩⟩,⟨⟨Z158,Z1197,(R Z2193 u171 171),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R Z403 u80 80),Z1433,(R u109 Z2364 109),Z3912⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2694 u114 114),(R Z4038 u91 91)⟩,⟨Z970,Z1988,Z2954,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1225,Z2230,(R u63 Z3242 63)⟩,⟨Z486,(R Z1471 u157 157),(R Z2459 u176 176),(R Z3935 u117 117)⟩,⟨Z722,Z1781,(R (R Z2802 u114 114) u117 117),(R Z4060 u117 117)⟩,⟨Z1038,Z2021,(R u126 Z3010 126),Z1038⟩⟩,⟨⟨(R Z299 u66 66),Z1268,Z2262,Z3324⟩,⟨(R u79 Z543 79),Z1527,(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨Z795,(R u98 Z1840 98),(R u127 Z2850 127),Z4085⟩,⟨(R u82 Z1113 82),Z2056,(R u127 Z3055 127),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1171,(R u98 Z2148 98),(R Z3118 u128 128)⟩,⟨Z353,(R Z1363 u155 155),(R (R u109 Z2327 109) u125 125),Z3866⟩,⟨Z624,(R u63 Z1571 63),Z2647,Z4020⟩,⟨Z922,(R u98 Z1944 98),Z2912,Z4133⟩⟩,⟨⟨Z184,Z1210,Z2200,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u1 Z417 1),Z1439,(R u126 Z2369 126),Z3916⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1669 1) 34),Z2719,(R Z4044 u91 91)⟩,⟨(R u82 Z1000 82),Z1997,(R Z2963 u125 125),Z4163⟩⟩,⟨⟨(R u65 Z233 65),Z1229,Z2241,(R u63 Z3246 63)⟩,⟨Z498,Z1490,(R (R Z2482 u111 111) u128 128),Z3942⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1792,(R u63 Z2814 63),Z4065⟩,⟨Z1052,Z2041,(R u63 Z3023 63),Z1052⟩⟩,⟨⟨(R u79 Z328 79),(R Z1285 u91 91),Z2268,Z3488⟩,⟨(R u79 Z556 79),(R u126 Z1533 126),(R Z2615 u179 179),Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,Z2869,Z4097⟩,⟨(R u82 Z1120 82),Z2063,Z3071,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1180 u95 95),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨Z382,Z1394,Z2344,Z3900⟩,⟨(R u79 Z647 79),(R Z1629 u160 160),Z2679,Z4028⟩,⟨Z949,Z1958,(R Z2933 u185 185),Z4138⟩⟩,⟨⟨(R Z188 u66 66),Z1214,Z2216,(R u63 Z3234 63)⟩,⟨(R u65 Z437 65),(R Z1443 u91 91),(R u126 Z2375 126),(R Z3923 u91 91)⟩,⟨Z703,(R u98 Z1739 98),(R Z2726 u181 181),(R Z4048 u91 91)⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),(R Z2991 u62 62),(R u82 Z1010 82)⟩⟩,⟨⟨Z244,Z1235,Z2253,(R u63 Z3269 63)⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),Z2488,Z3946⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1811 34),(R u63 Z2821 63),Z4071⟩,⟨(R Z1072 u117 117),Z2045,(R u63 Z3030 63),(R Z1072 u117 117)⟩⟩,⟨⟨Z333,(R u82 Z1316 82),Z2272,Z3559⟩,⟨Z595,(R u126 Z1539 126),Z2621,Z3995⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1893 109),Z2891,Z4108⟩,⟨Z1130,Z2093,(R Z3093 u188 188),Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),(R u109 Z2103 109),Z3101⟩,⟨(R u79 Z341 79),(R u82 Z1328 82),(R u109 Z2309 109),Z3756⟩,⟨(R Z612 u80 80),(R u126 Z1546 126),Z2640,(R Z4008 u117 117)⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2901,Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1190,Z2170,(R u126 Z3221 126)⟩,⟨(R Z400 u80 80),Z1404,(R u126 (R u109 Z2361 109) 126),Z3906⟩,⟨(R u109 Z653 109),(R (R Z1654 u95 95) u128 128),Z2691,(R Z4034 u91 91)⟩,⟨(R Z965 u91 91),(R Z1984 u167 167),Z2941,Z4154⟩⟩,⟨⟨(R u1 Z207 1),Z1222,(R Z2222 u111 111),(R u63 Z3239 63)⟩,⟨(R u65 Z449 65),Z1464,(R Z2456 u176 176),Z3929⟩,⟨(R Z719 u80 80),Z1778,(R u126 Z2794 126),Z4056⟩,⟨Z1025,Z2016,(R u126 Z2998 126),Z1025⟩⟩,⟨⟨Z288,Z1254,Z2258,(R u63 Z3274 63)⟩,⟨(R Z534 u15 15),Z1502,(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z3956 u117 117)⟩,⟨Z792,(R u98 Z1837 98),(R u127 Z2840 127),Z4077⟩,⟨(R u82 Z1107 82),Z2053,(R u127 Z3045 127),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1161,(R u34 Z2125 34),Z3112⟩,⟨Z345,Z1337,(R (R u109 Z2324 109) u111 111),Z3817⟩,⟨(R Z616 u80 80),(R u63 Z1562 63),Z2644,(R Z4017 u91 91)⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),(R Z2909 u128 128),Z4120⟩⟩,⟨⟨Z172,Z1199,(R Z2195 u171 171),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R Z404 u80 80),Z1436,(R u126 (R u109 Z2365 109) 126),(R Z3913 u117 117)⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1663 1) 34),(R Z2696 u114 114),(R Z4039 u91 91)⟩,⟨(R u82 Z997 82),Z1991,(R Z2959 u125 125),(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),Z1226,Z2233,(R u63 Z3243 63)⟩,⟨Z491,(R Z1473 u157 157),(R Z2460 u176 176),Z3936⟩,⟨(R Z723 u80 80),Z1789,Z2806,Z4061⟩,⟨Z1039,Z2031,(R Z3015 u114 114),Z1039⟩⟩,⟨⟨Z300,Z1280,Z2265,Z3325⟩,⟨(R u79 Z545 79),Z1528,(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨Z796,(R u98 Z1841 98),(R u127 Z2852 127),Z4091⟩,⟨(R u82 Z1114 82),Z2057,(R u127 Z3056 127),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1176 u95 95),(R u98 Z2151 98),(R Z3119 u128 128)⟩,⟨Z362,(R Z1364 u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3895⟩,⟨Z626,Z1606,Z2652,Z4022⟩,⟨Z934,(R u98 Z1948 98),Z2919,Z4135⟩⟩,⟨⟨Z185,Z1211,Z2210,(R (R u126 Z3229 126) u128 128)⟩,⟨(R u1 Z420 1),Z1440,Z2370,Z3918⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),(R Z2721 u181 181),(R (R Z4045 u91 91) u117 117)⟩,⟨(R u82 Z1007 82),Z2000,(R Z2964 u125 125),Z4165⟩⟩,⟨⟨(R u65 Z237 65),Z1230,Z2242,(R (R u63 Z3247 63) u191 191)⟩,⟨(R Z506 u66 66),(R Z1494 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3943⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1794 u97 97),(R u63 Z2815 63),Z4067⟩,⟨Z1057,Z2042,(R u63 Z3024 63),Z1057⟩⟩,⟨⟨Z330,Z1288,Z2269,Z3493⟩,⟨(R Z562 u91 91),(R u126 Z1535 126),(R Z2616 u179 179),Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1877 u45 45),Z2886,Z4099⟩,⟨(R u82 Z1121 82),Z2064,Z3081,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1181 u95 95),(R u98 Z2158 98),(R u63 Z3135 63)⟩,⟨Z383,Z1395,(R u109 Z2356 109),(R Z3901 u91 91)⟩,⟨(R u109 (R u79 Z648 79) 109),(R Z1630 u160 160),Z2680,(R Z4029 u117 117)⟩,⟨Z950,Z1959,(R Z2934 u185 185),Z4139⟩⟩,⟨⟨(R Z190 u66 66),Z1215,(R Z2217 u111 111),(R u63 Z3235 63)⟩,⟨(R u65 Z441 65),(R Z1444 u91 91),(R u63 Z2388 63),Z3924⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z4050⟩,⟨(R u82 Z1011 82),(R Z2008 u111 111),(R u126 Z2992 126),(R u82 Z1011 82)⟩⟩,⟨⟨Z249,Z1236,Z2254,(R u63 Z3270 63)⟩,⟨Z515,(R Z1498 u125 125),Z2499,Z3949⟩,⟨Z788,(R u98 Z1826 98),(R u63 Z2823 63),Z4073⟩,⟨(R Z1074 u117 117),Z2046,(R u63 Z3031 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1319 82),Z2273,Z3632⟩,⟨Z600,Z1540,Z2623,Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u97 97) u117 117),Z2892,(R Z4109 u117 117)⟩,⟨Z1136,Z2094,(R Z3094 u188 188),Z1136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

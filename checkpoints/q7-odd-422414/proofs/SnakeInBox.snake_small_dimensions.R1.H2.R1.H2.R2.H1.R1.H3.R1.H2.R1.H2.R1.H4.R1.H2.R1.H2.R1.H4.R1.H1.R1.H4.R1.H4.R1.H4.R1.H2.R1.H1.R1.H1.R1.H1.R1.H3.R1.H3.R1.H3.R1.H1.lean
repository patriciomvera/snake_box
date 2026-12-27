import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15705071722) (lf 90119) (lf 90119)) (lf 1974445) (lf 121510733439179) (lf 3260709)) (node (node (lf 113809185431687) (lf 131957099724906) (lf 113809185431687) (lf 113809185431687)) (lf 33539064504349) (lf 1859683) (lf 3162467)) (node (lf 32437539397651) (lf 120410416455883) (lf 1941613) (lf 15369109520)) (node (lf 1368103) (lf 1089987672217763986) (lf 1693423836756607080) (lf 15704809578))) (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 102816619585683) (lf 68725718605901) (lf 3408183)) (node (lf 3422724115) (lf 1663171) (lf 2007269) (lf 3309933)) (node (lf 12550627475) (lf 14832738507) (lf 9298226494919463764140) (lf 119856968712216)) (node (lf 7046766601) (lf 16443416725) (lf 139104664527069) (lf 15369355310))) (node (node (node (lf 109960827576454) (lf 15369715802) (lf 109960827576454) (lf 109960827576454)) (lf 30239992635415) (lf 121510733389981) (lf 3293509)) (node (lf 46731190542357) (lf 56630687899719) (lf 62129454243881) (lf 3408249)) (node (lf 86321998758028) (lf 13893157006) (lf 16443662515) (lf 13087506460)) (node (lf 129204361715851) (lf 66526426882133) (lf 8657969249) (lf 126456051843126))) (node (node (node (lf 24740957921293) (lf 15436914790) (lf 24740957921293) (lf 24740957921293)) (lf 2039961) (lf 6510338135) (lf 3490135)) (node (lf 10268893331) (lf 598025) (lf 59930564976683) (lf 3441023)) (node (lf 319523) (lf 7583899665) (lf 139104664576213) (lf 12215148598)) (node (lf 34637770743847) (lf 136903762026649) (lf 3227913) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 16241942642) (lf 1335431) (lf 1335431)) (lf 32439284441139) (lf 120960977617098) (lf 3211559)) (node (node (lf 13892706443) (lf 133057014022256) (lf 13892706443) (lf 13892706443)) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 50031738724379) (lf 120410416439435) (lf 68727060930637) (lf 133050571571216)) (node (lf 30239724199943) (lf 7852433491) (lf 16712016089) (lf 16241680498))) (node (node (node (lf 10134610055) (lf 14630469718) (lf 10134610055) (lf 10134610055)) (lf 8929043885775664726162) (lf 68725987057741) (lf 3522871)) (node (lf 3422773267) (lf 1646787) (lf 1612345848116297798) (lf 3441009)) (node (lf 14698373275) (lf 15906480269) (lf 1657395039200706664) (lf 126454038577176)) (node (lf 25841543503883) (lf 52232775721031) (lf 16980476124) (lf 133052584837166))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 1396149973036613654) (lf 139103322218701) (lf 3162443)) (node (lf 99516339658901) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3539321)) (node (lf 10403111055) (lf 5302231057) (lf 1099011914909499570) (lf 123155772080156)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 3260675) (lf 136351656640566))) (node (node (node (lf 918828891648401546) (lf 16108003440) (lf 918828891648401546) (lf 918828891648401546)) (lf 33539064487963) (lf 6376054863) (lf 3391835)) (node (lf 12282159239) (lf 15638143177) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 1368227) (lf 63227757764691) (lf 9298276040563618513076) (lf 1597603)) (node (lf 1360121175480811534) (lf 136903761928345) (lf 3227925) (lf 13825065027)))) (node (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (lf 63225878470707) (lf 120410617757850) (lf 3440943)) (node (node (lf 113811198697607) (lf 138554706460786) (lf 113811198697607) (lf 113811198697607)) (lf 4228341807) (lf 8929278099347788546210) (lf 3506535)) (node (lf 10537361547) (lf 8634004080183119200394) (lf 132507057873101) (lf 10939990040)) (node (lf 88859811084653856798556166) (lf 14564368595) (lf 2072701) (lf 102266258800686))) (node (node (node (lf 13356032135) (lf 15435874390) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 105181121517887267174711324) (lf 3473723)) (node (lf 10403094675) (lf 1745097) (lf 15638257891) (lf 3359091)) (node (lf 1286173) (lf 5302214671) (lf 64329148424243) (lf 136349643374616)) (node (lf 58827831894059) (lf 52232641470487) (lf 1056831) (lf 12214362166))) (node (node (node (lf 10403029131) (lf 15369764960) (lf 10403029131) (lf 10403029131)) (lf 1499287) (lf 139103053652125) (lf 3457359)) (node (lf 30238247673875) (lf 127007486173319) (lf 136905372803303) (lf 3391869)) (node (lf 1261710) (lf 7584096335) (lf 66528306159669) (lf 128653330300956)) (node (lf 7315234859) (lf 66526963769429) (lf 3350935) (lf 113262180548666))) (node (node (node (lf 25839664226311) (lf 16644874360) (lf 25839664226311) (lf 25839664226311)) (lf 11584834534455803985946) (lf 6510321697) (lf 3539291)) (node (lf 10330573015638421454868) (lf 50033081294923) (lf 130307900137643) (lf 100065222246416)) (node (lf 434221) (lf 63228026183699) (lf 2040039) (lf 1335382)) (node (lf 11745419407) (lf 1117012018828214424) (lf 3375385) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3277107)) (node (lf 2214731791) (lf 614467) (lf 958565) (lf 3359083)) (node (lf 120407060603027) (lf 630859) (lf 139104396091597) (lf 10201096216)) (node (lf 127005338427527) (lf 16443449557) (lf 14020102025498824900700) (lf 11677646894))) (node (node (node (lf 9740205152083120300038) (lf 16643981398) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16443154611) (lf 123709890977949) (lf 3547567)) (node (lf 12013756563) (lf 1876181) (lf 15503777959) (lf 3277173)) (node (lf 85837127663781805736280084) (lf 113813078204559) (lf 1666395641519685682) (lf 95667980976156)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 8658067569) (lf 119858981978166))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 1499289) (lf 9298167940976811278492) (lf 3359063)) (node (lf 47832446984211) (lf 598087) (lf 1117024664621449416) (lf 3539325)) (node (lf 53328528777241) (lf 6510190609) (lf 112434676543674628493180980) (lf 138548935098396)) (node (lf 1417357) (lf 66526426767385) (lf 3514795) (lf 12483076154))) (node (node (node (lf 9961593089371192508422) (lf 131956831289446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12550815914) (lf 15101296856) (lf 3440993)) (node (lf 14563877015) (lf 58829174300683) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 1482925) (lf 120410819158163) (lf 1892535) (lf 1876131)) (node (lf 1433745) (lf 12765570287955625001034) (lf 3244321) (lf 1876163))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044931) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1974417) (lf 121510733439131) (lf 3309861)) (node (node (lf 11745239183) (lf 133056611369066) (lf 11745239183) (lf 11745239183)) (lf 68723570860085) (lf 63229100089443) (lf 3260771)) (node (lf 50029725442067) (lf 129206509478091) (lf 68727060930667) (lf 126453501706256)) (node (lf 30239724216359) (lf 1089990970752647314) (lf 1693423836756607064) (lf 16107044899))) (node (node (node (lf 4764917767) (lf 133054732320846) (lf 4764917767) (lf 4764917767)) (lf 133603213631667) (lf 51133398229021) (lf 3424567)) (node (lf 1812127763) (lf 1728707) (lf 1892455) (lf 3285391)) (node (lf 14698111123) (lf 15906480331) (lf 9298240007367613317292) (lf 123155503644696)) (node (lf 1333122667058085896) (lf 9003002018649834406036) (lf 139104597410012) (lf 126455514972206))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 34638307581975) (lf 139103053766813) (lf 3342661)) (node (lf 10182981059645553156114) (lf 56630687948871) (lf 66527500755017) (lf 3424633)) (node (lf 120956816408724) (lf 113813011087502) (lf 134706483716275) (lf 113260167282716)) (node (lf 129205167022219) (lf 48934106603545) (lf 3162371) (lf 128655075131446))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 136351657132184) (lf 6510338127) (lf 3539287)) (node (lf 10268893319) (lf 7047028745) (lf 58830516477995) (lf 3473791)) (node (lf 352291) (lf 7584096273) (lf 139104664576181) (lf 12482723875)) (node (lf 25841409253391) (lf 136904298930377) (lf 3211535) (lf 133053390143546)))) (node (node (node (node (lf 1597575) (lf 16643981379) (lf 1597575) (lf 1597575)) (lf 63225610018867) (lf 990912328639266970) (lf 3522857)) (node (node (lf 113811198697611) (lf 136355548954736) (lf 113811198697611) (lf 113811198697611)) (lf 68723570810909) (lf 133606435250403) (lf 3408231)) (node (lf 50031738707987) (lf 129206509461643) (lf 68727060930605) (lf 136349106503696)) (node (lf 56628540203047) (lf 5704933397) (lf 2040025) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 15033172054) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 68725987057693) (lf 3359035)) (node (lf 5570256915) (lf 1679555) (lf 1612345848116297766) (lf 3457393)) (node (lf 120409073868947) (lf 1062970472097464460) (lf 16175177961) (lf 128653061865496)) (node (lf 58827026571307) (lf 52232775720983) (lf 139104597410012) (lf 136351119769646))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 11437260579116744491030) (lf 123709890863261) (lf 3244363)) (node (lf 954862087250813074) (lf 127007486189767) (lf 62129453998121) (lf 3187075)) (node (lf 10335993998) (lf 6510207049) (lf 2007157) (lf 10469810204)) (node (lf 8633913991695749628042) (lf 66526426882121) (lf 3285391) (lf 138550679928886))) (node (node (node (lf 918828892453707914) (lf 16241279077) (lf 918828892453707914) (lf 918828892453707914)) (lf 33539064422427) (lf 1843297) (lf 3440987)) (node (lf 819738705199775878) (lf 14564270217) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 1400995) (lf 63228026216531) (lf 9150688575524852891828) (lf 13825064995)) (node (lf 1360121175480778766) (lf 1117015867454554312) (lf 3277077) (lf 13826023502)))) (node (node (node (node (lf 1335443) (lf 13825130574) (lf 1335443) (lf 1335443)) (lf 63225610002451) (lf 1810525) (lf 3457327)) (node (node (lf 13892968591) (lf 138555109113976) (lf 13892968591) (lf 13892968591)) (lf 4228309039) (lf 827491) (lf 3178857)) (node (lf 12550643867) (lf 8634058123378647646346) (lf 132507057873069) (lf 95667712540696)) (node (lf 88859811120682653817520134) (lf 14832804051) (lf 70926889558077) (lf 11677491246))) (node (node (node (lf 13745036271623) (lf 15704342614) (lf 13745036271623) (lf 13745036271623)) (lf 11363716799950764785684) (lf 123709890978005) (lf 3506491)) (node (lf 10403111059) (lf 1876169) (lf 15638257863) (lf 3391859)) (node (lf 33537319477275) (lf 5302181903) (lf 63228563054643) (lf 138548666662936)) (node (lf 58827026554891) (lf 47834326425623) (lf 778303) (lf 13087719478))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 12282290327) (lf 9298167940976811344076) (lf 3490127)) (node (lf 30238247673863) (lf 927851487757353094) (lf 132506789404873) (lf 3416479)) (node (lf 1228942) (lf 6510206993) (lf 68727597867093) (lf 131951865233436)) (node (lf 7315365933) (lf 66526426865689) (lf 3416479) (lf 12482953274))) (node (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 11584834533905444192282) (lf 6510288929) (lf 3244381)) (node (lf 10330573011789929414664) (lf 58829979623499) (lf 129207851638955) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 2039991) (lf 14631067738)) (node (lf 96218677297294) (lf 1117015867454455960) (lf 3490073) (lf 14631329882)))) (node (node (node (node (lf 2617319431) (lf 15369617486) (lf 2617319431) (lf 2617319431)) (lf 102816619602099) (lf 53332555816989) (lf 3309875)) (node (lf 9731956877) (lf 680003) (lf 1876195) (lf 3391851)) (node (lf 102814874558603) (lf 7315497035) (lf 139104396091565) (lf 13087473688)) (node (lf 819750800901554310) (lf 14564368533) (lf 14020102025498824900668) (lf 119858445107246))) (node (node (node (lf 110510650499207) (lf 16912449622) (lf 110510650499207) (lf 110510650499207)) (lf 1482901) (lf 139103053766869) (lf 3178821)) (node (lf 14161240211) (lf 1026937276964864194) (lf 1044962122311188646) (lf 3309941)) (node (lf 85837127663781805736280076) (lf 13893189830) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 129205167038635) (lf 12617996332616565440534) (lf 8658067553) (lf 123157516910646))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 2039991) (lf 9298154428528259072156) (lf 3408215)) (node (lf 47832446984199) (lf 4899528713) (lf 1925227) (lf 3359103)) (node (lf 53328528777233) (lf 7583932433) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 1941677) (lf 103972048137830297449857048) (lf 3547567) (lf 15369453626))) (node (node (node (lf 9731956875) (lf 133056342933606) (lf 9731956875) (lf 9731956875)) (lf 12550815898) (lf 1843420) (lf 3490145)) (node (lf 14563877013) (lf 58829979607051) (lf 129758144315562) (lf 9664380944)) (node (lf 1876141) (lf 133604958691475) (lf 136355684073654) (lf 15435874339)) (node (lf 1974447) (lf 12765570287955625000986) (lf 3178789) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (lf 131953073684624) (lf 121510733373595) (lf 3326245)) (node (node (lf 13892722831) (lf 136355146301546) (lf 13892722831) (lf 13892722831)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 32437539397643) (lf 129207314784459) (lf 68726792478797) (lf 128652524994576)) (node (lf 56628003282983) (lf 5973385299) (lf 1693423836756508760) (lf 16107462768))) (node (node (node (lf 9597689991) (lf 136353267253326) (lf 9597689991) (lf 9597689991)) (lf 133603213598867) (lf 68725718605853) (lf 3473719)) (node (lf 3422740499) (lf 1859779) (lf 57731273482279) (lf 3375473)) (node (lf 12550627467) (lf 15906611405) (lf 1974385) (lf 10201374744)) (node (lf 1400875) (lf 52232775721043) (lf 16980541676) (lf 128654538260526))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 1396149973036711974) (lf 139103322218709) (lf 3162439)) (node (lf 86321931657363) (lf 47834057990151) (lf 66527500754985) (lf 3449251)) (node (lf 120956816408716) (lf 6510207053) (lf 16309313747) (lf 10469687324)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3187075) (lf 131953610063926))) (node (node (node (lf 95118293082253) (lf 15705350250) (lf 95118293082253) (lf 95118293082253)) (lf 1531963) (lf 6376087639) (lf 3178841)) (node (lf 12282175639) (lf 14564270279) (lf 1630362445917470794) (lf 3506559)) (node (lf 417827) (lf 1728595) (lf 139104933028021) (lf 12483584058)) (node (lf 1360121175480811558) (lf 123709622395033) (lf 3178773) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (lf 63225878454323) (lf 120960977617050) (lf 3359023)) (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (lf 68723570745373) (lf 8634112179769926238370) (lf 3424615)) (node (lf 50031738707979) (lf 129207314768011) (lf 110016382146554406048989228) (lf 138548129792016)) (node (lf 56628003266567) (lf 7852466261) (lf 136905641238745) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 827478) (lf 11208417415) (lf 11208417415)) (lf 4094074931) (lf 68725718556701) (lf 3391803)) (node (lf 5570453523) (lf 1745091) (lf 1612345848116068390) (lf 3482023)) (node (lf 120409073868939) (lf 1695823) (lf 16175169768) (lf 131951596797976)) (node (lf 58827831877675) (lf 48934106488855) (lf 139104597410012) (lf 138550143057966))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 12282388631) (lf 139103322218653) (lf 3342667)) (node (lf 954862087519248530) (lf 113812943986823) (lf 108807456308923179341512744) (lf 3219847)) (node (lf 10335993998) (lf 7583948873) (lf 68727597867123) (lf 15369207836)) (node (lf 1417261) (lf 48934106505241) (lf 3293443) (lf 12482797626))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 11584834534455804051498) (lf 6510321753) (lf 3473755)) (node (lf 1253401) (lf 1044953874296258696) (lf 130307900334283) (lf 10939924496)) (node (lf 1466531) (lf 50033618214931) (lf 9298276040562678857908) (lf 13825761358)) (node (lf 11142112669538808283150) (lf 1008925627771322520) (lf 3293461) (lf 704579)))) (node (node (node (node (lf 1597587) (lf 119860592590926) (lf 1597587) (lf 1597587)) (lf 63225878437907) (lf 53332555817045) (lf 3522863)) (node (lf 7600842263877932630150) (lf 1597507) (lf 860261) (lf 3211625)) (node (lf 14698127515) (lf 8634058124478159274122) (lf 139104127639757) (lf 100065759117336)) (node (lf 100617059360903) (lf 14295916693) (lf 68727329366109) (lf 13087653934))) (node (node (node (lf 22541666230281) (lf 16107044950) (lf 22541666230281) (lf 22541666230281)) (lf 1482931) (lf 123709890977997) (lf 3522875)) (node (lf 12013723795) (lf 1745101) (lf 15504007367) (lf 3424627)) (node (lf 51129505521691) (lf 52232104534087) (lf 1666395641519816786) (lf 10469269532)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 210015311609918) (lf 113261912113206))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 1499317) (lf 8265136760400524181660) (lf 3277139)) (node (lf 47830433718279) (lf 1035937878814244998) (lf 136905372803273) (lf 3441021)) (node (lf 10335993998) (lf 7583948817) (lf 68727597867061) (lf 133051376877596)) (node (lf 1417387) (lf 66526963769417) (lf 3449251) (lf 119859250413626))) (node (node (node (lf 43433863536651) (lf 16913309820) (lf 43433863536651) (lf 43433863536651)) (lf 102816351084699) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 10330573015638421454856) (lf 58829979639883) (lf 129758144512202) (lf 9664225296)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 1990887) (lf 15033172003)) (node (lf 1433773) (lf 1794139) (lf 3522841) (lf 15033172035)))) (node (node (node (node (lf 1543626759) (lf 126457662455886) (lf 1543626759) (lf 1543626759)) (lf 102816485367955) (lf 68725718605909) (lf 3391797)) (node (lf 79724123619464) (lf 811075) (lf 1908965) (lf 3441003)) (node (lf 120407060603019) (lf 761933) (lf 139104127393965) (lf 113259898847256)) (node (lf 1035927981061849222) (lf 16443482325) (lf 14020102025498824769596) (lf 123156980039726))) (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 2007221) (lf 121510733455517) (lf 3227973)) (node (lf 15944596496403) (lf 1630279) (lf 1908841) (lf 3252619)) (node (lf 121506572230805) (lf 113813011087502) (lf 16443662563) (lf 102265050841116)) (node (lf 102816082649227) (lf 1777753) (lf 8658034801) (lf 12214640694))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 1482905) (lf 9298167940976408625308) (lf 3424599)) (node (lf 10256632912558071889926) (lf 729161) (lf 59930565173323) (lf 3383707)) (node (lf 53328528744465) (lf 7584096329) (lf 139104933028083) (lf 11678277678)) (node (lf 15906218125) (lf 136904298930389) (lf 3383707) (lf 126456320278586))) (node (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 12550750362) (lf 1843416) (lf 3514795)) (node (lf 972861642219094152) (lf 99739700883462732043010058) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 1876149) (lf 133605361344659) (lf 2039929) (lf 15436374118)) (node (lf 16174669969) (lf 12765570287955624935450) (lf 3195173) (lf 15436636262))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 1466419) (lf 120410684874907) (lf 3162407)) (node (node (lf 11745222795) (lf 138554169589866) (lf 11745222795) (lf 11745222795)) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 50029725442059) (lf 129207314800843) (lf 68726792478765) (lf 131951059927056)) (node (lf 56628540153895) (lf 6241820755) (lf 2040053) (lf 16241279011))) (node (node (node (lf 10134560903) (lf 138552290541646) (lf 10134560903) (lf 10134560903)) (lf 6863008549520194945170) (lf 68725987057749) (lf 3506487)) (node (lf 5570224147) (lf 11953940565911115726914) (lf 57731273252903) (lf 3408241)) (node (lf 14698111115) (lf 14832738445) (lf 7584194665) (lf 15369175064)) (node (lf 32438747504683) (lf 48934106587159) (lf 16980541660) (lf 131953073193006))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 1396149973036711958) (lf 123709890928797) (lf 3293511)) (node (lf 99516339626131) (lf 56630687883271) (lf 66528037642313) (lf 3506553)) (node (lf 120956816359564) (lf 7583948877) (lf 16309313715) (lf 119857237147676)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 3195139) (lf 133053121708086))) (node (node (node (lf 112710479126669) (lf 16107044965) (lf 112710479126669) (lf 112710479126669)) (lf 33539064487979) (lf 6376087631) (lf 3359067)) (node (lf 12282159251) (lf 15638012103) (lf 1630362445917470762) (lf 3539327)) (node (lf 811043) (lf 50033618231379) (lf 139104664330421) (lf 1335363)) (node (lf 1360112928808026126) (lf 136904298930329) (lf 3195157) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (lf 32439284424723) (lf 120960977551514) (lf 3408175)) (node (node (lf 13892706439) (lf 136355683172466) (lf 13892706439) (lf 13892706439)) (lf 4228341815) (lf 8929260084949279064226) (lf 3457383)) (node (lf 10537361555) (lf 8043708269824413548682) (lf 139104396091627) (lf 85772107743256)) (node (lf 56628540137479) (lf 7852499029) (lf 16712114393) (lf 100067235512366))) (node (node (node (lf 13355901063) (lf 1876054) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 68725718491165) (lf 3440955)) (node (lf 10134659219) (lf 1679561) (lf 1612345298024710182) (lf 3539313)) (node (lf 8043618171440365453450) (lf 5302214727) (lf 1990771) (lf 133051108442136)) (node (lf 32438747488267) (lf 52232641470535) (lf 1056863) (lf 102266795671606))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 1499315) (lf 139103053717661) (lf 3440975)) (node (lf 1237015) (lf 127007083520135) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 1261718) (lf 5302198289) (lf 66528306159701) (lf 126454307012636)) (node (lf 4094009387) (lf 66526426882073) (lf 3326211) (lf 13087752250))) (node (node (node (lf 25839664226315) (lf 16643981413) (lf 25839664226315) (lf 25839664226315)) (lf 11584834534455804051482) (lf 53332555800609) (lf 3490139)) (node (lf 48929945346057) (lf 1663051) (lf 130307900334251) (lf 95667175669776)) (node (lf 1859747) (lf 63227757748243) (lf 2040051) (lf 704547)) (node (lf 11745452175) (lf 1117015867454554264) (lf 3162391) (lf 1597526)))) (node (node (node (node (lf 873787397950750854) (lf 123159127523406) (lf 873787397950750854) (lf 873787397950750854)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3162419)) (node (lf 1187857) (lf 581699) (lf 893029) (lf 3309929)) (node (lf 102814874558611) (lf 1679437) (lf 139104127639725) (lf 102264782405656)) (node (lf 127005875364007) (lf 14832836821) (lf 68727329235005) (lf 113261375242286))) (node (node (node (lf 40133852274697) (lf 16241279062) (lf 40133852274697) (lf 40133852274697)) (lf 12148170901) (lf 139103322218715) (lf 3350935)) (node (lf 14161207443) (lf 1876173) (lf 15504007335) (lf 3506547)) (node (lf 51131384602653) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 10940022812)) (node (lf 102816082665643) (lf 12617996333166656897046) (lf 8658067577) (lf 12214517814))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 12282405017) (lf 9298167940976811344028) (lf 3293523)) (node (lf 47832447000599) (lf 1646665) (lf 1117020816129425608) (lf 3473789)) (node (lf 18143888220177) (lf 7584096333) (lf 112434528969722038816768052) (lf 136349911810076)) (node (lf 15906218155) (lf 66526963769369) (lf 3482023) (lf 123157785346106))) (node (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 102816283967642) (lf 15101296856) (lf 3375457)) (node (lf 10268893333) (lf 50033081278475) (lf 129758144512170) (lf 13087408144)) (node (lf 1482915) (lf 133605361361107) (lf 1990839) (lf 15033720928)) (node (lf 16174669997) (lf 50033349713947) (lf 3490077) (lf 15033983072)))) (node (node (node (node (lf 2617368583) (lf 128656685744206) (lf 2617368583) (lf 2617368583)) (lf 133603213615283) (lf 51133398294557) (lf 3359031)) (node (lf 1204243) (lf 1630403) (lf 1941733) (lf 3457387)) (node (lf 120409073885339) (lf 893005) (lf 8855504637150434525356) (lf 10201251864)) (node (lf 7046766631) (lf 14832803989) (lf 14020102025498287898684) (lf 11677769774))) (node (node (node (lf 83572548509830) (lf 14630559834) (lf 83572548509830) (lf 83572548509830)) (lf 1499191) (lf 139103053766861) (lf 3260741)) (node (lf 29139004497941) (lf 47834058006599) (lf 66528037642343) (lf 3375481)) (node (lf 121506572230797) (lf 13893189774) (lf 16443662547) (lf 10469531676)) (node (lf 129205167055019) (lf 53332287348821) (lf 8658034785) (lf 15369420854))) (node (node (node (lf 15944059559947) (lf 15435874405) (lf 15944059559947) (lf 15944059559947)) (lf 2039989) (lf 6510338139) (lf 3473751)) (node (lf 10256777027746147745798) (lf 860233) (lf 59930565173291) (lf 3408255)) (node (lf 1297089471455658000) (lf 6510157841) (lf 136905641320629) (lf 12214255651)) (node (lf 1433647) (lf 123709622493337) (lf 3211529) (lf 128655343566906))) (node (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 102816283967642) (lf 15101296856) (lf 3539297)) (node (lf 1269787) (lf 99740291179273090748661770) (lf 129207784521898) (lf 123154966773776)) (node (lf 125356406571170) (lf 981901281160872082) (lf 13872528070710125199448) (lf 15704342563)) (node (lf 1417361) (lf 12765570287405265141786) (lf 3227941) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216c44ac3511049 0x1b7434448979116 0x226e36286109133 0x216a44ec055067d) (w 0x1b0a44fc853097e 0x1b1435448a18d8a 0x1b7430646a98d86 0x22960f486bf1147)) (q (w 0x1b0c453c6c50cf1 0x22ae25f857e9153 0x22b62ee86db0b69 0x160a457c6dd0d7d) (w 0x1b6a458c5d50d86 0x16d433b88b38dba 0x22de44c86be916b 0x1c0a45cc6dd0c55))) (q (q (w 0x180a45dc87906c6 0xa9c0b986410cea 0x22fe2eb868e917b 0x22cc35f48c1895e) (w 0x230e45585b51167 0x1022457c8af0c3d 0xa9427a48c5860e 0xaf419d48c78542)) (q (w 0x232e029833e9193 0x7ca466c309081e 0x62c0f248cf837e 0x234e0d2827c91a3) (w 0x1d4a46ac3630e15 0x16d246bc8470836 0x2cc0a848d98dca 0x38c0a948db82a6)))) (q (q (q (w 0x117c230882891bb 0x20ac232883c91bf 0x6c40f448df91be 0x5b4112801691c3) (w 0x185e365861691c7 0x23960b982170bf6 0x166a2b6c23d0ad9 0x239e2db85550506)) (q (w 0x14a2474c4c90a51 0x140c25f85850d52 0x8d411346a98b6e 0x23b60eb85a491d7) (w 0x17a2477c50f0a59 0x10dc23d45e98d7a 0x23ce28784f491e3 0x11f247ac25d02fd))) (q (q (w 0xf9c23e48f787ca 0x23ee049881291f3 0x5a47ec09302a1 0x1ed247fc7ef0ee2) (w 0x19ea480c78f0126 0x1ab432849038cfa 0x241e33e8652920b 0x199a484c5d50c45)) (q (w 0x242e33b86678dba 0x18b2319c5d90c65 0x18cc337490d8da6 0x1fcc3b980168c67) (w 0x1e3440880168ee7 0x1ddc3fb8016921f 0x1f3c3b280169223 0x245608781111227))))) (q (q (q (q (w 0x11ea48bc6e10b69 0xf941ef82bb0892 0x111415d491988fa 0x76c2d4491b8892) (w 0x10fc180840e923b 0x1fcc4208918923f 0x1e6c04988149243 0x119c23488289247)) (q (w 0x20bc3f78918924b 0x2052494c465124f 0x184a495c7730112 0x22440b492d8bae) (w 0x22400b492f9222 0x11843f787711026 0x11a44154931925e 0x24c6498893388c6))) (q (q (w 0x24d60a8814f01c2 0x24de40b80930f39 0x118440980930f31 0x11943dc4939926e) (w 0x1194420493b8f6e 0x1de400b493d905e 0x24fe09380168ef3 0xa8c20449418246)) (q (w 0x1b7430f49438542 0x251e4578248928b 0x252642d87bb0b06 0x168a2ecc5d90c4d) (w 0x19724a5c49f0942 0x1b7432c494d8d8a 0x5a4a8c6bf129f 0x1b8a4a9c7b30ec2)))) (q (q (q (w 0x16d430989558d5a 0x18524abc1eb0c27 0x25660f586158bb6 0x2534327495b8cc6) (w 0x257621f82ba8c9f 0x1eec3db83c70f91 0x258636986d092bf 0x5424b1c09302a9)) (q (w 0x259e09289658112 0x1e343d681f502fd 0x248621b892092d3 0x5a4b4c87512d1) (w 0x7d43c8496b824a 0x1f6c3d788f50526 0x259c00b47658eca 0x1d863d987610f6a))) (q (q (w 0x180410c85cb0c31 0x20bc3b8817e8b97 0x259e31d82a68c03 0x25b60b5816d04f1) (w 0x25be24f84a10b49 0x5fa47ac96d11ea 0x23d43c6c8750f1a 0x94c0f9496d84ba)) (q (w 0x5cc2e8860492e3 0x181605b840c8ba3 0x53a4b9c08702a1 0x25de090897581c2) (w 0x25ae3b887ef12d5 0x1f4a4bcc12902a9 0x1dca4bdc7d708c2 0x25f609481250242)))))) (q (q (q (q (q (w 0x4944bfc08702a9 0x49409080169303 0x261648686209307 0x53a4c3c24b04de) (w 0x1b4c33449898246 0xfec4c6c65b1317 0x264634684ac931f 0x11ea2f3c6cd0bcd)) (q (w 0x17544c849939236 0x16ec2db885a9323 0x16f42e0885a932b 0x1eec2df87c8932f) (w 0x226e44d86229333 0xcfc4cdc32108f5 0xa7c16a499d8126 0xa8419082ba933f))) (q (q (w 0x7ca4d0c47b0676 0xdac4214197832e 0x269625f84ac9347 0x269e3ae8795002d) (w 0x2c41cf813d0199 0x1fac3b680168163 0x1db62418854819b 0x26a642985bf10f9)) (q (w 0x222a372c67d0dc9 0x265e4cb88570b7e 0x1aaa4d5c21b04f1 0xf1c3d546ab8bae) (w 0x109441e49ad8f32 0xbb24d7c74910ba 0xbc48842ed89a6 0x237c40b81270682)))) (q (q (q (w 0x54c0a880b308fa 0x8f42c382629363 0x1a6636e86989367 0x38449f49b58d7e) (w 0x24fe0a9815101c6 0x1fdc46f83cf0e46 0x205c049877710b6 0xd024dbc46908c2)) (q (w 0x24fc46f49b985a2 0x214a4ddc7770fee 0xfcc4d849bd8d52 0x26ec1a089bd0596) (w 0x205c049885b136e 0x7224d8c46908c2 0x3ac01681f303ee 0x94405981270252))) (q (q (w 0x215c0a98151127e 0x1fdc46f80931362 0x21743bb8469102e 0x9c24d8c46110aa) (w 0x1d244dbc2890362 0x3fc09481150fae 0x5e413149bb8b66 0x12042a48858937b)) (q (w 0x160c275854b0a9a 0x1afc34f82ef080e 0x6c42ee85d70686 0x18ac31883cf005e) (w 0x1c8c07587d711d6 0x94405981291376 0x16bc0a98151127e 0x205c42d87f711be))))) (q (q (q (q (w 0x215442e877708d2 0x26ee23089b10f3a 0x62c2a4854b1291 0x16bc2ba8853091a) (w 0x21443bb87f70b66 0x9ec3eb49498f76 0x177430f82470422 0x21642a685830d7e)) (q (w 0x1eec39183cf1292 0x94407080b7016a 0x216c2d985af019e 0x53c46f812308c2) (w 0x26ec04789310246 0x205c42e89b10f3a 0x2526234846111be 0x9e413e80b90451))) (q (q (w 0x26ee36286b49363 0x5424dfc9491055 0xd8c37e49c180aa 0xa8419d49c3908e) (w 0x2d40a749c5853e 0x210a4e4c27f138f 0x18824e5c7b90316 0x273e35989cd8da6)) (q (w 0x250c208811508b9 0xa8415182ab055a 0x274e090814e93a3 0x16124eac10f029d) (w 0x12f42ee89d78d7e 0x8140f4852d0c1a 0x9fc290897b0362 0x26f420881c70602)))) (q (q (q (w 0x16bc12880b7016a 0x214049806d0b66 0x118c49c88330ee2 0x24d44df871f07ae) (w 0x22404788ff0246 0x24d646f8949105e 0x1b524ecc3631069 0x276e361859d0baa)) (q (w 0x23fc0918935029d 0x2524044808f11be 0x26fc23189491026 0x27762318812926b) (w 0x20da4efc49f0a41 0xd024f0c8310aea 0x49c00b89e3805e 0x27740a981510166))) (q (q (w 0x26fc4e88949126a 0x26fe11a827a926b 0x24d24eec9610d81 0x20e446f89490ee2) (w 0x7ec3cc49359292 0x914281818b106a 0x174c36786210b3e 0x9bc315862d0bba)) (q (w 0x1d1414482110856 0x3fc094811512f6 0x20ac46f85b30b5e 0x20ec41987b702a2) (w 0x15c42b98831106e 0x261a4a4c9350ade 0x62c3a482890422 0x1e7407f81150fae))))))) (q (q (q (q (q (q (w 0x7540fa81511362 0x2164391817f01ae 0x214442e87bb10a6 0x97c4a484610eee) (w 0x15c42b985b304c2 0x252649a88df0ade 0x1f4a4f2c0cf02a5 0x6940d8820704fe)) (q (w 0x183430f81ed048a 0x226c122461f8b66 0x81c4f4c1ed13cf 0x16cc4d8827b034a) (w 0x8440d889e89363 0x97c4d8897b13d3 0x22404780170246 0x20cc40987b70316))) (q (q (w 0x16cc41888370ee2 0x237c2b785710ae6 0x26c6499893900da 0x12ba4f4c5b313d1) (w 0x1acc347853b075e 0x188431285d30bae 0x175e2d983af848a 0x175c4f5c20704f5)) (q (w 0x244409189e90fae 0x120c0c58089011e 0x1eec4298859102e 0x24e44d8846110aa) (w 0x237c4e8894900da 0x15cc2b8856f1266 0x4a413d45d7926a 0x9ea4a4c8df126b)))) (q (q (q (w 0x20f24d8c08f1306 0x26c4094881708ce 0x27b63bb827b0fee 0x17ec4f7c6cb0b85) (w 0x6cc4f8c1730006 0x153c2c141ab8356 0x27ce1eb85828367 0x27b4112808f125d)) (q (w 0x7aa497c933102e 0x27b631185d50c22 0x91a4fac6d30d65 0x27de2d98537139e) (w 0x18842c183ab048d 0x1acc2ee85d30d7e 0x27e62d985af0d62 0xe9412388af0b05))) (q (q (w 0x16bc4fc85390762 0x25243eb43b18b66 0x1f4a4fcc2070422 0x1dc43f788131362) (w 0x20e24fdc46108c6 0x20ec418854d0ae2 0x39c0a749fd93c2 0x26c2500c12313ff)) (q (w 0x273c12542218442 0x1eea4d8c5b30a6e 0x15bc42c857313f2 0x1acc369868a939f) (w 0x280e014814e93f3 0x20c2502c12311fd 0x27ea503c8390ae2 0x33c05a89b10422))))) (q (q (q (q (w 0x204c044808f11fe 0x26c60a7846108c6 0x282641c856f106d 0x282e3db8577106d) (w 0x170e2e285c30005 0x5a2e2c309067d 0x1b52506c0e901ce 0x4540a848b19162)) (q (w 0x28460188340941f 0x1816091860502a9 0x552509c54d0a71 0x48c4884a1593c6) (w 0x9244578584942f 0x7260ea81c8915f 0x183a50cc02d02a5 0x28763168a1b8da6))) (q (q (w 0x7ca508ca1103e5 0xe4c22e41c98392 0x28864f188fe943f 0x288e0b4816b03e5) (w 0x6c43d541c98392 0x4a42064a258fca 0x28a61de8582944f 0x28ae2d9821104e5)) (q (w 0x18d2516c18b03d9 0x14042cf45db8bb6 0x123c215828909ea 0xb44417883b0e8a) (w 0x18d623085af0686 0x204a517c54d0b39 0x48c08a80170c6a 0x118423185d713a2)))) (q (q (q (w 0x204a31ac8df0a5e 0x16431a88df060e 0x5ac23084630bae 0x54431585dd0d9e) (w 0x18d6067814e8c57 0x75c29b848109e9 0x62c18381c513fa 0x24e440981df03da)) (q (w 0x118c2eb85b311be 0x9940d2816b08c2 0x18b42e9860f0422 0x1b431785d50d6a) (w 0xe02315c62b00aa 0x103c1c9814f016e 0x204c183862d8822 0x28ac07f88df0fde))) (q (q (w 0x118423185d70c56 0x53a315c52f034a 0x4a43164a31816e 0x1fbc40987d3060e) (w 0x118423185d711be 0x28ce06781548c5b 0x18ae297862b0c59 0x71451ac093067d)) (q (w 0x75c316826500b2 0x1edc2bc848f09ea 0x204c183882f02d6 0x1184231852f13a2) (w 0x28de2eb862b11be 0x3407389630389 0x104420783930702 0x123c27a81d7146e)))))) (q (q (q (q (q (w 0x1edc18382650af2 0x274441788130c5a 0x175c297862b11be 0x18ae0b5846108c6) (w 0xdf419f808f1261 0x28de2eb83070822 0x23fc51cc08f067d 0xc1c51b80590246)) (q (w 0x118c2eb8813106e 0x18ae46f84610c56 0x1e24183848f09fd 0x12ba51dc82310da) (w 0x1a243cc8a3d8316 0xaf401885dd03e6 0x23c2cf83430d9e 0x25ec3a288ff0512))) (q (q (w 0x48c08a81270826 0x140420884090252 0x13fc27d84810a8a 0x28ec41d8813060e) (w 0x282c25188df13a2 0x118c2eb85af13c2 0x1662344c62b08c2 0x177420786cf0826)) (q (w 0x14dc49886b10246 0x1edc1a18211011e 0x128c2bc84b513fa 0x13ec240848f0a02) (w 0x204c316830709fe 0x16bc41787711076 0x18ac23084630bae 0x118e4e886890a5e)))) (q (q (q (w 0x18ae0b7849b091d 0x1662316c08f02a5 0x118c46f46898856 0x1ac610389e688c7) (w 0x274602c805b09fd 0x279e1838933102d 0x205a4fec1a504e1 0x28ee23189330c5a)) (q (w 0xd0a51fc3071471 0x24cc40b8a41860e 0x24442eb8149005e 0x118c46f8123024e) (w 0x2916183833e9487 0x49c4888a431475 0x28ee46f84630246 0x13fa521c35510ad))) (q (q (w 0xec2523c05500ae 0x292e1088a498a9a 0x24c4526ca310821 0x24cc40b808f060e) (w 0x28ec46f84630bae 0xe0451b8816949f 0x1fdc0aa80b71266 0x103c1c98a4f08c6)) (q (w 0x279c46f8a3b0822 0x118e2eb846311be 0x175e40b84611025 0x279e49988df060e) (w 0x161251bc3631041 0x143c27b4a3b897e 0x29462a58536949f 0x81c108827b0fa9))))) (q (q (q (q (w 0x29562a585a294a7 0x91252bc54b0b4d 0x15cc42d4a59930a 0x15cc3db4a5b8f76) (w 0x296c230883914bb 0x29864ec86fa94bf 0x2702531c2110a75 0x15bc24749c180b2)) (q (w 0x15e42474a658ae2 0x10ec4ae448f8aee 0x299e4a0841092bb 0x28b22ebc9330bad) (w 0x11844884a2d8b66 0x175a534c02f11fe 0x49c0918a690686 0x237c4f3815102a6))) (q (q (w 0x29360918a4c94d7 0x279c2eb808f1262 0x15aa498ca6b11be 0x286c35949e78732) (w 0x14d42808a5494d7 0x29b62098a5694ab 0x67234fc6ad0d3d 0x7ca537c1f3005a)) (q (w 0x29ce0e48a7180b2 0x9ba53ac3230b51 0x6c42744a778422 0x29ee369869a94f3) (w 0x152c2d24a7d8c42 0x10ec1bb840894ff 0x2a0e19f85d69503 0xc243028a6902a5)))) (q (q (q (w 0xd0454188df0bae 0x10140a84a698bae 0x29a646f8a8314d2 0x2a0e2ba848d0a91) (w 0x2822542c48309d5 0x1a72543ca070906 0x139435ac6b50d8a 0xbbc1b285010a6a)) (q (w 0x2a26207840d0b52 0x2824543818b1361 0x20cc4158a5f140e 0x48c49989391262) (w 0x2243b8808f002e 0x237c3f78a690bae 0x297e2ed826c9363 0x53a543c4d30a59))) (q (q (w 0x124425d4a0d941a 0x20c42ba82cb09a6 0x20d430f81810316 0x27cc35f83630bba) (w 0x24cc49c806d0b5e 0x5c09189311066 0x20ac0448771011e 0x29a42eb80850df6)) (q (w 0x1fbc417895d1362 0x1eda30fc46311be 0x48c30f8a0d941a 0x2243b8808f002e) (w 0x29a42eb88df0fde 0x120c17688308c3f 0x5e4544803f0a3e 0x15ac41b82bb07de)))))))) (q (q (q (q (q (q (q (w 0x169c19c837d06f2 0x187c207840d0b52 0x24c441989b10afa 0x48c48f8085105e) (w 0x2243b8808f002e 0x237c23187ef14d2 0x12ea30fc0ed0bae 0x169c231491f8302)) (q (w 0x276401f82ec9363 0x26c421d895d07de 0x3b446f808f08c6 0x29a42eb80850df6) (w 0x20ac30f85710a96 0xfe41887ef105e 0xce4165895d081d 0x20bc2318831007e))) (q (q (w 0x1dc404780170246 0x1fbc53485d70112 0x293446f403f91be 0x2243b8808f002e) (w 0xbb653487ef0bae 0x7a44d8ca1b0d35 0x27ea4ecc5b309d6 0x24cc49c81b1138e)) (q (w 0x48c49888331056 0x2243b8808f002e 0x237c3f78a690bae 0x28b43588a8293f7) (w 0x20dc505837d0316 0x237c03685b30906 0x24c441989331272 0x1dc40478017105e)))) (q (q (q (w 0x1fbc53485d70112 0x27ec01f861f0a96 0x183c5168a0c8c3f 0x187c275869b0ba6) (w 0xfc17682ef13f6 0x24e4498883300da 0x23c00b81231266 0x29a42eb80890ee2)) (q (w 0x25d201fc8df0fde 0x23c00b82ed8246 0x29a42eb80890ee2 0xfc38f88df0fde) (w 0x187e094827e807f 0x2222358c12904f9 0xe742d4477186c6 0xa8415184109267))) (q (q (w 0x283607f814e93f7 0xeac541854b0b05 0x188c1228249040e 0x18442ee85d50d7e) (w 0x25ec0d88a2d0c1a 0x15ec42d892f06fa 0x214403685b30b5e 0x1ddc00b893110aa)) (q (w 0x22423087f7011e 0x8fc25188df0bae 0x11a453489390316 0x120c1d7492f807e) (w 0x24bc2b789cf10b2 0x29a449c85b30316 0xfc230885508d2 0xbbc4ec43af9262))))) (q (q (q (q (w 0x48c03683650822 0x15dc42c848311be 0x1eec110897b0362 0x2240478017075e) (w 0x21543fb87770bae 0x29a449c893108c2 0x7a2497c03f08d2 0x25ec0d8806d0b66)) (q (w 0x5c1d787bb0442 0x1ddc2eb8089011e 0x24c423088550fee 0xfc2348a691272) (w 0x19263658648939f 0x139c29a850114fd 0x183c2e9869b0d66 0x120c0d8892f139e))) (q (q (w 0x15dc110885912f6 0x215423183af0f76 0x5c23489391262 0x11843fb808f0eee) (w 0xfc53485d70112 0x48c4e389488443 0x1fdc0478777002e 0x237c53485d70112)) (q (w 0x12ea1d7c03f08c2 0x16144ae84bd0596 0x6042a583ab0b4e 0x8444f483b1048e) (w 0x1afc31183af12f6 0x183430885dd0baa 0x1b423185b30b5e 0x216442a84691272)))) (q (q (q (w 0x214449885750922 0x1fdc3bb857110b6 0x1eec46f8a690bae 0x118411088530af2) (w 0x1b42d981e9007e 0xfc53484691272 0x6c41d7897a8443 0x11a449c893110aa)) (q (w 0x88401f846114d2 0x8862a68826807f 0xeae0478093134d 0xeac3cb808d0199) (w 0x53c02989230246 0xc1c20843af82a6 0x175e04788dc88c7 0x167a2eec5af1475))) (q (q (w 0x23c19e460d8a06 0x1ace172847c8c47 0xaec1c8839308ed 0x13ac19a84ae8eef) (w 0x174c2ea869b0d1a 0x6c40f6860f0c22 0x1a3219ac5b30906 0x10d415d45d38d8a)) (q (w 0x1a361cb82ba8bab 0x79234dc4d70a59 0x237e12488dd9136 0xaea497c3e30575) (w 0x2734334493185ca 0x24e621985d48cd3 0x160a4a4c9590d91 0x2614123497b879e)))))) (q (q (q (q (q (w 0x273652a84e4930b 0xfa4e7c1c103e5 0x2241a049e988fa 0x2936202847a9437) (w 0xd0a52ac69f09d1 0x62c3fe4a698126 0x62c4a485dc9507 0x119447f49498b66)) (q (w 0x1c4400b4a898ee6 0x8444c247118e36 0x8124c2c5b31456 0x226c1244a8b82f2) (w 0xc4f7863a9137 0xdc01989ef854e 0x3c407a80c1017a 0x83c4f840c182ae))) (q (q (w 0x1ec0a84a8d8412 0x1bf41aa8846951f 0xad41f8847c9523 0x11944094a93855e) (w 0x28aa54ac925102a 0x2cc0a94a2b943a 0x20bc234881a952f 0x33423488fe9533)) (q (w 0x2a761aa88349537 0x168a54fc3e308f9 0xe442044aa18732 0x1fbc23487ea9547) (w 0x207c2348832954b 0x1e5c2348798954f 0x20d423488209553 0x2ab6174847c9557)))) (q (q (q (w 0x2abe3e984650fa9 0x2ac641481090e89 0x2ace41884651085 0x2ad63cc84650f35) (w 0x2ade38f84650e41 0x2ae641a8465108d 0x3aa246c49b0919 0xb941694abb816e)) (q (w 0x115c15a8458957b 0x1166183833a88af 0x1eb255fc4370b4d 0x172c0b94ac18b4e) (w 0x1044190840c8b97 0x16d445985829587 0x11d2562c54d1167 0x262c36f4ac7916a))) (q (q (w 0x2b2e2da83f91593 0x2b3622f85bb0832 0x91a567c03501e9 0xdac10883fb0cd2) (w 0xbdc4f74669851e 0x16c1884ad185e2 0x1482569c40d0812 0x13cc13f4521864a)) (q (w 0x139256ac1290822 0xd9c4f74ad78a06 0xf7c15d4ad986da 0xf744974adb87ca) (w 0x14b40ed8520925f 0x2b7611c82788a43 0x232a56fc41907f9 0x242c23a48cb80b6))))) (q (q (q (q (w 0x18dc326490b87f6 0x193600182ff0b9e 0x1bba570c51509e9 0x1ec0a54ae386c6) (w 0x17662ec866095cb 0x143c3d64ae7848e 0x2ba62de85b70f4e 0x229e32e88a708e9)) (q (w 0x143c575c3510f4d 0x1982576c4190f5a 0x16d2372c5b50dca 0x10ac5634aef8dbe) (w 0x238c0eb81c495e3 0x1b443698aee95e7 0x2b1a57bc59915eb 0x1b4c36f4af98832))) (q (q (w 0x190c1534afb8da2 0x106445885988c87 0x152c2b087ad15fb 0x2bb6576847495ff) (w 0x90e25782430771 0x19f436e86910cb2 0x1e7233dc67b0cee 0x25543474b0188ee)) (q (w 0x1e9c25f84a90b6a 0x12a445b85848d1f 0x22de3d187a7097e 0x151c27f805515e5) (w 0x1e5416a833a92ab 0x2c0e33e866095e7 0x2bee2da8afb0b3d 0x54c32e80cf0771)))) (q (q (q (w 0x119c2da86e10d8a 0x2c160e188e28dc3 0x2554370828f0f22 0x1e543ae854909fe) (w 0x2b62583c5770f1e 0xd141a582f701b6 0x198419b83b9076a 0x2364036867d0ca6)) (q (w 0x1e7c3ad87930dc2 0x9fa329c4670586 0x1b8614787911306 0x2c1c2a384ef0ca6) (w 0x26b457f85770f1e 0xb0c28087950eba 0x11da57fc7ab0f32 0x169a583c399073a))) (q (q (w 0x13fc0eb85231236 0x1c4c1ef847c9613 0x2c2424088b69617 0x2c2615a87950f42) (w 0x2c140e289d102a1 0x25562a484ff12aa 0x19841dc80d71615 0x119c16188d90cfa)) (q (w 0x151c27786e11617 0x2c1c584851312aa 0x2bfc3ce87ab0586 0x1e5c3ca87990ade) (w 0x1e3c3d1879b15e6 0x1b9a370c75d0aee 0x16d413989558bb6 0x2c3e1de847c961b))))))) (q (q (q (q (q (q (w 0x15bc57f879d0dc2 0x1e8c3cd8af30f2e 0x1b863ca875d14ce 0x1eb42a5850115f9) (w 0x15bc3d58b010ac2 0x299e1ce83990f36 0x299c579c9ad1601 0x299e2b78399073a)) (q (w 0x1d7400b80b9138d 0x15c0a849c78f2a 0x13b44e389d115fb 0x2c461a8879695ff) (w 0x13b45338aff0a91 0x18e43144aff8dc2 0x16d412386e70c53 0x1e7258ac0d71627))) (q (q (w 0x1d744a04b1788fa 0xa2457d49418f2a 0x15244718791051e 0x104c21e839d0e72) (w 0xef45794b198f2a 0x2c644a0840c95e7 0x2e42a44b199552 0x1eb421d8561081a)) (q (w 0xc1c18680171632 0x13b42bb878f15fe 0x14043ca875d0dc2 0x2bfe51c87968dc3) (w 0x1e743d38a391621 0x2c6e144826e9633 0x45436786890e71 0xa3c2da86db0dba)))) (q (q (q (w 0x1eb428081290f22 0x10341838aa91602 0x15841ce8a670812 0x15dc3c7854b0732) (w 0x1a26071814e8733 0x71436dc21f02fd 0x1e843ae854709fe 0x1e42533c513000a)) (q (w 0x194c1478b1d84f2 0x1e5c533854909de 0x15dc3c787a31472 0x15bc1cc89ad1632) (w 0x1e6c3ce86e10f32 0x299e01781528ca7 0x1bbc0408b1f8682 0x1c4a590c7a706c6))) (q (q (w 0x1d7436d4b238bae 0x2c545914b258f42 0x2c943c8828f164f 0x15241038b210a26) (w 0x1e7432984ed061e 0x1e3c00282b50f2a 0x1b841cc87990aee 0xb0c57f4653956a)) (q (w 0x1eac3cc87a31612 0x194c37083990ade 0x1d7436d854895ff 0x1a2c12146db8f42) (w 0x13bc13c42438cb6 0x144c36d85470d17 0x1e441478b0a8db7 0x2bfc51c87970db6))))) (q (q (q (q (w 0x1e642bb878f0f46 0x194c3cd86e10732 0x54c01280fc8db7 0x11dc1cf802581c6) (w 0x1b6c1de83cf0e26 0x1b842b787ab0f32 0xeac58f46538ca6 0x194c1878007000a)) (q (w 0x1b8400282b50f2a 0x13fc13a81c48ca7 0xa2458e46db8a8e 0x1b7c12185b495ff) (w 0xb0c2cf86d10da6 0x13bc57f8a390f2e 0x144c36d85490902 0x1e7401f89ad1632))) (q (q (w 0x10f421987ad0e72 0x10442048a810826 0x143d185010eba 0x15bc3cc85770f1e) (w 0x90e32986e10732 0xee2368c3bd08ed 0x1c4c06b8159114e 0x104c21e86890e72)) (q (w 0x1a263c78129081a 0x194419b806d127d 0x16d438986e30d5a 0x1a243c8828f162a) (w 0x1e3c3ca875d135a 0xf7c38946518f32 0xa3c11b8b150746 0x10340948791044e)))) (q (q (q (w 0xb0c328879d0866 0x15243cb8aa9040e 0x90c17784ed060e 0x1e3c3cc83990ca6) (w 0x1b8400385770ade 0x89e2ba875d0f46 0x1eaa11bc6290495 0x89e1138ae90ade)) (q (w 0xb52121c0850ddd 0x1e721ccc33b1472 0x1e5c1a883a388f6 0x1e9c19283230732) (w 0x1e5411382bb0a22 0x1ce2113c5750f42 0x4ce07f81330286 0x19ac576859f07f6))) (q (q (w 0x1b7436286770d9e 0xb0c1da86590cba 0x2c843cb46518f2e 0x1e42329c7a706a2) (w 0x1b2c31d46898252 0x154c24482a70d02 0x1a4445584a9069a 0x198436e867d0d7e)) (q (w 0xb0c25f83b50cb2 0x1e843ca87768c77 0x190433a86ba8cb3 0x12a2330c2a70ab2) (w 0xd1c31d46ad897e 0x18f631e82a68c77 0x18ea36dc085067d 0x1eb43cb8aa915e6)))))) (q (q (q (q (q (w 0xc8c28a83250732 0x1e543cf875b0f26 0x2ba43cc87a309b6 0x5a31dc7a70f56) (w 0x75c27f830b0ca6 0x148a329c7950eba 0xd443cb86530b4e 0xe4c58087a70f42)) (q (w 0x18ec15d837b0722 0xd9429787950f42 0x15d411385450a7e 0x1541a1463b8ade) (w 0xb5400b830b09fe 0xfe4177839885ab 0x194e32e86c50cd6 0x194c1db80d71645))) (q (q (w 0x1e3c3ca875d05aa 0x106432884190f32 0x1e643d18501135a 0x2ad458087ab15d2) (w 0xe541c883930f36 0x1eb415d837b06ee 0x151431d850f0a22 0xd942ba85770ade)) (q (w 0x89e3ca87a1044e 0x1a2216ac89d09f5 0xc0c1cc437b851e 0x18ee5888795072b) (w 0x1022328c3950575 0x1e9a329c305086a 0x1904153463b8c76 0x197637185b48c83)))) (q (q (q (w 0x12a4257819f099d 0x19be33e866e899f 0x16d2344c12d0821 0x75427d46dd92aa) (w 0x1a3e34787a28dbf 0xd02370c69b0f4d 0x1a3c15e83630486 0xa3c3c842438f4e)) (q (w 0x13d402e830e8d1f 0x4cc2ce46e389ee 0x19ac36a847515be 0x9ba099c4190cf2) (w 0xc2c16a46dd8dba 0x2314219879c85ab 0x1dde3cc8ab508c2 0xfea49fc0ff07f5))) (q (q (w 0x11f24aac5b51592 0x2852540c47b072e 0x2c1413a82250756 0x13dc27a854900ba) (w 0x260c047834084eb 0xaf41cc84f304fe 0x9d42408547116e 0x1e543ae828f0f22)) (q (w 0x1e9c58885770f1e 0x89c2b787ab135a 0x271a13aca810f3a 0x152402e8207164e) (w 0x90c24084f709ea 0x2c442bb878f04ea 0x1eac540879d0f4e 0x90e11387990ade))))) (q (q (q (q (w 0x90a13ac11304f5 0x15bc11387a10d36 0x12044cd84f48487 0x246c2d1475d916e) (w 0xb0c587875c916f 0x1a6c3d189838f2e 0x1eac3cc82270ca2 0x1e5412182bb0ade)) (q (w 0x1a6c31d499b8f42 0x90c15d899b0f3a 0x15bc11387950f42 0x2aa43bb86508487) (w 0x260a31dc7950f42 0x1e8458382bb0ca2 0x1eac3cc87a30f2a 0x89c31d82430ade))) (q (q (w 0x89c2b787a10d36 0xe7409987ac8eef 0xaec3cd85610742 0xd443cb8303060e) (w 0x1e8445586c30d8a 0x1b84177854b0f2a 0x13d43bb879d135a 0x89c3d082430a7a)) (q (w 0x18ec2b787ab0f46 0x4cc2de86e08267 0x89c3d0856f0f56 0x134429641338aea) (w 0x53c02981528487 0x18ee4a883b48743 0x4ca361c6e50769 0xa9431546598cb2)))) (q (q (q (w 0x12360b7848c8c57 0xdfa0cdc1690335 0x12842b5437f8546 0x12460b784908ad7) (w 0x8a2169c29f05a5 0x5ac0e2422982da 0x71e0b581c6838b 0xe02187c2a1061d)) (q (w 0xa8c1c143818546 0x6760b4819c8707 0x15b22b4c4a10ad1 0x5ac0e5456d8942) (w 0xc4e15083128397 0xc4228fc49f0a3d 0xa8418a43118542 0x136624e84d8862b))) (q (q (w 0x135a291c49f0a45 0x5b447544d7893a 0xeae04483aa8d8b 0x2992370c4a113cd) (w 0x5bc247477782de 0x23ae14f8abc891f 0x22aa1bdc29306f5 0x125426648ab8b7a)) (q (w 0x156624c8558899b 0xbf217fc29905fd 0x12642ad42fd8532 0x155e24c85568ab7) (w 0x85a10cc1650431 0x125c286421782ca 0xdd614d83748a1b 0x64a1b9c29b06e5))))))))) (q (q (q (q (q (q (q (q (w 0x5840c8419382c2 0xb2614b82c88323 0x1212243c167090d 0x59c244448582ce) (w 0x260e2df89f28913 0x2b7a4cdc087139d 0x16f447449c788be 0x1d9612c876491d3)) (q (w 0x17124e7ca2314dd 0x59447245c58112 0x279e147824891cb 0x261a326c2990c99) (w 0x58c0d54987851e 0x27ce14c8ad08357 0x2b6250ac45f15f1 0x117c4854a238536))) (q (q (w 0x299615789a09217 0xa33dc5b30cf5 0x173c00145cd8b9a 0x171e2e380028b9f) (w 0x5ca001c5c90005 0x17f40b945c98bf6 0x17f62ff81728bf7 0x68a0b9c60302e5)) (q (w 0x187411941a38c16 0xa9e31f82a68467 0x8ca2dac6e70b69 0x19f42f942338da6) (w 0x17de33e85f68be7 0x68a2fac6390be9 0x1b2c34041a38c72 0x180e36586448bff)))) (q (q (q (w 0x181a2f7c6cb0bdd 0x1b342e346078d96 0x17ee36685fa8b8f 0x17f22f0c6bd0bc1) (w 0x1af431e45fd8d7a 0x187635186828c17 0xa9a001c6a30005 0x19d42f642a78d46)) (q (w 0x18e633a86468bdb 0x173231ec6750cad 0x19d432045cd8cea 0x173e31b85ce8c7f) (w 0x5a0b4c169002d 0x5bc00b417782ee 0x5ae0b5801682df 0x5a0b6c16d002d))) (q (q (w 0x1d9c00b417582ea 0x19063be80168c6f 0x5a322c789002d 0x1cdc00b46478f0a) (w 0x19d63c580168caf 0x5a33ec781002d 0x240bf40178dda 0x3e007817e8013)) (q (w 0x5fa009c01302fd 0xa74243417f8ed2 0x121614e8484890f 0x121a244c29d0911) (w 0x124c24244878926 0x12262498488890b 0x1232340c7f90ef1 0x126c2484683854a))))) (q (q (q (q (w 0x1a8e15287768923 0x5ba247c2a5091d 0xa5431b416f854a 0x5fe3fc817e8c6f) (w 0x1912320c7fd0c81 0x201432346459012 0x195e3a086568c8f 0x19f233ac80d0ce9)) (q (w 0x1bdc00b467d9002 0x1af614889b6802f 0x2992365c5bb1429 0x119433446cd856e) (w 0xf2c1e0863e8cd3 0x18ee31d88aa8da7 0xb0c34d86d10eb9 0x1eb43cb85b70642))) (q (q (w 0x1e6432887ab09ea 0x14fc2b78545116e 0x1e543d18659056a 0x15d409982270f42) (w 0x14fe0ed89de844f 0x1b1232cc1091635 0x240b646e7849a 0x112c23d46ed801e)) (q (w 0x1d76209847a8e6f 0x2b2a3b3c98b15dd 0x2774455476985ea 0x130c26288bc8eef) (w 0x53c01480ea8ef3 0x1640e3477d82a2 0x1e161d583408f03 0xeda30dc5cd0c35)))) (q (q (q (w 0xe623c4c58312a2 0x2a0415d478b8602 0x161245bc7950f42 0x3fc1fe866b1142) (w 0x193e327833692a3 0x544067806d0772 0x11f41de8951029e 0x1e9c25f8413156a)) (q (w 0x1eac3d083250d36 0x1e943cd82f50ade 0xe643cb82c3044e 0x1e643ca88b70642) (w 0x1a6a113c47b0f46 0x1eb43d389518a32 0x1eac3d085b70b7a 0x11ea4dbc8b70ade))) (q (q (w 0x26dc11389dd886a 0x3fc0a84227916e 0xc4a4efc06d136f 0x28561a0833b00ae) (w 0x27ba532c53f0a59 0xdfa537c2c5057e 0x2c543c74ab5816e 0x71a55ec2070446)) (q (w 0x244d34ac980aa 0x804568c00f0026 0x288a56cc7a104ba 0xd543cb4adf857e) (w 0x2bb6003812e95d3 0x1e943d3850315f5 0x2be63b383fc95e7 0x89a57dc04d05f9)))))) (q (q (q (q (q (w 0x26341db42278aea 0x1e22580c3fb15ff 0x97c568478981ae 0x13742cc4b058f42) (w 0x13764b083f90a6a 0xd02583c905066d 0x15c0028b09933e 0x14c41fd4b0b8626)) (q (w 0x13d2588c59d0cb2 0x44c3c84b198a02 0x2c760eb85229637 0xeda590c4f509fe) (w 0x276c2c14b2381ae 0x143431f86a093b7 0x17ec34a84cc964b 0x140448b088bf7))) (q (q (w 0x2c2603f81528d2b 0x120c45589b515ad 0x28e44d349b58a9a 0x54a593c4071196) (w 0x142445e4b2981d2 0x3fc31a4b2b8a16 0x2c861838b20965b 0x2c4621281091621)) (q (w 0x2b424f5c0ff13d5 0x104c2d44ad18f42 0xed419783f8965f 0x245c577894d1316) (w 0x2cce10186ee9663 0xd4459ac7a706a6 0x2cc61b58b30966f 0xaea59ccb370f39)))) (q (q (q (w 0x532227c44f08a2 0x2a8259dc0ff00da 0x140c2cc4aa1872e 0x16740e9850c967b) (w 0x574599450d8b32 0x2cfe24285369667 0xcda5a0c25d15a1 0x2d0e16283b9003a)) (q (w 0x1ea25a2c48b09e9 0xdd25a3c7a30aea 0x2d261da83b9014e 0x10c25a5c1150819) (w 0xdca218c60b0ce6 0x2b629b8535015a 0x13d2305c6850909 0x1692339c511060a))) (q (q (w 0x1a842864b4d8a36 0x153459e450d8c7e 0x2d3e186840e8d43 0x122c5a283210dc5) (w 0x2d4617488ee8dc7 0x2d4e20780bb0701 0xad421a83050ca6 0x35c2bb878e8ca7)) (q (w 0xef41f283b90e26 0xb0c48b894d08fa 0x89c3cc85750f46 0x22ca5aacb370f3a) (w 0x15345abc47d077a 0x1e743d587a916b3 0xed25adc7ad166e 0x2d545ad4b5d8586))))) (q (q (q (q (w 0x2d665ac87ac96ab 0x1e025adc2c30771 0x2d7e13c827b03aa 0x134c5324abd957a) (w 0x2d4423e4b61855e 0xf0416289f296c7 0x53c06783b70776 0xfec1fc80ff0206)) (q (w 0x245c577894d1316 0x1eac3ad879f06d6 0x1ce43cd879905ae 0x104c48d844d086e) (w 0x2d543d0879508f6 0x2d963d48b370f3a 0x3405d8311081d 0x2d6a5b3cad30702))) (q (q (w 0x15d40a787a3019e 0x25344c583fd01fe 0x1e9417a891715de 0x11f45b183bd0f32) (w 0x11ec21b879b0826 0x2cdc3ce8b65044e 0x2cdc58b4b5596aa 0x15d451d87a2966f)) (q (w 0x245c4508b650f56 0x2d5459b83bd0f4e 0x2d2e1b28b4a96ab 0x10f6220843d0575) (w 0x13d427f83251639 0x2bac2878242963b 0x15c45aa4aeb96aa 0x2d962ca84e496b7)))) (q (q (q (w 0x103c1b282ef0a6a 0x10ac39c8115081a 0x2dae036815096d3 0x103c1b282ef1399) (w 0x98438949cd881a 0x2dbe288852c96db 0xf861f483e10575 0x10325a9cb530811)) (q (w 0x2d9405641198232 0x2b626782c3065e 0x16a2267c30515c1 0x2e41144ae18a2e) (w 0x2dc613c8b6584fa 0x2dce48b89bb0a69 0x1e845bac9dd125d 0x2d5459b879b0f2a))) (q (q (w 0x18d41dd4b379672 0x3fc2b887a30586 0x2364581866f07f6 0x2cdc20c836b16aa) (w 0x1e643ce87ad0f52 0x2ce4575879c9673 0xb0c23683b495d7 0x2c0c3ce879906d6)) (q (w 0x1e8c3d48b3711b2 0x12f44774b7795d6 0x841a884ad0f4e 0xf141df80a313e6) (w 0x2cc41fd83f90776 0x1d6c3cf836b0586 0x174c46c866f1606 0x863d48b37122e))))))) (q (q (q (q (q (q (w 0x1e62598c56515a1 0x2bac3d18b770042 0x11da010c79d1672 0xad445b4aeb8826) (w 0x104c49f4b398562 0xeec0678477029e 0xb0c46c8b030cde 0x2cdc1b585710f46)) (q (w 0x1e645aa80210f52 0x1da41b587988043 0x10643d287a9127f 0x843ce87ad166e) (w 0x13942808b2e96ef 0x15c43d1848316f3 0xbd43d48aef14f6 0x2ddc59b80210f4a))) (q (q (w 0x1e943d4893f16aa 0x1da249fcb370042 0x24fc3d4836b15d6 0x1e6401087a5166e) (w 0x24fe1b58b5c8043 0xef446c8b030f32 0x2d6c3d187a90042 0x1b9449f4021966e)) (q (w 0x2cde4dd891695d7 0x865aa856f0041 0x17225aac2890f21 0xbbc4644b5b8bfe) (w 0x2c461448b109193 0xfe25aec08502a1 0x253c33383b51192 0x2c7415a8b529193)))) (q (q (q (w 0xe445a94b779642 0x2cb41fd4b7b918a 0x2df6581866f076e 0x1ce4377811516b9) (w 0xe625bfc15902ba 0x23125c0c33b05ca 0x2df446c4b838722 0xc045a94b7d86d6)) (q (w 0x2e1e18182ba970b 0xbfa5c4c1d70389 0x156a5c5c9670c92 0x2e3629a853b045e) (w 0x2c8a5c7c5170b49 0xad45c24b238792 0x2e4e0428ae29723 0x2e5656383c916d9))) (q (q (w 0xfec02583571715 0x2dde1838b76972f 0xf141df8b9707f1 0x1e9c5778b7d1316) (w 0xdac01087930f3e 0x13d42898b04972f 0x2e6e56c87129733 0xfe4335894d1646)) (q (w 0x1e843518b9905de 0x2e5c1b585730f1e 0xeea5cbc79909b6 0x259c2e182c701b6) (w 0xfe410982f305f6 0x262c1e283bf0a76 0x2bbc5be894d1376 0x2e5c3d28483122e))))) (q (q (q (q (w 0x1d6c3c9879f06d6 0x15cc3c785710f46 0x10f42074b978f32 0x2e545bf8b6c9733) (w 0x1e6c3cc80210f2e 0x2db63d4879d172e 0xedc1da80230591 0xaec28a85a88593)) (q (w 0x166418f850c972b 0x143644e84fe863f 0x2a841f54b978616 0x2e0a5cec50f16a2) (w 0xb2c19d4b83872e 0x2c9e05d8b26973f 0x2e8618388c5081e 0x1e9a454c8a908e9))) (q (q (w 0x2e8e45686bf1476 0x12fc5d2c8ad13ad 0x2ea61588454974f 0x12aa5d5c5850f55) (w 0x9e2262c4c5030e 0xdac4644bad834a 0x2ebe28785a49193 0x15440b981cd1681)) (q (w 0x16142c1863f0992 0x1c4c1ab835d0366 0x2b1c35f879b16fe 0x1e7c3d388ad16fa) (w 0x843cb875b0f26 0x2cce5998b9a8367 0x1ea40d988b508ea 0x2db44d687990f56)))) (q (q (q (w 0x12c447741b38f3a 0xac0cd48b58c56 0x18fc35d85569683 0x1a36190868c96db) (w 0x25b2361c2bd0d85 0xe345b64b7d83fe 0xc2c19f4b7f8462 0x167c5bf85989737)) (q (w 0xdf4095841096ff 0x2ec6191852c8257 0x2ece15d84d514c9 0xaea1cac2af0729) (w 0x2a862878b511542 0x2ed615782b507d5 0x14fa5dbc05b02a1 0x232c0a8453f8646))) (q (q (w 0x2ec65d88a649773 0x2e9229fc53f0d35 0x1e8c3d384bf135a 0x2eee2b787ab0aea) (w 0x2ccc2b789ad158d 0x6ce3ce81b31776 0x1aea599c3190c99 0x12f45324bbb8c7e)) (q (w 0xcfc15e83010952 0x104c5d04bbd8682 0x2e8601087970366 0xeda5dfc6bf0b05) (w 0x15345df894f0c6a 0xd943cc85710f56 0x1e6c2098115081a 0x106421587390f52)))))) (q (q (q (q (q (w 0x2f063ce87ad0366 0x2bbc53d89f516d1 0x103c18387a50906 0x104c2158739022a) (w 0x1e740d984190f36 0x2f025b4c0210f2e 0x1ea45b487a308da 0x2da63ce81b30f5a)) (q (w 0x1e125e0c37d0231 0x2c0c5a583b5057a 0x2da45e0879911b2 0x10ac39c80210f2e) (w 0x1e743d684190f36 0x1e7423681b30826 0x2141a047858366 0x2cbe2878b2e96d3))) (q (q (w 0xb225e1c6bf0afd 0x1ada5e2c9670c06 0x1b945e24bc79606 0x1e4c3cf87a706ba) (w 0x143c2d44bc58042 0x2f2e15e8b689793 0x2c0c1b183b50dde 0x1e5c59787a711b2)) (q (w 0x1e740d987850042 0x1e6c3d4879906d6 0x2f3628c85a8965f 0xed44a78a57177d) (w 0x104c5e68a15057a 0x128c5e285710f56 0x2cbc0d98417082a 0x1e643d4879b06d6)))) (q (q (q (w 0x843cb879d0f0a 0x2de417d85ce977f 0x8c16080a50c86 0x27d41db83b50a76) (w 0x23645778b0314f6 0x1e945df87a30906 0x1d6c3c9879f165e 0x6cc20a84170f0a)) (q (w 0x1ea43cc836b0f3a 0x6cc3ce846d0f36 0xeaa597cba1014b 0x26e44a04b798246) (w 0x104c1b2840d16f2 0x29401087970366 0x1e5c5c987a69283 0x66c25d4b938042))) (q (q (w 0xde415d84d31743 0x2de420683ab011e 0xc041a087a10f2a 0xd042bc8b930676) (w 0x2940d984130f3a 0x1e5424880210f2e 0x25043cc86c3165e 0xde42b889ac86f3)) (q (w 0x14b43d343798f3a 0xaf425484bd0a4e 0x2de427283410a02 0x2bbc48b8a7b0ba6) (w 0x231417787a50906 0x6cc2098409081a 0x1e8c05280210f2e 0x2732361c7a906f2))))) (q (q (q (q (w 0x2bbc53d89f5164e 0x1b0c59787a50906 0x2943c281b30826 0xde43d180210f2e) (w 0xad428f40a58f52 0x6cc20985a686f3 0x152c45941b38f0a 0x2940d9855d0f56)) (q (w 0xb341a041b38f0a 0x6cc2b789ac859b 0xeda052c79d014a 0xdac1da41b386d6) (w 0x22dc1728b688d87 0x843cb847d0e6e 0x11ec0524785814a 0x15341b58788918b))) (q (q (w 0x27365d187aa9283 0x43c0a780af0281 0x14b42898069164f 0x1ea42ba87a3139a) (w 0x43c4ff878f1282 0x1eb43cd87850756 0x1c4c3d582e9077a 0xc2c497879915b6)) (q (w 0xcec1a08439142a 0x112c45b847d05ca 0x843cb80a5118a 0x1b0a3c2c7950f42) (w 0x1b3415e87990dca 0x11f423d83bd08b6 0x843cb80a51672 0x9c2372c7850f36)))) (q (q (q (w 0x2d643d546338c66 0x1e840528435125e 0x29423d86e50f2a 0xb9422c8a648dcb) (w 0x2e124e6c8b705d2 0x1b9423e4b2f886a 0x116c23d46e5814a 0xabc3c28b3916b3)) (q (w 0x29437287a9044e 0x2bcc55e8b5496f3 0xcec183847b0826 0xb944e687990e26) (w 0x1eb4010879707ca 0x89c15787850e72 0x2de405286e50f52 0x264c372c0a508fa))) (q (q (w 0x1e1605287950f42 0x2b2a4e6c91b1729 0xdac17788c50826 0x273417287990676) (w 0x1e8401087971672 0x1ea405286e50f2a 0x27361728a14918b 0x1e5c4628785055e)) (q (w 0x264a3c2c79b0042 0x1e543d088c587c6 0xb945a88a14957b 0x1e1423e4acb855e) (w 0x2e9c3d14785814a 0x1eac1de87a70aea 0x2943c2822707c6 0x2732579c0a508fa)))))))) (q (q (q (q (q (q (q (w 0x2bcc23e82af1542 0x843cb8785044e 0x29437287950f42 0x8605286e511e2) (w 0x23bc287858d0b49 0x1b962c685a6814b 0x146c56885650b4d 0x1692372c6e50a5a)) (q (w 0xba42c682bb064a 0x16361cb87a10f2a 0x1e16296851b1609 0x14ac2d282011661) (w 0x1e9c2df87ab0f0a 0x1e162dd87ad0b82 0x2c143d54af38f3a 0x1e9c10080210b6e))) (q (q (w 0x2cc63d680210b72 0x2d4606b81090cd1 0x1e54462c8c508f9 0x1eac5988af30f42) (w 0x2d563d380210b7a 0x1e843ca82e91325 0x2e4e2b185a696f3 0x152257fcaff07f1)) (q (w 0xdac3d48575091a 0x1e3c06b8aff06ca 0x104c2d08255046a 0x2b443cc871308f6) (w 0x146428d82f515b6 0x2de4477852d0f4a 0x2bfe3d08795077a 0x11f25bcc5630b49)))) (q (q (q (w 0x2bcc3cb879b15fe 0x2bce5aa8b310042 0x92257fc5db04e1 0x35c3344b318c52) (w 0x2e563c2802096ab 0xc8419282431701 0x1e843ca892f08f6 0x16e43d385b70f56)) (q (w 0x2e543ce8af30042 0x2e543ce87ad08fa 0x2e5455e879c9747 0x2e541d14abd9746) (w 0x16f43d38acb1236 0x1e843ca8abd0f56 0x2e543ce8af30042 0x2e543ce847d1746))) (q (q (w 0x842e08b348747 0x2dd43d54abd8f2e 0x2bce3d087950b6e 0x2bcc59ac8f10f59) (w 0xe8c0108abd0f3a 0x24bc2b8878a957b 0x1e542dd879d07c6 0xd645dd4af38f42)) (q (w 0xedc29b83690ab6 0x139434e894d1376 0x1e4424180d70422 0x1ea43d1878f0456) (w 0x15cc0e38ad104fa 0xbbc202856f0ae2 0x76c28086ef00ae 0xd0419d87130f32))))) (q (q (q (q (w 0xb941f4852d0406 0x1e944ae858d05ae 0x17043d380a50dca 0x1e4c3cf87a10f2a) (w 0x2963d6857d077a 0xf7421b82271709 0x2943ce83e3125e 0x1e843ca8af30f5a)) (q (w 0x29655e83a30042 0x16fc2db8b350f39 0xe8c01080a50f56 0x843c28b16814b) (w 0x76c2d24021814a 0x2c140ff8ae2814b 0xf7624484a88747 0xfa62d8854d13b5))) (q (q (w 0x2d1a2c6c08502a5 0x16142c184bf0a9a 0x136234ec6791142 0x154c59546e585d2) (w 0x4241fd47858aaa 0x842d8869c8f4b 0xa3c58d87388d3b 0x954389878f02b2)) (q (w 0x7fc0a88ad104ba 0xd8c3cb86ef010a 0x1eac34e847506a2 0x1a7601085b10746) (w 0x5140ec809b0409 0x1e6c39c8115141e 0x1a7420984190856 0xe8c4d6469d8f4e)))) (q (q (q (w 0x1eb43ce87a70d3a 0x1a761a987b48747 0x1ed24d6c3630de1 0x43c4a949db86a2) (w 0x2b8e1aa87c4957b 0x1bc2579c1a503d1 0xd8c3e24b1786aa 0x1f141a887ba9637)) (q (w 0x2d1e1a986f0966b 0x2d1a5c2c0851359 0x2d1e3c789010106 0x1ed25c2cb8513b5) (w 0x6fc13f4b9586aa 0x2eee144859e9747 0x2efe26384c91655 0x1f1255ec1111579))) (q (q (w 0xaea4d6c7bb135a 0x10425e2c44b088e 0x3c4a94bcf8252 0x16a25e8c7bf0026) (w 0x153429a4bd3888a 0x2f5e08f827c97ab 0xae01581f10335 0x2f420f8c41b1215)) (q (w 0x30c0794bd18012 0x2f660df827c81e7 0x2f6e09180e102a9 0xdfa5eec08b0685) (w 0x6740f94bdf8722 0x1b0c1b5898e97c3 0x2f9601881f297c7 0x17525bdc30716f5)))))) (q (q (q (q (q (w 0x2ec20445d5872e 0x2dbc4974409881e 0x2f9e089815096df 0x2ad25f4c0930681) (w 0x15242bd4ab58722 0x253c4eb4beb891a 0x2fb62d387ca93af 0x193e161864f127d)) (q (w 0x2fbe1ff898d0769 0x2fb25f8c21f04f1 0x254a5f6c413084a 0xc3a5f9c1250242) (w 0x2fd627f84f70646 0x28460498a1117c1 0xfbe1f782b107e5 0x254a1f9c7bf17a1))) (q (q (w 0x89413d4bd19196 0xd04190893097ef 0x15c44af4931867e 0xf2452e87c897f3) (w 0xb9c1cc4a5d87ae 0xbc0754bfb8966 0x9e409281c697fb 0x9f405c827897ff)) (q (w 0x300e08486bc9803 0x2f4258bcb170f89 0x9741f94bd18166 0x29f653e8248980b) (w 0x251e0c589470bb9 0x14d2603c2110a6d 0xa40b649f993f2 0x15344fb4c09816a)))) (q (q (q (w 0x303630a81e89817 0x24de37f8355126d 0x5b2607c1df0106 0x6740e44c11816a) (w 0x304e1aa86fe833b 0x30560b5816903e5 0x305e14f82a114d1 0x215260cca1d04e1)) (q (w 0x16cc46f4c1b8362 0x285e0938a1691bf 0x1f5a60ec08f1651 0x23c58f4c1b9836) (w 0x30860d785cc983f 0x9b252cca5904dd 0x7a250ec1e9143a 0x13d2515c5b31456))) (q (q (w 0x13a25c4c4ff1712 0x49c0a84c239362 0x309e0c58640984b 0x30a60c6818513e1) (w 0x13ea615c2110a71 0x30be1778c2d8a02 0x14e219ec2ef0679 0x18540f24c3193ea)) (q (w 0x30d610882449867 0x30de14e849313e1 0x103a50ec5b31439 0x23fa221c1150886) (w 0x9fa61cc0e901ce 0xe4c2074af395e6 0x3aa344c6890702 0xe0261dc005001a))))) (q (q (q (q (w 0x62c4294c3d8726 0x824141826c987f 0x1cdc56d4c41851e 0xbc0598a889887) (w 0x2a540a981510682 0x311e04789b8988b 0x139a28ec51d0b51 0x24c2624c1b10906)) (q (w 0x312e23d847d1502 0x313e01f8c4d810a 0x24f400480131511 0x314e462803e98a3) (w 0x1b324a3c5b3128d 0xf7c56d83e5133e 0x2a5449e803f0bae 0x3a40738a8887bf))) (q (q (w 0x17740d888a48d9b 0x80427b8ab9108a 0x31441e781d503b6 0x16cc12c8255156e) (w 0x53c4be8aaf00da 0x2a543668153011e 0x212c49e848f1566 0x22962bc84650ae6)) (q (w 0x11ec01f89cd1235 0x246423e8c531526 0x314654a893d007e 0x1a8262ac47b007d) (w 0x21242a688b19162 0x16bc4a48ab30aea 0x26841908bfa9293 0x2ae429082e90576)))) (q (q (q (w 0x212c498806d1292 0xfc1de858b072e 0x104c49e8a950fe6 0x11f4422884d18aa) (w 0x1fcc49d803f18a2 0x25f430a8af29293 0x81c2c18aaf0d92 0x16bc524854d1496)) (q (w 0x226a524c4650b66 0x62c55b81eb01ae 0x21242ba8ab307be 0x11943f985b31492) (w 0x212c036808f077a 0x11f4540858b1262 0x24f454a87f3007e 0xfc23d8465109a))) (q (q (w 0x13b42d243df9276 0x24b40f581810976 0xec4123854b0c4a 0x2aba1d8c0d70b66) (w 0xec41088a530242 0x24ac17282e90676 0x3114623891b00da 0x2acc2ba884908f6)) (q (w 0x35c5508ab9128e 0x2adc54983bd1096 0xf7c48c847d18a6 0xfc452893b1292) (w 0x1fcc54a893d124a 0xb9c4cf43b188ca 0xf7e172899e85cf 0xcfc54a8089176d))))))) (q (q (q (q (q (q (w 0xec654a83b10112 0x267a44dc11102a1 0x286c02c8c3b032e 0x65e0a88153000a) (w 0xd04465802f0ee5 0x248c0a981510166 0x2a541d8892508ca 0x17c03089f08763)) (q (w 0x75c224851e80bf 0x1862d285a704f2 0x147c0bc88ed16c9 0x14b2452c5a500c2) (w 0xc8c27f44d589aa 0xd5437948ed89ee 0xd4437c49238fa2 0x304c40b492586c6))) (q (q (w 0x184e30981ec9257 0x1eea498c18b12ad 0x2494609493b987e 0x251e59a87b4924b) (w 0x214c4a4c35110f1 0x11d2524c81d12af 0xb0c19b4a4b8856 0x16d2529c82110f2)) (q (w 0x15dc3d44a5f94be 0x2ace0fc8708955f 0x21b400780090c89 0x2bce0fa80089573) (w 0x1f6c00780091225 0x2d960468152966b 0xa4c3474bb781c6 0x2fee1a886468d1f)))) (q (q (q (w 0x1bca485c3c71215 0x4c59a4c3f86a6 0x30140fa878e988b 0x314612c828f0522) (w 0x21c629c16d04ed 0x5fc5db815103de 0xd540664c5792ee 0x5b413c4c598126)) (q (w 0x2edc092816b18b7 0x7d40bf897718ae 0x315e628876504ba 0x38c0a983ab15d1) (w 0x1e9c13e8125134e 0x7fc377897715b2 0x2e5256ccad103aa 0x9f45f980e30c5a))) (q (q (w 0x8040ff87c50de2 0x2b641498c0503aa 0x964628876518ae 0x49413e476584ba) (w 0x16941ce856a95b3 0x5da5cac5a915d3 0x9ea628c087011a 0x22a42c14c578242)) (q (w 0x145c5748ae09153 0x93e127827895d3 0x242e2d8836b1215 0xdfa62ec22904f1) (w 0x24cc2b54c5f8726 0x1f5c1a987d09267 0xd544454c618de6 0xd8c3f04c63904a))))) (q (q (q (q (w 0x319e046815498cb 0x15a2634c23504f1 0xd4c51b45699266 0x1d4c1b186ea9267) (w 0x106420d8758946f 0x494090891098d7 0xd8c3794c6d8fae 0x5643894c6f8fc2)) (q (w 0x56439e4c718e72 0x16c40f84c738e2e 0x20541a8884698eb 0x31d61eb8c7498ef) (w 0x31e642583d70e41 0x1e6c39c8c750e25 0x248c3f04c758f56 0x2cd414783f29247))) (q (q (w 0x1f5c20d873c966b 0xfcc14787da98f7 0x7ec5714c7d8026 0x31fe04186f11202) (w 0x121a060c0d30181 0x542069c5d10d0e 0x1b9423e4c8194e6 0x1c1a641c1fb0dcb)) (q (w 0x2b0c1884c8586a2 0xd8c44043118822 0x2c1e583866c9587 0x22643c35310a1) (w 0xa4c5824c8984be 0x322e12f825b07e6 0x1ee2646c09502a9 0x1eea647c79b0526)))) (q (q (q (w 0x1c2a648c79d0526 0x2132649c82506a6 0x31ae63587470856 0x208a64ac3531029) (w 0x235444542218442 0x1c342a68708992f 0x16cc2d888a89933 0x15602a827c9153)) (q (w 0x31d264dc12502a2 0x16c44a04c7598e2 0x11d24a0c3cf0b66 0x32441618c710cf6) (w 0x1e8c19f847d0f2e 0x15242ba848109e6 0x1ce421285b30b62 0x1e3c4a087a9079e))) (q (q (w 0x323c38987ad0f56 0x31d459c8c908cf7 0x1e6433d836506fe 0x2c062d98b008cf7) (w 0x15243d482930f8d 0x1e6263ac36506d6 0xfba64ec7b70526 0x169422d867b08f6)) (q (w 0x1ea409982af0562 0xd9463a836b09de 0x2b02099cc8f193a 0x4cc5808413084a) (w 0x1c4c39c87ab079e 0x27ca099cc8f193a 0x262c25483fd0986 0xee432f865b117e)))))) (q (q (q (q (w 0xd0c3e087b50586 0x13bc27987c7168a 0xdac1b3836d0902 0xf3c5f68b0118ea) (w 0x1d7c38a873b0f92 0x71c09982930f7a 0x30ec0678c9d0b66 0x323c0a4811301fe)) (q (w 0x3ac01780190252 0x97c4df82790166 0x1d940bc8235047a 0x54460482768267) (w 0x544604827a8cf7 0xe8c54f82269583 0x16cc1318ad10402 0x15740524c098eca))) (q (q (w 0x1d94604826315a2 0x9e40ea8ad09813 0x2b040598c090452 0x1e543b281331876) (w 0x31d62ae85a48f2b 0x9e4059856f0451 0x98c1f981d50cf6 0x4cc3ca82930f66)) (q (w 0x6ca099c7651876 0x120c3e0467b914e 0x229e1008ae28f2b 0x2c1e2d98b0707f9) (w 0xbc4511898f0769 0xf3c1a78b0705ee 0x322411e87c917da 0x16cc16188a70012)))) (q (q (q (w 0x1d7c3df87650e2a 0x3172453c0190f7a 0x263e644825f03aa 0x13340c986070d25) (w 0x22840f38585033e 0xafc338866b0c2a 0x6945f1852507f6 0x31a41e7820517da)) (q (w 0x98c3e489bd047a 0x15d43e3836b131e 0x16cc2d888a70f82 0x1e3c3b28715193a) (w 0x6409080ff0f7e 0x1ee4089873b17e6 0x1fc3da86f10252 0x4cc0a9862d00da))) (w 0x19f97e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(16,95663820357678),(18,118757524668551),(21,12215181455),(31,1835103),(42,102814673133707),(47,16616688715103144019930474951534026758),(48,76473561182725834091749554),(82,16980541613),(86,1247046469598402444111371694857565554346160134192789567782743683227720),(88,121508115734677),(96,3122240455364105195389047207106953556619509767),(102,927821796849270862),(105,282281160255261575416230772770),(121,46528578015425499687696590346813325320),(140,990912328638898323),(149,1094495119531794579),(153,842273197554589759),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873793445264703622),(187,873797843311214726),(191,13087703212),(200,10847144907794660253702),(201,10847144912192706764806),(203,7637852862658697609355),(205,100067236438150),(206,579425458483194356599268393094),(207,6899902034367467741238),(209,1950115816007843848),(213,2170465435547780508135207559380998),(217,103367400751576146292432918),(226,837765199746654346),(227,1053937981860438154),(228,8633913992245169733770),(229,1053944579064422538),(248,316941969865886788396133883930),(267,11289920813158069854226),(268,11289920815357093109778),(272,9298248997517256466510),(275,1094498417932353582),(276,1089971177462849682),(281,15385107008019447037972),(283,15975159621249294188566),(289,136905372827879),(295,12550856874),(314,12550815901),(339,14794739153262386675778),(356,6937391252185562137352696987500616),(358,113812943519879),(361,113263121064070),(362,129758144356491),(371,128108541304966),(374,14698094739),(382,12175256455500821782538),(383,12175328513094859710474),(391,981897982156300426),(392,8634062630277010899082),(393,1053962173263995018),(394,1053962173398212746),(399,517250467903347459517702984790224400875586),(410,2332742054721694262400277683683342),(414,113812742193227),(441,12470404365078758055954),(442,12470512453668838203410),(444,1080994218402029740),(445,986383986308145207),(447,119860996235410),(448,133055135768722),(449,133055538421906),(458,1058472370162475202),(460,1035941727306318018),(464,1228939),(465,9298240000217162956846),(469,113809252540462),(471,82469412519982),(472,14630510679),(494,108211921663782136115421254),(495,126458401448070),(496,9187505488733100589209),(500,37783396492987540009639996),(503,136354476007576),(505,100067639132214),(516,120960977551507),(536,2515266406971510306941989988876316),(542,8412710713539151020189),(545,139102919409821),(551,9335079443521531822237),(555,1135030266232520860),(556,129207314800838),(561,1058466323049865370),(578,194620672491619),(579,194621209362531),(580,194621209395299),(582,128658297348290),(583,15302680759),(584,133056612294850),(610,13208413748962376736809),(615,1139539913509396685),(618,136905372827849),(619,136355080093896),(620,136355549880520),(622,4650209049288385189583074884517069763633700946),(646,1058470171139195019),(654,139102986543277),(655,1080994218401956012),(656,9298244509318241878237),(657,1135039063399170220),(671,623996742093032377857938645192),(683,13724918087124272185396),(684,13724936101522781667380),(685,13724936103172250435636),(692,1117027414004564148),(693,1117027414004367540),(694,138555110105300),(710,13892763793),(730,237503102304318),(737,14351864145614343323654),(738,14698537099),(739,14499438098204019736582),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,3449191),(746,68917073748282960992862402),(747,13892788359),(748,2810167),(749,3547451),(750,13872496541113814605912),(752,3252489),(755,3219733),(756,3252501),(758,3318037),(759,3186967),(761,3514649),(762,3547417),(763,3514653),(765,2271889873848535090615370251567138),(766,14647165183078376472610),(767,3187043),(768,12081004630),(769,3187015),(770,120960977100942),(771,3186983),(773,222108463186019),(774,114852675792884724251983932),(777,38689094494803009225408526),(778,3547439),(779,3186995),(781,11326598117525976858630),(782,3285347),(783,120409074057386),(785,113813011087495),(788,3547447),(789,16242229475),(790,13892763783),(793,12802319643320634392602),(794,1261591),(795,80273610948675),(796,3318087),(797,2454458798286921186300601679102022),(798,3318099),(799,14942313105852063088706),(800,1035908187906162790),(801,15052993570294320398402),(802,1089951383434608754),(803,1080944184179867760),(804,3187019),(806,262466865186225991416331452422),(807,2332732148481149351820365128089614),(808,71032878431570647573921986),(809,1090000317541212365),(811,702641815480746012),(812,94905288935628472513347613),(814,233105055793214),(816,2515308503280075497729613917339700),(819,3383643),(820,284754017687187866719820660758),(823,3514715),(825,1085496717980950733),(826,1116972981198831736),(829,21269980649851854681295169527417667606),(830,1053922586415644778),(832,125903880405126),(833,15705358563),(836,73148092670419289255329931),(837,1067482319538315442),(838,8412710712439840768194),(839,102266258841655),(842,126457730367627),(844,3383659),(845,9150670557827942875336),(846,927841585306451985),(847,3481963),(848,940873120095347694268727517276),(849,16711975139),(852,4612231016111888195672),(853,3481969),(854,13208413754460270772294),(856,14698373290),(857,15101141191),(858,3039595),(862,94905289007684416478355482),(865,103367400751576146292432966),(866,102266796662930),(869,4612122917624927993888),(870,981885334215278687),(872,15101296729),(873,122408203798455938494070850),(877,13893189777),(878,38689094494810157191938074),(879,129758144315565),(880,1117027414004408500),(881,601710194387062244390360170690),(882,136355549880545),(883,102266595106962),(886,8412589094907325808786),(904,684627416971264024),(923,15101173917),(942,1843293),(944,6899902018972895789110),(946,1253439),(947,190773858123838),(948,316944992291134308760995618878),(950,8634085096041432768608),(952,1090003058870198289),(953,981864992377716826),(955,14056963983500848717912),(956,20106703344301110340738612848971055138),(958,100065894138002),(960,1053937981860438171),(962,20771641895413477735266988153133924386),(964,2596448045819238029366478682644505),(965,8486488676038000312514),(966,138550546104444),(970,8486321992267675230262),(978,104575551798932480008347677),(1098,1117005965339533409),(1099,1117024664017289336),(1100,3383655),(1101,10537255051),(1102,113813010866315),(1103,9150621011627119288416),(1104,3449209),(1105,3383599),(1106,5132053817611911460639272557043894),(1108,36574286124867380446748704),(1109,13872496542763753201752),(1110,227057741840446),(1111,316949223900419811094057762838),(1112,2596457950851521365277692832481368),(1113,4722911482202540408894),(1114,1139543762806857955),(1115,1013422079767593006),(1116,3383611),(1117,1080990364070625377),(1118,2028448957264014187371642338213922),(1119,3481959),(1120,1914086473058533414),(1121,316949224343254281396377288766),(1122,1139547610225057986),(1123,15839617219),(1124,1022601038604063690028279857239),(1125,13892804747),(1126,120960977592459),(1127,1058448728514674830),(1128,11142297325370740170794),(1129,12550619179),(1130,1116971880479072353),(1131,8855419025868775497821),(1132,235304079048766),(1133,1204366),(1134,1400653572127146022),(1135,3505129097825662320662),(1136,11142315339769518088206),(1137,8965991420966902775942),(1138,282280554095039643588122443794),(1139,14020088512500382261301),(1140,1657391190910009385),(1141,119310837670022),(1142,129207784546474),(1143,139104396075240),(1144,16980386011),(1145,1139543212648317130),(1146,139100771680409),(1147,15101141145),(1148,16711950489),(1149,96216864702542),(1150,13892968602),(1151,80273610948694),(1152,819733752497750062),(1153,3514721),(1154,3481935),(1155,3514703),(1156,3449143),(1157,2454456317570733495200563322945562),(1158,3416379),(1159,1134987379708313724),(1160,1008886590141939808),(1161,837749804301860922),(1162,837755852756664378),(1163,230906032537662),(1164,1139536065151385753),(1165,9335079445721964413122),(1166,16980345005),(1167,1044962122311188519),(1168,1139534415615172698),(1169,1080977172750008378),(1170,1008919575893254223),(1171,139103321661526),(1172,1139534411051294811),(1173,1008919575893254240),(1174,3481903),(1175,9187505493132019597506),(1176,38689426680319771282890766),(1177,131955220553745),(1178,14698373298),(1179,8264789941990885949486),(1180,8412728729038447247554),(1181,8486511180284925698087),(1182,15369715807),(1183,846785747288966696202599587919),(1184,309521584070549423609587621913),(1185,14765744323),(1186,3383607),(1187,1080987069697146934),(1188,1080990361252012111),(1189,16980418780),(1190,3449175),(1191,3383639),(1192,76473708761179824573751496),(1193,819735405792378934),(1194,38689094629935189986885658),(1195,1080990369439334479),(1196,1950092726666313742),(1197,1544768760202969102),(1198,9335079443522806939842),(1199,1117015865104736310),(1200,3416445),(1201,113811198787734),(1202,13892796555),(1203,14315123807345938333762),(1204,138550545711150),(1205,842258352268427350),(1206,102815881175164),(1207,2072805),(1208,824254950485975182),(1209,11745312907),(1210,10336018579),(1211,12550611091),(1212,120409073827982),(1213,13872528070710125060121),(1214,102814740168794),(1215,96217603424395),(1216,102816082477195),(1217,1693419988130209817),(1218,34760122461037210991018006),(1219,18136064257745605194104854),(1220,14698070163),(1221,3416411),(1222,2842967),(1223,75264561522065873141121159),(1224,1896072624640409638),(1225,1139536065151434946),(1226,136354475286653),(1227,136355549806721),(1228,1117015865105063990),(1229,129204361674891),(1230,123708951339183),(1231,126457260597382),(1232,8412728724089839616198),(1233,8486484121853924925523),(1234,13208413754460270542886),(1235,783706608773414958),(1236,1117019166458519654),(1237,102816619602090),(1238,1080987068086222902),(1239,9298167939323382202461),(1240,2973999),(1241,16443162776),(1242,309521584070648513799190675530),(1243,1163291),(1244,127007485706375),(1245,3449203),(1246,136351657074840),(1247,12550840474),(1248,1400971),(1249,1080983767000817754),(1250,1695939),(1251,12765709902292852490266),(1252,102815746965651),(1253,8486484158686758821927),(1254,8634058130525741744329),(1255,8486322025257252348046),(1256,129207784136843),(1257,12550586515),(1258,10537320595),(1259,1544805049053282392),(1260,32342381664412427180392462),(1261,927841586380546102),(1262,15101288653),(1263,221199),(1264,7651246166),(1265,113809588076679),(1266,1163287),(1267,1396148323769171990),(1268,1769567),(1269,12549775387),(1270,1400653572127113230),(1271,2028448957264014187361744988487686),(1272,2028404384168011861222355525255174),(1273,2028466290842674116885172300431366),(1274,3416435),(1275,35063091961366193239375894),(1276,1616856045618741330),(1277,14698438810),(1278,11585325427914766245914),(1279,12282183827),(1280,14698340499),(1281,10335936647),(1282,986373539807412310),(1283,8053899350),(1284,8053997654),(1285,7651115062),(1286,1228827),(1287,14698127502),(1288,1035941725963935914),(1289,13651153631026661179442),(1290,1053962173465329862),(1291,1008926723457204320),(1292,11208343687),(1293,13893157003),(1294,28714202090876157005479950),(1295,9298167940976341516444),(1296,7637632170333366730838),(1297,2028466291749516060052333485178886),(1298,9150422825756194070571),(1299,120960977617083),(1300,1693472765493846132),(1301,284754923200816835188272349198),(1302,91277699838055891182370830),(1303,114852675792889122835365948),(1304,14161232019),(1305,10335928343),(1306,13893189807),(1307,1080949682140356636),(1308,13893189767),(1309,13872528070709923864664),(1310,13208332681418425950255),(1311,129207314800775),(1312,1058466322848465038),(1313,1080987062314328081),(1314,129207314800782),(1315,129207784038539),(1316,1080990369440186470),(1317,871548477895258300936769241117),(1318,123709756629147),(1319,1139543212648317098),(1320,1666466560019808306),(1321,6774919088359350094984720541106190),(1322,1914089222441615402),(1323,16980344949),(1324,18740564079058215294517274),(1325,123153356161078),(1326,819708464468508697),(1327,38689094494810157191938090),(1328,131951059804246),(1329,13651108582383788974135),(1330,1135039612953886924),(1331,13355827335),(1332,113813011087535),(1333,3039535),(1334,16979501149),(1335,16617114724944771795730637837180223498),(1336,788221204657979531),(1337,8633913992245169840270),(1338,139102986543307),(1339,94904919870141509616984090),(1340,13355929156954310008879),(1341,3416427),(1342,1634840753287249942),(1343,16980476021),(1344,1843413),(1345,1035935120370294823),(1346,13355960682153647882282),(1347,132506990731465),(1348,981864992377716831),(1349,131953543463056),(1350,16616688732438838669006218255830958086),(1351,10335953035),(1352,1080983767000760399),(1353,136354543018136),(1354,14631419999),(1355,10403078286),(1356,15369617503),(1357,927821796849270879),(1358,131947167342609),(1359,16711950537),(1360,76473450479740094625972418),(1361,990912329109119178),(1362,13826023519),(1363,128656685744223),(1364,113261375381550),(1365,131955220676703),(1366,15638208713),(1367,100616991817774),(1368,981870486445580315),(1369,133052651946000),(1370,119861331779735),(1371,119856968753176),(1372,1089970077414080626),(1373,950359587135086726),(1374,819741454247182390),(1375,139104597319899),(1376,873801142383075466),(1377,1080992560543703057),(1378,38690238458685344117882942),(1379,38689205319407381657403424),(1380,1053937981860438159),(1381,9335137988668561154249),(1382,4612122917624525439038),(1383,84628054184646193696653329),(1384,98967724851246),(1385,70730278001252019864174786),(1386,8670992152169519997106),(1387,13356005721448725102666),(1388,12550750347),(1389,8412728726838417309849),(1390,134702725243050),(1391,16617195862012035674647215093927985158),(1392,139103993299117),(1393,1080963971429089297),(1394,84672462856331),(1395,1544768760739938326),(1396,9335169527061300019373),(1397,2596433186609757704566984049025086),(1398,8043618171440365387911),(1399,228707009282110),(1400,316950432568012044583183843357),(1401,125356406595719),(1402,209465555796030),(1403,38690238436163497690366014),(1404,38689094629935189450014746),(1405,12175256455500821782571),(1406,13624361099),(1407,15975159623998677270554),(1408,227808473537925018619830550550),(1409,3514711),(1410,136900876009518),(1412,10067517575),(1413,70730646931628245026169032),(1414,38689094494809606832078874),(1415,1843289),(1416,517286693199637728055689100903967705489437),(1417,4722789855323169898518),(1418,38689094607401247119392793),(1419,1080963975791370294),(1420,129207784521837),(1421,1080963972637048849),(1422,9298240006267967611082),(1423,13892698247),(1424,76171182131347190535807180),(1425,103366736668787293322403865),(1426,2271899778577775247328590166507564),(1427,10537296012),(1428,12282085511),(1429,20771479616325677961960456857401491490),(1430,221207),(1431,8929237562002333360333),(1432,1950092727203184662),(1433,32039412249651836778266630),(1434,6863008549519725051967),(1435,203967997657150),(1436,123709353738286),(1437,10066550799),(1438,114852675792886373922201692),(1439,111838699131638170830815282),(1440,100067236438159),(1441,846851935645522180025751257095),(1442,1094504467595583690),(1443,819733753772818478),(1444,6937420966373282454330931436748870),(1445,120960977182803),(1446,139104597450925),(1447,1058466873409224843),(1448,284754017687187866719820685337),(1449,1089992070801293514),(1450,284754017687187866719820660761),(1451,8301611360449840529470),(1452,9298172442926768554140),(1453,13097638680886774136866),(1454,13892796561),(1455,128655411265710),(1456,1135039612953878729),(1457,1139543212648308937),(1458,11745280135),(1459,599233709292125306170551926978),(1460,13893157009),(1461,1261583),(1462,2434178864865468816033824912195636),(1463,616566986015765833424005963970),(1464,1089973926376145066),(1465,38689906390261073732845630),(1466,9187505493132153921730),(1467,76171255940846431783051471),(1468,139104530301109),(1469,8929282598548832723151),(1470,102814606041212),(1471,4237315833064303522959802078134545244209348674),(1472,1035947225200017602),(1473,1058466323519676623),(1474,819733754846912566),(1475,71032804572534009650282690),(1476,8670987639222433071242),(1477,2150183031385254387290908018622474),(1478,921139219441970303187357958226),(1479,139104597401773),(1480,1089992070801252557),(1481,139104530170037),(1482,1139547061408858292),(1483,129207784562827),(1484,68916852301775236653883546),(1485,129206508961931),(1486,9335169526511544565977),(1487,127007486197961),(1488,70126220951332925597925510),(1489,1058448728716075162),(1490,4722911475605470642238),(1491,38690090848697360352739390),(1492,8265136760399987286172),(1493,113648177412532413246668846),(1494,12550815787),(1495,139104597450987),(1496,1135039612953886923),(1497,623997044324487280414646960322),(1498,136354476007629),(1499,11745304711),(1500,13892698251),(1501,114852675792881974466011165),(1502,7261726632733512537841696343122018),(1503,20771641885508748347590385332159676450),(1504,1094495670428213395),(1505,15200693644017212915800),(1506,8412728729037172129949),(1507,3039575),(1508,139104396075228),(1509,13892722759),(1510,139104395952333),(1511,120410617757883),(1512,7637771786870221488182),(1513,139104060448981),(1514,13651153631026661310546),(1515,120409073991837),(1516,129205167055002),(1517,120406792102030),(1518,932356186829086859),(1519,119861331779730),(1520,8486322025257252274310),(1521,284754622187009192525403045914),(1522,896312544523829383),(1523,12550643854),(1524,13893157039),(1525,614092012594657278601729589426),(1527,232760233695066539720165605402),(1528,133603213615274),(1529,842273196279382070),(1530,8670987648019868237962),(1531,133603213394067),(1532,1040454671439437878),(1533,8855094756801476567119),(1534,896316391606640786),(1535,8633918497494601662619),(1536,12550750355),(1537,94905289007702009469853725),(1538,100067102105654),(1539,13651113095330338922551),(1540,8965937373922747473966),(1541,309521584070580953204488814614),(1542,1950092726666346510),(1543,1008902533395914848),(1544,873796744135131270),(1545,1008885488952279119),(1546,7158124910807975280774),(1547,13893132463),(1548,11179006164834193850394),(1549,8634085135073625366571),(1550,13893034119),(1551,1695879),(1552,1002751381274109157571668623366),(1553,1364650067902414890),(1554,14698004619),(1555,69518621698681120282239015),(1556,17115838850114959986196219847254360074),(1557,13651113095329265180727),(1558,129206173646957),(1559,129204025663563),(1560,1878064824006098994),(1561,1950092726666346534),(1562,11437499273745889943590),(1563,245127845437653925773738852358),(1564,100615448510550),(1565,100065759912075),(1566,133055739748498),(1567,837748702038319162),(1568,11585118260682304167978),(1569,8412728726837745918105),(1570,1026922981702860858),(1571,15503843463),(1572,109412029912708484048576559),(1573,1026944423991722126),(1574,1026944423991722129),(1575,1026934527514255455),(1576,873797845257437327),(1577,58639802099289691192901766),(1578,1802335),(1579,12550815891),(1580,52895891701500171592278033),(1581,7158178967197911695494),(1583,121510666330258),(1584,1008919578712080442),(1585,1117024662808625169),(1586,1080966171660337169),(1587,96217603424391),(1588,12550840490),(1589,1135026963334570077),(1590,1008891537675518010),(1591,1080966174814773306),(1592,6420169582762187407393),(1593,6862891440531216744481),(1594,139104933011692),(1595,1080983771161567322),(1596,9150566928848098377817),(1597,8264979100320718872634),(1598,6863008549519725060159),(1599,819751349045870638),(1600,1053944579131490446),(1601,136355080052911),(1602,1080943081916325904),(1603,125909114413073),(1604,136904499888263),(1605,136900876009535),(1606,62266099870727869073277062),(1607,981884786002575423),(1608,1008906383766847551),(1609,1117005966950203489),(1610,981897974974726161),(1611,1117024658647875681),(1612,9298248963432396005392),(1613,1532043),(1614,100067235774527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c0f3c133029d 0x27cc3118796833f 0xff416d82bd05de 0x253c33380f50772) (w 0xd9c33f86770bea 0x31c4580847506da 0x1e7c2d985b10792 0x1d9438980d70eb6)) (q (w 0x323c08980ff193a 0x4944d3801906f6 0xb6e090819f0526 0x8142d2850f038d) (w 0x30240bc823d18d2 0x116c099815300fe 0x44c11382af08f6 0xdec0908125134e))) (q (q (w 0x4ce0cf82931672 0x2c041e7898f0f55 0x1e8409987a906d6 0x32743b2871301ae) (w 0xa4c09289a701fe 0x67c1bd8c8f0242 0x1b82113c2db1922 0x11e40998b05047a)) (q (w 0x1eb4648891d0b4e 0x89c20984250836 0xdec0898c8f0e72 0x4ce0f3819f0526) (w 0x1eea0cfcc9b1581 0xb1456f41e788fa 0x7ec3b2872c844f 0xbdc1788a2285b7)))) (q (q (q (w 0xd041aa871c86f7 0xbc0fc82db0dd2 0x4cc0468bb702a6 0x1336192851e85b7) (w 0x188e2d385a5037e 0x542338c23d18d2 0x87413b467f824a 0x4840f781f50026)) (q (w 0x30440a746938e4e 0x21c34987108eb7 0x1a4e16d87650266 0x1c423cfc12102a1) (w 0x1a4c16d87650cfe 0x1a216dc6930f3e 0xc9e0a08143064e 0x1a4e04680eb029d))) (q (q (w 0x3b4099811302a2 0x6fc5fa47a185b6 0x3b43498132914f 0x233a349c15105b6) (w 0x6fc27f498f9432 0x2b0601688ce934f 0x30524c7c08d131d 0x13fc5fa82a10756)) (q (w 0x77c0df898f02de 0x263e04681f28757 0x220256fc57517d5 0x7ec580c70506aa) (w 0xbc1a0881f03f2 0xeac33e808d02a6 0x1a4c09481250266 0x205c60988568757))))) (q (q (q (q (w 0x15d424884ba960f 0x18441386a9103a 0xd5440b88251906 0x4cc0fd84db06c6) (w 0x124425d857a80c3 0x2fb61eb8c929673 0x11f459c8ab515bd 0x215a55ac1331906)) (q (w 0x30264108b3986a6 0x7e416d8bed00c1 0x7e46048b070266 0x1be2030c13303f6) (w 0x18437f8bed990a 0xbc0168341156a 0x136c349812902a6 0x7e4046800b0756))) (q (q (w 0x8d40fa8c8903f6 0x1860998af3047a 0x2c1c499c93317d9 0x321c51a881a956b) (w 0x3b41314b078e02 0x2d625f6c17d05b6 0x2c1c5f6856f114a 0x128415b82b90626)) (q (w 0x1e840fc81fb00c2 0x136c3498129024a 0x3aa030c1330756 0xb6e03082db01da) (w 0x5c3238c5902a5 0x18409981f903f6 0x18616d8693024a 0x28c418842db8f3e)))) (q (q (q (w 0xac422d43ab801a 0x31ac4d74693855e 0x1a4e349847a8f3f 0x272409981ef05b5) (w 0x1232030c0610242 0x30042a481bf0aea 0x4ce00a8bf70176 0xb6e2d284cd0b4d)) (q (w 0x104c368448d847a 0x1b462018c5e899b 0x12fc29447a18a92 0x26be2a1862a914b) (w 0xff24e4c6150cc5 0x47c2064a3185ea 0x27e64fc84a8823f 0x1e22583c1b109cd))) (q (q (w 0xd445e4789879e 0x16fc4494035806e 0x197201bc99510ba 0x2be2460c4831182) (w 0x1c5a4cac2910212 0x216a57cc7e5079e 0xef41e483cf08fa 0xf1c23e872296b3)) (q (w 0x2d661de8b590e62 0x20e41eb847d1055 0x29740f34bed877a 0x29765f6871e83cf) (w 0x2fb63e483cf0e29 0x1c5252ecb5914b9 0xef452e857303ce 0xf3c39141e7851e)))))) (q (q (q (q (q (w 0xf2442d4a5d878e 0x1c7a5acca5d0e62 0x20e4604c82b07ae 0xf244094b5996b2) (w 0xf243954c138e3a 0xf2442c4c5990aa 0x1d940f34c5d8e5e 0x31c656d847c83cf)) (q (w 0xdac0d98bc70a75 0xabc189833e978f 0x3c009867c9907 0x321612f88651912) (w 0x1faa643cac30e09 0x305c0664c8f86a2 0x8041f9416982d2 0x327e0ff83f29927))) (q (q (w 0x31c2650c43908f5 0x159c15d4ca38896 0x329e23487b6994b 0x32a607080e312a5) (w 0x1a8a248c2a50921 0x126c24746a38936 0x301612c8c04891f 0x3022655c57917f1)) (q (w 0xa843464a5d94ba 0x30260728ca88d1b 0x1bb2494c929007d 0x16dc51746ed8026) (w 0x18362dc860c945f 0x2c220d9c4650365 0x31f459a4ca981c6 0x24fe233893e966b)))) (q (q (q (w 0x30da1d1c03f0745 0x5e45744c3782ce 0x2b4e4a18ad295d3 0x2e2a5b6c49916d9) (w 0x119c5754b8b8532 0x19c60bc867095d7 0x230a1d5c1230755 0x16dc56248c38b7a)) (q (w 0x2d0e2348b42958b 0x2caa3c5c2af0f15 0x11945f74b2b892e 0x2efe24a8bbe97df) (w 0x30a23c2c4970f09 0x12543bc4c2982c2 0x2d9e4a18b668ef3 0x13d427b805d061d))) (q (q (w 0x1bb60bf86ec98fb 0x1b0a591c4611645 0x89409946c388ca 0x1a862de86a08267) (w 0x2f8a3b4c4670ed1 0x11a43274be388ca 0x16c20283128c9f 0x31163ed8c44995b)) (q (w 0x34063810f064d 0xc9e209840c818f 0x2bb2657c4830955 0x312c3dd4aed800a) (w 0x7ec37887c506c6 0x312e3df8c1703f2 0x1ed40fc81fb162d 0xa443c78c4b162f))))) (q (q (q (q (w 0xa443c78c7f051e 0xd4c386428f851e 0xd4c3a14c7f904e 0xb0c2564cb18dd6) (w 0x32d634384889967 0x1c0a327c2f50c9d 0x32e64298cb786a6 0x126c15b849f18f9)) (q (w 0x2eae12d8baa9977 0x27fa65ec25515a1 0x320c4cf4cbf821e 0x5aa661cbe91983) (w 0xd5440e4cc581ce 0x33261aa870a998f 0xa4449b4ccb904a 0x33361a98824926f))) (q (q (w 0xb0c25f89d70771 0x20724ebc5b30b62 0x1a3423d4cb99972 0x21fc25f8892999f) (w 0x334e041815299a3 0x13dc27a805d0389 0x1bbc0ff8cbc99ab 0x15e414746ef86c6)) (q (w 0x79c2d88baa99af 0x1e9a5d5c291051e 0x1e74148828f0dde 0xa3c1008cbc99b3) (w 0x23c1664cdb8522 0x337e1608a2299bb 0x23245d5c6bf1755 0x1ea43cd81e70b66)))) (q (q (q (w 0x1eac25f87990aee 0x335c3d1828f0ae6 0x104c1488cdb0f4e 0x24fc4a78baa9193) (w 0x79c23d88c90f2e 0x1e643cd85770f52 0xa3c2b987ab097e 0x336c3d38cd70f46)) (q (w 0x1bbc3ce47978522 0x336c3d3828f0f2e 0x336c66c46ef8522 0xfa455747978522) (w 0x10dc39c87ad0512 0x1eac23d84130872 0x79c377879704b6 0x3052148c291051e))) (q (q (w 0x258a1f4c0e701d2 0x24c465805d12e2 0xfa40a946ef946a 0x24c14786ef0f2f) (w 0x7e437c8291182e 0x1bbe148836306a2 0x1e5e0498c170f2d 0x54c46d80e9002d)) (q (w 0x236c07480cc8f37 0x29c23d1c79702a6 0x21c0a9815104a6 0x1e8a129c291051e) (w 0x1bf23cdc79b06aa 0x48c16180ff17c6 0x1bec381870913fe 0x4a3d1c355002e))))))) (q (q (q (q (q (q (w 0x206c06687ab84aa 0x104c3cd808d0f46 0x15e40f3879708f6 0x7e4129828f0aee) (w 0x2fba3cbc29103ea 0x654539479b86d6 0x1e6c41e8307142e 0xaf4177896301fe)) (q (w 0x305c5f48a3507d2 0x216449b882b1256 0x79c13281f90f2e 0xa3c2bb86ef0522) (w 0x2444f1419584a6 0x13dc476852283cf 0x21ec25f888e84a7 0x21dc25f888487d3))) (q (q (w 0x3c0098c148ddf 0x7d43cbc17f15e6 0x3c00986408f37 0x218412a81f515e6) (w 0x3c00986748f47 0x96c3d6c8710012 0x20aa464c1f504aa 0x24ae42c883d0366)) (q (w 0x24de2ce87850b3d 0x25c641b854d1075 0x191a538c2f509d5 0x21a40fa808d0f56) (w 0x39c0a947ab83f6 0x6540fd87ab0c8e 0x1eac594828f0522 0x1eae0ca8291051e)))) (q (q (q (w 0x21a43d58255001d 0xa4414781fb03ea 0xca40354195832a 0x26ac3c0827a851f) (w 0x146c2d4429182f2 0x1eae1b585348653 0x2abe28d85691699 0x22a61eb842b1151)) (q (w 0x21c4436854d10e9 0x243c2a68ab89653 0x2400780130cea 0xd8431f4b4d9652) (w 0x3c009816e86c3 0x1bb25d5c49b0012 0x15344444bef8436 0x10944244cd7911a))) (q (q (w 0x24bc23b4cd98eaa 0x2fb65f687b699b7 0xcea670c4830d59 0xcfa5c0cb81053e) (w 0x12fc2c04ce383de 0x2f405f805e99cb 0x9e202fc13b0272 0x5e424640bd8446)) (q (w 0x6ec05e8ae88273 0x88e2aa88bc8277 0x12362e883470c85 0x15aa321c3cf0365) (w 0xde616d8b9506f2 0x22f61bc81db1729 0x339e12981db09ed 0xc9a674c2ef0821))))) (q (q (q (q (w 0x2bd4517432786ca 0x35c4574af58b6e 0x84412348af879e 0x2364483833699d7) (w 0x1cbc2a6858299db 0x33be39885b70aea 0x1ca425f85210e59 0x11a438e845919de)) (q (w 0x1c9c2ea82e50e3e 0x16442be83bd0e36 0x62c4ac45d5897a 0x27fc29487150d5e) (w 0x1cb438884bf0a06 0xc24036808f0e26 0xd045f48521080a 0x164439387291702))) (q (q (w 0x116439585b30b6e 0x1abe38f84690e3a 0x1a8635085750e5d 0xfc23e85d5156d) (w 0x1aac45085b70a52 0x104c35086d70daa 0x1cc22eac72b0a06 0x2d8439685d50ae2)) (q (w 0xaec39982cb08b2 0x2adc2198435086e 0x175601f871b0e4e 0xb9417486af0e61) (w 0xaec2ea89e9125e 0x10d438d87270866 0x2adc01f84370e66 0x49c57e84108bab)))) (q (q (q (w 0x1c74234871e8d43 0x4c38845d58baa 0x1c9c0048727001e 0x3c004867c8d5f) (w 0x5aa36ac8650026 0x33236bc0130012 0x206c009800f0012 0x20740c587b48e27)) (q (w 0x840ca879092b3 0x6c461188e0956f 0x1ad429b4c23832a 0x1ad61088483160e) (w 0x29ae29b8a6b03c9 0x12bc12583b30a75 0x127424f852c99df 0x1f5432787d299e3))) (q (q (w 0x193e3ef87e30fba 0x33ce0ca82930f5d 0x3114583818b14f9 0x120c13c8b051916) (w 0x19040b580d703f6 0x1abc0bf8ab90c02 0x4c00486d507e6 0x143c28d800f0dda)) (q (w 0x96c12f849f0a02 0x16942b8856f04c2 0x1cc41145878b0e 0x1ebc0d887c294fb) (w 0x16fc1eb8ac6960b 0x322e01f88590e5e 0x195c488841b0ee5 0x3c009800919eb)))))) (q (q (q (q (q (w 0x4c004891099ef 0x56c00b4cf9801e 0x5643744cfb8cae 0x1440344cfd82b6) (w 0x30d2028c1470286 0x3c00b4143832a 0x33e64288cf8986b 0x3c00980090c81)) (q (w 0x4c55c4cff90c2 0x340661985b49573 0x340e3e4818b10f9 0x11da4f7c31d13dd) (w 0x16e432e4d05889a 0x65436e4d07832a 0x237646e82448dbb 0x2372684c1a503c9))) (q (q (w 0x83c12548dd8316 0x30ae1b58c2a9a17 0x18a42c084a50285 0x65445685b50d7e) (w 0x34360c58876894b 0x343e0f588e10f86 0x1f42688c503160d 0x2fa2689c19500c2)) (q (w 0x18cc1fe46b38d66 0x3456213863e8c67 0x44c0cfc19f029d 0x10a62148d149a2f) (w 0x7940f4801f0325 0x45e08b88fe8327 0x64a68ac10f12e9 0x14d20c9c5c90c0e)))) (q (q (q (w 0x25c4603453586ca 0x2044dc4607906e 0x301e04181508103 0x102268cc69f09cd) (w 0x232c47f4d1b860e 0x347e0888a8e9a3b 0x22b2690c08d11fd 0x34646834d23832a)) (q (w 0x2bfc2da4d258a06 0x144418184fa95ff 0x34a639b8c709a4f 0x5444e780ff13f9) (w 0x5524fec19502a6 0xff2695c0cf01fe 0x2982270c59f09c2 0x1e12530c1fb03f2))) (q (q (w 0x92429483d9030e 0x188435385dd0b02 0x14a625f85af0d82 0x20aa353ca611055) (w 0xad45974d2d86c6 0x34be3ae860c965f 0x27f2698cd2d0df5 0x2bbc486835511f6)) (q (w 0x28d247dc5b9032a 0x11f447b88130d1a 0x29841aa882b08f6 0x1bec0fd8835105e) (w 0x24342944a6183f2 0x236c0cb812e8a53 0x1a4c54a809302a2 0x34ce1aa8812832f))))) (q (q (q (q (w 0x14a269ac8350126 0x34d40a989fd019e 0x1dbc3f68a0911f6 0x15d4418852f0f6e) (w 0x7ec41a81f90df6 0x1f4c530871f032a 0xaec66e8d328a53 0x1440a9844701d6)) (q (w 0x8ec0638a9318a2 0x14a4144874504be 0x1f4c3f7882f1a5a 0x7d430081f90df6) (w 0x14a653081fb106a 0x2c4c15d8cdd1529 0x14406780eb088e 0x31445498153141e))) (q (q (w 0x20bc063825f0476 0x23ee30087b70fde 0x3fc0a780cf1625 0x16e44fec1950dba) (w 0x29863a282890422 0x1a8c0678c0b1071 0x48c129814f0902 0x24c0f78c510756)) (q (w 0x18040fd85910fde 0x29046994c0b83ea 0x3ac5fe802d1902 0x65c605815311b6) (w 0x97469688fb14c2 0x7e437d8591032a 0x20d42dc81f50c02 0x14a441b821103f6)))) (q (q (q (w 0x20a20cbc7d30f6e 0x8d430045299942 0x2e40a748fb83ea 0x302e5ac88b294c3) (w 0x32060ca82691625 0x1e92696c44d08f5 0xfc6054d358836 0x34de0868b0c9817)) (q (w 0x29da1cdc39b028d 0xa455d4a77832a 0x2ac40a78151081a 0x84436e4abb81fe) (w 0x2a7e54f891a9a73 0x20d41aa86b31025 0x1bec353847b1236 0x1fbc41781fb03f2))) (q (q (w 0x169a0cbc1971076 0x97c30046a7847a 0xc1c2868b888d67 0x1a1c0d785ce8a1b) (w 0x121413681890146 0x8440a18ceb14ee 0x1dbc3f688370c0e 0x15d44184d3b832a)) (q (w 0x34fe2438b069a7b 0x2cfa6a0c2030df5 0x60c1224b3f8a96 0x35160d888329a87) (w 0x2a326a3c2010c01 0x69c0d781890306 0x352e0c58d3c9a93 0x2a326a6c19503da)))))))) (q (q (q (q (q (q (q (w 0x6240c189c7008e 0x1d1450781e51052 0x9cc1388289050e 0x1fb46a6806d13be) (w 0x2364337876f105a 0x16d430a8aef121a 0x65441585bb007e 0x353e0c589e09a9b)) (q (w 0x185429787b703d6 0x20ac2dd803f0b6a 0x1e643e981951076 0x33c1244d51832e) (w 0x1b40f18d5382a6 0x16d43148d4d1aa2 0x65c3cc87b7032a 0x20ac2dd803f0fa6))) (q (q (w 0x62406f4d4d9076 0x17242f781e51626 0x2434620826d050e 0x6542da861515de) (w 0x1064206882881bf 0x37c1358af50826 0x1dbc41680ff0156 0xfc2da86291a86)) (q (w 0x654108882b0b76 0x129424240ab86ca 0x69c14185c90bfe 0x2ac5868a770362) (w 0x181c29c8d431306 0x24344fa86290d7e 0x84457785b5115a 0x20e46a6883712e2)))) (q (q (q (w 0x1edc0ca876f105a 0xfc3e981970f32 0x2ae41d882b0b76 0x297a06fc2010d65) (w 0x34c2252c1950362 0x20d412f860103fe 0x279a055c0ab01be 0x27840c5819513da)) (q (w 0x53c03680cf0a5e 0x7aa4f6c0ff02a2 0x12ba52fc15100da 0x1b46a94d318912) (w 0x35240f581951a9b 0x243430a862904e2 0x1fb457785b50dba 0x16dc0ca876f105a))) (q (q (w 0x1e6441d89ed1072 0x35463e987b7032e 0x9c4318892d03c9 0x19426aac18b032a) (w 0x1fbc41786931502 0x53c06789e69aaf 0x23fc6ab810f13cf 0x1844484808f0112)) (q (w 0x65430889091aa6 0x2e6c5104d578fa6 0x7ac036815311b6 0x62c3e981951aae) (w 0x1e6405587b71062 0x15d46a88a95032e 0x24246a68a2c9443 0x9c4318862f125a))))) (q (q (q (q (w 0x2962516c18b032a 0x32d42624a59832a 0x13161078a8d0b9e 0x18944c38019117e) (w 0x354c067812711fe 0x1fb40a9815111b6 0x32d60ca876f105a 0x644f380531409)) (q (w 0x24242e9826f098a 0x7ac3078611121a 0x6bc0d38cb500da 0x20c40c58a21145a) (w 0x20b43f684db0aea 0x20e429781950ede 0x1edc0cb879913da 0x27824f3cd510fa6))) (q (q (w 0x9c4318892d11a2 0x27b44f388330362 0x14bc3e987b7032a 0x23fa4f3c1970f32) (w 0x4540878a950c5a 0x27b60a7815300a6 0x242432e8249019e 0x2a52502c611125a)) (q (w 0x23fc2da802f0682 0x236c50786290222 0x1b4122815302a2 0x28140f281eb04ce) (w 0x6542ba88310316 0xa243a287b70f32 0x20ec41c85b713ce 0x11f24f3c1970fa6)))) (q (q (q (w 0x11ec21a8a05925e 0x28b60ca81e49443 0x112c5024cb58362 0x279e2b789e68897) (w 0x1d14225c44b08f5 0x24b44684d4d8512 0x18c60ca826d0c62 0x92a52fc0ff14bd)) (q (w 0x24344848a77165a 0x15ea6a8c60f0c22 0x297c52c4d578946 0x296641b8211032a) (w 0x24344fa86291a75 0x6542528aef0b6a 0x20ec2db88370422 0x42c29487449a77))) (q (q (w 0x12144fb41018202 0x6bc08085cd0d0a 0x53c03680cf143a 0x1dbc3f680ff02a2) (w 0x28a423c45298422 0x22843678a2f0826 0x14a453b862f1172 0x28ba50ec5b7106e)) (q (w 0x9b445c86cf0eba 0x22e610881950362 0x8440ca8d5114b1 0x287469d4a2f906e) (w 0x355c45c8a2f0312 0x25c441d87b7106e 0x2c3c2c148b99072 0x28760a189450d7e)))))) (q (q (q (q (q (w 0x25c450e4a2f8316 0x287641d88370b6e 0x6c45898b2d1619 0x65459b8607090a) (w 0x20ec2db88370422 0x23844ef89848c0f 0x1894242892d0362 0x27b4067824713ee)) (q (w 0x60c2e886870c0e 0xa0c3a28a2f143a 0x25c445c8289050e 0x1dbc41688390b6e) (w 0x20dc108883b032a 0x23b450246078f6e 0x354245cc7ef105e 0x22e2476c211032a))) (q (q (w 0x32d44198631034a 0x62c31588ed0316 0x1edc41b82110946 0x1f4c3cc89e70c0e) (w 0x15f450381970156 0x1f4c3cc89e70c0e 0x181c6a681970156 0x20bc41d80ab13ce)) (q (w 0x65c3cc87d30fde 0x17340d78d368157 0x14ec2a780a706e6 0x65457789f50a6e) (w 0x1b469543738c7a 0x18c60c58a2c8c0f 0x1314124801d03d5 0x1fb431881af034e)))) (q (q (q (w 0x62c0ca876f105a 0x62c0ca8244898b 0x18c410884c48c63 0x185431485d3196a) (w 0x6540c585b5122e 0x22e62df8d3d0c63 0x5cc24285510a6d 0x28c58948ed8d0a)) (q (w 0x50c0c488ed0b9a 0x9b46a181af034e 0x20dc1088a77094a 0x24344fa86291172) (w 0x1fb43188aef0b6a 0x1f4c0ca876f105a 0xfc0cb87990f6e 0x28e41588390b7e))) (q (q (w 0x18a42b78143106d 0x1edc0ca818b0b6a 0x281c2c388350b82 0x1e642be803f0fa6) (w 0x20ac05580a3032e 0x65413381e48147 0x185431482450316 0x65441c85bf0b6a)) (q (w 0x15bc0c5882b007e 0x1e643db80a30fa6 0x18a40a148b9832e 0x20e42df89858b6a) (w 0x17044c249e7832a 0x20dc4f38587106a 0x1f4c0ca818b1172 0x2ac0cb87990f6e))))) (q (q (q (q (w 0x278245cc82b007e 0xfc41588b913ce 0x7a24c2c7d30f6e 0x2c342da86150c0e) (w 0x32042df81950422 0x16fc0ca8211161a 0x15442e84607906e 0x29c24285390d0e)) (q (w 0x2bbc4fa88ed06e6 0x23b42e68b13032a 0x181c0d881af034e 0x60c69e88370422) (w 0x2bbc4fa89850312 0x20b43f688390b7e 0x1edc3e981950ede 0x20ac01f81970f32))) (q (q (w 0x20c42b888b90146 0x2cb412440a39172 0x1844486890904e2 0x2782053c1950c1e) (w 0x18021b9c7b70c62 0x1746287820116f2 0x228c4a288990989 0x2c3c2ee44c58422)) (q (w 0x20d426286bf0c0f 0x84441b88330ba2 0x1edc108837313c2 0x6c40538cb486e7) (w 0x8441b98d4f014f 0x352c05343738f6e 0x16f441a85d11066 0x1edc108883706e6)))) (q (q (q (w 0xdce0ca8c32814f 0x13162e886071069 0x1b242da883713c2 0x20d42de8d4f06e6) (w 0x20dc3db81950ba2 0x152405d87a086e7 0x20d2318c5a70c0f 0x180425f88a38402)) (q (w 0x18c42a585630b02 0x1a0c46f80cf029e 0x1b242da89e10aea 0x352c41b87b71866) (w 0x99c1b98837032a 0x81c3db8211014e 0x22e612e8d468d93 0x242431886350491))) (q (q (w 0x79413186110ac6 0x1edc0ca85750d06 0x16f441a8d4f1172 0x29c13383730d92) (w 0x84441b82071072 0x65c3cc87d30f6e 0x912053c0a30156 0x99e3db81951a96)) (q (w 0x62c0f284c51a89 0x24b435f85b513c2 0x99c31289450c52 0x79629787b7032a) (w 0x6c42ba88dd1061 0x16f441a85d11066 0x1f4c3db819503ca 0x28c05581970f32))))))) (q (q (q (q (q (q (w 0x29420f2c0a71072 0x143c52785a50902 0x9cc0d281b11066 0x99e0ca890d13ea) (w 0xdce55d84371561 0x2a52262c19514bd 0x26cc1028abf189e 0x13141338927137a)) (q (w 0x1884314892d0b6a 0x1fbc41782450c4a 0x13163cc87b7032a 0x53c03680ff1455) (w 0x242412380cf02a6 0x1edc0ca826d0c5e 0x3442e645d1906e 0x24244dd824711da))) (q (q (w 0x17342a881728c63 0x18bc53b81010a52 0x6c40d781a70c62 0x20b43f689fd0ba2) (w 0x20e43db81950ede 0x3082080c71f106e 0x6545898b0d01a2 0x313c565820481a3)) (q (w 0x11f40b980d1152a 0x246c3a28373050a 0x8f455f847b089a 0x4044de86010456) (w 0x6240c189270e3e 0x20b43f684c50316 0x1edc3f7876f105e 0x1802068c799106e)))) (q (q (q (w 0x1cc409410184ba 0x20cc565860f11c2 0xdcc5b1847d04ce 0x2afc23d844d1236) (w 0x180437d825d047a 0x16f441a82010406 0x6543f7882f01a2 0x79441b88390f32)) (q (w 0x2ac0cb87d3014e 0x20bc46240a78146 0x29c05180ab0fde 0x29e2c784788147) (w 0x13ea055c1b10325 0x9b2068c1d503b6 0x120c69241938362 0x79611e85a4832f))) (q (q (w 0x13aa133c4830a75 0xdce2418aef14f6 0x2382262c2f514f1 0x1802294c1b11832) (w 0x163e051825503fe 0x284a2e8c3c71999 0x1b2c3dc462f86d6 0x186e30d82188c63)) (q (w 0x18d644984191095 0x2232364c04b1715 0x174423a48b986c6 0xa5c14d83ba8ba3) (w 0x594054861a91bf 0x249e1a888888c37 0x7ca4a2c2c31479 0xf1c38549858122))))) (q (q (q (q (w 0x31fa2e8c5d108ea 0x17444f3ccb10856 0x1f0426887c48ba3 0x208c1a9870893db) (w 0xd8c1e3888a93ef 0x16e442b49fd88ea 0x11d420c8c94943b 0x18c631887ca9457)) (q (w 0x1b5e0bf800f0dad 0x28b627a82a1170d 0x28be0c582c31181 0x211a528c86d1571) (w 0x1bf252cc88d0832 0x15fa52fc70d0832 0x2dc253bc499092a 0xc641fe41bb8376))) (q (q (w 0x29e620b8aef1316 0x30d208bc11b022d 0x1bb208dc0090026 0x289444242398472) (w 0x1b2618c86c8944b 0x1f82025c04b05fd 0x62c65942ff86a2 0x2ae61b58acc9563)) (q (w 0x3f61cb839f01f9 0x9ea55dc2c3095d 0x1fc0a54b2d843e 0x4c32b414b81c6) (w 0x1f4259bc00f0012 0x44457242ff85fe 0x24009864695cb 0xdac29d4b87801e)))) (q (q (q (w 0x60c2fd4b8b8422 0x221c20c88448bf7 0x42c08685cc9833 0xedc66f83b89843) (w 0x30d60ea86d69867 0x1bb2627c18b195d 0x161c4424c8192de 0x22ca64ac8871102)) (q (w 0x12fc5584cb1878e 0x32d60bc82da9967 0x224c3ab8c031095 0x2232601c7e5110a) (w 0x2202666c5c10b76 0x2ada66fc7e10362 0x18aa679c06119e6 0x127c66a4d25950e))) (q (q (w 0x34de1aa870c9a57 0x1dca46ac3c711a9 0x34ee009800f0012 0x21e25c3c869170d) (w 0xf5c4124d3d8586 0x210469d4d438e3a 0x1c2c1eb86e89a77 0x350e23a8d4306a6)) (q (w 0x2fbc6a2c6d704f1 0x1c0408d4d4792de 0x1c3c0ae86ea8237 0x56459b470199fa) (w 0xf5c4494cfd8d5e 0x10ac4134d4b8e66 0x106463f4d4d8e86 0x10ac3a94c7f88ea)))))) (q (q (q (q (q (w 0x10ae6a68351111a 0x296652f836314b1 0x352e6a184191a95 0x353e39983c91075) (w 0x35460ff8203170d 0x1c4a63fcd4b18fd 0x1ca26a5cb8706a2 0x1cc37e4d578792)) (q (w 0x1d0a6acc1eb102a 0x29426adc71d02b2 0x5643a94d5d958a 0x356c1a88d5f8e5a) (w 0x358e089827c9ac3 0x33f435781590e99 0x5141cf80ca99fb 0xd8c52f40cb8282))) (q (q (w 0x35964a4881c873f 0x3352557c179155d 0x2abc3158d678a1e 0xc3c27e4d698af2) (w 0x213463c8a2a9ad7 0x28ae6a18c7f14be 0x1eb252cca5908e9 0x102a52fc78d1aba)) (q (w 0x2b14444440b823a 0x6c44434c79911a 0x65c4454c7f8fce 0x223c43e8885144a) (w 0x222a0cbc7e51126 0x86c1484895912a 0xa4663c888a8437 0x22ec3838c991155)))) (q (q (q (w 0x29416d4c798e16 0x326663d87d4814b 0x2bda6a1c1db0409 0x5ac27f4d5d8a06) (w 0x2cde3a68b369adb 0x287e2078a1f0821 0xad41828b1d16a5 0x1cb41e48834963b)) (q (w 0x22e645c870c9adf 0x259262ccc591065 0xf243e94d718222 0x2bc451b4d738e2e) (w 0x1c042358b591172 0x27064e081c49173 0x2c2251bc07b1849 0x35845634b0981d2))) (q (q (w 0x35d60ca8ba49ac3 0x6545624d77897e 0x191433a8913121e 0x1cf42a688a89af3) (w 0x1c5c3f387e30fca 0x13c06548a9832a 0x35e408881511af7 0xf5c4594d79997e)) (q (w 0x31143d68b4d032a 0x96412a82010d5e 0x24ca6bec25b0aee 0x22e46bc80e90c5a) (w 0x2d646be8c6f032a 0x96c12c825508d6 0x31cc45448b98aee 0x2d646bc48a9832a))))) (q (q (q (q (w 0x7fc52f4c6f9612 0x22e463788a916b2 0x96c2bb846b04aa 0x19ec3b948a984b2) (w 0x39c06786451872 0x297e53e87089173 0xa3a53ec3211959 0x65413741dd83ba)) (q (w 0x9c60ca827084df 0x9b2139c19504e5 0x65432c426d832a 0x19660ca88e0851f) (w 0x2aba470c45f1a69 0xaac3c54c398b0e 0xe5615583948f17 0x2292063c179018d))) (q (q (w 0x65429448a58b7a 0x125e24b8b248a53 0x3522319c1950c65 0xa4c4984b2582ca) (w 0x2e664fd8b989263 0x343a586c1951619 0x5945464c6f832a 0x2bfe0ca8afe951b)) (q (w 0x19ea4fec46113f9 0x11a4517445f88be 0x28be0ca8b108cf7 0x1742588c46719d9) (w 0x1194619446188c2 0x2ef65228bbc8ba3 0x33ca02fc15700bd 0x6546754c338b66)))) (q (q (q (w 0x119e2338a3098e7 0x2f1a0c9c1950325 0xa4c33d446588ca 0x28c63398b1c8cf7) (w 0x1bb2344c0570d11 0x26ac27b8279093e 0x2cdc67e8a4a9357 0x13c0b58276963b)) (q (w 0x53c0658029049a 0x2c740898cbf02a2 0x2d642c186c71206 0x5fc3c687ad169a) (w 0x15cc11f8255180a 0x22a4100846b0aee 0x9de0748cc4809f 0x19e4450836318f1))) (q (q (w 0x20d466b897a8d8f 0x22e258ec72d1116 0x53c03d80e516b2 0x396584846b02a2) (w 0xa4344827718a5 0x27ec0a8814f13fe 0x242c56342778252 0x19d447f8645078e)) (q (w 0x3fc092812112fa 0x1b1a072cb0901ca 0x19e44508b1d0af2 0x11ac5ac870114b2) (w 0x32c0ec82048cf3 0x96412a8113197e 0x13c0ef86790197 0x22a413b825904b6))))))))) (q (q (q (q (q (q (q (q (w 0x195c0ac8710809f 0x3940ff8cfc8cf3 0x96c12a846b0f3e 0x13c454827704b2) (w 0x9d4126814e809f 0x15dc454804f0226 0x71c6408278809f 0x39610d8b9503b6)) (q (w 0x351210dc1d70dad 0x95409d824d8dda 0x25bc64d825b01ca 0x22f2072c04f03be) (w 0x4240f842759516 0x169c5e68ca483e3 0x1c5a344c17d12ba 0xb6a363c6f302ba))) (q (q (w 0x1eb40ca8cb10a96 0x9d42c781ff188a 0x39402781df04aa 0x9442c688ba84eb) (w 0x2e9425f8d4b0af2 0x31143d68b59032a 0x2ba412a8259170e 0x394027846b04ea)) (q (w 0x3fc5b5865884eb 0x140462486408ddb 0x168c009800f0012 0x29ec20985791296) (w 0x32c45778ac70a96 0x180452886d5032a 0x2d6412a8c450f5a 0x9d40ef8d6904b2)))) (q (q (q (w 0x1c46235804f01ca 0x80c38185011891 0x29ec0ae85790b4a 0x32c457787110a96) (w 0x294436a86af032a 0x80462287ad0c02 0x9d46b4825504b2 0x15cc072804f03be)) (q (w 0x3960ea81c6809f 0x13a13ac25916b1 0x140c42a404f8aee 0x262c4fa84dc8e23) (w 0x139c0f084aa89bb 0x34cc37d41e18906 0x1a640f088ac9153 0x140c45286a51132))) (q (q (w 0x53c3168c6c83c3 0x253c40b892b019e 0x22ac31d86bf0586 0x2164415883d06d6) (w 0x216c132827704ea 0x9d4461463b90ae 0x153431d87d7032a 0x215c42d885910ba)) (q (w 0x9d42bc885284eb 0x95467c4275809e 0x9d613a804f0402 0x93a0f0c4bf03c1) (w 0x18ee0ef820503aa 0x1a6623e8a8107e1 0x78433e48998d26 0x78441948ab8c82))))) (q (q (q (q (w 0x22e641d8831106a 0x2b140ca864f0fa1 0x18b423e806d077a 0x193e45580e902a6) (w 0x1f8458e8d230d7d 0x32fc088864e9187 0x193c128814e8c9f 0x9d412c88c31132)) (q (w 0x94631d81df032e 0x1f9c66883cf1ae9 0x94441d864f8e66 0x96431d88c3032e) (w 0x96444c425183be 0x350c0ea84f69217 0x77c3158251040a 0x1f740f087de84a3))) (q (q (w 0x7840ca8b5683c3 0x65c45c864f0a9a 0x5d20cbc1df1186 0x5440a789ff0052) (w 0x75427d8405061a 0x1f4a0f0c2051a86 0x78423d464f95f2 0x9440cb86990552)) (q (w 0x18ec0ef827504b2 0x6541f48ba4832f 0x223c3f18889079e 0x9640cb872f106e) (w 0x6543b341978c76 0x65e2bc819683c3 0x218400780131155 0x180436a83cf0d52)))) (q (q (q (w 0x35443c686af0f5a 0x4840b5425183fe 0x5fc64d819f09ee 0x18ac0ff82510a46) (w 0x2a4c12a8a510af2 0x9d40cb81ff1612 0x1f54212873c84a3 0x7860f087a484eb)) (q (w 0x18040ca83cf1165 0x31143578b4d0f5a 0x94412a81ff07d3 0x2cda0cbc19704b2) (w 0x3fc08983fb084a 0x199c32180cf029e 0x25ec1b586bf129e 0x2d343d68d3b0c02))) (q (q (w 0x954528878d0d5e 0x94612c820104ee 0xfa231dc0530129 0x94412c82550402) (w 0xe6c23c4197832e 0x15cc0cb4251888e 0x6cc1618842832f 0x18ec0a7439b8772)) (q (w 0x1d743d2444782a6 0x2fbc13c463b86d6 0x2e5445e85170436 0x12fc055466792de) (w 0x21542a8892d0992 0x2ba4605865d174a 0x33e45ac8195039a 0x213c42c88570fae)))))) (q (q (q (q (q (w 0x2cda055c85b0eea 0x19bc31d847b089a 0x311469d819511b2 0x11f22a8ca510c02) (w 0x18ee21b891b139a 0x10dc2a88ae90149 0x2ac23d84450ad6 0x8fc02782590cce)) (q (w 0x3112055c19704aa 0x2cdc1b58d4703c2 0x104c21b844d1a76 0x29440278cf908f6) (w 0x34ea027c2550402 0x13c30041e191e2 0x65c12a80ab0402 0x273434c404f8ae6))) (q (q (w 0x124c06940ab88fa 0x140c68888e911ce 0x2ae54980aa81a7 0x351a0cbc8df0fd9) (w 0x2f612a80bd03aa 0x1546116836d11c9 0x21863a781091085 0x13a455ccc91115)) (q (w 0x6fc4d5404f8aee 0x1f4c1e387d69173 0x20c41e787289187 0x22e60fa88b891bf) (w 0x22e45c386a90da9 0x7d43d18b5912d2 0x18ac12c82551192 0x239602783a30af2)))) (q (q (q (w 0xfa60fa825507d1 0x13c1d188e504b2 0x22dc13b86928747 0xe8e1d18a93009e) (w 0x2e1c30083cf0d51 0x1e8c36a89690d5e 0x7d445c82551192 0x13c31583a30d53)) (q (w 0x32a1d1c2590af2 0x32e12a8ad103fe 0x32c2bc862b0d51 0x32e02783a304b2) (w 0x13c06583e9156d 0x7ec65e40cb84b2 0x13c06582010747 0x21741e3883a8197))) (q (q (w 0x32e2bb80ca87d3 0x1c12354c3550e05 0x16623d1c81f06aa 0xd82216c553085a) (w 0x338c27d435b86b6 0x22de0ff8c4486c3 0x199a45cc6150cb1 0x199e2bb80cb04aa)) (q (w 0x15dc55782551a8d 0x2ada065c0cb0cce 0x35da027c0cb009e 0x2e1c3d68cff079e) (w 0x7d43578601188a 0x13c065825504b2 0x1eb41e38cf88197 0xf1c42b46678c02))))) (q (q (q (q (w 0x1f92357c88b106a 0x7ec02748c39186 0x1cc32c404f8196 0x95405e88bc8197) (w 0x1e8e3d18880817b 0x19d2027c579009d 0x314444d48bd878e 0x239e0b5825291cb)) (q (w 0x19fa4a7c12113fd 0x33041a0467f810e 0x1f603e8b9a92bb 0x305208ec11d1731) (w 0x44c32b4969982e 0x191a4bdc1250242 0x14ea4d5c1250242 0x22724e6c16502ce))) (q (q (w 0xdac133405d80ba 0x22764a882ba84cf 0x1a6a4a8caaf1acd 0xcec15782b70646) (w 0xad444e4a59942a 0x2abe4a18d6c913b 0x2e22568c48314e1 0x2342478005149a)) (q (w 0x293601f80e902a6 0xa2423d8437104d 0x1f443a18529007e 0x30a410a827295f3) (w 0x183c1428281121a 0x276432c852905f2 0x1d1419a81b10906 0x20c43f6882d0fa6)))) (q (q (q (w 0x2a9c57c84691416 0x1b40468aa9149a 0x8fc07f811502a6 0x3a40a7857901d2) (w 0x9de60e857704ee 0xa161d283a913f1 0x1454a86cd0c59 0x5ec695427784ee)) (q (w 0x24c4b442f98936 0x103c2198380866b 0x2e021d2c03f0822 0xea61de89b505de) (w 0x14a60bc86e1157d 0x16a42948b7b0a3d 0x11dc01f8b2f086e 0x336c01f84370aee))) (q (q (w 0x252c4a18577165e 0x2d4a366c03f086e 0x2a6a3e9c2b50646 0x25a620483a5024e) (w 0x147c1868a011535 0x25a42d485290fa6 0x15dc01f84370d9a 0xfc21b847704ee)) (q (w 0x20e423488248a53 0x14a62b985288d9b 0x19f432083a90c89 0x280448786470cea) (w 0x18ac2948b7704ee 0xfc23b88cd0aee 0x120c14287768753 0x15342818599097e))))))) (q (q (q (q (q (q (w 0x19d433e86410c8a 0x16bc487864711fe 0x49c18483a4850b 0x2ddc13b8a01050a) (w 0x104c2bb862b0a52 0x309454d42858752 0xea614282771402 0x49c1d480570749)) (q (w 0x15dc13b8a011536 0x2ee2142c573050a 0x2ba430043a58112 0x9545498c550c76) (w 0x1fbc414893d1252 0x43c485803f0762 0x9dc47f803f13fe 0x15dc1d285730762))) (q (q (w 0xa161428a95050a 0xea629f849d1761 0x2ec224ec8f1007d 0x2e0418383a905d2) (w 0xa1401f857308fa 0x2a8452c43a9893a 0x11f456583df113a 0xa1401f82770ae6)) (q (w 0xea41d887ef127a 0x267c1578a64893b 0x116a173ca5905ce 0x11f462a8397197e) (w 0xb9c1ca8b971512 0xa1401f82770ae6 0xea424e85770c56 0x2a6c1c086a0850b)))) (q (q (q (w 0x9dc62a84331402 0xa1401f8a950aee 0xa160448b9a84ef 0x270213bc57904ed) (w 0x33c63942e783aa 0xea62d78a28872f 0x67a000c0010181 0x329c3da40c18252)) (q (w 0x24e423d449d84ee 0x2a6454a8aa50a53 0x11a4413453f807e 0x1a861e7871c8c77) (w 0x239a3bbca7d067d 0x1418947d382ea 0x28e404488fe913b 0x11ec4bb868d067e))) (q (q (w 0x27a429f803f0d32 0xec413b80a3127a 0xfc4e28528919b 0x1d6a473c8cd0a7e) (w 0x101418485490bae 0x126c2ba8b810802 0xfc23d87f90942 0x21b459488b08eb7)) (q (w 0x2c8443488650eb6 0x126c1de85af19e2 0x21d42098871056e 0xfc423d853f1242) (w 0xfd401f89e90572 0x67a29fc8e7119a 0x2ac1428a890242 0xfc47b80a319ba))))) (q (q (q (q (w 0xec429f82a904ee 0xd5443c43b1952a 0x5bc3e9475b8e06 0x21d60938b4e8fa7) (w 0x1d0a31dc63b1075 0x1aa458c74508d2 0x11a441148cd83b2 0x2cc436c48e7906e)) (q (w 0x1404554859f12b2 0x16cc2d7852d03f6 0x1b66209849d04ee 0x1b040c38961126d) (w 0x2aac25f85dd115e 0x20743e882890db2 0x11a406b87e90ed6 0x16bc2ba80c10146))) (q (q (w 0xb5c15482770b66 0x175420982e9077a 0x1b344f4849d11ee 0x14fc23d84391162) (w 0x1f420c3c3b1007e 0xa2406080a308d2 0xea436089610b3a 0x22c40c388e70a9a)) (q (w 0x27a423d84130872 0xaa413b803f0b5e 0x18ec36683b10a7e 0x61e1d8803f11e2) (w 0x53c608856d17d5 0x11642008405011e 0x2e041a085c5086e 0x15d44f4847b05ca)))) (q (q (q (w 0xac41548277007e 0xea60c383b10a7e 0x12442bd802b0975 0xba4172834108b2) (w 0xec429f827713d2 0xd20c3c3a9030e 0xd607880f5017e 0x1f0c39d86bd0f5d)) (q (w 0xea66788bb284ef 0x61c1d8c58b08f9 0x6f45f0403f807e 0x236c0758152830f) (w 0x11a62b78b708803 0x127643488050575 0x8ca29fc02d0975 0x2a3a05fc0bf0412))) (q (q (w 0x291c0a84233824a 0x16ce60b8b888b5f 0x22b22eac50f18f9 0x16dc44645dd807e) (w 0x119c426463b8b7a 0x119a366c887104e 0x16e444546d98ece 0xd4444647678b6e)) (q (w 0x42414486329163 0x9ac3064633807e 0x19bc36784e908ce 0x341c46c88ad0d3e) (w 0xfc28185b9032a 0x1ae42ab426b85ea 0x1ae61a887d68aaf 0x184e01f818b0c25)))))) (q (q (q (q (q (w 0x1b6640b86d910a9 0x1b62456c2030de1 0xc9434d46d9807e 0x248603d867c91cf) (w 0x1b9a494cd1f0cf9 0xfc69146e7816a 0x24f631d8892926f 0x119a388c71110ad)) (q (w 0x7fc38949699316 0x27060398016936b 0x33fa262c5030989 0x2b5a4ecc25f03fe) (w 0xabc5d449e985ea 0x20942de882093f3 0x22142de888093ff 0x212c2de88469453))) (q (q (w 0x205c2df8824948f 0x33e42df87ac949b 0x215254ac2011513 0x2adc0d88a250b7e) (w 0x20f254cc03f04ca 0x21e254dc84b0b7e 0x3322552c87d0b7a 0x1d9c49e4aa78b7a)) (q (w 0x1c0c0c586f08ecf 0x2aa6471827a927b 0x2aae40b85bb104d 0x1ae63e886b90fc1) (w 0x5aa57cc71110b9 0x62c3e241bd837a 0x287442e4b0990f2 0xfc48b4a1d999a)))) (q (q (q (w 0x2c765458262922f 0x20924aac03f12a9 0xfc1da42218442 0x11d601f8474876b) (w 0xfea1fec03f07f9 0xfc1fc43fb807e 0xee601f83b887f3 0xeda1ddc03f0775)) (q (w 0xfc1ff43b7807e 0xcde01f833687ff 0x2b12563c03f158d 0xfc5894ac5807e) (w 0x2c5601f8b149627 0x16d2459c03f1165 0xfc57745b5807e 0x236601f88d895df))) (q (q (w 0x1e2232ec03f0cb9 0xfc5864789807e 0x2ca601f8b48961b 0x82517c03f145d) (w 0xfc1644021807e 0x294e01f8a528593 0x1e924cac03f1329 0xfc46047a5807e)) (q (w 0x2cbe01f8b729183 0x2ada57bc03f15ed 0xfc57a4ab7807e 0x1b7601f86dc95eb) (w 0x1382598c03f1a0d 0xfc25244e1807e 0xdce01f8372894b 0x24c25a4c03f1a01))))) (q (q (q (q (w 0xfc53c4931807e 0x2bfe01f8afe94f3 0x2e9a5a7c03f1a71 0xfc1484b57807e) (w 0x2dae01f8d5c8523 0x292a1cdc03f0735 0xfc5154a4b807e 0x2dce01f8ba49457)) (q (w 0x3582578c03f15e1 0xfc0cb4b77807e 0x137601f84dc832f 0x186a01fc03f009d) (w 0x161c448404f820e 0x186e2e085bb1112 0x14b25bdc98b07f9 0x11ec49783250b12))) (q (q (w 0x2e66404886d08fa 0x8045d2c25f14a1 0x2ea658183b8974f 0x2b9c1db46918d22) (w 0x10943194ae78b62 0x62c4ad83b88c67 0x1b7a4adc5b101ae 0x15bc5cc45138a26)) (q (w 0x1d3c14487dc9733 0xb0c34889449767 0x2e1c2dc878c8d23 0x29425e3c25f1773) (w 0xd8c42c4bef83aa 0x53c08786449817 0x191260ecae51952 0x272612c07f00f6)))) (q (q (q (w 0x2244fb413f827e 0x1912624cd1f1136 0x21ea629c0e301c2 0x208c2e08b570102) (w 0x7fc5d24c5586a2 0x80c4448c55111e 0x654235883718ba 0x19140a881130fc6)) (q (w 0x1cbc0ae8709184a 0x249a5d2cc4918a6 0x2cc5ae88230406 0x1cbc0ae8709174a) (w 0x2942493cc4918a6 0x31260ff8ba584ba 0x56c3978c558e12 0x249e493875502b2))) (q (q (w 0x23c4fb4c79829e 0x14c0878c1d0c8a 0x56c62a4c1d82a6 0x249c63c8c1d0eaa) (w 0x43c6128152983b 0x1c243aa8c55829e 0x3074397815d02b2 0x26c0a04927924e)) (q (w 0x52461280af0137 0xe41b380f2815f 0x83c26484c7076e 0x2c4c5b985f31606) (w 0x222411585bd11b2 0x223c1018263079e 0x3a464481950f8e 0x212432287e30032)))))))) (q (q (q (q (q (q (q (w 0x283c46d8be7106e 0x17a462a80cf015e 0x347c2fc81ff0bc2 0x1cbc493886d02be) (w 0x2162057c0970262 0x3ce49380e988f6 0x2554337837b07f9 0x1f8c00c819511b2)) (q (w 0x5445f3864501fe 0x2fa462888e51046 0x21ac1318a8b018e 0x10e401f88490f0e) (w 0x149431d8bc505ae 0x2024225888f089a 0x2bc23d841310da 0x20dc172892710b2))) (q (q (w 0x2024436847b178a 0x9220a0c92710b2 0x73c2fd415f964a 0x1b3c0f481eb0b3e) (w 0x16d42ee8b730c2a 0x1e1c4358a5f1262 0x19122f0c2930b6e 0x14042f08cdd1436)) (q (w 0x31c0fd87a90a5a 0xfc3e38a510456 0xb5c17282e90b6e 0x104c2268bc51122) (w 0x2e9c100888f01e6 0x21b41de81411112 0x2bc49388591012 0x2be493885908fa)))) (q (q (q (w 0x3ce0ca80610fc5 0x2cac2cf828d0919 0x132426385550aa6 0x17745b988b30d9e) (w 0x21ac447803f01e6 0xff20a0c787100e 0xb141bd8a23020e 0x19bc1dc83b7057e)) (q (w 0x3cc06b88d91606 0x10d4424825b0f8e 0x5044978837062e 0x11f423d83bd0826) (w 0x1e1c435880910da 0x1cbc3aa892710b2 0x13a0a0c823015e 0xb141bd83fd0212))) (q (q (w 0x19bc11783b9076e 0x2c5446c88b31606 0x21243e380f301ae 0x223c01f82d7106e) (w 0xef4209891b086e 0x21b423e847b118a 0x1e1c403886b1012 0x1d54397892710b2)) (q (w 0x208c0a08891015e 0x5064628890809f 0x21b42de85b9111e 0x123649388591012) (w 0x21b42468c4d009d 0x1c2449388591012 0x1cbc057875502ae 0x12361018888809f))))) (q (q (q (q (w 0x1d540ab8709009e 0x2e92027c72f015e 0x178602780af8402 0xe2426484c70445) (w 0x25544488b731166 0x104c48d83171092 0x11ec1de8adb1272 0x53c07f847d11ee)) (q (w 0x201c435880910da 0x73449388590f0e 0x98444785bd0eca 0x88e2f08889009e) (w 0x216411180f908f9 0x1b3a07cc04f124e 0x3e45d242238bba 0x23dc48d404f809e))) (q (q (w 0x17860d88b0c81f3 0x223a2f4c2e508b1 0x2f822fcc5bf0c36 0xb445f445fb837e) (w 0x18ee1b589548c37 0xffa2ecc5d90771 0x6d451148e586d6 0x2e9e190830e924f)) (q (w 0x1741898ce3038d 0x90c1ca405d83aa 0x2dc2121c4d50576 0x8443f044d598d2) (w 0x31360478150983b 0x2e0263cc48310b1 0xf7e50a83df113a 0x29aa44ec66f08cd)))) (q (q (q (w 0x29ae2d8818b0422 0x123e2a4848f15bd 0x7460e981d104e1 0x2b9a0e9c43716cd) (w 0xb0c4ad4adf8422 0x2d9e02285c292b7 0x5a652c8c71001 0x1eba653c011002a)) (q (w 0x32b663787dd1262 0xeea658c36b07f5 0xb042544cbd86d6 0x33062dc88268583) (w 0x16d2662cb030775 0x88c2cd4cc98c52 0x2f612d80bc8447 0xdac2cdcc3115dd))) (q (q (w 0x33460908d209863 0x1c7a66bc2ef07f9 0x27266dc15704ba 0x77417588ff00fe) (w 0x9ec64d891b0242 0x22642d2847d0b4e 0x8f411a825d105e 0x1fbc2c780c104be)) (q (w 0x2f9c089809a83bb 0x26e2c7823b03ba 0x5643a28113137d 0x97438f809b1056) (w 0x26e0ff86010b1e 0x2a720eeca550cb9 0x1bec12e86010402 0x163e2eb88130136)))))) (q (q (q (q (q (w 0x29560898a0317cd 0xfc30085bd1145 0x96e12a825b1072 0x55c3a28a550146) (w 0x26c37d858f0e3e 0x55c6b187448b1f 0x98412f871f186a 0x28c04d86fb105e)) (q (w 0x2b6447f471f84b6 0x30d4051858f12ee 0x1c7c12d882f04c6 0x53c06380ea8e3f) (w 0x97466d8745022e 0x163c04d86fb0e3e 0x11d204dc25b0146 0x1a7c32e41178832))) (q (q (w 0x140c2dc822284b7 0x2bbc4b488128447 0x49441488ff0bae 0x19722c7c0ff0d62) (w 0x25ac0a8471f917e 0x25ae0428a4492d3 0x75e26a81d71729 0x26bc4198ba709f9)) (q (w 0x16942c780e30c5a 0x76c20988ff04f2 0x67c2de857503aa 0x30448e89771936) (w 0x9744b6883903ae 0x164464e87ef04c2 0x13bc3d041d78146 0x26fc2d38cb50242)))) (q (q (q (w 0x8d40f28c69047a 0x13f6051852504c6 0x7a402383311665 0x25541fe861506e2) (w 0x6446c85b50cde 0x104c26d88ff1052 0x3fc09281210252 0x8f44df85a7196a)) (q (w 0x20dc26a81a5186a 0x1dbc41c85bd09fa 0x75c64e8525105e 0x13520ebc7990146) (w 0x13f60ea81db18ea 0x28c0eb825f0c02 0x916664824483af 0x16e43cc8c9d1691))) (q (q (w 0x25a22c7c1d71076 0x1cc40989770bae 0x7fc37d893100da 0x15d426a476f8f32) (w 0x16e43db876f1062 0x40405181d71076 0x4040d2858e8203 0x1dbe61a84d48203)) (q (w 0x4040c588310aea 0x1e6441787b704ba 0x11f452e41018146 0x20dc0808ac5077a) (w 0x20ec64e88310aea 0x1edc0c58a0703ae 0x163e2c781018f32 0x1edc13c82070489))))) (q (q (q (q (w 0x75c41d85b9193a 0x163c0d281010146 0x75e20d83fc8203 0x2612122c0cf19a5) (w 0x33440a7458f8332 0x22a23d0c98102a6 0x23fc01781f917d2 0x28c3d08121024a)) (q (w 0x23ec13d47a18202 0x40608080a30f42 0xb6e0bc856505b5 0x87647f821d18ad) (w 0x159608081fb1069 0x40441a84b10a59 0x13bc26a47a18c56 0x1e863d080a30922))) (q (q (w 0x3502454c91f1061 0x247e0f488fb80e6 0x20d40d285b50c2a 0x15943cc8c9d0202) (w 0x24c445449699026 0x23ec19b82bd03d6 0x13fc27b82ef0a56 0x236430a890712d2)) (q (w 0x40441a87b70b6a 0x1e6440987a1193a 0x1ac441448a98aca 0x84c41c8a1306e2) (w 0x62441881ab0ae2 0x8ac0f589310306 0x1bec30081a500e6 0x28c1008203123e)))) (q (q (q (w 0x20d43db87ed105a 0x16d430a88370202 0x1e6464e89171376 0x22a4419883b0aca) (w 0x119c41443719026 0x169c07f81290826 0x18040d28add04fa 0x28c1b88c39123e)) (q (w 0x18544198101106a 0x22a446c866f0b6a 0x15943cc8813193a 0x9f46008d1c86e3) (w 0xcfc51c8ac90df7 0xdc42b280a31762 0x40441a852d03b6 0xac1a048a989b6))) (q (q (w 0x17437d48fb8976 0x23ec16582d10d12 0x1fbc2c386010af6 0x146405181db0f42) (w 0x22a408088350a5a 0x1aca02ec37109b6 0x40441a852d03b6 0x23ec168821c8d67)) (q (w 0x1acc3008b970af6 0x1e84051805d1066 0x20d429681db06e2 0x177435f405d8202) (w 0x1afc2c08838843b 0x16944b842d18bba 0x327429582d10a96 0x134441c84bd0aca))))))) (q (q (q (q (q (w 0xb46080883500ba 0x20dc419871f189d 0x14ac68484f686e3 0x62c1b885b50c2a) (w 0x17425e82d11062 0x327408088350f6e 0x1763d085650f32 0x37e2db80df1071)) (q (w 0x31a44df850f0f01 0x30e42b282d183ca 0x20d405180df1076 0x30e4300805d0202) (w 0x20d402e80df1076 0x404451405d8202 0x123c09986d086e3 0x169c02c850f038e))) (q (q (w 0x158c13c827b0b4a 0x161c1b88601043e 0x17408088350fde 0xbd40ee41338146) (w 0xdc65ff827a83bb 0xe4c20180bb06fd 0x13de0c58b488807 0x87c13c81a513c2)) (q (w 0x14bc3db82010c02 0x4cc41d80df00ba 0x32740518101106a 0x1eba02ec5650f32) (w 0x2c2a051c19500c2 0xcea06fc3990642 0x28ec3e041018642 0xff2099c7c90b7a)))) (q (q (q (w 0x124425d45658212 0x79c0a946b38aea 0x7ca37dc0930da3 0x12e60498be10972) (w 0x312a0ebc10903ad 0x236238fcb170126 0x1e6616187819752 0x53a3d0c37d0621)) (q (w 0x30240a747b7957a 0x20e62a68af68fdf 0x259a41dca230769 0x1a321afc35906be) (w 0xcfc1a088a385ca 0x19ac4a683b89153 0x24e442383fd106a 0xef42098869100a))) (q (q (w 0x196c5bd8a468cd7 0x20d43b383b9086e 0xccc198866b07c6 0x104c1de88a91042) (w 0x11ec23e80cf01fe 0x1b4434815302a2 0x11ec451847c8663 0xf72335c33f0682)) (q (w 0xdec2e682df0d0a 0xf761b682f505ee 0x2014226844b0ecd 0x1d9a451c47b10d2) (w 0x201421b893907c6 0x9545c3491f90d2 0x25a45c780a492d3 0x15dc23e82550dc2))))) (q (q (q (w 0x294c1ee83fa8dc3 0x241445f898b0002 0x198c32f865b0bea 0x15d443c82c30772) (w 0x4241a486691112 0x19c40fc87e10e0e 0x200c5f4882104c6 0x35c3b388670f06)) (q (w 0x7a2000c72d0f8a 0x84430a87e1175a 0xdac0d98ae70cc6 0x256c43c85751112) (w 0x8145b482351042 0x1e9c06b85b102f2 0x1b843e2800104c6 0x246c56d82e50e5a))) (q (w 0x211c1d887670892 0x104c48f83bd0ea6 0x20d423d847d1146 0x215c1988869100a) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131950053294176),(1,14794586003383372562438),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(16,11677450286),(18,118757524668551),(21,12215181455),(26,25577393810344079191474193376373097957513098346513),(27,138555109933185),(31,16644497536),(37,12175328513094859710491),(39,16241279009),(40,8117486221324723585168),(42,102814673133707),(46,1491030),(47,3166841946425577600608726120151796729356886022),(48,12550848575),(62,129206508986507),(64,127007485730951),(77,704545),(81,12214329398),(82,139104597442794),(83,136905641173212),(85,9150639026582431850648),(86,1247046469598402444111371694857565554346160134192789567782743683227720),(87,133057081450610),(88,121508115734677),(94,1139542662825074871),(95,1032477053826651004975223906329),(96,14698430651),(99,99516339609744),(101,11142315349115366924305),(102,927821796849270862),(104,15772237997),(105,34714767716475112885402438281566097306805923577890),(111,70730646945145091423535298),(114,128654538793098),(116,133055671844960),(121,133053121708095),(124,9335079445721964363929),(126,995412625906122888),(128,121509928083654),(139,106390195055573522862243872),(140,990912328638898323),(141,98967590404112),(142,8412701696994047139979),(143,990912328639144093),(149,1094495119531794579),(153,113648177664763679797346358),(156,139104328958133),(157,9335169523209788121261),(159,8154168030943002083464),(160,75264561522086764667175026),(161,1396179110363324454),(165,84672664182919),(175,51509613241052680954902668067817742358),(180,6457112607209724887118),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873793445264703622),(187,873797843311214726),(191,13087703212),(195,69520134529876093897367686),(200,10847144907794660253702),(201,11585037196439035723823),(202,516155),(203,22951780374),(205,100067236438150),(206,579425458483194356599268393094),(207,13020651674),(209,1950115816007843848),(213,2170465435547780508135207559380998),(217,12618090910408166268950),(221,8929282580404407533741),(222,7158178969948368552070),(226,837765199746654346),(227,1053937981860438154),(228,8633913992245169733770),(229,1053944579064422538),(232,1414190210337841178),(233,626470808524578760987007107276),(235,12765583798203610259485),(238,38689611206323248063561770),(240,1139534412863864922),(242,16980476085),(243,113811198763143),(248,316941969865886788397945847837),(267,11289920813158069854226),(268,11289920815357093109778),(269,130307430187179),(270,25301090366),(272,9298276038911934242894),(273,4612208498113751007292),(275,2028466291749516073565333873770506),(276,1089971177462849682),(281,12550545547),(283,15975159621249294188566),(284,134705476690092),(289,616566986052672832369434681538),(290,11745239063),(294,125356876398764),(295,12550856874),(296,123709353599116),(297,9298240006267967209642),(301,24361566270),(307,111829881547431942942285874),(309,37783101309053563839307835),(310,1414163272303001642),(311,1414163272303001626),(312,1414163272302936090),(313,1414162721943142426),(314,8043618171438351753274),(315,6369256027706776000641441565368346),(322,15772278923),(327,11585118278274758623261),(328,76171477310785256679997502),(339,14794739153262386675778),(352,13208337187768711700553),(356,846849518089030855946956030024),(358,113812943519879),(360,9335137971623714734252),(361,113263121064070),(362,129758144356491),(365,1139547611030438069),(371,12483674283),(374,14698094739),(380,129207985717422),(382,12175256455500821782538),(383,1080977172749623354),(391,981897982156300426),(392,8634062630277010899082),(393,1053962173263995018),(394,1053962173398212746),(399,517250467903347459517702984790224400875586),(403,120406858768467),(404,139104395952301),(410,932341339932147846),(411,1504245711217672206),(414,113812742193227),(429,14942371661443848749073),(431,14315123814493300736017),(432,1062978718568890543),(440,1053945129088696492),(441,38689869460746876731506730),(442,12470512453668838203410),(444,76473708765688922161709228),(445,2028466291749516073564784185065478),(447,119860996235410),(448,133055135768722),(449,133055538421906),(458,129208052998349),(459,1396198905330753591),(460,1035941727306318018),(461,846820508149126327687409426454),(463,9298140877040802078813),(464,1228939),(465,132503433478190),(466,1695883),(468,76171514199766512648683714),(469,128657558978707),(471,82469412519982),(472,2040033),(474,1540279456911474758),(475,1540279456911474710),(476,1540279456911376406),(477,1540278906820018198),(495,8634112174271697117388),(496,9187505488733100589209),(500,1135030259722166361),(503,136354476007576),(505,100067639132214),(508,1558296054712647754),(509,1558296054712647706),(510,1558296054712582170),(511,1558295504352788506),(512,100065759838342),(513,14832787611),(516,120960977551507),(517,8117553796212875042955),(532,122408351372412926619615298),(533,9298239990320350371933),(534,114852675792889122365546525),(536,2515266406971510306941989988876316),(542,8412710713539151020189),(545,139102919409821),(547,927837190817448070),(549,1121521666641903773),(551,9335079443521531822237),(555,1135030266232520860),(556,129207314800838),(559,2596433184796295188168745448374294),(560,58491143595836943550005854831098126368),(561,1058466323049865370),(562,34760233285634986286137366),(563,12765628834750780792858),(564,1121499123767738538),(570,12987084341976316444704),(578,194620672491619),(579,194621209362531),(580,194621209395299),(582,133050638680176),(583,74962403921718345498902706),(584,16242262243),(587,277331515939597768003812868140),(590,1080980472493310064),(594,4722848401019082522671),(604,7637848362908904669318),(610,896306371543924372040243961903),(614,15100256345),(615,1139539913509396685),(618,133053457809578),(619,136355080093896),(620,136355549880520),(622,8458081755156015649691427482067026),(624,63145347830456800377835441619514777626),(635,4722830387719816208426),(638,1139547607473242285),(646,8670987648569691291822),(649,132506923385005),(654,139102986543277),(655,1080994218401956012),(656,9298244509318241878237),(657,1135039063399170220),(660,1026944424797077698),(666,1666447868389384290),(671,8560329705973257265287),(680,18943527406226800704871739053606010920),(683,14757935755252007075892),(684,13724936101522781667380),(685,13724936103172250435636),(690,12765561280205473407005),(692,1117027414004564148),(693,1117027414004367540),(694,138555110105300),(707,16980582641),(710,13892763793),(711,1040445325121503367),(717,4722888963653842223154),(727,129207784128651),(729,71032730763036967359168650),(730,28992077886),(737,14351864145614343323654),(738,14698537099),(739,14499438098204019736582),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,465523393786755840861655188370248951742470),(745,3449191),(746,76473450479738995181469900),(747,13892788359),(748,1400667868462891030),(749,3547451),(750,27717009470),(752,4722848400468722704410),(755,3219733),(756,1058466323519627465),(758,3318037),(759,3186967),(761,3514649),(762,3547417),(763,3514653),(764,133049564938337),(765,71032878246906568029356166),(766,14647165183078376472610),(767,3187043),(768,12081004630),(769,3187015),(770,120960977100942),(771,9003105606939358675099),(773,222108463186019),(774,14020088508102268911676),(777,38689426536200734379425806),(778,3547439),(779,3186995),(781,127007485976711),(782,3285347),(783,120409074057386),(785,76473561182699992212930731),(788,3547447),(789,16242229475),(790,13892763783),(791,111830250545370408986271794),(792,623987672972052396215984635936),(793,4612095886679368613917),(794,9298276025712023183453),(795,80273610948675),(796,3318087),(797,38689869393186286123597850),(798,3318099),(799,14942313105852063088706),(800,1035908187906162790),(801,103367622207080622914215958),(802,1089951383434608754),(803,1080944184179867760),(804,3187019),(806,262466865186225991416331452422),(807,1116994972370542650),(808,71032878431570647573921986),(809,1090000317541212365),(811,702641815480746012),(812,1360145915297783822),(814,28455206974),(816,2515308503280075497729613917339700),(819,1117015864971198553),(821,125359426756750),(823,3514715),(824,1139542659670909103),(825,1085496717980950733),(826,1116972981198831736),(828,47153715432770366409023521),(829,316947410622438421332469669935),(830,1053922586415644778),(831,12550791307),(832,125903880405126),(833,15705358563),(836,9335137989217176010933),(837,1067482319538315442),(838,1026942225639629000),(839,102266258841655),(840,255045270022387708618862878742),(841,1135030815786868892),(842,126457730367627),(844,136354542977176),(845,9150670557827942875336),(846,927841585306451985),(847,3481963),(848,7600743172038122463310),(849,2040035),(851,16980345013),(852,1035907086716551247),(853,3481969),(854,13208413754460270772294),(855,1117024664016519257),(856,14698373290),(857,1053969871657287846),(858,287236849716500806075570118703),(860,1080987069697179706),(862,94905289007684416478355482),(865,12618090910408166268998),(866,102266796662930),(867,6862873421734660751393),(868,32040223946947669726396443),(869,4612122917624927993888),(870,856730678146176996341057290266),(872,113811198689415),(873,122408203798455938494070850),(874,128654941454442),(875,125356406571179),(876,4746638506656493238599231621021722),(877,13893189777),(878,576493741612089370),(879,129758144315565),(881,601710194387062244390360170690),(882,136355549880545),(883,12483715223),(886,1360145915297783835),(887,9150639029324163661929),(893,13892968583),(896,702645114417979425),(904,8855491120847081283680),(905,113261778665550),(911,12215246902),(923,15101173917),(941,1080990364070625359),(942,1843293),(944,6899902018972895789110),(946,1253439),(947,138555110064257),(948,38689574245281106435366974),(950,8634085096041432768608),(951,1089996466700075188),(952,1090003058870198289),(953,981864992377716826),(955,1053963822732370062),(956,2454431560583041301546289728946210),(958,100065894138002),(960,4722762847470307754006),(962,2535600817311215543840439949131810),(964,38690090862199362336251929),(965,126458535731405),(966,138550546104444),(970,8486321992267675230262),(971,1026919682832433294),(972,38689426653311919024750614),(973,125356406595726),(975,1135030266030686301),(976,73450877604216796861325450),(977,1080992567254974570),(978,12765561280206010277917),(981,13651113095330339184727),(982,136351522848888),(987,819741453911638070),(1001,76171182131329593450250374),(1015,84672664125494),(1052,38690238458685345057439806),(1053,465522895143708307142464802077541291606022),(1072,8486484144393913065499),(1082,129207382007947),(1098,1117024662808625249),(1099,1117024664017289336),(1100,9298276029566891032728),(1101,10537255051),(1102,15827788350986566361114),(1103,9150621011627119288416),(1104,3449209),(1106,1657391190910009447),(1107,71032730812578761746538634),(1108,1026942225639661710),(1109,1117024658647875663),(1110,132503365402640),(1111,316949223900415307494430392345),(1112,1135039055814991951),(1113,576527280542253118),(1114,1139543762806857955),(1115,102266662166586),(1116,1950117466483318798),(1117,1080990364070625377),(1118,74958787886946954387333207),(1119,3481959),(1120,38689869460746876463071270),(1121,1117015865373171770),(1122,1139547610225057986),(1123,15839617219),(1124,12282355832),(1125,13892804747),(1126,112160656171146),(1127,1058448728514674830),(1128,11142297325370740170794),(1129,12550619179),(1130,9150233641035196211287),(1131,8855419025868775497821),(1132,28723642430),(1133,1204366),(1134,3800308532600990195754),(1135,1035911485299933273),(1136,12765583798204147130397),(1137,8965991420966902775942),(1138,12765664862997775466522),(1139,74962293182703810289180872),(1140,1657391190910009385),(1141,119310837670022),(1142,549957784193497929607120731413282958934050),(1143,139104396075240),(1144,16980386011),(1145,1139543212648317130),(1146,139100771680409),(1147,15101141145),(1148,16711950489),(1149,8560329705973861630134),(1150,13892968602),(1151,80273610948694),(1152,819733752497750062),(1153,3514721),(1154,3481935),(1155,3514703),(1156,3449143),(1157,9298276029566891253916),(1158,3416379),(1159,1134987379708313724),(1160,1008886590141939808),(1161,837749804301860922),(1162,837755852756664378),(1163,28186771518),(1164,1139536065151385753),(1165,9335079445721964413122),(1166,16980345005),(1168,8633733831765856927850),(1169,1080977172750008378),(1170,1008919575893254223),(1171,145657470238023674397888280710453490106374),(1172,8633783371911648034922),(1173,103372086810108639601950742),(1174,3481903),(1175,9187505493132019597506),(1176,576517380843626510),(1177,131955220938849),(1178,14698373298),(1179,27717009467),(1180,8412728729038447247554),(1181,8486511180284925698087),(1182,8486322008206566809616),(1183,103367400792108542938767439),(1184,309521584070549423609587621913),(1185,14765744323),(1186,108202661326189092844003375),(1187,1080987069697146934),(1188,1080990361252012111),(1189,16980418780),(1190,3449175),(1191,12550856851),(1192,626472622208528154501192302766),(1193,819735405792378934),(1194,4722780864068645797914),(1195,1080990369439334479),(1196,8486430115490425069607),(1198,70730646931628240864886918),(1199,1117015865104736310),(1200,3416445),(1201,113811198787734),(1202,13892796555),(1203,14315123807345938333762),(1204,131953677664368),(1205,129207314800785),(1207,2072805),(1209,11745312907),(1210,10336018579),(1211,12550611091),(1212,120409073827982),(1213,102814740168732),(1214,102814740168794),(1215,96217603424395),(1217,1693419988130209817),(1219,18136064257745605194104854),(1220,14698070163),(1221,3416411),(1222,2842967),(1223,96218677297287),(1224,1896072624640409638),(1225,1139536065151434946),(1226,38689020838445948128845853),(1227,136355549806721),(1228,1117015865105063990),(1229,129204361674891),(1230,123708951339183),(1231,126457260597382),(1232,8412728724089839616198),(1233,8486484121853924925523),(1234,13208413754460270542886),(1235,1058470170803527855),(1236,1117019166458519654),(1237,1080966725309087856),(1238,1080987068086222902),(1240,2973999),(1241,16443162776),(1242,113261778444366),(1243,1163291),(1244,127007485706375),(1245,3449203),(1246,136351657074840),(1247,12550840474),(1248,44131105699797614385815567),(1249,1080983767000817754),(1250,1695939),(1251,12765709902292852490266),(1252,2810159),(1253,8486484158686758821927),(1254,203417369329699),(1255,8486322025257252348046),(1256,129207784136843),(1257,12550586515),(1258,10537320595),(1259,299615645461891783585207672854),(1260,136904633884774),(1261,927841586380546102),(1262,15101288653),(1263,221199),(1264,7651246166),(1265,113809588076679),(1266,1163287),(1267,9298086840444423774301),(1268,109412398870107956041179215),(1269,12549775387),(1270,9187527987483609186358),(1271,2028471242602572963435951522136070),(1272,2028404384168011861222355525255174),(1273,2028466290842674116885172300431366),(1274,3416435),(1275,1089984369185931361),(1276,1008927827197239452),(1277,14698438810),(1278,7140022271285145518106149774426129),(1279,1117024662808698958),(1280,14698340499),(1281,10335936647),(1282,1121521666641985730),(1284,8053997654),(1285,7651115062),(1286,1228827),(1287,14698127502),(1288,1035941725963935914),(1289,13651153631026661179442),(1290,1053962173465329862),(1291,1008926723457204320),(1292,11208343687),(1293,13893157003),(1294,138554573062273),(1295,76170591763467142023053466),(1296,1121521666642108610),(1298,9150639005139001606187),(1299,120960977617083),(1300,1117024664687747178),(1301,58491143595840572172175143684769849376),(1302,71335294353922738880110792),(1303,7708172398800220013494626989596701),(1304,9298249013467222335693),(1305,10335928343),(1306,13893189807),(1307,14698029195),(1308,13893189767),(1310,13208332681418425950255),(1311,129207314800775),(1312,1058466322848465038),(1313,1080987062314328081),(1315,1117024663614005338),(1316,1080990369440186470),(1317,106390195055573522660458525),(1318,1117015866715676750),(1319,1139543212648317098),(1320,133052987965554),(1321,827016490278240978391219650574),(1323,16980344949),(1324,74962293200719308108980422),(1325,123153356161078),(1327,8929151952371149299727),(1328,12013715603),(1329,13651108582383788974135),(1330,1135039612953886924),(1331,13355827335),(1332,113813011087535),(1333,2616718075720597477497947719852074),(1334,16979501149),(1335,16617114724944771795730637837180223498),(1336,13355924648408021327914),(1337,8633913992245169840270),(1338,139102986543307),(1339,1693423836756484184),(1340,4722803382066447106074),(1341,3416427),(1342,128657693171867),(1343,16980476021),(1344,1843413),(1345,1035935120370294823),(1346,13355960682153647882282),(1347,132506990731465),(1348,1117015864971198593),(1349,131953543463056),(1350,2028404386284037923462673126735878),(1351,10335953035),(1352,1080983767000760399),(1353,136354543018136),(1354,1117025213772890241),(1355,10403078286),(1356,74962034901235487602073643),(1357,1117015867520983130),(1359,9335174022963675242690),(1360,76473450479740094625972418),(1361,990912329109119178),(1362,1117024664419311718),(1363,1116971881083052111),(1364,8965991420965225054342),(1365,1135030265225158734),(1366,15638208713),(1367,581900130890490747562029564038),(1368,108202698242195238399959087),(1369,133052651946000),(1370,131956429406352),(1371,12483674158),(1372,37783175050993312379519038),(1373,13208332681419566997542),(1374,819741454247182390),(1375,139104597319899),(1376,8670811983991209574535),(1377,1080992560543703057),(1378,563016481593032766),(1379,4722803382616941117472),(1380,1053937981860438159),(1381,9335137988668561154249),(1382,4612122917624525439038),(1383,84628054184646193696653329),(1384,109412029908202684592807978),(1385,8634067138824709456076),(1386,8670992152169519997106),(1387,13356005721448725102666),(1388,12550750347),(1389,8412728726838417309849),(1391,319423289999960846737145782294),(1392,139103993299117),(1393,1080963971429089297),(1394,86321730297995),(1395,38991104701387015014727702),(1396,1139547061408850093),(1397,316947410474810426097557692478),(1398,981886983818403975),(1399,27918336062),(1400,38690238350584107506073629),(1401,125356406595719),(1402,4612231017210392854588),(1403,4722929496601989447742),(1404,9298240005718076661856),(1405,12175256455500821782571),(1406,13624361099),(1407,576493741612023834),(1408,1080992563093913679),(1409,3514711),(1410,8633913996085943459883),(1411,13355929156955920621615),(1412,8855473083357954695207),(1414,576493191252230170),(1415,1843289),(1416,38688983890914605919617038),(1417,576494840855281686),(1418,4722758330125778305049),(1420,129207784521837),(1421,1080963972637048849),(1422,9150666024537742835856),(1423,13892698247),(1424,76171182131347190535807180),(1425,12618009843415447429145),(1426,247607957310063223079140941863),(1427,10537296012),(1428,846853145309220565352855535686),(1429,2535581007851665260734022372622370),(1430,133603213615258),(1431,4722888963654916128830),(1432,233104854622267),(1434,837769598330044479),(1435,98967590502428),(1436,1080987063388069905),(1437,10066550799),(1438,114852675792886373922201692),(1439,111838699712602522761609266),(1440,100067236438159),(1441,103375480398456633684475911),(1442,1094504467595583690),(1443,819733753772818478),(1444,576494840318345254),(1445,120960977182803),(1446,9298276038910189863029),(1447,4722884429816101527578),(1448,284754017687187866719820685337),(1449,1089992070801293514),(1450,284754017687187866719820660761),(1451,4722911480553876947006),(1452,136354475475033),(1453,13097638680886774136866),(1454,13892796561),(1455,128655411265710),(1456,1135039612953878729),(1457,1139543212648308937),(1458,11745280135),(1459,117570471080877648846643206),(1460,13893157009),(1461,38690238436166247341850686),(1462,297140974714950986839901093940),(1463,616566986015765833424005963970),(1464,1089973926376145066),(1465,576527279736946750),(1466,9187505493132153921730),(1467,4868288383326301830103629057163326),(1468,139104530301109),(1470,102814606041212),(1471,4237315833064303522959802078134545244209348674),(1472,126458401513674),(1473,1058466323519676623),(1474,819733754846912566),(1475,131953476337776),(1476,8670987639222433071242),(1477,111829881506892948957519927),(1478,921139219441970303187357958226),(1479,139104597401773),(1480,1089992070801252557),(1481,139104530170037),(1482,1139547061408858292),(1483,129207784562827),(1484,136905372737650),(1485,129206508961931),(1486,9335169526511544565977),(1487,127007486197961),(1488,70126220951332925597925510),(1489,1058448728716075162),(1490,133052450938994),(1491,995415378242396298),(1493,15235186860),(1494,12550815787),(1495,139104597450987),(1496,1135039612953886923),(1497,8486340029207381065789),(1498,136354476007629),(1499,11745304711),(1500,1135039059573702785),(1501,114852675792881974466011165),(1502,886441239347285044121161228386),(1503,2535600816102142132265419658395682),(1504,1094495670428213395),(1505,15200693644017212915800),(1506,8412728729037172129949),(1507,1135044011402559617),(1508,139104396075228),(1509,13892722759),(1510,139104395952333),(1511,120410617757883),(1512,7637771786870221488182),(1513,139104060448981),(1514,13651153631026661310546),(1515,120409073991837),(1516,129205167055002),(1517,120406792102030),(1518,932356186829086859),(1519,119861331779730),(1520,8486322025257252274310),(1521,34760011924706101771681818),(1522,896312544523829383),(1523,12550643854),(1524,13893157039),(1525,614092012594657278601729589426),(1526,1116992773347287094),(1527,133052987957362),(1528,133603213615274),(1529,842273196279382070),(1530,8670987648019868237962),(1531,133603213394067),(1532,1040454671439437878),(1533,8855094756801476567119),(1534,896316391606640786),(1537,6369300612288459218998474782474287),(1538,11543978038),(1539,11745312913),(1540,84122774093878),(1541,1089994262777307153),(1542,1950092726666346510),(1543,1008902533395914848),(1544,873796744135131270),(1545,927825092632322126),(1546,7158124910807975280774),(1547,13893132463),(1548,9298212975316300472413),(1549,8634085135073625366571),(1550,8855274888140710928435),(1551,1695879),(1552,122407096840672632358789126),(1553,3984978645767281827854),(1554,1089951383904444530),(1555,69518621698681120282239015),(1556,2089335797133173826439968242941962),(1557,111829918476942290041921591),(1558,129206173646957),(1559,129204025663563),(1560,38689906390257224972222514),(1561,12215238719),(1562,15302295723),(1563,29922832695026112912244742),(1564,139104463233197),(1565,100065759912075),(1566,133055739748498),(1567,837748702038319162),(1568,11585118260682304167978),(1569,8412728726837745918105),(1570,102266662387770),(1571,15503843463),(1572,133051175805042),(1574,13892796551),(1575,108203104088588605979025455),(1576,873797845257437327),(1577,1089955232597753970),(1578,1089957431553958002),(1580,1053965468308422745),(1581,7158178967197911695494),(1582,8929233021562488823895),(1583,121510666330258),(1584,1008919578712080442),(1585,1117024662808625169),(1586,1080966171660337169),(1587,96217603424391),(1588,12550840490),(1589,1135026963334570077),(1590,1008891537675518010),(1591,91282533493058972573622286),(1592,1026944423790395545),(1593,1396179110363324438),(1595,1080983771161567322),(1596,8929232996822739083360),(1597,8264979100320718872634),(1598,8707921672962785788108),(1599,9298212957725321977899),(1600,139100301975724),(1601,8634058125027780444298),(1602,136904902541418),(1603,1080992563093913697),(1604,136904499888263),(1605,599230684468377668925912498208),(1606,62266099870727869073277062),(1607,113262784815201),(1608,1008906383766847551),(1609,132503366434870),(1610,1053910490579599466),(1611,1117024658647875681),(1612,8265123232005697019962),(1613,1532043),(1615,100067638911030),(1616,15101288605),(1617,8412728729036769173657),(1618,15839289450),(1619,107212048482320),(1620,10268844167),(1621,127008626122806),(1622,747786514375157185347024445454),(1623,13208386729564038815782),(1624,12765664863547799822362),(1625,886401642303803698614343491631),(1626,1139544862251368629),(1627,1035907085978312783),(1628,1035951073423130726),(1629,129207985979598),(1630,12618090910408099020822),(1631,12282208403),(1632,1135020364452995150),(1633,579425459663898567307363958918),(1634,1932092074401251350),(1635,1035941171577012241),(1637,1117005966950203505),(1638,138554572284001),(1639,1026944424662884552),(1641,11745280145),(1642,8707921672960638042284),(1643,1558357077675171866),(1644,8929206002164486258781),(1646,13893181575),(1647,8855491099955487432747),(1648,108203325485551235583762502),(1650,13872528070710125273191),(1651,1135039063265132714),(1652,120410617364555),(1655,503677392283632035385616142014243649503270),(1656,1974501),(1658,67707889381477186628796509),(1659,68917036841262571194646621),(1660,123157383315552),(1661,47153494062834282639663137),(1663,126455918198886),(1665,9150620988537844391975),(1666,139103322177693),(1669,93694038682141518159069203),(1670,8634112112688173015079),(1673,113261912113215),(1674,10537345171),(1675,13020651677),(1676,1914089222441812010),(1677,1058466873409659027),(1679,10537279627),(1682,1090003616814358729),(1683,1085496716705767594),(1684,1026944423119003801),(1686,16980385949),(1687,14020538874662478503996),(1688,108211921663782136048042022),(1691,1134986279256989775),(1693,119858848432218),(1694,8855473044873370263623),(1695,896375582583995310105178890287),(1697,131957301559440),(1701,1080977172347584609),(1702,9298086840441269624910),(1703,1134990677303369817),(1705,1396193953971626022),(1706,31132053730108164133961754),(1707,8486186877131357364311),(1708,747781677786245809525953519654),(1709,7600761203479598972961),(1711,8855139800492855271457),(1714,1080990368231374945),(1715,76473450479738993033724076),(1717,584378731273512068515273982090),(1719,1080947480969617497),(1720,13892821131),(1721,837753100084912186),(1725,54407454853935372958818443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc6145828d0b91 0x16c41eec573007d 0x95e12b8b868b93 0xf3c148813906f1) (w 0x6fc0db82570e5a 0x15cc4458835049e 0x11f2127c5770b92 0x96c27542579152)) (q (w 0xa460e1827c84b7 0x22921bcc7f71a2d 0x1e7c1fe866d0d56 0x217442b871106f2) (w 0xabc19185a90d36 0x3fc02d8a7d0626 0x15bc42d82ef10a2 0xde641e857510a6))) (q (q (w 0x2fa40aa802f1985 0x15dc2ba8c910126 0x1a7c46984e88cbf 0xdc388865f0cba) (w 0xc8c2d4869b10ba 0xc4c18a82af0642 0x15d42b782ef10a2 0xde457e837910aa)) (q (w 0xc8e2a0827a862b 0x1ac211bc2370b69 0x2be218ac31503aa 0x227c452858114fe) (w 0x214c2b7885b10ae 0x6c427b43798aea 0x76c1bc81f70f3a 0x1afc35285770f76)))) (q (q (q (w 0x21542ba88530bba 0x265a1bcc7d7032a 0xde427bc56f0402 0x30e44cb4315862a) (w 0xfc5b84379806e 0x2be40fb80208a83 0x215412d84e50362 0x7de0ca8aef14f6)) (q (w 0x2b1458983a71425 0x20ac3dd82110cbf 0x7dc24188530af2 0x6541778aef13ea) (w 0x169442e85410fae 0x216c42c81db0ad2 0x215418a81d506f2 0x26c446841f782f2))) (q (q (w 0x7d43ce81b109d6 0x214c3eb8483032a 0x15cc2b88a5b08d2 0x21640ea81f70afa) (w 0x21540bc82ef062a 0x27d42a6853683ef 0xde45ca8aef10ba 0x8fc2b9820714b6)) (q (w 0x14bc0bc8b7104f2 0x2c1c1008af8862b 0x15a457785a514f6 0xc543eb817906f2) (w 0x215429781db03aa 0x24242e98cee8a83 0x62c307861113ea 0x214c415821111a2))))) (q (q (q (q (w 0x15042be857114b6 0x215418a87d70362 0x205a18ac1d503b6 0x12bc4a282bd0686) (w 0x24c40c588bf00da 0x214c3dd882b0cba 0x21642ba857709ee 0x32420fbc1f7062a)) (q (w 0x214a18ac5b107ba 0x15062bc857718f2 0x20ac2d2865f10b9 0x15c4108885b0ad2) (w 0x120c5b888530fae 0x15043dd81790a5e 0x215a2b4caef13ea 0x234426f88a50402))) (q (q (w 0x15bc2ba885b10a6 0x1aac496856910b2 0x1eec0ea81db0cba 0x1e7418a81f70a82) (w 0x120c42944df90aa 0x13dc1bc88590ae2 0x1e7442a81f709be 0x2c320fbc1f5062a)) (q (w 0x16e446c43158422 0x1a0c34585a486f3 0x137e2ba853d0a8e 0xa6414e84e50ffd) (w 0x90e28882428a83 0x151e52781d51acd 0x1f8c44181b11691 0x22245cc888e8ad3)))) (q (q (q (w 0x294232fc5b90b6e 0x26fc61a4669847a 0x2b62336c11304fa 0x337451641c38386) (w 0x2ebc27a839d174e 0x22d40e1850f0b52 0xee01d809c8387 0x16d2345c50f1949)) (q (w 0x1db442946ab981a 0x1b861e486e88d63 0x25345638327076d 0xb0c65e4327922e) (w 0x1476224851c8e23 0x20523b6cd6f10ad 0x117c423439b8736 0x2a642df87d688bf))) (q (q (w 0x161c555479d944a 0x27143f547a7949a 0x229606b83b89147 0x8fc03048d38792) (w 0x24c54b88fc923f 0x16c368891292b7 0x654049895b11fa 0x344a368ca35123e)) (q (w 0x1e42368c6d1047e 0x8fc14986d100c2 0xf7461946d1832a 0x172405147918b62) (w 0x157405245c98da2 0x2e1c2de87ac8da3 0x25c612a81ff12db 0x291a4c0ccc11041)))))) (q (q (q (q (q (w 0x10dc055498591e2 0x1d9c4cb880d1232 0x16f4574891d10e2 0x1eb24d7c7670aee) (w 0x26be2de89af04aa 0x285408482bd17c5 0x104c2248437148e 0xf3c4b48ae9123a)) (q (w 0x22243a989190e5a 0x1f844458805106a 0x15dc69689af10d2 0xf744ff89970ece) (w 0x16dc3c649698ae6 0x197c44849af8f5a 0x281e12a89ae8cbf 0x15cc1ee8a238402))) (q (q (w 0xdc1ee4a2d92d2 0x1bfc2df870a87bb 0x80412a8a889477 0x161c01f8a458b0e) (w 0x246a526c969145a 0x11f4478847b1596 0x29344518a5599e2 0x1c4a516c969145a)) (q (w 0x28b44b4820104aa 0x28b62db882492d3 0x15cc01f85bd1191 0x2f2127c969049e) (w 0x25c4545896d0276 0x93c4b4803f0ece 0x5fc52a40bd8ae6 0x281c12a8a450e26)))) (q (q (q (w 0x15cc05e803f0402 0x4ee21f8b90817b 0x11d2127c17916e1 0x127c10d48c9878e) (w 0x32a451b867c8437 0x16ec525496985da 0x292e21f8bcc940f 0x45a468c29311a1)) (q (w 0x16dc21641178b76 0x1e8600687a0885b 0x1482234c57308d1 0x33c434d452199e2) (w 0x29364e283988d37 0x172252dc3550b91 0x133c51849d793ae 0x2fe14080be899f))) (q (q (w 0xb42473c2af11cd 0x16e45b542d182f2 0x29762dd8af09463 0x1e4201ac1570069) (w 0x2f1c3b34a7f83be 0x2a662de8b56952f 0x239a309c2930c25 0x16dc41c48e7856e)) (q (w 0x2a7612e80089073 0x319a191c3230a91 0xa942a44aab81c6 0x137c303448f891e) (w 0xdc226fc27b0b4e 0x30d2565c5a90a36 0x4243a44ad984ba 0xfc522899695bb))))) (q (q (q (q (w 0x288c3b343dd87ba 0x11ec1ee803f086e 0x2a9c0004a2387ba 0x1c2c2de8706948b) (w 0x212c2db884c954f 0x108c20f863e95e3 0x1c342db870a883f 0x2bf610189708847)) (q (w 0xe8c03982550235 0x2c1e1008afd017a 0x95401081f512d9 0x2bf45838aa700e6) (w 0x2a9e01f80bd0b62 0x2bf63f285b70fcd 0x242e511890b07b9 0x262c583c75d08cd))) (q (q (w 0x1b54585c6590c1e 0x77c6228d670212 0x25bc1264b179756 0x34ec59b8b17049b) (w 0x288c1ee890b04aa 0x2f410083a3154e 0x2a9c58580bc9217 0xf7412a8d3b0746)) (q (w 0xfa511c2011446 0x77c6b38aa7935e 0x80412a8bab0746 0xa46bd8094962f) (w 0x96465f8151029e 0x2c5c36a8a2301fe 0x80c05e832d188a 0x242c12a83a303be)))) (q (q (q (w 0x93455342598402 0x956100825504b2 0x2474222856b0149 0x1d5c2de875284b3) (w 0x242e4b88a448747 0x25c63f085bd0fc9 0x11ac12a890b007d 0xfe2b980bd07ba)) (q (w 0x34da05ec0730e0d 0x195a000c0010b72 0x2b1a12ac90f140e 0x148c63e43dd93ce) (w 0x215457c81dc9217 0x279e50e883d102e 0x224a511c419104d 0x158c4494aa78b4e))) (q (q (w 0x288c40a455f8abe 0x2be616183b49447 0x103e2078c3d0821 0x86e27a821b09fd) (w 0x1a4c36d8ccf08f9 0x476184811c962f 0x233c090803102d1 0x5a666c88908063)) (q (w 0x172599cd3d1041 0x35c3944b57807e 0x2dae57c83b70f82 0x1e225bdc3c716ad) (w 0x2fb40994b9586d6 0x29e05385ac8267 0x1fcc3d98b510e35 0x2d461618ce08b5b))))))) (q (q (q (q (q (q (w 0x11343a687411235 0x1f6c3e7891a9753 0x2f360d88afe978f 0x2f8e4fa8a571855) (w 0x98a5ffcc9f0de1 0x30c44114c01807e 0x1972409c813102a 0x99c43c4c31920a)) (q (w 0x20d444488471102 0x20a45a888429873 0x166a414c84b108a 0x27ae1b5863b13d6) (w 0x1e9261ec03f00c1 0x26361b581b3131a 0x312e15282a109fd 0x87c61a4c57837e))) (q (q (w 0x184a633c27b04fa 0x342a63ac1af00ea 0xad41214c7981b2 0x1f7c24187dc8487) (w 0x1e563ca87c298fb 0xaea648c1b111a1 0xcda2f4cb830bd2 0x174c4a24b83920e)) (q (w 0xcdc309891709c6 0x922271c2c31862 0x16d43148b73075a 0x1b745928afe875b) (w 0x32761858bdc9863 0x283a652c54d1855 0x135a501c1151406 0x1eac41644d7955a)))) (q (q (q (w 0x1264249883f10d6 0x1c2c317870c8933 0xa44f1462f8dfa 0x20b658183b68f57) (w 0x20fe05b80b308c5 0x2ab62df85bb1929 0x22e002808b030d 0x26920c3c1850f09)) (q (w 0x149c41c4cbd8586 0x11b456287569983 0x8b4476446d8e92 0x160467284c9177e) (w 0x18fc285854d0b7a 0x2bd441c89bb0a12 0x1cfc39a874b122e 0x1afc2a68a310b7a))) (q (q (w 0x16f41e883d50bba 0x8b623687490eae 0x8b42ee8cc11785 0x1d5c2a685bd08da) (w 0x15342de8582845b 0x2c3c3ab85bd043a 0xdac56f421d845a 0xb0c2ba874e845b)) (q (w 0x1ce2236cb030772 0x15d43a7818b03f6 0x189c124803f0e76 0x1d0452a874308da) (w 0xef401f873b0b62 0x23dc5d4847a88db 0x1c3c06b846c8a17 0x1cec2b783a30a16))))) (q (q (q (q (w 0xbd41fc446d807e 0x1d0c209898b0ea2 0x295423d865b1542 0xdac06b81b31526) (w 0x11b428587550e1e 0xfc39d87410e9a 0x1d143a38587077a 0x23141d1446d91e2)) (q (w 0x11b63a0874d08da 0x144428983610389 0x1c120e2cd270606 0x214a181c81f00e6) (w 0x1a3c05143619aae 0x339c5f8862a8a17 0x144e0df81fb0f36 0x7e43f08a5b0de5))) (q (q (w 0x1e4461e819503f6 0x97c0fa8b348d1f 0x1f8a39ac791007e 0x275c3ee89410aea) (w 0x35c32781fb0fc2 0x1f9402e87af0e2e 0xfc3b28791032a 0x1cd601f80610e6a)) (q (w 0x1eec39188af10b5 0x2e9412e81ba8e73 0x309401d41bb807e 0x70c23d8a8b1236) (w 0x6fc090864510da 0x2fbc12f8a9300d6 0x4944048d170376 0xee01f84d503aa)))) (q (q (q (w 0x2262035ca5f0d55 0x13545f7825f0076 0x202468b803f0376 0xcec27684ba8077) (w 0xaec26982cb150e 0x12cc4d041c39a4e 0x11ec0e18b610a42 0xac498887b1502)) (q (w 0x11f423d88a900da 0x1f1c32f880910da 0x10741b387688057 0x6fc673441d8e6a) (w 0x6660cc898e8967 0x274a079c03f01e5 0x1aae01f8229016a 0x2b1c6458c5d1411))) (q (q (w 0x21642fc80f30e7f 0x1aae11a86aa8e83 0x2d240c58b1513c1 0x1d1601f87c701e6) (w 0x16d23a5c3c7140d 0x154629476581e6 0x9e202ac14f02a2 0x4940dd86ab01ca)) (q (w 0x6a4001405580aa 0x172c10c861903d2 0x3d412480a10036 0x18a411784c901e2) (w 0x22cc5b986150bea 0x20dc1e785b5162a 0x3cc43588070f0e 0x1f1c44787a904ca)))))) (q (q (q (q (q (w 0x28602a872f007e 0x6a6079846b0e7d 0x1f1c498857110f5 0x222405087a9007e) (w 0x28406b88368143 0x154397803f0f8e 0x6ee12f8c348143 0x16f4447821984f2)) (q (w 0x2224355886d0142 0x24d442440a1809e 0x2f9c3aa422f8836 0x17e402781a9045e) (w 0x19a42d341a980da 0x9e401d80e4845f 0xee09281290d56 0x1aac0d4885902a2))) (q (q (w 0x286050806d00aa 0x16e4447814110b1 0x202443685bd0bf2 0x6a602a87408283) (w 0x104c20c822f1121 0x80442488590352 0x13c419d41a98142 0x6ec34c8a870596)) (q (w 0x1b44988ac910f6 0x11f452a88a90056 0x1ea4404886d08f6 0x80402a803f0f8e) (w 0x13c0d440558142 0x69426a405580aa 0x80c079803f00d6 0x15605087a900aa)))) (q (q (q (w 0x15602a86ab1269 0x17e442c803b04f5 0x295201dc6ab00aa 0x17e442c865f1012) (w 0x80c52f8b0a80ab 0x1d5408480551046 0x17e442c865f1a5a 0x254202ac8490fc6)) (q (w 0x2e6402a8883116a 0x17e442c865f0f52 0x21b446240558076 0x22242de888f1012) (w 0x17e442c865f00aa 0x7443428d3e80ab 0x2c341078a8d0b9a 0x1b4037815101fe))) (q (q (w 0x32440f481890306 0x21ac40387871692 0x18540d8803f0f8e 0x197434f87650bb6) (w 0x74461b40a181e6 0x208c0ee8a7100ea 0x83c12e825f0156 0x1b411589b7161a)) (q (w 0x7a452881890306 0x28438481ff1692 0x6c4424803f0f8e 0x1d942ed86150fc6) (w 0x3cc32e869f09b6 0x35c694872e8353 0xfc3e3880910da 0x7ac5928b12845f))))) (q (q (q (q (w 0x13c62da861503d2 0x201c278822f106d 0x3cc01f87c710d6 0x226c3d58644845f) (w 0x1b452f88db02a6 0xec02a87e3045e 0x2954015422f8f52 0x1932015c03f1012)) (q (w 0xc6c12481eb003a 0x2bfc618820f009a 0xa2414789951776 0x201c3c3889102d2) (w 0x6a401f87c710d6 0x21243f187550212 0x16d42ed86290c2a 0x760798aef12c2))) (q (q (w 0x7448c88c504c5 0x2024436802b1516 0xec11787a9007e 0xec173832d00aa) (w 0x53c5768446803b 0x7452f84f1019e 0x3cc4358807045e 0x1543f1803f0f8e)) (q (w 0x27c200ec7a90076 0x69c0c481830456 0x7a40f58a51035e 0x21ac403878703fe) (w 0x27c01f87c701e6 0x54c029812f00da 0x16d430a80cf029e 0x3aa015c7e301e6)))) (q (q (q (w 0x2bb40ff8a5104ba 0x1b40a888db02a6 0x21ac403802b09e2 0x1f8c01f87c701e6) (w 0x14e0678c548057 0xdb401c85c70bbd 0xedc07a84c70992 0x223c397883716e6)) (q (w 0x97c12e804f077a 0x80c4448a5108fa 0x1e1c278807700ea 0xfc3e3886b100e) (w 0x7fc58185f3012e 0xac07988d900a6 0x22a2015c8490fc6 0x208c23e847b010a))) (q (q (w 0x1ea4436801d0056 0x13c200ec0550076 0x1e0415e834100da 0x201c2c3888f078e) (w 0x3cc01f87c710d6 0x35c057872e8057 0xae01f87c70056 0x3ac0c58c4710f5)) (q (w 0x33c0598ba50492 0x2140ff815302a2 0xac4448c0b0e12 0x1ea407985b50c52) (w 0xec3f1803f0f8e 0x208c00e885900aa 0xf1c130888e8057 0x216407986cb18ba)))))))) (q (q (q (q (q (q (q (w 0x74424802b1122 0x13c2015c837009e 0x1cbc06b88d30666 0xfc3e3886b100e) (w 0x20dc07988d91606 0x31244fb403990b2 0x21640158039065a 0x1f8c3d48055003a)) (q (w 0x12344fb401d8076 0x14a2015c32d06a2 0x21b4404803991ee 0x14e01580e8809f) (w 0x2dcc0d180ef0491 0x154c3c28bbf0306 0xa245dd859d0aaa 0x24e421c82d70eaa))) (q (q (w 0x1e1c44480530826 0x16d43148891100e 0x23c432f8aef12c2 0x21b440480f30fc6) (w 0x1cbc01f87c7111e 0x740158859009e 0x1aa029c7a90076 0x80c06b8b1502be)) (q (w 0x18a44358807106e 0x1f8c478865f0b6a 0x1cbc01f87c701e6 0xac42c804f00a6) (w 0x1ea401d801d065a 0x2164404886d1442 0x1162015c01d0056 0xec286862b096a)))) (q (q (q (w 0x13e00e802b1046 0x220c3f181410141 0x22cc1c4837480a7 0x31745918655111e) (w 0x21ec4f080030ae2 0x3244107818900de 0x1e1c3a2856903d2 0x3b401f87c7100e)) (q (w 0x245c4a687e30362 0x21642fc865d125a 0xe1fa80f31106 0xc52a865f0141) (w 0x1f8c40480531112 0xac411804f1106 0xe00e87a90076 0x22443348cb514a1))) (q (q (w 0x1d5448686bd03fe 0x5445078aef01fe 0x220c07980850282 0x1ea402782031112) (w 0x208c00e803b0fc6 0xe00187090056 0x175c17685c50c89 0x208c001872f003a)) (q (w 0xf1c1dc40038056 0xbbc4e3401d8586 0x30ec4e8897e8057 0x1401f8be1096e) (w 0xee04381c11336 0x2b02027c11112e5 0xf3c4524053811a 0x7ec3b88ab280ab))))) (q (q (q (q (w 0x24c335406b8006 0x216443683551046 0x7ec4448ab300d6 0x1cc37440038006) (w 0x2861448af480d7 0x2e32057c54d0445 0x120c4f440e98d76 0x16e414486dc81df)) (q (w 0x105420b896681e7 0x57e61d8ae48283 0xa0b4c5750005 0x161c39641a38ade) (w 0x1ccc2df85c10e62 0x158c31141a98b76 0x7ec0fa824d17e2 0x7ec338824c8447))) (q (q (w 0x8bc0db824e845f 0x1eea111c03f0446 0x1c8a117c7c50b82 0x75412741a98352) (w 0x13f4131424f807e 0x22ca246c179007e 0xef424e880d0b7a 0x152c23e88f718e2)) (q (w 0x111427e81db0b4a 0x24740308201091a 0x11164b7803f0a3a 0x1154155802511c5) (w 0x16944fc856107d6 0x76c058812904f2 0x326c6338c3504c2 0x5e44b7866d123a)))) (q (q (q (w 0x216a012c445049e 0x2c64cb870b13fa 0x862012c0250919 0xfc3b7421992de) (w 0x15bc10c823512de 0x211c2e0883c8433 0xfae01f8b1c849f 0x8f411a84df0af5)) (q (w 0x111610c803f04c6 0x214c42b84bf0e71 0x12364cb885b1276 0x127639680d70f89) (w 0x12de39180d71255 0x215c24e88d708bd 0x98c11a893488bf 0x14fa26fc219007e))) (q (q (w 0x5ac03f815317fa 0x27e422a84d9055a 0xfac4b7866d0242 0x13bc28a85a705a2) (w 0x8f44df805901ca 0xfc13181e518d2 0x864111844509be 0x246c167816a88ab)) (q (w 0x28640cd42cf853e 0x48416784bb1682 0x169c27784550dca 0x26fc0f2805901ca) (w 0x98c63482d1047a 0x25bc01f8219088a 0xd8c49e419b8446 0x23d40cd42199612)))))) (q (q (q (q (q (w 0x170460d4025804a 0x2adc3ce858719be 0xb3e2e08aac8337 0xb4616788f910a9) (w 0x261c222c0d700b9 0x112c3a881090512 0x15c439588770316 0x84451082d1108a)) (q (w 0x1f0c2be8b99192a 0x21544328801007e 0x8b2168c881059e 0xef402e822d81ae) (w 0x1f0c167885508fa 0x23c44224455807e 0x1156167885508aa 0x62c16185d90491))) (q (q (w 0x17406b857510ee 0x295423e881f077a 0x1f0c2d884550006 0xb3c42a8801007e) (w 0x115448c872a88ab 0xb4451285b718fe 0x219440081df0fbe 0xb4644082cf10aa)) (q (w 0x16dc44282011909 0x22041688025110e 0x28a4462888685a3 0x215416885250b72) (w 0xb464008865059e 0x66c3eb85bb18fd 0x66e16881b103be 0x54461d80290129)))) (q (q (q (w 0x3aa22ac03f029e 0x115457684470166 0x13f610184df807e 0x11ec224844d15b6) (w 0x25c452a88f108fa 0x6c43ed87cf03be 0x1f3c3ed88c505a2 0x145601282d10362)) (q (w 0x147640885b71019 0x26ba294c17d135d 0x162c3b3820118d2 0x209a29fc1a50a2a) (w 0x5e42344561945a 0x1c342dc87068ad3 0x1f2c2dc87c48b17 0x14fc23e45cb807e))) (q (q (w 0x176658781b28a7f 0x177e12486271606 0x17d60c585b101ae 0x1f542fa88f90e2d) (w 0x2e643e787db1442 0x1740d887dd15fa 0x2bf42dc87e10ae2 0x145429f8b0518fe)) (q (w 0xb4616881b1007e 0x145667c85bb0f19 0x80429fc58704be 0xdc634824c8b77) (w 0x2dc22ddc2010b76 0x28744cb82db0da2 0xfc168819b0b76 0x16e4402419b834a))))) (q (q (q (q (w 0x16f43e442d19022 0x1cc216dc03f0f8a 0x21522ddc7330b6e 0xecc02e42cf859e) (w 0xfc241853b095e 0x92c2e9860f13ea 0x16c446886111212 0x128411c45f58316)) (q (w 0x80411a8c808473 0x15c446e8cfe8bf3 0x16c411a8c93135e 0x804103819b007e) (w 0x1f2c2db87c88c33 0x17e62fc86188c47 0x1b1230cc5b90e65 0x191601f86e714c2))) (q (q (w 0x1d9c54b81d50ad2 0x9432245698bf2 0x16e443c45698ad2 0xfc31145f990fe) (w 0x1f5c2df87e48c47 0x193612f80368c8b 0x145632682010a29 0x193643f85b710f9)) (q (w 0x33fa32fc57119fd 0x324a334c20104be 0xec428a46ab84be 0x135c290847a8763) (w 0x2a4a26bc3b10a2a 0x2d8454082bb04ba 0x147429489af09ae 0xec628a82010762)))) (q (q (q (w 0x9427e44d794aa 0x228c0ef8c7109ae 0xec422684370892 0x169a26bc47b19e2) (w 0x146454482bb0ace 0x13f64a585870a36 0xb2c5c9849111f5 0x146c27e8a8909a6)) (q (w 0x27142c3803f0b52 0x1fdc2df880c89fb 0x2a242af80028a2b 0x152c280851b0d6a) (w 0x26642c88aa70b52 0xb3c4d48587007e 0x77c2b48acb0c8a 0x13f41d8858709ae))) (q (q (w 0x14a626b87a70762 0x152c35a84fd1351 0x2e4c2d385010006 0xb3c0fb8a890b52) (w 0xec42c3803f1332 0x14a42df84d70f4e 0x80412e8a8883ef 0x2d6411644fd8b0e)) (q (w 0xfc02e89990352 0x2b2c0fb8644845b 0x161c26b856903be 0x14bc2bd41f78762) (w 0xfc1d885870a53 0x134c1658ba08abf 0x4ec4b782bb188e 0x157c1168a9b0876))))))) (q (q (q (q (q (q (w 0x77c01f852f0922 0x161c0fb85150f4e 0x7de1d884d709fa 0xedc331861511a1) (w 0x2a242b18beb06ca 0x1745ac84f701ae 0x15a40cd85751352 0x161c28a803f1332)) (q (w 0x135c1d884fd0352 0x19144de83708353 0x13f40d4800303ee 0x135c2b481df007e) (w 0x139a0d4c3b10b0e 0x62c24181ed1362 0x9745ac41f78b62 0x158c2a4836515f2))) (q (q (w 0x253402e82011512 0x7dc0f680030c22 0x16c434189a90316 0xb3c0d485690336) (w 0xec42c3803f1332 0x3405b8c8c83ef 0x3fc208840f000e 0x1914001821104e6)) (q (w 0xbd454d80250aea 0x243453d84e905de 0x16c410181e90c1e 0x6a4196819b03be) (w 0x161c01f8999059e 0x28ea0fbc1f70762 0x172116c0730406 0x16a420983f906d6)))) (q (q (q (w 0x2a6c17a8003007e 0x161c28a8b790d12 0x80454482cf150e 0x29ac322443b8b0e) (w 0x120c2d2854b06e2 0x15a40ef843b1352 0x262c01f8999059e 0x66c2d881e90c1e)) (q (w 0x8045448b790006 0x6a411681f70a02 0x5420fbc3b10b0e 0x3c04a812f825e) (w 0x80c10080130012 0x2de421b844d004a 0x8b64b781df0b52 0x1cc61182f503c1))) (q (q (w 0x78636a811b188a 0xa8c2018c7108a9 0x7842b18b93091e 0x15a40ef8203004a) (w 0x146c280896f0b0e 0xcb40fb822d0a32 0x137a116c3b10352 0x7841968d2d04ba)) (q (w 0x146c0ef856906e2 0x6a40fb82030a02 0x159c0e944038762 0xdc40f08403157e) (w 0x140428d85190406 0xcb41d8856903be 0x6a611681f70352 0x2f4c2d281e50ad5))))) (q (q (q (q (w 0x8b41d881f70b0e 0x10dc4a141a98352 0x1f842e087d683a7 0x79652289fe83c3) (w 0x68a0fbc5b9108d 0x35c30c422d8a66 0xdc62e5803f093a 0xec65c385c119f1)) (q (w 0x100e4cb81091309 0xec221dc23d12d9 0x8442fa44d383fe 0x214c2e0887889af) (w 0x66c0f084d70ae2 0x2d7c0d486d10006 0x2f1a27bc1df0ad2 0x11b4497805d0b5a))) (q (q (w 0x112421b844d07c6 0x29c0bd847d0826 0xc01f8d43040a 0x15a45af81a90da2) (w 0x29e27b826103be 0x97c62284d70cbd 0xc5af80a703fe 0x15a40cd81df0da2)) (q (w 0x200454f40a78352 0x11ec05382cf10ca 0x8ba053c0a7059e 0x29c3df87b3118a) (w 0x25b2053c1a9007e 0x3552167c17d02f6 0x944b8819b0806 0x2a944cb8d2d0746)))) (q (q (q (w 0x6a405382db0aea 0x135e2b18cb488db 0x12b448c87791019 0xa6c1b383b305e6) (w 0xfec1fe824902ca 0x262c48485d304e6 0x23443078611121a 0x1745528a470316)) (q (w 0x15d41318413086e 0x100c2368281123a 0xb6c0cd803f0b62 0x25b40e689711452) (w 0x265c167802509ae 0xe8a0e6c0a70352 0x29c4cb81cd1a5a 0x9620e6c0030352))) (q (q (w 0x2944cb843b047a 0x6a405381cd0a5e 0x2a5c0bd844a814b 0x29450e82d10ece) (w 0x11ec50e40a78352 0x7a20e6c1a9014a 0xaf403683b91392 0xdc426f833b04ae)) (q (w 0xf8c346805d1272 0x77c01f85b1077a 0x287416887670336 0x287423e81a9014a) (w 0x73454b817b012e 0x6a4053876704c2 0x44c040a7814a 0x29f409281751472)))))) (q (q (q (q (q (w 0x6ec053827d0242 0x1d9c54b817b039a 0x6a40528ccd05a2 0x5ec5dc4001812e) (w 0x6a454b40a782fa 0x236c097419b814a 0x162c0ff819a825f 0x605281a90002)) (q (w 0x13fa052c1df1711 0xa843fc82a50376 0x7dc426419b8002 0x17e40c585de8353) (w 0xc1b885cb0b62 0x6a42b8803f00ba 0x66c46241a98ade 0x93466a41cd8352))) (q (q (w 0x7340be817b093e 0x6a42b8856f0c56 0x168a0d4c00103be 0x128424f80a7086e) (w 0x29e0cd81a91442 0x33c423e858916dd 0x29e0cd8001014e 0x29c31185b10491)) (q (w 0xfc30884451212 0x66e05386230b76 0x1b4039866b0ac1 0x80c211819b03d6) (w 0x29c3b3817d0b62 0x2de4692891a8337 0x1cb46b3850f1792 0x1c6c39885bd004a)))) (q (q (q (w 0x5f40bc80a703be 0x2d8c48d41a98002 0x143c5e488c7039b 0x7de0cd800102fa) (w 0x152431383651059 0x1742d882350492 0x1a444ff424d807e 0x93424084ed1702)) (q (w 0x158c5bc8575154a 0x35c4b8898d0006 0x11f41de805d004a 0x10dc2268a470746) (w 0x6a4000803f0826 0x66c0fb80a705b6 0x1a2c402419b88f6 0x136c406851d0b7a))) (q (q (w 0x7dc0e68bc883ef 0x736000817d014e 0x11f45408a8707e1 0x1b8c001424d814e) (w 0x62c126864c84b3 0x1582126c0a70c46 0x80c211428184ae 0x1b4053828100e6)) (q (w 0xb9434c428188f6 0x2bf2168c4bb08fa 0x188c103821104f2 0x73c1a4803485e7) (w 0x7a43ac80ff00be 0x17cc2fb84390822 0x18943138af1125a 0x91c232836506d2))))) (q (q (q (q (w 0x158406b82f315ce 0x70c1de805d0846 0x16c423e8a810406 0x40be81f7007e) (w 0x203c05385bb0c46 0x13bc001841310e6 0x14ac168848109da 0x934140847b0aea)) (q (w 0x5840c0817d0b6e 0x19340c481830002 0x29c0cd86230316 0x164c02f4035839a) (w 0x104429b875701fe 0x2bc42fb89f50872 0x11941b286270c42 0x35c1798ae7048e))) (q (q (w 0x80c1de805d0846 0xfc2d8847b08fa 0x21bc40588930c46 0x1204276847b0826) (w 0x16ec0b0818105a2 0x62c32681890306 0x73401a819b0c46 0xd62958001014e)) (q (w 0xd4277852b05a1 0x62c32680010302 0x734053819b0c46 0x188c0c5864d02d2) (w 0x9340e680a70336 0x263201ac19b039a 0x113406b83a3161e 0xc02e8a470826)))) (q (q (q (w 0x10ec2ba8abf0b4e 0x25c40d48179007e 0xb6c0c58aa5004a 0x29c01a87670336) (w 0xd601f80a704c6 0x1d9a02fc41317c5 0x7dc01a82cf1232 0xbe44c940a78002)) (q (w 0xd40ef802511ee 0xd20cdc00103ee 0x8040cd89af04ba 0xd601a88f9014e) (w 0x14fa053c25f0761 0x2ad20cdc201006a 0x77c315850d09a6 0x2e3c2ae8179004a))) (q (q (w 0x66c01a8a1d0002 0xbbc36f41a98ae2 0x30ac35b866f07f2 0x104c0d4824f06d6) (w 0x152c2ae85a90006 0x41178b8f0a2e 0x940f0803f00ba 0x29c0cd8035143a)) (q (w 0x23ca0cdc0350336 0x23bc15d83210962 0x16a45d7839d0a2a 0x44cb850f12de) (w 0x2a1c01a819b006e 0x265c00080370a1e 0x2a6a0d4c0350336 0x262c07f840507fa))))))))) (q (q (q (q (q (q (q (q (w 0x8e466a860f04f6 0x2ebc209820111a2 0xfc4cc81df0b52 0x6940d489a90a1e) (w 0x265c47982ef149e 0x401a819b006e 0x18ac5bc8a948387 0xdc28781a90386)) (q (w 0x401a819b132e 0xd60fd80208003 0xde4cb85b10002 0x7ec0fa867112d9) (w 0x66e2d880010042 0x7ec0fa813912d9 0x4e62d880010042 0x840fd81f50875))) (q (q (w 0x7920d4c5b10002 0x113401d812f0126 0x4e40d48abf0b4e 0x25b412e81f908d6) (w 0x7ec0cd803703ea 0xde2d880010042 0x97c053817f1189 0x7d44b780370b0e)) (q (w 0xde2d880010042 0x2a5a01dc53d0005 0x401081fb03ea 0x25ca000c0370b62) (w 0x1ddc47e4037824e 0xd54389847b0126 0x2eac5c3811b0966 0x8d449a8898814f)))) (q (q (q (w 0x7e4053813984be 0x3b409c40a783ea 0x39465d81ba8273 0xfc1318c3b04f2) (w 0x1a0403f820481cb 0x48423481bb03aa 0x3940a78153024a 0x4c409c8263014e)) (q (w 0x2c52072c03f01da 0xd545ff419b8002 0xfc0cd87c50f6a 0x81c01f806100ba) (w 0x396098813901ca 0x30409cc12913f5 0xae422d40e581ca 0x6a658b847b056e))) (q (q (w 0x22020e1c3bd076d 0x153459741cd8dde 0x2bda0eac00106d6 0x78600084210a12) (w 0x7963bd885f13e5 0x7de184843d0815 0x332099c03f0265 0x78c11b422f9382)) (q (w 0x414983150422 0x24f40398958846f 0x2f605e88208473 0x54c07f80cf046d) (w 0x2b1a11bc06d02a2 0x41eb88b314da 0x9362bb8002848f 0xa10fc21f0005))))) (q (q (q (q (w 0x1524001424f8ac6 0xae624580028503 0x1242167c8e30005 0x150c00142d18a5e) (w 0xbce2a2800285b7 0x11d2114c52f0451 0x42c142f98002 0xe76000858486e3)) (q (w 0x16021d1c0010afd 0xddc00143b18002 0xe06297838086ef 0xa1c1c52f0705) (w 0x42cc437d86fa 0xf8e000859e8767 0xa1f8c0010b39 0x14bc3154225844a))) (q (q (w 0x100e0008ac687f7 0x1772205c0011625 0x445944238002 0x10f600085b48877) (w 0x2bba222c001122d 0x446c44658002 0x11b6000865c88d3 0x1e2223ac0010ed1)) (q (w 0x4586448b8002 0x12b60008a2e8923 0x2dfa258cb450005 0x14bc5a944b38002) (w 0x4ae095800289a7 0x2baa26fc52f0ca5 0x449b44ef8002 0x13f65e0800289ef)))) (q (q (q (w 0x2652284c6070005 0x446045158002 0x146e5fb80028a33 0x2d3228ec001165d) (w 0x436e45338a5e 0x14fe0008b108a7b 0x1292270c00109c1 0x41b944a58002)) (q (w 0x150e0008b4886e7 0x24c22a2c00114ed 0x418f45498002 0x15760008a78863f) (w 0x11822afc00115fd 0x433d44618002 0x158e0008b4e8ac3 0x7c22b3c52f15d1))) (q (q (w 0x451541f18002 0x15ae0008b728ad3 0x2dda2b7c0011775 0x14bc26745758002) (w 0x137600084dc899f 0x184a2bbc52f12a1 0x44aa457b8002 0x160655480028aff)) (q (w 0x18ea110c52f0441 0x14bc26a45838002 0x16160008cac89ab 0xc52247c48f0005) (w 0x1e8400143158002 0x162e00087988b13 0x77212dc00104b5 0x14bc5c841dd8002)))))) (q (q (q (q (q (w 0x166600088c88b27 0x4ea193c001064d 0x41ee413b8a5e 0x166e000859a87bb) (w 0x103a191c3230005 0x14bc61c440f8a5e 0x167e5c980028b3b 0x2cf22d1c0010bc1)) (q (w 0x14bc40945ad8002 0x45ca45b18002 0x16de00089ea8b6b 0xa2dcc00118e9) (w 0x2fc400145bb965a 0x16fe0008bcc8b7b 0x138a2e0c0010db1 0x14bc24c44e38002))) (q (q (w 0x13c600084f08933 0xeb220ec0010839 0x14bc25b43ad8002 0x6000845e896f) (w 0x215a001c4d70005 0x2424222445f924a 0x20f439a885c89af 0x4840928c5a8a5f)) (q (w 0x1f2a2e5cc57037e 0x11a22eec7b90e6a 0x177e39a8425113a 0xf8a2f0c98b08c9) (w 0x138413845f58a02 0x138608484250512 0x1404381c117c1 0x17de108840a8383)))) (q (q (q (w 0x34620eec1dd0f69 0x212a2fcc46d0906 0x1f0a303c83d078e 0x14643ee41dd83ba) (w 0x8c42cd460f8fbe 0x10f42ed820d0326 0x184625f8cae8327 0x1f7c3ee8c4f0f5d)) (q (w 0x186610885a28c27 0x347c6548c090f6d 0x123c2a5843a8c43 0x189645687c48c47) (w 0x18ae3e48ac50f95 0x2ed20a4c1491151 0x4242c144498892 0x19160ac8a5c8c77))) (q (q (w 0x16a2326c1ff1809 0x164c2f481ff0a3e 0xd441b187b50de2 0x104c3d987bf0a4a) (w 0x147e39d841b0f72 0xbbc2748b050069 0x134a01ac5010f86 0x11b434f80351546)) (q (w 0x2e742d480a3004a 0x11ac28f87c50b0e 0x1cec20d87b90826 0xbb451b8952806b) (w 0x56c38a86f11952 0x100c2c9c1590a3f 0xd4051873b077a 0xc1421f84d28ca7))))) (q (q (q (q (w 0x943d7443f856a 0xd432987b90c76 0xd602e80a30e76 0x943d7875d0c75) (w 0x174051873b0f72 0x1eec47880350f76 0x1ecc5ba4035806a 0x2c0c0d987b90f7e)) (q (w 0x1741de80a308d2 0x191428f8a5c8ca7 0x6cc3dc86530f76 0x11a4581873b077a) (w 0x28c02e80350f96 0x163410189468a3f 0x1eec52e815b0de2 0x19163e5873b077a))) (q (q (w 0x1ee42128a0d0b05 0x33c322892f13ba 0x1cec3d987bf0a3e 0x28c02e80350f96) (w 0x191656287c88a3f 0x28c01a87cb0a3e 0x3043d7451f877a 0x310a329c7b30512)) (q (w 0x111232ec7b30f7e 0x198e0d9865f929a 0x11ec226844b0c55 0x28c1de87b30f7e) (w 0x295c21d462b8a3e 0x5643dd466b877a 0x1efc227891b0e76 0xb2c5b446718f66)))) (q (q (q (w 0x2a643e083510f6a 0x1f1412f87c907ae 0x5743788203193e 0x4ca165c6710146) (w 0x1f1421181690d7e 0x231423e80350406 0x113439d81570de2 0x1efc38a82cb0f76)) (q (w 0x1eea01ac0a30f66 0x1934378815b01f2 0x3e601a87b30f7e 0xd460282011635) (w 0x3e439d844d0f76 0x52c03f813e8597 0x2740318c08827f 0x1ec3f74063829a))) (q (q (w 0xf409f8abd00c6 0x1bc43df87b3089e 0xd407c873b0596 0xd43538c9e806b) (w 0x1c5448e8c04807b 0xd423d87bb02ba 0x1c5201ac03d0de2 0x7fc3dd8159180a)) (q (w 0x11ec3dd815b0de2 0x164c22b403d8e76 0x1cec01e80350f76 0x1ee12e8c9e80c7) (w 0x11f431581a31525 0x116a07cc06300f6 0x18c01e80351502 0x61c3e0413f81f2))))))) (q (q (q (q (q (q (w 0x5a40f5856f07e2 0x2cc4211892d0d9e 0x1ec43af80e50f5e 0x1f143e4865315ea) (w 0x21405180350f96 0x2334175809d00da 0x24e451b82d708fa 0x104c3d987bf027e)) (q (w 0x1c54031873b007a 0x1e3c10180f900f6 0x1efc07c8a0503f2 0x1f0a072c0630f66) (w 0x162c2ef87c104b2 0xc941de862b0f6a 0x1ee4638847d0292 0x33c60480ff024e))) (q (q (w 0x1efc0a9815100ba 0xd43e580a30f66 0x39437881570e2a 0x3e639d803d00c6) (w 0x33c1db82270771 0x22404384470f6a 0x1d7c3de80050086 0x12c44738ae28087)) (q (w 0xc8420984670f86 0x12c41cc4087864a 0x24042eb8bf304ee 0x53c07f80870f6a) (w 0x19bc2ed80431812 0x174234843d1606 0xc941de862b0f72 0x23dc18b84350642)))) (q (q (q (w 0x1ecc3df8c7108fa 0x23e401a87cb0146 0x39437881570e2a 0x3e439d803d00c6) (w 0x30140ec8146807b 0x25944a94043807a 0x3454031c5d7157a 0x328c3dd869d007a)) (q (w 0x1efc3d9803d0086 0x2ad2021c07b0de2 0x1ec07d8c9308fe 0x53c021813d0192) (w 0x53a03dc03d1812 0xf403d811101ee 0x2b8c3da407b8086 0x314031807a810f))) (q (q (w 0x98c021c03d0086 0xf43d987bf0896 0x1eec0ae8bfe80c7 0x18e021871500c6) (w 0x2b1203dc62b08f9 0x1f2403d87bb07ae 0xd43e580a304be 0x22603180430e2a)) (q (w 0x5440a989b917a1 0x2a645c287b50f82 0x1f245ac80a306a2 0x80c3e2806304be) (w 0x10c38a815d0de2 0x5a43e040c58f76 0x80c3e28bed1532 0x1f2404480430146))))) (q (q (q (q (w 0xcda064c06304be 0x1cc16187790632 0xcec1f187b5050e 0x14b43d784ed0a02) (w 0x5a468b82810f82 0x1b3c4838553091e 0x15ac21184690876 0xba4172805d18be)) (q (w 0x1e3c1f5847d077a 0x1442098bc50e3e 0x1cdc06486f1018e 0x1f2411a823d0476) (w 0x1efc3d8875f04be 0x10c01e80a30f66 0x224031822b02f2 0x328401a87cb018a))) (q (q (w 0xff201ac0c5007a 0x3544f983371676 0x162c1b3836d019e 0x1d7c3de8b6b0586) (w 0x19bc58189070e2a 0xf63e080a308d2 0x5a401e8b690f69 0x10e43dc805d17da)) (q (w 0x104c34c82d705ca 0x112c23e862b08f6 0xf63df87b31a52 0x1d8406786630a35) (w 0x2f9c089808f029e 0x14f2021c32d0b92 0x185c2e18217021a 0x155401980c30bca)))) (q (q (q (w 0x1d7c21d80f501e2 0x108c2f880350f62 0x30c07840338262 0xa0c14381730bda) (w 0xedc1b3836d0066 0x1d7c3de8663159e 0x108c2f88131006a 0x2af2019c4691606)) (q (w 0xcc067814f0c5a 0x2fb402e87150f92 0x1f2a019c32d0b92 0x10c3d780331a5a) (w 0x2fb402e803d0de2 0xcc65087b88067 0x1b41bd83368067 0x241c581815315f2))) (q (q (w 0x162c23480cf01aa 0x177416b805d0586 0x1d7c3de844d178a 0xef438a87b30f7e) (w 0x5a43e0847b0f72 0x328401987b50c56 0x1efc225847d0cba 0x22fc23640338f66)) (q (w 0x10e0398548807b 0x214a028c06d0a91 0xdac2cd40639922 0x31601e84aa8113) (w 0x3f2064cadd1079 0x97400740418082 0x3961e38a9881ab 0x1f5a07bc61b0669)))))) (q (q (q (q (q (w 0x6542fb40f98d8e 0x3f61fd8bf481f7 0x1bfc39181570e91 0x56c59b410d8e02) (w 0x56c379413d8236 0x16445be413f8e7a 0x4742048952828f 0x11041578a390f7e)) (q (w 0x47a08ec3010a3e 0x139458285950a6a 0x29ec5c082ef06e6 0x111423284131376) (w 0xd43e087950806 0x18ac3dd851f077a 0x1ecc08e85e90f86 0x15c432241498f7e))) (q (q (w 0x5260a4814b877a 0x1bc4040811912a5 0xaec1c881f706c6 0x104c28f87b30f7e) (w 0xef431587bb0806 0x46619685c9006a 0x17e427281b505f9 0x1ebc08c87c10f2a)) (q (w 0x147c15d8391023e 0x17a43e1850307ea 0x29ec20987bf0f66 0xd744b3864908ca) (w 0xd4201831d084e 0x1eec19685c9077a 0x4663d887bd0c56 0x1e542fc8afb09c9)))) (q (q (q (w 0x140c3e185c90f82 0xea44b387c50c92 0x1ef415882d70ae2 0x1f0c2c887b30f62) (w 0x1e540498bbc823f 0x1e3c53284d113da 0x47c08c87c50292 0x174c18e87b50bd2)) (q (w 0x1efc2328a7b088a 0x100c21385910f66 0x18ac3dd86cb0f72 0x189208cc035077a) (w 0x1eec08c835106a6 0xda421841198c56 0x1ef43e08b6b127e 0xef41a585710f62))) (q (q (w 0x18ac3dd851f0262 0x1ecc02e83e1063a 0x2f2c361411f8f7e 0x1efc02e85e90f72) (w 0x46408f87b50f66 0x1eec2018445129a 0x53601a83bd0c56 0x14720c3c3f507bd)) (q (w 0x3a20dac369071e 0x6d4218863f06d6 0xd8c378814d0f2a 0x4c43d887bd06ba) (w 0xd4201831d0a3e 0x26ec31587bb077a 0x46402e857d088a 0xb7c16040e98ae2))))) (q (q (q (q (w 0x61c3ca81b50862 0x1f0407487c51542 0x1f2c08f87b50ae2 0x1ec43de805d0232) (w 0x147c09887bf0f66 0xef401a8403063a 0x174c4a6862b0f76 0xef456240e9888a)) (q (w 0xdac16441198f92 0x292c0a587ca823f 0x18ac3dd83510f8a 0x172407481188263) (w 0x104c33587ca829b 0x18ac3dd87c90806 0x5341de80350b92 0x53619685c901d2))) (q (q (w 0x1ed41a986210de1 0x147c31587bb029a 0x28c31580e907de 0x147c3d98d168147) (w 0x14f4118855a81d3 0x37410a810b0a72 0x18fc4b386bb0bde 0x1b0c20a802305b2)) (q (w 0x2534201866306d6 0x1f02011c4451376 0x2c1417783730262 0x10fc26987b50f86) (w 0x1ebc01187b90276 0x15f40768a7f01d2 0xef402e8bb507da 0x1eec01a87b10f7a)))) (q (q (q (w 0xc5c15a82af0c56 0x147c3e584510f1e 0x29fc08c40238146 0x276a06ec0230f1e) (w 0x1b2c3dc80a3023a 0x1eec1de80350046 0x52c3ca40e98c56 0x1ee405184810ce6)) (q (w 0x8c31587bb0d96 0x3a43e28035077a 0x52c05687c081db 0x174c06e857d0f86) (w 0x119453d84451376 0x1954214869701da 0x5243da834b054e 0x1b2c3dc878f01d2))) (q (q (w 0xef420184270f7a 0x8c31587bb006a 0x2b63d880a3062e 0x2b418285110655) (w 0x1ed41a986f100ce 0x104c07487c50292 0xef436584030f72 0x18ac3dd851f006a)) (q (w 0x8e011878f0146 0x1ecc0118d170a15 0x2af40aa40238a3e 0x13c5db8b471812) (w 0x18ac3dd851f07da 0x77c05182b5055e 0x14bc4f340238046 0x28e2c38ab480cf)))))))) (q (q (q (q (q (q (w 0x122a056c2930bb9 0x2b1442540dd8a9a 0x3a606b8663109a 0x3b63998ac50e61) (w 0x34ec6228cf70c75 0x35c639410b966e 0x4764dd84448233 0x4c63f081f10ea5)) (q (w 0x106c6358be30e75 0x11942c1841318f6 0x52637086fe8277 0x2c0c48182f9096d) (w 0x53631a885a8297 0x239433e82f50199 0x178407f812112fa 0x3de4ad80f6830f))) (q (q (w 0x331423441d98cfe 0x46c1aa8b8683e3 0x2edc0538ab48237 0x7e402e867f030e) (w 0x44c01f806103f6 0x14c2e540a782a2 0x7640a88153014e 0xfc26a40a7804a)) (q (w 0x29e05381ef030f 0x30ca0ecc3550ded 0x29e05380210af2 0x7de09181271225) (w 0x166a10bc4251961 0xdac2b185830b2e 0x258423242278422 0x30f459a42318c1a)))) (q (q (q (w 0x210211ac17b02fa 0x10dc4a5423b8cc6 0x13941778a4c84b3 0x21a443285030906) (w 0x29ec40d8cf11642 0x9643c684650b16 0xf9c39380d70476 0x1efc11a847d077a)) (q (w 0x15c42b98cff00ba 0xacc24d817d0346 0x30211dc2b702f6 0x1d3405087db0ff2) (w 0x104c11d88710872 0x284c13487da84b3 0x21041b585830b6e 0x2bd422289bb04b2))) (q (q (w 0x1e3411d88710a66 0x966209817d02f6 0xacc54c869b10d1 0x33fc11d8871093e) (w 0x5a4587817d02f6 0x8ee23d882f04b2 0x8ec11ac03f0469 0x8ee24f84a10b4a)) (q (w 0x206c5908ab91081 0x126c10d82ef06a2 0x1e3411d8851056e 0x21a40bd817d12de) (w 0xd44526881a8437 0x21942418ad705de 0x214415988690436 0x180467f878d0476))))) (q (q (q (q (w 0x5f44b7846514f6 0x68c2b88cf102f6 0x33fc07286008437 0x86c438817d02f6) (w 0x8ec4288cf110d2 0x14cc333843a81cb 0x25bc11d80e502d2 0x86c438817d02f6)) (q (w 0x197c1db40e5846a 0xcb42e481f082f7 0x86e1f4889282fb 0x11f423d893917bd) (w 0x2dc15180eb11ee 0x93211ac7ab01ca 0x11dc1c9823b8702 0x8ea12cc235016e))) (q (q (w 0x8d405b82590722 0xac40b48694846b 0x5f211dc38306fe 0x3aa0bec365019e) (w 0x96601f80b70f56 0x98e15a830106fd 0x5dc0d1866702f5 0xc1c185838302ea)) (q (w 0xa8c067832d0b92 0x38c11a80b706ca 0x5de01f825900ba 0x2dc131823b0625) (w 0x1964489417b82ee 0x840a8861f00da 0x5ac19685c9066a 0x19f421e8615080e)))) (q (q (q (w 0xc240bb82a31822 0x96405b80e302f6 0x284a0bbc32d0b92 0xaf40be417b8422) (w 0x5dc19d803f00ba 0x10f411c8c0c82ef 0x18c43dd417d8a86 0x2b407680e9006a)) (q (w 0x3a607282ba815b 0x1942076c0e51231 0x39456d423581ca 0x4e07280128473) (w 0x22007c0e5001d 0x394550400981ca 0x96607288c48477 0x3222131c0e515e5))) (q (q (w 0x394638426981ca 0xac6072844a855f 0x1b5a159c0e51a51 0x39449c42b581ca) (w 0xaee0728796856f 0x22a2160c0e50cd9 0x39461a42c981ca 0xb7e0728ad88597)) (q (w 0x90a172c0e51539 0x39412b424381ca 0xe6072803884af 0x2882175c0e50a25) (w 0x3942f4430181ca 0x6ee07281ba860b 0x352184c0e51409 0x39408540d581ca)))))) (q (q (q (q (q (w 0x5a44db861881cb 0x185449d81e900da 0x840d8843d0a86 0x1eec0ca885503f6) (w 0x922085c7d7007e 0x3fc2df430b81ae 0x29cc0c08d528657 0x1f5c0ca84451212)) (q (w 0x17021b4c03f0f76 0x31b441e879f0df6 0x18411181130252 0x18607f803f04ca) (w 0x42c1b48c0f10ad 0x7ec22f406180c2 0x18447e88170106 0xee2030c06102a2))) (q (q (w 0xff41bd832f01b6 0x2c0c238834b0afe 0x2f52197c4690cde 0x5a41b4c29b053a) (w 0xdfe14984451376 0xa6c14e854d0a39 0xdfc0fd87928703 0x202a1bfc025101e)) (q (w 0x96a1bfc37f0ae2 0xa7414c8ab70362 0xdfc0fd87cd032a 0xa6c14e8a6286ff) (w 0x6540b48383823a 0x8ec22485a88723 0x27d41b4880f0a1e 0xa5c1de83b50cb6)))) (q (q (q (w 0x1fb4405829b052a 0xe4401287cc8477 0xe41fc87f08723 0xf1c3fa84790826) (w 0x1c64581866f076a 0x203c1b480dd0d6e 0x202c3f6823b0722 0xa5414c82970ae2)) (q (w 0x5a41bf87ff0536 0x62c01e84ae81bb 0xa5c0fd87930477 0x37606e87fb053a) (w 0x1fec14e82970475 0x65461e87cc8477 0x202a06ec0dd052b 0x5a40d187fb0d5a))) (q (q (w 0xf601e829d052e 0xda614e82971479 0x37440182930079 0xda42b887fa86ff) (w 0xe04222880b0ba6 0x94407829306fe 0xa4c1c143698f26 0xda61b487cd0f26)) (q (w 0xa4c1b481690475 0xf4401423b8f26 0xa4e19685c901ba 0x12bc29d8241032d) (w 0x11144a685d31376 0x172414d829d052e 0xa4e3fd8293065a 0x65a1b4c1950705))))) (q (q (w 0xf21bfc23b048a 0x3744018369032a 0x233c2a0403d8f9a 0xcdc0c0806d0a4e) (w 0x241434f84a9095e 0xa5c222846d0ba6 0x1fec11d829d0532 0xa4c3f480dd1006)) (w 0xf601e891f007a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,326708295049998853493360253717230616502304),(1,1139542662825025650),(4,12081004679),(7,12081004683),(9,12081004691),(11,657604719695413264),(14,103367622153040725921095702),(16,11677450286),(17,119309226369078),(18,2072763),(21,12766061198457352970266),(24,581891969423525055727873900622),(25,123707273224246),(26,12214255649),(27,14698274955),(28,123709756555417),(29,16443531378),(30,15435587639),(31,183),(32,66801010747487710352638086),(33,463914196019830801),(37,12175328513094859710491),(39,11745337483),(40,78621994049583),(41,1058448728514551943),(42,12618117929805699014681),(46,1491030),(47,1032518461565267796313330114615),(48,128657894269024),(49,747785305227620810179142410287),(51,623994323983093688972834766890),(53,5608458760187908653071),(61,123707272880182),(62,129206508986507),(64,127007485730951),(67,1080977172480835601),(68,4280162589091381624882),(69,8486434621845811880075),(77,704545),(80,37783396492987538264776733),(81,1139547609956466832),(82,8670987639222432776239),(83,127006143307822),(85,9150639026582431850648),(86,41875712459469586383053874963440918575),(87,37783396492999086156791868),(88,7140022271288687504652877993533472),(94,8855364976076176875535),(95,126034796605192810220724249),(96,14698430651),(98,468430992672538662),(99,99516339609744),(100,8265123215508995792923),(101,11142315349115366924305),(102,927821796849270862),(104,15772237997),(105,34714767716475112885402438281566097306805923577890),(106,11543978123),(110,16173785143),(111,70730646945145091423535298),(114,4543799549296794815415737901572158),(116,116561924391106),(118,139103321997465),(119,896306371617738378730550288463),(121,4612194957624229470234),(123,127007485976714),(124,8264979098125117898785),(125,63225878470678),(126,71032878386531350281797747),(128,121509928083654),(133,1085496168090648672),(134,1008892088639684641),(139,12987070831177367224352),(140,11437499287489785290777),(141,1080962878159323215),(142,3039294),(143,6937391256114866212516770131591240),(149,986399381619105906),(151,981886983818297482),(152,4868238865723254535751849076211744),(153,13873068562591209365558),(156,14698438843),(157,304929225997024845826581007282197460664346),(158,6641602571442917744673),(159,6862891436133170233377),(160,117269494288334069109948482),(161,1396179110363324454),(163,139100771524753),(164,8264825971336050040848),(165,71284395073505132211378290059744043040),(166,9298276029017134923869),(175,819741454045945995),(180,1892466),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873793445264703622),(187,14161666199),(189,111830250545370408382062647),(190,69520835506133847060635690),(191,13087703212),(195,12550750323),(200,10847144907794660253702),(201,34760565286481620881547311),(203,22951780374),(204,127005338452103),(205,391847256133091353),(206,579425458483194356599268393094),(207,13020651674),(209,2039922),(212,9298172442926432616593),(213,2170465435547780508135207559380998),(217,12618090910408166268950),(218,4243192540849809039422),(221,2039979),(222,7158178969948368552070),(224,1058472368484507787),(225,1540350375411466262),(226,8892389103253648261258),(227,1053937981860438154),(228,8633913992245169733770),(229,1053944579064422538),(230,9150666053128802877545),(232,1414190210337841178),(233,139103322202307),(234,37783396492990838746046526),(235,12765583798203610259485),(236,107212048310351),(238,579418204780369403677260562474),(240,4612208498112677388350),(242,4665206776114060220146751226658822),(243,113811198763143),(248,391858252256100374),(251,986390583378493498),(267,104576695600647841765367834),(268,72544035498885960404688935),(269,1135043460572610649),(270,74959156763271189135605788),(271,102816485367922),(272,9298276019114752237646),(273,16980074671),(274,102816350888050),(275,309519769796358257985093820442),(276,819754100241612915),(278,136895842115635),(279,62265066808017147323080719),(280,4612194984015327379516),(281,12550545547),(282,8671005659119910191298),(283,517946396431998991),(284,1013429226861772953),(285,11677491255),(289,9187564045424062472386),(290,11745239063),(291,9334597490182419906585),(294,1499250),(295,139104664068210),(296,123709353599116),(297,9298240006267967209642),(298,7140032149418681856698464980369440),(299,123709890879630),(300,139104932864194),(301,481939041164967978),(305,12081029255),(307,111829881547431942942285874),(308,16711516295),(309,37783101309053563839307835),(310,1414163272303001642),(311,1414163272303001626),(312,1414163272302936090),(313,1414162721943142426),(314,8043618171438351753274),(315,6369256027706776000641441565368346),(320,1099002567986659442),(322,15772278923),(327,11585118278274758623261),(328,129205166882955),(330,548927),(339,14794739153262386675778),(343,123708749922457),(344,136904298741917),(345,123708078530713),(346,12081004715),(347,1013431426891710658),(348,129208120270962),(349,98967791960206),(352,1532061),(356,121510599188622),(357,1474731),(358,113812943519879),(359,7158178972145177116786),(360,15705333875),(361,113263121064070),(362,129758144356491),(365,134705409581170),(367,1400985),(370,11543978119),(371,12483674283),(373,9298217485518434066574),(374,14698094739),(377,15235440754),(380,1585320401323098144),(382,12175256455500821782538),(383,1080977172749623354),(384,136904298946754),(385,8634004047191259602959),(386,8670956122272788218050),(388,136904298823874),(389,11437373172956054994969),(391,981897982156300426),(392,8634062630277010899082),(393,1053962173263995018),(394,517946396431958042),(399,63140865388219903370051416335550316610),(401,8338874180054748971122),(403,542264284430116438528821035030),(404,139104395952301),(405,698116770141528111),(407,136129065503741455166576478576141704372250),(408,117270416639030957860732957),(410,932341339932147846),(411,1504245711217672206),(414,113812742193227),(429,14942371661443848749073),(431,14315123814493300736017),(432,8486511163792654278743),(436,63226415374391),(440,206716307144792),(441,4243233078743140909098),(442,12470512453668838203410),(443,120410819158130),(444,235303877877822),(445,2028466291749516073564784185065478),(446,120410684416114),(447,188026219683895),(458,129208052998349),(459,1396198905330753591),(461,6937153602761000305435512970862614),(462,206716307046488),(463,9298140877040802078813),(464,1228939),(465,1693419988130267224),(466,1695883),(469,128657558978707),(470,36573843357962068526817318),(471,82469412519982),(472,206716307144808),(473,1711436585663037532),(475,1540279456911474710),(476,1540279456911376406),(477,1540278906820018198),(494,623984045235574534627597467680),(497,1711436585126035516),(501,1117024660661403792),(504,1711436585662906428),(505,100067639132214),(508,1558296054712647754),(509,15436898419),(510,1558296054712582170),(511,1558295504352788506),(512,100065759838342),(513,436899747295903776),(516,120960977551507),(517,34088551858198),(519,986399379404505203),(526,4612167953621134778447),(527,122407429003680743806222365),(529,3383358),(532,122408351372412926619615298),(533,9298239990320350371933),(534,14020088512500382474269),(536,2515266406971510306941989988876316),(541,66528238829630),(542,3539006),(545,139102919409821),(546,3440702),(554,927837191085949072),(556,129207314800838),(560,7140032177226189398194071995605024),(561,1058466323049865370),(562,3407934),(563,12765628834750780792858),(564,3506238),(566,3473470),(570,3948017612972844769342),(578,194620672491619),(579,194621209362531),(580,194621209395299),(582,41210936217157393093392554652414230575),(584,32438948806682),(587,277331515939597768003812868140),(588,203424281813093),(590,8855256894083166822423),(594,481918149437308975),(598,940939013525403965817992208413),(601,517249969341432039186687935647780430217282),(603,6937138747478536632515552084680759),(604,7637848362908904669318),(610,896306371543924372040243961903),(614,15100256345),(615,1058470171944525939),(619,2547774),(620,136355549880520),(622,1032479775976032704315389599826),(623,1058469622188712051),(624,940939013525403961419945697309),(625,264950301457015742814237351950),(631,34760417753075723381891134),(632,247607957420761704118930817038),(635,3383355),(638,990912325082046578),(644,9003029042994028437618),(646,8670987648569691291822),(650,3394610777814538248221),(652,4243233078742872473638),(653,102814673166450),(655,977381185167450166),(656,1135039612953886941),(657,1135039063399170220),(660,136354878374003),(670,32989308665882),(671,3357663246472329019406),(673,34088014921766),(674,206716307021912),(675,9335137998015013798062),(676,56628540203022),(680,18943527406226800704871739053606010920),(683,14757935755252007075892),(684,13724936101522781667380),(686,436899196801892378),(687,32989308600346),(688,34760565381070958293868591),(689,517946946456313882),(690,12765561280205473407005),(691,1139547060938580083),(692,7140032177226632345236223594078240),(693,66527433523262),(694,138555110105300),(695,14020088505352482938909),(698,594273484292761436827306098750),(699,626472622171607639805522198643),(701,463901001343385614),(703,414381199000584218),(704,7158178958401281769586),(705,4243165518152533000218),(706,91282533493061179851268110),(707,16980582641),(708,8634062628074497925234),(709,3800425643785434152982),(710,13892763793),(711,1040445325121503367),(716,12987052816778924843040),(717,522480784197009458),(718,916148173254470455440685531186),(719,139102986346610),(721,481917599077490714),(726,14020088509751939129436),(727,129207784128651),(728,65894057750036442285326386),(729,71032730763036967359168650),(730,36574286205931623916429337),(732,3800385095994014294027),(733,102816485163122),(734,102816485294194),(735,481918149437284378),(737,14351864145614343323654),(738,14698537099),(739,14499438098204019736582),(742,14942159955973048975366),(743,15089733908562725388294),(744,465523393786755840861655188370248951742470),(745,3449191),(746,76473450479738995181469900),(747,13892788359),(748,12618586319561517883414),(749,3547451),(751,4612167953620597448730),(755,3219733),(761,3514649),(762,1711498158918041660),(764,4243237584543737692202),(765,71032878246906568029356166),(766,14647165183078376472610),(767,3187043),(769,3187015),(770,120960977100942),(771,9150593986729276547159),(773,222108463186019),(775,579425458482892557694504747046),(776,108203325485551235583762470),(777,7261682063565781206096727329161263),(778,3547439),(780,4243233054552609906714),(781,127007485976711),(782,3285347),(785,614088989394430290376474165310),(788,3547447),(790,13892763783),(791,7505115550092362133623752429551632),(793,4612095886679368613917),(794,9298276025712023183453),(795,80273610948675),(796,3318087),(797,34760011924705550338056221),(798,3318099),(799,14942313105852063088706),(800,1035908187906162790),(801,103367622207080622914215958),(803,1080944184179867760),(804,3187019),(807,1116994972370542650),(811,702641815480746012),(812,1360145915297783822),(816,2515308503280075497729613917339700),(817,4243161012903638188054),(819,1117015864971198553),(820,136905372778598),(823,3514715),(826,1116972981198831736),(828,47153715432770366409023521),(830,1053922586415644778),(831,12550791307),(833,15705358563),(839,63),(841,1135030815786868892),(844,136354542977176),(845,1117025214578606280),(847,3481963),(848,7600743172038122463310),(849,2040035),(851,16980345013),(852,1035907086716551247),(853,136905372385334),(855,1117024664016519257),(856,8634112177563386011744),(857,1053969871657287846),(860,1080987069697179706),(862,94905289007684416478355482),(865,12618090910408166268998),(866,102266796662930),(868,32040223946947669726396443),(869,4612122917624927993888),(870,856730678146176996341057290266),(873,122408203798455938494070850),(874,128654941454442),(877,13893189777),(882,136355549880545),(886,1360145915297783835),(896,702645114417979425),(904,103367400792108542871592982),(905,113261778665550),(911,12215246902),(933,106390084357094681826557981),(941,1080990364070625359),(942,1843293),(950,1080987066072694873),(953,981864992377716826),(956,2454431560583041301546289728946210),(958,100065894138002),(965,126458535731405),(966,138550546104444),(970,8634112154473641828406),(975,1135030266030686301),(977,1080992567254974570),(978,12765561280206010277917),(981,13892771975),(982,136351522848888),(1001,76171182131329593450250374),(1044,7261716727097430491967127309467727),(1046,1932092624492707862),(1052,4612231017211466842174),(1053,465522895143708307142464802077541291606022),(1055,1058466322848080019),(1072,8486484144393913065499),(1082,129207382007947),(1098,1117024662808625249),(1099,1117024664017289336),(1100,9298276029566891032728),(1101,10537255051),(1103,9150621011627119288416),(1104,3449209),(1105,1597518),(1107,71032730812578761746538634),(1109,1117024658647875663),(1110,132503365402640),(1112,1135039055814991951),(1115,102266662166586),(1116,1950117466483318798),(1117,1080990364070625377),(1118,74958787886946954387333207),(1119,3481959),(1121,1117015865373171770),(1123,15839617219),(1125,13892804747),(1129,12618009843414642122777),(1130,9150233641035196211287),(1131,8855419025868775497821),(1135,1035911485299933273),(1136,12765583798204147130397),(1138,12765664862997775466522),(1139,1117025214175879373),(1140,1657391190910009385),(1141,119310837670022),(1142,549957784193497929607120731413282958934050),(1144,16980386011),(1145,1139543212648317130),(1147,15101141145),(1148,16711950489),(1150,13892968602),(1151,80273610948694),(1153,3514721),(1155,3514703),(1156,3449143),(1157,623994324019996184319509495980),(1158,3416379),(1159,1134987379708313724),(1160,1008886590141939808),(1161,837749804301860922),(1162,837755852756664378),(1166,16980345005),(1168,8633733831765856927850),(1169,1080977172750008378),(1171,145657470238023674397888280710453490106374),(1172,8633783371911648034922),(1177,131955220938849),(1181,8486511180284925698087),(1182,8486322008206566809616),(1185,14765744323),(1186,108202661326189092844003375),(1187,1080987069697146934),(1188,1080990361252012111),(1190,3449175),(1191,12550856851),(1193,819735405792378934),(1195,1080990369439334479),(1196,8486430115490425069607),(1197,13892968595),(1198,70730646931628240864886918),(1199,1117015865104736310),(1200,3416445),(1201,113811198787734),(1203,14315123807345938333762),(1204,1053962719596781674),(1205,129207314800785),(1209,11745312907),(1210,10336018579),(1211,12550611091),(1212,120409073827982),(1213,102814740168732),(1214,102814740168794),(1217,1693419988130209817),(1220,14698070163),(1221,3416411),(1224,1896072624640409638),(1230,123708951339183),(1231,126457260597382),(1233,8486484121853924925523),(1234,13208413754460270542886),(1235,1058470170803527855),(1237,1080966725309087856),(1238,1080987068086222902),(1241,16443162776),(1242,113261778444366),(1245,3449203),(1249,1080983767000817754),(1250,1695939),(1253,8486484158686758821927),(1254,203417369329699),(1255,8486322025257252348046),(1256,129207784136843),(1258,10537320595),(1260,136904633884774),(1263,221199),(1265,113809588076679),(1266,1163287),(1271,2028471242602572963435951522136070),(1273,2028466290842674116885172300431366),(1274,3416435),(1277,14698438810),(1280,14698340499),(1281,14698127495),(1283,12987070831177165439005),(1285,7651115062),(1287,14698127502),(1288,1035941725963935914),(1289,13651153631026661179442),(1290,1053962173465329862),(1291,1008926723457204320),(1292,11208343687),(1293,13893157003),(1295,76170591763467142023053466),(1297,9298140911124588765262),(1299,120960977617083),(1304,4612208498113751253054),(1305,10335928343),(1306,13893189807),(1307,14698029195),(1308,13893189767),(1310,13208332681418425950255),(1311,129207314800775),(1312,1058466322848465038),(1313,1080987062314328081),(1316,1080990369440186470),(1321,827016490278240978391219650574),(1322,1139543211977072834),(1324,74962293200719308108980422),(1326,4612122915973915475997),(1331,13355827335),(1332,113813011087535),(1334,16979501149),(1335,16617114724944771795730637837180223498),(1337,8633913992245169840270),(1338,139102986543307),(1341,3416427),(1344,1843413),(1345,1035935120370294823),(1346,13355960682153647882282),(1351,10335953035),(1352,1080983767000760399),(1353,136354543018136),(1356,544997684231733310),(1365,96217603448967),(1367,581900130890490747562029564038),(1368,108202698242195238399959087),(1370,131956429406352),(1373,13208332681419566997542),(1377,1080992560543703057),(1378,563016481593032766),(1382,4612122917624525439038),(1384,109412029908202684592807978),(1385,8634067138824709456076),(1386,8670992152169519997106),(1387,13356005721448725102666),(1392,139103993299117),(1398,981886983818403975),(1402,4612231017210392854588),(1404,12618036865563303231567),(1408,1080992563093913679),(1409,3514711),(1410,8633913996085943459883),(1411,12766160267753147719706),(1412,8855473083357954695207),(1415,1843289),(1420,129207784521837),(1423,13892698247),(1425,12618009843415447429145),(1426,247607957310063223079140941863),(1427,10537296012),(1428,846853145309220565352855535686),(1429,2535581007851665260734022372622370),(1433,8855473096552094556231),(1436,1080987063388069905),(1439,111838699712602522761609266),(1441,103375480398456633684475911),(1445,120960977182803),(1448,886401642377635721902182555727),(1450,284754017687187866719820660761),(1451,86),(1452,136354475475033),(1453,13097638680886774136866),(1454,13892796561),(1456,1135039612953878729),(1457,1139543212648308937),(1458,11745280135),(1459,117570471080877648846643206),(1460,13893157009),(1461,846820506821127387566534443087),(1462,297140974714950986839901093940),(1469,8120967257),(1470,102814606041212),(1472,126458401513674),(1473,1932087675817869326),(1474,819733754846912566),(1475,131953476337776),(1476,8670987639222433071242),(1477,111829881506892948957519927),(1483,129207784562827),(1485,129206508961931),(1487,127007486197961),(1489,1058448728716075162),(1491,995415378242396298),(1492,1139534415615557660),(1493,15235186860),(1494,12550815787),(1495,139104597450987),(1496,1135039612953886923),(1497,8486340029207381065789),(1499,11745304711),(1503,2535600816102142132265419658395682),(1508,139104396075228),(1511,120410617757883),(1512,7637771786870221488182),(1515,120409073991837),(1516,129205167055002),(1517,120406792102030),(1518,932356186829086859),(1520,8486322025257252274310),(1521,1032518465439183130984138104887),(1522,896312544523829383),(1524,13893157039),(1530,8670987648019868237962),(1532,1040454671439437878),(1533,8855094756801476567119),(1534,896316391606640786),(1536,16644472984),(1537,6369300612288459218998474782474287),(1539,11745312913),(1544,873796744135131270),(1545,927825092632322126),(1546,7158124910807975280774),(1547,13893132463),(1548,9298212975316300472413),(1550,8855274888140710928435),(1551,1695879),(1552,122407096840672632358789126),(1555,69518621698681120282239015),(1556,2089335797133173826439968242941962),(1557,111829918476942290041921591),(1558,129206173646957),(1559,129204025663563),(1565,100065759912075),(1567,837748702038319162),(1568,11585118260682304167978),(1570,102266662387770),(1571,15503843463),(1573,15772180650),(1574,13892796551),(1576,873797845257437327),(1579,129205704024239),(1580,1053965468308422745),(1584,1008919578712080442),(1585,1117024662808625169),(1586,1080966171660337169),(1589,1135026963334570077),(1590,1008891537675518010),(1591,91282533493058972573622286),(1593,1396179110363324438),(1595,1080983771161567322),(1596,93694961032858202682998803),(1598,8634112156672665083962),(1601,8634058125027780444298),(1602,136904902541418),(1603,1080992563093913697),(1607,113262784815201),(1608,11142315362309506523183),(1611,1117024658647875681),(1612,8265123232005697019962),(1614,1058459725174530187),(1616,15101288605),(1618,916113412467674390415538610231),(1619,107212048482320),(1620,10268844167),(1621,127008626122806),(1624,12765664863547799822362),(1625,886401642303803698614343491631),(1627,1035907085978312783),(1628,1035951073423130726),(1630,108203325476538537428508710),(1631,12282208403),(1635,1035941171577012241),(1637,1117005966950203505),(1641,11745280145),(1643,1558357077675171866),(1646,13893181575),(1647,8855491099955487432747),(1651,1135039063265132714),(1652,120410617364555),(1658,67707889381477186628796509),(1660,123157383315552),(1661,47153494062834282639663137),(1663,126455918198886),(1665,9150620988537844391975),(1666,139103322177693),(1670,8634112112688173015079),(1674,10537345171),(1677,1058466873409659027),(1679,10537279627),(1686,16980385949),(1687,14020538874662478503996),(1688,108211921663782136048042022),(1693,119858848432218),(1701,1080977172347584609),(1702,9298086840441269624910),(1703,1134990677303369817),(1708,747781677786245809525953519654),(1709,7600761203479598972961),(1711,8855139800492855271457),(1714,1080990368231374945),(1717,584378731273512068515273982090),(1720,13892821131),(1721,837753100084912186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc20cac29508d1 0x3fc31b83ff025a 0xa640df8ba30b1e 0x2eb412d412d8536) (w 0xa7414c812d0ffe 0x654337803d052a 0x47429d412d8476 0xa6c14e812d040e)) (q (w 0xda43e6411d852a 0xffc3f8411d823a 0x33c4b180ff0246 0x8ec14d8299032e) (w 0x4740ca866f1606 0xd541bf86f4823b 0x374401811d0fd2 0xf40b481951606))) (q (q (w 0xf401f87b0807b 0x37622e8ad2807b 0x1b2c201839f1119 0x105c20a8660823b) (w 0x106c63b412d807a 0x1d42e141958806 0xe7203ac03d00ee 0x1144f74197897e)) (q (w 0x27cc29f83f907fe 0xf41b583cb0782 0x2d9c33240458d1e 0x27cc1ed833707fe) (w 0x1a3c26b423b807a 0x59c55d877a8527 0xd84418429582c2 0x31634780c4852f)))) (q (q (q (w 0x10f214cc68f08d1 0xf4537429b8d1e 0xda63478acc853b 0x21e21bfc68f0845) (w 0x1a3c410858b02d2 0xe0423186228703 0x1cb41e7837d0246 0x1a3c445883505da)) (q (w 0x48c0a780cf016a 0x1abc20140b58346 0xe0e347840a8703 0x3400a8c111311) (w 0x9041dd4391800e 0x9ea120c68f0a32 0x1a3c23243918722 0xe4609183908727))) (q (q (w 0x2e1a1ccc2b11115 0x33c205439f84ba 0x1f141088123029e 0x2d41c887e11402) (w 0x2c2412440b58d1e 0x1a3c3e284451212 0x235c23d88568723 0x25d408780b50826)) (q (w 0x12042a582808753 0x22344a2828907e2 0x1a3c66980ed0042 0x17fc0c78d30876b) (w 0x1c1c1a7896706f6 0xa740b48879076a 0xff423382f705e2 0xd9c367866f117e))))) (q (q (q (q (w 0x15fc211846908da 0x5441088350c76 0x211c4338783013e 0x2ec05c80ff01c2) (w 0x2d400389ab0fc2 0x1f144ba810f0ea6 0x1a3c01e83a9007e 0xbbc616856e8173)) (q (w 0x14540d28cdf0d9e 0x3fc423855f0846 0x1a3c3f08289016a 0x3b4446868f0042) (w 0x26ac00a80b912b6 0x25d40878753000e 0x163438340b98752 0x2ee42b875302b6))) (q (q (w 0xe020c7c68f0805 0x160c34788570346 0x38442380bb106a 0x25d408780b501fe) (w 0x2ee34780b90752 0x160a1c0c2610d5d 0xcbc0ca43a98d1e 0x211c43387830702)) (q (w 0x208442b875301fe 0x43c05a88350d1e 0x2e401f87c512ea 0x253c00040b98176) (w 0xdac42b876d0262 0x55c05a8847106a 0x1d4c05c872d0e0e 0x2c0c0e1847e8003)))) (q (q (q (w 0x31cc5aa86270826 0x2ee3e2810906d6 0x1a3c11f8b090615 0x4c44ad80208263) (w 0x18a441a80b90e5a 0x1f12098c68f087a 0x15e4098c131007e 0x5a405d80008387)) (q (w 0x1d4c24e81310b1a 0x70c05a8847106a 0x64ea80b90e5a 0x31cc12481691611) (w 0x1a3c21e86290f8a 0x33c073895b0042 0x5a2000c68f0002 0x2c0c3b683910366))) (q (q (w 0x8fc41a849d08d2 0x5a459940bb8d1e 0x222c321805501cf 0x301c01080bb0562) (w 0x43c000872d002a 0x2d442384691606 0x8fc05c8835093a 0x39c1dc40bb8d1e)) (q (w 0x211c2348b030366 0xf3c1cc40e78d1e 0x2ec3838b3901ce 0x1cb400a8835093a) (w 0x441080b50172 0x32fc3e240bb847e 0x2c3c07340bb8176 0x405c8835093a)))))) (q (q (q (q (q (w 0x652073c03f016a 0x357c34788570eda 0x2ec3a980e710ae 0x605c80b50002) (w 0xfc24e86630b01 0x5400388350eda 0x2e405a8847001a 0x1a3c00087e10242)) (q (w 0x1a3c0c5830a8173 0x1f84090851a8177 0x11a458185d90002 0x211c0a780cf106a) (w 0x43f08121016a 0xa02000c68f0172 0x1a3c0f540b59366 0x39e34781e88173))) (q (q (w 0x922098c68f03d9 0x1a3c12541958d1e 0x6ae01e81aa8367 0x1b2a0e1c68f1589) (w 0x1a3c0cd41e98d1e 0x7ae347843a8337 0x11b20f6c68f0889 0x1a3c23a42498d1e)) (q (w 0xe0601e86d28497 0x173a1c8c03d0b99 0xf42184399807a 0xa9e01e82a6876b) (w 0x259a1ddc03d0c7d 0xf42e143c1807a 0xf3e01e85c68797 0x2db21edc03d0965)))) (q (q (q (w 0xf459543df807a 0xf9e34784ee87c3 0x2efa010c68f0041 0xf461443e9807a) (w 0xfbe01e877887db 0x10a21ffc03d092d 0x1a3c57a4403807a 0xdce3478372880f)) (q (w 0x150a205c03d1649 0xf418f44158d1e 0x105e347855c863f 0x3082211c68f1ab1) (w 0x1a3c54c4427807a 0x10c63478a308853 0xd6a21ac68f0ad5 0x1a3c52e435b807a))) (q (q (w 0x10e63478574886f 0x20e221dc68f0afd 0x1a3c2c5443d8d1e 0xd7e01e835e887f) (w 0xde212dc68f04b5 0x1a3c19343798d1e 0x107e01e841e864f 0x166a1eec68f07b9)) (q (w 0x1a3c63c44418d1e 0x111e34785b0888b 0x872224c68f09c5 0x1a3c278421d8d1e) (w 0x1a3c1d6444b807a 0x78634781e0875b 0x123201ec03d0281 0x1a3c0ea41418d1e))))) (q (q (q (q (w 0x2be34780ae83ab 0x392123c68f048d 0x1a3c0be40e58d1e 0x28634780a082fb) (w 0x7c209dc68f0275 0x1a3c33141f18d1e 0x1146347863a889f 0x17e2118c68f0461)) (q (w 0x1a3c31144578d1e 0x118e347860e88bf 0x64a0eec68f03b9 0x1a3c11341938d1e) (w 0x6d634781b4844f 0xcba185c68f0615 0x1a3c08e432f8d1e 0x2263478088823b))) (q (q (w 0x1002232c03f0d89 0x1eac5e84401807e 0xc60188bd888d3 0x168a236c4b71055) (w 0x2c0c14c4215842a 0x11de144855e88eb 0x5bc2e28d1b155d 0xf02204c4090b8a)) (q (w 0xb540e243cb8796 0x14c441641c58a22 0x35c0f583830532 0x9b4024826e85ab) (w 0xa1c0e883e28093 0x1c0c0ae872884db 0xd4c10186e884df 0x102223fc3510e5a)))) (q (q (q (w 0xcd2204ca3f060e 0x15c426c44839432 0x28cc0d9448b8976 0xc540f680ff1212) (w 0x123610881a50302 0x12ec0e4852b09e9 0xa8414f82a90916 0x5a40b5816f091a)) (q (w 0x8fc0f7891312a6 0x7245c481ca8393 0x7260b582a102de 0x5ac0e485790f65) (w 0x5aa0e5c0250393 0x200209cc1c90272 0x258426e83b31632 0x1b041b841c98542))) (q (q (w 0x5bc1de875d0392 0xdac2b8880d0a9a 0x243c3b9847d11fe 0x10640e48392847f) (w 0xdac2a6823f1222 0x5bc2b888ff101a 0x4e40b4890f0ee6 0x1c4209cc1cb02d6)) (q (w 0x62c20a41c993ca 0x19040d289530042 0x2fea0e5c03f0272 0x228c0b5423f91e6) (w 0xd4c66986f68767 0x68c406801d019e 0xa6458181cb02d6 0x23fc09c86410766))))))) (q (q (q (q (q (q (w 0x15416f871a8917 0x68c40688ff0586 0x5ac14c8b0312a6 0x93409c86410766) (w 0x1b40e488fe85bf 0xecc16f82991606 0x7263b981390c82 0xc5446385a10501)) (q (w 0x81c01f8953033a 0x3fc08a845d0922 0x5bc0d289fb1286 0x244c03682ab055a) (w 0x72415082a3179e 0x11ac0b581390396 0x74c23b890e833b 0x3fc08a87f70cae))) (q (q (w 0x2f3c48989fb033a 0xa8415181a50392 0xa2432b419d82d6 0x72607f81150abe) (w 0x6940e9890f13f6 0xa841518bcf1226 0x93c16542df82d6 0xfc4a983150502)) (q (w 0x45422e8491040e 0xb7c4fd894301fe 0x5bc0d28bcf1226 0xaac15082ad0546) (w 0x2e0c14c424f82d6 0xbd447f82df8586 0x6741d981390c82 0x72c0b58c570cfa)))) (q (q (q (w 0x20ea0cec24f0ee6 0x301c034445d81b6 0x195c11f8453028a 0x254c18a80ff0212) (w 0xa84156816f007e 0x20040dc846b0556 0x122c124869f15a2 0x1dcc0e5819d1226)) (q (w 0x4e432083b3049e 0xb2a09cc1a502d6 0x4ba0a2c44d0d4e 0x72c127819d03de) (w 0x3fc0f781508373 0xa020f7c1a5062a 0x5140f781a30ada 0xa8c0b784650372))) (q (q (w 0xfc4a98913055a 0x72c09c87f7033a 0x2ccc02a413982d6 0x30743e241458e5a) (w 0x6e600a8138833b 0x6ca0e5c6a71801 0x62c0a1423f8c52 0xece23f871c8503)) (q (w 0x1f9a229c10b1485 0x11fe3f284778386 0x872245c0cf01f5 0x101e2be8407084a) (w 0x8fe49d823f0535 0x8763ac821d0ea5 0xa6a201c40302e5 0x123642a87d71172))))) (q (q (q (q (w 0x2fd2211c9cb0845 0x4323448f8272 0x1b42a480208923 0xeb44c881ec892f) (w 0x53c0708928875b 0x444087867c8937 0x248224dcca90936 0x7fc36a449d8052)) (q (w 0x12740a8449f84ba 0x9c0a9449d829e 0x44433e807f013a 0x117a013cb27093a) (w 0xe0c442820705aa 0xfc3e180d7190a 0x2c8c1b2802700ca 0x1cac62c82991606))) (q (q (w 0x1f0c04d846b093e 0x15542014027807e 0x1b541008ac280cb 0x574395809d84ba) (w 0x352013c0270e0a 0x564395811183fe 0x9c3a8815b0e0a 0x207c07f832e82bb)) (q (w 0x19f4070858d029e 0x218c3bf8ca902ba 0x211401f87c30136 0x1c140ac872b12d2) (w 0x11cc013875102b6 0x25dc119867c804f 0x36c419415d9952 0x1b401089f30896)))) (q (q (q (w 0x16340a98cd3103e 0x44433e809f01c2 0x19bc0eb88e1070a 0x218c3bf82dd0532) (w 0x1f7c654803f0f86 0x1d444b4884502ba 0x1d4420d818f0936 0x9c4b488450936)) (q (w 0x97410086d4813f 0x27c04e87048223 0x27e4ad8020813b 0x24c0aec17702a5) (w 0x7ec0fc8c8683af 0x134451385848467 0x22042c38bb11832 0x2da4036870506c6))) (q (q (w 0xaf41b2833b0682 0x185420988d31646 0xa6414d818f1606 0x8439587c3004e) (w 0x316401f88330466 0x21da197c46b013a 0x316406b843f0ae2 0xfc3e1846b1066)) (q (w 0xcbc40f809d0e56 0xd0604e8c01065f 0x30c1c180a90abd 0x1942cb85eb034e) (w 0xe3c0d083b5054e 0x260c1ce82e1063a 0x1afc07880f505f2 0xdfc1eb85f10cee)))))) (q (q (q (q (q (w 0x9c431877f07ea 0xcbc44282330042 0xfc3e1809d0e56 0x4b2032c3410456) (w 0x260c1ce82e301f6 0x1afc07a811705f2 0x21141bf85f10cee 0x1f0c013886300ca)) (q (w 0xcbc44283d7007e 0xd04115809d0e56 0x1f7c160875080cb 0x35c419406580ca) (w 0x1cac01f87c300ca 0x91c4434065813a 0x22141eb8027086e 0x2743958065065e))) (q (q (w 0x2760db802080cb 0x6ca054c2c3052d 0x4b60c58945045a 0x1ed43dc83e70f81) (w 0x6de5ec8020834f 0xf2115c4130395 0x1b0c16c811f0c06 0x8b614c818f1606)) (q (w 0xe6a119c79f031d 0x7b406b894d089e 0x10fc3a741a7834e 0xb664d38020848f) (w 0x1a141dd8427082d 0xe4c4fa8b8b090a 0x230c0f487e685c3 0xf1c0f442e38faa)))) (q (q (q (w 0x27d40ce859c863b 0x584098419d8726 0xf1c214413182c6 0x1f0421487c882c7) (w 0xd442cc8824865f 0x12241cc86868683 0xe3e2a2886e870b 0xca6194859f1889)) (q (w 0x45a080c1011429 0xada1ccc7d71186 0x222a1cdc409173e 0x34a1a0c5990682) (w 0xf4418f40d3850e 0x153420c81e90696 0x1f943f387d50fa2 0xa1e1bf86cf0fb2))) (q (q (w 0x7a41e883d5063d 0xe761bf86cf0832 0x6b60d6850709cd 0xed617c82dd063d) (w 0xf8a00ec01d1291 0x1d0a1ddc3fd185e 0x31da1eac81f09c2 0x18401043d7822e)) (q (w 0xade1f282b687c7 0x212a1f2c6a11049 0x100e29b884d0a9a 0xf5220bc2b30155) (w 0xf564b0898b121a 0x106e3ea88c3089d 0x11f447883bd08ed 0xb5438b446b8fca))))) (q (q (q (q (w 0x9e013885488e7 0x2f82032c06510a9 0x33fa24dc34317ca 0x127e12e849d83ea) (w 0xf021b9c2ef06e5 0x257c197435786ae 0x59c1c2432f8f8a 0x2c241a8895882cf)) (q (w 0xe160b1809a86a3 0xa0e10682830949 0x82c20a82c70355 0x6cc23184c10426) (w 0x1f743ec818b0c26 0x174c48487df0f5e 0xf940cb41ab83da 0x65e410881d104a))) (q (q (w 0x11ec0fd849704ad 0x1f5438887d08367 0x84e23a820b8fba 0xc1623e878b0609) (w 0xf060c5830b0e2d 0xf962878b630d35 0x11ec34c82e90a41 0xe423e830111e2)) (q (w 0x1f8421487e485d3 0xf5441344758fba 0xce45c043d5902a 0x11f423d810104ae) (w 0x1e41e785e28203 0xce607f8b5c80f3 0x6521e7c1af0629 0x33c3ee84978316)))) (q (q (q (w 0x12860fc80210b1a 0x5a42b8841b16ad 0xa6c31484a10837 0x12862c680cf12d6) (w 0x12960ca87ab184d 0x1f425244af819e 0x8425080fb02d2 0x33c14d862903f2)) (q (w 0x12865ae858d0166 0x82252c2e30fad 0x232c48944b183f2 0x6540c587dd0102) (w 0x33c258829b0c52 0x2062c68b5d0166 0x124c24381d116b5 0x60c023825b09d2))) (q (q (w 0x196420a801f00f2 0x594104820f1922 0x20430c81b10b46 0x176c30a832d0962) (w 0x25c1c98a7b0536 0x7e25080650672 0xa64481859916ad 0x2ff4071833480f3)) (q (w 0x841d7895b14d2 0x20fc0a74081865a 0x2ff452040978246 0x5bc2eb862d011e) (w 0x2040ef850d012e 0x17141fa803f060e 0x256c2418a728103 0x230a04bc8fd0126)))))))) (q (q (q (q (q (q (q (w 0x307c0fb41658ae2 0x1b40b485848673 0x25c010803f02a2 0x117a1d7c5c50102) (w 0x1b40ae887d16f6 0x185419c86591922 0x20404b80210536 0x5a409184650b8a)) (q (w 0x18e03187d682bb 0xbb46b9832716ad 0x544067808f1226 0x120e2e28339029e) (w 0x186407f8397029d 0xe5c24187d6872f 0x84032829b0c52 0x120e2e28081012e))) (q (q (w 0x33c19381a31185 0xce65ab8339029e 0x15ec1b082ed0c81 0x33c036808f064e) (w 0xd862e2814f02a2 0x6c41b081a302b9 0x25c01080650672 0x2040b48b570b8a)) (q (w 0x120c0b480630906 0x20403280970042 0x57614d86150b8a 0x4e4131825f0a51) (w 0xfc20d89cf0382 0x2f72131c0cf0126 0x1402c805b0972 0x33c07d8263012e)))) (q (q (q (w 0x23f4049895b02a6 0x151c632405b807e 0x8b2131c6f307f6 0x128c2b88b571186) (w 0x98e3ec87d504c6 0xfe219cc03f0a51 0x270c1b58c2b14da 0x2d5c5cb8b8905de)) (q (w 0xa6433783fb0a8e 0x211a1b0c1ed1376 0x1e41b184131792 0x2c220dc84b0dfa) (w 0xf1c2a385ff007a 0x8b42408485078a 0x2d5c24c841b1716 0x98c1b084a30ae2))) (q (q (w 0x26ec14c8903065a 0xf626d805b03da 0x8fc067805102a5 0x1f5c108802110a6) (w 0x1a141ad885680a3 0x153c24084850a8e 0x2d5c42d8b8b1856 0x1bfc02884a30ae2)) (q (w 0xf442787d7107a 0x16c0f689bb007e 0x15341ce403d89b6 0x2d5c1b583688163) (w 0x1f9c1428b8905de 0x50a11fc3fb0faa 0xd8601f82639396 0x340c10c85250161))))) (q (q (q (q (w 0x217c43f803f06c2 0xa6c31481430316 0xd84334821886c3 0xfc11f81430316) (w 0x136c010829b0c52 0x8fe2b884a48433 0x1c842eb8d150ee5 0x31ac4c183619ae2)) (q (w 0x212c42680790a9a 0x8b21cec37f0d7e 0x10644398b570436 0xb8220dc4a3065a) (w 0xb744378b57077e 0xe7420d818f00f2 0x5840c485710946 0x18a410c823f0286))) (q (q (w 0x136c02d80210536 0x1e600f815d007a 0x89c5c584270c15 0x50c0c5818916ae) (w 0x1f5c3ba883d10ba 0x18a426d803d00f2 0x7c0f689bb0536 0xf60ae805b0042)) (q (w 0x1f943088a590fc1 0x161c63240798fba 0x28f425382bd00f2 0xfc63e86130fba) (w 0xe5c37981ed0ba6 0x1e614d86290042 0x1f64196822d16ad 0x59425187d50fae)))) (q (q (q (w 0x1941cb87d700f2 0xa6c314805b0042 0xaf45d8833a80f3 0x184c3ee8a3d097a) (w 0xd8c3f0823f18fa 0xe5c3eb86f300f2 0x16c010803d00ca 0x174c14d8629007e)) (q (w 0xf60ae801f03da 0x7040a989e31829 0xfc02dc09312b6 0xe7a0b2c16900f3) (w 0x10a4209822b15c2 0xa6448183c70b32 0x8660b488bb192e 0x151c287803b0b49))) (q (q (w 0x2d5c0d182190077 0x215c44f83ac8433 0x33e2115c85b10a6 0x1c8c12e822b0402) (w 0x864429893b0176 0x18a401f81650042 0x68c0b4801f0536 0x1aba0b2c03d16ae)) (q (w 0x4764e1811d11aa 0x8663ea83990fcd 0x166405d836118d5 0x243a11fc8431096) (w 0x1ccc6b88d150bae 0x166405d81e918d6 0x18a414c8903078e 0x5c41ff42e18536)))))) (q (q (q (q (q (w 0xd641da83db07be 0x1c2c0c783bf078a 0x240c31a889310de 0x5c61bf86cf0532) (w 0xf1c17081e910fd 0x474292823f02e2 0x240c01f805b0042 0x136c14d86290532)) (q (w 0x35c468a891080b7 0x8241f7411d8bae 0xa3c18d83ad06ce 0xff421d826d0ade) (w 0x4743cf87490192 0x8449d80bb0e46 0x2174429885b00f2 0x86402d8775107a))) (q (q (w 0x5a40d18b5702ca 0xa64481866f007e 0x1b3c14d85db0c52 0xf40ae801f06fe) (w 0x23f4465809680b7 0x596036858480f3 0x5c60a980cf0329 0x22ea0cac0b900da)) (q (w 0xca20cac1950316 0xb862cc84131922 0x240c1708c910fc9 0x8414d86150532) (w 0x104c2cf8cfe85c3 0x804170887d0b32 0x185414c8903032a 0x84032829b0c52)))) (q (q (q (w 0x16c00f8b5700f2 0x840d18063007a 0xa6c30a816900f2 0x7e02d8065007a) (w 0x23f45088059012d 0xa6c30a8c90832b 0x21f41e3811685c3 0x86411f82e110fe)) (q (w 0x18a414c890316ae 0x65401080650536 0x18c0324117807e 0x45a10cc02100c7) (w 0xfc0ca82190346 0x105208bc29b0c2a 0x5a408b42198362 0x7c0ae803d00b6))) (q (q (w 0xf61768674803f 0x16e4ad81c10669 0x45e2c381fb0aed 0x186c02c84b91939) (w 0xcd202cc8fd01ee 0x3de4ad861b050a 0x218413881a50775 0x57642187dd1766)) (q (w 0xfc0918b5d1359 0x8fc51c8952847f 0xcba11fc5c5007e 0xbbc12d87950346) (w 0x845828065047e 0xfc04085c5012e 0x311c3028952847f 0x32ac0c78413170a))))) (q (q (q (q (w 0x1f142e287bb047e 0x307c4a9423f807e 0x161c29483af0246 0xfc14d86150b8a) (w 0xbf40238c6e84e3 0x13ac2fe85050c96 0x1e541418457035a 0xa6c30a875f0f7a)) (q (w 0xfc3e0839314f6 0x280c27e8952808f 0x16643a584130e76 0x11c0d18a0b0f92) (w 0x1f040c282710f96 0x86458283f5065a 0x1ebc2e280970042 0xfc04082991206))) (q (q (w 0x53c0678326808f 0x254c138c123035b 0x15c45ab895f188e 0x204032823f008e) (w 0xfc00f87bb0b8a 0x16342348b5c808f 0x9ca11fc03f135a 0x176c106819307ee)) (q (w 0x109c10a41938536 0x1c52106c17307da 0x2fe4116421584c2 0x1eec3de832d16ae) (w 0x1f22116c4a3007e 0x151c3e580b10d56 0x14943dc87bd07f6 0x1f2a058c03f09b6)))) (q (q (q (w 0x16640f484131792 0xa643e4895f1206 0x7ec0588a0b0346 0xfc11f87b90f76) (w 0x83437681d08163 0x18542ed82fb0326 0xa6c12d8185031a 0x1ef43ca84570432)) (q (w 0x63601f87c10ebe 0x1664209859f07e5 0x161c10087c916ae 0xf2410a4193807e) (w 0x1f2c0f48b5712be 0x1eec14c89030326 0x84582818d047e 0x1ee40588065032a))) (q (q (w 0x7c023803f0f5e 0x2c411687b88163 0x5a400f8047007e 0xbb4609401f8162) (w 0x7e455a4047819a 0x820c6c01f0163 0x1ae40a1818d06a2 0x7c01f829b0c52)) (q (w 0x53c5b28a168327 0x24ec0108383019e 0x84414d86290286 0x83601f81930fae) (w 0x85632082811225 0x16ba116ca371569 0x32a4379423f824e 0x9ce3e88d7306a6))))))) (q (q (q (q (q (q (w 0xa5c65483531279 0x9cc0a1818b12b2 0x9ce14d8629007e 0x280c139820307b9) (w 0x11c16f829684e7 0x544067806d064e 0x8541768123029e 0x2d5c14d862904e6)) (q (w 0x7ec0108b8905de 0x11e1fd823f022e 0x24ec139c1fb0041 0x1f5c14d86290286) (w 0x7c01f820d008e 0x8364e885ae808f 0x1f5207ec2e701f9 0xa6c314803f04c6))) (q (q (w 0x2474134821484c7 0x32c409d8413021e 0xa64337803f01fe 0x4ee131829b0c52) (w 0x36402282dd0475 0xf9c1c680db01ae 0xdac61587110586 0x20f4429881716ae)) (q (w 0x64c42787d70eea 0x241c581866f1376 0x11c00f829903da 0x7ec10680fc8327) (w 0x7c023819307f6 0x169c3428b3e808f 0xc5406c81af0722 0x8440f689bb01f6)))) (q (q (q (w 0x2dc45e832681fb 0x54420680cf0052 0x62407e80ff029e 0x50c0b080b10042) (w 0x18a41a084130d72 0x8b414c829b1206 0x15c42518b5709b6 0x10aa0c9c01f008e)) (q (w 0xd04245814f022a 0x1ae45ab82991206 0x7c02385710326 0x1c8c12e8cf88327) (w 0x159c5ab822d8336 0x9a63eb82110ae2 0xe443a4810501e5 0xbb43e980191406))) (q (q (w 0x2d5c0cd836f0e46 0x1204242823f0d0a 0x21742a68a130a6e 0x8440f689bb04d2) (w 0x1f5c3ba885710b6 0x15c425184db0326 0x8f45d740f3808e 0x41610081171756)) (q (w 0x1f94461854d06e1 0x45e1bf86bf0fce 0xf65ac83c70079 0x243c12a8b4b1425) (w 0x63c20982710cea 0x26ec14c8903007a 0x80c230419383da 0x103a11fca03047b))))) (q (q (q (q (w 0x360068127061a 0x240c108823f0325 0x345ab8299022e 0x3cc0828571003e) (w 0xa240244193808e 0x6450183910e92 0xbb424289110d0a 0x26ec391836f0a6e)) (q (w 0x7b40cd84410bb6 0x8442a687750536 0x1f5c42d800d0093 0x2d5c082819310ba) (w 0x128c26d857101e6 0x2f8c63b40f3808e 0x240c1a084130726 0x15c45ab86b90532))) (q (q (w 0x8341738bf48327 0x8440c9822c84ab 0x15c42b38b570d72 0xf1c1eb88b08327) (w 0x5361a08a23029a 0xb8c0a684f70ced 0x11c079819316ae 0x8b60238571003e)) (q (w 0x8442a6808916ad 0x2242b8885a8113 0x8b43eb883d10ba 0x3cc023801f0326) (w 0x8445c584028327 0x9c61068bf4845b 0x120412ac1fb04a9 0xa1c4dd8b57045a)))) (q (q (q (w 0x41429284db03da 0xa0e0c980f3003e 0x20f442e808910b5 0x4142b882830fae) (w 0x11e02380f30326 0xe5c058c0b10041 0x1ae414d862900ca 0x1612079c047003e)) (q (w 0x7ec0108a3d0666 0x174c14d8615007e 0x31f43ee87d103da 0xa0e1cb82728327) (w 0xa6c31480650326 0xa1e12e8c448327 0x2d5c46182d50e2e 0x64c10085710fca))) (q (q (w 0x19414d86290506 0x3cc023801f0327 0x10a41e88356808f 0x12ac24485ff06ba) (w 0x12fc0c680210316 0x207440c8821104a 0x174c26d8047003e 0x91455a40f383da)) (q (w 0x63614c8b03003a 0xf2a122c01f16ae 0x36406d83870b72 0xe3c57c82ff068a) (w 0xd0400e82951aca 0xdfc35f8b03078e 0x240c1a581ed0ba6 0x845ab801d8532)))))) (q (q (q (q (q (w 0x225c079801f048a 0x2ac405840f3803e 0x214c40b889f16ae 0x7b42e980f310ae) (w 0x97438940f3803e 0xb8e0ff8cf8848b 0x7c217dc25d156a 0x11140b380db025a)) (q (w 0x62c16189450b72 0x174c14d862909b6 0x68c079412d83da 0x3ce0238169008e) (w 0x33201dc1fb0075 0x104c6a6887509fa 0x2ca217ec8250b32 0x18f40c78af9070e))) (q (q (w 0x12241068685007a 0x7ec01089450902 0xfd40d184db0586 0x7b42e982991606) (w 0x21d427e8640807b 0x16643a584130e9e 0xbf401e887f10fa 0x5a414c8903047e)) (q (w 0x3cc01d8b570346 0x244201ec01f008e 0x12040b3820d0032 0x62c2dc8945088a) (w 0x1c8c17681fb0042 0x2c0c31485d300aa 0xa6414d81ed0586 0x1f5c429881710b6)))) (q (q (q (w 0x68c0b484db007a 0x7c02380f316ae 0x209451185988033 0x25142408270807b) (w 0x210a138c02105ce 0x9c443f887d063a 0xa64481803d03f6 0x9c201ec1ed0ba6)) (q (w 0xf4429881703f6 0xec00c81ed0ba6 0x3cc0b481a316ae 0x209200cc047003e) (w 0xf640e882102c6 0x225c0c6801d0041 0x68c0b48b57007a 0x123200ec047003e))) (q (q (w 0xb8c01086ff00e6 0xc00e8061102e 0xf600c801f008e 0x5442ed80ff0d79) (w 0x280c03f829b0e92 0x1f5c1d58a371222 0x114c0d886ff00ce 0x18440b885d0042)) (q (w 0x7c01e801d0fae 0x8200ec01900ca 0x311467f803d85c2 0x186100825d03f6) (w 0xfc3e889590431 0x104c2cf8c0080cf 0x1940308b59031e 0x199a079c1690b0e))))) (q (q (q (q (w 0x33c075832704ba 0xfc1008115029e 0x2d5c00f823f047a 0xeac14c89030346) (w 0x6400e810b01e6 0x1f420b1c01f008e 0x7a469d418d87aa 0x80412e86670f1a)) (q (w 0x7a4101856883d3 0x3cc08582991206 0x58c0d1810b8216 0x11c00f8019003a) (w 0x7601f871e8033 0xfc00c801f128d 0xfc1a988ac808f 0xfc3da803f0f76))) (q (q (w 0x6600c801f008e 0x20143fb89c5191d 0x2a0c10c401f8032 0x11e60b802102d2) (w 0x620b1c1c90821 0x4e462541c9938a 0x7a600a800b0022 0x72400f81930032)) (q (w 0xc4408a80dc8327 0x80412f817e81bb 0x13fc07980dd0216 0x4e400f81c90326) (w 0x5415082ab0fee 0x2c15182ad0022 0x1c8200fc019054a 0x28d401040dd8232)))) (q (q (q (w 0x1cc0c580b881e7 0x42e3a186eb0e9e 0xbe420984090f3d 0x96a08cc2991206) (w 0x26ec29d836519d2 0x138437e419383da 0x10d20e4c70d0dd6 0x1f3c076423d894e)) (q (w 0x72e22681ca847f 0x16ca12dcb0f0851 0xb8e15280110542 0x11ec5c0841319ad) (w 0x19bc38787210212 0x8f418542f98532 0x2c0c1de82f900aa 0x8f614d86290532))) (q (q (w 0x1b4049844b0041 0xee415e8a1b025e 0xe3c11e873101ae 0xdfc23a8b030d7e) (w 0x8f61de8b570532 0xbe602d8aed11f9 0x112c0368b9b025d 0x1f7442f872901ae)) (q (w 0x3b417c8021047a 0x204171847d1a5a 0x123a11ecb57007e 0xa940058011002a) (w 0x8f447880ed05fb 0x117421f431b803e 0xb5c23e83bd071e 0xb7c34c831905ee))))))))) (q (q (q (q (q (q (q (q (w 0x4bc03680831522 0x65c161803f0382 0x26940a242d796ae 0x1de03b844a85ef) (w 0x16e422280d702ce 0x125417b87e50e62 0x840c58ab1128a 0x65c14a82c305ae)) (q (w 0x2c0c31486bf0ba6 0xa6414d837f03da 0x1aea16bcb5709b6 0xdec2ac83fd083e) (w 0x2dac185801b0716 0x18a426380f501e2 0x10d42f98b030cde 0x7ac14c829b0412))) (q (q (w 0x207446f80d70336 0x1ca443e884310c2 0x21e43a7877b10be 0x34b418d82d70fba) (w 0xfc5ab823d11e2 0x6e00f83390b22 0x18a41cb8d0d0285 0x2c3c23a42f78536)) (q (w 0xfc0ca802105ee 0x1f3c02388008633 0x11c07680aa808f 0x1eb218cc8f10632) (w 0x7d412286d516a2 0xbdc11f431b893e 0x2d5c0ce831b0042 0xfc0f685d304ba)))) (q (q (q (w 0x21da18dc8f10632 0x12fc309431d88ce 0xbdc3f087dd0fca 0xca60f685d3007e) (w 0xbd420985651751 0x1fcc3f5880108f6 0x1d42154c2a90f9e 0x341420984510496)) (q (w 0x2dac1de864f08f2 0x6740cb882906d6 0x2c0c478831b16ae 0x174c1bf86bf0532) (w 0x67618c803f03da 0x46e0fa811b0489 0x185410c83030171 0x32c43b42458536))) (q (q (w 0x9140c58959127a 0x185408d8021047e 0x3b208dc03f0536 0x46e08d81ff02fe) (w 0x1caa0bfc64f08e9 0xc7211fc88500aa 0x3002181c84310c2 0xc640ce80030236)) (q (w 0x6e00f801b0237 0x96202fc05f0751 0x3fc1d4419d85c6 0x23c417e825885c7) (w 0x35c10542fd833a 0x99c5ab431b8e2e 0x1ff43f988010422 0x68c47882590f9e))))) (q (q (q (q (w 0x6c17e81ed1376 0x32cc3e8401b803e 0xbf63f087dd0fca 0xdc18ecbb70fa5) (w 0x5fc17e82ed0042 0xcbe0f685d316ae 0xc7601b82ed0639 0x5141aa80550dd1)) (q (w 0x65c1a0c8ab0586 0x2c0c5ab81f9063a 0x2041bf86bf0532 0x59c0d7817c863b) (w 0x12fc4d280c5058e 0x62c22281ed0ba6 0x1522062c29b0c52 0x31466540bd817a))) (q (q (w 0x36c0b340bd817a 0xef42dc8945087e 0x111401c847d032e 0x136c18e80210316) (w 0x1afc14d862916ae 0xcbc0f685d306fe 0x1aa2062c0810672 0x20440e887903f2)) (q (w 0xb1e00d801f018a 0xc2c205833301cd 0xe4394819b00aa 0x21f440e82c70042) (w 0x18a419780c510be 0xa6414d8b030c2a 0x7c00d808116ae 0x15b42328508858f)))) (q (q (q (w 0xab400a89fb1286 0x6c19c82c7054a 0x1a412880e8855b 0x7044ce82f919ba) (w 0xfc0fc805b03ea 0x11ec042825680d3 0x10407087d284a3 0x1a4c4cf82351436)) (q (w 0x9442eb82b308f6 0x2ec25f872c8083 0x94402083ea846b 0x6c156801f00d2) (w 0x224c256884a858f 0x36c022431d8fca 0x82c1f382c301b2 0x19bc58187d50fa2))) (q (q (w 0x88422340458532 0x7e4108862f06aa 0x1d8c02287e48417 0x26ec24c8b570416) (w 0x5ec43f404583da 0x5ee3ee887d1346 0x5ec5db80450921 0x1160f689bb16ae)) (q (w 0x82e291830f09f5 0x1140bf8a9303de 0x11601f81f50382 0x114010828105f9) (w 0xa6c3148b5702f6 0x1160f689bb0ba6 0x2edc3e9825d0025 0x4e01f81c103ea)))))) (q (q (q (q (q (w 0x7e445584bf0289 0x18220a2c2c30952 0x18cc0c880c30bce 0xb141b3837b0342) (w 0x3d40788435057e 0x1546208b6b041e 0x237c06b819b0616 0x217c43e884310fe)) (q (w 0x13ec0d281450e52 0x148c18782950902 0x5fc54981971216 0x77c0fa81c10026) (w 0xa6458185f3007e 0x1afc14d85db0c52 0x2d5c0f685d306fe 0x7c00d82ad058e))) (q (q (w 0x64625f83ac81eb 0x7b42e982711041 0x64413888248343 0x174c010818b0342) (w 0x5720c8cb5703da 0x57623d82b30826 0xa6c2ed82990cde 0x68643f837f0d9e)) (q (w 0x6c15680f50322 0x35aa110c2c7003e 0x7fc0af84810a46 0xfc05e82d7128a) (w 0x7b42e982fd09b6 0x1afc5ab81971526 0x1d4225415f86fe 0x79431980c30bca)))) (q (q (q (w 0x102c0788189057e 0x1541b683670aaa 0x7ac06b819b0616 0x21fc46f872916d6) (w 0x57c42f887d1086 0xbf41108197052a 0x2d5c07a802105ce 0x18a435f85d3008a)) (q (w 0xdfc0f685f31606 0xfc16382990536 0x11600d82ad003e 0x4e427c81db0a45) (w 0x4400a82a10556 0x11403ac2a50016 0xadc23d40458036 0x221412d88808187))) (q (q (w 0x542078c18b0432 0x21dc43f8bb30656 0x5fc2c280f100da 0x328423e80210186) (w 0xfc14d861500f2 0x544465812e81eb 0x18541598165025f 0xfc0ca80210536)) (q (w 0x5960d483ea82bf 0x2a4c18986db07d5 0x6540af81651ae2 0x91207ac03f01ea) (w 0x3c4258415f8316 0x2d5c0bf81970682 0xdfc35f82991606 0x2eca078c03901ea))))) (q (q (q (q (w 0x2daa057c0af1942 0x237c232845f06ca 0x21fc05783ab16ae 0x21e443e881d10ee) (w 0xa64581803901e2 0x2112057c03f01ea 0x1f7c4428887194a 0x1384027875281e3)) (q (w 0x1f84423888d0c8e 0x96c66540018002 0x2edc0fc87a30002 0xa6c2ed82990cde) (w 0x207a027c37f0d9e 0x62c10c81cd1562 0x174c027802105fa 0x3d45ab80af03da))) (q (q (w 0x131424f8020809f 0x210c40e887710fe 0x29ec02787dd10f2 0x13e05780f50726) (w 0x3d40cb81f90681 0x2d5c027837f0d7e 0x8fc01e82991606 0x5fc14c8b030586)) (q (w 0x3d40278b57032e 0x249a0b2c37f0d7e 0x10842748b43057e 0xbd4281805516d6) (w 0x21fc39488df04d6 0x217c43e884310ee 0x65c14a816510f2 0x2bc0278b5702fe)))) (q (q (q (w 0xa64581890701ea 0x7b42e9837f0d7e 0x13e01f839314f6 0x2014406825b0ff9) (w 0x6c00f8045009e 0x1524036812e808b 0x12b43a740af8562 0x1b3c05787dd10fe)) (q (w 0xa6c1bf866f0bb6 0xbe401082630532 0xfc15883050346 0x1f4402186f2815f) (w 0xc9419084f88087 0xc6c0f7830908f6 0xa6458188f916ae 0x3d61fd8301015e))) (q (q (w 0x2c0c130831b16ad 0x62c0a1812f8532 0xa6c31480f50042 0x2be0d18301015e) (w 0x19bc25682b10e9d 0x1b3c14d85db0532 0xc0442187dd06fe 0x2be0d180af10fe)) (q (w 0xcf456b407580ea 0x1f7c63e82bd00da 0x118c05c87e10fce 0x18a430a81a30286) (w 0x841c98a7b0536 0x1d3a07ac03f032a 0x1f7443b887f09c2 0x8407a818b1396))))))) (q (q (q (q (q (q (w 0x19bc01f82b1032a 0x1b3c14d85db0532 0x3d6180807506fe 0xd341a3828b07bd) (w 0x10c412582310712 0x1f543ef812f0e7a 0x6342be87e10fce 0xe4c07a83010562)) (q (w 0x4be23d841300ea 0x7e401082f70345 0x2112097c075025e 0x5964438751051e) (w 0x7360a88aed0801 0x73404683550001 0xac40c68b010392 0x23e4491815f0042))) (q (q (w 0x176c14c866f025e 0xe4c1bf86cf0536 0x607a830100ea 0x1314010825f0939) (w 0x210c40e887710fe 0x3d400087dd10f2 0x1d41c98a7b0602 0x3d60ec87ea8003)) (q (w 0xb840108c1703f2 0x1f3c40287fd1002 0x6c02280750002 0x35c38b401b803e) (w 0x1f443ef843f00c2 0x4be05d872a808b 0x18a402282e10222 0x1160fd80210536)))) (q (q (q (w 0x2074696875d0605 0xa6433780450fba 0x23c452a83bd16ae 0x6c00f83e508fa) (w 0x7ec01e880082bf 0x1ff40e9833b0baa 0xa7c15082ab0f9e 0x6c00f815f054a)) (q (w 0x33fc0638640807b 0xb240d9845b011e 0xa14540847b072a 0x80c040847d0402) (w 0x2ec035871c811f 0x152414d862916ae 0x80c01c81fb0042 0x9c405d871c80d7))) (q (q (w 0xa241dd40c78042 0x11ec47382ae82bf 0x18a42e98b57018e 0x23c035829b03da) (w 0x102c0cd406b83f6 0x1ca45ab817d0172 0x217c3ee803f0072 0x2074101870300e6)) (q (w 0x84035829b0c2a 0x112a063c08f03f6 0x57439481b381ae 0x1b3c0638b5702bb) (w 0xdfc039866f0bb6 0x21fc38182990536 0x1ac3ee885f103a 0x80c04781fb0042))))) (q (q (q (q (w 0xf601e801b003e 0x5c20ecc2e90201 0x5f42c2806d03c6 0x18540fd80210406) (w 0xfc0ec829b0c52 0x119c4ef844882e3 0x4ba0edc7d50fbe 0x18a40c583c10432)) (q (w 0xf40b8412f8536 0x200201ec01b003e 0x7ec01082e109fe 0xa843e787fd0272) (w 0xa940058011002a 0xf600d803d03c7 0x32c20f2c2430611 0xa6413180ff0cde))) (q (q (w 0x23e45ab81e508aa 0x80c0d180210826 0x7e60fd847b0602 0x155a110c1db0fb9) (w 0x82430e83f106ce 0x59424482890f4a 0x25144438751108a 0x88418182e105ee)) (q (w 0x176c36785d3031a 0xe4c337802116ae 0x7ec14d837f03da 0x76418084130532) (w 0x15f40fc82b108f6 0xf40f181658b0e 0x1f9200dc01f0036 0x1641f5403d88e6)))) (q (q (q (w 0x166128803f01da 0x47c1d184cb0661 0x18e41c0821d080e 0x1c5c34285ff0566) (w 0x7542da81e1090a 0x1f9c3f287d50a9a 0x2c0c19687630fc2 0x47e1bf86bf0532)) (q (w 0xc7422880a11099 0x11ec1598413043a 0x126408f83eb03c7 0x19bc2ed86cf1376) (w 0xa6414d837f03da 0x94402c80f716ae 0x5a426d84a30102 0x47e327803c80b3))) (q (q (w 0x7e626f8b57055e 0x66c399875d0141 0x66c39841fb8422 0x2d5c0fc821103f6) (w 0x137c1578ca1043a 0x2fd20fcc16911e2 0x9745d582b5001e 0x47e08f8b5683f7)) (q (w 0x17c084819b0e1d 0x18a408f821101ba 0x17e5ab829b0726 0x5a42b381fb0396) (w 0x70a06ec1f900b2 0x78424286850702 0x1f943ea854d03aa 0xb9a0eac7e10fce)))))) (q (q (q (q (q (w 0x8345fa81e183de 0x12640ea822d0902 0x128c0f689bb16ae 0x5a40fc805909b6) (w 0x6fc01040dd81ba 0x2460488020837f 0x252046c08d0041 0x77c0e3409583be)) (q (w 0x7560f98020838f 0x82041c0830041 0x7d401040938126 0x7ce0ef820483df) (w 0x820faca730041 0x2f8401041f994d2 0x8165f4802083f7 0x82110cc170041))) (q (q (w 0x229c010423f976e 0x9164b180208487 0x8212dcc510041 0x25cc01041e783ce) (w 0x9c6603802084d7 0x82140c2bb0041 0x1c7c010428b91fa 0xa965558020851f)) (q (w 0x82018c0310041 0x7f401042ab9422 0x22e045802083fb 0x82156c2eb0041) (w 0x77c1f5405380a6 0xac60ef8454855f 0x820dec1bd0041 0x66401041c18382)))) (q (q (q (w 0xade19a80208333 0x8215dc67f0041 0x17ec01042238446 0xb1e5b28020857b) (w 0x820ebc1d70041 0x77c028401d803a 0xb9e0ef82e680a3 0x8203cc0790041)) (q (w 0x16c0104097812e 0xbae24d802080b7 0x820cac1950041 0xdc01040f781ee) (w 0x1a60348020806f 0x82009c0130041 0x77c0c84021828a 0x2c00881b8828b))) (q (q (w 0x6e604c80b88323 0xfc23285290169 0xbc0ea834309e6 0x16c0a985d7005a) (w 0xfc049809f03ae 0x34546b88912805b 0x1f407084ae813f 0x5d40f940b58b1a)) (q (w 0x175c68a8d7103ab 0x54c0708cfa83af 0x75c2a4806d1736 0x18a44e285d7016a) (w 0x2cc25740b58536 0x1f65ae858d00fa 0x1f411580b5055d 0xb414d86290316))))) (q (q (q (q (w 0x1d3a05ac01f0136 0x9bc38181d702b6 0x2d4429807d03bf 0xb414d8629138a) (w 0x62c0bd402d803e 0xe143f0407d8286 0x2c205ac7d70fca 0x50c05e417b805a)) (q (w 0xfc14d80430c52 0x280c3a140438316 0x2f637c80cd02b6 0x28dc1768ca90c81) (w 0x9746a582fa8457 0x8d455842f783fe 0x18a42e98895032e 0xdfc14d81ed0d7e))) (q (q (w 0xbdc02142358282 0x7c04d803f046a 0xb426d817b1492 0x59c06d8076805b) (w 0x174c2dc89450926 0x18a40c5844503da 0x18a403e80438536 0x1de0f689bb0536)) (q (w 0xb401f85290075 0x1bac084815e8077 0x1c3437e80171a2a 0x175c23881b90de6) (w 0x6e405d86e8802f 0xa1400b818b0136 0x1b3c0c5820305ce 0xa6c314861506fe)))) (q (q (q (w 0x20413983931316 0x5e00f803b005a 0x1e7c3a480c902bd 0x217405d8723023a) (w 0x262c00b87d7107a 0xa6c1c986cf0c52 0x9cc173809b06fe 0xec00f802d0102)) (q (w 0x1d3c68a8640802f 0x1c0c137815b0bae 0xa14101801710a6 0x30fa00bc02d003e) (w 0xbb438e407d8086 0x18a403e80bd0616 0x1f60c5809b0536 0x26c3eb8043102d))) (q (q (w 0xbcc20840bd803e 0x1f41868127041a 0x14a41398203017a 0xb426d801f007e) (w 0x80c016407d802e 0x4760dc86f88193 0x62c08e8077187d 0x47604d829b0c2a)) (q (w 0x4743eb8077102d 0x26c03e80c904e6 0xec01684db003e 0x80c65b403b802e) (w 0x5c01d8853103a 0x97c1404017805a 0x113a016c09303de 0xfe40a7846f019e)))))))) (q (q (q (q (q (q (w 0x1441b582ef0276 0x262c0168263014a 0x2040d186a30726 0x7c04d803f050a) (w 0x50c17f402d802e 0x62c14d86290346 0x50c096403b8b0e 0x62c01d87d7102e)) (q (w 0x5c016829b0c52 0x12c44ec801f0136 0x5c01680a3002e 0xe8406a8c3a805b) (w 0x6ec129403b807e 0xb40f782730d46 0x97c4da4051802e 0x18a435c81430086))) (q (q (w 0x62c00f809b0536 0x276404084db0406 0x3182021c01700a2 0x18a40c581a30286) (w 0x5c04080510536 0x2040218cb90086 0x3ec12f88b68087 0x5c0d1858d019e)) (q (w 0x175c68a821480fb 0xa1402880f9027e 0xa6c314807d0346 0x89a03ec01f002e) (w 0x121443f8685084e 0x50c5c5818b0312 0x28c03e87d68147 0x18a44dd836b139a)))) (q (q (q (w 0x26c14d81ed04c6 0x10c01684db003e 0x1f600b81a300a2 0x33c20c82e3029d) (w 0x273405182130fce 0xa6c314826306d6 0x28e0d181ed1376 0x214c49d81430179)) (q (w 0x18a426d803f0fae 0x28c028807d0536 0xb4021805100fa 0x7c04d84db002e) (w 0x1c0411f8cfa802f 0xfc0ca80b0805b 0x1f72021c01704e6 0xa6c3148561072e))) (q (q (w 0x1f60d8817c80a3 0x10c00f82e10169 0x1bca051c01700ca 0x12ba058c35305c2) (w 0x2cc14d86291196 0x47a059cb5d0b1a 0x18a41cb832900c2 0x75c09f40b58536)) (q (w 0x77c04d812f05c2 0x9ba023c0b5008e 0x18c0238061025e 0x10c14d86150166) (w 0x7c04d801700ca 0xc1708cfe808f 0x2d40f685d305fa 0x7c04d8043008e))))) (q (q (q (q (w 0x80c0ff801700ca 0x18c0588cb68007 0x185402380670006 0x5c03280430536) (w 0x21fc06985be8007 0x21e43ee877b10fa 0x1b3c35283290146 0x10c1c98a7b06fe)) (q (w 0x80c001801700ca 0x255a001cb5d01fe 0x10640ed40478146 0x262c17087d50fce) (w 0x80c02340a38726 0x194021800300ce 0x6e43794003802e 0xa6c30a818b05c2))) (q (q (w 0x1c0c04c8c6e808f 0x185400180470fba 0x10c00f803f0536 0x2e2001c01700ca) (w 0x6ac067815300da 0xe5c3ee87e10316 0x185401f85870346 0x1c5a023c29b0c52)) (q (w 0x7dc39e85d702b2 0xe5c0d140998fae 0x2145ae8a0f0132 0x10c001829b0c52) (w 0x21600f801700ca 0x21403380510345 0x5c03280430006 0x125a028c01f0136)))) (q (q (q (w 0x216021829b0c52 0x33c051858d0fa1 0x276417080850fae 0x10c001804700a2) (w 0x7c04d801700ca 0x2c403e87dc8007 0x27a023c03f00ce 0x14607c813f0bae)) (q (w 0x1d3c68a8d710c81 0x24f4137815b0bae 0x11c028821905c2 0xa6c30a800300c6) (w 0x194021801f007e 0x5bc5fa4003802e 0x10e1398ab4802f 0x11e00184b101ee))) (q (q (w 0x12c4499405180f2 0x9cc028804707c6 0x4dc09a853c808f 0x5bc20280a480a3) (w 0x1fc07f812301fa 0x31cc0678153029e 0x58400684db0946 0x9a417f81430312)) (q (w 0x5a4082829b0c52 0x7c04d80810006 0x159c08281f3008e 0x18e0018169008e) (w 0x18c001811702d1 0x454245814e80cf 0x9741d3843880f3 0x339c2408bab0a76)))))) (q (q (q (w 0x24cc0f689bb03fe 0x84410e805118e6 0x14604d829b0c52 0x33ec03ec20105c9) (w 0x144101870105da 0xb9c040800d00f2 0x216c024885c80a3 0x128c04d806700a2)) (q (w 0x5a400684db008e 0x36031801f0006 0x47a024cca91225 0x43c00b4051850e) (w 0x54c0a7858d00fe 0x31cc067803b03e6 0x17c12e80e4802f 0x159c0828051002e))) (q (q (w 0xa6c314804705ce 0x26c006800302d2 0x3fc1e74017803e 0x33c06c814f0722) (w 0x121434280fb0077 0x50c11681610312 0x18a44dd8017022e 0x128c04d829b03da)) (w 0x3426d801f008e 0xc2b8800302d2 0x1b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,623997044287575776218242826295),(1,126458871103543),(4,12081004679),(6,129207650172983),(7,12081004683),(9,76171182131349387880898606),(12,123158322954272),(13,126456319893536),(14,442414),(15,123157785010208),(16,32704912900307891022273440050757570435558071001134),(17,119309226369078),(18,2072763),(19,128657893703713),(21,12766061198457352970266),(22,47153494062834280156217377),(24,71031734548752005321048110),(25,123707273224246),(26,12214255649),(27,14697979950),(28,123709756555417),(29,8214660641984275699304566156877830),(30,614074480144488857355791319095),(31,183),(32,5111761502371956347429806130348185),(33,123159127916590),(34,4888640139939273654265647676973111),(35,123157785010222),(36,6862877926437021630522),(37,12175328513094859710491),(39,5111781310923889784506926216200247),(41,1058448726903808046),(42,12618117929805699014681),(44,5030631863957386559216116357873719),(45,8671005656369452859438),(46,1491030),(47,626472621322836697547952513079),(48,8892366573707149008951),(50,15705309290),(52,581901340000773302080673103918),(53,41875712501564687424706403770204741687),(58,623997044287598296967239122999),(59,2810231493342570991444918528903525069681516591),(61,123707272880182),(62,16174489735),(64,129207314800826),(65,9731956782),(67,1080977172480835601),(68,4612231017210325721143),(69,8486434621845811585070),(70,9597673518),(71,623994626251469106223670313015),(72,113809051148334),(73,13892706350),(74,7600707155339020124207),(75,1053956124741550126),(77,704545),(78,102815948431406),(80,4612231017210392829981),(83,127006143307822),(84,69521499453782276891598919),(85,9150639026582431850648),(86,41875712459469586383053874963440918575),(87,623997044103108335481147310135),(92,166029410222094),(93,11437445244293988343833),(95,126034796605192810220724249),(96,14698430651),(97,1013430327245815961),(98,343045836792535509779543301855964293816375),(99,41875712501564687424706417514637639735),(101,11142315349115366924305),(102,927821796849270862),(104,15772237997),(106,11543978123),(110,614090803705735663965938597943),(111,70730646945145091423535298),(115,166029410254862),(116,116561924391106),(118,139103321997465),(119,896306371617738378730550288463),(120,61481906586361469032362132299064205367),(121,13893189678),(122,113262785069169),(125,63225878470678),(128,1053968771743170767),(130,1139543212647989363),(133,747785304563758726295350272028),(134,1008892088639684641),(136,132506855874666),(140,623992812456807693926334660640),(141,626472622134709650260116324407),(143,9150422813661230219319),(149,986399381619105906),(152,166029410197518),(153,13873068562591209365558),(156,94018043199622),(158,6641602571442917744673),(159,6862891436133170233377),(160,5030631862445970836595770831593519),(161,1396179110363324454),(162,5030631863956906858290256009420847),(163,139100771524753),(164,8264825971336050040848),(165,71284395073505132211378290059744043040),(166,58491143595847221928563082456961048608),(174,156340309888108392553231597370299521329079145266122808975207817230),(177,4442367699072356643938626420826154),(178,75264524637605816503320631),(180,1892466),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,72846414743959526220185655),(185,14905419600110310195234),(186,873793445264703622),(187,14161666199),(190,8486430115494854254634),(191,9150666050926827208762),(195,12550750323),(198,1032518163724700995380894203982),(199,53332488683552),(200,1597611),(201,66194370739048437453832234),(203,931005871798895170287752110158),(204,127005002620974),(205,47832447205401),(206,9335174026811965825210),(207,13020651674),(208,5111749121460221720129640634458214),(209,2039922),(211,569518312129322200471960215577),(212,9298172442926432616593),(214,8080367511959618904096),(217,30226355489577172568580110),(218,517967839459205205),(219,129205166882862),(222,7158178967747667476526),(223,129205167022126),(224,1058472368484212782),(225,68727597850712),(226,1085496716705767610),(227,1053936882281431087),(228,63145348291008882482235112238170464272),(229,1139547060267360408),(230,981886983818379406),(232,1414190210337841178),(233,139103322202307),(234,72542707171183069483810863),(236,8892384612299746959554),(238,70729761325728686972256298),(240,837763546653089847),(241,284381367033567794547415419706246119018983727880134715),(242,9187564045425270448322),(243,113809588019246),(244,1925315),(245,8121122904),(246,420),(247,1417262),(248,47834259308566),(250,8633913987296629211182),(252,113813011087406),(253,8486322022506594091054),(254,16174424110),(258,13893156910),(261,5111761502371513539995945250668682),(267,104576695600647841765367834),(268,58827831894054),(269,1135043460572610649),(270,9298276037809067155484),(271,102816485367922),(272,13893132334),(273,16980074542),(274,102816350888050),(276,819754100241612915),(277,1035948321087299686),(278,7505115550092362003010017387044919),(279,62265066808017147323080719),(280,563012083009683516),(281,76170591758937147069628448),(283,517946396431998991),(284,1013429226861772953),(285,17377065107396725235215872413134773559489896203139951542550534),(286,5132063720527578348419021759004727),(287,10268762158),(288,6936868843000473018281953585455155),(289,71032730812578761746235438),(290,113809789468718),(291,69518990408356776191950870),(292,424),(293,481935743771099215),(294,1499250),(295,986382336437338246),(296,15101190289),(298,8892389113699881304250),(299,123709890879630),(300,139104932864194),(301,873797843311255598),(307,111829881547431942942285874),(309,10335903790),(310,114859537981668596111482906),(312,10335952942),(313,1974318),(314,8043618171438351753274),(315,6369256027706776000641441565368346),(321,11438066756439218020407),(325,13892796462),(327,12214255662),(328,129205166882955),(329,311),(330,1612415116274950179),(331,1035951069798907993),(332,428),(333,432),(334,2028456387322359838346022978994186),(338,84672664100910),(339,1805998431794724936),(340,856730980377663431798316097722),(341,1035941725963894830),(342,9298217485518433796142),(343,1117024659184943151),(344,927826195835387951),(345,123708078530713),(346,12081004715),(347,932325396476641326),(348,129208120270962),(349,12550496302),(350,71032878246906565814698030),(352,1532061),(355,10067435566),(356,121510599188622),(357,1474731),(358,113812943519879),(359,7158178972145177116786),(360,15705333875),(361,113263121064070),(362,4464630028179209642009),(363,22655951787956463681577036125510092828815263588407),(364,1058470170803527726),(365,134705409581170),(367,463918595677175822),(368,481941788937347119),(371,12483649583),(372,1085496168158027970),(373,69520872489714884996612142),(374,14698094739),(379,1080987069696909457),(382,59487983443237430619217153726664335407),(384,136904298946754),(389,1396163716931960857),(392,8634062630277010899082),(393,1053962173263995018),(394,517946396431958042),(396,5132063720527541454930874339901495),(399,7707625169460437423101979533148232),(401,8338874180054748971122),(403,66194370657973198062354454),(407,343045836792535509779321882380284623011895),(411,1504245711217672206),(412,16644882547),(429,1824019978203594769),(431,1747451637511389201),(436,563003285842837578),(441,914293953456300074),(442,12470512453668838203410),(443,120410819158130),(444,28723617905),(446,120410684416114),(447,413),(455,206724829847640),(456,1823976541990764550),(457,416),(459,11437499298484901568559),(461,71032915311551844401627330),(466,1695883),(468,517964540790104090),(469,128657558978707),(472,206716307144808),(473,113259899002904),(475,1540279456911474710),(476,1540279456911376406),(477,7708172374925484602595248007774234),(496,309519165997517732022256468002),(497,128657893621806),(498,9335169526511544615137),(499,4243215057748501389391),(500,309521583996843522005055995938),(508,1558296054712647754),(509,15436898419),(510,1558296054712582170),(511,33853944816845430664527916),(517,30225322453892447301099559),(523,74962034905763281720852637),(526,4612167953621134778447),(529,747785305006705784942442004527),(534,14020088512500382474269),(538,8121024600),(539,563003285641101341),(540,72543149938081230081458264),(542,563016481593196636),(545,139102919409821),(548,32342566095827116572925966),(551,517963990832963606),(556,129207314800838),(558,3813563557017258452111071658619229807319375882),(560,7140032177226189398194071995605024),(565,9150598490885102395450),(566,846818694760563553773871104055),(571,9297996749208476647482),(575,9298276008119501520954),(578,194620672491619),(588,203424281813093),(600,1187886),(610,896306371543924372040243961903),(614,15100256345),(615,1058470171944525939),(622,1032479775976032704315389599826),(624,940939013525403961419945697309),(655,977381185167450166),(656,1135039612953886941),(660,136354878374003),(676,56628540203022),(680,18943527406226800704871739053606010920),(689,517946946456313882),(695,14020088505352482938909),(701,463901001343385614),(704,7158178958401281769586),(708,8634062628074497925234),(710,13892763793),(721,481917599077490714),(726,14020088509751939129436),(733,102816485163122),(734,102816485294194),(735,481918149437284378),(738,14698537099),(744,465523393786755840861655188370248951742470),(745,3449191),(747,13892788359),(749,3547451),(751,4612167953620597448730),(762,1711498158918041660),(771,9150593986729276547159),(778,3547439),(788,3547447),(790,13892763783),(793,4612095886679368613917),(800,1035908187906162790),(804,3187019),(823,3514715),(828,47153715432770366409023521),(830,1053922586415644778),(833,15705358563),(841,1135030815786868892),(844,136354542977176),(847,3481963),(849,2040035),(852,1035907086716551247),(856,8634112177563386011744),(857,1053969871657287846),(868,32040223946947669726396443),(870,856730678146176996341057290266),(874,128654941454442),(882,136355549880545),(896,702645114417979425),(904,103367400792108542871592982),(905,113261778665550),(933,106390084357094681826557981),(941,1080990364070625359),(958,100065894138002),(965,126458535731405),(966,138550546104444),(975,1135030266030686301),(978,12765561280206010277917),(981,13892771975),(1100,9298276029566891032728),(1101,10537255051),(1104,3449209),(1121,1117015865373171770),(1135,1035911485299933273),(1138,12765664862997775466522),(1140,1657391190910009385),(1141,119310837670022),(1142,549957784193497929607120731413282958934050),(1144,16980386011),(1147,15101141145),(1148,16711950489),(1153,3514721),(1155,3514703),(1157,623994324019996184319509495980),(1159,1134987379708313724),(1160,1008886590141939808),(1161,837749804301860922),(1162,837755852756664378),(1182,8486322008206566809616),(1193,819735405792378934),(1198,70730646931628240864886918),(1210,10336018579),(1211,12550611091),(1212,120409073827982),(1213,102814740168732),(1214,102814740168794),(1221,3416411),(1245,3449203),(1250,1695939),(1256,129207784136843),(1273,2028466290842674116885172300431366),(1281,14698127495),(1283,12987070831177165439005),(1285,7651115062),(1287,14698127502),(1289,13651153631026661179442),(1295,76170591763467142023053466),(1307,14698029195),(1321,827016490278240978391219650574),(1322,1139543211977072834),(1331,13355827335),(1338,139102986543307),(1341,3416427),(1344,1843413),(1346,13355960682153647882282),(1351,10335953035),(1353,136354543018136),(1368,108202698242195238399959087),(1370,131956429406352),(1386,8670992152169519997106),(1404,12618036865563303231567),(1409,3514711),(1410,8633913996085943459883),(1411,12766160267753147719706),(1423,13892698247),(1433,8855473096552094556231),(1452,136354475475033),(1454,13892796561),(1456,1135039612953878729),(1461,846820506821127387566534443087),(1470,102814606041212),(1475,131953476337776),(1491,995415378242396298),(1493,15235186860),(1515,120409073991837),(1517,120406792102030),(1530,8670987648019868237962),(1537,6369300612288459218998474782474287),(1544,873796744135131270),(1545,927825092632322126),(1551,1695879),(1570,102266662387770),(1574,13892796551),(1580,1053965468308422745),(1585,1117024662808625169),(1590,1008891537675518010),(1601,8634058125027780444298),(1612,8265123232005697019962),(1616,15101288605),(1619,107212048482320),(1620,10268844167),(1624,12765664863547799822362),(1630,108203325476538537428508710),(1635,1035941171577012241),(1658,67707889381477186628796509),(1660,123157383315552),(1663,126455918198886),(1679,10537279627),(1686,16980385949),(1687,14020538874662478503996),(1693,119858848432218),(1703,1134990677303369817),(1709,7600761203479598972961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x283c50180571225 0x28dc02440178886 0x5e1768017027e 0xbd448a862d0fa1) (w 0x3fc1d488e51932 0x1f5422780cf029e 0x5c23b40498136 0x1f5c3f2811f0092)) (q (w 0x18a44c583971186 0x34032829b0726 0xc0b4801f008e 0x342b88002801b) (w 0x365ac84388007 0x5e240822d0571 0xc3d980350031 0x664788003807e))) (q (q (w 0xc18381e90735 0xef40e18884803f 0x221c400847d0602 0xc04061811e808f) (w 0x11c1cb87cf08fa 0x5a404b829b0c52 0xc2e28019003e 0x7a402c401f8036)) (q (w 0x126001819d020a 0xc00d857101b9 0xdbc1db4051938a 0x1214342803b0722) (w 0x62423f822d035e 0x1b409880b901ce 0x1741de82c900af 0x15c423e827308f6)))) (q (q (q (w 0x18544dd804900a2 0xa6414d81ed1606 0xc01f84db02d2 0x12600f801b0946) (w 0x7c07682590155 0x2002028c0030092 0x14411087cf072e 0x1240b4829b0c52)) (q (w 0x9d426e40518036 0x1f941b582b30a9a 0xe4c2b8805d023e 0x1f9c001801b007e) (w 0x1f5402487df00a2 0x23a40b94063803e 0x8c41ad8555051a 0x1cf413a842d0b5a))) (q (q (w 0x1f643b180030566 0x18c0b440678a06 0x7d414540638036 0x60407883970126) (w 0x26ec2b8814300ba 0xfc14d81ed0c52 0x14400d8049003e 0x7e00d806302d2)) (q (w 0x24c04b889b0399 0xef425e84348093 0x14623d85211806 0x8f200fc9c5003d) (w 0x6740f48a5501ba 0x10415740638006 0x1a40318251011e 0xc05780030102))))) (q (q (q (q (w 0xef402b404180c6 0x9cc23e847b04ae 0xa6458184db00b2 0x7b44dd829b0c2a) (w 0x7c04d808100c6 0xc02081690946 0x1064e280410ae2 0x221402bc2d50e55)) (q (w 0xef40b4803d072e 0x295423e80490632 0x18a4478825901da 0x26c00180410536) (w 0x4027403d803e 0x5a202cc00303b2 0x5a2031c00308d6 0x18c0338069823e))) (q (q (w 0x1bcc3ef87e50fc2 0xdfc36786a50fce 0x10401e805904a2 0xe5c02340638006) (w 0x18a42e28169012e 0xf402c80030536 0x78c02440478082 0xdfc36780f1072e)) (q (w 0x176c31482990cde 0x1040f689bb0536 0xf400f809b0006 0x1640b48063008e) (w 0x14200fc041007a 0xba4139847d082e 0xc14d85db003e 0x1642b88041007a)))) (q (q (q (w 0x1ff200fc041007a 0x7e4170839702d2 0xa7c15087cf1002 0x10414d8629003e) (w 0xc076817e803f 0x1060768002807b 0x1c0c3a781570e51 0x7c258804105ae)) (q (w 0x6c19c88f11a5a 0x1b40d940478006 0x73442f87290093 0x7c01e804105ae) (w 0xce44788d2d0136 0xf602380030036 0x10643c822b0d51 0x19542b7842f054d))) (q (q (w 0xafc264837507c2 0x83c10484350712 0x2dac0cd81eb00aa 0x1d3c02088df0e52) (w 0x21f443f881d10f2 0xcbc650877b10be 0xfc1fa8339018a 0x6c04d8003003e)) (q (w 0x2c0c1bf86cf007a 0x4c0bf40418532 0x11e00d809b05fa 0xc00981450341) (w 0x4e00f803d0082 0x242c24080210eb5 0xa6458181ef0962 0x7c0cb80031526)))))) (q (q (q (q (q (w 0x7b42e9837f0d7e 0x82a010c01b0136 0x1d3c0be8d1f03fe 0xb1420589f30c66) (w 0xc2c1b68367057e 0x1ca45b5819b00aa 0x21f443f884311be 0x84173807710be)) (q (w 0x4c5498197052a 0x18a42e98041008e 0xa6c0f686bf1606 0x7c01f837f0532) (w 0x6c04d800309b6 0x176c0ae4013807a 0xa6c03986cf0cde 0x2074381837f0532))) (q (q (w 0x80c3ee885f10fe 0xf94063827300d6 0x7c00d809b0026 0x23b439840138006) (w 0x73c06b803b0e4a 0xc5407d81890306 0x8440a181310ac6 0x47c02e823701fe)) (q (w 0xfc01c82730562 0x80c25184db003e 0x26ec14d86290c2a 0xc0b480dd03da) (w 0x80462240218026 0x5c12a403b84ba 0xfc02e803b002f 0x4140f689bb003e)))) (q (q (q (w 0x4c001816901ba 0xf6418f403b8042 0x11ec23f841307a6 0x1f9c3f287170a9a) (w 0x1b3c29284db0fb2 0x5a406e810506fe 0xee01d80130006 0x8401d801700b9)) (q (w 0x5a408281ed1376 0x7c01f801301ba 0x96403a40138006 0x4c2b8800302ca) (w 0xc08d801383d2 0x1ca402481cc802f 0x1f7443b80610396 0xef41c7804504e6))) (q (q (w 0x7c00b88f108fa 0xc009837f0d7e 0xaa200bc01b0136 0x5c4027401b83a6) (w 0x5e00b80030026 0x9cc65383551009 0x20043fe82e10962 0x5c00587cf0fd6)) (q (w 0x47a00bc013003e 0x5c0b4800301da 0xb4c47b805e8043 0x66437286b31a5a) (w 0x4c0018017003e 0x1cac16a805c8077 0x221423e80ed077a 0x7840c0803b072e))))) (q (q (q (q (w 0xfc14d86290286 0x6401080030026 0x15a00cc01702d2 0x841cb88850222) (w 0x5a423e805d077a 0xa6c314801904e6 0x5c001803f0026 0x604139803a8033)) (q (w 0x74c0b48143072e 0x640c887cf1002 0xc009829b0c52 0x13340e14019802e) (w 0xee0b48021887a 0x1f8400185030fca 0x5c00c87df0fce 0x23ac23e403d8026))) (q (q (w 0x1060cc86e50976 0xe1c1d880bf07d1 0x87439580a10042 0x1afc1c980391942) (w 0x284c440816106fe 0x15340f689bb0422 0x1041cb8885110e 0x18a416881430302)) (q (w 0x22442240218536 0xe5c44288870042 0x7840a181810082 0xa6c314801f05a2) (w 0xc00980170032 0x5a400b4021807a 0xd2414e40218042 0x40c0a8806d066e)))) (q (q (q (w 0x10742ef80ff020e 0x1f5439e805d05ea 0x241c01f80390566 0x1f443ec87630532) (w 0x80c37980690006 0x8400f87e70fbe 0xf600b80130032 0xd9c178834f07fd)) (q (w 0x1e942b7826d07fa 0x221c3a887050212 0x18a41414041908a 0x32c13940458536) (w 0x104c02e80410392 0xacc23d818d0406 0x1b3c1c9801f0072 0x185414c866f06fe))) (q (q (w 0x149401f829b0bb6 0x4c00c80030042 0x845b08699007a 0x6400b80030026) (w 0x2014281803a8043 0x5a201dc811101a 0x1f3c400803b008a 0x4c00b80190042)) (q (w 0xc12c80178006 0x5c2b880008033 0x592000c0190006 0x5c00180010ae2) (w 0x19bc00f801a8003 0xc00980010532 0x6e07a88048033 0x6c426281630fe5))))))) (q (q (q (q (q (q (w 0x64408801b0962 0x44151800b100a 0x1fac3e782a1002a 0xe4c53d8801003e) (w 0x9ca00cc0130002 0x642b887fd05c2 0x5c00087cf1002 0x147c23e40018026)) (q (w 0x5e01f807a8027 0xdfc35f80ed0265 0x401f87c50f66 0xe409940198006) (w 0xc1bf86bf0f66 0x6e01f80010f8a 0x1ee408484250775 0x1b3c00e82e70036))) (q (q (w 0xa241bc837f0cde 0x1ebc3e280190f96 0x400180330e76 0x1ec001401b807e) (w 0x3a200ec03f0002 0x2040e286931502 0xfc00080330f66 0x104c2fa401f8006)) (q (w 0xb7c177847b09f6 0x1b3c00f87b500e6 0xf943e5828906fe 0x741478a0b05ce) (w 0x1ebc00d82030de2 0x1f0400180330e76 0x34ba00dc03f0002 0x1f1400c87cb0512)))) (q (q (q (w 0xc019873b0f5e 0x6c1bf86cf0f86 0x154200cc001007e 0x2be42d185bf03a2) (w 0x8640c2810903ba 0x1743dc83bd160a 0x1ebc478847d04e6 0xc019873b0f7a)) (q (w 0x176c14c8b030f86 0x401f87b50536 0xe410182b0803f 0x138413b87b901fe) (w 0x76400f87cb04e6 0x19bc2ed80170032 0xdfc14c829b0d9e 0x1ecc3d7801b0f86))) (q (q (w 0x1f0400180330e76 0x68a00bc03f0002 0x5a200bc017003a 0x5c00180330026) (w 0x16a000c001007e 0x1ca2001c093163e 0x4e38e87210e22 0x200bc2650001)) (q (w 0x2440b74019804a 0xc1c175812b05b2 0x93400081bf0116 0x418382d907f6) (w 0x765eb80008037 0x200fc27d0001 0x6fc0004021843e 0xce1678000804b))))) (q (q (q (q (w 0x201dc1290001 0x44c000403d824a 0x11609080008083 0x2023c2790001) (w 0x9fc000404984f6 0x14604e8000809f 0x202bc2250001 0x25f4000405992ee)) (q (w 0x18656a800080bf 0x2031c9790001 0x5c6364067833e 0x1a61218000802f) (w 0x2035c97b0001 0x160400040758582 0x1e60db800080ef 0x203dc0c10001))) (q (q (w 0xa44000407f96fa 0x21619180008103 0x2018c0310001 0x16f400040898b76) (w 0x22e0458000811f 0x204bc2ad0001 0x6f4000405380a6 0x2760a380008133)) (q (w 0x204fc2bb0001 0x61c00040a1814e 0x29611180008147 0x212000c2bd0001) (w 0x29e04c803306fa 0x22602880890569 0x1f243e5874b0e75 0x2be4e880688157)))) (q (q (q (w 0xfec057826b00d1 0x24c01882048163 0x299c4ae4031865a 0x2ce049808b040a) (w 0x14a401d8089003d 0x5d400e813c8113 0x23412d824f1222 0x2e9c2d5401d8756)) (q (w 0xb6c5d5851701a2 0x23404b80470042 0x11400180af02de 0x14a401281c100f2) (w 0x29d418940038112 0x24c64180f301be 0x86c01580f28043 0xa640c7866f0c0e))) (q (q (w 0x10407f805d0f3e 0x257401782450042 0xc04582050126 0x9600183e30112) (w 0x532015c0e10131 0xdfc33b805d04e6 0xf8c0448025014a 0x9c402140038006)) (q (w 0x14c02d40258516 0x14c00040438166 0x17c2ef80cc8003 0x11401e80ff00d6) (w 0x8fc0fe800c80b7 0xa6433786cd00b6 0x9c020879f01fe 0x20c0a980430002)))))) (q (q (q (q (q (w 0x10401e8045005a 0xc0528089004a 0x24c02181528003 0x5c1358910804b) (w 0x1543918059047e 0x205c14c82c31606 0x4429885b004a 0x1740448003006a)) (q (w 0x2a1414b4001807e 0x924193869f18b2 0x6945ed808500ba 0x17140fd82b71822) (w 0xbbc067801b0d06 0x9140bb8093067e 0xec12281e70076 0x9e01d80788007))) (q (q (w 0xec00f83ab0131 0x304a016c003004e 0x1740f883270152 0xc440318365019e) (w 0xb4002808d054a 0xe01d8003004e 0x902002c01b07c5 0x6940c9831106ca)) (q (w 0xec00f86b1013e 0x205c16188550f76 0xa64581885300ba 0x1401380010346) (w 0xbc4ae40038006 0x22c1228079040a 0xf240d340058126 0x4c015804e805b)))) (q (q (q (w 0x27c0a780cf1822 0x1401682991606 0x40d1805d0006 0x4e01680128057) (w 0xa940aa80cf0346 0xa640158b03011a 0xc02e8001000a 0x8601e80208057)) (q (w 0x210c422837301e5 0xaac0d2805d0752 0xc4010879f0346 0x10407f80030002) (w 0x32c2017c02b007a 0x10407f805f19ea 0x4a021c045007a 0x15616380cf01c6))) (q (q (w 0xa6433780431606 0x174001802b005e 0x82015c0010346 0x86002808b0062) (w 0x174010879f0751 0x10407f802b107a 0x40d18003000a 0xb740da823a800b)) (q (w 0x19bc06d80d701b2 0x1ac40f8824b120e 0xdac1f388550532 0x1dd442787bb0162) (w 0x214c40b82c3107a 0xac00281a30043 0x42be805d0006 0x544013801c8007))))) (q (q (q (q (w 0xec01b828b04e2 0x98400940038006 0x174010814f019e 0x9414c8b030afa) (w 0x1402a8042800b 0x8414c8b030cde 0x68c012805d0afa 0x42b980010006)) (q (w 0xe16680e88003 0x1621983770819 0x29c3c580910005 0x171400d801f0d06) (w 0xad2001c001000a 0x3aa002c05104be 0x16240a78151011a 0x1e400180010072))) (q (q (w 0x94001c03b0a52 0x23402981528027 0x1e4034804502de 0x6e00980030382) (w 0xcc02c8099009d 0x1d4349808d0d32 0x4052809f02a2 0x33200ec0030a52)) (q (w 0x8fc02f867d160e 0x11401e80ff0002 0x8405288988043 0xc00082990cde) (w 0x7402080130036 0xec01880ae8003 0x40e086a300f2 0x4002801e8007)))) (q (q (q (w 0x1c4c077878c800b 0x34ec67f86d5170e 0x92434f81a303de 0x29412f8273004a) (w 0x600080030076 0x12001c3a900bd 0x1eea000c03f0002 0x5a400040058156)) (q (w 0x7a000c0010142 0xa404a401382d6 0x71a00dc151029e 0x12400f822902f2) (w 0x4e0408012803b 0x8602e8b590159 0x962e28c110091 0xfe2003c0070039))) (q (q (w 0x112432040278d92 0xa60668953045e 0x5b4015c16b008d 0xbe0338045007a) (w 0xc6654807d1569 0xea441e802d0e41 0x1e7c01880210ae2 0x104017801900ba)) (q (w 0x403380ff0076 0x12d41fd4021807e 0xc1c50f84cf08b2 0x52c3dd402d8032) (w 0xbe3cf82990232 0x32c4324804b06d1 0xd64390835f06d6 0x19bc6a783c9077e)))))))) (q (q (q (q (q (q (w 0x7b44dd84990532 0xf341e180268063 0x20f4391836b1962 0x26ec0a484990062) (w 0xa640f6802f0cde 0x1e7c26d805d065a 0x64009802d12ea 0x1d40108b5d007e)) (q (w 0x2009c021189a 0xe9401f8013003a 0x152438a401d8042 0x1740c783c9052e) (w 0x940a74027807e 0x15c45ac40258042 0x11b2017c18f005b 0x1e7c01787bb005a))) (q (q (w 0xa64581801900ea 0x9400e8975007e 0x214c133883c805b 0x30440aa806d004e) (w 0x1d4024879f040e 0x25d401083a50032 0x7b44dd8025003a 0x174009800100ca)) (q (w 0xe94003802d007e 0x8401f80010026 0xfc001805c800f 0xec020879f01fe) (w 0x281a001c019000e 0x21343a387210792 0xdfc1d48677107a 0x1043cf80030bae)))) (q (q (q (w 0x17400380ff0076 0xe01f80210032 0xea43a3815b0df9 0x19e400b40078136) (w 0x4e0228041007a 0x1c0ac8ca90e41 0xea402f883d0e8e 0x3fc01d80410f3e)) (q (w 0xc04d801900ce 0x1e0b5804e8007 0xf40b7816b17e9 0x19f402d890e802f) (w 0x2fd200ec045007a 0xec01e81ff056a 0x15c41fd825f00ce 0x1c8410b87328043))) (q (q (w 0xef401181a70216 0x19bc01f847d00ba 0x8e14d86150532 0x3fc00085710042) (w 0x6403380410076 0x7fc00440218006 0x15c4011402584be 0x9402080ff0002)) (q (w 0xec00c8021003a 0x2262010c00300ce 0x10401d80030032 0x5a010c02100ce) (w 0xb2c05140178076 0x752010c02104ba 0x19c0008045007a 0x10401081a9183e))))) (q (q (q (q (w 0x8e03380030076 0x8c2b881e50201 0x84033803b0006 0x6434986990032) (w 0x19c020803b0006 0xfc1d4805c8047 0x17c035890f084a 0x8401180ed0bae)) (q (w 0x19c07f803d008a 0x860d180038006 0x2ea011c00302d1 0x1ec44c40258526) (w 0x1c8c0128852804f 0xfc0d6805c804b 0x8c01282330076 0x8400c805d16b2))) (q (q (w 0xb603a803f0002 0x8400c8075004d 0x10da016c02d004f 0x6402e87cb0792) (w 0xb439d87150f76 0xb6013803f00ea 0x15c05b80610109 0xbe01d877d029e)) (q (w 0x4a006c79f0019 0x342c68b5d0f56 0x26c00081410e02 0xb401780750032) (w 0x840118003007e 0x1c04012400d8406 0xd404d8001001a 0x8c01f802d00ea)))) (q (q (q (w 0x23c004400d804e 0xe945ae81c70026 0x1d4086800d0002 0x91a006c02d0006) (w 0x356c1d980d702b2 0x68c5ac8025001a 0xd404d800103fe 0x1d40868023007e)) (q (w 0x36013802d0006 0x32a400e8a8f00ed 0x1a009c00d0006 0xc00b8a8f0066) (w 0x1e00680591952 0x24f437c8cbd0e05 0xbdc00640258e0e 0x16c03b4027956a))) (q (q (w 0x1c06a807f00ca 0x9c10080031952 0x6940474007801a 0x205c67c80730af6) (w 0x1423086ff10a6 0x1d400c82991206 0x5a401f805d0002 0x80400380210006)) (q (w 0x9740064005804e 0x8409e8cf88043 0x9c1008007000a 0xcc015400580ea) (w 0x175c02c8007874a 0x160068003000a 0xad45d58bf50025 0x2740d481ff001e)))))) (q (q (q (q (w 0x1d4006800504ba 0x94385401380f6 0x40f685d300ba 0x1400988f9007e) (w 0x331a010c023001a 0x401180210a92 0x134261845c804b 0x294c558857b0772)) (q (w 0x9443c8b331042 0xa6458189070262 0x22841de838f0ba6 0x11f411c831703da) (w 0xa6c30a807b0846 0xfc02e802118c6 0x1400988f90046 0x1742012c001001a))) (q (q (w 0x54c40e876b019e 0x1b4039807100de 0xe3c14c8b0300ba 0xc5c0f688a1077a) (w 0x8c211847d0472 0xfc14d861500f6 0x34002801311f2 0x21a002c0210002)) (q (w 0xfc0108005004a 0xa400b867c800b 0x80400780090036 0x974000800502d2) (w 0xc009805d00b2 0x1a000c03f001a 0x3402c80010bae 0xe00580018006)))) (q (w 0x2002c29f0001 0x5400040078022 0x2e15080008013 0x1c00180090271) (w 0x60f48000800f 0x400c801d003d 0x2c19d8003000e 0xa)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h94 h95 h96 h107 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4094,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 (R u88 Z1223 88) 96),Z2307,Z3493⟩,⟨⟨Z333,Z4158,Z333,Z333⟩,Z1506,Z2488,Z3765⟩,⟨Z624,Z1880,Z2753,Z3911⟩,⟨Z917,(R Z2114 u107 107),(R (R Z3093 u28 28) u59 59),Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1273,Z2337,Z3574⟩,⟨(R u1 Z414 1),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨(R u79 Z656 79),(R u98 Z1936 98),Z2804,Z3930⟩,⟨(R u18 Z986 18),(R u98 Z2163 98),Z3220,Z4027⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4126,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1355,Z2364,Z3639⟩,⟨Z472,Z1754,Z2654,Z3859⟩,⟨(R (R Z718 u80 80) u94 94),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u123 Z2942 123),Z3948⟩,⟨Z1065,Z2226,(R u63 Z3272 63),Z4044⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,(R u96 (R u92 Z1439 92) 96),(R u63 Z2388 63),Z3722⟩,⟨(R u79 Z539 79),(R u40 (R u34 Z1812 34) 40),Z2710,Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2030 40),Z2997,Z3984⟩,⟨Z1140,Z2265,Z3353,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1236,(R (R Z2323 u111 111) u125 125),Z3500⟩,⟨⟨(R u79 Z341 79),Z4162,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1510,Z2513,Z3784⟩,⟨Z628,Z1893,Z2767,Z3915⟩,⟨Z934,(R u34 Z2125 34),(R u123 Z3105 123),Z4012⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4114 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1285,Z2343,Z3579⟩,⟨(R u1 Z423 1),(R u98 Z1730 98),(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R u79 Z660 79),(R u98 Z1950 98),(R (R Z2881 u24 24) u55 55),Z3934⟩,⟨Z1026,Z2175,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1366 u28 28) u59 59),Z2369,Z3661⟩,⟨Z497,Z1769,Z2665,Z3864⟩,⟨(R u79 Z761 79),(R u40 Z2015 40),(R Z2963 u125 125),Z3952⟩,⟨Z1074,Z2230,Z3323,Z4048⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4146,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1453,(R u63 Z2399 63),Z3735⟩,⟨(R u79 Z555 79),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),Z2067,Z3013,Z3992⟩,⟨(R (R Z1153 u24 24) u55 55),Z2269,Z3415,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4102,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1248,(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨⟨Z345,Z4166,Z345,Z345⟩,(R u63 Z1568 63),Z2539,Z3791⟩,⟨(R u79 Z646 79),Z1901,Z2782,Z3921⟩,⟨Z940,(R u98 Z2145 98),Z3177,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4118 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),Z2354,Z3594⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),(R u123 Z2622 123),Z3833⟩,⟨Z671,(R u40 Z1962 40),Z2922,Z3938⟩,⟨Z1038,Z2183,(R u63 Z3236 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u123 (R u92 Z1377 92) 123),Z2375,Z3684⟩,⟨Z515,Z1791,Z2678,Z3874⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 Z2019 40),Z2969,Z3956⟩,⟨(R u18 Z1083 18),Z2235,Z3328,Z4053⟩⟩,⟨⟨⟨Z306,Z4150,Z306,Z306⟩,(R Z1471 u61 61),(R u40 Z2450 40),Z3741⟩,⟨(R Z588 u28 28),Z1854,Z2736,Z3901⟩,⟨(R u18 Z894 18),Z2083,(R u127 (R u123 Z3049 123) 127),(R Z3996 u107 107)⟩,⟨(R u88 Z1161 88),(R Z2273 u107 107),Z3432,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,Z1260,Z2332,Z3559⟩,⟨(R u40 Z362 40),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z651,(R u40 (R u34 Z1906 34) 40),Z2793,Z3926⟩,⟨Z962,(R u98 Z2157 98),(R Z3198 u61 61),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4122 u107 107),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1323 82),Z2359,Z3620⟩,⟨(R u65 Z449 65),(R u98 Z1742 98),(R u123 Z2640 123),Z3847⟩,⟨Z694,Z1997,(R (R Z2935 u59 59) u61 61),Z3943⟩,⟨Z1053,(R Z2195 u59 59),(R u63 Z3266 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 (R u92 Z1426 92) 96),Z2379,Z3716⟩,⟨Z528,(R u40 (R u34 Z1800 34) 40),(R Z2699 u84 84),Z3879⟩,⟨Z790,(R u40 Z2026 40),Z2990,Z3960⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2243,Z3337,Z4057⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4154,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3760⟩,⟨(R u92 Z601 92),Z1868,(R Z2749 u119 119),Z3906⟩,⟨(R u82 Z910 82),Z2097,(R u127 (R u123 Z3062 123) 127),Z4004⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z2297 u61 61),Z3471,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4095,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 (R u88 Z1228 88) 96),Z2309,Z3495⟩,⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1507,Z2499,Z3771⟩,⟨Z625,Z1881,Z2755,Z3912⟩,⟨Z922,(R Z2116 u107 107),(R (R Z3094 u28 28) u59 59),Z4009⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1274,Z2338,Z3575⟩,⟨(R u1 Z417 1),(R u98 (R u65 Z1694 65) 98),Z2594,Z3823⟩,⟨(R u79 Z657 79),(R u98 Z1937 98),Z2805,Z3931⟩,⟨(R (R Z995 u24 24) u28 28),Z2166,(R (R Z3224 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,Z1358,Z2365,Z3641⟩,⟨(R Z484 u2 2),Z1763,Z2655,Z3860⟩,⟨(R (R Z720 u80 80) u94 94),(R (R Z2010 u111 111) u119 119),Z2947,Z3949⟩,⟨Z1069,Z2227,Z3317,Z4045⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,(R u92 (R Z1444 u84 84) 92),(R u63 Z2390 63),Z3724⟩,⟨(R u79 Z543 79),(R u34 Z1815 34),Z2719,Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2031 40),Z2998,Z3985⟩,⟨Z1141,Z2266,Z3384,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1239,(R Z2324 u111 111),Z3515⟩,⟨⟨Z342,Z4163,Z342,Z342⟩,Z1519,Z2525,Z3786⟩,⟨Z637,Z1894,Z2768,Z3916⟩,⟨Z935,(R u34 Z2126 34),(R u123 (R u92 Z3107 92) 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4115 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2345,Z3589⟩,⟨(R u1 Z424 1),(R u98 Z1731 98),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨Z663,(R Z1955 u104 104),(R u88 Z2898 88),Z3935⟩,⟨Z1027,Z2177,(R (R Z3228 u94 94) u125 125),Z4032⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1367 u59 59),Z2370,Z3665⟩,⟨(R Z509 u66 66),Z1778,Z2666,Z3866⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 Z2016 40),Z2965,Z3953⟩,⟨Z1075,Z2231,Z3324,Z4049⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4147,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1455,Z2435,Z3737⟩,⟨(R Z562 u107 107),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),Z2076,Z3015,Z3993⟩,⟨(R (R Z1154 u24 24) u55 55),(R Z2270 u107 107),Z3417,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4103 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1251,Z2329,Z3540⟩,⟨⟨(R u79 Z346 79),Z4167,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u63 Z1571 63),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R u79 Z647 79),Z1903,Z2783,Z3922⟩,⟨Z941,(R u98 Z2148 98),Z3190,Z4020⟩⟩,⟨⟨⟨Z146,(R Z4119 u107 107),Z146,Z146⟩,(R Z1311 u28 28),Z2356,Z3595⟩,⟨(R u65 Z443 65),(R u98 Z1737 98),(R u123 Z2628 123),Z3835⟩,⟨Z674,(R u40 Z1965 40),Z2932,Z3939⟩,⟨Z1039,Z2185,(R u63 Z3246 63),Z4037⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u123 Z1387 123),Z2376,Z3686⟩,⟨Z520,(R Z1794 u107 107),Z2679,Z3875⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u40 Z2020 40),Z2977,Z3957⟩,⟨(R u18 Z1094 18),Z2239,Z3331,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z310,Z4151,Z310,Z310⟩,(R Z1473 u61 61),(R u40 Z2453 40),Z3745⟩,⟨(R Z589 u28 28),Z1860,Z2745,Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,(R u127 (R u123 Z3051 123) 127),Z3998⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2274 u107 107),Z3437,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4107,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1262,Z2333,Z3560⟩,⟨(R u88 Z382 88),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨Z652,(R u34 Z1911 34),Z2794,Z3927⟩,⟨(R Z964 u84 84),(R u98 Z2158 98),(R Z3199 u61 61),Z4024⟩⟩,⟨⟨⟨Z174,(R Z4123 u107 107),Z174,Z174⟩,(R u92 (R u82 Z1328 82) 92),Z2361,Z3632⟩,⟨(R u65 Z450 65),(R u98 (R Z1745 u66 66) 98),(R Z2643 u119 119),Z3848⟩,⟨Z695,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨Z1058,(R Z2196 u59 59),(R u63 Z3267 63),Z4041⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 (R u92 Z1427 92) 96),Z2380,Z3718⟩,⟨Z532,(R u34 Z1803 34),Z2700,Z3880⟩,⟨Z792,(R u40 Z2027 40),Z2991,Z3981⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2249,Z3339,Z4058⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4155,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3762⟩,⟨(R u92 Z607 92),Z1872,(R (R Z2750 u119 119) u125 125),(R Z3907 u107 107)⟩,⟨(R u82 Z912 82),Z2100,(R u123 (R Z3068 u107 107) 123),Z4005⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z2299 u61 61),Z3488,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R Z1231 u84 84) 88),Z2311,Z3496⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1508,Z2511,Z3773⟩,⟨Z626,Z1886,Z2761,Z3913⟩,⟨Z924,(R u34 Z2119 34),(R (R Z3096 u28 28) u59 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1280,Z2339,Z3577⟩,⟨(R u1 Z420 1),(R u98 (R u65 Z1695 65) 98),Z2598,Z3826⟩,⟨(R u79 Z658 79),(R u98 Z1948 98),Z2859,Z3932⟩,⟨Z1023,Z2171,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1363 u28 28) u59 59),Z2367,Z3642⟩,⟨Z486,Z1764,Z2656,Z3861⟩,⟨(R (R Z721 u80 80) u94 94),(R u40 Z2013 40),(R u123 Z2952 123),(R Z3950 u107 107)⟩,⟨Z1070,Z2228,Z3318,Z4046⟩⟩,⟨⟨⟨Z287,Z4144,Z287,Z287⟩,Z1447,(R u63 Z2394 63),Z3725⟩,⟨(R u79 Z544 79),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3004,Z3986⟩,⟨(R (R Z1151 u24 24) u55 55),Z2267,Z3412,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1242,(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨⟨(R u79 Z343 79),Z4164,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1520,Z2537,Z3787⟩,⟨Z638,Z1898,Z2776,Z3917⟩,⟨Z936,(R u34 Z2131 34),Z3111,Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4116 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1293 18),Z2348,Z3591⟩,⟨(R u1 Z426 1),(R u98 Z1732 98),(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨Z664,Z1958,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3936⟩,⟨Z1032,Z2179,(R (R Z3229 u94 94) u128 128),Z4033⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u92 Z1370 92),Z2371,Z3670⟩,⟨(R Z510 u66 66),Z1779,Z2670,Z3868⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u40 Z2017 40),Z2966,Z3954⟩,⟨Z1076,Z2232,Z3325,Z4051⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R Z1469 u61 61),(R u40 Z2446 40),Z3738⟩,⟨Z565,(R Z1850 u104 104),Z2732,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2077,Z3017,Z3994⟩,⟨(R Z1155 u55 55),(R Z2271 u107 107),Z3418,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1254,Z2330,Z3543⟩,⟨Z349,Z1659,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u79 Z648 79),Z1904,Z2787,Z3923⟩,⟨Z960,(R u98 Z2152 98),Z3194,Z4021⟩⟩,⟨⟨⟨Z158,(R Z4120 u107 107),Z158,Z158⟩,(R u92 (R u82 Z1316 82) 92),Z2357,Z3596⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R u123 Z2634 123),Z3837⟩,⟨Z675,Z1969,(R (R Z2933 u59 59) u61 61),Z3941⟩,⟨Z1043,(R Z2191 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4038⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 (R u92 Z1421 92) 96),Z2377,Z3703⟩,⟨Z521,(R Z1796 u107 107),Z2690,Z3876⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 Z2021 40),Z2978,Z3958⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2240,Z3333,Z4055⟩⟩,⟨⟨⟨Z316,Z4152,Z316,Z316⟩,Z1490,Z2458,Z3756⟩,⟨(R Z590 u28 28),Z1866,(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨(R u82 Z902 82),Z2089,(R u127 (R u123 Z3055 123) 127),Z3999⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2276,Z3439,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4108,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1267,Z2335,Z3564⟩,⟨(R (R Z401 u80 80) u104 104),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨Z653,(R u40 (R u34 Z1916 34) 40),Z2799,Z3928⟩,⟨(R Z967 u84 84),(R u98 Z2160 98),(R Z3200 u61 61),Z4025⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,(R u92 (R u82 Z1329 82) 92),Z2362,Z3635⟩,⟨Z460,Z1746,Z2647,Z3854⟩,⟨Z704,(R (R Z2006 u104 104) u111 111),(R u123 Z2940 123),Z3945⟩,⟨Z1063,Z2223,(R u63 Z3269 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 (R u92 Z1432 92) 96),Z2381,Z3719⟩,⟨(R Z533 u15 15),(R u40 (R u34 Z1810 34) 40),Z2706,Z3881⟩,⟨Z795,(R u40 Z2028 40),Z2992,Z3982⟩,⟨(R u82 Z1121 82),Z2261,Z3341,Z4059⟩⟩,⟨⟨⟨Z330,Z4156,Z330,Z330⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3763⟩,⟨(R Z613 u80 80),Z1874,(R Z2751 u125 125),Z3908⟩,⟨(R u82 Z914 82),Z2109,Z3071,Z4006⟩,⟨(R u88 Z1218 88),(R Z2300 u61 61),Z3489,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1235,Z2320,Z3498⟩,⟨⟨(R u79 Z340 79),Z4161,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1509,Z2512,Z3774⟩,⟨Z627,Z1892,Z2762,Z3914⟩,⟨Z926,(R u34 Z2122 34),(R u123 (R u92 Z3101 92) 123),Z4011⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4113,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1282,Z2341,Z3578⟩,⟨(R u1 Z421 1),(R u34 (R Z1729 u2 2) 34),Z2604,Z3827⟩,⟨(R u79 Z659 79),(R u98 Z1949 98),(R u40 Z2871 40),Z3933⟩,⟨Z1025,Z2174,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1364 u28 28) u59 59),Z2368,Z3649⟩,⟨Z491,Z1766,Z2664,Z3863⟩,⟨(R (R Z723 u80 80) u94 94),(R u40 Z2014 40),(R u123 Z2953 123),Z3951⟩,⟨Z1072,Z2229,Z3319,Z4047⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1452,(R u63 Z2396 63),Z3733⟩,⟨(R u79 Z550 79),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),Z2065,Z3010,Z3991⟩,⟨(R (R Z1152 u24 24) u55 55),Z2268,Z3413,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4101,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1247,(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨⟨(R u79 Z344 79),Z4165,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u63 Z1566 63),Z2538,Z3789⟩,⟨(R u79 Z645 79),Z1900,Z2781,Z3918⟩,⟨Z937,(R u34 Z2134 34),(R u92 Z3113 92),Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4117 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),Z2349,Z3593⟩,⟨(R u65 Z434 65),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨Z669,(R u40 Z1959 40),Z2912,Z3937⟩,⟨Z1037,Z2181,(R u63 Z3235 63),Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u123 (R u92 Z1371 92) 123),Z2374,Z3683⟩,⟨Z512,Z1782,Z2673,Z3873⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 Z2018 40),Z2968,Z3955⟩,⟨(R u18 Z1081 18),Z2233,Z3327,Z4052⟩⟩,⟨⟨⟨Z303,Z4149,Z303,Z303⟩,(R Z1470 u61 61),Z2448,Z3739⟩,⟨Z574,Z1852,Z2733,Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),Z2080,(R u127 (R u123 Z3045 123) 127),(R Z3995 u107 107)⟩,⟨(R u88 Z1158 88),(R Z2272 u107 107),Z3422,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4105,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1259,Z2331,Z3553⟩,⟨Z353,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨Z650,Z1905,Z2788,Z3924⟩,⟨Z961,(R u98 Z2154 98),Z3196,Z4022⟩⟩,⟨⟨⟨Z159,(R Z4121 u107 107),Z159,Z159⟩,(R u82 Z1322 82),Z2358,Z3613⟩,⟨(R u65 Z447 65),(R u98 Z1740 98),(R u123 Z2635 123),Z3840⟩,⟨Z687,(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z3942⟩,⟨Z1051,(R Z2193 u59 59),(R u63 Z3265 63),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u92 Z1423 92),Z2378,Z3704⟩,⟨Z522,Z1799,(R Z2697 u84 84),Z3877⟩,⟨Z788,(R u40 Z2025 40),Z2989,Z3959⟩,⟨(R u82 Z1109 82),Z2242,Z3335,Z4056⟩⟩,⟨⟨⟨Z319,Z4153,Z319,Z319⟩,(R (R Z1494 u94 94) u95 95),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3758⟩,⟨(R u92 Z594 92),Z1867,(R (R Z2748 u119 119) u125 125),Z3905⟩,⟨(R u82 Z903 82),Z2096,(R u127 (R u123 Z3057 123) 127),Z4000⟩,⟨(R u88 Z1212 88),Z2294,Z3456,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4109,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1268,Z2336,Z3572⟩,⟨Z406,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z654,(R u40 (R u34 Z1917 34) 40),Z2802,(R Z3929 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z2161 98),(R Z3201 u61 61),Z4026⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4125,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1341,Z2363,Z3637⟩,⟨Z471,Z1751,Z2652,Z3858⟩,⟨Z706,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u123 Z2941 123),Z3947⟩,⟨Z1064,Z2224,(R u63 Z3270 63),Z4043⟩⟩,⟨⟨⟨Z249,Z4141,Z249,Z249⟩,(R u96 (R u92 Z1433 92) 96),(R u63 Z2385 63),Z3721⟩,⟨(R Z534 u15 15),(R u40 (R u34 Z1811 34) 40),Z2707,Z3882⟩,⟨(R (R Z801 u15 15) u32 32),(R u40 Z2029 40),Z2995,Z3983⟩,⟨Z1129,Z2262,Z3352,Z4060⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4157,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1499 u95 95) u125 125),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3764⟩,⟨Z618,Z1875,(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R Z2112 u107 107),(R Z3092 u59 59),Z4007⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z2302 u61 61),Z3491,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

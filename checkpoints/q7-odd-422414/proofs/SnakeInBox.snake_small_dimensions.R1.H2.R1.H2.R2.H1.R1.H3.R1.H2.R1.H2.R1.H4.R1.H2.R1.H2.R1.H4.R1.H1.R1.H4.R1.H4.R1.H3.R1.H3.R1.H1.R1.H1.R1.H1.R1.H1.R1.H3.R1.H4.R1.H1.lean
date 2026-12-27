import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 548871) (lf 96768768688294) (lf 64876689539094) (lf 3162371)) (node (lf 96216999387271) (lf 12953510069) (lf 123710025113761) (lf 95667980976156)) (node (lf 50031738724379) (lf 576496490592469024) (lf 138004481728683) (lf 131953610063926)) (node (lf 1400995) (lf 14027432077) (lf 1117027413064843444) (lf 16643981402))) (node (node (lf 4764852231) (lf 106114751733905) (lf 136904298930389) (lf 3318163)) (node (lf 7674638256168252850312) (lf 864791196094234776) (lf 8929260084949279064226) (lf 11678277678)) (node (lf 121508719730829) (lf 1646787) (lf 7584211023) (lf 136351925076026)) (node (lf 96218610196615) (lf 62127843434573) (lf 16712114409) (lf 16242221170))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 549489738181591066) (lf 13087408144)) (node (lf 86321931657363) (lf 138001260109995) (lf 127008828350631) (lf 16107462768)) (node (lf 2214830105) (lf 109964519030918) (lf 132506990739664) (lf 737347)) (node (lf 15637749927) (lf 132506252353681) (lf 16846315707) (lf 136355683172466))) (node (node (lf 13624500363) (lf 12148170901) (lf 123160135106716) (lf 102264782405656)) (node (lf 188423) (lf 105565801365684) (lf 132506789159081) (lf 128654538260526)) (node (lf 106113677893785) (lf 1663051) (lf 1126034063570518194) (lf 737358)) (node (lf 1053937981793255562) (lf 14832836821) (lf 974959) (lf 1053937981793255562)))) (node (node (node (lf 1204359) (lf 1450033) (lf 5973385241) (lf 3350935)) (node (lf 95667109314694) (lf 12953510041) (lf 1013431976714764496) (lf 13087506460)) (node (lf 102814874558611) (lf 12953460897) (lf 1126029114627145898) (lf 105565599039546)) (node (lf 1384611) (lf 61028331806795) (lf 8121147447) (lf 126458870415456))) (node (node (lf 10134560903) (lf 864788446912512144) (lf 123709622395033) (lf 3244397)) (node (lf 1812127763) (lf 1531963) (lf 958565) (lf 12483584058)) (node (lf 8117414157133615939724) (lf 1745097) (lf 7449960495) (lf 12885639232)) (node (lf 127004935774343) (lf 44535523123217) (lf 2056315) (lf 128658296356966))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 53332555817037) (lf 15369109520)) (node (lf 117108525703317) (lf 1126003273486450842) (lf 127558852591782) (lf 1335420)) (node (lf 2214797329) (lf 5973286983) (lf 1085497268139327664) (lf 1876163)) (node (lf 1908905) (lf 6107603027) (lf 4722929499901061333084) (lf 1908905))) (node (node (lf 112160656171146) (lf 2007221) (lf 1843297) (lf 10201284632)) (node (lf 83573018345606) (lf 4362592311) (lf 9150666052578913616040) (lf 11677958190)) (node (lf 123708011454621) (lf 50033081278475) (lf 2007157) (lf 15704342606)) (node (lf 1433647) (lf 14832803989) (lf 2056415) (lf 1433647)))) (node (node (node (lf 1335435) (lf 62126769446953) (lf 8120901705) (lf 3277107)) (node (lf 114908697059465) (lf 16711606425) (lf 1013430876934635680) (lf 15369207836)) (node (lf 102265051635850) (lf 614467) (lf 68727060930605) (lf 12482986042)) (node (lf 1876149) (lf 61028197556239) (lf 974951) (lf 136354475212896))) (node (node (lf 11208351879) (lf 63225610018867) (lf 1117012018828214424) (lf 83572547584016)) (node (lf 10403094675) (lf 4501284810151336230938) (lf 2007269) (lf 1335374)) (node (lf 2214813711) (lf 1876181) (lf 1974385) (lf 126456722931776)) (node (lf 127005875298439) (lf 62128917192777) (lf 8389615675) (lf 15436054630))) (node (node (lf 9597722763) (lf 6863008549520194945170) (lf 51133398294557) (lf 133050571571216)) (node (lf 1677910035) (lf 35738222026781) (lf 108807751488355205353373736) (lf 11677491246)) (node (lf 6509830161) (lf 15638012103) (lf 4501537042520552914994) (lf 15705071722)) (node (lf 58827831894059) (lf 133055135768770) (lf 4612235521360850026556) (lf 58827831894059))) (node (node (lf 5301739535) (lf 531458844581576726) (lf 576514084792041504) (lf 126454038577176)) (node (lf 1253401) (lf 516155) (lf 4501501009324950700106) (lf 13087719478)) (node (lf 123708011454609) (lf 1679437) (lf 68727597867093) (lf 1015886)) (node (lf 4058562945784431853606) (lf 5973270551) (lf 8658067553) (lf 4058562945784431853606)))) (node (node (node (lf 873787397950750854) (lf 132503030849705) (lf 53332287332377) (lf 3227973)) (node (lf 114910844690577) (lf 12953395353) (lf 106994141352965631956762658) (lf 133051376877596)) (node (lf 121506840682651) (lf 1663171) (lf 130307833233612) (lf 126456320278586)) (node (lf 30239724199943) (lf 495439944778039310) (lf 4722911483303528562776) (lf 15705350250))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 50033349713947) (lf 100065222246416)) (node (lf 12013756563) (lf 103916399648923) (lf 4353927053985891008550) (lf 15435874339)) (node (lf 34087008157710) (lf 6912860231) (lf 132507057856721) (lf 136352327729216)) (node (lf 7046766631) (lf 132505178579089) (lf 8255266907) (lf 15704490090))) (node (node (lf 11476787339) (lf 4094074931) (lf 68725987057741) (lf 10200834072)) (node (lf 3691192343) (lf 106115557187765) (lf 136904835915977) (lf 123156980039726)) (node (lf 53328528744465) (lf 15638143177) (lf 134706483585203) (lf 16643981379)) (node (lf 129204361715851) (lf 6241820693) (lf 1056831) (lf 129204361715851))) (node (node (lf 3154239495) (lf 12282388631) (lf 123710025212113) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 1581121) (lf 138004616012003) (lf 12214640694)) (node (lf 352291) (lf 14832738507) (lf 134706483601589) (lf 15435874394)) (node (lf 97318524510375) (lf 64877092290630) (lf 8658034753) (lf 97318524510375))))) (node (node (node (node (lf 548883) (lf 96768768688270) (lf 1777753) (lf 3187075)) (node (lf 79174434898054) (lf 12282405017) (lf 123709890961617) (lf 100066027552796)) (node (lf 6107127827) (lf 12953559217) (lf 1126029664987136202) (lf 133053121708086)) (node (lf 1466531) (lf 15906611405) (lf 8121147507) (lf 1015898))) (node (node (lf 2617434119) (lf 132504104607913) (lf 123709622493337) (lf 3309923)) (node (lf 7674638256168252833928) (lf 1116998272919437480) (lf 8929278099347788546210) (lf 12214255651)) (node (lf 6936696433977169445004) (lf 1679555) (lf 7584210991) (lf 12483264570)) (node (lf 127005338443943) (lf 44535523155985) (lf 16712114393) (lf 16644874360))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 549489187821797402) (lf 9664315408)) (node (lf 99516339626131) (lf 138001260044443) (lf 127558852821190) (lf 16241680498)) (node (lf 2214830097) (lf 126457193447558) (lf 132506990739632) (lf 1597530)) (node (lf 1450153) (lf 1008921229187940496) (lf 16846250171) (lf 16241361010))) (node (node (lf 86321394720907) (lf 16443154611) (lf 123160135041180) (lf 105563317338136)) (node (lf 450583) (lf 103916332548252) (lf 136904835670185) (lf 131953073193006)) (node (lf 123705863938201) (lf 50033081294923) (lf 1126034063570387122) (lf 15033172046)) (node (lf 1053944578863022218) (lf 16443449557) (lf 974911) (lf 1053944578863022218)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 6510288969) (lf 3178789)) (node (lf 1187857) (lf 16711688375) (lf 1013431976714764448) (lf 10469621788)) (node (lf 102814874558603) (lf 106115489988768) (lf 1941613) (lf 12482797626)) (node (lf 1482915) (lf 44535523139599) (lf 7986896999) (lf 128657893703776))) (node (node (lf 11208302727) (lf 1080969475564880040) (lf 136904298930329) (lf 3285391)) (node (lf 5570224147) (lf 33539064487963) (lf 1876195) (lf 12885426211)) (node (lf 8117414155484147122316) (lf 1876169) (lf 7449927759) (lf 123158187999296)) (node (lf 100617059360903) (lf 62128917192783) (lf 8389615731) (lf 131956831289446))) (node (node (lf 1812062219) (lf 133603213631667) (lf 68725987057755) (lf 126453501706256)) (node (lf 117110136348821) (lf 1126003273486385306) (lf 127008761233574) (lf 100067235512366)) (node (lf 4362346521) (lf 5436416009) (lf 1990771) (lf 15435874371)) (node (lf 15637749897) (lf 7718264915) (lf 4722929499901061333052) (lf 15637749897))) (node (node (lf 1171471) (lf 16443220149) (lf 53332555800609) (lf 123155503644696)) (node (lf 100065759912082) (lf 4362592303) (lf 1925227) (lf 102266795671606)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 68727597867123) (lf 16107044942)) (node (lf 26941189349391) (lf 16443416725) (lf 2048222) (lf 26941189349391)))) (node (node (node (lf 1597579) (lf 62126769446929) (lf 5973286937) (lf 3309875)) (node (lf 114909770817679) (lf 12953493657) (lf 1859683) (lf 126454307012636)) (node (lf 102264984453258) (lf 680003) (lf 110016382146554406048989228) (lf 123157785346106)) (node (lf 125356406538402) (lf 61028197523471) (lf 7986798647) (lf 15033401440))) (node (node (lf 13355835527) (lf 63225878470707) (lf 51133398278219) (lf 85771570872336)) (node (lf 10403111059) (lf 4501284810151336165402) (lf 1892455) (lf 737315)) (node (lf 4228079639) (lf 1026937276964864194) (lf 62129856946257) (lf 128655746220096)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 8255332459) (lf 131957099724906))) (node (node (lf 10403029131) (lf 8929061901273753084066) (lf 68725718605901) (lf 136349106503696)) (node (lf 1677910023) (lf 68723839311931) (lf 136905372803303) (lf 13087653934)) (node (lf 6510092321) (lf 14564335817) (lf 4501537041969656250418) (lf 16107044931)) (node (lf 58827026554891) (lf 116562394103954) (lf 1056891) (lf 58827026554891))) (node (node (lf 43433863553039) (lf 531458844581478422) (lf 576514084523606048) (lf 128653061865496)) (node (lf 396334361072549908) (lf 4228309039) (lf 4501501009324950700074) (lf 12214452278)) (node (lf 864779649611399312) (lf 7315497035) (lf 68727597867061) (lf 15033172058)) (node (lf 4058562945784431853582) (lf 7986683927) (lf 8658067521) (lf 4058562945784431853582)))) (node (node (node (lf 1105927) (lf 106114751783057) (lf 66526963769417) (lf 3293509)) (node (lf 6493974569610265067656) (lf 16711688361) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 103914386186381) (lf 1728707) (lf 131957302001868) (lf 128655343566906)) (node (lf 56628540203047) (lf 495439394686681102) (lf 576527280676700264) (lf 16107044965))) (node (node (lf 7305658333200028598407) (lf 92487031319405306755432466) (lf 67626072629275) (lf 102264245534736)) (node (lf 14161240211) (lf 103916399583387) (lf 128108608643271) (lf 15436374118)) (node (lf 34087008124942) (lf 5302181895) (lf 132507057856689) (lf 12885917760)) (node (lf 11879653543) (lf 132506252353737) (lf 8255266875) (lf 133057014022256))) (node (node (lf 13624270987) (lf 7852171315) (lf 68725987057693) (lf 10939990040)) (node (lf 3691175955) (lf 106115557187741) (lf 136904835915945) (lf 11677769774)) (node (lf 53330676293657) (lf 14564270217) (lf 138005018599603) (lf 16644595832)) (node (lf 129205167022219) (lf 14564368595) (lf 1007735) (lf 129205167022219))) (node (node (lf 5301723143) (lf 12282290327) (lf 123710025212065) (lf 10201563160)) (node (lf 1269787) (lf 576496490592567344) (lf 130307900334251) (lf 15369420854)) (node (lf 417827) (lf 15906480331) (lf 136905641074869) (lf 15704342618)) (node (lf 97318524510351) (lf 48384015122454) (lf 8657969249) (lf 97318524510351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 6510288981) (lf 3293443)) (node (lf 95667176464522) (lf 16711606453) (lf 123709890896033) (lf 102265050841116)) (node (lf 6107127819) (lf 12953559201) (lf 1126029664987136170) (lf 136351656640566)) (node (lf 1859747) (lf 15906480269) (lf 8121147495) (lf 15033213024))) (node (node (lf 4764917767) (lf 132503030800529) (lf 136903762026649) (lf 3342691)) (node (lf 1204243) (lf 1116992775226982552) (lf 827491) (lf 12215148598)) (node (lf 8117288054694580748428) (lf 1745091) (lf 7449960551) (lf 13087801408)) (node (lf 100616656707719) (lf 53331750412361) (lf 16712016089) (lf 1015909))) (node (node (lf 110512261177481) (lf 133603213615283) (lf 1810525) (lf 9664413712)) (node (lf 117110136283283) (lf 846779546229620890) (lf 127558852821158) (lf 16644333688)) (node (lf 4362346525) (lf 1646665) (lf 132506990543024) (lf 15033172035)) (node (lf 15637815465) (lf 1080978823225868432) (lf 138004951548090) (lf 16644014200))) (node (node (lf 112710479126669) (lf 1548469) (lf 121510263619740) (lf 13087473688)) (node (lf 100615582834835) (lf 105565801316508) (lf 8855486620552901755048) (lf 133052584837166)) (node (lf 106113677893777) (lf 58829979623499) (lf 1099011914909499570) (lf 1876046)) (node (lf 8633913991695749628042) (lf 14564368533) (lf 909375) (lf 8633913991695749628042)))) (node (node (node (lf 1597575) (lf 62126769446959) (lf 8120967257) (lf 3326245)) (node (lf 97316511015053) (lf 12282306713) (lf 1013431976714698912) (lf 10469720092)) (node (lf 85772310036618) (lf 1597507) (lf 68727060930667) (lf 13087752250)) (node (lf 1482921) (lf 61028331806735) (lf 974963) (lf 131956428636256))) (node (node (lf 13355786375) (lf 1080969475564830864) (lf 136903761928345) (lf 3252619)) (node (lf 3422773267) (lf 33539064422427) (lf 1908965) (lf 12886237248)) (node (lf 8117414157133615890572) (lf 1745101) (lf 7449927727) (lf 12885729344)) (node (lf 127005875364007) (lf 53331750412305) (lf 8389615723) (lf 133056342933606))) (node (node (lf 5033287691) (lf 133602945163411) (lf 53332555816989) (lf 128652524994576)) (node (lf 954862087250813074) (lf 1126002723126591642) (lf 1908841) (lf 102266258800686)) (node (lf 6509830169) (lf 14027399367) (lf 65428794531891) (lf 15436636262)) (node (lf 1400875) (lf 6107586579) (lf 4722929499901061201980) (lf 1400875))) (node (node (lf 1140973575) (lf 1499191) (lf 576514084792107088) (lf 10201374744)) (node (lf 100065759912070) (lf 532543) (lf 61030211084363) (lf 105565330604086)) (node (lf 123705863905425) (lf 129206375243915) (lf 68727329415253) (lf 16241279054)) (node (lf 26941189316623) (lf 9003002018649834406036) (lf 8658067577) (lf 26941189316623)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 8120901657) (lf 3350935)) (node (lf 114908697043081) (lf 16711688373) (lf 63229100089443) (lf 128653330300956)) (node (lf 1286173) (lf 811075) (lf 132507057873101) (lf 12483076154)) (node (lf 1368103) (lf 495439944778072134) (lf 974903) (lf 15435874405))) (node (node (lf 11208417415) (lf 63225610002451) (lf 51133398278171) (lf 10939924496)) (node (lf 12013723795) (lf 4501284809600976371738) (lf 4353927054535982596166) (lf 1335386)) (node (lf 17593931055118) (lf 1630279) (lf 62129856946225) (lf 131954281152576)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 8255332443) (lf 133056611369066))) (node (node (lf 11476770955) (lf 8929043885775664726162) (lf 68725718605853) (lf 9664692240)) (node (lf 3691192343) (lf 68723570860061) (lf 132506789404873) (lf 11677581358)) (node (lf 18143888220177) (lf 15638077641) (lf 138005152948451) (lf 16107724912)) (node (lf 102816082649227) (lf 133055068520594) (lf 1056887) (lf 102816082649227))) (node (node (lf 3154239499) (lf 4353710854812276670486) (lf 4722803382616941264928) (lf 131951596797976)) (node (lf 396334361072549896) (lf 516151) (lf 4501501009324950503466) (lf 12214550582)) (node (lf 1008894837687255184) (lf 6241787981) (lf 136905641320661) (lf 827482)) (node (lf 4058562945784431820814) (lf 5570617367) (lf 8658034801) (lf 4058562945784431820814)))) (node (node (node (lf 1006706695) (lf 132504104607919) (lf 53332287234073) (lf 3342661)) (node (lf 7674566190327676371080) (lf 16711688345) (lf 133606435250403) (lf 10469998620)) (node (lf 121506572230797) (lf 1859779) (lf 7584211051) (lf 131953878499386)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 576527280676700248) (lf 16108003440))) (node (node (lf 84122371432583) (lf 102816619602099) (lf 549489738181656650) (lf 105562780467216)) (node (lf 14161436819) (lf 138001394393259) (lf 128108608643239) (lf 15704809578)) (node (lf 34086605471758) (lf 127007083520135) (lf 132507057660081) (lf 639043)) (node (lf 1384615) (lf 123709085524113) (lf 8255135803) (lf 136355548954736))) (node (node (lf 11476885643) (lf 1482931) (lf 123709890928797) (lf 95667712540696)) (node (lf 188435) (lf 103916399665309) (lf 136905372803273) (lf 15369355310)) (node (lf 53330676293649) (lf 15638012041) (lf 133605898215603) (lf 1015875)) (node (lf 837765199679471754) (lf 14832804051) (lf 1007727) (lf 837765199679471754))) (node (node (lf 5301985295) (lf 100617327796375) (lf 123710025179345) (lf 10469269532)) (node (lf 3959660571) (lf 576496490592567328) (lf 138004616011947) (lf 126456051843126)) (node (lf 811043) (lf 14832771277) (lf 1117027414004498612) (lf 16107044954)) (node (lf 96218744414351) (lf 64877092290582) (lf 8657969217) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 8120901717) (lf 3326211)) (node (lf 95667176464518) (lf 12953510057) (lf 123709622460577) (lf 105563585773596)) (node (lf 6107389979) (lf 106115557105825) (lf 1126029664986939562) (lf 12214829110)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 991351) (lf 15369764960))) (node (node (lf 9597689991) (lf 132504104607889) (lf 136904298930377) (lf 3309929)) (node (lf 1812111379) (lf 1116998272785121432) (lf 893029) (lf 12482723875)) (node (lf 8117414157133615939732) (lf 1679561) (lf 7449960527) (lf 12885540928)) (node (lf 127005875314855) (lf 62127843434569) (lf 136905574121688) (lf 1876092))) (node (node (lf 900812294115631238) (lf 133602810945683) (lf 53332555817045) (lf 123154966773776)) (node (lf 99516339658901) (lf 1126003273486450858) (lf 1044962122311188646) (lf 1015843)) (node (lf 6509830173) (lf 5436416071) (lf 132506722107568) (lf 15033983072)) (node (lf 1384585) (lf 1728595) (lf 68726792364093) (lf 1384585))) (node (node (lf 112159850864778) (lf 1482901) (lf 1835231) (lf 10201186328)) (node (lf 100615582834823) (lf 4362592315) (lf 9150634525732254580904) (lf 136351119769646)) (node (lf 123705863938193) (lf 58829979639883) (lf 1126033512673722546) (lf 15435874382)) (node (lf 7315365933) (lf 16443482325) (lf 576527830432464958) (lf 7315365933)))) (node (node (node (lf 1204363) (lf 62125695688721) (lf 6510288921) (lf 3260711)) (node (lf 114908697059469) (lf 16711606441) (lf 1013431976446263456) (lf 123155772080156)) (node (lf 102265051635858) (lf 581699) (lf 68727060930637) (lf 12482887738)) (node (lf 1876137) (lf 43435743043599) (lf 7986896951) (lf 133055940280416))) (node (node (lf 10134610055) (lf 1466419) (lf 1008925627771322520) (lf 3187075)) (node (lf 5570256915) (lf 4501284810151336230954) (lf 1941733) (lf 1597603)) (node (lf 2214813719) (lf 1876173) (lf 7449731119) (lf 15369502784)) (node (lf 127005338427527) (lf 62127843434513) (lf 8389615707) (lf 136354877866086))) (node (node (lf 2885902347) (lf 133603213598867) (lf 68725718605909) (lf 131951059927056)) (node (lf 1237015) (lf 1548349) (lf 66528037642343) (lf 105564793733166)) (node (lf 4362346513) (lf 14564270279) (lf 4501537042520553046098) (lf 15704342595)) (node (lf 58827026571307) (lf 133604958691475) (lf 4722929499900524331068) (lf 58827026571307))) (node (node (lf 3154255887) (lf 531458844581576742) (lf 576514084792107040) (lf 15369175064)) (node (lf 100065692762246) (lf 4228341815) (lf 59930564976683) (lf 12214362166)) (node (lf 123708011454617) (lf 112163810721930) (lf 68727329415221) (lf 16643981390)) (node (lf 61026049777679) (lf 5973368855) (lf 8658067569) (lf 61026049777679)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 66526963769429) (lf 3178821)) (node (lf 114910844559501) (lf 16711590041) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 103914654638235) (lf 1630403) (lf 131957302051044) (lf 15369453626)) (node (lf 30239724216359) (lf 495439944778072078) (lf 2039929) (lf 15436914790))) (node (node (lf 13355901063) (lf 63225878437907) (lf 51133398212635) (lf 95667175669776)) (node (lf 14161207443) (lf 103916399648939) (lf 4353927054535982366758) (lf 15033720928)) (node (lf 34087008157718) (lf 5302198343) (lf 62129722499121) (lf 133053792796736)) (node (lf 8486322021408760414342) (lf 123709085556881) (lf 8255332411) (lf 136355146301546))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 68725987057749) (lf 85772107743256)) (node (lf 204823) (lf 68723839311901) (lf 132506789404841) (lf 11677679662)) (node (lf 35736342700049) (lf 14027399305) (lf 134706483716275) (lf 16241942642)) (node (lf 129205167055019) (lf 1744981) (lf 1056879) (lf 129205167055019))) (node (node (lf 5301723147) (lf 12282388647) (lf 123710025212121) (lf 133051108442136)) (node (lf 119307280490633) (lf 516143) (lf 4501501008774590709802) (lf 123157516910646)) (node (lf 319523) (lf 14027432139) (lf 136905641320629) (lf 1876058)) (node (lf 4058562945234340462606) (lf 7986634775) (lf 8658034785) (lf 4058562945234340462606)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 66526963769369) (lf 3342667)) (node (lf 7674638256168252850316) (lf 16711491737) (lf 8634112179769926238370) (lf 11677319203)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 7584211047) (lf 133053390143546)) (node (lf 100617059377319) (lf 53331750412365) (lf 576527280676601944) (lf 16241279077))) (node (node (lf 92918464454791) (lf 100617462112403) (lf 549489738181656602) (lf 9664225296)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 128108608413863) (lf 16107044899)) (node (lf 1318945) (lf 126457260597442) (lf 132506789224625) (lf 1597518)) (node (lf 11342766217) (lf 132505178546321) (lf 16846315755) (lf 16107143280))) (node (node (lf 13624369291) (lf 12685058227) (lf 123709890863261) (lf 100065759117336)) (node (lf 3691175943) (lf 106115557138589) (lf 136905372803241) (lf 126455514972206)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 1126034063570518226) (lf 1597564)) (node (lf 1053944579064422562) (lf 16443416787) (lf 1007679) (lf 1053944579064422562))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 123710025179297) (lf 10940022812)) (node (lf 6107144219) (lf 4722659250934311682080) (lf 130307900137643) (lf 128655075131446)) (node (lf 1368227) (lf 15906513101) (lf 1103514964915290292) (lf 16241279066)) (node (lf 792729753094504590) (lf 64877092192278) (lf 8657838145) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x84e10782130d9d 0x84c31b820d0c79 0xeac29083948427 0x147c29087668f8f) (w 0xc3c18a84b48f93 0x1f361a983328f97 0x1b7a3e7c5850969 0x1b8a3e8c7ab0a46)) (q (w 0x1f463e8851f0a5a 0xc023e9c06f03e5 0x66c25c47d58416 0x1f6608381368faf) (w 0x1c4a3edc0fb0591 0x127426147dd820e 0x133c2c285988fbf 0xbac17486ca8fc3))) (q (q (w 0x1f960a984728fc7 0x1f9e3bc81070e31 0x4ea3f4c5bd0bcd 0x147c2f347eb85da) (w 0xc6418e85028fdb 0x1fc60e084e88fdf 0x11ca3f9c5890b35 0x75c10347f582ba)) (q (w 0x1fe610683008fef 0x1bb23fdc4cd0b31 0x16ec38847fd85ea 0x14943d547ff8b72) (w 0x16443d748018a3a 0x41c09c48038b0e 0x201e2c386e6900b 0x20262c385950e09)))) (q (q (q (w 0x191a405c1d103e5 0x62406c153029e 0xbea407c183049e 0x9a42c0481185a6) (w 0x205601580489027 0x17b440bc4cf0b3d 0x16c28348198b0a 0xb3c3ed481b8406)) (q (w 0x207606a813a8fb7 0x94240fc2f5029a 0xb4c17e482184ba 0x20962f881531047) (w 0xbfa413c1ad0989 0xa4c0c9482985da 0x20b617382fe9057 0x62417c3bb091d))) (q (q (w 0x1c8a418c1090216 0x1e4a419c7110b5e 0x1ad400c48358be6 0x42408586b58e86) (w 0x1d7c00c48378e22 0x1ab400c48398d92 0x1d1c00c46ad8e4a 0x1aa400c46b78d6e)) (q (w 0x182430e46a98e1a 0x20aa304c60d063e 0x3c087460d8532 0x161c3e2410f8222) (w 0x20ae2ca86ec8223 0x1a9637886a50031 0x9fa41dc5950e0d 0x1034382483d835a))))) (q (q (q (q (w 0x161c3c8483f8dee 0x1e9c36481929083 0x210e2d585cc8d93 0x211636482150dd1) (w 0x1c82423c617063d 0x10ac40448498b0e 0x213629087269097 0x15c103484f8e6a)) (q (w 0x214e258856090a3 0x17416348558956 0x75c10048578592 0x216e17986ce90b3) (w 0x21762e181d70a0d 0x217e39c85830e6d 0x218637685890e71 0x1412431c58d0e6d))) (q (q (w 0x12742b34865893a 0x17cc2f6873890cf 0x21ae1e5843e90d3 0x21b62f885ed0f21) (w 0x21be0d184d70991 0x21c636f84d30dc5 0x21ce33d85ef0ce9 0x1ffc38d85bd0ef5)) (q (w 0x21d617886cc8fff 0x6b4264487785ee 0x21ee0d6820690f3 0x21f63d683cb0ef1) (w 0x21fe16982d10d39 0x1cda440c5ab0bcd 0x220e2e087290796 0x221634082d70dd1)))) (q (q (q (w 0x221e34a82d70f71 0x2226367852f0e4d 0x222e17682f70d9d 0x223618b831d0995) (w 0x17a40ea88510595 0x1a84369801890a3 0x1cfc3588018911f 0x1a3c07f87728d63)) (q (w 0x12ac258855e9123 0x6d60bf81b49127 0x15142a1835509cd 0x149428f87b2912b) (w 0x226607e8692912f 0x8f4163489b8e32 0xd642a3489d85b2 0x14a4371489f86a6))) (q (q (w 0x147437048a18f66 0x128a450c8a10a46 0x228e009805f0a0e 0x1e2a452c40d0dcd) (w 0x1dca453c6d90a52 0x22a6347879308aa 0x22ae257837f0a35 0x9ca456c56b0b39)) (q (w 0xb5c17e48af81b2 0x22ce20a859c9163 0x13ca45ac2330561 0xdfc28c48b78a1a) (w 0x63c0e485470a86 0x1bd40cd87789173 0x22f620f859c9177 0x146245fc50d0b91)))))) (q (q (q (q (q (w 0x99416448c1895e 0x18bc30048c384ba 0x61c002860b0c5f 0x166a0e7c1cf03a6) (w 0xb5442141d3899a 0x180c30080048c17 0x180e24a84f28c03 0xbfa462c50d0b9d)) (q (w 0x8bc13848c78412 0x232e16782fc9193 0xc02466c19504e5 0x66c0fb48cf8412) (w 0x61425584a091a3 0x17402f85088943 0x16402d850891a7 0x23560eb820280b7))) (q (q (w 0x80a46bc0d504e1 0x88404d48d98376 0x11d61d9847491b7 0x1dc246ec50b0a81) (w 0x13342cf48df8ad6 0x1b8c105864e91c3 0x239620a859e91c7 0x238e0f4820d11c5)) (q (w 0x6d2473c2d51189 0xb5434348e9837a 0x23b6267859a91d7 0x15042a281c509cd) (w 0x23c6213833291df 0x1722479c56b0a9d 0x15fa47ac5410a16 0x166a47bc5a704d2)))) (q (q (q (w 0x1cc0f948f98ad6 0x23f6119855091f7 0x139247fc25d0541 0x13c2272c5a70392) (w 0x170c28149018926 0x2416474827e9207 0x196e332865b0031 0x185a483c2650615)) (q (w 0x185e18f80050c5e 0xcca0c4c1890031 0x12c447b462f8776 0x92c13f49098b4e) (w 0x123c1be848a9217 0xc9c1968431121b 0x244612582cc921f 0x122a0c3c609030d))) (q (q (w 0x9d2304c48d06a6 0x11542e749138336 0x127e255849e922b 0x245e0c780450665) (w 0x24662f885ff0e75 0x118a48dc34f0681 0x11ca230c461065a 0x6f40c944638766)) (q (w 0x92c164827f04ca 0x247e1f3855e923b 0x169a490c5bd0dad 0x162445e49238392) (w 0x249606b8136917b 0x249e2e0824b0acd 0x24a617882d30561 0x24ae0b883b70919))))) (q (q (q (q (w 0x179a496c5830bcd 0x16f4435492f8be2 0xd8c1b486169263 0xd541a684c89267) (w 0x24de24e855e926b 0x22c249cc0fd1249 0x17e417e48b18be6 0x122c0b383c49277)) (q (w 0x24f619683290912 0x179a28cc3830a31 0x88c2a1493f8bfa 0x147428684f09283) (w 0x134c2a349438b5a 0x251e1788136928b 0x41c2204949820e 0xf341e486169297))) (q (q (w 0x10a42118332929b 0x23c621088f0929f 0x1102317c3b50c5d 0x16e41b3895181fe) (w 0x255628c854092a7 0x64a4abc36709ed 0x9ac16349598346 0x1c409c495b84c6)) (q (w 0xbc407e813692bb 0x25862e085ea92bf 0x258e31881430cad 0x28c04f80270091) (w 0x236646c82068093 0xdac30386150c3d 0x16142f3436b800a 0x259612585608c3f)))) (q (q (q (w 0x146a4b3c5af0dad 0x9dc0d981bb0a8e 0xd341e984c50ace 0x14141a0832906a2) (w 0x64a4b4c49d0b7e 0x9dc2b0496b8af2 0x7042df833312d6 0x25be36983d292db)) (q (w 0x157c2b382630b01 0xca426c896f12e3 0x132c0e081b312da 0x1b4c36e86a10986) (w 0xdb44b4849d0b7e 0x1b4c36e86a10a12 0xdb6007849d0b7e 0x159c0ed857904a1))) (q (q (w 0x1a8424e836d0abe 0xffa4b4c00f0b7e 0x33c1ff496d81b2 0x25ce20a83fe92df) (w 0x1c41cd49758cba 0x9742b149778c6e 0xa8e30682a304d2 0x1b7c06a833912e5)) (q (w 0x1b2c32e858912d2 0x1c41d6839692f3 0x25f6038813a92f7 0xa8e2df80410545) (w 0x1a8415181c7008d 0x51409b42a38dba 0x324367868101fe 0x1b7435080f90c1a))))))) (q (q (q (q (q (q (w 0x1c43f5497f85ea 0x5bc31b86cf1303 0xa8c4bf813f02da 0x119c07780e30846) (w 0x25e43658597001e 0x64a151c6d50dae 0xffa4bcc92304ba 0x19724bfc6cb0b26)) (q (w 0xce44bf842501b2 0x15d42b189790806 0x1b2c2df86dd0d42 0x17b4374497f8dbe) (w 0x261607183fe9307 0x1b544bf82a30dcd 0x112c37442a392d2 0x25fe0a6846f12d3))) (q (q (w 0x24924c3c5f10dd1 0x25e4212865d029a 0x1b7435085750ac6 0x4da4c4c2f50b7e) (w 0x119a4c5c2f501c6 0x16bc374498d88d2 0x16fc0ed8910931f 0x264e26b84c49323)) (q (w 0x64c28d8995834e 0x1a8424e855f0af2 0x265e19685bf0dba 0x1fa24ccc3a508e5) (w 0x11ba3f4c6cd10ee 0xeb4239499b8896 0x267e43b85e6933b 0x14ac36685911242)))) (q (q (q (w 0x265c36f89910daa 0xa1c0c949218546 0x158c163857905ca 0x1fa42df88310496) (w 0x1b4c36e86a10dae 0x1b54295805d0b22 0xa8c49089970dbe 0x23c44c386d88547)) (q (w 0x1b9c2ba856312f2 0x1a8415188319306 0xcb42df86d30dba 0x1b6408389888547) (w 0x25e4369832d11e2 0x1b742df85750ac6 0x203c36686d70d42 0xa8c2df85750ac6))) (q (q (w 0xbd42f349218da6 0x1b5c4c4c5af130f 0x1b7c37486d50a56 0x248649086e70b12) (w 0x159c284880f03b9 0x1a8441849918b7e 0xcb42df86d30dba 0x33c07289749063)) (q (w 0x1b4c00c824d017e 0x24124bac5850d42 0x1b5419c89750166 0x158c2ba83eb0dce) (w 0x20c449086cb049a 0x16fc4c8849d0dbe 0x1a8436982a30032 0x25d629585e69243))))) (q (q (q (q (w 0xdbc49049918dbe 0xa8e19686d30546 0x2492490c97f0dad 0x248432e497f81f6) (w 0x100c47884250db2 0x1a842ba856312f2 0xcb42df86d30dba 0x158c0d2896a9243)) (q (w 0x25ae2df824b1216 0x179a30ec61d063d 0x25bc4b549978b62 0x16143f486dd0d42) (w 0x39c4b587e892df 0x1a844b784150cba 0x1fa636b85850dba 0x274248845d00d1))) (q (q (w 0x1c431b816d007a 0xe541cd839d00d6 0x10541e6865d1266 0xffc20084030822) (w 0x1b5c3f486cb01c6 0x14ac19c898d0db2 0x248437385850daa 0xcb436d869f0da2)) (q (w 0xa8c00d800707ae 0xbd436540698dbe 0x146c0d489928fd3 0xe426241a98326) (w 0x157c2bc81a89243 0x15e619685bf093a 0xa8c2bc883100d1 0x1b8a034c6dd0d42)))) (q (q (q (w 0x16fc2f542a38fc2 0x1f8626787ce8af3 0x15e2418c6e30fa2 0x248c0c9406980d2) (w 0x20c641886de92d7 0xbf24b7c2f511ad 0x11c24c9c2d302b6 0x14e42d349a1873a)) (q (w 0x2696225846c9347 0x38c4d3c2f504e1 0x26ae2d785e69353 0x1a024d6c1db101d) (w 0x124c25a49af88aa 0x94400781dc9363 0x26d62c885e69367 0xe52151c2a30dbd))) (q (q (w 0x40415849b78672 0x26ee34089b985aa 0x26f631b80710731 0x24a24dfc15b08dd) (w 0xce436a49c1820e 0xe7423649c39062 0x1a0422a8440938b 0x26be4d7894a938f)) (q (w 0x26d24c3c7d1130d 0x92c4cf49c990ee 0x267e2d789890d96 0x10ac32e80d707fd) (w 0x92c36549cb8806 0x267a4e6c87705ea 0x16443e886e30bde 0xa3c0c9499f8dbe)))))) (q (q (q (q (q (w 0x262436588130aee 0x1a842c8899f0ac6 0x1ba437185ef0b7e 0xccc28a87d10dbe) (w 0x1b5c36e86d300d2 0x69c4d689b29313 0x136c26184c50072 0x142413181930b02)) (q (w 0x262424e855f0ace 0x1a84034833306f6 0x1a62df86d30dba 0x13924c4c107087d) (w 0xce41fc499f87be 0xccc478899e935b 0x26ce2c886de933f 0x21dc17a891d0d95))) (q (q (w 0x179c2df86dd0d42 0x24762d780b70176 0x1ba24e7c6dd0a35 0x1b4c19683d3123a) (w 0x26cc3e88069123b 0x1ba24d9c9cf0dae 0x1b8c4d989cf8bde 0x1b3c20789be9367)) (q (w 0x222c2f349bf8cba 0xfe24e8c96b052a 0x183444549d38b22 0x274c20a865d0bce) (w 0x1b5419c89d10dce 0xf7c1ed83c70d42 0x164437486d70b5e 0x1b4c4d985150666)))) (q (q (q (w 0x183636f80690dba 0x18344e8c52b0da9 0xa544b5460d8dbe 0x260c2f986e70d9e) (w 0xccc1ed83df0c1a 0x1a844d985150dd2 0x183603486d30dba 0x9fa4b5c3610a11)) (q (w 0x13124d9c4cb006e 0x275626d89d3837a 0x14224ebc5770325 0x69c26249d983ba) (w 0x15824eec4db13b7 0xc7a4efc5770482 0x136c4eb46198c32 0x2f41a085610986))) (q (q (w 0x275e24e85bf0012 0x275c1e9832d0a35 0x1b7436980690c1a 0xe41a049d78d42) (w 0x13344f0c4c3098a 0x130c3f884ca93c7 0xf4c19681a88fe3 0xd042748009031a)) (q (w 0x1a436986a113c2 0x183424e89d70fe2 0x134c2d341a98dba 0x27661b789d893af) (w 0x1c1a081b30995 0x64c120824513b2 0x12742df89e109ae 0x145419983df0ac2))))) (q (q (q (q (w 0x1b4c36e86a10352 0x183424e80690b7e 0x6a6225843c80d3 0x179a306c0d5026d) (w 0x16bc36f85910fa2 0x2796145888a93b3 0x12344f3c1670c6d 0x158a4f4c39d075e)) (q (w 0x4924f5c5770482 0x16444c349ed819a 0x27624c3c5af0dbe 0x273c4c386cb13ca) (w 0x279c24849878dc6 0x1b5a4ecc39d075e 0xc7a4c3c6e9130e 0x112c36b49e58c36))) (q (q (w 0x20c641886e693cf 0x16623e7c3390f9d 0x27be26785850bea 0x27c62c285f51355) (w 0x1b2c12588130ac5 0x1b744f8887705ea 0x1ba437386df0b7e 0x1b5c4c387d10dc6)) (q (w 0x27c61dc8544930f 0x12d425c81b909a1 0x27ce038839689a3 0x1b3c0c989eb0fc5) (w 0x11b41d68637044e 0x1a842a0854509be 0x16fc2f389c50dba 0x1b6422585f10b5e)))) (q (q (q (w 0x164429580690dd2 0x189c24d84d093d7 0xc7c30d86210c46 0xce44f5840b080a) (w 0x1b6436a852b0b22 0x152c36d869f0da2 0x14c41b886df09d6 0x1b4c19989870b2e)) (q (w 0xa540c9431f8dba 0x222c2f985e689a3 0x14ac26f84d10d9e 0xed436a85410b22) (w 0x1a8437485af063e 0x1b4c19986df00d2 0x11c218fc9870dba 0x1b9c2fb84d18896))) (q (q (w 0x1b6431b81510dd2 0x23bc1ce862f0772 0x1b4c1998069063e 0xc7e36b89870dba) (w 0x54436782270c6d 0x16f44a5461b82a6 0x27342c889aa8c4f 0x16fc18f85750ac6)) (q (w 0x252e36f89d10dbe 0x110225ac3390969 0x252c37449878202 0x1b6447889789297) (w 0x1b4c36e86a10be2 0x1ba42ba8563065a 0x25e44a586d692f3 0x23ba4a5c31f0b7e)))))))) (q (q (q (q (q (q (q (w 0x222a4bcc2a3138a 0x133c3e749c582de 0x2746030836e8f9f 0x1ba24f5c5050a06) (w 0x161436b89cd1356 0x1b7c29586e71306 0x252c2df85630daa 0x270e4e186de93eb)) (q (w 0x26f61e0839d1379 0xce424989c311de 0x1b7436a89eb0a56 0x270e36f86e70da6) (w 0x229436b844b12f1 0x15a437489c30db2 0xcb42df86dd13ea 0xc7c4a586e71306))) (q (q (w 0xf84247431f80d2 0xb6c164494b891a 0x1b4c19689d092f3 0x278426d81929387) (w 0x1b4c36e89c312e2 0x159c281855f04c6 0x16fc18f8865093a 0x150218fc6a100d2)) (q (w 0x17bc2f346a189a6 0x27464e685e69387 0x1a044fac0ff087d 0x27e637485af13ef) (w 0x20c24fdc0ff12b9 0xce436986dd133e 0x1c431b48318dbe 0x26f414588ee933f)))) (q (q (q (w 0xce417a86cb1062 0x158424986d51116 0x1a42df85e5139a 0x1b4c19983df0dbe) (w 0x25d2418c31f0dba 0x1b542d786df0b22 0x20c641886e90dae 0x2052250c31d0941)) (q (w 0x61424f41bf837e 0x95e0c18256893f 0xf4a0d9c17f0365 0x12c42bf43d38636) (w 0x128e0c284a28aff 0xcfa1a1c3170685 0xc5c1a0433f862e 0x9560c182548683))) (q (q (w 0x77a0eec18103b9 0x6040f141df8302 0x7860c081e083c7 0xf421b7c31906dd) (w 0xc6c1ea43d18636 0x6de0bf81b687ab 0x94a2bec4b10af9 0x60c12842538306)) (q (w 0x204e258881284a3 0x7922c0c4b10b01 0x12b427441e58302 0x146e257851a89d3) (w 0x139a28bc4af0a2d 0x60c41044e7895a 0x208618b891a902b 0x222a432c5bf10c9))))) (q (q (q (q (w 0x17fc3f2491b85f2 0x8ee0bd823a8fcb 0x67211cc17b0471 0x129c289419d82ee) (w 0x12660be84988a27 0x126a24bc17d092d 0x17dc45e417d82fa 0x204617388108937)) (q (w 0x24ba45ec5fb08c5 0x117449e492f8b5e 0x25660c08958927b 0x20921b5c31106d5) (w 0x614451482585da 0xbbe17782749147 0x24ca0bcc179039d 0xbc449c41cf8622))) (q (q (w 0x24e62ff846e9267 0x2532494c5b11251 0x16544c2494d8626 0x22062f98880930b) (w 0x179a4fec40f12d9 0xb9c4c949ff8b2a 0x11d62fd84749327 0x12302c6050009)) (q (w 0x18b430c40058c0e 0x183e315860e8c0f 0x2792302c6210c09 0x185400246198c42) (w 0x5fe0bf8018800b 0x620c5c18b0031 0x60400c4185830a 0x60e0c180188303)))) (q (q (q (w 0x6230ac6bb0031 0x1b0400c46218d86 0x18b633f80188c57 0x6233fc6c50031) (w 0x18d400c46bb8d7a 0x2e00581928033 0x64a008c0110325 0x1abc0c94015802a)) (q (w 0x126618a84988327 0x5f224bc315092d 0x129424c417d862a 0x125e25284968933) (w 0x127a0bec4a502f9 0x12ac2514635863a 0x61618e81848947 0x18520c9c7490325))) (q (q (w 0x1d5c31046158e9a 0x18ae3aa862a8c43 0x19fa316c6890c59 0x1d4435d467f8eb6) (w 0x6632080188d5f 0x228a35dc5f31021 0x5444ae46bd80ba 0x1b0e2f8899a8d83)) (q (w 0x1002362c59513f9 0x1974365833901b2 0x1b3c14e828b0daa 0x20c42f685f30dce) (w 0x1ba436f8591078e 0x101c30c4811863e 0x228e1fc88318822 0x20442c8891d0dad)))))) (q (q (q (q (q (w 0x1b7c36a852b063e 0x27960718400923b 0x6d413f89fd8d96 0xed42a28541038a) (w 0xce448e89cf0dc6 0x164400480b7017a 0xf1c03483d30daa 0x204419686df063e)) (q (w 0x204605e83d2836b 0x2f42b085a11025 0x27841b7832d07a6 0x1274432850300c2) (w 0x16fc034831f036a 0xd9c4db41b58da6 0x14942f3491d8a4a 0x1b52500c5b9136f))) (q (q (w 0x2742501c39d123a 0x1b8436b85b90a4a 0x281636f8591036a 0x1592503c28b0d95) (w 0x6d4369849f140a 0x1b2c46b865c940b 0x1b9c367828b053a 0x17542ec85ed0be6)) (q (w 0x159411786e9140a 0x28160da86d3093e 0x179c504c96110ed 0x1ba437385850bda) (w 0x1b7c2928a050aea 0x16e436986dd0666 0x28160da86e10dae 0x1b5c36f8a030911)))) (q (q (q (w 0xf6c1ee81b50dc2 0x1b4c36e8333140a 0x28162e088769407 0x1b4c24f89cd0ac2) (w 0x2c0c14a0b836a 0x41c4924a0d8022 0x4fc0b18a0f8cba 0x284e2dc85e69423)) (q (w 0x117c21f81010d01 0x16445004a15888a 0x6d437086d70dbe 0xe0c2a24a019416) (w 0x24342448309142f 0x16944aa4a19876a 0x26ea50ec3b51437 0x286450e848d02d2))) (q (q (w 0x1b8c37386cf076a 0x1b342f785ed0be6 0x15942e0822f0dd2 0x1b842dc86dd0abe) (w 0x28661b386d49377 0x5a434084550c4e 0x1b3c1da8a15091a 0x1b342f785f30dc6)) (q (w 0x2f42b085c10dd2 0x28044dd83c707a6 0xcb4369849f1416 0x1b8436b85b91406) (w 0x17044e449bb836a 0x16e436f85250bd6 0x27260da86e10dae 0x2412500c05d03c1))))) (q (q (q (q (w 0xb32482c009016e 0x3c05d8a0b83c2 0x287e169882c943b 0x117c340844512a5) (w 0x110427785d09443 0x40416a85b90566 0x1b84222845f0d02 0x1b3437485d90ad2)) (q (w 0x4fc0b78a0e8ba3 0x258436685d1091a 0x17cc37186cf076a 0x280c0da86e90bde) (w 0xd9c22145d18bb2 0x283e30286129407 0x1b5c4dd85d11391 0x26ee06c83fc8ba3))) (q (q (w 0x27261da89cf0dc5 0x247a511c0ff1315 0xf7c2b3491f87ba 0x14944e88a258ac2) (w 0x1a024e8c5b90b22 0x288436a4a2792a6 0x28741e94a218dae 0x28a64e688770ace)) (q (w 0x1b4c24f89d10bce 0x1b7c2c885e90a4a 0x1b842e886d70b72 0x26a436549d1836a) (w 0x17cc3744a2b8516 0x260c3738a2b0d9e 0x1b741998a25045e 0x16442f486d3093e)))) (q (q (q (w 0x27440da85d10dbe 0x28b651086e09457 0x25c2517ca2b036a 0x28c619686dd0b2e) (w 0x12424bbc17112ed 0x17cc36789771396 0x127c51886e70dd2 0x16442f485250da6)) (q (w 0x6d437086d706ce 0x1b7c2e886d50672 0x28bc4e88a2b1392 0x2f448289fc893f) (w 0xcb424f83c707a6 0x1b542c883391456 0xd9c4a1449f8dbe 0x24162938a128ba3))) (q (q (w 0x179a4bbc5270bcd 0x161c2f349cb900e 0x27f6460854093a3 0x284e37089430dc5) (w 0x250a515c0550249 0x1b843718a2f8926 0x11744c386809463 0x28ce1b386cd088a)) (q (w 0x1fc248ac2d51229 0x284c2498395066a 0x23c437085270dba 0x245434089e9127a) (w 0xd9c36686e30a1a 0x1ba436b86d51466 0xccc2f585a90b82 0x1b8424f86d30dba))))))) (q (q (q (q (q (q (w 0x1154313493d836a 0x284e0b4868113d3 0x272c519c57513ad 0xcdc30b4a099412) (w 0x28142f34a358676 0x24f450488f1100e 0x6d437086d50a4e 0x1b4c36e8333093e)) (q (w 0x289a49ec5eb0b52 0x2892504c44508ba 0x289e1b389cd145e 0x1b2c51282770995) (w 0x250c2ca83350926 0x1b8c29385e7072a 0x11544a94a2f8dc2 0x28bc4ec8681146f))) (q (q (w 0x127c3718a09144e 0x17a436986dd0666 0x1b5c2dc86d506ce 0x28260da86e1127a) (w 0xb1c07d82db138d 0x16e427b81cd059a 0xf044cf8396938f 0x124c4e3499f873a)) (q (w 0x27344458a25138f 0x1b841b3852710ee 0x282451988070bce 0x1b4c36e8333093e) (w 0x16e436a85270bd2 0x6d4370893d0dae 0x171c2204a098dd2 0x1b3408382b10dd2)))) (q (q (q (w 0x27fc36584f10496 0x158c249822f139a 0x28241ed83e30abe 0x1b5c29383670b72) (w 0xccc49e85e90daa 0x6d437086dd0da6 0xcd424987f08b8f 0x24f61ce839509e2)) (q (w 0x28a443b89c71115 0x124c4f149c7939a 0xedc0b38490939b 0x27641cb80710c6e) (w 0x171c5108a370d02 0x1b8436a83670a4e 0x2dc1e949d9836a 0xd9c29389c693c7))) (q (q (w 0x25f24e3c1b50dc2 0x197431b8a0981ae 0x1a04510c16302ce 0x28b4248813f146e) (w 0x276437183b5138e 0x1b842e3832d0daa 0x124c2e849c7836a 0x171c1968a290daa)) (q (w 0x27660da86e30dc2 0xedc513c1670919 0x16e44e54a2988be 0x28be37088a1145b) (w 0x1b4c2d28a3113c1 0x1b5451786e106ce 0x271c0da849f13b2 0xa2c144843093b3))))) (q (q (q (q (w 0x28be44582f50d96 0x223a518c8cf0a89 0x4400a888f8016 0x278428589009473) (w 0x1b8251dc4d30a82 0x149c1b38a3b145a 0x27641da8a2f0daa 0xcb424f86d3138e)) (q (w 0x6d437085b90b8e 0x1b541b389f2938f 0xedc1da86371142 0x171c0da86e1073a) (w 0x28b6035813893b3 0x1a04517c0ff1249 0x4fc0b781690cba 0x28fe0a58924947b))) (q (q (w 0x28144e3c9c70dd1 0x272c27685ce940b 0x1a0416a84450b72 0x11142dc844108be) (w 0x171c22f86810202 0x1b3437481b50dc2 0x272e50289c70b82 0x1b5428683671279)) (q (w 0x1b741da86e31142 0x1b842dc85c7093e 0x1b8249ec6e9036a 0x28660da8a059432) (w 0x16e42188163135d 0x123450c86e90dc2 0x6d44e5893d0912 0x1b342f485c7065a)))) (q (q (q (w 0x255249ec9c70b82 0x16e447349af89a6 0x1b8c286891491cf 0x123422f8681135e) (w 0x1ba437085b90dba 0x134c4638546922b 0x231c47386e2918f 0x1a02473c2d308aa)) (q (w 0x284c36788e71422 0x276448a813f140a 0x1ba4366893d10ee 0x1b844e385e90b82) (w 0x171e2e3849f036a 0x24ea473c0e30275 0x171c36b4915859e 0x24f62108a328b8f))) (q (q (w 0x17bc2f686e30dce 0x1b4c36e83330dd2 0x171a4e3c49f0b8e 0x273c2e349839306) (w 0x272c51d86e29397 0x1b5c1b389830dce 0x6d437086d30daa 0x27242eb85d3093e)) (q (w 0x19720dac5c7138e 0x16d4435449f8512 0x11141e589f48b8f 0x1b5c2da845d0d02) (w 0x1b4c36e83330dca 0x22fc3704983836a 0x2726249854e938f 0x12d24e5c5b5087d)))))) (q (q (q (q (q (w 0xa6c51c49cf892a 0x271a4ecc6dd052a 0x1b94373856b0b6a 0x40421f49f58dc6) (w 0x284629284b4940b 0xc2a509c5b50bcd 0x286616d8129012e 0x222c0b48491078a)) (q (w 0x3fc36686811426 0x272c29080fb020e 0x1b8c2c189830daa 0x28ee0da86e50796) (w 0x1054520c0d707f9 0x58c522c65d1487 0x128428d89ea948f 0x70c4474a498da6))) (q (q (w 0xc2c08581090502 0xbd416d8a190d96 0x228a447c6dd1116 0x125c3f88623066a) (w 0x12cc2c1854f0926 0x15ac51d84531492 0x1b4436d86dd0dd2 0xf2c27585b50dce)) (q (w 0xfe2451c1b50dca 0x3841c781cf0822 0x110c09b813901ba 0x115416b85cc8823) (w 0x29262b58a3b8b6a 0x28ee2b58a3b0d9d 0x27d2525c5210bcd 0x1ba4447868108aa)))) (q (q (q (w 0x1b7a447c3c510ee 0x223c48249f58fe2 0x160c4c184910daa 0x6d437086e50dce) (w 0x2714522488f9146 0x1b94526c5830796 0x160c44785e7036a 0x16d445188a10dce)) (q (w 0x2902447c1b50dca 0x6d437288a38b06 0x2946018817e949f 0x108c32e8403149d) (w 0x1b4c36e83330796 0x22b2527c1b50dca 0x16d44964a538b06 0x223c52786e694ab))) (q (q (w 0x293e19b81ce911f 0xa245224a578676 0x291644582f50d96 0x29664f5853913c1) (w 0x149c36f86e11392 0x15a42a74a5b8a56 0x295252fc49314bb 0x2914374856b14b6)) (q (w 0x1b4c24886d50796 0x16d437385831306 0x223e44781b50dca 0x1b941e584031145) (w 0x27342cc4a45836a 0x19724e6c5830a9e 0xccc4478423148a 0x223e37386d30dba))))) (q (q (q (q (w 0x1974522c41514a5 0x27ec34049c5938a 0x27ee0b681630c6e 0x296e09f84150cba) (w 0x19724fdc13f13f5 0x296c4fd8a619482 0x1b542c183cb149a 0x26b24fdc1b50dca)) (q (w 0x271437449ad8796 0x1b9c4fd888e938b 0x27ee2b589ee911f 0x27d252dc5b30bcd) (w 0x27d636e83350672 0x1b9c531c5831495 0x299e2db85e694cb 0x1b5a534c1491249))) (q (q (w 0x14342e5488f911e 0x4d607f81348b97 0x271451e8a3b0dd1 0x160c1e58a470d02) (w 0x1ba24e2c5e90916 0x21dc2e186e1146e 0x1b9c4e2888e90ef 0x223e0da86e51306)) (q (w 0x1b5a1b5c37306d5 0x11543054373911e 0x223e24989f48c17 0x228a4e2c56b0dd1) (w 0x197420186e70796 0x1b7419983730846 0xdce0da86e50da6 0x61e288850f030d)))) (q (q (q (w 0x24ea1b9c3730dad 0xbd4503451185a6 0x40c09e48a39116 0xcec19b83f1039e) (w 0x1a7c36d899f137a 0x26f61e0863700e2 0x27d64eb8a5f14b1 0x1b8a503c9d906e5)) (q (w 0x163436a8a3b9496 0x3745274a598b6a 0x4ec1fc8025804a 0x1a7c36d899f137a) (w 0x267e1e0863700e2 0x267c29589f50dbd 0x29641e08637029e 0x12441eb8a070d9e))) (q (q (w 0xf2c2da858d0daa 0x228c0da86e50dae 0xccc1b984211306 0x1b824cfc6d30dba) (w 0x1634451899f120a 0x6d437286d50dae 0x3fc4e548a386e6 0x222c0b4868108aa)) (q (w 0x6d437283cb0dae 0x267e37486d71146 0x1b7a4dec3cb0a9d 0x221444088c70a56) (w 0x35c09d48818dd2 0x1b3c5108880910b 0x12042c68a59147a 0x228c09f83730bd6))))))))) (q (q (q (q (q (q (q (q (w 0x6d437286d7133e 0x21dc34048818daa 0x246c367487782d2 0x1b3a43bc6d510ee) (w 0x1b3409f89d91046 0x17a424588770b86 0xccc21089831102 0x208e1b986d30dba)) (q (w 0x149c451c58d0bcd 0x6d437288230dc2 0x122c43b86d50b52 0x1b7419984210bd2) (w 0xdcc44089830da6 0x25dc37043738dd2 0xdce1b986d69047 0xdcc222845f13ed))) (q (q (w 0x6d437283cb0b6a 0x3fc22a843e90ef 0x153c44783989103 0x1b8c0388521138a) (w 0xe741db83b50c6e 0xdcc1e588770922 0x1b9c2c185b50daa 0x1b9a43bc1b50dca)) (q (w 0x21dc0da86e5149a 0x11544fc488f8dae 0x114421f491b8d02 0x291c34080ff0822) (w 0x1a7c36d888f0796 0x1b9c2c185b50daa 0x21dc09f81b50dca 0x16d421e44118dae)))) (q (q (q (w 0x222c14486ca88a3 0x2c4066487785ea 0x10c2447c12d0252 0x10441b9832d10ee) (w 0x1fee3fd854090ef 0xdf452a85210dc6 0x15ac20185830706 0xed453186e29307)) (q (w 0x1b544c185b5091a 0x260e0da86e506e6 0xa8e36989cd0545 0x15ac2c185150ff5) (w 0xf2c15188230ff7 0x1b541b9898308fa 0x15ac20185830b6a 0x1ba437381b50dca))) (q (q (w 0xa8e20886d710ee 0x11b243bc6dd1471 0xe1e1fc843d070e 0xe1a4c1c5b512ed) (w 0x74c2a1499f8796 0x15ac2e4850b0c36 0x74e37385830dd2 0x172442181e70a25)) (q (w 0x181c31486e90ad6 0x1b6c0e98471073e 0x105c20d86e30da2 0x135426141d38dce) (w 0x160c4bb81d283cf 0x23720e9c6e714ca 0x15ac2cc85c9099a 0x11b41ce85830dd2))))) (q (q (q (q (w 0x299437186e703a6 0x144e13182c883a7 0x74a2ccc2270615 0xd342a041d392d2) (w 0x12744b8460786a2 0x12c1cd461b8b7e 0x8c0e786010882 0x188c0be83ff0972)) (q (w 0x11b41cf8619108e 0xce41c383c9079a 0x5f636f80238a56 0x1a419483450c36) (w 0x1b4436d86dd09d6 0xf1c0e986e50d3e 0xe6a314c8a5070e 0x7e19d83ff003e))) (q (q (w 0x13c1d2839f129a 0xd9c22084f508da 0x142c31486e10a4e 0x22941c3869f0db6) (w 0x8c24e86de8c53 0xc7c193834513d6 0x1b6c36984eb0b7e 0xf1c372869f0da2)) (q (w 0xce424c4023870e 0x12c027839b09ee 0x211c311801f0c02 0x11b41d2839f0c32) (w 0x1b8429383670882 0xf341e486290046 0x1a7c36886db070e 0x8e40388a503a6)))) (q (q (q (w 0x8a027c49d0a05 0xca418f402392d2 0x22fa0e9c6dd0c36 0x8c36b43c98ad6) (w 0x13de2d485ea8047 0x13c03483270a35 0x132c1a884c480d3 0x22961d584728c53)) (q (w 0x95246ec26b0b01 0x25a616682cb04be 0x76c4bbc10b0595 0x8c4c786d6938b) (w 0x263e317848c8047 0x2736201842914c1 0x73c19c80e10801 0x15442218497046e))) (q (q (w 0x113c30c86230a9e 0xd1408389cb08a6 0x1a7c36886db0546 0x182c3408a4709d6) (w 0x1b5c1e586e90ad6 0x1b9c01186d9100e 0x1b3440388230dca 0x541348560846f)) (q (w 0xf4c2a381bb017a 0x12740e984d50c52 0x74e2df83290dba 0x1b4c31788071322) (w 0x8dc0da83290dba 0x201c41180230db2 0x23d211bc8071476 0x170c2f5461989aa)))))) (q (q (q (q (q (w 0x201c411823711eb 0xa8c23f8410846f 0x1b9c523891a8547 0xf2c40380230db2) (w 0x14ac30c86de8823 0x104424884451426 0xf2c15183bb139a 0x1b942b582370dae)) (q (w 0x1b6440386e90dce 0x201c4c842378046 0x13540e989fc8547 0x6d419383bb0546) (w 0x8e01186d9046e 0x1b7a0e9c0bd1439 0x84417d42378fbe 0x17342b98571030e))) (q (q (w 0x8c51d41878b9e 0x8dc3704023900e 0xe5c1cc83670672 0xd541a6863700e2) (w 0x8a108c39d077a 0x240a011c6e912ce 0xed41b942378a36 0x27f2151c4890776)) (q (w 0x153a208c32709aa 0x8440da4571892e 0x15ce1b383968423 0x186628183830a35) (w 0x11c2403c9a1118d 0xe40d948c78756 0x95a48dc4c50986 0x21da4c8c27f04ba)))) (q (q (q (w 0x100c3f249a18386 0x130c1a789e08fcb 0x10b421283329397 0x10b61f388f6884b) (w 0x1f324e6c4d313ae 0x23da3e6c3e106fa 0x15024fac32909ba 0xd5447b49f78a2a)) (q (w 0xa7c43b49f98652 0x134c4eb88f70af6 0x14ac29086df0dc6 0x1974011892f0dba) (w 0x1ba4225899f081e 0x1b9436b85b50b1a 0x8f41644a078db2 0x59c1144a1d85ba))) (q (q (w 0x11542488681147a 0xa8a510c545088a 0x240c2f486cd142a 0x288421e83610a06) (w 0x23dc26984df0942 0xdcc1968515076a 0x281c2da86dd13ea 0x1b941e586e90046)) (q (w 0xcb41b942a38dae 0xa8c51d46cd8652 0x1b5c372858d0b6a 0x14ac29088708547) (w 0x1b944c186d690e3 0x1b942c682a30dc2 0x1b942da899e8547 0x1b5c22582a30806))))) (q (q (q (q (w 0x1b6437486e50b1a 0x240e43885e691ef 0x27da4c1c58b1359 0x100c520499f8c5e) (w 0xf2c2c6842b0cba 0x1b94151802311ee 0x12744e542a38dae 0xa3c43b48f78da6)) (q (w 0x27de4ea891a935b 0x1042403c2d3100d 0xa2c4df4a0786a6 0x1b2c22580230522) (w 0x26fe36c86e90b2a 0x1b5a50ac24b0591 0x240c01149bf937e 0x5f2481c9bf0b5e))) (q (q (w 0x13ac18f88f7068a 0x152c34f86d10db6 0x1b641c383c70546 0x240c41189bf0806) (w 0x26fc36c85af0896 0x9142b1417d8dae 0x5f4374431f8aee 0x16bc4df85e682fb)) (q (w 0x27dc2bb89ac870f 0x1b8c370849d13ae 0x14ac29085270dbe 0x8c1518903070e) (w 0x5f636b86e902fa 0x15821c3c9a10a8d 0x26d234fc55f1022 0x6d426c86df0a42)))) (q (q (q (w 0x259c01182a302fa 0x16fc4e346db8dd2 0x1b6c2d385690dd2 0x5f415181b5084e) (w 0x13fc1b648118046 0x1a419e89eb06de 0x164436f87df093a 0x6d429883270da6)) (q (w 0x20444e382a302fa 0x1b6c2d385690dd2 0x5f415181b5084e 0x259c29085e70046) (w 0x15dc1c340698dd2 0xdb631784dd0b4e 0x1b7436980690dc6 0xa8c0da84270d9a))) (q (q (w 0x1faa034c02302fa 0x1974367807101ae 0x59c0b181690c6e 0x8442484387827e) (w 0x8c2138521070e 0x6d422a8681088a 0x1ba436b82a302fa 0x1b4c1b6406980d2)) (q (w 0x6d421386cd0dba 0x84403486e28423 0x8e011817d0546 0x1b52034c3cb07f1) (w 0x103c4dd40238046 0x8462d989b682fb 0x210a151c1070279 0x14cc2e4436d8ad6))))))) (q (q (q (q (q (q (w 0x151a1c3c56b08da 0x38c4a4446d8386 0xae01580468a67 0xb3231bc4d71281) (w 0x8bc2a946cd849e 0x1b6e1e583fc8da7 0x1b6a36ec80f0591 0x1b9a408c58d01ae)) (q (w 0x17cc36785ed13b2 0x24c2011c6e90046 0xf2c22848238202 0x210e184854488a3) (w 0x130a47bc3090a8d 0x2cc074490389a6 0x178c2ec88ac9283 0x53424f86ca92cf))) (q (q (w 0x1764237449f85ea 0x176424f846e9343 0x1fa224fc9e70046 0x1b9c20f865d0512) (w 0x1b64011849f13b2 0x12743f8449f8dd2 0x26b622587068db3 0x26de37f85270de5)) (q (w 0xb324dfc1d50595 0x107c36149c783ae 0x279e24e850893b3 0x1bd24f5c41f1179) (w 0x16b446249f78896 0x117c22e8332918b 0x28e62c58a669443 0x28ee165825f0599)))) (q (q (q (w 0x1bec00a80110d49 0x18e40ad899c947b 0x227c10e821f0dda 0x1094213865f0dee) (w 0x175c20186fb0de2 0x1b2c2908701064e 0x175c2ce44258a5e 0x100c2ce499d8bc2)) (q (w 0x1c142b585e10bae 0x1c0c3838425148f 0x1bf429386ff0fbe 0x1bcc1ac834f0a56) (w 0x29362eb899a884b 0xa6451ec00b1479 0x1a0c113830b05be 0x51c32f86390dda))) (q (q (w 0x1bec0a6815102a6 0x29365268a55827e 0x1fec4a78a410cbd 0x1c1452686f70796) (w 0x175c20186fb0de2 0x1bf23fdc9b70bc2 0x1bcc4cf852b09a6 0x1bec378842111e2)) (q (w 0x112c52a846e9483 0x100c3fd8a410dee 0x1bd438189b70bae 0x14ac37947fb8e0e) (w 0xf6c2af4a418dfa 0x14bc3654a4d87c6 0x151443286f303f2 0x132c52683330a2a))))) (q (q (q (q (w 0x1fec2df8a41093a 0x26dc21286fb0de2 0x1c0429086f28ff7 0x8123fdc7fb10cb) (w 0x41c3604a418102 0x175c4d24a558bca 0x1bd24d2c6f5073a 0x1bdc42e86eb14aa)) (q (w 0xdfc1bb83b50c72 0x148438087fb0772 0x1c1a52ac52f0d96 0x11f437b89a5934a) (w 0x29662f587fb0806 0x297e26184f90a85 0x108452f821f0785 0x1c1c3818a4709a6))) (q (q (w 0x1bf43fd8a590b7e 0x1b2c29087010a56 0x109452a83330a5e 0x80a3fdc6f10df6) (w 0x75c1654a47843e 0x29663fa86ec94ab 0x29323fdc7fb0de5 0x1fec4db4a5f893a)) (q (w 0x29861ed83d28ff7 0x1a2531ca1f0e0d 0x1fec19a85e10806 0x299637a85bf0e06) (w 0x23c2535c1e3040d 0x18e2536c421133e 0xe741dc821d14b2 0x100c28a86a10a86)))) (q (q (q (w 0x1bdc29786cb0bae 0x14ac37e84d314da 0x149c37f85210e02 0x296637886fb0de6) (w 0xf0c537c21f0409 0x1a8427d820694e3 0x2784019803914e2 0x134c5368a590682)) (q (w 0x1fec21286fb0de2 0x14ac37e85270dfe 0x14bc36585210e02 0xeb43fa4a598de6) (w 0x87410f86ed0c72 0x1c0c2b5899c8feb 0x14ac37e840314be 0xccc3838a590e0a))) (q (q (w 0x149c37f86f10df6 0x13124cec6f3084a 0x299437f4a718346 0x2674532c6f30a4e) (w 0x1c0428a8544933b 0x1fd429386ff0a42 0x1c0429786cb0bae 0x1bcc4ce89a50a42)) (q (w 0x298c37547f58806 0x1bb431c81d7029e 0x82410e821f040e 0xd042a280330072) (w 0x10942eb85eb08fa 0x1b2c29386ff0ff6 0x1c043fa86f70a5e 0x1c0a3fac6f30a42)))))) (q (q (q (q (q (w 0xccc3838a5f115a 0x1c1453287f50a2a 0x1bfc37e870114b2 0x1bcc293852b0a42) (w 0x1bc42eb85e1084a 0x278a212c4030df6 0xdec1b747f587b6 0x28f23fdc5090a0a)) (q (w 0x93c16448ad8df6 0x269616f88ac933b 0x2c609480b10259 0x28c0e5835d0091) (w 0x278e0e081b68397 0x158251ec51b009d 0x80252cc2450aee 0xb644564a638346))) (q (q (w 0xb2c05c82c694cb 0x1b6e2c686da94e7 0x110253ac0670249 0xa644564a7786ce) (w 0x3fc09c4a798526 0x29f60e884f294f7 0x169a216c42d0b4d 0x23342644a5d94ba)) (q (w 0x233646684ca94ff 0xb92369c6d304fd 0x2d40c14a8184be 0x157c1318250816b) (w 0x7544b44a838ace 0x126e2b5849a950b 0x2a1e0c0817f040d 0x130c26581c10365)))) (q (q (q (w 0x2a2e0ee85089513 0x8bc11982cd0e1d 0x2a3e0e882ae951b 0x2a4601880330995) (w 0x1422549c4d30989 0x265a1bdc50506f6 0x293434f4a958bde 0x1f40378642952f)) (q (w 0x2a6e19f803a9533 0x1f8e3f1885b0dd9 0x4ea42dc5fb1149 0x83441448a580fa) (w 0x38c2ca83fc953b 0x1cac0a8863c953f 0x2a8e06c82749543 0x1a2a0bec59502f9))) (q (q (w 0x1a5a552c70f01fa 0x1bd2553c71d01fa 0x9745064aa98b2a 0xc6c2b080bd1246) (w 0x157c54b85a7095a 0x20364068aa0952f 0x1c9a550c5fd0f7d 0x2c3104aab80fa)) (q (w 0x2a556c7a10022 0x8545064aaf842a 0x4400586a89563 0x2c35a4ab38e2e) (w 0x177c2204ab58022 0x5fc1004ab786ce 0x64c008800b0302 0x2aee17a88ac9573))))) (q (q (q (q (w 0x80c100805714a1 0xa4c1448aba94a3 0xbc43754abd8532 0x545594abf85ea) (w 0x1fa617b87e89567 0xb2c16285c104a9 0x2b0e5398a509583 0xb2a55cc0151571)) (q (w 0xbb43fe4ac39586 0x2b161e585508ffb 0x2c563c0150d59 0x23b2564c72f03aa) (w 0x2b1a565c5e30bb2 0x2b1e397800b0022 0x2b362b08a251025 0xa0c14682ed158d))) (q (q (w 0x230255ecabd0ffa 0x150c2a38acf86fe 0x2b4e1b3872895a3 0x132a56ac6290681) (w 0xce43984ad7893a 0x2b6e24e84c495b3 0x80256ec265058d 0xf4a56fc1c3037a)) (q (w 0x2b8e2b18ae187ba 0x1a7256ec25d15b9 0x9fa572c44b089a 0x177c21f4ae782fe) (w 0x2bae317854695d3 0x2bb614a829b0015 0x2672577c5c30ff5 0x116c3c1499d8b82)))) (q (q (q (w 0x1db222dcae50d1a 0x15ac32848df91be 0x17642ce4ae58caa 0x107c4b34af18bc6) (w 0x2bce12a82cc92cf 0x2436245890d08c9 0x253257ac3390de5 0x197a57bc36906c6)) (q (w 0x1a9257cc2f5157a 0x75c5774afb85ea 0x268620789a095df 0x142257ec5e915b9) (w 0xd9c27a4aff83ae 0xb6456f8ab89603 0xc9c19484649607 0x116e22d88a8960b))) (q (q (w 0x1c02454c2f50ded 0x75c56f4b0785ea 0x2c2e22a86f49613 0x26742e080bb0ac5) (w 0x124c26684c4961b 0x206437e84f30b3e 0x17942f185df0bb2 0x7e437f84150a1a)) (q (w 0x2be456e81cd03ae 0x87458382950e0a 0x122a279c7e90ffa 0xf242ce84450806) (w 0x1c0c2b589eb0dee 0x17a42e185c10dfe 0x178c2ef85d909e6 0x18e414a870515f2)))))))) (q (q (q (q (q (q (q (w 0x1ff410e8b070436 0x18e40a487070fd2 0xbd457c87e90436 0x1ff416c830b0ffa) (w 0x8040eb8ad089e7 0x1bfc58588c493d7 0xb3c2ec8adf03ae 0x27ac58382db0d06)) (q (w 0xc2c53281bd0392 0x1c1c17a87e90ffa 0x85455d4af985ea 0x1ff43f484f315f2) (w 0x2a440d7820489e7 0x2c2e0d08a4095f3 0x170c2e084a30989 0xedc1de8332961f))) (q (q (w 0xbc01a82049623 0x81402c81e29627 0x70c0de8adf162b 0x2c6602180f8962f) (w 0xca4190862f0821 0x2c7626985429637 0x1222502c5bd1409 0xf2c2a94b1f8c5e)) (q (w 0x2c8e1df83329643 0xd3e1ac834f0fbd 0x8121acc4db0989 0xf4a592c4c5038a) (w 0x18a2593c3410012 0x13541994b2984ee 0x17dc3e24b2b8a2a 0x1caa436c86d0f26)))) (q (q (q (w 0x198241ac919106a 0x197a48cc721082a 0x13a2596c705082a 0x10543354b2f86aa) (w 0x103c3c84b31881a 0xf12598cb310cf2 0x1ee2599c329065a 0x103c3394b3586ce)) (q (w 0x1641004b378f16 0x206e0ec881a80b3 0x20ba02cc0590409 0x2a6259cc327129e) (w 0x16fc54b4b3b8782 0x7140e08204967b 0x2d0626f8ad0967f 0x1aba306c1410c19))) (q (q (w 0x1e645768011002a 0x2ae25a1c29b052a 0x2ae25a2c2870502 0x2d1e25586350346) (w 0xb2416581d50169 0x1c041d586f2816b 0x2d2e11088ac9693 0xac25a6c37f0a0d)) (q (w 0x1bca158c2d501fa 0x14a44054b4f80fa 0xc9c196842e9017 0x128e18e84a296a3) (w 0x14625a9c4f3157d 0x16fc0274519895e 0x21c62978870809f 0x29e252fc5bf14bd))))) (q (q (q (q (w 0x170c4e24a798512 0x287e2f98a1e938b 0x2832366c5c10d99 0x170452c4a0d802a) (w 0xdb62f6836c94b3 0x1af2462c5ef1189 0x16bc4dc46bd8956 0x27d619589f49373)) (q (w 0x28ba034c58d00d1 0x17ec4634a2f8282 0x2cae2578b2a918f 0x25c253ec5bb14f9) (w 0x17c44c949719126 0x294e2f68a529327 0x28f21e4c5b30791 0xba43fc4a3d8b7e))) (q (q (w 0x2d5e2ca88b296ab 0x1722496c5ed1259 0x17b45244b598bde 0x2d6e2f985cc9493) (w 0x15ca5aec2e90601 0x14744e14b5f8a4e 0x2d8e2fb847296c3 0x28c25b2c2eb0ff1)) (q (w 0x16244664a318bf2 0xb9e1738806919b 0x21a403c58f14b9 0x3b2042c085000e) (w 0xdba043c0eb0012 0x3ae281850500c2 0x2202076c1931419 0xbc440248818b5e)))) (q (q (q (w 0x297617a88e6941b 0x29f2586c24f1619 0x17d41e44a7d8a52 0x2a160078a848793) (w 0x24b25aac5fd16a9 0x149c4ab492d8b56 0x28660b28a1892af 0x2d82521c5871485)) (q (w 0x162c1084b618b5a 0x2d962fe8b648423 0xb9a1c3c5d7070d 0x163452d42e78bfe) (w 0x2ace38b8ab296cf 0x2da651285810ac1 0x2d6a5b5c1ab1321 0x147c3f04b5b85ae))) (q (q (w 0x127449083408fc3 0x12fc4f149218fbe 0x2c5410044bf8072 0x2dbe19388c096db) (w 0x3aa5b8c37706dd 0x12ac5b9c32f095e 0xa1c140887696eb 0x12b4257854296ef)) (q (w 0x1dc419c87b096f3 0x12042bc88c096f7 0x2dbc2734b7d86fe 0x2dbe05d856689cf) (w 0x128a5bfc241158d 0x18a42744b818a02 0x260c3b94b83898a 0x2e163c487630f1e)))))) (q (q (q (q (q (w 0x7725c3c91f0d3d 0x2e26282850300c2 0x110a5c5c3eb0199 0x2e3e2ef8b8d8796) (w 0x2e46282837b0a35 0x44543c015150d 0x2e4e10a8193155e 0x2abc00880150c29)) (q (w 0x1e5c3988281042a 0x4400a867e955f 0xa2c5cac7a30016 0x132a5cbc1c30502) (w 0x128c5c14ad595aa 0x238647088789733 0x27f62a0838513f9 0x2bc25cdc4810bd5))) (q (q (w 0x2de45a24b9d883e 0x2d4a5d0c21d173f 0x2e8e10e8b79168a 0x8740d081c913d5) (w 0x2cb42cf41a1957e 0x178c2ec89eb099a 0x8745bc8aed0e0a 0x2e9617a8abf157a)) (q (w 0x8745bc84e71129 0x80c0eb821d15a2 0x2bb45d281af0062 0x2afc0d0821d16f2) (w 0x1c1c51b86f48343 0x1a0c17a86f305ea 0x9741624aed85ea 0x2afc00780571582)))) (q (q (q (w 0x1bd422589a09583 0x4fc0b486f70e0e 0xbd455e865f1746 0xbd437f8aed1343) (w 0x29cc0e08a6495db 0x1fc0498afb0a8e 0x170c0d08ba305ea 0x2bb40eb82030402)) (q (w 0x151a049c21d157e 0x206c53281c116fa 0xbd402b8ac1150a 0x87410182010b86) (w 0x75c4d0809302ea 0x2af45d18abf15da 0x75c10180930106 0x87455f81a115da))) (q (q (w 0x2ae2049c21d173e 0x13ec2a141a185b2 0x268622a836c9037 0x24c3f482f716ed) (w 0x29962e082c68127 0x171a560c24b1599 0x2bb607f85c788aa 0x2ddc3f446d78dae)) (q (w 0x2df61848b4495f7 0xc2c16381fb1725 0x2e4c18181a09727 0x170456084ab16fa) (w 0xa1c14582810496 0x2d162558b4496fb 0x1e8c3d0856b0f4d 0x20e42b58aac9727))))) (q (q (q (q (w 0x2c00880150cfe 0xa1c5be8b939726 0x2df657d82810516 0x1e5a5cfc0090219) (w 0x178c2ec879d11da 0x1854565862a91db 0x2c00880150cfe 0x2b2c47687a29597)) (q (w 0xa1c14582810126 0x540c248ed96fa 0x2b2e255800b0022 0x23b45bec1ad1705) (w 0x2b2c1458afb0126 0x3b2476c281050e 0x540bf4afb847a 0xf7e1ef857e9747))) (q (q (w 0x2e963df856b0f75 0x1a0a5d3c2f50dfd 0x27dc2384ba985ea 0xecc279813f0bb2) (w 0x5940498b070c72 0x1ff45d481691152 0x27de17a8abf09e6 0x11545d4c2f50de9)) (q (w 0x15ac3824bab93ee 0x2ebe17a8bad8e06 0x29cc165805f0219 0x2ea42ef895094e7) (w 0x25461b08bab13ee 0x1c0a5d8c2f50de5 0x177c17a80ff10d6 0x2ea42e08bab13ee)))) (q (q (q (w 0x21745d34bb3957e 0x2aea5dac50b0a1a 0x2aee3fe829b052a 0x2ec25dbc2f50df9) (w 0x2cb406b83ff0672 0x5bc17a865f0bc6 0x2ee655f84f30ffa 0x2adc1e38937174d)) (q (w 0x2ea45d880ff15d2 0x24dc5dc8bb6926f 0x2eac4fb8569175e 0x2ed42e48bb31576) (w 0x1fa42ef85d912a2 0x1ff40498b07157e 0x103c32f47e99756 0x11c41d9863902d6))) (q (q (w 0x4fc2ec82f508de 0x24c5838abf09e6 0x1fa44548bab0ffa 0xc6419182368767) (w 0x112c4624237863a 0x34e06980048fd3 0xb12454cafb0599 0x81a462c2dd047a)) (q (w 0x92c53249378102 0x27de08482c492a3 0x222a55bc5c30a09 0x1b6a55dc28715be) (w 0x6ac1034ae9882a 0x231608588c4960f 0x2b425d3c05b0fed 0x105452944e789ce))))))) (q (q (q (q (q (q (w 0x27be20a89ee94a7 0x2ea656e8adf1595 0x2eae14d82951595 0x2ebe142828f1595) (w 0x196a5d9c56b16b5 0x2c3378011002a 0x74c2b1465b8cde 0x2c35741d38b82)) (q (w 0x2ed63cc80150022 0x6025dbc0711419 0x64c5dcc0150016 0x2eee13f8265037a) (w 0x1ac25decacb16d1 0x1d9400a80110016 0x1d9c0cd86f2977f 0x2f0e17882b29783))) (q (q (w 0x1a3243ac8750045 0x4e45068bc581fa 0x162c24a8a10978f 0x202e178880a9423) (w 0x2a3a5e4c4d31235 0xd9c3b94a8f85e2 0x16dc45a4bcb8ec6 0x2f160838bc4916b)) (q (w 0x2ae2313c3670c4d 0x164c25b4bcd96f2 0x163c13844b78336 0x74437f4bcf8466) (w 0x2c35b4bd18dd6 0x19a35bc011002a 0x14e096812700a6 0x19825e9c0ff0d09)))) (q (q (q (w 0x35c32f4bd581ae 0x15cc3794bd781c6 0x53432345738dfe 0x4400c4bd98292) (w 0x1ade3c386b697b7 0x4400a800b0c29 0x545564bdd8f2e 0x2f7e20a8810955b)) (q (w 0xe6a54ac2f11529 0x38c1394be180fa 0x2f9619a803a97c7 0x1a3a5f3c14b05f9) (w 0x1bc3f54be9828a 0x23f61e588fc97d7 0x11a5f6c2f10bcd 0x169a023c3570122))) (q (q (w 0x1ea2048c4b1095a 0xe641cb833906ce 0x238c109873486af 0x1ee435d87328427) (w 0x1aec55082fa91c7 0x14bc294876897df 0x8ae0e1822a97e3 0x19c253ec50d14f9)) (q (w 0x23b43874bf38296 0xbb43938bb105e2 0x86c1854bb185ee 0xc6c192897097eb) (w 0xa7c5df4bf7863a 0x92c2b14bf9852e 0xce4295839897f7 0x116422b861c97fb))))) (q (q (q (q (w 0x266620d899888af 0xb225ffc5290bcd 0x2cfc5c14c018486 0x147454a4c03898a) (w 0x301e5488ad4980b 0x1aea604c1bb1235 0x68c1ac4c0b8412 0xbf2606c49d06b3)) (q (w 0xb4c2f98c0f85e2 0x304e59585449823 0x30562f985b117d9 0x305e20184450921) (w 0x123c245845d1621 0x306e514894f1833 0xf4a60ec5f305f9 0x110260fc567144a))) (q (q (w 0x812277c5cf09de 0x2c545314c2180d6 0x37e06f8600962b 0xac62d882f10561) (w 0xbfa611c8090bcd 0xc44f145ff8bfe 0x309e1e08490984b 0x1242614c4dd15d5)) (q (w 0x10842454c2b9622 0xbc445a4c2d931e 0x12342118b10916b 0xb4c60e4c2f8916) (w 0x30c61c18332983b 0x279a619c545113e 0xbc415749e78b7e 0x3f445a42af8466)))) (q (q (q (w 0x36c06f4c3585aa 0x123c22f88f081b7 0x1f40fb40df891a 0x1e403a8604986f) (w 0x2f605e82509873 0x30ca513c3c1144d 0x127456a4c3387c2 0x2c8e1dc8b229877)) (q (w 0x80251cc2f11471 0x7244ed4c3d919e 0x13541df854693b7 0xb4c178893a877f) (w 0x310603e8a0c987f 0x122a270c4e10665 0x5b46174c4391e2 0x117431780de985f))) (q (q (w 0x200444b87a8988b 0x1ed4293876c9003 0x16b42d7877a912f 0x31262d5877e988f) (w 0x312e2c3858d0f81 0x1e0211dca0f0475 0x1e02507c7c50896 0x22b2626c7c50d86)) (q (w 0x7544bb4c4f85ba 0xb22628c5e912ef 0x8a48ac22f122a 0x445734c538faa) (w 0x2bec0c980150016 0x17a417282c895cf 0x31560d68ad485cb 0x315e18783130801)))))) (q (q (q (q (q (w 0x7b462cc2050045 0x7b6104806b032a 0x8ee0bd80ad0475 0x20a262dc4df0a8d) (w 0x100c54f48298416 0x4aa62fc3cb18bb 0x16bc2e64c6180aa 0x16bc6244c638896)) (q (w 0x319616b868a9893 0x24da3ebc3390fad 0x157459e493783ae 0x16544d4455d8ab2) (w 0x1a72634c22f18cf 0x1f452e4c6b9446 0x2c2e10b8b0a98db 0x1e0a635cc6b0f05))) (q (q (w 0x4ea637c7c30b6a 0x2aac09d4c7180de 0x3fc3194c738046 0x31de28e877c98eb) (w 0x1daa635cc6b0e0d 0x1c0263cc5270a3a 0x1c1a63dc6fd09a6 0x31ba63ec3b305ea)) (q (w 0x14b43b34c499892 0x14ac3cb4c6f8a5e 0x12b43a4876513c2 0x215a63fc4ab0656) (w 0x136c26448578bd2 0x320e2f7878c9903 0x32162ca85910df9 0x812643c5230ef9)))) (q (q (q (w 0x2ee2644c217033e 0x10fa5dcc1930022 0x4408643ef87de 0x16e43da4c8b802a) (w 0x16d42a84c8d8b6a 0xa0c5734c8f8796 0xfbc09b4c91851a 0x10d41fe43ef88de)) (q (w 0x1e82649c46f026e 0x16e43c54c959126 0x2ab63d08aac992f 0x17a45658bb90a09) (w 0x1d842dc87689933 0x14bc291876a9937 0x1c9c039863c993b 0x32861068aaa993f))) (q (q (w 0x328e3df844b0ef9 0x329632a844b0c89 0x1ca45558a7b0d0d 0x32a61be83c2994f) (w 0x32ae34b82d70f7d 0x32b634b80ff0ef9 0x144e2f482dd0a25 0x17a45dc8c8b0599)) (q (w 0x32be53d86829917 0xfbe08385bd07dd 0x1bdc3b985330e25 0x32ce26987789963) (w 0x2b162f085dd1589 0x283265ac5b10f05 0xb4c50f82b303d6 0x1a6a0f5c5bd020e))))) (q (q (q (q (w 0x1ca2159c6830b12 0x1c245558cb7941a 0x32ee07186f49973 0x195265ec5af0e0d) (w 0x1f5265fc6450b5e 0xa5c56547d585da 0xc7418b84c29983 0x331636187069987)) (q (w 0xc02253c4a70b91 0x288c34d4cc785da 0x1dec2d9877e9993 0x17a450e4c8d991a) (w 0x332e62485e6943b 0x32aa5cfc007173d 0x179a666c2fd0ff2 0x3b46454ccf9896))) (q (q (w 0xb244e2880e9917 0x545ed49c58bd2 0x98c0764bdb8016 0x1f4424e88a099a3) (w 0x22864c586f28fa3 0x492669c1070dd5 0x16f465a4cd580ca 0x335e22583ee996b)) (q (w 0x151a66cc5af0ee1 0x160c3b64cdb89ae 0x3418b8a8899bb 0xb4c3c14cdf863a) (w 0x20ce65a883299c3 0x7aa671c4030db5 0x51451141eb85da 0x274e0e489d299cb)))) (q (q (q (w 0x339e34583670d29 0x2d623fdc5e90ff5 0x14544f84b598a1a 0x1e0c2dc87b893e3) (w 0x16543eb4c47988e 0x1efc2d7877c8faf 0x1a2c16e8bbe99d3 0x2c00a862c99d7)) (q (w 0x16343d6462d8022 0x543154ced8b22 0x2c82677c0110016 0x112c3bd4cf18466) (w 0x17a45c44cf38f72 0x14bc24a87d699eb 0x33e62dc872899ef 0x1b6267dc50b0d41))) (q (q (w 0x1b6c3944cfd864e 0x3406151872899ff 0x2c82681c1470d0d 0x4bc21f4d05892a) (w 0x2ee2683c3cb0db6 0x162c37e4d09838a 0x16cc3dc4d0b8b1e 0x5460f45b38b56)) (q (w 0x162437a4d0d81da 0x5443194d0f8f02 0x16e43c04d11828e 0x3b460f4d138f6e) (w 0x97c13585609a2b 0x38c3794d178bd2 0x17ec2f887be9a33 0x17a40768bbc8bf7)))))))))) (q (q (q (q (q (w 0x1c1c2c487c4977b 0x347603e870e9a37 0x1c4268fc58b0f51 0x1f0a690c68514f6) (w 0x1c7a691c5b70b62 0x348e69187230b56 0x349637585890e41 0x17a43fd8b731771)) (q (w 0x16bc3bc4b739596 0x2e442ab82cc9a4f 0x34a60a1868e8aaf 0x432695c5870edd) (w 0x198a42bc2c910ae 0x1baa696c153029a 0x324a697c6f50b7a 0x3452649c40f01ae))) (q (q (w 0x2ad268ac0151596 0x51c32b4ab5802a 0x1e746774d31829a 0x221603e888499df) (w 0x1c8253bc5b914ed 0x2ad2699c781020e 0x19245ed4ab58eee 0x4ec037863a9a6b)) (q (w 0x199c55289249a6f 0x329445e8ca2954b 0x328e207867a917b 0x252269cc92d0efd) (w 0x5343184d3b81ae 0x16443bc4d3d82a2 0x35062c887b09a7f 0x1a6a6a1c5870f01)))) (q (q (q (w 0x24b45564d458b0e 0x35262c387bc9a8f 0x48c09483e90199 0x1c3c4a4876087d3) (w 0x16660b285989a97 0x242a6a6c8a51a95 0x266c3d84d4f805e 0x1b6c3dd499b8ef2)) (q (w 0x112c4634d518efa 0x353617b8d4c918f 0x354e39181070f05 0x351e3648d471729) (w 0x35562c185850f59 0x1df26abc58b0f81 0x1eea6acc71d141a 0x1ee26adc7bf125a))) (q (q (w 0x1eba6aec72303a2 0x1ef26aacd551aae 0x32342f34d579ab6 0x1eec2c187bc9ab7) (w 0x337666e876e9abf 0x35863b3858b0ed9 0x2f0a6b1c1db0a11 0x2c5d14d6583a2)) (q (w 0x1d825d1c0110326 0x49a6b3c70f0b7a 0x135c5684d6982ca 0x2f6a6b6c2231ad7) (w 0x5460a886490526 0x257e4af89490d19 0x1b2247cc8f90ced 0x18b25edcaad0b56))))) (q (q (q (w 0x29cc284462d8d22 0x35be2c8869294e7 0x1efa6b8c40f0cc1 0x1c82231c65508c6) (w 0x1984391871f12ce 0x1cc3b7496785e2 0x9c0234d738ca6 0x11e2e08bfa804f)) (q (w 0xad2109c1e90425 0xbc44dc42b585e2 0x2c6e1958b1a9373 0xc7a4b2c5c112c9) (w 0x170c5d3431f8b82 0x255e2dc8956974f 0x18324cfc32f133d 0xc8459c460d85ea))) (w 0x2f8e2ca8be29673 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,125356406538375),(8,125356406538379),(10,125356406538387),(12,657604719695413264),(15,4353927045738278764551),(17,11677450286),(18,247615514018881117783767400471),(19,114910240563337),(21,900812295659192457),(35,1099011913835569335),(36,515043509127709532471063355532),(39,1094504467595583690),(41,66498447197151379519078544),(44,96768768655499),(45,1126029114626662539),(52,63228026224710),(66,11678122127),(67,12215058583),(72,16711983320),(73,16174817343),(88,8117414157133615882380),(90,619028659481759488027248484486),(94,950361788171845811),(105,123615100178949695544115210),(109,14351864157160289263626),(111,616563056637872157411526312093),(117,1126029664987136204),(118,125356406628520),(135,12483526811),(136,16644014199),(154,409845160223096846),(168,7121199901311589163041),(188,2170465435547780508135207559380998),(190,53331817324569),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,11693407061300033432589942695273096705749320957986),(196,873791246241448070),(197,873797843311214726),(201,13087703208),(206,10846928735012546469894),(208,68915893012529460567990440),(212,4612235510914348630090),(217,819750800968704134),(218,1094498417932353582),(219,1035927981128999046),(223,109962371203209),(229,70427603630808318149271692),(231,2028466290842674116885172300431366),(233,73753441168057331587858579),(238,102266259726474),(239,128655344124075),(240,128654538793098),(241,128655344099466),(242,1053944579064422538),(243,1085494518957547718),(245,4612095881731566329888),(246,34088149114895),(264,576523981403512894),(265,1080969473349263407),(277,131954281685166),(283,131957167513787),(284,11289668611578937106450),(285,282270278373146871828672757766),(296,837769598330101906),(297,1089973376620331187),(298,1089971177462849682),(299,1089973376486105234),(337,409861654910779406),(343,4501523500931586908202),(344,68723436568605),(345,1116992773615968284),(346,549471593488007194),(370,67404698835511979269128346),(371,5050916748228279694518374927654944),(375,4353697344013394558998),(399,1121529911972421813),(415,15436677319),(416,13423403142),(417,15436669062),(423,1094503917571219657),(427,70730646445175705273229326),(428,1121523315976298665),(437,269902967976462551764787347462),(438,563016481593065532),(439,13691871370),(441,8301953677456122576942),(445,1126029114627170474),(451,2535603294400293739227754827317336),(473,12214837311),(479,1085494517279621265),(484,4612231017211802509404),(488,16242082003),(489,14228807826),(490,16242073746),(495,134706416476340),(500,465519862336850895076083253388),(503,38689205310399630901993504),(520,1085496168560591049),(530,119309226336310),(534,9187568547375831818456),(552,63228093358154),(555,123315045737123898500644930),(557,15033663581),(560,15034196124),(561,72540862415699907367862304),(566,132506722107561),(570,4169401060405654323217),(587,194620672491619),(588,194621209362531),(589,4612231017210728341529),(591,123158255747118),(592,16242229475),(593,16242262243),(595,4722929499901061275740),(602,4353927054535982596175),(603,4058752127206894788655),(607,128106460790951),(616,4722929486155488034848),(624,72846377841457033391915177),(626,75264635363109006095352008),(627,74962293214232306819399848),(628,1117024664621220008),(631,2596457951153420675193134142283802),(633,102816552321087),(635,1818747),(648,4612230989720588869664),(649,9039909001651069100186),(651,16108069098),(652,15906717917),(653,16108069068),(665,50031738937376),(683,619044075315340146425090883738),(686,1121529913650340019),(696,876498424405501562999670620242),(697,70728875557744629156069390),(700,16309379294),(702,136355885498548),(703,134706416484532),(704,136355885252788),(716,1085473625686122641),(729,15704481907),(739,563013181447053338),(741,38690238463189494776291388),(744,4612194984015730270287),(765,16107184225),(767,3578961118364319481888),(768,14351864145614343323654),(769,36876480744838482845556778),(770,14942159955973048975366),(771,132506990485703),(772,1013431976714641568),(773,38690238436167345779466269),(774,30238516133913),(775,3285287),(778,1035908187906162790),(779,2028448957264014187361744988487686),(780,9224453029973129404618),(781,74962366992199753001500882),(782,15052993570294320398402),(783,4722915988552020713534),(784,1089951383434608754),(787,481935743771074619),(788,127008761258150),(789,1080944184179867760),(790,98967322066972),(791,8892357587952331268290),(794,15705358563),(795,1085497268072095913),(813,98967322034200),(831,1116972981198831736),(847,1126034063570518228),(848,1121528814205984976),(850,819735405792378934),(852,837749804301860922),(854,864771402066083904),(855,1053922586415644778),(856,80273610948686),(858,80273610948698),(859,123157383282784),(861,68723839295536),(862,9224462037722206527627),(864,436892598725197841),(865,563003285842886688),(866,53331012018201),(868,12080971900),(870,1094477525197996179),(873,453136230334535913870138818642),(875,783695062357098525),(876,614091710584585833374241325254),(877,63228026224662),(878,619043469044415206315850285190),(995,508960089509019718),(996,15435964527),(997,531485236149411907),(998,1026942225639678146),(999,4464621033075656900687),(1000,1094506666081501295),(1001,4058562945784431853585),(1002,576496489585704977),(1003,4058747620859092328495),(1004,409861654910861334),(1005,1126002723125698587),(1006,1008908577555570715),(1007,1094503917638443206),(1008,544997684231815238),(1009,105565331505215),(1010,119303521828929),(1011,126456320278555),(1012,4612194984015663161404),(1013,35736275566606),(1014,4722915986902954598462),(1015,137454793089219),(1016,74962256293719262832951494),(1017,576527280542384183),(1018,14564352151),(1019,1058448728514674830),(1020,4722875425365827117088),(1021,1058470172212674698),(1022,12886392895),(1023,15704998011),(1024,131957100691567),(1025,16644882551),(1026,409861654910861326),(1027,616564265231199967617458257975),(1028,16644489335),(1029,481917598943272974),(1030,123158188392481),(1031,8965991420966902775942),(1032,63228026224665),(1033,16645005524),(1034,102266796662930),(1035,4722911483303327227992),(1036,563016481458937944),(1037,8892389116999019921579),(1038,279253415614423054),(1039,53330005139470),(1040,14564253830),(1041,517964540789874717),(1042,68725986828347),(1043,1044962122311065775),(1044,4722659249833927507985),(1045,105565331054656),(1046,4722659249834732945440),(1047,8892344075504450085024),(1048,14942407690241203339330),(1049,1523835),(1050,15033958529),(1051,707150362641645626),(1052,80273610948732),(1053,12214829175),(1054,1040432131183337622),(1055,1117015865104736310),(1056,136354475204704),(1057,1085497266528592033),(1058,869293696008290350),(1059,14315123807345938333762),(1060,136351925067834),(1061,1013429225385042039),(1062,105560700477504),(1063,131954281144384),(1064,8228094636420488282251),(1065,1126033512875180210),(1066,137455262802098),(1067,75566091820550744108662930),(1068,1058448728581857446),(1069,508960090113040416),(1070,1062978718233223343),(1071,1117025761380720704),(1072,1116998272918937664),(1073,133053792837696),(1074,131953610055734),(1075,9224466540772346970290),(1076,136352327803005),(1077,549502382632558618),(1078,16644833409),(1079,1085494517078286505),(1080,1121524411997741135),(1081,131951596937240),(1082,12483674158),(1083,98967724818478),(1084,1044962120432017583),(1085,1040432130981970062),(1086,133056342835283),(1087,85766269542459),(1088,68725584314397),(1089,1130509072136298560),(1090,355818458577109017),(1091,1053928081825734717),(1092,105564794118208),(1093,12886327359),(1094,15503745190),(1095,544757697290793403921059741836),(1096,123155772080155),(1097,137455262802130),(1098,74962293209726508034556072),(1099,133056611369071),(1100,1035913683047768091),(1101,1035930179346415643),(1102,9224241334399477915818),(1103,132505715417264),(1104,100060792881178),(1105,576527830231138366),(1106,355818458577109014),(1107,1053965469784858720),(1108,75566276283485682016780442),(1109,16108069073),(1110,100067639099446),(1111,531458844581478425),(1112,562985691710226461),(1113,576527280676700185),(1114,517946946456313882),(1115,37783433377478385054007338),(1116,132506856063145),(1117,1035927975893524519),(1118,8855085727059481919520),(1119,38690238463189494776291420),(1120,15906717900),(1121,137451504312474),(1122,6899906541816393212043),(1123,4612194978517702271008),(1124,806209208646557718),(1125,851250702679785504),(1126,69823804902845402390650902),(1127,797207507151339552),(1128,33249260347934903093248014),(1129,1126029114626760843),(1130,1058448728581857422),(1131,531458844581576729),(1132,96218677321870),(1133,58336906516558436010918024),(1134,136355885252797),(1135,133049028091982),(1136,571988146730213142436894392408),(1137,1053947873034985520),(1138,576527280676601881),(1139,34088551710734),(1140,126455515504774),(1141,7084252354570109820987),(1142,869297544701141038),(1143,74962293209726508034818248),(1144,9187505493132019597506),(1145,37783433413511580656353362),(1146,15772401851),(1147,1085495067505336481),(1148,599208922918198908311254663192),(1149,33248374904215516744073233),(1150,36876591452328370083684407),(1151,864791196027125912),(1152,8375371309099063795786),(1153,1121528813870399686),(1154,4722897966455654572094),(1155,106115020226720),(1156,1121529363693240532),(1157,1094477526070509718),(1158,8302034751048058667164),(1159,9150598492535645274264),(1160,9224466514380846350490),(1161,35667111987164161644027926),(1162,619026542606899267359222423584),(1163,7822338328240803946633),(1164,1116994972370542650),(1165,8560329705972183711912),(1166,481941791085035599),(1167,1126033512673812693),(1168,1094503917638443208),(1169,136905573990569),(1170,34087008157721),(1171,1094498968359362743),(1172,562985691509047322),(1173,8302034753246612430993),(1174,563016481593212990),(1175,4612217503663067455550),(1176,517964540789874714),(1177,32437740740633),(1178,127007620407462),(1179,8670811983992216232071),(1180,436899747295928352),(1181,544971293200973856),(1182,9187573055923462873301),(1183,4501537040870949789758),(1184,85222352937094),(1185,563012083009732682),(1186,1121528813870252208),(1187,32437740716054),(1188,50031738748950),(1189,1013431976244936864),(1190,247615513981974117185715519494),(1191,8412728726838417309849),(1192,1094478076094898346),(1193,481935743771074589),(1194,8892384613399460028624),(1195,481939042305957930),(1196,8523422681736645271719),(1197,1126034609567867050),(1198,355818457570426897),(1199,85765866651670),(1200,16309272763),(1201,702645114417455128),(1202,1099011914909311159),(1203,9150675033934543986751),(1204,75566792792319196128297106),(1205,1126029114626883659),(1206,531473139239411737),(1207,64874877435929),(1208,9224489063168194805970),(1209,545000430795694102),(1210,4722915986902283313214),(1211,9224218816400803995787),(1212,9224241334399142174874),(1213,495449290626908177),(1214,355818457570394129),(1215,85216312164377),(1216,355820106837835793),(1217,517970588104065103),(1218,5906153527),(1219,4501419935183594283037),(1220,549489738181656635),(1221,3691249690),(1222,1826913),(1223,596756016009306079611418329248),(1224,8929061901822569136274),(1225,563003284097818649),(1226,1085494518957400233),(1227,4722929497701635047483),(1228,4722911471756173189152),(1229,8486078790740300464160),(1230,1094478076094660755),(1231,72846451646454874102145218),(1232,4612231017210325729309),(1233,9187577559523492823249),(1234,7121294492848293650486),(1235,64874877435926),(1236,7919296562),(1237,4722929497701635285054),(1238,819708464737247286),(1239,75264524655623515829674192),(1240,8375353294700285845574),(1241,8523413676186859257991),(1242,576527829895536702),(1243,128655075172406),(1244,562999985160208413),(1245,531473140044718105),(1246,4501537042520553046107),(1247,9224218816400803971211),(1248,4612235507614068727858),(1249,4612235522460697346110),(1250,4929207432910592668744105266987142),(1251,9224430485583491883162),(1252,8375371313497647243346),(1253,1044962122311344322),(1254,75264561580636860640370904),(1255,35667554925223303713710159),(1256,576527830633791550),(1257,15503999145),(1258,136904701657257),(1259,1121530463808970968),(1260,4612231007314720849945),(1261,127008761110697),(1262,1121523315976364201),(1263,9224493566767821938869),(1264,1044962122311205058),(1265,1049465169229701254),(1266,64876689539127),(1267,1094503917571096746),(1268,562999986166915101),(1269,8892375581457703624870),(1270,4462655053787590042416666524139660),(1271,544999334170386457),(1272,1085496716571312273),(1273,495439944778072081),(1274,1121529364297220297),(1275,6936818042713054355603),(1276,9187568545176003158217),(1277,4612231017211802476632),(1278,1085496168627699853),(1279,576527829895200823),(1280,128654538793115),(1281,4501487489178541875226),(1282,414381199000559645),(1283,1085496168560664777),(1284,355818457570418705),(1285,75566497644411818020651146),(1286,50031738748942),(1287,136347495702621),(1288,517972787999858767),(1289,4722897970854976249918),(1290,9224466514930870706330),(1291,1085489020191482032),(1292,66498631687124958158471313),(1293,75264524655621866092437712),(1294,8228090130622240235674),(1295,562985691509030944),(1296,8412728729037172129949),(1297,50031470313501),(1298,1126033512673747122),(1299,8892344075504718160017),(1300,1013431975707648145),(1301,66497229585940075653529739),(1302,78619242397722),(1303,50031940050969),(1304,72846488431799445993537568),(1305,9187573055923462799573),(1306,2028448958170856148560897942634506),(1307,563008783400951837),(1308,576523981604839483),(1309,1126002723327918234),(1310,8966198612941531087050),(1311,35738288865305),(1312,792729752825897095),(1313,8120844313),(1314,576529479901274137),(1315,1085463728873414798),(1316,4612231017210325770269),(1317,4722915986902954401854),(1318,1126033512673779925),(1319,2028466290842674116884622544617478),(1320,7158129430352400441490),(1321,68727597850649),(1322,9224430486133851676826),(1323,247615514018881117783767400466),(1324,1121529913046163637),(1325,4722897970854976380990),(1326,3691249678),(1327,1094503917571219669),(1328,14564352146),(1329,1040428282691272873),(1330,1094478076094857386),(1331,4722897970854976012347),(1332,34086605496337),(1333,8633913992245169733770),(1334,616566986015765833424005963970),(1335,1085463728604979342),(1336,1044962122311000233),(1337,75566534713545849337888924),(1338,544755278406032920444406988938),(1339,481935743771074586),(1340,12953264182),(1341,409861653098897422),(1342,4612194984015730008111),(1343,70126220825188147512401942),(1344,105565801308316),(1345,75566829861463123251609746),(1346,75566792792319196463841419),(1347,564559297458000803707709636742),(1348,8523413684433464967302),(1349,75566534713553545852207242),(1350,75564136312516954435280947),(1351,4501487472134567903279),(1352,127008760782983),(1353,1121528813870399654),(1354,563014832191553595),(1355,1126036812416835810),(1356,9664061455),(1357,69520614073150672412409991),(1358,4722875425365692899360),(1359,5906251831),(1360,131950053392449),(1361,4353710854812276670489),(1362,6862891440529941708832),(1363,1080966175620202523),(1364,12214788186),(1365,105557411618831),(1366,133052987932786),(1367,8486326529956726489152),(1368,564559297937638673671957897362),(1369,102266662355002),(1370,12080971866),(1371,1062978719843836074),(1372,1026919682899566760),(1373,100616723832895),(1374,1253439),(1375,12483739711),(1376,9224489063168194601143),(1377,75565021909394468820607146),(1378,522480786143404082),(1379,105565197238336),(1380,58035339234529919429312576),(1381,15235186856),(1382,1126036262593773746),(1383,15906717905),(1384,132506856521904),(1385,864749957629435968),(1386,127008760971398),(1387,1094503917571063974),(1388,1035933472713662528),(1389,1094503917638443174),(1390,137451504312490),(1391,11745444009),(1392,14832787602),(1393,9224471048769349501074),(1394,1089950282781990928),(1395,8412557571359268733078),(1396,544998782937538582),(1397,72846340947976033335263408),(1398,68727195000861),(1399,1058470169796796554),(1400,66528238829631),(1401,619043166554678860181641838738),(1402,100062470922294),(1403,247615513981987629636415406086),(1404,1040455770549117063),(1405,1026923531660058792),(1406,122608097337514),(1407,9224430507025579335855),(1408,36876296268389995665547306),(1409,68915893012529460567990442),(1410,14832705692),(1411,824254950485901447),(1412,129205167055017),(1413,96218610016391),(1414,1099011912359174291),(1415,9261310487122358526118),(1416,8412728724089973784721),(1417,96768768532615),(1418,70730683680984159992750246),(1419,128655344132265),(1420,65289410570967669760229521),(1421,1085496168560730313),(1422,1121528814205984944),(1423,596756016009306079611686912194),(1424,4501537041969656324146),(1425,8892357580805304238225),(1426,8523413671788208767118),(1427,116562394153159),(1428,1040455772226904243),(1429,72846525446946367144100034),(1430,1116992773347287094),(1431,1117024664621293736),(1432,136354475475033),(1433,131955691233424),(1434,1053910488633172043),(1435,1053965468308422745),(1436,72846193360510994770821273),(1437,1085491219280551951),(1438,1121530463943221474),(1439,128104850071694),(1440,1121528814071316649),(1441,136904902713450),(1442,1022423230567547055),(1443,8634098642579342352551),(1444,1080963972637270070),(1445,7121262966551994310710),(1446,9224430497679931949226),(1447,100059182391311),(1448,123159866613912),(1449,12215124031),(1450,508942495712141344),(1451,576527280541982745),(1452,4612235521361185693788),(1453,4612235521359776063517),(1454,576496490122706976),(1455,481935193277063182),(1456,563014832191529022),(1457,544988887132012576),(1458,62126769430560),(1459,576523981604872254),(1460,9224489063168194543794),(1461,73146875099735434166681735),(1462,1053944579198673062),(1463,9224466535820987424915),(1464,14027415690),(1465,1058468520059535498),(1466,16779141349),(1467,106115154427950),(1468,16175112368),(1469,15436054599),(1470,74962256293718160435437736),(1471,8965982411568625025088),(1472,138004951490731),(1473,9150666051479267508390),(1474,1089997568694026328),(1475,1126034063570518237),(1476,9224435015574619635886),(1477,1103480874954039442),(1478,549502382565310490),(1479,517963989893242906),(1480,1126031864010391722),(1481,1117025760575815797),(1482,136351522816120),(1483,106115154452600),(1484,74962330121231253187657894),(1485,137454054678689),(1486,544999333096316953),(1487,10470252679),(1488,132504104657071),(1489,125356406538407),(1490,1090003059340124272),(1491,8670987630975357599883),(1492,1126024713963167914),(1493,16711966913),(1494,9150675031733708955702),(1495,16711966903),(1496,639039),(1497,37783433413509929845137437),(1498,128654941421674),(1499,409871000759697425),(1500,125356406562984),(1501,68915745411550324989280394),(1502,9150679560628680949928),(1503,12080971854),(1504,1035927975088218151),(1505,549472143847800858),(1506,10469466139),(1507,702595630689943566),(1508,75264524642109965081100456),(1509,123152483745867),(1510,1085466478055383208),(1511,517948045967941654),(1512,8633913996085943459883),(1513,837755298705260571),(1514,102264782405655),(1515,12215058455),(1516,123154966257689),(1517,133052987932795),(1518,126455918166118),(1519,66528171745305),(1520,495439394686681135),(1521,4161200166),(1522,6124994650490130194503),(1523,576496490592567321),(1524,1008892084880941089),(1525,292759816449998865),(1526,576527830432464955),(1527,8854729923445251334192),(1528,15704383535),(1529,1035911484024561697),(1530,869298093920878737),(1531,137455598461123),(1532,16711360590),(1534,56630218186766),(1535,4722915986902551609391),(1536,9224218816401206624403),(1537,74962256293718159898493070),(1538,563014832191529019),(1539,127008760971407),(1540,70126220951324129169359015),(1541,97315168198715),(1542,9187573052624927580329),(1543,576496490458341408),(1544,68723839295520),(1545,596758131924678838390158278832),(1546,563014831989858363),(1547,1013424276105830489),(1548,564568668182813981154997411985),(1549,564568668182714883271296229521),(1550,562985691710447648),(1551,1126033512673460370),(1552,96768768655375),(1553,9150404786069051392062),(1554,1049465169229701263),(1555,8892344074404938121361),(1556,616566985757479882396976824496),(1557,564568668109027014758045581457),(1558,616566985757479887895810031776),(1559,68917073752787108832157841),(1560,8744783633163631526082),(1561,72846193342493847952310448),(1562,563013179299782685),(1563,4058639514674678546470),(1564,14942159963120948363279),(1565,1094503917570801798),(1566,52896777248792998891208736),(1567,563016478237351968),(1568,409871000759820320),(1569,616563056637872164009267445920),(1570,5050916747325275241643025536123037),(1571,1917051),(1572,1982587),(1573,16644980855),(1574,1116958684795830304),(1575,6973711533059362496566),(1576,8228094636420488208523),(1577,6420043434141516300305),(1578,1040455771018879110),(1579,7919394838),(1580,792724803412279342),(1581,1121528812326486185),(1582,14563295287),(1583,119304729878583),(1584,66497856824778177679360139),(1585,4722929496601251242044),(1586,702630266581557309),(1587,450610),(1588,1466423),(1589,100066028126240),(1590,43434400669728),(1591,15435948079),(1592,279249017567887377),(1593,7084333385828163387414),(1594,702640712814125072),(1595,131948845293658),(1596,16107036779),(1597,9187527987483609186358),(1598,1491007),(1599,1876079),(1600,1121523314097201318),(1601,1080987064529297504),(1602,15436529783),(1603,131948845154351),(1604,824254950418817166),(1605,8412719703144877326492),(1606,16242262139),(1607,531488535422394418),(1608,1026923531659845782),(1609,38689980096168724839792665),(1610,137454323122290),(1611,1053965466362183771),(1612,8707921674062632747176),(1613,15704481870),(1614,16107036719),(1615,864770297587687439),(1616,864753254150823951),(1617,83571206004825),(1618,79171347521552),(1619,7084252321034870841376),(1620,1008927826593251472),(1621,1080949679992610877),(1622,131951865233435),(1623,55011880586478279404552206),(1624,1008908583326973984),(1625,1121528814003601498),(1626,1007675),(1627,864726316786909198),(1628,864793387331870752),(1629,12214550551),(1630,100063813263414),(1631,9664684048),(1632,136904432746649),(1633,15571148995),(1634,6715051742027816812576),(1635,70373106647072),(1636,9150287688078612422688),(1637,1089941486487584830),(1638,72541305137525238454935584),(1639,9150675002046693621822),(1640,134705476690088),(1641,837769592356388891),(1642,66498483964537087903039633),(1643,38690238350585756773736480),(1644,8255135822),(1645,1085494517749383337),(1646,136355683164238),(1647,127006680727726),(1648,49482385825851),(1649,119304729878550),(1650,50032141590557),(1651,1053928080819183644),(1652,16107135088),(1653,851283145185148956),(1654,16242229367),(1655,131953476305008),(1656,36876591447815424607477815),(1657,128649974784093),(1658,8707921672963121168558),(1659,4243233078743476396079),(1660,105561371533376),(1661,1121528813870252141),(1662,614091710584585833374241366214),(1663,864754356279836694),(1664,7083837988769439596558),(1665,864776896872185889),(1666,36876591447820373215371314),(1667,4501523518525920706593),(1668,1049464069583937707),(1669,126456051982451),(1670,9224466536923720482984),(1671,136351656632410),(1672,85771571437601),(1673,136355146326136),(1674,1126033512807694504),(1675,1094498969231794357),(1676,12214452247),(1677,136351656673399),(1678,102258474082319),(1679,1053968764628787306),(1680,6862891391050576035854),(1681,16241868923),(1682,1116994974384054330),(1683,126452226809958),(1684,1008892084880678929),(1685,16643973198),(1686,105563317608481),(1687,102266796204086),(1688,85772108308513),(1689,136351925075995),(1690,98967321968656),(1691,56220363553628550863257622),(1692,8928787148156680486974),(1693,50031738748953),(1694,83572548182049),(1695,15436013658),(1696,15436054647),(1697,16643973210),(1698,136349911801884),(1699,9150675030637082951742),(1700,136355548946544),(1701,102259816136726),(1702,102257735761942),(1703,8965959893569615552647),(1704,1090003058735906838),(1705,12483264539),(1706,136355684073591),(1707,9150675063618673688638),(1708,1080966172666757134),(1709,8929278044364891603006),(1710,1053944575707963435),(1711,1117025764601946224),(1712,133056342974542),(1713,9224430507025579335819),(1714,4501487472134567878682),(1715,12483256398),(1716,66498041368780108440174737),(1717,1085496168560328873),(1718,1085496168560468137),(1719,126454307151900),(1720,837753100084912186),(1721,1116971880478531599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9a459c5871165 0x14ac3eb42e985d2 0x22565bc88948faf 0x23b24fcc32b13f1) (w 0x170456048ed85ee 0x2f9e2c488ae9583 0x2f1a47ec5b511f9 0xbc45f74bc785e2)) (q (w 0x74e12781d297df 0x30a2547c5bb151d 0x57c60d4bfb8652 0x20a60a788289837) (w 0x33c25f5c14f17d5 0x17dc2ce4c298b6a 0x35d617582fa99e3 0x9d26bbc5ed0b35))) (q (q (w 0x175417e4d7985e6 0x13be2d684ee9af7 0x61a2d6c5ab1385 0x16fc2af41878bfa) (w 0xc8c4cf49c3893a 0x2ce61958b38933f 0x2f3a5f1c2f517c5 0x17dc4cc4bcf85e2)) (q (w 0x26662f88c628bef 0x23f21a9c35313f1 0xc845fd48fd8b2a 0x221617b88848643) (w 0xe1a4fcc5951851 0x17e45ae43878bba 0x2fee5bc8c3296bb 0x35ea452c2f71149)))) (q (q (q (w 0x16d46834c298bc6 0xb1c25780ec9867 0x2aca282c89d0a0a 0xbc45ff489d97da) (w 0x341e5598bb518c7 0x2e526bdc5870ca5 0x1cc5fe4d7d8b0e 0x1ec42e386929aff)) (q (w 0x1c4a2e3c89b0ef2 0x157a44dc7731292 0x252c2184d818636 0xb544d04431891e) (w 0x2e4c4598b949b07 0x40434e48b38cb6 0x1c4422a86849b0b 0x348c625889c9b0f))) (q (q (w 0xa1c14088b2913b 0x19140a486689167 0x362e0a486329b13 0x196a6c6c2871139) (w 0xb645ca4d8f97be 0x258c0a08d8a9b23 0x122c211898e92c7 0xa2c14488b29b17)) (q (w 0x364e19c87789167 0x1c626cac3ff0db6 0x1c8438e8919102e 0x365e1d78bfc902f) (w 0x1ffc1408d7d1a0d 0x22cc143857912c2 0x341e1408ab29167 0x4400a817f15a9))))) (q (q (q (q (w 0x2b2c6ccc1930016 0x367620a86729b37 0x60a6cfc19f10b1 0x27ec3c44da18492) (w 0x27ee3c9878f0f1a 0x116c09f846f1709 0x2e925c2c2891662 0x11d65788ae508ea)) (q (w 0x2bc65c98b9d0cb5 0x34e223ac8bd08e9 0x27ec23a84630d86 0x31343c844639002) (w 0x2e140b2846308eb 0x2df409f82891662 0x22cc24f82870946 0x170c0eb850488c7))) (q (q (w 0x22f628f899a8a0b 0x22f433a80d71aa1 0x2cc4691813f199e 0x266e2068712917b) (w 0x1f243d5852b0ed5 0x75c11b8ac293f7 0x2e1647a8712846f 0xbc45c288f512cd)) (q (w 0x170c11b49678512 0x1e2428f892c846f 0x22f43c9878f0f1a 0xc2411b828912ce) (w 0x11d4459849f08c6 0x8de09f82891662 0x2e0c28083090401 0x8dc23ac1ad0bd6)))) (q (q (q (w 0xa1c459849f08c6 0x118e2b589ee846f 0x1b9c37486df0cba 0x179a280c6e50dc6) (w 0x20046468c4b11da 0x1c7423187188cbb 0x118e33087230e3e 0x312c4008c8d17da)) (q (w 0x1c84499869a8dbf 0x4fc32e86df0cf2 0x197611b816f02d2 0x1b7e28288ed0045) (w 0x1eb2231c4630e41 0x171e69187ed0b8e 0x193c33a8aa714d1 0x118c62582f10b8e))) (q (q (w 0x22cc250865d0dbe 0x5c40b78169050e 0x1b5c3404463846e 0x128c5be86e50dd2) (w 0x23d423a88748b8f 0x8dc0b484630b8e 0x2e4211bc2871166 0x33ba231c5c303ae)) (q (w 0x2ed45c986c90b96 0x11d664682cf05b2 0x1ec211bc305046d 0x22522e3c7b90a4a) (w 0x14ac3b144e789ce 0x14ac3b845cb8f12 0x1a062518a908cbb 0x22cc0498ba10045)))))) (q (q (q (q (q (w 0x2bc435b4237846e 0xa045cb88011a8e 0x141610a84a10a0a 0x141423ac46308e9) (w 0x351a282c4a1042a 0x1adc5ca880115e2 0x14144838463050e 0x141624f82890942)) (q (w 0x2c3c36bc1c91705 0x6b444685eb0946 0x8dc28286df91ea 0x33ba282c8b3093e) (w 0xa04557889d0a3e 0x2b2a3f6c21505f2 0x225610a8b7d0502 0x22766888d290c8d))) (q (q (w 0xb8e48382e30615 0x2ae23f6c8950fd9 0x2df445ec51f0f2e 0xa1c5a28d8d19de) (w 0x127c28287ed120e 0x140224fc2371166 0x105440c45019166 0x2abc422865b19de)) (q (w 0x85417c8281172e 0xf2210ac8b30a02 0x1ba41b98609088a 0x1b8437286e30dce) (w 0x243c10a88f50dbe 0xa2424f82371166 0x2ddc5a28474842b 0x22cc10a830b050e)))) (q (q (q (w 0x1fb443a4215846e 0x33ba1b9c8b3042a 0x21d41438d8d117a 0xdcc48388b3042a) (w 0x2e0410043c9846e 0xf245be81ad0bd6 0x85443a8373050e 0x241c5e642159166)) (q (w 0xa1c5bb8373843a 0x22cc11b82150793 0x8de2bc8800842b 0x179c40182f1102d) (w 0x200c4b084f70512 0x10343c94237846e 0x127e0d68b6c88eb 0x21d42bc8237112a))) (q (q (w 0x8de10a88b312c2 0x2b4427381c116d9 0x1c6c29287188a03 0x21d410e85008a0b) (w 0x8dc2bc88b312c2 0x25243c04501842a 0x21d410e849e8c13 0x15e4459850112c2)) (q (w 0x1a3a10ac215046e 0x52432942378282 0x1b7e22587788a03 0x1f4a1c3c44b070d) (w 0x50434c420f841e 0x1f440546e18cee 0x1c440a081348dc7 0x8e209ac6850cc2))))) (q (q (q (q (w 0x15be2a9854f0ade 0x1ec2373c5270ecd 0x147c38c465d8cba 0x147c3c446e98e3a) (w 0x2ba438847ed8f1a 0x205e2db871c9017 0x290a40cc99b0e41 0x16ec3c54845878e)) (q (w 0x41c3b948958e26 0x22f60808a769167 0x3a400b80b30169 0x67c02c490f9626) (w 0x5660ac863c9267 0x259e0f88ca103ed 0x19824ccc2d31331 0x242a4cdc70902b6))) (q (q (w 0x33e439948e991d2 0xb24124818093df 0x1f643b04aa78596 0x5643314aaf8e1e) (w 0x1aa42de86b482b3 0x1c242de872895e3 0x2dde0a98d02968b 0x1cc25c2c1530e4d)) (q (w 0x280c3934b9382a6 0x2d125cbc7330e52 0x17044884b9d82a6 0x1cc429287329223) (w 0x291e03f8a469743 0x24ca5e6c2d31851 0x1b0c39149338432 0x8640cf82009853)))) (q (q (q (w 0x26fe4df8aa6989b 0x2a9e38c852b0e1d 0x1ea2650cad90e4d 0x14ac3b446e78dce) (w 0xf4a373c6e70a4a 0x2e45b74ccf8176 0x5740ad86308173 0x125624a88f296df)) (q (w 0x2ee267cc14b0ccd 0x8141038d038386 0x12b425785409a23 0x34e609f8a1e9a53) (w 0x351e0bf81891705 0x35460c8818f0541 0x2d024e5c4d31395 0x2f2426984c50376))) (q (q (w 0x27542bd82a09793 0xf9c2b24d8d93ae 0x3645e74da387ba 0xc6c00b8a829b4b) (w 0x162437f4da7863a 0x17d42f687be9b53 0x1dc453b87829b57 0x36143c14dad8f72)) (q (w 0x31e429087b29b0b 0x17b42f787bc9b5f 0x36ce2f482151b63 0x36d60a781450c65) (w 0x1f6409d80710c89 0x1c432a47d9955e 0x34f45ec866a955f 0x2e165c2876297b3))))))) (q (q (q (q (q (q (w 0x1e2c69ec1530e65 0x1dcc0a987289b6f 0x1cac0a5866a9b73 0x5143464d2d9a5a) (w 0x1a1c0a086629b77 0x36fe0a586569b7b 0x1c926d4cda90f6d 0xbc44d54dc18296)) (q (w 0x371653b87329b87 0x275a6e3c0d51291 0x55c3234dc98aee 0x1cca0abcb6f0cd6) (w 0x1d825b7c7270a4e 0x127a6e5c77b0a4e 0xdf450b449f843e 0x1c9c295873086fb))) (q (q (w 0x1d842958778942f 0x1d8c53b878a9b9b 0x26942cc86389b9f 0x374e11389069ba3) (w 0x161639c85850e61 0x31e663c8daf0ed1 0x13926d7c3bd091d 0x17cc39a44e58122)) (q (w 0x2edc32a4dd58bde 0x37660a78bb69baf 0x36fa6d5cdab0f89 0xa645654dbf828a) (w 0x53c3214ddb8526 0x310443a4ddd8e4e 0x12b448d48758552 0x1a3a620c4ab031e)))) (q (q (q (w 0x2fa4395468f917a 0x149c3c54b7796ee 0x87c1df4be98ec6 0x37862de89889bbf) (w 0x1e2c3b9868f0ec5 0x55c0ac872a8d1f 0x1dbc2fa876a82af 0x36be0b88dae82b3)) (q (w 0x378e09f8bf517b1 0x1cea0b2c16517e9 0x17e643487c50bf2 0x1dc2434cdbf1b79) (w 0x254c3dc4c6598ca 0x2a6410981f29b7b 0x1a740a2873a9b7f 0x379e62385e69bcb))) (q (q (w 0x199a6d5cdb11b55 0x1a726d8c68b0282 0x18326dec7711b7a 0x1a6c382860d81fe) (w 0x17cc3944de98cf2 0x2d543834deb8f06 0x18e26f6c73b0f7e 0x3b26f7c64b0336)) (q (w 0x25dc36e4df1848a 0x37c66f882c88dbb 0x29024d7cd29135d 0x203c5054a41835e) (w 0x17408481809be7 0x1c4a6fac951142a 0x1dc26fbc70902a6 0x6126fcc7630be2))))) (q (q (q (q (w 0x68c6404dfb8212 0x4240c082c69903 0x25dc36e8dfd901e 0x25de0858dfa8dbb) (w 0x1ac26fdc1bd0991 0x37f26ffc10b0212 0x2a8439d4dfd8216 0x7540c04aa19baa)) (q (w 0x8241678ac29bab 0x53c4ae4e0185fa 0x17ec64187929c07 0x320e038863a8bf7) (w 0x1a42702c07d0271 0x38041804e07828a 0x38260a987909c03 0x19a2705c1530ded))) (q (q (w 0x18e2706c6730b72 0x137c2a04e0f92ba 0x384e3f587269c23 0x385650a805d12a1) (w 0x4fc24783c11b69 0x237e46f876e9c2f 0x38662c4858f0f81 0x386438185830e09)) (q (w 0x1dbc29387b69c33 0x1dc429387b89c37 0x11041c484709c3b 0x17a456e8ae68713) (w 0xbc5834ae795be 0x387e2f887c2960f 0x2ab2710cbd7026d 0x17cc39b829b052a)))) (q (q (q (w 0x34440114e238f86 0x389e10180229c4b 0x3602714c0fd0271 0x70c47f4d81863a) (w 0x134c2a38bab175e 0x150247fc5150c6a 0x23c447f8e2b8b4a 0x224c2b1855f0c5e)) (q (w 0xff2449cd810856 0x100c1458bd70baa 0x26ec37648ff8856 0x1c1a716c5d50cc6) (w 0x38b42f9867b1376 0x100c5d58baf0baa 0x224e44983c70856 0x18bc33788d70df5))) (q (q (w 0x1bb246bc5d90baa 0x19ea4ddc7070be6 0x1cc2716c6630be6 0x1a7a717c7b10be6) (w 0x121c47b48939126 0x5c46b848c91ef 0x10ac2d2881511ee 0x23fc1e38565045e)) (q (w 0x16fc2f486350516 0x272a40ac8930b82 0x35b414a8acb0326 0x205644985bf102a) (w 0x235e48183171395 0x23de18e84ab0c5d 0x23fe3d385f30e5d 0x240e3af85f30e49)))))) (q (q (q (q (q (w 0x9742b283c707f1 0x169457581c3158e 0x23fc48184030baa 0x272e31a85f31942) (w 0x1c9c46b83671201 0x1ccc4e586a10a16 0x16fc2eb85d30be6 0x23fc481862f1bd6)) (q (w 0x17642ea8a7e9203 0x2ec0958d849397 0x15941e38a610886 0x26ec06c89cb0c6a) (w 0x99412e8267050a 0x16940e189fd0d92 0xd9c2e087230ba6 0x37ac2df87b90ee2))) (q (q (w 0x151a4e5c42b0cf6 0x1b8c0da45a58b4a 0xcc01c800714d6 0x169410489cb1042) (w 0x16fc3dc862f0ee2 0x23fc48189010e46 0x109c44985c1102a 0x2f5c1ff41b58b46)) (q (w 0x20565eb813a8b4b 0x1952449c36713d1 0x327c2f9877100e6 0x4c2bb8b729203) (w 0x124447b862f0d3e 0x272e2df80910916 0x36042b3857701d9 0x27a62df831d0636)))) (q (q (q (w 0x29fe04883090641 0x29fc19985151085 0x16fc4e58b9b13d2 0x3432421c29b0122) (w 0x2b2a4e5c69f0aee 0x17a44e586351b92 0x15dc0c949e9963e 0x6253fc29b1b02)) (q (w 0x4fc0b8810712ba 0x170424587430e1a 0x5c39f8a7f0bd2 0x17644f4800d0026) (w 0x6d4421829b0122 0x244481862e8033 0x3452421c019036a 0x13742d385770386))) (q (q (w 0x272a4f4c0910642 0x24457581c31596 0x6448185770b42 0xce41cd4a7f836a) (w 0x1dc42f98726963f 0x2f5c1e384009737 0x2ebc12e82970ac6 0x124c25a4c999932)) (q (w 0x169c34f8e2f099a 0x175c2ea8a7f13ae 0x17a40da80191736 0x660da88430912) (w 0xce42eb85d51361 0x26ec1488e2c836b 0x100425ac0e301ae 0xce40da855f078e))))) (q (q (q (q (w 0x17a42ea8b9b1c5e 0x210c14a8d149087 0x24f419884890bd2 0x15d42d384cd1246) (w 0x3452421c0190842 0x4d253fc3310bd2 0x1704552895f1906 0x4fc0b48bd70bd6)) (q (w 0xa741458a7f0916 0xf0449185d9052a 0x6421085751086 0x4ec4a48c82826b) (w 0x4fc2ec84b512c2 0x2e6c1e084210916 0x388c00c8843026a 0x210e71181351bd6))) (q (q (w 0x175c2ea89b10abd 0xf1c2ba85a7099a 0x210c2f484b50802 0x4d45cd8e2f0672) (w 0x175400c893d0842 0x6d448f40199c46 0x18d209ac5e908ca 0x17a42ea869f1932)) (q (w 0x1a1a0dac383065a 0x36f42f9873312a6 0x15dc0da44659736 0xde470885031596) (w 0x37aa0dac5e90706 0x111409a81b508ca 0x2e6c717833911fe 0x15042ba8c30826b)))) (q (q (q (w 0x134c09a41b58b4e 0x27a451081b5099a 0x388c2f4847908ee 0x4d647f89030032) (w 0x175c2ea89b1123d 0x4d609a85ea836b 0x17cc6d68d850e45 0x1c2445e87268abf)) (q (w 0x17042af87330d0e 0x388c51081350b7e 0x23fc4818019088a 0x16fc4aa41359bd6) (w 0x1ee22afc4dd13d2 0x157c09a48438be6 0x4d647f80191c46 0x4d447883831c55))) (q (q (w 0x4d647f89030032 0x133471785bf0369 0xce423285750b4e 0x28845cd893d1c5e) (w 0x4d41dd84830c5e 0x642228e231bd6 0x152209ac8ff1206 0x4ea0dac1c30a32)) (q (w 0x176409d4465819e 0x641dd855e917b 0xdf22afce230122 0x2884199890d0612) (w 0x2b2c07681931b46 0x157c14d80910bd2 0x388c00c8135052a 0xa5414d80911a2a)))))))) (q (q (q (q (q (q (q (w 0x3482184ce23026a 0x11dc2f5437d978e 0x286a2afc0190612 0x388c2af85bf1a52) (w 0x6600c83090906 0x2ae2184c33907fd 0x2de42afc29b052a 0xed429c80ea921b)) (q (w 0x804612820292a7 0x4dc4a48bd29363 0x286e05b83d493d3 0x1bc09b8c750c89) (w 0x5a409f88bd0bb2 0x5bc1458bd702e2 0x243245ec5d90046 0x22f645e890d843a))) (q (q (w 0xa5467785ef0d91 0x25f43b54a7f8536 0x29ce0eb8a7297a7 0x492612cc1b0d31) (w 0x107430e4c3180c6 0x9a415044198832 0x1c40a4813a883b 0x3266035813a98eb)) (q (w 0x1c0a64fc06b0fd5 0x2ab2690c595050a 0x34842ca8703051e 0x276c6cf84a29a43) (w 0x6b413f8afb0386 0x34866908c4a9b3f 0x1f0a6d1cbfb091d 0x1f41cc4dbd8896)))) (q (q (q (w 0xe7c22484709c23 0x1fae06787ea873f 0x3a24fbc24913ed 0x185a711c007001e) (w 0x151a053c3d9014e 0x148c2f343d989ba 0x38ae29785e68c2f 0x236c5564e318eda)) (q (w 0x2ab246dc2df0236 0x1cdc719c2990526 0x53433b4e3582a6 0xc0c0914e359c6a) (w 0x36bc510408d811a 0x47404e4daf8916 0x25e04b812c813b 0xbdc71bc07d0279))) (q (q (w 0x1db45fa86e51c73 0x71c5564bf5827e 0x3ec5fa82df11b6 0x2f9431048db827e) (w 0x94c0de80bf130a 0x18c04a82df155a 0xf941ed81251ad2 0x100c2468b111432)) (q (w 0x1f042fa82150e06 0x28a409f8daf11e2 0x38d43c787a10eae 0x86c30b86e48c43) (w 0x28841ad8c490142 0x2d4c46d86210906 0x34842fa8215010e 0x23c43e0867701ae))))) (q (q (q (q (w 0x1e3c514813f1b5e 0x120e3d087571c6a 0xf04050835b0861 0x23c424187bb044e) (w 0x1e3c514813f1b5e 0x120e3d087571c6a 0x89c1e08bfb0919 0x28c090830a8c43)) (q (w 0x286607d813c91b7 0x8845568267011a 0x10c4246835b11b6 0x1ac5a9867701ae) (w 0x1eec2fa82150906 0x36bc47887c10c42 0x38d43c78a29027e 0x492046c7a10eae))) (q (q (w 0x23c3e683e51432 0x120c035808d1622 0x8545a9867701ae 0x1f0431087bb0bea) (w 0x1d5c5148daf11e2 0x4fc71a878f0f42 0x8866908e30811b 0x19dc04681490ca1)) (q (w 0x41c3bf408d8dc2 0x236719808c86b7 0x1944046814f0e6d 0x1cdc0a28c248907) (w 0x1e842418757011a 0x28a241ce350f1e 0x3de032812501ee 0x19da2facc9d0bcd)))) (q (q (q (w 0x23439b84830296 0x120e1418aac811b 0x1242310c2eb127d 0x5b60b686e1929e) (w 0x83a310c5230c41 0x2e5a107c2f70a46 0x178c20085df0266 0x1ca2099c33909d6)) (q (w 0x9a44b287371022 0x222c3fb86350ffa 0x2af433182f10e12 0x1f36445872f1a22) (w 0x105439c82851a21 0x1ff4445872f0f9a 0x1cca3e6cabd0cc6 0x170c39b83c7092a))) (q (q (w 0x230c39c8b0d017e 0xa14134826704ca 0x1ff412485e30bbe 0x2b6224ac2f10e12) (w 0x198a46dc33510f2 0x2d4e31e893f8292 0x1cda5cbc3cb0801 0xbc43848b0d171e)) (q (w 0x1f325c7c0fb0e52 0x9fc017803711c2 0xd9c5c786ad0356 0x75439c8733082a) (w 0xa1413488c303ae 0x176411e8add04ca 0x222c17887090bc6 0x1ca45d885e90ffa)))))) (q (q (q (q (q (w 0x1f365638abd0cc6 0x236c39c80d712e5 0x2af40e4828f0cc6 0x222c3e68bb10bc6) (w 0x2b4c1cb47cd8ffa 0x231456343af875e 0x4ca462c2f10e12 0x1f342f548db8796)) (q (w 0x1ca44d0868691c3 0xb0c24a873a92e7 0xbc43848ac911c2 0x222c0d68731033e) (w 0x2bb434344958ffa 0x17044fb87370e52 0x165c1538add04ca 0x2af43fe82f10e12))) (q (q (w 0x1ce41428ac68b2f 0x5fc24a873b0b2e 0x1c9413f81ab033e 0x1cca24ac7fd1116) (w 0x1c241e5813315de 0x1284394872705e2 0x92c39b888b0e62 0x4ce17887090ffa)) (q (w 0x17ac68885c30d01 0x92439281830266 0x1254125823d04ee 0x1c2444587fd0f9a) (w 0x1ca2099c72f05e2 0x1cbc6cf873111b6 0x1c9c3fe82f10e12 0x16a0c1c7371116)))) (q (q (q (w 0x367c39984a10b86 0x222c099872f0306 0x60e17887090ffa 0x1256142828f158d) (w 0x1ff402b89110305 0xbc4384813303aa 0x28dc39341839116 0x1ff439d88c50d0e)) (q (w 0x7540c188d90b2f 0x222c17887090266 0x2b7456346818e52 0x236434087330b86) (w 0x1c2409981d50306 0x2b1a099c88b05e2 0x170c0eb8add1576 0x1ff444582f10e12))) (q (q (w 0xb141328ac68307 0x1ca42cb86ad0166 0xbc43848b071576 0x1ff409982791116) (w 0x1cda0c1c1830e66 0x1cec4ce8739148a 0x17645648265050a 0x1c243fe8abd0cc6)) (q (w 0x4cc059888b05e2 0x178c44183fc8b2f 0x4cc06782f10e12 0x17ac55e8663082a) (w 0x165c14786818e72 0x4cc3e6802f0d5a 0x1c240c181d50ffa 0x1a020c1c88b05e2))))) (q (q (q (q (w 0x1cbc0c18d11050a 0x4cc13d87cd1116 0xcd420041338ffa 0x165e2e189c68307) (w 0x132a340c49312ad 0x263439547cd835a 0x2bbc6288a728ffb 0x37f44e248838bd2)) (q (w 0x6c44d9488b8bd2 0x137c0e18542918b 0x11b626f846c91b3 0x236e19a84c315b1) (w 0x151c1e08c750c79 0x1c9c2ec84df0386 0x137e550883501ae 0x17e426f829f0cc5))) (q (q (w 0xf2c2ea840089bf 0x134c6508729026a 0x12d441a8aa10bf2 0x115443548e18bf2) (w 0xf2c46d840092af 0x1ca42ea87370946 0x2b1a4c6c8e10e4e 0x263453685a704d2)) (q (w 0x17e409a854b096a 0x20d4392872f1542 0x2e3226fc8e109be 0x27244ea48e186ce) (w 0x275a4c6c5d50ba6 0x4da4cec4d314da 0x176434e8145096a 0x26862fc84df0be6)))) (q (q (q (w 0x19ea25ac4b50bf1 0x309a4d9c42b147e 0x4f4038865502ce 0x26cc4fa84b51442) (w 0x240c3b885d91342 0x1efc09a854b11fe 0x17cc41a85f90bfa 0x2dec20049a189be)) (q (w 0x1efc2ea89d71367 0x26ca4e2c7830796 0x1b224d9c5f30baa 0x15a428989b3131a) (w 0x4d41e584b5138a 0x3ec2fc85fd0f7e 0x41c39180ff0d3a 0x17cc41a87831342))) (q (q (w 0x204433d44b589be 0x4d425a84030856 0x17f43df87830bf2 0x12d641a84df0be6) (w 0x38b420188110269 0x20d455085f90856 0xde41b744df9bd6 0x1c242f9872286f3)) (q (w 0xf2c50286868a27 0x20d42fc8aa1026a 0x17cc502869c931b 0x4d46f583cb131a) (w 0x263641a85f91542 0x11144c688f50a25 0x20d426f84b50912 0x26362e18d628a27))))))) (q (q (q (q (q (q (w 0x28824d0c5d513c9 0x1224481851313ea 0x4d42a588ff096a 0x17e455084df106a) (w 0x284442187328a27 0x38bc5cd8955099a 0x23fc25a8489139a 0x137c41a81350a96)) (q (w 0x12d628985f91542 0x2e6c289cbfd1c5d 0x2782421c06b073a 0x26ce4eb85691392) (w 0x4d42ea85d31086 0x12d41dd84df0bf2 0x210e41a89031542 0x4d442183cb1bd5))) (q (q (w 0x210e41a85f91542 0x1ac42184d30a25 0x12d41ce8b9b0bf2 0x2c54345139542) (w 0x24041cc48438022 0xa3c14288430046 0x17642eb89a11376 0x23fc481839d1736)) (q (w 0xf2c28984b50782 0x17e455081351bd6 0x134c4d94513906a 0xf2c28983391c5e) (w 0x4d42ea85d31bd6 0xeec5cd84df0bf2 0x20d44818aa1096a 0x12d629986ec826b)))) (q (q (q (w 0x8cc63344df8e12 0x17e647e871c8a27 0x29d241ac2330e39 0x134c66148ff801e) (w 0x240e00483409203 0xffa4d0c14b1109 0x209c01149b39942 0xad611982b49377)) (q (w 0x2bca4e2c36708a1 0x18ba4e3c00f00c2 0x17544e749e58962 0x330c4f049cf8bae) (w 0x1d32508c4d313ef 0xbb40994a45923a 0x2a1e09a85e694e7 0x257e4af89e90e21))) (q (q (w 0x3aa3f1c7e30045 0x299a4f4c50306ee 0x349c3d84a6785e2 0x2aee69585e69543) (w 0x1b542648a410681 0x1dc255ecc9d13f6 0x34ac564c7611356 0x70c55e815982b2)) (q (w 0xca45d881c9037a 0x2ec40ac4abd9666 0x2b4e0eb8e0082b3 0x2b660d68be30de5) (w 0x1d82579c19513f6 0x240c4c84b8f99b2 0x1bcc0d68879126a 0x130a481c0cf01c6))))) (q (q (q (q (w 0x1fda5cdc9e1069a 0x13041a683410066 0x130457984c88983 0x2cbc5cd8c9d0daa) (w 0x2f964fd8c790e7e 0x1db443c89f90de5 0x2f9438789030306 0x124c24e876d0796)) (q (w 0x1d8439f8b2f1736 0x1b544fd8c791a56 0x237c2a74903993a 0x13c249876d0796) (w 0xf141bf837713d2 0x2af40d18b11126a 0x31e44fd86d51206 0x1cfc2f485dd193a))) (q (q (w 0x56469587610eca 0x240e5d885e6809f 0x324255ec19515b1 0x204c0234ad981ca) (w 0x11c4ff86f297cb 0x1a2c0a18a2297eb 0x345c0d180109447 0x12743fd8883174e)) (q (w 0x37fc454488383ae 0x75c3b28217126e 0x2e9c6ee8e12974f 0x80403585e90512) (w 0x3fc09e4ba783ae 0x1ac3b08ba70d16 0x2e9c06786d2974f 0x21ec0d68c070926)))) (q (q (q (w 0x1b4e3b083cb03ae 0x124c5908a191519 0x34ac3fb806b180e 0x38c2f481d70eda) (w 0x199c3698af30de6 0x1d94441876d17be 0x34ac3b787611762 0x1b544fd8c790bba)) (q (w 0x305a369c159193a 0x4dc36d8989027e 0x26265d883cb020e 0x2c92546c0e30ec2) (w 0x2af4579cb83180e 0x1bcc546876d093a 0x27ec63c85dd009e 0x1c3c0ac8c9d0daa))) (q (q (w 0x26243b64a8d8da6 0x3b24c4c761093a 0x9fc333825d051a 0x2bcc4c480cf01ae) (w 0x1b4c3878a8d035a 0x327463c89fb0daa 0x1d9402781590bba 0x56645589e8809f)) (q (w 0x179c369c5ef0ee1 0x2626369876a8dab 0x2a3663c849d13f5 0x249437982910ccd) (w 0x2efa55ec14b1316 0x2e0e14d8b25852a 0x2fe43338abd0e4e 0x1c3c083804f1762)))))) (q (q (q (q (q (w 0x1f244814abd8ec2 0x13a3e4c7670b22 0x1f243b549039706 0x1b4e3b58b8f0da6) (w 0x10ac36d80d70ccd 0x124c40347c98806 0x1bcc07181830986 0x16342da842b0522)) (q (w 0x201e3b0876d0796 0x1db42c681830985 0x1db42c685691392 0x60c3e485a68307) (w 0xf2c403866701ae 0x13c3b0876d0b6a 0x74c53041838da6 0x1bcc19a804710f2))) (q (q (w 0x74e2018a9f07f6 0x31e40e983c717e9 0x168c333892101ae 0x2af45d8842b084e) (w 0x26240278b8f0da6 0x10dc51f41d38306 0x22fc48189430e4e 0x2e3c3b08bb10ed6)) (q (w 0x1dc42d385691312 0x1da4249804f03a6 0xfee0c186d3093a 0x17a417e87db147d) (w 0x10cc20044c38296 0x6542648943066a 0x38c2ca8be3117e 0xfec33382910de6)))) (q (q (q (w 0x1dac249849d0ed2 0x26245c786d30ec2 0x74c3b885a70ad2 0x2efa1fdc04f0306) (w 0x169c2bb83fb13a6 0x1b4c027818303a6 0x16542fa80228307 0xa1456e86f303ae)) (q (w 0xfee0a2868a83a7 0x1d842d781d3177d 0x13c3b587710bde 0x60c0e485e91762) (w 0x165436a4183957a 0x326c5d8876b0de6 0x2a1a0e9c18318f2 0x92c26144338516))) (q (q (w 0x199c219858d1a42 0xa2c14881350e4e 0x60c64d8c7903a6 0x13e5d8804f157a) (w 0xe6a0c1c3f7026d 0x179a0e9c13d07ea 0x2e460f43f794e6 0x16d65398a868867)) (q (w 0x158a2facae90e41 0x97e2f4826b04be 0xbc455f82871a0d 0x1b4c4768c7c8da7) (w 0x34544518aac8dab 0x16bc67785ef0a42 0x33b42f347c9956a 0xcc425689e10d3e))))) (q (q (q (q (w 0x16bc3e4832b0962 0x2b2c0c985210bde 0x195a3e4ccef156a 0x5c40b786331412) (w 0xe3c20047db827e 0x5921c7c443027a 0x170450a416585b6 0x8745818ac2900f)) (q (w 0xf405048a383ae 0xa640d0403d8102 0x5b408e88c2917f 0x117c66a48ed80ca) (w 0x2ce45108d8a9207 0xd9c293897a9313 0x1941dc80a292f7 0x27860e180a08773))) (q (q (w 0x2982165c2db0595 0xcc1a04a15961a 0x107620e85a694c3 0x282a55ec1ed04e5) (w 0x10cc1644abf845e 0x10ce2e082451a2e 0x246a561c0fb1185 0x170c58784a3037a)) (q (w 0x2c3e28e85e69607 0x2982569c5c315a5 0x336c10284c7069a 0x26221a6c4d70346) (w 0x914571498982c6 0xb1a571cb0d0b82 0x1102500c2c91402 0x18d2276c5cf09da)))) (q (q (q (w 0xc7a59cc2c703ae 0x28566e48577142a 0x21bc102893514c1 0x2ae2437cab9168e) (w 0x13cc3754a6185ba 0x102c30e44f385e2 0xe8430e4405880a 0x1b6c37a43a1874e)) (q (w 0x102e681830a874f 0x2a1a53bc45514ed 0x16c42e74a8785f2 0x25341fc4b8385a6) (w 0x2c0e2e08b02974f 0x306a5fac49d0ff5 0x8443d94bf98bd2 0x67c1328cee8423))) (q (q (w 0x33bc1408a7297f7 0xa146ab4c17833e 0x170c4008c1719de 0x67c3aa89bf100e) (w 0x26fe5fd81ad0356 0x309609a828b1b55 0x309e084810b0c55 0x1eec2e18c250421)) (q (w 0x1eac02e8951058e 0x1ef45d28b5a8423 0x9a41428735161a 0x115434b87bf0502) (w 0x844315877d19d2 0x6b43ce8afb19de 0x1a5c5fd87bf033e 0x305c0d589bf184e))))))))) (q (q (q (q (q (q (q (q (w 0x99456f8cee833f 0x26fe14582148423 0x193c39a814f0601 0x80403f82091562) (w 0x3c3ce8755040e 0x67c0ea827f047a 0x26fc5394b5b984a 0x2d6c10885d910a2)) (q (w 0x2ae2108c19f03aa 0x92411e8ab1050e 0x1d54539827f10a3 0x21424dfc19f0f3a) (w 0x30f2428c7550f3a 0x193c0a78135137e 0x8f40cf8d110102 0x844124862b0f3a))) (q (q (w 0x296a108c8510e6a 0x8440eb87b318f2 0x214409a89bf0f76 0x8460cf890b1abe) (w 0x844428c28f19dd 0xa346774211847a 0x84413f49bf8506 0x3264688419f833e)) (q (w 0x52c53980cf0f3a 0x9ec14387350cea 0x8464df8cef033e 0x75c2e08b991001) (w 0x17944678201121e 0x8b2487c6750296 0x296e02c820700fe 0x9ec4874ab183aa)))) (q (q (q (w 0x9940c689bf033e 0x8441408735026a 0x16a44bf88c2833f 0x3524539814b0b6a) (w 0x8441408735033e 0x21420cfc9bf0cea 0x1ca20cfc19f050a 0x115434a42119b76)) (q (w 0x51434d427b8f72 0x23452e48518e72 0x41c38e490f8e06 0x163c5f6497f8efa) (w 0xcf619e84c6937f 0x25b2263c21914c5 0xe4c1ff496d882a 0x1eec00c87c096b7))) (q (q (w 0x2c625ccc5ef0bda 0x6ec3fb4b1982be 0x102a5fdc1d70406 0xfac07c4c1784ba) (w 0xa341418ab4987b 0xa1c1408ab498a3 0x12de26784b698fb 0x25a04ec1190139)) (q (w 0x103423940978132 0x46617b813a8133 0x133e11e8c4d01d9 0x562626ca731b7d) (w 0x34143b341598bd2 0x31243b0876d0ed2 0x5343384c9999da 0x16346904c9b8f12))))) (q (q (q (q (w 0x28a40b38c4299ab 0xce45cb4a299442 0x310e67f8736972f 0x133a5a6c3771699) (w 0x2a6409e44cf83aa 0x340e175813299b3 0x1d82682c1350bce 0x332a683cd950db6)) (q (w 0xbdc7024d1799aa 0x1cd465582fe9a4f 0x1cc4414864a9a57 0x14bc4da4829826a) (w 0x1d942628bdb17ba 0x29cc09a84ab095a 0xa2c539802301da 0x92c11e828f04ee))) (q (q (w 0x34a423e83c29abf 0x133c195832f0122 0x133e6af81d5148e 0x63c14582771561) (w 0x9e613c81d515ce 0x179c26285910f2d 0x21dc5398523095a 0x2ebc67780ed17b6)) (q (w 0x92c147828b184a 0x198a13bc277047a 0x9e413b4877910a 0x75c55b4277899e) (w 0x133e2f48b8684f3 0x1c4a523cd3b0f01 0x2912347c45b0d1e 0x60c4404ab19986)))) (q (q (q (w 0x1caa0c1ca7301fe 0x18bc31e872712f6 0x25ee392872f1646 0x112c02383ef0e11) (w 0x15d4519872b07b6 0x1cd4350897b127a 0x143628581350a1a 0x34324bdcaab1419)) (q (w 0x16fc24e89dd13be 0x29cc286873313bb 0x1bb42c3873919aa 0x1644398872f0b2a) (w 0x1ce44ee8cd48a1b 0x1cbc2ca86ed0b0e 0x13d24eec5910e62 0x1c9a4efc5db0bc2))) (q (q (w 0x21ec0e689df06ce 0x1cc42ca86ed0e66 0x25ec3678a2d0b22 0xa1468a497b820e) (w 0x1c242e0872f051e 0x1bb428689dd12f6 0x33542ca8a730e72 0x383c379450d8b0e)) (q (w 0x27763fc802292f7 0x170452c83591a19 0x28b62e886fe93bf 0x17042f586f31106) (w 0x165437d8c8519aa 0x22b46278a14956f 0x1c0463d8ad10432 0x277c249849d156e)))))) (q (q (q (q (q (w 0x161c382859119aa 0x277e2ca86fb190a 0x1c1426988cf15a1 0x321466a849d0b0e) (w 0x1fe43804a158b2a 0x34523fcc595142a 0x8c3fc8a5913aa 0x1c1466a85c113be)) (q (w 0x165437d8c850b0e 0x277e0b380a08ff3 0x1fe62ca87f90d05 0x18d40d688cf0409) (w 0x204c14789ca919f 0x28564b28a250962 0x25da55bc24b0b82 0x1fdc2cb8d6f0356))) (q (q (w 0x335412588cf093a 0x12745d78802919f 0x232c5004ae799aa 0x170403588cf15ce) (w 0x25da467ccd50496 0x2ebc3d7869b0362 0x335455b85870b22 0x28043f5890a9403)) (q (w 0x233e66a8ab7119e 0x28060de88c31771 0x1fe446788cb100d 0x60c66a8a73026a) (w 0x2ebc39047f98a1a 0x1fe42ca86eb0b0e 0x26541428ab29197 0x1c7441389dc919f)))) (q (q (q (w 0x1c842c88719119e 0x233e2ca86eb0b0e 0xa1446784db1565 0x1bac38c87211196) (w 0x165453981350ff2 0x143628685870b22 0x178e08385e31249 0x200c2f182910ce1)) (q (w 0x1d522f1c591190a 0xbd409e47f99202 0x178e2f18d3e9197 0x2832467c0fb0249) (w 0x17b436449958292 0xa04573cb9513bb 0x1f0e5cc87c2970f 0x1dba10ac86d0429))) (q (q (w 0xa1c5df4b998bda 0x27746c84bdb8502 0xdc48549dd85b2 0xc46a74c258072) (w 0x214e565885298f7 0x92c2e089111402 0x249a686c265037a 0x249e0c081850636)) (q (w 0x92c13f8d0d100d 0x13862708aea9a1b 0x2ee269dc4af1771 0x1034678485390a6) (w 0x1c242dd87329a7f 0x1a1c0a1863c9a9f 0x325c3b94d5f9b6a 0x24e0498a72992f))))) (q (q (q (q (w 0x38524cfc32d133d 0x170c52a4d638b82 0x22f645e813494ab 0xc8257fc5c315fd) (w 0x17f454e43218656 0x35a62978e10953b 0x28fa6c8ca7f0269 0x59c4814d9585da)) (q (w 0x2f862978be09207 0x1b726cfc2f11c51 0x17046fa46dd8b82 0x36d62e08df09b5f) (w 0x25524cec9011339 0x34a447749559a52 0x10b6048842c91df 0x23426ddc2f703e5))) (q (q (w 0xbd409b48d18a5a 0x6d60e481b49b7f 0x31c2509c58d1425 0x330c5cd42f785ee) (w 0x37ae0c988429737 0xc224e3c05f138d 0x327462643098b22 0xfbe17883ee989b)) (q (w 0x259a649c14d1925 0x17046f949679a06 0x17f62fe82fc9be3 0x228a07bc15f01ed) (w 0x8641a648a38b86 0x34ae09a8d2a869b 0x31ca175c2eb1999 0x175c1c44c738266)))) (q (q (q (w 0x130e17684c28713 0xbfa666c5271355 0x36aa17fc2f9026a 0x277409a4d919b22) (w 0xbce17988d093bb 0x259a2f9c5f31705 0x2ec455248d18a46 0x2a962c68ccc92cf)) (q (w 0x25125c1ca430cf5 0x1d42567cb1d159e 0x1c12666c7430b72 0x8246104df39316) (w 0x37d603981f69843 0x1f6a10ac4670429 0x18ca3edc6d502d2 0x1912517c631145e))) (q (q (w 0x1f6a504c6691412 0x1f6e36a813f14f6 0x2f6c5048a2f00e2 0x5c40b4816f027e) (w 0x1e0210ac2150daa 0x1f1434d87b7146e 0x37f6038813c945f 0x383e3c085ed0f05)) (q (w 0x384e32a85ed0ca5 0xe626c7cd8f1569 0x2e521abc3571b26 0x19a26c9c281050e) (w 0x1f6c5044e1581ae 0x4fc0b786d502e2 0x363e6c78aac8fb7 0x2c07680e904fd))))))) (q (q (q (q (q (q (w 0x1c8a00ac0151746 0x1a6a074c7210bda 0x383c0808d850bda 0x35f46e18ab29b0b) (w 0xa1c1408c7d0d92 0x2f6c10a83c90a5e 0x2b2c55b8d8e842b 0x85414382811b26)) (q (w 0x8561438b870512 0x17a45b98b750021 0x36cc36a87c88513 0xa1c10a8bdb0d92) (w 0x161c54a42158502 0xa1e08885e68503 0x132a1e4c1cd12d5 0xbc43ec47c99702))) (q (q (w 0x1e4c2d8871285e3 0x25ae5e589f28fb3 0x2dc210ac28b0429 0x25ac323428b80be) (w 0x1c624b5c78b0ec6 0x1b0a4f9c5910bc6 0x112c3344a95881e 0x11cc238840f1946)) (q (w 0x266e4cd8712956f 0x8de69882370cd5 0x2fea36ac6d514e5 0x326a5b9caef00b6) (w 0x2e1e3c48b930532 0x3aa5e5c34d0511 0x34242a0451b8a36 0xdec28a89e90a8a)))) (q (q (q (w 0x19a406a86f497b7 0x326e6a98dac98fb 0x1e0c391807d1009 0x16242f348058ee2) (w 0x1d84083870e9a13 0x280e0838a029a63 0x44a6c7c5e91721 0x371c333411380ae)) (q (w 0x36b606a8dbe9b27 0x36ce004800f0105 0x3fc3414e29819a 0x2cd659a87829c5b) (w 0x1ce2717c0d51149 0x18243904e319c12 0x215e2f488568c13 0x29ca1f1c3e30b01))) (q (q (w 0x164c38c46d38da6 0x364c38745938dd6 0xdf26c9c7610de6 0xb4c174437d8da6) (w 0x1bcc38787270cce 0x13ec4d84e33826a 0x1c224d8c5450a8e 0x1ca4393863d176e)) (q (w 0x38ee2258770976f 0x2fea71ec07d0ed5 0x38fe09d802300d6 0x2c5631a8b471629) (w 0x91416c8b0d10ad 0x1a1416b872290af 0x32f445d487f90fe 0x4aa45dcaa10336))))) (q (q (q (q (w 0x1d82028c0510226 0x86407641139c76 0x1dbc29587ae961b 0x32f61498bd8968f) (w 0x140e2818d3b0a11 0x1cc2694cd291311 0x1ec271dc7350a3e 0x1bf2720c7bf0a3e)) (q (w 0x2f5c4524e4381c6 0x1c242db87369c8b 0x1ddc2de87168b6f 0x392643f82fc9c8f) (w 0x140e24e89d50a05 0x2a5a62dc21918b5 0x2bd47214a978aee 0xfe61fe83f9153e))) (q (q (w 0x1c9a52dc1d914b5 0x254254fc7310612 0x28a257acd6303c2 0x138206fc0df077a) (w 0xf041dc816d08ba 0x14ac33343b98082 0x1c7428e871a9453 0x392e13380f89ac7)) (q (w 0x393607f81070d09 0x1c42727c86b0e3d 0x232a726cbc51c9a 0x221471f4e5181c6) (w 0x1a2c16887269c7f 0x1de43e787809ca7 0x1ac03e8e269cab 0x1a240a287249c4f)))) (q (q (q (w 0x86443785469caf 0x1b9c01184d714e2 0x5b2437c18d17e2 0x38c4bd4e598782) (w 0x124c4fc497b826e 0x35a419a8dfa9cb7 0x88c66d84d7073a 0x1b4e369895e9bf7)) (q (w 0x31e24afcb4b0c71 0x161c5f6486f90de 0x1df46ec864e9cbb 0x18e272fc71d0e6a) (w 0x1912730c6ed029e 0x2ed2731c729029e 0x39965df82890a4e 0xfb2733c1c90991))) (q (q (w 0x286e06480f91436 0x331a669ccd30de9 0x4d4109864f029e 0x39646af4e698e6a) (w 0x21dc3934e6b90d2 0x3096612834090ef 0x32ea736c1a71ccd 0x1f445280e3195e)) (q (w 0x1a5467286fe995f 0x29ec52e868299cb 0x39c60a286969cdf 0x16e41b381d30885) (w 0x1c9a2dcc07d14e6 0x4d46074cf999f2 0x1c8410a873905a2 0x1c8407e8df30d36)))))) (q (q (q (q (q (w 0x152c4fa40fd8d36 0x934059883c85a3 0x39ce6b68aca9be7 0x4d418086bb1335) (w 0x39d64c586f69337 0x1cc2053c34b014d 0xd2e0998135136a 0xe6c1d48af70801)) (q (w 0x1c9c50b8ca10732 0x1cb403580810c7a 0x1644394801b0d56 0x367c34343a98e62) (w 0x203e4078596936b 0xd2a57bc1071195 0x2f721a5ca1713de 0x1e5c1948aeb0386))) (q (q (w 0x13742d385770e9a 0x193a26ec42713ea 0x16542b949ef829e 0x141c62385e71552) (w 0x1cd22b9c1f3039a 0x32fc2f349ef93de 0x18f44c4893e93eb 0x262249fc72f0e4a)) (q (w 0x53c31886410c92 0x378249fc93f0296 0x8cc5624ca18796 0xd3c1994ac58ad6) (w 0x26439c4a5f94be 0x41c2214099826a 0x3786225873a997f 0x12943ba89bd0f3d)))) (q (q (q (w 0x193a3cfcc490952 0x72457d4e7780de 0x19e273cc4ad04fe 0x19e273dc7811022) (w 0x245b54e7d8296 0x19ec6a9892496d7 0x31244b28e469cff 0x2852740c4ab0962)) (q (w 0x16bc33d4a158496 0x17c43dc4e838cd2 0x4d437385e69d0b 0xbac6534e8794e6) (w 0x1cba175c13514e6 0x26ac1084ca79c0e 0x29cc09a8e2a9c0f 0x17ca715c5af0d16))) (q (q (w 0x14de50f84710a6e 0x29522f9c3350d89 0x8b2362c5971502 0x160c2d64a81831a) (w 0x2a440d78c028b5b 0x1b5e36b84c49807 0x2daa744c5231259 0x16b434d4b6b81ce)) (q (w 0x16b4290868a8b5b 0x17c429a85ce8b5b 0x2e8c5658a928a6b 0x231e46387289d17) (w 0x9fa746c2670255 0x2401b89910582 0xb065c087c915aa 0x73c311856d0ae1))))) (q (q (q (q (w 0x15b61b483670c0a 0x6822b8c241183d 0x17d433041a1860e 0x17d61498ab8860f) (w 0x22fc18547c996f2 0x2cfc0358e6e917f 0x22fc09f81610f92 0x2b445bc82150daa)) (q (w 0x25e407d8e2082c3 0x584152825d0daa 0x1f2656881c9042a 0x1e443c7856b0fe5) (w 0x34fa45fc86d0dee 0x2e064ec86770ad6 0x1f0406a8b310db5 0x22fc5c086790e0a))) (q (q (w 0x5d43e485c11c32 0x58456884cd042a 0x5865bc855f027e 0x2de448381c91571) (w 0x37a44ec88f88f93 0x215e42b8960917f 0x1bdc33588911b59 0x9a442b8e19117e)) (q (w 0x8542af8ab910da 0x59409f84cd16f2 0x7243e4816102d6 0x17c4268416195a2) (w 0x134636a85e682d7 0x29cc10a82f50e05 0x224606a82f690af 0x1662205c2950815)))) (q (q (q (w 0x1bc40e459985b6 0x312442b8220917f 0x1f0c3c742218dca 0x88611086e59c3e) (w 0x11cc22383a50c39 0xe961cf841908de 0x110a20ccda30919 0x1f0e08181370156)) (q (w 0x58247cc2690b4d 0x7e45684161843a 0xd401787f693b3 0x17a40eb8adc806b) (w 0x34fe37285e69703 0x348442b86e51995 0xf3406e838e8dcb 0xb6c60b8978871f))) (q (q (w 0xa3424143cd8596 0xfc61f883988907 0x41c34c8a610e3d 0x332e11087a101fe) (w 0xfc642d83ab07e1 0x75c3d68a631995 0x1db444b852b14aa 0x1b9411081070e3e)) (q (w 0x135c40d4ccb81f6 0x1dfa1a6c34d098e 0x120c381481b9996 0x120e06b80e30cee) (w 0x1c7c16e8a55112d 0x88407f81070d32 0x2ab43bf80fb0dca 0x206e40d82210432)))))))) (q (q (q (q (q (q (q (w 0x206c3dd85210ed9 0x14ac3b6481b8dca 0x4da3d6c6e50f5a 0x206c241c8570906) (w 0x1dfc6de838894ab 0x1db440d85dd1c6a 0x288472c477f8dca 0x19dc32889f1077e)) (q (w 0x5140a5814f0d32 0x295409f89070e6e 0x1dfc3c7834d1cca 0x1db444b85210f76) (w 0x1b9411087570f42 0x53c52a43bf8f5a 0x87c328821d0e6e 0x120a1dfc3bf0442))) (q (q (w 0x1484027878f1c6a 0x1b9440d83bf0f76 0x194610c834c877f 0x243a33bc25d1079) (w 0xefc47a469980d6 0xefc04684828dcb 0x1d5e0d789368907 0x1b9438f835b0905)) (q (w 0xbe409a82e886b7 0x120e5cd894485d3 0x2af45ae46e589a6 0x234381890f01c6) (w 0x23642b8d21077e 0x6b42f582c10401 0xefc37287c1011a 0x2361ad84a30442)))) (q (q (q (w 0x34840468b0f0f75 0xd6c3da8c8d10ae 0x2f8a046c2f9026a 0x1cdc10a8703032a) (w 0x1a6410246e5811a 0x1cdc1df82150dca 0x34fa046c221011a 0x147464688571a42)) (q (w 0x234110821d0f76 0x356a046c35b0f6a 0x4d442b8d2106b6 0x1eb41ad8897011a) (w 0x1cbc0e18afa811b 0x8540eb81ad0402 0x2c1c46986ac8443 0x20f42cb8ba90166))) (q (q (w 0x8540eb85c30442 0x1c240998d008167 0x21ec03580cf0166 0x310a110c215107a) (w 0x2ebc603435b882a 0x8540d684150e72 0xefc4338c42877f 0x39433180b7019e)) (q (w 0x20f411081d90d5a 0x16fc16043bf842a 0xefe11081ad077e 0x1ce44e1835b0cc5) (w 0x70c5dc828504d2 0x2dc07283bf040a 0x1cbc11081d90d5a 0x20f40678215035a))))) (q (q (q (q (w 0x2ebc47287388443 0x132c3318863099a 0xdc0738ad70992 0x85409a883d0442) (w 0x85467f4221835a 0x1ce21adc0d7011a 0x8541ad8415092a 0x124c590872886b7)) (q (w 0x8fc58682910dae 0x88411781ad0e5e 0x1b3c05985b7011a 0xa0c12b423f842a) (w 0x198c4318221047e 0x85436780b306b6 0x9741468bb88167 0xd6c33180b30402))) (q (q (w 0x1b3c11081ad0e5e 0x7245bf40b3842a 0x8840d68adb042a 0x2ce10a86cf0166) (w 0x4cc09a8b6f0bcd 0x218c10a80b3191a 0xa0c7114221842a 0xbc39780830022)) (q (w 0x353c72e423f842a 0x72411f890b0e12 0x8840598b6f026a 0x85439c86cf035a) (w 0xa0c711883c847f 0x24cc00882578482 0x8fc43c80330106 0x85436782210e5e)))) (q (q (q (w 0xa141478e8a847f 0x8fe10a872f047e 0x1ccc31e83af0e69 0x1c9c11f80b316de) (w 0x70c116423f842a 0x1b3c0d6823f040a 0x95c563435b842a 0x8fc102835b0432)) (q (w 0x8543678221035a 0x29ac422804684af 0xa0c39c866304ae 0x864563828504d2) (w 0x6b411f820506b6 0x85411080b30d9e 0x8540388726847f 0x8fe10a823f0c7a))) (q (q (w 0xa1412bc9d10e71 0x1cd4563851d188e 0x4cc09a821f042e 0x85405987330d9e) (w 0x1704461435b847e 0xa9e10a81e3054e 0x2c7439a88b70e75 0x1ccc15382851a76)) (q (w 0x311c6f98b6f039a 0x124c41e80e50166 0x884356824d15aa 0x29040d6820100b2) (w 0x854367823f06b6 0x8fc1478256847f 0x4d40598b6f188e 0x31c2099c2150266)))))) (q (q (q (q (q (w 0x17b433d423f8292 0x83437142578cf2 0xd6e22a8986854f 0x18c21d7c21d15a1) (w 0x2b5c04643bf8416 0x111c2248846892b 0x11260a9866a888f 0x2322dbca290ce1)) (q (w 0xa5432d45798af2 0x1b6c33446998536 0x18e403886f28d5b 0x194c038876e8d9f) (w 0xc7418c8afe8dc7 0x19d406c87008dcb 0x1c7e14e81348e07 0xbba39bc1071c6d))) (q (q (w 0x19cc3d4819b01b2 0x8cc251871f1792 0x7a42ea80190a96 0x1e2c09a82150dfe) (w 0x1eda177c7b31d0a 0x4d43dc85ed1686 0x1c4c2f88d5c8e3f 0x1d6a3b6c71f03a2)) (q (w 0x1eba3bfc75f0bda 0x1e3e3b78d7317fa 0x17b43b88d7f0f61 0x1dfc7098b030f1e) (w 0x36441ce83c10a7e 0x2bf4246829515ba 0x7a409a8215120e 0x1e8611188b88f1f)))) (q (q (q (w 0x1eb609a8dab15ce 0x4d23dacb990ee1 0x271404647a18f42 0x111456e85c11c1e) (w 0x1e3e57387b50f1e 0xa544568cf717b9 0x643ddc135042a 0x152c2518bc9164a)) (q (w 0x8543d0878f0032 0x4d438f81cd03d2 0x19542f7864e8f1f 0x8d411881788f43) (w 0x9cc13881970332 0x1c020bcc5d90baa 0x4d410a87070bde 0x1e3c53f8daa832f))) (q (q (w 0x17544574199826a 0x1982118c19b0bb2 0x3a409a8231053a 0x128c5e481d10e32) (w 0x17bc38e80190a96 0x6645e88d5d01d2 0x7440f48135042a 0x17c436441998e3e)) (q (w 0x4d414d82950d6e 0x6660cc886d0463 0x5e41178a650119 0x19d473b881c82f3) (w 0x23211ac5d90bde 0x22fc33d45c18b82 0x1e840cb85d9046a 0x1e3e2ec8c70846b))))) (q (q (q (q (w 0x5c40b7813f0469 0x8d60cc81350bf6 0x17643b681711a6d 0x4fc38f81d1026a) (w 0x17c43d841d18332 0x17c43a245fb8f12 0x1e123b6c8bd0eba 0x2323c2c7a50be2)) (q (w 0x5bc12b47c192c2 0x1e3a40dc13510da 0x9c23c7c199027e 0x17642ea830502f2) (w 0x1db43c281350e3e 0x8d40e681d110da 0x22f470941798332 0x4d43c7817902e2))) (q (q (w 0x1c1a0bcc2350332 0x22f40e8c7050bda 0x1c1a182c135042a 0xc142f8c6f70be2) (w 0x5e2182c135042a 0x66411a830501c6 0x4d410a85f082f3 0x8d62588cd08333)) (q (w 0x384c17b80d503a1 0x85409f88bd1036 0x17bc33d4305826a 0x17642eb87d28be3) (w 0x4d410a81d08e3f 0x1db603e8df883a3 0x39ca3c2c5d3055d 0x4d410a8bc9052a)))) (q (q (q (w 0x66c3b681f68f1f 0x21b40cc878f0bf6 0x5e40f485d90bae 0x17ee4838ae68333) (w 0x4d40b78299053a 0x22e4152476d8332 0x1bca3c7c135042a 0x269434186f51126)) (q (w 0xa6c17787850e0e 0x5e410a878f0032 0x4d416781990a62 0x273c38742ef84ca) (w 0x6438d8ad1099a 0x1db40cc82ef01d2 0xbde5eb82f685df 0x196c0aa8135042a))) (q (q (w 0xa7414d862d1a6a 0x4d417782d905b6 0x66c6fa87b482ab 0x175c0aa81d11c26) (w 0x1eba0aac1790bb2 0x35b4177c7b10bda 0x2f222f6c13513ba 0x17b414d8bdd1596)) (q (w 0x17b609a821505b2 0x2f2438c82af0df9 0x174c00c854b0946 0xb3c0bc8135042a) (w 0x7a40cc81550bda 0x174c6c28bc2855f 0xb7c573465b81d2 0xabc1778d6d0cb6))))))) (q (q (q (q (q (q (w 0x7a409a81550bda 0x2efa0aac2cf02f2 0x2ed400c89450f76 0xabe0cc83c115ce) (w 0xb7e09a8171120d 0xabe0cc8155055e 0xb7c09a829b0f59 0x556157819902aa)) (q (w 0xc2c157c1710609 0x5560aa8199026a 0x5e40aa82090e3d 0x152c2518bc91bde) (w 0x7a410a81990032 0x7c409a8155044e 0x55410485d90bae 0x159c046419982f2))) (q (q (w 0x17642eb88fa85bf 0x89c70981790412 0x1ed40cc813502aa 0x3642f841558332) (w 0x65c09a82150e06 0x1be03787a082f3 0x36420ccccc30e99 0x524448415582aa)) (q (w 0x1c742f78722860b 0x17b624e8b908acf 0x17be2ec85d51545 0xc740aa81e91515) (w 0x102a2f8c3190026 0xa6c284819305b2 0xc643a4831d026a 0x17ba205c1550be2)))) (q (q (q (w 0x2343a682330336 0x170c2df8a890e1a 0xc5c37886650816 0x4d410a831d001a) (w 0x10fa205c15503d2 0x30b451084451132 0x1e5c3bc887d09ba 0x36411989130ba6)) (q (w 0x2342f485d90baa 0x1a0a26ec1550b7e 0x30b42228c451046 0x17a426e86fb0dea) (w 0x8540aa85bf011a 0x3645cb44dd826a 0x1bac388870f0e32 0x170c20585d509ba))) (q (q (w 0x8540aa85bf011a 0x273461644dd826a 0x8542698c4114da 0x16fc2f481e9026a) (w 0x137620584dd02aa 0x8cc2ec85d504e1 0x159c0bc808d032e 0x5542e185bf09ba)) (q (w 0x137614a828882f3 0x159e09a829b0bd6 0x4d414d84dd02a9 0x5540bc856689bb) (w 0x1984502865682f3 0x30b42e18445188a 0x19bc33483cb0ace 0x102c0aa84dd0032))))) (q (q (q (q (w 0x660bc887302f2 0x4fc10a82f70c61 0x5e600c813502e2 0x4fc2ec806f1039) (w 0x6445e813502e2 0x6445e819702f2 0x1f43ed81348033 0x9ca037c0190f6a)) (q (w 0x384a0bcc5d90baa 0x1fec0a48bb91ba6 0x131400384d714ba 0x7446d5813515aa) (w 0x384a0cbc5e916ea 0x36ac09a8227060a 0x13ec31b85fb03a2 0xbde6d58155026a))) (q (q (w 0x1ed46d58dfb0269 0x640e8819b05de 0x4d410a82a4860b 0x3a44ca8e128817) (w 0x102c4838afd044e 0xbbc0cb82f7060a 0x36ac0aa81950336 0x1bc3da807d03a2)) (q (w 0x4d400c8e0f04ae 0x8545eb81d102f2 0x1ed2037c019026a 0x89c70981f500e6) (w 0x17642eb89070412 0x1ce00c8dab026a 0x4fc0b888bf1c25 0x17640e8825700e6)))) (q (q (q (w 0x2e22039c019026a 0x5e62df8961093a 0x10620cbcda503a1 0x4d20fac2270782) (w 0x14ec20c42af855e 0x85448d42f78a72 0xb641634305826a 0x4d4117823301d2)) (q (w 0x175406c827103a2 0x6412b81d10bb2 0xabc17b8304858f 0x1bc0f482c709f6) (w 0x66c17781550efe 0xabe00c807303a2 0x383c17b813f1b8d 0x170c27c891b01d2))) (q (q (w 0x7a409a8215055e 0x95c0aa877f00de 0x1cc0e8819b05de 0x55403785790032) (w 0x640cb8256855f 0x5e404688f501d2 0x1bc0e8819b05de 0x1cc00c815503d2)) (q (w 0xa9400c8dab055e 0x1ce00c8135042a 0x4d41e081710831 0x176406a823e81d3) (w 0x3a4709825703a2 0x36ac03981350446 0x6600c806f0efe 0x2b9a037c16f1b15)))))) (q (q (q (w 0x6414c81350526 0x4d400c829d026a 0x6443682310033 0x1ce0388d968033) (w 0x31d2074c7c915a1 0x151c1e08e1301c6 0xa6412b87b50392 0x4d410e81d110da)) (q (w 0x176400c80231b56 0x874483840a82ab 0x176400c80231b56 0x1ed20bcc155026a) (w 0x5c4709813b00e2 0x21b40718179027e 0x5e62ec813503a2 0x21b40bc816f0bf5))) (q (w 0x8c6d58135043a 0x5560aa85d90032 0x176400c890d0045 0x666c88155026a) (w 0x1359846 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(5,125356406538375),(8,125356406538379),(10,1026921332435386520),(12,129),(15,4353927045738278764551),(17,11677450286),(18,247615514018881117783767400471),(19,114910240563337),(21,900812295659192457),(26,1058448728514551943),(30,62870636662092568835793031),(35,1099011913835569335),(36,515043509127709532471063355532),(39,131956496654414),(40,544750443661985150461935739019),(41,66498447197151379519078544),(44,96768768655499),(45,1126029114626662539),(52,63228026224710),(55,596756016009306079610210361497),(57,62129319829521),(66,11678122127),(67,12215058583),(70,1982578),(72,16711983320),(73,1974335),(75,66498631664601462463430801),(76,9150449805020075917344),(78,66800826086393288456257672),(83,136128400686889749762659555718424179056646),(88,8117414157133615882380),(89,1058472918306521134),(90,619028659481759488027248484486),(92,1126033512673271955),(94,950361788171845811),(105,123615100178949695544115210),(109,14351864157160289263626),(111,616563056637872149712663191697),(116,8892384591955493249184),(117,1126029664987136204),(118,125356406628520),(123,4462667441652123926058495919726737),(126,1116994972639232032),(135,12483526811),(136,16644014199),(137,6510321742),(140,25840670916622),(153,127005874454574),(154,1116992771334193214),(168,7121199901311589163041),(171,1008911879848984609),(172,1080993118353613009),(176,596757829361011390874142089307),(178,869297544165040273),(181,563003285842821152),(182,564568668108990981562980049041),(190,53331817324569),(191,873790146729820294),(192,873792345753075846),(193,7084112739684938154013),(194,124804368777350),(195,1393962652810086960464033542832548501860614178),(196,873791246241448070),(197,873797843311214726),(201,13087703208),(204,15570853990),(206,10846928735012546469894),(207,1080966727188471920),(208,68915893012529460500824225),(212,4612235510914348630090),(217,819750800968704134),(218,1085496167889502377),(219,1035927981128999046),(223,109962371203209),(229,70427603630808318149271692),(231,2028466290842674116885172300431366),(233,33248522554743594743447566),(238,102266259726474),(239,128655344124075),(240,128654538793098),(241,128655344099466),(242,1053944579064422538),(243,1085494518957547718),(245,4612095881731566329888),(246,34088149114895),(250,72846082666520359931740305),(263,62125561430033),(264,105563585986593),(265,1080969473349263407),(266,1581239),(272,1089998115698114606),(277,131954281685166),(282,16443138216),(283,123155772538913),(284,11289668611578937106450),(285,282270278373146871828672757766),(296,837769598330101906),(297,1089973376620331187),(298,1089971177462849682),(303,1094497319091937461),(315,9187482954240879911051),(316,1062978719843836079),(317,1053928081825964123),(320,563016481458995259),(323,9150161589490150129726),(324,129207583015080),(325,14027415707),(337,409861654910779406),(339,4169446089253559164975),(344,68723436568605),(345,1116992773615968284),(346,4501523500381562552346),(352,9261355523117893902502),(357,9224241334398605303962),(360,1121528812863561843),(367,1126024165750882418),(369,869296994476359836),(370,67404698835511979269128346),(371,5050916748228279694518374927654944),(372,35738154885145),(373,1080969474154553376),(376,837748699487797270),(377,463901001343385614),(383,292768064666468384),(387,74960263689512800171278358),(388,56630755057686),(399,1121529911972421813),(400,1121528813467541680),(414,8560329705973458714759),(415,15436677319),(416,13423403142),(417,15436669062),(421,128658297061440),(422,8892389116445841547433),(423,1094503917571219657),(425,136905439715529),(427,8634112114888874254350),(428,1121523315976298665),(429,4612235507614672707613),(437,269902967976462551764787347462),(438,563016481593065532),(439,13691871370),(441,1085473624813797536),(444,14832722058),(445,1126029114627170474),(446,102265050628110),(451,309521584070648515997811302488),(452,302090920856209824533436432410),(455,36876591339718586243694611),(463,4722803382066581446688),(464,123314603015258981840576578),(466,8275540061166663158907882950623257),(467,819718360006049814),(468,69520318965774040944869398),(471,1085496168627577007),(473,12214837311),(476,40047618319541880326771391138073092241),(479,5608458752491461664792),(484,1126029114626105387),(486,75566276310509478133080218),(488,16242082003),(489,14228807826),(490,16242073746),(492,1121528812326690992),(495,134706416476340),(497,136355885293748),(500,465519862336850895076083253388),(503,4722803382617142419488),(504,34156213124702086998712334),(507,864761505387561070),(508,1035927977772908626),(509,85767141990433),(514,15052993577442018426946),(520,1085496168560591049),(524,72846082666528056580374688),(526,75264192533143952200892568),(530,119309226336310),(534,1121529363693281496),(536,74961702850853658038632600),(537,1094498969231777973),(547,117269494288334069109948482),(548,1008889883777048600),(552,63228093358154),(555,123315045737123898500644930),(557,15033663581),(560,15034196124),(561,1080993118353318063),(562,83017288908814),(566,136905372598441),(570,123153624801369),(577,9187564043776405815472),(586,1058472919313989746),(587,194620672491619),(588,194621209362531),(589,4612231017210728341529),(591,72846414748441684632526993),(592,16242229475),(593,16242262243),(595,4722929499901061275740),(602,7084369429468723765280),(603,36574175502955779451183151),(607,128106460790951),(608,71032915320553545561235631),(609,8228090127869903642649),(611,1085494515534741673),(615,1099011914909606109),(616,70376932425838),(623,7084387493896824291360),(624,596756016009261034817843495081),(626,9187577558973267247304),(627,9150670556728430821544),(628,1117024664621220008),(630,2596457951153568316700270065582106),(631,316950432936937920507253448730),(633,100066296062006),(635,1818747),(640,1116971880478416921),(641,75567051298966948346937524),(642,1053968769125048378),(646,7084112739684938367008),(648,4612230989720588869664),(649,7718002743),(651,16108069098),(652,15906717917),(653,1126031864010391756),(665,50031738937376),(666,309521886228307428464094838833),(667,316950433158321367939996409888),(683,619044075315340146425090883738),(686,1121529913650340019),(687,1121521664494272687),(694,766339072451075673715203620719883846060395560151489331206),(695,50845506442066525737877566898722750482),(696,9224466535821323182226),(697,340321583244311507283247445483862486278158),(700,15772401778),(702,136355885498548),(703,134706416484532),(704,136355885252788),(706,1117019164310954048),(713,1035930181091385402),(715,1058448728716075162),(716,1085473625619013777),(722,819738702984708166),(726,74959156763271189135605788),(729,15704481907),(730,105561304514670),(731,126454038650904),(732,58032498107133609696944154),(736,16845856882),(739,128658296504431),(741,126458870489184),(744,4612194984015730270287),(753,126451823632416),(758,9224466543521394647210),(761,109407916974105),(762,8412584589108406714521),(763,544988886527975456),(764,72542411888153956646084663),(766,508942496182009888),(767,3578961118364319481888),(768,14351864145614343323654),(769,36876480744838482845556778),(770,14942159955973048975366),(771,132506990485703),(772,1116994970222592022),(773,38690238436167345779466269),(774,50031470288921),(775,3285287),(778,1035908187906162790),(779,4722915986902954262575),(780,9224453029973129404618),(781,74962366992199753001500882),(782,15052993570294320398402),(783,4722915988552020713534),(784,549504033309073455),(787,481935743771074619),(788,127008761258150),(789,1080944184179867760),(790,98967322066972),(791,8892357587952331268290),(794,15705358563),(808,1085496718316134569),(814,15436054639),(827,1040432131384664214),(831,1116972981198831736),(832,1022375945392742442),(839,1053965470590533728),(844,136902150914072),(847,1126034063570518228),(848,1121528814205984976),(850,819735405792378934),(852,837749804301860922),(854,684610371184689174),(855,1053922586415644778),(856,80273610948686),(858,80273610948698),(859,123157383282784),(861,68723839295536),(862,9224462037722206527627),(864,436892598725197841),(865,563003285842886688),(866,8670834508588026921114),(868,12080971900),(870,1094477525197996179),(871,100065222246415),(873,102265050628118),(874,63),(875,1117024664487215270),(876,614091710584585833374241325254),(877,63228026224662),(878,73449401725068867697614982),(879,1035896640617848925),(880,564568668108990981562980106393),(881,136349106503695),(882,129205704024239),(883,15705358447),(884,1080990366889271354),(923,3357663239874520932374),(939,8671010148973494280327),(975,16241311845),(992,14899699826),(993,4501415422237312548883),(995,508960089509019718),(997,531485236149411907),(998,1040455772025577647),(999,4464621033075656900687),(1000,1094506666081501295),(1002,576496489585704977),(1003,463924642990972975),(1004,123157785567328),(1006,1008908577555570715),(1007,1094503917638443206),(1008,544997684231815238),(1009,105565331505198),(1010,119303521828929),(1011,126456320278555),(1012,4612194984015663161404),(1013,83017490235406),(1014,1080990369439408224),(1015,137454793089219),(1016,74962256293719262832951494),(1017,576527280542384183),(1018,14564352151),(1019,1058448728514674830),(1020,136904701403248),(1021,1058470172212674698),(1022,123160269160512),(1023,15704998011),(1024,131957100691567),(1025,16644882551),(1026,837737704572968992),(1027,1094478076094898330),(1028,16644489335),(1029,6862733794200676147222),(1030,123158188392481),(1031,601709890642776143012215996550),(1032,63228026224665),(1033,16645005524),(1034,819738699226152974),(1035,1080966173405634672),(1036,1117015865373171770),(1039,53330005139470),(1040,14564253830),(1042,68725986828347),(1043,1044962122311065775),(1044,8486367044206531674159),(1045,105565331054656),(1046,4722659249834732945440),(1047,8892344075504450085024),(1048,14942407690241203339330),(1049,1523835),(1050,8855274888140710928435),(1051,707150362641645626),(1052,80273610948732),(1053,12214829175),(1054,1040432131183337622),(1055,1117015865104736310),(1056,136354475204704),(1057,8412589094907057340558),(1058,14160961561),(1059,14315123807345938333762),(1060,136351925067834),(1061,1013429225385042039),(1062,105560700477504),(1063,131954281144384),(1064,1116998271174115361),(1065,9224466510532220117160),(1066,137455262802098),(1068,1058448728581857446),(1069,508960090113040416),(1070,1062978718233223343),(1071,1117025761380720704),(1072,1116998272918937664),(1074,131953610055734),(1076,105563586494497),(1077,549502382632558618),(1079,1053967668472569918),(1080,1121524411997741135),(1082,783676368243613728),(1083,864774695634198560),(1085,1040432130981970062),(1087,102265050898493),(1088,68725584314397),(1089,73450914551760239067619503),(1090,43433863675929),(1091,1053928081825734717),(1092,105564794118208),(1093,601709891712718831633801912454),(1094,15503745190),(1095,544757697290793403921059741836),(1097,4612167953620597694493),(1098,1053965470590263392),(1101,1008908577555087382),(1102,123155772473377),(1103,132505715417264),(1104,100060792881178),(1105,72846451628423431887216815),(1106,43433863675926),(1107,1053965469784858720),(1108,75566276283485682016780442),(1109,16108069073),(1110,100067639099446),(1111,531458844581478425),(1112,562985691710226461),(1113,123151745245211),(1114,517946946456313882),(1116,132506856063145),(1117,1035927978108117031),(1120,15906717900),(1121,137451504312474),(1122,1040455771018903687),(1123,58033051536480717282738208),(1124,806209208646557718),(1125,30238314774542),(1126,69823804902845402390650902),(1127,8117288054694178029595),(1128,864753254016565286),(1129,1126029114626760843),(1130,1058448728581857422),(1131,1121528813870399705),(1132,136905372827817),(1133,8560307169275436130368),(1134,136355885252797),(1135,136355683147854),(1136,4501523526772257841178),(1137,1053947873034985520),(1139,34088551710734),(1140,73450729886136376067539078),(1141,7084252354570109820987),(1142,340320254482875536083523078346412607545485),(1143,9150670557827942711496),(1144,9187505493132019597506),(1145,37783433413511580656353362),(1146,15772401851),(1147,1085492319867273425),(1148,136904768684213),(1150,522480784800964663),(1151,544755278406032920444407013520),(1152,136905372786883),(1153,8301958157414907936913),(1154,4722897966455654572094),(1155,106115020226720),(1156,1121529363693240532),(1157,1094477526070509718),(1158,136905372475567),(1160,1094477526070542490),(1162,619026542606899267359222423584),(1163,7822338328240803946633),(1164,1116994972370542650),(1165,8560329705972183711912),(1166,481941791085035599),(1167,1126033512673812693),(1168,1094503917638443208),(1169,136905573990569),(1170,34087008157721),(1171,73449143448125039587704966),(1172,562985691509047322),(1173,8302034753246612430993),(1174,563016481593212990),(1175,4612217503663067455550),(1176,517964540789874714),(1178,127007620407462),(1180,436899747295928352),(1181,544971293200973856),(1182,9187573055923462873301),(1183,72846082666519258004062241),(1184,85222352937094),(1185,563012083009732682),(1186,1121528813870252208),(1187,32437740716054),(1188,50031738748950),(1189,1013431976244936864),(1190,247615513981974117185715519494),(1191,8412728726838417309849),(1192,1094478076094898346),(1193,75566756115031872128164049),(1194,1085496168627806416),(1195,4612235520809952845850),(1196,8523422681736645271719),(1197,1126034609567867050),(1198,355818457570426897),(1199,7121262966551993565200),(1201,85772108693537),(1202,1099011914909311159),(1203,837755302799065120),(1204,75566792792319196128297106),(1205,8634085111984821108816),(1206,545000430795939865),(1207,64874877435929),(1208,9224489063168194805970),(1209,58034195288669679358836796),(1210,4722915986902283313214),(1211,1022419930287661190),(1212,9224241334399142174874),(1213,819734301179641882),(1214,355818457570394129),(1215,131953878499355),(1216,355820106837835793),(1217,517970588104065103),(1218,5906153527),(1220,72846193360510994301034649),(1221,3691249690),(1222,1058470170803527819),(1223,596756016009306079611418329248),(1224,8929061901822569136274),(1225,563003284097818649),(1227,4722929497701635047483),(1228,4612208489316584267835),(1229,554655172902065276642346385456),(1230,75264635367615354703216865),(1231,1085496718383653069),(1232,43435071758361),(1233,9187577559523492823249),(1235,64874877435926),(1236,7919296562),(1237,4722929497701635285054),(1238,819708464737247286),(1239,9187564044875917402320),(1240,596758131813980357348623253679),(1241,8486367029911941021718),(1242,7084252321034669391886),(1243,128655075172406),(1244,562999985160208413),(1245,8560329705972249903150),(1246,4501537042520553046107),(1247,4722915985253485469751),(1248,4612235507614068727858),(1251,75566792864379539750813835),(1252,8375371313497647243346),(1253,75567051298963099720777896),(1254,75264561580636860640370904),(1257,15503999145),(1258,136904701657257),(1259,1121530463808970968),(1260,8892384613395902849191),(1261,127008761110697),(1263,68009751991577410062631048),(1264,7674606730970861256840),(1265,1049465169229701254),(1266,9039990087337163497666),(1267,1094503917571096746),(1268,1126029664987136209),(1269,8892375581457703624870),(1270,4462655053787590042416666524139660),(1271,1080969473349779489),(1272,1085496716571312273),(1273,126456320417824),(1274,5313238818859222810640),(1275,127558852821192),(1276,517967839324758071),(1277,16108011631),(1278,1085496168627699853),(1279,576527829895200823),(1280,9224398960385630462106),(1281,4501487489178541875259),(1282,414381199000559645),(1283,1085496168560664777),(1284,5608458766237370400800),(1285,75566497644411818020651146),(1286,50031738748942),(1287,136347495702621),(1288,1121528813870399688),(1289,576523981604741182),(1290,1126033512673534135),(1291,126456723005504),(1292,85216312082446),(1293,4949507172768911739095319722533000),(1294,8228090130622240235674),(1295,562985691509030944),(1296,8412728729037172129949),(1297,702611574883803153),(1298,1126033512673747122),(1299,8892344075504718160017),(1301,66497229585940075653529739),(1302,579410949122545413347697352758),(1303,1117021360918298703),(1304,72846488431799445993537568),(1305,9187573055923462799573),(1306,2028448958170856148560897942634506),(1307,563008783400951837),(1308,576523981604839483),(1309,1126002723327918234),(1310,8966198612941531087050),(1311,35738288865305),(1312,1040428282691068039),(1313,8120844313),(1314,8486380534663710638159),(1315,1116958682245234713),(1316,4612231017210325770269),(1317,4722915986902954401854),(1318,1126033512673779925),(1319,2028466290842674116884622544617478),(1320,7158129430352400441490),(1321,68727597850649),(1323,247615514018881117783767400466),(1324,1121529913046163637),(1325,72544220011379740969844875),(1326,3691249678),(1327,73450914551760238665105602),(1328,68915745429563624255717533),(1329,1040428282691272873),(1331,576525631207882811),(1332,34086605496337),(1333,8633913992245169733770),(1334,616566986015765833424005963970),(1335,1085463728604979342),(1336,1044962122311000233),(1337,1572927),(1338,544755278406032920444406988938),(1339,4612167953620597448730),(1340,12953264182),(1341,409861653098897422),(1342,4612194984015730008111),(1344,1080969475833340048),(1345,75566829861463123251609746),(1346,75566792792319196463841419),(1347,549504033107746878),(1348,8523413684433464967302),(1349,75566534713553545852207242),(1350,133606770761839),(1351,481918149437308975),(1352,127008760782983),(1353,1121528813870399654),(1354,563003285842427929),(1355,1126036812349587637),(1356,9664061455),(1357,69520614073150672412409991),(1358,508942496047685664),(1359,1035933473317584918),(1360,15436046438),(1362,38690238431659348105748542),(1363,126456320352314),(1364,12214788186),(1365,105557411618831),(1367,79173159346191),(1368,8560167510958548844623),(1369,102266662355002),(1370,12080971866),(1371,684617518614708256),(1372,1026919682899566760),(1373,9150161588389832933438),(1375,75566497644409617655087155),(1376,1117026313418793143),(1377,137451504312347),(1378,37783396492997985571397687),(1379,105565197238336),(1380,576525630872076350),(1381,15235186856),(1382,1126036262593773746),(1383,1121528814071767216),(1384,132506856521904),(1385,581890458266250522592830537760),(1386,127008760971398),(1388,1026923531659845779),(1389,1094503917638443174),(1390,137451504312490),(1391,11745444009),(1392,14832787602),(1393,9003105604188365086901),(1394,1089950282781990928),(1396,544998782937538582),(1397,72846340947976033335263408),(1398,68727195000861),(1399,1058470169796796554),(1400,837749804301860987),(1401,9150666051479267565734),(1402,8966171565502290649262),(1403,409860005374902286),(1404,1040455770549117063),(1405,1026923531660058792),(1408,36876296268389995665547306),(1409,75868655510506361046089902),(1410,14832705692),(1412,129205167055017),(1413,96218610016391),(1414,8892357563211104788655),(1416,8412728724089973784721),(1417,96768768532615),(1418,70730536107033769406750889),(1419,128655344132265),(1420,65289410557456870878118033),(1421,1085496168560730313),(1422,1121528814205984944),(1423,495452589161791502),(1425,8892357580805304238225),(1427,116562394153159),(1428,1040455772226904243),(1429,72846525446946367144100034),(1430,1116992773347287094),(1431,1117024664621293736),(1432,136354475475033),(1433,131955691233424),(1434,128651182596171),(1435,1053965468308422745),(1436,75566350250608711869808815),(1437,1085491219280551951),(1438,1121530463943221474),(1439,128104850071694),(1440,1121528814071316649),(1442,105565599522880),(1443,136354877866095),(1444,1080963972637270070),(1445,7121262966551994310710),(1446,1126029113486319786),(1447,100059182391311),(1448,123159866613912),(1449,864774701003046945),(1450,508942495712141344),(1451,576527280541982745),(1452,4612235521361185693788),(1453,4353931549337905709071),(1454,544971292731113504),(1455,481935193277063182),(1456,563014832191529022),(1457,544988887132012576),(1458,62126769430560),(1459,576523981604872254),(1460,9224489063168194543794),(1461,8929061901823173140615),(1462,1053944579198673062),(1463,128655746261056),(1464,14027415690),(1465,9224430507024572604585),(1466,16779141349),(1467,123158188490785),(1468,16175112368),(1469,15436054599),(1470,74962256293718160435437736),(1472,1058468520529404079),(1473,83571206201426),(1474,123158187851809),(1475,1035951070939758625),(1477,1103480874954039442),(1478,549502382565310490),(1479,1007694),(1481,1035933474257379361),(1482,136351522816120),(1483,4353949571983558172694),(1485,127558852821201),(1486,864793391291703329),(1487,10470252679),(1488,1053968769527701568),(1489,125356406538407),(1490,1090003059340124272),(1491,19608141404119560614573677599959105542),(1492,1126024713963167914),(1493,16711966913),(1494,9150675031733708955702),(1495,16711966903),(1496,639039),(1497,37783433413509929845137437),(1498,128654941421674),(1499,864793392700719136),(1500,125356406562984),(1501,68915745411550324989280394),(1502,9150679560628680949928),(1503,12080971854),(1504,1035927975088218151),(1505,549472143847800858),(1506,10469466139),(1507,85765866651662),(1508,75264524655623515695136942),(1509,72846451641951824968581295),(1510,563015378725724192),(1511,63225878470678),(1513,8854941592625858396177),(1514,102264782405655),(1515,12215058455),(1516,123155504037921),(1517,75566756115029123348930740),(1518,126455918166118),(1519,66528171745305),(1520,43435675926575),(1521,450598),(1522,9150679551831715569847),(1523,544969643463589913),(1524,128657893744736),(1525,35737282199569),(1526,576527830432464955),(1527,1080899648723836976),(1528,15704383535),(1529,1035911484024561697),(1530,8966176092743833829514),(1531,137455598461123),(1532,75868507909532171591950481),(1533,1058448728514699406),(1534,56630218186766),(1535,4722915986902551609391),(1536,9224218816401206624403),(1537,9150666051479267565703),(1538,563014832191529019),(1539,127008760971407),(1540,70126220951324129169359015),(1541,97315168198715),(1542,9187573052624927580329),(1543,576496490458341408),(1544,68723839295520),(1545,596758131924678838390158278832),(1546,563014831989858363),(1547,8412584595705744941216),(1548,564568668182813981154997411985),(1549,68917073752772812697968785),(1550,562985691710447648),(1551,1126033512673460370),(1552,96218407903247),(1553,9150404786069051392062),(1554,1094484673970004151),(1555,8855279414832968810608),(1556,6862625694617493258272),(1557,564568668109027014758045581457),(1558,616566985757479887895810031776),(1559,68917073752787108832157841),(1560,66496823744058005491163275),(1561,517964540790112289),(1562,563013179299782685),(1563,4058639514674678546470),(1564,14942159963120948363279),(1565,1094503917570801798),(1566,74054676404190571306074248),(1567,563016478237351968),(1570,5050916747325275241643025536123037),(1571,1917051),(1572,1982587),(1573,16644980855),(1574,1080969473349247018),(1575,6973711533059362496566),(1576,12282175578),(1577,6420043434141516300305),(1578,1040455771018879110),(1579,7919394838),(1580,792724803412279342),(1581,1121528812326477993),(1582,14563295287),(1583,119304729878583),(1584,66497856824778177679360139),(1585,4722915986902551584815),(1586,85767141990461),(1587,450610),(1588,1466423),(1589,100066028126240),(1590,43434400669728),(1591,15435948079),(1593,864786790261981206),(1594,355818457100632081),(1595,131948845293658),(1596,16108044399),(1597,1094477526070321287),(1598,100065759412247),(1599,1876079),(1600,1121523314097250473),(1601,837748700830187535),(1602,15436529783),(1603,131948845154351),(1604,824254950418817166),(1605,8412719703144877326492),(1607,531488535422394418),(1608,1026923531659845782),(1609,4722897960958096293913),(1610,137454323122290),(1611,128657893843040),(1612,1089999768119787570),(1613,128655343714396),(1614,16107036719),(1615,78619443724310),(1616,63228093358139),(1617,83571206004825),(1618,79171347521552),(1619,125906967560225),(1620,1008927826593251472),(1621,1080949679992610877),(1622,131951865233435),(1623,6715317447807017017376),(1624,1008908583326973984),(1625,1121528814003601498),(1626,1007675),(1627,864726316786909198),(1628,864793387331870752),(1629,12214550551),(1630,1008912431550955553),(1631,549489187821797435),(1632,136904432746649),(1633,15571148995),(1634,6715051742027816812576),(1635,70373106647072),(1636,9150287688078612422688),(1638,15705071739),(1639,14228807835),(1641,102266795638811),(1642,1982583),(1643,38690238350585756773736480),(1644,648552434356142102),(1645,1085494517749383337),(1646,136355683164238),(1647,127006680727726),(1648,49482385825851),(1649,119304729878550),(1650,8633895967397272838209),(1651,1053928080819183644),(1652,16107135088),(1653,851283145185148956),(1654,16242229367),(1655,131953476305008),(1656,545000433883291736),(1657,128649974784093),(1658,8707921672963121168558),(1660,105563317452833),(1661,1121528813870252141),(1662,614091710584585833374241366214),(1663,864754356279836694),(1665,12885418031),(1666,864758206584176687),(1667,1035892793199493142),(1668,4722915988552020377655),(1669,126456051982451),(1670,1094477526070411414),(1671,136351656632410),(1672,1026919682832384142),(1673,136355146326136),(1674,1126033512807694504),(1675,133049497796670),(1676,12214452247),(1677,136351656673399),(1678,102258474082319),(1679,1053968764628787306),(1681,16241868923),(1682,1116994974384054330),(1683,43433863675930),(1684,72846082666528056580219033),(1685,72542633429225173632286752),(1686,123158188458017),(1687,102266796204086),(1688,12482887707),(1689,136351925075995),(1690,98967321968656),(1692,725148263845945392),(1693,130304208887976),(1694,1053947873035296801),(1696,15436054647),(1697,16643973210),(1698,136349911801884),(1699,614090803558139176332473483398),(1700,136355548946544),(1701,102259816136726),(1702,102257735761942),(1704,125906967773336),(1705,12483264539),(1706,136355684073591),(1707,9150675063618673688638),(1708,1080966172666757134),(1711,105563586428961),(1712,133056342974542),(1713,1080992565912526906),(1714,4501487472134567878682),(1715,12483256398),(1716,43985767284783),(1717,1085496168560328873),(1718,1085496168560468137),(1719,126454307151900),(1720,837753100084912186),(1722,576496490458251311),(1723,563016481794588776),(1724,4353679326865904680982),(1725,136349106495504),(1726,136351522816119),(1728,137455330025667),(1729,4612231017210325721117),(1731,837755300987248698),(1732,83572548124705),(1734,5050916748232006472816148891484312),(1735,1080993118353612970),(1737,837769596450226208),(1738,4362289177),(1740,1040456873416229032),(1741,127008895303848),(1742,1053925883809448025),(1743,32437740740622),(1744,7158178974346951868550),(1746,63225878470681),(1747,1126033510593151158),(1748,1117021362663121002),(1751,73449401725068868234485894),(1752,85772108152865),(1753,9866182799),(1754,8966144543904526303386),(1755,1053965470992777249),(1756,123158187950113),(1757,495422350444281870),(1759,30238717460502),(1760,107215268880409),(1761,4722929497701635285051),(1762,70729244411561309987405850),(1764,9187573055923462799541),(1765,15704383578),(1766,15435948122),(1767,8634085085595334041626),(1768,72844901894741361357668368),(1770,7158178969948368552070),(1771,5313220789615225954336),(1772,409871001162571793),(1773,15235293337),(1774,105562780581921),(1775,1085494517279613073),(1776,864744461010952256),(1777,8265010643115799937057),(1778,105563586265121),(1779,1053912689468620862),(1781,1026919682832400526),(1782,8855301946572919922720),(1784,601709588411321238805166506118),(1785,8966158051953823932563),(1787,1008911882129981473),(1790,355818457167740945),(1791,842259452384034894),(1792,5071082778171899526625495702028320),(1793,355820108851134481),(1794,355818458577109018),(1795,475416127915480493800712290337),(1796,1117015860943790113),(1797,1008906376451637281),(1798,128653062004760),(1800,495439944778039343),(1802,10201284631),(1803,72846082666532452075839521),(1804,136355683680375),(1805,136355146301551),(1806,15704490095),(1809,10201784459),(1810,8412526036813477298222),(1811,792726998207676431),(1812,7822230218758660685967),(1813,58034195288668028480643100),(1814,819740900195745819),(1815,355814610286411801),(1816,1117015865776078881),(1817,7084387493900918431822),(1820,43433863626774),(1821,1080990367291924544),(1822,131948911910927),(1823,581888341981551028487904763926),(1824,131956831387759),(1825,126456051843095),(1826,819738700367126560),(1827,15369453691),(1828,6862891427334929760288),(1829,7969808679346279465096),(1830,12483526683),(1831,73146874824970223204384794),(1832,3691200526),(1833,864776895597092923),(1834,74961886827348152835326031),(1835,107215269888033),(1836,596756016009297063614862270609),(1837,1022380343439089719),(1839,8855301948773285888079),(1840,864791193677381665),(1841,105562780680225),(1842,122607627468911),(1843,127006881947814),(1844,1080969473349779503),(1845,4888625283148161545132954338164769),(1846,127006882062505),(1848,1080949679992610849),(1850,1008906378531831834),(1852,1049441529796804758),(1853,1116976278525599832),(1854,1116976278525190177),(1855,837753101896630304),(1856,15369429115),(1857,10201554968),(1859,1053968769527791734),(1860,4612231017211802140719),(1861,9187564043226448298152),(1862,8117414168678488031372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312a0aac0190bcd 0x279c51741799222 0x15c3b7887b1c32 0x17e401805f0216) (w 0x312c6f98c7b0cfd 0x202402f880310f6 0x17c0bc880880bf 0x5e6689815480bf)) (q (w 0x13420cbc01909a1 0x170c5d4419b988e 0x28ec5ca41d183ae 0x75c56f85c303ae) (w 0x15c0e88aee8463 0x85438240578462 0x2be20e8c2f514e6 0x35540ea818103f6))) (q (q (w 0x15c251875b00be 0x75463d8180847f 0x8fc3ad805f1012 0x7440bc808b1b66) (w 0x232045c0571c36 0x6448241798d9a 0x3e40728808847f 0x1a0456a42578182)) (q (w 0x17c40181cd03fa 0x1edc3c0876f0102 0x179c045865300ae 0x15c6898e1b03a2) (w 0x2ec1f6405f8032 0x22e0628a3b12b6 0x21a42c3829110a1 0x16c41fb40c59056)))) (q (q (q (w 0x39620e8c0190e76 0x15144f88b2b123e 0x12746ef821f13ee 0x2dbc50b88890b7e) (w 0x74442687350782 0x2ddc4348d5f194e 0x360c39c41d18e4a 0x285c444821f128a)) (q (w 0x265a157c3c10e76 0xabc06282c78032 0x357c39d8a730e52 0x179a157c68716ee) (w 0xabc39a884d018a 0x1cec2d88a73011a 0x3140e842af8032 0xa4434140c5855e))) (q (q (w 0x21a40a28d450b2a 0xabe6e48e8a83a3 0x20aa16cc58710a1 0x21a40e882d90522) (w 0xb667038de483a3 0x7445398735109a 0x14844d542ef8032 0x148416c42f78032)) (q (w 0xbbc0a28e710d16 0xb6600c81d114e6 0xfda177c3fb0e4d 0x1a7410885af03a2) (w 0xfda182c019028a 0x2f6a1fbc0190b5e 0x17a424e869f04d2 0x247c19943fb865a))))) (q (q (q (q (w 0x377c24e83fb1cb2 0x14ac01186950d26 0xbbc182852f0a4e 0x395c0a28a730bd2) (w 0x357c4348b7705b2 0x38ac0114305994e 0x253c1c18545043e 0x8441828c2f1c2e)) (q (w 0x29cc72b81450d3a 0xf040e88869194e 0xc166af8b7705b2 0x151410f888907ed) (w 0x30bc247894f0706 0x4fc10883c103a2 0x329c3928de505b2 0xc145bb88691abe))) (q (q (w 0x285c441888885b3 0xb642f3838396de 0x1c246f282110b5e 0x329c0e88305018a) (w 0x26aa062c01914e6 0x2cc26f41d18032 0x74450b852f0706 0x1cec39487270e5e)) (q (w 0x3fc22a81831b8a 0x29cc39387290e76 0x28ea16cc0c50d0e 0x29cc6f3430583ae) (w 0x29bc32643f78032 0x33944ae806b035a 0x149c34a80ff14f6 0x3fc00c84ec87f7)))) (q (q (q (w 0x3194345876908aa 0x31e46e5802307f6 0xfdc3738bf11c3a 0x311c16c80c514e6) (w 0x1d840c1868a87ef 0xa145dc43fb8ee2 0x1f4011828f10f6 0x1ec453d840b80d6)) (q (w 0x1e9c41d81110b22 0x1e0a0c1ca730306 0xb6453981831162 0x60e06283f707f6) (w 0x1434341840b1419 0x3514346869d0b2a 0xfec0c186911ade 0x60e0628a7307ee))) (q (q (w 0xb640628a7305f9 0x230c17243f78032 0xfda172c5e90496 0x1a4a16bc2d905ae) (w 0x64539868b12ea 0xb5e16b868d0b5e 0xfde0628c6b190a 0x393216bc2d70ee1)) (q (w 0xfee1fb80fb05ca 0x60c26ec1d71751 0x137e2f483f7142a 0x29cc26f8e050045) (w 0x39241fd82d7018a 0x6416c80c514e6 0xa444a088e885af 0x27cc1728b9f09be)))))) (q (q (q (q (q (w 0x3141fb82d71006 0x1d840f5870e85af 0xb9670281eb8ee2 0x2cfc68a82411189) (w 0x6b44138c3b180e 0x285472682e50046 0x2dd416c80c514e6 0x60c16b849d0bd2)) (q (w 0xcb429d80ea8483 0x2b6c2ae83d31806 0x2be40d78c1f1506 0xfde24e85e90012) (w 0x1fc4075853b0405 0xca419681d900b6 0x98c123869f0316 0x12742f48b750512))) (q (q (w 0x16e61d84bf0346 0x127402d82351679 0x363a0c5cc3b0346 0x1a7c1318bcb1a76) (w 0x2484193832901d6 0x68c24e85e90316 0xc9c28d418b9876 0x17a45ba892115d6)) (q (w 0x33f428d43fb893a 0x137e24e85e916ea 0x12fc26f89531825 0x2fd40fc89cb07f6) (w 0x62c5128c1f001e 0x8c1fb8c3b0346 0x2dd47268da705ca 0x34520c5c49d0bd2)))) (q (q (q (w 0x127421985e909ae 0x8c657804e87ef 0xfee2f48b751106 0x2b6c5cd81bb19b5) (w 0x10cc1fd83f71a2a 0x12742f48b750316 0x29cc0c182d70482 0x8a0c5c2d9018a)) (q (w 0x1124331424198b6 0xb660a6869885af 0xfee00c84a9094d 0x562253c0190335) (w 0x13942ba8b11063a 0xf0404885e90a06 0x31e40cd44a9877a 0x37aa0cdccd50032))) (q (q (w 0xa4407744bf842e 0x36cc01380f9005e 0x190c3ea8726804f 0x2a641ab80ef9bba) (w 0x28443738ab90046 0x2441ce86d50946 0x2ccc14f82970652 0x13b600c829d08fa)) (q (w 0x24f41488c851d0d 0xa745998c4709da 0x3be00c80ee89db 0x13e6325814f0e61) (w 0xa7c14b828909d9 0x12844f48e8689db 0x8a2281cc490bd2 0x169c1f580271bd6))))) (q (q (q (q (w 0xa7c276853f053a 0x24424082971666 0x2474357402788fa 0x1cfc3a189e90332) (w 0x14f40068013002e 0x17a431788f70a7e 0x66623e8091073a 0x13b614b829f1a29)) (q (w 0x11f404885e91212 0xa741164567804e 0x9c0cc8567038a 0x1fbc52287508333) (w 0x134c29c873f0e86 0x2441ce85e90c5e 0x84c2b941c588fa 0x2ae401188711532))) (q (q (w 0x13c1e2837f06ee 0x17a41a98909038a 0x11f4048839d0daa 0xa440cc829d004e) (w 0x9e00c829f052e 0x8140118a990731 0x1b5426483350066 0x34540134199809e)) (q (w 0xa5c23e80910bd2 0x6468b4027853e 0x9c1e0819a8427 0x13b414f82970512) (w 0x9e23e80910bd2 0x15d4116c9231a29 0xdde23e80910bd2 0x36043a885a11561)))) (q (q (q (w 0x17a41bb8b110e86 0x13c23e8091073a 0x17b427243778782 0x2dc419980610aea) (w 0xedc1bb84a90632 0x2442f483c1077a 0x17a4116406188fa 0x332116c47d0122)) (q (w 0xe040298067001e 0x2ff44144377911e 0x1fdc02780231532 0x1b5400b8db315d6) (w 0x6f456d81c3073a 0x141c47b88aa8953 0x29d415c82bb183e 0x120423c85e916e2))) (q (q (w 0x42c57585568573 0x13b62f4801303b6 0xb3c25480cd0571 0x9c1bb82e109da) (w 0x120414d818b08f2 0x1842f48d150386 0x24411685750b42 0x313401140cd88fa)) (q (w 0xdfc283885d039a 0x13b45b880cd076a 0x70c0c5837705c2 0x15d42d08d150536) (w 0x11e436a85e9045a 0x9c23e80910902 0x38a409240cd80c2 0xddc0f082bb040a))))))) (q (q (q (q (q (q (w 0x2a6a116c4790902 0x4246f841998332 0x2b7c04281990312 0x71c0de839d045a) (w 0x70c0e48ad10316 0xe041918327010e 0x3c08589ec8333 0x120423c83810332)) (q (w 0x2a6471241998316 0xf1449a835700d6 0x2b442ba804f0332 0x21bc0e18923051e) (w 0x345414d81c9037a 0x2441ce86d50bd2 0x334030802708fa 0xb842ba8376819b))) (q (q (w 0x345414d89230316 0x11e42f48061019a 0x9c23e80910902 0x7146cd84e480c3) (w 0x244484857f0392 0x336030835308fa 0x31ca00ac0150541 0x1b540c480591c92)) (q (w 0x39241d441998032 0x128419f8a8b0076 0x6400386d50bd2 0x14bc7198770838b) (w 0x71432880230426 0x2fc0cc800716e2 0x94c0298963021e 0xf7c1f5808717ae)))) (q (q (q (w 0x71c491828f1682 0xb8400a81bd0386 0x334192832d1666 0x24424084790daa) (w 0x1841a9802708fa 0x13ec50c82cc819b 0x2632087c6d50bd2 0xcfc01d8189138e)) (q (w 0x17a412a810f1b1a 0x23641928bd7010e 0x4f44678868821f 0x43c00780670276) (w 0x2d0404280231532 0x2f5c1968b3313d6 0x248c147890907d6 0x7240de81c3038e))) (q (q (w 0x120423e84790daa 0x3340308353004e 0x9c23e8091002a 0x2ad45528bb4810b) (w 0x2efc066c2890d92 0x23436a80850536 0x332042c01900c2 0xa6c066c0190daa)) (q (w 0xf040278061011a 0x35a4011410f810a 0x132419a83411482 0x31620ccc6d50942) (w 0x31e41ab806b00fa 0x70c0cc851b13aa 0x43c00a81c9037a 0x2141e083b7009e))))) (q (q (q (q (w 0x1b542f4806106a6 0x9c23e8091073a 0x1efc552877c802b 0x18600c86d50f66) (w 0x25405d803b0309 0x12f425d8063011e 0x15842b1812d024e 0x120423c85e90316)) (q (w 0x21600c8a4a8077 0x1df4380860d0d2d 0x2ec0938a4b0cea 0x1fbc58883ed07aa) (w 0xec6248cd50336 0xf0402788ab09ca 0x120423c86d50bd2 0x99c12e82950122))) (q (q (w 0x9c142808704ca 0x5413485a706aa 0x356201dc01908fa 0x75c102806b010a) (w 0x5645a68023097a 0x312466a819b05d6 0xe0409689630316 0x13c54083c509ca)) (q (w 0x120423c86d50bd2 0x9c1328267052a 0x5413485a706aa 0x140a013c03b08fa) (w 0x268c0298c850316 0xec01383b513ae 0x9a41338265050a 0x11f423c8015052a)))) (q (q (q (w 0x20cc61180158902 0x6436a804f0a42 0xee36a8a4a804f 0x9c72f40879066) (w 0x23dc565804f051a 0x1604170869f06ee 0x5424084790bd2 0xe0402940278316)) (q (w 0x23e1338265025a 0x43e0a7814b0c61 0x120423c808f004d 0x6404340278316) (w 0x54625804f1cbe 0x1c346ec8724810f 0x49e39f87430c82 0x6440c780cd0ec9))) (q (q (w 0x21c093862f0333 0x3942013c027011a 0x1c343788071020e 0x18bc39f87430c82) (w 0x21e01382150332 0x2345fb89e50d3d 0x542f488f7010e 0x1a7c54685e6810f)) (q (w 0x202441986d50bd2 0x9c4098087042a 0x1342093c019002a 0x5410a88091066) (w 0x1c020cdc019004e 0x27a43be871d1cb6 0x17a40cd8c790a42 0x21c455804f042a)))))) (q (q (q (q (q (w 0x9e093808d004e 0xfb41ea80bb11fd 0xcb4065805304d6 0x49e1198928810f) (w 0x390c5a38ae90ce1 0x71c58b834d1436 0x21c2be8e650432 0x54240847d08f2)) (q (w 0x8c29580271666 0x66e04686d50a5e 0x71670d8d830d29 0x18cc109c0e31bf9) (w 0x8b60838d830d06 0x8b43828c350d35 0x5436a808d0336 0x62c10e82e28337))) (q (q (w 0x8b60138b330902 0x94e5b78dd90c99 0x956437808f1779 0x5424084790daa) (w 0x285a15cc0270662 0x94451242bb9bb2 0x150c10284fb1b66 0x8640e481bd15be)) (q (w 0x11e42f4808f177a 0x2ccc19880150902 0x254c4904251804e 0x94415c42e3893a) (w 0x14bc011819b045a 0x944011419b8daa 0x1b542f482e318de 0x9540138b330652)))) (q (q (q (w 0x5424084790daa 0x190c51180270662 0x14a116c19b0de6 0x237c47e42518192) (w 0x66c379822d011a 0xac4346419b802a 0x2ad404680870466 0x8c3bc865105c6)) (q (w 0x1bd46e5852f0a56 0x1b542f4819b0ec2 0xca4240847d08f2 0x84a0cdc0271666) (w 0x1c1c3b886551aa6 0x393a0cdc6d50336 0x2acc0438e4d1b0e 0x8c38d865105c6))) (q (q (w 0x1c44553852f0a4e 0x1b542f487230e1e 0x20cc240847d08f2 0x84e0138b330652) (w 0x39940438e6b181d 0x11e4099865105a6 0xc94198848108fa 0x84c0cd8215065a)) (q (w 0x14bc01180271666 0x192a116c0190daa 0x85411682558576 0x8b629582130336) (w 0x21bc0e280871cc9 0x11f423c808d045a 0x9c19880150902 0x71636a85270426))))) (q (q (q (q (w 0x8b6293821504a5 0x71411682e304a9 0x9c59983290bd2 0x14ac109819b042a) (w 0x2ad40438bc6838b 0x1de4038865105c6 0x7143228dcb1cc6 0x17a4297852b0046)) (q (w 0x120423e84790daa 0x8540138b330652 0x1c9a0e2c2130336 0x8540e28ddd1822) (w 0x19ea0e2c2130336 0xf2c0668a430506 0xb8c011808d0ca2 0x1dc470e87830a5e))) (q (q (w 0x66c0e2865d0f8a 0x5436a85e90426 0x66e0138b330652 0x19546a98e030e75) (w 0x350c2f341c58ee2 0x644ae81070427 0xe5c0708a4e845b 0x161c09e838f0732)) (q (w 0x41c355872d0e72 0x1c41168e63029e 0xac13f422d842a 0x742015c28d01f2) (w 0xe7411686451af6 0x71401383d71066 0x1b5400a819b042a 0x540cd88331576)))) (q (q (q (w 0x4ea116c0190daa 0x53c1cc8397004a 0x1a9c31d870900e2 0x8b438787110e2a) (w 0xf5c1ce86d5042a 0x66c611819b004e 0x6400a86d51066 0x9e10e80e8804b)) (q (w 0x1b544fa40e99146 0x66e00a88090032 0xf2c04388810c65 0xb8c328808d1a6a) (w 0x192c32683bb0c5e 0x14ac293864f0046 0x19040cd85210a5e 0x190c32486550c8a))) (q (q (w 0x11f423c86d50bd2 0xa2c42e419b8902 0x22c51d8a510a7a 0x1b9423e84790bd2) (w 0x2b7c732408b83ae 0x1b9463f862f0116 0x2e942a7422d83ae 0x118c4418493011a)) (q (w 0x2024012822d0f56 0x94e63f85dd002a 0x3a4399814f14b9 0x31e437f875104ab) (w 0x1c4012848104a6 0x14ac2908c7f0336 0x1b5429780230a4e 0x31e412a86fe84a7)))))))) (q (q (q (q (q (q (q (w 0x8b44fd425598fe 0x2345fb82551106 0x12042f482530796 0x66c0388025002a) (w 0x14bc011852718fe 0x22c6f5422d8daa 0x17c3db86510c5e 0x8b43d7875b0f7a)) (q (w 0x14bc29585270046 0x5436a8c7f0a42 0x2b7c144422d804a 0x1b940eb862f0116) (w 0x94e2f48b75004a 0xf5c1cc8a4f072d 0x1a8c37c86f10c5e 0xe7406e80e301c2))) (q (q (w 0x1544056813c84ab 0xf5c0468bad039e 0x25342d7862f05c6 0x1be438386f10dfa) (w 0xeec1ce8bfd0d46 0xcec19b880904aa 0x35e2056c36306d2 0x18ba0bbc17b02ee)) (q (w 0x5ee1eb84070eb6 0x5ec0e783fb0f49 0x10e4081843707fa 0x5ee19d83371196) (w 0xeec62482e31541 0x2b40bb817a8517 0x2ff4145839704aa 0x10e4200839d1012)))) (q (q (q (w 0x8c12a813d072e 0x66c038822d04a6 0x1b541ce80151012 0x2a82056c5e916ea) (w 0x1a5a0bdcc4909be 0x3134107822f12f2 0x124c01181cd0aa6 0x22ac0ac885d0a0e)) (q (w 0x9436a85e9011a 0x83e0cd80151012 0x1ebc35c8407039d 0xff410784df0f2a) (w 0x4f407d84390206 0xd840bd813b0286 0xcdc19a80ad17fa 0x1c411683990676))) (q (q (w 0xe7400a88090336 0x1c411683970daa 0x2320bdc39d0336 0xfd42b6820f89be) (w 0xe641cb8335066e 0x1be437787070b5e 0x38c0708e430d46 0x2ff4056817b01ba)) (q (w 0x20240cd8071045a 0x8b46f3839d002a 0x6400a88090daa 0x3ec1e6868c815b) (w 0x4ec46581431cc6 0x5ee3bb86d50bd2 0x18bc328808b1569 0x14ac3be80230ef2))))) (q (q (q (q (w 0x1ddc36a85210a5e 0x32ec0bd408b8e86 0x66c03880ad0dea 0x158a056c481004a) (w 0x10541e38667187a 0x2614200802d006e 0x65426483350682 0x17a46338be3045e)) (q (w 0x543b7848108fa 0x1cfc027862f0776 0x5440480e30eca 0xb605684a30de6) (w 0x8040c1808f1771 0x94240847901d2 0x23e3b2873f009e 0x8c0778907177d))) (q (q (w 0x135c29f84bd011e 0x120436a84a3005a 0x2efa016c0ad009e 0x1fcc3b7408f8866) (w 0x237c077c0190de6 0x2e6c26684d7011e 0x540278025005a 0x2024564402d815a)) (q (w 0xb437380190daa 0x1c9a016c0ad002a 0x75c0748ddd1c02 0x9424086d50bd2) (w 0x2b43b2873f009e 0x1bca016c019005a 0xb40118b3b11ce 0xb6056804f0daa)))) (q (q (q (w 0x199c34582db04a1 0xb46ee81490286 0x1d9402783b50c5e 0x11e40cd80ad0e7e) (w 0x33aa016c0250902 0x11e40648053051a 0xed401680250902 0x1d9439f804f0c5e)) (q (w 0x92c261408f822a 0x6406b8ae9011a 0x1a2c576808c815b 0x23c3b087710316) (w 0x1dbc39380ad0cce 0x85401280150ec2 0x1b544ae408f805a 0x314a0cdc08f02f7))) (q (q (w 0x1a540cd80fb0d8a 0x946af88810c66 0x2a941e5802d042a 0x6404786d5011a) (w 0x21c14680cc845b 0xb4240847d08f2 0x314a043c08d011e 0x19043a88aef029e)) (q (w 0x21c31788f70026 0x2a940cc8025045a 0x6404786d5011a 0x4ec0678c90845b) (w 0x1b543268071029e 0x946047802d004a 0x1af4166827d1269 0x6140ed8b4d078a)))))) (q (q (q (q (q (w 0x128456c8c9101ce 0x8b4455825102b2 0x9436a85e9154a 0x2340cc808f005a) (w 0x6401d41db8032 0x3fc043869c8077 0xec3df862f0336 0x76c3af8655029e)) (q (w 0x2346248c4b0332 0x2442043c08f002a 0x3940c289771456 0x18bc064802b01ce) (w 0x120423e84790776 0x8540c5801517ee 0x9450a84ab0496 0x11a015c02d0bd2))) (q (q (w 0x201c07288dd07a6 0xf4c5f240479a1a 0xac59980470212 0x85401280150316) (w 0x22c6e5402b805a 0x9436a808702aa 0xac6258c49011e 0x14e41e24047802a)) (q (w 0x27a446d837f06aa 0x17a42a784930732 0x1ca41e5808f073a 0x1cec00a87390ad6) (w 0x285a043c02d042a 0x21c297808b8266 0x1cec0388aa50e66 0x312c023863d0e52)))) (q (q (q (w 0x1b54015808d1892 0x23c0168215002a 0x2294099402b8032 0x52420a80d71366) (w 0x18f439c86630b0e 0x13042514047842a 0x242c73c88270992 0x119401681ad004a)) (q (w 0xb4023810f0daa 0x23c038802b002a 0x35c5fe8670810f 0x43c36a80870276) (w 0xe7400a802d008e 0x21e04780710056 0x8a0ccc0190fa9 0x43c36a8199010e))) (q (q (w 0x54016808f008e 0x2b431840878056 0x11c01280870ca6 0xac00a802d011e) (w 0xac023810f1412 0x23c01680150daa 0x1ec417b87aa804b 0x13c1ce86d5123a)) (q (w 0x562015c0250782 0x1eca023c0250782 0xac0238c47010a 0x941e0804f0daa) (w 0x2bcc70880228057 0x13a43f881c1066a 0x1b540158b9b095a 0x13c1de8015073a))))) (q (q (q (q (w 0x1dea015c0250782 0x1e0c3be8b6102b2 0x941e086d50056 0x2e6c4e984e88057) (w 0xef41e080151006 0x56463c4047804a 0xaa043c0250782 0x23ca015c087008e)) (q (w 0x2dec3f040478796 0x177472a85af0f8a 0x311c674849d1542 0x1722043c4931892) (w 0x23e00c84530a1e 0x56608283690885 0x312a0cdc103071d 0xe5a0edc803093a))) (q (q (w 0x76c2f3422d94ae 0xf04027802b010e 0x6436a8015004a 0x94616e8aca83b7) (w 0x2cbc26481b11b5e 0x854612818b1cda 0x941de83c1002a 0xac31a84a3063a)) (q (w 0x13c0438c2284a7 0x1b5400a80250782 0x1c6a12ac0190056 0x94c2e887b70502) (w 0xf04027849304aa 0xac0ed8015004a 0x13c01580870426 0x1b5400a80250782)))) (q (q (q (w 0x35242f341db8032 0x13c015808703b6 0x1b5400a80250782 0xac04382870032) (w 0x5401283c1009e 0x26f20edc0190daa 0x1df43de808d174a 0x76c2f08521151a)) (q (w 0x13c0158493010e 0x5600a80250782 0x299a012c019137d 0x127454b402b8032) (w 0x1f439f40878b7e 0x84e00c8d0883b7 0x232122c2450119 0x15dc0464247848e))) (q (q (w 0x9562b0808c84a7 0x23213ec5630119 0x16fc04642818aca 0xa2e24e808c850f) (w 0x232158c54b0945 0x155404642b98ab6 0xb8e00c83008577 0x11ca175c01905f5)) (q (w 0x6423742fb8032 0xc9600c859c8603 0x166a19fc0190b3d 0xf3c046434d8032) (w 0xd562a583d086a7 0x17221abc5590119 0x642e743618032 0xda600c847086c7))))))) (q (q (q (q (q (q (w 0x17121bbc0190b99 0x92c046438f8a96 0xea62ba808c8497 0x232127c24f0119) (w 0x6417e424d849a 0xeee00c882c85fb 0x12821e2c54b10bd 0x152c48443cd8a96)) (q (w 0xf464b8808c879f 0x27fa1eac90b0119 0x186c04643df8032 0xfee519808c87eb) (w 0x232237c93d0119 0x6430544718fbe 0x11e600c8b5688e7 0x23223ec01917d9))) (q (q (w 0x28940464481923e 0x12862a589cc893b 0x28e2251c69f0119 0x1b6404644a98032) (w 0x1306526808c8977 0x232268c54b1321 0x28f404644df967a 0x13a652c808c89cb)) (q (w 0x10b2276c54b1509 0xd3c046442d8a96 0x140e566808c869f 0x2b92283c0191ae9) (w 0x2b04046450f8a96 0x14f65b4808c8a73 0x2322a8c01916cd 0x152c5d245559242)))) (q (q (q (w 0x15664b2808c8aaf 0x2322adc9510119 0xc7c046456197ee 0x158e541808c863f) (w 0x232277c01909dd 0x279c0464565983e 0x15ce606808c8acf 0x2321f7c01907dd)) (q (w 0x152c62545758fa2 0x15f600c8c928aef 0x187a2bfc54b19d9 0x152c6ab459b8032) (w 0x167e2a58d548b3b 0x33722dfc54b1ac1 0x152c69145c58a96 0x2e605c808c8b93))) (q (q (w 0x2322e6c54b1c31 0x36bc04645cf8dba 0x17566da808c8ba7 0x370a2ebcda70119) (w 0x157404645d98032 0x179e2a588de8abb 0x331a1cfc019073d 0x6450945ed8032)) (q (w 0x17c6488808c8bdf 0x2322fdcd150119 0x272c046460b9116 0x187e6c0808c8c37) (w 0x232219c4330119 0x2b6c04646319106 0x130e00c84c28c67 0x1fca31bc0191549))))) (q (q (q (q (w 0x2b8c046465b8032 0x97e12f808c8cdf 0x335a33fc01915a5 0x6455b46818032) (w 0x133e267808c8d23 0x326234ac54b1891 0x214c046469f8a96 0x1af6493808c8d73)) (q (w 0x25a2362cd0d0119 0x31ec04646cd8a96 0x1b7642a808c8db3 0x318a381caf50119) (w 0x15c4046471f8032 0x1cbe52f808c8ae3 0x14da30bc0190c2d 0x152c3cf45378032))) (q (q (w 0xe9600c83a48e93 0x2323b6c54b16d5 0x645ff477f901e 0x1e1650a808c8033) (w 0x882160c54b0581 0xabc04642218a96 0xe0e1c1808c855f 0x232062c0c50119)) (q (w 0x16c04641838306 0xfde1fb808c80b7 0x2320c5c18b0119 0xb42484087810e) (w 0x16440aa402d8916 0x152e2c58154811b 0x1b9a3c7c9fb02a9 0x19ea3cfcc7909a6)))) (q (q (q (w 0x13bc5e147a18d86 0x16c4080845505aa 0x4610b80108203 0xb5638785270e35) (w 0x552277c5cd02a9 0x17463047ad8d2a 0xb060d682c08f6b 0x16fc3738bb102a9)) (q (w 0x2c0430187788b7f 0x180e0e685a90a16 0x87402c89e315a1 0x180a3ddc007042a) (w 0x16a427e85bf0dce 0x1b9c68f81968b7f 0x16fe27e85bf0b52 0x30da301c2b115a9))) (q (q (w 0x8c5f88603032a 0x1c1c786d503aa 0x13f43b485bf039a 0x30e061812a8c07) (w 0x1edc3e4c56b1aed 0xac42628a93099a 0x1bfc2c787b90a2e 0x16fc30181e10582)) (q (w 0x9ec1b047d189fa 0x34ec3db856b0186 0x68c0d7817f159e 0x1ee41c287d103f2) (w 0xaf428c88c10a2e 0x180c0f181e10586 0x16fc28585a90ef6 0x2b3a061c4fd0ea2)))))) (q (q (q (q (q (w 0x13120bfca9303f2 0x13f41c7460393b2 0x32e065812a871f 0x1f46387823f0e21) (w 0x5523e9c5a902a9 0x173436a802317e2 0x16fc15885a91792 0x13f41c7851703aa)) (q (w 0x179429480228fab 0x179636a80228a53 0x179468185290fa5 0x171458087808fb7) (w 0x284429487db0b06 0x145c19387d5042a 0x16a41c781d51182 0x13f415881cd0a16))) (q (q (w 0x1f4a061c0c30b7e 0x784160817f0b9a 0x30c28b85bf0562 0x1f2470d438f89fa) (w 0x5fc2e6838f1c3a 0x78430184cd0582 0x30c28b85bf0562 0x2c02061c6d509fa)) (q (w 0xe3e38d870f05aa 0x6b40998c0b16d9 0x287c5db45bf83d2 0x139c104821f018a) (w 0x1ed41c785170b7e 0x34ec132851904ce 0x17040f181df162e 0x142c0e684fd0186)))) (q (q (q (w 0x224c34344e78b52 0x8fa301c7330e4e 0x115413d868b0566 0x180c43f836304f7) (w 0x99c3da838f09ce 0x2c5c69d82650a32 0x17040f181df0daa 0x142c0e684fd0186)) (q (w 0x339c21e44e78b52 0x12f414083c7140a 0x8741d7827b00b2 0xe3c27382150f76) (w 0x145c0e6850b0b52 0x230419688130daa 0x146413387b504ba 0x2c5c69d826503c6))) (q (q (w 0x30c2e084fd03be 0x1dc459a84f484f7 0x16a413d8e1d0f72 0x9ee27e81cd0a16) (w 0x16a42df859b0ef1 0x1c443c18dcb0daa 0x170427e81df04f6 0x343c0aa438f8186)) (q (w 0x16a413d8dcb071e 0x1c9a1c7c6d509fa 0x238c11f87710d76 0x139c3e8871a89cf) (w 0x9ec3c044e78daa 0x994746427b871e 0x1bfc37988930d06 0x17428c85950e0e))))) (q (q (q (q (w 0x34ec14281e300aa 0xdfc2e081df18b6 0x30c28b827b1182 0x1654375438f89fa) (w 0x316c69d8285071e 0x23041bf85c103be 0x13f4061851704f6 0x139e10484e6871f)) (q (w 0xe3c0bf8acf1756 0x170428b827b03be 0x2db20bfc4fd0186 0x5fc3dd81b709ce) (w 0xa140f18007071e 0x17040ef8c5b1a76 0x145c13d88c106fe 0x1bd20bfc4fd0186))) (q (q (w 0xa140bf8dcb07be 0x1b5413d8c5b1a76 0x77c460851706fe 0x13f42d480c30b82) (w 0x5fe63b877a8187 0x1bf20adc15b0891 0x109449641b79306 0x9ee2c687ac83bf)) (q (w 0x77a1c7c16f17ad 0x2f5c1d341df8766 0x100c0ef87050856 0x13cc0aa41df8e0e) (w 0x4e40268b8c8767 0xd1c2238601020a 0x3740708b630602 0xa74376404d8db6)))) (q (q (q (w 0x13d61498c8a89cf 0x212c37a85d90dd6 0x24ac2488299084a 0x50c32f8639076e) (w 0x1c1c09f86fb0282 0x74438343b78d06 0xedc0a386f689fb 0x74437a43b78d06)) (q (w 0x2024212870709e6 0x5b400a8c2e8a2f 0x197c37b863902db 0xedc0a081470286) (w 0x118434186f10df6 0x118614e8808876f 0xbda28cc84b02a9 0x1bcc38086f508c2))) (q (q (w 0x1c1c09f84f30782 0x50432f81430c72 0x13d614c84f48b7f 0x17d2230c4610bb1) (w 0x14bc3808023044e 0x13d437584610a42 0x13cc24782990de6 0x1bec2df86f50e0e)) (q (w 0x50432f81430c72 0x1186341813f076e 0x16bc23084250a31 0x1a0c0a0865f0dea) (w 0x4fc2798707076e 0xedc0a286ec876f 0xa4c5a543b78d06 0x13d6481894e88c3))))))))) (q (q (q (q (q (q (q (q (w 0x14663768c1b1c15 0x30aa2dfcc150dd5 0x1462064c0c9023e 0xedc37886fb14f2) (w 0x14660e180a2823f 0x1b822faca790dd9 0x10c5108065012a 0x17d670585f4812b)) (q (w 0x3982042c0850de5 0x47e08f860394f2 0x16fa35dc04113c1 0x48412b80f9016a) (w 0xa7c29080c9023a 0x253c0b686a50112 0xee403280630e02 0x1bcc2f481c30146))) (q (q (w 0xa6437680410e0e 0x17d408f80150d76 0x1bec378813f076e 0x253c06480f8816b) (w 0xbc28c80c980ca 0x1bec02086bb016a 0x541db813f0de2 0x3982020c11f0bea)) (q (w 0x2022020c0410532 0x1cdc37540b5852e 0x288458c80cf15ba 0x17a437886fb0922) (w 0xedc0638603002a 0x13cc08f85f50dea 0x97a07cc6f3027e 0x1940968ccf03be)))) (q (q (q (w 0x11dc4a7842309ea 0x7cc0e680f9023b 0x14bc5a788ad018e 0x13cc37886fb0d96) (w 0x17d437983b7027e 0x8243018041023e 0x1bc437d811c81f3 0x180c2fa811f027e)) (q (w 0x27208ec3b7018e 0x1bac4618add03f6 0x12445108043182a 0x1c0405a8521023a) (w 0x1bb407c821f115a 0x4fc37886fb08c2 0x1bcc2f483b70e0e 0x10408f85f5002a))) (q (q (w 0xa8c375409d8c06 0x33c476806b016b 0x10c58c80a30142 0x31c08e84911442) (w 0x4fc27986f10df6 0x1bd400a85e9076e 0x274301811f0bea 0x22b2020c041115a)) (q (w 0x37c28b409d838e 0x1bc400a813f01f3 0x2d208ec3b70df6 0xc2c5eb86f505b6) (w 0x1041db813f09e6 0x47e0a586ec816b 0x474050806b016a 0x10432f813f013a))))) (q (q (q (q (w 0x2745a5811e813b 0x18e204ec0410cbe 0x197c04e80b58292 0x257c376409d8082) (w 0x10432f814b0292 0x28841de80b4823b 0x1bc437d848b091e 0x10432f83b7027e)) (q (w 0x1bd440482f6816b 0x4fc27980b5009e 0x2d6298809d0e0e 0x117c22e84e11ba1) (w 0x1bb431c83c10922 0x1bc437d814b0292 0x10432f83b7027e 0x1bb414d88ac825b))) (q (q (w 0x4b438080b50296 0x10432f809d023a 0x2740a686f6813b 0x47a04ec0410cbe) (w 0x10432f813f120e 0x52c32f40b5813a 0x3a24365411d8082 0x18e46e8821b0e02)) (q (w 0x197c38384f30292 0x1c1405a818d0082 0x1bb409f83b7052a 0x9f208ec09d023a) (w 0x3014375411f908a 0x1bfc1e3827d0b82 0x47440485791486 0xa54382826904ba)))) (q (q (q (w 0x2d411387010e0e 0x52c37681490c72 0x2d604e80410cbe 0x1c1405a85e9023d) (w 0x1bb412e8269052a 0x197c04e811d0296 0xf42e740418082 0x16bc0b383b2813b)) (q (w 0x2d640487070dea 0x1bf40118ddf1441 0x14ac29784910e02 0x1bc437d84250a42) (w 0x1bcc00a816709e6 0x47e10f83d8823b 0x173a096c29f1159 0x15cc0518b170242))) (q (q (w 0x288452088ad008a 0x1bc400a81670922 0x2d42d382530df6 0x321417b4045823a) (w 0x1c1c279804503bf 0x47c38086f50de6 0x1bc40b384911442 0x5408e80b50df6)) (q (w 0x28342e786ea808b 0x28c03580810242 0x104022835d0142 0x59c2488a210dea) (w 0x11637d86f1002a 0x136408fcc8502a9 0x85c4568297083a 0x124451080450436)))))) (q (q (q (q (q (w 0x59c27986f10df6 0x1c1c37a85af002a 0x28b2022c11d016a 0x186c38080870926) (w 0x1bec10b821f115a 0x208464041f38dea 0x1bf40f980491482 0x10845eb80650612)) (q (w 0x100c215842711e2 0x59c37886fb008a 0x1c1c37980150bd2 0x3912022c11d016a) (w 0x221432f40498856 0x13642d38253025a 0x1b2c02484911442 0x59c02086f3008a))) (q (q (w 0x2d437d86f1002a 0xc8438081df023a 0x1bec02484911442 0x59c27980410de2) (w 0x1c1c37a86f3002a 0x114365811d016a 0x17b42738bd68093 0x12410480410276)) (q (w 0x2d402286cb169e 0x17bc0b384f3023a 0x59c27986f5023a 0x1260b38c18808b) (w 0x114024816701f1 0x29ca022c6fb0de2 0x205405ac4f302d2 0x11431c80710082)))) (q (q (q (w 0x14ac0aa40f98de6 0x342c37e80b50de6 0x2d43d6411d8d2a 0x304438341df8b1a) (w 0x26245eb897c83e7 0x2d402086f10df6 0x148438080450c72 0x1baa0fdc1df0de6)) (q (w 0x257450680fb060a 0x17a432886f51cca 0x11431c86cf03f6 0x14bc38086ff0d96) (w 0x10437985210a4e 0x4760ef811d016a 0x10450680450d9d 0x13f20efc6f50dd6))) (q (q (w 0x2d401684251096 0x1bfa0fdc6f5008a 0x101c30e4253847e 0x3840828005174e) (w 0x4ec4bd83a30152 0x18ca054cbfd0672 0x18c414585471812 0x94c05486fd09aa)) (q (w 0x1a8c37c87051012 0xd1431c80410dde 0x1bc437d862f0dea 0x4b2054c6cf0de6) (w 0x2d44c480a9052e 0x117408e81df008a 0x1bec37881fb1442 0x219428681548153))))) (q (q (q (q (w 0xaa405a8041053a 0x4b638385af03be 0x1c0409688090109 0x2d438385af0152) (w 0x246a042c0f90dea 0x25f437940a988c6 0x18e4042816317ae 0x11605a8041008a)) (q (w 0x552042c28b08c5 0x15a41a640b59066 0x4b630381e681f3 0xd320f3c23f0ef1) (w 0x2e4c3c441fb899a 0x95e65e880c84a7 0x25da12fc2f502a9 0x331437a42a38eae))) (q (q (w 0xc86290871c860b 0xcae19584ad13ed 0x1e021aec56b08f1 0x36436d8783125a) (w 0x1dbc2f384788747 0x2aca1d9c3a30a5e 0x15ac47e43b7852e 0x1efc32886c8877b)) (q (w 0xd521ecce1d0a42 0x75c158435587ba 0xf760e189d314c6 0xa2220ec39d0d21) (w 0x6bc3fb44238ca2 0x372c211877c88c3 0x12ac19544238a42 0x75c1588c068657)))) (q (q (q (w 0x191a231c201040a 0x55e0ab872b0332 0x8644eb82691d15 0x1d5c0c28aee89c3) (w 0x13ce507879089cf 0xa3c1428baf1b31 0x14740aa432b8656 0x145e4b9873a89fb)) (q (w 0xb4650888d705a1 0x146619484d9079d 0x16fe43f88eb0e75 0x1e5a2fac2f50df5) (w 0xf0469a4603904e 0x644104820b0a92 0x1e7425784ad031e 0xb4c283420b841a))) (q (q (w 0x16342ac86c90e2e 0x12ac41380230416 0x29cc56384ad0962 0x2f72105c191031e) (w 0x63c0c8820b0b22 0x1e6413c80228417 0x12bc25585250a5a 0x12ac2ac869502aa)) (q (w 0x2f741058a730962 0x552283c18f0322 0x29cc2838e4718fe 0xf0411445078416) (w 0x12b40c7854116f2 0x3a040aa4229895e 0x8c114879d0a46 0x12ac1058507104e))))))) (q (q (q (q (q (q (w 0x242105ca73095a 0x1e9a048cd510856 0x16d2114c7770b5e 0x1bec04887a30b12) (w 0x24663f820b0452 0x1922105c2290b69 0xe7410f816b02ba 0x12bc256854116f2)) (q (w 0x1b240488787158e 0x5763bb8191031e 0x141e011852f0ec9 0xa44201815b0d85) (w 0x160c37d87a3079e 0xcc4283820b0b1e 0x1e1c5398ac7095a 0x6440c786c90122))) (q (q (w 0x128a0adc15d0eee 0x12c4255815b0b82 0x2f464a415b8662 0xbaa05ec1910dba) (w 0x1b2456382d314e6 0x2de41048191031e 0x26ea0adc15b0e2e 0x12b425589fb0a46)) (q (w 0x5760ad879d14e6 0x163c2c586030df5 0x2f7428f84a885d7 0x6440c7815b0f3a) (w 0x148c16343318e2e 0x56c3ce8a730046 0x1c5c0c8818f0d92 0x654539826e858f)))) (q (q (q (w 0x1bec25584ad098a 0xb1c41386fb0466 0xcc438b84ad0956 0x1e7428e820a84df) (w 0x5740aa420b82b6 0x82c3cc8287017a 0x2f61148a7304de 0x29cc011820d17dd)) (q (w 0x1b24169815b0f3a 0x1c5c0c8818f158e 0x12b425582ea82bb 0x82c14380ea8417) (w 0x12bc19784ab02ba 0x1fa43bb40bd817a 0x56c3ce80910f0e 0x63c56386c905a6))) (q (q (w 0x2f43cc87170322 0x12ac2c685588123 0x1bea05ec0910962 0x2f605e815d8b2a) (w 0x12ac13c84fd0f31 0x1e741148a73095e 0x24605e809102b6 0x1e7404886170045)) (q (w 0x8a453980bd02b6 0x24410a815c8123 0x24410a85f502aa 0xb6c18540918452) (w 0x24663f8090817b 0x1f120adc15f1861 0x311c0aa415d88ea 0x26604c872a82bf))))) (q (q (q (q (w 0x63e2df887f0e11 0x6463be851f0ef1 0x1982105c45b06d1 0x18d41404229829a) (w 0x24455c426f850e 0xcfc2b5815c84f3 0x33cc180415d869a 0xb1e04883328503)) (q (w 0x18ba175c09112b1 0x244478432f8122 0xcce048894e8663 0x2a19fc09107e9) (w 0x244250400b8122 0xfd6048898e869b 0x12ea23ac09114d9 0x24407644a18122))) (q (q (w 0x12a60488aea81db 0x22a2255c09115f5 0x2445dd44ad8122 0x12c60488c1a895f) (w 0x2ee225dc0911921 0x24468845078122 0x152604885d48a4b 0x210a2acc0911441)) (q (w 0x2444ce45bf8122 0x17d60488b228bab 0x17ea301c0911bd5 0x2442af45fb8122) (w 0x5b6048816c8abf 0x2982303c0910c35 0x2444c4461b8122 0x18be04886308c3b)))) (q (q (q (w 0x228a318c09117f1 0x2445d146498122 0x1b2e0488a008d23 0x37a1dcc0910771) (w 0x24458640df8122 0x1b86048886e8dbb 0x3a2a37dc0910e5d 0x2440d047178122)) (q (w 0x1cbe0488c168343 0x1ba3abc0911859 0x2441fb406f8122 0x1d960488d9a87ef) (w 0x102a25fc091097d 0x244074440b8122 0xabe04882ae81d3 0xe0a3bbc0911889))) (q (q (w 0x24400843838122 0x13d604884f48023 0x32204ac0910129 0x24402440c98122) (w 0x24604884e08093 0x48a270c25d0a05 0x15641fa4123818e 0xc8e191832d064e)) (q (w 0xfd64838b1704f1 0x1dca27ec4fd0f19 0xbd41ef416182c2 0x325c10a86f705eb) (w 0x9c3c5878d0a3a 0x3544598dbe8f0f 0x1e5e35b82930cd6 0x1bda0b0c1610f25)))))) (q (q (q (q (q (w 0x1e1c10a813f0f2e 0x584389821d1172 0x85412f86f682c3 0x325c3c5878d0a3a) (w 0x85437b859502c2 0x97e27e878a82c3 0x13f61678c690591 0xbb6176891518cd)) (q (w 0xdd407980a701e9 0x3ce1168398814f 0x315a116c26f04f9 0xc54479426f81c6) (w 0x165413743998626 0xa64149827884df 0x2f843684787843a 0xe662d583988f2f))) (q (q (w 0xc4c1888cbf0e81 0x1e642d8875c8f33 0xc4c1888cbe8f33 0xe661cc875c8f3b) (w 0x6a618983110351 0x3e23cec5bd0f39 0x250c3a740f9899a 0x1e9e2de81548f47)) (q (w 0x154a3ccc7990e15 0x1d722a9c313062a 0xa2c3d141a98352 0xa1414787168f47) (w 0x1d023dac26f0dde 0x86410241a98352 0x170414587848f77 0x7423e4c26f0dde)))) (q (q (q (w 0x149c2c3875d0126 0x1d643a087c90e9e 0x24e3cc873d0f6a 0x17aa3dacba90a71) (w 0x130425147c9802a 0x1cf429581d08fa3 0x1b54049874b0b22 0x1d12049c75d0e82)) (q (w 0x1e8c3a541a98352 0xc4436a81d10b22 0x1d4c2908741062a 0x1bbc3c2875d0126) (w 0x24e39e85c104de 0x1d04049879d0e15 0xc44187839a8127 0x154e2a980928e17))) (q (q (w 0x16d23a0c5dd0351 0x1d0413786ef042a 0x1a543a580930b16 0x160c1cc45b58126) (w 0xb8c610813a8733 0x1d4c537863e85c7 0xe6c3e383ad00d6 0x1d14188830f072a)) (q (w 0x16d439e85dd035a 0x1e5c13786ef0352 0x6a6188830f0e7a 0xeb639e807d0e15) (w 0x1b421ccc3990125 0x14bc39e43ad875a 0x1d621d6c6d1075a 0x6e40ce43998732))))) (q (q (q (q (w 0xc5418784b90f96 0xeb40f4826f0002 0x6b414285248003 0x184430780010e96) (w 0x96c1cd823900d6 0xc4418785530a9e 0x1bbc1898003062a 0xe641d6809304de)) (q (w 0x24a000c7990552 0x11d404840038b1a 0x6b40eb84d30402 0x14843a5874f0ea6) (w 0x6a4186852b0a4e 0x413786ef075a 0x1cf400183990f32 0x2a2a000c0930d2a))) (q (q (w 0xcb4250836f07ee 0x159411a84a30652 0x70414582870bd6 0x2424a81af08e2) (w 0x8d42b24003800e 0xa2c143800309be 0x125400484710382 0x15942ae805a8007)) (q (w 0xa1c2eb828b0ac6 0x1274609820e80b7 0xa240fc8247010e 0x175c02d800f0ff6) (w 0x2a242bc80150c5e 0x11c40e0828b050e 0x33d2001c003092a 0x1e1454587fb09fe)))) (q (q (q (w 0x58c5c5405b850e 0x1a42049c1290256 0xa1c02d800f0ae2 0x6b423881c10516) (w 0xe2bc84950006 0xa1c1bd8b29058d 0xabc054405b8516 0x16c2b1833f13aa)) (q (w 0xdbc007856507a6 0x1bec2b382c706a2 0xc5c143828b06f6 0x1c1a0405b8006) (w 0xc1bd856706de 0xa2c143805b0652 0x2a613582e080b7 0xa1c25185a10aa9))) (q (q (w 0x2c9c19f419d8516 0x3ac193819d833a 0x6a6001828b050e 0xa1c0d4832d01d5) (w 0x81454540eb8516 0x2a4401c853b07ee 0x12241a08555000e 0xcb427283290006)) (q (w 0x120402d80eb09fe 0x1f2414582870982 0x6740014039850e 0x3c0ee419d8072) (w 0x8d448d85650f0a 0x12a425181bb03f2 0xc9c314835109ca 0xc18b828b050e)))))))) (q (q (q (q (q (q (w 0xe402d80eb09fe 0x27540d94003833a 0x11ec14883e88073 0x1e14054818b0126) (w 0xbac2f58039042a 0x15941e9826307a2 0x1c007805d00aa 0x6b40f240398946)) (q (w 0xc0f040558f0a 0x16c0d1854880b7 0xf4c2b182bf056e 0xc01c80550aca) (w 0x10cc12786b880ab 0x24e2d089f680b7 0x7840d1805b03c5 0xc01c85eb00aa))) (q (q (w 0x1565f181de8073 0x133c58280931025 0x69c303850280b7 0xe40bc805b00aa) (w 0x333c0048ad5032a 0x133c24083d306ae 0xb7c13187648073 0xe41e889d5099e)) (q (w 0x41409c40398902 0x344069405580ee 0x28ec25f405b8002 0x24e2f4806b1c4e) (w 0xac2054c2dd1801 0x1eea068c5c10b86 0x9442a440d38346 0x5e6147800a81d7)))) (q (q (q (w 0x33620cec2830a0d 0x8c1ea809b019e 0x1ed40d281c3038e 0x29cc36c81790016) (w 0x159204dc5c1042a 0x92c2e0810912ee 0x45c08d82dd0136 0x1c7204dc0fb0ab6)) (q (w 0x28ec3014117833e 0x226a08dc1d717f6 0x1a5427741a58602 0x1de42b980228353) (w 0x1df428f8c8702fe 0x6ce29886d502aa 0x1bd20dcc28f1551 0x1ca4584802316aa))) (q (q (w 0x20cc623829b051e 0x6ce0dc81b30bbe 0x1df4233801508d9 0x52c33441b38366) (w 0xa6c14f81b98e52 0x43c5a941b38366 0x1940e380a2821f 0x6ee33280150662)) (q (w 0x28c01980630111 0x245c271835f0142 0x12441d4845f0ab2 0x19940dd80899246) (w 0x222050c18b002a 0x20842644089802a 0x28c0e581bf007e 0xcc418480650e62))))) (q (q (q (q (w 0x1c940448403084e 0x5409f80d70296 0x2840878cf90316 0xa6c09f810f0386) (w 0x199201fc29b1a5a 0xc245f940899b82 0xb8442c834b0143 0x2f5c051888f037e)) (q (w 0x224198828f00ca 0x85c58588211902 0x1084213810f19f2 0x34b400a818b08ee) (w 0xa6c09f818d0806 0x173c58a41bb807e 0xd0c090857306b2 0x245c271835f0146))) (q (q (w 0x22422f85591616 0x62c24881c3021e 0xea40c6813f002a 0xfc0dd8d2d1246) (w 0x2d201fc29f0536 0x1b5408f40a393f6 0x1b54370815e816b 0x62c14780450b2a)) (q (w 0x35c71f411f8536 0x20cc2d78e830ee2 0x1b5414f803f0366 0x14346a04121823e) (w 0x4840cb415f8bc6 0xfc08f800302be 0x9044fd41218366 0xc090815f98de)))) (q (q (q (w 0xa6c00a86d5023e 0x1ba42998424823f 0x486642883302aa 0x15d40aa85af1bd9) (w 0x6cc0908b090bca 0x137c14d86d5007e 0x168c30f86fb190a 0xa7c08f8b510bd2)) (q (w 0x22ec45787068243 0x10920ddc5af1d06 0x8bc0dd815518ce 0xf6c100822d0bca) (w 0x227c2a1842f09f6 0x137c37d8c850242 0xa7c08f8b510366 0x70c0de81c90daa))) (q (q (w 0x4862f485a30c3e 0x14320ddc5e90fa1 0x20ec37b865f1326 0xcd42d287fd0b2a) (w 0x6cc09086350992 0x100c08f829f007e 0x6ec0de81c90536 0x1ee2090c28f0b46)) (q (w 0x147c28e87b10ae6 0x6fe30b81550fc6 0x71e236837f11b1 0x20cc41d81bf0f7d) (w 0x1cac60e8712837f 0x77e0df86c30397 0x16542ff8535125d 0x103c331865f05a6)))))) (q (q (q (q (q (w 0x77c0e5844b1ae2 0x1c720e5c1bf1066 0x72c3c687351332 0x304438941bf837e) (w 0xbea0e5c16b0e56 0xe740e587931946 0x248c2b481bf08da 0x19ec41d857c837f)) (q (w 0x47c14786d50f26 0x1f8a0e5c1b3053e 0x147c2918671010a 0x2d64339892f0cea) (w 0x2a5432f86750b2a 0x112c2d789230ad2 0x77c20e846c83bf 0x48414786d5037e))) (q (q (w 0xfc14f811f0536 0x17920efc1b30396 0x17d44608b0902ae 0x1d1c23681c711b2) (w 0x1f8c584825e82af 0x16540ab878d0c2e 0x72c2d781df0dee 0xea414786d5037e)) (q (w 0x47c14d81211246 0xfe0d9803f053e 0x1b22090c8c90a79 0x10cc0908157807e) (w 0x20cc34a85db0b52 0xc7c0ab412181b2 0x10044b683c70f8a 0x36441986950bb6)))) (q (q (q (w 0x1a54623828b16f6 0x10cc5b985fa82af 0x4860ab81208367 0x1f41cd843b0279) (w 0xc62341578bba 0x18cc07c8254837f 0x8bc0ca8c470516 0x16a42c4827104e6)) (q (w 0x1ef4288871c81f3 0x34120e3c7bf0e6a 0x38c36d41cb85f2 0x78e142817883bf) (w 0x23636a852b0119 0x7420fcc6e7032d 0xb742fd41d18daa 0x198a107c5e90ba6))) (q (q (w 0x1b5417e42179822 0x2bbc46984ec846b 0x15fc0f342398bd2 0x79e36a87a90ece) (w 0x8c0498c890a0d 0x90636a806b00fa 0x14bc37382390045 0x28d2123c6d5079a)) (q (w 0x3ec08d424f8002 0x46e52e898b00d6 0x1e32128c6d514f5 0x1d544f781530c62) (w 0x1b5409c42558e6a 0x1104055836a8273 0x11541b184551102 0x1f403c8075026e))))) (w 0x34ac10488d50046 0x32ac674813900d6 0x13ac17c86bf0f7e 0x2ae36a877d0d2e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,129208120254578),(2,15089733908562725388294),(5,12080971911),(8,810745251450986635),(10,15101321425),(12,549504032906395695),(15,4353927045738278764551),(17,11677450286),(18,549502383840256055),(19,1085496166010183840),(21,64878904459323),(22,8302025743846790660240),(26,1058448728514551943),(28,75566387139613603042926706),(29,67078129066063),(30,62870636662092568835793031),(31,136904164319346),(32,12214255649),(34,123707273224246),(35,37783433413511580656353371),(36,8302034751046850683025),(38,1360510172885638666406399858682923222961504288),(39,131956496654414),(40,544750443661985150461935739019),(41,66498447197151379519078544),(42,409871000961024011),(43,9150643509288452087928),(44,96768768655499),(45,1841990940970115082),(47,1116995523670302840),(48,1080992561147805775),(52,63228026224710),(55,72846082666534653650280601),(57,62129319829521),(66,8855495628299160641650),(67,1121525515335147634),(68,107215269855265),(69,864791741218684974),(70,8188125263),(71,4612235521361185562701),(72,9187564043225642967215),(73,4523440384085792431522199460364303),(74,557131656484337686070504300681),(75,66498631664601462463430801),(76,9150593972434954092576),(77,6899906535768206827634),(78,283147166870674634071845506761082805559410),(80,69518842834399787529543702),(81,1080990366889328702),(83,1115163859590176738415526912082752370903171078),(84,9224214309501433757843),(85,594282250148669798101849210906),(86,67404514350024402231894041),(88,8117414157133615882380),(89,1058472918306521134),(90,126456052007022),(92,1126024162059640946),(94,869297544232173725),(97,16846266539),(98,105563586183201),(100,4564022529919694324292320278716552),(101,66498779238556251163148428),(102,1004401684225351759),(104,16846184635),(105,1085494515534733454),(109,14351864157160289263626),(111,75263934305749616066535569),(116,8892204447971136626848),(117,8375664074963968802930),(118,12081062056),(119,1116992770931490894),(121,2231312671915702632257777576329230),(123,4462667441652123926058495919726737),(124,69820004526785198624792598),(126,1116994972639232032),(128,563008783400787997),(135,105563317993505),(136,16644014199),(137,6510321742),(139,1080964527627829306),(140,25840670916622),(141,9224430485583289573408),(142,1013409982253522998),(143,1121520017240039538),(144,8227806370852380270617),(145,56826191963904516446953612),(147,4612203968122623287322),(150,1085497268072366281),(153,127005874454574),(154,1116992771334193214),(156,2147696654),(168,7121199901311589163041),(170,67078129041470),(171,37177826616394119890984982),(172,549489187821838347),(173,66496713050082214595928203),(174,9150593933404841861224),(175,9187514490982203514942),(176,1053965471060451424),(178,869297544165040273),(181,563003285842821152),(182,8302025737250526142609),(187,531454995753885718),(188,136901480054919),(189,43432856993809),(190,53331817324569),(191,131957099716698),(192,873792345753075846),(193,1053964921237373042),(194,124804368777350),(195,1393962652810086960464033542832548501860614178),(196,873791246241448070),(197,1013432524591038578),(199,105565599793213),(200,131956831281242),(201,13087703208),(203,8188248174),(204,35737282281489),(205,4501537028774241484819),(206,100616790933657),(207,1080966727188471920),(208,7121294495597542572193),(210,8264979065136010756118),(212,1116992770864431166),(217,75566534713565090791415922),(218,1085496167889502377),(219,69519949760647998655291446),(220,105563317551137),(221,1099002568859394162),(223,127008693510258),(226,864793392701210686),(227,74962256118055779969777696),(229,549504033107746863),(231,2028466290842674116885172300431366),(232,68727396483163),(233,33248522554743594743447566),(237,13086613519),(238,102266259726474),(239,63228026224695),(240,128654538793098),(241,16711606407),(242,1053944579064422538),(243,128658296430694),(245,837712416006856736),(246,34088149114895),(249,819690870269198368),(250,72846082666520359931740305),(252,128658296488054),(253,128101225775220),(261,1008892084948172832),(263,552179897323437446788677681266),(264,105563585986593),(265,549505682375163959),(266,1581239),(267,7084234340171264557080),(272,1040432126954569774),(276,837753100084658209),(277,131954281685166),(278,1099004767009914994),(280,9150643509288452178040),(282,4362567712),(283,123155772538913),(284,71032730835086314187382899),(285,282270278373146871828672757766),(287,531483586009358398),(288,552177781555665650101676269583),(290,102816485367922),(291,69521462717971245600464975),(293,102816619585650),(294,100617327632498),(295,247613398214215838445227622410),(296,50029926785038),(297,1035951072483262497),(298,75868950482750811684077601),(299,123157450194977),(315,9187482954240879911051),(316,98967859093672),(317,7718420542),(318,1126034061355532402),(320,1053900593431248928),(323,16846250098),(324,129207583015080),(325,129208120270962),(337,581901642305875552849687175313),(339,4169446089253559164975),(343,9187564043225642893426),(344,15705333875),(345,1116992773615968284),(346,4501523500381562552346),(348,138003944464498),(349,138005152817266),(352,9261305957133176889459),(355,116561924391106),(357,9224241334398605303962),(360,1121528813870399603),(362,128655343607866),(363,1008911879848075288),(364,1121502420288675873),(367,1126024165750882418),(369,6457108059074775482390),(370,6862481563483747123226),(371,5050916748228279694518374927654944),(372,35738154885145),(374,75564763501818758222503968),(375,105563585888289),(376,837748699487797270),(377,463901001343385614),(378,8188182583),(379,4612217505311932145726),(381,53332220182560),(382,35738289143840),(383,292768064666468384),(384,53332488683552),(386,819708464401399840),(387,74960263689512800171278358),(388,56630755057686),(399,1121511768487010418),(400,1080966172600033338),(401,8892344075503711551645),(402,66528373276760),(405,16711999671),(407,1085491219483205826),(408,1121520016837673154),(409,1013429226861772953),(414,8560329705973458714759),(415,9150643533480191475826),(422,9187564043225978830963),(423,1058472920589344882),(425,117112149532786),(426,14832787571),(428,1121523315976298665),(429,4612235507614672707613),(430,563016481592762393),(432,563017031416119388),(436,53332488618016),(438,563016481593065532),(441,1085473624813797536),(443,563017031415988284),(444,14832722058),(446,102265050628110),(449,8228112650814903672896),(451,309521584070648515997811302488),(452,302090920856209824533436432410),(455,1013416031245574167),(463,436899196936232992),(464,123314603015258981840576578),(465,74957644062688303712231449),(466,1010189298781438891347935494169),(467,819718360006049814),(471,1085496168627577007),(473,74957643963594817789091865),(475,1121498573072179258),(476,4888617846137127259714761394430097),(477,292766965087731744),(478,4612231017210325721143),(479,5608458752491461664792),(482,1116998268691046464),(484,1126029114626105387),(486,15436898419),(487,1121523865061326963),(489,14228807826),(490,842273746773524594),(492,8523206506202329374799),(494,1040434330005217395),(495,67077591777335),(497,136355885293748),(503,436899747497205792),(504,34156213124702086998712334),(506,8633945523490546639008),(508,1035927977772908626),(509,9187564043225643262066),(514,15052993577442018426946),(517,9187518980831895339023),(520,1085496168560591049),(524,72846082666528056580374688),(529,69823694141345856943243343),(534,1121523865396904051),(536,74961702850853658038632600),(537,1017936123883069554),(547,117269494288334069109948482),(548,1008889883777048600),(552,63228093358154),(555,123315045737123898500644930),(557,15033663581),(560,8671010148973494255751),(561,8523238031952899784819),(562,83017288908814),(566,136905372598441),(567,9187564043226247241842),(569,4612208499212188868637),(570,75264524660127665011499202),(572,66528238559257),(574,67078129041467),(577,9187564043776405815472),(587,194620672491619),(588,194621209362531),(589,4612231017210728341529),(591,72846414748441684632526993),(595,15704440942),(597,102816619585704),(598,9224214310601817915546),(599,6973693516462031028362),(600,8302034738949739716753),(602,7084369429468723765280),(603,36574175502955779451183151),(605,102816619372694),(609,1004405533186727961),(611,1085494515534741673),(615,1099002568859426930),(616,6863013045421294633075),(622,1126029114694131887),(624,1126036261452554354),(627,71032915140390865211629706),(628,1121520564580032626),(631,9150404782770046746686),(633,136354475212893),(634,557138609062179067750801113233),(635,1818747),(636,1035933477075992609),(638,1126002721515085879),(640,1116971880478416921),(642,1053968769125048378),(643,12080996520),(646,7084112739684938367008),(647,648584874647511056),(649,7718002743),(651,7084252352374509142076),(652,1121523315305422963),(653,1126031864010391756),(658,98967791911054),(660,11677851755),(665,50031738937376),(667,37783101264017565820608544),(668,1117016964952678514),(677,549502383840616510),(680,63229301448766),(682,1058473471284674674),(683,1080930438875078768),(684,1013431425616593053),(687,136902151110831),(688,137455598067826),(694,766339072451075673715203620719883846060395560151489331206),(695,50845506442066525737877566898722750482),(699,16643973235),(700,15772401778),(703,15436013683),(704,136355885252788),(706,1117019164310954048),(713,1035930181091385402),(715,1058448728716075162),(716,1085473625619013777),(717,549505682375499838),(718,9150665987699942211646),(719,136354877857907),(726,74959156763271189135605788),(729,15704481907),(731,126454038650904),(732,58032498107133609696944154),(735,873797295501803662),(736,16845856882),(738,136347428741198),(739,128658296504431),(740,12483256435),(741,126458870489184),(742,136351656632435),(744,4612194984015730270287),(745,58639839069354975934070898),(746,9187577559523358728417),(747,1126007121710071922),(748,563014831990071355),(754,1425454),(755,136347294523470),(758,4362469408),(759,63229301317694),(760,842273747041992818),(761,109407916974105),(762,1085484072456175761),(763,544988886527975456),(764,72542411888153956646084663),(765,137451034443890),(766,508942496182009888),(768,14351864145614343323654),(770,14942159955973048975366),(772,1116994970222592022),(773,581899223236755724923204321394),(774,50031470288921),(778,1035908187906162790),(779,549504033309048879),(780,9224453029973129404618),(781,6973711529761297465501),(782,8892344075502973329561),(784,549504033309073455),(787,481935743771074619),(788,127008761258150),(789,1080944184179867760),(790,98967322066972),(792,9261278941581518512273),(793,1058473471284396146),(794,15705358563),(795,4612203991214515150910),(804,8892389096106017382575),(808,1085496718316134569),(813,66528238960695),(814,15436054639),(823,9003006506854553919602),(827,1040432131384664214),(831,71031550081329405268312096),(832,4612122917623183138848),(839,1053965470590533728),(840,12080971943),(842,1007731),(844,136902150914072),(847,1053968764360048690),(848,1121528814205984976),(850,819735405792378934),(852,837749804301860922),(854,684610371184689174),(855,1053922586415644778),(856,80273610948686),(858,80273610948698),(859,123157383282784),(861,7674606730971398152334),(862,56524034345510701504708722),(864,436892598725197841),(866,842273745968218226),(868,12080971900),(869,1126002722656805018),(870,75564763627946491797192819),(871,100065222246415),(873,102265050628118),(874,63),(875,1117024664487215270),(876,842273745229897842),(877,63228026224662),(878,1085466478256726191),(879,1035896640617848925),(880,128654202757182),(881,136349106503695),(882,129205704024239),(883,15705358447),(897,8633923006042635354226),(907,1121528813870022824),(911,549504032906371119),(919,869298094189404320),(923,3357663239874520932374),(932,7919788133),(939,75264524615086170843922592),(946,15503622312),(950,6863013050369298194547),(955,616566985646785912103169687709),(959,581890458266250536891381235826),(962,1126024164207419506),(963,132504104591513),(967,1080990362594361406),(975,136904903041135),(976,5608247097605243535384),(979,531485235276660795),(982,64878904459326),(986,75567014153248630734405746),(992,14899699826),(993,4501415422237312548883),(998,1040455772025577647),(999,4464621033075656900687),(1003,463924642990972975),(1004,123157785567328),(1006,1008908577555570715),(1008,544997684231815238),(1010,119303521828929),(1011,126456320278555),(1013,83017490235406),(1014,1080990369439408224),(1018,14564352151),(1019,1058448728514674830),(1020,136904701403248),(1023,15704998011),(1024,131957100691567),(1025,16644882551),(1026,837737704572968992),(1028,16644489335),(1029,6862733794200676147222),(1030,123158188392481),(1032,63228026224665),(1033,16645005524),(1035,1080966173405634672),(1036,1117015865373171770),(1039,53330005139470),(1042,68725986828347),(1043,1044962122311065775),(1047,8892344075504450085024),(1048,14942407690241203339330),(1049,1523835),(1050,8855274888140710928435),(1051,707150362641645626),(1052,80273610948732),(1053,12214829175),(1054,1040432131183337622),(1055,1117015865104736310),(1056,136354475204704),(1059,14315123807345938333762),(1060,136351925067834),(1063,131954281144384),(1064,1116998271174115361),(1068,1058448728581857446),(1069,508960090113040416),(1072,1116998272918937664),(1074,131953610055734),(1076,105563586494497),(1077,549502382632558618),(1082,783676368243613728),(1083,864774695634198560),(1085,1040432130981970062),(1088,68725584314397),(1090,43433863675929),(1091,1053928081825734717),(1092,105564794118208),(1094,15503745190),(1098,1053965470590263392),(1102,123155772473377),(1104,100060792881178),(1106,43433863675926),(1107,1053965469784858720),(1114,517946946456313882),(1120,15906717900),(1121,137451504312474),(1123,58033051536480717282738208),(1125,30238314774542),(1126,69823804902845402390650902),(1128,864753254016565286),(1129,1126029114626760843),(1136,4501523526772257841178),(1137,1053947873034985520),(1139,34088551710734),(1143,9150670557827942711496),(1145,37783433413511580656353362),(1146,15772401851),(1148,136904768684213),(1150,522480784800964663),(1152,136905372786883),(1153,8301958157414907936913),(1155,106115020226720),(1158,136905372475567),(1164,1116994972370542650),(1170,34087008157721),(1174,563016481593212990),(1176,517964540789874714),(1180,436899747295928352),(1181,544971293200973856),(1183,72846082666519258004062241),(1186,1121528813870252208),(1187,32437740716054),(1188,50031738748950),(1189,1013431976244936864),(1190,247615513981974117185715519494),(1194,1085496168627806416),(1195,4612235520809952845850),(1201,85772108693537),(1203,837755302799065120),(1205,8634085111984821108816),(1206,545000430795939865),(1207,64874877435929),(1211,1022419930287661190),(1212,9224241334399142174874),(1213,819734301179641882),(1214,355818457570394129),(1215,131953878499355),(1216,355820106837835793),(1217,517970588104065103),(1218,5906153527),(1221,3691249690),(1229,554655172902065276642346385456),(1231,1085496718383653069),(1232,43435071758361),(1235,64874877435926),(1236,7919296562),(1238,819708464737247286),(1239,9187564044875917402320),(1240,596758131813980357348623253679),(1242,7084252321034669391886),(1243,128655075172406),(1244,562999985160208413),(1248,4612235507614068727858),(1252,8375371313497647243346),(1258,136904701657257),(1259,1121530463808970968),(1261,127008761110697),(1263,68009751991577410062631048),(1271,1080969473349779489),(1272,1085496716571312273),(1273,126456320417824),(1275,127558852821192),(1276,517967839324758071),(1277,16108011631),(1278,1085496168627699853),(1281,4501487489178541875259),(1283,1085496168560664777),(1285,75566497644411818020651146),(1286,50031738748942),(1291,126456723005504),(1294,8228090130622240235674),(1295,562985691509030944),(1299,8892344075504718160017),(1304,72846488431799445993537568),(1307,563008783400951837),(1309,1126002723327918234),(1311,35738288865305),(1313,8120844313),(1315,1116958682245234713),(1316,4612231017210325770269),(1319,2028466290842674116884622544617478),(1320,7158129430352400441490),(1321,68727597850649),(1325,72544220011379740969844875),(1326,3691249678),(1332,34086605496337),(1333,8633913992245169733770),(1335,1085463728604979342),(1336,1044962122311000233),(1339,4612167953620597448730),(1340,12953264182),(1342,4612194984015730008111),(1347,549504033107746878),(1348,8523413684433464967302),(1349,75566534713553545852207242),(1351,481918149437308975),(1356,9664061455),(1358,508942496047685664),(1359,1035933473317584918),(1360,15436046438),(1363,126456320352314),(1364,12214788186),(1365,105557411618831),(1367,79173159346191),(1369,102266662355002),(1375,75566497644409617655087155),(1377,137451504312347),(1378,37783396492997985571397687),(1379,105565197238336),(1381,15235186856),(1383,1121528814071767216),(1384,132506856521904),(1386,127008760971398),(1392,14832787602),(1396,544998782937538582),(1398,68727195000861),(1399,1058470169796796554),(1400,837749804301860987),(1401,9150666051479267565734),(1403,409860005374902286),(1404,1040455770549117063),(1409,75868655510506361046089902),(1413,96218610016391),(1417,96768768532615),(1420,65289410557456870878118033),(1421,1085496168560730313),(1422,1121528814205984944),(1423,495452589161791502),(1430,1116992773347287094),(1432,136354475475033),(1435,1053965468308422745),(1436,75566350250608711869808815),(1437,1085491219280551951),(1442,105565599522880),(1443,136354877866095),(1444,1080963972637270070),(1447,100059182391311),(1453,4353931549337905709071),(1454,544971292731113504),(1455,481935193277063182),(1456,563014832191529022),(1458,62126769430560),(1462,1053944579198673062),(1463,128655746261056),(1467,123158188490785),(1469,15436054599),(1470,74962256293718160435437736),(1472,1058468520529404079),(1473,83571206201426),(1474,123158187851809),(1475,1035951070939758625),(1478,549502382565310490),(1479,1007694),(1483,4353949571983558172694),(1485,127558852821201),(1486,864793391291703329),(1488,1053968769527701568),(1492,1126024713963167914),(1495,16711966903),(1497,37783433413509929845137437),(1498,128654941421674),(1499,864793392700719136),(1503,12080971854),(1504,1035927975088218151),(1506,10469466139),(1508,75264524655623515695136942),(1510,563015378725724192),(1511,63225878470678),(1513,8854941592625858396177),(1514,102264782405655),(1515,12215058455),(1516,123155504037921),(1519,66528171745305),(1521,450598),(1523,544969643463589913),(1524,128657893744736),(1525,35737282199569),(1528,15704383535),(1529,1035911484024561697),(1533,1058448728514699406),(1537,9150666051479267565703),(1539,127008760971407),(1544,68723839295520),(1555,8855279414832968810608),(1556,6862625694617493258272),(1561,517964540790112289),(1564,14942159963120948363279),(1567,563016478237351968),(1571,1917051),(1575,6973711533059362496566),(1576,12282175578),(1578,1040455771018879110),(1582,14563295287),(1583,119304729878583),(1586,85767141990461),(1587,450610),(1590,43434400669728),(1591,15435948079),(1593,864786790261981206),(1594,355818457100632081),(1596,16108044399),(1598,100065759412247),(1600,1121523314097250473),(1601,837748700830187535),(1602,15436529783),(1607,531488535422394418),(1613,128655343714396),(1614,16107036719),(1615,78619443724310),(1616,63228093358139),(1618,79171347521552),(1620,1008927826593251472),(1622,131951865233435),(1623,6715317447807017017376),(1624,1008908583326973984),(1625,1121528814003601498),(1626,1007675),(1627,864726316786909198),(1628,864793387331870752),(1629,12214550551),(1632,136904432746649),(1633,15571148995),(1636,9150287688078612422688),(1638,15705071739),(1639,14228807835),(1641,102266795638811),(1645,1085494517749383337),(1647,127006680727726),(1648,49482385825851),(1649,119304729878550),(1652,16107135088),(1655,131953476305008),(1656,545000433883291736),(1660,105563317452833),(1661,1121528813870252141),(1663,864754356279836694),(1667,1035892793199493142),(1669,126456051982451),(1676,12214452247),(1677,136351656673399),(1678,102258474082319),(1682,1116994974384054330),(1683,43433863675930),(1684,72846082666528056580219033),(1686,123158188458017),(1687,102266796204086),(1688,12482887707),(1689,136351925075995),(1692,725148263845945392),(1694,1053947873035296801),(1697,16643973210),(1699,614090803558139176332473483398),(1700,136355548946544),(1701,102259816136726),(1702,102257735761942),(1705,12483264539),(1711,105563586428961),(1713,1080992565912526906),(1714,4501487472134567878682),(1715,12483256398),(1717,1085496168560328873),(1718,1085496168560468137),(1723,563016481794588776),(1725,136349106495504),(1726,136351522816119),(1729,4612231017210325721117),(1731,837755300987248698),(1732,83572548124705),(1737,837769596450226208),(1738,4362289177),(1742,1053925883809448025),(1743,32437740740622),(1744,7158178974346951868550),(1746,63225878470681),(1748,1117021362663121002),(1752,85772108152865),(1753,9866182799),(1755,1053965470992777249),(1756,123158187950113),(1757,495422350444281870),(1765,15704383578),(1766,15435948122),(1767,8634085085595334041626),(1770,7158178969948368552070),(1771,5313220789615225954336),(1773,15235293337),(1774,105562780581921),(1775,1085494517279613073),(1776,864744461010952256),(1777,8265010643115799937057),(1778,105563586265121),(1787,1008911882129981473),(1791,842259452384034894),(1796,1117015860943790113),(1798,128653062004760),(1802,10201284631),(1805,136355146301551),(1806,15704490095),(1809,10201784459),(1814,819740900195745819),(1815,355814610286411801),(1816,1117015865776078881),(1820,43433863626774),(1821,1080990367291924544),(1822,131948911910927),(1824,131956831387759),(1829,7969808679346279465096),(1830,12483526683),(1833,864776895597092923),(1841,105562780680225),(1842,122607627468911),(1843,127006881947814),(1844,1080969473349779503),(1848,1080949679992610849),(1850,1008906378531831834),(1852,1049441529796804758),(1853,1116976278525599832),(1854,1116976278525190177),(1855,837753101896630304),(1857,10201554968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239a12dc6d50b39 0x1ef212fc6d51c7a 0x1b543c742638aae 0x25604a80c884d7) (w 0x1e9a064c38d05f5 0xf7c380426f8daa 0x1654674815484e3 0x1b5449d41558daa)) (q (w 0x27ec0018c78857f 0x1cd20aac15505d7 0x1f044bf8215147e 0x19d436a81550e02) (w 0x2834038876a861b 0x1f04258871d0c9e 0xc3e186877d002e 0x240c27a8b19058d))) (q (q (w 0x95413e80bb06a6 0x2ee060801713de 0x3941268215061e 0x95618681550e02) (w 0x204c1f183e70915 0x55438082550506 0x1c041868291061a 0xb4c174415582aa)) (q (w 0xba636a892484ab 0x58c09f897f0cea 0x9c20aac7c102aa 0x9c636a8ce905d6) (w 0x204c1f183e70921 0x39414182910176 0x5409f814b0cea 0x85439a824d02aa)))) (q (q (q (w 0x174c38e40bb84e2 0x5c00482cf05a6 0x2ec11a82150e6a 0x1efc13882150e6a) (w 0x85417e87348177 0x1cd438e82d30daa 0x11942574155842a 0x13c16682c900fa)) (q (w 0x1b540cf80230bd2 0x59c06f87bc859b 0x66436d864f082a 0x33c07286750efa) (w 0x8c10a8735002e 0x42412482cd033e 0x1b5400780bb02aa 0x2fc1aa812485fb))) (q (q (w 0x290c33a80c1012a 0x193c0b380df0f7a 0x5c1e582fd0332 0x8c10a87350efa) (w 0x42412482cd033e 0x1b5400780bb02aa 0x5c25840bf8f7e 0x2fc0a5867513de)) (q (w 0x1562092c2150e6a 0xb820aac4911632 0x11dc27a80b1184e 0x49400a828302aa) (w 0x19d406080e5012a 0x2fc09f89ef0296 0x5c00482150e6a 0x25462e8700812b))))) (q (q (q (q (w 0x2c63be80bb0796 0xf3428c80470f79 0x15641bc86190926 0x5403080b10922) (w 0x1a543be800f009e 0x2ec04a87010b1e 0x5c3df863102c6 0xb2a05fc0170962)) (q (w 0x27bc16d89790e5e 0x1c403085c30276 0x58c05d81090ed6 0x1c0407180bf0c9e) (w 0x24c2060c6d5012a 0x1c743be80bb088a 0x25401680c112fe 0xb605880bf02c6))) (q (q (w 0x25438080e317a5 0xb433a864f0292 0x170c08d40bf8daa 0x97c63c80230183) (w 0x14641e6411b8daa 0xde41ae86190f7a 0x18424887bf0ab2 0x1243b585e9002a)) (q (w 0x2ec00780170162 0xb433a80950e02 0x8cc4d34049817e 0x1142030c58f0e3a) (w 0x1804423845306ca 0x297408287b300da 0x1afc0528a690182 0x1b54000877d0f36)))) (q (q (q (w 0x10240308beb0046 0x59c32786db0826 0x12409f81690e6a 0x2ec04a870101c6) (w 0x1b5401686750efa 0x2bb43df40238f7e 0xb601186970efa 0x1dac53b85790f65)) (q (w 0x1efc65686970efa 0x9c2024c023005a 0x8c024818b042a 0x1b5409b4023805a) (w 0x12636a81f0805b 0xbfa036c6d503ed 0x1b5409d40958daa 0x2c636a813c814b))) (q (q (w 0x9d205dc6d504e5 0x1b5449640bf8daa 0x4de36a86c0824b 0x28c209dc6d5047d) (w 0x4418413d8daa 0x7c6000860482ab 0x211a002c0010009 0x430041f78002)) (q (w 0x1b540008186847f 0x92636a88cc830f 0x154212fc6d516c1 0x1b545f342718daa) (w 0x9d6000845684e7 0x36a165c0011871 0x1b540f640db8002 0x8ee000823a83db)))))) (q (q (q (q (q (w 0x166a166c6d512f9 0x1b542f742fd8daa 0xc3636a85fc85ff 0x18da187c6d5150d) (w 0x420243118daa 0xc5600083a08627 0x1a02193c6d50cfd 0x1b54657432d8daa)) (q (w 0xd0e36a897a8683 0x84a1a5c6d51009 0x1b540e942138daa 0xd4636a86e083a7) (w 0x185a1a9c6d51cfd 0x1b544cd43558daa 0xd7600083a486af 0x15b21afc6d50b59))) (q (q (w 0x1b543e143638002 0xb9636a82e486cb 0x621b5c6d50e6d 0x1b540e240198daa) (w 0xdbe36a840a838b 0x111a17bc6d505ed 0x1b5463a43798002 0x66e36a819a86f7)) (q (w 0x152a1bfc6d509dd 0x1b543d643998daa 0x9ee36a827a8737 0xe8a09ac6d50269) (w 0x1b541d943a18daa 0x436a804c8747 0x600080a6809b 0x152053c6d505c5)))) (q (q (q (w 0x1b5404940558daa 0x6a636a81a88127 0x57a051c6d50145 0x1b54090415f8daa) (w 0x55e36a81568243 0x71a07cc6d501f1 0x26c2f841c78daa 0x2ae65680aa8137)) (q (w 0x1e12171c0d11751 0x8541c743a58b82 0xea62c3896c871f 0x1d5a1d6c595017d) (w 0x162c5cb43b38eee 0xf6e2c383fc87a3 0x12da0d9c5e90365 0x32141fc43df8a3e))) (q (q (w 0xfa64d8863487cf 0x142023c587008d 0x149c0cb4051801e 0xfe6211876087ef) (w 0xbc20aec57702b9 0x149c2dc42f18552 0xfc629083f0880b 0x1342205c58d032d)) (q (w 0xab46dd440f8362 0x357a04ac139012a 0x65a156c80d127e 0x86c1fa441d8b3e) (w 0x1ccc608871a8843 0x1ffc0cb44238f72 0x109e06b8308884b 0x1644217c833032d))))) (q (q (q (q (w 0x195410f80588877 0x39407382cd1072 0x14bc0cb4059819e 0x111e36d800281cb) (w 0x1b221ccc6950731 0x52c33d8283051a 0x115e10a873b08a3 0x19ea232c2cf0469)) (q (w 0x115c364828305d2 0x1b1407d83d5037a 0x119438144718e46 0x20f406780a688ef) (w 0x92c10a873b035a 0x85439d84770c6a 0x1f1223bc7230a72 0xa2c3d8852d05fa))) (q (q (w 0x33c0ab42fd8a72 0x1dc43c1847116f6 0x14e423b828b05fa 0x75c3da41578e46) (w 0x1c8c2e081570bca 0x1f42f2415788ee 0xa1414786c885fb 0x55e22b82a902ae)) (q (w 0x1efa22bc0ff0059 0x11441a544718a42 0x85439d849f0bca 0x4e21a5c00302ae) (w 0xd2c32a8aaf029e 0x55c6a982150e76 0xa3414441578ee2 0x200c0cb434b8506)))) (q (q (q (w 0x1ccc083840488a3 0x10ba23bc7090e52 0x27cc051447b9006 0x9ae401826a8903) (w 0x72408f84c90a8e 0x134412e85fb0386 0xc4019802f04fe 0x20cc00a85e90012)) (q (w 0xa34141800a8063 0x1cd4039863c892b 0x20cc13540738e62 0x103c067836a84d7) (w 0x1ca41b5c4770006 0x2410a87090266 0x11f223bc26b009e 0xa9c2f2449d9066))) (q (q (w 0x35240018a6b0f6e 0xa9e02785770b0e 0x1db40678ae90ce9 0xbac2f287bd081e) (w 0x13c0048c9d0a42 0xa9c24e44a184d6 0x9ac0d88031000e 0xa153c4a108ee)) (q (w 0x2bcc5358493008e 0x125433044a19066 0x1c8425085e51342 0xc400382a70e46) (w 0x11dc13581b1009e 0x1df46a1803a84d7 0x9ae027883304d6 0x8d473e85870939))))))) (q (q (q (q (q (q (w 0xa0c6be849c854f 0xa9e16982a7051a 0x854099836b0e4d 0x44424e436b8012) (w 0x2e0a088c36b054e 0x55c20783cb01ce 0xa9e13580090f8a 0x824141810f143d)) (q (w 0x29bc10280d30b7e 0x3410a85e50266 0x39c67c436b8362 0x222400182e5081e) (w 0xdac0f4852f17e2 0xc40048215020e 0x4461358111054e 0x103c3b680cf060d))) (q (q (w 0xb5429780030bca 0x65c088870f0012 0x44641981111092 0xc1178a8f0ef5) (w 0x19a4073840f04fe 0x1d840d880091342 0x1e0c10a872905a6 0x1fac20742a78e22)) (q (w 0x398c322800300e2 0xa9c2f28a6f14d6 0x6c408887290ec2 0xc40048007042a) (w 0x14ac0cb411184d6 0xb966378196854f 0xc1e41981111006 0x43c5db8a1f0389)))) (q (q (q (w 0x82410c85070506 0x6ac103820514de 0xc410a83070bca 0x2a9c0cb403184d6) (w 0x20cc08888030062 0x1c3c4d086608063 0x9ae14280308223 0xc613581790061)) (q (w 0x62c00181e10135 0x85401880070b1a 0x282a0bcc13303d2 0x10f2135c24b0006) (w 0x1024527824f08a6 0x9ac1e58cff0802 0x35c71c80fb020a 0xc42f4801b000e))) (q (q (w 0x66c0f4872d0d56 0x1cec39485af02f2 0x6e10a87270266 0xf542b5822f191d) (w 0xa44073873904fe 0x1ca40bc801b0cc6 0x6c401882150e76 0xc407384ba8037)) (q (w 0x184c24b856e82f3 0x196400281f10c4a 0x2684188819b02b2 0x1a54072426b8796) (w 0x2b40f1876e860f 0xc40bc83070cce 0x3943b041798036 0x5e62c6869502f2))))) (q (q (q (q (w 0xdc01a82b10995 0xec08b40358362 0x9fc11e86dd009e 0x1794231858d006a) (w 0xc4154869502f2 0x4fc2f640358362 0x9f433787f50922 0x1494104826504d2)) (q (w 0x6c00a85e91626 0x6c41ea86d90496 0x26c0f080350062 0x85401a818b0006) (w 0x6e200dc031000e 0x1a7a01accf907a2 0xb445280fb157e 0x18d41d281e7006a))) (q (q (w 0x45e0f485e9042a 0x1d8433380ad0edd 0x7a410a8c73114a 0xd45f98730815b) (w 0x39c10a81e3015a 0xf4c1164035819e 0x141c47782690652 0x5410a822b0386)) (q (w 0x2a64087811882f3 0x13ec0f1817913be 0x92c1d2818b0136 0xbc0738117006a) (w 0x1c10a80cf0052 0x7a401880150012 0x151471e40098036 0x12410488d100da)))) (q (q (q (w 0x65431a81cd09f6 0xf541d2818b0136 0x31bc0188015042a 0x65a004c0090036) (w 0xd634a80298afe 0x2600d8c6f0012 0xc431a80290749 0x126623801b0dce)) (q (w 0x2bbc3fb83cd0db1 0x242f281ab0092 0x1e00380310036 0x52c3c684b10ce9) (w 0x1d5473889ef02a6 0x76410040098e6a 0x2aa00dc1c30346 0x214366810b1ce2))) (q (q (w 0x76400785c3033e 0x414000400f8e6a 0x207c18082fb003a 0x3540a680f5005a) (w 0x7241524001883e 0x7610e89070a8e 0xc635885210c55 0x11a45ec829902a1)) (q (w 0x124c4fc828a8093 0x2160a9873a80db 0x4ea04dc1d71511 0x1abc35a86b10b2a) (w 0x60435285d7050e 0x65407180be8157 0x132a05fc2330b1e 0x6040c280bf062e)))))) (q (q (q (q (q (w 0x9b435486a50156 0x1bc43e681dc8157 0x60418b81850156 0x170c08686ca8157) (w 0x1f340f084cb0156 0x2fe0c08185062e 0xa0c0448d270e7d 0xc5c3e685e5042a)) (q (w 0xb7416480fb030a 0x69c2558193017e 0x1f340f085c30996 0x2ac0c08317030a) (w 0x132c0e08690817f 0xb7a06ac3171986 0x4ea073c5c1048a 0x1abc35880e70b1e))) (q (q (w 0xc6c0c2809b01aa 0x1a940558181062e 0x79204dc6b5017e 0x16ac0cb40ab9516) (w 0x17942968398817f 0x79206ac09b0c2a 0x1792073c2870b82 0x1a94179818103b6)) (q (w 0x61418c80ab0d7a 0x18542f280d501ce 0x2ae0e681810136 0x3563548af108f9) (w 0xe62073c73f0301 0x164430a40f58a56 0x2bc43728ccc821b 0x14ac0868196822f)))) (q (q (q (w 0x45c04d861501ce 0x2c7a04dc1810156 0x148413140ab8a56 0x20d438040e78bce) (w 0x4662c18196822f 0x54611c84bd10b1 0x5e63b085210ef9 0x1b7a0c0c4710ee1)) (q (w 0x44e089865d0a56 0x7aa0c9cde10711 0x8cc4b7419f8a5e 0x17dc06d8378834f) (w 0x112c36387a500aa 0x2920d8c9a70357 0xda40fb838d01b6 0x36e20d8417073e))) (q (q (w 0x120e0c3b106f1 0x294016807b0206 0x1a8c37c835d00b6 0x89466d405b80aa) (w 0x41c50e87208393 0x40c01641cd81f6 0x1ca4083870883b3 0xd2411f837883b7)) (q (w 0x10dc1ca83970042 0x18f20eec0550206 0x349c2f241e196ba 0x7962c7839a83c7) (w 0x9f20f3c3550bc9 0x1020f5c26904ba 0x49439141f783ca 0x32740cb41258e42))))) (q (q (q (q (w 0x1a741af86968457 0x18b40a386b6845b 0x88c02486b6828f 0x8f665286468093) (w 0x1f62131ca6b0bc9 0x2143c9427d973a 0xb7e0a28684810b 0x1792179c14f0c99)) (q (w 0x39f439c41ff83fe 0x2e1407a82528603 0xc6e10f85e481eb 0xc629080230061) (w 0x34f414c82931769 0xd540a6867286ab 0xd765f885e486ab 0x1eda140c3550501))) (q (q (w 0xd7e140840d053a 0xc4c1ff834705f5 0xa0213ac45904ea 0xa061af8469166e) (w 0xc4e2f482250bf5 0x542a381c3177d 0x11141b041c3809e 0x1cfc4cf83330922)) (q (w 0x542a0850b0ee2 0xd1e3458163009e 0xac43738b1b13ed 0xd1c5ef866686bf) (w 0x1d841e587711102 0xd7c2ee85e70ede 0xcc447c4347809e 0x70c1af899f068e)))) (q (q (q (w 0xf3a0e1c04f0e7e 0x36821a3c5a70af6 0xb6416b427784ee 0xb662f488c285af) (w 0xd862f48ac30059 0x10216bc2d70cd5 0x35c1b0436b85ea 0x1e040e680fc86c3)) (q (w 0x246410b841505d2 0x2f5c5e740fd86a6 0x246407e81cd965a 0x3f410a81cc81fb) (w 0x15dc1cd40fd9232 0xde626e8c54839b 0x1dbc5a3852f0bca 0x36721c6c5e91c36))) (q (q (w 0x149c2f2867106f2 0x1054333852f0a56 0x119c2f48007071a 0x15c230897686f3) (w 0x1a6c2f282390462 0x1dbc5a3860d0a5e 0x15e20a87811c36 0x149c2f280c11b39)) (q (w 0x15c33c86670a5e 0x73407e8379165a 0x3f620a8a4680af 0x2f5c10bc215042d) (w 0x3f433482319292 0x1b8a07ec91906a6 0x1dbc05280fb0482 0x90620a80d705d2)))))))) (q (q (q (q (q (q (q (w 0x17941c6c6510199 0x2d1c290852f0f7a 0x36721cbce1b0ede 0x19d42f28671071a) (w 0x1484297852b0a4e 0x7341cb84150cce 0x32042f2405780ae 0xb542368288871b)) (q (w 0x1484174810712fe 0xa3c1428e64872f 0xe6e13d80570733 0x41c4bf84d3154d) (w 0x5e21cfc52105d2 0xe7e295839f1966 0xe7c1d8cd311141 0x17941fc8778873f))) (q (q (w 0xd1c297852b072e 0xe5e00a839f0386 0x179464e84d318dd 0xd1e1a3879f1702) (w 0xe7e3cf84db0511 0xe7c4fb83dd1595 0x14bc12385e50a32 0x9ec1cd8397068e)) (q (w 0x91e201846700ae 0x91c027846d1cc9 0x9ec1cd8397068e 0x100c233801500ae) (w 0x19c40488944848f 0x14bc29586750bca 0x9ec12386670a42 0x119c00a840300ae)))) (q (q (q (w 0x17946ef855880af 0x1484297869b0f7a 0x1d6c280876f0282 0x13a123c415168e) (w 0x1cd21a3c5310a42 0x39921cbca17069a 0x52c1cb829b052a 0x15c09f8491048e)) (q (w 0x9ec1a38403002a 0x1114650424788ce 0x21a4151810e872f 0x8e40eb80e91476) (w 0x3341cb891906f2 0x19c4339834d0ca2 0x14bc29585270bca 0x19d433286690cce))) (q (q (w 0x124413d8347048e 0x100c2f48057027e 0x90202bc467002a 0xe940c58977143a) (w 0x1eda074c215000e 0x22942f280c10276 0x3f40748b2d1012 0x10543c0876f01ae)) (q (w 0x17ea074c05708ce 0x3f608f85e9050a 0x4ee074846700ae 0x1bac38e859505ed) (w 0x100c15789490e46 0xc5438e4241823e 0x140ca839514de 0xce431d8be3039e))))) (q (q (q (q (w 0x1794035807100f6 0x1c5438c86eb020a 0x76445280a50d4e 0x73e1208949005a) (w 0x352c0e78aa9032d 0x102420980d70276 0x3a4419846700ae 0x17ec07d82d88277)) (q (w 0x1c1a0e7c5e9005a 0x73a090c5af0242 0x17920ecc11f01ae 0x4ea120c8a50182) (w 0x15c23380e903b2 0x4ee2c3819681d3 0x3a474182478cf2 0x19a411886608547))) (q (q (w 0x73a074c0e90cf6 0x47c07480fd17ae 0x3a602b84670546 0x73e70d8003168d) (w 0x285c55382550089 0xa541428b810316 0x31bc37385e50bf6 0x73c08f82af0cba)) (q (w 0xbac20185e9082a 0x19c400186728463 0x8c4333852b0a4e 0x4d2118c05708ce) (w 0x1f1418085af042a 0x8c407484150f02 0xa8e14a85fa84ab 0x8c407485e90372)))) (q (q (q (w 0xb6602b8467023e 0x165416c8121032d 0x15c12a80fd0082 0x95611880e908ce) (w 0x9547418231048d 0x165407e804085b3 0x119c11880e900ae 0x176433442f785b2)) (q (w 0x95411882f70cf6 0x124c2e88674862b 0xc01c82af0ce6 0x3a409f84910bd2) (w 0x19ec3348403002a 0x15c16c811f0cce 0x3a6118846704aa 0x10041e3831f0bf5))) (q (q (w 0x2f5c07486710672 0xbdc18a866101fa 0x95433382d9023e 0x15e2f4846700ae) (w 0x39ec5eb8213074d 0x6dc37a40e98d2a 0x15c73d40fd8de6 0x84e02b86da836f)) (q (w 0x1e0a118c1ad014d 0x35c0db821314a6 0x84e0ed82e8836f 0x95637a8bcf0e21) (w 0x30443c142d98db6 0x92c26142f78e22 0xc5660185e48497 0x1bac35387150001)))))) (q (q (q (q (q (w 0x9262f982488003 0x1bd43838aed0d05 0x202a1cac04506f3 0x84c11a835305a6) (w 0x1b94193808a8427 0x73410980ad0bca 0x35c10a80571cf6 0x1eba045c467072a)) (q (w 0x1bf2056c76f084e 0x182a0e6c6f30612 0x62c003842f08ca 0x15c0018215153e) (w 0x2945ad8d30864f 0x2a7c193824b05d2 0xc02b81cd042a 0x1584001880301ae))) (q (q (w 0x22e23385e90116 0x73606c80c10425 0x202c08d821d10b1 0x2f3c1398195039a) (w 0xe8c73d83470bca 0x119c04580d90742 0x9043b0411b80ae 0x9b40cb842f0242)) (q (w 0xea20e6c0d90b2a 0x2940608d310726 0x73463785e505d2 0xc056800301b2) (w 0x119c02b808b0236 0x179400e87bc8117 0x1c1407483a3068e 0x5402b8301042a)))) (q (q (q (w 0x1cea08dc13f08ce 0x46c10a8a530296 0x46c57481b8839b 0x11e2109c1cd17ae) (w 0x1794109801d01ce 0x73402080e90746 0x119c00a80570236 0x28454f40e9827e)) (q (w 0x46e06b80a199f2 0x22c0748003042a 0x2820e6c05708ce 0x1792050cbd700ae) (w 0x16640b28ce907be 0x1d840a083390d1a 0x4844198aa11b12 0x1792090c0a10082))) (q (q (w 0xbac637801d803a 0x7340508121032e 0x3a40018803015a 0x5402b808b027e) (w 0xc443b7408b88ce 0x2863c087b70f8a 0x1c14608824b0e41 0xc0417a87390f8a)) (q (w 0x22c62381b7039e 0x65473340e988ce 0xf1c0f58be30eca 0x1c144c2833507fa) (w 0x35c07482151012 0x6dc02b85e9015a 0x83c60882d4815b 0x4ec1a88e1d16de))))) (q (q (q (q (w 0x3a60c18007188e 0x365416a80fb05d9 0x65c70e8b6f1822 0x158462380e9008a) (w 0x60c05685870bd2 0x3a60458467036e 0x3a40cb814b16dd 0x22c0568587188e)) (q (w 0x1bd4716802c81d3 0x1ac0524121808a 0x8741398195040a 0x65c1758bf10bca) (w 0x161c0db8c470242 0x8545eb808b015a 0x72090c46701d2 0x4fc0cb82eb17e2))) (q (q (w 0x161c07482150242 0x22c62381b7015a 0x1e8200ec467002a 0x74334808b80ae) (w 0x74331866b0892 0xc242238670815b 0x15c2b5832481d3 0x7433d86790b0e)) (q (w 0x14ac00e82468243 0x199c09080030ce2 0x2b600e80ad1d06 0x119a064c0c90149) (w 0x85402b8bd701d2 0x199c00e8669015a 0x13403440ad803a 0x161c1fb8666809b)))) (q (q (q (w 0x7470686730cf2 0x15c356401d815a 0x17ec142801c815b 0x9ec00e828f0bd2) (w 0x20ec196850c81d3 0x4862ca86f50dee 0x4840a0c0450315 0x3a613d859501d2)) (q (w 0x1dd43b9800504e9 0x6946a984350d66 0xb41fe80af0096 0xd8405283ff0042) (w 0x10ba010c0d700ae 0x9ec00e802103b2 0x17a42fd402181d2 0x7413d803f0042))) (q (q (w 0x12e36d87108043 0x2be2f2819f1111 0x3a601083990039 0x48606b881104a9) (w 0x29c0b2c1950175 0xff41e381ea8307 0x178402b85e9033f 0x84074812101ae)) (q (w 0xfc15041a580ae 0x3a409081a5003a 0xd7c63c412180ae 0x6de5c081a58f3e) (w 0x15c0db881107f1 0x7401084670242 0x327426981c2836f 0x740db85e50a5e))))))) (q (q (q (q (q (q (w 0x17920dbc4670042 0x6dc1e68c6f0472 0x740748467034a 0x18d2074c1210042) (w 0xc7a0dbc4e91702 0x39941328129199e 0x11bc23f8331070a 0xabc35089af1202)) (q (w 0xbac00a803f0006 0x17940db85fa8253 0x119c0c5812918de 0x17a409080e9007e) (w 0xc32010c021003a 0x2042074c78d05a6 0x48601081b900ae 0x1045eb8595033d))) (q (q (w 0x15c2f487650656 0x84094c01d007e 0xc243b141218242 0x8402b811a833f) (w 0xa5400e40218242 0x3f406c8d068237 0x191410d855e81b3 0x1bd4717837b0bca)) (q (w 0x7402b86db0ec2 0x3f6010821517ae 0x1d92090ca370d05 0x17a415141b7852a) (w 0x7407e811f0373 0x8207ec4670042 0xa043c5411b8236 0x1c5c2908cee839b)))) (q (q (q (w 0x6dc00e41d9977e 0x8400e829b0042 0x1042ca805701b2 0x86010821501fa) (w 0x17ea06cc03f0371 0x84233811f0236 0x19aa010c01d0bd2 0xb5c01086690116)) (q (w 0x20f2045c021003a 0x9ac33085e504ee 0x38c0708007042e 0x7436d80cf17ae) (w 0x1634741867b0cca 0x15c33389830ce2 0x3f6010808b0cd2 0x110c034844f149d))) (q (q (w 0x374070812f1866 0x15c1e586db01fa 0x19ec33486590cda 0x38601086671d06) (w 0x143432f836f1419 0x19ec334801d0b2a 0x19d207ec0210cce 0x12642e884f119f6)) (q (w 0x15400f80050c4a 0x7402b80fd06ca 0x3a0c33d80150cb2 0x19cc1b385270966) (w 0x199c33180e10006 0x4a4010808b0cd2 0x16010866301c2 0x19c42c8852b03a1))))) (q (q (q (q (w 0x199c33d8669000a 0x8405640058042 0x364002821517ae 0x1b3a002c01d000a) (w 0x29412080fb0126 0x120a00ec1d7005a 0xa7c66084d30122 0x1f743b9401f800a)) (q (w 0x2064064870e8043 0x38c025405581c6 0x22e4ed8b7c80af 0x5fa049c2970009) (w 0x42405440ad8a66 0x36dc2938b848153 0xa0c14682788193 0xa7c1db40d9800a))) (q (q (w 0x1c4440c8c2881c3 0x46e628800481fb 0x142208fc9ad087d 0x3400b83190136) (w 0x100c24841298bd2 0x1f452e8044825f 0x14cc391417f8682 0x1bd20dbc7830e0e)) (q (w 0x6da0dcc6ff0622 0x2e320dbc7070182 0x66c33e8e4d06c6 0x1a542c683cb1102) (w 0x36610f80d883a3 0x377c4f8855902d9 0x1242109c005043e 0x124210bc42b069a)))) (q (q (q (w 0x1421585190ab2 0x16433b4241802a 0xd1c3df8005035a 0x1dc429785e507b2) (w 0x17940db846704f6 0x16613d87710a5e 0x19440dbc2830ec9 0x28742834247800a)) (q (w 0x22043458dff095a 0x2bc29781c309ae 0x9ec2f482470bca 0x119c00380590796) (w 0x6c0d68a5a848f 0x13c64e80310bca 0x119c13d8007048e 0xc666487048037))) (q (q (w 0xf2c2f0869511e6 0x38c1668652848f 0x91c109804511e6 0x119c34a831d0926) (w 0x6c02c83cb0bc2 0x92e13d852f0bca 0x11540aa81df0d05 0x125c311886b08a6)) (q (w 0xc41238e4d094a 0x38c30440318d2a 0x84c4c0863a83bf 0x77c56287090e1a) (w 0x8e4018804501c6 0x13ac25984670496 0x14bc2f2801b00b2 0x10ac00f403184f6)))))) (q (q (q (q (q (w 0x1429785e50062 0x3ba00fc27b08ce 0x70c26684d30bce 0x6c13d8467003e) (w 0x13c00e8060803f 0x1c040718c9d0bca 0x7c233827b068e 0x1c62a401b8036)) (q (w 0x7432d89b6803b 0x17941af856b099a 0x2fc470e8c791c36 0x119c00d82b1034a) (w 0xd2c002401b84f6 0x9ec00d86e7003b 0xc60228682803f 0x1661698d83116a))) (q (q (w 0x2d1c0af82970511 0x8e4553810700b2 0x197450b85e5003e 0x6c1e68c6f0dce) (w 0x9ec2338015000a 0x2f3c06087108037 0x179408d86f51976 0x6c6e587610a5e)) (q (w 0x84c32a401b84f6 0x1efc297814f0bca 0x1dc46f2873b0ebe 0xa340db401f868e) (w 0x3643254059800a 0x14ac06c8ddc80c3 0x27ec2f2814f00c2 0x9ec02c8c6f142e)))) (q (q (q (w 0x84c31d40ef8036 0x5442a3411b85be 0x143c2a74151802a 0x46c0a8821f0ca6) (w 0x1a5418e849300da 0x3bc020827b0bc2 0x5409f82170796 0x6c0a78467000a)) (q (w 0x21441de82de80db 0x194c28788fc82a3 0x5440a7811b0426 0x1400a813f042e) (w 0x3bc020827b003e 0x4a208dc4670036 0x1b411c811b0026 0x1a544e4406d81de))) (q (q (w 0x46e1e5827b0bc2 0x76c15a83c91719 0x15ac08d82390e12 0x10434a806d0e72) (w 0x85c13d801f01de 0x1400a801b027e 0x139a00fc4670bd2 0x90407385f9001e)) (q (w 0x8c4f787351ce2 0x4fc1a3801f0eaa 0x9ec00d80ef0082 0x1564097400f88ce) (w 0x85c26a876f07b6 0x327439f81c305de 0x119c00a80050a5e 0x104071813f04f6))))) (q (q (q (q (w 0x7ea00fc01b01de 0x31e470d835f0ad6 0x179400781a51c3a 0x9ec2f08467003e) (w 0x41c093400f8796 0x285c2f28239154e 0xf3463786e70cba 0x3bc020827b001e)) (q (w 0x84c2f2400f8036 0x1d84295852f0ef2 0x84473181791b96 0x119c00d800f0e86) (w 0x1a4456a400f84f6 0xa4c6ed82990016 0x5bc14c83728017 0x147c37e401b800a))) (q (q (w 0x353200fc98b0e02 0x1b60bf80239a32 0x1414c80cd177d 0x3c0028293001e) (w 0x3361418004801f 0x1bac341844d07dd 0x39e2ca8aa90dee 0x65a077c0fd0e25)) (q (w 0xa4c2fd40fd9c76 0x46e00780050bd2 0x3c0c680eb0865 0x91416e8b388253) (w 0x4be00785e90866 0x46a0a8c9770efd 0x57e002811b8532 0xbea0b7c5b1054d)))) (q (q (q (w 0xd443b2417f87e6 0x33400784670006 0xb40c181da819b 0x3c0a080e31012) (w 0x69602c818d88ce 0x1640a080e31a99 0x3c23381a50bca 0x964155823a834b)) (q (w 0x262c633807700f6 0x15a464d837714ba 0xa4426c81410b4e 0x117c027831d058e) (w 0xabc222803908ba 0x694215803f0922 0x20cc00a85e90006 0x14007818b02c6))) (q (q (w 0x27cc217403988ce 0x20cc4f981f880ef 0x179200ec039003a 0xbf46a540398406) (w 0x504071818d014a 0x76233800f003a 0x1ee01f82970bf5 0x3c002801d0bd2)) (q (w 0xc637401d82be 0xbac00d85e517e2 0x83a00dc467001e 0x1c1d2831d051a) (w 0x1e233800f000a 0x82416681e10dc5 0x34c102804f0d76 0x4a42fd803f0346))))))))) (q (q (q (q (q (q (q (q (w 0x294016806b01f6 0x17a4003814101c6 0x62c0b1801d002a 0x4a60078467000a) (w 0x165407181cb18e5 0x4a42f280070282 0x119c0c5801d037e 0x1c05a4129801e)) (q (w 0x119c094801d0316 0x8642fd4129801e 0x5400785e907d2 0x304623416388ce) (w 0x62c00381410252 0x30600e800f08ce 0x5040948c6d171d 0x3c233818b000e))) (q (q (w 0x46c06085e5003a 0x60c2f240c1800a 0xe0c2f0800317e2 0x62c003814101c6) (w 0x119c060801b003a 0x4bc0b1411b801e 0x1b9c2f281b30253 0x62c003811b18de)) (q (w 0x3c06082eb0036 0x50200dc01d08ce 0x119c419800f05ea 0x1f843df401d80b2) (w 0x1665bd87c50f62 0x23ba00ec01d08f5 0x158419980150a2a 0x119c214800f0bd2)))) (q (q (q (w 0x1f3c32940c1800a 0x1cc4f7814f0c96 0x160426740738036 0x46e233800f08ba) (w 0x46c24883e30375 0x17a403d801c8237 0x18200ec00f000a 0x17940668a17029e)) (q (w 0xbac00d852f0a56 0x1860078467003a 0xbac001849f06b9 0x179203dc467001e) (w 0x377403d8c6f01b2 0x74175801b00c2 0x2942030c467001e 0x27c25e81fd0172))) (q (q (w 0x1942a38b6d01ee 0x196248816d043e 0x10445b7855905e6 0x5400285e90006) (w 0xbac0c5801b027e 0x17942938467001e 0x15a46bb407b8a5e 0x151c1f484cd099e)) (q (w 0x192c04fc491043e 0x1b9c32e814f0182 0x14ac2f2807b142e 0x6c09f80150a5e) (w 0x1842eb82eb0bc2 0x7400781cf0bd2 0x1942f2407b88ce 0xc2088bf10ab2))))) (q (q (q (q (w 0x4fc00a80050bd2 0x119c00782eb0036 0x1794060809e80cb 0x37740328c6f0dce) (w 0x540e7807b0ee2 0x17840c5801b027e 0x175c233801d05d6 0x1862f4800f00c2)) (q (w 0x18401f82971cc9 0x760078005003a 0x5042ca81bf032d 0x3c0c5801d000e) (w 0x4144a6406188ce 0x1ce030807280cb 0x2fec585807f02a1 0x124c0b180730bf6))) (q (q (w 0x17a42b080070366 0x3c233818b025e 0x46a039c061003a 0x5409780730c6a) (w 0x119c0c5801b027e 0x1ce030801d001e 0x100446584390155 0x165473184f90672)) (q (w 0x74003814101c6 0x6c233800f0316 0xee42fd407b80fa 0x3c00285e90626) (w 0x27e00d813f08ce 0x27c0548ae103d5 0x4fc00a80c10922 0x17a423385610036)))) (q (q (q (w 0x13f40c3409f801e 0x1ebc3ca87310f56 0x232c07d80590fae 0x16540bb80610bd2) (w 0x38c03985e500fa 0x62c00e80070282 0x2a8202cc467001e 0xd1424980590fae)) (q (w 0x111422f85590a36 0x50409f80150922 0x17a42b0801b000e 0x1cc2f2807b013e) (w 0x119c0c5801d00c2 0x1941f34059801e 0xcdc19d87950ef2 0x38c46589850612))) (q (q (w 0x164201833306e2 0x5dc2f48561000a 0x504071807d0b2a 0x3c0c5801d000e) (w 0x18403985e508ce 0x3c219811a80b3 0x6c09f8467002a 0x13c04f8ddc80cb)) (q (w 0x184032863500b2 0x3c233818b0036 0x24c2fd404f803a 0x3c2f4804f007e) (w 0x87c30d809c809f 0x1400182f306a2 0xbac00d813f002a 0x17942938467001e)))))) (q (q (q (q (q (w 0x158403281290a5e 0x3c17580070bd2 0x1e29785e508ce 0xfe01f80931cc9) (w 0x37fa003c00f000e 0x1794075821f007a 0x540028bf106a2 0x3c175801b027e)) (q (w 0xc04f400588ce 0x3c1758065000a 0x1c6ee803f08ce 0x6c00e804f0706) (w 0x57c00784670316 0x6b433b8524800b 0xda41c58440800f 0x560c78234801f))) (q (q (w 0x28340358a6f0dc5 0x38c43908875035a 0x6e2c185cd0f02 0x4e4067806b000d) (w 0x1c1a01ec02d003b 0x3c279844b0356 0x65a01fc139005a 0x212200dc6950036)) (q (w 0x1ac537404f820e 0x6b409b863b0272 0x15e202cc7131a4a 0x2f3468d4061800a) (w 0x8f4313406590c2 0x1ac0388a6f0c9a 0x1940d680610272 0x6e00d804f00b2)))) (q (q (q (w 0x179403e804f0271 0x38c200dc42f0036 0x6c027c27d0276 0x1ca441287828037) (w 0x6e00d87730e22 0x160c1e28c110f89 0x1c1409387c480b3 0x16401540658e72)) (q (w 0x100c6194059824a 0x12342478073888a 0x16409f82ad0782 0x55a03dc0050036) (w 0x24e0f481331822 0x1141b3835b0565 0xc0498d1b1b52 0x1ffc2ca884910ea))) (q (q (w 0x65c00d807b0006 0x6c03d80030ffe 0x156409d875a8127 0xf04246848f140e) (w 0x24c09f82ad018a 0x6c03d80030ffe 0x1a5408c407b800a 0x52c30e86688127)) (q (w 0x1439487430422 0xc3c03d8d42813b 0x1e0404980030ffe 0x6e00d807b0e52) (w 0x17743c884f30711 0x744a480ee80f7 0x14bc2f280ef020e 0x33c408280da803b))))) (q (q (q (q (w 0x1c8c2b5844b0712 0x1c5435387210dd6 0x24e2f085dd0e26 0x112c38382330361) (w 0x41c2f085dd0712 0x1e4c09386f6813f 0xe2204fc107013e 0x64c39540a98896)) (q (w 0x24c083807b013e 0x7600d85dd003a 0x6b4146819d0401 0xe44058407b843e) (w 0x1ec02080e30886 0x34b46fb83cb020e 0x17942ee801d055a 0x76002801b0a5e))) (q (q (w 0x1a1203dcbd50461 0x1c8c03d861d1492 0x140d6888d0e42 0x6b4160820080f7) (w 0x24c10f8dd68127 0x8842f5807b1822 0x7400d852f0bca 0x11e4330407b800a)) (q (w 0x24e002870d0c3a 0x24c3428d871765 0x1c8437587230ad6 0x7400d85dd0e12) (w 0x41c032409380f6 0x11411989a880cb 0x1a1a04fc5e1002a 0x69c6c186630c3a)))) (q (q (q (w 0x27c39286ed0e76 0x178403d809300ca 0x196002801d0036 0x10642228ca10e19) (w 0xab41e0821f091a 0x179400e8065027e 0x76002801b0a5e 0x18416a8c111c39)) (q (w 0x15438940658266 0x14bc00e80650dd6 0x2a438340558036 0x41c29985dd0dee) (w 0x14bc00e806500aa 0xc21140558036 0x7400d852700aa 0x1a4405b8e4a80ab))) (q (q (w 0x10c19f83d314e2 0xca41a784d50c52 0x13842fd40438516 0xa1c021855509ae) (w 0x4fc6968db70516 0x1d444a582c68087 0xc19183c11636 0x4fc15680c50086)) (q (w 0x1794293801d00aa 0x6e002801b0a5e 0xbdc00ec09d1b71 0x1dc200dc01b0e52) (w 0x1c9c38780439822 0xcb437b40558036 0x2e1430e82ee80cb 0x1ee0028cf90e7e))))))) (q (q (q (q (q (q (w 0xf200dc01b00aa 0x15608381e3020e 0x24e693803d0bc9 0x1c3c04ec03b0e39) (w 0x1dc2054c5cd013f 0xc3a05bc6f3024e 0x5e40cb40b98a42 0x1c842c1809c8183)) (q (w 0x27634a801b0e1e 0x27604e80550085 0x41c38081270f7d 0x6c34a809d0152) (w 0x1a5404e85cd0076 0x2740548107016e 0x1e0204ec6950036 0x6c04e81790232))) (q (q (w 0x30443df409d8d2a 0x2de670830c8153 0x1404e801b0011 0x36e429082fe819b) (w 0x366066809d170a 0x5540f8833b00d1 0x66c0ac84970c46 0x15ac1888047011e)) (q (w 0x1a9c38787210e46 0x153a023c3cb0e2a 0x179404584930bce 0xf2c17f85230a42) (w 0x3342bb86950036 0x398c258866880d3 0x1a43a182110117 0x1406c809d0296)))) (q (q (q (w 0x14842f388fc80d3 0x11e2bb8047032e 0x104023817903c9 0x6c25980cd00d2) (w 0x102023c09d0d2a 0x12c433040698a26 0xec393408f8c76 0x11c1e287350d2a)) (q (w 0x6c0e340478036 0x33600385e4813b 0x1e441d5817f1291 0x350c42485870ede) (w 0x216c0ee836881b3 0x1c4c1d585210126 0x24e02a87150d4e 0x34c46b3803d03cd))) (q (q (w 0x1ffa01ec0d90126 0x36401e80c100c2 0x24e07180f8807b 0x11c39086eb0076) (w 0xf406c852104de 0xec400d8047013a 0x6c023809d007a 0x1bd4049830e81b7)) (q (w 0xf406d81790f02 0x274023801b01b2 0x24e02a8848807b 0xc3406cc2d30ee1) (w 0x27404980db8e1e 0x24c00184248127 0x11c01e801b05d6 0x24c6a181968127))))) (q (q (q (q (w 0xc3ff801b05d6 0x1ffc09a8047007a 0x11c01e82eb0006 0x11c030403d8036) (w 0x276054871c8127 0x1cac04c81c107dd 0x29f439d40998e5a 0x126404c80030e66)) (q (w 0x374165823f0c46 0x28344a4807900ea 0x1aac02384b30266 0xf439a87090e52) (w 0x1ca438484b50036 0x23c6fb403d807a 0x53c02380c50e1a 0x1d6002803d0296))) (q (q (w 0x35ec3ad84b10601 0x54c06285871082 0x2203cc005029e 0x31c0ad4009800a) (w 0x29ac43d801100ba 0x74c0d6806b040a 0x101450184450bca 0x20346db8dcf06ce)) (q (w 0x16f40838b851a5a 0xbcc2588672811f 0x140d6888d0296 0x31e12f81c48133) (w 0x18c71182650245 0x21ec003801100ba 0x1e0d6820514d6 0x614067824d04fd)))) (q (q (q (w 0x301c03f80810162 0x264063800700d6 0x54c047813f035a 0x18403c8c790012) (w 0x11c0628075020e 0x3592003c01b007a 0x834471840501b2 0x18400480070bca)) (q (w 0x6c03a85bd020e 0x36e2003c03d008e 0x31400387430116 0x1401e814b008e) (w 0x9f401d878c800f 0x11c00d8003170a 0x1092004c03d1012 0x2400d8c791012))) (q (q (w 0x1e01e8153000e 0x24c399851d0275 0x1c5a287390e6a 0xb3432a40078036) (w 0x142f540098ee2 0x6e3e685e48023 0x1a5401dc0070839 0xfe083803e807b)) (q (w 0x1974169836d168d 0xf42e58113154e 0x1874338403d800e 0xd4a023c0050d26) (w 0x54002875f0c3a 0x1d340234015807a 0x11e0028a26807b 0x1c00a8e410075)))))) (q (q (q (q (q (w 0x16ac01d40158d2a 0x304400a403b802a 0x1c553405d8e42 0x14ac39f403b8076) (w 0x3c408a861d007a 0x30fc01d4063800a 0x285a00ac01500ba 0x5600a8059000e)) (q (w 0x1c23d403b80c2 0x141400a857880b3 0x1760028059000e 0x5402c80610b8d) (w 0x5602e8c11000e 0x3e393800f1419 0x2d1401d8ba1032d 0x5600380150b0a))) (q (q (w 0x27ec03d852b0079 0x5201dc14b028a 0x54c00385cb009e 0x10e4200404f802a) (w 0x114202ec3390156 0x13c419803b000e 0x16200ac015000e 0x560038015142e)) (q (w 0x1dc432a8d53026d 0x20cc205403b8f26 0x116c49c868e809f 0x18cc4ea869080b3) (w 0x1d626980870516 0xd5a03cc46d055d 0x17aa03fc9450412 0xa7c38b40818576)))) (q (q (q (w 0xec03f8087852e 0x2045cd403b802a 0x13c01d84d313ae 0x25ac3f28005002a) (w 0x13c03a803b073a 0x16545a7403b802a 0x65c09580fb0272 0x99c4aa89fd00b2)) (q (w 0x100c2f2828504ca 0x72403c821f0e2e 0x1d42698833128a 0x16601d8015009e) (w 0x1c5c0738265012d 0x20cc11281970656 0xfec1f083e5159e 0x1d401d80590bea))) (q (q (w 0xee00a8901009e 0x18e43798cd302f5 0x1d61d5809c80b3 0x1d403cc0db0ed5) (w 0x1c4c074879280eb 0x1c440b5872280ff 0x2a402a80b68103 0x1fc03a80790102)) (q (w 0x1e655480b880ab 0x2e202ac03b00a9 0x1dc40b588331076 0x1d603a816b0f7e) (w 0x1d43b080790ef9 0x32c402a803b1066 0x65a01dc07700aa 0xfc405240558b26))))) (q (q (q (q (w 0x1e610a81a880eb 0x179421082f10c75 0x34c46a68169059a 0xc071802d1c9a) (w 0x1c1a040c07900ff 0x1bfc045c683146e 0x23e37a86f3008a 0x85403c80030102)) (q (w 0x18ec38680de80f3 0x34c40b482cd179e 0x1e4071898b0da6 0x15344dc4079800a) (w 0x20637a870708e6 0x1bac0cb811d0d06 0x1e603c8833042a 0x404345407f80fe))) (q (q (w 0x1fc04740938ed2 0x1e610a80790006 0x179203fc83305e9 0xa7401f408f82c2) (w 0x1bcc375805b0cbe 0x1fc69786f70dea 0x225201fc079042a 0x584453405b8502)) (q (w 0x25e3c38b3080f3 0xc1204cc3210e1d 0x2ae2348215107e 0xe1c39140b78a26) (w 0x1c4440c871d0173 0x11a401f80b70e42 0x41c1248668816f 0x2b2063c0e31a66)))) (q (q (q (w 0x2dc01f80ab0af2 0x15e46b140ab800a 0x1401f80b70156 0x334c1e5811e8157) (w 0xb62056c2150dea 0x8544a38d33081a 0xfc2ee80ad01c6 0x2dc40c804a816f)) (q (w 0xfc2ee80ad01c6 0x126c3c1404b88d2 0xa02056c7810cd2 0x12c01f85290af2) (w 0x19438340b7800a 0x19623482150dea 0x262c06384bd16d9 0x15e410e8787075e))) (q (q (w 0x14055804b016e 0x4330406580ca 0x18438d85290f0e 0x85403287210e22) (w 0x602580ab007e 0x31e2011c52f0045 0x360c383404b8af2 0x14cc0bc40658d06)) (q (w 0x26401f821510ca 0x1e1c33540ab807e 0x1bdc29781a70bca 0xfc2f082150ec6) (w 0x19205bc0ab0002 0x85438286f5023a 0x34c2df4065816e 0x2940b4806b120e)))))))) (q (q (q (q (q (q (w 0x179410e89471c9a 0x38c2998d4d0e86 0x19603280b70156 0x1bac23c87870cc1) (w 0x1794391856b042a 0x194390870f0a5e 0x1e2032c03f0156 0x26da03cc0050af2)) (q (w 0xc6e582d50a66 0x854000806500f2 0x8540114001807e 0x8c48685e48047) (w 0x6000803f0156 0xfe10a802386d6 0x2032c5950055 0xfa03cc21503ee))) (q (q (w 0x7bc1d640ab9066 0x45c4bf80e30162 0x402080ab0a46 0x102055c5e5042a) (w 0x1a2032c21500ca 0x2e43894069842a 0x1c8438888190e3a 0x1e6000807900d2)) (q (w 0xa546f1830304f1 0x403c829d0536 0x317c02040798156 0x24c423586da8157) (w 0x2ac1cb848a8163 0x19410a813f02f2 0x196002800100f2 0x1e614c82931565)))) (q (q (q (w 0x9ea055c1490cc2 0x2032c0650132 0xa7440c406980d2 0x85402b8040816f) (w 0x1a43898229016e 0xcec0e840578002 0x122c38785590e46 0x10042018349105e)) (q (w 0x165409f84b30db6 0x1c3410a804101c6 0x15c38883cb0e2a 0x14000806900ca) (w 0x10641e0863a80af 0x1962f2821d0156 0x16a034c3550f15 0xfe01f805b8b76))) (q (q (w 0x17942ca801900d1 0x854000804100b6 0x2ae0b282048033 0x15e401f40b780d6) (w 0x15c025800500ae 0x15c2bc403f800a 0xfd200cc0050032 0xfc00c821d0af2)) (q (w 0x1402b8001027e 0x1c4c03c82288033 0x36c200cc0190002 0x8a01fce4d1c72) (w 0xc63c82150ffe 0x1d82011c01900ae 0x393464d8e390126 0x38c037861d088a))))) (q (q (q (q (w 0x85466f80410bca 0x1400080190046 0x2cec57b8d888097 0x38c2ac8431008e) (w 0x2c6c002813f0766 0x179466f804b007e 0x8c000804101c6 0xfd201fc019042a)) (q (w 0x409f803f043a 0x1402b85790046 0x252c58d82c6807f 0x2d7c726839d0646) (w 0x1c443868d1d1c72 0x194002871b0e1e 0xfc38680230006 0x10407180570032))) (q (q (w 0x1410a8001027e 0x66685802a8003 0x2004011c2150169 0x1a6201fc05b0002) (w 0x85400c404b853a 0x1401f85790002 0x4083819100af 0x16c10a801e80b7)) (q (w 0x8a00fc00100ae 0x1fb401140578002 0x41c05885788047 0x401f80570322) (w 0x85400f804101c6 0x32d40008023000a 0x8543c38c7c803f 0x87405b80a48047)))) (q (q (q (w 0x7c08380230b2a 0x85466940239316 0x8543c38bd6807f 0x7c011803f005a) (w 0x17942ca871e8047 0x1bd45a78a0c80b7 0x73401185e500b6 0x24340564023842a)) (q (w 0x15e400f81070f0e 0x16e4c580050046 0x29e45eb403f807e 0xfc02d802d042a) (w 0x16e29687e6807f 0x38c2f288a51a61 0xb6071802d007e 0x179437e852d0031))) (q (q (w 0x401f802d0af2 0x660028023042a 0x85473a40238042 0x199a00cc0230032) (w 0x2e1c14c8b310612 0x874025890704f2 0x85402080e3027e 0x179402d80568047)) (q (w 0x7c00c814d0046 0x2f0405d402d8002 0x3214465807d042a 0xfe10a804101c6) (w 0x53401185e5005a 0x8e00c801f0002 0x25c0cf40218042 0x104071821d0abe)))))) (q (q (q (q (q (w 0x1792016c789042a 0x8c010802d007e 0x13dc00f80010032 0x402a4019800a) (w 0x45538019042a 0x6600284f70032 0xf4410a80e30dd5 0x438c870f0e22)) (q (w 0x1c1a010c513003f 0x8437e86f302de 0x410a8d0b003e 0x864a48dcc803f) (w 0x7d200fc01f00c1 0x7c2124023800a 0x44008215190a 0x994152402d803e))) (q (q (w 0x89c023830b036a 0xecc30e82150782 0x320a01fc00502d2 0x12e6c980a505e2) (w 0x4c43f3805d1a61 0x179410e80aa80ab 0x232c03580579532 0xfc0258d8900aa)) (q (w 0x11430e859501c6 0x6410a801f0002 0x6200fc005005a 0xd0a01fc02d0046) (w 0xfc00f8e4d042a 0x1ac0118056807f 0x10464280e31196 0x6410a8001007e)))) (q (q (q (w 0x600f8e4d005a 0x4fc0b8898b00b1 0x85400f8e4d0002 0x41c3a140018032) (w 0x190410d82028033 0x26c71c80710bca 0x1ac009800d002e 0x6407188cb0e7e)) (q (w 0x854000870d0de2 0xa6c14a87168003 0x7e43281968033 0xb6383816b0de9) (w 0x122201fc005091d 0x14246404b800a 0x15e00287c080ab 0x23d202cc005105d))) (q (q (w 0x1430e405b800a 0x1960028d2880bb 0x1d5a037c00501bd 0x1420c4071800a) (w 0x24e00283b280f3 0xab204bc0050645 0x86c2f24005800a 0x2ae0c28d468137)) (q (w 0x1792056c1d70bc9 0x8042f240b1835e 0x2de10285e4816b 0x179205cc2190bc9) (w 0x81c2f240c7843a 0x34e0ea85e4819f 0x179206cc1ad0bc9 0x2bbc2f240db94a2))))) (q (q (q (w 0x37e43d85e481bb 0x1792073c8270bc9 0x7a45e440e985c6 0x3be1ac85e481d7) (w 0x179207bc5970bc9 0x20f42f240f98c92 0x41e0f48b028203 0x179208ac4c70bc9)) (q (w 0x2be42f241178342 0x17e02f85e48233 0x179208dcdd50bc9 0x9c2f240918122) (w 0x29e05385e4804f 0x52057c1e9015d 0x45a2411d8002 0x3f600080fc823f))) (q (q (w 0x28a091c16700dd 0x2a9c01d40a38b2a 0x3a092c0010e12 0x1ca40ed873b0896) (w 0x1972007c0010e56 0x3c0128dcd1382 0x3d441981250466 0x199a007c0610002)) (q (w 0xf4295868b00ba 0x37344dc8689007b 0x19746d285b700c6 0x28c03f8aa70466) (w 0x1c007c061001e 0x78002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,129208120254578),(2,132504037228577),(3,136355213951031),(4,79173158961174),(5,15503728793),(7,129208052826167),(8,250),(10,16644571322),(12,136905372786881),(13,1040455772025577518),(14,132504036786209),(15,1080963974315294774),(16,1035888941150240790),(17,8892344060109743456401),(18,549502383840256055),(19,1085496166010060846),(20,126452025417838),(21,64878904459323),(22,819708463864528928),(24,123707272380444),(26,15435980910),(28,96768432914478),(29,8265006138412298149920),(30,72846267147471890405359640),(31,123709555343520),(32,12214255649),(33,42885316042784),(34,123707273224246),(35,1085491220019650705),(36,72846045642420125663625249),(37,123709823844560),(38,2474753587895317953382618467942432),(39,12483190894),(40,66497856892332171687223435),(41,66498447197151379519078544),(42,123709823778976),(43,1532018),(44,1085491219751575712),(45,1925307),(46,1085491218274820249),(47,1116995521522630702),(48,1925234),(50,8892344067806391935129),(52,128657893703713),(54,1013412182953943072),(55,9187491965286881665169),(56,9187564039927376658592),(57,995414822378758177),(58,508960089508675598),(59,126456320344096),(60,8892344067806392090784),(61,132504036687905),(63,12483149879),(64,6715150834411812339741),(66,123158188228641),(67,136905372786841),(68,107215269855265),(69,6715317463202126225462),(70,8188125263),(71,1053965471059804206),(72,9187564043225642967086),(73,9187564039925631549597),(74,33247858381870653994434574),(75,1085491219013042333),(76,131953878491194),(77,106114751537198),(78,1080966172667027488),(79,1080966173338550330),(80,136355146301555),(82,2147663886),(83,747633275358674966),(84,1080925487582634016),(85,74962256293700565766062214),(86,129205167022126),(87,864793390485987360),(88,127004801294382),(89,1058472918306521134),(90,96768433111086),(91,96768164479022),(92,132503030800430),(93,64874877337622),(94,869297544232173725),(95,68727396524142),(96,131949583581274),(97,16846266539),(98,105563586183201),(99,132504104607790),(100,1053965470992818209),(101,66498779238556251163148428),(102,1040432129304018990),(103,93469629595694),(104,16846184635),(105,102815813951534),(106,6862846396840845164654),(108,127005875298350),(109,7158129427602614665262),(110,1058470169796493358),(111,1040432130646196270),(112,136901681160250),(114,67078128787503),(115,1044962122311065646),(116,124807120502830),(117,75264524655623515695136815),(118,12081062056),(119,1121523315976249390),(121,2231312671915702632257777576329230),(123,1058448728715903022),(124,8892389096106017382446),(126,8855473085557649621056),(128,1040432131183132718),(131,75868655510506361046089775),(134,1035908187906162807),(135,105563317993505),(136,837753097937174575),(137,126451287072861),(138,1085494515199189038),(139,7121294495597072752686),(140,1040455770548789294),(141,7158178967747667476526),(142,2031802),(143,12483256384),(144,55011880739625408230187062),(145,1121520015293784209),(150,1085497268072366281),(153,127005874454574),(156,2147696654),(158,8892393607397393309728),(163,1008905283853058081),(174,1117015861011308648),(187,531454995753885718),(190,53331817324569),(192,16107143279),(196,873791246241448070),(199,105565599793213),(203,8188248174),(204,35737282281489),(220,8633895950355446489142),(236,1121523312889233519),(246,3288653839),(249,819690870269198368),(255,792727004046802990),(261,1008892084948172832),(264,105563585986593),(266,1581239),(277,131949583581231),(278,1117024659453141020),(283,123155772538913),(295,247613398214215838445227622410),(296,50029926785038),(297,1035951072483262497),(299,123157450194977),(301,1117024656701653102),(305,8633913987295756763182),(312,7718420587),(317,942190),(344,15705333875),(348,138003944464498),(351,66524816048160),(360,1121528813870399603),(362,128655343607866),(370,126452025442351),(371,5050916748228279694518374927654944),(383,7718420571),(387,64878904205359),(390,62126769537056),(392,563013182521303119),(394,9150666051479267237934),(397,132503030603822),(407,1085491219483205826),(414,8560329705973458714759),(422,9187564043225978830963),(444,100066028052534),(446,102265050628110),(447,1116992771334234222),(454,1121523314097201198),(455,123708011454487),(477,292766965087731744),(479,5608458752491461664792),(487,1121523865061326963),(507,67078129016911),(517,8188223598),(534,1121523865396904051),(535,12483215470),(541,12483149927),(555,50029926785046),(567,9187564043226247241842),(570,75264524660127665011499202),(576,131956831895584),(595,15704440942),(643,12080996520),(649,7718002743),(651,7084252352374509142076),(667,37783101264017565820608544),(684,1013431425616593053),(699,16643973235),(716,1085473625619013777),(729,15704481907),(731,126454038650904),(738,136347428741198),(740,12483256435),(741,126458870489184),(742,136351656632435),(746,9187577559523358728417),(762,1085484072456175761),(784,549504033309073455),(814,15436054639),(840,12080971943),(842,1007731),(852,837749804301860922),(855,1053922586415644778),(875,1117024664487215270),(877,63228026224662),(883,15705358447),(907,1121528813870022824),(932,7919788133),(1020,136904701403248),(1030,123158188392481),(1035,1080966173405634672),(1049,1523835),(1051,707150362641645626),(1063,131954281144384),(1064,1116998271174115361),(1076,105563586494497),(1083,864774695634198560),(1090,43433863675929),(1091,1053928081825734717),(1102,123155772473377),(1120,15906717900),(1123,58033051536480717282738208),(1125,30238314774542),(1129,1126029114626760843),(1136,4501523526772257841178),(1152,136905372786883),(1155,106115020226720),(1195,4612235520809952845850),(1201,85772108693537),(1203,837755302799065120),(1221,3691249690),(1236,7919296562),(1239,9187564044875917402320),(1242,7084252321034669391886),(1248,4612235507614068727858),(1273,126456320417824),(1275,127558852821192),(1286,50031738748942),(1291,126456723005504),(1307,563008783400951837),(1309,1126002723327918234),(1319,2028466290842674116884622544617478),(1326,3691249678),(1339,4612167953620597448730),(1356,9664061455),(1358,508942496047685664),(1363,126456320352314),(1365,105557411618831),(1379,105565197238336),(1384,132506856521904),(1386,127008760971398),(1398,68727195000861),(1422,1121528814205984944),(1430,1116992773347287094),(1444,1080963972637270070),(1447,100059182391311),(1454,544971292731113504),(1458,62126769430560),(1463,128655746261056),(1467,123158188490785),(1474,123158187851809),(1495,16711966903),(1506,10469466139),(1515,12215058455),(1521,450598),(1524,128657893744736),(1528,15704383535),(1539,127008760971407),(1544,68723839295520),(1571,1917051),(1575,6973711533059362496566),(1586,85767141990461),(1591,15435948079),(1596,16108044399),(1614,16107036719),(1615,78619443724310),(1616,63228093358139),(1620,1008927826593251472),(1627,864726316786909198),(1628,864793387331870752),(1629,12214550551),(1649,119304729878550),(1669,126456051982451),(1678,102258474082319),(1683,43433863675930),(1686,123158188458017),(1692,725148263845945392),(1711,105563586428961),(1717,1085496168560328873),(1718,1085496168560468137),(1732,83572548124705),(1743,32437740740622),(1753,9866182799),(1755,1053965470992777249),(1765,15704383578),(1766,15435948122),(1778,105563586265121),(1787,1008911882129981473),(1791,842259452384034894),(1796,1117015860943790113),(1802,10201284631),(1806,15704490095),(1809,10201784459),(1833,864776895597092923),(1844,1080969473349779503),(1852,1049441529796804758),(1854,1116976278525190177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x37dc000803b0e11 0x38433040638002 0x1c4c38883cb02fa 0x163c06040a3800e) (w 0x28e28980a28183 0x18a070c44b05cd 0x65a031c70f0a5e 0x163c4198001109e)) (q (w 0x163c419809e81eb 0x944e08180813f 0x20cc04f82330182 0x36cc354402581ea) (w 0x13ec0ff803300a2 0x3bc0de838d02e6 0x24458e8717010e 0x20cc38780e50002))) (q (q (w 0x1446d98188813f 0x5cc27d81ff0066 0x21c07781bd071a 0x2440158b1d03b2) (w 0xf0400082e1013e 0x9a41e783eb0096 0x11d421680710baa 0x9426989010146)) (q (w 0xae00780070b1e 0x20cc01580af032d 0x1c2015c0010b1e 0x24042698475085a) (w 0x28c015813f004a 0x1e030800f000e 0x1fa007c0011971 0x1e2012c00718f2)))) (q (q (q (w 0x1fa015c3c10636 0x357a019c0070dce 0x3846e5404b80ba 0x38745b78be905aa) (w 0xcc01280070002 0x4064811d00fe 0xb42028c07f000e 0x34e402a40798562)) (q (w 0x2b441978209135e 0x2dbc16a807908de 0x1fe426980511c3a 0x14c4019807f023a) (w 0x1e0008007004a 0x1c1c37a844b0a6d 0x1bb437587010dee 0x388a012c0070002))) (q (q (w 0x33413180338522 0x283470a405181b2 0x367c32b407f814a 0x1cc42c580fc810f) (w 0xa4469640918002 0x2cc048409f8002 0xea012c0250b92 0x28e01280918002)) (q (w 0x28c0c08c110131 0x1c9a012c061004a 0x1cac0008aab00ea 0xec01280010e6a) (w 0x960128c9d0002 0x1c9c39588c70e75 0x31e4000803b0e6a 0x394c1dd4025804a))))) (q (q (q (q (w 0x301a01dc0010e1e 0x36406681010572 0x1c2455589b48147 0x1c00f40b38002) (w 0x4091818e803f 0x148402140c1804a 0x7c099842f0132 0x4cc04e84811066)) (q (w 0x7e4198481003e 0x7c310811f0456 0x120400180248087 0x10c2e48c470133) (w 0x311c40b80988087 0x7e00f80430456 0x7a021c1231cd1 0x11434186eb0102))) (q (q (w 0x22a040c007004a 0xc37f86f5008a 0x9400386f30102 0x30418640038902) (w 0x47400184810266 0x7e2c6801e808b 0x14401780330105 0x7c03080450146)) (q (w 0x47424080030022 0x7e09180b28007 0x349a017cd1d06f9 0x83401d802f178a) (w 0x4740018123003e 0x1f4043401f804a 0x1fc088402f910a 0x1b400782911532)))) (q (q (q (w 0xc00f8025023a 0x405487348007 0x1d7a001c0030e3a 0x1d5400d8a9d05a6) (w 0xc5c37887250e1a 0x42408003063a 0xa444344003800e 0xa44087400f80de)) (q (w 0xc020811d0002 0x27c020401f800e 0x4740038003004b 0x4fc000801f001e) (w 0x1c0018041023a 0x2241488014801f 0x1c00180410002 0xac0874003801e))) (q (q (w 0x4fc00180011a5a 0x285c21d8730801f 0x44c650401f8002 0x2a9c2e580611b9a) (w 0x7e00f80910dce 0x18432e8aed1b99 0x7c03b86e7007a 0x8200fc0f10006)) (q (w 0x10bc55385b701ae 0x21da00fc9f3003e 0x48c1df40218002 0x1f40178885012a) (w 0x6640918642805f 0x84088802f12ce 0x2ebc0734021823a 0x134c00386eb005f)))))) (q (q (q (q (q (w 0x4cc37640338006 0x7ca01dc0070002 0x1c019803b005e 0x32da017c00309a6) (w 0x18c0008aab0002 0xce08e801f005e 0xbc01980af0121 0xce00f811d0002)) (q (w 0x8201dc06d005d 0xbc01d8291015e 0xcc00f811d0002 0x1c1488040803f) (w 0x3e00f811d001e 0x3e0078c6f009d 0x4740038025003d 0x1c423a834c8043))) (q (q (w 0x4fc16882b10042 0x3c08e84d3003e 0x234129400f8006 0xa1414687168043) (w 0x24c5c28d2d0042 0x4fc020800f018a 0x408e8833003e 0x352003c003000e)) (q (w 0x5c006852b021a 0x1c3a6873f0026 0x344808014801b 0x60008003000e) (w 0x90c00040038552 0x3616e8000800f 0x2007c5c30001 0x42c0004013815a)))) (q (q (q (w 0x5e1618000802b 0x200fc2db0001 0xb2400040218212 0xbe1628000804b) (w 0x2019c2bd0001 0xadc000403b81a6 0xe0018836807b 0x2022c0570001)) (q (w 0x374000404f80b6 0x15e074800080a3 0x202dcdff0001 0x3e4000406181ee) (w 0x1b6627800080c7 0x2037c1070001 0x45c00040718b32 0x1fe73c800080ef))) (q (q (w 0x2040ca3b0001 0x46c000405f80be 0x21e05e80008107 0xb2000c0d10001) (w 0x234c028402d9692 0x10340264051801e 0x32ec07f8030809b 0x226052813914ba)) (q (w 0x43a00bc0170021 0xae09f802b0096 0x1cea01cc09b0071 0x1c9c394868714ee) (w 0xa4022404b8e66 0xa602786e7188e 0x22e63c85cd094d 0x1ca2046c00d0d21))))) (q (q (q (q (w 0x13c045409181fe 0x82c047408b808a 0x23e1ce83c100e2 0xf0c65483810255) (w 0x2ec596409382ea 0xfb41e3838f07fa 0x24c1978485090e 0x23c6d980b7032a)) (q (w 0x30c2a281190106 0x9426a826904ce 0x1dc568829304ba 0x35b401380c70a0e) (w 0xac42e6808b0052 0x2e46b5408f8026 0x25615f85168127 0x26638381b90de5))) (q (q (w 0xb3c00680950141 0x24c283808f004a 0x96014808b0026 0x12e34380910095) (w 0x1c1c37981210de9 0x1343c940918dfe 0x16cc36387a50f06 0x1ca41888726809b)) (q (w 0x19c06540958e66 0x25409e83b5065e 0x15645eb80470012 0x11e0ae800980ba) (w 0x2d745f181ed0111 0x11c025809102ba 0x4b44fb84cd0142 0x141c01280c30066)))) (q (q (q (w 0xec04580290126 0x9604780130562 0x29a019c4d50679 0x13404a809901c6) (w 0x4ac1c288c0808f 0xec02385590012 0xcc130803d011e 0x1c04180a10162)) (q (w 0x22c15880930a0e 0x1e00980250052 0xafc44383f718c9 0x23c05080070096) (w 0x1e00985b30b9a 0x1ec04283110039 0x4fc013802b00d2 0x22c00980070013))) (q (q (w 0x18404080ec800f 0xa40458115001e 0x1dc013400f800e 0x33c64f8ac6804b) (w 0x1b4046800d01c6 0x1a1c22b8728801b 0x2841bc80e3057e 0xbc1678025001a)) (q (w 0x1c014808b022a 0x25439d4007801e 0x8bc4d48098801b 0x2400785cd000e) (w 0x1e022808b001e 0x262c04c4009802e 0x8400a80aa801f 0x3ec00740178052))))))) (q (q (q (q (q (w 0x142007c04f000e 0x96004800700ae 0x5e0148315002d 0x232c322806b0071) (w 0x3ec071814305fe 0x2400b822d0082 0x940078c790562 0x23843574017800e)) (q (w 0x8400a800300b6 0x842001c5b301f6 0xc1168de512ae 0x5c18a85b301f6) (w 0x1c01480250562 0xac4064003801e 0x5e0318026802b 0x2ddc18d802101b5))) (q (q (w 0xc00b802b002a 0x24003800f027e 0x36436b4003808a 0x1c0008010800f) (w 0x2b52000c0290006 0x131400d807f006e 0xc06c80130562 0x14ec09e40078052)) (q (w 0x5402b84c50a7e 0x37c05a805f0636 0x3640998215000e 0x11401480030002) (w 0x31e42d9840a8003 0x1e2001c045009e 0xc0228007809e 0xb94000c0290002)))) (q (q (q (w 0x2ea001c6951a16 0x262c7837f03de 0x42c786950455 0x16cc00480a4801f) (w 0xac4071800f01d6 0x260008003009e 0x1bd437b82510061 0x1734072400f805a)) (q (w 0x16ac37982b101d6 0x2d3c027800f0e0e 0x2600480030002 0x1c9c55580750e55) (w 0x2410a8b650e6a 0x3274138400f8002 0x13c000800f0f66 0x13c10a800c801f))) (q (q (w 0x4e0008b650012 0x1df451b80430d2d 0x1dac00082150f7e 0x464e825b0f66) (w 0x13c004800f0026 0x2fc401a4007800e 0x1e0008007009e 0x1c2bb83070001)) (q (w 0x13c5f880be8013 0x1dc400385c50002 0x327413d40078012 0x241c0a340098002) (w 0x227411b82270532 0x13c006400f827e 0x21c12b8048801b 0x3e09f800f00e2))))) (q (q (q (w 0x162005c00b12c5 0x99c029855919c6 0x25c11182a51b12 0x2c00f808700ba) (w 0x3400c800f0046 0x1c02080e3027e 0x1bc008400b8012 0x10f2006c00109a6)) (q (w 0x93c52780f306ea 0x194428400f8676 0x101c2fa8e091cfa 0x1d24006800f07ae) (w 0x1b6c08181050802 0x1a5400e88cb0796 0x1ec297807d02ee 0x2400582f9000a))) (q (q (w 0x104071858d0002 0x36da000c003000e 0x1ec0428311009e 0xfa001c215003a) (w 0xc1e0805500e6 0x4fc0048005003a 0x1140008215000e 0x114188875e8003)) (q (w 0x1cfc02787510e86 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h15 h43 h79 h86 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1177 u95 95) u119 119),(R (R (R u43 Z2196 43) u47 47) u171 171),Z3317⟩,⟨Z332,(R u92 Z1421 92),Z2470,Z3943⟩,⟨Z628,(R (R Z1631 u28 28) u160 160),Z2744,Z4046⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),(R Z3017 u126 126),(R Z4131 u109 109)⟩⟩,⟨⟨(R u1 Z101 1),Z1225,Z2261,Z3756⟩,⟨Z404,(R u92 Z1441 92),Z2538,Z3982⟩,⟨Z717,(R u98 Z1730 98),(R u63 Z2814 63),Z4063⟩,⟨Z949,Z2014,(R u92 Z3112 92),Z4148⟩⟩,⟨⟨Z184,Z1265,(R (R Z2300 u47 47) u173 173),Z3905⟩,⟨Z486,Z1491,Z2636,Z4010⟩,⟨(R u15 Z778 15),(R (R Z1794 u103 103) u107 107),(R (R Z2906 u119 119) u128 128),(R Z4083 u109 109)⟩,⟨(R u82 Z1000 82),Z2057,(R u127 Z3163 127),Z4165⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R (R Z2378 u109 109) u126 126),Z3924⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1548 u86 86) u126 126),Z2692,Z4029⟩,⟨Z815,Z1852,(R Z2960 u123 123),(R (R Z4104 u103 103) u109 109)⟩,⟨(R Z1072 u86 86),(R u98 Z2154 98),(R u63 Z3241 63),(R Z1072 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R u43 Z2227 43),Z3328⟩,⟨(R (R Z352 u79 79) u103 103),(R u92 Z1426 92),(R Z2482 u128 128),Z3948⟩,⟨Z650,(R u92 Z1649 92),(R Z2752 u119 119),Z4050⟩,⟨(R u82 Z901 82),Z1961,(R u63 Z3025 63),Z4135⟩⟩,⟨⟨(R u65 Z116 65),(R Z1229 u86 86),Z2267,Z3813⟩,⟨(R u1 Z417 1),Z1447,(R u34 (R u18 Z2561 18) 34),Z3986⟩,⟨Z721,(R u98 Z1736 98),(R u63 Z2821 63),(R Z4069 u109 109)⟩,⟨Z953,Z2018,Z3124,Z4153⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2331,Z3911⟩,⟨Z498,(R Z1496 u95 95),(R (R Z2645 u119 119) u123 123),(R Z4016 u126 126)⟩,⟨(R u15 Z782 15),(R u34 Z1801 34),(R Z2911 u128 128),Z4090⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u43 Z2065 43),(R Z3198 u190 190),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u92 (R u82 Z1329 82) 92),Z2435,(R Z3930 u109 109)⟩,⟨(R (R Z560 u79 79) u107 107),(R u63 Z1560 63),Z2699,(R Z4033 u126 126)⟩,⟨Z819,Z1867,Z2965,(R Z4109 u103 103)⟩,⟨Z1129,(R u98 Z2161 98),(R u127 Z3255 127),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1200,(R u43 Z2231 43),Z3559⟩,⟨Z386,(R u92 Z1430 92),(R Z2487 u128 128),Z3954⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),Z2768,(R Z4055 u109 109)⟩,⟨(R u82 Z914 82),Z1974,(R u63 (R u43 Z3035 43) 63),Z4139⟩⟩,⟨⟨(R u65 Z126 65),Z1239,(R Z2273 u107 107),Z3895⟩,⟨(R u65 Z437 65),(R Z1470 u157 157),(R u98 (R u82 Z2587 82) 98),(R Z3994 u103 103)⟩,⟨(R u15 Z726 15),(R u98 Z1742 98),Z2859,Z4073⟩,⟨Z963,Z2028,(R u63 Z3128 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z1282,Z2336,Z3915⟩,⟨(R u15 Z513 15),Z1503,Z2673,Z4020⟩,⟨(R u15 Z786 15),(R u98 Z1828 98),(R Z2935 u185 185),Z4094⟩,⟨Z1038,(R (R Z2111 u107 107) u109 109),(R Z3202 u190 190),Z1038⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1364 u28 28) u155 155),(R (R Z2459 u47 47) u176 176),Z3934⟩,⟨Z565,(R u63 (R u15 Z1569 15) 63),(R Z2721 u181 181),Z4037⟩,⟨Z823,Z1905,Z2977,(R (R Z4113 u103 103) u126 126)⟩,⟨(R Z1151 u151 151),(R u43 Z2179 43),(R u63 Z3267 63),(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1215,Z2236,Z3635⟩,⟨Z399,(R u92 Z1437 92),Z2512,Z3958⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),(R (R Z2804 u86 86) u126 126),Z4059⟩,⟨Z934,(R (R Z1983 u47 47) u167 167),(R Z3092 u188 188),Z4144⟩⟩,⟨⟨(R u65 Z130 65),Z1256,Z2294,Z3901⟩,⟨(R u65 Z449 65),Z1479,(R Z2620 u179 179),Z4005⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u43 Z1763 43),Z2897,Z4077⟩,⟨(R u18 Z974 18),Z2053,(R u63 Z3138 63),(R Z4161 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),Z2343,Z3920⟩,⟨(R u43 Z522 43),Z1527,Z2681,Z4025⟩,⟨Z795,(R u98 Z1839 98),Z2948,Z4099⟩,⟨Z1065,(R u34 Z2135 34),(R u63 Z3236 63),Z1065⟩⟩,⟨⟨(R u15 Z317 15),(R u92 Z1370 92),Z2463,Z3938⟩,⟨Z613,Z1606,Z2731,Z4042⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3001,(R Z4127 u109 109)⟩,⟨Z1156,(R (R (R u43 Z2191 43) u47 47) u171 171),(R u63 Z3271 63),Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1179 u95 95) u119 119),Z2223,Z3318⟩,⟨(R (R Z348 u79 79) u103 103),(R u92 Z1423 92),Z2472,Z3944⟩,⟨(R u15 Z631 15),(R u92 Z1643 92),(R Z2747 u119 119),Z4047⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1948 98),(R u63 Z3019 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u1 Z102 1),Z1226,Z2262,Z3773⟩,⟨Z405,(R u92 Z1442 92),Z2539,Z3983⟩,⟨Z718,(R u98 Z1731 98),(R u63 Z2815 63),(R Z4064 u126 126)⟩,⟨Z950,Z2015,(R u92 Z3113 92),Z4150⟩⟩,⟨⟨Z185,Z1267,(R (R Z2302 u47 47) u173 173),(R Z3906 u103 103)⟩,⟨Z491,Z1493,(R (R Z2641 u119 119) u123 123),Z4012⟩,⟨(R u15 Z779 15),(R (R Z1798 u103 103) u107 107),(R (R Z2907 u119 119) u128 128),(R Z4084 u109 109)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2059 u103 103),(R u127 Z3165 127),(R Z4166 u126 126)⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R Z2379 u109 109) u126 126),Z3925⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1551 u86 86) u126 126),Z2693,Z4030⟩,⟨Z816,Z1854,(R Z2961 u123 123),(R Z4105 u103 103)⟩,⟨(R Z1074 u86 86),(R u98 Z2157 98),(R u63 Z3243 63),(R Z1074 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,(R u43 Z2228 43),Z3488⟩,⟨Z353,(R u92 Z1427 92),(R Z2484 u128 128),(R Z3949 u103 103)⟩,⟨Z652,(R (R Z1656 u95 95) u128 128),Z2753,Z4051⟩,⟨(R u82 Z903 82),Z1962,(R u63 Z3029 63),Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R Z1230 u86 86),Z2268,Z3823⟩,⟨(R u1 Z421 1),Z1453,(R u98 (R u82 Z2577 82) 98),Z3987⟩,⟨Z722,(R u98 Z1737 98),(R u63 Z2823 63),Z4070⟩,⟨Z960,Z2019,(R u63 Z3125 63),Z4154⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2332,Z3912⟩,⟨Z504,(R Z1497 u95 95),(R (R Z2646 u119 119) u123 123),Z4017⟩,⟨(R u15 Z783 15),(R u34 Z1812 34),Z2912,Z4091⟩,⟨(R u82 Z1012 82),(R u43 Z2076 43),(R Z3199 u190 190),(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),Z2448,Z3931⟩,⟨(R (R Z561 u79 79) u107 107),(R u63 Z1562 63),Z2700,Z4034⟩,⟨Z820,Z1875,Z2966,(R Z4110 u103 103)⟩,⟨Z1132,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1202,(R u43 Z2232 43),Z3560⟩,⟨Z388,(R u92 Z1432 92),Z2488,Z3955⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1668 1) 34),Z2776,Z4056⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z1977,(R u63 Z3036 63),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1248,Z2281,Z3896⟩,⟨(R u65 Z443 65),(R Z1471 u157 157),Z2594,(R Z3997 u109 109)⟩,⟨(R u15 Z736 15),(R u98 (R Z1745 u66 66) 98),Z2862,Z4074⟩,⟨Z964,Z2031,(R u63 Z3135 63),Z4158⟩⟩,⟨⟨(R u65 Z225 65),Z1283,Z2337,Z3916⟩,⟨(R u15 Z517 15),Z1504,Z2678,Z4021⟩,⟨(R u15 Z787 15),(R u98 Z1836 98),(R Z2938 u185 185),Z4095⟩,⟨Z1039,(R (R Z2112 u107 107) u109 109),(R u63 Z3232 63),Z1039⟩⟩,⟨⟨Z310,(R (R Z1366 u28 28) u155 155),(R (R Z2460 u47 47) u176 176),Z3935⟩,⟨(R (R Z588 u28 28) u140 140),(R u63 Z1571 63),(R Z2722 u181 181),(R Z4038 u103 103)⟩,⟨(R Z824 u79 79),(R u34 Z1911 34),Z2978,(R Z4124 u109 109)⟩,⟨(R Z1153 u151 151),(R u43 Z2180 43),(R u63 Z3268 63),(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1216,Z2240,Z3639⟩,⟨Z400,(R u92 Z1438 92),Z2513,Z3959⟩,⟨Z705,(R u98 (R u65 Z1694 65) 98),(R (R Z2805 u86 86) u126 126),Z4060⟩,⟨Z935,(R (R Z1984 u47 47) u167 167),(R (R Z3093 u28 28) u188 188),Z4145⟩⟩,⟨⟨Z139,Z1260,Z2296,Z3902⟩,⟨(R u65 Z450 65),Z1481,Z2623,Z4006⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R u43 Z1764 43),Z2898,(R Z4078 u126 126)⟩,⟨(R u82 Z997 82),Z2054,(R u63 Z3139 63),Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),Z2345,Z3921⟩,⟨(R u15 Z524 15),Z1529,Z2682,Z4026⟩,⟨Z796,(R u98 Z1840 98),Z2956,Z4100⟩,⟨Z1069,(R u98 Z2145 98),(R u63 Z3237 63),Z1069⟩⟩,⟨⟨(R u15 Z318 15),(R u92 Z1375 92),Z2465,(R Z3939 u126 126)⟩,⟨Z618,(R (R Z1628 u28 28) u160 160),Z2733,Z4043⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3007,(R Z4128 u109 109)⟩,⟨Z1158,(R (R (R u43 Z2192 43) u47 47) u171 171),(R u63 Z3272 63),Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R u43 Z2224 43),Z3325⟩,⟨(R (R Z350 u79 79) u103 103),(R u92 Z1424 92),Z2476,Z3945⟩,⟨(R u15 Z633 15),(R u92 Z1644 92),(R Z2748 u119 119),Z4048⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),(R u63 Z3023 63),Z4133⟩⟩,⟨⟨(R u1 Z103 1),Z1227,Z2265,Z3774⟩,⟨Z406,(R u92 Z1444 92),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨Z719,(R u98 Z1732 98),(R u63 Z2817 63),Z4066⟩,⟨Z951,Z2016,(R u92 Z3117 92),(R Z4151 u126 126)⟩⟩,⟨⟨Z186,Z1268,Z2329,(R Z3908 u109 109)⟩,⟨Z495,(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z4014⟩,⟨(R u15 Z780 15),Z1799,(R (R Z2909 u119 119) u128 128),Z4085⟩,⟨(R u82 Z1009 82),(R Z2060 u103 103),(R (R Z3175 u109 109) u126 126),(R Z4167 u126 126)⟩⟩,⟨⟨Z288,(R u92 (R u82 Z1325 82) 92),(R (R Z2380 u109 109) u126 126),Z3927⟩,⟨Z541,(R (R Z1552 u86 86) u126 126),Z2696,Z4031⟩,⟨Z817,Z1860,(R Z2962 u123 123),(R Z4107 u103 103)⟩,⟨Z1075,(R u98 Z2158 98),(R u63 Z3245 63),Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R u43 Z2229 43),Z3496⟩,⟨Z382,(R u92 Z1428 92),(R Z2485 u128 128),(R Z3951 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),Z1659,Z2755,Z4052⟩,⟨(R u82 Z907 82),Z1968,(R u63 (R u43 Z3030 43) 63),Z4137⟩⟩,⟨⟨(R u65 Z118 65),(R Z1234 u86 86),Z2269,Z3854⟩,⟨(R u1 Z423 1),Z1455,(R u98 (R u82 Z2583 82) 98),Z3988⟩,⟨Z723,(R u98 Z1739 98),(R u63 Z2824 63),Z4071⟩,⟨Z961,Z2020,(R u63 Z3126 63),Z4155⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2333,Z3913⟩,⟨(R Z509 u66 66),(R Z1499 u95 95),Z2647,Z4018⟩,⟨(R u15 Z784 15),(R u98 Z1826 98),Z2916,Z4092⟩,⟨Z1023,(R u43 Z2077 43),(R Z3200 u190 190),Z1023⟩⟩,⟨⟨(R u15 Z305 15),Z1341,(R (R Z2456 u47 47) u176 176),Z3932⟩,⟨(R (R Z563 u79 79) u107 107),(R u63 (R u15 Z1563 15) 63),Z2703,Z4035⟩,⟨Z821,Z1888,Z2971,(R Z4111 u103 103)⟩,⟨Z1135,Z2166,(R u63 Z3265 63),Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,(R u43 Z2233 43),Z3613⟩,⟨Z392,(R u92 Z1433 92),Z2499,Z3956⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2782,Z4057⟩,⟨Z917,(R (R Z1979 u47 47) u167 167),(R u63 (R u43 Z3037 43) 63),Z4141⟩⟩,⟨⟨(R u65 Z128 65),Z1251,Z2283,Z3899⟩,⟨(R u65 Z446 65),(R Z1473 u157 157),(R Z2615 u179 179),(R Z3998 u109 109)⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z1746,Z2863,Z4075⟩,⟨Z966,Z2051,(R u63 Z3136 63),Z4159⟩⟩,⟨⟨(R u65 Z226 65),Z1285,Z2339,(R Z3917 u126 126)⟩,⟨(R u15 Z518 15),Z1510,Z2679,(R Z4022 u103 103)⟩,⟨Z788,(R u98 Z1837 98),Z2943,Z4096⟩,⟨Z1063,(R (R Z2116 u107 107) u109 109),(R u63 Z3233 63),Z1063⟩⟩,⟨⟨(R u15 Z314 15),(R Z1367 u155 155),(R Z2461 u176 176),Z3936⟩,⟨(R (R Z590 u28 28) u140 140),(R u63 (R u15 Z1572 15) 63),(R Z2724 u181 181),(R Z4040 u109 109)⟩,⟨(R Z825 u79 79),(R u34 Z1916 34),Z2994,(R Z4125 u109 109)⟩,⟨(R Z1154 u151 151),(R u43 Z2185 43),(R u63 Z3269 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1217,Z2241,Z3641⟩,⟨Z401,(R u92 Z1439 92),Z2525,(R Z3960 u126 126)⟩,⟨Z706,(R u98 (R u65 Z1695 65) 98),(R u63 Z2808 63),Z4061⟩,⟨Z938,Z2011,(R (R Z3094 u28 28) u188 188),Z4146⟩⟩,⟨⟨Z172,Z1262,(R (R Z2297 u47 47) u173 173),Z3903⟩,⟨(R u65 Z452 65),Z1482,Z2624,Z4008⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),Z1782,Z2901,(R Z4079 u103 103)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2055,(R u63 Z3140 63),Z4163⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1316 82) 92),Z2368,Z3922⟩,⟨(R u43 (R u15 Z525 15) 43),Z1532,Z2690,Z4027⟩,⟨Z797,(R u98 Z1841 98),Z2958,(R Z4101 u126 126)⟩,⟨(R Z1070 u86 86),(R u98 Z2148 98),(R u63 Z3238 63),(R Z1070 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1381,Z2466,Z3941⟩,⟨(R u15 Z621 15),(R (R Z1629 u28 28) u160 160),Z2735,Z4044⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),(R Z3013 u126 126),(R Z4129 u109 109)⟩,⟨Z1167,(R (R (R u43 Z2193 43) u47 47) u171 171),(R u63 Z3273 63),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u43 Z2226 43),Z3327⟩,⟨(R (R Z351 u79 79) u103 103),(R u92 Z1425 92),Z2479,Z3946⟩,⟨(R u15 Z634 15),Z1646,(R Z2750 u119 119),(R Z4049 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,(R u63 (R u43 Z3024 43) 63),Z4134⟩⟩,⟨⟨(R u65 Z115 65),Z1228,Z2266,Z3799⟩,⟨(R u1 Z411 1),(R u92 Z1446 92),(R u34 (R u18 Z2560 18) 34),Z3985⟩,⟨Z720,(R u98 Z1735 98),(R u63 Z2820 63),(R Z4067 u103 103)⟩,⟨Z952,Z2017,(R (R Z3118 u123 123) u128 128),(R Z4152 u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1271,Z2330,Z3909⟩,⟨Z497,(R Z1495 u95 95),(R Z2643 u119 119),(R Z4015 u126 126)⟩,⟨(R u15 Z781 15),(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z4086⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2064,Z3197,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u92 (R u82 Z1328 82) 92),(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),(R Z3928 u103 103)⟩,⟨Z546,(R u63 Z1557 63),Z2697,Z4032⟩,⟨Z818,Z1866,(R Z2964 u123 123),(R Z4108 u103 103)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1192,(R u43 Z2230 43),Z3503⟩,⟨Z383,(R u92 Z1429 92),(R Z2486 u128 128),Z3952⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 (R u1 Z1663 1) 34),Z2767,(R Z4053 u103 103)⟩,⟨(R u82 Z909 82),Z1971,(R u63 Z3031 63),Z4138⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R Z2271 u107 107),Z3866⟩,⟨(R u1 Z424 1),(R Z1469 u157 157),(R u98 (R u82 Z2586 82) 98),Z3992⟩,⟨(R u15 Z725 15),(R u98 Z1740 98),(R u63 Z2826 63),Z4072⟩,⟨Z962,Z2021,(R u63 Z3127 63),Z4156⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2335,Z3914⟩,⟨Z512,Z1500,Z2652,Z4019⟩,⟨(R u15 Z785 15),(R u98 Z1827 98),(R Z2933 u185 185),Z4093⟩,⟨Z1027,Z2100,(R Z3201 u190 190),Z1027⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1363 u28 28) u155 155),(R (R Z2458 u47 47) u176 176),Z3933⟩,⟨(R (R Z564 u79 79) u107 107),(R u63 Z1566 63),Z2710,Z4036⟩,⟨Z822,(R (R Z1900 u103 103) u109 109),Z2972,(R Z4112 u103 103)⟩,⟨Z1148,(R u43 Z2174 43),(R u63 Z3266 63),Z1148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,Z2235,Z3632⟩,⟨Z395,(R u92 Z1436 92),Z2511,Z3957⟩,⟨Z700,(R u98 (R u65 Z1689 65) 98),(R (R Z2801 u86 86) u126 126),Z4058⟩,⟨Z922,(R (R Z1982 u47 47) u167 167),Z3071,Z4142⟩⟩,⟨⟨(R u65 Z129 65),Z1254,Z2285,Z3900⟩,⟨(R u65 Z447 65),Z1478,(R Z2619 u179 179),Z4000⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u43 Z1751 43),Z2875,Z4076⟩,⟨Z967,Z2052,(R u63 Z3137 63),Z4160⟩⟩,⟨⟨(R u65 Z231 65),Z1286,Z2341,Z3918⟩,⟨(R u43 (R u15 Z519 15) 43),Z1516,Z2680,(R Z4024 u109 109)⟩,⟨Z794,(R u98 Z1838 98),Z2947,Z4098⟩,⟨Z1064,Z2117,(R u63 Z3234 63),Z1064⟩⟩,⟨⟨(R u15 Z315 15),(R u92 Z1369 92),Z2462,Z3937⟩,⟨Z606,(R u63 (R u15 Z1573 15) 63),(R Z2726 u181 181),Z4041⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z2995,(R Z4126 u109 109)⟩,⟨(R Z1155 u151 151),(R u43 Z2186 43),(R u63 Z3270 63),(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,Z2242,Z3670⟩,⟨Z403,(R u92 Z1440 92),Z2537,Z3981⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),Z4062⟩,⟨Z948,Z2013,(R (R Z3096 u28 28) u188 188),Z4147⟩⟩,⟨⟨Z173,Z1264,(R (R Z2299 u47 47) u173 173),Z3904⟩,⟨Z455,Z1490,Z2630,Z4009⟩,⟨Z777,(R (R Z1793 u103 103) u107 107),Z2904,(R Z4080 u103 103)⟩,⟨(R u82 Z999 82),Z2056,(R u127 Z3161 127),(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2370,Z3923⟩,⟨(R u15 Z529 15),Z1538,Z2691,Z4028⟩,⟨Z814,Z1850,(R Z2959 u123 123),(R Z4102 u126 126)⟩,⟨(R Z1071 u86 86),(R u98 Z2151 98),(R u63 Z3240 63),(R Z1071 u86 86)⟩⟩,⟨⟨Z329,(R (R Z1393 u95 95) u123 123),Z2468,Z3942⟩,⟨(R u15 Z622 15),(R Z1630 u160 160),Z2736,Z4045⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),(R Z3016 u126 126),(R Z4130 u109 109)⟩,⟨(R Z1176 u95 95),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u63 Z3274 63),(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

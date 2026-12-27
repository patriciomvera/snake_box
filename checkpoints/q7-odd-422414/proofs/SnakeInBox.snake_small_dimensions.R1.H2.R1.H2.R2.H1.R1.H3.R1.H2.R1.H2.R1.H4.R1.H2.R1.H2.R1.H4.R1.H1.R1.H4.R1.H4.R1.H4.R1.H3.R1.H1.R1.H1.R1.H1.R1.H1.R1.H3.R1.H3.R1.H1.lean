import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10469269532) (lf 548871) (lf 548871)) (lf 132504104607919) (lf 5436448785) (lf 70926621122617)) (node (node (lf 5570256915) (lf 136351119769646) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 136903761928345) (lf 3375377)) (node (node (lf 1482915) (lf 16912449603) (lf 1482915) (lf 1482915)) (lf 35738221912093) (lf 128108608413863) (lf 3359055)) (node (lf 129204361732267) (lf 98531217821732469624815622) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 136905573990584)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023605) (lf 8389369947) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 15704342614) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 108807751456828358694338600) (lf 3391835)) (node (lf 3288702989) (lf 13490512009) (lf 132506990739632) (lf 3416479))) (node (node (node (lf 1812062219) (lf 704547) (lf 1812062219) (lf 1812062219)) (lf 133602945163411) (lf 102762974726248130400632852) (lf 139104597409980)) (node (node (lf 50031738724379) (lf 13087801408) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 6241853521) (lf 3408183)) (node (node (lf 8486322021408760414342) (lf 15705350250) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1597507) (lf 1630362445917470794) (lf 3260771)) (node (lf 26941189349415) (lf 129206375243915) (lf 134156727894226) (lf 105562780467216))) (node (node (node (lf 43433863536647) (lf 16912449571) (lf 43433863536647) (lf 43433863536647)) (lf 12685058227) (lf 1540279456911474710) (lf 3187075)) (node (node (lf 12953297049) (lf 737347) (lf 12953297049) (lf 12953297049)) (lf 1414163272302936090) (lf 1876069) (lf 3408193)) (node (node (lf 15637881001) (lf 136355146301546) (lf 15637881001) (lf 15637881001)) (lf 1745097) (lf 68727060930637) (lf 3539307)) (node (lf 26941189333009) (lf 15906611405) (lf 112434676557187076642734132) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 132505178579089) (lf 70926621024313)) (node (node (lf 115460667506835) (lf 12214362166) (lf 115460667506835) (lf 115460667506835)) (lf 12282380454) (lf 1117012018828214424) (lf 3162391)) (node (node (lf 1482925) (lf 827470) (lf 1482925) (lf 1482925)) (lf 106115557187765) (lf 1044962122311188646) (lf 3539279)) (node (lf 102816082649227) (lf 5436416071) (lf 62129722695729) (lf 3309941))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 63225610002451) (lf 116562394103954) (lf 68727329366109)) (node (node (lf 10256632912558071889926) (lf 12482887738) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 94300641436780481642561560) (lf 8389369941) (lf 3326247)) (node (node (lf 96218610196615) (lf 16912449622) (lf 96218610196615) (lf 96218610196615)) (lf 9298023808193998979228) (lf 132506789404841) (lf 3539291)) (node (lf 7315234829) (lf 15638143177) (lf 1990771) (lf 3383707))) (node (node (node (lf 5033385995) (lf 1335397) (lf 5033385995) (lf 5033385995)) (lf 8929043885775664726162) (lf 14832836821) (lf 3129472)) (node (node (lf 1286173) (lf 12885729344) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 193522637176912) (lf 3522871)) (node (node (lf 7046766631) (lf 16242221170) (lf 7046766631) (lf 7046766631)) (lf 811075) (lf 130307900334283) (lf 3408231)) (node (lf 1360113478899417102) (lf 6241755211) (lf 133605831098546) (lf 9664413712))) (node (node (node (lf 10035389090457605750796) (lf 105564793733166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12416622741) (lf 5973401685) (lf 3326211)) (node (node (lf 1335331) (lf 1597541) (lf 1335331) (lf 1335331)) (lf 12617998514) (lf 958565) (lf 3522881)) (node (node (lf 32438747504683) (lf 138554572243056) (lf 32438747504683) (lf 32438747504683)) (lf 1876181) (lf 110016824881924623227781164) (lf 3342701)) (node (lf 35737416605713) (lf 44535523106831) (lf 139104664576213) (lf 13087473688)))) (node (node (node (node (lf 1335435) (lf 10469621788) (lf 1335435) (lf 1335435)) (lf 132504104607889) (lf 1728595) (lf 13872528070710125068344)) (node (node (lf 117108257235091) (lf 12214550582) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 50033349713947) (lf 3490073)) (node (node (lf 1368103) (lf 16107044942) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 66528037642343) (lf 3359063)) (node (lf 6862972516324592599178) (lf 7047094345) (lf 13577380161132188991536) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 12885426211) (lf 40133852274697) (lf 40133852274697)) (lf 102816619602099) (lf 6241820755) (lf 14020102025498824900668)) (node (node (lf 48932092846089) (lf 15369453626) (lf 48932092846089) (lf 48932092846089)) (lf 106115288719529) (lf 8389369885) (lf 3408175)) (node (node (lf 127004935774343) (lf 15704342618) (lf 127004935774343) (lf 127004935774343)) (lf 1441222253865304120) (lf 136905372803241) (lf 3375457)) (node (lf 15906218155) (lf 50033081294923) (lf 1666395641519816786) (lf 3506559))) (node (node (node (lf 111062084059275) (lf 15704342563) (lf 111062084059275) (lf 111062084059275)) (lf 3825639475) (lf 14832803989) (lf 8658067521)) (node (node (lf 990895282651824268) (lf 131954281152576) (lf 990895282651824268) (lf 990895282651824268)) (lf 9150449853405299277976) (lf 63229100089443) (lf 3440955)) (node (node (lf 7046897705) (lf 16913309820) (lf 7046897705) (lf 7046897705)) (lf 1859779) (lf 129758144315562) (lf 3539303)) (node (lf 96768768688294) (lf 5436448781) (lf 66528306159669) (lf 131951059927056))) (node (node (node (lf 14026940553) (lf 11677646894) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 66526426882073) (lf 3514795)) (node (node (lf 811043) (lf 15704342595) (lf 811043) (lf 811043)) (lf 35738222026805) (lf 2007269) (lf 3227973)) (node (lf 58827831894059) (lf 56630151028807) (lf 139104127639757) (lf 3457393)) (node (lf 62126769446929) (lf 1504245711217672206) (lf 139104933028021) (lf 10201374744)))) (node (node (node (node (lf 873787397950750854) (lf 126454307012636) (lf 873787397950750854) (lf 873787397950750854)) (lf 8855301943827497287824) (lf 50033618214931) (lf 136905641107641)) (node (node (lf 954862087519248530) (lf 128655075131446) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 1558295504352788506) (lf 3490077)) (node (node (lf 30239724199943) (lf 737366) (lf 30239724199943) (lf 30239724199943)) (lf 139100906021021) (lf 66527500754985) (lf 3490135)) (node (lf 1417261) (lf 7047028745) (lf 132507057856689) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 1335363) (lf 110512261243017) (lf 110512261243017)) (lf 133603213615283) (lf 7852466261) (lf 139104664527037)) (node (node (lf 14564139161) (lf 133053390143546) (lf 14564139161) (lf 14564139161)) (lf 136901614297257) (lf 139103053652125) (lf 3522863)) (node (node (lf 127005875298439) (lf 16912449626) (lf 127005875298439) (lf 127005875298439)) (lf 12953559225) (lf 9150634525732254580904) (lf 3490145)) (node (lf 15906349229) (lf 50033081278475) (lf 134706483716307) (lf 10939924496))) (node (node (node (lf 25839664226311) (lf 16241279011) (lf 25839664226311) (lf 25839664226311)) (lf 7852204085) (lf 48934106587159) (lf 1056881)) (node (node (lf 1253521) (lf 639043) (lf 1253521) (lf 1253521)) (lf 33539064422427) (lf 133606435250403) (lf 3277117)) (node (node (lf 11342766217) (lf 136354877866086) (lf 11342766217) (lf 11342766217)) (lf 1646787) (lf 62129722712141) (lf 3391851)) (node (lf 1450033) (lf 15906480331) (lf 68727597867061) (lf 85772107743256))) (node (node (node (lf 1812127763) (lf 126455514972206) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 5973286937) (lf 3326217)) (node (node (lf 1859747) (lf 16241279043) (lf 1859747) (lf 1859747)) (lf 33539064438813) (lf 1612345848116297766) (lf 3162439)) (node (lf 90068884478223274941366282) (lf 56630151012359) (lf 139104396091565) (lf 3359091)) (node (lf 106114751783081) (lf 7583965263) (lf 9150688575524852891828) (lf 131951596797976))))) (node (node (node (node (node (lf 548875) (lf 10940022812) (lf 548875) (lf 548875)) (lf 132503030849681) (lf 7583965257) (lf 66528306077785)) (node (node (lf 12013707411) (lf 138550143057966) (lf 12013707411) (lf 12013707411)) (lf 101167352135846) (lf 119311240331416) (lf 3457297)) (node (node (lf 1417385) (lf 16913031292) (lf 1417385) (lf 1417385)) (lf 68723839311917) (lf 127558852821190) (lf 3440975)) (node (lf 102815948431499) (lf 126457260597442) (lf 9298240007367613317292) (lf 3539315))) (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 102158438020455122562727954) (lf 136904768684216)) (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 6241869853) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 16107044950) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905906333) (lf 108807751488355205353373736) (lf 3440987)) (node (lf 7315267629) (lf 14564335817) (lf 132506990543024) (lf 3441021))) (node (node (node (lf 2885804043) (lf 1335382) (lf 2885804043) (lf 2885804043)) (lf 133603213598867) (lf 14564368595) (lf 139104597278908)) (node (node (lf 50031738707987) (lf 12885540928) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 1585337443753328720) (lf 3424567)) (node (node (lf 1384489) (lf 16107044965) (lf 1384489) (lf 1384489)) (lf 581699) (lf 1630362445917470762) (lf 3309923)) (node (lf 26941189349391) (lf 112163810721930) (lf 134156727894194) (lf 13087408144))) (node (node (node (lf 9961448974183116652550) (lf 16912769148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12148170901) (lf 1540279456911376406) (lf 3227907)) (node (node (lf 12953297041) (lf 1597530) (lf 12953297041) (lf 12953297041)) (lf 1414162721943142426) (lf 827491) (lf 3440961)) (node (node (lf 15637749897) (lf 138554169589866) (lf 15637749897) (lf 15637749897)) (lf 1876169) (lf 68727060930605) (lf 3178861)) (node (lf 35737416622097) (lf 15906480269) (lf 139104933028083) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 51133398278219) (lf 3293463)) (node (node (lf 1876141) (lf 1876046) (lf 1876141) (lf 1876141)) (lf 106115557187757) (lf 127558852591782) (lf 3162451)) (node (lf 129205167055019) (lf 5973286983) (lf 62129722499121) (lf 3342709))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 63225878437907) (lf 133055068520594) (lf 68727329366077)) (node (node (lf 10256777027746147745798) (lf 12482953274) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106115288719541) (lf 6241820701) (lf 3162411)) (node (node (lf 127005338443943) (lf 827482) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 136904835915977) (lf 3244381)) (node (lf 11879686315) (lf 15638012041) (lf 64329148555347) (lf 3408255))) (node (node (node (lf 5033517067) (lf 1876131) (lf 5033517067) (lf 5033517067)) (lf 8929061900174174208146) (lf 16443449557) (lf 8658067577)) (node (node (lf 10478164998020038606868) (lf 15369502784) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7084382990303170461848) (lf 193522637144144) (lf 3277113)) (node (node (lf 3825606697) (lf 16643981413) (lf 3825606697) (lf 3825606697)) (lf 1630403) (lf 130307900334251) (lf 3424615)) (node (lf 1360113478899384334) (lf 7315497035) (lf 2007157) (lf 15369109520))) (node (node (node (lf 10035389090457605750792) (lf 11677491246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16443187381) (lf 5973401673) (lf 3350935)) (node (node (lf 319523) (lf 1876163) (lf 319523) (lf 319523)) (lf 12617998506) (lf 1876195) (lf 3547567)) (node (node (lf 58827026571307) (lf 136355683172466) (lf 58827026571307) (lf 58827026571307)) (lf 1026937276964864194) (lf 139104396091627) (lf 3285391)) (node (lf 62126769446957) (lf 1504246261309063238) (lf 139104664576181) (lf 10201186328)))) (node (node (node (node (lf 1597579) (lf 10469687324) (lf 1597579) (lf 1597579)) (lf 7084346957107568115856) (lf 50033618231379) (lf 13872528070709319761976)) (node (node (lf 117110136316053) (lf 12214640694) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558569) (lf 1558296054712647754) (lf 3522841)) (node (node (lf 30239724216359) (lf 16241279054) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 62129454243913) (lf 3408215)) (node (lf 8633859947400709554314) (lf 5436416009) (lf 13577380161132188794928) (lf 3424633))) (node (node (node (lf 9740205152083657170950) (lf 12886237248) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 100617462112403) (lf 7852433491) (lf 14020102025498824769596)) (node (node (lf 10330573028832560988180) (lf 126456320278586) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106115288719513) (lf 68725718556701) (lf 3440943)) (node (node (lf 100617059360903) (lf 16107044954) (lf 100617059360903) (lf 100617059360903)) (lf 1441222253865304112) (lf 132506789159081) (lf 3408225)) (node (lf 12685025453) (lf 58829174317131) (lf 1666395641519816754) (lf 3539327))) (node (node (node (lf 9887797121271134789642) (lf 15704809578) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094074931) (lf 16443416725) (lf 8658034801)) (node (node (lf 1286297) (lf 133053792796736) (lf 1286297) (lf 1286297)) (lf 1531963) (lf 106993846205060452603936802) (lf 3473723)) (node (node (lf 7046766601) (lf 128658296356966) (lf 7046766601) (lf 7046766601)) (lf 598083) (lf 129207784521898) (lf 3211625)) (node (lf 11812593834) (lf 7315628109) (lf 68727329415253) (lf 133050571571216))) (node (node (node (lf 936845489248239752) (lf 11677679662) (lf 936845489248239752) (lf 936845489248239752)) (lf 31339772796967) (lf 8120901717) (lf 3547567)) (node (node (lf 1368227) (lf 15705071722) (lf 1368227) (lf 1368227)) (lf 35738222026797) (lf 1892455) (lf 3260741)) (node (lf 58827026554891) (lf 56630687899719) (lf 139104127639725) (lf 3482023)) (node (lf 106114751783085) (lf 1712209) (lf 136905641074869) (lf 15369175064)))) (node (node (node (node (lf 1543577607) (lf 128653330300956) (lf 1543577607) (lf 1543577607)) (lf 8855301943827363070096) (lf 63227757748243) (lf 136904835801273)) (node (node (lf 30238247673875) (lf 131953610063926) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136297) (lf 1810525) (lf 3178789)) (node (node (lf 56628540203047) (lf 827478) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 66528037642313) (lf 3539287)) (node (lf 4094009387) (lf 14027399367) (lf 132507057660081) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 1597603) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602810945683) (lf 5973385237) (lf 139104664395965)) (node (node (lf 972878684850651272) (lf 136351925076026) (lf 972878684850651272) (lf 972878684850651272)) (lf 136901614297241) (lf 121510263619740) (lf 3162419)) (node (node (lf 6715398561535624495238) (lf 15435874405) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953559217) (lf 9150666052578913616040) (lf 3514795)) (node (lf 15906218125) (lf 58829174300683) (lf 134706483716275) (lf 95667175669776))) (node (node (node (lf 43431850270727) (lf 16241680498) (lf 43431850270727) (lf 43431850270727)) (lf 4094074901) (lf 48934106488855) (lf 8657969217)) (node (node (lf 1581209) (lf 1597518) (lf 1581209) (lf 1581209)) (lf 32439015923739) (lf 8634112179769926238370) (lf 3326269)) (node (node (lf 15637749927) (lf 138553901154406) (lf 15637749927) (lf 15637749927)) (lf 1679555) (lf 62129722712109) (lf 3441003)) (node (lf 35737416622125) (lf 14832771277) (lf 112434676557187077582389332) (lf 10200834072))) (node (node (node (lf 3422740499) (lf 128654538260526) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 8120901657) (lf 3293453)) (node (node (lf 368681) (lf 16241942642) (lf 368681) (lf 368681)) (lf 68723570860061) (lf 1612345848116068390) (lf 3211591)) (node (lf 90068884532266470469812234) (lf 56630687883271) (lf 132507057627309) (lf 3391859)) (node (lf 97318524493969) (lf 5436465169) (lf 9298262528114529304756) (lf 133051108442136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667980976156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751766673) (lf 5436416017) (lf 66528306077753)) (node (node (lf 14161191059) (lf 102266795671606) (lf 14161191059) (lf 14161191059)) (lf 12349530290) (lf 136354006204568) (lf 3490065)) (node (node (lf 1482921) (lf 704590) (lf 1482921) (lf 1482921)) (lf 68723839311901) (lf 127558852821158) (lf 3457359)) (node (lf 129205167038635) (lf 109964519030918) (lf 1974385) (lf 3178869))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 32439284424723) (lf 133604958691475) (lf 1121530463204868280)) (node (node (lf 47832446984211) (lf 12482797626) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 68725718605901) (lf 3326245)) (node (node (lf 88859811120682653817520134) (lf 16241279062) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7084401006900703232156) (lf 136905372803303) (lf 3473755)) (node (lf 4094009357) (lf 15638077641) (lf 132506722107568) (lf 3506557))) (node (node (node (lf 5033287691) (lf 737315) (lf 5033287691) (lf 5033287691)) (lf 6863008549520194945170) (lf 14832804051) (lf 139104060407996)) (node (node (lf 50031738707979) (lf 12885606464) (lf 50031738707979) (lf 50031738707979)) (lf 136902151184553) (lf 193520221225040) (lf 3473719)) (node (node (lf 3288670247) (lf 16108003440) (lf 3288670247) (lf 3288670247)) (lf 614467) (lf 1630362445917274154) (lf 3342691)) (node (lf 26941189316623) (lf 1679437) (lf 134156727763122) (lf 9664315408))) (node (node (node (lf 9961593089371192508422) (lf 100067235512366) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16443154611) (lf 1540278906820018198) (lf 3285391)) (node (node (lf 12953264273) (lf 827459) (lf 12953264273) (lf 12953264273)) (lf 103916399648939) (lf 860261) (lf 3473729)) (node (node (lf 8560118009301034123400) (lf 133057014022256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1745101) (lf 110016382146554406048989228) (lf 3244397)) (node (lf 62126769446959) (lf 44535523139655) (lf 136905641320661) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 131955422757064) (lf 13872528070710125199448)) (node (node (lf 46731190542357) (lf 12214452278) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558581) (lf 51133398278171) (lf 3326231)) (node (node (lf 1876149) (lf 15435874382) (lf 1876149) (lf 1876149)) (lf 106115557187741) (lf 127008761233574) (lf 3293523)) (node (lf 129204361715851) (lf 7047028807) (lf 62129454063665) (lf 3252619))) (node (node (node (lf 108862792335495) (lf 12482723875) (lf 108862792335495) (lf 108862792335495)) (lf 92487031301390908245950482) (lf 1744981) (lf 68727329235005)) (node (node (lf 1253401) (lf 12482986042) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 8389369933) (lf 3309867)) (node (node (lf 100616656707719) (lf 1876058) (lf 100616656707719) (lf 100616656707719)) (lf 35738222010417) (lf 136904835915945) (lf 3293533)) (node (lf 12684992683) (lf 8560262142083443769480) (lf 64329148555315) (lf 3441023))) (node (node (node (lf 13624254603) (lf 15435874339) (lf 13624254603) (lf 13624254603)) (lf 8929061901273685835922) (lf 14564368533) (lf 8658067569)) (node (node (lf 10478164998020038606860) (lf 126456722931776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 9150449853405433594024) (lf 1585337443753328720) (lf 3359035)) (node (node (lf 7046832169) (lf 16644874360) (lf 7046832169) (lf 7046832169)) (lf 1663171) (lf 129758144512202) (lf 3457383)) (node (lf 1360112928808026126) (lf 6241787981) (lf 68727597867123) (lf 126453501706256))) (node (node (node (lf 11879456909) (lf 13087653934) (lf 11879456909) (lf 11879456909)) (lf 16443220149) (lf 8120901719) (lf 3449251)) (node (node (lf 352291) (lf 15435874371) (lf 352291) (lf 352291)) (lf 12550815914) (lf 1908965) (lf 3178821)) (node (node (lf 58827831877675) (lf 138554706460786) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 132507057873101) (lf 3375473)) (node (lf 35737416572945) (lf 1504246261309063182) (lf 134706483601589) (lf 10201251864)))) (node (node (node (node (lf 1335443) (lf 10469720092) (lf 1335443) (lf 1335443)) (lf 8855234388183685070992) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 954848893111279762) (lf 15369420854) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558553) (lf 1558296054712647706) (lf 3244315)) (node (node (lf 56628003282983) (lf 16643981390) (lf 56628003282983) (lf 56628003282983)) (lf 103916399599773) (lf 62129454243881) (lf 3424599)) (node (lf 8633913990596238000266) (lf 7047159881) (lf 13577380161131920359472) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 133602945179827) (lf 5704933397) (lf 14020102025498287898684)) (node (node (lf 10330573028832560988168) (lf 128655343566906) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136902151184567) (lf 105181121517887267174711324) (lf 3457327)) (node (node (lf 127005875364007) (lf 16241279066) (lf 127005875364007) (lf 127005875364007)) (lf 1441222253865271344) (lf 136904835670185) (lf 3440993)) (node (lf 11879686285) (lf 58829979623499) (lf 1666395641519685682) (lf 83572547584016))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852171315) (lf 9003002018649834406036) (lf 1056889)) (node (node (lf 1286289) (lf 136352327729216) (lf 1286289) (lf 1286289)) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3506491)) (node (node (lf 11879653543) (lf 131956831289446) (lf 11879653543) (lf 11879653543)) (lf 630851) (lf 1941613) (lf 3309929)) (node (lf 11812593830) (lf 14027432139) (lf 68727329415221) (lf 136349106503696))) (node (node (node (lf 1204243) (lf 11677769774) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 5973385241) (lf 3383707)) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (lf 35738222026781) (lf 57731273482279) (lf 3293509)) (node (lf 58827831861259) (lf 56630687948871) (lf 130307900154029) (lf 3506545)) (node (lf 97318524526737) (lf 5436465229) (lf 139104664330421) (lf 126454038577176)))) (node (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 63228026183699) (lf 136905574121688)) (node (node (lf 47830433718291) (lf 133053121708086) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 6241869909) (lf 3195173)) (node (node (lf 56628003266567) (lf 1876054) (lf 56628003266567) (lf 56628003266567)) (lf 139101174472877) (lf 66528037642281) (lf 3211609)) (node (lf 7315234859) (lf 14564270279) (lf 132506789224625) (lf 3375485))) (node (node (node (lf 900812294652502150) (lf 639011) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619585683) (lf 7852499029) (lf 139104127525053)) (node (node (lf 32437539397651) (lf 138550948364346) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 138553297895580) (lf 3277107)) (node (node (lf 8486322024707362447522) (lf 15436914790) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12953526449) (lf 1925227) (lf 3539297)) (node (lf 8707709976289488486540) (lf 58829979607051) (lf 134706483585203) (lf 100065222246416))) (node (node (node (lf 43433863553039) (lf 16643981347) (lf 43433863553039) (lf 43433863553039)) (lf 7852236853) (lf 47834326425623) (lf 1056833)) (node (node (lf 1581201) (lf 704579) (lf 1581201) (lf 1581201)) (lf 1414163272303001642) (lf 8929260084949279064226) (lf 3350935)) (node (node (lf 12416589993) (lf 131957099724906) (lf 12416589993) (lf 12416589993)) (lf 1745091) (lf 68726792478797) (lf 3457387)) (node (lf 26941189365777) (lf 15906513101) (lf 112434528969722038816768052) (lf 10939990040))) (node (node (node (lf 5570224147) (lf 131953073193006) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3162383)) (node (node (lf 10773348927599370633250) (lf 16643981379) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 35738221977629) (lf 1612345298024710182) (lf 3342663)) (node (lf 102816082665643) (lf 98530627489893313900199942) (lf 139104127393965) (lf 3424627)) (node (lf 132503030849705) (lf 62127843434513) (lf 9298276040562678857908) (lf 136349643374616))))) (node (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 7583965201) (lf 66528305946681)) (node (node (lf 14161436819) (lf 105565330604086) (lf 14161436819) (lf 14161436819)) (lf 12349530278) (lf 136354006106264) (lf 3522833)) (node (node (lf 1876137) (lf 737358) (lf 1876137) (lf 1876137)) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 3490127)) (node (lf 129204227498123) (lf 1646665) (lf 70926084186217) (lf 3277173))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (lf 63225878470707) (lf 133055135768770) (lf 2072701)) (node (node (lf 47832446984199) (lf 13087752250) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023577) (lf 68725718605853) (lf 3162407)) (node (node (lf 100617059377319) (lf 16643981398) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 132506789404873) (lf 3490139)) (node (lf 7315365933) (lf 14027399305) (lf 1085497268139327664) (lf 3359103))) (node (node (node (lf 2885902347) (lf 1335386) (lf 2885902347) (lf 2885902347)) (lf 8929061901273753084066) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 10404224881745549475850) (lf 12885639232) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 136902151184537) (lf 193522637176920) (lf 3506487)) (node (node (lf 3825541159) (lf 16241279077) (lf 3825541159) (lf 3825541159)) (lf 680003) (lf 1630361895557480490) (lf 3359079)) (node (lf 1360113478899417126) (lf 5436448843) (lf 1099011914909499570) (lf 9664380944))) (node (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (lf 12685090997) (lf 1777753) (lf 3293443)) (node (node (lf 105563586494608) (lf 1876035) (lf 105563586494608) (lf 105563586494608)) (lf 103366643826858) (lf 893029) (lf 3506497)) (node (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (lf 1876173) (lf 110016824868412175078228012) (lf 3309933)) (node (lf 62125695688721) (lf 44535523139599) (lf 136905641320629) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 13087506460) (lf 1204363) (lf 1204363)) (lf 132503030800529) (lf 114912656949392) (lf 13872528070710125199416)) (node (node (lf 99516071190675) (lf 12214517814) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 51133398212635) (lf 3375385)) (node (node (lf 1026919682631073954) (lf 15704342606) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 139101174472891) (lf 1908841) (lf 3424597)) (node (lf 129205167022219) (lf 5973352521) (lf 13577380161132188991568) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 12483584058) (lf 22541666230281) (lf 22541666230281)) (lf 92487031319405306755432466) (lf 5973385299) (lf 14020102025498824900700)) (node (node (lf 48929945346057) (lf 12483076154) (lf 48929945346057) (lf 48929945346057)) (lf 136901614297269) (lf 6241755165) (lf 3359023)) (node (node (lf 127005875314855) (lf 15435874394) (lf 127005875314855) (lf 127005875314855)) (lf 11806492703664571351088) (lf 136905372803273) (lf 3318163)) (node (lf 11611234445) (lf 1663051) (lf 64329148424243) (lf 3473791))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 1482805) (lf 16443482325) (lf 1056893)) (node (node (lf 14832607389) (lf 128655746220096) (lf 14832607389) (lf 14832607389)) (lf 9150418326558640242840) (lf 1859683) (lf 3391803)) (node (node (lf 3825541129) (lf 16912449637) (lf 3825541129) (lf 3825541129)) (lf 1728707) (lf 129758144512170) (lf 3506535)) (node (lf 97318524510375) (lf 7315529805) (lf 66528306159701) (lf 128652524994576))) (node (node (node (lf 11879456905) (lf 11677581358) (lf 11879456905) (lf 11879456905)) (lf 9002857885867424759956) (lf 5973401625) (lf 3482023)) (node (node (lf 417827) (lf 15436636262) (lf 417827) (lf 417827)) (lf 1548349) (lf 1941733) (lf 3195205)) (node (node (lf 32438747488267) (lf 138555109113976) (lf 32438747488267) (lf 32438747488267)) (lf 47834058006599) (lf 132507057873069) (lf 3441009)) (node (lf 62126769446953) (lf 1504246261309030414) (lf 139104933028053) (lf 10201284632)))) (node (node (node (node (lf 1597587) (lf 10469810204) (lf 1597587) (lf 1597587)) (lf 8855301943827497320592) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 954862087250813074) (lf 126456051843126) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023607) (lf 1558296054712582170) (lf 3375389)) (node (node (lf 56628540153895) (lf 16912449614) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 66527500755017) (lf 3473751)) (node (lf 8633913991695749628042) (lf 5973286921) (lf 132507057856721) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 1597475) (lf 92918464454791) (lf 92918464454791)) (lf 102816485367955) (lf 6241853525) (lf 139104664527069)) (node (node (lf 14563877013) (lf 131953878499386) (lf 14563877013) (lf 14563877013)) (lf 101717107875993) (lf 139103053717661) (lf 3506479)) (node (node (lf 127005338427527) (lf 16643981402) (lf 127005338427527) (lf 127005338427527)) (lf 106115557171377) (lf 8855486620552901755048) (lf 3473761)) (node (lf 15906250925) (lf 58829979639883) (lf 1666395090623021106) (lf 85771570872336))) (node (node (node (lf 25839664226315) (lf 16107462768) (lf 25839664226315) (lf 25839664226315)) (lf 4094107701) (lf 48934106587207) (lf 8658034753)) (node (node (lf 1581213) (lf 138551351017536) (lf 1581213) (lf 1581213)) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3522875)) (node (node (lf 12416524455) (lf 133056342933606) (lf 12416524455) (lf 12416524455)) (lf 11953940565911115726914) (lf 68727060930667) (lf 3342697)) (node (lf 11745444006) (lf 14832738507) (lf 68727597867093) (lf 138548129792016))) (node (node (node (lf 3422724115) (lf 15369355310) (lf 3422724115) (lf 3422724115)) (lf 31339772698647) (lf 8120901705) (lf 3293449)) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (lf 68723839311931) (lf 1612345848116297798) (lf 3342661)) (node (lf 90067113590792198824411146) (lf 47834057990151) (lf 139104396091597) (lf 3539313)) (node (lf 132503030849709) (lf 5436465225) (lf 9298276040563618513076) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 133051376877596) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 30238247673863) (lf 136351656640566) (lf 30238247673863) (lf 30238247673863)) (lf 35737953542169) (lf 6241869901) (lf 3227941)) (node (node (lf 56628540137479) (lf 15435874390) (lf 56628540137479) (lf 56628540137479)) (lf 139101174472861) (lf 108807456308923179341512744) (lf 3359067)) (node (lf 4094042157) (lf 15638012103) (lf 132506990739664) (lf 3391869))) (node (node (node (lf 1138699) (lf 1335374) (lf 1138699) (lf 1138699)) (lf 133603213631667) (lf 7852433429) (lf 139104597410012)) (node (node (lf 32437539397643) (lf 12885450816) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184565) (lf 138553297830044) (lf 3359031)) (node (node (lf 8486285992611741450374) (lf 15704342629) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115490054320) (lf 59930565173291) (lf 3162467)) (node (lf 1433647) (lf 99740291233316286277107722) (lf 133605898215603) (lf 102264245534736))) (node (node (node (lf 43433863536651) (lf 16644333688) (lf 43433863536651) (lf 43433863536651)) (lf 12416622771) (lf 1540279456911474758) (lf 3162371)) (node (node (lf 10537345169) (lf 1597526) (lf 10537345169) (lf 10537345169)) (lf 1414163272303001626) (lf 8929278099347788546210) (lf 3375425)) (node (node (lf 15637815465) (lf 133056611369066) (lf 15637815465) (lf 15637815465)) (lf 1679561) (lf 68726792478765) (lf 3506539)) (node (lf 35737416622121) (lf 14027432077) (lf 112434676543674628493180980) (lf 95667712540696))) (node (node (node (lf 3422773267) (lf 133052584837166) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 136903762026649) (lf 3326223)) (node (node (lf 1417379) (lf 16644595832) (lf 1417379) (lf 1417379)) (lf 68723839311925) (lf 128108608643239) (lf 3162443)) (node (lf 96218878664843) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 3473779)) (node (lf 106114751783057) (lf 7583965261) (lf 2039929) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21a24b8c4e70acd 0x1f024b9c1e703e2 0x25ce4b987bb03ca 0x24544bac3f907d5) (w 0x3c427c497792ce 0xe8c1b5497981d6 0x25f63d4874692f7 0x1d2c4bfc7950d65)) (q (w 0x260e3d486de9303 0xcd44c2c6730dd1 0x26263ca8792930f 0x2636307898b8dc6) (w 0x1e543b7498f866a 0x136428149918f26 0x26563d486ae9327 0x1e4c4cbc7950e69))) (q (q (w 0x18444cdc4cb1333 0x267e288860c933b 0x19224d0c7b10c91 0x1e3c4d1c6750f4e) (w 0x269e3d4878e934b 0x1e9a4d4c2a70c21 0x26ae32487310f52 0x25f43c749ad8996)) (q (w 0x25f6288899f09ee 0x1f32366c7a90d99 0x1a8a4d7c955080e 0xd5c07e86f50e5e) (w 0x26ce4d286109363 0x13f44dac66f0e99 0x26e64d2899e936f 0x1aba4ddc78f0c1d)))) (q (q (q (w 0xd442a646af9306 0x56c29d49bd869a 0x27061ea897a937f 0x1e9c4e1c7a90ed9) (w 0x271e3248595138b 0x272633a87310995 0x1a7c4e5c78d0ec9 0x1bc24e6c0fd0ace)) (q (w 0x272e1ab85671396 0x75a342c73b0d09 0x46c0e349cf8316 0x274e0b382ea93a3) (w 0x1db24eac133050d 0x8fc17349d7932a 0x276e0f2833493b3 0x277649984a31039))) (q (q (w 0x7224efc4070995 0x11b44d649e182e2 0x2796069881293c7 0x11ec48c87ed0946) (w 0x279e26584c908da 0xcd4265860b0b29 0x27a636f87310eda 0x27ae07b82430031)) (q (w 0x1a6c35dc7990d75 0x9e2116c0fd045a 0x9ac2fe49ed852e 0x163c4e1874693df) (w 0x24cc0fb85a09387 0x74a4f8c5550aae 0x27d60c089f383ee 0x19024fbc25f0489))))) (q (q (q (q (w 0x1b7a4fcc1ad0362 0x27ee19882dd0d9a 0x72a4fec56b0b3d 0x14124ffc66f0d6a) (w 0x178c2e24a01826a 0x281615e810e9407 0x281e3cf87a10e65 0xc641744a098992)) (q (w 0x237c42180189417 0x283e33a879c941b 0x1b9c508c73b0e71 0x1c1250ac4c91427) (w 0x1cec3834a178ee6 0x286633686c28e0f 0x286e3cf87a10dc1 0x1cc450ec7a90e3d))) (q (q (w 0x288633886d4943f 0x1c9a511c7a10d9d 0x19744634a219442 0x238c4238018944b) (w 0x289e50e879c908f 0x62514ca150665 0x62515c8631206 0x62419c8c11066)) (q (w 0x1922417c8a7105e 0xb0c5024a2d8f5a 0x28be09a81d0940b 0x1b92518c66f0d69) (w 0x212c00c49ff93fe 0x1ea435f484b86d6 0x28ce4c586108d7f 0x9f451ac6bf0dbd)))) (q (q (q (w 0x19c633886c6946f 0x28e627784f10c7d 0x1c4251dc7950e29 0x28fe3c78a3d8f52) (w 0x29062ca86730eed 0x268c36f46e98dd2 0x62522c3331487 0x1eba415c88b1056)) (q (w 0x192435a8a478ee6 0x1ae2524c1cb0d6b 0x28ec3814a4b8ce6 0x223c14b8926949b) (w 0x4d41444a4f918a 0x223c236889e94a3 0x295651e873094a7 0x1e7a52bc4c908c6))) (q (q (w 0x56c0874a598f42 0x29764c1871094b7 0x1af252fc2bb0509 0x1996350822f0cca) (w 0x210e48e8843021d 0xb9a530c6ed06ad 0x1902531c0f501ee 0x2814532c4ef09e2)) (q (w 0x218c0874a0594c6 0x19ac352486392a2 0x5f4175466b81fa 0x298e2f186208d4b) (w 0x296a533c59511a1 0x188431184f10bce 0x13c42e14a5b81e6 0x29ae18782e894d3)))))) (q (q (q (q (q (w 0x1cc2536c9ab0991 0x29c60e58a6f932a 0x1542539ca130665 0x80419f4a758316) (w 0x29e651186c094ef 0x170a53dc27f05be 0x13642a74a7d8bc6 0x2a063d4870094ff)) (q (w 0x1e843904a838e62 0x1254542c7130e43 0x256c2928968950f 0x2a2e3a584fa9513) (w 0x2a2a546c5e30c39 0x149448f4a8b8cda 0x195446a4a8f9246 0x195444f4a918cba))) (q (q (w 0x1b0e4bf86c29527 0x24ba4bfc13503ad 0x2a5e4ab8a95882e 0x2a6617b82f51045) (w 0x6254dc3051489 0x6254ec82710da 0x256241fc8db107e 0x13c42e04a9f8caa)) (q (w 0x6240e94aa189d6 0x4fe079813e9547 0x168c2d083a50a71 0x49c0fc81d4954b) (w 0x2aa639d87b0954f 0x2aae32c865512cd 0x2ab627684f10c3d 0x1692557c23d0509)))) (q (q (q (w 0x1dc2558c3a30752 0x11b44404ab38cde 0x6e42a84ab590e2 0x4241674ab7835a) (w 0x78c19a4ab98206 0x2af63ca877c9577 0x1de255fc5b30da2 0x5845524ac18f52)) (q (w 0x2b160ae82129587 0x2b1e3198a1b0661 0x2b26448811b125d 0x2b2e3bd87a10d81) (w 0x1332507ca0f0ef1 0x19b43d144cd9332 0x1602336c7930c66 0x99c174458189de))) (q (q (w 0x29643c847a384be 0x2b3e36f8330959b 0x2b460e686c304f1 0x1a6c569c7990cbd) (w 0x5cc56ac0fd000a 0x143c307417382d6 0x2b662e7861095af 0x1dea56dc47b0c21)) (q (w 0x44427e4add8f42 0x1dec3d0874895bf 0x18c2570c5b709fa 0x36c3f64ae385de) (w 0x724357833295cb 0x198432f80048d5f 0x19862e685b48cbf 0x1ac2573c1ab0329))))) (q (q (q (q (w 0x2bae3678ae98f42 0x1ff2576c0d50f8d 0x4f2577c295052e 0x5c4440413d81e6) (w 0xa5c4344af19176 0xbbc4e94af390ca 0x19ce33986d695eb 0x2b6a36bc5cd0c65)) (q (w 0x11ec2668adb853a 0x3e427584dc899b 0x2bde366879c89bb 0xcd227ac4f504f1) (w 0x26643094af9852e 0x2bf62b5854e95f7 0xcd43b8866f0dc9 0x172c17786428cdf))) (q (q (w 0x2c06203859495ff 0x18fa581ca7904f1 0xa5c47f4b058ad6 0x89c2db4b079182) (w 0x2c2e22585f89613 0x190a51aca3504f5 0x2ba43bd4b0d84ca 0x2c3e2e586428ef7)) (q (w 0x1dcc3ae4b118936 0x18fa589c6d30ebb 0x74a58ac64504da 0x74a58bc1ad0366) (w 0x89c16f4b1982aa 0x2c760b885449637 0x1b0458fc7a10eb1 0x2c8e14e8ae49643)))) (q (q (q (w 0xcfa592c271149e 0x15543224b278562 0x1df43ca875a9653 0x2cae33982dc8efb) (w 0x722596c5270b3d 0x44428349d793ae 0x1d665748758965f 0x1912574c5550b3d)) (q (w 0x1e643854b31889e 0x1bfa599c6ed0e17 0x173448b46ff8f32 0x2cde1878642966b) (w 0x164a59cc5ef0c85 0x78c3e84b3b83b2 0x6fc0f28b3d90fa 0x2cf64b98b3c967f))) (q (q (w 0x1db25a0c5570c69 0xa7446a4b43947a 0x2d1e2ab8592968b 0x202a5a4c7950e95) (w 0x11241b54b4b85f6 0x269e4d38700969b 0x14e25a7c1090435 0x2d462cf85a302be)) (q (w 0x71a5a9c1b30649 0xe741b546c38d86 0x19d43bc85b096ab 0x188c13585fa8ceb) (w 0x11c430847798c3a 0x40c10b4b578b9a 0x97c16542178432 0x18840b085368433))))))) (q (q (q (q (q (q (w 0x6340eb4b598c3a 0x2d763ae854496b7 0x1ae24ebc9d70b25 0x1f7400c46b99482) (w 0x1dbc2ca47dd8fd2 0x1456986ec8edf 0x89456a46ed86ae 0x9b42fe4a41843e)) (q (w 0x13c43bc4ad38c76 0x133c2e14b5f8c3a 0x2d8e11f828896c3 0xbb25b2c50f0c3d) (w 0xc2c1754b67847e 0x2dae177864496d3 0x247a5b6c44b0c7d 0x3044094b6f8236))) (q (q (w 0x1b0c13f4b719232 0x136e27584da8d87 0x2dce327865d11ad 0x131a5bac39d0709) (w 0xd9425f4a7394e6 0x197453944bd897a 0x29ce39d8774897f 0x18825bbc44f0b81)) (q (w 0x220a5bcc61d02c2 0x199407e4b7b8c86 0x2df60d489b08ccb 0xa125bfc23f0b91) (w 0x17344d94b818466 0x2e164d584c69707 0x124c5c3c7210f55 0x193c2508b898c92)))) (q (q (q (w 0xec41dc86ec9717 0xe941cd850a971b 0x99c0dc810e971f 0x2e463108b790c7e) (w 0x2e4e32883050661 0x28ce32b8a330661 0x223a5cac65b0c91 0x16825cbc891082e)) (q (w 0x2a0c2614b99841a 0x2e762ab85409737 0x132a5cfc5250b49 0x2e8e2318ba194aa) (w 0x2e9620c84130dd9 0x7645d3c50f0b49 0x2ea615383350c26 0x2eae132826d05cd))) (q (q (w 0x144423d899b0c25 0x2eb625084969337 0x131a58ccb1903ad 0x2ebe24a8a1f943e) (w 0x1c9c2d8873b0f01 0x29ce53987389763 0x2ece28984030b1d 0xbac2d286390b05)) (q (w 0x4ec122810302aa 0x15cc2fe4bb584ca 0xa040878623176f 0x17241328bb5025e) (w 0xe6c21485050b82 0xe145ba8361073e 0x14ea5bac4d90a9e 0x17940878bb58ade))))) (q (q (q (q (w 0x18845da4bb98bda 0x110c11a8281021e 0xdac5dc85c10b86 0x21b42144bb582b6) (w 0x9945db810e9777 0x14ac5dd85c10b92 0x56c09d8bb506c2 0x21dc41385030a1a)) (q (w 0xf045ba84d910da 0x21dc41385530a9e 0xf0600784d910da 0x17240c785ed0489) (w 0x209c26c83c10b82 0x2a0c1f54b75801e 0x3643dd4a838996 0x2ede5418bb587f6))) (q (q (w 0x9ec338c6710e31 0x152c03680509777 0x21f42e087bb0b4a 0x172c28783f307f6) (w 0x2b6c30983eb12ea 0x1ea43ca878f0e06 0x28c23187110e2a 0xa74438837508e2)) (q (w 0x21945ba88790fbe 0xdd455a8bb680a3 0x2dd443c805110e2 0x9ea028c5ff10de) (w 0x2b6c2e585c5043a 0x1ea439d878f0d8e 0x28c23187110e32 0xa74438837508e2)))) (q (q (q (w 0x21945ba88790fbe 0x2ede2b5888280db 0x1d1a5dec21110d1 0x135c3a3c4f71392) (w 0x199c28b872f0e86 0x2940538005171a 0xfec5d183fb06ea 0xdd455a80d90f76)) (q (w 0x17fc028806d10e2 0x16a443a882510d6 0x219401f842d0a7a 0x21cc5ba886f10f2) (w 0x1b62b7810e80a3 0x18845bc8b5904be 0x21a4162810e9393 0x187c145827a977f))) (q (q (w 0x1b1c3a784f70a1e 0x219423187190e76 0x28c3ef4bc1843a 0x21c41ba8bc108fe) (w 0x171426789c908ce 0x21dc41385e50b82 0x21f25e0c87910ca 0x194c3258bb7976e)) (q (w 0x1c544cb84c69787 0x22045e18050932f 0x1465ba886f1782 0x2dd632c864f176d) (w 0x2e125e0c3f90b1d 0x14a42824bc58946 0x160c5e4c12f178f 0x61c2f685e9021e)))))) (q (q (q (q (q (w 0x209c26c83c10b82 0x132a0c3c36510ee 0xfe443e43c187ee 0x220c398856b0996) (w 0x2e143d384a10f52 0x119c4398bcb8c92 0x209c2f285c51392 0x61c5e6c86f10ee)) (q (w 0x2f2c437405180a2 0x2f2e24d8b84830f 0x2f3e55a818710e5 0x13da5e8c155027d) (w 0x2f3a5e9c74309ae 0x1922028cb7500a2 0x2f563d087ab8f56 0x2ad40c34bd78f3e))) (q (q (w 0x17042f288811786 0x146028854910e6 0x61e3248aa90e31 0x21bc2a4c37508c6) (w 0x119c23f87df0146 0x21c426c89c910f2 0x21dc2f285c10b8a 0x1ccc26349c9904e)) (q (w 0x18bc554c79f0f42 0x2f5c3174bd98942 0x2f762588b8497b7 0x6424e4c9c9179d) (w 0x17242a989eb0362 0xa0c5e885a497bf 0xa2c43e850f07e6 0x18444cf860d0986)))) (q (q (q (w 0x1e7c3d087910e66 0x21cc43c84a10c5e 0x17a44418881156a 0x9042e285cb0bca) (w 0x13645ba89c910ca 0x14400c855517be 0xf0a3c8c82710da 0xd943c889c990da)) (q (w 0xc64402405180a2 0x1e4625084a31106 0x2e125bdc4a116f6 0x126c5bd4bd18942) (w 0x131c539858e96f7 0x1bde37b835697bf 0x132c25083f9176d 0x2ede3d48731098e))) (q (q (w 0x2f1a5e6cbcd179d 0x4c608785830262 0x140c5e3c02b0a09 0x17a409881031772) (w 0xd9426c85c10bda 0x4c45ba8bcc8263 0x14643b882700a2 0x4c63248a470e99)) (q (w 0x1b65bc806d16b1 0x19223a6ca1b0c69 0x291e3b98a1b8f5e 0x2e8a4e1c9c309ed) (w 0x12845364b758146 0x14441fc89c29773 0x1c6639d8718979b 0x6425e7c18f13d5))))) (q (q (q (q (w 0xfaa5f0c245001e 0x19cc3d94be387e6 0x163a5f2c64905c6 0x21f4288899f1322) (w 0x26145c9499190f2 0x1bac3644be78e7a 0x192413d87b30d93 0x2fae051829d17d3)) (q (w 0xb7a5f6c2bb0c41 0xfe44c84bef85f6 0x83419f499190fa 0x2fce364827e97e3) (w 0x13225fac64f1105 0x2fe64378bf787f2 0x164a5fdc467098d 0x172c5ed4bfd87f2))) (q (q (w 0x2ffe441864d0b82 0x1ec412f8b95177d 0x1ce4287873b0c3e 0x2d6423384c317be) (w 0x1ec643e8877104e 0x22042888ab517bd 0x16ec43783f90f62 0x21e443e864d17fe)) (q (w 0x15d42aa88830942 0x1441b585710ada 0x2fe23d8c87710da 0x18bc3cf87a10e66) (w 0x12843d885c50b96 0x15b443e864d0aaa 0x1441b585711106 0x270a3cfc87710da)))) (q (q (q (w 0x1e7c43947a18a1e 0x4bc5e78be08f3f 0x14b428185050056 0x154c132810f0bfa) (w 0x1e7c26c85c10b92 0xdac1ec85710aea 0x21b443b882700a2 0x1e7e23384c280a3)) (q (w 0x117a3d8ca090c69 0xfe41ba858f1686 0x1cdc26549c38cb2 0x1dc62c787710ee6) (w 0xdd422f8bb70e21 0x2e8422f4a0990de 0x135c3d04b4387f2 0x1cbc16487430c46))) (q (q (w 0xd5c2f386f5021e 0x11bc2348b590fbe 0x271432447a188d6 0x119c3d08ab4938b) (w 0x21bc1fc83751686 0x209443583c50aea 0x16a443b8875104e 0x14420885550a7a)) (q (w 0x21c443e865910f2 0x14444e1886e8f43 0x111c5ac8881156a 0x21c43d0836b0886) (w 0x10442aa886d10ee 0x1e8643e887900a2 0xa1a4e1c51109ed 0x11bc5c24b4382ba)))))))) (q (q (q (q (q (q (q (w 0x1b416087df1743 0x111c22188270c42 0x15ac44184a110e2 0x1e842b6836b10e6) (w 0x2ede028887710da 0x10445db8ab51411 0x21e4028887110e6 0x188415f806c9413)) (q (w 0x2f0c328888110d2 0xdac22184471412 0x1e842b5856d1106 0x1444368877104e) (w 0x14140ab862280db 0x15d408747a18a5a 0x282622385e706d6 0x2ede26c87a10c42))) (q (q (w 0x14125dfc1910aa5 0x170a5e7c52d025e 0x190a5f0c5e7046a 0xdac22184451722) (w 0xd5a5c8c5710bc6 0x1e8450446f18de2 0x144233806d09b2 0x2826413887710da)) (q (w 0x220c2aa85cb17b1 0x21dc43680511722 0x287c2494bd9904e 0x6c42a983af143f) (w 0x21c21483650b06 0x13642088bd90b86 0x2e4444184a100da 0x209c43b886d00a2)))) (q (q (q (w 0xaec17589f697b3 0x6e4438846f0fbe 0x97c043810f0362 0x28243d08bb70b86) (w 0x1b426c8bd908ce 0x209c43b886d00a2 0xac1c24a0990e6 0x14325dbc5030a0a)) (q (w 0x163a4dfc503137e 0x21bc5db83f90a1e 0x117c38887a90eda 0x15544368871156a) (w 0xdb443e80510822 0x1b426c8a09137e 0x2f543674a0990ee 0x18725eac2e10d9f))) (q (q (w 0xf0c5df4bd98a4a 0xe1409d850c977f 0x8d411c8bbf000e 0x13645db8529021e) (w 0x15b41b584470b86 0x21dc4138a090ade 0x1b426c805110da 0x22045c88bf480db)) (q (w 0x21dc413806d1786 0xa1a028c05110da 0x26ac261406d856a 0x2e462f1863e9413) (w 0x2efe0b383af0aa1 0x11925e1c4671709 0x47c5d28b8d014a 0x1cbc3a184d709fa))))) (q (q (q (q (w 0x11a41dc83570dea 0x1c14261897508d6 0x1dcc39887150e96 0x1eb43d787a90f2a) (w 0x1ebe1fc83750f4e 0x144c5e9c72f17a5 0x7c0028ba50cce 0x117c23183b90832)) (q (w 0x1c04388897507de 0x1cc439d87a90e9e 0xfe41ba84c30e72 0x2fe60ad853697eb) (w 0xaec1438bff8c46 0x179c11a85c49803 0x21943d78b949807 0x300443a882510d6))) (q (q (w 0x11bc3ef80db10d2 0x21ac2508bf508ce 0x21e443b8875104a 0x1ebe437887110fa) (w 0xdac1e2853d0b52 0x21f432c887710da 0x2fd44374b9590e6 0x2d6424d846710e6)) (q (w 0x2e5444185e31722 0x2094435865910e2 0x14429e85a910ea 0x21b41b583c510f2) (w 0xd5a5cac87d10ee 0x1cbc1b88bf58dea 0x3f426786a309ee 0x175c2ec814b0b82)))) (q (q (q (w 0x267c30985950b96 0x1cec3cb874f0eea 0x2f7c26185630e72 0x175e1fc85110ca6) (w 0x17042e482650bf9 0x1e540d1876e8eeb 0x26443b187930ace 0x1cfc2e587990c1a)) (q (w 0x21ac26784d70b82 0x14f42d48875104a 0xfe443c85110ca6 0x194c3a3456790fa) (w 0x21f41fc88790a22 0x21bc1ba85670edf 0x1e4e0d189ca8acf 0x21ba3cbc9990c19))) (q (q (w 0x209443584a10bae 0x22041e2887910ea 0xf1443c8ab50ace 0x2e54438888110fa) (w 0x21cc43b886d06d6 0x13f40a485228acf 0x14c4087414989ee 0xf6c1308ab70b3e)) (q (w 0x2e442e2864107ae 0x2f4c37a49918bc6 0x104c2cf83570a1e 0x130c22f83f307ee) (w 0x1e5439887150e96 0xdd43d387ad0f52 0x21d4412886b0c92 0x193c1e2853d0b52)))))) (q (q (q (q (q (w 0xdac4c888830942 0x209c43b805110da 0x4c40a4471590e2 0x1cbc3a1875509ae) (w 0x11ac23483570dea 0x21bc43883750e2a 0x21d4412886b0c9e 0xf1443c853d0b52)) (q (w 0x264444185ff0b0a 0x144436836b0ace 0x2e3237ac82710ee 0x145c01284190826) (w 0x13dc27e83eb08be 0x1ea43a787010e22 0x295c39c87310e76 0x1c061ba86550986))) (q (q (w 0x28cc145828515e5 0x172c2dd82ef10d2 0x201431f8645063e 0x1c0425084a31106) (w 0x15342678871156a 0xfcc1ea83db10de 0x21ac37a888116a2 0x21e40288875104a)) (q (w 0x159c43b886d06d6 0x1bd659983568acf 0x1c9a2b3c56710e5 0x126c26447118e76) (w 0x1c1652387048e2b 0xfe41d88b9b12e9 0x119c43787af06ea 0x16a443b887d16b2)))) (q (q (q (w 0x128443885e510f2 0x18741f9879e8e4f 0x1d2c27b850f0b3e 0x1eb43d487950e62) (w 0x21bc1ba86490f4e 0x133c028853d0e4e 0x21c42b385e50b82 0x1c7a393c4a110f2)) (q (w 0x30424b83311306 0xc7443383af10d2 0x43c1458317156e 0x9845bc8621100a) (w 0x126c22484b705de 0x1c9c4418b910c82 0x17140288877104e 0x21a238fc5670bca))) (q (q (w 0x2de4087865d063a 0x2e44320844904c2 0x21dc413864f1106 0x21ca393c5e50b8a) (w 0x159c02887270e3e 0x25d44d3899e8e3f 0x1ce62b08bde8e4f 0x131a367c6cf05bd)) (q (w 0x13c1e1474b97ce 0x1ce23cfc54f0a9a 0x175e28885d707f2 0x175c5e6862912f9) (w 0x133c3b745d786ea 0x1ce643c83750b82 0x126c250863f1105 0x209443587010edf))))) (q (q (q (q (w 0x143c3a3470190ea 0x21ca3a3c8790b42 0x1ce45a883f30e02 0x21e443b886f156a) (w 0x170426788711102 0x1532380c0510e3e 0x1c9c2678739875e 0x2a0a2ebc3750bae)) (q (w 0x43a393c54d075e 0x133c3a3820f0412 0x2d441f9840f0e4e 0x21bc1ba85d710fa) (w 0x21d4413882510d6 0x220c55a887910ee 0x1c042e585ed0bd2 0xd94440865510e2))) (q (q (w 0x159e38f80510ace 0x12522ebc49b14d9 0x16822f6c649170e 0xdd41f547018a1e) (w 0x1c9e1ba89748e3f 0x1d1e17281ad0321 0x2edc55a850f0c19 0x27223d3c88110da)) (q (w 0x153453f8365009e 0x1ea62b3805109b2 0xbdc16e8af70c65 0x61419f886710d2) (w 0x14b430b810f0356 0x172c0b38877104e 0x12845db8265043a 0x170432288830eea)))) (q (q (q (w 0x29fc2e4804f0e8e 0xdac43983d7104e 0x153443b886d0f52 0x1d1e2b3805109b2) (w 0x220a3d4c5250b3d 0x195432788810bc6 0x159c26c85c10e8e 0x1d1e14a83348acf)) (q (w 0x18823d6c2e110cd 0xd4426e47af856a 0x136e07c84da89bb 0x4ea125c0f70495) (w 0xd3c214413b81e6 0x17e627885f88853 0x137a2fdc4f10bf5 0xd2c1c144df81f2))) (q (q (w 0xe161a583848707 0x642124c0f70491 0x3d40ca419181ea 0x64e07a8192832b) (w 0x109a1e1c34d0785 0xd3c2154427869e 0x50607981408857 0x17da126c0f70499)) (q (w 0x3dc12345f789e2 0x91607b8244848f 0x17f2413c4f113dd 0x3d40cb45fd89e2) (w 0x15fe277857e832f 0x14da4bec34d1381 0x13b429d453789da 0x160e27785828a77))))))) (q (q (q (q (q (q (w 0x27da29cc4ed0a71 0xcac59e498381ee 0x269e2788b0a9323 0x2b4a4e0c0f515cd) (w 0x3b40bc49c9889e 0x267e329899e82f3 0x177a28fc4e50a3d 0xd0c1c045df89d2)) (q (w 0xefe1a283be8703 0x14820bdc0ed02f5 0x1394291452189ca 0x178627485e08a47) (w 0x176a2eec4e90bb9 0x3bc11745db89d2 0x4860758120845f 0x15922b4c4e70ad1))) (q (q (w 0xd1c211456589ce 0x107e1a3841e8847 0x5da210c3470841 0x3ac092417781da) (w 0x48e0758122824b 0xdf21bfc34306fd 0x3c426a437d8686 0x134e07884d289ab)) (q (w 0x2b6a26bc0f109ad 0x19644ef49cb8caa 0x27be592892693bf 0x1332116c0ef0459) (w 0x3b40b944cd8caa 0x27de1a28b8c82e7 0x2a6a519c3471749 0x19544cd4a478ca2)))) (q (q (q (w 0x295e2378b749337 0x124f4c65713d1 0x19a400246678cce 0x1633180048cd3) (w 0x3f2331c69b01f9 0x1a7c07e469b8d3a 0x1a7e35080fc8d3b 0xd5a07ec6a301f9)) (q (w 0x1bcc1ab46a18dde 0x1106387844086af 0x1102324c7b30c91 0x1dcc34144418f2a) (w 0x1a4639d86908d07 0x1a1a34cc73b0d31 0x1bac34946878dd6 0x1a8e3cc873e8d27))) (q (q (w 0x19f2375c7990df1 0x1e64344467d8f32 0x1a9e3cc86a68d13 0x1a6a355c7990d55) (w 0x1e6c350469b8f36 0x163c680048d43 0x1bc234ec78d0d39 0x1dac3a046ef8f1a)) (q (w 0x1a7e3b5869e8de3 0x19da1abc76b06ad 0x1cbc33d46778e5e 0x1a2e397868a8cf7) (w 0x1cb2379c72f0e19 0x1cbc33346f98e5e 0x1c363978bf48ccf 0x19fa33cc6dd0cf1))))) (q (q (q (q (w 0x1b74346467f8dba 0x1aa636e86a88d1b 0x19a236dc6dd0db5 0x3cc00c46698dba) (w 0x406080801881e7 0x6207cc0f90031 0x3d400c40e981d2 0x3de07b801881eb)) (q (w 0x6207fc0ff0031 0x212400c46dd9072 0x1cb642780188e1f 0x62397c85b0031) (w 0x200c00c473b90ae 0x1d0642f80188e7f 0x623b5c8530031 0x2c08740198f72))) (q (q (w 0x46008810e8017 0x43a00ac015021d 0xd2426a410f9076 0x134e1a484d289ab) (w 0x135226bc34909ad 0x138c26944d589c6 0x135e27184d689a7 0x137a3b9c35109b5)) (q (w 0x13c44e444df89d6 0x3e61a880f88f1b 0x1b72074c83701d1 0x23a438746dd8682) (w 0x43e475810e8e1f 0x1cba396c8ef0e59 0x23dc39d472f91f6 0x1cfe407873e8e77)))) (q (q (q (w 0x1daa3a0c8ff0e81 0x1f0c00c476b91e6 0x1e561878a048033 0x2f423ccc65513cd) (w 0xedc38f479b8c9e 0x1ee60608bee8f67 0x200e008800b01ed 0x2e22407c2f50661)) (q (w 0x21c2e14837876e 0xf842d148398852 0x21261c789b09077 0x145e28b85191361) (w 0x164a427c9850665 0x4441434853938a 0x184451f846090af 0x217e52683f090b7))) (q (q (w 0x1722474c44516ed 0x5da223c5c3088e 0x2984356865f0186 0xdbc0ce83d30e1a) (w 0x124c24c804306ee 0xfb41f585410a8e 0x268450b875d0e22 0x209443588751436)) (q (w 0x6e42bf46ad876e 0xc0c33548eb8c86 0x18d451384969393 0x279e17d84a70182) (w 0x1bb2502c5e517b1 0xcd2513c37706de 0x1d341994a839486 0x135433487448e9b)))))) (q (q (q (q (q (w 0x2b4e38283ec9537 0x2a7256dc14d0cd5 0x2a7600880150016 0x874573c4110b89) (w 0x2c2e10e8b6095ef 0x1d32592c2410509 0x167c2d2855503b2 0xc3c322474d8a4a)) (q (w 0x2cf62ab88529667 0xde602d837907dd 0xcc25a8c36d07d5 0x28c42d4b59930a) (w 0xafc1628a9c90b7 0x290c1984b6190ee 0x2cee2aa8b3a96eb 0xcfa5bbc2ef1489))) (q (q (w 0x28c2304b878516 0x216e14e885a9713 0x27da336c66d0c21 0x1c343aa4b8d86de) (w 0xcc457f8610972b 0x1c6c51e89850f1e 0x159438687669737 0x1a6c3a9851e8acb)) (q (w 0x15043ae87168a3f 0xedc1ba84d108be 0x17344414ba5882e 0x158c2b089b0979b) (w 0x2f462ab858e8ac7 0x23ae2f788eb0c7d 0x16825e9c525176d 0x172c3104bdf8ade)))) (q (q (q (w 0x2fbe17b8a4497cf 0x1912374c6e90669 0x2af43914bf584da 0x2ec65d884929803) (w 0xfb41bb80431465 0xedc356854712ea 0x2c7c1fc882510ea 0x1ab64d087070f56)) (q (w 0xcca602c3d70a99 0x289a603c5a103b2 0x104416f845f0186 0x133c22385c1043a) (w 0x15142a0836b02ea 0x15542bb886705de 0x10f43b78b7b0c86 0x21dc436849b093e))) (q (q (w 0x172c412886b10ea 0x6742b44a27876e 0x1d942a38b7b8a82 0xfd42e086ef099e) (w 0x130c208841307ee 0x2c7c5088a270926 0x26843398a3b0e42 0xedc3248a2d0f56)) (q (w 0x1614441886b10ea 0x28442654a278b96 0x301e6038c098dce 0x301a54ec8771539) (w 0x2a74294859f07e6 0xbbc18f832310d2 0x15dc3b786450bd6 0x301e25188050936))))) (q (q (q (q (w 0x1912210c6f50841 0x19a237ac49b0f22 0x151424c804700f2 0xf942614791876e) (w 0x1c84508845f0926 0x28b43d589a11476 0xe0601183809817 0x30361fc83ed12ea)) (q (w 0x302a504c3f91411 0xcc44344c0f882e 0x8c33486fc9823 0xfb4606841d0082) (w 0xfe4249849712ea 0x12dc25c836a8dfb 0x124a609c645181b 0x104460ac54d075e))) (q (q (w 0x1da260bc56709b2 0x11245b64c198cd6 0x306e1048a9c96db 0x37c434897313d1) (w 0x11ec40287df01c2 0x307626484cb0946 0x307260fc14501f9 0xfe44d089a31422)) (q (w 0x2ed42644c1d9102 0x284423d87df176b 0x30865c288811342 0x2012611c4cf0b65) (w 0x11ec3ef84a301a6 0x2ef2612cc211102 0x21ea5dec5a31752 0x21ac2aa856b0f22)))) (q (q (q (w 0x2ef43ef4791904a 0xfcc1fd87bb01be 0xdbc37b87910996 0x105c230845f06ee) (w 0x26144c48b1f10e2 0x1eac38c87111422 0x21d44d08649145a 0x127424f888110d6)) (q (w 0x128444184a3100a 0x309460e887d1842 0x2ef61fc8a6c8f23 0x167a60ec35f0f3d) (w 0x1682610c39f0736 0xfaa613c5a3074a 0x305a1c0c3ed0702 0x305e43684d9183a))) (q (q (w 0x2e1260ec2110b49 0x1041f84ab5956a 0x944fb865f092e 0x1d0c26b846309fa) (w 0x130c1fa870d14c2 0x2d2439087071422 0x28b43d589a11476 0xdd460584130832)) (q (w 0x7c1f84c2990f2 0x131a615c37708c6 0x21ea616c75f1422 0x13642a64c2f9326) (w 0x184c12c85de9863 0x30d6097850a9867 0x25d2619cc330c19 0x30ba61bc45f0916))))))))) (q (q (q (q (q (q (q (q (w 0x21fc43c84d50d5a 0x21ac43a870d0e86 0x1e1c619850f06ea 0x30dc1b6836f06ae) (w 0x268451d89890e0e 0x127c4358875145a 0x1e9a356c49d0942 0x1d0c3868387144e)) (q (w 0xedc2a084cf09aa 0x21d42aa856b10f6 0x220c24e849f10d6 0x21f443c887f0942) (w 0x2ad461288710d5a 0x28b44c488810f22 0x30d23d3c7ab163e 0xdac2948af31842))) (q (q (w 0x172c2f48a9d1366 0x1dbc191831f0642 0x21dc43687a70c8a 0x301c25188050936) (w 0x21e4250888310fe 0x309443886ad10fa 0x1dbe4408791156a 0x15542b5854510f5)) (q (w 0x1bd417787ac8f4f 0x28cc02187a70c8a 0x30ac1f583f107ee 0x1c1c22f848b091a) (w 0x26843398a3b163e 0xdd43248a2d0f56 0x21c4356887d0ede 0x126c440882510ea)))) (q (q (q (w 0x2ad42508883093e 0x170a246cc250f22 0x4bc14346ad8bd6 0xf341e483ea8edf) (w 0x11400f86688f23 0x108a3d3c3ef07d6 0x108e22f846300fa 0x2a723d6c3f70e19)) (q (w 0x1cac25a4a278642 0x10442e0472b8dde 0x2bce1fc89ac956b 0xfbc1f58045077d) (w 0x301e1fc84ca877f 0x163c2ca83d30f25 0x21ca612c5110f27 0x19ac3ab448d891a))) (q (q (w 0x2aa65548632985f 0xfb25accb590e79 0xe7c2824c35875e 0xc3c175439f8a1a) (w 0x30ee17a84be9873 0x1e7a61ec4b1098d 0x30fe26c8c3107ae 0xbb417582610491)) (q (w 0xe8c1d489fc9883 0x31165eb86329887 0x117a2c4c5890c1d 0x104422f4c4786ea) (w 0x181e30386329893 0xa0a625c18505d5 0x2bfc1984c4d847e 0x19ac3c54c4f9366))))) (q (q (q (q (w 0x314e0a6852098a3 0x187a62ac28b0661 0x18cc1458c578b96 0x1ccc4c28a590662) (w 0x1d341f984c90e7a 0x1bfc530474d8a4a 0x2e5429043bf877e 0x316615a833e8dff)) (q (w 0x1ec625882fb0f61 0x18fa62dc02b0275 0x316c2814c5d8aee 0x97c1254c5b8a0a) (w 0x4e462fc289050e 0xa2c233862098c3 0x31961988b8518c7 0x187a633c28b0669))) (q (q (w 0x14bc1b54c698516 0x12a423484c298d7 0x140c1ce8bb698db 0x319e4c28c6698df) (w 0x31c6240847f06d5 0x25ee22483db12f5 0x31ce1b0852f0ef1 0x188c0d9815d1539)) (q (w 0x149432285a10be2 0x2a7263ac56b160a 0xb2454e4c7784ce 0x143c30e86230be2) (w 0x11bc23587df0f26 0x21d426484cb086e 0x2bca63cc62710d6 0x213c4344c7b88ce)))) (q (q (q (w 0x2a742658b990e7a 0xbbc0ec81b307e6 0x19142d0859f0be2 0x119c2b58b050a4a) (w 0x31f61638622909f 0xcd454e820710d1 0xa2c61381d902ba 0x320617b833098ff)) (q (w 0xcca37fc14d0dfd 0xabc30f4c8385ee 0x10c437b4c858be2 0x15cc18b8644990f) (w 0x322e18986429913 0xe943bc4c8d8be2 0x1aac0bb477986c2 0x2af42d841778cc6))) (q (q (w 0x1cc45da4c8f945a 0x303c23787df1346 0x220c43f88730942 0x32465fb887c976b) (w 0xddc1fc87a708c9 0x1fc5ec89f710fa 0x134c2d885b70b96 0x1bdc20b882509e6)) (q (w 0x21d41d8870d0e86 0xabc31047a790d6 0x2ed65da88709927 0x191264ac7a11539) (w 0x2ec264bc5730646 0x6ac2678551075e 0x5741ed8a9d0f3e 0x188c4fe85cb0be2)))))) (q (q (q (q (q (w 0x14945ec85a10936 0x105c436856b18ea 0x201464b8c7898eb 0xfe429e849b0946) (w 0x1e9a63acc7510fa 0x1254249846b08d2 0x1c4455e8c75181e 0x1cc43b687070e32)) (q (w 0x105c4d189a1145a 0x14f443f8873091a 0x2de451347a7976a 0x1e9c4384a278c86) (w 0x321415c8a9c8f4f 0x15cc2c7850f0c46 0xae43114c0f8aaa 0x188a63cc52d18eb))) (q (q (w 0x15ac29885a102ba 0x94c27a85b29933 0x21a40f5833101fa 0x143c311828b058a) (w 0x164c2c788650e1a 0x21d42aa8c0f1766 0x21f40a1882510d6 0x5e417044f59932)) (q (w 0x1d8c1dc848f0d56 0x163c1b8897112ea 0x7ac311850f0f26 0x21d419883330516) (w 0xfe424e849f10d6 0x219c177831f10d2 0xfe427a86f50c8a 0x17c454e8c9910fa)))) (q (q (q (w 0x201464b8a270b96 0x126c24f849d0946 0x2ed424686270a7a 0x1c1c4d1876d0dbe) (w 0x28b455e8a191342 0x21fc43987ab1446 0x2a720bcc7a710f2 0x2c140d5848f8be2)) (q (w 0x153c1ea83d70b46 0x15ac64c854d0f3e 0x1cc40bc8c9110da 0x2ed43d384dd1346) (w 0xbbc6084179891a 0x20dc20b887089eb 0x12843c9c87b10fe 0x1e7e0bc888310e6))) (q (q (w 0x1e9e19083231539 0x126c25188050c8a 0x105c1c586fc944f 0x155451388371412) (w 0x21f41fc89750b1e 0x21ac27985250a5a 0x1e7c1db848d104a 0x1c1c4d1876d0a1e)) (q (w 0x5e443d89a10e22 0x21c237ec87f10e6 0x21e426884f706ea 0x21fc5168b490dfa) (w 0x1bf6287817910f6 0x1bfa5dac5791929 0x25d42c9858f071a 0x15545da887d07f2))))) (q (q (q (q (w 0x13cc2ff886b10ea 0x140c1f98b508dff 0x55c2844b518b3e 0x21f44ba836d144e) (w 0x188c2f886ff16a2 0x142624e849f0c3a 0x89c43282b51821 0x172c14585b305aa)) (q (w 0x1bd4433861d0c46 0x13442a085470aaa 0x2af458f850910f2 0x1eac36f876d0e0e) (w 0x21fc4d189a1145a 0x21ec1db886d09be 0x12343cf887302f2 0x5e43c945098dfa))) (q (q (w 0x1e6a0bcc50910e6 0x21cc0bc850988ce 0x1bf627f82868deb 0x155440287a70c8d) (w 0x28242c7849b0946 0x268c43e876d07f2 0x143c30a85250a5a 0x220c0bc846710e6)) (q (w 0x5e237fc48d0dea 0x25ec427479398f6 0x21b43c9887d13fa 0x1bfc0bc848d10ee) (w 0x5e237ac6f51106 0x21b426f86ff18de 0xfcc2d246f58dea 0x1e4e05289f68dff)))) (q (q (q (w 0x21c43cfc417188d 0x1bd443c89a10e32 0x5e443f887308ce 0x61e0c3879e82f3) (w 0x1bd643684d918dd 0x1eea427c5e71925 0xfcc1fd85a30412 0x14461f8b9090cf)) (q (w 0x169a513c86d0a56 0x1e9c4024b518412 0x1e9e24d84a30c86 0xba2402c1b90c85) (w 0xe1c6144bb5847e 0x21d429e85670dea 0x5e42d4882510d6 0xe1e2338c0b0822))) (q (q (w 0x17025e8c3f917a1 0x21e426d83751892 0x303e28488729817 0x30462f382390b89) (w 0x13da607cc0f1105 0x170c38b84cf136a 0x10a41ba808708be 0x159c43c84110886)) (q (w 0x119c28783a9144e 0x30da513c8710bc6 0x26841c387070e32 0x1bd443c837508ce) (w 0x5e42468c0f144e 0x2c1443e46f590e2 0x289c1c386f50936 0x5e4607848d0bc6))))))) (q (q (q (q (q (q (w 0x28221c3c87310e2 0x1494296887d0f4e 0x303c24685e308ce 0xb1427a46f582f2) (w 0x2f0c24d87a70c86 0x178c37a861f0516 0x1b7c0bc8c0f091a 0x1c644388c0b1346)) (q (w 0x178c233886d1342 0xe1c0bc8c0f091a 0xfcc574438790e6 0x1cc43ce84c30c5e) (w 0x172c4d184f58942 0x282443e852517b2 0x1bd62508387091a 0x163c43d8555182d))) (q (q (w 0x1db438883f917a2 0x14944d189a110fa 0x12840bc848d0a1e 0x289e5ec8c908f4f) (w 0x10841fb838b07d5 0x15745d6842f0102 0x305c43d83b7106e 0x289c2e5862f0aaa)) (q (w 0x1cc43ce87070e22 0x21ac43a89a31342 0xe1c24681790b52 0x20da37ac6f50942) (w 0x136e43d84db156a 0x268c39884a11921 0xf942644a279106 0xebc2a684cf09ee)))) (q (q (q (w 0x159c02884110926 0x21b4513852f09b6 0x1cc4250848d02f2 0x2d244d087111346) (w 0x220c37a8879145a 0x16e460a40518a1e 0x2ee237ac5670822 0x10bc040842107ee)) (q (w 0x21ec1db8837175a 0x14bc1b583c50dea 0x18bc2aa8bf710fa 0x21b402885cb0bca) (w 0x16a4435887510ee 0x1cc4250848d02f2 0x268438889a30f3a 0x2fda028c8830f36))) (q (q (w 0x220c4d184a10e62 0x128463f86f4944f 0x2ad60bc848d0bce 0xfac217838b0841) (w 0x57460d4ae98986 0xfcc1fd85a70f76 0x15745d6808115d2 0x2ad443d83b7106e)) (q (w 0x18bc2aa8a2710fa 0x187431185cb0bce 0x1e74383871100a2 0x268c4d086df0e62) (w 0x5e42d4886b10ea 0x220c2508387091a 0x11a41d8870c80a3 0x104422f849308d6))))) (q (q (q (q (w 0x14f426b85c10e86 0x1bb2513c4cf0b52 0xfdc1fa80410042 0x2eb41f884130832) (w 0x12841db88370f66 0xdd44d087110e0e 0x324429786f48827 0x289c2e5862f0aaa)) (q (w 0x13dc27d841310f6 0x1c643888b4906ea 0x28b443c87310f3a 0x143c3d389a31342) (w 0x5e4412886b10ea 0x1232209c4a1091a 0x158a376c3870c3a 0x21a427b82ff0a2a))) (q (q (w 0x1f7c3a182c709ae 0x31b4235846f0e1a 0x21f41fc8a090ac2 0x21ac43a8623156a) (w 0xe1c24685a9104a 0x28b45a487310dbe 0x21e41ba853d0c66 0x18bc2aa8179182e)) (q (w 0x1e7420986ed0b96 0x268438884a11346 0x167c22b8be28ac7 0x1e74317855509ea) (w 0x20dc2ab887d0942 0x18bc2b1887b076e 0x1e7438386ed0b96 0x104c25089a31342)))) (q (q (q (w 0x146439888300a2 0x136a209c5790c81 0x2ef443e852510da 0x5e41c385e30c3a) (w 0x31da26dc48d00a2 0x13d62b5864110ce 0x132427a84db10e5 0x2de45de887d1356)) (q (w 0xe1c02885e30c42 0x31da26dc48d02f2 0x126c5c886430372 0x178c5bc862109b6) (w 0x12340bc838700a2 0x5e641c85c080a3 0xcfa1c3c0790ccd 0x8fc142448d8616))) (q (q (w 0x13d60af853689b7 0x6422b1c56d06d5 0x17cc31046ed8362 0x14c4292813e8deb) (w 0x16dc12a85e08f4f 0x17bc1b548398b62 0x21d62b9864090cf 0x168a43cc4d31071)) (q (w 0x2e22513c56f0412 0x23ac1b54ab588de 0x2ba6539859291d7 0x118422f802706fd) (w 0x19d6267867486ff 0x1bea4ccc999098d 0xc6c54e46fb8d42 0xd8425d4b89863a)))))) (q (q (q (q (q (w 0x7ac0f7866a975b 0x146408b84f89787 0x2f8e18782e68a33 0x190a605c5af04f5) (w 0x9441164c0f9712 0x1c343c485dc845b 0x2d361eb8b4c982b 0x30522eecc510bb9)) (q (w 0x18bc1ff825d0872 0x17942e04c178c6a 0x30a622184829837 0xdaa61bc07f0cbd) (w 0x30fe2b58c4316da 0x16924c3c9870e79 0x9841224c4382ba 0x31462948b989893))) (q (q (w 0x1e22028c05110dd 0x11b42654c6d8e1a 0x30de0208c3698ef 0x188a3cbc7970995) (w 0x26b263dc52d0592 0xd942bf4c7f87e6 0x184c2c683349923 0x28444c486df0996)) (q (w 0x16364d08a2d1346 0x101c4ef8a730b29 0x324e20b846094e7 0xba264ac41708bd) (w 0x288417049eb93d6 0x3276051827c9937 0x184a64fc6370c39 0x1aec11749a5934a)))) (q (q (q (w 0x32862f886208d77 0x303e2988615181d 0x2e24651c5f10c85 0x16942bc820d153a) (w 0x1902607cc0f0b3e 0x18541b58b8907c2 0x21dc43683a90a62 0x2d8430f4ca58892)) (q (w 0x32942cf86370af2 0x220432e8869181e 0x220c32c887d0caa 0x15dc43346378c9e) (w 0x14c45c486450c86 0x219e43b886d0a5e 0x2d8454e85f10c49 0x167c2d28579041a))) (q (q (w 0x1904103848e981f 0xcfa247cb890b46 0x123c2bc859916c2 0x123e60785311712) (w 0x220432e88690c6e 0x220c32c887d0caa 0x2e645c446378c9e 0x112c30f4c0f8c8a)) (q (w 0x15dc2bc836b16c2 0xe8c4bd8867181e 0x1974434887710da 0x196443e86551102) (w 0x303e31b864f1106 0xf6c320844f06d5 0x165c29888671712 0x219e43b886d074a))))) (q (q (q (q (w 0x2e2454e85f10c81 0x21b62d08b99040e 0x2d843128639067d 0x219c436859b0af2) (w 0x19744348637181e 0x196443e86551102 0x187a31bc64f1106 0x8345b08a9d0be2)) (q (w 0x25ec30e486d840e 0x17ac32148778c7e 0x303e2f5864090fb 0x1d7a652c5970c7d) (w 0xf842cf4ca78e0e 0xb145c44ca986d6 0x219e43386430c4a 0x15dc2cf86150c7d))) (q (q (w 0x32ae16286229713 0x142656c6670f11 0x6dc32040518c6e 0x32be0ec833e8c6f) (w 0x187c658c44b0bf5 0x101c57489de9967 0x32d6136861e95d3 0x150a554c4b11551)) (q (w 0x30424a4cb782ce 0x228418c88069973 0xbaa65dc4a10946 0xbd45224cbd8312) (w 0x33061fd89ac997f 0xbb2661c2a7113d 0x13642a94cc58316 0x332623d8b84998f)))) (q (q (q (w 0xbfc19882590c65 0x76c0ef86629997 0x333e1e78568999b 0xcc2668c4a31875) (w 0x3f2669c2f1053e 0xbb266ac1db03be 0x20aa66bc2eb04c2 0x336644a80150022)) (q (w 0x19aa66dc5cd0b61 0x8040e84cdd854a 0x33862518bae99bf 0x170266cc00b19b1) (w 0xbaa671c44b0886 0x13646714ce58316 0x13fc2ce81d499cf 0x33a622184288b3b))) (q (q (w 0x2a1e64a8417150d 0x27060ea89c103ad 0x1412675c3210c85 0x217c3cf4ced8256) (w 0x2a1422f485f86ea 0x8e41734cef8932 0x153c1ec83c299e3 0xd842434cf38aa6)) (q (w 0x31b46194485890a 0x30ce44a8cd8890f 0x502636c24305d1 0x179c2e14cd982b6) (w 0x4ac0e84cf58472 0x33e60d985a299ef 0x16ca67dc1110395 0x15542a14cfd844e)))))))) (q (q (q (q (q (q (q (w 0x3406132824899ff 0x2a92681c1b103a5 0x72a682c10303ee 0xf5420746b98d72) (w 0x6cc13083289a0f 0x28de51b83349a13 0x17242e082650489 0x34360cd8ad49a17)) (q (w 0xa1a620c1891881 0x3cc0eb4d0f826a 0xa5451b4d1181ea 0x14340ad813a946f) (w 0x5c40e34d138a06 0x2c0e58182de9a2b 0x1532575caeb05b9 0x142a376c5530dda))) (q (q (w 0x101c3e34d178752 0x47408a8ad49a33 0x19041f084ba823b 0x89c2da4d1b8c86) (w 0x347e556894c9a3b 0x71a690cadd0b69 0x89c13c4d239496 0x349e13286409a4b)) (q (w 0x2b523a3c1e50e8d 0x1232694c34909c6 0x34c4084d2b840e 0x1d2658f87489a5b) (w 0x320a575caeb0399 0x178c2e04c8383c6 0x26a623889a89a5f 0x1412566cacd0c61)))) (q (q (q (w 0x11ec3364d318a4a 0xfcc5d3466d8b9a 0x34ce2be8644974f 0x34d60b884d10a85) (w 0x24c22b1cab10ac5 0x13442d94d3789a2 0x34ee297859e9a73 0x338c69ec5e302f1)) (q (w 0x15cc18b86409a7f 0x260c12f84ed1006 0x34fc3108b790c3a 0x170c2e0834f010e) (w 0xf642a94d3f8bc6 0x338c0bc43d98a9e 0x350e1ba83ee9a83 0x7326a2c3fd0b29))) (q (q (w 0xfe43b84d478d6a 0x46c52447718cb2 0x352e3cd88c69a93 0x187a6a6c659180d) (w 0x15bc2a74d4f82ba 0x354e0dc82ea9aa3 0x200c6aac1850a9e 0x18844c18b7904be)) (q (w 0x13b41a785c3010e 0x35062e08d410c3a 0x2f026abc3f907d9 0x2a2c3814bc18cb2) (w 0x2a2e59586488e07 0x2c3974b2b85ee 0x2a6acc9490022 0x20ba6adc1f903e6))))) (q (q (q (q (w 0x357645880110016 0x2c07a80f303a1 0x1e026afc10f0022 0x546ae4d619422) (w 0x357e00a8d5e9abb 0x1914320844f0bf1 0x2b36566860e9ac7 0x2c00880151065)) (q (w 0x111c4134d659196 0xf742c048278b86 0x86a6b3c5a10b4a 0x7dc0ea4d6981b2) (w 0x26664cc86109ad7 0x35b617681ad05d1 0x14326b7c39f0709 0xdd44624d7189b2))) (q (q (w 0x13642824d73919a 0x23141ba88c29aeb 0x35e613382e69aef 0x35ee0ae815703a1) (w 0xbaa6bec36d0a19 0x2cc42fc4d7f862e 0x2016402863e9663 0x36060eb81811381)) (q (w 0x153a6c1c5791a09 0xbaa6c2c1810ae6 0x36260be8d87962e 0x35e261aca811869) (w 0x2cc42fb4d7984be 0xfec20389108bef 0x128425188229663 0x363607982889b17)))) (q (q (q (w 0x363e49b847b0fdd 0x20226c8c4071335 0x2a041f64d938946 0x365e2b585a09b2b) (w 0xfb26ccc3b707d5 0xb140054d9b876e 0x35842da4d9d857e 0x367e0c182ea9ac3)) (q (w 0x362c40a84b11271 0x2cd659a89129b43 0x324a6d1c5e30c81 0xec45194997932e) (w 0xf842bf4da58772 0x36a60c58cf29b4f 0x2b9a6d5c18b0aa5 0x17144694dad8b96))) (q (q (w 0x36c60c58d7a9b5f 0x369e3208da70c85 0x7526d9c47b15d1 0x4a40ea4db5826e) (w 0xe942cb840c8253 0xf6c25d440d87ba 0x36e62278c0d1b6f 0x2fe26ddc1811aa1)) (q (w 0x36f630f86210752 0x17ec225836117fd 0xd942074bff9b7a 0x6c40db81d09b7f) (w 0x370e0ab81d49b83 0x14442c84dc582ba 0x37262dd84dc9b8f 0xca6e5c30f067d)))))) (q (q (q (q (q (w 0x132c1f78397003a 0x2c1200ec3fb00d6 0x19121cbc56b17ea 0x16825fac6411b72) (w 0xedc5694db98a4a 0x17c4189864095a7 0x373e32e8b849b9b 0x19026e8c2c51b95)) (q (w 0xb1430f4dd38ad6 0x375e1db84969bab 0x150a6ecc40b06d5 0xe744c94ddb82e2) (w 0x14b42824ddd8752 0x216e238885a9bbf 0xdaa6f0c49b0c89 0xbc4d84de38a56))) (q (q (w 0xad4246402f8062 0x193c32a896e8063 0x303419186469bcb 0x197414a8a829bcf) (w 0x13444db8a1a9bd3 0x227c23887e0936f 0x37b615a86229bd7 0x37be236846f0ff9)) (q (w 0x92a6f8c47b0fd9 0x37ce13285bd010e 0x37d66f78df1124d 0x24126fbc3b712c5) (w 0xa0a6fcc7eb08de 0xeac0394dfb84ca 0x283e50786309bfb 0x1fea6ffc46f0fed)))) (q (q (q (w 0xc7419f4e0188de 0x6340e94e0383e6 0xf8e1f180549c0b 0x359c30f844b0ac5) (w 0x56c0ea45638c46 0x359a704c15f1c0f 0x7c44294e0b8a62 0x543b548538cb6)) (q (w 0xafc4a08d9d0022 0x8dc1744d9d858a 0x119c3118df49c1b 0x1dcc0958d5e9c1f) (w 0x120c30e4e1189d6 0x13c4709c36909da 0x2ca42c94e1586c6 0x38663b68e178936))) (q (q (w 0x386e10682071865 0x28a270ec5f506d5 0xd942414a2985ea 0x137a710c35f1c3f) (w 0x13b45fc44df86a2 0x37c62368df097f3 0x2d1a5a6c34d1699 0x544014b478c9a)) (q (w 0x1b5e32586d69007 0x360a5a0c64d1681 0xd8c6394d838216 0x34a60788d2898e7) (w 0xcc25fbc65917ed 0x2a843ba4e238cba 0x10861a384208eeb 0x3052550c00918c1))))) (q (q (q (q (w 0x19645e84c1589d2 0x31865568dbc97a3 0x382a6dec10b1bcd 0x194c4dc4de78206) (w 0x2e0e3258b829373 0x2b1a504c6591411 0x19645744ac78ca2 0x332e3288cca95d3)) (q (w 0x472554c64f1551 0x139428b411d81d6 0x1e5e32a87968a2f 0x2e6a6d9c6551b65) (w 0x195c5d44b9b8cae 0x153c02783c29753 0x43c4014e0b8a9a 0x2ece32c8bb29007))) (q (q (w 0x320a52bc65d14ad 0x42c6824c838ca2 0x31060078c409a0b 0x1ec23a3c65b0e8d) (w 0x80443647b18c9e 0x2fbe3288bee90db 0x19b2595c6511655 0x219c247466d8c96)) (q (w 0x219e3298c24891f 0xfba3a6c65d0e99 0x30961ba83fb00ba 0x3572712c26b067d) (w 0x17f42e14d5d9162 0x4cc62f4e27888e 0x38ae1828ac69c53 0xe12716c61b0b41)))) (q (q (q (w 0x2f1e4c984d9178e 0x26c2717c3dd081d 0x134427c4e31834e 0x38d655c833e9c67) (w 0xae015850119b1 0x13b40dc8d5f1539 0x482280c5a50b46 0xc6c19f40298052)) (q (w 0xfec3eb4e378556 0xfec4084e39922e 0xaac19f4e3b8f6e 0x38fe1af85809c7b) (w 0x20ca4f3c3b713cd 0x13ea720c013002e 0x1d1426b4e4386ea 0x391e1ea83c29c8b))) (q (q (w 0x103a42fc3b710bd 0x9841424e1f9c3e 0xd9c2778e0a9c93 0x2a72726c4eb1c97) (w 0x4fa727c2b10556 0x1682728c24b0012 0x256a729c4ed09de 0x341272ac91706ea)) (q (w 0x395e0dc81ad145e 0x396609a81271549 0x318271fce3f0a71 0x5fc07f4e5b826a) (w 0x390411a82411aca 0x390672d828681ff 0x396e282839f0a75 0x1f2272ecb810029))))))) (q (q (q (q (q (q (w 0x23a40bc4e5f8946 0x153402781909cc3 0x642732c54f1cc7 0x29fc618804f0356) (w 0x39a619b86409ccf 0x3ca617cc2f0a41 0x3974735c2870266 0x39be13282849cdb)) (q (w 0xf642c14e718c3e 0xc9432145838a9e 0x39d600a8d109ce7 0x7e40878d5b0022) (w 0x543a04d5b83e6 0x39de4a6800b0022 0x28326b7cd6f0a19 0x17344944e79801a))) (q (q (w 0xedc2a34e7b924a 0x22422180ba9cfb 0x6040e840918122 0xf61d5803c9cff) (w 0x3a0618583091abd 0x2c9a018c2070061 0x152c2d04b27841a 0x168c2f48db69d07)) (q (w 0x209e11f88269b6f 0x16c2742c5790c89 0x17dc2094e87882e 0x6c417345f78af2) (w 0x25242e689509d13 0x17346ac4951929a 0x4400a87411456 0x3e2745c9510016)))) (q (q (q (w 0x13ac0058011002a 0x3a3e0b382e69d1b 0x3ca748c2311005 0x7cc2464e93802a) (w 0x25a42e689649d2b 0x12c0cd81769d2f 0x1a7c36c4e9981da 0x3a6e1d784968db3)) (q (w 0xb1474ec1f9067d 0x3a8609784dc9d3f 0x3a8e748831505d5 0xbb2752c20303a5) (w 0x3a441424ea39d46 0x1bda096c12d1d4f 0xbbc1734ea99786 0x17e2755c631043a))) (q (q (w 0x32466d38d631922 0x3ab62f784490c41 0x3abe1d283a30c45 0x17ee11f82310bf5) (w 0x153a758ca590dad 0x359a759c583036e 0x4d41414e3f9c7e 0xa1c0978e909d6b)) (q (w 0x36b43194eb7850a 0x268c388879d092a 0x281c36b44959342 0x32cc6f646d7898e) (w 0x37b665886229b5b 0xb142968eb98c3e 0x3af6113827a9d77 0x3a32507ca0f0b65))))) (q (q (q (q (w 0x375630f8dd5057e 0x3afe15782b91d19 0x1f72760c31305d1 0x2c3f98011002a) (w 0x2c3b54ec38fe6 0x3b164a080150022 0xadc763c127050d 0x5400580f49d93)) (q (w 0x44005883e9d97 0x103a766c90b002a 0x3b3e2d085a50aee 0x376a768cbf50b45) (w 0x1d2608d84f90e92 0xcfc32085990c3d 0x376c3be85b29da7 0xa0c70d477d89a2))) (q (q (w 0x1df6113877c9dab 0x71a76bc52518b5 0x46c3bdc5b30ef6 0x89c76b872d09a2) (w 0x3a340ec8ed504e2 0x2a740b8810f01e6 0x3b14173882f040e 0x2c6ac80f515fa)) (q (w 0x200c08780150022 0x13c42f185f11d1a 0x2fc453b8ed30b96 0x315a5f8c33f040e) (w 0x2af427c85b30a1e 0x1b44268811b136a 0x3b5c16e872d0da6 0x89c13881bf02e2)))) (q (q (q (w 0x315c66f8a9c98af 0x35741778afd1d8a 0x29f46ac80f5061e 0x2c0798e8d1006) (w 0x17fc68f80150022 0x2fc418d831d021e 0x315c1418c3298af 0x200c00a800b01e6)) (q (w 0x43c2ff8d1f0022 0x315e5f8831b063a 0x14c430f86391731 0x187a5f8cc5717e2) (w 0x217c4554c578bc6 0x22d445c88b3115a 0x337e5ca852290bf 0xb9c24787491ab9))) (q (q (w 0x3d42aa83391abe 0x143c15a8c33021e 0x134430d86170b32 0x2c39785250e5a) (w 0x200c53e8011002a 0x15e47628e8d09de 0x2fc416282bf0ad6 0x376c5908278891f)) (q (w 0x1404113861b8236 0x1554145830f1aba 0x165c2cc82b51866 0x1cbc292872d09a2) (w 0x29f400880150016 0x3b1474684ef1006 0xb1415f856b0af2 0x2c4c171450197e2)))))) (q (q (q (q (q (w 0x357c5b081711bb6 0x3034423873f0182 0xb9c6ae8227091e 0x149439684d10a02) (w 0x30cc2aa85990a5e 0x3b1408780f5056a 0x54005872f0ad6 0x13bc4018a7d0022)) (q (w 0xafc16285791d1a 0x21b40e8448f97e2 0x2c07a80f3153a 0x15e400a810f0022) (w 0x2fc416282bf09de 0x134430d4501891e 0x2f8c6ae4597844e 0x6fc62d872d0b2e))) (q (q (w 0x1cbc07a848f0a02 0x540058ec514fa 0x3a3408780111006 0x15542b585791866) (w 0xad415f828b09de 0x2e52247cbf1058a 0x53429183cb0866 0x151c2db85b3071a)) (q (w 0x165c0e384f909fa 0x26d451884d102e2 0x1b0456e86c50eba 0x140608d822704f2) (w 0x165e2808afd1b39 0x29f46ac8be31aba 0x3d438786dd0e5a 0xa2c2ff858501ee)))) (q (q (q (w 0x43c74682b51866 0x186e5f882bf058a 0x64453e85971ab1 0x17fc2c282d31306) (w 0x3a3415a8c330516 0x6fc5f882bf058a 0x1b7618786408b2f 0x239c49e85971162)) (q (w 0x186c00584f109c2 0x123c5f882c5057e 0x36747348d968b2f 0x260c53e8d590a02) (w 0x239c49e86dd1aba 0x4427884e109da 0xa2c2ff85850b2e 0x3a3415a8c33091e))) (q (q (w 0x13865f882bf058a 0x13c416383631c25 0xafc16284e1002a 0xad40df8ed717e2) (w 0x2fc415f82c51d1a 0x8047298d5e89c3 0xb1415f84e1153a 0x59c0e844e197e2)) (q (w 0x295426245978222 0x186e051846f1926 0x1684397c6170825 0x138418e820717e2) (w 0x185c2d0448f891e 0x1d2632a8a6c89c3 0x21b63fd86551991 0x74a473c6551359))))) (q (q (q (q (w 0x2232589c007032a 0x62590c8991b36 0x29bc0e440198022 0x2e5600a8d5896c3) (w 0x286a664cd230c91 0x10c6864d598c9a 0x2c2a021c1cb038e 0x183c4f684f90b96)) (q (w 0x2c2e4c48a191692 0xa1a686c1e50665 0x89413f4d9d825a 0x14b46554e1380f2) (w 0x2dcc2f88a909cd3 0x99413582849da7 0x347620b8d1c9dab 0x3b6627884ed0c39))) (q (q (w 0x25ce59f897311a1 0x2a0a59fc00f0489 0xa040e84edb852e 0x1dd276fc2e71dbb) (w 0x1dd61a8834f06ba 0x3b8616082c91d99 0x370264dcc9b092d 0x12a43864ee3826a)) (q (w 0x3b9e1538e229dcb 0x38c24e4c2ff1391 0x38c62ca859107fe 0x3ba623984770e19) (w 0x79c775c0dd0f8d 0x177c5e1878a9ddb 0x184c307847304ba 0x15647744eef8662)))) (q (q (q (w 0x286c559858f11ce 0x7d40fd88428ab3 0x12b425486f69dd3 0xf0623b83c09de3) (w 0xa1a772c4ad1dc9 0x37c3e34ef38272 0x72401081249deb 0x6744b84021838e)) (q (w 0x16542c883ff033b 0xbcc1788cdc9def 0x33760f2833313b6 0x3be62828e091cb5) (w 0x3bee14d82910cd5 0x108277ece7b0c1d 0xe7c1b54eff8102 0x198c35380209e03))) (q (q (w 0x3c1608d84f89e07 0x2e14010843d133d 0x198c52584730d4e 0x337417986490dee) (w 0xa94150833302e2 0x674010499f93b6 0x1bdc38686a90ece 0x147428d847307a6)) (q (w 0x16542c984cb0992 0x1b943738ab31422 0x270c01484f88043 0x38c40940298a22) (w 0x146e3ae8542833b 0x2d0428ec4b11025 0x2e123b3c2ef061a 0x2b3c4d1879d0c0e)))))))))) (q (q (q (q (w 0x35c40946079346 0x2b3e292861e9387 0x3c1e17b865116e9 0x13646efc12b1bbd) (w 0x146e28d8d589e13 0x35660fe81f71085 0x2812785c98518a9 0x7c46a24a0588ce)) (q (w 0x22ac78388c49e1b 0x3c465eb86309e1f 0x2e2c26183e509ed 0x133c20884670a1e) (w 0x170c2e286210c3e 0x26d425086330b96 0x286c48287310f3a 0xa2c52789191346))) (q (q (w 0xbdc328891f1e1e 0x10a21f2c8ab118a 0x248a787c5c9088e 0x19443a68f13977a) (w 0x3c1c52784a105ee 0x23141f28919120a 0xfec53643e59156 0x59c0ec81d29e2b)) (q (w 0x89c78bcb2b17de 0x231444788ab124a 0x10fc60a43e587ca 0x32c31983cf071e) (w 0x12c426386350992 0xf3e08881d0871f 0x10fe4938df511cd 0x30562f382bf0c41)))) (q (w 0x101c78cc4b114d9 0x1f1c4e18f1b8c9a 0x3c7e6fa8b849e3b 0x2412790c3fb087d) (w 0x193c2588a6d07f6 0x37406b87c71026 0x23121f2c3e51e47 0x78bc21d1e2e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,564555065922452710034360025104),(14,479173073410974460016663246734049090347022),(16,240228304369429670072011381720152712981187272758394927),(20,7261830583424573286802588852142120),(21,128106460790951),(23,16617053857904990317674203731435069449),(24,9187564022332975931565),(30,1049431082355728518),(33,3367548648892260790728930442054176270729756678),(40,1425454),(54,136902151168166),(72,7859141735598508892296),(116,80273610948643),(121,873790146729820294),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(126,14905419600110310195234),(127,4929100957977402469016370397888576),(128,873797843311214726),(135,107214464712872),(142,2089335797133173826439968242941962),(144,10846928735012546469894),(145,10847144907794660253702),(146,10847144912192706764806),(148,96768768680071),(150,68915671629080378624761991),(152,2941056),(157,819750800968704134),(158,1035927981531660455),(159,1035923583082487942),(160,1035927981128999046),(164,7302553858654636807934968194465862),(185,2170465435547780508135207559380998),(187,2028384577127457100133599765872650),(188,134156727894228),(189,10994736881380184383498),(195,38689869442725882091987023),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(206,106112603570204),(267,1080969475564880016),(268,7084382990303103352984),(278,282280554205729115229634494482),(279,11289920815357093109778),(290,837769598330101906),(291,1089973376620331187),(292,1089971177462849682),(293,1089973376486105234),(294,1089973376620322962),(427,14794739153262386675778),(444,12322888955985366491143),(446,12027664488512367419398),(447,846849518089030855946956030024),(448,827042477460455760500823244872),(449,15436677319),(450,13423403142),(451,122406174359336165880971270),(455,4237620752483633386563405607238295473940045850),(459,1139543212648267957),(463,127008761258150),(479,454634856505781752285016908601761049657410),(480,1585337445699412041),(481,13691871370),(487,96768768688167),(492,129207784546474),(497,1067447679351627914),(498,6863008548420414578774),(518,15906709713),(521,1139544862318100653),(527,12470404365078758055954),(528,282280555275775397087943393298),(529,846853145309220565352855535686),(531,16242082003),(532,14228807826),(533,16242073746),(543,136349643096144),(544,127243722573444371188432916),(547,133605831123122),(578,16644776088),(579,4192714342501109059612010883309064809450373186),(582,869297544769175725),(583,139104932995265),(586,601692661014597148005957599258),(606,16913244316),(607,414379548592275504),(614,4464634533977390506009),(617,194620672491619),(618,194621209362531),(619,194621209395299),(621,133603213639863),(622,16242229475),(623,16242262243),(624,9187582063123052830896),(634,1080992019110232241),(640,163354646046384696539016463816118745096239),(644,14563647579),(651,2454431560583041301546289728946210),(652,13208413748962376736809),(653,4612194984566090121258),(654,85770296336470),(655,2271889873848535090615370251567138),(656,13282196222757367775272),(657,13282196226605859799080),(667,1080992019110232232),(668,1117020816129196200),(669,1117024664621220008),(676,4722830402015615115286),(684,8214692838703159068494543284994114),(689,41875732783974895613087122125630079148),(690,2271899778577775247328590166507564),(691,8966176081197418266670),(692,13429788193594314162220),(703,1080994218401956012),(704,1135037413930401964),(705,9298240006267967209642),(708,930969599633468180381940777009),(710,4722911480552870125624),(715,96768767647783),(718,8892380109250009637039),(747,14832107600),(749,13724936103172250681428),(750,2434178864865468816020628893401122),(751,13724936101522781667380),(752,13724936103172250435636),(758,576511335945879578),(763,76473708765689468830515373),(764,1117027414004367540),(765,9298262511619103187123),(766,1135043461982617780),(771,4722929499349694554172),(781,34760011924705551545983001),(795,1139544858761240749),(804,3539072),(815,14351864145614343323654),(816,13651153631026661179442),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,37783396492987538130534425),(823,1661898635606425648),(824,2810167),(825,3547451),(826,1860111448459337810),(827,3318025),(828,3350793),(829,3318029),(830,3186959),(831,3350799),(833,3481873),(834,3514641),(835,3547409),(836,3186967),(837,3318039),(838,3350807),(840,3514649),(841,3547417),(844,3514653),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,14499591248083033849922),(849,3187043),(850,103366643802285),(851,3186983),(852,3350823),(853,3186987),(854,1139544311555596466),(855,38688024574640084908064782),(858,2482304),(860,316946806048744545341571121166),(861,14352080331592878678034),(863,3383607),(865,16624574910307145563291670),(868,3547447),(870,3383611),(871,576493741612089370),(875,38690238458685343983665212),(876,11695686131284848214050),(877,3350845),(878,1139544861982597307),(884,38689795660247138023440432),(885,3187015),(886,8670987639222433071242),(887,14647165200672710262850),(888,3285347),(889,3318099),(890,1121515068766748853),(891,15052993570294320398402),(892,3318109),(893,12064621030353373036610),(894,1049465722005553335),(895,132506721845329),(896,132506990280809),(897,1508763056686546982),(898,2744448),(899,3514703),(901,3187027),(902,14942313105852063088706),(903,80273610948709),(904,3514715),(906,193528878596176),(908,3514711),(911,12322888959833724805194),(912,3416411),(915,12322934004626561294410),(917,2515266406971510306941989988876316),(918,1035908187906162790),(919,76473745654669618575777965),(924,129758144512075),(925,1080944184179867760),(927,702641815480746012),(928,1116972981198831736),(931,11806425149669825175577),(932,8120926288),(933,38690238328066109570744349),(934,75264524642054433703206972),(940,2973999),(942,3481963),(947,940892767501396916500603691094),(949,1053922586415644778),(951,127005942538409),(952,508966138500808783),(953,15705358563),(954,138555110088899),(956,76171514204266814009647305),(957,287236849347309189185243791398),(958,287236849716500806075570118703),(966,136355885326525),(968,1504253408134668358),(969,136128068501605072126751667837006543773702),(970,9334921798841869369497),(971,544999333566283856),(972,23623311440),(973,8389353560),(975,103367400792108542938767439),(976,1121523315976634537),(977,12550873269),(979,9187564044322335940742),(980,1121528814205984976),(981,3408000),(982,122407428963142850071593026),(983,1121530462130938039),(984,563009332418404381),(985,100949254004974105169363023),(988,11585118278274758623261),(1006,684627416971264024),(1025,1026919683100868776),(1026,139104597278893),(1031,11806492703664504242205),(1043,76171477315281164759933111),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1051,4722848418613416312911),(1052,921139219441970303187357958226),(1053,1085489020191482032),(1055,80273610948686),(1057,98967590600790),(1059,80273610948698),(1060,16617155289764583561958767352223170594),(1061,64080595611984007657504902),(1063,1121529912375042229),(1065,508966136890007569),(1067,12349530151),(1069,38690090862199362336251929),(1071,599233709660911500678794788878),(1073,1135006073687965820),(1075,4103505916690493054526937070523963172245274690),(1078,1089954680828477532),(1082,1139544861915447469),(1083,626472924513747514806054297794),(1084,61816607172050968150277726847409750098),(1086,1139544311153000629),(1139,8120893520),(1140,133605831188693),(1141,5132066196407620016681475903127746),(1192,1135043461781430389),(1208,13429788191944845393964),(1209,8855301942176215605295),(1210,1504264403250921542),(1211,12323542065895017365574),(1212,196819561537571),(1213,1026942225639678146),(1214,1026940026280878283),(1215,127005875364010),(1216,2941231),(1217,837771247731761298),(1218,3547457),(1219,1589841041568497712),(1220,3449209),(1221,3088705),(1222,11843386222602074521656),(1223,38690090862208707044245552),(1224,1080959577744744497),(1225,1094503917638443206),(1226,3383599),(1227,38689869393186286190911510),(1228,4722911482202406191160),(1229,4464621029225822355481),(1230,4722911482202137690168),(1231,18883483710127469245744883056832975422604334476825637585018914),(1232,3506304),(1233,3383424),(1234,576527279736946744),(1235,1117027414004408500),(1236,113643749955257344492838937),(1237,2891904),(1238,8590655568),(1239,1080990364070625361),(1240,2028448957264014187371642338213922),(1241,576527280542253112),(1242,3481959),(1243,4722884455657577693222),(1244,544999334170386520),(1245,15200693644017212915768),(1246,15839617219),(1247,74962256293719262832951494),(1248,1053944579131490442),(1249,12952715292),(1250,3022976),(1251,576522881690370096),(1252,123617277192009961460531234),(1253,1693419988129865753),(1254,2515288693821595256373964144181282),(1255,129205167055014),(1256,11142297321521979711530),(1257,12617998379),(1258,101167352111239),(1259,316946806196318497931247566862),(1260,1094478076094898346),(1261,11806492730053185962031),(1262,131951865233501),(1263,193521630511121),(1264,11142315338119512449038),(1265,70376865062992),(1266,10268360732),(1267,316950432973898962650358308893),(1268,15200662114419358572592),(1269,8965991421517195460742),(1270,11437526296992653131814),(1271,136345213673527),(1272,70124154677265752803598426),(1273,132502896615594),(1274,132506923163821),(1275,2028466290842674116885172300431366),(1276,139104596893867),(1277,38688024574646132826062890),(1278,1139543212648366288),(1279,1445681871819423758),(1280,1044962122311065775),(1281,1139547611231568050),(1282,9187573055923462774873),(1283,3121505),(1284,62128581705807),(1285,139100771729565),(1286,80273610948694),(1287,316950433269082905973854011442),(1288,3514721),(1289,2892097),(1290,176480206946384),(1291,3481935),(1292,3449143),(1293,3473536),(1294,3383643),(1295,4722780864069048614986),(1296,2842939),(1297,3416379),(1298,12885958746),(1299,1085496716772614289),(1300,38689020788901404425453597),(1301,1134987379708313724),(1302,3440768),(1303,1040432131049119914),(1304,3481903),(1305,2028466291749516060052333485178886),(1306,1445686270402904086),(1307,38688024552122086167093270),(1308,16980418780),(1309,3449175),(1310,3383639),(1311,3088727),(1312,16616688732438838669006218255830958086),(1313,2629760),(1314,70373106745392),(1315,68723839205405),(1316,576487143736918030),(1317,3547439),(1318,2810191),(1319,1116998272918667321),(1320,127005875388591),(1321,136351656386614),(1322,2892119),(1323,3210093795282921119769),(1324,3416445),(1325,9187573042176412975271),(1326,2810177),(1327,136901480038553),(1328,14315123807345938333762),(1329,1139547611231617208),(1330,16980418748),(1331,911196411547343002312982921264),(1332,133606032556210),(1333,139101174456498),(1334,8590688336),(1335,2892079),(1336,1589797059895279630),(1337,4722875446808048697361),(1338,1062978718233223343),(1339,1085473625686343855),(1340,2580791),(1341,18136064257745605194104854),(1342,1139547611231699122),(1343,1094504467595583658),(1344,3383631),(1345,70373106712624),(1346,2842967),(1347,34760011924706101771681818),(1348,9298280537558256320614),(1349,576493741612089386),(1350,1139547611231748312),(1351,1121524407836917846),(1352,16644571265),(1353,136351656714294),(1354,1035891143059628115),(1355,1089997560506671187),(1356,1134992872366907451),(1357,282281160218219458583758716934),(1358,810743601982406702),(1359,136354877939814),(1360,1089998115900416135),(1361,102816149790859),(1362,74962293209726508034556072),(1363,106115154436265),(1364,563013731001794589),(1365,16644964481),(1366,16711983288),(1367,102816686727315),(1368,132505715417264),(1369,3481969),(1370,1540278906819895321),(1371,129206173802669),(1372,1116994424628682904),(1373,11806492703664302841873),(1374,3449203),(1375,1418697662014439474),(1376,3383667),(1377,614091105974093065720966881456),(1378,7084382987553988771984),(1379,4612208486566060326968),(1380,1035927975893524519),(1381,3039543),(1382,316950433453554850310979551288),(1383,1121530463808970936),(1384,16926990841658739207225358),(1385,4722848418062922276878),(1386,2028404384168011861222355525255174),(1387,13873000952519625441336),(1388,113643749955256794804297784),(1389,123616539322239865447612450),(1390,3416435),(1391,1612380482732572742),(1392,34760417784597621097512998),(1393,14020376746725965987948),(1394,12952715288),(1395,134156727500883),(1396,508966137426739217),(1397,18136064235225958058344462),(1398,10536796176),(1399,1116976274834137143),(1400,9150422825756194070571),(1401,70376328200271),(1402,12549857323),(1403,134156726722611),(1404,11806492734451232464944),(1405,13023977843318680387640),(1406,1139543212648317098),(1407,139102985822269),(1408,13577380161131920097297),(1409,18136064262251954405949466),(1410,1139544862318485724),(1411,1116999922856960055),(1412,13651108582383788974135),(1413,69955552220664109067963232467118645286),(1414,1139531664621740211),(1415,139102986403957),(1416,139100838338653),(1417,8633913992795529773191),(1418,139104060407989),(1419,12685009069),(1420,11745444009),(1421,11585073225236054728730),(1422,13355929156954310008879),(1423,3416427),(1424,100953939833753197487767566),(1425,869261254307815479),(1426,133603012305043),(1427,1085473625686335657),(1428,139102986403949),(1429,562985691509047338),(1430,1085497268072218825),(1431,1044962122311188519),(1432,16106790929),(1433,1139540462862344379),(1434,1135040155125456974),(1435,1139544860908855483),(1436,1139547609688088764),(1437,13577871088677286715472),(1438,4722929494952654798896),(1439,837769598330101899),(1440,14020088508102268911676),(1441,100617193595046),(1442,9150449786876590481433),(1443,13577366650333239574576),(1444,3449191),(1445,7084252354570109820987),(1446,1026942225639629000),(1447,8855301946026721869968),(1448,8892393620597372199057),(1449,7084401006900703273116),(1450,8412692695292619317442),(1451,930969599781064652067789275161),(1452,1589841041568530488),(1453,129204361674891),(1454,1914089222441615402),(1455,9298280542513307254996),(1456,1589797059895312398),(1457,133603213631654),(1458,136905573728361),(1459,133603213631658),(1460,106115422855338),(1461,139104060407869),(1462,139104060383445),(1463,1035875196986581031),(1464,85767678812187),(1465,16913006721),(1466,70373106745400),(1467,103912439291952),(1468,136905573990569),(1469,7383693401798483610300883088785451),(1470,18112759891526742782501742838389424141),(1471,1094498968359362743),(1472,101167352160403),(1473,563016481593032760),(1474,8590688344),(1475,106115489988665),(1476,76473745654662473696542925),(1477,68725584314442),(1478,16617195862012337906097615151594356742),(1479,127007620407462),(1480,1139547611231781084),(1481,1441220604597829661),(1482,8929251051358054056050),(1483,100063276326966),(1484,1085497268139204777),(1485,103674724075314193145274424),(1486,13356005721448725102666),(1487,1121528813870252208),(1488,70374918905881),(1489,4722762847470978908182),(1490,284758853980834210783664201807),(1491,132502963167313),(1492,931027632500442595834974445593),(1493,134702725243050),(1494,121509726724252),(1495,4722780864069048614938),(1496,35063091961364546388115530),(1497,1657386792527913033),(1498,133603280773303),(1499,1044962122311205058),(1500,70377133531216),(1501,1544765462205054998),(1502,70376328233039),(1503,129758143275051),(1504,1657386792527921231),(1505,123616834470152191827386402),(1506,70374851805213),(1507,1094503917638443208),(1508,1085494518957400233),(1509,14832107608),(1510,9297942706013082640430),(1511,1121523315976364201),(1512,13577366650333239771215),(1513,9187564043226314244290),(1514,576493741612023834),(1515,3121280),(1516,1121530463808970968),(1517,576529479565672540),(1518,70377133506589),(1519,1085496718383251629),(1520,1121529913046130869),(1521,1139516821147631786),(1522,576493191252230170),(1523,136903694680181),(1524,576491542320398358),(1525,4722911466257004249113),(1526,1121530462130856089),(1527,68723839295536),(1528,1139547611097211064),(1529,1950088878576943126),(1530,76473265980763713637466300),(1531,193521630543951),(1532,1080992019110232231),(1533,193528610160732),(1534,13577380161132188786736),(1535,5111783787408652626005323712725159),(1536,3039579),(1537,1121529911972389045),(1538,1062978719844114637),(1539,1585337445162614863),(1540,176480206913616),(1541,93696068076206599713513494),(1542,9335079443521531822237),(1543,1139544312226742453),(1544,1121529911972421813),(1545,76473265980758765432438941),(1546,1121529912375124149),(1547,34712091304462774460099080442617849095695989538882),(1548,13466573562360965169186),(1549,1121529913046376658),(1550,1085495067505336465),(1551,122105197364106410166902818),(1552,132506990485703),(1553,1666456664482406450),(1554,12322888959833657434129),(1555,132506990485680),(1556,119311173222552),(1557,103375480398456633684475911),(1558,199569951129688),(1559,2434149150677748454006948261855266),(1560,1094504467595583690),(1561,819754099772031030),(1562,1860098251903590414),(1563,117570471157442691406618630),(1564,139101174456490),(1565,3394597262067853819933),(1566,1585337445967921181),(1567,76473450479740094625972418),(1568,1089973926376104075),(1569,1085495067505270953),(1570,576529479565541436),(1571,12618036865563303231567),(1572,851282596369686674),(1573,129205234262189),(1574,1094477526137757862),(1575,792358097817877920941605396536),(1576,1085497268072095913),(1577,13282196222757367775281),(1578,1441253594174595132),(1579,1139547611231748280),(1580,1121502422705299632),(1581,8560329705972183711912),(1582,1139544862318362829),(1583,1089973376687325330),(1584,9187577558973266985127),(1585,136905572950073),(1586,96723253146667725330325564),(1587,1950160352067461168),(1588,136905574121529),(1589,75264524651118265860980930),(1590,133603280773267),(1591,1044962122311344322),(1592,9187505488733100589209),(1593,9298280542513911234761),(1594,1121523865061089449),(1595,1585337445699477584),(1596,1121523315305275561),(1597,1121523315305160857),(1598,1121523865061171353),(1599,14026801240),(1600,11806492736650255753272),(1601,11806479192865622056977),(1602,1139547610493149365),(1603,123314123368387317909225538),(1604,1139539913106481325),(1605,1139544860908806325),(1606,1139547609687875765),(1607,576524531696156754),(1608,626472622208523650349258932396),(1609,12618090910408166268950),(1610,12618090910408166268998),(1611,1139539913106366621),(1612,9335174030111171870889),(1613,27808651491857247890653210),(1614,11437373169657520111641),(1615,9335174027911947329752),(1616,1139547609419415733),(1617,1139547609687883957),(1618,9335151512112900833489),(1619,2974031),(1620,596757225045801650684908077250),(1621,1121523865061171369),(1622,13761568335255637671942),(1623,106115490054193),(1624,1135041812513890484),(1625,76171514204269013099806900),(1626,1121523863249158325),(1627,1630397080600928354),(1628,12765561280206010277917),(1629,6973711533054328791094),(1630,103366643802251),(1631,576496490391142429),(1632,70374650404881),(1633,9150404751430072582169),(1634,129205167079599),(1635,1094503917571096746),(1636,576487143736950822),(1637,14020966716625669070901),(1638,117269494144196338226946082),(1639,13429788193594314203180),(1640,3357703773920434716701),(1641,11806492703664504217625),(1642,122105197422654854925770786),(1643,12550840490),(1644,1049465169229701254),(1645,13651153631026661310546),(1646,67963271972526216769258048343138230306),(1647,2434166482744992868098160277864488),(1648,4722776358819750715418),(1649,133605831155925),(1650,129205234262191),(1651,1094503917571219669),(1652,14564352146),(1653,1139544860908757149),(1654,1044962122311000233),(1655,27506309415048039130251290),(1656,1094478076094881962),(1657,129207784259722),(1658,1121529913046163637),(1659,1040428282691272873),(1660,1085497266528559277),(1661,1360178899908419598),(1662,13651113095330338922551),(1663,1630433364417462314),(1664,1103514961828012178),(1665,130303940485293),(1666,9150670557827942441133),(1667,114912589840528),(1668,9298023808193931911324),(1669,8966135548799832473746),(1670,11806492730053185994799),(1671,127005942538415),(1672,873794544776331398),(1673,8523413684433464967302),(1674,11142315338119512449062),(1675,1040450824424702118),(1676,79172421206097),(1677,1139544860371943580),(1678,111829918476942290041921591),(1679,15369437304),(1680,1878064824006098994),(1681,1950085030084952102),(1682,11437499272096421175334),(1683,1139540460714762419),(1684,29922832695026112912244742),(1685,1085473625619234989),(1686,10268295196),(1687,1139547611231699154),(1688,1121528813870399654),(1689,1139531665762648237),(1690,109412029912708484048576559),(1691,1053905541636317274),(1692,13651113095330943262770),(1693,1121528814205796553),(1694,1139547611231699156),(1695,9335174031210683580598),(1696,9187577560622870315190),(1697,12322888959833724805134),(1698,111225898279992691517685777),(1699,576486593645559822),(1700,4722830383871055749134),(1701,105561505595456),(1702,193521630511183),(1703,1121530463204548777),(1704,1085496717980573866),(1705,130304678666410),(1706,129207784399021),(1707,1504264403250921486),(1708,1085466478122491990),(1709,1026926829993599151),(1710,837768498281513018),(1711,8412526042313250930856),(1712,1589834447854387250),(1713,9335169527061367193780),(1714,864790096045736000),(1715,9298244509318241452204),(1716,8855301943827363070105),(1717,132502896615590),(1718,12550815917),(1719,127008760971398),(1720,1094503917571063974),(1721,1035933472713662528),(1722,1094503917638443174),(1723,105560029061184),(1724,102816753819818),(1725,101716571013289),(1726,127008760971335),(1727,139100771688618),(1728,837765749569536138),(1729,9335169526511208620205),(1730,1139539913509036205),(1731,102816082665642),(1732,12550791341),(1733,138548934844507),(1734,7158160957197448724614),(1735,136349643128921),(1736,4464621029224211488785),(1737,837755298839748666),(1738,1860030631871332366),(1739,1139543212648366256),(1740,12322906976431257542726),(1741,12322906976431257542670),(1742,8412557571909225906311),(1743,103366643785867),(1744,16912711773),(1745,1139547611231781052),(1746,2028466291749516073564784185065478),(1747,9335151511563211866284),(1748,1058470169796796554),(1749,1058470170803527855),(1750,623997044361371742119478616244),(1751,9002956969457071571008),(1752,1058448729185837225),(1753,4464621031972453687313),(1754,127005405601927),(1755,626471715551056932226150563996),(1756,1121528814205984944),(1757,1085496717980590253),(1758,76473561164692741804105885),(1759,117112015749264),(1760,130303873360038),(1761,101716638163113),(1762,12416573609),(1763,111225898316026438285582384),(1764,134705611301043),(1765,1139516821147680944),(1766,1139547610761617589),(1767,6174736449),(1768,9335174003719671251113),(1769,1139544862318485692),(1770,9187577554575019221164),(1771,12765628834750780792858),(1772,72846193301957052991029393),(1773,13355929156955920621615),(1774,1094503917571219657),(1775,1121523315976298665),(1776,139104060145757),(1777,75264229494205887253414082),(1778,16913465473),(1779,9298280541963685331113),(1780,35737819283481),(1781,9150404799260976144438),(1782,76171514217785310546690228),(1783,136349643120727),(1784,10201538649),(1785,134704335896755),(1786,16644243545),(1787,9298212923638247186507),(1788,10201276494),(1789,1103483076057931942),(1790,8597119597583875055756),(1791,1053925882802675799),(1792,1089954680358510679),(1793,1139516820946280621),(1794,129204428857483),(1795,128104917229737),(1796,15637799081),(1797,129758144512204),(1798,103366643851411),(1799,127555698098265),(1800,70730536080009972552138919),(1801,11437247068317056983059),(1802,16711983256),(1803,911200340408682802216799174704),(1804,1020139063865796266407922106416),(1805,8892199938323725557814),(1806,76473598022154291630325941),(1807,977396031527518352),(1808,14564303000),(1809,175926223011896),(1810,1103488024195801264),(1811,9298276039463032750258),(1812,8929061901823173083271),(1813,4612208486566060294173),(1814,9187564045974489211056),(1815,130306155282576),(1816,33615965060128384919224154885104015308296487764002),(1817,13208386729564038815782),(1818,74960522106096258035064984),(1819,1139516820879220912),(1820,138548129792081),(1821,85771571306524),(1822,869298094457921712),(1823,5111781311226231937892171847663784),(1824,9187577558970179969199),(1825,13208337187767973437478),(1826,224308023345251),(1827,14027415690),(1828,103916198355125),(1829,15772459234),(1830,1925349),(1831,7121276478999942758446),(1832,599232499111751435999570624679),(1833,16175112368),(1834,1135033558256771143),(1835,74962292998031483535220909),(1836,614091105974070521880817033383),(1837,9150666051479267508390),(1838,8412544060559849750675),(1839,79171078561808),(1840,134156727894237),(1841,71335294344893546842390699),(1842,8707921672960638042284),(1843,73450951463264431780536494),(1844,1121523315305357481),(1845,7158165463547801387146),(1846,564559297605610788944709222538),(1847,134702523932853),(1848,1121523862913605813),(1849,626471412470831097305934168220),(1850,564559297458000805908477722758),(1851,1116991675178483832),(1852,107212182732886),(1853,1135040155125456982),(1854,13355924648408021327914),(1855,1058442681200779430),(1856,68915893012529460567990440),(1857,8892389116999019921579),(1858,1139543211641372845),(1859,13651113095330339184727),(1860,1067456478330634413),(1861,76171477310752275358351477),(1862,124806650757288),(1863,103366643826731),(1864,8412557571359201657000),(1865,564559297457987292910505246854),(1866,869297544769167533),(1867,9298249016208954138736),(1868,247610677466957843638193053736),(1869,1558357077675171866),(1870,869298094524981417),(1871,1121502422705234089),(1872,1089995916675719335),(1873,8412557571358597644445),(1874,132502896590993),(1875,8412557571909225906344),(1876,18777373889419200718953653516160606242),(1877,940890953411425507378065145907),(1878,1139547609755197624),(1879,136903225057464),(1880,15385147573955359113276),(1881,9298240006267967250602),(1882,1040432681274720431),(1883,8523422685585540047020),(1884,9298280542513306992820),(1885,76171514204268461733347497),(1886,11437499272096421175318),(1887,1121521114201645228),(1888,139100771754162),(1889,810742502202212376),(1890,1053941280395296874),(1891,101167352111273),(1892,100617059377305),(1893,68915929865476964667949194),(1894,98967590600782),(1895,9335137996364001443984),(1896,626470506366924333976865177776),(1897,134703060787329),(1898,16443170997),(1899,75264524642109965081100456),(1900,16711983320),(1901,576527277119430704),(1902,6826119564422446178474),(1903,56826413437437686773571754),(1904,1121498023584800846),(1905,1067480117562171565),(1906,14942425704639981224002),(1907,1441218405574606873),(1908,810745251450986582),(1909,12952715280),(1910,869256856261238831),(1911,34348856770753160829398245299835047990855842799650),(1912,15053106169082238533698),(1913,127005942538375),(1914,86321931141136),(1915,7464827993182616002016167583940651),(1916,9150666051479267565734),(1917,123617129618052973334986786),(1918,931007080798042347317307818040),(1919,282280555275775397087943393307),(1920,69823878815972524104892582),(1921,411078048925814595148352666896638757109794),(1922,13208337187768711438383),(1923,68723839295544),(1924,9187573052624927580329),(1925,1950160352067461180),(1926,111225898279992691517825041),(1927,133605830836370),(1928,576529479565672508),(1929,1080934285487816783),(1930,70374918840337),(1931,7084355964853423882299),(1932,70377133441053),(1933,68727060275217),(1934,869273901309239382),(1935,136349643440220),(1936,1116976276243603473),(1937,12953034838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c963f6829516e9 0xf964558f1707c9 0x3c5e130825f14ed 0x3c721f2cf2307c9) (w 0xc8c4214f1d81ba 0x14a46cb4f238642 0x3ca650a83349e4f 0x15e43228c271819)) (q (w 0x13242aa8de09e57 0x1b9c5598a110b26 0x172c56b4de18dca 0xeac1d385a49e5b) (w 0x3cbe1ff8ea8874f 0x2b9a798c4730ded 0x37d44d94ae78bc6 0x3cd60a6860e9e67))) (q (q (w 0x291279bc4a31971 0x10cc2f04f398cba 0x3cf635386629e77 0x168279fc5f11085) (w 0x31c43114f418a62 0x3d0e16485770a62 0x2c327a2c5791085 0x37c1f14b0d84c2)) (q (w 0x42413280d10c8e 0x934123800f0106 0x37c0dd83e2849b 0x342c007808301a2) (w 0x190c32285bb1be6 0x34c79241bb849a 0x231432e88c5111e 0xf8e0ec8a82849b)))) (q (q (q (w 0x1fb414a8df38cba 0x178c79989269e4b 0xf9449486430b96 0x3d1e08881d49e67) (w 0xa5432486c91a4a 0x3d2e0628be49e93 0x3c947998f491249 0x223c06987ed052a)) (q (w 0x231412682ef0cba 0x101c2c9424d9156 0x19740ec8cbe9e4b 0x93440988c51156) (w 0x3d262518a289e67 0xb72210c3b10841 0x1b342cbcd250b2e 0x190a7a6c2270d7e))) (q (q (w 0x10bc2104f4f8bc6 0x125c26383c1044a 0x3d3450882df1e6e 0x1b7c37386cd143a) (w 0x246c4938a4f0662 0x197425182f5111e 0x2b3c0a04421918a 0xc94589810504ce)) (q (w 0x2e4458281b903aa 0x89c3674b138bc6 0x2c4c7a8c9251e9b 0xf94494888f0842) (w 0x2414799881305ea 0x22ac48c824d16e2 0x2ef2589c8c50cba 0x3d3c7a84bbd8cba))))) (q (q (q (q (w 0x2ef449184211626 0x24645b884a30cba 0x204c17a8f33120a 0x24a444788ab049a) (w 0x2c6a126c8c507ca 0x3ca2589c6df0d9a 0x2bb4794c65d07f6 0xb6c2a24f3383b2)) (q (w 0x1c443ae89ed092e 0x28b44d08a1b1432 0x7544908111076e 0x22ac61385550ad6) (w 0x248c1fc87489ea3 0x24746068f331ea2 0x249c32e849b11be 0x80c79487c69e67))) (q (q (w 0x2ef4491842103b2 0x293c799881316e2 0x23141f28929111e 0x2464482824d0936) (w 0x31a479444219156 0x80c42187c70be2 0x76429781f703fa 0x237c48e8c0d1e26)) (q (w 0x1f1a634c65d0936 0x2ef41fd89230406 0x76463488131452 0x309a514c65d0936) (w 0x3c4c2978ab1193e 0x126c46f891d181a 0x8745734bbd8cba 0x2c6c16f8f37124a)))) (q (q (q (w 0x2122573c6cd143a 0xa3421d83d10342 0x33426484c70526 0x1cc419883330196) (w 0xbd457386df0d2e 0x28a45de881316e2 0x241448c865d0842 0x2374462824d0936)) (q (w 0x223c45588411236 0x1d22065c3e51252 0x37147a240cd8936 0x9366138ed08343) (w 0x37406d8f210f8d 0x328a1e8c0cb120a 0x7e40f988430636 0x10ee2038a6c8843))) (q (q (w 0x9fa34bc4a314d9 0x33dc04f891f023e 0x2fc05e81670cd2 0x24941138b1b05ba) (w 0x11d42578a630dee 0x288c50c846708f2 0x1eac51689ad14da 0x101c420891b11ba)) (q (w 0xb1406e87ed0f8e 0xc7c421881301b6 0x1964177831b063a 0x191204fc48f1246) (w 0x3a7c15f88431a06 0x1084447809f067e 0xf9449480cb07a2 0xc74421409f9156)))))) (q (q (q (q (q (w 0x37421d87c68843 0x123c49188498cb2 0x32c1e8809f0936 0x376a04fc3e51252) (w 0x5c426b40cb899e 0x7c01381cd09fa 0x333435186890156 0x9f4692821f044a)) (q (w 0x1fb21e8c11b04f2 0x1f1c1f2c29501b2 0x261417b8c830662 0x3192514c6510c92) (w 0x172c573c649130a 0xe342914bbd8c66 0x1b3a1c6c4f909fa 0x192436482251c26))) (q (q (w 0x223c51488aa98cb 0x2314494809f10e2 0x2ac41f0836a9453 0x262456b4c698b46) (w 0x320e10887c695af 0xa6e14d811304f1 0x2902666c4d709f1 0x5a40b781190226)) (q (w 0x3b4606b8b709c27 0x36c4098df517b9 0x28a432780d71e27 0xbec4e14f219252) (w 0x1b3c12a86329e53 0x204c17d84b1071e 0x284434c88dd01ae 0x193c3d58a591342)))) (q (q (q (w 0x17fc49488ab1da2 0xe3e51485a91e42 0x159234cc4a10c65 0x100431a82dd02d2) (w 0x1e74511847908ea 0x1eac78d8b8514da 0x246c46e853d1346 0x2a2a2b2c4b10c9e)) (q (w 0x15943f64a8b82e2 0x35c06d87c71026 0x193c545892101ba 0xe3c7948925044e) (w 0x27c438888f1156 0x14621c7ca291252 0x89452086691c8a 0x3b9c1e8832e8a33))) (q (q (w 0x261452586c91692 0x293c32e8649145a 0x2314420891b124e 0x8745454565911e) (w 0x28a669f8a7d1242 0x187c28784f9099e 0x28b45a4811b0bc6 0x365c4914e45911e)) (q (w 0x7640f2850f1dcf 0x7c01381cb09f6 0x5bc0b480fd0cce 0x2a2c16e827f1242) (w 0xa347228925044e 0x2d24711828b0526 0x288c4c28a4b0d92 0x1eac3248a2d18ca))))) (q (q (q (q (w 0x1974420891b11ba 0x22ac2b2888f0236 0x23141c7809f10e2 0x3c8632e8b748acb) (w 0x3c82794c1c1065d 0x248a799c8c5149e 0x15540ec81e51b72 0x24840b88543038e)) (q (w 0x292c51484cf09b2 0x247c3d58649163e 0x24842b88a7e9453 0x1fb4545816718e2) (w 0xa5413982dd14c6 0x1eac7908a230516 0x28a444788df123a 0x21c41c7865d123e))) (q (q (w 0x16da514c8ab013e 0x134c79dc5b31e76 0x19ac3518f458f16 0xa4c1468f518cc6) (w 0x3d4c79482789ea7 0x261436482dd02d2 0x1eac3248a2315ba 0x28a449282271516)) (q (w 0x223c45588411236 0xe3c313809f10e2 0x34fa514c5ff0cba 0x28a47994f2989b2) (w 0x177a2b2c8c50aca 0x11ec4e58dcf087a 0x77c335878b07a2 0x27b469282d5038e)))) (q (q (q (w 0x292c36489891692 0x197408d8649145a 0x24121e8c2f105e6 0x7c0ef8a4100be) (w 0x9f416a81cd038e 0x210448d88dd13da 0x3cb42824a2985e6 0x2782796c4d90b86)) (q (w 0xf2c022856903ca 0x3cb449085470a86 0x237410e82d51482 0xbcc48d866b0ed2) (w 0x37d2799c2f11082 0x143c60686130376 0x13647968505073e 0xbbc32e88df123a))) (q (q (w 0x22ac2b282f51026 0xe3c5278927118a 0x2f9402483868377 0x6ec49081710a8e) (w 0x1a8c26a8f3317d2 0x46408980fd0cc6 0x1b244c48a290222 0x19245168b1f1496)) (q (w 0xbcc32e85a90f56 0x293c1e8891f05e2 0x189c4628565124e 0x223c04f8871071e) (w 0x237448d88411156 0x199c0b78f4a8377 0x16dc2e7807d083e 0x1bcc3d58add0b66))))))) (q (q (q (q (q (q (w 0x1d1c6678544870f 0x199c0568049087e 0x5c45f280790156 0x1a8c3b4838709a6) (w 0x3f4331866b0d16 0x1b24692829b0232 0x19245f48b1f130a 0x6ec49282270f56)) (q (w 0x210448d88dd07a2 0x189c04f8871111e 0xbc4179865d071e 0x249c46288ab0aca) (w 0x37a43f641bb949e 0x18740f283d198e2 0x13e42b5850f1246 0x12e40bc84cf0ee6))) (q (q (w 0x178c6d18f4f096e 0x46c27988df123a 0x10e421e8bae883f 0x1f42da85e11232) (w 0x5bc16c801f0cce 0x19ac0e381cb0f16 0x9fc149832d01fa 0x107c49282271a4a)) (q (w 0x2b7452586c91692 0x46c3d58649145a 0x189c420891b11ba 0xbc417982ef0cba) (w 0x107e2ff82f51026 0x119c4908c2d1bb5 0x5e430e84cf09b2 0x126c25b8c0d0a56)))) (q (q (q (w 0x178c6d18f4f0aaa 0x247c32e88df123a 0xcb468a8f52887f 0x1bce11382f304f2) (w 0x2462514c0c51231 0x2f9451486670186 0x1e2c79d84d302e2 0x3f4331866b0d46)) (q (w 0x1b2437981190226 0x1eac3248add1496 0x107c21f8925044e 0x189c420891b11ba) (w 0xbc417982ef0cba 0x6ec2ff82f51026 0x223c45588c50aca 0x6ee1c7809f10e2))) (q (q (w 0x7c28c81dd1dd5 0x104420891b11ba 0x107c591827c883f 0x46c17081c7039a) (w 0x143c2888ee6883f 0x9c0e584fb03b2 0x7646cb4565803e 0x144401189230396)) (q (w 0x135c27c84fd0a1e 0x159413e8efb0e8a 0x107c0b781690a32 0x210448d88dd1242) (w 0x3b4417040238236 0x159456a441f82e2 0x9fc0b781690522 0x237416e829b04f2))))) (q (q (q (q (w 0xa4608d88411236 0x248414882270045 0x292c3648b49083e 0x19245168c651446) (w 0x1082011c11b0f56 0x272c57242918636 0x262410e85c30b96 0x107c49084d9145a)) (q (w 0x8c48f87ab1446 0x2c8c13c441f8caa 0x195432486c9083e 0x30345c78b2c883f) (w 0x15542ad86451246 0x29043a184d51bb6 0x2dc418f8a290cce 0x384c79682e11242))) (q (q (w 0x237410e822504e6 0x237c420891d1236 0x464088891f0b52 0x164449144218226) (w 0x141457e85550a1e 0x70428cc4d914fe 0x2a2c16e892102ce 0x247c20f81110842)) (q (w 0x1eac58f8a230046 0x268c3b68a2d1312 0x2c8c692441f8caa 0x134c2e885b28843) (w 0x270a2adc74301fa 0x4642ad8667017a 0xa6c0b781690842 0x89c58d8a8b05ba)))) (q (q (q (w 0x2b74364841f124a 0x8c3d586491446 0x22ac420891b11ba 0xe3c04f8871111e) (w 0x8e49386550376 0x365a14dc0571dd5 0x143c2888923041a 0x210c2b58c0e883f)) (q (w 0x144420f89230522 0x248c1038d96883f 0x107e2878511083e 0x9f414d801f1481) (w 0x1086420891b11ba 0x368c53e85730ee5 0x9e41488843043a 0x391414582bf058a))) (q (q (w 0x1924364811b09e6 0x3b4458d4565911e 0x1eac5118565124a 0x123c4918659111e) (w 0x1bce2968dd48acb 0x2fea148c31d0522 0x14ac3af861d1422 0x11142aa836b1bb6)) (q (w 0x190c6d1849b07c2 0x29f42e284cf0522 0x248c32c88df123a 0x24842f1891f091e) (w 0x376c2aa8da29387 0xa462f184cf0522 0xd841b288e911d5 0x1d7414888e982f2)))))) (q (q (q (q (q (w 0x247410e82dd0da6 0x5c42f1848f11be 0x22ac1c78f291242 0x3ca44e1809f10e2) (w 0xe3c0dd8565123e 0x8c455809f10e2 0x196476886ce8acb 0x22ac2b28925044e)) (q (w 0x8c2478923111e 0x71a011c1bb071e 0x177a2b2c19f02d2 0x183c309878908e6) (w 0x108414d814d0cce 0x7645c3827d003e 0x89416a81cd038e 0x189c42088dd043e))) (q (q (w 0x249c32a85a905de 0xa6e08d85651312 0x16a429e841f1999 0x10867688be4883f) (w 0x1d1420f892102e2 0x159414d82791df6 0x28b452586c91692 0x246c49386550c92)) (q (w 0x210a14dc11b1082 0x143c62b82bf058a 0x34fc2b984cf09f2 0x270e0438244883f) (w 0x15fc53e85c10212 0x2d2420f87730aff 0x248c1f08659145a 0x123c2f18da31e9e)))) (q (q (q (w 0x6ec1c788ab0536 0x46c279802305de 0xa6e04f8871111e 0x192436489ef1a49) (w 0xdf220fc9270caa 0xfe420187630dd6 0x196427d85951dee 0x1b2c04d82a886fb)) (q (w 0xdf428a869f0086 0x95c08d81cb003e 0xa2c2108171195e 0x1db42b28d2504fe) (w 0x268c52586c91692 0x248c32c8649145a 0x89c20f85ff091e 0x237408d829b124a))) (q (q (w 0x223c45588411236 0xe3c313809f10e2 0x8c17781bb0656 0x246402284988087) (w 0x1044307814d1482 0x13642e185c90b96 0x1c44420891b11ba 0x87451689891342)) (q (w 0x1b2413e801f038e 0x27c43881cd111e 0xa6e45586491496 0x190452085cb1e69) (w 0x376c2a38555008a 0x1a2c4e580aa8553 0x13542e187430b96 0xa6c49082a9099e))))) (q (q (q (q (w 0x7645c3827d003e 0xb5c16a81cd038e 0x246c46e821d044a 0x1eac58f82ef1082) (w 0x159451689890d92 0x249c32a86491496 0x10c48f841f124a 0x27c43881bb0046)) (q (w 0x2ae1c788ab111e 0x223c05589ef04f1 0x249c32a86490d92 0x376c0228a9a8157) (w 0x67c0d389e10a8a 0x27842e585888537 0xf2c02286410ad2 0x13546ed85470aaa))) (q (q (w 0x198c33586a30ed2 0x3cb4490829b1482 0x87c11282d504e6 0x210448d88dd043a) (w 0x44448f82ef0c4e 0x87e2d481130232 0x2482112c5e90c85 0x59c0b881c10a32)) (q (w 0x2c7c48f821f0842 0x26243248a4b0f56 0x4444d1876d145a 0x19541138420843f) (w 0x1744335429b924a 0x1f426985b50e8a 0x1eac56e855b070e 0xaa44f78be88553)))) (q (q (q (w 0x5bc0b4855b0cce 0x2494113829b02e2 0x2ac08c8113043e 0x249c32a87ab15ba) (w 0x22ac420891b11ba 0xe3c04f8871111e 0x2ae02180230376 0x3ca453e82911241)) (q (w 0x223c10e8227124a 0xf84148857e843f 0x178c6d18f4f1242 0x27c43888ab1e52) (w 0xe3c247802305de 0x10c48f80ab0376 0xa6e3a28f448523 0xfe4203801f00c9))) (q (q (w 0x52c0a881cb0b2a 0x5bc14d867f0cd6 0x9fc12b842102e2 0x210448d856504f2) (w 0x1b2452587ab15ba 0x19644d1876d0c92 0x52e1c8852080cb 0x1eac58f821f0841)) (q (w 0x1f475e429b923e 0x134c3a2866904ae 0x3d4412e85b30b6a 0xa6c0b8816f02d2) (w 0x249403281190226 0x2b74364821f0522 0x23743d58649163e 0x223c45588411236)))))))) (q (q (q (q (q (q (q (w 0x17fc48f80230c4e 0x196404f88710086 0xe3c055848f1246 0x15ac2d140238376) (w 0x13642f48f008087 0x27e2248c6880cb 0x197445582f716e9 0x34c28e40ab9252)) (q (w 0x5be26c8d6e82d3 0xbdc32e81690c0d 0xa9c3f689291156 0x210a055c9270156) (w 0x210a0b4c2af0572 0x37c3f641bb8a62 0x1a8438e847c843f 0x6ac0db85508523))) (q (q (w 0x16942bd8c6a8537 0x10246ec42a98b46 0xa1a1bec2a905af 0x8d4142438799f6) (w 0x107e0b882dc871f 0x108610782091085 0x764357805d0f8e 0xb7403f822c88fb)) (q (w 0x354409422d85c2 0x147632e8bbc8a33 0x2802290c18103a5 0x1e7428e455b8a1e) (w 0xbdc32e851d9346 0x2ac49489190942 0x2ffa055c8c51156 0x395a2b2cc6104ca)))) (q (q (q (w 0xadc42185f703ee 0x3964143457b855a 0x162613386408aff 0x7dc0c08e5903a1) (w 0x162613585888c0f 0x24742b586071086 0x37d463f8ba88ccf 0x1e3c36f89270fda)) (q (w 0x1dca33fc65d1346 0x1a2e11a86ad1d6a 0x343c6c18ec71085 0x13442db468b8d16) (w 0x3564156867e8d97 0x4d43b9471d8046 0x1d8e12f86ad03aa 0x9324f7cc2717e9))) (q (q (w 0x1d8c42181a11cae 0x371433388df123a 0x15ec33f46678046 0x15ee011871d0cce) (w 0x63409a84dd15f9 0x3974735838f16b6 0x15fc30381fd1ab2 0x15fe46f891d0ad6)) (q (w 0xcd44d681d90dfd 0x16cc28786050c06 0x44448f84d109f2 0xa141438d0f043a) (w 0x28b436f8add1692 0x1a2c49289a30f56 0x8c32e857f1242 0x2ac462857b124e))))) (q (q (q (q (w 0x126c402457b9246 0xcc43738a110992 0xfcc6de881305ea 0x16842d18c270c2e) (w 0xabc0b48d590342 0x197445588df0516 0x30ec40941a18046 0x188424d8c0d08ce)) (q (w 0x32142f883970a5e 0x237c48e81d91ab2 0x191a2bfc0231156 0x2e14522849b05de) (w 0x17c42cc862108ce 0x19740ec8d59190a 0x13e2301c0231246 0x28b45a486079e8e))) (q (q (w 0x2f84287892509a2 0x343c48f8773190a 0x10a2323c9210046 0x298c2e08ce30482) (w 0x1c02333c5e30b86 0x2d2442184f90af2 0x13445168111024e 0x191c3338925050e)) (q (w 0x8c687891f0ee6 0x39b2301c6031242 0x168470285210a62 0x237c48e856b0afe) (w 0x15ec0d086030046 0x2ac462865d1246 0x197414583e28343 0x190c6fa8bca8af7)))) (q (q (q (w 0x1e3c77783348aff 0x219a301c65d0dbe 0x239c24e876d08ee 0x237448f87491346) (w 0x752323c9271236 0xfe4323868b826a 0x189c32e89051232 0x1bfe2bd853d0046)) (q (w 0xa238ec68b0045 0x7bc0f582f11e7a 0x2d2419a833109a2 0x268c51686df0c06) (w 0x210448d891f0a22 0x249c32e802304e2 0x15ec38e40299156 0xa2c37f89210052))) (q (q (w 0x6840558627118a 0xa944e6460390e2 0xbc419a8dc707fe 0x1b7c3b689e905e6) (w 0x1bfe32e89a3148a 0x241448c83f90c8d 0x2412323c53d0cba 0x343c323471d87f2)) (q (w 0x191e313802310e2 0x190423985cb1371 0xbbc20185551c62 0x144452289e91b8e) (w 0x1d8e32e89a30eda 0x7ac07e871d0ab1 0x1444420891b11ba 0x1d8c32e82a1054a)))))) (q (q (q (q (q (w 0x247c01482a50542 0x189c420891b11ba 0x343c0114029924e 0x180c32389210052) (w 0x21c40d080ab118a 0x15cc58b8da28053 0x15644bf84dc8ab3 0x5a42b981810a9e)) (q (w 0x385c53645598046 0x29143b682ef0e3a 0x180e0ec865d1346 0x298c62b83a909e9) (w 0x3d3c1d48c0c89eb 0x3cfa323ca6318ae 0x74c0938c610302 0x3184143476383aa))) (q (q (w 0x180c3b148678bc6 0x343c2ac80230b0a 0x3b722acc0230ab2 0x180e2f18a7d13f2) (w 0x15542c585d70c89 0x1e2c79d82d50a86 0xcc46698bc305de 0x1b7c58f8add066a)) (q (w 0x249426889a30f56 0x189c420891b0c06 0xf8c15d87ed0bfe 0x1974145802302d2) (w 0x248448f87731156 0x2acc2ad859485ab 0x368c372840709be 0x6dc0d983350f8e)))) (q (q (q (w 0x8c32e81d91dd2 0x5a416a813503aa 0xb56011828b055e 0x17c429b83a90c41) (w 0xffc64343e3990a 0x119c33589ad170a 0x16cc64786230446 0x143c28985150332)) (q (w 0x318427c88430b96 0x23741438111024e 0x8c2c288411236 0x2d243d58add124a) (w 0x144e455891f145a 0x1344289810507c5 0x8c48f8867124a 0x248416a8d0f0b0a))) (q (q (w 0x21c40d080290ab2 0x2ac462865d0046 0x15ec5618d968053 0x17da0d0c56b123a) (w 0x399c16ac8430366 0xf8e2b5858902ba 0x13242e5849b1609 0x2624508860f0a27)) (q (w 0xbbc19886e30dce 0x309c1f9850f17ea 0x6841f180431b2e 0x197446f891d0ad6) (w 0x6861458927037e 0x210448d86ff123d 0x156652189da87c7 0x197414581a11246))))) (q (q (q (q (w 0x17ac5bb86408343 0x398c57e455b8cba 0x2a940ec855b09ba 0x6fc48e81050212) (w 0xa4055856b118a 0x15ee02e83ec8ab7 0x23142c5c65d16ed 0x180c06686448c07)) (q (w 0x210c0af89fd07e6 0x3360ec80ab0ad6 0x2bf420985bb0509 0x2ac06681ab0366) (w 0x78c30140cd8046 0x17a41b584090f8e 0x2fd41928c0d160a 0x10c5528c270206))) (q (q (w 0x249c46f891d019a 0x2ac2b588c50342 0x17da066c55b0052 0x15340278191035a) (w 0x156c06684dd15fa 0x2ac2b58029037e 0x156e11a86ac819b 0x2efc24b46ff89b2)) (q (w 0x1b3450e876385c2 0x204c17a83330dbe 0x2474606891916e2 0x2cb2433c49b11be) (w 0x76410988670816 0x1d224e6c56b118a 0x126c4e6804307e6 0x22ac0828109072e)))) (q (q (q (w 0xa40df88c50cba 0x6b45fa49cd8156 0x10c7938c271086 0x237c48e8e6714fe) (w 0x5541434a298ad6 0xb5401181a11483 0x2bf216ac1bf1452 0x210c5fa81ad0dfa)) (q (w 0x10c6cb8f27184e 0x15ac06689cd05aa 0x249c01188df123a 0x231405580290342) (w 0x68624d8642819b 0x249c31383e31155 0x248c0f280ab0a7a 0xb5601488c5019a))) (q (q (w 0x1b7c4ca871d0041 0x8c138891b11ba 0x192010c4f30a7a 0x303432286430ae2) (w 0xccc17782f51026 0x210c097839f0042 0x197445588df123a 0x1bfc26c81e50c4e)) (q (w 0x100c79840218046 0x27a42638cdd07fe 0x265424d8a110dbe 0x6b40e386450d6e) (w 0x396c53f811102ce 0x136401081030ae6 0x22ac420891b11ba 0x248c0f289270cba))))))) (q (q (q (q (q (q (w 0x323c21884c68043 0x1bdc26985cf08e6 0x33741ff84030e8a 0x268c36f873113d2) (w 0xb542798021124a 0x14f4066892303ca 0x22ac420891b11ba 0xa405588c50cba)) (q (w 0x119c1d64021924e 0x3084299803907e6 0x30344218749098e 0x190432285eb0936) (w 0x268c39888df123a 0x19665f89e48073 0xcc2066c8ab0cba 0x10e42ef422d845a))) (q (q (w 0x12d216ac60f0c26 0x239c1db83b308e6 0x16941f989050e92 0x15542a282d50a1e) (w 0x19ac01c86f90f16 0xbc4196881319aa 0x76c11682ef05ea 0x210c0a180cd03b2)) (q (w 0x8c13888411236 0x1e3c36f81710c4e 0x2c7c32486731346 0x16a4455865d0f56) (w 0x2a940ec80648073 0x22ac48e81030af2 0x8c2ad803880cb 0x33660c85688073)))) (q (q (q (w 0xcd417982f1054a 0x8b64d186df148a 0x241421683710ddd 0x10241b5876509ee) (w 0x309c3e385690a1e 0x78c0ed85a10b46 0x15541e5822d03b2 0x24942688ddb0a8e)) (q (w 0x161433f80650072 0x210448e891b11ba 0x5c4493862711be 0x2d243d58b1f123e) (w 0xe632e88ab145a 0x27a41ff8403133d 0xe449181e500cb 0x1dcc4d186df0f1e))) (q (q (w 0x9c4420891b11ba 0x22ac493865d0046 0xf2c2b440399242 0x8b658f8ddb0a8e) (w 0xbc419a82a51e05 0x291436f8a4b05e6 0x210448d89a30c92 0x249c32e802304e2)) (q (w 0xb5627988ab02e2 0xdc3b08f0b02c9 0x2e3c1c284cf1bb6 0x1694282850b0aaa) (w 0xde294812f0b42 0x596293840b0b49 0x78c3e380d90cfd 0xe601c892105aa))))) (q (q (q (q (w 0x19216ac1e51489 0x19744d186df0f1e 0x248401c892303ca 0x246c46e89270042) (w 0x8c13888ab1082 0x8601480ab118a 0x5a41f981b30085 0x119c5088a630992)) (q (w 0x126c19984bf0dce 0x8c6d18b9105de 0x3caa01cc56b0cba 0xbd40c888130356) (w 0x1534522804f05de 0x247401c84dd15fa 0x15ac32e88ab11be 0x13241458b588073))) (q (q (w 0x17bc40984a30c42 0xdac79182ef1232 0x10242988bf5187e 0x365c61387c707e6) (w 0xe40ec81e30086 0x197446f891d0ad6 0x104c0b44039837e 0x237c48e85e30c8e)) (q (w 0xf2c08a80cc80cb 0x28c46ed8547038e 0x13443d58a1b163e 0xbc44098065124a) (w 0x291417782f305ea 0x189c01188411236 0xe7e45581710b0a 0x199c10e828b13f5)))) (q (q (q (w 0xeb601188ab14fa 0x19ac1e587690ad1 0x2c7c1118ddb0a8e 0x249426887ab1516) (w 0x189c420891b075a 0x77c45581710b0a 0x1eaa1d6c39f03b6 0x1da449284d1045a)) (q (w 0xbc4409866b00ca 0x76c1d682ef05ea 0x1dcc0b8839f03be 0x246c48f80391242) (w 0x197401188ab1082 0x154201cc5850c4e 0x5a40b3862312fa 0x241417781b308fa))) (q (q (w 0xa2c4c34065923a 0x2fd424d8eaf0992 0x7642f780650c8a 0x27f46cb83f310ee) (w 0x197446f891d0ad6 0x8c01c8525190a 0x15e401b884280cb 0x7640f18db90f8e)) (q (w 0x149464288ab148a 0x2eda01bc9210046 0x140c42185791842 0x204c21f84df179e) (w 0x19401b82ef05ea 0xe42798525190a 0x8c32e88ab11be 0xe60d68a7e806f)))))) (q (q (q (q (q (w 0x248c032c1e50b15 0xa44628021006e 0x127448c422d8156 0x19ac23386f7170a) (w 0x143c28a83ff0c46 0x15542c88bb30b26 0x13744d1876d1cca 0xbd417888130c8e)) (q (w 0x23740b48f3905e6 0x237c420891d1236 0x247c011865d1156 0xa2c6fe8622873f) (w 0x101c23383350f8e 0x1b7c0d581af07e6 0x268c2a78a6d170a 0x191426e849b10ce))) (q (q (w 0x22ac1cf85731b46 0x248c0f281bf0cba 0x1c746f0439f806e 0xece1ce850a875b) (w 0x210c295812f18f2 0x190432285f110ce 0x120a1f1c8ab0046 0x17bc638812f0766)) (q (w 0x321430f86231086 0x5a60b488df123a 0x14ac1b58c0d1671 0x204c1f1857102d2) (w 0x24741d6833305ea 0x197401188ab11be 0x19741d6833282d3 0xeb419a43b383ca)))) (q (q (q (w 0xeb60f2865d0516 0x59c16c8e9b0aa1 0x4445258a1d038e 0x131c285873d0e62) (w 0xeb43118467073a 0x219c29583b31232 0x5a42b986450936 0x1974455822d073e)) (q (w 0x8401b892303ca 0x5a601488c50156 0x19ac115878b1e75 0x71c0a38045023a) (w 0x28c419a854713c2 0x286c36f8b1f15ba 0x249426889a30f56 0x5c4420891b11ba))) (q (q (w 0x1142f188e8808b 0x1dcc52282f305e2 0x189c46f891d123e 0x248449181e50bfe) (w 0x4760f28f38808b 0x3bd2116c5f11b4d 0x119c1ce848313be 0xa2c30f86230bde)) (q (w 0x265450886df066a 0x140c08881c70d6e 0x248c0f2865d0a0a 0x14ac609439f806e) (w 0xe7e46f891d073e 0xa1a1d6c65d0d69 0x143c2c8877718ce 0xeb40e381110a0a))))) (q (q (q (q (w 0x10fc26f839f0aaa 0x13cc08e82f51026 0x24840b88065008a 0xdc49181e502d2) (w 0x8c45580290042 0x8605588c50cba 0xa63d58b1f0a8d 0x1d5c1c6403789a2)) (q (w 0x99c14140458cd6 0x34c3f6406584c2 0x2c720b4c8130157 0x158c2d0439f876e) (w 0xece15a8284875b 0x201a1f1cd4b11ad 0x6cc1944409852e 0x11b478a89148653))) (q (q (w 0x10c66d08b73170a 0x24da21cc79b1121 0x230a21fc96f0942 0x5f46b3447d9982) (w 0xa4c0f480fc896b 0x7a61988333051a 0x722269c1e315f1 0x2614525833315ea)) (q (w 0x34c218455b8e7a 0x1edc6d0874a8863 0xa5c2b1c7d701a6 0x11b43e08b730f7a) (w 0x1ccc75887d28ad3 0xa1418284c7047e 0x15a406987b71b42 0x1f5c3ea87c108da)))) (q (q (q (w 0x1f522c5cb730862 0x3632218c4310ad2 0x43c00a800b0022 0x3a2c4ce45699d22) (w 0x3b34236882707f6 0x191e1458e771d1a 0x132423683fb1229 0x11b43cd4667898e)) (q (w 0x235c46388d50cff 0x199c39e89851576 0x36843238d8900a2 0xadc1458b7301a6) (w 0x10c62c58431055a 0x1f543e0846d0ac5 0x2dcc2c5828b0862 0x158e0d882ea8863))) (q (q (w 0x364218458b8372 0x30cc298889a8863 0xd0c1a384648c8f 0x7140ea80508d6b) (w 0x379a0e2c1d90222 0x119c21c46f98316 0xa4c0f683348dff 0x1c344e481e883db)) (q (w 0x11a420081ed0dee 0x1e6c53686df08d6 0xc1a0f4c4a11346 0x13641ec46d98db2) (w 0x15d62ba85508e3b 0x83c3a2c5310759 0x16f42df8d408e97 0x362c25888148b7b))))))))) (q (q (q (q (q (q (q (q (w 0x6e40d98db88b7f 0x219e71c8a6c904f 0x23a66d08b7301b2 0x2dcc71d85bf0991) (w 0xc144d1873101b2 0x16fc28e497d96e6 0x34c474897d16e6 0x3c5446144318862)) (q (w 0x12c45b985bf8f82 0x36446b80d31016 0x78c52244318862 0x131c23687d491d3) (w 0x38ec63b46678cce 0x38e463b497d9042 0x199c4be84b112de 0x1d161068744930f))) (q (q (w 0x2cc43e283f90fa1 0x12340d58b68933f 0x10c606d8430891b 0x17ea4e6c52d0a15) (w 0x1b7c55d49fb889e 0x11bc3f24a299346 0x2b0e1fd89069537 0x2bd626384cb0942)) (q (w 0x29b45c283fb1bf1 0x11241d4848295f3 0x188a58ec6210c3e 0x12846224b238906) (w 0x14c410785a49673 0x5f40fa81d296e3 0x2bbc66187e096ef 0x2bbc5a287e4970f)))) (q (q (q (w 0x10e621c88a095df 0x35425a2c46f0f35 0xfec3e44bbd830a 0x2fee6d08b84977f) (w 0x7ec609c12703a9 0x43c0088eca9833 0x17c416086209843 0x29f45bc8e8c985b)) (q (w 0x26405d4c338bc6 0xb5616a881c8133 0x30341b585770c89 0x31161458aba9877) (w 0x1f24499846d15d1 0x15a2632c555126e 0x3a22633c2b7055a 0x319c1424c69862e))) (q (q (w 0x3c0c982ea98cf 0x158c6d385f10492 0x2e564a48b9498d7 0x31de7468c210a9d) (w 0x31c22b1c3170ac5 0x5e43b983510ae2 0x2de462b847f0a5a 0x178c11c88030592)) (q (w 0x30b4124447f89de 0x15dc009800f18e2 0x13bc1758c6b0326 0x267c4d64c6b8ac6) (w 0x2de47a18467190b 0x18e41248803002e 0x2442643c4ef0626 0x275a429c7c510a6))))) (q (q (q (q (w 0x275e3e4893300ba 0x27142c986971039 0x267c4b9885313ae 0xbac63581670ad6) (w 0x1442b18555190e 0x202c1fd869690a7 0x275e46188c70f82 0x214e2b1847f10a6)) (q (w 0x168c643c99f14d9 0x113c0d584bb07b6 0x191432082eb0936 0x2b9c2df4caf862e) (w 0x368c5c882ef0936 0x23a43e445bf8bc6 0x26447a088029987 0x23a452287cb03b2))) (q (q (w 0x1440c982eb05de 0x1322666c249001e 0xbac24d816716c2 0x30d436f4b618c8a) (w 0xbbc17283330aa2 0xfec0f1805d16c2 0x1cf25b0c9070f92 0x131c0888c359a46)) (q (w 0x1ea4233850b12e6 0x153426e8c7b0a5a 0xd7c1ed83d7070a 0x126c22781670976) (w 0x191432082eb1006 0xe166e6805114ca 0x25cc16a84a3097d 0xf5463d87a908ce)))) (q (q (q (w 0x153c1e184dd1d1a 0xe1417782e50aa2 0x3c0048ccd16c2 0x373465785bf0492) (w 0xb564eb805110a6 0x2acc199859311a1 0x132c39e8737130a 0x187c298899f12e6)) (q (w 0x30845bc82c908ce 0x14427785550c72 0xccc533438585de 0x2614559899f12e6) (w 0x1cf439b850f0a62 0x119c05c84c70c3e 0x2e446198e8d0936 0x12fe02885e314fa))) (q (q (w 0x16fe0f1805d0d5d 0x1f12357c9070f92 0x105c41b485391d2 0x1f4c3e784a314cf) (w 0x10a474c8e90f6e 0x29b40ec899107e6 0x1edc2518991948a 0x1abc42988e90b7e)) (q (w 0xe1425f89d700a2 0xbb4177831702ce 0x10c416a82e91d82 0xaa216ac0d901a6) (w 0x104c0d585ef13de 0xe1618b856305d6 0x15ac401831318d5 0x11fe1c2847f1e86)))))) (q (q (q (q (q (w 0x119c20b8d610989 0x187c31188d30b96 0x200c164853118ae 0xe1410e847f1b9a) (w 0x131223fc8cb1182 0x76423381c914de 0x3d0c29885a10c46 0xbb46b281670592)) (q (w 0x128c1c2847f1d82 0x230446883fb00ba 0x232c46187c11016 0x364028865d0cb2) (w 0xb542188a2501a6 0x11fe18b8e8485ab 0x12fe33384a312f9 0x24543e281e31db5))) (q (q (w 0x30242694667911a 0x22443e4846d07f6 0x26ac25f46af926e 0x199e33386af12fb) (w 0xa5c3de46af80a2 0xcc40f189ef8faa 0x2a443574a6f8666 0x1f042368cc08d5f)) (q (w 0x2a4435788c311aa 0xb5616a80d301b2 0x1abe4d98b111709 0x2ff2588c49b16d5) (w 0x3cc1414b6183ca 0x2ff6005801116d7 0x30ce15d8aad1b39 0x31ae3e281e31991)))) (q (q (q (w 0x267c4b98c350995 0x188c23384811d9e 0xaec028815502b6 0x30d42644caf8222) (w 0xd6c1c2899f12e6 0x19142f7849b0976 0x32bc748856313f2 0x2ab402882eb02ce)) (q (w 0x1f0261ac1110576 0x72c657c8c300ba 0x1cf44c28a4b0666 0x3b3c4cf89730996) (w 0x56c31184670902 0xbbc18b880302aa 0xaec5568051186a 0x2922240c1110462))) (q (q (w 0x3d0c2d04a4980ba 0x30cc40187a702aa 0x196446088d1070a 0x8c415d8aad0cba) (w 0x36414282870902 0xb5421882bb01a6 0x63c5b0873a8903 0x15540288c91138a)) (q (w 0x2ac404c47a79ac6 0x56c3d38ecf06c2 0x200c096815902aa 0x358c0b3856318d6) (w 0x2a440288a6505d6 0xa14118823f155e 0x12fa04cc2870222 0x25cc63283331426))))) (q (q (q (q (w 0x23a4661412d80a2 0x4b62b5812c8f4f 0x153c2758eb709b9 0xb9442987a7025a) (w 0x8fc04c82ef062e 0x2665488051050a 0x200c11f85631ac5 0x28e2096ca6505d2)) (q (w 0xda61b383690976 0x2a4404c897d118d 0x4b618b812c8133 0x26415b82ad0ad2) (w 0x10c406980d906d2 0x4b204cc48105aa 0x12843e4412d8206 0xc144b442d58fae))) (q (q (w 0x284c4ed4431903a 0x3084176448197ee 0x156c26445639006 0x34c40989190946) (w 0x1f1c1fd805d03c6 0x14404c88c5120a 0x156c32e88c48ab7 0x12ac37b40998132)) (q (w 0xbf4335455b895e 0x26606c80988ad3 0x188a429ce9118cd 0x7a445648e98516) (w 0x229445787bf117a 0x219a0f4c885105a 0x34c6d08a990a3a 0x7a60108b7303d2)))) (q (q (q (w 0x34c40486971159 0x147645487bf07f6 0x3f402e86770039 0x7b440b88011022) (w 0x261417a82f105e6 0x291434287071422 0x19de0f189a10c92 0x2b9c4c885e30f4d)) (q (w 0x1f243e282f50946 0x19de02886770f6e 0x201c1fd81e31e91 0x19dc44688910f7a) (w 0x147402880ad01a6 0x197404c802103d2 0x34c33341e981b2 0x2a4404c802100a2))) (q (q (w 0x231a0f4c0d903d2 0xfec069880b0d2e 0x300479b451d9186 0x178c46984171a3a) (w 0x1c0c61246678b96 0x23346b9850f0236 0x309233bcbd90c3a 0x1cc446687039502)) (q (w 0x119c05c84c5159e 0x289425186670cee 0x230c1fd80d31016 0x2dcc548865911a2) (w 0x8402887c10a3a 0x2640f488a3110e 0x29c426440b981b2 0x22b414384a30222))))))) (q (q (q (q (q (q (w 0x1740f4c0d31012 0x1efc0f188a907f6 0x26405c82bb00a2 0x874367451d81b2) (w 0x19de1918e848ccf 0xbd43db8a491021 0x241c06088108f4f 0x1edc06087c890cf)) (q (w 0x72c16f886700ba 0xccc36f89950d9a 0x30436747a78f4e 0x78c3db87c905ea) (w 0xa14088821d0f4e 0x147415d80d3050e 0x147606c80510172 0x18323d3c46d19a1))) (q (q (w 0x3342306c4e909ca 0x204448387c503c6 0x22a423680d301b2 0x26146224867922a) (w 0xfec02e873d03d2 0x22b43df84bf03c6 0x7a643380d301b2 0x1f543db87a70f91)) (q (w 0x24dc7a48820897f 0x34c25f83fb13c6 0x2e428e81e910ce 0x36404c80510042) (w 0x34c4be87c883d3 0x1440f481e301b2 0x7a628e80990042 0x7a225fc1550b41)))) (q (q (q (w 0x3644eb41e98cba 0xa1a28ec1e901a6 0x115c26247a79d42 0x1c1c5088f3707de) (w 0x128c35886b70e42 0x10c6138d0690cf 0x233a4bec56b0aa2 0x59c0ec897d02e2)) (q (w 0x17443381cd0396 0xa1c3e0811107f6 0x36440588c3144a 0x196415d88d101a6) (w 0x228c28e8b731522 0x14401080b903d2 0xa2c14340998132 0x2e60e583350222))) (q (q (w 0x7320f4c5250c45 0xd2c281451d82ce 0x82463b499186a2 0xba24e2c56b0086) (w 0xf1c24b49d78472 0x127c3d58a6d0e42 0xcc44ed8430878f 0x447488ec08863)) (q (w 0x292618a8d9e944b 0x62538c9c91de1 0x158a00cc00b002a 0x200a2b1c313062e) (w 0xbbc0de4aaf84ca 0x2d86298862295cf 0x12e619184b91a65 0x3006311815b050d))))) (q (q (q (q (w 0x2daa5fec80317f9 0x2bc44b04b6b81ee 0x15cc1918da295e3 0x30d612c86309867) (w 0xdaa622c5fb0c41 0x55c2824c658972 0x1a540634c6782c2 0x358a002c081000a)) (q (w 0xb245b040819a4e 0xb042f38620818f 0x2d8608d8e428d2b 0x2442635c37509f9) (w 0x210a63bc90f0aae 0x102441043118622 0x223414b89148813 0x2c00a873e9923))) (q (q (w 0x2ab43a54cc38022 0x2c00a873a8e97 0x105c2db473b8022 0x197465f4ccd844e) (w 0x211447089b0997f 0x23d44d84ccf9256 0x24c24d8c8551286 0x3992668c9630942)) (q (w 0x260a66ec54f035a 0x33ee2e085c3010e 0x270e2e089c30b85 0x2b861ba84d115c1) (w 0xdaa68ac1b90a9d 0x179c30f4d238a6a 0x34ce0888d7c9a4f 0x1ea26a5c4a31015)))) (q (q (q (w 0x6ac6104d618aee 0x2626c6c15f1b17 0x46c719409981b6 0x367e18e85f69b3b) (w 0xba4176830b1841 0x257424789609bb3 0x547874de192c6 0x81c7464dfd9006)) (q (w 0xc7418d8e8c9c27 0x39162ca87d09c63 0x395e18e831b1ced 0x3966130826d0b85) (w 0x398e32c864f12d1 0x399e45b817112b9 0x2ff2736ce8d1bf9 0x8525fec10f002a))) (q (q (w 0x1912742c1050212 0x5c457547158e2a 0x156c33c801c95d7 0x33cc7258c209d13) (w 0x1743e34e4b9d1a 0x3a862588bf69d37 0xcfa758cf1b0f8d 0x2c743214eb5840e)) (q (w 0x4400588469d97 0x15ac6284ecf802a 0x1cee4a2873a9da3 0x3b763f5847b1229) (w 0x3b3a773c28b0d5d 0x267c38a4ecf925a 0x11ec3da4eef836e 0x132476e83fb0faa)))))) (q (q (q (q (q (w 0xabc6504ef5898e 0x17dc6db86449def 0xc742bc8413040e 0xcfc0ec83869b6f) (w 0x36dc4cf84ca870f 0x3bbc62c4db79bea 0x35c6db82b517e2 0x39da6dbc31d01ba)) (q (w 0x123c5fe831f1dce 0x128c39d8a391986 0x132c26383f90936 0x3b0c767884308de) (w 0x6fc04c89ab1b6e 0x3b344d58db69987 0x330e0df80991986 0x3a14132848f0afd))) (q (q (w 0xc6c71e80dd050a 0x6fc04c8cc30556 0x2f8e6108be28aff 0x330e1588a41067d) (w 0x20443e284a315f1 0x397c71d4af9920e 0x26ac77a84cb07f6 0x26406e80d715f2)) (q (w 0x2fc464249ab837e 0x15fc15880dd1356 0x119c6008df49357 0x2642bf82b11356) (w 0x1f2c00c457f837e 0x1f94237847c8033 0x15fc46281bf0132 0x11f406a87c088fb)))) (q (q (q (w 0x2f14405447d8afe 0x2643f2846f08fa 0x15fc0df88c7118a 0x331c0d88c3088fb) (w 0x38e07182d48aff 0x26ae3ff847b12dd 0x132c26384a11c71 0xecc1328bfc95f3)) (q (w 0xece3d78aad040e 0x26ae77a84a11355 0x2f163ff846f1251 0x1fe24d5c9ab15f1) (w 0x2fda57cc7d91d42 0x2be423789231b42 0x2dfc6d64af9978a 0x1d142988351069e))) (q (q (w 0xac40838103020a 0x168c06e840e97e3 0x9841b283270366 0x187c1d482850906) (w 0x18d42e585550f5e 0x30c617782b50c66 0x1fd25fdc0d717f5 0x2f5c6184cc788de)) (q (w 0x119c5e283b318b2 0x36840df809917f6 0x3a9a1d9c2b501ae 0x2ab41d980318062) (w 0x6fc04c8f1f056a 0x39121d9c0d71b42 0x3740ec805d133e 0x18cc1778c59070e))))) (q (q (q (q (w 0x1ccc5258ab314b2 0x2be42e5873d0e6e 0x37e45e287af0a1e 0x2645fd84671c1e) (w 0xecc06b8da1037e 0x123475b4387856a 0x36841c38f1e8767 0xe1e0df809901ae)) (q (w 0xa1c142823f17fd 0x41c0828bf10766 0x330c1938f1f0562 0x36841c381050206) (w 0xe1e0df809901ae 0x18d2193c0d7064d 0xf8a1d9c91718ee 0x2643f288c508de))) (q (q (w 0xe1e23e8387037e 0x8161028207133d 0x29f223ecd1f1005 0x14d424147339006) (w 0x14d662b8a6319c6 0x399239bc1091b3d 0x363c57a47af8ad6 0x3bd44d582d51272)) (q (w 0x12261b2848895eb 0x1f4a57cc32b070d 0x6725f8c91307f6 0x5c44b1419d8962) (w 0x11d437b4c31917a 0xc263bc3ff0806 0x3652018c2b5155a 0x3ad26c7c73107f6)))) (q (q (q (w 0x2c7494d95863a 0x369a6cfc011021e 0xc7443a46378c6e 0x36b62f18c6090eb) (w 0x22b26dbc5111349 0x14a46b34d939b26 0x397e081820d1c8b 0x1f52749c1b70429)) (q (w 0x2ffc143443b8876 0x39441434bff955a 0x155c6e34e51850a 0x3a863eb87cf0fa2) (w 0x25944ae8e971a71 0x3a9e2038b469d2f 0x2f6a539c1e714e5 0x1c0c3984eb58aae))) (q (q (w 0x2d1e4d78b468e07 0x3b9e71c84b11c75 0x3bbe3fc846f1245 0x22aa77acdff1241) (w 0x204a780c7e308de 0x1fba781c7d908de 0x3bcc5b54f0b88de 0x3bce2c085a696d7)) (q (w 0x3c7e3ea805d1229 0x25ca01ec1630079 0x4c73c4163837e 0x25ce32d8f0c8027) (w 0x39c239bc48f0e6d 0x41475d4e71855e 0x276e32d89da9cf3 0x4b26e3c6531b8d)))))))) (q (q (q (q (q (q (w 0x394c552412d8212 0x1de61b18778954b 0x30ba724c2671c91 0x4242fb4c2f89ca) (w 0x5de07681768bef 0x30021c2c10b0709 0xae43b74c018572 0x1d2e081874a9d77)) (q (w 0x2672066c4e70199 0x192c56644e78caa 0xaa608582a8933b 0x2ce21bec10b06f9) (w 0x19742404acd8c9e 0x159655685648903 0x1d1259cc10b1e55 0x394c1d64745891e))) (q (q (w 0x121e3068486875b 0xf02009c0170025 0x193c34c43c18caa 0x1de61d187788d33) (w 0x3b6a269c65709a5 0x193459e4edb8cae 0x27e729809e967b 0x2ce21bec20906f9)) (q (w 0x41c3a24b398646 0x3c361fd83ec8e8b 0x25526dfc3611b7d 0x237274bc9671d2e) (w 0x3c8e1a188f9192a 0x1ede3e484a30f6d 0x2f8a795c1b11841 0x3046704be39006)))) (q (q (q (w 0x3cb60d5819299c3 0x208a798c34f0b81 0xdd44974f338182 0x237279ac4631926) (w 0x3cc6b746b58d6a 0x43c0058011002a 0x2064060892e9e7b 0x3d0611e80f69e7f)) (q (w 0x22aa72dc1351cb5 0x38fc55248ab88da 0xe9e1d3803a9c7f 0x204a7a1c0d71039) (w 0x13445074eb19d62 0x12c0bb4a0f8b9a 0xb7c57b8cb88097 0x39da0bbc6cd143a))) (q (q (w 0x248a366c84308da 0x22ea57bc96708da 0x128c49b48ab9156 0x3d1e06b88209e8b) (w 0xa0c7a4c1cf05cd 0x3d460be8c209e97 0x3a827a5ce911e95 0x254a580c5111602)) (q (w 0x2c06580895b168e 0x267a5a3c44f0b89 0xc5c5124ea181b2 0x128c4cb4f5385d6) (w 0x3d4c0c18a249eab 0xba411e80f4944b 0x128c5fb4f5385d6 0x352e6a588c69eaf))))) (q (q (q (q (w 0x3aa262ac2ef18a9 0x1b3c201842f04a2 0x3cdc1988b85078e 0x128c65f80c10d2e) (w 0x1c444d186df05ea 0x30d419843c79342 0x30d6179866a885f 0x244a229c45301a1)) (q (w 0x3c42db4cbf86ea 0x59c67f4f5981de 0x1b2e20b86ca99ff 0x324c2318cbf12ad) (w 0x3d6e0fe8c12997f 0x7427aec0d31b41 0x3d860fe8f5f824e 0x313e4d186df189d))) (q (q (w 0x1ebe57e81ad0f5d 0xa1a7a9ccbd1ea5 0x21c1424adf95be 0xe741d080ba9ec7) (w 0x3d966b988c28743 0x234a561cac30f91 0x233c46688a31a6a 0x3d9e2688e7c9a6b)) (q (w 0x234c46388cf1186 0x3dae221836a9ed3 0x3d42739c8051ce5 0x3db60ea81d702ba) (w 0x3dbe27684ef0b3d 0x27fe4ed81e513fd 0x7427b8c1670aa1 0x17345634f7383b2)))) (q (q (q (w 0x2f3443f4f75860a 0x2d061828b40979b 0xba7bbc11f15a9 0xbe05980b50116) (w 0x18845bc82190b85 0x8662928c6e8117 0x24844918b411251 0x5546f34b419026)) (q (w 0x3de676b85250a0a 0x342a7bdc22115a9 0x3df61a8834f002e 0x15327bfc1e50dd1) (w 0x382a7c0c4eb09de 0x2bbc4434f838ad6 0x245c6eb89389f0b 0x3ccc49c4f8792c6))) (q (q (w 0x155c32689e69e67 0x231c46788c311ae 0x12524f3c8d11016 0x16fa24ac0c10cce) (w 0x1322333c7c902e2 0x363e1fd805d1b1e 0x1f5a7c4c5e717b1 0x15ee48b8e390af6)) (q (w 0x32026a3c11b1a8d 0x3b3a7c5c6210516 0x20ea7c6c20f0412 0xf5c14d883b87b6) (w 0x31d62988c749f1f 0x3e2a24ac2fb0929 0x24ca7c5c6330b96 0x2e127c8c90707f2)))))) (q (q (q (q (q (w 0x1c4479b4f938c9e 0xb842088f958daa 0x41c2768c5a9f2f 0x80c0ea4f9989d6) (w 0x3e7610181649f37 0x2eb27cfc56b184d 0x19744684bad86be 0x195448a4fa18cb2)) (q (w 0x3e9632a8e769f47 0x2bc27d3c20d040e 0x195449b4fa98caa 0x3eb65c383349f57) (w 0x1dca0bbc0c102ed 0x5f44014faf8de6 0x40c7224fb18472 0x27ae65e89ea9c8b))) (q (q (w 0x2d1e1b58445168d 0x375c020805b0009 0x2a0450e83ed0926 0xedc1fd84c90e62) (w 0xbac7d882e8800b 0x32f64f5812900b7 0x27327d8c64f122d 0x38416749cd8256)) (q (w 0xcc417782ea9f67 0x2c2e14b8b0a9f6b 0x226a7dbc79b1141 0x39f27dcc9550236) (w 0x1a943ca4fbb82ce 0x33927dec30f14ee 0x57427a4fbf861e 0x1cce74687329f83)))) (q (q (q (w 0x37b259acb351229 0x36e456785250af2 0x2594247896c9bdb 0x1427e1c6590c9e) (w 0x32aa7e2c05d03a6 0xafc37a4cab8a62 0xb146598caa8deb 0x32ce24781050a62)) (q (w 0x1182798c3511e61 0x81c1544bbb9776 0x5e42f38dfc9f8f 0x3f260608c9a9bfb) (w 0xc414282611ca1 0x28865108cb88063 0x3f2e16282bf1abd 0x3d427e6c1110719))) (q (q (w 0x374461c82bf14ca 0x30ba7a8cdcb061e 0x30be2ca8593034e 0x3f3e23a84790ded) (w 0x1427e8c26b0595 0x3434198828b1a1e 0x35bc0c084de9fa7 0x3f560fa8db503a2)) (q (w 0x1db426483d30b25 0x13221e9c3ff0e62 0x1aa7ebc3f5093e 0x5747634fd9880e) (w 0xabc6fd8ace9fb7 0x19ac4e4842e9bf7 0x15e467c442f9de2 0x3f762f78bd899f3))))) (q (q (q (w 0x2e7a715c4b11c55 0x2aea7efc7a9036e 0x12840024c099812 0x261452580b89fc3) (w 0x3f8e0ec8a448173 0x343232bc657189d 0x19641e34c4f860a 0x11b4616896a878f)) (q (w 0x25aa686c4671c02 0x27227f2c6551f86 0x51619a8331028a 0x23327f3c3fb0991) (w 0x8f40794fe989a2 0x3fae14382850266 0x3fb63e0820311a1 0x6246c48b190021))) (q (w 0x3fc615c82849fdf 0x1e7a3ccc7310f31 0x1432526cd43149a 0x105c2f64ff3826a) (w 0x3fd615682848bdb 0x3fde7d08acf1521 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,21269818378194717900985311825171283985),(5,1026919682631073927),(8,1026919682631073931),(9,1597526),(10,1026919682631073939),(12,810742502202146832),(14,479173073410974460016663246734049090347022),(16,12886425686),(17,12483739734),(20,576519582752784426),(21,128106460790951),(23,25577393810344079191474197003519500690074068238353),(24,41377130308686209539849217613772472488),(27,4722884455657577725994),(28,8966180598543021482157),(30,128103306305670),(33,1139543212648169648),(34,487304290122605574901487157182466651111458),(37,247610677356250354299502420008),(40,1425454),(45,8966144543904526360744),(50,103916131229862),(54,136902151168166),(64,9335169527061367193779),(69,616567893005251421378190950552),(72,7859141735598508892296),(76,1425561),(79,8892326058356624605360),(85,10536796184),(92,130872972058111075510771726),(99,1121528812863299737),(101,13356465085861937504303),(102,307042983687456028022492430370),(113,1135013219506298896),(116,80273610948643),(121,873790146729820294),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(126,14905419600110310195234),(127,4929100957977402469016370397888576),(128,873797843311214726),(135,107214464712872),(142,62126769537071),(144,10846928735012546469894),(145,10847144907794660253702),(146,10847144912192706764806),(148,96768768680071),(150,1139547057717436589),(152,2941056),(157,819750800968704134),(158,1035927981531660455),(159,1035923583082487942),(160,1035927981128999046),(162,8296297848208914210852622817353762),(164,7302553858654636807934968194465862),(165,13282196222757367849000),(177,1080969473349263407),(178,1085494517279621265),(180,5771591704),(183,1094503917570801798),(185,2170465435547780508135207559380998),(187,1022612225890252600466699935773),(188,134156727894228),(189,10994736881380184383498),(195,38689869442725882091987023),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(206,869274451064889430),(208,139104597016669),(221,9187564044322738634838),(226,3288653839),(244,1121528813870317752),(246,11806492703664235683857),(258,106114751766609),(267,1080969475564880016),(268,9187564043226314383554),(271,86321394270232),(274,1139544311153205436),(278,76473745650166568704188588),(279,11289920815357093109778),(290,837769598330101906),(291,1089973376620331187),(292,1089971177462849682),(293,1089973376486105234),(294,76473450484243692709707952),(328,2434136767347830231678982132613144),(333,129206173704365),(340,75264524556531677361733805),(362,138548129538064),(363,8892357580805304238225),(392,6973711527561804357718),(403,9298028311794029068460),(404,9298023808193999020188),(427,14794739153262386675778),(436,16980418716),(444,12322888955985366491143),(446,9187564032778806075537),(447,846849518089030855946956030024),(448,827042477460455760500823244872),(449,15436677319),(450,9335174030108420169901),(451,100613904400431),(454,891425031574052344718489354278),(455,133603012305077),(459,1139543212648267957),(463,109411771653779054783848495),(464,905332938857717908),(467,8892123369431062618246),(470,623997044324478254521815269548),(473,940910601039015798629649203260),(479,454634856505781752285016908601761049657410),(480,193522167308361),(481,13691871370),(483,279804675381591002585202180125),(487,96768768688167),(488,5050884557558932928389536868130864),(489,1855553422804754480),(492,129207784546474),(497,138551350722624),(498,653069229331259447),(516,9150404801458388541468),(518,15906709713),(521,1139544862318100653),(527,11585037196439035723823),(528,1085466478122246230),(529,846853145309220565352855535686),(531,16242082003),(532,14228807826),(533,16242073746),(535,34714232180086052448742646408116682746389497970722),(536,792357796324418884869007278127),(540,138550679633974),(541,9150233649283077120092),(543,138555109081181),(544,127243722573444371188432916),(547,133605831123122),(553,9039895505146307911820),(574,6789212565475876470904),(575,1139543211641364653),(576,4169378535259148582959),(578,16644776088),(579,511805950012342414503419243233543486767170),(580,1117012018358452376),(582,106115422945453),(583,139104932995265),(586,73446966471072129072193565),(602,623994626214584604382704558251),(604,139101979648157),(606,16913244316),(607,1085497268139008167),(614,4464634533977390506009),(617,11806461178466844139537),(618,194621209362531),(619,194621209395299),(621,133603213639863),(622,16242229475),(623,16242262243),(624,9187582063123052830896),(627,544999332492476472),(634,76473745663680668939780273),(640,163354646046384696539016463816118745096239),(644,14563647579),(649,106394807264085375810707536),(651,2454431560583041301546289728946210),(652,9731489820),(653,4612194984566090121258),(654,1360181098864492558),(655,2271889873848535090615370251567138),(656,129204428857517),(657,13282196226605859799080),(666,76473745663672969271255192),(667,1080992019110232232),(668,1117020816129196200),(669,1117024664621220008),(676,4722830402015615115286),(684,576522879072927791),(685,15052993575241854238749),(689,1139536062735409320),(690,623997044361407791257462661287),(691,8966176081197418266670),(692,1012665177679282903948303024157),(698,1058458625931321514),(701,12323560027517237149743),(703,1094503917571096749),(704,1135037413930401964),(705,9298240006267967209642),(708,139104060121269),(709,15906332845),(710,4722911480552870125624),(715,52178486817342868605389232924977979442),(718,8892380109250009637039),(734,9187573052623585460403),(735,38688541105998743982129169),(747,14832107600),(749,13724936103172250681428),(750,2434178864865468816020628893401122),(751,13724936101522781667380),(752,13724936103172250435636),(758,4722884447410435317786),(763,9335169527061702738093),(764,1117027414004367540),(765,9298262511619103187123),(766,1135043461982617780),(769,105565800546352),(771,13208661486524703760482),(774,1693423836756484184),(781,34760011924705551545983001),(795,9335151511563211866289),(803,75264229273503114548084790),(804,3539072),(811,9335043359741414219832),(815,14351864145614343323654),(816,13651153631026661179442),(817,14315123789751604543522),(818,2312442300355490579888528234397714),(819,2920983927917984042843485220855855),(820,15089733908562725388294),(821,15089887040847405711394),(822,37783396492987538130534425),(823,1661898635606425648),(824,2810167),(825,3547451),(826,1860111448459337810),(827,1139543211641249949),(828,3350793),(829,3318029),(830,3186959),(831,68727597654103),(833,3481873),(834,3514641),(835,3547409),(836,3186967),(837,127005875372207),(838,3350807),(840,3514649),(841,3547417),(842,1121529912375025817),(843,70374851739677),(844,1711436585662898236),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,14499591248083033849922),(849,3187043),(850,103366643802285),(851,3186983),(852,3350823),(853,3186987),(854,1139544311555596466),(855,9334899248403843842104),(858,22951780374),(860,316946806048744545341571121166),(861,14352080331592878678034),(863,3383607),(865,16624574910307145563291670),(868,3547447),(869,111829881547431942942285874),(870,1116991675178483801),(871,576493741612089370),(875,38690238458685343983665212),(876,2515266397298923014271456770277404),(877,3350845),(878,1139544861982597307),(884,38689795660247138023440432),(885,3187015),(886,8670987639222433071242),(887,14647165200672710262850),(888,3285347),(889,75264635322574957832405161),(890,1121515068766822581),(891,15052993570294320398402),(892,623997044324275582642374926505),(893,12064621030353373036610),(894,1049465722005553335),(895,119309226450998),(896,132506990280809),(897,13023865234634620395537),(898,2744448),(899,3514703),(901,3187027),(902,14942313105852063088706),(903,80273610948709),(904,3514715),(906,12987647368352238665808),(908,3514711),(910,1094503917571121322),(911,12322888959833724805194),(912,3416411),(915,12322934004626561294410),(917,2515266406971510306941989988876316),(918,1035908187906162790),(919,76473745654669618575777965),(921,76473745663674068514472104),(923,1139543762806513837),(924,129758144512075),(925,1080962878159519856),(927,702641815480746012),(928,1116972981198831736),(930,75264524475458637060735145),(931,11806425149669825175577),(932,8120926288),(933,76171514199744520536793233),(934,75264524642054433703206972),(940,2973999),(942,3481963),(945,7018491220543442926857347916062746),(947,940892767501396916500603691094),(949,1053922586415644778),(951,127005942538409),(952,508966138500808783),(953,15705358563),(954,138555110088899),(956,1135044011537080521),(957,287236849347309189185243791398),(958,287236849716500806075570118703),(966,136355885326525),(968,1504253408134668358),(969,136128068501605072126751667837006543773702),(970,9334921798841869369497),(971,544999333566283856),(972,27649843280),(973,8389353560),(975,103367400792108542938767439),(976,1121523315976634537),(977,12550873269),(979,1089995916742942889),(980,1121528814205984976),(981,3408000),(982,122407428963142850071593026),(983,76473450479738993235148974),(984,563009332418404381),(985,100949254004974105169363023),(987,85771571404816),(988,11585118278274758623261),(1006,684627416971264024),(1025,1026919683100868776),(1026,139104597278893),(1031,11806492703664504242205),(1043,1121528813870096557),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1051,4722848418613416312911),(1052,921139219441970303187357958226),(1053,132505983885488),(1055,80273610948686),(1057,98967590600790),(1059,80273610948698),(1060,106110456135766),(1061,64080595611984007657504902),(1063,1121529912375042229),(1065,8412557571358731862169),(1067,12349530151),(1069,38690090862199362336251929),(1071,599233709660911500678794788878),(1073,1135006073687965820),(1075,750219170079430479632914423822),(1078,1089954680828477532),(1082,1139544861915488429),(1083,626472924513747514806054297794),(1084,61816607172050968150277726847409750098),(1086,1139544311153000629),(1109,136351924822074),(1139,8120893520),(1140,136904768684089),(1141,5132066196407620016681475903127746),(1192,1135043461781430389),(1208,13429788191944845393964),(1209,13577312602188029632529),(1210,1504264403250921542),(1211,12323542065895017365574),(1212,196819561537571),(1213,1026942225639678146),(1214,9335137998011658223760),(1215,127005875364010),(1216,2941231),(1217,837771247731761298),(1218,3547457),(1219,106394770402078996147732567),(1220,3449209),(1221,3088705),(1222,11843386222602074521656),(1223,38690090862208707044245552),(1224,15571148995),(1225,1094503917638443206),(1226,3383599),(1227,38689869393186286190911510),(1228,4722911482202406191160),(1229,4464621029225822355481),(1230,37783396497499936803749944),(1231,16107307089),(1232,3506304),(1233,3383424),(1234,576527279736946744),(1235,1117027414004408500),(1236,113643749955257344492838937),(1237,106394770402076797124477019),(1238,8590655568),(1239,1080990364070625361),(1240,594245071879327059109264850984),(1241,576527280542253112),(1242,3481959),(1243,4722884455657577693222),(1244,544999334170386520),(1245,15200693644017212915768),(1246,15839617219),(1247,74962256293719262832951494),(1248,1053944579131490442),(1249,9003105606937009897652),(1250,626470506330030850226552897681),(1251,576522881690370096),(1252,123617277192009961460531234),(1253,1693419988129865753),(1254,1121523314097250473),(1255,129205167055014),(1256,11142297321521979711530),(1257,12617998379),(1258,101167352111239),(1259,133603280773301),(1260,1094478076094898346),(1261,1441214007528063023),(1262,131951865233501),(1263,193521630511121),(1264,11142315338119512449038),(1265,70376865062992),(1266,10268360732),(1267,76171182126824894981734459),(1268,15200662114419358572592),(1269,8965991421517195763846),(1270,11437526296992653131814),(1271,9150404794861318774800),(1272,70124154677265752803598426),(1273,132502896615594),(1274,132506923163821),(1275,2028466290842674116885172300431366),(1276,139104596893867),(1277,9298262516566905512115),(1278,1139543212648366288),(1279,4169256925423617753102),(1280,1044962122311065775),(1281,1139547611231568050),(1282,9187573055923462774873),(1283,3121505),(1284,62128581705807),(1285,139100771729565),(1286,80273610948694),(1287,2596457950851484440261049218203698),(1288,3514721),(1289,2892097),(1290,176480206946384),(1291,3481935),(1292,3449143),(1293,3473536),(1294,3383643),(1295,4722780864069048614986),(1296,11621863147636018077725),(1297,3416379),(1298,9335079424828693086347),(1299,1085496716772614289),(1300,576496490189807633),(1301,1134987379708313724),(1302,3440768),(1303,1040432131049119914),(1304,3481903),(1305,2028466291749516060052333485178886),(1306,1445686270402904086),(1307,38688024552122086167093270),(1308,16980418780),(1309,3449175),(1310,3383639),(1311,3088727),(1312,101167352127657),(1313,2629760),(1314,70373106745392),(1315,68723839205405),(1316,102815948316811),(1317,3547439),(1318,284757342233196325944519417870),(1319,1116998272918667321),(1320,127005875388591),(1321,136351656386614),(1322,2892119),(1323,3210093795282921119769),(1324,3416445),(1325,9187573042176412975271),(1326,2810177),(1327,136901480038553),(1328,14315123807345938333762),(1329,1139547611231617208),(1330,16980418748),(1331,38689869460740830558609487),(1332,133606032556210),(1333,139101174456498),(1334,8590688336),(1335,792356585258722914493996171311),(1336,2535548816574497813508442351271970),(1337,4722875446808048689169),(1338,1062978718233223343),(1339,1085473625686343855),(1340,2580791),(1341,18136064257745605194104854),(1342,1139547611231699122),(1343,1094504467595583658),(1344,3383631),(1345,70373106712624),(1346,2842967),(1347,34760011924706101771681818),(1348,9298280537558256320614),(1349,4722848401019082522671),(1350,1139547611231748312),(1351,1121524407836917846),(1352,16644571265),(1353,136351656714294),(1354,1035891143059628115),(1355,1089997560506671187),(1356,1134992872366907451),(1357,864774697312247872),(1358,810743601982406702),(1359,136354877939814),(1360,1089998115900416135),(1361,102816149790859),(1362,9150670557827942449320),(1363,106115154436265),(1364,563013731001794589),(1365,16644964481),(1366,16711983288),(1367,1103507265045233832),(1368,132505715417264),(1369,3481969),(1370,1540278906819895321),(1371,129206173802669),(1372,1116994424628682904),(1373,11806492703664302841873),(1374,3449203),(1375,1418697662014439474),(1376,3383667),(1377,9664413777),(1378,7084382987553988771984),(1379,4612208486566060326968),(1380,1035927975893524519),(1381,3039543),(1382,68727262109756),(1383,1121530463808970936),(1384,16926990841658739207225358),(1385,4722848418062922276878),(1386,2028404384168011861222355525255174),(1387,15533207919153485086776),(1388,113643749955256794804297784),(1389,123616539322239865447612450),(1390,3416435),(1391,13208697519719702085702),(1392,284758551601733291994249576486),(1393,14020376746725965987948),(1394,12952715288),(1395,8707655931444491026493),(1396,508966137426739217),(1397,32340979549720044529565710),(1398,10536796176),(1399,1116998270905163831),(1400,9150639005139001606187),(1401,70376328200271),(1402,12987642871347265273984),(1403,136355548889177),(1404,106115154051119),(1405,13023977843318680387640),(1406,1139543212648317098),(1407,139102985822269),(1408,61149599567608199878102809868120236080),(1409,18136064262251954405949466),(1410,1139544862318485724),(1411,1116999922856960055),(1412,13651108582383788974135),(1413,8539496120686536751460355525763110),(1414,139102986346675),(1415,139102986403957),(1416,139104059367485),(1417,11843327642267988451354),(1418,139104060407989),(1419,12685009069),(1420,11745444009),(1421,11585073225236054728730),(1422,1121530462466408600),(1423,3416427),(1424,100953939833753197487767566),(1425,9187523500382562484376),(1426,133603012305043),(1427,1085473625686335657),(1428,139102986403949),(1429,562985691509047338),(1430,1085497268072218825),(1431,1044962122311188519),(1432,16106790929),(1433,1139540462862344379),(1434,1135043461780512846),(1435,1139544860908855483),(1436,9335137975471669878941),(1437,13577871088677286715472),(1438,563012083009585200),(1439,837769598330101899),(1440,940910601039015814022812057665),(1441,100617193595046),(1442,68725584355353),(1443,73450656252294015177212082),(1444,3449191),(1445,7084252354570109820987),(1446,1026942225639629000),(1447,8855301946026721869968),(1448,8892393620597372199057),(1449,7084401006900703273116),(1450,8412692695292619317442),(1451,930969599781064652067789275161),(1452,1589841041568530488),(1453,129204361674891),(1454,1914089222441615402),(1455,9298280542513307254996),(1456,108202698242195238399959087),(1457,133603213631654),(1458,136905573728361),(1459,133603213631658),(1460,106115422855338),(1461,8523269561548874596490),(1462,139104060383445),(1463,1035875196986581031),(1464,1121528812326428817),(1465,16913006721),(1466,70373106745400),(1467,102816082665617),(1468,136905573990569),(1469,7383693401798483610300883088785451),(1470,18112759891526742782501742838389424141),(1471,1094498968359362743),(1472,101167352160403),(1473,563016481593032760),(1474,8590688344),(1475,1116992773347090489),(1476,76473745654662473696542925),(1477,68725584314442),(1478,16617195862012337906097615151594356742),(1479,127007620407462),(1480,1139547611231781084),(1481,1441220604597829661),(1482,1089970077414260850),(1483,100063276326966),(1484,1085497268139204777),(1485,103674724075314193145274424),(1486,13356005721448725102666),(1487,1121528813870252208),(1488,70374918905881),(1489,4722762847470978908182),(1490,284758853980834210783664201807),(1491,132502963167313),(1492,931027632500442595834974445593),(1493,134702725243050),(1494,14832705692),(1495,4722780864069048614938),(1496,35063091961364546388115530),(1497,1657386792527913033),(1498,133603280773303),(1499,1044962122311205058),(1500,70377133531216),(1501,26599578134316626766872598),(1502,1085496717980688557),(1503,79170877661263),(1504,1657386792527921231),(1505,123616834470152191827386402),(1506,138548666663001),(1507,1094503917638443208),(1508,1085494518957400233),(1509,14832107608),(1510,9298248979925070422062),(1511,1121523315976364201),(1512,13577366650333239771215),(1513,9187564043226314244290),(1514,576493741612023834),(1515,3121280),(1516,1121530463808970968),(1517,576529479565672540),(1518,70377133506589),(1519,1085496718383251629),(1520,1121529913046130869),(1521,76472970675220451356410024),(1522,576493191252230170),(1523,136903694680181),(1524,576491542320398358),(1525,4722911466257004249113),(1526,1121530462130856089),(1527,68723839295536),(1528,133050571571281),(1529,1950088878576943126),(1530,76473265980763713637466300),(1531,193521630543951),(1532,1080992019110232231),(1533,138551418159192),(1534,8412544060560386654376),(1535,623997044361407791257462694068),(1536,136903694672041),(1537,1121529911972389045),(1538,1062978719844114637),(1539,1585337445162614863),(1540,38688873214948814547705873),(1541,93696068076206599713513494),(1542,9335079443521531822237),(1543,1139544312226742453),(1544,1121529911972421813),(1545,100617126535337),(1546,1121529912375124149),(1547,34712091304462774460099080442617849095695989538882),(1548,100617059377297),(1549,1121529913046376658),(1550,1085495067505336465),(1551,122105197364106410166902818),(1552,1026919682631098536),(1553,1666456664482406450),(1554,12322888959833657434129),(1555,132506990485680),(1556,119311173222552),(1557,103375480398456633684475911),(1558,1139547609419391129),(1559,4103511361042210280158765329497078970909524002),(1560,9298212957725321977899),(1561,9335174031210683146397),(1562,1012665177679282912195445588002),(1563,117570471157442691406618630),(1564,139101174456490),(1565,626470506071704371203474423965),(1566,1585337445967921181),(1567,76473450479740094625972418),(1568,1089973926376104075),(1569,1085495067505270953),(1570,623997043402050974995499638963),(1571,12618036865563303231567),(1572,851282596369686674),(1573,129205234262189),(1574,1094477526137757862),(1575,96718788498665283812450333),(1576,1085497268072095913),(1577,13282196222757367775281),(1578,1441255797023572033),(1579,1139547611231748280),(1580,1121502422705299632),(1581,8560329705972183711912),(1582,1139544862318362829),(1583,1089973376687325330),(1584,9187577558973266985127),(1585,136905572950073),(1586,76472970760795992041562269),(1587,127008761127081),(1588,1139541010403442861),(1589,13208332681419566997542),(1590,133603280773267),(1591,1044962122311344322),(1592,9187505488733100589209),(1593,9298280542513911234761),(1594,1121528812863414441),(1595,123314603015261730619539481),(1596,1121523315305275561),(1597,1121523315305160857),(1598,1121523865061171353),(1599,14026801240),(1600,11806492736650255753272),(1601,1085473624947343376),(1602,131951060058200),(1603,131951060058204),(1604,1139539913106481325),(1605,1139544860908806325),(1606,1139547609687875765),(1607,576524531696156754),(1608,1116992768381034553),(1609,12618090910408166268950),(1610,12618090910408166268998),(1611,1139539913106366621),(1612,9335174030111171870889),(1613,27808651491857247890653210),(1614,11437373169657520111641),(1615,9335174027911947329752),(1616,1139547609419415733),(1617,1139547609687883957),(1618,9335151512112900833489),(1619,2974031),(1620,596757225045801650684908077250),(1621,1121528812863496361),(1622,13761568335255637671942),(1623,864770297587687439),(1624,1135041812513890484),(1625,1121529364297031849),(1626,1121523863249158325),(1627,1630397080600928354),(1628,12765561280206010277917),(1629,6973711533054328791094),(1630,73450656130688028272623791),(1631,103372086837060417840930838),(1632,70374650404881),(1633,106115490046121),(1634,129205167079599),(1635,1035911484024758359),(1636,576487143736950822),(1637,14020966716625669070901),(1638,111829881506892948957519927),(1639,27203930336646697224339496),(1640,138554169442397),(1641,11806492703664504217625),(1642,122105197422654854925770786),(1643,12550840490),(1644,1049465169229701254),(1645,13651153631026661310546),(1646,8707921672960839467182),(1647,2434166482744992868098160277864488),(1648,4722776358819750961181),(1649,133605831155925),(1650,129205234262191),(1651,1094503917571219669),(1652,14564352146),(1653,1139544860908757149),(1654,1044962122311000233),(1655,27506309415048039130251290),(1656,1094478076094881962),(1657,129207784259722),(1658,1121529913046163637),(1659,1040428282691272873),(1660,1139543210836074669),(1661,9003105606937009922230),(1662,13651113095330338922551),(1663,1630433368712503394),(1664,1103514961828012178),(1665,130303940485293),(1666,9150670557827942441133),(1667,114912589840528),(1668,9298023808193931911324),(1669,8966135548799832473746),(1670,9335142471920310231127),(1671,127005942538415),(1672,873794544776331398),(1673,8523413684433464967302),(1674,1058470169930997930),(1675,1040450824424702118),(1676,79172421206097),(1677,1139544860371943580),(1678,111829918476942290041921591),(1679,15369437304),(1680,1878064824006098994),(1681,75264229480686291741327529),(1682,11437499272096421175334),(1683,1121529913448792245),(1684,29922832695026112912244742),(1685,1085473625619234989),(1686,10268295196),(1687,1139547611231699154),(1688,1121528813870399654),(1689,127008760193063),(1690,7342831510231565632045059540516911),(1691,1053905541636317274),(1692,13651113095330943262770),(1693,1121528814205796553),(1694,1139547611231699156),(1695,9335174031210683580598),(1696,9187577560622870315190),(1697,12322888959833724805134),(1698,111225898279992691517685777),(1699,4722830383870988599310),(1700,4722830383871055749134),(1701,105563586011200),(1702,193521630511183),(1703,1121530463204548777),(1704,1085496717980573866),(1705,130304678666410),(1706,129207784399021),(1707,1504264403250921486),(1708,1085466478122491990),(1709,1026926829993599151),(1710,837768498281513018),(1711,8412526042313250930856),(1712,9335174030110903369933),(1713,9335169527061367193780),(1714,864790096045736000),(1715,9298244509318241452204),(1716,8855301943827363070105),(1717,132502896615590),(1718,12550815917),(1719,127008760971398),(1720,1094503917571063974),(1721,1035933472713662528),(1722,1094503917638443174),(1723,105560029061184),(1724,102816753819818),(1725,101716571013289),(1726,127008760971335),(1727,139100771688618),(1728,837765749569536138),(1729,9335169526511208620205),(1730,1139539913509036205),(1731,102816082665642),(1732,12550791341),(1733,1026919682966642856),(1734,1049464069583937707),(1735,4722780857471039037457),(1736,4464621029224211488785),(1737,102265051127866),(1738,1139543209829400749),(1739,1139543212648366256),(1740,12322906976431257542726),(1741,12322906976431257542670),(1742,108203104088588605979025455),(1743,1026919682631073959),(1744,16912711773),(1745,1139547611231781052),(1746,2028466291749516073564784185065478),(1747,9335151511563211866284),(1748,1058470169796796554),(1749,1058470170803527855),(1750,76473745663680668939780263),(1751,9002956969457071571008),(1752,1058448729185837225),(1753,4464621031972453687313),(1754,127005405601927),(1755,4722911480553876947000),(1756,1121528814205984944),(1757,1085496717980590253),(1758,76473561164692741804105885),(1759,14295900304),(1760,130303873360038),(1761,101716638163113),(1762,12416573609),(1763,13577348635934797389872),(1764,134705611301043),(1765,1139516821147680944),(1766,1139547610761617589),(1767,6174736449),(1768,9335174003719671251113),(1769,1139544862318485692),(1770,9187577554575019221164),(1771,12765628834750780792858),(1772,8412584595156056293544),(1773,13355929156955920621615),(1774,1094503917571219657),(1775,1121523315976298665),(1776,8633945489401927565418),(1777,75264229494205887253414082),(1778,16913465473),(1779,9298280541963685331113),(1780,35737819283481),(1781,9150404799260976144438),(1782,616567288468577138173910843565),(1783,136349643120727),(1784,10201538649),(1785,11878801464),(1786,16644243545),(1787,9298212923638247186507),(1788,10201276494),(1789,9187564043223428407462),(1790,75264598415575463050444968),(1791,1053925882802675799),(1792,1089954680358510679),(1793,1139516820946280621),(1794,129204428857483),(1795,128104917229737),(1796,15637799081),(1797,129758144512204),(1798,103366643851411),(1799,127555698098265),(1800,70730536080009972552138919),(1801,8892353066758370107560),(1802,16711983256),(1803,911200340408682802216799174704),(1804,1020139063865796266407922106416),(1805,8892199938323725557814),(1806,76473598022154291630325941),(1807,977396031527518352),(1808,14564303000),(1809,175926223011896),(1810,1103488024195801264),(1811,9298276039463032750258),(1812,8929061901823173083271),(1813,563013729458257949),(1814,9187564045974489211056),(1815,130306155282576),(1816,1139535513248047272),(1817,13208386729564038815782),(1818,74960522106096258035064984),(1819,1139516820879220912),(1820,138548129792081),(1821,85771571306524),(1822,869298094457921712),(1823,623996742093032377854448730280),(1824,9187577558970179969199),(1825,13208337187767973437478),(1826,9298244509318174343337),(1827,14027415690),(1828,12685074613),(1829,1058444880022667402),(1830,1925349),(1831,7121276478999942758446),(1832,599232499111769452597506064552),(1833,16175112368),(1834,1135033558256771143),(1835,9335169500120178032760),(1836,133605830926517),(1837,74962256293718160435437736),(1838,8412544060559849750675),(1839,9298244509318174482601),(1840,134156727894237),(1841,16913399937),(1842,8707921672960638042284),(1843,8855491099955487432747),(1844,1121523315305357481),(1845,7158165463547801387146),(1846,1094500065857601704),(1847,134702523932853),(1848,136904768413877),(1849,76473561092630749182853276),(1850,564559297458000805908477722758),(1851,1116991675178483832),(1852,9298280542513239957673),(1853,1135040155125456982),(1854,13355924648408021327914),(1855,1058442681200779430),(1856,68915893012529460567990440),(1857,8892389116999019921579),(1858,1080963428250927248),(1859,13651113095330339184727),(1860,2158003674858123414061245005622235954366570048622549934094),(1861,76171477310752275358351477),(1862,124806650757288),(1863,103366643826731),(1864,8412557571359201657000),(1865,8855504605810728960144),(1866,869297544769167533),(1867,7505115550093248009750285254524978),(1868,247610677466957843638193053736),(1869,648565630643331087),(1870,869298094524981417),(1871,1121502422705234089),(1872,16107380817),(1873,8412557571358597644445),(1874,132502896590993),(1875,13577366650333239312401),(1876,18777373889419200718953653516160606242),(1877,940890953411425507378065145907),(1878,1139547609755197624),(1879,136903225057464),(1880,702640715096531030),(1881,9298240006267967250602),(1882,4722929496602325114972),(1883,8523422685585540047020),(1884,9298280542513306992820),(1885,136904701305001),(1886,11437499272096421175318),(1887,1121521114201645228),(1888,139100771754162),(1889,810742502202212376),(1890,1053941280395296874),(1891,101167352111273),(1892,100617059377305),(1893,9335174031757284933784),(1894,98967590600782),(1895,98967590600794),(1896,9335137998015349399721),(1897,134703060787329),(1898,16443170997),(1899,75264524642109965081100456),(1900,16711983320),(1901,66524816007216),(1902,136349643120718),(1903,56826413437437686773571754),(1904,1121498023584800846),(1905,1067480117562171565),(1906,14942425704639981224002),(1907,1134992877668769873),(1908,810745251450986582),(1909,12952715280),(1910,869256856261238831),(1911,131951596798041),(1912,15053106169082238533698),(1913,623994626214584615929455706284),(1914,128653061865561),(1915,1139547609419407541),(1916,9150666051479267565734),(1917,123617129618052973334986786),(1918,931007080798042347317307818040),(1919,282280555275775397087943393307),(1920,102264782659642),(1921,85772108242972),(1922,13208337187768711438383),(1923,68723839295544),(1924,9187573052624927580329),(1925,83568924237911),(1926,1504245711217238030),(1927,133605830836370),(1928,576529479565672508),(1929,9150454341058518032470),(1930,70374918840337),(1931,1085473625216540847),(1932,70377133441053),(1933,68727060275217),(1934,106111261614166),(1935,1116971880478531599),(1936,4362567736),(1937,1540364119575298115),(1938,13577380161132188532753),(1939,9335137998015349260457),(1940,9335174031210683621558),(1941,1067478468093370536),(1942,1053939631262097546),(1943,18777373889420711876228171802628988962),(1944,16376553667),(1945,1134992876326314011),(1946,103371643597287042329468950),(1947,1558295504352665629),(1948,4362567728),(1949,921139219441970303187357696050),(1950,8523422707025748263080),(1951,1035913683047768091),(1952,7158178974346951868550),(1953,131954348261404),(1954,136347495669789),(1955,136352394838044),(1956,6936818042713524265127),(1957,4624854911611423452702424729747624),(1958,4722884429816101527578),(1959,1139547611231649980),(1960,9335174003719671251119),(1961,7158183480145871233158),(1962,38689869388681037228515350),(1963,1585329197348937757),(1964,203417369329699),(1965,132503433502889),(1966,16912687197),(1967,824255500577489065),(1968,1085468127255675049),(1969,116010826260627),(1970,126456722677824),(1971,109412029908202684592807978),(1972,109416715953203488567590954),(1973,8412692694742863511746),(1974,8412557572458780418214),(1975,16175112400),(1976,129758144315435),(1977,96218677297201),(1978,37783396492987538466078749),(1979,140212951860149181358312424294993061101578),(1980,623997044324487282064853745838),(1981,156546505472354227302322950545310788698118),(1982,133603750527158),(1983,38689795660247138023440431),(1984,15772459210),(1985,1139543212648317132),(1986,9150449851754151936057),(1987,12766281934764289785882),(1988,9187573055923462799541),(1989,63144820787416098778774548763889860667),(1990,1085466478122246234),(1991,1085496717645291693),(1992,16106864721),(1993,8389361752),(1994,1418683915904180253),(1995,63774194562341520158203930),(1996,127008962429102),(1997,132502896558225),(1998,1085494517279613073),(1999,1139543212648112304),(2000,16107700353),(2001,16644055118),(2002,1116991675178483841),(2003,9150670534185087017089),(2004,9150639005139001679915),(2005,16644055130),(2006,96723215973969597569703984),(2007,75264635336085756714516649),(2008,16912490574),(2009,74960522092585459421347997),(2010,11806758473771510145080),(2011,1135007167763120182),(2012,8855473083357954695207),(2013,13356212883732445225039),(2014,9335137974922652278937),(2015,1139539911294541999),(2016,76473745663680668939722921),(2017,1121529361075282034),(2018,792726998207307791),(2019,75264524556531677361873069),(2020,27808651491857247890653213),(2021,75264044855604722401665196),(2022,891425033308082321392344514600),(2023,15052993573043099418649),(2024,9039769388963176186008),(2025,96722588789161495926153276),(2026,8929264559408224190609),(2027,1585337443686146125),(2028,10035537709245308977160),(2029,100617193644201),(2030,9335174030110903435477),(2031,1121528813870252205),(2032,21270183498705784809614351122668158993),(2033,97315369525308),(2034,133053860028530),(2035,1585337443753254929),(2036,8486367028263948935232),(2037,7158178974896976421002),(2038,7084346957653296545808),(2039,1026923531458699403),(2040,136901480038569),(2041,1040455772025577647),(2042,100617462104217),(2043,1099005315557818497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ec13f8d3308c9 0x7dc7284d339432 0x167c29886171aca 0x3fe62f885a30f52) (w 0x7dc0288caf13c1 0x309c63a81d91aca 0x3fe416b8bf512f6 0x19147d088c11196)) (q (w 0x2dcc32085ef0be2 0x2624f0c8a31522 0x5746b282cb03ee 0x232c5fa8c271d5e) (w 0x3fee32085f11182 0x1f9414782990199 0x2642808d350533 0x6640fb88cf00a2))) (q (q (w 0xdac6b283c51f1e 0x167c69d88cd0a62 0x221c7fd85a30f52 0x230446586270bfe) (w 0x234c45f88311192 0x17c43228fa10cb2 0x2a445b986410bde 0x3da44664d359146)) (q (w 0x137c467850302e2 0x1441d2839b1146 0x25ec63a8d6503ee 0x2fd461385f10c8a) (w 0x2a443208d351ff2 0x3e8446088cb16e6 0x2ec420b88c4874b 0xa6c26788c7075e)))) (q (q (q (w 0x35940d583a515fa 0x2fd44bd8c2718ea 0x23044658d351ff2 0x17c42e58fa111a6) (w 0x191424d8a910c82 0x32bc1f643a596e6 0x7dc14d8051075e 0x31d44f08d65119e)) (q (w 0x292c3838c271186 0xfcc16b8bf512f6 0xe947fc87610ebe 0x368c7d088c11196) (w 0x19042f785f10c8a 0x35921d2ca9116e6 0x167c2988385870a 0xe9432085f11182))) (q (q (w 0x27865488b731f42 0x27844bd8c750709 0x3e8446088cb074a 0x2dcc32085f10c8a) (w 0xa643be43859522 0x26446788a30a02 0x7dc7c782eb00a2 0x35941e281990356)) (q (w 0x34ec466853106d6 0x3fec2d187a90b3e 0x17c42f78385110e 0x190432288d30b96) (w 0x189c54885ff1b46 0x232446088cb16e6 0x3e8432c88bf1062 0x10741de8cac8533))))) (q (q (q (q (w 0x3cdc24b8f3b023e 0x26d43888abd09f2 0x134436986d50da2 0x396446982271636) (w 0x2a442ff88cf0ee6 0xbbc45f88310c4e 0x202c060824f119a 0x17121c2cb730642)) (q (w 0x154426e81671f2e 0x231c06083850a9a 0x1884405849b169a 0x99c1908261162a) (w 0x143c2988d6504da 0x1ea42cf8d3b19f2 0x3e844658b731522 0x18821c2c29905de))) (q (q (w 0x9b41338b1512f6 0x188c7578482874b 0x5742f783bd8132 0x14c42d0887703fa) (w 0x23044658b731522 0x35dc1f744979f42 0x16cc3bf8a170efb 0x89c7e288cf09a2)) (q (w 0x234c3e088c312fa 0x172c2f785e305ae 0x23044658b731522 0x26243bc3f31f42) (w 0x25ec31082cb13e6 0xe9413888770c7e 0x6b408188cb1182 0x233418b88a30366)))) (q (q (q (w 0xa645488fa1104e 0x5dc398487796e6 0x11bc54384c511a6 0x1f940608d77118a) (w 0x25ec46386210576 0x2304465863f0936 0xc5c45183f305de 0x2a447d08827119a)) (q (w 0x2dcc14c83231016 0x1df2464c877110e 0x134427c874f0e0e 0x25f40888fc5119e) (w 0x234c14387c11186 0x17bc2f1861705ae 0x143c43b88871192 0x6cc41385a1119a))) (q (q (w 0xa641f98fa1035a 0x2a445b988cb1182 0x1df424b8d648efb 0x232c5b98a91074a) (w 0x221a1d2c2991182 0x9844518385050a 0x14c46b2831304ce 0xa641d2859f19f2)) (q (w 0xa665b98a911f42 0x16840fe815d0779 0x197414c43858a62 0x14c46a785a48533) (w 0x133c35688d2874b 0x1d7451d85411926 0x36ba1dec7250e46 0xef42498411082e)))))) (q (q (q (q (q (w 0x230c23780a3076e 0x221c24d88c5118e 0x97c15787e50c86 0x155454882c104ce) (w 0xa647d0856b119e 0xef6769865d16e6 0x234c4638ba51185 0x1dcc462836b19c6)) (q (w 0x3fdc233852f119a 0x3b4c1de86210c3e 0x15dc2aa84ef1522 0x3e842b588cf1182) (w 0xef632e8b730532 0x125e1b685031ae5 0xdb413d867108c5 0x1714338c50b043a))) (q (q (w 0xdac67184430ee6 0x2de44438ab10146 0xa2c0ae81570572 0x15dc2778c570bc6) (w 0x359429888c10ad6 0xa645b98579077a 0x11bc5488fa10cba 0xfcc6cc88c28e47)) (q (w 0x2dcc7d0856b119e 0x325438b8a170532 0x11bc32e872311a6 0x16c42828fe88efb) (w 0xe942d285cb02aa 0x32543898add0efa 0xef46b28531119e 0x137c2378a910af2)))) (q (q (q (w 0x2dcc14c8fa10ad6 0x197439188d3082e 0x16c424b88c28b63 0x15ac463872309be) (w 0x15e41de8d650a62 0x2a447d0829916e6 0x31a24bc65d118a 0x125c3f245b198e2)) (q (w 0x23041de8d650b62 0x3e8432e85790aee 0x2a445b9829909de 0xef620b84988533) (w 0x188424bc2670c85 0x323442147238be2 0xf5c1e1477d8042 0x440058e7490ef))) (q (q (w 0x30824bec9f51193 0x188a4f0c2c90582 0x89c3bd4a878b32 0x14944c8477b8236) (w 0x1f9405188869523 0x2e965c38f8496e7 0x23ca5d8c2271775 0x26445db4bbb937a)) (q (w 0x169a657c525195b 0x326426f4c9f993e 0x32662988a8d0f42 0x1c52652cca50c49) (w 0x21bc55d86e71422 0x36e41f987c503ee 0x15e47ef837d104e 0x3f7414c88c31d9a))))) (q (q (q (q (w 0x17c464c85251322 0x1c560f4828b17b2 0x29b269ac41708c9 0x26f45fa4d4f87e6) (w 0x11bc4d64d738ad6 0x15341ea8e0a9aef 0x39d61778b749b5f 0x3b34310828b0826)) (q (w 0x1f12769cc751dee 0x36ec1be886f1452 0x4546644f6991b6 0x151c1e580cd03be) (w 0x1eac58f81711bb6 0x2ce44078810822b 0x88c08a886f03ee 0x3da448784d10b66))) (q (q (w 0x268c51686df157a 0x20f446d85850c4e 0x185c14241158332 0xb5c2d98c9f043a) (w 0x28b43e28abd0412 0x3da448784d11452 0x21bc2bc86451216 0x45445483170d4a)) (q (w 0x17bc2f184dd1226 0x3b344868ed30b96 0x45646d8c751dee 0x2bf47c781ad0c89) (w 0x3f3414342238af2 0x243c2688a2d1692 0x14bc3ab836b0446 0xa8c14f86230cd6)))) (q (q (q (w 0x16142ff81150516 0x242c41e890911b6 0x244c2f78199121a 0x230c76985e309ba) (w 0x31d477b8ecd0532 0x215c27c41158e2a 0x244c2688a2d1692 0x16cc55e8a2c993f)) (q (w 0x88c64f890e9bb7 0x188c287852f06d6 0x236c08a87eb0576 0x3bdc766890d1216) (w 0x178c26e85ef18ea 0xa6438a88c31da6 0x2fa422e8904822b 0x1884287828b09ee))) (q (q (w 0x172c5168b490c3a 0x243411385b30b6e 0x4544468a2d157a 0x241264fc2990e2a) (w 0x172c6478907082e 0x34ea769c9130532 0x33fc3204f699a9e 0xa2c19882ef1f6a)) (q (w 0x327c4548ed30c42 0x1b7c3d58b1f1226 0x327e14c88c31346 0x21c20983170489) (w 0x17042e18c2d1dc2 0x45453185e30116 0x244c2688c9e8117 0x243429e87730116))))))) (q (q (q (q (q (q (w 0x21dc582408b8e2a 0x2bf42b5854d009e 0xdaa027c08b121e 0xa6424d83d71ed2) (w 0x365a08ac90b11b6 0x6b476685311fc6 0x17bc08a864505de 0x2bf42a6804f0be2)) (q (w 0x243c2b582991186 0x31546d1404f8116 0x15ac02784dd14c6 0x268c36f808b121e) (w 0x13e14c87151186 0x3b1a045c66f0b21 0xe6c28141158572 0x6046104245976e))) (q (q (w 0xf5e64888c28737 0x188a24ac4a70929 0x356c0ea44a797f2 0x119638c84648cdf) (w 0x1eaa38ac6c90c91 0x2fe620b890b9a42 0x324613682610b89 0x3a7264fc1811a29)) (q (w 0x3d2c19f4cff8562 0x291268ace9519fe 0x142690c8c50532 0x1aac0bd81c919ca) (w 0x95c0d2814f0cc6 0xcd4034806b05de 0x261452586870666 0x231414c88411236)))) (q (q (q (w 0xee401083fd05a6 0x25c20a7c3b71242 0x19ec3b28053189e 0xcd412b80fd0d3a) (w 0x3dc40e440538352 0x544029806882f7 0x1b7c19983350d0a 0x21c40bd86b7132a)) (q (w 0x35142c9855514ea 0x210448d814f0eee 0x841fe88c50532 0x24841dc83b1075e) (w 0x2f7c4214053876e 0x35640e88cf709fe 0x2d7450d414f8316 0x69625084c682f7))) (q (q (w 0xc420d4c3b71e19 0x14a42d24311862a 0xff61338cb48773 0x155c49483171b45) (w 0xa2c04586638aaa 0x187431088430a1e 0xfcc265408b96f2 0x1df454683a508ce)) (q (w 0x210a33dc47f0bc6 0x155c33189291b9a 0x5f45b446638aaa 0x1a7615f8d268d0f) (w 0x1a1c421812b0cdd 0xc2c42146ab923a 0x26424147778612 0x1e84281839d14eb))))) (q (q (q (q (w 0x3f443114b5d8a5a 0x209c3524cb58c3a 0x59c28d89289a4f 0x4242c282e71b4e) (w 0x198c26782390bce 0x41467a84d91242 0x32dc0e8451b8046 0x2914028875d03b2)) (q (w 0x231427f811d1436 0xbbc18483fd0532 0x136449086630a36 0x8c0828cf5099e) (w 0xa3425985dc8a37 0x7bc5c98b410c62 0x268c52289850f3a 0xc5c40989290c92))) (q (q (w 0x210c18886630332 0x16142d488411236 0x12ce49082ef0bfe 0x7642a1816719ed) (w 0x155c50d8a450eba 0x24a47b68c568bbb 0x377c09584cf0bba 0x247449084b30a5a)) (q (w 0x1aac462829905de 0x62c64f8582996f 0x223c65b84d91e52 0x327e28d85850046) (w 0x2d7442181b90071 0xe626c8d410bca 0xc2c14c84b31189 0x338c5ae44b38206)))) (q (q (q (w 0x47446247a18f42 0x155c3268f1096bb 0xc3c30f89290b96 0x14b45ae82ef058a) (w 0xe449084b31086 0x223c1778c9f10e2 0x369a01cc51b0046 0x1e82259c9290bc6)) (q (w 0xc0c21747a189b2 0x132c5c284030aae 0x315c311892908ce 0x2614398879d0516) (w 0x47432489a31506 0x6fc0f287a11242 0x50c46e88411236 0x12c2a14b5d8a5a))) (q (q (w 0x177417f8303173a 0x1d7402881430aae 0x248426784b31436 0x2d740288f091bbe) (w 0x40c2c282d31236 0xe40118299118a 0x248468c8b3c8097 0x1e8449481d90416)) (q (w 0xb143558c57067e 0x146c011852d0096 0x101c775404b8072 0x21c477684b3967a) (w 0x3d3c24d88488bbb 0xe449085dd1252 0x210c01c80231896 0x378a2eec51b0096)))))) (q (q (q (q (q (w 0x350462d871d0bca 0x52a355c4d9030a 0xa4c33585910eae 0x286c54182ff1566) (w 0x52e0f28b3d023a 0x1c765318c711639 0x1e862f1891d11be 0x1e840458c710595)) (q (w 0x178c7a78da307c2 0x2484331814b1252 0xa6446281e50d56 0x246c01188710bba) (w 0x247444788df1082 0x66401c85ff09e6 0x22e28d804b1086 0x248449484071679))) (q (q (w 0x16c045414b9b46 0x8c48e80390096 0xfe44d187988073 0xe44938653120a) (w 0x12e04c87ec8073 0x22e11c8e5905d1 0x339228dc29d0095 0x3dcc6e345dd8372)) (q (w 0x1b945858ab30222 0x293c2888fb50dc6 0x3efc4938299118a 0x153c2c185551a7e) (w 0x1614011888f0316 0x1ba2329c039123e 0x249c5278511080e 0x2ba2331c8c50532)))) (q (q (q (w 0x188c49484670aae 0x57c3e3866309ea 0x76477481f902ba 0x27aa27ac91f0b0a) (w 0x237c52282ef0252 0x1aae32688c50046 0x10bc5c28c1714d9 0x2acc32489851766)) (q (w 0x19344d1879d1436 0x246c2ff86ab03d6 0x50c2d488dd1082 0x32f2355c8c50aae) (w 0x293c7138fb505ca 0x231432489850d56 0x1934011891d11be 0x4a468846ab9252))) (q (q (w 0x8c46f82431546 0x3c42374c03909ea 0x170c74f85cb05de 0x193435586e91c4e) (w 0x13d448f89290aae 0x22c08186531242 0x19ba355c0390046 0x24740118dcb02ae)) (q (w 0x1ba66d681d08cdf 0x29f46d382e51af6 0x198a3ccc1030bc6 0x369a331c8c503e2) (w 0xcc430782ef0b96 0x192451689851312 0x1e644938a4f0a22 0x1aac3378299118a))))) (q (q (q (q (w 0x40c329892109ea 0x22c01c891f0b0a 0xf3c58544f58046 0x3ed43e386e31dd2) (w 0x249c52786630a22 0x5f401c891f111e 0x210c34388c50532 0xf3e011808b09ea)) (q (w 0x6dc3e3854f0295 0x74c0ec81b31dd2 0x13d4421817d079e 0x16a0a5c0230116) (w 0xf3e011891d0366 0xb9c17783091a41 0x13d6011818b0472 0x33121e7c3cf1085))) (q (q (w 0x57c331861f0b76 0x1f1c1e78d7b03f2 0x247c0ec84f51dd2 0xe40a587730316) (w 0x4c427c43cf8046 0x62c1e781d28263 0xe4011814b0ee6 0x241402e8eea8297)) (q (w 0x7946f443cf90e2 0xf3c3f688c509eb 0xf3e438888f0132 0x27fa329cc770991) (w 0x223c08d88c507ca 0xf961e780dd10e2 0x1ae40a983990065 0x1adc34284071fb2)))) (q (q (q (w 0xce32c81e70396 0x10dc01986790ded 0x132400d8399015e 0xf4c7ec89df0d72) (w 0x237448d8659080e 0x265435b8a110d0a 0x46c3e381e70396 0x10dc5be401b90e2)) (q (w 0x132403481530732 0x3f644ef86b90b26 0x1a1432c840707a6 0x26543b686b71422) (w 0x9fc12881e70396 0x1acc50c801b04fa 0xf943e381e70396 0x210448d811b079e))) (q (q (w 0x6e438888f11ba 0x249c6b185551b65 0x112c1ce84828067 0xcc734861f0a16) (w 0xbac6c5815502be 0x1f1c3f681d91d0a 0x37406d8dcb061e 0x247c01c8585123a)) (q (w 0x12a00dc0230036 0x6c462887109ea 0x37a40b4401b911e 0x196443881e5189e) (w 0x12c78e88c48097 0x6c4948649130a 0x87a00dc88f0cb2 0x2a0c025c813052a)))))))) (q (q (q (q (q (q (q (w 0x1322034c88f148e 0x196c2ac40af880e 0x6c145887102a7 0x5a406d88c482d3) (w 0x3746c887c6843f 0x1fb41458039123e 0x15542c44399924e 0x3743e380331b66)) (q (w 0x6c1cc8927061e 0x8c776821f0fda 0xce4388169118a 0x87e01185d71665) (w 0x101c10f81b11871 0x210c06e87c70cb2 0x231401982c5057e 0xce00d802302d2))) (q (q (w 0x33220b4c71504f1 0x24a432688711dda 0x394758421f8066 0x396019892901c2) (w 0x6c1458df11705 0x247c01c892501ca 0x21c201cc0331252 0x12cc49040e59dda)) (q (w 0xb1415f8c21030a 0x3941758039124e 0x21c448e888f0236 0x8c01989290036) (w 0x5a2072c21f0073 0xa2c44782e7043a 0xcc494864d0036 0x3940b380390046)))) (q (q (q (w 0x231201cc01b0672 0x24a432680390ab2 0x21c400d828b0066 0xce0c58fb48037) (w 0x249201cc467180d 0x268a072c01b0296 0x2eac421414b8532 0x160c26e8c7b0c42)) (q (w 0x6c2c2818b1b0e 0x1fb4527828b0046 0x5a6462888f052a 0x164407e83911dc9) (w 0x18c419683030b26 0x155c31085cb1d6a 0x210448d81691242 0x293c145829911ba))) (q (q (w 0x2314447828d0526 0x24a40a5879d0eda 0x24120b4c0e50b52 0xa640b480398072) (w 0x247a0b4c14b0e62 0x25c43be89b718f6 0x2f0c3228769062e 0x2f042ca85550346)) (q (w 0x132c14883950716 0x12ac257890507f2 0x210448d80230936 0x1db4146829711ba) (w 0x1cc40b480390c4e 0xa543f680e50296 0xa6452788c5111e 0x3945fb890481cb))))) (q (q (q (q (w 0x396409814b0e62 0xccc36c81a71e49 0x32406f87c703e2 0x1db40b4862701ca) (w 0xa343f6814b0dbe 0x210448d82950526 0xa6401182d3111e 0x87417440e5918a)) (q (w 0x28b450c814b84f2 0x39436f833105de 0x8c4478299118a 0x204a072c2991346) (w 0x3d5c48c416995da 0x128c48c41a3920a 0x87c0578eea843f 0x284407280d71026))) (q (q (w 0x1d9a072c6591342 0x87e187892917ae 0x44401189cf0035 0x17c46c5439981ca) (w 0x37d46d38f511d3e 0x247478d89ad1252 0xbac0be83990b0a 0x101c06b881301b6)) (q (w 0x8c32c80dd0f8e 0x193410f43cf8036 0x8c1e7830f1252 0x2d0210fc3991242) (w 0xe6640989290962 0x249448f84d11e75 0xe44218a6318f6 0xe6431383170626)))) (q (q (q (w 0x1fb43e3878b01be 0xa3413981f11786 0xa2c5278295052e 0x8c17783310666) (w 0x161444788411236 0x1b7c29e88c501ca 0x28b455e879d0e62 0x7521e7c21f0532)) (q (w 0x8b21f2cc2d1dd2 0xf9400d422d8212 0xa6401c80e50222 0xffc3a44039843e) (w 0x3f4335870d0ab6 0x7ac239847705fa 0x3b6c2c6833103de 0x210448d8927149e))) (q (q (w 0x231414c888f11ba 0x194c6e743e5843e 0x100c23c84ca88ef 0x19ac23b855b0957) (w 0xcc40f781eb05fa 0xe43f682951bd2 0x2374420891b07ca 0x87c4628299111e)) (q (w 0xe628c87310dbe 0x7c42038e17015d 0x231414c80390f8e 0xf3c3b68731043e) (w 0x2be0f88ea68073 0x7ac23b84ab085d 0xa546f4814503de 0x2bc3e380df0fda)))))) (q (q (q (q (q (w 0xe449483990aae 0x223c46e88411236 0x231414c80e50b0a 0x1cc436f853d043e) (w 0xa644d1879d0eda 0x180c1754039843e 0x62c0e881d9043e 0x248407281110046)) (q (w 0x223a00dc01b0072 0x166428240399db6 0xc4c5d58640815f 0x5160c58afc81cb) (w 0x37c44d68ba71349 0x80419f828b1f7a 0xe446281eb861e 0xe6011801b1246))) (q (q (w 0x8c00d81eb1245 0x53428f41eb8caa 0x1c3460f89ec83df 0x29b42a183f50b5a) (w 0x190c320849b0aaa 0x269430784730b96 0x246c12783c103de 0x1cc427988dd1082)) (q (w 0x1d7432486c90f1e 0xcc40cf82ef1436 0x75210fc9a30dbe 0x87c42142fd8256) (w 0x3ed40b3817d05fa 0x223c48289a30dbe 0x248c0a28921124a 0xe40ec80230036)))) (q (q (q (w 0x7ac52788c50caa 0x1554126421f8bfe 0x3ed417781670a86 0x286c36f875d0662) (w 0x87c48f84d11346 0x7640f588c5149e 0x237c2ff86550072 0x5144908925123a)) (q (w 0xe6011801b1246 0x15546e681bb0b41 0x6ee0b3817d0a86 0x1fb40f5cc710c49) (w 0x8c0dd81d2843f 0x123c14c8a1b0eba 0x87a0ddc01b1246 0xa2c14a85770b32))) (q (q (w 0x356419a85f11b9a 0x268c36f81bb03b2 0x237c011891f09a2 0xa64490891d111e) (w 0x6c491848f118a 0xe7422484828377 0x17c430f8bd90582 0x349c281877d1086)) (q (w 0x123c0dd8ddf0a4a 0x24940a28039124e 0xe600d89230046 0x149446f8c6f17b1) (w 0x31cc5e94145924e 0x6ee49388df0c32 0x9b41328f490759 0x6ec0f48cb10212))))) (q (q (q (q (w 0xe446f8023028a 0x248c49385250a0a 0x3aac13c41458036 0x1b7c37086bf14b2) (w 0x8044628a4f066a 0x14142d2811103b2 0x62c2a78555111e 0x6ee00d89230046)) (q (w 0xbbc3bb8a4f1339 0x17fc011850f05d6 0x9140dd421f8aaa 0xbbc67241bb91be) (w 0xcd43708a590c62 0x76410088c5149e 0x153c2aa864b0bfe 0x6c49180230316))) (q (q (w 0x33dc10f81ba849b 0x8c0c5854f049a 0x359a0ddc64b0bfe 0x231210fc5a11aa6) (w 0x223c0ec82011db6 0x3ed2126c01b1246 0x2314527860f1316 0x33dc10f87770a1e)) (q (w 0x248c011824d05d6 0x24a432585ff0036 0x2e4a1ccc9290376 0x17fc4628a4f131a) (w 0x268c4dd43cf8c96 0x10be2ff8a4f07cb 0x1ddc53b828b07c9 0x39146b3850f085e)))) (q (q (q (w 0x6ec1cc817d049a 0x8c0a2864b1cf6 0xe4494801b1246 0x38fc7048d66828b) (w 0x8042ff818b02fa 0x6ec10081d28377 0x6ee00d89230046 0x359c126c50f085d)) (q (w 0x248c011818b02fa 0x74c494864b0036 0xf960ec8eda8733 0x223c0dd88c50732) (w 0x18920ddc1450072 0x35e45d5859907a2 0x247446f83d90a9e 0xe321cccd5903b2))) (q (q (w 0x16cc3ab83d184e6 0x26d455e82931392 0x286c5168a83148a 0x210448d892109a2) (w 0x62c1cc4473923e 0x249c49181d908e6 0x143c4da860688e7 0x24846b384d11436)) (q (w 0x11cc0e9818b02fa 0x24944478299118a 0x24a400d89230046 0x6ec0a2891f0072) (w 0x3f2c3bb833e88e7 0x24740c5817d1bce 0x11de10081d30402 0x8c0dd892708e6))))))) (q (q (q (q (q (q (w 0x6ee01c801b1246 0x6c49184770045 0x11de6a785a288e7 0x1d742a185550c52) (w 0x62c49084d11436 0x248c01181d302ce 0x11cc14c891f0036 0x12ae49485cd124e)) (q (w 0x29143ae862b0a85 0x62c49084d11436 0x150a257c91f02ce 0xa4c31585411d32) (w 0x286c5418a450eba 0x12bc1cc892109a2 0xa6446284ab03b2 0x17342ea892708e6))) (q (q (w 0x24a40a2891f0376 0xb4c447891b0072 0x249400d89230046 0x9846624039837e) (w 0x248c26e814f05d6 0xe426f818b0036 0x87417640398046 0x2b0450885130b66)) (q (w 0xfcc19986df0dce 0x27f40ec8299118a 0x14a47938c5105de 0x3946bf884305d6) (w 0x8c26e84cf124a 0x6c49184df0ad6 0xb5c1098f9e81cb 0x143c4c7414597ea)))) (q (q (q (w 0x53e2d1859f03b2 0x17c44938a4f028a 0xa6448e88df1086 0x191422785cb118a) (w 0x6c491856b0c82 0x358c4bd8c98828b 0x27f4082856b0c8a 0x6ee26f84dd0a52)) (q (w 0x6ec17785bf1209 0x247446f820f0f8e 0x5121ccc8c50532 0x51601188430626) (w 0x21c40a283991e4d 0x137400d89230072 0x8c072818502ce 0x99476040e589be))) (q (q (w 0x123c18786dd1ac6 0x137c011856b01ca 0x26ca072c01b1246 0x1fb46fa8399853a) (w 0x249c73d864b0132 0x248c01c888f0f52 0x39449484dd0036 0x12ae2a582ea88e7)) (q (w 0x139a257c02309be 0x3843f68df5053a 0x12ce2ff84b11026 0x39ec25984cd15c9) (w 0x29d2259c3f31252 0xafc6ea81e90be6 0x12cc49385250ef2 0x223c08484af08e6))))) (q (q (q (q (w 0x137400d89230072 0x3144421447381ca 0x11cc17581850a96 0x137c26e801b1246) (w 0x192c78844738046 0x39e42aa89271cf6 0x11cc177877718a2 0x137400d89230046)) (q (w 0x2462239c0e51252 0x2f5c31a84af8942 0xbbc14c89290aaa 0x2b3c65881e88967) (w 0x209c2108ac5099b 0x2dd227ac9271b72 0xbbc25984f5052e 0x12ce462829909ba))) (q (q (w 0xa5c27380d31be1 0x39ec23988c5111e 0xfcc715881301ca 0x231444782971252) (w 0x139e0728e7b08e6 0x15bc42183e50771 0xa5c73d84e7029e 0x231414c84df09ba)) (q (w 0x6c49180e508e6 0xbac01143e5911e 0x152c5628db889eb 0x12cc26f84f5030a) (w 0x8c447803908e6 0x3941f28927099a 0x13d600d892309ba 0x13d421084ab1b71)))) (q (q (q (w 0x11cc25984df09ba 0x6c491803901ca 0xf944938023111e 0x36e41fe84aa87cb) (w 0x137400d89230a4a 0x414109802309be 0x11cc01c83e50212 0x13d656b86e28967)) (q (w 0x39ec27384d30b4a 0x84c2598927149e 0xe4438888f0f8e 0xa64072801b1246) (w 0x4240828473118a 0xa64126421387ca 0x16940ec8068849b 0x249c73d84e7049a))) (q (q (w 0x394494801b1246 0x84c23988c50532 0xcd4182804a849b 0x24a2025c88f0666) (w 0x231414c80e500d2 0x26b2109c21308e6 0xfcc1358bd908ce 0x84c0ec85a5075a)) (q (w 0xf94084824d0a4a 0x137407284730532 0x39600d892311be 0xa547e789c91c45) (w 0x12c440980df0fda 0x2374420891b095a 0x31546524213911e 0x156a126c5ef0c86)))))) (q (q (q (q (q (w 0xcc406f88130ad2 0x249c5278df50782 0x76c1098929049a 0x2374420891b03be) (w 0x247446f82d710e2 0x119c24d801b1246 0x93449342138656 0x84c0348edb1252)) (q (w 0x268c39886df111e 0x126c48e88df05ae 0x248c4d6846714da 0x84e01c83f30036) (w 0x123c39b87951be9 0x674494424d9b96 0x84c4628211049a 0x248c0118a6d135a))) (q (q (w 0x29b20cec3f30036 0x24a4109c3f3095e 0x126c58a884287cb 0x934536820d0b36) (w 0xfcc49183e50e6e 0xf96597891e849b 0x78c0f68de90039 0x93437b88c50cf2)) (q (w 0x26b421b83c90716 0x1741f683ef14da 0x1cc4383819d0f8e 0x268c4d086df0d02) (w 0x237448d8023120a 0xe4438801b111e 0x174641401d87e6 0x7640af81c9028a)))) (q (q (q (w 0x10c4fe8167030a 0x6c491802315fa 0x51601c887101ca 0x8440cece9b0391) (w 0x3bf4493424d83b2 0x1ddc19f828b057e 0x39ec571438b9086 0x14c40b08927067e)) (q (w 0xe2e494850f0716 0x9342d185550b4a 0x292c4d1879d0f1e 0x39ec21743c98c92) (w 0x1fb401a802c886f 0x8a45068279052a 0x76c3e38d2900ea 0x17c030805d03be))) (q (q (w 0x4f412781c709f2 0x210c08d8d470706 0x14c454785250a5e 0x223c2878437124e) (w 0x292c492801b1246 0x286c4da86490d92 0x231401c8871120a 0xd6034819c805b)) (q (w 0x231401685a503b2 0x59c0c781850792 0x24a400d89230046 0x21c43248a4b028a) (w 0x17e00e89050072 0xd601c803510e1 0x24c2f984bd08a9 0x210c1b580df18e2))))) (q (q (q (q (w 0x1cc298852f007a 0x3c02689270856 0x143c0168437000e 0x7640f185a50f8e) (w 0x24a448e88df006a 0x21c43248a4b028a 0x354400e89050072 0xf642a9801b1246)) (q (w 0xb646280e500be 0x18d42d6832d04f1 0xfb438683cd17b6 0x268c3ce81c319aa) (w 0x268438386490d92 0x1a474d8d48806b 0x13e42168371006a 0x46c1b5824f09f6))) (q (q (w 0x14c4547852f1086 0x246c2878437124e 0x223c46e88df1082 0x249400d8923123a) (w 0xe44388a1b136a 0x2aa01ac8c51252 0x2a0c01ec813052a 0x1362d281d9148e)) (q (w 0x223c462802d006a 0x192452581451252 0x248c6a8801d120a 0x154c1d783d90036) (w 0x39402f854f0aaa 0x15542cc838a805b 0x72c6a483e4806b 0x3a6a030c3f106da)))) (q (q (q (w 0x16940ec8061183a 0x153c1d7802d006a 0x51402f8d510aa6 0x1e3c3ce8a4b0e0e) (w 0x8c4d186491342 0x39400d8923111e 0xe44388905003a 0x198420e8918805b)) (q (w 0x5cc76b8229124e 0x35240898119123e 0x210c02e824f0396 0x844106824d0f8e) (w 0x237448d81d9040e 0x249400d8923111e 0x2af43248a4b01ca 0x17e01c8871145a))) (q (q (w 0x16942d1858b0069 0x6c491892900be 0x1e743c78921003a 0x8c482802d1346) (w 0x5843d182ce806b 0x123c2d28dcb0f2a 0x59c61c405f8e6e 0x8c01a805f049a)) (q (w 0x292c00e801b1246 0xe443889050c92 0xf842cc81ea806b 0x17e64685f11b9a) (w 0x44448f8a8f0a09 0x1f1c02e81cb1a92 0xa543f6805f0842 0x3b6c54189270516))))))))) (q (q (q (q (q (q (q (q (w 0x248c48e88df03b2 0x150202fc6491496 0x126c1db88370b56 0xc4c2fa86431232) (w 0x249c421836b085e 0x247c54783b90a4e 0x15542bb85791b3a 0x17c2d285a30a1e)) (q (w 0x247444788df0046 0x394492801b1246 0x1d744da8921003a 0x21c4482802d1436) (w 0x17e01a88c50072 0x10dc6ce8a8f124d 0x249400d888f0a1e 0xe450d89b510e2))) (q (q (w 0x231402f8929009a 0x223c0168921006a 0x7600e801b1246 0x24a42478655124d) (w 0xa6400d89230c9e 0x1954357401d803a 0xcfc14582c31bea 0x8c1878843041a)) (q (w 0x6c491848f124e 0x365406d8ab8805b 0xd600d8923091e 0xb401cc2391d81) (w 0xb6011801d006a 0x5ea01ac10500b5 0x4a4506404d876e 0x210c6ac82eb0312)))) (q (q (q (w 0x7448e8c6d006a 0xd600d89230046 0x17e5bc897b0749 0x17c1458b590cf5) (w 0x247446f853118ae 0x2dd2030c8c50532 0x740308069949e 0xa64011801b1246)) (q (w 0x18601688c505de 0x293c2d084f50661 0x172c2f18639124e 0xc4c4218d5900c2) (w 0x248c011803505de 0x231414c801d0036 0x272c7444035805a 0x1741e081e30992))) (q (q (w 0x1a0c50889050f8e 0xfcc16b8a811312 0x1b7c37186e50dce 0x18e41988813029e) (w 0x237c48d82ef0632 0x1862e5891d11ba 0xb5c3e38a1509a5 0x19140a7849b07e6)) (q (w 0x1692039c91d11be 0xcd43e381d905ae 0xdac2998a4309a6 0x184039857700eb) (w 0x178c2f48927149e 0x247444788df0b96 0x8c00e801b1246 0x21c401688c50532))))) (q (q (q (q (w 0x1d2030c143006a 0x190c1f0891d11be 0x2dba03ac8710c82 0xfcc0ec82790772) (w 0x19245368edb0d92 0x1d422285c5043a 0x1d643886430936 0x247446f805f124d)) (q (w 0x17c14b807480bf 0x7414c8e750c86 0x2314447801b1246 0x14c462b405f805a) (w 0x18402f828b149e 0x7400d89231086 0x7401c8035005a 0x293c03940358046))) (q (q (w 0x172c2f48871124e 0x15e420986a51b46 0x248c4478035062e 0xa64011801d0036) (w 0x1a2016c02d118a 0xb4494864f0a62 0xd6462801b1246 0x8bc26b86f10d79)) (q (w 0x9e413e84f900f6 0x6b46a840398236 0x193c5218b9280bf 0xc4440988c51252) (w 0x18842338bdc80c3 0x204c030828b149e 0x24a432780350622 0xd61778023005a)))) (q (q (q (w 0x14c449381bf0a35 0x186447801b1246 0x2d2430785d90071 0x18451689891432) (w 0x742d482d3111e 0x143c01689290c9e 0x247c0118531124e 0xe600d89230a52)) (q (w 0x1ddc18685311e25 0xb4494864f006a 0xd6011801b1246 0x3bc44938efb0c1d) (w 0x1f1c2d182d70bca 0x351c0e3805d03b2 0x13e427d853f06e2 0x237c420891b0236))) (q (q (w 0x1e3c2e5891d11ba 0x26d43248a4b1346 0x1862af85551436 0x14a44938777085d) (w 0x18cc030891f151e 0x223c4d1879d0c62 0xb4494864f003a 0x143c011801b1246)) (q (w 0x18601a85cb05de 0x1ddc18883cf1025 0x247c5478529124e 0x24a400d89230046) (w 0xd42e5850f005a 0xd8401c853880d3 0xd4136802d0bfa 0xaa201cc06909e6)))))) (q (q (q (q (q (w 0xdac0d98ab707aa 0x14c429785e51086 0x247446f89210072 0x9b400e801b1246) (w 0x1844824039806a 0x14c471340398072 0x62c17288430ee6 0x1446ac81d302fa)) (q (w 0x248c016801d0072 0xd413680230036 0x30f201ac06909e6 0x35c6fa881315f6) (w 0xcfc145892701b6 0x143c01689290c9e 0x2e4c28c4039806a 0x28a44d187c70dbe))) (q (q (w 0x231401689290c9e 0x16c0284061949e 0x7448e803900c2 0x382401cc0350046) (w 0x28a45c9816880d3 0x268c36f888f052e 0x21c401689290c9e 0xcfc462892700d2)) (q (w 0xe601a803902c2 0x15bc15483df0379 0x1794421836b030a 0x1a648e88df0bce) (w 0x3504039c4cf0261 0x24a4327801d00d2 0xd42878023005a 0x46c491852f0a62)))) (q (q (q (w 0x6c01c8a8f111e 0xa2c674862080d3 0x170410e824304f2 0x74011888f0b86) (w 0x78c1be87c680eb 0xc144f2409391be 0xa543f680930666 0x193c2988843111e)) (q (w 0x6c491802d1252 0x179469588c50296 0x210c36480750c2e 0x268c67a86490dbe) (w 0x223c08d80690ee6 0xb4494864f003a 0x149429880350046 0x6c01c8a8f1246))) (q (q (w 0x210c3b98cf480d3 0x1a402886a519ca 0x248c01c85310a4a 0xd4011801d0036) (w 0xb9c0c587728073 0x1a66ac823919ea 0xf2039c07319e9 0x23145228a29060a)) (q (w 0x210c21082070f8e 0x1a4438811b00e6 0x744478525151e 0x8c01689290c9e) (w 0x57c0ec80350a1e 0xf600d89230072 0x81c034c9d71085 0x6c491801d00c2))))) (q (q (q (q (w 0xe40af80350046 0x293c5414035807a 0xd40288201118a 0x193c01c81d9007a) (w 0x6c491802d1252 0x132c2028ee4806b 0x188c07e8467170a 0xa2c149828d0606)) (q (w 0x2a0c52287c7124e 0x210448d804b1db6 0x76401a888f11ba 0x193c4d187310dbe) (w 0x1a201cc02d1252 0x231410682070eee 0x7400d89230072 0x84c2d2401d8046))) (q (q (w 0x248c01689290c9e 0x6e00e80350036 0x74a00ec4b5043d 0xaf453b40238316) (w 0x105c1db8498805b 0xd6448888d1132 0x1bda01ccbd70c69 0x1eca01ec46908d6)) (q (w 0x1e3c5d4404b8e0a 0x123c45040618dbe 0x132c52a8c9280d3 0x193c78c407388de) (w 0x30417a8bd480eb 0x75c58c81408127 0xde1db80368157 0x117a01cc2f70071)))) (q (q (q (w 0x136467940df9466 0x4cc47b8f5281cb 0xc4c18b873a8253 0xa12098c1270252) (w 0x2514748873b04ce 0x159474b4127824e 0xcc41458285043a 0x28b43248abd130a)) (q (w 0x2d9c26e854f05de 0x6e40d6829911a2 0x4c409a81270616 0x4a614381278252) (w 0x4a411881271ed9 0xf2c0664129928a 0x49c09482888263 0x22ec14b88a2824f))) (q (q (w 0x40c2bc8aa48253 0x5161138be4827b 0x1f520a5c1e5038d 0x3b7a0a7c7b5053a) (w 0x3a540f9817d0616 0x5ee61f804e82d3 0x1f8c45c80a300e5 0x15044784189915a)) (q (w 0x27f20cec3450692 0x273a0dec04302be 0x7ae0c581d302aa 0xbaa109c31905d5) (w 0xab4767418f831e 0xfe44cd421f856e 0x90e2248d1a845f 0x311204fc97b013d))))))) (q (q (q (q (q (q (w 0x3ae429b83610752 0x200a126c231047e 0x2af42d942bd83ee 0xb9e2688dda8587) (w 0x243c48686cb1209 0x1ed2186c9071226 0x19a401e431188de 0xdc61ba8d34865b)) (q (w 0xe0e49a8d391261 0x17ea1c5cd391035 0x26b21e4c9fb08a6 0x26821e7c3f30532) (w 0x2f445e243df8532 0x2e121f0ceef1dea 0x10766d083e58532 0xe0e2da84170705))) (q (q (w 0x2be2215cf35120d 0x113404b442d8cb2 0xf240688621016e 0x235a05bc231047a) (w 0x2a0a1e4c96903ca 0x133409f416382c6 0x14c475c413f850e 0x3adc2b2442f8572)) (q (w 0x114e14c8386886f 0x13744138a430861 0xbac52482991aaa 0xf847c944318306) (w 0x4fc28783b30792 0x1e74198828b1d72 0x268c52286df0eda 0x4fe17781030532)))) (q (q (q (w 0xa2c14384ff1d71 0x4fc6aa843109ba 0x74c04c8051070e 0x29241758da11a12) (w 0x8fc00382310306 0x10dc14343b38532 0x8fc40182b9085e 0xaec70a43c98462)) (q (w 0x2da41d943e1955a 0x60e1f083c90306 0x9321d9cd890131 0x36842c5829908ee) (w 0x40c75182eb1a12 0x26f409f424d8216 0x2dac09c80511182 0x8c4143824d1a1e))) (q (q (w 0xbac6d083b30b16 0x60c08581031d46 0xe1a09cc23f047a 0xa040e8805116ea) (w 0xbbc68481390516 0x42c08182eb1d46 0x2e843f741398532 0x1204491413f9232)) (q (w 0x2dac182828b0e9a 0x237c4948813120a 0x37fc5338df8849b 0x247a1d9cb851c02) (w 0x24141268921006e 0xe1c09f83b3124a 0x2640288da10532 0x248400287c6806f))))) (q (q (q (q (w 0xecc46e8841120a 0x168c0b14005827e 0x34414580971b7e 0xe1c002849b016e) (w 0x32414c823f05a6 0x1611e823101aa 0x21ac43d8fe10f75 0x21cc4378883104a)) (q (w 0xdc06480d5000a 0x6bc0d581850132 0x59c172817d0362 0x8f416982990272) (w 0x1232002c23f0306 0x160028037856a 0x2be44408bcd1331 0x379406b8df51b42))) (q (q (w 0x8fc246828b056a 0x4b204bc1690132 0x200a01bc097006e 0x8c41878a651986) (w 0x379457c4097806e 0x1e5a096c097016f 0x101c49e85110d9a 0x25344a880191cb6)) (q (w 0x7fc0fc812709d6 0x8fc09680511a2a 0xcfc04b80370462 0x80457c8a9c8273) (w 0x8c419f8139164e 0x4e604b8de5006e 0x3a02096c12d00a1 0x4b41008f611ca6)))) (q (q (q (w 0x155c507412d85ca 0x396c2c1893d1d8a 0x218c5ca8e8d08fa 0x3d7a09fc21d1006) (w 0x8fc093813f03f2 0x2be402841278462 0xb940968127027f 0x379401b813905de)) (q (w 0x62c2a74127812e 0x16cc2688941025b 0x393c308878f1582 0x141457c847b127a) (w 0x3a2c76184ed09de 0x200c5ca8e8d1cee 0xa2c14082b30562 0x8fc10e8de5024e))) (q (q (w 0x49e04b80370462 0x17fc15a8d1f0791 0xde01b8097024e 0x49e15a8097850a) (w 0x394a09cc65515f1 0x36dc4a241638402 0x393c500893d02c6 0x1fcc32a8af908f6)) (q (w 0x13ac08584ed129a 0x25c159828b024e 0x39dc09c8e4e824f 0x37620b1c2b10556) (w 0x25c15582b1024e 0x267c3a44037806e 0x162471b8a7703fe 0x2ff204bc6450936)))))) (q (q (q (q (q (w 0x19544cc41279c06 0x49c14585cb02d3 0x25c09382b31bea 0x33fc32086450936) (w 0xcdc5fe409794ca 0x2a9c1b481279abe 0x25c18e831f0636 0xc6c5538126812f)) (q (w 0x3b0a093c4ef063a 0xacc39d80191b66 0x2ff40ec820103fe 0x126c64340199abe) (w 0x29dc0ff8285161a 0x195400c82ab1c6e 0x49c67f855509de 0x7cc6814019812e))) (q (q (w 0x6604b8019024f 0x35c49b86971041 0x2aac4b3891507f2 0x20ec25d40978032) (w 0x191422780971672 0x7cc18e81270c82 0x259a04bc01911fe 0x29dc0ff8aab0876)) (q (w 0x33fc73b82ab1c6e 0x395a093c0970032 0x2c3414241af954e 0xaac09382318936) (w 0x25c0d78cff1cee 0x5dc4b540198032 0x2aa439884170b96 0x249c6fa89ab19c2)))) (q (q (q (w 0x379449b84a101b6 0x22ec06b882105f6 0x37400c896f006e 0x49e11a8ff4812f) (w 0x5de0f98b17067d 0x379406d8df117f5 0x25a20d7c019012e 0xfe46fc423d87f2)) (q (w 0x5da158ceef049b 0x3a5a0bbc1af056a 0x28b45598abd1602 0x7fc0e785831436) (w 0x6404b8aab03b2 0x8d47208e3d09ba 0x87478b826504c2 0x5dc14382851a1e))) (q (q (w 0xf845fe40198556 0x2a9c00c8177056a 0xc9c19f4019835e 0x330a04bc2b5006e) (w 0x347c5fe80970676 0x2afa04bc2b50bfe 0x399c4ae82dd09a2 0x19647e188b712aa)) (q (w 0x1447f8821d15f2 0xbbc75d848f0032 0x337401b82b5067e 0x36b42e586390f4e) (w 0x290419f806d18c2 0x2ff404b848f1d76 0x17fc68f80370032 0x219c0e5406d856a))))) (q (q (q (q (w 0xa1c0ec805d0222 0x248c49982051222 0x35c62c87d1103a 0x398c45b831d01ba) (w 0x640288af9085a 0x131204bc2b5006e 0x38e43eb895b0e06 0x2f144948da1122e)) (q (w 0xcfc06e80d7104e 0x193c04b82071b2a 0x14415a806d15f2 0x142036c0190132) (w 0x103a04bc019016e 0x309c2d186451076 0x81c06e80970af2 0x2dc18e8096816f))) (q (q (w 0x24dc78f8a4c816f 0x3e8c4738fe5124e 0x36fc0bc8af9153e 0x16943b9863907e6) (w 0x56c0978d971732 0x2ff410680dd050e 0x14419380d706d2 0x58c04c8df5006e)) (q (w 0x4be0368019016e 0x4bc66181391ced 0x1b400c8051016e 0x2dc5558af8816f) (w 0x1b6036801900a2 0x285c71e82110af5 0x3e1c7e4872505de 0x30c47998823076e)))) (q (q (q (w 0x3ec445e893912c6 0x35c6d08af90c9e 0xdc00c805100da 0x249c20b8ae0816f) (w 0x3e8c54f893712c2 0x2edc57c86551fca 0x137c5d6859906ba 0x8d458686411a36)) (q (w 0xa14088821d04ca 0x38dc24780d7050e 0x6402880b70636 0x374a05bc06d0556) (w 0x1b4155831b1cde 0x39942cc8e3c825f 0x2b3c30f84dd0062 0xaac0848105071e))) (q (q (w 0x2dc09780971cde 0x1b41558019006e 0x3e8c2478fb08063 0xc6c2f88eca806f) (w 0x2645558e63012f 0xc403682ab0032 0x55c3d18c208063 0x35bc0038d8080db)) (q (w 0x2a4447b40b7826a 0x112c5588482825f 0x118a09ccacf03d2 0x357a0b1c46f0146) (w 0x178c31b41779826 0x7fe32a87d4835f 0x4fa102c5310759 0x29a200cc0190062)))))))) (q (q (q (q (w 0x2d9c0d6806d1d1a 0xc61338157047e 0x3d407c834f16fd 0xa240188bb480db) (w 0x234a018c23f050a 0xa6446788cd05ce 0xaae23684c6827f 0x1692159c2030b49)) (q (w 0x13bc79542b58a62 0xbee24d84c685cf 0xa62193c9db00a1 0x123c02743379fca) (w 0xde01b8298809f 0x32021c3c2ad1701 0x5fc4f9438f8ca2 0x69632781a48767))) (q (q (w 0x2d5a1e4c1070b61 0x19641e943e18c96 0x4b62ee812c87a7 0x31ba04fce53013d) (w 0x29945fa442d9322 0x10c61628744885f 0x29ca21bc1bd1389 0x2644122443b8cb2)) (q (w 0x115608788c8848b 0x5ea0f7c4e503dd 0x192c36b417b891e 0x11de32d8fd288e7) (w 0x6ea17ec1fd05f9 0x19742c641bb89d6 0x120632d8f7e88fb 0xcce19582990665)))) (q (q (q (w 0x37b2218c1030861 0x194401c448d8212 0x12be32c8af28073 0xbea10cca910431) (w 0x14b43b942fb8e62 0x12ce5cd84608963 0x3a3225ac46d02d1 0x190c25ec3170626)) (q (w 0x134e27284f8899b 0x2cda03bc0770cc9 0x1d640e644e78b96 0x3743ea44ef8a8a) (w 0x14460d88aa489eb 0x2f8a289c31b10f9 0x4228cc30f14ca 0x3d0a28dce4b1c9a))) (q (w 0x12bc40e451f8cb2 0x14e62ab87b08a67 0x1d65e280751e05 0xa644538a8b11e5) (w 0x14400c8285043a 0xa7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9298280512273448853677),(5,1026919682631073927),(8,1026919682631073931),(9,1597526),(10,1026919682631073939),(12,1581239),(13,1491030),(14,76171219020335034714685615),(16,12886425686),(17,129205167063215),(20,576519582752784426),(21,128106460790951),(22,8892199941622327533721),(23,25577393810344079191474197003519500690074068238353),(24,16308986039),(25,96722736381154323641933880),(26,104580717292610279621181466),(27,16174293070),(28,563009333223759931),(30,15052993573043837698114),(33,1139543212648169648),(34,487304290122605574901487157182466651111458),(37,38689574294820702671994959),(38,4722852930459380867114),(39,1139547611097399374),(40,1425454),(41,3894502445856234809379096686108686),(45,8966144543904526360744),(47,1085496717980704941),(48,124528251687765581851271193),(50,103916131229862),(52,9187564022332639903798),(54,73449143448125039587704966),(57,38689869388680487002906646),(58,1134992878205608016),(59,2312442300355490579888528234397717),(64,9335169527061367193779),(69,133605830910133),(72,7859141735598508892296),(73,4722776346173823598621),(75,9335174003719469965464),(76,1425561),(79,1085489020795371696),(85,1035927981598785670),(87,8892398123648451748006),(91,8523413677836462317741),(92,130872972058111075510771726),(99,1121528812863299737),(101,13356465085861937504303),(102,307042983687456028022492430370),(111,465522895143708307142464802077541291606022),(113,1135013219506298896),(114,1094503917570834570),(116,80273610948643),(121,873790146729820294),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(126,14905419600110310195234),(127,4929100957977402469016370397888576),(128,873797843311214726),(135,107214464712872),(138,136901480013993),(142,62126769537071),(144,10846928735012546469894),(145,10847144907794660253702),(146,10847144912192706764806),(147,133602945179801),(148,9150449853946866901047),(150,1058470169796796589),(151,136904701403248),(152,307042983687451524422865059874),(156,9187564043223495475352),(157,819750800968704134),(158,9335169526511208628397),(159,73148646198845036336513074),(160,1035927981128999046),(162,4722884429266077171738),(164,7302553858654636807934968194465862),(165,11142342363015744405542),(167,9150269686871960772624),(169,62126769504303),(177,1540278906014588953),(178,1085494517279621265),(180,544999332760977464),(183,1094503917570801798),(185,2170465435547780508135207559380998),(187,8412539555311223431340),(188,134156727894228),(189,626472924403062544563535626318),(193,9298280512273448853643),(195,38689869442725882091987023),(196,599219199673122840301932068919),(199,129205234262155),(200,837765199746654346),(201,1053937981860438154),(202,1053944578930204810),(203,1053944579064422538),(206,199027308986435),(208,139104597016669),(209,193521630494749),(210,193522435842136),(212,12322906976431189925902),(215,76473745663680669208248497),(221,76473487400249288509849769),(222,1139543212648169641),(226,3288653839),(244,1121528813870317752),(245,129205167055017),(246,11806492703664235683857),(247,277330306866150144393750085666),(255,136349106577424),(258,623997044324307112237880148137),(265,139100771664029),(267,1080969475564880016),(268,1121528813870399705),(271,833266547921461338),(273,9335137998015013953709),(274,1139544311153205436),(278,9335174029561348718773),(279,4464621029225755246617),(280,1139511873076895837),(286,1135039055814860879),(289,9335151501116710551708),(290,127558852821201),(291,1089973376620331187),(292,1089971177462849682),(293,1089973376486105234),(294,83570467741777),(328,2434136767347830231678982132613144),(332,1572993),(333,129206173704365),(340,75264524556531677361733805),(341,1585337445699518551),(344,131951596609617),(345,1085495067505189009),(346,1121528812326486185),(350,72846193157825370428661928),(353,1896079222515712050),(362,138548129538064),(363,8892357580805304238225),(371,130304208887976),(381,226514227429464),(382,132506654728361),(390,13651680614313187983410),(392,684626314170916880),(403,1441247545854009400),(404,9298023808193999020188),(406,2028461339989100619057313886584838),(409,175926223011888),(411,16241401970),(427,14794739153262386675778),(436,16980418716),(440,103367400792108542871592982),(444,12322888955985366491143),(446,9187564032778806075537),(447,846849518089030855946956030024),(448,827042477460455760500823244872),(449,916148777716866795772098306098),(450,9187564045974153863337),(451,100617461899411),(453,916146356987535491015058538524),(454,891425031574052344718489354278),(455,1441220604597854264),(459,1139543212648267957),(460,4722911482202137485337),(461,8670996634326321684648),(463,109411771653779054783848495),(464,905332938857717908),(466,1121530463808782505),(467,8892123369431062618246),(470,623997044324478254521815269548),(473,132502896615563),(476,1085494517749383337),(478,12765664862997775466522),(479,454634856505781752285016908601761049657410),(480,193522167308361),(481,13691871370),(483,279804675381591002585202180125),(484,9187564028380759531673),(487,14027325528),(488,59822521210098784730594229708680224808),(489,226506979254320),(491,1116998272918601785),(492,129207784546474),(495,3506368),(496,113643639274792352479641625),(497,138551350722624),(498,12885655640),(510,136904768463029),(516,9150404801458388541468),(518,15906709713),(521,1139544862318100653),(526,138551351279704),(527,11585037196439035723823),(528,1085466478122246230),(529,846853145309220565352855535686),(531,16242082003),(532,14228807826),(533,103371643597288141908271126),(534,127558852821209),(535,9335115465721481019580),(536,1121528811387101353),(539,76473450479740094021795985),(540,138550679633974),(541,508963938403475473),(543,138555109081181),(544,127243722573444371188432916),(547,133605831123122),(553,105565397712943),(554,1026919682832433320),(562,1932092074401251350),(569,4612231017210393067580),(571,11806956639300933394492),(574,544997683224911928),(575,1139543211641364653),(576,4169432579004432842799),(578,16644776088),(579,511805950012342414503419243233543486767170),(580,1117012018358452376),(582,75264561580636857687212205),(583,139104932995265),(586,8965694149300729634845),(587,1139544860908789941),(595,75264487744112721684529319),(597,1067482319538323643),(599,7584022607),(600,1121524965713928361),(601,5131994359914411246737367526473750),(602,544999332760969272),(604,139101979648157),(606,1139535512979595432),(607,1085497268139008167),(614,9335151504415446753448),(617,1612345298226266150),(618,194621209362531),(619,194621209395299),(621,133603213639863),(622,16242229475),(623,16242262243),(624,9187582063123052830896),(627,1139531664957333621),(631,32644945066118975328665614),(634,136352394838032),(640,163354646046384696539016463816118745096239),(644,14563647579),(648,74962293182675219765354664),(649,1139544311153041589),(651,2454431560583041301546289728946210),(652,9334921798841533825192),(653,129204697268392),(654,1360181098864492558),(655,131954348400668),(656,129204428857517),(657,13282196226605859799080),(665,1080949678382112796),(666,76473745663672969271255192),(667,1080992019110232232),(668,4612194984014522048541),(669,1117024664621220008),(671,70729355515415251488456764),(676,4722830402015615115286),(684,576522879072927791),(689,1139536062735409320),(691,8966176081197418266670),(692,1012665177679282903948303024157),(698,1058458625931321514),(703,1094503917571096749),(704,1135037413930401964),(708,139104060121269),(715,52178486817342868605389232924977979442),(718,8892380109250009637039),(734,9187573052623585460403),(749,13724936103172250681428),(751,13724936101522781667380),(752,13724936103172250435636),(758,4722884447410435317786),(763,9335169527061702738093),(764,1117027414004367540),(774,1693423836756484184),(781,34760011924705551545983001),(795,9335151511563211866289),(803,75264229273503114548084790),(804,3539072),(811,9335043359741414219832),(815,14351864145614343323654),(819,2920983927917984042843485220855855),(821,15089887040847405711394),(822,37783396492987538130534425),(824,4706091010450892527194492555943958),(825,3547451),(826,1860111448459337810),(827,1139543211641249949),(830,3186959),(831,68727597654103),(834,3514641),(835,106115422871725),(836,3186967),(837,127005875372207),(838,3350807),(840,3514649),(841,3547417),(842,1121529912375025817),(843,70374851739677),(844,1711436585662898236),(845,14499591230488700059682),(846,1121529913448865973),(847,14794739135668052885538),(848,14499591248083033849922),(849,3187043),(850,103366643802285),(851,3186983),(852,3350823),(854,1139544311555596466),(858,22951780374),(861,14352080331592878678034),(863,3383607),(865,16624574910307145563291670),(868,3547447),(869,111829881547431942942285874),(870,1116991675178483801),(871,576493741612089370),(876,2515266397298923014271456770277404),(877,3350845),(878,1139544861982597307),(884,5132066197314535751308738464964778),(885,3187015),(886,8670987639222433071242),(887,14647165200672710262850),(889,75264635322574957832405161),(890,1121515068766822581),(891,15052993570294320398402),(892,623997044324275582642374926505),(893,12064621030353373036610),(894,1049465722005553335),(895,119309226450998),(896,132506990280809),(898,2744448),(899,3514703),(901,3187027),(902,14942313105852063088706),(903,80273610948709),(904,3514715),(908,3514711),(910,5132066197616877877689981605527736),(911,12322888959833724805194),(912,3416411),(913,1139547609688113333),(915,12322934004626561294410),(917,2515266406971510306941989988876316),(918,1035908187906162790),(919,76473745654669618575777965),(921,76473745663674068514472104),(923,1139543762806513837),(924,129758144512075),(925,1080962878159519856),(927,702641815480746012),(928,1116972981198831736),(931,11806425149669825175577),(933,76171514199744520536793233),(942,3481963),(945,7018491220543442926857347916062746),(949,1053922586415644778),(951,127005942538409),(952,508966138500808783),(953,15705358563),(954,138555110088899),(957,2353044271366085089298874074783786),(966,136355885326525),(968,1504253408134668358),(969,136128068501605072126751667837006543773702),(971,544999333566283856),(973,8389353560),(975,103367400792108542938767439),(977,12550873269),(980,1121528814205984976),(981,3408000),(982,122407428963142850071593026),(983,76473450479738993235148974),(987,85771571404816),(988,11585118278274758623261),(1006,684627416971264024),(1025,1026919683100868776),(1026,139104597278893),(1031,11806492703664504242205),(1043,1121528813870096557),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1051,4722848418613416312911),(1052,921139219441970303187357958226),(1053,132505983885488),(1055,80273610948686),(1057,98967590600790),(1059,80273610948698),(1061,64080595611984007657504902),(1063,1121529912375042229),(1065,8412557571358731862169),(1067,12349530151),(1069,38690090862199362336251929),(1071,599233709660911500678794788878),(1073,1135006073687965820),(1078,1089954680828477532),(1082,1139544861915488429),(1083,14832722058),(1084,61816607172050968150277726847409750098),(1109,136351924822074),(1139,8120893520),(1140,136904768684089),(1141,5132066196407620016681475903127746),(1157,576524531696025650),(1209,13577312602188029632529),(1210,1504264403250921542),(1211,12323542065895017365574),(1212,196819561537571),(1213,1026942225639678146),(1214,72846451628423431014703272),(1215,127005875364010),(1216,2941231),(1217,837771247731761298),(1218,3547457),(1219,106394770402078996147732567),(1220,3449209),(1221,3088705),(1224,15571148995),(1225,1094503917638443206),(1227,38689869393186286190911510),(1231,16107307089),(1232,3506304),(1233,3383424),(1234,576527279736946744),(1235,1117027414004408500),(1236,113643749955257344492838937),(1238,8590655568),(1239,1080990364070625361),(1240,594245071879327059109264850984),(1241,576527280542253112),(1242,3481959),(1243,4722884455657577693222),(1244,544999334170386520),(1246,15839617219),(1247,74962256293719262832951494),(1248,1053944579131490442),(1249,9003105606937009897652),(1251,576522881690370096),(1252,123617277192009961460531234),(1254,1121523314097250473),(1255,129205167055014),(1256,11142297321521979711530),(1257,12617998379),(1258,101167352111239),(1260,1094478076094898346),(1261,1441214007528063023),(1262,131951865233501),(1263,193521630511121),(1264,9187505471138766872729),(1265,70376865062992),(1267,76171182126824894981734459),(1268,15200662114419358572592),(1271,9150404794861318774800),(1272,70124154677265752803598426),(1273,132502896615594),(1274,132506923163821),(1275,2028466290842674116885172300431366),(1276,139104596893867),(1278,1139543212648366288),(1280,1044962122311065775),(1281,1139547611231568050),(1282,9187573055923462774873),(1283,3121505),(1284,62128581705807),(1285,139100771729565),(1286,80273610948694),(1288,3514721),(1289,2892097),(1291,3481935),(1292,3449143),(1293,3473536),(1294,3383643),(1295,4722780864069048614986),(1296,11621863147636018077725),(1297,3416379),(1298,9335079424828693086347),(1299,1085496716772614289),(1300,576496490189807633),(1301,1134987379708313724),(1302,3440768),(1303,1040432131049119914),(1304,3481903),(1306,1445686270402904086),(1307,38688024552122086167093270),(1308,16980418780),(1309,3449175),(1310,3383639),(1311,3088727),(1314,70373106745392),(1317,3547439),(1320,127005875388591),(1321,136351656386614),(1322,2892119),(1323,3210093795282921119769),(1324,3416445),(1325,9187573042176412975271),(1326,2810177),(1327,136901480038553),(1328,14315123807345938333762),(1329,1139547611231617208),(1330,16980418748),(1333,139101174456498),(1334,8590688336),(1335,792356585258722914493996171311),(1336,2535548816574497813508442351271970),(1338,119311240331438),(1339,1085473625686343855),(1340,2580791),(1341,18136064257745605194104854),(1342,1139547611231699122),(1343,1094504467595583658),(1344,3383631),(1345,70373106712624),(1346,2842967),(1347,9187564046524177907889),(1348,9298280537558256320614),(1350,1139547611231748312),(1351,1121524407836917846),(1352,136905372786883),(1353,136351656714294),(1354,1035891143059628115),(1355,1089997560506671187),(1356,1134992872366907451),(1357,864774697312247872),(1359,136354877939814),(1360,1089998115900416135),(1361,102816149790859),(1365,16644964481),(1366,16711983288),(1367,1103507265045233832),(1368,132505715417264),(1369,3481969),(1370,1540278906819895321),(1371,129206173802669),(1372,1116994424628682904),(1373,11806492703664302841873),(1374,3449203),(1377,9664413777),(1379,4612208486566060326968),(1380,1035927975893524519),(1381,3039543),(1382,68727262109756),(1383,1121530463808970936),(1384,16926990841658739207225358),(1385,4722848418062922276878),(1386,2028404384168011861222355525255174),(1388,113643749955256794804297784),(1389,123616539322239865447612450),(1390,3416435),(1391,13208697519719702085702),(1395,8707655931444491026493),(1396,508966137426739217),(1397,32340979549720044529565710),(1399,1116998270905163831),(1400,9150639005139001606187),(1402,12987642871347265273984),(1403,136355548889177),(1406,1139543212648317098),(1407,139102985822269),(1409,18136064262251954405949466),(1410,1139544862318485724),(1411,1116999922856960055),(1412,13651108582383788974135),(1414,139102986346675),(1415,139102986403957),(1416,139104059367485),(1417,11843327642267988451354),(1418,139104060407989),(1421,11585073225236054728730),(1422,1121530462466408600),(1423,3416427),(1424,100953939833753197487767566),(1425,9187523500382562484376),(1426,133603012305043),(1428,139102986403949),(1429,562985691509047338),(1430,1085497268072218825),(1432,16106790929),(1433,1139540462862344379),(1434,1135043461780512846),(1435,1139544860908855483),(1437,13577871088677286715472),(1439,837769598330101899),(1441,100617193595046),(1442,68725584355353),(1443,73450656252294015177212082),(1444,3449191),(1445,7084252354570109820987),(1446,1026942225639629000),(1447,8855301946026721869968),(1448,8892393620597372199057),(1449,7084401006900703273116),(1450,8412692695292619317442),(1453,129204361674891),(1455,9298280542513307254996),(1456,108202698242195238399959087),(1457,133603213631654),(1458,136905573728361),(1460,106115422855338),(1462,139104060383445),(1464,1121528812326428817),(1465,7084369463005371957271),(1466,70373106745400),(1467,102816082665617),(1468,136905573990569),(1469,7383693401798483610300883088785451),(1473,563016481593032760),(1474,8590688344),(1475,1116992773347090489),(1476,76473745654662473696542925),(1477,68725584314442),(1478,16617195862012337906097615151594356742),(1479,127007620407462),(1480,1139547611231781084),(1482,1089970077414260850),(1483,100063276326966),(1484,1085497268139204777),(1487,1121528813870252208),(1489,4722762847470978908182),(1490,1116998272919207993),(1491,132502963167313),(1493,134702725243050),(1494,14832705692),(1495,4722780864069048614938),(1496,284752808613771781502900035606),(1498,133603280773303),(1500,70377133531216),(1501,15839289450),(1502,1085496717980688557),(1503,79170877661263),(1505,123616834470152191827386402),(1506,138548666663001),(1507,1094503917638443208),(1508,1085494518957400233),(1509,14832107608),(1511,1121523315976364201),(1516,1121530463808970968),(1517,576529479565672540),(1519,1085496718383251629),(1520,1121529913046130869),(1522,576493191252230170),(1523,136903694680181),(1524,576491542320398358),(1525,4722911466257004249113),(1526,1121530462130856089),(1527,68723839295536),(1528,133050571571281),(1529,1950088878576943126),(1531,193521630543951),(1532,4722888963654446407730),(1534,8412544060560386654376),(1535,623997044361407791257462694068),(1536,136903694672041),(1537,1121529911972389045),(1538,1062978719844114637),(1540,38688873214948814547705873),(1541,93696068076206599713513494),(1542,9335079443521531822237),(1543,1139544312226742453),(1544,1121529911972421813),(1546,1121529912375124149),(1548,100617059377297),(1549,1121529913046376658),(1550,1085495067505336465),(1551,122105197364106410166902818),(1552,1026919682631098536),(1553,1666456664482406450),(1554,12322888959833657434129),(1555,132506990485680),(1556,119311173222552),(1557,103375480398456633684475911),(1558,1139547609419391129),(1559,4103511361042210280158765329497078970909524002),(1560,9298212957725321977899),(1561,9335174031210683146397),(1562,1012665177679282912195445588002),(1563,117570471157442691406618630),(1565,626470506071704371203474423965),(1567,76473450479740094625972418),(1568,1089973926376104075),(1569,1085495067505270953),(1571,12618036865563303231567),(1572,851282596369686674),(1574,1094477526137757862),(1576,1085497268072095913),(1577,13282196222757367775281),(1579,1139547611231748280),(1581,8560329705972183711912),(1582,1139544862318362829),(1583,1089973376687325330),(1585,136905572950073),(1586,76472970760795992041562269),(1587,127008761127081),(1588,1139541010403442861),(1589,13208332681419566997542),(1592,9187505488733100589209),(1593,9298280542513911234761),(1594,1121528812863414441),(1596,1121523315305275561),(1597,1121523315305160857),(1598,1121523865061171353),(1599,14026801240),(1602,131951060058200),(1604,1139539913106481325),(1605,1139544860908806325),(1606,1139547609687875765),(1607,576524531696156754),(1608,133604757184693),(1609,12618090910408166268950),(1610,12618090910408166268998),(1611,1139539913106366621),(1612,9335174030110903435433),(1613,27808651491857247890653210),(1614,11437373169657520111641),(1616,1139547609419415733),(1617,1139547609687883957),(1619,2974031),(1620,596757225045801650684908077250),(1621,1121528812863496361),(1622,127558852821192),(1623,1121528813870399688),(1625,1121529364297031849),(1626,75264192533143952200892568),(1628,12765561280206010277917),(1629,6973711533054328791094),(1631,103372086837060417840930838),(1632,70374650404881),(1635,1035911484024758359),(1636,576487143736950822),(1637,14020966716625669070901),(1638,111829881506892948957519927),(1639,27203930336646697224339496),(1640,138554169442397),(1641,11806492703664504217625),(1642,122105197422654854925770786),(1643,12550840490),(1644,1049465169229701254),(1645,13651153631026661310546),(1646,8707921672960839467182),(1647,2434166482744992868098160277864488),(1648,4722776358819750961181),(1649,133605831155925),(1650,129205234262191),(1651,1094503917571219669),(1652,14564352146),(1653,1139544860908757149),(1654,1044962122311000233),(1655,27506309415048039130251290),(1656,1094478076094881962),(1657,129207784259722),(1658,1121529913046163637),(1659,1040428282691272873),(1660,1139543210836074669),(1661,9003105606937009922230),(1662,13651113095330338922551),(1664,1103514961828012178),(1666,9150670557827942441133),(1667,114912589840528),(1669,8966135548799832473746),(1670,9335142471920310231127),(1671,127005942538415),(1673,8523413684433464967302),(1675,1040450824424702118),(1677,1139544860371943580),(1678,111829918476942290041921591),(1681,75264229480686291741327529),(1682,11437499272096421175334),(1684,29922832695026112912244742),(1685,1085473625619234989),(1686,10268295196),(1687,1139547611231699154),(1688,1121528813870399654),(1689,1042415336882693115867868577814),(1691,1053905541636317274),(1693,1121528814205796553),(1694,1139547611231699156),(1695,9335174031210683580598),(1696,9187577560622870315190),(1697,12322888959833724805134),(1700,4722830383871055749134),(1701,105563586011200),(1702,193521630511183),(1704,1085496717980573866),(1706,129207784399021),(1707,1504264403250921486),(1709,1026926829993599151),(1710,837768498281513018),(1711,8412526042313250930856),(1712,9335174030110903369933),(1713,9335169527061367193780),(1714,864790096045736000),(1716,8855301943827363070105),(1717,132502896615590),(1718,12550815917),(1719,127008760971398),(1720,1094503917571063974),(1721,76473450479740094089068732),(1722,1094503917638443174),(1723,70374583304217),(1724,102816753819818),(1725,101716571013289),(1726,127008760971335),(1727,139100771688618),(1728,837765749569536138),(1729,9335169526511208620205),(1730,1139539913509036205),(1732,12550791341),(1733,1026919682966642856),(1734,1049464069583937707),(1735,4722780857471039037457),(1737,102265051127866),(1738,1139543209829400749),(1739,1139543212648366256),(1740,12322906976431257542726),(1741,12322906976431257542670),(1742,108203104088588605979025455),(1743,1026919682631073959),(1744,16912711773),(1745,1139547611231781052),(1746,2028466291749516073564784185065478),(1747,9335151511563211866284),(1748,1058470169796796554),(1749,1058470170803527855),(1750,76473745663680668939780263),(1751,129758144512209),(1752,1058448729185837225),(1754,127005405601927),(1756,1121528814205984944),(1757,1085496717980590253),(1758,76473561164692741804105885),(1759,14295900304),(1760,130303873360038),(1761,101716638163113),(1762,12416573609),(1764,134705611301043),(1765,1139516821147680944),(1767,6174736449),(1768,9335174003719671251113),(1769,1139544862318485692),(1771,12765628834750780792858),(1774,1094503917571219657),(1775,1121523315976298665),(1776,8633945489401927565418),(1778,16913465473),(1779,9298280541963685331113),(1780,35737819283481),(1781,9150404799260976144438),(1783,136349643120727),(1784,10201538649),(1785,11878801464),(1786,16644243545),(1787,9298212923638247186507),(1788,10201276494),(1789,9187564043223428407462),(1790,75264598415575463050444968),(1791,1053925882802675799),(1792,1089954680358510679),(1793,1139516820946280621),(1794,129204428857483),(1795,128104917229737),(1796,15637799081),(1797,129758144512204),(1798,103366643851411),(1799,127555698098265),(1800,70730536080009972552138919),(1801,8892353066758370107560),(1804,1020139063865796266407922106416),(1805,8892199938323725557814),(1806,76473598022154291630325941),(1807,977396031527518352),(1808,14564303000),(1809,175926223011896),(1810,1103488024195801264),(1811,9298276039463032750258),(1812,8929061901823173083271),(1814,9187564045974489211056),(1815,130306155282576),(1816,1139535513248047272),(1817,13208386729564038815782),(1818,74960522106096258035064984),(1820,138548129792081),(1821,85771571306524),(1824,9187577558970179969199),(1825,13208337187767973437478),(1827,14027415690),(1828,12685074613),(1830,1925349),(1832,599232499111769452597506064552),(1833,16175112368),(1834,1135033558256771143),(1836,133605830926517),(1837,74962256293718160435437736),(1838,8412544060559849750675),(1839,9298244509318174482601),(1840,134156727894237),(1841,16913399937),(1842,8707921672960638042284),(1843,8855491099955487432747),(1844,1121523315305357481),(1845,7158165463547801387146),(1846,1094500065857601704),(1848,136904768413877),(1849,76473561092630749182853276),(1851,1116991675178483832),(1852,9298280542513239957673),(1854,13355924648408021327914),(1855,1058442681200779430),(1856,68915893012529460567990440),(1857,8892389116999019921579),(1859,13651113095330339184727),(1862,124806650757288),(1863,103366643826731),(1864,8412557571359201657000),(1865,8855504605810728960144),(1871,1121502422705234089),(1872,16107380817),(1874,132502896590993),(1876,18777373889419200718953653516160606242),(1878,1139547609755197624),(1879,136903225057464),(1881,9298240006267967250602),(1883,8523422685585540047020),(1886,11437499272096421175318),(1887,1121521114201645228),(1888,139100771754162),(1889,810742502202212376),(1890,1053941280395296874),(1891,101167352111273),(1892,100617059377305),(1893,9335174031757284933784),(1894,98967590600782),(1895,98967590600794),(1896,9335137998015349399721),(1898,16443170997),(1899,75264524642109965081100456),(1900,16711983320),(1901,66524816007216),(1902,136349643120718),(1904,1121498023584800846),(1905,1067480117562171565),(1907,1134992877668769873),(1911,131951596798041),(1913,623994626214584615929455706284),(1914,128653061865561),(1915,1139547609419407541),(1916,9150666051479267565734),(1919,282280555275775397087943393307),(1920,102264782659642),(1921,85772108242972),(1922,13208337187768711438383),(1923,68723839295544),(1925,83568924237911),(1926,1504245711217238030),(1927,133605830836370),(1930,70374918840337),(1931,1085473625216540847),(1935,1116971880478531599),(1936,4362567736),(1937,1540364119575298115),(1939,9335137998015349260457),(1940,9335174031210683621558),(1942,1053939631262097546),(1943,18777373889420711876228171802628988962),(1944,16376553667),(1946,103371643597287042329468950),(1947,1558295504352665629),(1948,4362567728),(1949,921139219441970303187357696050),(1950,8523422707025748263080),(1951,1035913683047768091),(1952,7158178974346951868550),(1954,136347495669789),(1955,136352394838044),(1958,4722884429816101527578),(1959,1139547611231649980),(1962,38689869388681037228515350),(1964,203417369329699),(1965,132503433502889),(1966,16912687197),(1969,116010826260627),(1970,126456722677824),(1971,109412029908202684592807978),(1973,8412692694742863511746),(1974,8412557572458780418214),(1975,16175112400),(1978,37783396492987538466078749),(1979,140212951860149181358312424294993061101578),(1980,623997044324487282064853745838),(1981,156546505472354227302322950545310788698118),(1982,133603750527158),(1984,15772459210),(1985,1139543212648317132),(1988,9187573055923462799541),(1989,63144820787416098778774548763889860667),(1990,1085466478122246234),(1991,1085496717645291693),(1992,16106864721),(1994,1418683915904180253),(1996,127008962429102),(1997,132502896558225),(1998,1085494517279613073),(1999,1139543212648112304),(2001,16644055118),(2002,1116991675178483841),(2003,9150670534185087017089),(2004,9150639005139001679915),(2005,16644055130),(2006,96723215973969597569703984),(2007,75264635336085756714516649),(2008,16912490574),(2009,74960522092585459421347997),(2010,11806758473771510145080),(2011,1135007167763120182),(2012,8855473083357954695207),(2013,13356212883732445225039),(2016,76473745663680668939722921),(2019,75264524556531677361873069),(2020,27808651491857247890653213),(2021,75264044855604722401665196),(2023,15052993573043099418649),(2026,8929264559408224190609),(2027,1585337443686146125),(2029,100617193644201),(2031,1121528813870252205),(2033,97315369525308),(2035,1585337443753254929),(2037,7158178974896976421002),(2038,7084346957653296545808),(2039,1026923531458699403),(2040,136901480038569),(2041,1040455772025577647),(2042,100617462104217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29140f18d770f69 0x26429f82d70042 0x37242f28d5108a6 0x6b4177810b0532) (w 0x6e40d985a307e6 0xa140848e5100a2 0x14fe00c88270206 0x168c2338019079d)) (q (w 0x14fc31081b90366 0x2e12002c285000a 0x27a1e7c9ad1dce 0x178c5318b911e62) (w 0x42400283171ca2 0x6e441381b30206 0x140d689f2800b 0x2b741c18a96800b))) (q (q (w 0x199c463409f9216 0xe0e14c8931120e 0x11bc5e284a10fdd 0x200a29fc4cb0992) (w 0x14a46764557961a 0x389a2adcdbb0a36 0x4b46c280e5167e 0x156c28d8e5b0302)) (q (w 0x3acc0e940e589b2 0x168c6c6859e8abf 0x15961ec856d1b5e 0x12fe29484bf0a09) (w 0x15ee18b8c690c89 0x2d0a2c1c5210a35 0x5fc0eb458b82aa 0x37dc49c458d9382)))) (q (q (q (w 0x164673180370c9e 0x22122cac2d117f9 0x2cec19f41298252 0x15947c1459b8c8a) (w 0x1f9411788d08acb 0x8be46188cd11aa 0x2e422d5c4af12cd 0xfb20dccf4f0372)) (q (w 0x57c2cf43ed994e 0x3b743cd45ad8b46 0x245a2d8c907122e 0x17ac4b745bf8942) (w 0xc1445e45d58bce 0x33aa182ca991012 0x1844b445d78bd6 0x16fc48345d98ffe))) (q (q (w 0x145e28b81ee8b7f 0xcd215ec1fd0579 0x1bdc07e8bc30546 0x154a148c2910e1a) (w 0x32a22a9c54d05ce 0x6a2eec44912f6 0x1fd2010c0210032 0x311c23088970146)) (q (w 0x33e06783248bf7 0x17f646883f91185 0x350215ac1fd0569 0x2ea301c5e717c2) (w 0x3dac2e243ab8756 0x181e2f58b0d1e62 0x5408784471095 0x44401800b1d1a))))) (q (q (q (q (w 0x105c42d40118c0e 0x181e43b8550821f 0xc9a314c5e316f1 0xa643f287f90066) (w 0x18ae23880608067 0x3472319c20d0771 0x2b745118b1b15fe 0x1fbc14a88c68c6b)) (q (w 0x193631487328c97 0x234c4b289730fa5 0x24cc026895c8ca3 0x241c5fc89128ca7) (w 0x26a43f7465b920a 0xa6448c88c7126e 0x20844dc88188cbb 0x644054661903a))) (q (q (w 0x198e14e82a7100e 0x245224bc26b092d 0x47c27e45ab8b56 0x2a1465c437b86f6) (w 0x2b0a332c4171926 0x2e144d68e3b0946 0x19a676488528ccf 0x19be06b80dd1c75)) (q (w 0x118233cc5a918e5 0x19ee51e86bf1816 0x1a066dc83dd173d 0x18a476c82670e65) (w 0x892341cf4f14c6 0x397c7094225896e 0x1aae67d8620896f 0x22ca357c64f17b5)))) (q (q (q (w 0x274235cc8b509a2 0x6e434146bd82e2 0x15ac6028f828d07 0x1b861848cf08daf) (w 0x1b844018fc11ba1 0x178c38e46e594d6 0x339c6ee836a8de3 0x1c566b989fc8e07)) (q (w 0x239a38ec3b71935 0x1e2c2f0472588da 0x1d2600c84528e8b 0x246a3a6ca390aad) (w 0x138c49589471d0e 0x11b422f475989d2 0x27e04f87aa8ecf 0xa1c14481611d21))) (q (q (w 0x24714428989da 0xcc40ec8ae68ed3 0x193c6f04777866a 0x7423bcc2990caa) (w 0x1df6099817d03ee 0x2d3a3c5c467095d 0x15bc2a84795820a 0x1e8609b8ef88f33)) (q (w 0x35323d3c46d08f9 0x2ec23d8c9db1426 0x2bc438e47b3882e 0x34c238ec8bb12c2) (w 0x188a3ddcd9f1d1a 0x13ea409c5311886 0x3f9c3df482596ca 0xcec74047bf81b2)))))) (q (q (q (q (q (w 0x212e051801a9093 0x3b40788e7d10a1 0x219e100801c90b7 0x394c424802d1abd) (w 0x144628881d29093 0x2bc4437c16703a5 0x2acc24d859a90ef 0x14e450d8a6d12de)) (q (w 0xcec4b38aab080e 0x208443b8201067a 0x2bc44b088bb01ae 0x3f8c43744f589ea) (w 0xa6457888bb05b2 0x150a16cc4f511aa 0x2ca27ac0ed01e2 0x3302017c02f086a))) (q (q (w 0x3745f844359c02 0xcdc06b881f0d2e 0xfd428b4539926a 0x9740cf843d0722) (w 0x2a0c4d989a5135a 0x23e442c8b7510da 0x11ec46982a70532 0x70402645178ff6)) (q (w 0x1b6412982791226 0x37a45ba81db03be 0x15ac4af86490d92 0xb4c18c86450aaa) (w 0x207c24d894710b2 0x2594250896d0946 0x234c43f82950ab2 0x26b22cdc5390532)))) (q (q (q (w 0x19ac3868fcf07ee 0x76c0ef82f119aa 0x244c14a8de916ea 0x127424f859b1172) (w 0x21fc4a388f910b2 0x166e29c829911a6 0x19ac08d825304f1 0x77c5cf86f712ae)) (q (w 0xfcc1fa81d903b6 0x25ac23a84791432 0x28b45368de916ea 0x23e442c8517170a) (w 0xa542ac8965128e 0xa6446987fb10fe 0x24d42cd89130a72 0x215c0a5459b8ff6))) (q (q (w 0x1b7c1e982910336 0x268c145829f1462 0x7942ac811d1436 0x21fc4a388f910b2) (w 0x11d429c88d30532 0x3f3a0a5c47b08f2 0x169a148c1a51392 0x6821e9c5790e5e)) (q (w 0xfcc16b8a6d0bde 0xbbc148896d07a6 0x388c5ca81d903be 0xa2c15782b9066a) (w 0x25244a388f910b2 0x2844469887f11f6 0xa644d186df1342 0x11e477f41a18a72))))) (q (q (q (q (w 0x20dc6eb84751c02 0x2ef424d895f098e 0x15e426e8e510c8a 0x1c444a38b95091a) (w 0x161428b896b0342 0xa644d08a111fae 0x166c44e89130a72 0x390a148c7fb126a)) (q (w 0x13449285230382 0x169c35085550ea6 0xb5c24e83f712ae 0x17bc5c289ad1792) (w 0x187c23384df12be 0x23e42988c751b2e 0x2d2447d8949128e 0x26845088fd7145a))) (q (q (w 0x7644b585850532 0x14e4469887f03be 0x128c1cf86d88383 0x119c6e98b8512be) (w 0x93c77b85f1019a 0x216417781c10522 0x68450d875d128e 0x3f5c2c2851712d6)) (q (w 0x244c14c89a11422 0x1fec49a859b113a 0x77c0ed81d912da 0x33629c88d310fe) (w 0x2e144d6849d0f59 0xa7c66a866b1f9e 0x76c0ef80cd0662 0x1b7c4a388f910b2)))) (q (q (q (w 0x26845088fd71346 0x24d446987fb10fe 0x33629c82991226 0x21fc0cd8857038d) (w 0x12741fb86f68383 0x3f5c7e78b85135a 0x2912148c9a11422 0x234c43f81db0382)) (q (w 0x14e414c8a1b1462 0x388c4e480cc8383 0x2164335829f066a 0x251c14889a30dbe) (w 0x3f5c0d081c111f2 0x24d414c89a11422 0x244c2c2851712d6 0x234c3fd859b113a))) (q (q (w 0xa8c54140cd8a72 0x38040a541a183be 0x6840668965095e 0x21fc2cd889d1226) (w 0x14e446987fb0532 0xa9c23d8c08819b 0x2c4342806a8297 0x78c6608a291342)) (q (w 0x21fc035c05d07f6 0x1f4c29c88d30532 0x2c63fd80cd1226 0x3361ba846d08c5) (w 0x5441ca860b19bd 0x2c604c80b08383 0xcdc53689a31c31 0x187a151c1f1080e))))))) (q (q (q (q (q (q (w 0xcc60c58d791756 0x190a1cacf9f1ae5 0x10bc2d1439f8bea 0x234a203cc2707a7) (w 0x155c14242a38546 0xa2c54188d2885f 0x195a23dc62318fa 0x384151448d8936)) (q (w 0x128c4b6881f0646 0xcdc49a8a6d0942 0x912151c91307f6 0x255a28bcfdf0a4a) (w 0x137c4af85170096 0x24d448980b113ea 0x12ba291c337124a 0x249448982a31c02))) (q (q (w 0x148c4f1896a8547 0xcdc49282a312ca 0x25b2151c91307f6 0x31c5ca8d0d1772) (w 0x119c700846d12d6 0xfec19b8925126a 0x2942063c2a31226 0x31c4d642a384be)) (q (w 0x31e48983fb066e 0x12bc4b5846708f5 0x19440f889e90a1e 0xfec03380db11a6) (w 0x31c4b289a30eda 0x244c21a83371226 0x244a033c337124a 0x31e4928e01095e)))) (q (q (q (w 0x10c2aa804d12bd 0x1e6c1f9896d0b46 0xcdc49a8913135a 0x59c10189251c02) (w 0x19c3e980b11d4a 0x1f4c06c80c712ca 0xe54021406780ce 0x2c61f98b9e8087)) (q (w 0x195a063c137139d 0x2dd219bc2a708e2 0xe5619582990c0a 0x75221ac135139d) (w 0xa1c12f82d10b16 0x6452881350bfe 0x36046b2447b815a 0x3c11982870572))) (q (q (w 0x235421a8a51026a 0x39aa291c01908f6 0x148c12582af16b6 0x4d4460847b11aa) (w 0x11ee00c843514a2 0x232c1198d8b12fd 0x644348fdb14a2 0x21a421a813518be)) (q (w 0xadc1cd44358032 0x10d468781d104be 0x4d4465847b0fca 0xe6e00c886914a2) (w 0x7446da816101fd 0x10d609a80191a1e 0x362c6b281b714fd 0x35d411a843502be))))) (q (q (q (q (w 0x294409a80191196 0x8d600c88690736 0x4d44e0800f18bd 0xe6e00c8869046a) (w 0x4d41cd817d0511 0x21a411a84df1402 0x64434897f0032 0xe6e5b189c08513)) (q (w 0xa24528858b01fd 0x21a409a81d512fe 0x8d41cd80070032 0x6443481350512) (w 0x8d6060880a81ff 0x1692144c46f1a99 0x1c146cc439b9c0e 0x11ee17b8f8a886b))) (q (q (w 0xbaa291c3191651 0x19cc2cb453985ce 0x382a2acc2270d92 0x32b2206c40d0b3a) (w 0x37ba206c40d1d06 0x124a2c5c467196a 0x127c530459b93ee 0xfd4261459d893a)) (q (w 0x123c3fc44c3893e 0x17d632a86590ffa 0x36aa305c64f0ffe 0x369a328c351069a) (w 0x1a16100830f19ca 0x1a14187826505d1 0x357a0fcc1f90a32 0x7e419f87a31b86)))) (q (q (q (w 0x35fa0fcc30f14ca 0x7e60fc868582fa 0x1312350c6591135 0x1b1c50885f508de) (w 0x131600c86a104f6 0x1a8426280a30c15 0x267c62d809f0032 0x40c535821d01ba)) (q (w 0x137c39b801b00ce 0xb1c30b849b0b96 0xcfc14581091ac6 0x6c4599830f0356) (w 0x646bf818513f2 0x178c71a44c583f2 0xc3c00c89f90356 0x6ae26280db16d2))) (q (q (w 0x3ca469f854b0dc9 0x642f18da31b4e 0x123c0d5830f14ca 0x1b9615f826e898b) (w 0x5740af82430c49 0xc3c06b85191ba2 0x372c06e8e928487 0x29ac121810504be)) (q (w 0x2c8a121c48f0dba 0x5740af844f175a 0x90c2f885191ba2 0x90e0d581f901ae) (w 0x1fe2312c6591265 0x186a36ec7b515d2 0x1cbe44d893313ba 0x1b7439786591359)))))) (q (q (q (q (q (w 0x6c0338e0f133e 0x64c2b8805501a2 0x29ac680800f0106 0x5740af81d90416) (w 0x155428c82eb1ba2 0x90c59b8b33191a 0xc3c00c848f098a 0x29aa02ac1ab03f2)) (q (w 0x28c44d40d18472 0x37464241938ff2 0x82e02a8aab1bea 0x1546fa85f51359) (w 0x90c1fd87ea8487 0x2232121c0dd0f6a 0x1ef44d6801907f6 0x37d412180a31526))) (q (q (w 0x6406e801b00aa 0x9f4612814e8487 0x1c6c38b86c9142e 0x53e08d837508c6) (w 0x139a36ec29d1229 0x131c30884e78936 0x28443c78fa3122a 0x1b7413e86c70d7e)) (q (w 0x37d4028811b029e 0x7e400c801b00aa 0x243236ec0dd0486 0x1b7454f87cd1982) (w 0x1b7602a8df501ba 0x90c06e814f0fd5 0x37d402886dd0fea 0x7e400c801b00aa)))) (q (q (q (w 0xdd41fd8ba2829f 0x225c06e87bd111a 0x37d4121814f1526 0x53e00c80550036) (w 0x1102121c0191119 0x11744fb808d0b9e 0x2361bb836f013a 0x264c6b8815b1cd9)) (q (w 0x1184046806701a2 0x22446d284a31642 0xfbc1b6836f06ee 0x1cd45408a3d1e1a) (w 0x2a4c1fd84cb0e62 0xc3c53280d7100e 0x224c414814f0356 0x15444f801b1bd6))) (q (q (w 0x64432805d0fc2 0x643de824303f2 0x19c4174408d81ba 0x90e5e5855683f3) (w 0x195408784e7132d 0x2cda087c821102a 0xe642e5867b05f6 0xbee7aa8937053a)) (q (w 0x128c30d83fb1f45 0x43c32a87d5126e 0x35c08782fb01ae 0x1f647aa87ee821f) (w 0x6c06b810f0bea 0x37d406e808d0032 0x346068806700aa 0xcfc145815703f1))))) (q (q (q (q (w 0x34428c820d0a52 0x640d5830f0036 0x1546fa814f011a 0x17d463f863281a3) (w 0x299412182e8821f 0x34405185f5021e 0x6ac187801b1bea 0x2340a7801900aa)) (q (w 0x277c3db84c680ab 0x23650884c713ba 0x15606d80550415 0x3ea424786591ccd) (w 0x19643bc40d180a2 0x3443278c30821f 0x1a3a068c1bf0532 0x8840b9414f8d7e))) (q (q (w 0x9ec08981190452 0x193c431417384fa 0xa6402a8e628357 0x256a105c0d103f3) (w 0x193c48042438c9e 0x253a17dc299091e 0x94434d43998c9e 0x9fc0a8838d0ea6)) (q (w 0x256c08d8d9d09a2 0x19c26f81731ef2 0x5ac07681bf0032 0xe642ff8585021e) (w 0x54614c820b091e 0x6ac26f85b91821 0x6472f8acf1ef2 0x5ae14c8d2b1bca)))) (q (q (q (w 0x6aa0b9c64f0fad 0x193c03443098612 0x1a614c80191526 0xa6406880551bc9) (w 0x335c5b481aa871b 0xe8c77943ef8532 0x187c225848306be 0xfbc19c85311956)) (q (w 0xa6424782eb16d2 0x36c068816707df 0x110614c820b071a 0xc2614c830b0611) (w 0x542185c60b0531 0x1c6c38b86c9136a 0x24e467a80671926 0x81c0b581ab0ee6))) (q (q (w 0xbec068833d041a 0x6fc034830b0146 0xe3424780db178a 0x110432782990416) (w 0x346425827e80d3 0xa6400c80690035 0x27444c08d9c80d3 0x6432788a082a3)) (q (w 0x2d940a8416b8532 0xe3606d830a8417 0x5ac14c84418146 0x1acc50c827f0036) (w 0x90c0b589d10236 0x6ac15f8265159e 0x76410e80191bca 0x117614c8207041a)))))))) (q (q (q (q (q (q (q (w 0xa6400c84411525 0x117424780190036 0x2b52220c29900d2 0xb8c17c80bf017a) (w 0x7243588a23083e 0x87408981191e3e 0x22ec42e894b11fa 0x35c4108299091e)) (q (w 0x2a4c361824f021e 0x87414c8019091e 0x76402a865500d2 0x11742478fa50422) (w 0xa64106820700d2 0x13c455740bd8882 0x44e05e8e62817f 0xbac680800f1e59))) (q (q (w 0x6bc14c80190c6e 0x3c1168246801f 0xa6400c8aab035e 0x3e08980bd037e) (w 0x2f61af857707a5 0x2a7c089c375006d 0x118c267836d0a0e 0x15543ae87190a86)) (q (w 0x9ec2d086c50d8e 0x37d4051816102ae 0x2a4c06d830b059e 0xa6400c801b0516) (w 0x97c10e8069091e 0x43c0078299067e 0x1b24425827a8233 0x34bc26785430ec2)))) (q (q (q (w 0x15540fc8983010e 0x43c145821d1b46 0xb1c18580190d42 0x91a0b0c2991556) (w 0x6408c816100aa 0xa6419f825f00d2 0x1747d84119801e 0xa6406e817302c3)) (q (w 0x2e3c20742f98232 0x46c1218fdf0d02 0x37417c8ad10222 0x37940b582c50356) (w 0xcfc145825f1cc6 0x3c10e80690532 0x195445d400f8232 0xbe632788bc8233))) (q (q (w 0x34bc3b986f31d19 0x312412380870bc6 0x2aac731830f063a 0x21e13082990032) (w 0x155431c80cb1385 0xa64187801918a2 0x2a7c08d80d08197 0x1b443ae8a190196)) (q (w 0x36c16e830b0da6 0x91c7d28a930232 0x64187831d091e 0xa6413082ef043a) (w 0x9fc425838c8197 0x6aa068c2990032 0x379414c8e5f104e 0xb7453c80d0871b))))) (q (q (q (q (w 0x5ac177821d05f2 0x83406d83ee81a3 0x46c06882e50612 0x37940b5838d0486) (w 0x98408780870196 0x3e0348299001e 0xa646f2820d1bcd 0x1acc51d8ab48197)) (q (w 0x6c0b0811b039a 0x1a400c85c90822 0x13cc3b9816b001e 0xc2c14c80dd02e6) (w 0x89c0b08aea81a3 0x3740b980d100ce 0x46c177810f0532 0x32c18482f902d6))) (q (q (w 0xe32068c29901b6 0x344121852507fa 0x1a7426f40d19bca 0xb9600c85251ef2) (w 0x1dec1c6c2e905f1 0x1344007861f0b96 0x90c087869d00ce 0xcfc0ec81bf05ca)) (q (w 0xa640688de5057e 0x2521f7c06902d6 0x1b942e38443010a 0x54403385e7182a) (w 0x1dcc12183ef0a1e 0xcfc0ec80db05ca 0x1a40df82bf01ae 0x5ac6f2810f001e)))) (q (q (q (w 0x170a042c0d10532 0x3bc7bd4095801e 0x16602c80570136 0x1b240e6827d04f2) (w 0x36740f087511496 0xc2c04a806702a2 0xbec06d828b0c2e 0x81c06e833f02e6)) (q (w 0x90c0d5811b0332 0x143c29285310ee6 0xe646f2810f00d2 0x214068829902d6) (w 0x43c2c88546812b 0x9e40f0805887df 0x1b244e881cd04fa 0xc2c1f787611496))) (q (q (w 0x5cc17d80db0516 0x37408d84d1067e 0x6ac1218199040e 0x16a426f8cb31ef2) (w 0x43c03481bf0032 0xa646f2816b0732 0x212a02cc08501a2 0x7860b582990032)) (q (w 0x1b1451881610399 0xa2c18581e104fa 0x37419f817301b6 0x46c06581ab040e) (w 0x34414c816b00d2 0x281423140cb810a 0x142c5c7836d06d6 0x1b2451d827d0222)))))) (q (q (q (q (q (w 0xc2c3b0875b0146 0x6c06d83ef0516 0x16942678681067e 0x3de454884b71ca6) (w 0x16403380cb0486 0x379403481bf0032 0x214068829902d6 0x193c4114059812a)) (q (w 0x2562e48066810b 0x3e941b5831b073d 0xa6424785790aee 0x3ecc6ca40cb9472) (w 0x123c00c81090206 0x58632a88fe81a3 0x1eca0f0c5d500cd 0xc2c6fa80a3053a))) (q (q (w 0xa6400c801b1526 0xe7e18d8fa484f3 0xe7a1f7c0db0531 0x3d1a1cfc299063a) (w 0x28c6fa82790cca 0x64549830b0036 0x15414c42798532 0x107e2d48d62881f)) (q (w 0x834220c161080d 0x6a22ec299091e 0x73435b87071a86 0xfcc16b81ff00ba) (w 0x64549811b02c2 0x2d8400d44e78532 0x2a4c3598b490a0f 0x146628782990032)))) (q (q (q (w 0x164602e80dd03fd 0x139c2d38519039a 0x834083800f088e 0x314454f811b0ee6) (w 0x1a401b80191526 0x139e14c8059091e 0x46c113859115d5 0x146614c80191526)) (q (w 0x2a7c28c84e700cd 0xc3c08c82ef18a2 0x123c01b810f08ba 0x3eaa22ec29900b2) (w 0x164414c44e7876e 0x164627384ee8a33 0x43c01b80690a32 0x2a4c08d845d0aaa))) (q (q (w 0xa6400c8059091e 0x139c1f685448b73 0xdc034851907db 0xfcc22e8555021e) (w 0x123c2dc8a9f0772 0x117614c820d00b2 0xdc03483f307d9 0x16414c848f021e)) (q (w 0x2a7c08d859087db 0x2a4c087803700d2 0x16414c848f0032 0x150c2678c5a89cf) (w 0x7640e486b1163e 0x1a40df85270b4a 0xa6422e8019021e 0xfc22c8c4e707da))))) (q (q (q (q (w 0x1d7c08887071afa 0x3eac1db854509de 0xdc03485a909be 0xa6402c848f021e) (w 0x81c05e44e789ce 0x111c356836b1f4a 0xa64247839f02c2 0x2f45a380ca888f)) (q (w 0x292c0e481d90b46 0x111c26785430ec2 0x16447b784e700ce 0x43c007806907da) (w 0x123c22e839f02c2 0x3eaa05ec0590532 0x8440ff810f0352 0x1adc3838299091e))) (q (q (w 0x146403481d90392 0x16414c848f006e 0x19047128fa48197 0xa64247839f0e6e) (w 0xfbc55c41a98b52 0x19c6078fa51b2a 0x2f42aa80cb0352 0x6422e839f0a32)) (q (w 0xdc14c8059091e 0x2f632c88b680b3 0x1cea065c6591039 0x16455541a98cb2) (w 0xfb606e82988393 0x1dec14585cb0415 0x150c1a285870a02 0x1ac42728b1f0a8e)))) (q (q (q (w 0x17fc4e884d102a2 0x82e32c895482a3 0x1892223c6591221 0x35c14c445d8182) (w 0xba405e845d0196 0x6a273c059001e 0xdb406d830b02c6 0x1c640e381110a1a)) (q (w 0xb8c36986d51462 0x89c0a8820b09ce 0x7640348019017a 0x1640d784df00ce) (w 0x6be14c800f05d2 0x1b04511845d05c5 0x139e05182271d7a 0x280c7a784451a35))) (q (q (w 0x32c27380670bc6 0x139e00d829901ae 0xb1c185840f017a 0x640d7833f0516) (w 0x16400780690532 0x13be4c888ee835f 0x6435081af021d 0x1a820d7c0590532)) (q (w 0x146614c80590032 0x19c0a88f991279 0x22c43e58a7d03ce 0x642758941128a) (w 0x1640078069037e 0x146414c81af061e 0x178c7d7873283cf 0x15c694454594fa))))))) (q (q (q (q (q (q (w 0x774147801f0136 0x349413f81cd0b66 0x187c08885cb038e 0x89c034852d0a0a) (w 0x15e14c82c50286 0x150c0ee828f0261 0x13440a885010a8e 0x23d43e880570416)) (q (w 0x16403488551286 0x19640a1810f0bfe 0x26e1f7830a80af 0x1d7450c8abd00ae) (w 0xb7436986d11462 0x137c05e81a9044e 0x1a40f3854500ce 0xbbc3138059001e))) (q (q (w 0x6bc187831b063a 0x7241f685190532 0xdaa007c0591cc6 0x123c60a86f518e6) (w 0x16615f81a880af 0x142a034ca0300cd 0x90c54881e916aa 0x123c0b581110236)) (q (w 0x89c1c641318532 0x123c0b58a1904fe 0xa6413685e700ce 0x6be327893882a3) (w 0x1acc0e5805d006d 0x193c481415182a2 0x137466e833e838f 0x1794103856f1a56)))) (q (q (q (w 0x14c402b836b0356 0x6fc29785250c2e 0x13c424781c7001e 0x81c5ef40578532) (w 0xafc0d541c98532 0x188c0e5c299058a 0x123c00780570392 0x4c40a840578532)) (q (w 0x28c0b981ab017e 0xc2c0ec8211041a 0x185463881c9075a 0x6c02b86190896) (w 0x71c0b5800f0032 0x15e2788299091e 0xd941af81bf14e9 0x6fc732413180ae))) (q (q (w 0xba400780570ada 0x179c09881e909ba 0xa6424781cb04da 0xa6424781ab017e) (w 0xf5455b833e8263 0x81c0e48fc70c2e 0x2e620a8c3650532 0x15b40a881310a62)) (q (w 0x123c0e3800f00ae 0x72c30f40578532 0x4c614c848f00ae 0xc24372844d14e9) (w 0x9fc10e822705f2 0x6fc649871b0d92 0x72c56782430236 0x6ac297816b00ae))))) (q (q (q (q (w 0x119c14c848f0a62 0x8745f941518262 0x110c27c85c50ea2 0x646a08a75099e) (w 0x90c08d800f037e 0x5ac02b81cb159e 0x14bc2878299091e 0x5440d741cd8262)) (q (w 0xa6424781cd00ce 0x54614c80190036 0x4c4297836514e9 0x28c18541af837e) (w 0x5440d78c710036 0x123c0e3816b0032 0x188409884ed0532 0x15c14c848f0396))) (q (q (w 0x3c02f833e8263 0x17e14c8131040e 0x6c383871f1f61 0x17c26784f90e9e) (w 0xcfc0d68551075e 0xfcc0e4850f0032 0x36e4121811b0b46 0x3c098856f040e)) (q (w 0x17e14c848f02d6 0x1d443648c9d0035 0xa6400c84cf09f2 0x6be20b8ab482a3) (w 0x1b144da8b61006d 0x646a080671a4a 0x5445de82f900ae 0x90c08d82c70616)))) (q (q (q (w 0x81c6dc81c90a1e 0x4c4007816b0ade 0x17c1458299091e 0x15e14c80190036) (w 0x16202fc0d71759 0x147a02cc299058a 0x34743c087111972 0x19c24d8625082e)) (q (w 0x15cc2e585e30c8a 0x3c350831d10ea 0x15405e80190036 0x4c602b82991cc6) (w 0x19c24d8e0f0cc9 0x383c649415198ae 0x19c0a886350e26 0x3040af80a318ae))) (q (q (w 0x36c06582150616 0x1a840df80d701ba 0x15405e80190036 0x4c402c82991cc6) (w 0x3e5458d415180ae 0x6400d86a1082e 0xc7c06580c105de 0x4c402c8151067e)) (q (w 0xa647318055017a 0x17120e4c0570c4a 0xb7c10e80db1852 0x46c27c87510ce6) (w 0x82c267850f0752 0x34fc2f1864d18ae 0x41c0e480671e52 0xc6c06581a90182)))))) (q (q (q (q (q (w 0x54419f82ef063e 0x6400786a10c4a 0xa647318055017a 0x15e02b813100b2) (w 0xfbc02a82790231 0x19c322849b1f56 0x10c1038fa5181e 0x3b441cf856b14ca)) (q (w 0x379414c800f1556 0x29ac732405980ae 0x374c103820d017e 0xa640df8a650086) (w 0x15c6f28aab0ad6 0xc3c3d74131801e 0x3c0df82990262 0x4c602b8de51556))) (q (q (w 0x54602b86551041 0x126c7d580c10ec5 0x19cc177840f0232 0x13e43a787110ea2) (w 0x15ac7188b990a1e 0x2a4c08d8aab001e 0x2a7c09884cf0032 0x379418f815100b2)) (q (w 0x15420a8c29900ae 0xdc683805d0a3a 0x2c142f482d703fe 0x13e43a88a4b02a2) (w 0x6f45cc8f9f0a1e 0x15ac0b08e31041a 0x46c555800f1bca 0x6402b8a93153e)))) (q (q (q (w 0x137427584cf0532 0x3e9a01bc0590262 0x137401b8043181e 0x15ac02c813109d6) (w 0x3c02b8aab1bca 0x804220400f8532 0xa6400780511556 0x4643d98066806f)) (q (w 0x1546fa85c50146 0xa6400c8a930036 0xdac2228fab0616 0x8041458e5302c2) (w 0x29dc1358f170aee 0xa642bc8fa5005a 0xdc555800f00a2 0xb402f8298805b))) (q (q (w 0x3e9453b826b0c86 0x14414c80370af2 0x29dc6e28aab001e 0xa6400780511556) (w 0xde11681a8805b 0x3c02881f303a5 0xa2c27340578532 0x14406d830b1c06)) (q (w 0xb424786a1001e 0x368c12382990032 0x42402b816705ce 0x6400780511d3e) (w 0xa64016848f017a 0x3c0288e9f006e 0x7e414c802d091e 0xde14c802d091e))))) (q (q (q (q (w 0xa64016833d1f95 0x15e532800f00a2 0x3c0288e9f0351 0x16614c802d091e) (w 0xb432180db1639 0xb402c85f10532 0x7cc290402d80ae 0x3c0288037005a)) (q (w 0x382430f402d8532 0xd9c41d8d5f1556 0x3c028831b063a 0xb414c83390c76) (w 0x187c7568d22806f 0x2f47e480ca80af 0xc7c17783af0c4a 0x59c016849b061e))) (q (q (w 0x357a02cc299091e 0xc6c18e8f8100ae 0x14431e89bd0c76 0xb414c8339001e) (w 0x365a02cc059006e 0xc747d28aab1c12 0x14414c802d0636 0x16602c805f801e)) (q (w 0x15c0ad85a11555 0x7442a784eb1d1a 0x26f431d831b063a 0xce400780510c7a) (w 0x16401b802d0532 0x383c62b8cbe806f 0x754704884b0256 0x26c06d801b0c4a)))) (q (q (q (w 0x14400c86a10e32 0x15e14c848f001e 0x19c0b38f290dd1 0x15c36a8b1b05c2) (w 0x1a8405e80cb08ba 0x357c02f848f1f96 0xbbc00c80371472 0xc3c18d831f063a)) (q (w 0x3c0288299005a 0xde14c802d0676 0x15e14c833b0059 0x5b403e825915a9) (w 0x16cc272802702ea 0x150c27a819d0b6e 0x1d7455e8e3309fa 0x29ec36986d1136a))) (q (q (w 0x50c1778b1b1606 0x134411381110aaa 0x7540958a9f021e 0xdc5558e070b42) (w 0xe7c007805100ae 0x182416c4059805a 0x26d43ae8e330a86 0xdc14c802d061e)) (q (w 0x19ac3a2405f89a2 0x10cc274860104b2 0x16dc2d980ed02da 0x17c369877f05ba) (w 0x134401682ef0c4e 0x16dc2488faa80bf 0x15643b087830a82 0x89c268805900be))))))))) (q (q (q (q (q (q (q (q (w 0x15540a1810f05de 0x7540958a9f0222 0xdc5558e070b42 0xe7c007805100ae) (w 0x270c0334059805a 0x754708863900b2 0x2aac1cf8e070b42 0x3c028831d00ae)) (q (w 0x6418d830f006e 0x111a02bc299005a 0x197c0ba85470776 0x3ac1478f3b0f0a) (w 0x106c0518a7b1d7a 0xd1c04d801b06f6 0x1d7450c8abd0b6e 0x2c6c36986d1136a))) (q (q (w 0x17fc17786270032 0x377c10584d1044e 0x43c007805109be 0x6a4083854500ce) (w 0x15c2478087063a 0xa6401b802d0636 0x15c24780cb08ba 0xde14c802d063e)) (q (w 0x64549848f0d41 0x2f201bc0370532 0xb41878037091e 0xc3c01b81190532) (w 0x19a016c299005a 0x170c03340379c4e 0x1660168de480af 0x14402fc2011cc5)))) (q (q (q (w 0x1f60168299001e 0x74a043c02d1cc5 0x26e007805100fa 0x6aa05ec6ab00cd) (w 0xcfc3108cab04da 0x80402c802d0396 0xa640078051010e 0xb437c83088197)) (q (w 0x14414c82010136 0x32a08cc059001e 0xba065c09b035a 0x150c2db84570796) (w 0x2b744bc84f70a8e 0x1b044da875d0d22 0x28c13d86c50d8e 0xc2c1cc82fb02ce))) (q (q (w 0x5cc06b808507de 0x143c0cc828b01ba 0x5f417c82270b42 0x36e412184d102d6) (w 0x80474f82bf05ce 0x29dc0e58181021e 0x14401682990196 0x164043809b001e)) (q (w 0x2f414c80190036 0x640be85a10c2e 0xb40e581810ee6 0x29dc15f82e71b72) (w 0x80404d80cb1d3e 0x21c14c800f00a2 0x38b453b402f80b2 0x14414c81ad0362))))) (q (q (q (q (w 0xbc04d8059001e 0x14c464881aa810b 0x2140e583ad067e 0x2ac40e384830886) (w 0x164017802d0532 0x1f401683ef1cc6 0x90c089846280fb 0xfbc18581390146)) (q (w 0xb7436a87190036 0xbbc08c82f9044e 0x2140e5816b067e 0x16401682990032) (w 0xbc233809b02ce 0x17c043807d00ce 0xb414c800f00a2 0x1b24016c649001f))) (q (q (w 0x25845698936805f 0x3e243dd4059801e 0x2ddc429405f9fbe 0xd942cc8e0a80fb) (w 0x35d42de84290f42 0x36d409b8f0f1a16 0x74a042c4d90012 0x6344df8e0b0b32)) (q (w 0x5e4080836106ca 0x393407282650476 0x5bc015812b09b2 0x21e0c0855e8057) (w 0x22c5de85291cd9 0x5541dc409b89b2 0x1bc404c82ca817b 0x1334320857d0d4a)))) (q (q (q (w 0x13ac1a88e8d097a 0x7d422a40cb898a 0x279c451410f83f6 0x36e42b784de8227) (w 0x3c4e34119995e 0x84018801a8263 0x12942b08bda82a3 0x7dc73f4161801e)) (q (w 0x241405187ea82d7 0x1364301416f8132 0x2cd42df816882e7 0x5d62d4824a82d3) (w 0x19a0d4c23900cd 0x17ac03341ab8bce 0x71e2e08066837b 0x19a0e4c5c500cd))) (q (q (w 0x16a42fc41cb89b2 0x7762d484de839b 0xcd20f3c5bb00cd 0x3c19741f3801e) (w 0x7fe2d4824883f3 0x131a105c00f0995 0x178c0334211801e 0x8e62f48066842b)) (q (w 0x184a11dc00f0c21 0x3c3074243801e 0x9262128066848f 0x164a125c5a9084d) (w 0x3c2c74259801e 0x9e6007862e84db 0x1322147c00f0c61 0x8fc0334299801e)))))) (q (q (q (q (q (w 0xb1e2f28066847f 0x19a120c24100cd 0x16a426e42d794b6 0xbe62d489a685bf) (w 0x2d7a17dc00f15b1 0x3c5c243098b52 0xc3e0078be88617 0x19a18dc00f17d5)) (q (w 0x3c5d7432f9806 0xcee00789a2866b 0x28b21b2c00f1365 0x3c3d54367801e) (w 0xe3600789a086f7 0x20da1ccc00f1435 0x2c94033439f801e 0xf2e0078be48777))) (q (q (w 0x2a821eac56700cd 0x5e403343ed8b52 0xfbe427806682f3 0x19a0c3c00f030d) (w 0x3c669440f99c6 0x10966a080668837 0x28da213c00f1359 0x16a46204429801e)) (q (w 0x110600784868867 0x323a223c00f136d 0x2f1c033444b801e 0x117626d8066889b) (w 0x17da231c00f14d9 0x276403344878b52 0x129662680668923 0x19a25ecda300cd)))) (q (q (q (w 0x16a473c44c58eea 0x132662b8066898f 0x217a265cd0b00cd 0x3c36744cd8b52) (w 0x136e7a7806689b3 0x19a26eca6300cd 0x3c34b44df9e52 0x13a60078cc889cf)) (q (w 0x2aea27ac00f0c19 0x3c6a444f9801e 0x7b600781ec8a03 0x261a285c00f132d) (w 0x39640334519801e 0x2062d480808a3b 0x3d3228fc57f00cd 0x39b40334543801e))) (q (q (w 0x151e2d48bfe8a8b 0x1cda2a8c00f19c1 0x3c57a45598b52 0x159e2d48f228ac3) (w 0x19a29ac53500cd 0x3c4d2456f9b5a 0x15fe0078a288afb 0x287a2c3c00f1ea9)) (q (w 0x3c6c7458f801e 0x164e0078fac8b23 0x19a2dcc00f1f69 0x30cc033405b80b6) (w 0x16f67be80668b77 0x1256033800f0929 0x3f5a2e0cfc100cd 0x3c2f645c3801e))))) (q (q (q (q (w 0x171e0078c2e8b8b 0x2e22e4c00f1505 0x34f403340b9801e 0x178e6fe80668bab) (w 0x19a2f2cd2f00cd 0x2a3403345e79e62 0x17ae2d48fd48bd3 0x512045c08b00cd)) (q (w 0x16a40c44145801e 0x3c4074189801e 0x17d60078a6e8bdb 0x1ca2fbcd7500cd) (w 0x3c2a44073801e 0xa600780288a93 0x1322fccbb500cd 0x3244033404d801e))) (q (q (w 0x6ee2d481ba8c03 0xaaa025c00f0095 0x3c29f42ab801e 0x182673080668a7f) (w 0x4fa186c5a90619 0x1b4033413f8b52 0xc6018806680db 0x242a1e7c00f079d)) (q (w 0x306c033460b801e 0x6e60dc80668c1b 0x19a307c00f0ccd 0x175c03345138a26) (w 0x180e30180668baf 0x24a072c0e500cd 0x3c3294093801e 0x3c2d4865a8c23)))) (q (q (q (w 0x186e31480668c27 0x1efa008c01100cd 0x8940334625801e 0x68600781a0844b) (w 0x19a314c6f100cd 0x1c0c033462f8dc2 0x52e007814a8c63 0x1aa319c00f1e29)) (q (w 0x3c04f406b801e 0x16a43ac409f8b52 0xa4600782908c6b 0x19a31dc5a90ed1) (w 0x3c3bb463d8d06 0x19360078cc08c93 0x11ea21ac00f0869 0x3c382447b801e))) (q (q (w 0x130e00784c28c9f 0x19a007c00f0119 0x1a54033405f80be 0x49e0938066811b) (w 0x19a042c08500cd 0x26c033402b8056 0x32e06580668137 0x19a08cc5a90231)) (q (w 0x5cc033415182a2 0x5a62d4816880cf 0xa0a0b9c9ef0f81 0x424082826b017e) (w 0x3a3427685048507 0x6040eb45059006 0x129a329c1350b53 0x60405f46558b46))))))) (q (q (q (q (q (q (w 0x8cc17386548cb3 0x129a119c1350502 0x1c409a82331d4a 0x240ac803b00de) (w 0x26414080830176 0xec04183aa8077 0xaec77b862302ea 0x1be17a8f208077)) (q (w 0x109a038ca110719 0x2ee06e8083933e 0x118a0accda10615 0x119c21341759b42) (w 0xa062e48d648467 0x3dd21d5c2951e41 0x2e9433644a7852e 0x1ee232ac7e511aa))) (q (q (w 0x634055465b9442 0x18cc46140ab800e 0x199e1fc81308ccb 0x101a336c1dd1add) (w 0x13440385550642 0x1c4444880350182 0xbf46cf81cf071a 0x222c0ee8d6f111a)) (q (w 0x59c1d98007112a 0x3b02003c18d1132 0x15dc70e4035846e 0xc8608686450c86) (w 0x32522bbc46d126d 0x128c23682ab14aa 0x53e0a780b28ce3 0x127433dc4031e5d)))) (q (q (q (w 0x373c6f484270836 0xc2a341c02d130a 0x89c09f46918936 0x364c185413f910e) (w 0x205c40686828d2b 0x27743ec8801100e 0x12bc45446838946 0x12bc4464697916e)) (q (w 0x172c1b2469b9136 0x1a8606085c48d3b 0x1222355c4670615 0x128c448448986be) (w 0xd9a356c6ab100e 0x1ace64986b19476 0x19ec37b8c350665 0x2b6c2e444038806))) (q (q (w 0xe5430286f705e6 0x7521cac5cf0ba2 0x2282302c12b03f6 0x172233dc8851e0e) (w 0x128423146b78516 0x1b0e6c984628d83 0x19cc14b82d905b9 0x352c01684d91e42)) (q (w 0xfcc57e86c308c6 0xbbc18e8cf9035a 0x854322867708fe 0xccc0f685688d87) (w 0x208446a87d5007a 0x11b447e894b10ba 0xcce19d830b0dbe 0x15a61b58c0d078a))))) (q (q (q (q (w 0xd2c2de805b1a25 0x149c2b4400d801a 0x82410381f718b6 0x34203801b03b2) (w 0x1e3424d81990472 0x6f425f88030d86 0x25410a821d09e2 0xf5c1fd8172801b)) (q (w 0x143c23684b50f2e 0xcec36f41738b3e 0x12d61f984628473 0xe6225fc46d0615) (w 0x149e5b084f1936a 0x19222b4ca350b25 0x6d431187c10516 0xfec2d382091b16))) (q (q (w 0x40c084846307e6 0xb44c2852f0216 0x14402e8500836b 0x2d42280c1d903ee) (w 0xc8c243440b8816 0x42418b841e8b27 0xd9c11382c28c93 0x2eec47788a709a2)) (q (w 0xb0e2bc8585025e 0x40c6dc81f71dad 0x123c2bc81b48d87 0x3a3c01441b5809e) (w 0xb0c0ff83b709a2 0x5c4718bbb11de 0x19042e581b5181a 0x42c08482711fbe)))) (q (q (q (w 0x126c1918579097a 0x118a00bc04f0cee 0xb0e1f981b58936 0x126c3558677002e) (w 0x164e2c980178cee 0xcec39882ab0035 0xc8c2bc86450936 0x143c28342ab84e2)) (q (w 0x102e138840b122a 0x7b414686bd0db1 0x17d43ea84f903c6 0x26145258b490816) (w 0x256461d802d06ce 0x217447f88d512c2 0x360c02882ab1296 0x66408582710c4e))) (q (q (w 0x164c11280170192 0x2cb2155c3230af2 0xd3c006440b896a 0x164c320827106a2) (w 0x30ea006c5790646 0x42c155800d0816 0x164c322849b044a 0x1f02006c5790646)) (q (w 0x2452112cedb0cca 0x14411287d50b22 0x76410481f7075e 0x42c00680430536) (w 0xc8c322849b002e 0x12ea006c0d10af2 0x2eb41e9401786b6 0x1914320844f002e)))))) (q (q (q (q (q (w 0x3418e82070af2 0x1c947a28820802f 0x1bc45440d188c6 0x2c4a037c8c31022) (w 0x22d406085ed05ea 0x896498881b119e 0x1e1c3ab83d11e75 0xa34149869f0cd6)) (q (w 0x3c8417784068557 0x22bc41682ab1be6 0x6643138585114e 0xd9c55e8b490af2) (w 0x46c0ef804486a3 0x77e0be81d2808b 0x14408d84d30089 0x16142e48df303be))) (q (q (w 0x1161b38b490332 0x114155827309a5 0x172c2d980ef0442 0x16141a883170c82) (w 0x2d242bc81990c4e 0x3e0a022c367157a 0x14043e740ef8446 0x23cc2bc840706fa)) (q (w 0xc5c32085ef121e 0x15e402284d10d72 0x11616f80ef0bfe 0x230c46789d31cf9) (w 0x228c467831709a2 0xb7c0778045118e 0x11600b83990eba 0x4a41778f211145)))) (q (q (q (w 0x77e2bc84870c92 0x24bc1cf8a950035 0xc5c322849b121a 0x3bc02288b312a6) (w 0x5c2bc827103be 0xbd42a1404585be 0x77e79f8819119a 0x24ac57e8d370555)) (q (w 0xa5c06080ed02ce 0xbd42f68b1b05ba 0xb7c0cc86270b0a 0xb43398985044e) (w 0x77c1b38abd1692 0x3b60068017008a 0x2bf432085cb027d 0x5142a1816705de))) (q (q (w 0x9c407688c70182 0x11416f80170af2 0x4fe268881a81db 0x19042e580ef0715) (w 0x4fc15540ef8af2 0x6b47908afd052e 0x202c40b80ef05de 0x2af40ef80ed1002)) (q (w 0x11411383671692 0x664313858505be 0x36e2022c017001a 0x3c8479c840903b2) (w 0x172c61186c281db 0x3be2bc8641090e 0x16cc2e581b50c7d 0xfcc1b38abd099e))))) (q (q (q (q (w 0x77e11a88c6827f 0x20142e58247052e 0x4fc57e82d9036a 0xb742d083f30a1e) (w 0x6cc0d68cf91636 0x89c07782ef104e 0x342bc827105a6 0x26240168673008a)) (q (w 0x3be00b8367157a 0x77438a8bad0c89 0x42c3618525104e 0x126c14c413f8af2) (w 0x284412385cb0c7e 0x388c37186e71312 0x143c45d81291146 0x30449b41ad8b42))) (q (q (w 0x91c4c58e228447 0xf5c48a88c3046b 0xfcc07781ac848f 0x192417781b319f2) (w 0x9c4022813f090e 0x11600b800d0af2 0x2082077c2970469 0x168a09fc0ef0446)) (q (w 0x6e40d6c49b096a 0x3d1407642238af2 0x9c42318d4b01de 0x16842878017001a) (w 0x15e409e85a307e6 0x15e467c84bc81db 0x11407681b90586 0xe0c0b9871c81db)))) (q (q (q (w 0x143c02882d3048e 0x5c0fb82090b3e 0xf6c00d8f8f0936 0x113c25d8045097a) (w 0x3b40d986450c82 0x4f6138800d0af2 0x143c09e813f03bd 0x11425e80170b3e)) (q (w 0x190422784bb07b6 0x3b40d98645001a 0x76479c40ed8af2 0x6cc38080ee827b) (w 0x15e423f86451176 0x3bc6f98700827f 0x3be13888bb0252 0x113c25d813d1075))) (q (q (w 0x15e407783170c82 0x3b409f8017001a 0x4a6199801a81df 0x76410484bb078a) (w 0x19143208407089e 0x23044518d4b062e 0x15e40cc827101de 0x3b60768017001a)) (q (w 0x3b425e81b30445 0x6b2076c0450af2 0x104c2bc863f0366 0x4a2076c0ed0b96) (w 0x7641e2849b0332 0x168c00b820904e2 0x190422784bb07b6 0xbbc25e800d0c8a)))))))) (q (q (q (q (q (q (w 0x36022857901da 0x345a00bc52b0bd1 0x89c45640ed873a 0x4ea077c30f0d66) (w 0x4a608081051c0a 0x113209dc791077d 0xfcc213413f86c2 0x1e7c20a872a82e7)) (q (w 0x222444988970bf6 0x226c61f81dd0432 0x32423383f907ee 0x6c63883cd0d5a) (w 0x223445088951116 0x119c213830b0dfe 0xdfa064c3671476 0x2c3417c41ad882e))) (q (q (w 0x1ab465d8a0b0c86 0x30c17141df8936 0x3f4054816d0456 0x22642ce870d0d12) (w 0x325461f80270712 0x100c00d889b0d66 0x224c15382a50542 0x225444588891052)) (q (w 0x28ec24f849d084e 0x1b7c1bd8a2306ce 0x77c442889f0676 0xc2c064879b1142) (w 0x9e443889108ce 0x15f41b283910729 0x20a44498887004e 0x227c24f84271112)))) (q (q (q (w 0x1e6c45081df110a 0x2244233830b0192 0x1782013c6ad01ae 0x30c2da84d904ba) (w 0x80c34040c98456 0x5b6069848881fb 0x126c1f98b891141 0xc2c213879b1136)) (q (w 0x5b4448888d095e 0x9e23386ad004e 0x8741138a0b1151 0xd8c2768cac82db) (w 0x267c06b817483bf 0x383c185417581ba 0x35c6d081750a4a 0xafc04b82bf01b6))) (q (q (w 0x1dc439d409781b6 0x14b423385551d9a 0x188431f88050a1e 0x190a0bacb1d0c3e) (w 0x123c0ba8339036a 0x3a342b981dc8447 0x191417381d318b6 0xce430b82c5036a)) (q (w 0x8ae1118019067a 0x18e419f8d5b1d25 0xc747188f3c846b 0x33f211ac2350c8a) (w 0x3c0c484cf0f02 0x14b423386ad085a 0x267c00c801b1cd2 0x3c0da8234801f))))) (q (q (q (q (w 0x267c11185cb0456 0x36c06e8097091e 0x3e02a80d706d2 0x35c0c4c0dd0c1d) (w 0x3c06d8df50447 0x2e5c2a88806801f 0x267c231422b9122 0x74c1738db9046b)) (q (w 0x3b6473480971ab6 0x37411184671bea 0x35c0078da101b6 0x9ce6d08234848f) (w 0x1eec33c82070231 0xe8c71742a1898e 0x3f7c15082070b42 0x131c13987bb0a4a))) (q (q (w 0x3e6406e80d7012e 0x3e00c800f048e 0x36c0078df50c1d 0xc2a007c0d701ba) (w 0xe7a04bc4630562 0x3b3c7628207882e 0x241c31987c8848f 0x24dc14e8b8284e7)) (q (w 0xa8605186b31272 0x17345c182750c15 0x1ffc3fe84170d66 0x10e213ac7e10fde) (w 0x6c6fa82750542 0x22445a288a084eb 0x1f8c25186a08543 0x2022152c7d90fde)))) (q (q (q (w 0x22dc1fc84e701a6 0x22a44568d5d008a 0x374c45b42ab910a 0x126c1cf8a09116a) (w 0x99c24b826b1156 0x12bc45b42bf8582 0x2dc45581dd02d6 0xaac6ae82bb026a)) (q (w 0x105c4548dc5057e 0x2de04c8021115a 0x2e0a0b5c3f90d81 0x3572155c8bb1156) (w 0x27d415582fd0582 0xe7c45a816b116e 0x26405b88bd0942 0x22b445487e3082e))) (q (q (w 0x27da05bc0210516 0x124c155c0a5014e 0x105c35f8a1d1d7a 0x21741c7894b0dbe) (w 0x11b4235846914a6 0x11b45c142bf8616 0xafe00782bf11aa 0xb0e14582ad0582)) (q (w 0x35bc282865303b9 0xfb415b813514a2 0x2b2c66642b78132 0x19ec44342d99a4a) (w 0x133c2d4811105b2 0x146c0c089f50abe 0x27da16cc021001e 0x30c2e980a708d6)))))) (q (q (q (q (w 0x2e2c566830f1412 0x89c17b895d0b8a 0x233c428893f0a2e 0xb640ee88991d8a) (w 0x8420b839f001e 0xbe655e836685b3 0xadc15f82c905b1 0x8404c828b0586)) (q (w 0x30c053859a857f 0xc3c23584690e42 0x105c504837b0b8a 0x2e3424942c3844e) (w 0x30c05385cf192a 0xc3c3058a3b0e42 0x105c1b3837b0b8a 0x25bc23682d9844e))) (q (q (w 0x27d417e88630582 0x218414582c312d2 0x105c1cf8963129e 0xade15682b6863b) (w 0x228415fc4a1057d 0x3d7418e4333856e 0x8419982bf0132 0xbdc79088c6857f)) (q (w 0x3c15f88c71272 0x196c69642bf8516 0x245c2df8417044e 0xadc15f8907111a) (w 0x3c1c3ff42b78042 0xa2c00782b70fca 0x77412242b7816e 0xafe2928043173e)))) (q (q (w 0x1fe42578bc30079 0xbc40ec85c3057e 0x3c842e4873105de 0x1f9c3ed87f10676) (w 0xa2c3f287f30fde 0x1724468431d8042 0x3cdc4034333801e 0x4446928891172e)) (q (w 0x286439080d303aa 0xce604c836706f6 0xcec199873117ed 0x7640db86450936) (w 0xbbc14582bb0672 0x2641778a6508aa 0x199c2c90582 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,9187564020133751349421),(3,344405803003050027130256096937329725759542),(5,1026919682631073927),(6,139104395567159),(7,15503728755),(8,5132014196880713635240889820708978),(9,1597526),(10,1026919682631073939),(11,9335174024612338540658),(12,1581239),(13,1491030),(14,76171219020335034714685615),(16,1523798),(17,129205167063215),(19,119309226369078),(20,58830449360938),(21,41210834812539131133794053560097357938),(22,432),(23,311),(24,12550856818),(25,792354169362654762272404471832),(26,139100771754131),(27,9298276030114096889970),(28,563009333223759931),(29,5132066189152294008878099034480755),(30,15052993573043837698114),(33,9335137998015148032176),(34,1139543208486658103),(37,3948067152569081397327),(38,486447589735653418),(39,1139547611097399374),(40,1425454),(41,3894502445856234809379096686108686),(42,16980123835),(43,134155586650226),(44,9150638968848809320462),(45,8412562077157583814770),(47,616566985868173859837609050226),(48,124528251687765581851271193),(50,103916131229862),(51,1121525515335147634),(52,1139547609016713330),(53,355820107844493329),(54,56524034345510701504708722),(55,864793393506140216),(56,353),(57,4243161012353412309014),(58,1134992878205608016),(59,2312442300355490579888528234397717),(62,68915671624572380682330257),(64,9335169523759611011187),(65,16107307096),(66,71032915135891115821031538),(67,9298240006267967234221),(69,124257364779122),(70,1121515066619011186),(72,7859141735598508892296),(73,409863304178384925),(74,124258908258418),(75,16107372636),(76,1425561),(77,72846451650961773337993330),(79,8634112118189758013490),(85,1058472368484507787),(87,8892398123648451748006),(88,1121528813869989969),(91,8523233533297047322648),(92,15975704562301630013454),(93,16107708504),(94,1085494517749325991),(95,134702188298408),(99,1058472918575865991),(100,61816606602597340968607646540515205139),(101,5132066197616287397210596090118258),(102,12618117938602933084182),(103,8154325675624409497772),(104,136349911539792),(111,465522895143708307142464802077541291606022),(113,1135013219506298896),(114,74962071826252134035554418),(116,80273610948643),(118,127008157278374),(119,56219293759581809543667734),(121,873790146729820294),(122,873792345753075846),(123,873796743799586950),(124,124804368777350),(126,9187564043224904753297),(127,127005874454574),(128,873797843311214726),(135,1026919682966675601),(137,76171182126824896995754048),(138,136901480013993),(140,75264524642095671027277939),(142,62126769537071),(144,10846928735012546469894),(145,10847144907794660253702),(146,10847144912192706764806),(147,100617461899378),(148,581890458081810129848624103558),(150,1058470169796796589),(151,136904701403248),(152,62129386946608),(156,9187564043223495475352),(157,454634856505789181738788928763192777687106),(158,11878801468),(159,1058473471284781170),(160,1035927981128999046),(162,517946396431958042),(164,7302553858654636807934968194465862),(165,4464472389545183354897),(167,11474271161402553188372),(168,933974),(169,62126769504303),(172,16912711768),(176,563013732679770189),(177,1540278906014588953),(178,1085494517279621265),(180,76171476765780980680736824),(181,68727060783183),(182,9334759629665683824691),(183,95662746558487),(185,1712216),(186,626472924513765528651854938264),(187,8412539555311223431340),(188,134155586928754),(189,626472924403062544563535626318),(193,9298280512273448853643),(195,4243215057748501389391),(196,12953288792),(199,129205234262155),(200,837765199746654346),(201,8855256894083166822423),(202,1053944578930204810),(203,1053944579064422538),(206,199027308986435),(208,35737282355225),(209,193521630494749),(210,193522435842136),(212,102816485367922),(213,136905640812658),(214,6937391256114866212516770131591240),(215,12618090910408098897945),(218,1810512),(220,1139547609687761010),(221,76473450443692603962892403),(222,139104664068210),(224,277330306792439746886575341625),(226,3288653839),(227,134155586912370),(228,134154512908402),(229,129208120270962),(230,1117027411990839411),(238,15705333875),(239,15504023778),(240,1103481422830567538),(243,134705409581170),(244,1121528813870317752),(245,129205167055017),(246,1441187618577784849),(247,277330306866150144393750085666),(249,175926222979120),(252,1441187618913452080),(255,819754100241612915),(258,623997044324307112237880148137),(259,4243233072696968011855),(261,23623041104),(264,23623073880),(265,139100771664029),(266,139104933027954),(267,1080969475564880016),(268,1121528813870399705),(271,833266547921461338),(273,1581144),(274,579413973687790891044031627319),(277,6715317467599971246134),(278,9335174029561348718773),(279,74962256289195867029110840),(280,1139511873076895837),(281,1777744),(282,16107307100),(284,321),(285,1693419988130136120),(286,1135039055814860879),(287,102816619585650),(288,100617327632498),(289,1693419987324829752),(290,127558852821201),(291,579410346393877256287229239375),(292,117112149532786),(293,14228807795),(294,83570467741777),(300,1657386792527724592),(310,1657386792527921232),(313,9664430170),(314,1135043457754267763),(316,1711436585663037532),(320,7084360466806669246512),(321,134702456807590),(324,1585329197080502297),(327,1711436585663037500),(328,15052993574142812373017),(332,23623073872),(333,129206173704365),(336,1135007167494406169),(337,1040433231030558895),(338,6862891440532424941592),(340,75264524556531677361733805),(341,16617195862012337906097615702759587863),(344,131951596609617),(345,1085495067505189009),(346,1121528812326477993),(347,9298199446930534064152),(350,8892357563211104788655),(351,626472924403044530163952255091),(353,156548666157540923968525123577095504977954),(355,136905641074802),(362,138548129538064),(363,9187451427393482580082),(364,1349351631017102486082775200851253393971666978),(367,15436898419),(370,623997044324487282062639145134),(371,130304208887976),(380,371),(381,13872496542212319518776),(382,132506654728361),(386,1135009371148263485),(388,9298280537014675341427),(389,753752),(390,13651644583309428244530),(391,30790016974870),(392,684626314170916880),(397,544983387359035417),(398,344407132231070574171977279670976705421336),(400,76473450412170705508991157),(403,1441247545854009400),(404,9298023808193999020188),(406,2028461339989100619057313886584838),(407,1121511768218574962),(408,9187537022175688433839),(409,42041886280970314895568159176097505339),(410,414381199403401242),(411,9335043359741347110937),(413,413),(427,14794739153262386675778),(434,66528238829624),(435,420),(436,16980418716),(440,103367400792108542871592982),(444,12322888955985366491143),(445,416),(446,9187564032778806075537),(447,846849518089030855946956030024),(448,827042477460455760500823244872),(450,9187564045974153863337),(451,100617461899411),(454,428),(455,1441220604597854264),(459,1139543212648267957),(460,424),(461,1085481871218172073),(463,481935743771099215),(464,905332938857717908),(466,1121530463808782505),(467,8892123369431062618246),(469,35738154885145),(470,623997044324478254521815269548),(473,132502896615563),(476,1085494517749383337),(477,101167351881842),(478,12765664862997775466522),(480,193522167308361),(481,13691871370),(483,279804675381591002585202180125),(484,9187564028380759531673),(485,32438948806682),(487,138548935262296),(490,8670915580528077717550),(491,1116998272918601785),(492,129207784546474),(495,3506368),(496,113643639274792352479641625),(497,138551350722624),(498,12885655640),(502,1040433780785995891),(503,1121515066753458290),(510,136904768463029),(518,4888642616121694441512422539124907),(519,124259378307186),(521,1139544862318100653),(525,1441187618846318617),(526,138551351279704),(527,9335169523759611019379),(528,1085466478122246230),(529,846853145309220565352855535686),(530,9187577556224219463794),(531,720976),(532,2398324453952576495638),(533,103371643597288141908271126),(534,127558852821209),(535,76472970796815992229298344),(536,1121528811387101353),(537,842273197621600371),(538,481935193277063238),(539,76473450479740094021795985),(541,508963938403475473),(543,138555109081181),(544,62476231120297846563851675032787419202),(547,517972787932479526),(549,63779392733266),(553,105565397712943),(554,1026919682832433320),(558,102816686727282),(561,753744),(562,1932092074401251350),(569,4612231017210393067580),(571,11806956639300933394492),(573,940931153109909574209830920251),(574,544997683224911928),(575,1139543211641364653),(576,4169432579004432842799),(578,16644776088),(579,9335169526508390031475),(582,9334597487985141751864),(583,139104932995265),(584,846779546565165170),(586,563012631691485213),(587,139102986379445),(594,842274297670320242),(595,37783396492987538466070557),(597,1067482319538323643),(599,7584022607),(600,1121524965713928361),(601,5131994359914411246737367526473750),(603,623994626214580122774450634929),(604,139101979648157),(606,1139547610761625714),(607,8120926295),(609,1585317102519705677),(610,138555109695602),(612,1139547610493157490),(613,8338874179505261527154),(614,579425458482892567591250247694),(618,194621209362531),(619,194621209395299),(621,1139547609687883890),(622,1139547609419415666),(623,9335174026812368273522),(624,9187582063123052830896),(627,6107562013),(628,26391433527334),(631,15570853990),(632,359),(634,206716307021912),(636,1441187618644942865),(642,8523206508404574322854),(644,14563647579),(645,4243165518152600313878),(648,74962293182675219899588776),(649,1139531664957284466),(651,1121528813870399661),(652,12987642871347533709399),(653,129204697268392),(654,124257498996850),(655,1058472919582482546),(656,129204428857517),(657,1139531664554434669),(659,3837386685927263756335),(665,1080949678382112796),(666,76473745587088684855001202),(667,1080992019110232232),(668,1067456478330650792),(669,1117024664621220008),(671,1585405617500774480),(674,1026919682631073906),(675,623997044287575753677516210291),(676,463919145969901590),(680,409875950105747485),(681,1058470170803470504),(683,9335079442970366541992),(684,1139543209829310579),(685,8892389116449197031599),(687,9298240006267967234218),(688,1585405623943757968),(689,1139536062735409320),(690,9335137998015148343476),(691,1540294300586934339),(692,5030488237821493617876291539042326),(695,76473745650164369412382834),(698,1058458625931321514),(699,136345482371159),(701,1139531664554606765),(702,66527433523256),(703,35737886384145),(704,1135037413930401964),(705,1058444880291160232),(707,4243161012903637917718),(708,139104060121269),(709,70124781907120297960218711),(710,1053944579131547814),(711,414381199403401290),(714,614087175341640632216791089304),(715,52178486817342868605389232924977979442),(718,14315123812294747291714),(725,136355548954712),(726,132506990543017),(728,138555109343310),(732,1441254696504795192),(733,9335174026808475754610),(734,107214867447922),(735,16912195662),(736,76473745650164368942637170),(737,193520154042445),(738,517964540790104090),(739,500915584819723041118006952914951292125218),(740,4362534960),(746,1139547610090733682),(747,1139531664151781490),(748,8356976741354039034996823241195585),(749,13724936103172250681428),(750,72846340947973834647601346),(751,13724936101522781667380),(752,13724936103172250435636),(753,75264045004238353243373682),(754,1139547610090717298),(755,16376160370),(756,1139547610493419634),(757,8523183987107499745395),(763,1058473471284396146),(764,103366643867762),(766,131954280898624),(768,115461405974642),(769,1121525514999603314),(770,127005338443921),(771,1062978719508152458),(772,134155587002482),(773,63779392602162),(774,1121520566325100658),(775,10470162520),(776,8855491059273289031722),(777,63779392569394),(781,1139547609419292786),(786,12987345581541029437498),(788,626472923923384135057493393522),(789,124528251687765581784162329),(791,869297544567799922),(792,71032915325061543570718834),(794,24831221861),(795,9335151511563211866289),(797,837770147750010995),(798,1139547609688113266),(803,75264229273503114548084790),(805,864774697379110967),(806,5906227217),(807,335),(808,129205704024239),(810,5030513005692433016841696249905212),(811,9335043359741414219832),(812,9039963040448148496552),(814,13873068541700488462426),(815,14351864145614343323654),(816,74962256289176073404088348),(817,702628066148712473),(819,62129386938416),(820,8412557571358933221529),(821,15089887040847405711394),(822,1053969317538873459),(823,12952674332),(824,4464630029828477206557),(825,3547451),(826,1860111448459337810),(827,1139543211641249949),(828,9298280541962477576307),(830,3186959),(831,68727597654103),(833,4868228962204415974221148137726011),(834,139100771705005),(835,106115422871725),(837,127005875372207),(838,3350807),(840,1810520),(841,3547417),(842,102265051086906),(843,131953878302778),(844,1711436585662898236),(845,131953609867318),(846,134698295296056),(848,4243165518152532975645),(849,3187043),(850,103366643802285),(851,3186983),(852,3350823),(855,68727262249052),(856,343),(857,517963990832963606),(858,22951780374),(859,12415672368),(861,14352080331592878678034),(863,3383607),(864,8389353552),(868,3547447),(869,111829881547431942942285874),(870,1116991675178483801),(875,1139543212648317149),(877,3350845),(885,3187015),(886,8670987639222433071242),(887,14647165200672710262850),(891,15052993570294320398402),(893,12064621030353373036610),(894,1049465722005553335),(899,3514703),(901,3187027),(902,14942313105852063088706),(903,80273610948709),(904,3514715),(908,3514711),(912,3416411),(913,1139547609688113333),(914,8120885328),(915,12322934004626561294410),(918,1035908187906162790),(924,129758144512075),(925,1080962878159519856),(927,702641815480746012),(928,1116972981198831736),(931,11806425149669825175577),(932,12281446447),(933,76171514199744520536793233),(934,1139531664017686696),(942,3481963),(947,1540297598853333062),(949,1053922586415644778),(951,127005942538409),(952,508966138500808783),(953,15705358563),(958,8892172917275381571719),(965,14563549263),(968,1504253408134668358),(969,136128068501605072126751667837006543773702),(970,1080969475833340048),(972,1085496716369961130),(973,8389353560),(976,9150666051479267565703),(977,12550873269),(979,544997683157803064),(980,1121528814205984976),(984,4169360520860639100975),(989,75264524642111064458494120),(1006,684627416971264024),(1026,139104597278893),(1033,1121528812863619241),(1042,108208048433037489553850406),(1043,1121528813870096557),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1052,921139219441970303187357958226),(1055,80273610948686),(1057,98967590600790),(1059,80273610948698),(1060,596745436506224711679658492057),(1069,1630431714076123171),(1073,1135006073687965820),(1075,76171219020335035117428911),(1079,11812593707),(1084,61816607172050968150277726847409750098),(1109,136351924822074),(1140,136904768684089),(1141,5132066196407620016681475903127746),(1209,13577312602188029632529),(1210,1504264403250921542),(1211,12323542065895017365574),(1214,72846451628423431014703272),(1218,3547457),(1220,3449209),(1224,15571148995),(1231,16107307089),(1239,1080990364070625361),(1240,594245071879327059109264850984),(1248,1053944579131490442),(1252,123617277192009961460531234),(1254,1121523314097250473),(1255,129205167055014),(1258,101167352111239),(1261,1441214007528063023),(1262,131951865233501),(1264,9187505471138766872729),(1272,70124154677265752803598426),(1273,132502896615594),(1274,132506923163821),(1275,2028466290842674116885172300431366),(1276,139104596893867),(1283,3121505),(1285,139100771729565),(1286,80273610948694),(1288,3514721),(1291,3481935),(1292,3449143),(1297,3416379),(1298,9335079424828693086347),(1299,1085496716772614289),(1301,1134987379708313724),(1303,1040432131049119914),(1308,16980418780),(1309,3449175),(1310,3383639),(1311,3088727),(1320,127005875388591),(1321,136351656386614),(1323,3210093795282921119769),(1324,3416445),(1326,2810177),(1327,136901480038553),(1328,14315123807345938333762),(1336,2535548816574497813508442351271970),(1338,119311240331438),(1339,1085473625686343855),(1347,9187564046524177907889),(1348,9298280537558256320614),(1351,1121524407836917846),(1352,136905372786883),(1357,864774697312247872),(1361,102816149790859),(1366,16711983288),(1368,132505715417264),(1370,1540278906819895321),(1374,3449203),(1379,4612208486566060326968),(1380,1035927975893524519),(1382,68727262109756),(1383,1121530463808970936),(1390,3416435),(1391,13208697519719702085702),(1399,1116998270905163831),(1400,9150639005139001606187),(1403,136355548889177),(1411,1116999922856960055),(1412,13651108582383788974135),(1415,139102986403957),(1416,139104059367485),(1418,139104060407989),(1422,1121530462466408600),(1423,3416427),(1429,562985691509047338),(1432,16106790929),(1442,68725584355353),(1444,3449191),(1445,7084252354570109820987),(1446,1026942225639629000),(1449,7084401006900703273116),(1460,106115422855338),(1462,139104060383445),(1464,1121528812326428817),(1465,7084369463005371957271),(1467,102816082665617),(1468,136905573990569),(1469,7383693401798483610300883088785451),(1475,1116992773347090489),(1477,68725584314442),(1478,16617195862012337906097615151594356742),(1487,1121528813870252208),(1490,1116998272919207993),(1491,132502963167313),(1494,14832705692),(1502,1085496717980688557),(1503,79170877661263),(1506,138548666663001),(1508,1085494518957400233),(1511,1121523315976364201),(1516,1121530463808970968),(1523,136903694680181),(1526,1121530462130856089),(1527,68723839295536),(1534,8412544060560386654376),(1536,136903694672041),(1542,9335079443521531822237),(1548,100617059377297),(1550,1085495067505336465),(1551,122105197364106410166902818),(1552,1026919682631098536),(1557,103375480398456633684475911),(1558,1139547609419391129),(1563,117570471157442691406618630),(1567,76473450479740094625972418),(1571,12618036865563303231567),(1577,13282196222757367775281),(1581,8560329705972183711912),(1582,1139544862318362829),(1585,136905572950073),(1586,76472970760795992041562269),(1587,127008761127081),(1589,13208332681419566997542),(1592,9187505488733100589209),(1594,1121528812863414441),(1596,1121523315305275561),(1597,1121523315305160857),(1604,1139539913106481325),(1605,1139544860908806325),(1606,1139547609687875765),(1609,12618090910408166268950),(1610,12618090910408166268998),(1611,1139539913106366621),(1612,9335174030110903435433),(1616,1139547609419415733),(1617,1139547609687883957),(1621,1121528812863496361),(1622,127558852821192),(1626,75264192533143952200892568),(1635,1035911484024758359),(1637,14020966716625669070901),(1638,111829881506892948957519927),(1639,27203930336646697224339496),(1640,138554169442397),(1642,122105197422654854925770786),(1643,12550840490),(1644,1049465169229701254),(1645,13651153631026661310546),(1652,14564352146),(1655,27506309415048039130251290),(1657,129207784259722),(1659,1040428282691272873),(1666,9150670557827942441133),(1671,127005942538415),(1673,8523413684433464967302),(1677,1139544860371943580),(1678,111829918476942290041921591),(1682,11437499272096421175334),(1685,1085473625619234989),(1689,1042415336882693115867868577814),(1693,1121528814205796553),(1697,12322888959833724805134),(1701,105563586011200),(1702,193521630511183),(1706,129207784399021),(1707,1504264403250921486),(1711,8412526042313250930856),(1712,9335174030110903369933),(1716,8855301943827363070105),(1717,132502896615590),(1718,12550815917),(1719,127008760971398),(1725,101716571013289),(1727,139100771688618),(1729,9335169526511208620205),(1730,1139539913509036205),(1732,12550791341),(1733,1026919682966642856),(1741,12322906976431257542670),(1743,1026919682631073959),(1744,16912711773),(1747,9335151511563211866284),(1748,1058470169796796554),(1752,1058448729185837225),(1754,127005405601927),(1756,1121528814205984944),(1757,1085496717980590253),(1758,76473561164692741804105885),(1759,14295900304),(1760,130303873360038),(1762,12416573609),(1767,6174736449),(1769,1139544862318485692),(1775,1121523315976298665),(1779,9298280541963685331113),(1780,35737819283481),(1784,10201538649),(1785,11878801464),(1786,16644243545),(1788,10201276494),(1789,9187564043223428407462),(1791,1053925882802675799),(1794,129204428857483),(1796,15637799081),(1798,103366643851411),(1799,127555698098265),(1805,8892199938323725557814),(1807,977396031527518352),(1808,14564303000),(1809,175926223011896),(1817,13208386729564038815782),(1820,138548129792081),(1821,85771571306524),(1824,9187577558970179969199),(1825,13208337187767973437478),(1827,14027415690),(1828,12685074613),(1830,1925349),(1833,16175112368),(1834,1135033558256771143),(1838,8412544060559849750675),(1839,9298244509318174482601),(1845,7158165463547801387146),(1848,136904768413877),(1849,76473561092630749182853276),(1851,1116991675178483832),(1854,13355924648408021327914),(1856,68915893012529460567990440),(1862,124806650757288),(1864,8412557571359201657000),(1872,16107380817),(1874,132502896590993),(1876,18777373889419200718953653516160606242),(1879,136903225057464),(1883,8523422685585540047020),(1887,1121521114201645228),(1888,139100771754162),(1889,810742502202212376),(1891,101167352111273),(1892,100617059377305),(1893,9335174031757284933784),(1894,98967590600782),(1895,98967590600794),(1898,16443170997),(1900,16711983320),(1901,66524816007216),(1904,1121498023584800846),(1905,1067480117562171565),(1911,131951596798041),(1914,128653061865561),(1915,1139547609419407541),(1916,9150666051479267565734),(1920,102264782659642),(1921,85772108242972),(1922,13208337187768711438383),(1925,83568924237911),(1936,4362567736),(1939,9335137998015349260457),(1946,103371643597287042329468950),(1947,1558295504352665629),(1948,4362567728),(1950,8523422707025748263080),(1951,1035913683047768091),(1952,7158178974346951868550),(1954,136347495669789),(1964,203417369329699),(1965,132503433502889),(1969,116010826260627),(1970,126456722677824),(1971,109412029908202684592807978),(1974,8412557572458780418214),(1979,140212951860149181358312424294993061101578),(1980,623997044324487282064853745838),(1985,1139543212648317132),(1990,1085466478122246234),(1992,16106864721),(1997,132502896558225),(1998,1085494517279613073),(2011,1135007167763120182),(2012,8855473083357954695207),(2013,13356212883732445225039),(2031,1121528813870252205),(2037,7158178974896976421002),(2038,7084346957653296545808),(2039,1026923531458699403),(2040,136901480038569),(2041,1040455772025577647),(2042,100617462104217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234219cc00f1ad1 0x20c444388c70586 0x2af436f863503f2 0x191424d83670676) (w 0x76419c81b70366 0x89c2cb41f9801e 0xb0c79088868587 0xd9c1bd8a191446)) (q (w 0xa2c007833303f2 0xb2415d80990042 0xafc41387ba83f3 0x3a340ef42bf9ca6) (w 0x7e415f81f70f76 0xc7404c82c10592 0x7e615b80b7001e 0x77465680d31759))) (q (q (w 0x9ac2c48dd30b32 0x7dc1408267092e 0x76404c828b001e 0x3643ca428182ba) (w 0x3b8c0d9841e8587 0xb3409a8a510a0a 0x3c0ae82810586 0x371416642818132)) (q (w 0xb3604c800f0d16 0xc760e8854b1df1 0x13ba199c4450495 0x4a219cc3590a76) (w 0xc7409b83390112 0x41404c84f31b4e 0x81c11241298212 0x364069800704e6)))) (q (q (q (w 0x264010800f032a 0x264084849b03a6 0x9a419981290086 0x125c135825f0b12) (w 0xb3408682ad04ce 0x195a003c28b0502 0x37d43fe81298d22 0x3c0fc80070fca)) (q (w 0x1e15b80b70516 0x1c3f580d300dd 0x16e2003c28b001e 0x772037c17d0472) (w 0x5746338cf70316 0x3b3403788c2816f 0x2dc3d1806f801e 0x1c14587eb0132))) (q (q (w 0x5f40c58246832b 0x74c19482ea83f3 0x158a0fccda103f2 0x2dc17581f906d2) (w 0x6c04c800f0f46 0x3a340ef801483f3 0x2dc0ff81f9062a 0xbac17687a30132)) (q (w 0x28bc0d98504802b 0xbb41758015026a 0x563d18099016e 0x5f474681df1841) (w 0x26405b87a3002a 0x1cc41f9853e802b 0x1fe419d8f270772 0x2dc0ee87df02a6))))) (q (q (q (q (w 0x1f94145815d18ce 0x6147238798816f 0x145c41381dd031e 0x3b8c588418f9fbe) (w 0x14479087ff08c6 0x1fe41fc815302d6 0xb2c76182d1031e 0x1fbc3f687a3016e)) (q (w 0x1c0ca80150fca 0x23aa003c00f0516 0x1f642958c890972 0x1ffc6fa8e0f0936) (w 0x5ac257846309ce 0x1fe41fc87e90fe6 0x1ffc6d08472802b 0x2de1778317062a))) (q (q (w 0x121c0cac79b0ffd 0x63c6fa87fd016e 0x1fbc3f58007002a 0x119c0f48df4802b) (w 0x1ffc0b587f90f36 0x14b476140b78fde 0x119c707816b9942 0x5ae0b5862283f3)) (q (w 0x10b40dd84af0ff1 0x3b2c2f886151d86 0x1fa43f581f902d6 0x32b425581dc8377) (w 0x99420f81cd06c2 0x2e942b58032839b 0xedc75b89850fee 0x1fcc108858f0e7a)))) (q (q (q (w 0x1dc43fc4033882e 0x155c0e6850f0a52 0x1554019849b0c86 0x6ec6fa82e90102) (w 0x543f687ef0fe6 0x1c00787eb016e 0x2e345d282fa8067 0x1cd41bb8eb71312)) (q (w 0x8442c7867100f2 0x37d43fe8587066a 0x105c3f887db0fe6 0x19d2040c4a30fda) (w 0x187c21687310b96 0x7e40b5852d0422 0x1f6476184a30102 0x2dc01983190626))) (q (q (w 0x1fbc3f68417002a 0x56003800f0fd6 0x38e454482b312d1 0x18144cf403387e6) (w 0x31c42168d611d1a 0xfcc55680990c46 0x1494296873a8103 0x4bc0198c8d0102)) (q (w 0xcec3988d4d0416 0x13cc185849b0942 0x1e6c4b440818132 0x5f40c78d7f095e) (w 0x146a040c0990102 0x8640ee833105fa 0x2de0c781e90a4a 0x26405b80811265)))))) (q (q (q (q (q (w 0x7c40984081895e 0x4be46389330f92 0x8746a58a0b11ad 0x4c4231860b03e2) (w 0x1a1439d416b8d82 0x1b04544418f8be2 0x15ec6af418f831e 0x76424d821d0be2)) (q (w 0x4c4231860b05aa 0x105c2e5818f02d6 0x6c287899f025e 0x18843118c7b01b2) (w 0x3c279808108ce 0x26405b8aad1a1e 0x17c43428ecc8103 0x377c0f581dc8263))) (q (q (w 0x4c448b416b8132 0x1882098cb310d82 0x241c59881310466 0x4c406c87c48263) (w 0x26405b808102d6 0xc4c34886428103 0xbf4037869d016f 0x11b40b4847d1222)) (q (w 0x3c46183d7122a 0x2fc760406f8036 0x114468d41318212 0xc4c3218a0b04de) (w 0x2a8c6da874082d7 0x63e28785990486 0x63c28183a11959 0x26410887351312)))) (q (q (q (w 0x24dc1038960831f 0x1bc00d818f08da 0x77404c8d0f0102 0x126c0b5823704c6) (w 0xc4c09886430c82 0x28aa0c7c09905fa 0x6ee42387410cfe 0x233c44c84a712c1)) (q (w 0x105c1cf89631036 0x3e6c0698da104e6 0x343c007801b026e 0xe9c04841cd8132) (w 0x2240e7824b01b2 0x6ec047823719ae 0x10cc00d81cd1ade 0xbf4687808100de))) (q (q (w 0x20aa037c1dd0132 0x36d2044c101160e 0x8dc0448137015e 0x4c40c7864102d6) (w 0x10cc007806f0626 0x26417e80811a1e 0x4dc6b5406f83ba 0x5f44f9400b8016)) (q (w 0x2c6b78d9f0113 0xbf40ee81df00de 0x335c28d400b8132 0xbf400589f50316) (w 0x273c0ee400b8132 0x262037c7a1026e 0x36246cf408f939e 0x62c66b808f0256))))) (q (q (q (q (w 0x3682047c0991c9a 0x36411a8455006a 0xce407980d31b12 0x7740ef8ef90256) (w 0x204005806f011e 0x264687843309e6 0x4ba005c007002a 0x119c31181e90a1e)) (q (w 0xfec3928427126e 0x1c48380d90f92 0x2b40058021001e 0x22a40498810806b) (w 0xbd4443406f9186 0x19cc17182e1044e 0x18940608f370e52 0x2f9c68e40818946))) (q (q (w 0x20440488071042 0x2af4398846708da 0xd9c19d860f00de 0x1c04c8d0f02ce) (w 0x8401a8417001e 0x1be06980ad0016 0xa4c2e381e913b9 0x1db4233846b051a)) (q (w 0x172479c846301a2 0x13cc19d860f1db6 0x202c40088071c76 0x22a2040c1d90042) (w 0xcec35087310c4a 0x1c68780810946 0x2b40058021001e 0x1bc0e980d3006a)))) (q (q (q (w 0x13ac0ef40358132 0xd606c803480df 0x2062a885331021 0x20478184a3012d) (w 0x1a5a040c01b082e 0x11bc077408f9e02 0x22443f7864b0146 0x20600d808f0102)) (q (w 0x162c6df8c990611 0x6c6fa8525173e 0xd400780e68123 0x36fc15f8308815b) (w 0x7a42928b9f055e 0xa2c70740af98f2 0x7c44b985c90a1e 0x3fa073c33b0eda))) (q (q (w 0x39c18840ef88a6 0x37d40578eef1bf2 0x14c6ab40f381de 0x2bc05c89230e12) (w 0x1740f1814b124e 0x24141fd868b10e2 0xd448c87ed0f8e 0x1652029c00f01de)) (q (w 0x126c2b083b90cee 0xc2c39883f3133e 0xa1202ec33b084e 0x126c2b08557092e) (w 0x42419d830b0e62 0x20c057805d020a 0xd402980f300de 0x20a029c0ad001e))))))) (q (q (q (q (q (q (w 0x7540958cb50a4a 0x1760078053006a 0x11bc77780e70fc9 0x6c0488df90622) (w 0x2b632687b48123 0x142c057c49b0965 0x105c3cd80a30fae 0x1f243ea87bd0f82)) (q (w 0x2e9400d80ad0c9a 0x12fc0578168815b 0x223448a84170146 0x2b448388c30fd6) (w 0xd4048805d174a 0x17600780530036 0x1ed43ea83370f81 0xfec24d82d5173e))) (q (q (w 0x109c18583f3133e 0x324c52e84f8815b 0x22343e2816f052a 0x2b448388c30fd6) (w 0x6c02e80510122 0x14e007803500a6 0x8cc1f98b9f133d 0x14e01a8053090a)) (q (w 0x159c31a86fb0359 0xfec2028401093a 0x109c1858719157a 0x2e202ec3df06ce) (w 0x1c643e28c9507d2 0xf7c016842700ba 0x1f22048c0ef09e6 0x24448387ef00d6)))) (q (q (q (w 0x37a43f7409181de 0x1ef2056c891118e 0x17438c87b5156a 0x244056841707be) (w 0x1ac482405d89e6 0x6c22987ed0f8e 0x32d2048c00f006a 0xa2c0ae857f08a6)) (q (w 0x37d418881e90a4a 0x85c048805d08ce 0x7640078035037e 0x9ac3dd405d80a6) (w 0x7f40fb81e917b2 0xc440738a9a8123 0x86c0d986a4815f 0x2bc00d802118f2))) (q (q (w 0x37d46fc80911dde 0xd4037800f08ce 0x24602e805100a6 0xfb433640af8106) (w 0xa9c0b480b71ba6 0x37ec0328283122a 0x1fac00788c3026a 0x29740f94065806a)) (q (w 0x1944468295156a 0x230c3f58ecd082e 0x7640078035120e 0x2bc0fb81fd0122) (w 0x196029805d00a2 0x1eec2f882950329 0x7a456780270c96 0x2de2e4828b174a))))) (q (q (q (q (w 0x1f045b983fb00e5 0x1bc05b88c70fca 0x3bc35b8d0e80e7 0x3c01a806500e6) (w 0x7dc0fe809103b2 0x14c02e8051015e 0x847488a5080cb 0x7f40fb80650036)) (q (w 0x1bc02e8051015e 0x3e46d4405380a6 0xce4080405d818e 0x77411687a100cb) (w 0x10cc1898e0d00ba 0x1bc087860509e6 0x20202ec0530406 0xd4007805d01aa))) (q (q (w 0x14a02ec0530406 0x368404b407381aa 0x80c02e80730123 0x19202ec053006a) (w 0x2441898e0d045a 0x2a8c5bb80231842 0x3492032c1d30102 0x37d45d28695005e)) (q (w 0x125c2ee8cb4805f 0x464206858105ce 0x2e7c6dc81390a4a 0x3e740e9806f01fa) (w 0xbc115869480e7 0x3540ea81111bea 0x3c01a805300ba 0x1ce5488072805f)))) (q (q (q (w 0x3684711865511ad 0x8dc7068ec105de 0x28c2c34081974a 0x20439f882b108e) (w 0x2ddc610802d130a 0x37d401780151546 0x74c06a806500e6 0x3c279805d1b6a)) (q (w 0x181400d803500de 0x11bc34d402f80a6 0x1e2c0c9405d8fc2 0x172c699862102de) (w 0x105c6668d1d099e 0xd9c55e828b0c96 0x23c00d805d044e 0x1960078035005e))) (q (q (w 0xc3c5b981530325 0x23c113806500e7 0x3c017805d00a2 0x231a032c0350036) (w 0x1d1c7774081835e 0x28c01689850d66 0x24ca047c01b00ba 0x20404789070512)) (q (w 0x284402e8065002a 0x6c01a83df0e32 0xbe007802f00a2 0x11bc0ec80b1084d) (w 0x1aca02ec01b015a 0x28c02e801b08de 0x172c305405d8036 0x1f8c5678417044e)))))) (q (q (q (q (q (w 0x174003800b0fde 0xbc007801b006a 0xa8464c8cb480bb 0x149402e87e1004e) (w 0x3c00d8035005e 0xbe3488336804f 0x2ad202ec887113e 0x1c644c4865d0b5e)) (q (w 0xf7c1b386b3061e 0x17602e80a31bea 0x1f8c3fe848d05b1 0x1fbc3ed87f10fc2) (w 0x6c00587e50fd6 0x9c13a8ba51bea 0x9d402e8035001e 0x6c0138df5174a))) (q (q (w 0x2452013c035001e 0x2f2473b402f805e 0x594021832103ba 0xbbc0ec88ff090e) (w 0x1a4479085c9066e 0x1a4419b85aa80bb 0x335405c405d80ba 0x12741b783e90e1a)) (q (w 0x32546e784270986 0xa7c49b885d11fa 0x18d4017805d054e 0xb438c8a11157a) (w 0x37d403783df06ce 0x54c0b985d880bb 0x262415383e10676 0x10fc6e7406586ce)))) (q (q (q (w 0x1766fa805d00ca 0xcec21383f300c1 0x241449384af1246 0x169202ecdf500ba) (w 0xfcc4948c8d0842 0x1e6c24d8923151e 0x8418584af084e 0x7a415787ba80c3)) (q (w 0x119c1f982b11fbe 0x122c1db887880cb 0x19423186c10702 0x29843c386a30dd6) (w 0x11e423a8c7906ae 0x2af42e1806108ce 0xf7c1b387071422 0x23742ff806f09e6))) (q (q (w 0x3222030c9051236 0x210c0c285730c0e 0x2060108ef7144a 0x3bc02e80611231) (w 0x3c01a8053004e 0x172c0ba896880c3 0x8741bf860b095e 0xe2453082850dd6)) (q (w 0x32542b3849f093a 0x11bc18584270f36 0x3e42047c41709e6 0x11bc21383f31fbe) (w 0x25e10481388123 0x1c6455e8635011d 0x42404b83df06ce 0xd4029805d0122))))) (q (q (q (q (w 0x184007802701de 0xc2c06a89dc811f 0x462048c15308de 0x174030809102ca) (w 0x9c077803500a6 0x37cc047828b001e 0x9c077808f0516 0x3afc79e408f801e)) (q (w 0x24603782b9055e 0x2fc76580d502b1 0x2ff423782851c92 0x244030806f179e) (w 0x14c077805d011e 0x186013800f006a 0x146a056c6fd1ce1 0x1840ee80ad0ede))) (q (q (w 0xd402e808f0122 0x3c01380ef00a6 0x11541518286801f 0x1bc09a86050bd6) (w 0x10ba029c02700a6 0x126c3ff87f90cee 0x176108879b1a9a 0x14ac2f78c6503f1)) (q (w 0x19470786210a7e 0x1cc402e84671bea 0x1fb43b7833b054a 0x2c3f587ef0fd2) (w 0x1bc028800f000e 0x1e0298027006a 0x182a005c4650719 0x2d2c46b400f882e)))) (q (q (q (w 0xa5c3d34027860a 0x218c250892c80a7 0x42c083849b1472 0x3b64366405d821a) (w 0x42c083810d08ce 0x90a02ec05d0616 0x228a030c461147e 0x1aea013c027060a)) (q (w 0x1fc2ce825105b6 0x1264249827d04fe 0xb401487110d92 0x35416a406f871a) (w 0x1741b5407f9b42 0x24602e88ea811f 0x31c2056c05d187d 0x17460640af80ba))) (q (q (w 0x2de02e8b4c8163 0x3a4205cc05d1abd 0x17472e40c780ba 0x3ce02e8e8081cf) (w 0x10da07ec05d0ac5 0x17461040ff80ba 0x41e02e8bfc8203 0x3db2085c05d0a89)) (q (w 0x17402d410d80ba 0x43e02e897c80b7 0x178a08cc05d13c1 0x1747f7412f80ba) (w 0x4de02e8d8a8263 0x5da09cc05d02f5 0x1746cf414b80ba 0x5a602e866882cb)))))))) (q (q (q (q (q (q (q (w 0x420b5c05d0579 0x1742b2401180ba 0x5de02e862882df 0x26a0bdc05d0c61) (w 0x17403e409b80ba 0x10e02e804280fb 0x19202fc05d00bd 0x174040406580ba)) (q (w 0x1184208806880bb 0xe341878719043a 0xb9425b40818146 0x336a0c2cf791b72) (w 0x34aa0c7c3470692 0x18bc04c810b059e 0x59c0b888a5031e 0x397c1b38029157a))) (q (q (w 0x9c41a483450c4e 0x63e0df853d0bfe 0xa2c051847100c1 0x7453b87e70a1e) (w 0x1a1c10080f31092 0x240472f818f10d6 0x14f41a3805511ba 0x3a341738b68803b)) (q (w 0x219c62d82e5030a 0x23f424785251cbe 0x7629e8271003a 0xd1402881710051) (w 0xa2030c8a50692 0x3ce1a4834510de 0x7600e80610402 0x155476d87a911f9)))) (q (q (q (w 0xfac0ce806187e6 0xe341bd8707163e 0x22fc29e83450686 0x3ce07981d9003a) (w 0xfac0ce81c300c1 0xa43838b1f07e2 0xd141a183df06f6 0x14445f853d0692)) (q (w 0x7646c801d01e6 0xa61a383491611 0x146c12280bd0bed 0x72c5de808b0136) (w 0x2402030c01d11e2 0x124c24d84a10bae 0x1c4c0608721101a 0x23f4236845f19de))) (q (q (w 0xd1c1a283430c06 0x5bc5c589008137 0x229446e88e10136 0xd1c1a281cb00c2) (w 0xa200ec01d11e2 0x1c00e402985f2 0x186358845e803b 0x23741a383430015)) (q (w 0x23415a810e8137 0x119c1a0846d11fa 0x3ce32783f0817b 0xd1c35880bd08bd) (w 0x193c1f540bd8686 0x28c3f380bd07e6 0xd0c46e88d90136 0x2ac6d4409b868a))))) (q (q (q (q (w 0xb7c1388029114a 0x13f2014c01d0136 0x26e435811b09e2 0x23b41a483430052) (w 0x9dc35a4029803a 0xd0c1b38b4909fa 0x7cc00e88ed0692 0x76401689851476)) (q (w 0x2d2427b850f0b42 0x15042aa834306ce 0x23c41a483990eba 0xd1400e88ed0052) (w 0x2f410088be817b 0x150428785550b42 0xe645a4875d09ee 0xd241a2834306ce))) (q (q (w 0x74476802911e2 0xd0c00e88ed0136 0x285c4ba401d8692 0xa61a283430732) (w 0x26e1a383451715 0x1d9a014c02911b1 0x23d205ec3470686 0x16da00ec01d0052)) (q (w 0xd0c030402985f2 0x2fb43f34061868e 0x74444846708de 0x46e2078178821f) (w 0x17a410a80ad0ee6 0x23f410a810e82e3 0xf7c38c80df017a 0xd0c46e809b1202)))) (q (q (q (w 0x441a88e506aa 0x222400c83530006 0xa2000c8e1003a 0x87400083470692) (w 0x11bc47e87e714be 0x74444806108da 0x2fc52f400191ba 0x1acc2e58c628007)) (q (w 0x8f200ec60b061e 0xc2c7c885bf0942 0x17440f74029884e 0x23a030c2430476) (w 0x37d4185409b8be6 0x92404740bd8936 0x1804310852f19d2 0x23e0d5826707fa))) (q (q (w 0x2641648e090c45 0x12bc233846f0fde 0x17da087c919120e 0xfcc10541858a5a) (w 0x1b1c0ec8a110b4a 0x192c051827d0852 0x11bc46388911592 0x2fbc456418f8fde)) (q (w 0x24e41d681d908ba 0x40c0c782b90992 0x10c446385311232 0x21cc471810f1266) (w 0xb1c53a418f8132 0x204c1d2815501da 0x109a0aac5310b4a 0x5541f980991e16)))))) (q (q (q (q (q (w 0x43c4998919031e 0xbfc181807682ab 0x2cc13d893905ee 0x1a4c36481711c46) (w 0xdb439e89cd130a 0x11bc52b80a30416 0xf741e487ef0c96 0xad42d0889107e6)) (q (w 0x231c0aa81fd022a 0x43c49984310a62 0x24ac47188450286 0x8cc31140779232) (w 0x7f40fd815f133e 0x55604c82c9021f 0xb2408182d703a9 0x364102808282bf))) (q (q (w 0xb2408180230b7a 0x2640aa815f08ce 0x55670484c88047 0xb2404c8ec70046) (w 0x55616481548047 0x57c2338de70051 0x43c04c802302aa 0x120a011c0990592)) (q (w 0x32ac558843106ba 0x267c03a4029841a 0xa406e80d70446 0x119c0c440298046) (w 0x186c10a8ecb063e 0xa601182c50052 0x1d629a84b10991 0x112404881730749)))) (q (q (q (w 0x388423380ed0906 0x55c10a85e70c36 0x175203ac02300ea 0x1d43b94091881e) (w 0x221a03ac61b0122 0xf54039cf2100e6 0xa2c15c8d7b0036 0x8542f380ad0052)) (q (w 0x152c1b080231c42 0xbbc048807516da 0x1a410e844909b6 0x221a076c61b0886) (w 0x191a087c8cd1e0a 0x43c08e87f9052a 0x6c03983671692 0xa1c2878103020a))) (q (q (w 0x13242b781d107aa 0x152c177821d01da 0x110c5b684db00d2 0x133c01483610892) (w 0x2b40bd85c10122 0x179c0118e2100ea 0x9f2039c61b042a 0x28647dc889b0326)) (q (w 0x1a2076c36702a6 0x118413d8411043a 0x6a034ca3d0d7e 0x17f410540ed81da) (w 0x2dcc44380690e62 0x18fa034c01b01da 0x36c42a58641019e 0xae403480511af6))))) (q (q (q (q (w 0x120c1d484c90516 0x1d4056817b00e6 0x119c71085e70122 0x40c082861b042a) (w 0x25a2034c0290046 0xe941c9825b1d52 0x12741f980b50166 0x28c71181f3093e)) (q (w 0x1ffc46b82110416 0x6940008861129e 0x1a400d802300ee 0x2282039c28b0052) (w 0x1a3c3988073034a 0x1dc30c833b0dbe 0x3eda039c46700d2 0x142403b407588ce))) (q (q (w 0x27340a980508123 0xe8c69d839d12d2 0x187c2c082c70906 0x3884081852d02f6) (w 0x235c3ff82951206 0xa403980750122 0x1ce03b802300d2 0x1cc4ad8549122d)) (q (w 0x1d404887ff0146 0x1a401180770036 0x1ac028407388ce 0x25a43a58ec70fae) (w 0xae42338917095e 0x8c3ff890300e6 0x1424034802911ae 0x2fbc780406b80ee)))) (q (q (q (w 0x114c3cd8eef03ca 0x354411407380a2 0x2f1421d83c70fae 0x21844a78969117a) (w 0x454028845300e6 0x188c16b850f094a 0x1dc08182b918ea 0x1ac03480290046)) (q (w 0xf741c240738002 0x281c13c40759026 0x295c0c28e548123 0x188c1f9858102ae) (w 0x40c298881300ea 0x245a03acb79058e 0x2ce4b480ad895e 0x228446b801b00ea))) (q (q (w 0x2cc1c2881280eb 0x2f145bc82c700ea 0x1a403580730ffe 0x6a03ac0230052) (w 0x58401e40b3968a 0x1fe41858acd1392 0x2cc3f887db0fca 0x6c5bc85cb0286)) (q (w 0x24201ec0010942 0xfcc1c2853f0aaa 0x172c250803d1026 0x1cc00d8b79058e) (w 0x8c014806900d6 0x19aa011c07700ea 0x3c840d081db04a6 0xa546f48291061e))))))) (q (q (q (q (q (q (w 0x7ac08540298002 0x3e4201ec08b025a 0x1a618584270946 0x61c4aa406b8cc2) (w 0x1ce4888933000e 0x414881a10cd5 0x1fe442a894300eb 0x137c57785688117)) (q (w 0xcac2fc889b0326 0x28435481248123 0x1acc1488de909d2 0x1844505821d0122) (w 0x69c4b488b7103a 0xbcc0ed83010336 0x248c4a180fb0606 0x3bbc17784f30ff2))) (q (q (w 0x53c13d40918002 0x3c2fc889b0326 0x94c12d825d116e 0x244045829f05e2) (w 0xbbc3fc89231dde 0x2461ba81628117 0x1dcc1d480b70ae9 0x132426e89f902ee)) (q (w 0x2ce10a81b90c12 0x167205ac6d7072d 0x12646cd801d186e 0x225c49d884d12b2) (w 0x1c8450b837708b6 0xdec1cc84350096 0x11b41cf83b70982 0x76000841708d6)))) (q (q (q (w 0x89c31085cb001d 0x36a40c088b30232 0x254c4ac80ab19e6 0x6c00382df0fea) (w 0x124c26083ea816f 0x33c7ac89f6819f 0x1c8456e8a170c6a 0xdec1cc80a5014e)) (q (w 0x119c05b83750016 0x11a4237846b08da 0x6c003801d082e 0xde403d80a8814b) (w 0x1ef4346800f07f6 0x188406c86f70b96 0x285c39881190b86 0x2c1cc833b0302))) (q (q (w 0x22641ba80ab19e6 0x224c52987e1112e 0x1c16f801d014a 0x11bc2358467082e) (w 0x76000801b08d2 0x3ac01287930241 0x13dc27e81490a2a 0x1aa43a1875509ae)) (q (w 0xedc1ba86f70e1a 0x13da03dc0010762 0x33c03d84e509c6 0x2c3908b49142e) (w 0x11b41bd83670732 0x6fc1ba846908d6 0x75a005c01d0036 0x188c1358583026e))))) (q (q (q (q (w 0x13f428781110c3a 0x6c1ba84cf09ee 0x25432c8cf280f7 0x13cc055807b084a) (w 0x5044e0407b8046 0x5f40bf84cb0012 0x1dcc0e38095017e 0x1b044b1400989e6)) (q (w 0x5ac0fa899f086a 0x99405f800903a6 0x1dcc2f28095038e 0xdd4279802300f6) (w 0x2600d83671692 0x169470485110171 0x25dc1f9826502d6 0xedc0258095038e))) (q (q (w 0xdd427989610ee6 0x51c7bb407b8036 0x9fc12b82f3018a 0x59c16e83cb04f6) (w 0x25467988ab043a 0x28641bd8a23007a 0x1722052c00106ce 0xfc42e181c1038a)) (q (w 0x13f408f89f712ea 0x2ac05284cf09ee 0x23544a5885d00f6 0x285c3988009113e) (w 0xd9c1cc833b1692 0x2c208841908b2 0x11b423384f306ea 0x7400d846908d6)))) (q (q (q (w 0x34c28c40098002 0x1a643d280d91422 0x172c0de81e105ee 0x5e4015813e8017) (w 0x4ac072800b00ae 0xf445580851ade 0x11b43fe88ff0396 0x48a005c01b08de)) (q (w 0x1354031806f03da 0x1a8c33e86a70082 0x16741bb845b00b2 0xe7c06784990982) (w 0x25841db894b08d6 0xe6450b837b0e42 0x4236802d130a 0x3a9426a8fba8057))) (q (q (w 0xfec38687d50e86 0x115c21a897707ea 0xe6458f8a170056 0x2c4b083b706f6) (w 0x227c4ac88d51296 0x11a4235846d037e 0x4004801d0036 0x267c06c8eee8017)) (q (w 0x25d41f583f300be 0x6c22b802308ce 0xfe402f895c8057 0x122c231803d87e6) (w 0x8c233802b076e 0x22f2015c399142e 0x42c6c4865f0186 0x253c04680410b3a)))))) (q (q (q (q (q (w 0xddc31e853f1b36 0x33c24c849b0982 0x119c1db839f1716 0xdec390802308d6) (w 0x15e000833b0e62 0xa6424d863d19a1 0x1cc442d8057007a 0x193c1bd833b163e)) (q (w 0x8c00d84670056 0xaa2015c01d0016 0x25d41f9895503ee 0x104422b860d086a) (w 0x193c1db810b00ae 0x21344a98773011a 0x119c01588ef0fea 0x8c004801b08de))) (q (q (w 0x42a015c01d0016 0x72c033855b010e 0x256a01ec02309be 0x7d425e89af0d82) (w 0x160c4fa81b3036e 0xf43fa808d0216 0x2400580230056 0x6c233846f003a)) (q (w 0x2e0f286668013 0x3bbc2928527198d 0x1f846fa850f0016 0x1c32005c01b08de) (w 0x17243988cd50b86 0x8c00782210676 0x188c65a85cb0516 0x1fc43ed800b0c3a)))) (q (q (q (w 0x11bc23487e50fc2 0x14404c8df508d6 0x400d84670012 0x2e2198da88013) (w 0x89c26888a9121e 0xb7c48686130896 0x6c4468417000e 0xbdc02d88a8803b)) (q (w 0x2b1c015c91705de 0x17a402bc9170b7e 0x172c14582c9003a 0x264461861d0c46) (w 0x8c02b88c280b3 0x2c4295877280af 0x22a41e388110b76 0x3430489110196))) (q (q (w 0xa2c30b80570c7a 0x230c41e890911b6 0x40118ecd111a 0x245c0158acc80af) (w 0x264461805709ba 0x15e046802300b2 0xae011802b1e41 0x1e1c1ab83ff08c5)) (q (w 0x342ed849b1222 0xa2c01586270c7a 0x3b3402b85cb0c42 0x230c4848023011a) (w 0x448a8099111a 0x74c0d986368057 0xb7c02289f91b0a 0x47c1964045800e))))) (q (q (q (q (w 0xc3471983b50452 0xebc0248553121e 0x245c2df8b8b0b8a 0xd9c56e8b49008a) (w 0xb0430b8ee106f6 0x223441e89090592 0x11b448a8df90132 0xb7c00d84170a1e)) (q (w 0x1160008007121a 0x11431085cb0039 0x11a448a80590056 0x37e404c846d08d6) (w 0x2600d84670012 0xfec268813b08c5 0x36428787c909ee 0x6c1ba892b0c46))) (q (q (w 0xe6450b83671692 0x44838007125e 0x444086858c803b 0x3b3c6c28931088e) (w 0xb2449782df185a 0x1abc538828e8057 0x143c30e89f10b96 0x134422384f7022e)) (q (w 0xdec52c892b108a 0x11600083671692 0x11449889f5010d 0xac1608ecf1272) (w 0x24bc1ba801d0592 0x241c00d800705be 0x7604c88c71122 0xd7c29b88e90b91)))) (q (q (q (w 0x14840ec829b0786 0x231c01e80ab13ea 0xbbc352402b80ee 0x26141c78f21115a) (w 0x12b413c403d805a 0x188466785cb0aba 0xf41458293051a 0x296449881991272)) (q (w 0x13fc2c6403d86f6 0x85430487730196 0xac01e85e90c7a 0x1dc76788c71122) (w 0x1fbc04c801d011a 0x11ac2378469126e 0x119c00d800908da 0x3c4635884c8013))) (q (q (w 0x261423d401d81d6 0x1f941bd802d14b2 0xc40a88f0108de 0xae6fa84670032) (w 0xaa01eccc7123d 0x11bc105402b8942 0x1334291804c808b 0x197c02080c5008e)) (q (w 0x128c2ce895b1032 0x126c49d884d1716 0x1c441de8417073e 0xdbc1db87071856) (w 0xe3438c892f192a 0x11e000891f12a6 0x1e4023845b019d 0x1c441de8707082e))))))))) (q (q (q (q (q (q (q (q (w 0x24bc48f83b7071a 0x34c01e404792a6 0x128c40c80471e6a 0x105c1c6839f0e32) (w 0x254c486892f123e 0x12605a816e808f 0xe479f80e11199 0x153400585551166)) (q (w 0x2e2c3fa83af0132 0x247c20b85c5156a 0x1244ad892f0942 0xe3438c889705be) (w 0x248c77780728073 0xedc5bd8e7c80af 0x16e00086ee80b3 0x298202fc0010e19))) (q (q (w 0x432f40638002 0x1de000844080df 0xa4203cc001078d 0x42ce407b8002) (w 0x21600c8e1a8003 0x33a2052c01901dd 0xfbc19782af1ec6 0x27d40118863014f)) (q (w 0x2d609a8dfa8153 0x153c2338a8703a5 0x24e40c68917030e 0x41c05a82df12b6) (w 0x39ac0548ec713ea 0x3b1c4fa892901ce 0xae443140a99206 0x2a64fa80a9055e)))) (q (q (q (w 0x3d2056c0090159 0xd43f440b58b7a 0x286413f80210146 0x444417822706ce) (w 0x3e407a834b0a1a 0x2de3768196806b 0x3e401a888b1fe6 0xd607a834d0696)) (q (w 0x3fcc0cb851f0321 0xd2c07c8035016a 0x1b201ac0f5069a 0x59205ac035000e) (w 0x2644286817d02b6 0x25205cc34b1a26 0x1c1a780b90352 0x2d401a80f501f2))) (q (q (w 0x1f742378186806b 0x20fc04c8847141a 0x1f7205ac0350e5a 0x1c6404c8a0d0122) (w 0x2dc036882b071a 0x2d407c80f5069a 0x3d446d80350e5a 0x2d646d80f48123)) (q (w 0x11b41e0801f01bd 0x240c2f288ff019a 0xb74419804105ee 0x16f410e80190796) (w 0x284433985c3012a 0xdd41c6802d0e32 0x3a40b3882f141a 0x2d41a780f90e1e))))) (q (q (q (q (w 0x3d442380350e5a 0x3e6c66c85a68083 0xfec47b87c30406 0x1c1c393855507e6) (w 0xe341db804d0096 0x1b4328876b141a 0x1cb405a81670082 0x24407a8847006a)) (q (w 0x1e2436080c88083 0x33c02f83e713ee 0x170c236846b08d2 0x61c20b8371003e) (w 0x1c3c0748a0d06ea 0xe3438887190e0e 0x62c4178367157a 0x1cc43ae8f6711e6))) (q (q (w 0x59c020833b0732 0x211c01a872d016a 0x3ca00fc0f50122 0xedc506804186ea) (w 0x7c05a80350e5a 0x24407a86510ed6 0x4bc262404b908e 0x1f0c0c08f831832)) (q (w 0xfe41fd88f311ee 0x4c0208d43076e 0x7c1ad835d01f2 0x244423838d0e0e) (w 0xd439680b501ea 0x12c1a780f90996 0x35c39f401381ea 0x6441581450182)))) (q (q (q (w 0x211c025882f0026 0xfec3e1401382ce 0x1cfc5068d4301aa 0x1c1c00988330126) (w 0x59c025882f071a 0x7c01a872d016a 0x343a009c0f5108e 0xc5c5a9401f8546)) (q (w 0x27e46de8641145e 0xd609a8dc10032 0x388a020cd85010d 0x12e2f0829f04ba) (w 0x1b6135825f0391 0x7540eb815d026d 0x109c5d3857c810f 0x24e02f8c1e8123))) (q (q (w 0x256104820f0215 0x6c1578ed50c41 0x2de12681b4816b 0x134412c8c5304d9) (w 0x155419d844b0eda 0xc8c3aa8dff0c8a 0x127c3ec805f192e 0x1fbc20b84630946)) (q (w 0x11ac23487f11be2 0x37d410a824d0fda 0x2de5e280b70b96 0xdf418883fb0369) (w 0x13c3f687e90bde 0x12027c4671bea 0x19dc23f8b5309c2 0x15e43f0804f0c8a)))))) (q (q (q (q (q (w 0x2dc7778559001a 0x2f146fa85f1042a 0x1fb4113800e800b 0x154004400d8fde) (w 0x30043f0800d1e02 0x1476184671bea 0x37d42e582150be2 0x941b84005978a)) (q (w 0xf44fb837509f6 0x1fc406180070fd6 0x171423584690fb6 0x14e4320400d8fda) (w 0x3478080fd0f46 0x1c643888b490926 0x18845e2838d06ce 0x1430e850f16f2))) (q (q (w 0x1fbc20b84671bea 0x2014761400d8fda 0x32012cb790e46 0x2f1400280250936) (w 0x142006c4671bea 0x19401a8eef0902 0x2de43f48bd90a56 0xabc145861d0a1e)) (q (w 0x9400686091d7e 0x37d40028621178a 0x13e00c87e508ce 0xf41ba84f109ed) (w 0x143c3f687eb009e 0x3430484cf0c3a 0x119c5e28005004a 0x123c158400d9bea)))) (q (q (q (w 0x9424d84630012 0x37d42338bc5000a 0xb9c2484005801a 0xabc142400d855e) (w 0x3bd46aa8553018e 0xac416f839f1026 0xfcc78080150fd6 0x643f286c108f6)) (q (w 0x2e2c1d78df508ce 0x1b7c3f784a1082e 0x1fb4002833b0f3a 0xf41558370802b) (w 0x1f6c3f880070fd6 0x1f843f6846b08d2 0x2e2c1c68719002a 0x1fbc3f68417000a))) (q (q (w 0x960c18f40802b 0x54002802b0fdd 0xfec06e87b4802b 0x1fac00a80090d82) (w 0x3c0a002c7ef000a 0x59c02c82130346 0x16c2688f670eca 0x1742e1803d1dea)) (q (w 0x284458f8905000e 0x119c5e2838d06f6 0x6c23a84791bea 0x11bc48c891b0042) (w 0x946b64015800a 0x189c00d88df0042 0x1d43be8050804b 0x332c01289050562))))) (q (q (q (q (w 0xcec36086df0f3a 0x210c0cc80150942 0x231448d88410042 0x37d405a801b0032) (w 0x14237891908ce 0x119c237801b1802 0x210a00ac0051bea 0x8fc60083ef1ada)) (q (w 0x1423780210036 0x1600a84671bea 0x7cc711819f00c1 0x3d944ac82a708fa) (w 0x5664a818706de 0x24a2012c02f0b61 0x1e6c18582a7091a 0xae4938919118a))) (q (q (w 0x14017cc930855 0x1c6400e8014807b 0xcec3c786df071a 0x3d9401283671692) (w 0x1c1c68719192a 0x5600280190056 0x173405e83371271 0x5432e8937118e)) (q (w 0x1e3c00280190056 0x61c44b40158676 0xf200ec88d1122 0x6c003801d0146) (w 0xe3438c8005002a 0x961f9862a802b 0x25842aa8af10099 0x25407f85ad0296)))) (q (q (q (w 0x20842eb86771cee 0x126c25183f30faa 0xc2c213864d12de 0x24dc2d589150f36) (w 0x360c2eb81008057 0x126c6a58ea51eb6 0x193418588d10f82 0x2944618051095e)) (q (w 0xac00c82a70e92 0x19347f68090807b 0x230c028822f095e 0xf40948749014a) (w 0x1400a802b0032 0x53404889b0807b 0x9741e6843d07ee 0x15f41b281d9033e))) (q (q (w 0x3c8423e830b084e 0xf8c2d882a70b92 0x54002802b007a 0x6600a80310032) (w 0x96392833b0049 0xc2c1b2862d1e41 0x2542d2402b854e 0x9423e8968807b)) (q (w 0x19ba012c02b0252 0x235418584271e8a 0x35c331402b800a 0xa745d288910946) (w 0x1a6c04285a4809b 0x93c12a831b110e 0x158460e8f90809f 0x177c313879b07c6))))))) (q (q (q (q (q (q (w 0x10f402f8789009e 0x15f41b2850f0722 0x28443c784f5009a 0xe3419d83cd07e6) (w 0x54002830b084e 0x5601580190036 0x9f420d83890125 0x22ec24e80a302c6)) (q (w 0x24dc4a5885d113e 0x17247908025033e 0x1c6436f86c9170e 0xcec0168015079a) (w 0x141858427071a 0xc1a015c0190036 0x67c1298f450db6 0x37a4187830b00f6))) (q (q (w 0x24543cd80a30756 0x9449b894b113e 0xac169801b000a 0x5600a8019170e) (w 0x140c380070fe9 0x663f787eb0fda 0x143c01e4025802a 0x1ed43ec80770bae)) (q (w 0x1e3c24d84a3093a 0xfcc1fa83fb07ee 0x109c19d830b0ff2 0x1ff400287ef095e) (w 0x1fac00a8627004a 0x1e6c3f74025802a 0x5401287ff000a 0x387a012c0a7002b)))) (q (q (q (w 0x3f7c04b81e91d5e 0x1fc185402b802a 0x2fc1308ecb0c9a 0xabc0848105050a) (w 0x245a016c005002a 0x241c3cd830b0462 0x1400a82af005a 0x74051802e805b)) (q (w 0xe3438c802d0036 0x210a016c007000a 0xfcc02b8b7108fe 0x12bc49487c70936) (w 0x1e6c326830b084e 0x1401089051232 0x3fc72a402f802a 0x1e6c3e683f300e6))) (q (q (w 0x11c3268427095e 0xe3438c8c95030e 0x5242688cd0807b 0x3b3c3aa8579144e) (w 0x3e345b8805f0b46 0xfcc7c883f7082a 0xdd462387c90f22 0x19341858427095e)) (q (w 0x17fc002803d125e 0xe3438c8707002a 0x2b7431a83671692 0x7201ec02f06f6) (w 0x325c0808ab51fe2 0x3c487821d19e6 0xfc41c804b09a2 0x17c408806f0f12))))) (q (q (q (q (w 0x127424f84a30002 0x2841b9849b0b7e 0x3254185879b013a 0x241c48684170d66) (w 0xbc01e883d1186 0x1c6436f8add0c6a 0x141c6833b06f6 0x1c16f80150bfe)) (q (w 0x126c2c74001805a 0x3e03684970822 0x2c742958e210021 0x1400784c909ba) (w 0x3e00a81ab0212 0x128c1db85d71035 0x14185800f0936 0x202007c01500ce))) (q (q (w 0x40074011852a 0x1440518028801f 0xf8c4a780331142 0x1425784270f36) (w 0x13cc42d800f002a 0x19c011837b163e 0x40a88015004a 0x223400885be801f)) (q (w 0x14185800f1186 0x54000802502a2 0xfcc0ec8b9e801f 0x12bc2138de91266) (w 0x3c48388c71122 0x400a8005004a 0x1444ed808a801f 0xbbc0ec8413145e)))) (q (q (q (w 0x1cf44c28e2303e6 0x126c58e82110516 0x1410a81b913f2 0xc9c4884011802a) (w 0xbbc0ec8413145e 0x1cf44c28e2303e6 0x126c58e82110516 0x1410a81b913f2)) (q (w 0x8540ba4029802a 0x3f7c4b4402d802a 0x4421384af07e6 0x143cd80a5002a) (w 0x4401489168023 0x42c05280050f36 0x25a2008c0150046 0xac016879b015a))) (q (q (w 0x42c00280110596 0x540008023001e 0x24cc3d880508023 0xbbc0ec8413145e) (w 0x1cf44c28e2303e6 0x126c58e82110516 0x1410a81b913f2 0x346dc4029802a)) (q (w 0x7cc1c781d9115a 0xa2c022873d130a 0x3f7c015882707e6 0x360a880150046) (w 0xbbc17b85f91159 0x353439e898508ee 0xa449c800d1266 0x24ca006c907000a)))))) (q (q (q (q (q (w 0x34165802b095e 0x42c0088907118e 0x540028023001e 0x1a440dc400d8002) (w 0x38e2007c015000a 0xc2c2138da101aa 0x18a008c0050f36 0x12a41fb84230e16)) (q (w 0x109c51d8a170f22 0xdd41b383990616 0x24ac49789390053 0x140088919120e) (w 0x46085800d001e 0x400a8023014e 0x179c62e808e8057 0x3e42016cca30356))) (q (q (w 0xb42fe86950d06 0x109c24d85d71916 0x540d580050616 0x245c0518548805b) (w 0xbe00d895b1142 0x241c4958029125d 0x14016802f0f36 0x4006802b0036)) (q (w 0x400a80230022 0x1424780ba8003 0x1934071400d802a 0x141858da10b7e) (w 0x42a000c001001a 0x3601181b90a26 0xb2008c0010031 0x1ffc0078ec3004a)))) (q (q (q (w 0x143f780230f36 0x3e0088001002a 0x1e6c3ff86910019 0x440078015000a) (w 0x2c52000c0010fde 0xaec68740058ae2 0x19e404d8ecc801b 0x4e41e480af0c42)) (q (w 0x3e00088db1dc2 0x36406980710a31 0xb7c02480210002 0x61c49c4011800e) (w 0x561f180391656 0xd9c4978b491c85 0x6341ec40198f36 0x646dd800f107e))) (q (q (w 0x39c45f6850f08ce 0x146c07382650222 0x2a47638285050e 0x2646dd82bb0c76) (w 0xb7c02480210002 0x22b411380148033 0x560108039030e 0x105c2b687390b1d)) (q (w 0x54483800f0b7e 0x8400e82df0092 0x240558cf302ce 0x1c16f8dbb0032) (w 0x3e00880010132 0x404c81690015 0x2646dd800f0017 0x3e00382df0002))))) (q (q (q (q (w 0x47648d691c09 0x440098cf28023 0x4764851b070e 0x1c16f80410c76) (w 0x16fa008c0010132 0xc2c309849b161e 0xbbc19d87311a9a 0x33cc113816705ba)) (q (w 0x2ac34b801d00e6 0xdec51180110012 0x3c16f80010132 0x2a007c021000e) (w 0x404c800f025a 0x2005c00705be 0x874365400f9d92 0x11b436689611fea))) (q (q (w 0x404c800f0042 0x3b343a68ff48023 0xc2c0c3849b0b7e 0xc5f640138002) (w 0x8400984670022 0xdec56e8099001e 0x134456f40038002 0x241c498821f06ea)) (q (w 0xd9c5a480210006 0x6c44f940038002 0x4600080991a0a 0x27c1ba85cb1049) (w 0xa1c10e8111061a 0xc00882bb14be 0x2b740008021008e 0x2c1b38b4906f6)))) (q (q (q (w 0x5a404c4011800e 0x404c80890002 0x61c5df40118022 0xc340b685be8027) (w 0xdec56e860f0026 0x7406c84270616 0x1c00080470012 0x44009c01b0016)) (q (w 0x560fe839a8023 0x24544b083b70e4d 0x662368af70aee 0x297c143803b0a8d) (w 0x423380190576 0x84023838d0e0e 0x6c75084268037 0x11c00080030212))) (q (q (w 0x3fac14585b88007 0x5a40be88df118a 0xd6429b401b8002 0x6415d86231fd6) (w 0x404c8ec908ce 0x109c03e899e8033 0x424098801b0032 0x11c764800302d2)) (q (w 0xcec36f80010132 0x1c008838d0e0e 0x342001c0130016 0x2003c01507e6) (w 0x2b3a001c00301b6 0xc00082c10356 0x460438d0e8017 0x12e405880af002d)))))))) (q (q (q (w 0x4e00180010372 0x7c0078d6b0215 0x183a00ac003026a 0x5e004800101b2) (w 0x560008099002a 0x5200cc0d30001 0x207200ac00101a6 0x1a42d5880b00a6)) (q (w 0x1824321401b8d36 0x76001851d037a 0x8400dc0090035 0x404c801f01a6) (w 0x4d4008401f802a 0x26400a801f0036 0x4600c80210002 0x5c00181270001))) (q (q (w 0x3641e740158032 0x3c0fe80090086 0x2644fa851b064a 0x3da00dc0150002) (w 0xdc6e082410266 0xecc6c18d05098a 0x3e001800f0216 0x846c180070215)) (q (w 0xc00880010132 0x3c0048159002a 0x404c801b0ee6 0x406980150022) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,115),(2,1139539913106628789),(3,136355616653498),(4,12886392921),(5,136905372786869),(6,1121523313090617497),(8,136354945564858),(9,9335174024610861916317),(10,1573045),(11,12886392988),(12,157),(14,16980394165),(16,1523798),(17,16711491698),(19,1135012671697158205),(24,12550856818),(26,5132053814285889537006069112758445),(53,9150666050924813647960),(60,34155844162791320274092061),(65,16107307096),(70,1121515066619011186),(76,1425561),(83,136901480063090),(87,1121515617918664857),(89,76473745605108581929427058),(133,98967590600818),(137,76171182126824896995754048),(141,134155586969714),(158,11878801468),(213,136905640812658),(220,1139547609687761010),(243,134705409581170),(266,139104933027954),(353,1080969475833340057),(473,132502896615563),(477,101167351881842),(498,12885655640),(526,138551351279704),(586,563012631691485213),(687,9298240006267967234218),(699,136345482371159),(755,16376160370),(840,1810520),(927,702641815480746012),(953,15705358563),(1047,837749804301860922),(1059,80273610948698),(1109,136351924822074),(1258,101167352111239),(1276,139104596893867),(1301,1134987379708313724),(1327,136901480038553),(1403,136355548889177),(1494,14832705692),(1744,16912711773),(1824,9187577558970179969199),(1849,76473561092630749182853276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076594 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x252c42e80791041 0x15dc2368af711aa 0x1aa007c0211156 0xf9424d8e730b96) (w 0x540088007001e 0x368400783e48023 0x406980070022 0x752003c00101b6)) (q (w 0x187c08d84ff0586 0x2340d582c10016 0x1c00080990006 0x3e00483e48017) (w 0x126c0098bad006a 0x26410a81b90bce 0x8c005810b0002 0x1072005c003000e))) (q (q (w 0x404c800d0012 0x2e00c800b000e 0x2bc3b986910009 0x29c046801d0012) (w 0x8542f3800b0002 0x20a002c003000e 0x74c00481f703ea 0x42c4fc80b30576)) (q (w 0x26410a85e7000a 0xc00380230002 0x125451540058016 0xeec39f882f108e) (w 0xc00082bb13aa 0xecc6d0800f0013 0x26401180150216 0x1c00280030002)))) (q (q (w 0x4f4089400b8032 0x5fc0f3855f03a6 0xaec0048a5f1c82 0x5408580010132) (w 0x2c00180070046 0x36840078005004e 0x36c00080d3000a 0xc01840058002)) (w 0x40698005002e 0x101b6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R u111 (R u80 (R u79 Z754 79) 80) 111)
  have u75 := (R u111 (R u80 (R u79 Z757 79) 80) 111)
  have u71 := (R u111 (R u80 (R u79 Z759 79) 80) 111)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3941,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1217,(R u48 Z2026 48),Z3084⟩,⟨⟨(R u1 Z424 1),Z4032,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2269,Z3392⟩,⟨⟨(R u82 Z903 82),Z4101,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1514,Z2630,Z3680⟩,⟨Z1053,Z1770,Z2804,Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1239,Z2088,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z521,Z4049,Z521,Z521⟩,Z1407,(R u48 Z2332 48),Z3493⟩,⟨⟨Z938,(R Z4119 u107 107),Z938,Z938⟩,Z1545,Z2671,Z3735⟩,⟨(R u18 Z1088 18),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3995 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1277,Z2140,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z628,Z4066,Z628,Z628⟩,Z1436,(R u48 Z2446 48),Z3574⟩,⟨⟨Z967,Z4144,Z967,Z967⟩,Z1659,(R (R Z2721 u55 55) u61 61),Z3771⟩,⟨Z1130,Z1888,(R (R Z2959 u123 123) u125 125),Z3903⟩⟩,⟨⟨⟨Z319,Z4015,Z319,Z319⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨⟨(R u80 Z815 80),(R Z4083 u109 109),(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R Z1471 u31 31) u61 61),Z2541,Z3615⟩,⟨⟨(R u82 Z1011 82),Z4160,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u98 Z1736 98),Z2767,Z3809⟩,⟨Z1188,(R u98 Z1948 98),Z2991,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2053,Z3089⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4036,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2275 u112 112),Z3422⟩,⟨⟨(R u82 Z910 82),(R Z4106 u103 103),(R u82 Z910 82),(R u82 Z910 82)⟩,Z1527,(R Z2644 u123 123),Z3688⟩,⟨Z1063,(R u34 Z1800 34),Z2872,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1251,(R (R Z2112 u107 107) u109 109),Z3194⟩,⟨⟨(R Z533 u15 15),(R Z4053 u103 103),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1420,(R u48 Z2341 48),Z3506⟩,⟨⟨Z949,(R Z4123 u107 107),Z949,Z949⟩,Z1552,Z2680,Z3741⟩,⟨(R u18 Z1095 18),(R u98 Z1839 98),Z2912,Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4003,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1285,(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z671,Z4071,Z671,Z671⟩,Z1440,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3579⟩,⟨⟨(R u18 Z974 18),Z4148,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2732,Z3786⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4019,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1328 82),(R u48 Z2224 48),Z3327⟩,⟨⟨Z830,Z4089,Z830,Z830⟩,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3619⟩,⟨⟨Z1025,Z4164,Z1025,Z1025⟩,(R u98 Z1742 98),Z2779,Z3817⟩,⟨Z1196,Z1965,Z2997,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3949 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1228,Z2064,(R Z3094 u59 59)⟩,⟨⟨Z489,(R Z4040 u109 109),Z489,Z489⟩,Z1398,Z2294,Z3437⟩,⟨⟨Z917,(R Z4110 u103 103),Z917,Z917⟩,Z1532,Z2652,Z3716⟩,⟨Z1070,(R u34 Z1811 34),(R Z2881 u55 55),Z3859⟩⟩,⟨⟨⟨Z159,Z3987,Z159,Z159⟩,Z1262,(R u34 Z2122 34),(R Z3199 u61 61)⟩,⟨⟨Z585,Z4058,Z585,Z585⟩,Z1425,(R u48 Z2345 48),Z3538⟩,⟨⟨Z953,(R Z4128 u109 109),Z953,Z953⟩,(R (R Z1629 u16 16) u31 31),Z2691,Z3758⟩,⟨(R u82 Z1109 82),Z1854,(R (R Z2933 u59 59) u61 61),Z3885⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z4007,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,(R u18 Z1290 18),(R u98 Z2161 98),(R u63 Z3268 63)⟩,⟨⟨(R Z722 u77 77),Z4075,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1446,Z2499,Z3593⟩,⟨⟨(R u18 Z985 18),Z4152,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2750 u119 119) u125 125),Z3792⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z1918 34),Z2969,Z3914⟩⟩,⟨⟨⟨(R u80 Z397 80),(R Z4023 u107 107),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1341,Z2233,Z3337⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4093,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1501,(R u98 (R u82 Z2587 82) 98),Z3635⟩,⟨Z1038,Z1752,Z2787,Z3829⟩,⟨Z1202,(R (R Z1984 u47 47) u55 55),Z3004,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3955,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1233,Z2077,Z3113⟩,⟨⟨(R Z510 u66 66),Z4045,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1402,(R (R Z2302 u47 47) u61 61),Z3456⟩,⟨⟨Z934,(R (R Z4114 u107 107) u109 109),Z934,Z934⟩,Z1536,Z2656,Z3722⟩,⟨Z1076,(R u34 Z1815 34),Z2898,Z3866⟩⟩,⟨⟨⟨Z187,Z3991,Z187,Z187⟩,Z1268,(R u34 Z2131 34),Z3221⟩,⟨⟨(R u80 Z610 80),Z4062,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1429,Z2375,Z3543⟩,⟨⟨Z963,(R Z4132 u109 109),Z963,Z963⟩,(R u80 Z1644 80),Z2697,Z3762⟩,⟨(R u82 Z1120 82),Z1867,Z2946,Z3899⟩⟩,⟨⟨⟨Z306,Z4011,Z306,Z306⟩,(R u18 Z1303 18),Z2174,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u80 (R u79 Z808 79) 80),(R Z4079 u103 103),(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,Z1455,Z2525,Z3602⟩,⟨⟨(R u82 Z999 82),Z4156,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u98 Z1730 98),Z2756,Z3803⟩,⟨Z1182,(R u98 Z1937 98),Z2978,Z3918⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4028,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2241 48),Z3359⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4097,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1508,(R (R Z2616 u55 55) u59 59),Z3642⟩,⟨Z1046,Z1765,Z2794,Z3833⟩,⟨Z1213,(R u48 Z2019 48),Z3015,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3942,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1218,(R u48 Z2028 48),Z3085⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2271 u107 107) u112 112),Z3395⟩,⟨⟨(R u82 Z906 82),Z4102,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1515,(R (R Z2641 u119 119) u123 123),Z3683⟩,⟨Z1057,(R (R Z1793 u103 103) u107 107),Z2805,Z3841⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,Z2089,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,Z1411,(R u48 Z2333 48),Z3495⟩,⟨⟨Z940,(R Z4120 u107 107),Z940,Z940⟩,Z1546,Z2673,Z3737⟩,⟨(R u18 Z1089 18),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3996 u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1280,(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z637,(R Z4067 u103 103),Z637,Z637⟩,Z1437,(R u48 (R Z2456 u47 47) 48),Z3575⟩,⟨⟨Z970,Z4145,Z970,Z970⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3773⟩,⟨Z1132,(R (R Z1900 u103 103) u109 109),(R (R Z2960 u123 123) u125 125),Z3905⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4016,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),Z3321⟩,⟨⟨(R u80 Z817 80),(R Z4084 u109 109),(R u80 Z817 80),(R u80 Z817 80)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3616⟩,⟨⟨(R u82 Z1012 82),Z4161,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u98 Z1737 98),Z2768,Z3810⟩,⟨Z1190,(R u98 Z1950 98),Z2992,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,Z2056,Z3091⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,Z1394,Z2281,Z3428⟩,⟨⟨(R u82 Z912 82),(R Z4107 u103 103),(R u82 Z912 82),(R u82 Z912 82)⟩,Z1528,(R (R Z2645 u119 119) u123 123),Z3697⟩,⟨Z1064,(R u34 Z1801 34),Z2875,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1254,(R (R Z2116 u107 107) u109 109),Z3195⟩,⟨⟨(R Z534 u15 15),(R Z4054 u107 107),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1421,(R u48 Z2342 48),Z3517⟩,⟨⟨Z950,(R Z4125 u109 109),Z950,Z950⟩,Z1606,Z2681,Z3745⟩,⟨(R u82 Z1103 82),(R u98 Z1841 98),Z2920,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1286,(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨⟨(R Z694 u16 16),Z4072,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1441,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3585⟩,⟨⟨(R u18 Z981 18),Z4149,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 (R u65 Z1689 65) 98),Z2733,Z3787⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z1911 34),Z2965,Z3911⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4020,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1329 82),(R u48 Z2228 48),Z3328⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4090,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3620⟩,⟨⟨Z1027,Z4165,Z1027,Z1027⟩,(R u98 (R Z1745 u66 66) 98),Z2781,Z3823⟩,⟨Z1197,(R (R Z1979 u47 47) u55 55),Z2998,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3950 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1229,Z2065,(R Z3096 u59 59)⟩,⟨⟨Z501,Z4042,Z501,Z501⟩,Z1399,(R (R Z2297 u47 47) u61 61),Z3439⟩,⟨⟨Z922,(R Z4111 u103 103),Z922,Z922⟩,Z1533,Z2653,Z3718⟩,⟨Z1072,(R u34 Z1812 34),(R Z2883 u55 55),Z3860⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3988,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1264,(R u34 Z2125 34),(R Z3200 u61 61)⟩,⟨⟨(R Z588 u16 16),Z4059,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1426,Z2348,Z3539⟩,⟨⟨Z960,(R Z4129 u109 109),Z960,Z960⟩,(R (R Z1630 u16 16) u31 31),Z2692,Z3759⟩,⟨(R u82 Z1113 82),Z1855,(R (R Z2934 u59 59) u61 61),Z3886⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4008,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1293 18),(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4076,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,Z1447,Z2511,Z3594⟩,⟨⟨(R u18 Z986 18),Z4153,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u34 Z1714 34),(R (R Z2752 u119 119) u125 125),Z3794⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z1922 34),Z2971,Z3915⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4024 u109 109),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1343,(R u48 Z2235 48),Z3339⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4094,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1502,Z2594,Z3637⟩,⟨Z1039,Z1754,Z2788,Z3830⟩,⟨Z1210,Z2011,Z3007,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3956,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1234,Z2080,Z3117⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1403,Z2329,Z3488⟩,⟨⟨Z935,(R Z4116 u107 107),Z935,Z935⟩,Z1539,Z2664,Z3724⟩,⟨(R u18 Z1081 18),(R u98 Z1826 98),Z2901,Z3868⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3992,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1271,(R u34 Z2132 34),Z3222⟩,⟨⟨(R Z615 u75 75),Z4063,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1430,(R (R Z2377 u109 109) u112 112),Z3553⟩,⟨⟨Z964,Z4141,Z964,Z964⟩,(R u80 Z1646 80),Z2699,Z3763⟩,⟨(R u82 Z1121 82),Z1868,Z2947,Z3900⟩⟩,⟨⟨⟨Z307,Z4012,Z307,Z307⟩,(R u18 Z1305 18),Z2179,(R u63 Z3273 63)⟩,⟨⟨(R u80 (R u79 Z809 79) 80),(R Z4080 u103 103),(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,Z1464,Z2537,Z3604⟩,⟨⟨(R u82 Z1000 82),Z4157,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u98 Z1731 98),Z2757,Z3805⟩,⟨Z1184,(R u98 Z1942 98),Z2986,Z3920⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4029,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2242 48),Z3378⟩,⟨⟨(R u18 Z890 18),Z4098,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1510,(R (R Z2619 u55 55) u59 59),Z3644⟩,⟨Z1048,Z1766,Z2795,Z3835⟩,⟨Z1214,(R u48 Z2020 48),Z3016,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3943,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1222,(R u48 Z2029 48),Z3086⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2272 u107 107) u112 112),Z3397⟩,⟨⟨(R u82 Z907 82),(R (R Z4103 u103 103) u107 107),(R u82 Z907 82),(R u82 Z907 82)⟩,Z1516,(R (R Z2642 u119 119) u123 123),Z3684⟩,⟨Z1058,(R (R Z1794 u103 103) u107 107),Z2859,Z3842⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1247,Z2100,(R Z3123 u128 128)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1412,Z2337,Z3496⟩,⟨⟨Z941,(R Z4121 u107 107),Z941,Z941⟩,Z1547,Z2678,Z3738⟩,⟨(R u18 Z1093 18),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3878⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3997 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1282,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z638,(R Z4068 u107 107),Z638,Z638⟩,Z1438,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3577⟩,⟨⟨(R u18 Z971 18),Z4146,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3774⟩,⟨Z1135,Z1905,(R (R Z2961 u123 123) u125 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4017,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),Z3324⟩,⟨⟨(R u80 Z820 80),Z4087,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1478,(R u34 (R u18 Z2557 18) 34),Z3617⟩,⟨⟨Z1021,Z4162,Z1021,Z1021⟩,(R u98 Z1739 98),Z2776,Z3813⟩,⟨Z1191,Z1959,Z2994,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,(R (R Z2058 u103 103) u112 112),(R Z3092 u59 59)⟩,⟨⟨Z472,(R Z4038 u103 103),Z472,Z472⟩,Z1395,Z2283,Z3430⟩,⟨⟨(R u82 Z914 82),(R Z4108 u103 103),(R u82 Z914 82),(R u82 Z914 82)⟩,Z1529,(R (R Z2646 u119 119) u123 123),Z3704⟩,⟨Z1065,(R u34 Z1802 34),Z2878,Z3854⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z3985,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,Z1259,Z2117,Z3196⟩,⟨⟨Z565,(R Z4055 u109 109),Z565,Z565⟩,Z1423,(R u48 Z2343 48),Z3524⟩,⟨⟨Z951,(R Z4126 u109 109),Z951,Z951⟩,Z1617,Z2682,Z3747⟩,⟨(R u82 Z1107 82),Z1850,Z2921,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4005,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1287,(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨⟨(R Z695 u16 16),Z4073,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1442,(R u48 (R Z2461 u16 16) 48),Z3589⟩,⟨⟨(R u18 Z983 18),Z4150,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2747 u119 119) u125 125),Z3789⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z1916 34),Z2966,Z3912⟩⟩,⟨⟨⟨(R u80 Z393 80),Z4021,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u82 Z1332 82),(R u48 Z2229 48),Z3333⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4091,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3632⟩,⟨⟨Z1032,Z4166,Z1032,Z1032⟩,Z1746,Z2782,Z3826⟩,⟨Z1199,(R (R Z1982 u47 47) u55 55),Z3001,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3951 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1231,Z2067,Z3111⟩,⟨⟨(R Z507 u66 66),Z4043,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1400,(R (R Z2299 u47 47) u61 61),Z3445⟩,⟨⟨Z924,(R Z4112 u103 103),Z924,Z924⟩,Z1534,Z2654,Z3719⟩,⟨Z1074,(R u34 Z1813 34),(R Z2884 u55 55),Z3861⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,Z1265,(R u34 Z2126 34),(R Z3201 u61 61)⟩,⟨⟨(R Z590 u16 16),Z4060,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1427,Z2354,Z3540⟩,⟨⟨Z961,(R Z4130 u109 109),Z961,Z961⟩,(R (R Z1631 u16 16) u31 31),Z2693,Z3760⟩,⟨(R u82 Z1114 82),Z1860,(R (R Z2935 u59 59) u61 61),Z3895⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1297 18),Z2166,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u80 (R u79 Z805 79) 80),Z4077,(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,Z1452,Z2512,Z3595⟩,⟨⟨(R u82 Z997 82),Z4154,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u34 Z1715 34),Z2753,Z3799⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z1932 98),Z2972,Z3916⟩⟩,⟨⟨⟨Z406,Z4026,Z406,Z406⟩,Z1344,(R u48 Z2236 48),Z3341⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4095,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1503,Z2598,Z3639⟩,⟨Z1043,Z1763,Z2789,Z3831⟩,⟨Z1211,(R u48 Z2013 48),Z3010,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3957,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z516,Z4047,Z516,Z516⟩,Z1404,(R u48 Z2330 48),Z3489⟩,⟨⟨Z936,(R Z4117 u107 107),Z936,Z936⟩,Z1541,Z2665,Z3726⟩,⟨(R u18 Z1083 18),(R u98 Z1827 98),Z2904,Z3873⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3993 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1273,(R u34 Z2134 34),Z3223⟩,⟨⟨Z624,Z4064,Z624,Z624⟩,Z1432,(R (R Z2378 u109 109) u112 112),Z3559⟩,⟨⟨Z965,Z4142,Z965,Z965⟩,(R u80 Z1649 80),Z2700,Z3764⟩,⟨Z1126,Z1872,Z2948,Z3901⟩⟩,⟨⟨⟨Z310,Z4013,Z310,Z310⟩,(R u18 Z1306 18),Z2185,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u80 (R u79 Z811 79) 80),(R Z4081 u107 107),(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,(R (R Z1469 u31 31) u61 61),Z2538,Z3613⟩,⟨⟨(R u82 Z1007 82),Z4158,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u98 Z1732 98),Z2761,Z3806⟩,⟨Z1185,(R u98 Z1943 98),Z2989,Z3921⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4030,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3382⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4099,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1512,(R (R Z2620 u55 55) u59 59),Z3651⟩,⟨Z1051,Z1768,Z2799,Z3837⟩,⟨Z1215,Z2021,Z3017,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1223,(R u48 Z2031 48),Z3087⟩,⟨⟨(R u65 Z452 65),Z4035,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2274 u107 107) u112 112),Z3399⟩,⟨⟨(R u82 Z909 82),(R (R Z4104 u103 103) u109 109),(R u82 Z909 82),(R u82 Z909 82)⟩,Z1525,(R Z2643 u119 119),Z3686⟩,⟨Z1059,Z1799,Z2870,Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1248,(R (R Z2111 u107 107) u109 109),Z3177⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,Z1413,Z2339,Z3498⟩,⟨⟨Z948,(R Z4122 u107 107),Z948,Z948⟩,Z1551,Z2679,Z3739⟩,⟨(R u18 Z1094 18),(R u98 Z1838 98),(R Z2911 u128 128),Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3998 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1283,(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨⟨(R Z639 u15 15),(R Z4069 u109 109),(R Z639 u15 15),(R Z639 u15 15)⟩,Z1439,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3578⟩,⟨⟨(R u18 Z972 18),Z4147,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3784⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z1906 34),(R Z2962 u123 123),(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z353,Z4018,Z353,Z353⟩,(R u82 Z1325 82),Z2223,Z3325⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4088,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3618⟩,⟨⟨Z1023,Z4163,Z1023,Z1023⟩,(R u98 Z1740 98),Z2778,Z3816⟩,⟨Z1192,Z1962,Z2995,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3948,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1227,(R (R Z2059 u103 103) u112 112),(R Z3093 u59 59)⟩,⟨⟨Z488,(R Z4039 u107 107),Z488,Z488⟩,Z1397,Z2285,Z3432⟩,⟨⟨(R u82 (R Z916 u66 66) 82),(R Z4109 u103 103),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1530,Z2647,Z3710⟩,⟨Z1069,(R u34 Z1810 34),(R Z2880 u55 55),Z3858⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,Z1260,(R u34 Z2119 34),(R Z3198 u61 61)⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,Z1424,(R u48 Z2344 48),Z3536⟩,⟨⟨Z952,(R Z4127 u109 109),Z952,Z952⟩,(R Z1628 u31 31),Z2690,Z3756⟩,⟨(R u82 Z1108 82),Z1852,Z2922,Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1288,(R u98 Z2160 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u80 Z713 80),Z4074,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1444,Z2488,Z3591⟩,⟨⟨(R u18 Z984 18),Z4151,(R u18 Z984 18),(R u18 Z984 18)⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2748 u119 119) u125 125),Z3791⟩,⟨Z1156,(R u34 Z1917 34),Z2968,Z3913⟩⟩,⟨⟨⟨(R u80 Z396 80),(R Z4022 u103 103),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1337,(R u48 Z2230 48),Z3335⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4092,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1500,(R u98 (R u82 Z2586 82) 98),Z3633⟩,⟨⟨Z1037,Z4167,Z1037,Z1037⟩,Z1751,Z2783,Z3828⟩,⟨Z1200,(R (R Z1983 u47 47) u55 55),Z3003,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1232,Z2076,Z3112⟩,⟨⟨(R Z509 u66 66),Z4044,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1401,(R (R Z2300 u47 47) u61 61),Z3451⟩,⟨⟨Z926,(R Z4113 u103 103),Z926,Z926⟩,Z1535,Z2655,Z3721⟩,⟨Z1075,(R u34 Z1814 34),Z2897,Z3863⟩⟩,⟨⟨⟨Z173,Z3990,Z173,Z173⟩,Z1267,(R u34 Z2128 34),Z3220⟩,⟨⟨(R u80 Z604 80),Z4061,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1428,Z2374,Z3542⟩,⟨⟨Z962,(R Z4131 u109 109),Z962,Z962⟩,Z1643,Z2696,Z3761⟩,⟨(R u82 Z1115 82),Z1866,(R (R Z2938 u59 59) u61 61),Z3896⟩⟩,⟨⟨⟨Z303,Z4010,Z303,Z303⟩,(R u18 Z1299 18),Z2172,(R u63 Z3271 63)⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4078,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,Z1453,Z2513,Z3596⟩,⟨⟨(R u82 Z998 82),Z4155,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u34 (R Z1729 u2 2) 34),Z2755,Z3800⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z1936 98),Z2977,Z3917⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4027,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1349,(R u48 Z2240 48),Z3357⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4096,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1504,(R (R Z2615 u55 55) u59 59),Z3641⟩,⟨Z1044,Z1764,Z2793,Z3832⟩,⟨Z1212,(R u48 Z2016 48),Z3013,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3958,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z520,Z4048,Z520,Z520⟩,Z1406,(R u48 Z2331 48),Z3491⟩,⟨⟨Z937,(R Z4118 u107 107),Z937,Z937⟩,Z1542,Z2670,Z3733⟩,⟨(R u18 Z1087 18),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3874⟩⟩,⟨⟨⟨Z194,(R Z3994 u103 103),Z194,Z194⟩,Z1274,(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z626,Z4065,Z626,Z626⟩,Z1433,(R (R Z2379 u109 109) u112 112),Z3572⟩,⟨⟨Z966,Z4143,Z966,Z966⟩,(R (R Z1654 u95 95) u128 128),Z2707,Z3765⟩,⟨Z1129,Z1877,Z2958,Z3902⟩⟩,⟨⟨⟨Z316,Z4014,Z316,Z316⟩,(R u82 Z1316 82),(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨⟨(R u80 Z814 80),(R Z4082 u107 107),(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R Z1470 u31 31) u61 61),Z2539,Z3614⟩,⟨⟨(R u82 Z1009 82),Z4159,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 Z1735 98),Z2762,Z3808⟩,⟨Z1187,(R u98 Z1944 98),Z2990,Z3922⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4031,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3390⟩,⟨⟨(R u82 Z902 82),Z4100,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1513,Z2624,Z3661⟩,⟨Z1052,Z1769,Z2802,Z3839⟩,⟨Z1216,(R u48 Z2025 48),Z3071,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

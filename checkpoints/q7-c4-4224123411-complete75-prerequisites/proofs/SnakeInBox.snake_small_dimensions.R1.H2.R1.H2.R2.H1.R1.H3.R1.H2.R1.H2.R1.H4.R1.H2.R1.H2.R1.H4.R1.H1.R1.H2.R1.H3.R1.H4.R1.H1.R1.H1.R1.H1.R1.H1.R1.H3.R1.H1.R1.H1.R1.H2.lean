import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2570460 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288703019) (lf 6241820755) (lf 3227941)) (node (lf 11745222791) (lf 1482901) (lf 999920078253867162) (lf 3318163)) (node (lf 119307280490633) (lf 106115557187765) (lf 59930564976683) (lf 119858981978166)) (node (lf 1482921) (lf 7181262859) (lf 136905641320629) (lf 1482921))) (node (node (lf 11208302727) (lf 1360113478899384334) (lf 48934106488855) (lf 3309875)) (node (lf 3422773267) (lf 16711606453) (lf 121510263619740) (lf 3457387)) (node (lf 120407060603027) (lf 12953559201) (lf 62129722712141) (lf 128655746220096)) (node (lf 100616656707719) (lf 7315628109) (lf 17249018089) (lf 100616656707719))) (node (node (lf 2885804043) (lf 11216124835161333661736) (lf 972895731106496662) (lf 3506497)) (node (lf 954862087250813074) (lf 1116992775226982552) (lf 1612345848116297766) (lf 3449251)) (node (lf 103914386186389) (lf 6912925767) (lf 13577380161132188794928) (lf 131956831289446)) (node (lf 11342766217) (lf 183623811121166) (lf 8658034753) (lf 11342766217))) (node (node (lf 11610988683) (lf 133603213631667) (lf 977398781112287384) (lf 3490127)) (node (lf 100615582834823) (lf 103366643761306) (lf 66528037642313) (lf 105563317338136)) (node (lf 157232310468630) (lf 7047159881) (lf 134706483716275) (lf 157232310468630)) (node (lf 102816082665643) (lf 63228026183699) (lf 3482023) (lf 102816082665643)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 14564368595) (lf 3162407)) (node (lf 14027071625) (lf 1499191) (lf 1810525) (lf 3309923)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 1630362445917274154) (lf 131953610063926)) (node (lf 30239724216359) (lf 120410282221707) (lf 136355885252788) (lf 30239724216359))) (node (node (lf 13355835527) (lf 11745444006) (lf 1540279456911376406) (lf 3473719)) (node (lf 12013707411) (lf 12282306713) (lf 63229100089443) (lf 3375473)) (node (lf 120409073868947) (lf 140750441906336) (lf 7584194605) (lf 1753174)) (node (lf 127005875364007) (lf 13758980237) (lf 1711438234930479196) (lf 127005875364007))) (node (node (lf 5033517067) (lf 63225878454323) (lf 66526426882133) (lf 3227973)) (node (lf 1677910023) (lf 33539064487963) (lf 128108608413863) (lf 3375485)) (node (lf 121508719730837) (lf 127008023060679) (lf 132506990739664) (lf 133057014022256)) (node (lf 15637749897) (lf 7583965257) (lf 17248952513) (lf 15637749897))) (node (node (lf 13758734477) (lf 1089971177462849682) (lf 51133398278171) (lf 3162451)) (node (lf 118209782145159) (lf 35738222026805) (lf 136905372803303) (lf 131951596797976)) (node (lf 1318945) (lf 13490512009) (lf 134156727894194) (lf 1318945)) (node (lf 129205167038635) (lf 120410953392339) (lf 3211543) (lf 129205167038635)))) (node (node (node (lf 1006706695) (lf 12684992653) (lf 14832836821) (lf 3244331)) (node (lf 114359947870348) (lf 170427993604118) (lf 6241820701) (lf 3539303)) (node (lf 50031738724379) (lf 851282596235411612) (lf 129758144512202) (lf 1523770)) (node (lf 56628540203047) (lf 119860459298954) (lf 1693423836756607064) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 35737416622125) (lf 122610110881991) (lf 3391803)) (node (lf 12013756563) (lf 16711688373) (lf 133606435250403) (lf 3391859)) (node (lf 981886983818403978) (lf 1679561) (lf 130307900154029) (lf 131956025983066)) (node (lf 1035927981531660455) (lf 15906611405) (lf 3129472) (lf 1035927981531660455))) (node (node (lf 10403045515) (lf 11289668611578937106450) (lf 66526426767385) (lf 3342663)) (node (lf 3691175955) (lf 1414163272303001626) (lf 127558852591782) (lf 3383707)) (node (lf 8117414157133615939732) (lf 117661167575174) (lf 1990771) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 131955422757064) (lf 3195139) (lf 58827831877675))) (node (node (lf 3154239499) (lf 7852171315) (lf 1558295504352788506) (lf 3490135)) (node (lf 48930482233367) (lf 4094124085) (lf 136904835915945) (lf 119857237147676)) (node (lf 1297071879269613592) (lf 15638143177) (lf 8121131123) (lf 1297071879269613592)) (node (lf 129204361715851) (lf 133605361377491) (lf 3408159) (lf 129204361715851)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 16443416725) (lf 3178801)) (node (lf 1812111379) (lf 100617327796375) (lf 121510733389981) (lf 3342697)) (node (lf 6107127819) (lf 1441222253865304112) (lf 1062978719843958954) (lf 117660629778496)) (node (lf 10847144912192706764806) (lf 5436448843) (lf 136905641238745) (lf 10847144912192706764806))) (node (node (lf 13490266249) (lf 62126769446959) (lf 118211661586583) (lf 3350935)) (node (lf 86321931657363) (lf 16711688345) (lf 1892455) (lf 3342709)) (node (lf 51129505521691) (lf 1630279) (lf 131957301805228) (lf 1966192)) (node (lf 3288670247) (lf 5436432399) (lf 1056889) (lf 3288670247))) (node (node (lf 13624369291) (lf 133602945179827) (lf 136903762043081) (lf 3359055)) (node (lf 5838921751) (lf 103916399583387) (lf 62129454243913) (lf 3506559)) (node (lf 2214813719) (lf 5973286983) (lf 1666395641519816754) (lf 2214813719)) (node (lf 58827831861259) (lf 63228026200147) (lf 3293443) (lf 58827831861259))) (node (node (lf 122887) (lf 12685058227) (lf 122610245066907) (lf 3391835)) (node (lf 10268893333) (lf 4362575917) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 12953329817) (lf 1663051) (lf 8121131093) (lf 12953329817)) (node (lf 1053937981860438154) (lf 981902380739747986) (lf 3522847) (lf 1053937981860438154))))) (node (node (node (node (lf 155655) (lf 4094009387) (lf 7852433491) (lf 3260709)) (node (lf 95667109314694) (lf 2007221) (lf 999920078253801626) (lf 3514795)) (node (lf 14563877013) (lf 106115557187757) (lf 58830516477995) (lf 1490998)) (node (lf 1482925) (lf 58829979607051) (lf 134706483601589) (lf 1482925))) (node (node (lf 13355786375) (lf 1360112928808026126) (lf 47834326425623) (lf 3359031)) (node (lf 5570256915) (lf 12953510057) (lf 14967070935) (lf 3539307)) (node (lf 102814874558603) (lf 17248559293) (lf 7315742797) (lf 131954281152576)) (node (lf 127005875314855) (lf 14027432139) (lf 16712016089) (lf 127005875314855))) (node (node (lf 5033287691) (lf 1466419) (lf 999917878962077846) (lf 3522881)) (node (lf 954862087519248530) (lf 1116998272785121432) (lf 1612345848116068390) (lf 3539321)) (node (lf 103914386186381) (lf 5839052807) (lf 132507057856721) (lf 136354877866086)) (node (lf 15637749927) (lf 183623408467982) (lf 8657969217) (lf 15637749927))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 1117012018828214424) (lf 3539279)) (node (lf 118207768879239) (lf 846779546229620890) (lf 66528037642281) (lf 117657945423896)) (node (lf 157232310468622) (lf 14027399367) (lf 134706483585203) (lf 157232310468622)) (node (lf 96218878664843) (lf 12470404365078758055954) (lf 3514795) (lf 96218878664843)))) (node (node (node (lf 1204363) (lf 12684992683) (lf 14832804051) (lf 3211559)) (node (lf 87970460827784) (lf 30239992635415) (lf 6241869909) (lf 3342691)) (node (lf 1269787) (lf 106115557138589) (lf 1630361895557480490) (lf 136351656640566)) (node (lf 56628003282983) (lf 129206375243915) (lf 2039929) (lf 56628003282983))) (node (node (lf 11208417415) (lf 11745443982) (lf 1540278906820018198) (lf 3506487)) (node (lf 10403111059) (lf 16711606441) (lf 194620672491619) (lf 3457393)) (node (lf 120409073868939) (lf 630857) (lf 13429734148749316948012) (lf 1785946)) (node (lf 127005338427527) (lf 14832771277) (lf 1711438234930479164) (lf 127005338427527))) (node (node (lf 10403029131) (lf 32439284424723) (lf 66526426882121) (lf 3293509)) (node (lf 3691192343) (lf 33539064422427) (lf 127008828350631) (lf 3391869)) (node (lf 121508719730829) (lf 118210990497927) (lf 140753663525072) (lf 136355548954736)) (node (lf 1400875) (lf 1513271052884082760) (lf 141303889133760) (lf 1400875))) (node (node (lf 112711552966797) (lf 1089973376486105234) (lf 1558296054712647754) (lf 3293523)) (node (lf 819738705199775878) (lf 35738222026797) (lf 132506789404873) (lf 136349643374616)) (node (lf 2214830105) (lf 14564335817) (lf 134156727763122) (lf 2214830105)) (node (lf 129204227498123) (lf 133605092925651) (lf 3490073) (lf 129204227498123)))) (node (node (node (lf 1543626759) (lf 15906349229) (lf 16443449557) (lf 3309867)) (node (lf 114359947870344) (lf 1396146124410372118) (lf 6241755165) (lf 3178857)) (node (lf 3959644179) (lf 864795044384964764) (lf 129758144512170) (lf 126456320278586)) (node (lf 56628003266567) (lf 128656552321162) (lf 1693423836756508760) (lf 56628003266567))) (node (node (lf 10268778631) (lf 62125695688749) (lf 119311441649815) (lf 3473723)) (node (lf 14161240211) (lf 16711590041) (lf 15705358563) (lf 3424627)) (node (lf 981886983751221386) (lf 1745097) (lf 132507057627309) (lf 136354072559706)) (node (lf 1035923583082487942) (lf 14832738445) (lf 2105567) (lf 1035923583082487942))) (node (node (lf 11476787339) (lf 11289920813158069854226) (lf 12691900403601361141784) (lf 3244363)) (node (lf 5838659603) (lf 1414163272302936090) (lf 127008761233574) (lf 3408255)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 64329148424243) (lf 8117414157133615939724)) (node (lf 32438747488267) (lf 1728595) (lf 3227907) (lf 32438747488267))) (node (node (lf 122891) (lf 4094074901) (lf 122610379350219) (lf 3539287)) (node (lf 10330573015638421454868) (lf 4094124077) (lf 136905372803273) (lf 1277980)) (node (lf 10805813401) (lf 14564270217) (lf 66528306159669) (lf 10805813401)) (node (lf 129205167022219) (lf 120410953375891) (lf 3440927) (lf 129205167022219)))) (node (node (node (lf 4764917767) (lf 26941189316623) (lf 1761367) (lf 3211569)) (node (lf 1812127763) (lf 100617260679318) (lf 121510666338508) (lf 3359083)) (node (lf 6107389979) (lf 1441222253865304096) (lf 129207784521898) (lf 119859653066816)) (node (lf 100617059377319) (lf 6241755211) (lf 16712114409) (lf 100617059377319))) (node (node (lf 900812294652502150) (lf 62126769446957) (lf 122609976533143) (lf 3375425)) (node (lf 117108257235091) (lf 16711491737) (lf 57731273482279) (lf 3252619)) (node (lf 51131384569883) (lf 5839069255) (lf 1974385) (lf 1982578)) (node (lf 3288670217) (lf 5033746447) (lf 1056881) (lf 3288670217))) (node (node (lf 13624500363) (lf 102816485367955) (lf 119311441666201) (lf 3408207)) (node (lf 84023517546404981246148614) (lf 102816351084699) (lf 62129454243881) (lf 3539327)) (node (lf 2214813711) (lf 7047028807) (lf 1666395641519685682) (lf 2214813711)) (node (lf 10994520702001000833034) (lf 63228026216531) (lf 3326211) (lf 10994520702001000833034))) (node (node (lf 3154239495) (lf 12148170901) (lf 122610245001371) (lf 3473755)) (node (lf 10268893321) (lf 4362575901) (lf 1117020816129196200) (lf 1425454)) (node (lf 105563922071704) (lf 6107537483) (lf 8121131061) (lf 105563922071704)) (node (lf 1053944578930204810) (lf 1089988771796639890) (lf 3277089) (lf 1053944578930204810))))) (node (node (node (node (lf 141838208024582) (lf 7315234859) (lf 6241853525) (lf 3309861)) (node (lf 10805698701) (lf 16443220149) (lf 990912328639266970) (lf 3162467)) (node (lf 14563942553) (lf 106115557187741) (lf 1630362445917470794) (lf 126456051843126)) (node (lf 12081004712) (lf 12175328519691929477130) (lf 136905641074869) (lf 12081004712))) (node (node (lf 10134610055) (lf 96218744414351) (lf 1540279456911474758) (lf 3408183)) (node (lf 5570453523) (lf 12953510041) (lf 14967062742) (lf 3244397)) (node (lf 120407060603019) (lf 141300197728417) (lf 7315742765) (lf 136352327729216)) (node (lf 127004935774343) (lf 14832738507) (lf 1153058410180968664) (lf 127004935774343))) (node (node (lf 2885902347) (lf 32439284441139) (lf 999917328870719638) (lf 3547567)) (node (lf 1237015) (lf 1531963) (lf 1612345298024710182) (lf 3187075)) (node (lf 121508719730843) (lf 6912794631) (lf 1153054011597586640) (lf 131957099724906)) (node (lf 1384585) (lf 1712209) (lf 17249018097) (lf 1384585))) (node (node (lf 11611119757) (lf 133603213598867) (lf 1794139) (lf 3244369)) (node (lf 118209782161559) (lf 102816283967642) (lf 13282160193960348811304) (lf 1245208)) (node (lf 157232310435854) (lf 14564270279) (lf 133605898215603) (lf 157232310435854)) (node (lf 129204361732267) (lf 12470512451469814947858) (lf 3547567) (lf 129204361732267)))) (node (node (node (lf 9799024774) (lf 11611234445) (lf 16443416787) (lf 3309863)) (node (lf 936836692953890952) (lf 170427993702438) (lf 6241869901) (lf 3424615)) (node (lf 3959660571) (lf 106115557073053) (lf 130307900334251) (lf 105565599039546)) (node (lf 56628540153895) (lf 129207314768011) (lf 13872528070710125199448) (lf 56628540153895))) (node (node (lf 13355901063) (lf 11745411214) (lf 122610110882003) (lf 3522871)) (node (lf 12013723795) (lf 16711606425) (lf 194621209362531) (lf 3482023)) (node (lf 981870491076804746) (lf 696397) (lf 132507057873101) (lf 126458467762266)) (node (lf 127005875298439) (lf 15906513101) (lf 1711438234930348092) (lf 127005875298439))) (node (node (lf 11476770955) (lf 63225878470707) (lf 66526426882073) (lf 3342661)) (node (lf 5838675991) (lf 32439015923739) (lf 127558852821190) (lf 3416479)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 140753663492304) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 16174948557) (lf 3162371) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 1482805) (lf 1558296054712647706) (lf 3342675)) (node (lf 963870385950048390) (lf 35738222026781) (lf 132506789404841) (lf 102265050841116)) (node (lf 4362346525) (lf 15638077641) (lf 133605831098546) (lf 4362346525)) (node (lf 102816082649227) (lf 118211795902611) (lf 3244315) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 15906218125) (lf 16443482325) (lf 3457327)) (node (lf 114359947853960) (lf 12282388647) (lf 12839352759550854397980) (lf 3211625)) (node (lf 6107127827) (lf 1581121) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 56628540137479) (lf 128657491845258) (lf 141303956283609) (lf 56628540137479))) (node (node (lf 11342651529) (lf 35737416622121) (lf 122609976631495) (lf 3506491)) (node (lf 14161436819) (lf 12953395353) (lf 16242229475) (lf 3539315)) (node (lf 1286173) (lf 1745101) (lf 131957302051020) (lf 1884262)) (node (lf 1035927981128999046) (lf 15906480269) (lf 2097374) (lf 1035927981128999046))) (node (node (lf 13624270987) (lf 11289920815357093109778) (lf 136903762043093) (lf 3293515)) (node (lf 3691175943) (lf 1414162721943142426) (lf 1908841) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1646665) (lf 63228563054643) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 50033618231379) (lf 3260675) (lf 58827831894059))) (node (node (lf 3154239499) (lf 7852236853) (lf 121510733439179) (lf 3342681)) (node (lf 10330573015638421454856) (lf 4094124061) (lf 136905372803241) (lf 126454307012636)) (node (lf 106113677893785) (lf 15638012041) (lf 7852679253) (lf 106113677893785)) (node (lf 837765199746654346) (lf 133605092909203) (lf 3473695) (lf 837765199746654346)))) (node (node (node (lf 9597689991) (lf 1360113478899417126) (lf 48934106587207) (lf 3162419)) (node (lf 3422740499) (lf 12953510069) (lf 121510666338460) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 11806492703664571285536) (lf 1941613) (lf 1572928)) (node (lf 96218610196615) (lf 6241787981) (lf 16712114393) (lf 96218610196615))) (node (node (lf 1138699) (lf 62126769446953) (lf 999917878962176198) (lf 3408193)) (node (lf 99516339658901) (lf 864791196094234776) (lf 56631493189671) (lf 3375481)) (node (lf 103914654638235) (lf 6912811079) (lf 13577380161132188991568) (lf 2031736)) (node (lf 7046832169) (lf 183623811153990) (lf 1056833) (lf 7046832169))) (node (node (lf 7453250302387237781643) (lf 133603213615283) (lf 136903762043033) (lf 3440975)) (node (lf 100615582834835) (lf 103366643826858) (lf 66527500755017) (lf 85772107743256)) (node (lf 2214780943) (lf 5973352521) (lf 1666395090623021106) (lf 2214780943)) (node (lf 10994736874783114616842) (lf 50033618214931) (lf 3350935) (lf 10994736874783114616842))) (node (node (lf 385039) (lf 16443154611) (lf 999920078253867210) (lf 3490139)) (node (lf 119307280507017) (lf 4094074909) (lf 1117024664621220008) (lf 105565330604086)) (node (lf 160532187676712) (lf 7181393995) (lf 13724918087124272185396) (lf 160532187676712)) (node (lf 1053944579064422538) (lf 1089990970819895442) (lf 3178789) (lf 1053944579064422538))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 7852499029) (lf 3326245)) (node (lf 14027071631) (lf 16443154581) (lf 999919527894007962) (lf 3228003)) (node (lf 14563877001) (lf 103916399665309) (lf 1630362445917470762) (lf 128655075131446)) (node (lf 1368103) (lf 129207314784459) (lf 134706416484532) (lf 1368103))) (node (node (lf 11208351879) (lf 96218677297294) (lf 1540279456911474710) (lf 3424567)) (node (lf 10403094675) (lf 16711688375) (lf 1859683) (lf 3285391)) (node (lf 120409073885339) (lf 17248559265) (lf 7584194637) (lf 119861129461846)) (node (lf 100617059360903) (lf 15906480331) (lf 7852630109) (lf 100617059360903))) (node (node (lf 5033385995) (lf 63225610018867) (lf 1777753) (lf 3178821)) (node (lf 1677910035) (lf 33539064487979) (lf 128108608643239) (lf 3219847)) (node (lf 121508719763613) (lf 12027736550504451858438) (lf 140753663525096) (lf 136355146301546)) (node (lf 1908905) (lf 7583965261) (lf 17249018049) (lf 1908905))) (node (node (lf 13758603405) (lf 837769598330101906) (lf 51133398278219) (lf 3342673)) (node (lf 118209782145171) (lf 1548349) (lf 13282196226605859799080) (lf 126454038577176)) (node (lf 157231907782670) (lf 15638012103) (lf 134156727894226) (lf 157231907782670)) (node (lf 102815948431499) (lf 12470512453668838203410) (lf 3383707) (lf 102815948431499)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 14295916693) (lf 3162411)) (node (lf 114358739894408) (lf 170427993702422) (lf 6241869853) (lf 3457383)) (node (lf 6107144219) (lf 864795044787683500) (lf 129207851638955) (lf 119859250413626)) (node (lf 30239724199943) (lf 128657491853515) (lf 1693423836756607080) (lf 30239724199943))) (node (node (lf 13356032135) (lf 96218677297294) (lf 119311441748167) (lf 3359035)) (node (lf 14161207443) (lf 12953493657) (lf 194621209395299) (lf 3539313)) (node (lf 981886983818403986) (lf 178126521466952) (lf 132507057873069) (lf 128657491050586)) (node (lf 819750800968704134) (lf 14027432077) (lf 1711438234393477180) (lf 819750800968704134))) (node (node (lf 13624254603) (lf 63225610002451) (lf 66526426865689) (lf 3293511)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 127558852821158) (lf 3359103)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 1153054011597586640) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 16174948553) (lf 3187075) (lf 58827026571307))) (node (node (lf 1171471) (lf 4094074931) (lf 1558296054712582170) (lf 3424599)) (node (lf 1253401) (lf 4362575931) (lf 136904835915977) (lf 105563585773596)) (node (lf 4362346521) (lf 14027399305) (lf 2007157) (lf 4362346521)) (node (lf 129205167055019) (lf 133605361361107) (lf 3359007) (lf 129205167055019)))) (node (node (node (lf 4764852231) (lf 1062952877763674252) (lf 14832803989) (lf 3522863)) (node (lf 1204243) (lf 12282388631) (lf 121510733455517) (lf 3309929)) (node (lf 3959644171) (lf 35738221944865) (lf 129758144315562) (lf 131953878499386)) (node (lf 10847144907794660253702) (lf 1679437) (lf 17249018101) (lf 10847144907794660253702))) (node (node (lf 13490135177) (lf 62125695688745) (lf 122609976631447) (lf 3522875)) (node (lf 7748434236364146507923) (lf 16711688361) (lf 16242262243) (lf 3309941)) (node (lf 33537319477275) (lf 14228750536) (lf 130307833036972) (lf 1917034)) (node (lf 1384489) (lf 8707854109071898132620) (lf 2105473) (lf 1384489))) (node (node (lf 11476885643) (lf 102816619602099) (lf 119311441764505) (lf 3342667)) (node (lf 5838659591) (lf 103916399648939) (lf 66528037642343) (lf 3473791)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 1666395641519816786) (lf 8117414157133615890572)) (node (lf 58827026554891) (lf 63227757764691) (lf 3285391) (lf 58827026554891))) (node (node (lf 3154239495) (lf 1482931) (lf 122610245066955) (lf 3359067)) (node (lf 84122774184073) (lf 4362575925) (lf 132506789159081) (lf 131951865233436)) (node (lf 12953329821) (lf 8560262142083443769480) (lf 7852679221) (lf 12953329821)) (node (lf 1053944579064430763) (lf 133605361344659) (lf 3490079) (lf 1053944579064430763)))) (node (node (node (lf 10134560903) (lf 1360113478899417102) (lf 48934106587159) (lf 3277107)) (node (lf 5570224147) (lf 12282405017) (lf 121510666272924) (lf 3441003)) (node (lf 102814874558611) (lf 1441222253865205792) (lf 7584194667) (lf 126456722931776)) (node (lf 127005338443943) (lf 7315529805) (lf 141303956185305) (lf 127005338443943))) (node (node (lf 1812062219) (lf 11216124826914795126824) (lf 999917878962176150) (lf 3473729)) (node (lf 117108525703317) (lf 1116998272919437480) (lf 1612345848116297798) (lf 3424633)) (node (lf 121506840682651) (lf 56630687899719) (lf 13577380161132188991536) (lf 128658296356966)) (node (lf 1384615) (lf 183623811153934) (lf 8658034801) (lf 1384615))) (node (node (lf 10537246859) (lf 102816619585683) (lf 136903762026649) (lf 3457359)) (node (lf 118207768879251) (lf 103366643826842) (lf 66527500754985) (lf 100065759117336)) (node (lf 1812127759) (lf 7047094345) (lf 134706483716307) (lf 1812127759)) (node (lf 10994736881380184383498) (lf 63227757748243) (lf 3449251) (lf 10994736881380184383498))) (node (node (lf 11745222795) (lf 1548469) (lf 8191345281055680184474) (lf 3244381)) (node (lf 10268876937) (lf 4094009373) (lf 1925227) (lf 117659958689846)) (node (lf 1417385) (lf 6107521035) (lf 136905641320661) (lf 1417385)) (node (lf 1417261) (lf 5973385299) (lf 3195173) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ba3a6c36b066d 0x1d3e31d85ef8da2 0x135c39e475182c2 0x1b4431d47538e6a) (w 0x1d5e08d81608eab 0x1902321c5e50c85 0x19062fb831f0bc6 0x1afa3acc10b05bd)) (q (w 0x46c38846bf8d82 0x1d7625884cc8eb7 0x16323afc45b066d 0x46c389476189ae) (w 0x1b3c2d847138e5a 0x1b4435e47638bce 0x1d9e36886ce8ecb 0x1a3a317c6d10c5d))) (q (q (w 0x1dae26287698bc2 0x1af23b6c1bf0535 0x1dbe2d887678ece 0x13f23b2c7650c45) (w 0x1b4435447718386 0x1dd62f285f88ee7 0x8723bbc1ef045d 0x72c17047798322)) (q (w 0x1df611c831e8ef7 0x1b6a3bfc6d90b61 0x17e62fc85b10bca 0x1e0630a86ad0be9) (w 0x58a3c1c0e30885 0x75410f47858236 0x1e260d584d08f0f 0x18723c5c2650019)))) (q (q (q (w 0x94c2fe861d8d8a 0xbbc18c478d82fa 0x1e4614185888f1f 0x16e42bd82f10b55) (w 0x8dc271853e8f27 0xd8c1b584428f2b 0x1e661b183528f2f 0x99a3cdc2e70eb1)) (q (w 0x18bc31d479d84ee 0x19fc35d86488f3f 0x133a24ac495065e 0xabc0c2467f8352) (w 0x197e356865e8f43 0x19823d1c2cd0525 0x177c31346618d06 0x484092800c8bbf))) (q (q (w 0x1e9e36886768f4b 0x18c231ac5e30c69 0x1ea62f886318d9a 0x3231ac6350cf9) (w 0x1b223d5c11f0246 0x177432647a78f4e 0x16c23d6c607065e 0xad43d046d58daa)) (q (w 0x1d7e22b875e8f43 0x10f23d7c1a90451 0x178430a47b187e2 0x1ed631f82210f67) (w 0x4be098800b025d 0xa42098c6d10c45 0x4c431d46238eca 0x18ae2f1862a8263))))) (q (q (q (q (w 0x19ba3dbc5f70522 0x177c2f9466f8d82 0x17dc31582928f73 0x1eee35686d68c57) (w 0x8843dec5b10c2a 0x185e2f286168f7f 0xa6a3e0c1e30455 0x1b3436547c38352)) (q (w 0x178e2f185f68f8b 0x180c12a85d70c3d 0x1f1e323832e8baf 0x17760be85dd0c0d) (w 0x181e16f805705b9 0x1bec3e4c1ed0019 0x1f360f782288f97 0x323e7c1ef0a2d))) (q (q (w 0x18c431247d18162 0x1f4e25885128c4b 0x19e23dac7b50639 0x197c2fa47d58d9a) (w 0x1f662dc873c8faf 0x1cf23edc5bf0e79 0x13423eec71d0b82 0x5923efc19f09da)) (q (w 0x185630a85e10bea 0x1b3a3f0c1a9045d 0x1b3e2d8831d0eaa 0x135c26147e385f6) (w 0x190632081648fcb 0x1caa3f3c4a90e6d 0x15323f4c6f3021e 0xfb421f47998f32)))) (q (q (q (w 0x13ea3f6c4570fd7 0x1fbe2a5854706da 0x1b623f8c19b0459 0x17de2fb86d98d06) (w 0x1ce23f9c5f902c9 0x95c16e47db8fb6 0xdc42a647f58602 0x178435547f786d6)) (q (w 0x16428b84b68d57 0x1bcc247872a8ff3 0x1ff627583768ff7 0x1ffe10582130a2d) (w 0x1a6a400c3ad0a71 0x75416946d18da2 0x60c160480385ea 0x1b04359480582fe))) (q (q (w 0x134029808a8d67 0x202628e8546900f 0x151c405c3ad0a6d 0x203e0e3880d8a9a) (w 0xafa34dc7550d35 0x1cb23aac17f0306 0x1b22408c7010322 0x90c16e46d18da2)) (q (w 0xdda40ac1cb1027 0x9fc1884817838e 0x9dc13f82de9033 0xc6c3cf82d09037) (w 0x207e36285cc903b 0x20860be80050bfa 0x1ac2411c1cf03ae 0x75411146b18d9a)))))) (q (q (q (q (q (w 0x173c2e68004904b 0x173e2b8855a8b9b 0x1d9614887650b25 0x1dea413c79f05a5) (w 0x179431b477b85ce 0x18be31786c88bcb 0x1c422f0c5e10c51 0x18de121824d05ca)) (q (w 0x15c414c0590a35 0x14c02a851a9057 0x19663b98658905b 0x12023b9c6250519) (w 0x1ab4350482f8252 0x142c319c6331063 0x20d6105822a9067 0xb422f0c5e10d1d))) (q (q (w 0x18cc1694837849a 0x1b3434e46338a12 0x20e62f282ce8d3b 0x19a241dc1910519) (w 0x20f632386698d8a 0x121a41fc51f0b5d 0x1b04346484187e2 0x210e17a86ee8d1b)) (q (w 0xcda311c6230b1d 0x5fc16148458822 0x21262058336908f 0x212e2d282830b0d) (w 0x1c82426c44d0b21 0xa42427c71f0952 0xaf22f0c4c30bc2 0x71c27c485184ee)))) (q (q (q (w 0x20c428448538b4a 0x215e3d9821e90ab 0xa6c42cc1bf0365 0x217613f832890b7) (w 0x179e2f386c90b5d 0xcbc002881f0c8d 0x91412588208c8f 0x162242fc18f103f)) (q (w 0xc340a64861850a 0x98414d486380c6 0x219e13082e490cb 0x5f2434c30305c1) (w 0xe419b47ad8f5a 0x21ae1b283508073 0x127624e8335093d 0x1e0a24fc3f1087d))) (q (q (w 0x10542b347838ebe 0x21be1f7848110db 0x10fa438c1c70b49 0x5f2439c44506ca) (w 0xecc04745d78bae 0x3a400648758756 0xe94240487781ce 0x3340b04879890e)) (q (w 0x21f6130856c90f7 0x17c243fc4cb0969 0x1d9c2c848818d9a 0x22162b888838b62) (w 0x11ac443c7d50da5 0xdfc32348898b62 0xd8c268488b86f6 0x1ea4169488d86da))))) (q (q (q (q (w 0x11f402c8392911f 0x1ee40b248918902 0xbec18d4893851e 0xec429b48958b7a) (w 0x11ac2f38676912f 0x19de2e485468bcf 0xea44cc51f0a09 0x71444dc02306d2)) (q (w 0x227e274854c913b 0x220433c48a18b66 0x46c23787570cf3 0xf741ea86468eaf) (w 0xdf4087846e9103 0x1a84356867a9147 0x1a861be850b08d6 0x1ab600681e30309))) (q (q (w 0xcda452c1ab033e 0x229e3fb85470a66 0xea454c10d02c1 0x22ae04a8091003a) (w 0x17de2d885f702c5 0x9842b448ad80fa 0x15b413e8588915f 0x1b0436a48b18ace)) (q (w 0x582313c28f0c4e 0x1ee414746c18bf2 0x22d629781849167 0x219a45bc05f00b9) (w 0x13b426748b983e6 0x1b4c2d848bb8346 0x22fe36586cd117b 0x1b6433848c18b56)))) (q (q (q (w 0x230e21486d98b62 0xd4c22048c58682 0x1b2c36686d2918f 0x1b3645f85a88d97) (w 0x230a326c64d065d 0xcd41c846d381b2 0x16c43dd868e9187 0x1eee2e385b48d1f)) (q (w 0x19c2464c5c50b69 0x1b2c2d746718d06 0x7cc3c546cb8b62 0x23362f286da9197) (w 0x10f2467c5b105aa 0x191431648d186a6 0x10f4016843e8c5b 0x234e17a82d08c8b))) (q (q (w 0x234246ac62d0525 0x1b5c2d848d18c8a 0x235e06c81608daf 0xa6a46cc4d7097d) (w 0x133a46dc4d3005a 0x237e27888dd837e 0x238627881a3099d 0x238e2c082590ad1)) (q (w 0xcba472c1690129 0xbc1a846498c92 0x23a626688e7899e 0x1dc6266877109a5) (w 0x23ae27485c50b49 0x13e2476c11b05a9 0x46c23748ef8386 0x192e325832e91e3))))))) (q (q (q (q (q (q (w 0x164a479c38708f9 0x159a3b3c5b10ece 0x20f419748f5894e 0x19f6341867c865f) (w 0x16c241ec12b090d 0x1c1c848cd919a 0x23e606c828e91ef 0x144c288805b0721)) (q (w 0x233646682d091f7 0x23f619c80c50881 0x221e2d8888708d9 0xef247fc30505bd) (w 0x61c26049018682 0x241602c83909207 0x2182420c4a31081 0x16fc3b04907882a))) (q (q (w 0x1fb606f87ec8ec3 0x1f8a3cac5bf0f29 0x176400247e38b7a 0x176e2ed80048bb3) (w 0x122e8c5d10009 0x175400245d38ba6 0x17562fe817c800b 0x5f22fec5ff02f9)) (q (w 0x180c0be45ff8c02 0x5f6302817c8c03 0x17aa2d8c6db0b61 0x1b1434245eb8d06) (w 0x181636286088c07 0x1742304c6c50c1d 0x1b1c2fe45d18d8e 0x183e35d86868bfb)))) (q (q (q (w 0x17fa2e9c6bb0ba5 0x1aec32445ff8d76 0x1635380048c93 0x193a300c6a70c01) (w 0x1a0432a464f8d02 0x19ae340866a8cab 0x192a2ecc6810bb1 0x18e42ed464b8d02)) (q (w 0x18e62de878e8bb7 0xf0a340c0570ff1 0x197c238842b02be 0x1b5436b87d50cde) (w 0xdf44804683917a 0x1a1e08888d28d0b 0x163a353c2970f39 0xc6a35dc7630d7a))) (q (q (w 0xec42a546c585da 0x137426f87ac8d8f 0x1e3e02b81f88db7 0xb9416f820b03f1) (w 0x234e00580b30ff3 0x11b2480c7630c75 0x58a484c5ad0f36 0x1764310490b8cf2)) (q (w 0x21b6205886c921b 0x243e2b4840d0ad9 0x17723ebc7d702c5 0x1e9c237491185f2) (w 0xbd424781110b5e 0x24562bf88ea9227 0x245e1a1833b0c8d 0x228a48cc30d0651))))) (q (q (q (q (w 0xf4c47a491b891e 0x247605a83f891eb 0x7e248fc5890ad5 0x240418f492180a6) (w 0x24962ed866c9247 0x16b2493c3d30ad5 0xf8444549298f8a 0x24b606586c09257)) (q (w 0x17c2497c6430635 0xdf42f349299252 0x154c23645e78a3e 0x14e2343c5ad0d0e) (w 0x24ce28d8931841e 0x222a49ac0270019 0x24e61a189378676 0x1a562fe869509c9))) (q (q (w 0x24ee29485270f59 0x151a49ec3030651 0x444343493f8a5e 0x123c2364687891e) (w 0xa42224941821e 0xcbe19783e49287 0x16a2444c37d1111 0x2bc1fe49458a3e)) (q (w 0x14aa4a3c443087a 0x13ac26649498d4a 0x129c2ac44eb8692 0x25361a484cc9297) (w 0x151a4a7c3cd066d 0x1a224a8c54b06da 0x254e25683e50cd6 0x22c24aac5c90a99)))) (q (q (q (w 0x12c428849578962 0x256e072844292b3 0x25761ce839b0779 0x14424a5c2431295) (w 0x6124afc52d070e 0x10c1c249618616 0x1412021c3c1077a 0x25124b1c3a10736)) (q (w 0xd9c26749458ae2 0xe9447d496589a6 0x110a4b3c4b112b2 0x9e41344969869e) (w 0xb824b5c2e505c2 0x25be0f9896d8246 0x18e24b8c0b9016d 0xbbc3674973847a))) (q (q (w 0x25de06b888a92eb 0x234a212c3410849 0x8f418c48d3816a 0x16b42bd85791276) (w 0x7a429c49798b5e 0xb824bdc51b0a22 0x14f24bec30303d2 0x120a4bfc3c70a4e)) (q (w 0xe4c241498186f2 0x126424b83369307 0x146c1d88930930b 0xbc0d749318a22) (w 0x9aa4c3c4cf099a 0x227a4c4c29b04ee 0x34c215489f8b8a 0x13cc19b498b87be)))))) (q (q (q (q (q (w 0x116422a8336931b 0x13be277894c931f 0x23a24a6c0e912d1 0xc7a474c4cd06ca) (w 0x105442549918c86 0x264e27485c511d6 0x1d3620883ab0e99 0x171419984f31095)) (q (w 0x2656177831a9097 0x65a4cbc1210901 0x2c413449998c16 0x76a4cdc2dd05c2) (w 0x155a4cec5d50c12 0xa6a4cfc6d50d66 0xf1445049a184be 0xc1c12b82de9347))) (q (q (w 0x24ae1ec892a934b 0x10924d3c3c50a99 0x15a236cc6d907b6 0xfdc2b649a98b3a) (w 0x26b606581609357 0x26be1d883a708f9 0x15aa4d8c26105bd 0x22a4d9c58104ba)) (q (w 0x24742b449b580ca 0xbd4343491d8ace 0x8fc2fe861a8d0f 0x186e297854a847f) (w 0x120a142c28505bd 0x91c2ac49b7930a 0x2ec05b45778aee 0x26e62b885ac8177)))) (q (q (q (w 0x26ee11d823d0bb9 0x137e26f818d0981 0x15f24dec0d902c9 0x11ba35bc64b0d6e) (w 0x26fe08d877f0cfa 0x27061fa80e7087d 0xfac4e1c57f0acd 0x271e1fa843e938b)) (q (w 0x99a4ccc1b91331 0x99417249c984f2 0x21261d288489397 0x142a30fc61f04a1) (w 0xfdc4cb41d983b2 0x273620483fc932f 0xb7a4e7c3db084d 0x18d416949d18f16))) (q (q (w 0x274e06782908c6b 0x224a3abc0cb0ead 0x242c48d48938196 0x275e2f282d293ab) (w 0x15124ecc62d0521 0x13022a2c3370762 0x2bc00649db894e 0x7b417049dd8056)) (q (w 0x27860e5821e93bf 0x146a4f1c1ef05c9 0x240431c49e58962 0x1384271893a93cf) (w 0x44c08b85da9277 0x27ae17b831a93d3 0x27b611882350ba9 0x27be08a81190bb1))))) (q (q (q (q (w 0x5f24f8c2e90635 0xb924f9c231046a 0x159a4fac2e104f2 0x8b2204c4130812) (w 0x7bc17049f78102 0x27ee258840893f3 0x133a43fc55110fd 0x97416e49fd833e)) (q (w 0x144c1d3839093ff 0xb7a501c51b1403 0xc344b04a0584ca 0x54c053815692c3) (w 0x7241ba88aa814f 0x70c0da4a07812a 0x256425889329413 0x23a41b883369267))) (q (q (w 0x15a2474c4b113f6 0x110a505c25d0b02 0x23d444c4a0d8052 0x283e0cf822891eb) (w 0x284618183010309 0x284e17080b105b9 0x58a50ac2b50309 0x18bc41f4a17821e)) (q (w 0x1302401c2f51006 0x27742214a198d1a 0x5fc3f749dd887a 0xcdc20884809437) (w 0x287e13c8312943b 0x32510c9cd0885 0x9f41334a23815a 0x16aa512c56d0ace)))) (q (q (q (w 0xd941a94a278a4a 0xfcc514c445087e 0x28b61f8856c9457 0xfc42b3827d0ad9) (w 0x28bc133856c945f 0x7b44b54a3187e2 0x287643c8a1c9467 0x6ba51ac20f0a8d)) (q (w 0x28de26684d30386 0x28e638881d50e6d 0x9a23b9c77305a1 0x28ee17082e50602) (w 0x208251ec349066d 0x145a51fc1930316 0x156a520c3790a3a 0x9341464a438d62))) (q (q (w 0x291e1098538948b 0x134a0fec05303f9 0x163a524c0270052 0x2872525c6bf0ae2) (w 0x2876222843f0692 0x120a526c3490885 0x293e41e83fb0816 0x1cd2528c40b07f5)) (q (w 0x2bc2b54a538322 0x91417882ce94ab 0x296628f85aa94af 0x16d252dc4a90ab1) (w 0xe9c28d4a5d88ee 0x10b448e4a5f8a26 0x18541114a618b6a 0x298e06587f28c2b)))))))) (q (q (q (q (q (q (q (w 0x88a532c3410781 0x1f43f947bd8f7a 0x294e529870294cf 0x252534c2fb0de5) (w 0x7a428c4a6b80ce 0x118415d81850a62 0x118613b8331070e 0xfc42308a5d12f5)) (q (w 0x159c05a879d0812 0xadc0c244618ad2 0x159c2308a608a33 0x32c32044618812) (w 0x257c3fb83368c83 0x1184464842d123a 0x144a230c5670812 0x241417047f78a5e))) (q (q (w 0x144c109851b120b 0x7a452f833707de 0x1e744388277030a 0x159c2308569016a) (w 0x159c52e891c92f7 0x24741f88904923b 0x144c109897b0666 0x1e740f48a5f0a36)) (q (w 0x11844388277030a 0x11862b48567016a 0x14f2482c051011d 0x94047453d8b76) (w 0x144c52382e0923b 0x20e42d8497b94be 0x184a523c2ef1073 0x76e0ed8a5d8bb2)))) (q (q (q (w 0x8ac11480511269 0x29860bc8328926b 0x29b61708a131269 0x7840c24a6f83c2) (w 0x69c070829a94e3 0x15a4487879094e7 0xb9410582de94eb 0x9dc14a82be94ef)) (q (w 0x2d424342bf837e 0x29ee4b2835094f3 0x1c6253ec4b109a5 0x133a38cc71f0682) (w 0x9fc16e4a7f8962 0x2a0e0df82289503 0xfe2542c33909a5 0x20d41704a878816))) (q (q (w 0x9dc5404a8983c2 0x177434584ac9503 0xef61be83bc9517 0xe4a546c3f51451) (w 0xa6a1c9c48710f2 0xac428c4a8f834e 0x2a4e25487049523 0x22c04983af00d9)) (q (w 0x2a5602a884080db 0x2a5e1bf837b1101 0x7b454cc07f0455 0x2a760df822c9537) (w 0x249a54fc1ef1405 0x2a0c0c249278ade 0x15aa550c3030602 0x3aa551ca050166))))) (q (q (q (q (w 0x8b2552c43f0c8a 0x27da553ca490356 0x1fc0064aa9833a 0x2ab604082269557) (w 0xeb41b6854307a1 0x94015822c8a87 0x2ac60f287f6955f 0xe34559c1250905)) (q (w 0x2ade1078228956b 0x2a0c116805303f5 0x42255cc1bf02fe 0x2af60bc8abb806e) (w 0xefa55fc4e90a8d 0xdf4560c77f0cc2 0x2b1634e85069587 0xdf42374ac7917a))) (q (q (w 0x2b2e1e783369593 0xff44a3800906a5 0x71c1b884fc959b 0x75428345a38b46) (w 0xdc41b2875c959f 0x2b4627884ce86e3 0x23a50ec4a31439 0x7040474ad38392)) (q (w 0x2b5e2de871c95ab 0x1dae254876b0dad 0x1b9256cc36d09f9 0x2b7639e8adb889a) (w 0x9f42b180b504d5 0x2b7e56e872884d7 0x2b8611680530451 0x2032571c1c30459)))) (q (q (q (w 0x5ac4d64ae589ea 0x2b9e0cf8184935b 0x2ba624484810ff5 0x1ec23b0c76f0ec1) (w 0x2b6c394476f8946 0x2b6e2e4893c8f63 0x26e2575c5c90b69 0x16ec41f49b98b72)) (q (w 0x2a3e0748a8e907f 0x200a576c5b913d5 0x5fc57248038b76 0x1d862df876095cb) (w 0x27aa442c5b91109 0x16ec4bf4aef8b7a 0x2a8e1328aa292ff 0x28ca4a2c5bf1289))) (q (q (w 0x17145724a338016 0x25d62de897495cb 0x1d9a523c5bd148d 0x16242b44af18b72) (w 0x944a14af3921e 0x26260d389889287 0x239e3ae84b111cd 0x7ea57ac4a90981)) (q (w 0x2bde1148ae1041e 0x244a57cc3310a6d 0xd04261491386fa 0x2bf62e2854a95f7) (w 0x1bc57fc1870459 0x2c0e34584ae9603 0x1fba582c3a30721 0x13ea583c1a90336)))))) (q (q (q (q (q (w 0x98c3564af995f2 0x259427e46ad84b2 0x2040064b09899e 0x2c362b284b49617) (w 0x144c288805b03e9 0x2c460d3800c961f 0x2c4e2898a5f0a71 0x1ca253dca7b09a5)) (q (w 0x11c258ac72b139e 0xdf42854b1786fa 0x2c6e055812c9633 0xea58ec1e50451) (w 0x2ac16f4b1f86ea 0x1e3e3c782de9643 0x1fd618081830fea 0x29d2591c50d0a8d))) (q (q (w 0x95c0c24b2584c2 0x10362068586964f 0x26722c3c5710e91 0x15c4385499d8406) (w 0xb8402c812c9653 0x135c2c74b2b9426 0x4a453c82de965b 0x2cbe0f78a6c94f3)) (q (w 0x1912598c3f10acd 0xe3441e4b3387e2 0xb841848b26966b 0x5dc1944b3785ca) (w 0x2cee13082dc9673 0x10fc22283651089 0xd961b28462908b 0x2cf6259834f09a1)))) (q (q (q (w 0xb7417280511069 0x2be657c880c967f 0x2d062dc88bf1371 0x249e23689270b59) (w 0x1dfc3b1867d0d92 0x2d161e283c09687 0x16d25a3c1291269 0x7bc5074b498946)) (q (w 0x113406787649697 0x2d36126828e8ecb 0xa845a7c2ab0309 0xa1614288ae96a3) (w 0x2d4e3bf86610785 0x2d5602b805b1081 0x1bc25abc2a30309 0x58c3c28b59821a))) (q (q (w 0x2d76274898696b7 0x1caa319c1d50c65 0x46c5ac4b5f86fa 0x36406586e296b3) (w 0x17860c885e08dc7 0x1b8c36f80cd0dfd 0x64406586e68dbf 0x21e442284808dc7)) (q (w 0x1dba37fc4a307e2 0x1b5a3b7c36306d6 0x1f41e14b618b76 0xa425b2c34116c7) (w 0x3643154b6781b2 0x2dae511843e96d3 0x7cc28d8b0d05c9 0x2c362d9883d0256))))) (q (q (q (q (w 0x2db65928597115d 0x2d5c5b7c1e91675 0x58a5b8c323053a 0x8e418e4b7380fa) (w 0x2dde0b7831a96eb 0xb3c168804503b9 0x29565118a5496f3 0x2afa5bdc3b50a71)) (q (w 0x38c0064abf8b8a 0x1dfa5bfc0df16fb 0x160439d4b8195ae 0x2e162dd87389707) (w 0x5440a680670935 0x2e260b786e4970f 0x1ca2038c0710bb1 0x1bca5c5c4a301b2))) (q (q (w 0x16f44f34b8d912a 0x2e3e28f8ace93cf 0x8a25c8c00b04cd 0x2cea5c9c2dd052a) (w 0x15aa5cac30303ce 0x2b421f4b9784c2 0x211e0c188469733 0x24231ac63508dd)) (q (w 0xbdc4884b9b842a 0x2e760e585089223 0x146a5cfc2651355 0x1a242564ba1871a) (w 0x2e9627689fc9747 0x65a5d3c25b05bd 0x2b8c5844ba98032 0x7b459f4bab899e)))) (q (q (q (w 0x2eb60e38b08967f 0x3233fc67f0352 0x47c16f4baf823e 0x2ece1e985569763) (w 0x8aa347c68f0981 0x29241a84bb583e2 0x141a5dbc96509a6 0xe345864bb99062)) (q (w 0x2c361928a6c871b 0x2b425ddc1170b99 0x17fc4a44ad1833e 0x252626a84ce8bff) (w 0x2ef655f820f1019 0x2efe28f8bb916c1 0x20224ebc9d70b61 0x20262c785ab09aa))) (q (q (w 0x2f0629683870a2d 0xfe25e1c4471229 0x249a5e2c56d121e 0x612493c7c50faa) (w 0xc3450a4bc7861a 0x1bc1164bc98652 0x2f261578bc89797 0x228a5e6c0d50b99)) (q (w 0x9c50448a38cf2 0x2f3e34584aa9413 0x2cb25e8cadf1105 0x2f4e2b78b2d8b7e) (w 0x1304262835b09cd 0x88c0af829297ab 0x2eee0898bba97af 0x63c0c48bd98baa))))))) (q (q (q (q (q (q (w 0xb3c52b8bd705e6 0x17943168617119e 0x3445e64bd78b62 0x2f6e25784c0979b) (w 0x74c0c78189103d 0x75441c41cd839a 0x2f7630184aa9073 0x99a038c07700e1)) (q (w 0x12c453d4bdf816a 0x2f8e1be88f097c3 0x26325f2c1e50a2d 0x26362a5854d0a66) (w 0x2634565c3cd1595 0x2b840fd822897cf 0x2fae0c38af697d3 0x2f525f6c0dd0019))) (q (q (w 0x2fbe2ee8bd58d32 0x9525f8c07d0f09 0xc240c24255921a 0x1dec10f490d860e) (w 0x7b44b6477b863a 0x174c2f6811c92db 0x17b62ec89f2823b 0x2fce109820f05c1)) (q (w 0x1bcc56b89011129 0x5a40b989018e3a 0x2fde11686fa97eb 0x86e03781870436) (w 0x235a5fcc0a104a9 0x552459c0d91166 0x14c428b4bfb809a 0x158c2b284608a63)))) (q (q (q (w 0x2ffe1098abe97fb 0x14c2600c0450445 0x5e45fa453183d2 0x300e27884d097eb) (w 0x30160a3813f05bd 0x1fda603c1e10455 0x1f40b247f783d2 0x1b3a605c0cd1813)) (q (w 0x6443df46cf8472 0x30360d289648f7f 0xaa4607c29f0309 0x1e3e3c782dc9823) (w 0x269a609c4f70a99 0x43c39849a789aa 0x228c50b4c158dee 0x305e0628a669147))) (q (q (w 0x1b0260cc5f9142d 0x74c40f4c1b8236 0x307e12188cc983b 0x2e02610c10d0bed) (w 0x3643804c238bc6 0x45432347278e4e 0x4c60988b66984b 0xb82613c0350115)) (q (w 0x240964c2983ce 0x26d40c24c2b800e 0xb84106814c985b 0xc246144c2f8612) (w 0x9f613e81849863 0x79c0c28035100d 0x1c00481329867 0x30de1738216986b))))) (q (q (q (q (w 0x53a61cc5b3127d 0x2fc0a74c3b80ce 0x42c3bd4c3d892e 0x178c321861702c6) (w 0xd5c1a3477b8b62 0x268e4d183be868f 0x205614688150445 0x36a61fc4ed0a99)) (q (w 0x2b5c53340db8bd2 0x1c0c620c0d90bd3 0x1cf415687290df6 0x311615d81849887) (w 0x87c0e582e10612 0x311e2d886170de6 0x47439a80471345 0x1ce4050818f0322))) (q (q (w 0x311c11c862716ce 0x178c330862d02ce 0xacc03e877f0b62 0x1bec2528465024e) (w 0x5b4379873d058a 0x1c0c56b872901b2 0x268e39e82ad1886 0x662621c2391245)) (q (w 0x88c5b289ed0c0a 0x474022804715da 0x1f423282c5026a 0x248c48086fb046a) (w 0x1984321861702c6 0x2e2c06b80d30bc6 0x1f4533877f0b62 0x268c2e086fb094a)))) (q (q (q (w 0x16cc30d49018e52 0x1ce41e28c3e8c37 0x6140238239077e 0xc1c08e87350632) (w 0x63c0c882e70612 0x59c5b382df0142 0x1984321862d0486 0x1dfc2d886270bc6)) (q (w 0x1294232812700fa 0x1bec2d9870301b2 0x1ca44d185c1058a 0x2d96480816d0de6) (w 0xb82623c2a90309 0x2786173831713c2 0xe84202844b0929 0x15c45a085ab1106))) (q (q (w 0x1b2416f82610e76 0x16c430b89e10ec6 0xc246234c498b82 0x49c03e89a51892) (w 0x1bcc5b284a508ca 0x1bec4d1890102da 0xa0c0c249018e52 0x18b40e682909347)) (q (w 0x16f42d889d7119a 0x17c0464b6585de 0x1b3e2e186ce988f 0x8d45b3885f0c4d) (w 0x18b408b89e70462 0x36456b85b116ca 0xbbc497485f8e06 0x24043888ad70b62)))))) (q (q (q (q (q (w 0x192433283ca9893 0x1ca4156885e8c93 0x199637d89010e22 0x1cda625c9e70e21) (w 0x72c0ea82170a5e 0x53407c829a989b 0x88c0858243030e 0x19462689d7059e)) (q (w 0x1f4154829f030a 0x313e2d885e50c2e 0x30f4210810b02cd 0x13541e083370b26) (w 0x151c4a883c5079a 0x61403282130a96 0x1ce462782a9053e 0x199439e8c4b0472))) (q (q (w 0xbbc2f186610d7a 0x16cc56b877f0ec6 0x1c44252885f00fa 0x2fd437d87291202) (w 0x1086624816d0de6 0x164e03e877b0efd 0xdfc1df83470785 0x19441a3c167179a)) (q (w 0x278448885d50216 0xc6403e82f705f2 0x185c110818f0312 0x16c42f186610c86) (w 0x128c395841b0efe 0x2b5c2c9807d0f7e 0xbe637d84210e06 0x58c4f789eb02f9)))) (q (q (q (w 0x299c2f1864301aa 0x164e03e877f0b62 0x122c25482710d6d 0x16ac282828d091a) (w 0x1cd428e81910b5e 0xf141ab88a10a96 0x16cc5af83bf0786 0x18b43bf86610e56)) (q (w 0x20c43b186c90b62 0x268a1abc58b0dae 0x13a415d88eb1872 0xc241838c448ca3) (w 0x194439a8191102a 0x128c22e83570e6e 0x1bec2d8862d0c2e 0x23941e6875e86af))) (q (q (w 0x50c0a080350212 0xc2418382e5030a 0x205412180c50396 0x1f414682910446) (w 0x2a120a0c16d0de6 0x14bc10b43cd894e 0xd1a328c06503d2 0x27cc4f6864f13de)) (q (w 0x15ec404434780fa 0x5040c78191068e 0xc5c37983570e7a 0x18b435e86c902da) (w 0x164c2f186610c2e 0x1ce43bf85b10ec6 0xbe411c8231046a 0x106c5fa85b315ae))))) (q (q (q (q (w 0x108403e84a30e56 0x50638887030df6 0x129c25d84cf0e69 0x15c42c7855909aa) (w 0x1cec12182ad0e7a 0x8840c388650536 0x1b5430b86bd0d66 0x1f456b85b10ec6)) (q (w 0xbe621080e50df6 0x1c421a3c2ad0fb9 0x77a17cc14105f2 0x641e1822316be) (w 0x27b44f786090036 0x58c576811913e6 0x178c33086430c2e 0x1cac3bf85b114ce))) (q (q (w 0x1cf4251823100fa 0x74091808286af 0x152c04a809117e6 0x2b0a2c9c0650b66) (w 0x194439b8593078a 0xd5c0b686f30612 0x1f4251872b055a 0x8e439c8c11068e)) (q (w 0x10845fa86fb05f2 0x23720a0c7110282 0x93446642f9838e 0xd5e4f38140868f) (w 0x275c46680d51839 0x8d411882ef16ca 0x8543e987ee8b27 0x72c0ea8c4d0e6e)))) (q (q (q (w 0x16cc14f818513ae 0x9242ff85aa8c9f 0x233424686c903aa 0x15c45a0876313ae) (w 0x7543e987368ccb 0x84c10589d70fde 0x1cec14f864f061e 0xab4154873d0cca)) (q (w 0x8d439c85930e06 0xbbc1ab82390462 0xb1437d85b315ae 0x128c39581410236) (w 0x2d7c39b41418842 0x10861d9808c86af 0x164e237892b08d9 0xb7a327c19115f5))) (q (q (w 0xc1c0c2466584ba 0x9341ed855c8d6f 0x151c109880c8ef7 0xc3c108814e9013) (w 0x144c1058b0e902b 0x15a405a879c90bf 0x2f7c2b4479d8ace 0xeb410b48a18ace)) (q (w 0x2406109851291bb 0x12120a0c1410e39 0x297a495c3790912 0xf5c32348cb9196) (w 0x23b60ea88ec92a3 0x11c24d1c2cd0445 0x15621c1c1190706 0x1e9c2d449e18ae2))))))))) (q (q (q (q (q (q (q (q (w 0x27ae0c88af48b53 0x2a1616f83030309 0x1102561c5b30651 0x2c2257dc0df07ea) (w 0x16cc5e44b0f835e 0x1bcc08689d696cb 0xca45b287d905ce 0x2f7e38885b30572)) (q (w 0x2f7a5fac4a7177d 0x50438881d502f2 0x5025efc7370df6 0x24f40c24c1d856a) (w 0x5042d982af183a 0x2f7e0a0817917be 0xf141bc807d1581 0x2d9440c861b0ffe))) (q (q (w 0x1bec0bc85b30652 0x5045ef82b90fb2 0xe8c01b83d08c37 0x247a40cc0910116) (w 0xf4425a84770666 0x2b641d184d10722 0x740148267012a 0x1540418009004e)) (q (w 0x8443ff885f1032 0x5e419481850426 0xabc15a8bdf0b66 0x760a082b90c36) (w 0x50450885b314c1 0xa940a082b5003a 0x16cc59c401d8282 0x279410789588283)))) (q (q (q (w 0x206614a8b088c37 0x19e60b186791591 0x5340a984170181 0x29860bb891890bf) (w 0x5dc560c5c90651 0x2f7e2588b2496cb 0x24c260ec02510c9 0x30e624184870aca)) (q (w 0x2d5a624c4091161 0x132c2224c4b853a 0x313e1d5849a989b 0xec44e83730885) (w 0x11141fa800c86e7 0x21dc43284cb035a 0x1fd244ec185172a 0x20a400647f584ae))) (q (q (w 0x146a414c97d03d2 0xd942224b9583e6 0x135c3b34365887e 0x206640c8a7498a3) (w 0x314e0bf84ed1019 0x12cc5924c558b92 0x10cc4354c5796de 0x43c3874433805a)) (q (w 0x161c52d486b8dda 0x29623a4c7490e8a 0x147c3664a598ae2 0x79c091886894b7) (w 0x316e41f873098b3 0xea40cc4b11031 0xdbe045809106de 0x2c7a62ec5c91231))))) (q (q (q (q (w 0x8545bd4b1f8392 0x2cce2518b3296f7 0x502618c1231861 0x2b45904141861a) (w 0xa1612b82849643 0x29523bec5c30ef9 0x170c4bc4a558012 0x317e258856692f3)) (q (w 0x248a328c3090ca1 0x17144c645c18b82 0x1d2c3a48740931b 0x102c19a89828e93) (w 0x28821fdc39307f6 0x6124c1c9430052 0x147c39b4a21841e 0x1dd460586e498c3))) (q (q (w 0x5dc3794c638b62 0x5a40bc8c6298cb 0x3344544c638e52 0x1cec3fd8b4098cf) (w 0x2f4439e4c698e7a 0xc1409382e097a3 0x15c41528bd098d7 0x22125e8c73d0e76)) (q (w 0x31b639e873b15be 0x2a2a5e8c2a717a1 0x147c5c787950f26 0x2a2e63183288f27) (w 0x129c39b851f158d 0x2cec0e58b6d16e2 0x20643c98736958f 0x7fc3b3875309ae)))) (q (q (q (w 0x1b241528c4b15be 0x2d843b186ab1062 0x1cf439c8ac70e22 0xa8c5e885511516) (w 0x1d9a3c9cc631582 0x2c4a3d8c7b10ea6 0xc8c2da4a8b8426 0x66c3e647938f26)) (q (w 0x2db612f800c958f 0x187a5e8c1a91611 0x2be43f74005800a 0x2be642e81848c3f) (w 0x1cec39c8a590e6d 0x318e0b586f294b3 0x1cf42b887530d75 0x2bca637c73b0e72))) (q (q (w 0x31c613084b30fea 0x8aa639c3390785 0x62c5ed4c7583ca 0x193432585dd0d12) (w 0x1af44bf858f0af6 0x114422786ab0ed2 0x31440ff8b610ec6 0x1cd40c286e50ea6)) (q (w 0xbf42ee418b89fe 0x1b24326879514b2 0x114422784930d52 0x22140ff8a5b0ec6) (w 0x1b940c2851f0ae2 0xbf639b86f30e76 0x1fec1bc83f108f9 0x147c40186330912)))))) (q (q (q (q (q (w 0x1c4439b82f5021a 0x43416844938de6 0x124c39c45dd85ea 0x18ce30b87868927) (w 0x1b923cacae110ed 0x2d7c31a4803854a 0x1fec3f481d505ea 0x1c4437987370e56)) (q (w 0x66252cc6fb0c6b 0x17f43c6860b0006 0x81c13781b90bfb 0x1e1c47682d30446) (w 0x17d431887b303aa 0x2b22305c11b0be2 0x1cdc3c6c77f0cfa 0x1cac12188ec97b7))) (q (q (w 0x163c2b78b310ad2 0x16c436a85e50d7e 0x1ce439e87370ea6 0x2fc2476c4b30e22) (w 0x1bea305c07d0c16 0xc9c2da4c778f26 0x16d42e48c6e98f3 0xb744a5882898f7)) (q (w 0xb7a414c1e91426 0xbf426787ab052a 0x13544a68829096e 0x16442c78185088e) (w 0xa7415282a30646 0x22f436a86b10d7e 0x1ce439d873d0ae2 0x31ec63b85b50b92)))) (q (q (q (w 0x2dc463842fd8df6 0x2bca414c2fd0b6a 0x2f7c15187f5113a 0xbf41308c771052) (w 0x124449d858e85fb 0x17745a085ab0492 0x15c439c86f305ea 0x22f43e285b10bca)) (q (w 0x1c4439d86d50d7e 0x59c085885e8923 0x2523fac0c501ce 0xdcc19c8829968a) (w 0xdbc03787f50886 0x614223894d00ca 0xa7415283231106 0x31ec15183270922))) (q (q (w 0x2d843bf865f0bc6 0x1cf43c9873b0ae2 0xbf437d85c90e72 0xce446c43278b6a) (w 0xa8c0c588ec8923 0x1cf43c9829d054a 0xbf437d85c90e72 0x62e19385510b6a)) (q (w 0x217a3fac07d02cd 0x39c006836f00a2 0xa8c152829d01d2 0x85c1d68534913b) (w 0xdcc1b7809503fa 0xd3c2d184d083fb 0x22740fe894d035a 0x2064191849300ca))))) (q (q (q (q (w 0x31e415282a31896 0x1bec3c983270316 0x62e2da85c905fa 0x2a520fec19b15c1) (w 0xbf65aa822b126a 0x1422193c07f1769 0x8ac28f81cb16be 0xc9c03f82fd0e6e)) (q (w 0x1ce445e869d001a 0x104c1b243738b92 0x270413180e70ad6 0x2834116436587ea) (w 0xd941b981a7155e 0x314463787b1088e 0x1ce4152818b0e6a 0xd962da873d0b92))) (q (q (w 0x72c0f28bbf0e6d 0x6a45e88229094e 0xa8c39c818506ca 0x16d42e4818b053a) (w 0xd9642c88648317 0xdce12f80e710b5 0xb7a249c4150ad5 0x7c45d0453596da)) (q (w 0x1e4e0b9814c8b47 0x1ec60f7825f05c9 0x26aa40cc27b02a9 0xdcc006485984c6) (w 0x1ec63d8800c86e7 0x286a42dc19b0451 0x277c29a489d8a5e 0x13dc01c83768a6b)))) (q (q (q (w 0x2c4059856c8073 0x14402b822a86ef 0x24ee20888d091db 0x126a4a5c4a91631) (w 0xdc4a7494d90da 0x1fc4038c3d0122 0x25424a7ca9900be 0xbc221495187be)) (q (w 0xbbc17d86ec9357 0x260e00489829383 0x15b24efc1ed05c9 0x284e1318a0d87ea) (w 0x286e005812b149d 0x2b8223ec38908f9 0x103c0844a4f830e 0x28ae0738a2a881f))) (q (q (w 0x14fa23ec47d1121 0xbd441b4a958472 0x22c44248930968b 0x21442b4484990da) (w 0x2b945ae485190e2 0x42414080c296bb 0x2d3431288368187 0x2dc642e82c08c4b)) (q (w 0x110a5d0cc5b0e5d 0x244a5dac029004a 0x1c6c390851f0b76 0x11b2489c7230dde) (w 0x2d7c3ab4bdf8236 0x1d5e38187370dca 0x61262dc07d0f7d 0x46c3c64c6f8566))))))) (q (q (q (q (q (q (w 0x2e265c4871c8f1b 0x1bc2638c1c70309 0x5ac37046f182da 0x5bc36e46ef8dde) (w 0x2b24165883e8dbb 0x20c433e86c90a12 0x16ec5b0877f0ec6 0xbbc5d042cb8a3e)) (q (w 0x2f8c3984b618e36 0x2d0e60f8b429743 0x1d465bb80cb0ea1 0x2f8e19883330935) (w 0x122460fc11b1685 0x3263bc2ef15ae 0x6443de4c798052 0x1e363c687208f7b))) (q (q (w 0x259c25883b11299 0x31ee63b871c929b 0x1caa363c3ab0d8d 0x31dc3c64c7b98f6) (w 0x2454627478d8912 0x71c2a34c4f913e 0x2d0c1738b6498ef 0x31ec24e84890236)) (q (w 0x31fe0bb849c98fb 0xadc62e82b10309 0x1f6424e8c7f18bb 0x231a63ecc7b18fa) (w 0x281a63fc009015a 0x17240bb854f0572 0x153e1d983b10756 0x1c82503cc7d0e55)))) (q (q (q (w 0x1f545a18ac905de 0xdf41654c7d917a 0x320613685888597 0x12243ed811b18f9) (w 0x31f445f8b6098fb 0x22fe50387db0912 0x44617a81111685 0x1f5439b82cb1741)) (q (w 0x281c24487db117a 0x6543f242cb8e56 0x2d86177871c85eb 0x281c24487db183e) (w 0x31f60c682909743 0x2344641c3d317bd 0x22f43ea8be30912 0x281c3ed82cb129a))) (q (q (w 0x2d0c1738b388597 0x46c3ed849d0912 0x281c5d082cb0b66 0x195419e80428597) (w 0x15ec4b3817d0e5a 0xcac1e4851d0a52 0x25cc4bc85af0b5a 0x1dfc32187c50cc2)) (q (w 0x13fc24485b1117a 0x1ccc39887db05de 0xb2e165872a8087 0x320a195c94d0f19) (w 0x2d842d6433d8912 0x23442d988530ade 0x1f543e28be3067a 0x281c244832b117a))))) (q (q (q (q (w 0x2b4353432b8596 0x147c2d48ac8867b 0x20fc3d38ac88a53 0x16ec2de87228b53) (w 0xcae503832b0cab 0xac4353c1410309 0x1e9e3dd878d856e 0x1cac165832b093a)) (q (w 0xcae0b686dc8597 0x307a36ecc610e71 0x26fa4b3cb6115ae 0x25ce39b837d0912) (w 0x16ec3ec854f0e71 0x126c24e872b12e6 0x25ce63d82cb0822 0x17ec5e681711835))) (q (q (w 0x129c26f86010baa 0xbcc1bf83d31162 0x307c4788bdf05e2 0x22f436a87d50d1a) (w 0x1cac39a873d0e06 0x1f640c580ef062a 0x2420b8c13508c6 0x1dfc2f1816700de)) (q (w 0x46c0bb87030196 0x25343dd817085e3 0x104424e8be312e6 0x5c663d84890596) (w 0x1c6a2fdc1751791 0x22fc36389670086 0x16cc24484630bf6 0x5c424d8be3093a)))) (q (q (q (w 0x2262021c2cb0822 0x2fc4395417186fa 0x1ce42dd82f08c03 0x153c153872b0dca) (w 0xecc021845d18f6 0x104424e849b0e9a 0xd2c3c140438596 0xbc644487368597)) (q (w 0x153e38e816d0de5 0x4223c1c7b702c1 0xc6245fc0b901be 0x2bdc2a349678472) (w 0x26fe0b4832892e7 0x23d2377c32b0ddd 0x296c444869d0ade 0xd9247ac37d117a))) (q (q (w 0x26b24d5c8651356 0x1be43858a07821e 0x30544ea4a5b8dd6 0x1f43de49d58e8a) (w 0x1c7c3de86fc9687 0x227c2314ba180fa 0x29c25e4cbe30822 0x30141708bdf84ba)) (q (w 0x2a9260ac13f028e 0x30543884b999732 0x2abc4b44c1f98a6 0x27464b689d098c3) (w 0x307c2d98c610e22 0x127409f81470086 0xcdc2058492983f 0x305c01844938d8e)))))) (q (q (q (q (q (w 0xd3c0448087098e 0x2fcc3c5854b0a8e 0xcdc0c2886d1862 0x124c12e86c718a6) (w 0x1bec56b813f02d2 0x12745f180430e22 0xf4c1784089983e 0xb7c1308b990927)) (q (w 0x2242d981730e22 0x4fc0a380430912 0x226395849d15ae 0x126c1d581731791) (w 0x22624e80890822 0xb7a60fc0430e21 0x27da5efc2e117be 0xfd42b54c618356))) (q (q (w 0x283c57082d7001a 0xc1c4838185033e 0x2afc3d589d10612 0x1eac4e88309112e) (w 0x241e24e8c1f18c2 0x17b263dc78b0ff1 0x28c06a811915de 0x222453386790c76)) (q (w 0x1c0c03e85c10ec6 0x17b639b871d0e7a 0x2bbe02f806503f1 0x1bec56b84890bd9) (w 0x3a443245ed920e 0x2eba641c1ad01d3 0x321659d89b100ae 0x24840e2c1c50115)))) (q (q (q (w 0x52c18482e5030a 0x320c6428145060e 0x12742f6892184c2 0x17b660f89070112) (w 0x117424d83ab1791 0x17b45e4cc4f0822 0x104464045ed8e56 0x63c21e856b17f2)) (q (w 0xa4419c801d0486 0x4641e186e50c4e 0x2b2403e816f02b2 0x1f542ef865f07a6) (w 0x22f436a86d71112 0x1cdc38e870306fa 0x1bec56b85510912 0x248448385ed0086))) (q (q (w 0x127448380890e22 0x2265e4872b0086 0x124e43684931161 0x122404487dd0966) (w 0x21b4363849a8bdb 0x17b42e280890966 0x1cd462d87028113 0x226044872a8bdb)) (q (w 0x12cc13b8c550d4d 0x102c20a886d0ad6 0x17242da86c70936 0x2742044c49d0112) (w 0x1ce2353c96d175e 0x122439b890791ea 0x2192490c0890fba 0x1b4441f496d886e))))) (q (q (q (q (w 0xb9c39b873902e2 0x122432286a70da3 0x16843c449d1894e 0x322d0c6a7069e) (w 0x7b445284f1167a 0xc1c18482e5030a 0xfd42b285a1028a 0x1c442da89d10b43)) (q (w 0x1e261a78788914b 0xc2416b8a0f0309 0x167c2b587890d4e 0x16844d988a50b2a) (w 0x8ba2d0c7110b6a 0x134401284f114e2 0x8be1a781ab0882 0x10ec0f680b70019))) (q (q (w 0x21c426885611506 0xc240c2819f09e2 0x8bc35381450292 0x1cda0a2c5b31366) (w 0xb740a4c1cb0d42 0x157c438890d094e 0x12240a283d30aca 0x78410b41458b66)) (q (w 0x2cf42788185045f 0x300a350c6a70356 0xc243504789833e 0xecc4d98789030a) (w 0x263c21684310762 0x51638885a1028a 0x10c61a781ab09a5 0x1a9c1848ad10309)))) (q (q (q (w 0x1c440a28a0b0862 0x127449080890086 0xb84091878a828b 0xaec55245a185ba) (w 0x10fc4d981851642 0x1e2c5d8800c8d43 0x32142d086a103ce 0x10c24e87110c8a)) (q (w 0x1a6c3be45a19242 0x1cdc38e873902e2 0x1a8642f81690d37 0x7e40bf803b10e9) (w 0x2c132808305c6 0x129c37d87ab0d42 0x263c1d9845d1366 0x1df609f808c8107))) (q (q (w 0x111400f86fb0d42 0x20c004834f1286 0x11744c7874d0766 0x1c445f189b30b42) (w 0x12744908145094e 0xb8a00fc0430112 0x1b7428240838292 0x19ec418873706fa)) (q (w 0x1594041810b08da 0x129c388801f07a6 0x7e24480430112 0x1a6a041c3ab0841) (w 0x1bec38e86e502de 0x514253801f003a 0x2c3fc401f8112 0x7a0a4caa51732)))))))) (q (q (q (q (q (q (q (w 0x122404484a70da2 0x133c0e08874803f 0x14c0f3818509e2 0x1eac16f82e10f16) (w 0x134a210c7111416 0x1084003834f13ba 0x282c46f81848843 0x108638884210612)) (q (w 0x31ea2d0cc310309 0x1df43fc469b8f56 0xac01084410ac6 0x320c52484d310a2) (w 0x168434d8711069e 0x10842d9801d11be 0x1c4450583b30756 0x8e403e86408843))) (q (q (w 0x1c7438187390dca 0x1b460658c088d43 0x1c74372816f0d41 0x117456b86fb0d43) (w 0x1df413089a88efb 0x21b424d87110842 0x10c4908145003e 0x7e3958089093a)) (q (w 0x1f6c38a88f50e2d 0x10861828328828b 0x6ac26881c709f9 0x1c4418286a7069e) (w 0x52615a81488efb 0x52420882b508c5 0x124c18282df0aca 0x32143d587db0912)))) (q (q (q (w 0xb840f38185060a 0x1eac16f825d0d36 0x5dc2104149860a 0x52434dc5b30927) (w 0x2245f1877d028a 0x127400f84890086 0x104407184628293 0x221a428c645088a)) (q (w 0xf4c24487db0216 0x217e5f1834f10a2 0x217c16f85650ee1 0x12240218145060a) (w 0x12745f1834f10a2 0x217e0a48089003e 0x4fc170880503f1 0x320c42f801d1586))) (q (q (w 0x5141828149000e 0x10c2448be30efa 0x1cac00f8089093a 0x7e24e801f0f4e) (w 0xf4c3ed848905e1 0x12cc43680891162 0x214a00fc72b003e 0x241a09fc8d10ac6)) (q (w 0x122404487370caa 0x5160a380948113 0x7c24e87a70111 0xb9c536401f8e56) (w 0xe943e740898636 0x67455541498762 0x22740c282290456 0x236447e828e85e3))))) (q (q (q (q (w 0x1a342ef87350e06 0x1ce439e87dd0daa 0x158c1828a6c8ac7 0x97413285b305e2) (w 0x15ac25388d10486 0x10544368411172e 0x25340a4849b0816 0x7c24e81ef17c6)) (q (w 0x102c49d42f1983e 0xb7c0a380908ac7 0x11b4006810b176a 0x23441e983f50aca) (w 0x195645e87d50912 0x1cf43b384d50a91 0x7cc3ec8655088e 0xecc1d285170a22))) (q (q (w 0x158c24d83ab0762 0x25345f18c1f093a 0x1b8c1464655803e 0x1c0c36a85df0c4e) (w 0x10542b582430dc7 0x74363849b0816 0xbc437d86550b66 0x195600f894d0fb2)) (q (w 0x16d2363c30516c9 0x1e9e32a877d8b96 0x3c052837f04a9 0x42c3d5846d08de) (w 0x154417382f705be 0x8e439c42558486 0x1c7412a83190f9f 0x1d8c37187d50c76)))) (q (q (q (w 0x1e9c00e87d9117a 0x127402184890df6 0x7c4a682f1183e 0x1e442b542558caa) (w 0xb7c085846d07a6 0x1b8e2b183050912 0x118c01181750119 0x1594468894310a2)) (q (w 0xecc1d585631092 0x1b8c182896f0f16 0x126c3ec88bd0faa 0x253432a8be30ac6) (w 0x127460f8255003e 0x307c24e82550d36 0x118c0d08c0e8047 0xdcc43b89ab10ca))) (q (q (w 0xe94298851703e6 0x2f8c2b1849b0762 0x2e5a12ac01f129a 0x2421b9c40b082a) (w 0x10dc1b28865004e 0xeac24e8255180a 0x1e445cb849b0766 0x98400f894d06e6)) (q (w 0x8e60f82f10046 0x22f43ea87c51211 0x214c09f83d30ade 0x1c2209fcad711a2) (w 0x1a8212ac7410322 0x2b5c244813f08ba 0x52401188c90df6 0x25342b1849b183e)))))) (q (q (q (q (q (w 0x1c2209fc01f17c6 0x17b2178c7411686 0x1bec5d082f10472 0x4fc2e285170396) (w 0x8c56b8c1f0292 0x158c24d83a50762 0x1eec5f1801f129a 0x24d4617413f8046)) (q (w 0x21c41328c15030a 0x105c20a89b30ad6 0x52424d898f0816 0x298a0a4c5b303de) (w 0x1c74372807d02de 0x9743ac43658e06 0x1bec56b83648767 0x1c4424e8149003a))) (q (q (w 0x10c00f8023027e 0x10c2498c1e8087 0x10e24e813f0b66 0x126c1d2853116a1) (w 0x7c0118c1f06e6 0x302200fc72b0086 0x183c35240238f6e 0x4fe3ba86a28087)) (q (w 0x5264d880571675 0x7c46885631599 0xb4431789b886cb 0x2a3c073800c86e7) (w 0x90c40e44158536 0x61220bc1a90536 0x1bea231ca831502 0x1e45fc449d8456)))) (q (q (q (w 0x1c5445186ec8ac7 0x9c0da45ed8e1e 0xf140378a648c1f 0x8a4504822a8c5f) (w 0x9601289828cab 0x1a6e47582830819 0xaf2350c05f029d 0x79425b46a58506)) (q (w 0x1b8e630822914f6 0x23a3acc0e70fd5 0x1940bd47a7841a 0x1f41e047dd811e) (w 0xc24032822e8fd7 0x2126244883e845f 0x58a428c21502a9 0x128c515485f821a))) (q (q (w 0x21d60938b3690e3 0x228e20080a30c8d 0x5823eec7dd0125 0x26606380f30132) (w 0x252452c5f902cd 0x145a47ac1090e9a 0x1b244bc48fd875a 0xbbc2d887630c86)) (q (w 0x31843d549078b7a 0x53c08080949213 0x60427e492180ce 0x253603f8c069277) (w 0x21224bcc7d508e1 0x165c2da484985ce 0x19641df45978ad6 0x260e0d484d28cb3))))) (q (q (q (q (w 0x12924d4c3db110d 0x6b446d49ab8252 0x1bc03e8bf691b7 0x93408688b293a3) (w 0x277625487469167 0x612504ca350455 0xaec6374a2b8416 0x298e540899a946b)) (q (w 0x286a16ac24305a9 0xb4a50dc1f900b6 0xe42104c209040a 0x1f5c1df4a718016) (w 0x13ce279854c8faf 0x58a0fbca1b03ed 0xf6c2364a1b8216 0x2a961ed842a9503))) (q (q (w 0x1c7438886c50de5 0x1fa43a846c595ae 0x2b5c38e87030dca 0x14441d188fa8ea3) (w 0x2b3612188f89587 0x109a590c1e50309 0x44259ec44d019a 0x2b8c2674111891e)) (q (w 0x249a571cb09176e 0x5bc43d4b43891e 0x1dd418d879b10f7 0x10aa3cdc16f0c86) (w 0x108c1e14b658ce2 0x2592211c66102ce 0x290c45e4b99852a 0x11c41c18c249487)))) (q (q (q (w 0xcec3ea848d0916 0x1a0c45e88890686 0x794480433b86fa 0xcee1ed833a8707) (w 0x11c40b383bb0855 0x1f5422885929203 0x1b0445e88850192 0x164e247816b021e)) (q (w 0x2a860f78aa114d9 0x8a2497c92f0b61 0xcc0494baf898e 0xad45084bb18102) (w 0x215642a86d6976f 0x53a5d8cbb10df5 0xc141704bc98172 0x26cc059800c9807))) (q (q (w 0x7841818a6c980b 0x4fe09f8170982b 0x29ba352c6a50b49 0x20c436b4c1f97fe) (w 0x147c2dd88c0984b 0x30c61098b2e9183 0x183e115860f0451 0x175a627c0b504d1)) (q (w 0x9bc2eb4c5b813a 0x31be0f780888baf 0x1a5263dc22514d9 0x19843bf4695837a) (w 0x21561be88549903 0x1932342cc810d09 0x2082643c3c9078e 0x6ec008820704e6))))))) (q (q (q (q (q (q (w 0x3d418f809901e6 0xbbc365401182ca 0x3ce2b886cc8133 0x1eb207ac4b11405) (w 0x16440de8361080a 0x4418d41bb8b1e 0x9ce56b88bc8023 0x1c6a365c16d0fc5)) (q (w 0x309428546f18de2 0x1cc408d87168f5b 0x16cc2e3818a8fc7 0xa3c381418b8b6e) (w 0x225e10988969913 0x1c7436282ed104d 0x233a362c6f3058a 0x8e410e4827849a))) (q (q (w 0x233e2dd877e843b 0x2e4e0f083031725 0x177408687a902cd 0x10ac1ff83e68f53) (w 0x101c2be4c8b8852 0x1b2417780990b56 0xba42ea457d8ec6 0x189c0af8bcd05a2)) (q (w 0x2b5c2d885e5103e 0x2b5c49142e9862a 0x19642a04923862a 0x4a446983928a83) (w 0x32c60d46598016 0x2aee0b98aba9837 0x2fb2646c1ef0455 0x12d454f4bed81c2)))) (q (q (q (w 0x32340f7807f141e 0x324602a8b04991f 0x2b0a649c11f0299 0x275439848019002) (w 0x5bc38e46f78dee 0x1f9e3f3873493ab 0x23f2552c3411549 0x1b7454a48fd8746)) (q (w 0x2a5656b871d0e72 0x1f439b86790e55 0x32560bd88aa8cf3 0x1a8264bc0c50d81) (w 0x32660b4854f0246 0x22a534ca690e39 0x48c3fd4c9b82d2 0x20ac4bd4c9d8256))) (q (q (w 0x1841b74c9f83e6 0x1abc54a4ca1800e 0x7463646af9322 0x2e4c13082a718db) (w 0x329653086f29947 0x1cec372872b0b26 0x16cc65184a30e7a 0x1f645c9801d04c2)) (q (w 0x216c0c24593854e 0x328e0f7851290b7 0x95e2c9825716ad 0xa8c14e8b930309) (w 0x22f42548ac48b27 0x2b1662b87350e76 0x236c25187ab0ff5 0x154407984b718da))))) (q (q (q (q (w 0x2a140f48737158a 0xb740e582a3053a 0x95c2c98c4b0606 0x1dd45b948db854e) (w 0x2bcc25385070d46 0x42c36e88db0e76 0xca439b81690396 0xa8c14e8a850b66)) (q (w 0x312c18182dd03d2 0x219246dc2a704ae 0x2b1657984c7192e 0x2b1439d85710d75) (w 0x236c2a387ef09aa 0xca40b4820f0216 0x312c18185b305ba 0x95c14e8a85054e))) (q (q (w 0x1cf415387d90546 0x95e2c986fb054e 0x164e2d98b49003d 0x200a35dca610ff5) (w 0x1f643bf480382d6 0x200c0b188db8bc6 0x95c38886f3021a 0x2a162d98a6100de)) (q (w 0x2c1a35dc5b30d75 0x2b16116822b041e 0x233c2f1880310bd 0xc3441a86f300de) (w 0x200e39c82570e22 0x173422784510f8d 0x1cc42a85210ece 0x72c0f2872b0e6e)))) (q (q (q (w 0x31c009822b0946 0x319c454806f0e52 0x17e4652871110be 0x5a4372873d0ea6) (w 0x2c62063c5b30652 0x1e14290c5f10d3a 0x1ca406687f28f8f 0x1cdc3e3872b0946)) (q (w 0x129c03781cb03ca 0x6a45e8822d0452 0x200c1948169018e 0x1f6c39c82a50dca) (w 0x95c388817f0b66 0x16cc56240c7854e 0x31e15380c7150a 0xa9639b837d0fad))) (q (q (w 0xb523c2c5f90f09 0x31c62542d58396 0x1bcc0b58c20818f 0x298403e86e50e22) (w 0x312c37d801d0b66 0x95c06382a70fb6 0x200e2fc8bf08f8f 0x1bec15388db1815)) (q (w 0x1ca4063801d0dca 0x2f1c379485f8946 0x5a40b582a31582 0x31c00e86e50f8e) (w 0x1cac46d8bf082d7 0x1c440b582a710be 0xa7412b80c70df6 0x1f0c59f8b1a818f)))))) (q (q (q (q (q (w 0x245422f82bc82d7 0x5fc0c185c517ce 0xa7640d818484af 0x292411642a3837e) (w 0x2a42153c1a914f6 0x2fa222fc22b03c2 0x16d23e3c1850336 0xb4432418b8316)) (q (w 0x9c60e485f805e 0x219c10582a2919f 0xa8e130829b1362 0x259246dc2d9168d) (w 0x13d42a64a858356 0xfc462684b289eb 0x31c56b4ac5945a 0x29560058a54960f))) (q (q (w 0x2652438c00910e1 0x170c5ba49958b7a 0x2dce2e28be696af 0x1902165c3310595) (w 0x30c4651416f82de 0x2dd60bf8ca08c83 0x31fa2f3c5bb0bcd 0xccc01c4b93816a)) (q (w 0x170e2e1831a8073 0x253a490c1731241 0x1d5c395494f82e6 0xc5456b831c8eaf) (w 0x16fe2df8c50863b 0x262079c5b901e5 0x2c17e40998b7a 0xe61e7803885fb)))) (q (q (q (w 0x253a1e7c5bb0a51 0x2b5c5d04529824a 0x16ee22e8b328b73 0x2afc44f82571015) (w 0x16f609589de84af 0x2d9a405c981077d 0x5cc045494f8436 0x19c3af81089303)) (q (w 0x157e2af843c93bf 0x62a513c2f3144d 0x18c416840c7818e 0x11c42aa8b188317) (w 0x1f463a86fa9667 0x20d41944ba180de 0x1cac08886f2978f 0xe8c1c74be78e22))) (q (q (w 0x2dd60288b74871f 0x1cd439d87e70d1d 0x302e565854a8d1f 0x1fec2f68c2316b5) (w 0x307606384a30a9e 0x1c7417785c30ded 0x1c445ad85ef0c76 0x170e25180c70a9e)) (q (w 0x2d6c2f7863b0635 0xcac56b85ed05de 0x31c3ab432b862a 0x1b9237bc7fb0e3a) (w 0x1bdc2f64c2198c6 0x1fec19585ed9842 0x2a7c4168c8c8657 0x2ac45d281849863))))) (q (q (q (q (w 0x3d45c88af29897 0x6145e881e50c82 0x314a5c8c4b11896 0x242c2364bd18b66) (w 0x242e64f8a9e88db 0x8aa626c53911f5 0x2b0c2a54c51905a 0xc6c1204c578a5a)) (q (w 0xb9c0ef86090c32 0x28941708169058a 0x2c01e882b0116 0x279407a8c91009e) (w 0x88c11081cb0402 0xf0433186430c2e 0xce461f83c500fa 0x29fc3ae81870382))) (q (q (w 0x6140db84ed1176 0x14ec625852f0df6 0xfac4e287d90b66 0xcd425188fb09fe) (w 0x31c44d87dc8483 0x327c5c88267003a 0xe440bf800b105a 0x1dc4499853907a2)) (q (w 0x271448783330482 0x90619a84a311f6 0x74063803b0fb9 0x20b464f822b04ce) (w 0x5fc1078a03000e 0x128c47d853907a2 0x243c1208b93066a 0x110201dc4090666)))) (q (q (q (w 0x18660038353182e 0x198e25187d91406 0x1f64331861903e9 0x86400e8b890432) (w 0xa42204619818e 0x7f4116800d052e 0x98430c86fb0336 0x9045c983eb138a)) (q (w 0x6142048333121e 0xcd447d803b0a5e 0x544377403b8946 0x294c111461982d2) (w 0x198e03e85b10c2e 0x1dc63ec86ef8396 0x1dc4501882b05c1 0x11023b8cc310df6))) (q (q (w 0x280c003835301d6 0x30c400e877105ae 0x9045c9803b144a 0x243c20483330946) (w 0x189a01dc3eb138a 0x1c0c120c6e50196 0xa4017822c8ee3 0x3222017c0e30882)) (q (w 0x3143ec85b10c5a 0x7401783530882 0x1f643b8402f8486 0x90c01787708fbb) (w 0x243c1f589c50fb2 0x2332017c4090666 0x1c4438e82ef0236 0x984499c7d90e56)))))))))) (q (q (q (q (q (w 0x90c4e2802f018e 0x55a017c4a3121e 0x4be099812f0096 0x2e4637d807d1839) (w 0x17b240ac81502a1 0x24622f6c3150946 0x5d40a84c1782ea 0x44446686f305ce)) (q (w 0x289438183770482 0x446388811b018e 0x44438e82ef1199 0x164c39587110236) (w 0x27143ec890f0486 0x128c1f585670832 0x2f4446087388223 0x1bcc35385a105ce))) (q (q (w 0x19f4218891b001a 0x1c0c120877f003a 0x1f6412187370e56 0xfac2b3856f138a) (w 0x99401784a30076 0xbe487811104c2 0xee2b385990881 0x283c0c2894d0039)) (q (w 0x994006801d03da 0x2b5c044871c8223 0x232c39b4089982a 0xd241e1833716be) (w 0x1bec51b807d0672 0x17bc32f863b0112 0x1fa461081610bea 0x128c0c285a103ce)))) (q (q (q (w 0x32c132800d005e 0x98438181110dca 0x28dc21a88b08113 0x7b45074111805e) (w 0x3404488df0222 0x2752044c26504c2 0x281c60486f314c2 0x18ac088c6e50196)) (q (w 0x1cac38186e50196 0x19418481548483 0x69412081848b43 0x7437d84d3030e) (w 0x9840448431069e 0x22625185b30486 0x3d2120cc070df5 0xb722fac82b03d2))) (q (q (w 0x19ec1848831173a 0xdf41e784710ff6 0x1cac39c86dd0e6e 0x162427485f50c57) (w 0x70c0c28a770216 0x10d42b784cd09a6 0x2242b6856907a6 0x15a2044c02f0946)) (q (w 0x15b421a84cd0b36 0x17d608d8b168387 0x23a0e1c1c315e5 0x7ac02787d30a86) (w 0x552047c61b105a 0x150c31a861b920a 0x128c37d8593042a 0x19ee2518a588c6b))))) (q (q (q (q (w 0x18d40aa8057042d 0x18d633d80630b26 0x1cc43a2860b0e2d 0x1f43da82391816) (w 0x2dd440a460b8aa2 0x84c305873182d2 0x12e433d863505ce 0x16cc0c38b070512)) (q (w 0x30458f808f0e3a 0x6140d6800d005e 0x6a400e86fb0346 0xfd413380c709a6) (w 0x2240e18435099a 0x133a047c4a30b26 0xec266460b8b36 0x159c14a860a8077))) (q (q (w 0x159c0e1802f0b12 0x223c5ad4295811e 0x1fec2f644cd96b2 0x20d4186863580de) (w 0x21410b430d8946 0x1d5c3884085844a 0x1bb408783ce844b 0xf3e38787150e2e)) (q (w 0x8340aa87fb0eae 0x128c2c980850456 0x8ac0aa8634810b 0xca40428a21042a) (w 0x16cc15e830d137e 0x2160d785930946 0x2d6448982ef1039 0x2e143fd854f079e)))) (q (q (w 0xc340b98814861b 0x164c25180850572 0x3d60f280f4810b 0x3d404285330a8d) (w 0x128c2d981af0992 0x61419b803b0c16 0x2b445888df09de 0x2400583770152)) (w 0x159c2b78295144a 0x2240e18243011e 0x3b805e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17531416866987303042629638),(8,53174921293828390166853861944705859594),(14,14966702233),(15,133605495619799),(17,247723820579029014),(18,8929224050653896237191),(23,8966135555948604465332),(28,8892303533211192443049),(29,8966158075596545646772),(33,2990435),(54,6346400623067902591112),(56,222654258888719),(65,995408228329308296),(76,59379802447931),(83,8117414157133615882380),(93,64383048328715367900954771),(97,534854175943384603354314457224),(99,1581239),(109,118477903405421912725274630),(116,8966085996559346221191),(121,66528171884636),(136,86447641614618029808082991),(142,27202970889757340920266758),(151,544759510679549847462451773586),(152,176477455179814),(159,1292595222643753051),(160,122608499925149),(162,8154397733216500940936),(164,1094478076094898315),(181,4685776416824698670783515229126811),(183,4722659247085215490062),(184,1630365194696540251),(190,222104838832168),(197,1878034033922162714),(221,7626502960197371243598724087554092),(226,92919471128716),(230,2176963526717933445159),(236,13355924648406880313355),(237,17531121683048928624328710),(251,599233709365912283562754015403),(254,100617059377291),(260,1414190210337841178),(269,3288653839),(270,11142342363015744405542),(274,70730204065641540535156768),(279,1062952328142102685),(287,4132304886632685076520),(288,102815948193838),(298,8855473083357954695207),(299,75264598474126657528004790),(309,134704335896755),(313,3408064),(318,134702188298408),(322,8966135536155247419546),(334,102815881298074),(337,1094477526070411414),(338,8633486098044773679118),(339,1040455773099319471),(351,136352328212647),(357,999917328266371207),(362,1414228700761120794),(372,160950038792278780000107315206),(376,72544035498877165318299690),(378,108203325476538536287461383),(380,15503999145),(382,1094495120404111499),(390,594281949061075197289170894898),(398,1441187618913386528),(403,15772016779),(405,8634058113479888535566),(407,34457559077345613054541842),(413,576523981403414615),(414,12483715223),(419,4722884429816101527578),(427,15705260107),(434,69521425977625283500105928),(439,6198826668279202939014),(440,1094503917571219657),(441,36574249208843640758485018),(443,133605830647955),(449,1058470169931014317),(454,9482684926257677164683),(455,128657491894475),(457,8634076146023963771018),(473,1094478076094881819),(478,1504261105521393734),(486,127004733890631),(487,594281949061048159196047704122),(509,599233709365912283561411625098),(516,133605831155925),(518,134706416476340),(519,65289853522512868277403784),(522,7932924208295196278922),(523,38385170492571267276562905856058064922),(528,1153027620029595805),(529,129667846083137943130816526),(530,1540287703315832914),(536,1040455773166362759),(537,14564253847),(559,1121502422638125198),(560,77380440032896890051510454),(561,102816082657450),(566,3394610782210772647950),(574,8634076146574324023435),(584,13208765039629923311714),(585,140750441898141),(586,3431499767861029175324),(590,11409670190),(591,8966117539351138853014),(614,65892212823396703455674382),(623,13208413748962376736809),(629,1085494518957662409),(633,1153058409979445449),(634,1153058409979445417),(652,136902151143596),(656,1292591923504832554),(660,8892317028064202793099),(664,1058458625931436205),(666,6936818045462168944774),(670,1657386792527921232),(672,38689795678261537136836622),(673,15906709713),(674,77380144830936418998681800),(679,12886179873),(687,74055672591455035493900486),(689,34456525915544701768949770),(699,1666395090622799925),(702,921066079282282640084342104116),(707,1090003059340124272),(713,133605629862103),(715,1121529912777916594),(720,8117409660680814149780),(721,1058470171944280203),(724,4169446096402129584154),(728,3539072),(732,8486367065094702358570),(733,9187573043827760636039),(734,986391134678147211),(735,66528037625944),(736,66524815949856),(737,594281949245646220819508199438),(742,213856219643910),(743,1666398390298755122),(744,216055242899462),(745,218254266155014),(746,213308745809960),(747,34456636623030742931537938),(748,222652312666118),(749,224851335921670),(750,172627285393437),(751,3449143),(752,3837386676579804241942),(753,3514655),(754,3547451),(755,4169446096402129764412),(756,105556270645270),(757,3514649),(758,4746636033498896244060334636892174),(759,3383583),(762,1558304301049856059),(763,70370891874318),(764,2351232),(765,140750441652377),(766,282281158557949450902709796903),(767,33853944816841031007174696),(768,1288149344155197472),(769,3187043),(770,3186983),(771,103366643826827),(772,3186987),(775,1035927981598785704),(778,1734183115005916004366),(779,3547439),(780,66498004475290311619412001),(781,544756488364870199902244790408),(782,3186995),(783,77380403125892995611984040),(785,38690090862208706373009430),(786,4243021385370123321366),(787,70372435574806),(789,4868357726708143512732699705622554),(790,3547447),(791,1504317184104259671),(792,3416379),(793,15975362285431414972430),(795,765696606766293043),(796,175926223003696),(800,1058470169796796589),(801,3547457),(802,999917878962176135),(803,3099395317538511470598),(804,504449343190302792),(805,222656742391880),(806,224306009833544),(807,13208337187767973240879),(808,1085496715363328157),(810,1049465169229766826),(812,8634076146022420430995),(815,3481935),(816,3514703),(817,1035927978443661354),(818,1094478076094881946),(820,3187027),(821,3318099),(823,3449175),(824,3514711),(827,132506990739649),(828,8634058061795526180890),(830,3514715),(831,9150666051479267631279),(832,1090000867430719627),(833,4722776358269995270214),(834,4722848424660730306640),(835,940939013525417476616874319901),(838,3449191),(839,8929278100440655659046),(842,33853797224871843798065196),(845,9187568552323835429075),(846,3416427),(848,8117288054694580748427),(850,633900564306647844700552495256),(851,8965964399368870273158),(853,3481969),(854,73448995856160252103032966),(855,4868357718847948636111161725935648),(856,3416435),(857,3449203),(859,851283145454321821),(861,1004422576624476253),(863,3449209),(864,70370891874326),(866,7084252318284749471770),(867,132504104689821),(869,4362469405),(870,70376529690716),(871,508942496047685664),(872,1288059733152104473),(873,576509136654090295),(874,3440768),(875,3473536),(876,4722884453457749278807),(877,36573880323514957748928556),(878,16108044397),(879,117659959230487),(881,8929264580848835207334),(887,1035927981330006063),(888,981890282352754721),(891,70730203930517053133774880),(895,1094495120403939478),(905,1035947773545725979),(908,1035945574924869696),(915,981902378725490711),(920,36557664567297190284900810823111368737),(932,916150591401302634678472015922),(934,14832836817),(935,2629919),(936,65893541538462498778742816),(937,136354877808745),(938,136352328237229),(939,70730204047610645324455968),(940,8191327264458348617875),(941,12482994203),(942,1094503917638443206),(943,119311441690777),(944,544999334170386520),(945,3383424),(946,38690090808156164995727385),(947,70376865202264),(948,3481959),(949,4722884455657577693222),(950,100617260703894),(951,1094495120404390089),(952,100065759723570),(953,2213875031463086571546),(954,3547423),(955,1058448728514674830),(956,11142297321521979711530),(957,111829881506892948957519927),(958,136355549790400),(959,3506304),(960,2482463),(961,247718872374001686),(962,576510784042172430),(963,11142315338119512449038),(964,1121523314097250473),(965,1094477525801844870),(966,136904164515997),(967,8633923006042299809964),(968,16645005524),(969,6936682921528952782988),(970,968374536944009367),(971,999917328803635350),(972,9445818460808272208006),(973,130873119857278283789377561),(974,1099011914909302966),(975,2629947),(976,12953419929),(977,93693927983656080322551830),(978,120407060603014),(979,936843841725644936),(980,265739867751890958),(981,102814874558598),(982,576519582752784426),(983,127005875364010),(984,71031291808897980798419078),(985,3481903),(986,316932297315451575566598406158),(987,157783609884694),(988,2547999),(989,16711925953),(990,4722830383870988599310),(991,4722830383871055749134),(992,96218878427275),(993,1040432131183337622),(994,3416445),(995,8633913996644156039340),(996,842269349062525062),(997,842267148361449518),(998,129205167055014),(999,131945757810735),(1000,98416693690502),(1001,1094504467595583658),(1002,3416411),(1003,360328654267564046),(1004,2031745),(1005,16644964481),(1006,136351656902706),(1007,1085494517078286505),(1008,1040432130981970062),(1009,1080983769819512859),(1010,13208413754460270542886),(1011,128658296430691),(1012,14631010331),(1013,183623811121199),(1014,999917329071677587),(1015,9445849990953869033640),(1016,100617059377294),(1017,70370891841550),(1018,157233317101590),(1019,1085496717980688557),(1020,8633918497494601515146),(1021,14631010397),(1022,72846304000435343800713352),(1023,129206173802669),(1024,8855495625552462225580),(1025,576510784042295328),(1026,136351657074840),(1027,94018982731912),(1028,1153054011463368893),(1029,100953497283102588009054222),(1030,1153054011463368876),(1031,1153054011462877353),(1032,8486484158686758821927),(1033,103366643761203),(1034,544751652587908354480348020884),(1035,7969930299079226892424),(1036,66497856869826268782346380),(1037,12550840474),(1039,17833685210871661313736710),(1040,1918659564040838266886),(1041,32340684347767820887670790),(1042,11142315338119445266446),(1043,4722884429266077171738),(1044,12323145694153301082126),(1045,129207784136843),(1046,129207784038539),(1047,8191345281055680061587),(1048,3481963),(1049,1418692713071067178),(1050,103915594293390),(1051,11585073225236054728730),(1052,4722848401019082522671),(1053,1396172513025081391),(1054,8191340772507713495179),(1055,1711429987989159996),(1056,1094495120404332698),(1057,864776894657568827),(1058,8191349782456284315798),(1059,136352328163480),(1060,1711489367120158827),(1061,1121529364297220297),(1062,13872528070710125060121),(1063,8634112159971199967296),(1064,71636972226331059042861204),(1065,77380440032895240448442568),(1066,576520133112717354),(1067,1914056233065988110),(1068,1094498968963309715),(1069,824257699600761002),(1070,140750441848992),(1071,1094484123408851079),(1072,136355885252797),(1073,58337054090517623562469515),(1074,1094477526070509718),(1075,1094477526070542490),(1076,869297544030929050),(1077,981886983817609243),(1078,133605831188693),(1079,8966135555399117086874),(1080,1035948325248360595),(1081,999917328870744214),(1082,8080516178031825715357),(1083,118209782145162),(1084,999919527894032538),(1085,1288077326546059289),(1086,1094498968359362743),(1087,124807925784691),(1088,27506272503542194532073478),(1089,70376865300568),(1090,8121114712),(1091,576511335945879578),(1092,576519582350270546),(1093,3357685765020355543046),(1094,127007620407462),(1096,8634076146574324023500),(1097,247725469443760142),(1098,175926222782493),(1099,130307833176253),(1100,1630365194696540234),(1101,109412682498185),(1102,9445849990953801924781),(1103,136905372786896),(1104,9003105606937009897652),(1105,28110587807869520008265734),(1106,70370489188366),(1107,9445818460807399899309),(1108,1288061931168702486),(1109,7674746346958362968204),(1110,70371898556442),(1111,1099011914909311159),(1112,1117026313418997970),(1113,4243142982560062373917),(1114,1085497818096238760),(1115,7453250304037310546059),(1116,8966176068551893532811),(1117,1085494518957400233),(1118,3408000),(1119,65289927079803932852248712),(1120,63779258589244),(1121,119861063278730),(1122,576517383058546710),(1123,69521204589670402100478086),(1124,16712081630),(1126,576493741612089370),(1127,1094477526070321287),(1128,8486502191785355919560),(1129,1053958323832209555),(1130,1950088878576943126),(1131,1288077325875019802),(1132,13208413754460270772294),(1133,986392234793754779),(1134,7711662364099907764364),(1135,136904701657257),(1136,1121523315976364201),(1137,1121529913046130869),(1138,114358605643809),(1139,8966176093294126874824),(1140,8966176092743431536844),(1141,1121530463808970968),(1142,11745321099),(1143,1080992019110232231),(1144,1558296054712582203),(1145,8670969634721743126733),(1146,66799055180945065252061320),(1147,119860459298951),(1148,170430141227058),(1149,1062978719844090060),(1150,129206643695786),(1151,869297544366366874),(1152,856757880895007686586844528662),(1153,1612380482799722594),(1155,4464621023177971605563),(1156,1040434330005119131),(1157,8855495625552462045359),(1158,103916399558813),(1159,133605831123122),(1160,224854490456104),(1161,72544183234994528905068603),(1162,9187573055923462799573),(1163,3210111812980367835146),(1164,1153027619090071709),(1166,936831745017315463),(1167,9150679551831715512498),(1168,66498926902594027526504601),(1169,4362469408),(1170,186368428949510),(1171,1032515441575166139564779077658),(1172,1292603469584891964),(1173,986403777450582091),(1174,576490991020883993),(1175,70373106745376),(1176,1080993118353596618),(1177,1117012567241736242),(1178,96218677207186),(1179,27506272508045244336586758),(1180,3357699280767241740306),(1181,1117024664621220021),(1182,1153027620029702304),(1183,1153054011530477741),(1184,190221619183645),(1185,999917328870269063),(1186,14020070494803673833564),(1187,73148203422957272563351750),(1188,127008760971369),(1189,13355960682153648021546),(1190,102816082665611),(1191,1396163716932050959),(1192,34759827421229969580310534),(1193,34458149440711615975153682),(1194,132506722107585),(1195,9150679564477508780242),(1196,1094504467595583690),(1197,8191327264457341984921),(1198,183624683593798),(1199,1085496717980950733),(1200,106115557032093),(1201,1630361895557636173),(1202,127008761258150),(1203,11806492730053185994799),(1204,8523395679932774531207),(1205,8929066404872709161106),(1206,73450471757835527735664806),(1207,1058449279075721355),(1208,63475173277808086433841299),(1209,77380144839949663822274726),(1210,35738087718944),(1211,27506272508045244403736594),(1212,1878051077896093722),(1213,8855495625550381531290),(1214,1058452027854921882),(1215,202317723664461),(1216,707149263667298440),(1217,1040455772025577647),(1218,121510733349021),(1219,8560329705972183711912),(1220,73146875099735434166681735),(1221,1540294300318351379),(1222,1121528812595183789),(1223,136903762043084),(1224,1950129011758071840),(1225,9187568552323835470040),(1226,175926223003680),(1227,8966117539901095518355),(1228,14462706747891402465286),(1229,8929070911221921120426),(1230,18438258805648117498970122),(1231,576524531696156754),(1232,842273746773524627),(1233,91276076326414622486913038),(1234,842273747780214938),(1235,140753662451793),(1236,4722884447410435317786),(1237,1004420377198420115),(1238,1288059731944095769),(1239,1067475172176052429),(1240,1094478076094898330),(1241,1121529911972421813),(1242,779210707002572936),(1243,8191340768109532520602),(1244,1711434386572542012),(1245,1842034374364004401),(1246,1288077325875019790),(1248,102265050898493),(1249,1121529913046376658),(1251,8966117537701803770003),(1252,851282596369686674),(1253,1094477525197996179),(1254,1089990971155439762),(1255,12618090910408166268950),(1256,1359887),(1257,1396163716931960857),(1258,12885172249),(1259,576493741612023834),(1260,238047958712342),(1261,1612413468148555814),(1262,9150638968851158327395),(1263,532362579718464875734703906952),(1264,1666398390298886194),(1265,1058448728716075162),(1266,1094503917571096746),(1267,4362559536),(1268,224854087524358),(1269,108203104088588605979025455),(1270,1747432393037717551),(1271,222657211752454),(1272,11806492703664504217632),(1273,1819489987075645487),(1274,102816485294234),(1275,11745411207),(1276,1058449279075868826),(1277,1094503917571219669),(1278,1044962122311000233),(1279,1094478076094881962),(1280,8670987648019666911370),(1281,1058470171877130378),(1282,1094478076094660755),(1283,1288079524898250777),(1284,9445818460804581007502),(1285,1121529913046163637),(1286,1094498968694833299),(1287,127005338452137),(1288,106115557187752),(1289,1094498968694874259),(1290,106114953085081),(1291,1288079523354746894),(1292,1896072624640639014),(1293,157240564908046),(1294,8523382168583801094294),(1295,864795044317855900),(1296,130304208887976),(1297,98416425255046),(1298,8966135548799832473746),(1299,14020102020550418194477),(1300,8486502191235264069766),(1301,103915929821352),(1302,1094498968963571890),(1303,1094498968963571893),(1304,73450582456316567458594962),(1305,8929066404873044705419),(1306,16711516313),(1307,8523413684433464967302),(1308,128655343083563),(1309,73147133372170714242826386),(1310,1040449725651321031),(1311,31131758528153741401669642),(1312,129204025663563),(1313,576524531696025650),(1314,1396179110363324454),(1315,35738087735338),(1316,127008760782983),(1317,1896085819988271208),(1318,8523395679932774949014),(1319,11745189927),(1320,1089992620221554834),(1321,126456051392551),(1322,134156727279763),(1323,1414162722278776874),(1325,86447346507247450219020379),(1326,164378196393990),(1327,129207784546474),(1328,140750441783453),(1329,1089974476467519658),(1330,1504258906229702670),(1331,70371898556438),(1332,12886179901),(1333,936861433173614728),(1334,103366643802282),(1335,103366643802285),(1336,119860459298963),(1337,824256600088977543),(1338,136355751149746),(1339,102816283992218),(1340,8191340768108727459987),(1341,1040455773099180166),(1342,1094503917571063974),(1343,1094503917638443174),(1344,12765664863547799822362),(1345,11745444009),(1346,1040455772226838663),(1347,995415378779332754),(1348,842269349196808334),(1349,8855504637700055998634),(1350,73450730043779953600913542),(1351,968374537145409671),(1352,16711688364),(1353,8486321992267675230262),(1354,13577884630816545112111),(1355,3357699280217485934598),(1356,11745443979),(1357,12550791307),(1358,11745435790),(1359,8670987648018593210506),(1360,129205569806511),(1361,1099011912359174291),(1362,12618090917005437362198),(1363,127008761045127),(1364,11745435783),(1365,96217066496134),(1366,96218677297287),(1367,11745288327),(1368,1085496717980590253),(1369,8191345281055142944907),(1370,8670969634721742692491),(1371,130303873360038),(1372,128655344132265),(1373,7969898749689559433364),(1374,7969898769480768733332),(1375,136905372827879),(1376,132504104698016),(1377,1062978719844090065),(1378,601709589444483044662576472214),(1379,1058448729051619497),(1380,1558304301117038618),(1381,16174973137),(1382,170436315504695),(1383,13355929156955920621615),(1384,1121523315976298665),(1385,1049453073729175692),(1386,936841642433953932),(1387,1572993),(1388,1117024664621293736),(1389,1085473625619144864),(1390,136349643120727),(1391,136353804386393),(1392,11745411211),(1393,74962256293718162515812518),(1394,136905372811433),(1395,1040430481714544807),(1396,999914576467411037),(1397,16175055041),(1398,1441218405574549536),(1399,1053937981793214605),(1400,8121024600),(1401,1117026313418735794),(1402,13208386729564038815782),(1403,1067481767030939814),(1404,1153027619023028384),(1405,8966090515553142907027),(1406,136905372827856),(1407,11745214503),(1408,11744370703),(1409,224308023345251),(1410,119860794843274),(1411,14966775937),(1412,9150666051479267508390),(1413,96217066496138),(1414,9482495751430874677409),(1415,614090803558139169737283010694),(1416,824254950284607626),(1417,1080993118353195178),(1418,12618554848791562485782),(1420,1630361895557619754),(1421,981870491076845706),(1422,129204361732262),(1423,128103306305670),(1424,1058444880224018600),(1425,9445818462457674096811),(1426,1117026313418793143),(1427,842273747646120104),(1428,1116992770998689846),(1429,8043694750228364476572),(1430,1693419988130340967),(1431,129205234262191),(1432,1099011914909573335),(1433,7343088965789655503639749220188186),(1434,8670969634171383144587),(1435,6899906535768945041562),(1436,140750441906333),(1437,1094478076094898346),(1438,1540297598853333017),(1439,842270998598623371),(1440,66528171753532),(1441,1032515441575166139012942635034),(1442,11585073224686030266394),(1443,986391134476779675),(1444,17181663447),(1445,1058472918575866025),(1446,1396179110363324438),(1447,136901480054956),(1448,16711606444),(1449,70373710807054),(1450,1094495120404078731),(1451,11806425149670160719904),(1452,119857236893723),(1453,10552519480646496944142),(1454,75264524655623515695136942),(1455,14630608971),(1456,12885401659),(1457,183623408468015),(1458,1932092074401251350),(1459,170430141227046),(1460,1292580925502537766),(1461,67103352950441142341681286),(1462,842273747645841542),(1463,8966176069101918019757),(1464,77380402909691622035030168),(1465,136905372631213),(1467,1441222253865304089),(1468,777516413555760094553181634604),(1469,16108069005),(1470,968358042658816138),(1471,118207768879242),(1472,3506368),(1473,136905640812658),(1474,1966209),(1475,65894279435249244284600468),(1476,12886147105),(1477,122610243788823),(1478,175932329959456),(1479,13355951674954057474095),(1480,70730388663688867928719516),(1481,8486475169636828995731),(1482,1058470170803527819),(1483,1099011913835569335),(1484,1040455772226904243),(1485,1067467472507240590),(1487,1094498968963342483),(1488,15772000271),(1489,222109000056931),(1490,1085494518957334697),(1491,846779546430816403),(1492,10847144907794660253719),(1493,74962256293718159898493070),(1494,9150666052579115155622),(1495,1049465722005479594),(1496,936836693692047406),(1497,1666447868389384290),(1498,999917878961627271),(1499,106115557187737),(1500,1914089222441812010),(1501,213858971246598),(1502,77380440019381143165788331),(1503,62129588420650),(1504,1085496717511073962),(1505,9187573055923462774873),(1506,8966135553199758000274),(1507,9445602256686251507854),(1508,66496823744058005826723980),(1509,11745411087),(1510,213858702778378),(1511,224307486441571),(1512,1085496168560713897),(1513,1693488158186807399),(1514,1010267275345448851108805279782),(1515,4722632225487585665066),(1516,2176950012070290743302),(1517,1053912687723634714),(1518,213862125977699),(1519,8965964399368870363290),(1520,8966176092743229816966),(1521,14832845001),(1522,1062978718233125037),(1523,1094494568701984896),(1524,1053944579131539622),(1525,1067481767030939687),(1526,100615582834826),(1527,7261399777570449922909246547361830),(1528,1288079525166833696),(1529,130304678666394),(1530,124802153930794),(1531,11141234734),(1532,34456525915544701768908806),(1533,66497856824778177679360139),(1534,77380440028388890766655667),(1535,1121528813870096557),(1536,11142045110595588571147),(1537,869297543829495962),(1538,75264598230903135491145862),(1539,102816082665614),(1540,157233317150742),(1541,140753663525076),(1542,1040455772226789511),(1543,100616858042521),(1544,12282331289),(1545,1153054009718284457),(1546,106115422871725),(1547,1153027619090047129),(1548,576510782230208526),(1549,4722776342875020197913),(1550,70730388663688867928571918),(1551,9187564043223696793773),(1552,10470228001),(1553,2351296),(1554,2973824),(1555,761196308224655500),(1556,846779545893945483),(1557,119857237680263),(1558,6641584559244304302216),(1559,6899861494274374975636),(1560,1058470171877269679),(1561,6899893025519281840267),(1562,119859250946183),(1563,1062944631224893501),(1564,601711403312841325522302951578),(1565,8117490718327281238164),(1566,66196547657538609962229900),(1568,864738960902316064),(1569,576522879072854048),(1570,136901278662809),(1571,7674566196924746129544),(1572,1117026313419038930),(1574,8855495625552462184620),(1575,1089987120515678387),(1576,1058470168991449227),(1577,1153054011463360681),(1578,1085496168560468137),(1579,9445818462457271369933),(1580,869297544030822539),(1581,34456525915544702910005271),(1582,1121528811319722141),(1583,1099011915513651410),(1584,15503581319),(1586,12953329692),(1588,1117025763125854268),(1589,986394433816969373),(1591,96722736381154323641933856),(1592,15637840044),(1593,183631797108750),(1594,129204361732238),(1595,140753663525033),(1596,109411206029450),(1597,846779546028269711),(1598,1396172513025007638),(1600,2744448),(1601,8966158069546815512711),(1602,8965964399369407144070),(1603,224307956056145),(1605,846853145309220564801958363154),(1606,129205167054990),(1607,8929282597447173267625),(1609,56826413324833400558870668),(1610,62871522182373698807464076),(1612,8117432186374928293921),(1613,78074721927201),(1614,102814740209757),(1615,1080993118353318027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570460,get4 s2570460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2160338b7b11f5 0x1c42044c6ef1625 0x1cac38186e51836 0x183a07ac4a3011f) (w 0x70e0c281af83ca 0xa562d9859b08c1 0xed61da83a90a21 0x15b2264ca9d0385)) (q (w 0xcc458583f51726 0x7c42ce84c9189a 0x128c0e1817f1626 0x13262d984610076) (w 0x2e1401d817f0111 0x1bba044c4c90df6 0x13be37d8b850076 0xca4299c169011d))) (q (q (w 0x327c4c782130d4a 0x13bc5018a5f0a26 0x132400e8089030a 0x2e1425185b3052a) (w 0xa5637786fa8113 0x228464f890b1406 0xbc25180890b12 0x2d3a044cb850076)) (q (w 0x22bc501879103d2 0x5ec04844c9993e 0xed4415882d02aa 0x200462681f5061e) (w 0x7406080c70b26 0xbc0448a130992 0xcc445543b58946 0x55456188fb02f6)))) (q (q (q (w 0x7ac106820f0266 0x164c1da817f0416 0x132400e80c1018e 0x128c01780891426) (w 0x5540bd836e876b 0x20ac416804f0426 0x146c289817f000e 0x3041da8b131406)) (q (w 0xbc2c984a3003a 0xdbe04480c71426 0xed65ad886b02c5 0x612264cb850bf1) (w 0xed403787f118ea 0xdbc48580890992 0x20ac09944c98946 0x182e1c1830e89df))) (q (q (w 0x1322042c08502a9 0x164c06080850c32 0x182c50984ef005e 0x31c1b784a31216) (w 0x314450140858112 0x214154818503ca 0x216251808906de 0xcdc4c7834b0071)) (q (w 0x23ec2978185005e 0x128c04285b318ae 0xfd4132856c8113 0xd2c216803886df) (w 0x3404483371162 0xbc50181f506de 0x315c47d852f030a 0x22604284a30b66))))) (q (q (q (q (w 0xe621684350071 0xcdc01c82ab1161 0x23ec2978185005e 0x21425185b318ae) (w 0xbc01c833683eb 0x315c47d852f030a 0xe604284a30b66 0x22c44c787990881)) (q (w 0x13dc0fa80eb0072 0x224003800b066e 0x61401d802f003a 0x16cc62b88fb0a5e) (w 0x13d201cc4a3010a 0xbc45085891596 0x14bc0c280391862 0x2142d98c5711f6))) (q (q (w 0x284c58540898946 0x2240cd822d03fa 0x23ec29781850072 0x21425185b318ae) (w 0x2163558a948073 0x22657982431265 0x66e06382ab164a 0x15b20fac96d10f9)) (q (w 0x66a0fec437052e 0x1b742d5419b8946 0x1ce45ab863d0f8a 0x18c1b1861b05ce) (w 0x18e00683530e62 0x55417386cf0e71 0x205419b816900d6 0x1c740318c350696)))) (q (q (q (w 0x128c01c803b0b26 0xbc0608b07018e 0x18e0cd889b1426 0x1bec5708c790459) (w 0xab4186844100c6 0x22c40c2856f0b3a 0xe401784a30ace 0x7d40cd80c71426)) (q (w 0x8b2031c29b0486 0x18fa035cae11616 0x5a4173831b010a 0x3074032809502aa) (w 0x128c61a803100de 0x1bec38e8b070b26 0x8e43574031818e 0x21606387310e72))) (q (q (w 0x34042807d0b85 0x1ac37d871d0062 0xdd41b680c1030a 0x169442982ad09aa) (w 0xec01785930b66 0x31c5098b070072 0x9ac21a842d0336 0xc614d81f500c6)) (q (w 0xc4161806b0039 0xc60cd8a13018e 0xb0c3f78af70039 0xc40c28b730b66) (w 0x31c01c803b005e 0x4ca018c1f50336 0x7f4018406380a2 0x1ae251832a8063)))))) (q (q (q (q (q (w 0x21614c84370ad9 0x2e440d387c10019 0xc40cd8a13030a 0x1ae01c806b00de) (w 0xbc0fac2ad0b11 0x343568a9883fb 0x69c0fe826b8ad2 0x66c509806b003a)) (q (w 0x284c135406b8062 0xc400e81a70336 0x4ca0fac02f03ea 0x20d4115815503c6) (w 0x78e0d38aab00ca 0x1f439c82390f69 0x55440a82e702d2 0x6cc38e8c3516e6))) (q (q (w 0x61403281e30df6 0x2c1c01d85930946 0xc40c3819b018e 0xbc0fa80c100d6) (w 0x31c25180891426 0x83c2a3862a80d7 0x9842d983091676 0x2cfc0d94089830a)) (q (w 0x166c044812d1856 0x16241e9810b030a 0x98443e82a30ade 0xc4042806b115e) (w 0xbc2518a130336 0x1b12018c0390076 0x26043fd83cf16b2 0x183c0e5820d1936)))) (q (q (q (w 0x16cc504406b82fe 0x5fc03586a4810b 0x1ac15c808e80d7 0x183c106808b02d2) (w 0x128c2d98085170a 0x1e9c307406b82fe 0x10b403588ef06da 0x15bc2c48009144a)) (q (w 0x840138c071142 0xc40bf81b1036a 0x2dcc017803b0072 0x9c60388a10b12) (w 0xec01781b1036a 0x18a010c17f0062 0x27441da406b86ee 0xf3c48982ef1252))) (q (q (w 0x2dcc2a78ad70ff6 0x15bc01080390946 0xbc01888a10b12 0xae44e885ec8113) (w 0xe425187fb0112 0xc445085890042 0x66e0a08089805e 0xfd40aa80a90ad9)) (q (w 0x2041148aab0416 0x128c035859300ca 0x5560448021045a 0x30606080a91419) (w 0x13e41b685330119 0x289421686a5163e 0x16cc61a837700d6 0x2b5c0bf84a30076))))) (q (q (q (q (w 0x2dcc0aa801d0336 0xc401788a10b12 0x2052035c08900ca 0x74060806b0a66) (w 0x2240cd8ad702aa 0xc401785930946 0x2262d0817a80d7 0x1bec5b98b850cc5)) (q (w 0x21a40e581e10582 0xc401d85930112 0xbc060806b02fe 0x5562d9893c8113) (w 0x5fc5ef829505c1 0x5ec173875082f7 0x30bc610815515ae 0xc4251803b0112))) (q (q (w 0x22601780c100d6 0x1b9406589d11149 0x42c01080310e06 0x2b6c5c240c18112) (w 0x30603580c115ae 0x26320bdc9d10fad 0x1f641ab817b078a 0x24b4372417b970a)) (q (w 0x9020d8c7030337 0x17dc0d9c06f00fa 0x42c060816902f6 0x128c01c802f0112) (w 0x183a010c06b0042 0x8400e808983c2 0xc401d817f00d6 0x1cdc36e88548043)))) (q (q (q (w 0x1f2a01dcb850e56 0x86411682290102 0x3061b7801d00d7 0x5ee56b82b70fb1) (w 0x1ae533806b0df5 0x5a44ea84211841 0x1b94065817b00d6 0x16cc06081850e06)) (q (w 0x1ae1b780210062 0x1ac060c1bf0309 0xadc38e406b8042 0x1c4439c88c105de) (w 0x6120f1c1850e6e 0x15bc2c481e315ca 0xc4010806b1142 0x304a010c02f0072))) (q (q (w 0xbe2d983371596 0xc60b481530a9d 0x1ce439e87530b1d 0x1bc3f840398fb6) (w 0x275440187850df6 0x31c39587110dca 0x78e03e889280d7 0x6120fac2a50e55)) (q (w 0x743b841fd94de 0x29bc3ec82610486 0x12c5824241830a 0x14bc10b854b0a2e) (w 0x145c1d48390842f 0x2caa10ac2150096 0x9ae25185b314c2 0xd9c220891d01d5))))))) (q (q (q (q (q (q (w 0x169442983750a86 0x9ac2988517131e 0x12c415e8217042a 0x9942b281850946) (w 0x90417085b304c2 0x842b081fd003a 0x1ce409f8110842f 0x4fe39587030e6e)) (q (w 0x229a135c4a30b66 0x9ac47584e908aa 0x7437d82170966 0x614253824103fa) (w 0x16cc010856104c2 0x4fc55f87dc842f 0x83c259801d0df6 0x128c10b81e903c2))) (q (q (w 0x9841218185094e 0x1d4209fc5b30042 0x3210bc4a30a9e 0x20d41148027129a) (w 0x9841328217003a 0xc0c18482d705ce 0x325209fc185027e 0xd4c2c4844108ba)) (q (w 0xfd419883350ad6 0x3458283911636 0xc243ff8c2b00b2 0x12c416e82150606) (w 0x4fc53b84a303d2 0x162210ac021030a 0x132c2b584410826 0x4b458d822907ea)))) (q (q (q (w 0x78459f82dd0612 0x4b653b80210946 0x1f64096801d0335 0x4b63818a770216) (w 0xf140b8889f0e71 0x1f42f881f50d3a 0x16cc00e86fb0222 0x16a2088c7370e56)) (q (w 0x1ce417383090ff6 0x4440f08c1f05ba 0x29dc08584a7025a 0x128c39580210966) (w 0x72088c7370e06 0xc2437282dd03c2 0x5a40aa854f13aa 0x85409f81850222))) (q (q (w 0x5ac33c86fa8223 0x320c3d587fb0a9e 0x29dc0858111018e 0x12cc0c2813f0946) (w 0xed2088c021042a 0x115c48f412d8bf2 0x12c40e1413f885a 0x1f543ec88bc82ab)) (q (w 0x1fec3ab88f10572 0x1c4439b8b5f14c2 0x6142d981550e56 0x44425180c70042) (w 0x18040ea852082d7 0x66e39587110e6e 0xc5438881410ded 0x23e063808e8387))))) (q (q (q (q (w 0x294c3008a190be5 0x151c26a87350e22 0x16cc0478b850a5e 0x70c25884a3018e) (w 0x128c0b5801d0df6 0x4440108185094e 0x132c57d800c811f 0x183c114802700fe)) (q (w 0xae400e813f106a 0x5a4194820b018e 0x840c285b3011e 0x61404781411842) (w 0xae43ec8be6804f 0x61425181411842 0xb9c0c5408f8222 0x5e419485f116b2))) (q (q (w 0x1bc1da85ed0e22 0x50625187fb0b66 0x132c22081050449 0x12cc0a08bc7045a) (w 0x90c0c285b302aa 0x99c05680210aca 0x23c01380c70222 0x1b92082c4a30ff6)) (q (w 0x7437d870303c6 0x31c0138243020a 0x6142d98a61011e 0x1a8c3218994804f) (w 0xf142a586dd0a0a 0xb4a047c73706fa 0x1bc11581cb1066 0xbbc08d808f03ea)))) (q (q (q (w 0x1c4439b871d06fa 0x23b4006408f8e56 0x5cc03280a702a6 0x23e253808e820b) (w 0x5062a78c610209 0x6ac56b81050259 0x164c0a0808f156e 0x7425985b30946)) (q (w 0x23c510822b00de 0x12cc2c985b30282 0x6140888027003a 0x1cda047c4a30042) (w 0x1a7439c872b02e2 0x8a4263854704e6 0x12cc047820b0426 0x61425384a30b66))) (q (q (w 0x55400e80270042 0x1b92047c021003a 0x44407a410582de 0x9c0478b8915ae) (w 0x3d65d08162811f 0x184c310825316f1 0x3242e685d913da 0x13fc0ff8ba102ca)) (q (w 0xbbc4f88113022e 0x1c3c38d80f512ea 0x1dfc2f187630c76 0x3d656b85b10bca) (w 0x1c4456b8ba10f09 0xa242a886e501ea 0x3d625984a31712 0x1bec20b81a90f29)))))) (q (q (q (q (q (w 0x1c740cd811b05de 0x3d4258872b0e22 0x2b5c25384a31712 0x98c5708b0a81eb) (w 0x740d487c3045a 0xccc463414181ca 0x15ac1568589027e 0x50407283f504c6)) (q (w 0x444013808f01ea 0x8a209fc021030a 0x79413183271622 0x3d400e81410966) (w 0x840478185004e 0xc9c00641558222 0x740aa8a8f027e 0x23c07a81410966))) (q (q (w 0x840c28111004e 0x153c597812c804f 0x272a047cad70626 0x2a0a07ac1ef0f56) (w 0x46c17789d70396 0x2b5c395871d0e22 0x5fc251808f01ea 0x9c1938aa9001a)) (q (w 0x3d60378a9c811f 0x22fa047c027011e 0x32c01141118ebe 0x1bec38186e514a6) (w 0x742588b890047 0x3a2096c08f0042 0x143443387ab0342 0x71c2a38313061e)))) (q (q (q (w 0x9c0bf80210b66 0x143459d806a81d3 0x71c56b85b30a8e 0x9c251812d01d2) (w 0x3a6047801d0042 0x1c0a09fc7cf0e39 0x2b5c38e813f020a 0x9c0bf8b50820b)) (q (w 0x50656b806a827f 0x22e40f980590a2d 0x162419a85390282 0x128c21b88770ad6) (w 0x9c047801d02fe 0x1db4074812d027e 0x1aa074c12d004e 0x7409680e904c2))) (q (q (w 0x2b5c01384a3011e 0x1f1c0cd86fa80d7 0x5fc25384a310ca 0x8403584b30346) (w 0x23e01382a91712 0x10ec074c1c709a1 0x12cc01381a3011e 0x1eb2047c02100d6)) (q (w 0x283c0e5873716be 0x12cc56b84a70946 0x4b6010802700d6 0x4b400e81050df5) (w 0x4b437d807d011e 0x1ac01084b317a2 0x314c259406b804e 0x23e01080270b66))))) (q (q (q (q (w 0x15bc2b582430ee1 0x1b2401783eb0b56 0x31c013817b0ec6 0x23c296851d00d6) (w 0xb9c01385b318ee 0x14341148022805f 0x5a40df81c70cee 0x12c42d9802f0652)) (q (w 0x31c0108027011e 0x1ac01382b500d6 0x1ac15a80268047 0x1ce46128170805f) (w 0x5ec253872b0e6e 0x128c01380210046 0x222c1978470811f 0x113c1a2811b0496))) (q (q (w 0x23644bf871108a2 0x1dc43a9830515e2 0xadc0bb83290e7a 0x19f43468a070de6) (w 0x1dfc36a86a90bc6 0x1cd439c86e50ec6 0x23c258872b0e06 0x31c011802f02f6)) (q (w 0x84253802700d6 0x128c2d985510836 0x8e1858b388043 0x2e242e0821b0fe5) (w 0xa4437980230e3a 0x178c37280cb140e 0x8e36a85df0efe 0x46c0a883070e21)))) (q (q (q (w 0x5cc58081670216 0x592013c0bd0e56 0xa4458080270a9e 0x1c742a78b8c804f) (w 0x1c4417383b2805f 0x1ae4ca831b02c6 0x1a9c0ab803313bd 0x2f400e8593060e)) (q (w 0x6ea047c1730042 0x12341fa856b0ade 0x8ac4938c611556 0x72c10082430c1e) (w 0xbbc08d82d305a2 0x60404787110c72 0x16c42f286bd04da 0x9c062871d117a))) (q (q (w 0x177c2d98023003a 0x1c0c3bf85e30daa 0x18ec01785930042 0x1cf4251872b0ec6) (w 0x1c0c01182af0fb2 0x1f6439e80210b66 0x1052011c4a30e56 0x52464286fb034e)) (q (w 0x1ac173871100fa 0x178c18d802f132a 0x9643b1877f0c76 0xa7c0638b890e3a) (w 0x8e3ec80230042 0x189c3f981190ac5 0x2e240658c1b0d82 0x2b5c15987030dca)))))))) (q (q (q (q (q (q (q (w 0x9b42a882b10542 0x128c39580230042 0x8e06f80b68043 0x54a013c12f02a1) (w 0x2944243402f80ce 0x288428d406b8906 0x90c3e1408f8a22 0x154425384b50aba)) (q (w 0x41606c8704816f 0x4b6208874d0a89 0x4be25888df011d 0x4fe2c088e308c1) (w 0x324a0a0c3a10929 0xcc4da41558172 0x4b44c9416b8102 0x3642f0412d89d2))) (q (q (w 0xdf41df416f8682 0xd0425488d882f7 0x66e14081088317 0x108a0d0cb5910d5) (w 0x1f424e41bb8bc6 0x7544eb41c380de 0x1cc03c888083c7 0x85602a83b683eb)) (q (w 0x3a210bc85f06a1 0xd0c64540e98346 0x2e040dd8978844b 0x90603e837d04e6) (w 0x94e108820d1675 0x7a135c835181d 0x8454642959082 0x154442542978012)))) (q (q (q (w 0xe641cf85048533 0x2afc1d6889e854b 0x98c05587c2857b 0xb4e25883768587) (w 0x841f58457087d 0x243c2048b6a861b 0x315a187c3eb0042 0x84c0c2432b92be)) (q (w 0x2a4c383432f84fe 0xd9e307801c86af 0x22c21b6c69909cd 0x184c0ef439190de) (w 0x128c1f88942873f 0xece3c589e28753 0x27aa096c5c50259 0xc0433243cf89ae))) (q (q (w 0x104618089fe8813 0x73646681cd13ad 0xdc64fd8371066d 0x1ce439b87e71131) (w 0xbee17d86f48827 0x105e14d81c7164d 0x2622211c671084d 0x30dc18d442d8012)) (q (w 0x2cc05782a2886b 0x2be130887d178a 0x10de1d583b10a91 0x10ee0d381e10451) (w 0x1bea220c0c70a9d 0x12a45df444f91da 0x278c50f89f888a3 0x121e55786fa88ab))))) (q (q (q (q (w 0x271a264c2390939 0xe42273c5b314aa 0xe461bb85b307ee 0x2fe2277cc490c89) (w 0x6ac5d544f5808e 0x2eb426744f79492 0xdd40e484fc89f3 0x386070842c8393)) (q (w 0x2e8a1baca8b0a25 0x7543c3877900e2 0x1c43de84ac885b 0x8dc2ea817d0c06) (w 0x7545c7842d0466 0x16d42ca8c5e885b 0xd8c2af84ea89fb 0x23ac010854d066e))) (q (q (w 0x171415e898f122a 0x272440c450d89d2 0x12ac4cf451b84ce 0x176444586890aea) (w 0x8aa290c37f06fa 0x20340f08adb010e 0xca2043c5c90a9a 0x2b6c6384533976e)) (q (w 0x1cea29cc5c910ba 0x26b455185f31496 0x1b9439e87e90f96 0x1f6410c86f30e06) (w 0x8a40c387828a87 0x1b943f485430196 0x187c1418c610e06 0x13540638a91030a)))) (q (q (q (w 0x5e42e4849302d2 0x21c0e385390642 0x13a432a454388ca 0x31c2a181e1100a) (w 0x21e043853902f2 0x1c0c37287650e79 0x26ec35c857c8a87 0x122c1ea88888a8b)) (q (w 0x15864f88bd88abf 0x158e0f78375165d 0x11c22bac12711fd 0x19f408a86c1013e) (w 0x34c480457d8efe 0x9dc3e1458187ba 0x17142748bbc8b27 0x106620c88508b2b))) (q (q (w 0x1c722cec66d1915 0x37442345a1818e 0x7ee06381fb001a 0xb822d4c11b02cd) (w 0xde40e584831092 0x170e28f88990a0e 0x4de09c81371371 0xef209cc5711181)) (q (w 0x12a40b845e19902 0x12c44af88e882e3 0xd1c2348a428bdb 0x11a62b8824d1682) (w 0x2622fbca7d0e75 0x7545eb45f98a3a 0x914125842c83ab 0x75430b8831049a)))))) (q (q (q (q (q (w 0x1cea216c5b10dae 0x135c2a14603945a 0x1cf452987350e72 0x91c411460b8fb6) (w 0x2b6c5484619849e 0x28e45c287d915ae 0xc84409828e8c37 0x72c51c8ad70bbe)) (q (w 0x17cc604462b8c36 0x17ce30d81690c56 0x2b5c30dc0c70e05 0x18d615c86e48c57) (w 0x17cc0658ad70fb2 0x2f0c21445f38c56 0x13444468339066e 0x18b43378b67030e))) (q (q (w 0x1ca436f86a30d3e 0x147428682b90a0e 0x153425384b7057a 0x16dc2748b5d0a8e) (w 0x3082214cad7018e 0x1f430a816918ba 0x10a439a819115ae 0x8642f987370fb2)) (q (w 0xae431586e50196 0x1cea214cad70fb2 0x129c2aa850d8ada 0x10a45c2455587a6) (w 0x15b61e984228853 0x17ce31487690c9d 0x614297859b0a8d 0x10a42db82b70562)))) (q (q (q (w 0x16dc49f461595ae 0x193e5488ad68c7f 0x1ca22d4c07d0b51 0x1a44010862d13a6) (w 0x129c25a84c115d6 0x17cc522466395ae 0x185406384610e76 0x198c3fb87110b6e)) (q (w 0x1cd40c882b90dca 0x14bc55f863f09aa 0x2b5c32784290c56 0x2b0c25188c88be7) (w 0x1b9433185f30e52 0x135439a81910572 0x14bc31f8abf0a96 0x2b5c2db862b0c9e))) (q (q (w 0x10a63ec8b850852 0x14e619485391011 0x5922f9cbff0c1d 0x1b9406586158f6e) (w 0x61c3ec81690572 0x1bec115806f0452 0x18fe3158ad70852 0xca415b85f30c9d)) (q (w 0x1f6406385b70c7e 0x2e1421486fb15ae 0x6340ca881e8be7 0xca41058a908c7f) (w 0x16dc56b85f30fb2 0x19963ce873a8cc7 0x166c0f080c70f39 0x2afc25985b70a8e))))) (q (q (q (q (w 0x1f645c28ad7041e 0x17cc21486fb03ca 0x1bc57f8af48b37 0x93431488930ed2) (w 0x7843888169169a 0x151c26a81e50e6e 0x83c55f87350b6e 0x17cc15c86e50196)) (q (w 0x18ac56b84290df6 0x1cea214c7d90cc6 0x10a65c284290b36 0x10a6214864f0fb1) (w 0x166e41f892b1131 0x141444485a7133d 0x10a41be86d71062 0xa5e14b873a8b4f))) (q (q (w 0x15a448788611409 0x1c8a2dbc26506ee 0x1d9a2f9c7210272 0xc62270c42909c2) (w 0x19344dd83198852 0xe00182248c57 0x3082112c4291159 0x19360b4871d1232)) (q (w 0x193e2d98bc70a31 0x1bc0c387a302cd 0x198e0e5822b0452 0x267a33bc42912cd) (w 0x19e621483db0ae2 0x19ee08d82ef05a1 0x10a424685270d99 0x4641bf84708d23)))) (q (q (q (w 0x160608a85808d3f 0x317a351c939077d 0x22da2c1c9570b06 0x1f4c39d46a580fe) (w 0x4fe258813e8d57 0x1cea1f8c3f10e75 0x97439d425984b2 0x15a62b4873a84bb)) (q (w 0x1cea2b3c5670e75 0x12c439d456b8ad6 0x1ab63c5873a8963 0x1cea25bc551096d) (w 0x10a418f45658aca 0x9a62a88268863f 0x16421fec55107f9 0x10a42c645918852))) (q (q (w 0x163e214858e8b1b 0x1cea1f5c3eb0e75 0xfdc39d43ef87de 0xfd61fa873a87ef) (w 0x14fa2d7c4290b5d 0x10a42d5453f8852 0x16b621485ac8b57 0x1cea130c2610e75)) (q (w 0x99439d457f8afe 0x98e131873a84cb 0x1fca18dc4290635 0x154434046af8852) (w 0x1ae6420873a8d03 0x1cea25ac5510969 0x21bc39d46c590fa 0x1bb6458873a8d9b))))))) (q (q (q (q (q (q (w 0x189a377c8b90e75 0x219439d46278852 0x1b4e21486d28def 0x251a38ac9570e75) (w 0x245439d47178aa2 0x1d463ae873a8e63 0x1d8a341c4290d05 0x10a444147578852)) (q (w 0x16c621485b08ebb 0x22f236ac4290da9 0x10a43bf47638852 0x1b5e21486d68ecb) (w 0x1cea3b3c4291111 0x243c39d476d90da 0x1b0621486c08ee3 0x1cea343c4290d0d))) (q (q (w 0x10a436c477f92b2 0x1e1e4cb873a8db3 0x1cea3c5ca310e75 0x118439d4795945e) (w 0x1e66505873a88c3 0x28ca3cec5511475 0x10a43b547a78aa2 0x1ed6214899e8ed7)) (q (w 0x1cea3dbcaa30e75 0x2bcc39d47c194ea 0x1f4e473873a8f9f 0x161a3ebcb310e75) (w 0x22bc39d45878aa2 0x1f6e59d873a8fb3 0x1cea3f8c4291099 0x26cc39d47f3972e)))) (q (q (q (w 0x200e512873a9003 0x2332409cb550e75 0xa1439d48198852 0x20762148b76850b) (w 0x1cea419cb6f0e75 0x1bfc39d476f8ede 0x21062148b528dff 0x1cea423cb9f0e75)) (q (w 0x10a441c484994aa 0x212e471873a9073 0x1cea426cbc50e75 0x10a43df485393ca) (w 0x21562148a668f7f 0x1cea42fc42913ad 0x10a41a348659142 0x21ae2a88c68868f))) (q (q (w 0x1d22436cc390e75 0x216439d47498aa2 0x962a8802490b3 0x1cea17ec2fd0e75) (w 0x7c39d437786ee 0x1a9e353873a803f 0x1cea3dec4290f79 0x2f7c39d41498292)) (q (w 0x21de214888690df 0x1cea178c42905e1 0x154434d487d97fa 0x220e21489908d37) (w 0x1cea443c4291351 0x15440fb486790ce 0xfee2a883fa83ef 0x266a444c55114c5))))) (q (q (q (q (w 0x165c39d488d8aa2 0x1b8e2a886e28b2f 0x1cea206c5510819 0x1544647488f980a) (w 0x209e21488269127 0x1cea008c4290021 0x10a4462489b94fe 0x150621485409143)) (q (w 0xcea3cdc4290f35 0x10a460c433b8852 0x188e2148622914f 0x1cea3d6c4290f59) (w 0x10a463748ab9362 0x1a162148684915b 0x1cea452c4291149 0x10a45a1425784ae))) (q (q (w 0xa8c39d48af8e76 0x22c62a8896a8547 0x1a3a45bc5511399 0x1cea347c4290aa2) (w 0x16ec39d48b9958a 0x10a45f3873a8b77 0x23162148a42917b 0x289a463c8cf0e75)) (q (w 0x270c39d48cb8852 0x1ae2a8806a919b 0x1cea14ac2950e75 0x10a4497412f825e) (w 0x1e162148784919f 0x6c2010c0210e75 0xdbc39d41b18852 0x94e129873a86df)))) (q (q (q (w 0x4b210bc2170e75 0x102439d412d8aa2 0x1046208873a8813 0x7320f1c42903c5) (w 0xb4c39d41cd8852 0xdc61b8873a85a7 0x2f6a2a1c4290a85 0x10a462148e38852)) (q (w 0x3862a880e091cf 0x1cea273c4e70e75 0xc3c39d43b38766 0x127e24f873a861f) (w 0x1cea186c30d0e75 0x10a42b042c38586 0x10d621484348ac3 0x313a290c4290a41))) (q (q (w 0x13bc39d45518aa2 0x1516214854489df 0x157a057c0af0e75 0xe4439d455f8852) (w 0x13f627e873a8723 0x15f21d4c3a90e75 0x2f8439d457d8852 0x178621485e091d3)) (q (w 0x11a22f6c5ed0e75 0x10a40ea44698852 0x10a6214842c83ab 0x1cea216c5b70e75) (w 0x4fc39d45838b06 0x4d434388bc827f 0x1f143ea86310e22 0x2cca2dbc72b0ec6)))))) (q (q (q (q (q (w 0x172429c468786fa 0x1cee0bf880e8a73 0x163a407c3f10725 0x15c5fd48bd8ae2) (w 0x1b5c2548bb891db 0x23c60d4822c91df 0x2406053813302a5 0x1bf2482c4d715e9)) (q (w 0x242e38f872113d6 0x59a487c24d0c4d 0x5042d5491380f2 0x1b520a0c5711372) (w 0x246e4e789158cde 0x16c2080c1010119 0x1f4452491d8eea 0x1502493c10b123f))) (q (q (w 0x15aa2a0c51f06fa 0xbbc46749298486 0x24b625885629257 0x2fba497cb4d0e21) (w 0x5fc0444933846a 0xa3c5d4828c8113 0xddc05686fe9273 0x24a23c5c78b0c06)) (q (w 0x101c3da49298ade 0xcfc25f43d787ae 0x2a4134433f86be 0x9ee16f815104f6) (w 0x6121afc5b70de5 0xaa4203c1a90dc6 0x24fe1e6855c8b6f 0xc624a1c0c71111)))) (q (q (q (w 0x1c924a3c5b10c86 0x10c29545f38be6 0x112c34a40438956 0x1a564e088428a57) (w 0x77a421c48f1501 0x18b42d84957840a 0x259e42a86fa92b3 0x25ae0278059029d)) (q (w 0x1a824b6cb650ec9 0x270438646a182e6 0xff400f46958d2a 0x5d443187a08e1b) (w 0x3e4063800701d6 0x218e063800701d6 0x1440ba80fb0115 0x1c07588630096))) (q (q (w 0x305c0c2404b818e 0x12c5be41758b92 0x18fe31f829090c7 0xc0c388810d0361) (w 0x246432683290de6 0xac415c82b7030a 0x19362e380c7062a 0x2466388810d068d)) (q (w 0x15c45968b090e69 0x129c2b44975896e 0x8a40e589798a0e 0xa440c386dd12ea) (w 0x1d8c35f85df0d3a 0x9dc37280cb0daa 0x1ce438182af0506 0x193439e80c70e6e))))) (q (q (q (q (w 0x2cb42b7856692eb 0x1f0439a8267016a 0x78428384a709f2 0x31c39c82290396) (w 0x2d7c44c49818e7a 0x8445c87cf094e 0xa443948243018a 0x26040c38b67051a)) (q (w 0x1b542ef86bf0dba 0x25d40c287630d3a 0x1ce406387030c9a 0x291438848998e6e) (w 0x1cd45848c15030e 0x226425b8571165a 0x61436a86bf0bbe 0x31c39c870312ea))) (q (q (w 0x23fa44cc64d0e7a 0x1abc4528c210216 0x1f741218bcb1173 0x31c38186e50196) (w 0x22640df82b50c9a 0x238a326c8991572 0x1f0244cc72b0ff6 0x4343b98243049a)) (q (w 0x1fbc0ba8baf0de6 0xb9c06387030582 0x61c19785470e22 0x2ae40c2820b0452) (w 0x1724194885d0a72 0x2afc32a41758c9a 0x6142a3820b02ea 0x217429c8ab9065e)))) (q (q (q (w 0x31c32685c90652 0x177c08b863e82eb 0x1c4436a86270d82 0x7fc38187350112) (w 0x1bc0c386148583 0xb042ca822b0452 0x2a4415c86e50196 0x5d40b480c70e06)) (q (w 0xb060e5885e8457 0x206c0948c610f91 0x1cac5378a6d030a 0x1cec0ba8321010e) (w 0x1e2c39540878b92 0x1e0c311811b0ae2 0x1b942a180cb0e52 0x13541578187098e))) (q (q (w 0x1c0c406818517d2 0x8ac39e80c702d2 0x1c442e4873b02ea 0x5e44024087810e) (w 0x31c1158175010e 0x183c107861e810f 0x17240638ab90fde 0x187a107c0870456)) (q (w 0x21c10780890e76 0x21e06385c90456 0x1e843ee84f50361 0x72c3e48509001e) (w 0x15ec2b887b714da 0x1afc34e8b2d0ade 0x1cf436e86d50ec6 0x21c39c81691522))))))))) (q (q (q (q (q (q (q (q (w 0x31c39a82c50e6e 0x31c04481750642 0x1f2453c803a801f 0x14242538379154e) (w 0x72c3b1869d0a0e 0x16cc1928b0d0dba 0x3c39b808702ea 0xbfc24986f28363)) (q (w 0x183449c824702fa 0x12e410c839b0c96 0x31c38186d50bbe 0x14240e58888841f) (w 0xd8420284e3041e 0x3cc09c88850b1e 0x1a7436a86bf0ae2 0x83e39c80c70ec6))) (q (q (w 0x1b9403780cb0d5d 0x83c39e82b908be 0x83e0b480c70e06 0x284409c8ad10e79) (w 0x1cdc25b820f05ce 0x6c4007873902ea 0x8b2043c0870dba 0x42c037840915ce)) (q (w 0x8439488d7137a 0x5a404385b5182a 0x178c0d8800f02ea 0x3e06387030eca) (w 0x3192043c1790dc9 0x178c38881691152 0x32c04341b18eca 0x3c06387030362)))) (q (q (q (w 0x24941f3400f82ea 0x22844b683ff0146 0x1b0401f80790682 0x2b3416f40878d5e) (w 0x1a8c1e0417585ce 0x21ec16488f88363 0x2c8c4fe420f903a 0x8ae2d984ed141e)) (q (w 0xb264c2812102a1 0xcda17fca11165d 0x1da436b432192ca 0x216c2978be4864b) (w 0x1dd45e58164865f 0x1ec4094800c8737 0x1c5222fc1a70b46 0x9644c343f987f2))) (q (q (w 0x99a249c4b10302 0x226c249808f0346 0x128444844938962 0x1c742a788ce898f) (w 0x4640b144f58d2a 0xc1c5d3450980e6 0x16560cf822c8a87 0x1b02307c6b710dd)) (q (w 0x129230ac6e50196 0x231c0e2461f8042 0xc1c18487ab030a 0x4f63ed813d0286) (w 0x2ea0a1c3f50019 0x102c42240bb87da 0x5fc0d741c58936 0xfb6278889a835f))))) (q (q (q (q (w 0x29a224dc4b111bd 0x2932311c2e70d4e 0x18fe010833706e2 0x8421f89690285) (w 0x1354578873c8287 0x167c230464b8ea2 0x17dc0d6864b0b32 0x25a41a784470ea2)) (q (w 0x1c520d6c4b10042 0x12c400583f5061e 0x99c49d8492861f 0x1f3c0c08b0e84cf) (w 0x297c1d381f104ce 0x200c1f5863f0662 0x6b4187800d0962 0x18fc1f5843e84cf))) (q (q (w 0x99a1b8c02106e2 0x14b400683a7172a 0x6b418783710962 0x614569849284cf) (w 0xe9e258882d0f9e 0x1f411187810769 0x2184143803111da 0x9645848569030e)) (q (w 0x99c06383a70302 0x13414a86fb0a5a 0x7ac0f9877f075a 0x3402b805b03e2) (w 0x72c19a81ad061e 0x16e258837114be 0x12c4470884b0309 0x61456a83ec84cf)))) (q (q (q (w 0x1c3a143c4b1105a 0x68403e84cd08da 0x146c3fd854f0d2a 0xa1c1588b830ad2) (w 0xeb4133880307a6 0x7cc14a85110df6 0x1341c581f103d6 0x297c0e5800b1056)) (q (w 0x13602d84b106e2 0x340a183f509f9 0x6b4010805b009a 0x1bfc3e886028043) (w 0xdc452f80211026 0x1732010c4b1035a 0x2f32026c07b00ea 0x1341118225008a))) (q (q (w 0x170404e826f13da 0x9543a58291051a 0x1b542ef88e70e12 0x13646786d70f66) (w 0x2a243e485430309 0xd642c6405b85c2 0x191a03ac4dd097e 0x11ac238803f12ba)) (q (w 0x112c224888b1082 0x214427a407b87b6 0x7941c180a90a26 0x2a1413e86ad001a) (w 0x11ec2bf83370a1a 0x168c1c3847308ee 0x16cc258812f08c2 0x7425185b68153)))))) (q (q (q (q (q (w 0xbb4467412f8302 0x2a7c41587a68287 0x26f40378c8c83d7 0xa3c3dc816083e3) (w 0xac1a785f684cf 0x19845c0402b835a 0x7a444641ad8fd6 0x1644bd427d8612)) (q (w 0x1660f988530962 0x1bea143c0d90d81 0x128c40742ed844a 0x143c285874486b3) (w 0x16b4244848506f2 0x1d5c36b86c91062 0x13921b8c1cb094e 0x22b437d43a78d32))) (q (q (w 0xfb606c86ae876b 0x37c422448580fa 0x133625487448927 0x137618d874f1379) (w 0x16c227ec3f50045 0x4f4433451193b2 0x146e1218626827b 0x15a63ae89290c4d)) (q (w 0x127a2ccc5c90e39 0x2c025449f8946 0x167e3868a868097 0x9f22dbc0c70f39) (w 0xf4c4b6427d8306 0x17de1f884808b9b 0x76a31fc36f0f15 0xdf458c8505040a)))) (q (q (q (w 0xc961928af4840b 0x189c3b285530845 0xa3a211c0cf0eba 0x7622a9c5910aa6) (w 0x12c43e041d98702 0x193625888028c97 0x1c0a34ac3470e05 0x2d041a3873d055a)) (q (w 0xaec2c281848d33 0xd04420458591d6 0xaf44c788ea8d47 0xc6a386c2830d6f) (w 0xc6a387c8370f3e 0xf0a3a7c25104de 0xa4a3b9c079068a 0x18b412689230436))) (q (q (w 0x174406d421b8b62 0x209c0e581c281b7 0x46c3b285e302c6 0x31c495871c8f03) (w 0x187c39587810e06 0x58a3c0c7110946 0xbdc4674783923a 0x3244f789f30f3b)) (q (w 0x86400e86e50d5e 0x128c39580c70e3a 0xaac48681fc8f3f 0x1fa44d2879f0df6) (w 0x1e043c1810b0946 0x6140f08b3683fb 0xbe44a587348f3f 0x118c25b87370396))))) (q (q (q (q (w 0x26943cf817f158e 0x88c25d819885f3 0x15cc0e5858f0ab2 0x18844f982e10e9e) (w 0x233c4f782e70c1a 0x7411a86e50192 0x1acc41882f90df6 0x1abc32186170d7a)) (q (w 0x16c43ab86d50dae 0x1fa408a81fd0e7a 0x1cac30f87830216 0xa243c082c50946) (w 0x1c72064c0c70e3a 0x32606480c71246 0x6a41be87e70f59 0x72c0f7822d0e6e))) (q (q (w 0x1bc03e81c30df6 0x128c395861f0192 0x1a1c14640c98f02 0x1c0c39581cb0e6e) (w 0x42c2a187e883fb 0x67c006818503fa 0xdf43d687e718c2 0x7840f681870e6e)) (q (w 0x70c1168c8d0396 0x1d9433e872b00de 0x1b5c41885b10c5a 0x243463d805a83fb) (w 0x31ca02dc19f0356 0x12dc39b84d306fa 0x81202dc05b0f9a 0x12d40f587370fce)))) (q (q (q (w 0x344379810b00b6 0x1abc453816301aa 0x198416286fb03fa 0x178c28486d71062) (w 0x7ae39587030eca 0x864368801d0dc9 0x1c0c3b285e303d6 0x1e04251861f0192)) (q (w 0x7ae06588548193 0xb9c388811b0c49 0x1c0c06583290842 0x2e2461086e5018e) (w 0xdca17cc1690b66 0x61408d824d0d76 0x217438882e70e7a 0x14cc15a83290572))) (q (q (w 0xdce39581690b66 0x1c7408d82ef068d 0x32439582f906e6 0x16a210c4a30c3e) (w 0x1eb433087e71212 0x1cdc1be876503fa 0x745368b2f0396 0x153c30f872b05f2)) (q (w 0x16c39d841288c7 0x1eac330883106fa 0x1d9436b81fd0e6e 0x118c48688931552) (w 0xdcc2a784210e22 0xbe400e85b30512 0x128c30f80c90e56 0xab436d873c80b7))))))) (q (q (q (q (q (q (w 0x1a3c124848b091a 0x61c40c86991406 0x1ebc11484b50e6a 0x46c0c281ff0416) (w 0x243403f8711053e 0x110400e82e704d6 0x187c39582f90552 0x32402d87030946)) (q (w 0xf0c00d80da83fb 0x7640e581c302ce 0x46c39a87e71296 0xb543e140db86fa) (w 0xf8406d41c38f5e 0x2c8206dc7370bea 0x36c1938a03053e 0x179441881c3096a))) (q (q (w 0x1b5c2f186610cfa 0x7407787650b62 0x46c381861f05f2 0x29bc60840db8e56) (w 0xaa40fe80db0e22 0x106c02d870301ca 0x32439582f9003a 0x66a02dc4a30c3e)) (q (w 0x2012064c0e30066 0xf4c43b40db818e 0xa0c13b856a8387 0x7f6193800e83b3) (w 0x9ae5a0848f0de5 0x3c644280f1121d 0x111c35e8bd309cd 0x16d439a85bf0eae)))) (q (q (q (w 0x16c575830f0e72 0xc1459742838e7a 0x34487828285ab 0x1c440fe82b71552) (w 0x2dc217cc00f05aa 0xc3e06385c918ba 0xfd41f88133170d 0xc2c14081d907d6)) (q (w 0x16c3dd80db030a 0x243c00782d503fa 0x32c16a871105f2 0x1c0c0b48c21001e) (w 0x2be2099c6e5018e 0x294c14841d994c2 0x16c4325862d0503 0x1c0c39e871101e2))) (q (q (w 0x3c449382de81e3 0x1b9409986fb0196 0x9dc18580c70e06 0x1c42078c0db030a) (w 0x1cdc3c782d58852 0x614185827701e2 0x1ce40ec85c701b6 0x31c3818169061e)) (q (w 0x1c42078c1330df6 0x1f7421482430f1e 0x1bec0638ac10e72 0x202439c42778e6e) (w 0xc1419187110852 0x1bec0e382b704ee 0x1c0c0b4873702fe 0x9de0788133018e))))) (q (q (q (q (w 0xbe652988d50b61 0x243c44d8a530a21 0x1f445c430b818e 0xc2c38887dd0486) (w 0x9dc0e381bf056e 0x31c38180cb01e2 0x3c609986fb0dca 0x4ce39c84290e6d)) (q (w 0x261a0dfc07d043d 0x3c461041c78962 0xcda13bc2b501e3 0x22c04980670f2e) (w 0x9c05f80ff01f2 0x40c5da40f980b6 0x16c032800d02ae 0x54c03281848617))) (q (q (w 0xc8e13b8960861f 0xabc1b9c2770309 0x261418543e181e2 0x3401982cb136a) (w 0x1e5c04a441380b6 0x5344c280ff0843 0x104c025812502a6 0x3c402d83e100ca)) (q (w 0x2af2025c1690646 0x37c05c82c908b6 0x5a407883230096 0x2cc083843e8097) (w 0x194480879311ea 0x2c06f80b9030a 0x102c2cf40ff80b6 0xb26013805b087e)))) (q (q (q (w 0x1d7c083874d14d5 0xc3a013c0270592 0x10fc2cf80f900c6 0x16c01380bf0206) (w 0x3fc43182af01fe 0x9dc0b480f1055e 0x9e13b89610096 0x3401980251369)) (q (w 0xc1402d894303ce 0x26d400f830a804b 0x3164012800d0066 0x31640aa8413060a) (w 0xc14157818500ca 0x9dc0b480f1004e 0x30c207843e804b 0x14c4471402780b6))) (q (q (w 0x1cac1af87e90ff6 0x22c04a83a90746 0x111c3af888500d2 0x345bf8033004e) (w 0x252013c73d02d2 0x1d7c083880711ba 0x1ae41af404b80c2 0x22c028805510d2)) (q (w 0x70a030c061100e 0x10fc39587e90ff6 0x5a403080fb093e 0x2d12030c05b01e2) (w 0x1b242f28711026e 0x9a43ab85b10c0e 0x1c0c013804b00c2 0x3c415c873d018e)))))) (q (q (q (q (q (w 0x2504395402782d2 0x19f421f83d307e6 0x16c4428765088e 0x99416a86fa8097) (w 0xa0c2b5800f0e6e 0x37c2c4804b07ea 0x1ce401380090fda 0x1cf406387031582)) (q (w 0x9415a81850572 0x9e02d80f102d2 0x9e01380250de5 0x27243f683f50dd9) (w 0x1bca025c05b0f9e 0x1c0c1b983031232 0x9c1738025018e 0xc4401081ae80c3))) (q (q (w 0x31c0fe800f16fe 0x1d4c4ed873480d3 0x1cdc34686ab0096 0xae421481cd0daa) (w 0x31c381820b0426 0x1bcc388810d05ce 0x9c03080690df6 0x9418880f1004a)) (q (w 0xdca025c739004e 0x12e013804b0606 0x1a60b48adb1429 0x1bc5a481a11149) (w 0xc3406280fb0116 0x1840b4854b1596 0x3c402580690b92 0x9401382130422)))) (q (q (q (w 0x9c02580690622 0x3c4157802501e2 0x9e1c489b6804b 0x1cdc38886330b61) (w 0x1863af849e8097 0x127c1f889af0ebd 0xebc045406980b6 0xd2c40b40c38126)) (q (w 0x19c0328337030a 0xcc5da808c81e3 0x945c4816900b6 0x3fe0128b8881f3) (w 0x32408480bf01e1 0x3e407f80e30066 0x326012854f02d2 0x19c0b480330129))) (q (q (w 0x324012854f0ebe 0x2e22064c0251712 0xcda078c0250066 0x2fc5da82cb0186) (w 0x2e2407880e30212 0x5a4012805b0a9e 0x2b2c22e85ca8187 0x945c480c308ae)) (q (w 0x30e02d85b50192 0x16c1f9812108fd 0x324559800c8193 0x942a780c300b6) (w 0x20640ac890e8193 0x1c4438e82ef049a 0x39421040f1804a 0x5a402d80f10e06))))) (q (q (q (q (w 0x2e244c2803700be 0x3409280c9052a 0x3c6012854f0186 0x2e44c2875f1575) (w 0x32424c80f101be 0x326012854f1712 0x30f419b80370115 0x5a402f80550712)) (q (w 0x3c6012854f1712 0x12644c280370221 0x54413c881481f3 0x2e41f9802301f2) (w 0x30c0b480f1001a 0x1e94012854f1712 0x30c012854f0192 0x1d9433088288047))) (q (q (w 0x196c3ea85f48193 0x2f241fe40f1877a 0x3e619a83ab075e 0x1d6405f86a10019) (w 0x16c07c8337038a 0x3942a780c302d2 0x1bea081c0251712 0x18c02b87e1035a)) (q (w 0x8408180b3001a 0x1c441e280f10e6e 0xd4c19c80230e56 0x2e2407283630186) (w 0x3c621783d3004a 0x8c39583c50bc1 0x221401041038672 0x117439e81030e6e)))) (q (q (q (w 0x394078843f088e 0xd4c0128b8900b6 0x82072c3630186 0x1cf42f0873708d2) (w 0x2e241e2845d0866 0xd8c06183530672 0x179433d40f1804a 0x9342b8855b0d6a)) (q (w 0x16c21f802107a6 0x193417784688207 0x2e2408180df0872 0x1c0c011872b0e22) (w 0x14bc2c24103804a 0x41e1d6833707a2 0x2b2c09680bf0d41 0x14c07b8c9a8213))) (q (q (w 0xf441d588fd0d42 0x2e2456186810212 0x34326854f00be 0x1cf408380df0872) (w 0x1c0c17780f10206 0x1c44011872b01ca 0x2e241b180c306a6 0x2cc1fe4053804a)) (q (w 0x1a6c1e8833501f2 0x1cf4029843f0042 0x2e240b4805b0206 0xd8c06183530a9e) (w 0x39438182ef01e2 0x9438880230e56 0x14c2f0873680a7 0xce4011872b078a)))))))) (q (q (q (q (q (q (w 0x39602d844480a7 0x15ec2bc863b0c55 0x111c3ae875709c2 0x945c4845d0e7a) (w 0x115c565873905de 0x945c4875f072e 0xfac21e40f18e22 0x16c4ad40f980b6)) (q (w 0x110c062890e8207 0x2b2c07cc0f900b6 0x945c481030e06 0x42611386fa820f) (w 0xdf40da86ab0e6d 0x42c02b8471044e 0x3dc1e8814f075a 0x1fc0458035006e))) (q (q (w 0x153c02f8b8902d2 0x15c2d486fa80af 0x1cac3b285e30cfa 0x340838b890206) (w 0x110c06287110186 0x10f42cf871707a6 0x14c02d802501e2 0x1c0c38880f90046)) (q (w 0x2e2402980f10206 0x37c2214057804a 0x16c02980f100ae 0x9438e80251712) (w 0x15c45b085aa80a7 0xcd41a9871680af 0x30c02d88fb0662 0x1b2402b851d096a)))) (q (q (q (w 0x1c44011873d0eae 0x1b6c2c740f1804a 0x169c2ac83d90492 0x1cdc25485230a4a) (w 0x1cf42b882730d62 0x152439c40f9804a 0x111c2c6876109aa 0x14742b8805301e2)) (q (w 0x1cf4364805701f2 0x1cac39a87570d7a 0x3c601287110046 0x1ce207cc0df052d) (w 0xe2c1db852d0b7e 0x17d439b41038e7a 0x19f4223875f0206 0x40e02f87350eca))) (q (q (w 0x110c1a983690129 0x16c51483d30206 0x1c4400f805302d2 0x3402f80230e56) (w 0x153c06180ff01f2 0x252081c02501e2 0x14f207bc05f01ee 0x14b439c87530772)) (q (w 0xcdc1db88a50a3a 0xfac238837d0e6e 0x1d9433e872b07a6 0x2342083c7570d52) (w 0x23401b810701fa 0x53c4b5810b00c6 0x17c08180c501ee 0x30c0b4805b001a))))) (q (q (q (q (w 0x7c012854f00a6 0x3fc07880f90046 0xcdc0598c3a81e3 0x37c05c87ed087e) (w 0x18c04840fd80b6 0x3de0b480f681ff 0x110a081c05f0129 0x18c1a9814f01ee)) (q (w 0xdc02f845d00b6 0x153c061800d0206 0x14c0788b890046 0x17c048802502d2) (w 0x14c2a780c3001a 0xd92081c02502d2 0x8c02d810317c6 0x3c40128b8908ba))) (q (q (w 0x110c55d83528207 0x117408180df0172 0x16c0788b890a9e 0x1cda078c0c3004a) (w 0x61410587670a2e 0xf4c059814d04fe 0x16c45f843f006a 0x1cac05c80df02d2)) (q (w 0x111c3ae41038046 0x41e39e85710e7a 0xe9400f810308ba 0x8c19b80670762) (w 0x40e244805b0fda 0x254a096c45b1575 0x11bc23885050802 0x1d94139867d0d3a)))) (q (q (q (w 0xe541be83b70a3a 0x2c25c82d30e6e 0x25e395810b012e 0x147413987c500ad) (w 0x1f44204151804a 0x1bec3e186948343 0x5441db83790342 0x1cf42228339012e)) (q (w 0x2cc05882e70e22 0x53c0ab845d0216 0xcdc081806701fa 0x940b4841b025a) (w 0x1fb406f80530046 0x153c05c805b01e2 0x2a6437d4097804a 0x122434c87108163))) (q (q (w 0x1cac08d8023003e 0x1c74011871105de 0x3fc0a740fd804a 0x17c011805302d2) (w 0x153c0618097001a 0x3da081c0fd004a 0x30c04b800d00a6 0x3de012854f0206)) (q (w 0x242096c0350129 0x4b40c28213042a 0x3dc2218349066e 0x3c402d805302d2) (w 0x30c04b800d00be 0x40c05f80bd01fa 0xc2078c0250a9e 0x17c07e80f101fe)))))) (q (q (q (q (q (w 0x940b4854f001a 0x25c02980230186 0x55c031810081e3 0x3de2a781690062) (w 0x122400f8b611681 0x8c388805301ee 0x3402f845d0e7a 0x3c42a780c3012e)) (q (w 0x12244dc40f7804a 0x153c13987c51242 0x3f400f892081fb 0xcdc011805300c6) (w 0x117439e845708b6 0x94078854f012e 0x17c04880f705ce 0x5a404b854f001a))) (q (q (w 0x2e2402980c3004a 0x1546234023804a 0x261400680370ede 0x17dc35c88790926) (w 0x5a402d812707e2 0x942a78b890186 0x7c0a940378046 0x5a4091805f00a7)) (q (w 0x2e427e40638046 0x30c00686ad023e 0x942a78b890046 0x48c0f982e4812f) (w 0x94011854f012e 0xa4c06885d281e3 0x77c1a2862d0c22 0x1ef406485b10402)))) (q (q (q (w 0x1bc39a81910f7e 0x1a9402e88530df6 0x153c02f803d02d2 0x16417c403d89fe) (w 0x1bec3cb8acb018a 0x15419b8c8d011a 0x3c4121803d0716 0xc241838185006a)) (q (w 0xb140b4805b00c6 0x7cc02f80371712 0x25c09186ef0e06 0xf601180250a9e) (w 0xf405f801f1931 0x25c01180371712 0x239201ec0250a9e 0xc241838185006a))) (q (q (w 0x48c01b801f0062 0x8c2a7809700be 0x1c72031c0251712 0x18c1e285410472) (w 0xf439b872b0e72 0x17403786a50df6 0x25c02f8123006e 0x176012854f0046)) (q (w 0xd402e8acb0129 0xc2418380bf030a 0x5a400f80311932 0x8c09180371712) (w 0x942a7809700be 0x2f4183814c803f 0x48c02f8c3300bb 0x945c4854f012e))))) (q (q (q (w 0x232031c1690046 0x14a046c035071e 0x15404681850612 0xf402e8063003e) (w 0xdc04b812300be 0x153c5c4802302d2 0x48c614401f804a 0x1941848155001a)) (q (w 0x2e2401180c302d2 0x7a01bc0250a9e 0x153c091800b1162 0x6141548023004a) (w 0x1740128b89006e 0x8c5c4854f0246 0xd4403802502d2 0x5a4091805d030a))) (w 0x942a78b890046 0xb806e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,103375628089504463476408327),(2,17531416866987303042629638),(5,118206896365601),(7,15705055407),(8,6491079259499060065912947464126474),(14,14966702233),(16,1058472920454709362),(17,14429929505),(18,14429986849),(19,67103463585864089290883211),(21,1058472920454586482),(23,8117490733720645378202),(24,8117432186925086769185),(27,14429823009),(28,1693489815441162356),(29,131957100593194),(33,33853944816855327812714540),(37,1053944570607689742),(38,74962256289190363632361504),(43,14020390253675886247995),(44,8855495628299160346738),(45,1827031),(46,56523960509000859153277068),(48,8080642290365123182706),(52,8744743097464490475634),(53,67103463626397585247453299),(54,6346400623067902591112),(56,222654258888719),(58,113652235457531251960594505),(61,57495885442121480643095490468843241478),(65,995408228329308296),(66,8892375601248845799566),(67,4206321569051258912790),(68,1035930730847658157),(71,1058470170803470504),(76,59379802447931),(83,8117414157133615882380),(84,338960288211419697410117799248208686547058),(87,8338910223695779127410),(88,11409645614),(91,111834013960417611940257874),(93,64987621918987124745617555),(96,12081004711),(97,14429511713),(99,1581239),(109,136352395272344),(112,6863013050369298194547),(114,118211594469526),(116,127006882062505),(121,66528171884636),(122,11745435663),(124,1035946122064060530),(130,1035927976699158551),(131,16644776051),(132,93469629595694),(136,64987289796530653948436616),(142,27202970889757340920266758),(151,69823694316990644350034035),(152,176477455179814),(153,1080992557389242415),(155,14020070494798304485403),(156,544998784414605372),(158,842273747042017394),(159,9445854491254625575026),(160,940871004106088858559850184732),(161,35738087587869),(162,8154397733216500940936),(164,846779546564911218),(181,6457139636505345728647),(183,468430991934283823),(184,13355960685452451438683),(186,11437823583498474594359),(189,1504261105521393678),(190,222104838832168),(197,108203325485551235583762519),(205,7969808679346279465096),(215,1058472368484507821),(216,100948663637102303664816142),(217,12550774799),(221,15827698274045075341326),(223,166029477404714),(227,71032952232041246404968562),(228,136355549880457),(230,2213875031462885253146),(234,481917599413059631),(236,1153027618754527389),(237,17531121683048928624328710),(241,481918149437284378),(245,30239724142617),(248,86446866914429972905386016),(250,3357699280217553043471),(251,579423041849184350846082965619),(253,614088988509009120326826672262),(258,7342497225312351914061631659786246),(260,1414190210337841178),(263,792375327445592968764011765785),(267,7896107292887120011378),(269,34759015656392787746799631),(270,11142342363015744405542),(274,3154378778),(277,8892389116448995664041),(279,1062952328142102685),(287,4132304886632685076520),(288,7084031659498214383642),(297,842273747243212914),(298,8855473083357954695207),(299,75264524655623513413435506),(300,100617462112370),(302,102816485367922),(304,102816619585650),(305,100617327632498),(306,102816350888050),(307,247725469443768342),(309,702628070041542716),(313,3408064),(317,544750443698991235197847158899),(318,8670811987840976789619),(320,11438017253673466716182),(322,8338770595064497520754),(323,47832447057946),(331,1035946121862733938),(332,1121528812863561843),(334,102815881298074),(337,842273745968218226),(338,1630361895557537869),(339,1040455773099319471),(350,136905372786893),(351,136352328212647),(352,94012271190042),(353,8523220017003292156018),(357,999917328266371207),(361,1058472916428152946),(372,160950038792278780000107315206),(374,11677204506),(376,8855473083357954695210),(378,108203325476538536287461383),(381,1035913683047817277),(382,986406527639314546),(383,1058452027854938280),(390,968391028141899890),(396,175926223011888),(397,175926223011872),(398,1441187618913386528),(399,175926222913568),(400,1040455772965273766),(402,517972787999858726),(403,15772016779),(405,1153054011530428621),(407,72846451511323793389117610),(413,63229099991127),(414,12483715223),(415,13208332681419567013961),(419,517946946456313882),(427,8634112154473641828406),(428,8634062633022300176498),(435,8486506676690265374873),(438,15053083657681976754216),(439,1017931725836279922),(440,4868340395850673491004256299122748),(442,1080993118353334442),(443,124255217016946),(449,1058470169931014317),(454,9482684926257677164683),(456,9482743470853809397874),(457,8634076146023963771018),(461,1950154857059188758),(463,14905446625006609326090),(467,15053047625036465766440),(468,986406525491798130),(473,71031291772857637833588850),(474,11806974655895244750880),(486,127004733890631),(487,886401642377635721902182293551),(491,517967839459205205),(502,47832447057934),(503,120410819158130),(504,120410953375858),(507,120410684416114),(508,614089292400828640248531665010),(509,579423041849184339849221587059),(515,69823362113466082128101491),(516,869297544567668850),(518,134704335847539),(520,869297544567799922),(522,7932924208295196278922),(523,8597025012095827361942),(524,606662256222175263997708968090),(529,4464630028179209642009),(530,1540287703315832914),(534,1117016964952383602),(536,1040455773166362759),(538,96722773211589328304087072),(539,132506722214093),(541,842273747377692807),(551,10403012654),(552,517976086736068650),(554,71031476294353117611524250),(559,71032730817071915745009831),(560,77380440032892491400659058),(566,3394610782210772647950),(574,8634076146574324023435),(578,47832447180832),(579,10134544430),(584,13208765039629923311714),(586,3431499767861029175324),(589,1121525515335049330),(590,11409670190),(591,986407080079573106),(600,129208120270962),(602,15436898419),(603,15705333875),(611,70730351788229414482444444),(612,765690009562390577),(614,8855491060922825105507),(622,3210026235790281146382),(623,13208413748962376736809),(624,66528037503049),(629,1085494518957662409),(631,74961739744345654419316850),(633,1153058409979445449),(634,12886425756),(635,9150666051479267565703),(636,1117024664487215270),(644,157236269940747),(646,124258908258418),(648,3691298838),(652,136902151143596),(653,12012937238),(656,284757040001714394091854381062),(660,8892317028064202793099),(661,2454448892348718348022446475845676),(665,1153027620029595801),(666,6936818045462168944774),(668,1085496166010282144),(671,1657386792527921200),(673,842272646657949843),(674,297140067983800868063471370289),(679,12886179873),(680,950359589014364275),(681,931024605758256128664122351638),(682,97863179329587),(687,58829979705429),(688,792301272364126094733240131590),(689,1080993118353318063),(690,124808731189362),(691,134155586912370),(692,7748177509190992322582),(693,134154512908402),(694,1932160244524965910),(698,986394433817034909),(699,1666395090622799925),(702,50032745381907),(703,136905641074802),(704,12766687287315840819219),(705,9150643533480057020530),(707,1080930438875078768),(710,1693419988130267224),(711,206716307144808),(712,206716307144792),(713,1040432131384664214),(714,127005338443918),(715,1121518367100256370),(716,17248952384),(717,7708211984172514326447359984943164),(718,1010262439420710375717817466898),(720,1499200),(721,1058470171944280203),(724,1288079525166833686),(725,208914994790460),(726,208914994659388),(727,208914457788476),(728,432),(731,7121285479051029528691),(732,8486367065094702358570),(733,9187464955233519591538),(734,986391134678147211),(735,66528037625944),(736,66524815949856),(737,7708211985079540881192986732224610),(742,116004315774998),(743,1666398390298755122),(744,216055242899462),(745,218254266155014),(746,213308745809960),(747,34456636623030742931537938),(748,222652312666118),(749,224851335921670),(750,172627285393437),(751,3449143),(753,3514655),(754,3547451),(755,4169446096402129764412),(756,105556270645270),(757,3514649),(758,72846451641947976275509362),(759,3383583),(761,74962256307210263055564860),(762,1558304301049856059),(764,130298302439483),(765,140750441652377),(766,282281158557949450902709796903),(767,33853944816841031007174696),(768,1288149344155197472),(769,1017933926738837618),(770,3186983),(772,3186987),(773,74962256289190369471160367),(775,56523739202121217682391154),(778,83566574960666),(779,3547439),(780,284758549830683712087677796358),(781,1581110),(782,3186995),(783,14967062642),(785,7084391993651047055421),(787,3691397142),(790,3547447),(791,1504317184104259671),(792,3416379),(794,16711688216),(795,765696606766293043),(796,175926223003696),(799,8338914727844826472562),(800,1058470169796796589),(801,3547457),(802,999917878962176135),(803,3099395317538511470598),(804,504449343190302792),(805,1117021915707752562),(806,71032915243979706371031154),(807,75263860388161236459847822),(808,1085496715363328157),(810,1049465169229766826),(812,8634076146022420430995),(815,3481935),(816,3514703),(817,93702303345906296977448982),(818,1099002566376079474),(820,3187027),(821,3318099),(823,3449175),(824,3514711),(827,1441214007528095791),(828,544998783407841367),(829,1414180315135959090),(830,3514715),(831,9150666051479267631279),(833,409875400350056518),(834,481941791085092944),(838,3449191),(840,63779258458189),(846,3416427),(847,190221619183627),(849,56630687907854),(851,6936818041062914310258),(854,842271545871089778),(855,2147663886),(856,3416435),(857,3449203),(859,1121530463808970967),(860,986406529451376754),(863,3449209),(864,2147696662),(866,1017928977057505394),(867,132504104689821),(869,4362469405),(870,8338928240844812271730),(871,508942496047685664),(873,48384350666807),(874,420),(875,424),(876,517970588104065111),(878,16108044397),(879,117659959230487),(881,8523359628592948756595),(888,981890282352754721),(891,842273746773524594),(895,986406526230118514),(902,1121528813870309557),(903,34759015660898587941011482),(905,1035947773545725979),(906,9150643533480191475826),(908,1035945574924869696),(915,981902378725490711),(920,9187564043225643262066),(932,916150591327488634579128811570),(934,14832836817),(936,1058473471284658290),(937,136354877808745),(938,136352328237229),(939,413),(941,12482994203),(942,8121122904),(943,119311441690777),(945,416),(946,428),(948,3481959),(949,517972787932479526),(950,124259646742642),(952,124259109585010),(953,183625354657799),(954,3547423),(955,1058448728514674830),(956,11142297321521979711530),(957,111829881506892948957519927),(958,136355549790400),(959,1062978720179503218),(962,50031738748942),(963,8191345281052122964082),(964,1121523314097250473),(965,8338914727845095194738),(966,136904164515997),(967,8633923006042299809964),(968,16645005524),(970,1017933926738862194),(972,1121520564580032626),(973,15975722638825163857945),(974,4362510368),(976,12953419929),(977,93693927983656080322551830),(979,6899902034917157068915),(980,265739867751890958),(981,102814874558598),(982,58830449360938),(983,127005875364010),(985,3481903),(986,63779392733266),(989,16711925953),(990,463901001343385614),(991,463901001410535438),(992,136354609905778),(993,1040432131183337622),(994,3416445),(995,8633913996644156039340),(997,842267148361449518),(998,129205167055014),(999,1117016964482875506),(1001,8671014676764995158130),(1002,3416411),(1003,1099002568590942322),(1004,1099002566443196530),(1005,846779546565165170),(1006,136351656902706),(1007,1085494517078286505),(1009,1080983769819512859),(1010,13208413754460270542886),(1011,128658296430691),(1012,14631010331),(1015,9445849990953869033640),(1016,1693419988130127897),(1017,1098993770350174322),(1018,157233317101590),(1019,1085496717980688557),(1020,8633918497494601515146),(1021,14631010397),(1022,72846304000435343800713352),(1023,129206173802669),(1024,1121511768487010418),(1025,8338874179505261527154),(1027,94018982731912),(1029,100953497283102588009054222),(1032,8486484158686758821927),(1033,986406527370879090),(1034,544751652587908354480348020884),(1036,32989308665882),(1037,12550840474),(1039,17833685210871661313736710),(1040,1918659564040838266886),(1041,32340684347767820887670790),(1042,11142315338119445266446),(1043,517946396431958042),(1045,129207784136843),(1046,129207784038539),(1047,8191345281055680061587),(1048,3481963),(1049,8670816494190054449266),(1050,103915594293390),(1052,481918149437308975),(1053,1396172513025081391),(1054,8191340772507713495179),(1055,1711429987989159996),(1056,4966629390),(1057,12765664862997775097882),(1059,1017933924859535474),(1060,134150553231474),(1062,8338910223695174844530),(1063,8634112159971199967296),(1065,1058472919582457970),(1066,3154378774),(1067,1914056233065988110),(1068,1017933924591100018),(1070,140750441848992),(1071,32989308600346),(1072,136355885252797),(1074,9003029023752843591794),(1075,842273747041992818),(1076,869297544030929050),(1077,1117012564825235516),(1078,594282251440225659523716825202),(1079,6936818041063652671602),(1080,1035948325248360595),(1081,999917328870744214),(1082,8080516178031825715357),(1083,50583642456090),(1084,999919527894032538),(1086,77380439992346897661976690),(1087,124807925784691),(1088,27506272503542194532073478),(1089,238048629882912),(1090,8121114712),(1091,517964540790104090),(1094,6936818044912748806259),(1095,75262532168530987465097330),(1098,175926222782493),(1099,130307833176253),(1100,128657491460122),(1101,1058473471284396146),(1102,9445849990953801924781),(1103,136905372786896),(1104,56630755123222),(1105,28110587807869520008265734),(1106,1745010702),(1109,846779546565034098),(1111,126037084249175721389563930),(1112,6899902032168378056819),(1113,4243142982560062373917),(1114,1085497818096238760),(1115,981904029939548275),(1117,1085494518957400233),(1118,206716307136616),(1120,63779258589244),(1121,119861063278730),(1122,63779392602162),(1123,842273745229897842),(1124,16712081630),(1125,1711431637256331309),(1126,1121520566325100658),(1127,4362567712),(1129,1053958323832209555),(1131,1288077325875019802),(1132,13208413754460270772294),(1133,986392234793754779),(1135,136904701657257),(1137,128649035210778),(1139,62126769430560),(1140,8671010163816297185394),(1143,517973337956999210),(1144,127005875363982),(1145,8670969634721743126733),(1146,66799055180945065252061320),(1147,119860459298951),(1148,170430141227058),(1149,1062978719844090060),(1153,1612380482799722594),(1154,108203325485551235583762470),(1155,4464621023177971605563),(1157,7261682063566002567025611843829807),(1158,103916399558813),(1159,63225878470678),(1160,224854490456104),(1161,157231907782663),(1162,343),(1163,3210111812980367835146),(1165,517963990832963606),(1166,287),(1167,3154329622),(1169,4362469408),(1170,186368428949510),(1173,4362559520),(1174,8855495628299160641650),(1175,1396218146784206870),(1176,1080993118353596618),(1177,487304290122605574295806762269036482232358),(1178,96218677207186),(1179,27506272508045244336586758),(1182,1153027620029702304),(1183,111834161457776018038775858),(1186,14020070494803673833564),(1187,4362567728),(1188,127008760971369),(1189,13355960682153648021546),(1190,102816082665611),(1191,1396163716932050959),(1192,34759827421229969580310534),(1194,132506722107585),(1195,10994750418568285085706),(1196,311),(1198,183624683593798),(1199,1085496717980950733),(1201,1630361895557636173),(1202,127008761258150),(1203,11677204502),(1204,8523395679932774531207),(1206,47834259308566),(1207,1058449279075721355),(1208,63475173277808086433841299),(1209,77380144839949663822274726),(1211,27506272508045244403736594),(1212,109416789487935323655462954),(1213,8855495625550381531290),(1214,1058452027854921882),(1215,202317723664461),(1217,1040455772025577647),(1218,121510733349021),(1219,8560329705972183711912),(1221,1540294300318351379),(1223,136903762043084),(1228,14462706747891402465286),(1230,18438258805648117498970122),(1232,842273746773524627),(1233,91276076326414622486913038),(1235,140753662451793),(1237,1004420377198420115),(1239,1067475172176052429),(1244,1711434386572542012),(1245,1842034374364004401),(1246,1288077325875019790),(1262,9150638968851158327395),(1264,1666398390298886194),(1265,1058448728716075162),(1267,4362559536),(1268,224854087524358),(1270,1747432393037717551),(1271,222657211752454),(1273,1819489987075645487),(1274,102816485294234),(1275,11745411207),(1276,1058449279075868826),(1280,8670987648019666911370),(1287,127005338452137),(1291,1288079523354746894),(1293,157240564908046),(1294,8523382168583801094294),(1296,130304208887976),(1297,98416425255046),(1301,103915929821352),(1306,16711516313),(1307,8523413684433464967302),(1310,1040449725651321031),(1311,31131758528153741401669642),(1312,129204025663563),(1314,1396179110363324454),(1315,35738087735338),(1316,127008760782983),(1319,11745189927),(1321,126456051392551),(1323,1414162722278776874),(1325,86447346507247450219020379),(1326,164378196393990),(1327,129207784546474),(1330,1504258906229702670),(1334,103366643802282),(1336,119860459298963),(1337,824256600088977543),(1339,102816283992218),(1340,8191340768108727459987),(1341,1040455773099180166),(1344,12765664863547799822362),(1348,842269349196808334),(1351,968374537145409671),(1352,16711688364),(1355,3357699280217485934598),(1357,12550791307),(1359,8670987648018593210506),(1360,129205569806511),(1362,12618090917005437362198),(1363,127008761045127),(1364,11745435783),(1366,96218677297287),(1368,1085496717980590253),(1370,8670969634721742692491),(1371,130303873360038),(1373,7969898749689559433364),(1380,1558304301117038618),(1381,16174973137),(1382,170436315504695),(1383,13355929156955920621615),(1384,1121523315976298665),(1388,1117024664621293736),(1390,136349643120727),(1391,136353804386393),(1392,11745411211),(1393,74962256293718162515812518),(1396,999914576467411037),(1397,16175055041),(1398,1441218405574549536),(1399,1053937981793214605),(1400,8121024600),(1404,1153027619023028384),(1406,136905372827856),(1409,224308023345251),(1417,1080993118353195178),(1418,12618554848791562485782),(1422,129204361732262),(1427,842273747646120104),(1428,1116992770998689846),(1430,1693419988130340967),(1431,129205234262191),(1434,8670969634171383144587),(1438,1540297598853333017),(1440,66528171753532),(1443,986391134476779675),(1445,1058472918575866025),(1446,1396179110363324438),(1454,75264524655623515695136942),(1455,14630608971),(1457,183623408468015),(1459,170430141227046),(1460,1292580925502537766),(1462,842273747645841542),(1465,136905372631213),(1469,16108069005),(1471,118207768879242),(1472,3506368),(1476,12886147105),(1477,122610243788823),(1478,175932329959456),(1482,1058470170803527819),(1484,1040455772226904243),(1485,1067467472507240590),(1490,1085494518957334697),(1496,936836693692047406),(1497,1666447868389384290),(1501,213858971246598),(1504,1085496717511073962),(1510,213858702778378),(1511,224307486441571),(1514,1010267275345448851108805279782),(1518,213862125977699),(1524,1053944579131539622),(1525,1067481767030939687),(1526,100615582834826),(1528,1288079525166833696),(1529,130304678666394),(1530,124802153930794),(1531,11141234734),(1532,34456525915544701768908806),(1536,11142045110595588571147),(1537,869297543829495962),(1539,102816082665614),(1540,157233317150742),(1541,140753663525076),(1542,1040455772226789511),(1543,100616858042521),(1544,12282331289),(1546,106115422871725),(1547,1153027619090047129),(1552,10470228001),(1553,2351296),(1555,761196308224655500),(1557,119857237680263),(1558,6641584559244304302216),(1568,864738960902316064),(1570,136901278662809),(1574,8855495625552462184620),(1577,1153054011463360681),(1578,1085496168560468137),(1581,34456525915544702910005271),(1584,15503581319),(1589,986394433816969373),(1594,129204361732238),(1598,1396172513025007638),(1603,224307956056145),(1605,846853145309220564801958363154),(1606,129205167054990),(1614,102814740209757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c0c2803511e9 0x47c06f80b900ba 0x30c0b4800b001a 0x942a78b890046) (w 0x96c05d400b806e 0x2aec01a8337030a 0x44408f80df0172 0x17c033800d0ebe)) (q (w 0x2e242a780370016 0x8c061802502d2 0x174c32983848017 0x8e03c89e8803f) (w 0x1eb2012cc151521 0xa4a01ac045008e 0x27bc4f9403781b2 0x1abc07a86fa807b))) (q (q (w 0x16c252405390aa 0x17e60a86fa80bb 0x206a031c1e10df5 0x1c42046c80108f2) (w 0x25e38e80959256 0x6cc35740bb818e 0x2ec15080bd830a 0x1ca43728adf019a)) (q (w 0x243c38840bf80b6 0x30e02d8729019e 0x42c0378a890539 0x185435786fb0193) (w 0x1c0c06780c310aa 0x16c39486e5017e 0x2fc0668052817f 0x2fe372805b0e52)))) (q (q (q (w 0x2e2461082b703b1 0x2b7c2d980bf02d2 0x33e30f80bf80b6 0x1c7415881770c9d) (w 0x18ec31686f3041e 0x43403786fb0bc6 0x21543b287570b62 0x1ca406686150d5e)) (q (w 0x1c0a06fc71100b6 0x1b9456f80df0176 0x33405e40bb80b6 0x2ec04687290dca) (w 0x16c56f80cf017e 0x1ca437280cd00a6 0x1e34610405380b6 0x2b7c0298b89011b))) (q (q (w 0x90c2aa405380b6 0x14c442873c8177 0x15bc1e987f2817b 0x19cc3618b3d0fe2) (w 0x158205fc2610f36 0x18ec0de820700f2 0x248c46786af0d82 0x2fc388875715e2)) (q (w 0x1ca405e8053019a 0x31c38e873d00b6 0x1bea05fc0c71712 0x15b42b440cf83e2) (w 0x323437d40df8eca 0x183c184886e81e3 0x1c0c06f873c81eb 0x1ca405e80530dbe))))) (q (q (q (q (w 0xcfa05ec05b017e 0x2fe54b85db1606 0x177c3378553084d 0x24b437d40f78d7e) (w 0x2f605e86e481fb 0x1c7207fc05b0e51 0x178c31d803f0022 0x1d5c36086af0bd6)) (q (w 0x14c07f80cd0eca 0xfe15081848023 0x2332066cb99066d 0x228439a410187de) (w 0x143406680a88207 0x23c1c38477119a 0x42054c49b0962 0x9406140119712))) (q (q (w 0x2f442a87030df6 0x44063805b0dbe 0x31d409f8184804b 0x1bc37d800f0f12) (w 0x1b4c35788550672 0x2f402985b30e06 0x31c02d86df0e52 0x40a012c0250022)) (q (w 0x16c36f872900a6 0x960088025018e 0x94008808d0179 0x9606381ae8023) (w 0xe6a008c0110dc9 0x253c49140538352 0x26f42d8862d0e3a 0x23638187650bc6)))) (q (q (q (w 0x3141548593080d 0x4400e805b00a6 0x14e07f808d0b62 0x1c0a05ec75b0e55) (w 0x4bc60740c381b2 0x740d486e3094a 0x502066c05b0022 0x112c224812702ea)) (q (w 0x3645a680f70e22 0x153c09a80cd0e06 0x18b43ab86c90daa 0x129423287290b62) (w 0x40e029873d00b6 0x1ca4086c0d9121d 0x8ba091c05b0223 0xaec14e412d97e6))) (q (q (w 0x1c44093812d0022 0x7406687030246 0x1294029854f0022 0x150a029c10300b6) (w 0xafc4f140cd823e 0x40e0f787cd168e 0x234097cc110021 0x14c2d9889d01fe)) (q (w 0x443208c1081ff 0x2adc0f28512829b 0x1f941548187030a 0x1cf439a829f0682) (w 0x4400e84b50e72 0x1ca404686d50d1a 0x3fe02d805301fe 0x2ac40a7ca350021)))))) (q (q (q (q (q (w 0x12d4008801d01fe 0xab4008415180a6 0x1c0c06c8b4c82ab 0x5542d8862d0e22) (w 0x158c02d80ff0e52 0x12d4008801d02a2 0xaa400840ff80a6 0x29944d384c282a3)) (q (w 0x2120abc5b30682 0x55c261806f09aa 0x2fa400e40858682 0x2adc2a341578022) (w 0x1dac26a818702ae 0x1cd43f38341097e 0x16cc36a868d0e6e 0x16c39480ff00a6))) (q (q (w 0xe6a0abc011003a 0x5de008801d018a 0x268421d8ae10019 0x4400e81771822) (w 0x61c1a0876a82ef 0x1cdc39a85b102ee 0x16c02981570e52 0x86c357415781fe)) (q (w 0x1ac43bd872b1716 0x1c4438187e70ec6 0x1ca407f80530e3a 0x58406486ae82ef) (w 0x1ca2064c7650bc6 0x16c0ab8161811a 0x62c156873c82af 0x68602d87290022)))) (q (q (q (w 0x1cd439c86d50d1a 0x3fc02981570e6e 0x5de02d8177035b 0x4406c82bb0191) (w 0x4400e818b0e7a 0x16c39486d50d1a 0x1cd407f873702ee 0x1c0c0ab873900a6)) (q (w 0x16cc4b940c9835a 0xe0c03280a681ff 0x23c0c2800d08e6 0x53414f80e102a2) (w 0x12d4008801d0b46 0x3242a7816900a6 0x1ce2053c05b094a 0x4400e81a101fe))) (q (q (w 0x4b409740e18e6e 0x61c26a80e1024e 0x12941a0876b097e 0x16c3948011003a) (w 0x1cd4064854f0e6e 0x1b5434680a70fce 0x18bc2a640a780a6 0x24ba070c5b3045a)) (q (w 0x74558814f0206 0x36425284b50022 0x1ca402980a70e06 0x48c38140ff80b6) (w 0x3fc2b14103814e 0x14c25a8011003a 0x3842cd873881ff 0x1dac25f818709aa))))) (q (q (q (q (w 0x3fc0ba87370fce 0xf4c0818711024e 0x74252834112da 0x1d5c36487350022) (w 0x1d8c34e87650cc2 0x1b5434685b10c5a 0x1ca406c854f00a6 0x324053870300b6)) (q (w 0x1c1c19d870080a7 0x1c0c4598710814f 0x14c06387290de6 0x16cc2fd40c980b6) (w 0x2d2c17f40e18022 0x38602980e10192 0x11ec38886370f51 0x31d43ff86f300de))) (q (q (w 0x21740c28c1703ca 0x364194805d0a66 0x3840b48703056a 0x31c39480110b66) (w 0x14a070c05b00a6 0x4400e80e1001e 0x288415c87ee81c3 0x4406385b306ce)) (q (w 0x16cc15a817910ba 0x3fe07080530022 0x14c2d985fb0191 0x28ac1b340c98022) (w 0x5a415a832910ba 0x40e00880c70b66 0x7425a8563001d 0x40c06480ff0022)))) (q (q (q (w 0x42029c05301c2 0xacc00840c9853e 0x14c0c080f481c3 0xfdc553800c81ff) (w 0x14c25885830b46 0x40e02e8011003a 0x340fd82630f85 0x2b843d78c610247)) (q (w 0x95a096c0530352 0x4be00882ad00a6 0x67c55488e917d1 0x74029805b02fe) (w 0x61c5f4414d8022 0x40c2d8862d16ce 0x7406487030306 0xacc02d87290022))) (q (q (w 0x10642c4414f8022 0xe0c289847b08e6 0x23c0f282a710ca 0x74029805b0962) (w 0x23e02e81850022 0x23c008812d0039 0x8fa096c4f5029e 0x9140b58a7b17ea)) (q (w 0x5a433181870372 0x2e2c5b388f90c72 0x18b40968703011a 0x1d942d885e30c86) (w 0x23c39b871d0e22 0x1ca4008801d0432 0x6140ff84f500b6 0x279a046c05d029e))))))) (q (q (q (q (q (q (w 0x1b7452b808f8a8a 0x179409786630e72 0x1d942d885e30c5a 0x1c74388870301b2) (w 0x2342c580a902aa 0x4400e8053029e 0x23602d872900ba 0x16c258822b15c5)) (q (w 0x4400e819f00a6 0x2360a6808c8153 0x98c06e812112e1 0xc9c0b5800d07ee) (w 0x13d40b980c9030a 0x14c02e8011003a 0x27a2064c0110552 0xa44336885f032a))) (q (q (w 0x18b422483e70cc6 0x37c4b6824b0bc6 0xd0431387650b62 0x1cf438182ef0186) (w 0x32438e87110e6a 0x1194008801d00a6 0x23402d872900ba 0x3840d78c448187)) (q (w 0x4400e80c30192 0x2fac04240c3811a 0x1ca42d987c70fde 0x293c3f2408580b6) (w 0x2140b58739001a 0xaa414f818502e6 0x1b5437986610d1a 0x1cf40a183410eca)))) (q (q (q (w 0x7438e87110e6a 0x216402d87290022 0x14c04680c30966 0x54404240c980ba) (w 0x2145968738810b 0x14342b382590ade 0x14c2598011003a 0xe041cc8646810b)) (q (w 0x112422586a314ca 0x10940ae80d301ae 0x1a3404283d312da 0x1b5433086710d7a) (w 0x1cdc1a087650eae 0x1ca4064873d0e6a 0x216046805b0186 0x25b412183d30a19))) (q (q (w 0x1cd41a08b8b0c4e 0x1ca402980850e06 0x17406184b300b6 0x3260aa8085811a) (w 0x1cd43818b8b010d 0x1ca423280530192 0x326046805d00b6 0x2e42d684891029)) (q (w 0x1994401856f06ee 0xbbc4b683d30566 0x554381871d1716 0x1cd41a087570d92) (w 0x3240b4854f0e22 0x23406184b3010a 0x14c008805b0e52 0x26ac151408580ba))))) (q (q (q (q (w 0x16f4539800d01ba 0x74029805b04c2 0x2140b0805d0022 0x1ab453b408d80b6) (w 0x25346038081168e 0x4400e805303c2 0x23041b840b980ba 0x15ac62982e70ade)) (q (w 0x1ab4353873707ee 0x1f34507800d14f6 0x6140cf8aa91536 0x3fc05c805b0b66) (w 0x174046854f024e 0x4400e808500a6 0xfdc259850c80b7 0x2a6c00686ad0766))) (q (q (w 0x3fc02d81851552 0x2342a781270172 0x4400e8053010a 0xe0c0c2405b80ba) (w 0x2a40bc81030652 0x14c2d9800f0962 0xae402d8011003a 0x2be2029c05b0022)) (q (w 0xad40bc800f035e 0x31c008801d0b66 0x2d9a008c05300b6 0x176c643401d92b2) (w 0x16e03788f080a7 0x1763b285e302c6 0x15c33c82090085 0x46c2fa847106f6)))) (q (q (q (w 0x1cac388873d07b6 0x12e404b800b0e52 0x1f143ea86310a76 0xcf43e0404384e6) (w 0xd4202bc4b10042 0x260c4b28057154e 0xa4202bc4b10352 0x174417789471332)) (q (w 0x229448980730e3a 0x18b408d870301b2 0x9cc3ea85810b62 0x1ca43b286710bc6) (w 0xbbc16040858016 0x2140d485a10452 0x23608d84b90432 0x21344298a5f14e1))) (q (q (w 0x19ec42f82430396 0x12c438e82ef0153 0x23437d82410e6e 0x1c4408d82730c62) (w 0x10c04b800b0e52 0x1b8c60740438e56 0x1ca2046c1a90552 0x2e606280d90042)) (q (w 0x318411480570245 0x17202bc1a915c2 0x46c112405d8236 0x30c02e86fa8187) (w 0xba202ec7110e56 0x1e142e08073047a 0x1c3c13382eb01aa 0x1c0c39e8739049a)))))) (q (q (q (q (q (w 0x17402187110236 0x10c39c405d8e56 0x31448b896c8187 0x19fc25380b707ae) (w 0x157205bc00b0e52 0x35c16385db179e 0x8e43fa8677043e 0x12e405b86fb00fa)) (q (w 0x1dd430b86430e52 0x1c0a05bc00b0b62 0xdec05b80c9821a 0x160423885f50d3e) (w 0x1dd4338867d0d62 0x16c43b28273110e 0x1c4439580bd07b6 0x17400587290086))) (q (q (w 0x19fa02ec71d0186 0x297c47b40b78962 0x61c0e588e910a6 0x16c430b8221043e) (w 0x1ce437d823900fa 0x2de00584b1016e 0x17d437d805b0375 0x1ca439b837d0482)) (q (w 0x1d9433e811b0016 0x1740218711016e 0x212021c72b012e 0x1c0c06c87110b52) (w 0x2c2d887750e52 0x1cac04b80430972 0x29740ee40438e3a 0x176008877c80b7)))) (q (q (q (w 0x3da042c1991801 0xb4c32640b781b2 0x4425886cd07de 0x122417789b88187) (w 0x109c224891681bb 0x44c24083d312da 0x178c3fa810b022e 0x37e00887650ce2)) (q (w 0xc642c782490a55 0x5641688209110a 0x2d042d583a101be 0x179406e82ef0ae2) (w 0x16c431d86bd0d92 0x14ec04686fb0eae 0x2e2439480430972 0x25c005873d0e22))) (q (q (w 0x26141aa890681bb 0x202a070c54f0912 0x1fd406f810b078e 0x443b286610bc6) (w 0x138c20f8af081bf 0xb1c25581990aba 0x176418c86890c1a 0x74c06f80d301ae)) (q (w 0x1f411c821f0442 0x185c070808d0df6 0x1b542d8863b0d66 0xa2406e87390eae) (w 0x1ca402184ff0972 0x2c39e87111712 0x1c4439480c9012e 0x1dfa06ec0970016))))) (q (q (q (q (w 0x125c38a84750bf2 0x30b206fc54f0912 0x292401982a9053e 0xd343fe40e18962) (w 0x38406183371596 0xcc25885ed12be 0x2ad43c3800d0efa 0x2e240b4804301be)) (q (w 0x25c005854f0e22 0x37638e801101ba 0x1cf206fc9830df5 0x1ce2070c4d5117a) (w 0x252445e40f791ce 0x1bec03e8825030e 0x1d5c35e84b7011a 0x23600585b10c2e))) (q (q (w 0x2c38880c90e51 0x1c4439e8737011a 0x1c7406e80951712 0x3fe0ea86fa811b) (w 0x1252081c0110b69 0x1f3c2d684a712c6 0x9c43ae84490896 0x20e412185fd04da)) (q (w 0x209418b82350462 0x15c37d807d0096 0x1b2439482890972 0x2c2d886170eae) (w 0x1cdc0b682730d3a 0x37423280950e22 0x12e39e8043011a 0x1ca202bc0d502c9)))) (q (q (q (w 0x15bc4bc410d8dfe 0x4860e888cb0a4a 0x17540e6818f1775 0x18e40dc8121047e) (w 0x1b2431d853b05de 0x90c139869d0eae 0x2d9c06c8627048a 0x1ca438886d50bbe)) (q (w 0x65a090c7030016 0x19b430280030cee 0x8ec11e89bb0baa 0x19c43ab863b128e) (w 0x48439c82ef0eca 0x189c2ef824516ce 0x1cdc38180d90daa 0x25400587290e22))) (q (q (w 0x10c23284b90096 0x1b02001c08d01ba 0x176a011c6af0046 0x8e01180d501a2) (w 0x1caa001c0030e39 0x42c42f404391c6 0x142c0e582268097 0x1bc47383bb0df6)) (q (w 0x2560c6828c811b 0x486351815f010d 0x43606280d90219 0x1cc11e823b05d1) (w 0x235c38141239246 0x4be49283e4825b 0x1bea0a1c4470b7d 0x122c09740818102)))))))) (q (q (q (q (q (q (q (w 0xdf4564857d08e2 0x58c009867d00e6 0x4be36087650bc6 0x53663e85d7051d) (w 0x2f345fc80950ba9 0x46408a814d01aa 0x35c44a811c812b 0x48404380470136)) (q (w 0x4863ab863b08ca 0x2bb403889f31245 0x7a038c7570c76 0x29941e18399008e) (w 0x21a0a7c0d7003f 0x35c03d408781b2 0x1b641a08581154a 0x19f433886610bc6))) (q (q (w 0x29042d7407b8eca 0x112c440415188de 0x57403c80731142 0x2c39484710d46) (w 0x25b4225897682ab 0x122c0aa8467084a 0x178c3388581091a 0x1ca41a087650cfa)) (q (w 0x54402141578016 0xbbc42f81cb02ae 0x19f43ab86c90e56 0x25740aa41518eca) (w 0x1ca41a08ac906fa 0x1bc0b341558016 0x220400a87e482c3 0x107c225841d02ce)))) (q (q (q (w 0xc0a88734802b 0x25c05e873d0e22 0x1ca422584e082a3 0x2fc53241658016) (w 0x22841bf815d01ae 0x1d9433e866102aa 0x1ca41ee86d50d1a 0x25fc1bf80150016)) (q (w 0x1d5c354800b0e52 0x1b5434684d70bc6 0x1d9433e846f10ee 0x125420285be802b) (w 0x1aa40b2897f120e 0x192205fc4d70eae 0x1a8c22584490732 0x1ca405f88a114ca))) (q (q (w 0x56c3b286610016 0x1cd4232816d02b2 0x112c4a841658e7a 0x2284489842b00e6) (w 0x1cda0b5c34102ce 0x1a8c1bc85010a2a 0xe8428e816b02ba 0x12d42b88b410b56)) (q (w 0x1d5c364800b0e52 0x1cd43b286710bc6 0x176c2ce416b8396 0x244c2158073014a) (w 0x59e33885e302ce 0xe141e58503067d 0x1242ed86570cce 0x34c53286a30732))))) (q (q (q (q (w 0x5ac0b3815d01ae 0x2c3948341017e 0x1a343b2866102da 0x217c40c87350daa) (w 0x1c4439e816505de 0xc04b815108ca 0x19743378c8a8007 0x44c4f4801f0cda)) (q (w 0x1ca41a0815902b6 0xc38e401f8016 0x23ec46f88b48007 0x171409f84b10656) (w 0x25e03c81228093 0x15a05fc23d063d 0x44464405780f2 0x35e073829681a7))) (q (q (w 0x1adc4c7840d087d 0x120a073c011057a 0x49401341139262 0x116414c40278022) (w 0x49605e86c08247 0x180409fc00f0df5 0x4943b285e30172 0x49606387030e22)) (q (w 0x1bec0ee84ff001d 0x80c3b285e317e2 0x1042e98611068e 0x209c06880d50f0a) (w 0x494487872b0236 0x23ca092c61b0e22 0x3fc39b41518022 0x26143af8151001e)))) (q (q (q (w 0xf4c379843f10e6 0x4412685cf0bba 0x1c4406280d90e52 0x1f7435985e5121e) (w 0x1c4412686d50b62 0x3fe09280c70e7a 0x10fc22183e91479 0x3c17641598022)) (q (w 0x49437f810b0172 0x31406c872901fe 0x13dc1c8800c82bb 0x16d400784b10b46) (w 0x259c092801115d6 0x443dd815d01fe 0x1c4436e8ace81ff 0x31c07f8702824b))) (q (q (w 0x5761aa833681ff 0x3220b2c75f02b1 0x3260058729018e 0x4420b5c71101fe) (w 0x12b409241118016 0x20940c789e90d16 0x16c430b873702b6 0x36448f87630d3a)) (q (w 0x5ac25c800b0e52 0x31c07f87030df6 0x44e0088112824b 0x25940c389a30525) (w 0x56c0898387066e 0x1b542ef80d90216 0x2c39485b10c2e 0x65e0c3829082ef)))))) (q (q (q (q (q (w 0x12c41c3833712ca 0x3640bb87f48343 0x1d942f184b10df6 0x30c381800b0e52) (w 0x31c0b5812501fe 0x178c05e87f4824b 0x31c38180d90eca 0x1bec07f800b0e52)) (q (w 0x5de0078125824a 0x13dc47481870a21 0x4940bb84b10f76 0x1ca4063870301b2) (w 0x440b580ff0016 0x3fe388801115d6 0x207a092c1330df5 0x186a099c2370466))) (q (q (w 0xf8a007c00f024a 0x4962ae85590806 0x1f920b5c0ff0e69 0x3540ca86af002e) (w 0x291200bc6d50d1a 0xbcc5dd85d5031a 0x72c52b82cf00ae 0x31c381824d1626)) (q (w 0x1d942f18025096a 0x16c42f286d50bbe 0x1ae42878228804b 0x1ca20bbc0c70f16) (w 0x13040c38177010e 0x5c4f4868b095e 0x943dd873d0ea6 0x1ce405e86d50d1a)))) (q (q (q (w 0x13fc07f80c70e06 0x5ac08d810b001e 0x80c02d40258022 0xd1c41380d10082) (w 0x124422240138026 0x1cf43c583f1094e 0x1ca40b187bb0026 0x3642f1868d018a)) (q (w 0x1ce43b286d50d82 0x3fc06387030e6a 0x94007821909fe 0x4c38140418022) (w 0x1d9436085e302c6 0x86400784ff018e 0x12bc4814013804a 0x1424011868b045a))) (q (q (w 0x58c03786d50d1a 0x31c38187650bc6 0x1cd439c872b0ea6 0x3fc02080130f76) (w 0x44012800f09fe 0xb3409987788027 0x42c08688548047 0x1ef4166828c804b)) (q (w 0x1c4c36a85df02be 0x46c06380ff1022 0xa4c03b80228083 0x1f8c40880410d5e) (w 0x31c08d81170e26 0x16c430b86d50bbe 0x294c522402381fe 0x1b542ef80c70df6))))) (q (q (q (q (w 0x8a020c01301fe 0x1bec0208225004a 0x4e06387030026 0x8e1a081670c4d) (w 0x960c887a30f79 0x1ca400f834105e9 0x10623284ff0016 0x1043b280d90045)) (q (w 0x1c0c39487bb0e7a 0x1b54346873508ca 0x8e00880c70016 0x1ca406c815b0049) (w 0x32401140258016 0x4c07f800f0e72 0x177c0cb822c801f 0x1bc06387030daa))) (q (q (w 0x8c14086fa8047 0x2f436a88a50bbe 0x1ca406c80ff001e 0x31c00987030016) (w 0x4e0088aea801f 0x36448f400f801e 0x8e381800b0e52 0x1abc14980770c31)) (q (w 0xe7a020c6d50bbe 0x1efc02282010bb2 0x34406a815f0f7a 0x3e007871080b7) (w 0x110a030cbc100c1 0x4424140778022 0x3fe008843e8193 0x1b3208bc01110f1)))) (q (q (q (w 0x44322411b8022 0x57e00889688267 0x20ba0b3c011135d 0x4441e416b8022) (w 0x636008839282ef 0x29e20cbc0111669 0x4457441ad8022 0x6ce008886c835f)) (q (w 0xb2a0dac01108f9 0x440fb41b98022 0x70e00883fa8377 0x19620e2c0110b2d) (w 0x443dd41cd8022 0x1ae008806a83a3 0x170a0e9c01109dd 0x4426341d58022))) (q (q (w 0x76622684228023 0x1bea0eec1ef0df5 0x6ac37d41a7834e 0x6760ce86fa8357) (w 0x7e20f0c2290df5 0x7b437d41e58432 0x6a60d486fa83db 0x1bea03fc07f0df5)) (q (w 0x20d437d419f833e 0x7c610c88d283df 0x1bea0fbc219130d 0x1e9c37d41f98fbe) (w 0x7f610c8a3683f7 0x1bea0ffca0f0df5 0x24d437d420394da 0x82e54f86fa8413))))))) (q (q (q (q (q (q (w 0x1bea107cab10df5 0x1ddc37d421194e6 0x85654786fa8427 0x1bea10dcba50df5) (w 0xbf437d421f968e 0x8a629a86fa844f 0x2d72115c5290df5 0x1a9c37d422d8432)) (q (w 0x8ce43786fa845f 0x1fe211bcad10df5 0x10c437d423d8432 0x92663086fa847f) (w 0x1bea125c21915dd 0x195437d4259882a 0x6ee10c81ba84c7 0x1bea133c9f90df5))) (q (q (w 0x2a8437d426993c6 0x9c659786fa84db 0x1bea0e6c2190399 0x236c37d42778b7a) (w 0xa0655486fa84f3 0x1bea141caa70df5 0xb0c37d42958766 0xa662b186fa852f)) (q (w 0x1bea14ec4550df5 0x2c7437d42a18f5e 0xabe10c878e854f 0x1bea044c0890df5) (w 0x117c37d42bd865e 0xb062ca86fa857f 0x1bea07ac0f50df5 0x188c37d42c3955a)))) (q (q (q (w 0xb264fb86fa858f 0x1ca20e3c219038d 0x2a0439442198016 0xe00780028597) (w 0x24ac166c00f0e39 0x122401842cf8e22 0xdd428e8b7b0132 0xd1c0e5810b0a26)) (q (w 0x93438e82ef148e 0xb3c25a800f0e22 0x12540a8815c8063 0x16ac2d685270912) (w 0x266232856f0afe 0x20641498195003d 0xffc04c856b0486 0x364369896d07a6))) (q (q (w 0x119438e82ef0e72 0x18b43ab86c909fe 0xd042a781350b62 0x114a00fc2190e6a) (w 0x176c25f867509b2 0x244c05d83d500e6 0x1604369896d114a 0x1ce406c80bd0cf6)) (q (w 0xd0400f872b0e3a 0x1cd43888b8901de 0x864018858b001e 0x16c42f28775059e) (w 0x1a343b2867d0ce2 0xc06980030daa 0xc62428728803f 0x7da039ca0110a5))))) (q (q (q (q (w 0x12c40e4889b0382 0x66c3aa80c08133 0x7c00780dc8177 0x3be47c821881bb) (w 0x57616781110e21 0x2e435780970e71 0x1c7400f815d0e22 0x72c0254097801e)) (q (w 0x30c0d088530226 0xa2400f815d0962 0x2a2025c5b10c5a 0x1794025872b017a) (w 0x2e416682ef0b62 0x7c0ae800b0962 0x227a025c0970e22 0xcac2bf833706c6))) (q (q (w 0x171427484610ea2 0x3740ae84b10096 0x267200fc289003e 0x13343a0404b85ee) (w 0x23c12288f8812f 0x16c431687390dba 0x1c44001858b0432 0xb3c166801f02ba)) (q (w 0x73c1188778811f 0x1b8422e80fe8153 0x23e406280cb0e52 0x15741e9824d169a) (w 0x9342d8862d109e 0x1c4449586d50d66 0x2e6001801f001e 0xc6c49182f71265)))) (q (q (q (w 0x1b5434687570c76 0x44405c40a98152 0x8d462d40b98e22 0x248c146829105ee) (w 0x18b43ab863b0636 0xfdc00640bd8b62 0x2ec429b8167004e 0x2b2c6058b7309e6)) (q (w 0x153c2e281690202 0x19c29b40279712 0x2bf40378b9b0122 0x1a141be83c50d46) (w 0x153c39a80270e56 0x1cdc10c81690966 0x2e4047800f004f 0x19e00182cf003e))) (q (q (w 0x1cd4177802503c5 0x1c4403385b10c5a 0xb3c00f8737059a 0x19e48883a6804b) (w 0x23c144800f04ad 0x57400f8003004a 0x3c1568b88803f 0xc00f82cf0e06)) (q (w 0xa62007c2c50007 0xa5200fc003096a 0xc1c680f10102 0x7c08181dd043e) (w 0x1b74477401f8006 0x31ac00140258e6a 0x24600f813e811f 0xb940fd85510319)))))) (q (q (q (q (q (w 0x1cda05cc00313ea 0x96c0014025804a 0x37612e80028187 0xa088c3010005) (w 0x7a4001415d860e 0x6560f9800282cf 0xa0cdc1dd0005 0x4ac00141a18d5a)) (q (w 0x4a609480028257 0xa093c1270005 0xc1400141c985b6 0x47e08f800283bb) (w 0xa0f1c2dd0005 0xb8c00141e985c2 0x91616f800283e7 0x77a126c2e50005))) (q (q (w 0x3c12841df801e 0x95e130800284a3 0xa031c0630005 0xc0c00141ed83da) (w 0x976132800284b7 0xa12fc25f0005 0x79c001426185ae 0x996184800283cf)) (q (w 0xa148c2d90005 0x1bdc00142c58d8a 0x7c60f88002859b 0xa167c96f0005) (w 0x5ac00142d192fa 0xb564bd800282d7 0xa0bbc1770005 0x16dc00142d78f32)))) (q (q (q (w 0x7ee0fd800285b3 0xa0edc00f03b5 0x21a400142038406 0x82e105800285b7) (w 0xa109c2130005 0x2c9c00142dd9036 0x65e0cb800285bf 0xa170c7d90005)) (q (w 0x6b400142e38fb6 0xb963f98002835b 0xa174c8010005 0xa1400142eb871a) (w 0xbb64198002850b 0xa177c8470005 0x3c08e421f843e 0xbce3288002823b))) (q (q (w 0xa17ac7ab0005 0x8a400142f9927a 0x8be11780028453 0xa0a4c1490005) (w 0x8f400142338466 0xbf65ca8002847b 0xa17fc8670005 0x99c0014301911a)) (q (w 0x9a6134800284cf 0xa181c8750005 0x24340014305911e 0xc266018002860f) (w 0xa136c26d0005 0x22ac001427184e2 0x7360e680028617 0xa187c3b50005))))) (q (q (q (q (w 0x9dc001405f80be 0x9e613c800284ef 0xa151c2a30005 0x327400143119162) (w 0xc663fb8002862f 0xa191c8c70005 0x94c001432786de 0x85e10b800284a7)) (q (w 0xa194c6c70005 0x1044001432b8812 0xcf620b8002865f 0x1214ac2950005) (w 0xa640014005801e 0x3c607880028533 0xa19fc5750005 0x2bc001429d853a))) (q (q (w 0x7560ea8002815f 0xa1a3c42d0005 0xabc001434993ea 0xd2e3e58002855f) (w 0x255a13dc27b0005 0x224001434d801e 0xd4629c80028113 0xa0bac1750005)) (q (w 0xafc00140fd81fa 0xd4e5b68002857f 0xa066c0cd0005 0x4f400140f581ea) (w 0xb1e1638002827b 0xa067c0cf0005 0x164001427d84fa 0x16600782048007)))) (q (q (q (w 0x532090c00f0241 0x3c02d414d801e 0x256007809480b7 0x12a102c00f0bad) (w 0x3c05e404b801e 0x72c00f8024801f 0x27c1ab855c804b 0x1b2a05ec0d1013a)) (q (w 0x49c38e86f30992 0x16c43ba816300de 0x9439c80b90216 0x752012c01f0122) (w 0x153c39a81270952 0x24401287390e6e 0x1d5c36b86c91062 0x7241ac4025803e))) (q (q (w 0x48446b43558c06 0x1dd409f87350e3a 0xd5439485b10e06 0x7c01284b303da) (w 0x18fc0e9800c8243 0x1db40da41d387e2 0x1f5c1f881d30b12 0x99462241b58f2a)) (q (w 0x45c00380eb0022 0xfc40f483590dfe 0x6842dd86148023 0x404008810b0256) (w 0x18fc3018795036a 0x9400f84b30e06 0x21c39a40118242 0x4439484650e06))))))))) (q (q (q (q (q (q (q (q (w 0x3642e64011804a 0x49c012c341031a 0x7b4048854f0e6a 0x4400f87030432) (w 0x93406c851a810f 0x21c09f854f024e 0x4400f87030432 0x3140a180768023)) (q (w 0x1ca419c808d0d5e 0x24140c588d9030e 0x1cd439b871d0fce 0x1b5c3b488310e7a) (w 0x2b72043c739018e 0x3439484250422 0xf4c3b286710e6a 0x216416282770c06))) (q (q (w 0x44259808704ae 0x18c01f4087803e 0x44043803f8556 0x2360d382c2810f) (w 0x32048c12b06a6 0x93413b8129011a 0x23404881d4811b 0x1d5c36b86c91062)) (q (w 0x7c39c87370fce 0x422046c011010e 0x9dc00681a70646 0x21c046825710b2) (w 0x7e008801f0966 0xab400880c700b9 0x44063801f1712 0x7e467871c8023)))) (q (q (q (w 0xa040c24087827e 0xd5c5948556811b 0x91417380868123 0x2e3438e40eb8336) (w 0x49c3ab863b027e 0x4b2080c19b01d6 0x1d0a090c5b10eea 0x15742b8812d93ba)) (q (w 0xf4c36a88c50d66 0x90c0f6819b031a 0x8ca0a1c1010392 0x9840a181a10502) (w 0x4060f681010392 0x50e0f182790499 0x2554189814b0289 0x125c136829c828b))) (q (q (w 0x7840e081451596 0xd2405a818502d6 0x87c0a2c2670622 0x4404482630286) (w 0xbac081414b8202 0x784104819d052a 0x50c06e825d030a 0x52e08080890296)) (q (w 0x52c080821f0171 0xdac05d86e482d7 0x24542a48147167a 0x225c19b84a10026) (w 0x3241e983ef086e 0x15439480ed02ee 0x70439e800d044e 0x80c24e8263033a))))) (q (q (q (q (w 0x9740c281e10412 0x52c0b5814301ba 0x2ee00880890202 0x9a413181450529) (w 0x49c115849d0102 0x66c1368b890a9e 0x632044c0110112 0x1b5435985711766)) (q (w 0x8ac01240c98952 0x2e242a78735024e 0x864381808906a2 0x9600880bb02d2) (w 0x9601280d30021 0xbfc0f084b5057d 0x2260cd821f0336 0x21c41a581a70591))) (q (q (w 0x8a4173801e8177 0x7b405d81c30012 0x278200fc089018e 0x1cf412682430fce) (w 0x34c36a86b3003e 0xa143e7401f8112 0x7c05dc0d304ae 0x32200fc0890966)) (q (w 0x2e242a787350456 0x2ec00f873d0e6e 0x22425980d3018e 0xa6a008c0250022) (w 0x7241a581a7090e 0x9400881290412 0x2fc13a88208023 0x21c00b85090afa)))) (q (q (q (w 0x1c7439a873d0e06 0x16c43ba8643027e 0x72c0cd803a802f 0x963f48162803f) (w 0x3c438e806f0612 0x7a417380870636 0x7c126824301de 0x16c432187750c5a)) (q (w 0x82a044c0110e06 0x8ec00b40bb9056 0x190c35e831f0072 0x2d7c2d887570e3a) (w 0x1cac39c8737027e 0x1bc0c38212802f 0x1dd43b481630982 0x2ec25385b10dae))) (q (q (w 0x1d4c39a810b002e 0x1ec00a40178e72 0x1cac00b821902ae 0x42c39c873d0e6a) (w 0x82a00ac0110112 0x1c7200bc0bb03f6 0x16c40e88643061e 0x12c4674015802a)) (q (w 0x1dd405f85090076 0x4fc2d8871d0c86 0x443958739002a 0x13140c381e0802b) (w 0xa6425386d70ed2 0x86439a819b0682 0xf1c0fa4039802a 0x2284351868306ba)))))) (q (q (q (q (q (w 0x1cdc5af83410d0a 0x5410c80d90072 0x1c0c39c87350e56 0x12d400b40158022) (w 0x16c4321830e802f 0xa5201cc26d0e3a 0x2c424e808105ea 0x5c13680390a9e)) (q (w 0x4ba00bc0110336 0x53406c82f7012a 0x142410381db1296 0x18b441885c100ae) (w 0x1b5c38e857d0eea 0x1cf40438b5f0b62 0x1cd43958737027e 0x34c00b80110e06))) (q (q (w 0x55439e4039802a 0x19f4552815b004e 0x36435186610ce2 0x1cd4395837d0eca) (w 0x864381873706a2 0x5400b803902d2 0x20b407840158022 0x5e00884b50416)) (q (w 0x9fc3c888c30579 0x113c00680b305ca 0xb8c09e8c2b0b96 0x66c00b82ff0206) (w 0x5e00a80c70022 0x9e03b88b701c9 0x16403c83451081 0x1ec10c857d0a12)))) (q (q (q (w 0x1cdc39e87e716be 0x1dd441887350e56 0x4400b85b10dae 0x3443081488073) (w 0xb843b8821501ae 0x12cc01c8257015e 0x5e00a8011002e 0x16201cc0d30531)) (q (w 0x12e1be84a90ee6 0xd041ed837d0d05 0x86439b87350e56 0x20c4284804a80af) (w 0x15f436b85e30cc2 0x1cac39b8b5f0eca 0x12d401c80570e6a 0x132201cc0170022))) (q (q (w 0x17c418e8a1700de 0x42c17388af0c7a 0x9a4171813d0de6 0x34c39c82570336) (w 0xbfc18b85e68097 0xf4c031800d058e 0xb140c280d7042a 0x12cc39b82d7015e)) (q (w 0x44395871d0096 0x1ce412b82ab018e 0x5400b803901a6 0x84417a80f48023) (w 0x95c0088b890a9e 0x31c00b82ab0072 0x2341a54011802a 0xb6c0c2401580c6))))) (q (q (q (q (w 0xf6c06c896c802f 0xe6394872b0e06 0x4fa025c3f70319 0x23e438140578336) (w 0x1e602b805c80b3 0x7fc1a4805f0309 0x17403c807b8022 0x21e0ff818480f3)) (q (w 0xc6a044c4dd0e39 0x70a046c71d0262 0x7b4008834b047e 0x23204ac19b096e) (w 0x1c0c25b8a7b030e 0xfcc394819b05ce 0x440c680950012 0x2360cd805703da))) (q (q (w 0xb9c046815d10d5 0x12dc10d8185048a 0x18c00880790336 0x1c8419d871a811b) (w 0x2be124834a812b 0x12dc10d81850186 0x234031801100f2 0xcec395408d8336)) (q (w 0xd2c06681848177 0xd442a782490436 0x18c25b808d02d2 0x23603c80110336) (w 0x153c38180890e51 0xa9c10784cb01ca 0x2b4173818504fa 0xc4403d806f016a)))) (q (q (q (w 0x3c413482670692 0x234008807903fe 0x614132886a8113 0x7fc0f4834905ce) (w 0x224008808d0172 0x236037849c8113 0x8cc160802903f1 0x7b400882610342)) (q (w 0x1cac1be87ac8053 0x543e7804b094e 0x3ac2a7873702ba 0x66c0f68029048a) (w 0x1e404480130396 0x6ac05881a08053 0x224014824d03c2 0x48439440298022))) (q (q (w 0x44094834b047e 0x66c01484b70216 0x15c2a74079803e 0xa403c801f024e) (w 0x4409480ae80af 0x47c44c40798052 0x42c008823f0696 0x1e40cd84b70052)) (q (w 0x1ca414380a68113 0xa408580790112 0x47c05740898336 0x2240b483510a9e) (w 0x66c014801100ae 0xa44124822e80af 0x226400880570052 0x66c014810b00f2))))))) (q (q (q (q (q (q (w 0x1e609f854e80af 0x22609581290019 0x17e02f81110309 0x2ae05580b301c9) (w 0x440ff805f00b9 0xb0a02fc27100ae 0x2340b140af8356 0x178c02b80290216)) (q (w 0x17c09f408d8eca 0x210c04486f080bf 0x86408582f50de6 0x17c05787650cfa) (w 0x23402b80290022 0x2c6136835080bf 0x2c42a7811f0411 0xa4046816900be))) (q (q (w 0xb4c104405f80ae 0x2410440b18022 0x23417a8078816b 0x15c02f80b1016a) (w 0x6a427c40298052 0x12dc0cd81e080af 0x4401480570352 0xccc430884880af)) (q (w 0x3a41918217001a 0xc2c16e818517ee 0x95c12c8063059a 0x2fda02fc1ed0352) (w 0x17c14b800d0646 0x15c02fc2a103da 0x15e00880290352 0xcf4016825914f5)))) (q (q (q (w 0x22ec26780df05be 0x66c03181ed096e 0x4401480570352 0x4401481a903c2) (w 0x4401481a900be 0x8dc16e81848053 0x18c0088029096e 0xa0c1a5402d8336)) (q (w 0xb40cd84b70252 0x1bf2016c01f0022 0x1d9446785e3019e 0xb9c50e8729031a) (w 0x7ec0f480ad0aa2 0x1ec1a48311049a 0x33a02bc02d0022 0x43c236405f96d2))) (q (q (w 0x17e02f870107b6 0x29a03dc30703d1 0x7fc03d4037806e 0x1ca203dc02d0022) (w 0x61c43f80e500be 0x1bcc03787fb03c2 0x7ec12185511446 0xb414c826901e2)) (q (w 0x9202fc07b00ae 0x178c0c281ef00de 0x1fa402140258eca 0x17c03d80438ff6) (w 0x90c01b405780ae 0xb41a48056806f 0x21fc055802680af 0x3140b1806f0426))))) (q (q (q (q (w 0x42c3b286c10bc6 0x1f541658726804f 0x42c13986c1004e 0x9e0e887fb0532) (w 0xbd4013810b1131 0x9e01480570112 0x7442a7827d010d 0xc1c01b81f280af)) (q (w 0x8642d8862d030e 0x7fc05c8a7b00f2 0x9c0058057096e 0x44014802d015e) (w 0x74417a854e806f 0xa401680af004e 0xde01b80278022 0xdc01680270691))) (q (q (w 0xd2c025801e804f 0x440f6802701fa 0xb603181850502 0x1274126807f0341) (w 0x2bc013802d006f 0x712016c011005a 0xa40e4834b0166 0x18c0c28281004e)) (q (w 0x994117404b805a 0x1440cf810880af 0xc4c0f181a1030a 0x9410140518022) (w 0xbd4028817f043e 0x12c016802903a2 0x4402580af004e 0x141c2538236804b)))) (q (q (q (w 0xdc02b81cb030a 0x54084402d8022 0x4400481ab0102 0x2417a802c8013) (w 0x1ce428f86d71062 0xa401280790e6e 0x26008802701fa 0xba400683f7003d)) (q (w 0xa4004834903da 0x560088249004e 0x54124844f0609 0x4401380290012) (w 0x782004c02901a6 0x440d48029007e 0x296c39940098012 0x1c0c03e87bc8023))) (q (q (w 0x560e580090e6a 0x7e38181eb0dc9 0x9600a84b505a9 0x4409c826b0e5d) (w 0x73412182b50e92 0xc44126818505ce 0x178c18482db0602 0x9436a86b30eca)) (q (w 0x1462008c0150012 0x20fc39c402585a2 0x1d5c3648737035e 0xc0418881f105ce) (w 0x5400880250612 0x13439140118012 0x9612a8b66802b 0xbc4013c239037d)))))) (q (q (q (q (q (w 0x242dc86d70f66 0x58a014c1cb0022 0x1c7c37e802d80b6 0x13fc02685e900fa) (w 0xde0048b810bc6 0x1f4016c02d0d5d 0x1bf41e78720807f 0x1da401b871f0e4a)) (q (w 0x2402680090dae 0x2400880150022 0x64438c87e4802b 0x1b5c3b4871f0e4a) (w 0xde36a85df004a 0x189c173824303e5 0x1c0c10c80d9128e 0x1c0c01280370472))) (q (q (w 0x177c00a800b0432 0x4400480290daa 0x960e581e8802b 0x178c27f803f0e3d) (w 0x1ecc01340299702 0x1b3c17380250dae 0x239c37e40258052 0x492012c025004f)) (q (w 0x176c0b882470cda 0x2f406a80d91046 0x114426d81d70082 0x1c84485884f0322) (w 0x239c36b87690e3e 0x9cc358869d004e 0x91c1464025804a 0xde27f803e8053)))) (q (q (q (w 0xdc04b80a90e89 0x2e0436b85e30f66 0x1c243a082550e46 0x162c0088009004a) (w 0x72c1264015802a 0x1c7c0c88b66804b 0x2201bc6d50bbe 0x90c012403f94a6)) (q (w 0xdc01f8293043a 0x1ecc381821901b2 0x2436a85df0dae 0xfc5b340258e72) (w 0x1b542ef87030432 0x440128014806f 0x5615d86e68023 0xb2012c0130021))) (q (q (w 0x1f4016c7650bc6 0x10627f8009007f 0x163c025c36100cd 0x15c418d81b7110a) (w 0x1043a1871f030a 0x14ec3ab863b0d7a 0x9425a80110632 0x163c0258590809b)) (q (w 0x12e31d86bd0636 0x28fc25e804716c5 0x88c02281de808f 0x18741288559008e) (w 0x26c11889ed0c12 0x13fc35781631106 0x19842f185b10dfa 0x1acc36b87b30eca))))) (q (q (q (q (w 0x18ec576807d0daa 0x1bf43858b290eae 0x24012804d0e0a 0x176426f817c804b) (w 0x3540eb81cf0952 0x1abc3de802d017a 0xa435986d70ed2 0x1f436a85df0322)) (q (w 0x176c5ea40478012 0x2f406a81bd03ae 0x1acc35787bf0f7a 0x1da40c884c10daa) (w 0x1d1c03e804d8dae 0x2429d8047025a 0x19a44f783e2808f 0xd8427286930d2e))) (q (q (w 0x22142c788c507fe 0x1d5c35e81890516 0x163a028c0d50ae2 0x8841118823037a) (w 0x354014c0510052 0x1abc4de8163017a 0x1d5c35e87650bc6 0x1acc2ef86d70f66)) (q (w 0x1f42b8873f0daa 0x14ec00480470e86 0x16ac1d088a2808f 0x294002826f1682) (w 0x64c00d876a800b 0x1abc0b18035000a 0x156436487650bc6 0x1da403a86d50d66)))) (q (q (q (w 0x163ab86bd0dae 0x1c2c594870700fa 0x11c382809106ae 0x2401286d50d66) (w 0x32c00a40258022 0x61403e80158d5e 0x9418c80090082 0x132020c4b50022)) (q (w 0x14ec03e802d0952 0x1cb2023c0090b16 0x1944f78153130a 0xbdc17d89f302e6) (w 0x242c467892305ce 0x10342d284d50572 0x1b9c091845d01fe 0x31406a80cb0e52))) (q (q (w 0x1abc4de8163030a 0x1d942f185c5002a 0x11c00486d70ed2 0x94020800900fa) (w 0x176c1b640118022 0x88400d835b037a 0x1c0a00ac76b064a 0x1cd2008c0370022)) (q (w 0x1c0c27f8009007e 0xde42b86d6804b 0x1060228a5d03bd 0x892008c2dd0021) (w 0x11e00480110216 0x22025c5710095 0x1c22026c10b044a 0xfb43944027804e)))))))) (q (q (q (q (q (q (w 0x16e0e8871c80af 0x15da02fc0f70011 0x27bc34489f30956 0x16e02f805a80c7) (w 0xfcc16c81950019 0x1c74083815f01fe 0x1dd406281630216 0x16c02b85b10d5e)) (q (w 0x14843954065808e 0x19841e08b630792 0x3fc19c83d30eca 0x344062810700ee) (w 0x1ca439c86af01aa 0x12e403286af01b2 0x196023805b0012 0x8e411a804b0e95))) (q (q (w 0x194037c7571246 0x11c25c800900b6 0x31438680e680b7 0x102032c0570d5e) (w 0x185c11082230402 0x26c06c80d500a2 0x1c9411285e90b62 0x13fc25c80090026)) (q (w 0x11c02d80650a76 0x88c145855c8083 0x45c25381cb07a6 0x16c430b895f1782) (w 0x1baa028c6d50d66 0x5640b28447110a 0x146062800900a2 0x8d402580630e65)))) (q (q (q (w 0x58c491810b00a2 0x32c06a85e30d66 0x1abc3b287570daa 0x14ec27f84b90012) (w 0x11c020806500ae 0x106004807d00b6 0xe041be88950239 0x117403b833916c6)) (q (w 0x248c11c87450dd2 0x35406580d1018a 0x14431a871c80a3 0x1ca40b186430cc2) (w 0x32c3b285e3137a 0x2402085b10d5e 0x7a2028c00900fa 0x1bcc0b981530496))) (q (q (w 0x251417384890276 0x1c8439186e10be6 0x1cf202bc10b0e4a 0xf4c111828b0b9e) (w 0x59416c81170396 0x1acc2d88617039a 0x1b9406280090daa 0x122c029405b8196)) (q (w 0x1cac4a281d7077e 0x1cdc39e803b16be 0x1d5c364866100b6 0x42c35780d501a2) (w 0x243b285e302c6 0x1d2c2c3802880a7 0x18b402b80530e8a 0x1bc3ab86c90d7a))))) (q (q (q (q (w 0x3442d886170972 0x1ca435780d50196 0x1d942f18163137a 0x11c028807d0012) (w 0xa2028c0090082 0x18b439287210ae2 0x16c430b87570d7a 0xba014c0d501a2)) (q (w 0xb9c37c8173130a 0x16c432188cf112a 0x14e4118222805f 0x27bc399802f02c9) (w 0x1bac46782f713e6 0x42c06a80cb018a 0x248c3b285e302c6 0x8d402580090d5e))) (q (q (w 0x243ab84b91246 0x315407081f6805f 0x1af425c802f0052 0x58c116853b0eae) (w 0x1ca427586af0012 0x12dc3b285e3137a 0x24023805100fa 0x1c72014c7030082)) (q (w 0xa4063800911ce 0x59c0c2402f8e72 0xa6c12682dd0346 0xf6576803c8083) (w 0xba002c0050f69 0x664029404781a6 0x12e11a89ed0c0a 0x15c44f68bdd0ab1)))) (q (q (q (w 0x104121873d15da 0x190c35980c50216 0x1b5442a82251246 0x168427f84b90b62) (w 0x176430280848083 0x14611a89f313da 0x1562020c0410011 0x9445b182230a06)) (q (w 0x12c30e801b0032 0x15c439b801b93da 0x12e4144873d15da 0x1acc32187650cc2) (w 0x2154112809b0daa 0x248c03e85b10c2e 0x11c2d080090082 0x77c11140418052))) (q (q (w 0x182400080190097 0x8c404d89ed00a2 0x1d94330801a8003 0x16c430b86d50d66) (w 0x2842e7401980fa 0x1b0435780710146 0x231200dc6d50d66 0xa2028c09d013e)) (q (w 0x2bb400040538b42 0x185c32187431106 0x26c1a0814e8003 0x10042ff80f280b7) (w 0x9442e783e3065a 0x27cc4f6866b0c3a 0x2bb44418231046a 0xa2402d80638c86)))))) (q (q (q (q (w 0x1b5435987650cc2 0x89404d85b100fa 0x1824025405b90aa 0x220c11889ed147e) (w 0x16c284804b8c2e 0x26c000873d15da 0xa2403e8855044a 0x190c3b285e30a76)) (q (w 0x627f80090b62 0x156420f84bb0b19 0x18c11182510b9e 0x27b408c80450c3a) (w 0x178c0b188830096 0x1d5c35e86170eca 0x190c57686d50d66 0x6e00d80510b62))) (q (q (w 0x8c400a879d147d 0x1d0c0968883006a 0x16c430b807d0e8e 0x5642a82250136) (w 0x16c439f80191105 0x6642a82250136 0x15c400d84a90009 0x542b88aed0032)) (q (w 0x42d8864300fa 0x24023804100a6 0xbc29d80290512 0xf7c49f898a8003) (w 0x61c0c7811d049e 0x1fd401b8221008a 0x19c42f180d900fa 0x1acc2d886170eca)))) (w 0x5b423282190daa 0x74439c871d0472 0x2c0090002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,942112),(1,1080993118688469106),(2,9187559539626216415287),(4,46),(5,1761313),(7,34456784183470334702567456),(8,126456052269171),(9,1974465),(11,869293695538888858),(14,5838921766),(15,100065759060000),(16,1058472920454709362),(17,100058712514586),(18,129208052793376),(19,8855301946568222302240),(21,1058472920454586482),(22,3911173644627768246286),(24,117651435544608),(26,58830448975883),(27,26391433527310),(28,981902378725695558),(29,131957100593194),(30,6490670682163502291354264377974790),(31,477438189041475616),(33,15705260188),(36,9187564045425673191538),(38,1269792),(43,63143360431647157678693635489077092376),(44,170436516831282),(46,16644964544),(47,16106659872),(48,596758131408097923638817374322),(51,33853797224871844670578728),(52,8744743097464490475634),(53,8080637785666051260531),(54,6346400623067902591112),(57,71032915316054891789631602),(65,995408228329308296),(71,120409476645021),(74,8634058116775671423040),(76,614090803705735640322612805679),(91,15532703508846179180599),(93,119854485823575),(96,12081004711),(99,1581239),(105,2040049),(109,136352395272344),(110,12148170866),(114,118211594469526),(124,1035946122064060530),(127,118761685926038),(129,256),(130,1035927976699158551),(134,986372988440338455),(137,8855495625552529277082),(141,1017933926604423282),(142,3320540048901900681222),(147,14698127515),(149,14698111115),(151,4206339583999457099802),(153,118761685926023),(155,14020070494798304485403),(158,100616723734642),(160,940871004106088858559850184732),(168,1058466873409683661),(176,157239759552534),(179,15772000427),(183,468430991934283823),(186,1396200552719163447),(187,120410617757835),(189,1504261105521393678),(198,1053962723422060682),(202,15771984011),(203,129207314825355),(208,98415552807026),(214,120410080772243),(216,100948663637102303664816142),(217,72544220132991775053922418),(218,74962034910267431640809586),(220,118210990121095),(221,70730241085224981237751855),(225,70730241085215083955568755),(227,71032952232041246001872943),(228,12013887643),(230,128657558495279),(232,2040001),(236,544998782669348889),(238,12953559197),(241,12617924778),(242,1053936882281431087),(243,11611234443),(249,103366039781530),(251,8560329705972183662639),(254,8523413684433464639535),(258,4206132396423546994706),(268,704545),(274,3154378778),(286,1053940179675463727),(288,7084031659498214383642),(290,12617924762),(297,100616924930162),(301,12953559213),(303,12282388627),(306,12684992669),(313,3408064),(317,66497856874319423049252979),(337,100615649935474),(338,1630361895557537869),(343,1053945678844493871),(358,100616455241842),(359,129205234016395),(362,1080993118353178778),(363,136904365744242),(365,106114483306650),(367,100617327837352),(373,1157554312287314059),(374,1058449278807416946),(375,124259511984242),(377,132506923147421),(380,140750441783456),(382,129207784521867),(385,986388935117963421),(387,12684951709),(390,968391028141899890),(392,819748601005752435),(396,132506923581613),(400,1040455772965273766),(403,124259243548786),(404,16174817437),(405,106115020046450),(407,106115020177522),(413,63229099991127),(415,120409476710557),(419,136354609651826),(422,1342132619454013450),(468,986406525491798130),(486,127004733890631),(504,120410953375858),(508,614089292400828640248531665010),(538,96722773211589328304087072),(591,986407080079573106),(600,129208120270962),(646,124258908258418),(653,12012937238),(671,1657386792527921200),(679,12886179873),(687,58829979705429),(690,124808731189362),(693,134154512908402),(704,12766687287315840819219),(705,9150643533480057020530),(716,17248952384),(720,1499200),(728,432),(736,66524815949856),(748,222652312666118),(751,3449143),(753,3514655),(756,105556270645270),(759,3383583),(769,1017933926738837618),(773,74962256289190369471160367),(779,3547439),(787,3691397142),(790,3547447),(805,1117021915707752562),(815,3481935),(816,3514703),(823,3449175),(824,3514711),(830,3514715),(840,63779258458189),(846,3416427),(874,420),(875,424),(879,117659959230487),(895,986406526230118514),(920,9187564043225643262066),(934,14832836817),(937,136354877808745),(939,413),(943,119311441690777),(945,416),(946,428),(976,12953419929),(985,3481903),(999,1117016964482875506),(1001,8671014676764995158130),(1002,3416411),(1018,157233317101590),(1027,94018982731912),(1033,986406527370879090),(1053,1396172513025081391),(1066,3154378774),(1070,140750441848992),(1086,77380439992346897661976690),(1101,1058473471284396146),(1103,136905372786896),(1106,1745010702),(1118,206716307136616),(1127,4362567712),(1163,3210111812980367835146),(1165,517963990832963606),(1166,287),(1167,3154329622),(1169,4362469408),(1179,27506272508045244336586758),(1187,4362567728),(1202,127008761258150),(1206,47834259308566),(1218,121510733349021),(1271,222657211752454),(1291,1288079523354746894),(1293,157240564908046),(1316,127008760782983),(1321,126456051392551),(1381,16174973137),(1382,170436315504695),(1388,1117024664621293736),(1418,12618554848791562485782),(1455,14630608971),(1457,183623408468015),(1459,170430141227046),(1471,118207768879242),(1472,3506368),(1476,12886147105),(1526,100615582834826),(1540,157233317150742),(1542,1040455772226789511),(1543,100616858042521),(1552,10470228001),(1553,2351296),(1555,761196308224655500),(1568,864738960902316064),(1574,8855495625552462184620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570460 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x184c26a834d0a7d 0x63c19c85d909a2 0x88408c896d030e 0x1fd41ed8581006e) (w 0x178c06c872b00fa 0x185c3b2867d0ce2 0x8643ab86a90b62 0x1ce438e8239000a)) (q (w 0x24000870303a2 0x6b4035400589fe 0x26140c389650a1e 0x774121827b0526) (w 0x5a4093833f011e 0x1fd200ac7030016 0x66379873d026e 0x1c0c06c871d002a))) (q (q (w 0x18b43b285e3000a 0x8643ab86c90b62 0x245a00ac0090002 0x160408c84490d22) (w 0x1cac58a8571123e 0x36401c87390e7a 0x19f433885e30e06 0x6e00582190eca)) (q (w 0x140048001002a 0x8e40ba8946802b 0x16c431687030e72 0x2437981270432) (w 0x6c000801502da 0x160048001000a 0x560b482f90309 0xa615885c7056e)))) (q (q (q (w 0x15a017c0010e3a 0x36439287f503b2 0x1b243b285e30e06 0x2400082190eae) (w 0x70c0f381ba8073 0x640e68127011e 0x364005802f0072 0x1b243b285e30e06)) (q (w 0x410c80050eae 0x25410c40198012 0x6400080050052 0x2400080190036) (w 0x72c0e683108033 0x153c03e8127006e 0x6418a87390472 0x660048001000a))) (q (q (w 0x410c80bb0e6d 0x52002c0050032 0x5a461082b510ba 0x438e83290b92) (w 0x19c0a04015800a 0x2d9c224844b0312 0x34c39e80b7117a 0x1c0c0b6853b0972)) (q (w 0x18b435e86c90432 0x11942d887570daa 0x240028001002a 0x6c41ce846a802b) (w 0x661a18917126e 0x34c00c84490e79 0x19f408a811912da 0x22941ed891b0cc2))))) (q (q (q (q (w 0x1f400a872b0eca 0x1c0c06c8009000a 0x2002c0010432 0x4408580090046) (w 0xab402e4005800a 0x400280c71712 0x59c0f381c28023 0xc0c122825f05be)) (q (w 0x2e2409382a9060e 0x56063800b0a9e 0xcec39b82f3181d 0x1cac2a78b890552) (w 0x4406380150432 0x7ca000c0050002 0xa8a002c16704ca 0x30240b180c50216))) (q (q (w 0x2403e80010012 0x5642a80088023 0x3a00cc05f0e39 0x42007c9230462) (w 0x2474008401b9846 0x7e00f80088047 0x12b4152402f9712 0xba01bc689122e)) (q (w 0x612011cb890046 0x59c0068337181a 0xb5c177811b070e 0x12c4001811305aa) (w 0x13c43e9402f8002 0x59c62681850662 0xc03984b105ae 0x31c00f40398962)))) (q (q (q (w 0x79c16d401f8046 0xe1c0d283208083 0x3740d981850236 0x12c4011833f024e) (w 0xcd41fc40458002 0xd1c0068045189a 0x7c00580010962 0x182c01181dd059e)) (q (w 0xca406382190012 0x7c610802901b6 0x146c15740458046 0x1b7c3818009008a) (w 0x36c0ee80c70016 0x8c00f8c210052 0xac0cb81a0803f 0x425883f10c06))) (q (q (w 0x127c0cb8b7e8047 0x400f845d07e2 0x7c5bf849e8053 0x11600083f1032e) (w 0x11e39480d90029 0x172c0148009004e 0x8c02340278206 0x13ec2a440238e06)) (q (w 0x15ac3a685890302 0x1843af81c902a2 0x6e437f830d00d2 0x3e400680e30266) (w 0x171400f800107e2 0x1c0a014c10305d6 0x9c0118029008e 0x172c156801e8047)))))) (q (q (q (q (q (w 0xb9c4678598804f 0xaa414f818505da 0x40818023004e 0x40244023803e) (w 0x1bf401f871e804f 0xfe01f872c8053 0x61402680050de9 0x178c27f802d142e)) (q (w 0xfc03e80091702 0x5406280ff10fa 0x7c22e82bb0566 0x6401385c50002) (w 0x11c00484ff0046 0x197c5b140058e06 0x226c0c382930c52 0xde40c2824309da))) (q (q (w 0x10e417e85830a1a 0x3140fe800d0672 0x24010802b064e 0xc400084b10632) (w 0x1c0c00280190012 0x644102828c8043 0x34411882350e6a 0x542e088cf0bbe)) (q (w 0x4004873d0daa 0x13fc00480290e06 0x1682002c0050042 0x94c0b3852f086a) (w 0x18ec154829f030a 0x400f80110bde 0xba002c0050032 0x401c4011824e)))) (q (q (q (w 0x142a7800b0022 0x4325400b81a6 0x86406c800b0a36 0x72005c0050e06) (w 0x1c0c004800b14a6 0x7a005c0050432 0xa7c060401197da 0x6540b38011059a)) (q (w 0x2c00f8001027a 0x227a002c0050a9e 0x7c22e87311596 0x2400c80310002) (w 0x1c74529800e8017 0x1c0c00580090002 0x1f450d810c8017 0x2e042f180010bd2))) (q (q (w 0x4ba007c7030012 0x170439b872b007a 0x1c7442a80d50e7a 0x2c00487570c76) (w 0x106c002800f0002 0x2c62087288017 0x2e00d87030012 0xe0401a83cd16c5)) (q (w 0x197c3fa80a1023a 0x61c0c78a530dae 0x1cdc232805916ce 0x177c06c854f026a) (w 0x245c085e30daa 0x2c10c8703000a 0x4644f78036801f 0x157c2c0817b16c6))))) (q (q (q (q (w 0x403e8b5f0482 0x1a743ea87370432 0x197c36a866f04e6 0x245c085e30dae) (w 0x644005872b000a 0x177c0078b67031e 0x86438180090daa 0x201c00840058016)) (q (w 0x88c0c382cd01f6 0x72c00f80010012 0x4f403e86d70f66 0x2c0b4854f000a) (w 0x392002c0010012 0x24a005c0e3069e 0xad40e3800f95b2 0x4c04c801f02f2))) (q (q (w 0x1406380090002 0xbbc008c00d1492 0x4c258800303a2 0x61200ac001000a) (w 0xb6c02a804f184e 0x4ac40981770656 0x41f8800b001a 0x140bc8009039a)) (q (w 0xae4002400b803e 0x1043d04019803e 0x7c002800d0256 0x834524808a8037) (w 0x8f40c682db0aca 0x1c0bc80090002 0x76002801f0066 0x794524808f00d9)))) (q (q (q (w 0x8f40c6801d0aca 0x140bc80010012 0x7600f8033000e 0x141c0e58acd03c5) (w 0x1ce428f8703094e 0x1d8c34e86d50bbe 0x31c00987290e6e 0x1412d80150016)) (q (w 0x292400781f68043 0xcc0bc817f0042 0x4c06380190036 0x140048015039a) (w 0x3640b0400f803e 0x1d942f1800f00da 0x7408581270e06 0x1ca400d80070066))) (q (q (w 0x31c00f81790016 0x140048015039a 0x1d7c0418150800f 0x3402283a90066) (w 0x41f880f9032e 0x7c0028179000e 0x7c3d080048017 0x3e41d8104801b)) (q (w 0x90c2d886270c5a 0x2412d816703c6 0x1e8400280c70e06 0x2c3948007003e) (w 0x2b34122400b800a 0x90c007828e802b 0x400481830f9e 0x18b40068005018e))))))) (q (q (q (w 0x6d439487030b62 0x400384b30032 0x1e00280c70016 0xc0e883470021) (w 0x1400080130962 0x1406380250007 0x1cd43a9816e8017 0x1c0c10c80090e72)) (q (w 0x640058005018e 0xe00280130006 0x5a005c0070086 0x8940e5810b065e) (w 0x400482b50076 0x140038003003e 0xe00980048003 0x36400a810b0fe9))) (q (w 0x1d942f187030432 0xc00085b10c5a 0x2c0ee8009018e 0xa) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h88 h92 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570460 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1077 18),(R u34 Z2122 34),Z3491⟩,⟨(R u72 Z332 72),(R u92 (R u82 Z1328 82) 92),(R Z2325 u125 125),Z3756⟩,⟨Z606,Z1527,Z2710,Z4040⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),Z2995,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1154 u31 31) u55 55),Z2179,Z3560⟩,⟨(R u1 Z423 1),(R u92 Z1424 92),(R (R Z2381 u112 112) u126 126),Z3806⟩,⟨Z651,(R u92 Z1644 92),Z2756,Z4074⟩,⟨Z951,(R u34 Z1922 34),(R u92 Z3115 92),Z951⟩⟩,⟨⟨(R u1 Z206 1),(R Z1208 u8 8),(R Z2220 u123 123),Z3618⟩,⟨(R Z509 u66 66),(R u92 Z1444 92),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z703,(R u39 Z1763 39),(R Z2883 u55 55),Z4154⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 Z3271 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u72 Z276 72),Z1274,(R Z2271 u112 112),Z3686⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2664,Z3925⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1813 34),Z2947,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1051,Z2083,Z3335,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1094 18),(R u98 Z2145 98),Z3498⟩,⟨(R u72 Z397 72),Z1341,Z2329,Z3773⟩,⟨Z613,Z1534,(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨Z922,Z1887,(R (R Z3017 u114 114) u126 126),Z922⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3577⟩,⟨(R u65 Z440 65),(R u92 Z1428 92),Z2499,Z3826⟩,⟨Z663,(R (R Z1656 u88 88) u95 95),(R u62 Z2768 62),(R (R Z4115 u48 48) u112 112)⟩,⟨Z961,(R u98 Z1938 98),(R u62 (R Z3198 u61 61) 62),Z961⟩⟩,⟨⟨(R u1 Z213 1),Z1242,Z2226,Z3635⟩,⟨(R u15 Z517 15),Z1453,Z2630,Z3873⟩,⟨Z716,Z1780,(R (R Z2908 u88 88) u119 119),Z4162⟩,⟨(R u82 Z1012 82),(R u39 Z2017 39),(R u127 Z3299 127),(R u82 Z1012 82)⟩⟩,⟨⟨(R u72 Z289 72),(R Z1285 u81 81),Z2283,Z3697⟩,⟨Z558,Z1501,Z2678,Z3936⟩,⟨Z777,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z777⟩,⟨Z1058,Z2091,Z3424,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1119 82),(R u98 Z2154 98),Z3521⟩,⟨(R (R u72 Z403 72) u88 88),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u62 Z2348 62),Z3792⟩,⟨Z628,(R Z1551 u126 126),(R (R Z2747 u119 119) u125 125),(R (R Z4056 u48 48) u112 112)⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),(R (R Z3094 u28 28) u59 59),Z935⟩⟩,⟨⟨Z139,Z1184,Z2201,Z3591⟩,⟨(R u65 Z449 65),(R u92 Z1433 92),Z2525,Z3835⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z2789,Z4129⟩,⟨(R Z965 u81 81),(R u98 Z1948 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z965 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1256 u17 17),Z2243,Z3651⟩,⟨(R u15 Z524 15),(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z720,(R (R Z1794 u97 97) u103 103),Z2912,Z720⟩,⟨Z1032,(R (R Z2058 u103 103) u112 112),Z3319,Z1032⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨Z572,(R u62 Z1507 62),Z2682,Z3951⟩,⟨(R (R Z803 u8 8) u48 48),(R u98 Z1839 98),(R u62 Z2966 62),(R (R Z803 u8 8) u48 48)⟩,⟨Z1065,Z2102,Z3462,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,(R u98 Z2163 98),Z3545⟩,⟨(R u1 Z411 1),Z1381,Z2364,Z3800⟩,⟨(R u15 Z633 15),(R (R Z1628 u28 28) u31 31),(R Z2751 u125 125),Z4068⟩,⟨(R Z941 u17 17),(R u34 Z1906 34),Z3111,(R Z941 u17 17)⟩⟩,⟨⟨(R u72 Z186 72),Z1191,Z2211,Z3613⟩,⟨Z486,(R u92 Z1439 92),Z2594,Z3849⟩,⟨Z675,Z1746,(R (R Z2805 u114 114) u126 126),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u18 Z971 18),(R u39 Z1962 39),(R u63 (R u62 Z3265 62) 63),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1265,Z2257,Z3680⟩,⟨(R u15 Z531 15),Z1481,Z2653,Z3885⟩,⟨(R u15 Z725 15),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),(R u15 Z725 15)⟩,⟨Z1043,Z2070,Z3325,Z1043⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u82 Z1319 82),Z2315,Z3735⟩,⟨(R u92 Z594 92),(R u62 Z1515 62),(R Z2696 u114 114),Z3959⟩,⟨(R u72 Z820 72),Z1852,(R u62 Z2977 62),(R u72 Z820 72)⟩,⟨(R Z1072 u81 81),(R Z2112 u97 97),Z3467,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1081 18),(R u34 Z2125 34),Z3493⟩,⟨(R (R Z352 u79 79) u103 103),(R u92 (R u82 Z1329 82) 92),(R Z2326 u125 125),Z3763⟩,⟨(R u92 Z607 92),Z1528,Z2719,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u82 Z910 82),Z1872,Z3001,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u55 55),Z2185,Z3572⟩,⟨(R u1 Z424 1),(R u92 Z1425 92),(R u127 Z2420 127),Z3809⟩,⟨Z652,(R u92 Z1645 92),(R u62 Z2761 62),Z4075⟩,⟨Z952,(R u98 Z1932 98),(R u92 Z3117 92),Z952⟩⟩,⟨⟨(R u1 Z207 1),Z1235,(R Z2221 u123 123),Z3619⟩,⟨(R Z510 u66 66),(R u92 Z1446 92),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z705,(R u39 Z1764 39),Z2897,Z4156⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 Z3273 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z281,Z1277,(R Z2275 u112 112),Z3688⟩,⟨Z547,(R Z1498 u125 125),Z2665,Z3929⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1826 98),Z2948,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1052,(R Z2086 u33 33),Z3337,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1107 82),(R u98 Z2148 98),Z3500⟩,⟨(R (R u72 Z400 72) u88 88),Z1355,(R u62 Z2335 62),Z3774⟩,⟨Z618,Z1538,(R (R Z2726 u55 55) u61 61),Z4048⟩,⟨Z924,Z1888,Z3071,Z924⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨(R u65 Z443 65),(R u92 Z1429 92),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨Z664,(R u34 Z1719 34),(R Z2776 u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨Z962,(R u98 Z1942 98),(R u62 (R Z3199 u61 61) 62),Z962⟩⟩,⟨⟨(R u65 Z225 65),Z1247,Z2231,Z3639⟩,⟨(R u15 Z518 15),Z1455,Z2636,Z3874⟩,⟨Z717,Z1781,(R (R Z2909 u88 88) u119 119),Z4163⟩,⟨Z1023,(R (R Z2037 u8 8) u48 48),(R (R Z3316 u112 112) u126 126),Z1023⟩⟩,⟨⟨Z293,(R Z1286 u81 81),(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨(R Z559 u79 79),Z1502,Z2679,Z3938⟩,⟨(R u15 Z778 15),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),(R u15 Z778 15)⟩,⟨Z1059,Z2093,Z3437,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1120 82),(R u98 Z2157 98),Z3524⟩,⟨(R (R u72 Z404 72) u88 88),(R (R Z1367 u31 31) u59 59),(R u62 Z2349 62),Z3793⟩,⟨(R u15 Z630 15),(R Z1552 u126 126),(R (R Z2748 u119 119) u125 125),Z4059⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R (R Z3096 u28 28) u59 59),Z936⟩⟩,⟨⟨(R u72 Z172 72),Z1186,Z2205,Z3594⟩,⟨(R u65 Z450 65),(R u92 Z1436 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),Z2795,Z4131⟩,⟨(R Z966 u81 81),(R u98 Z1949 98),(R u127 Z3251 127),(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1259 u17 17),(R Z2249 u48 48),Z3665⟩,⟨(R u15 Z525 15),(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z721,(R (R Z1795 u97 97) u103 103),Z2922,Z721⟩,⟨Z1037,Z2064,Z3321,Z1037⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u18 Z1305 18),Z2304,Z3724⟩,⟨(R Z588 u28 28),(R u62 Z1509 62),Z2690,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u72 Z814 72),(R u98 Z1840 98),Z2969,(R u72 Z814 72)⟩,⟨Z1069,Z2103,Z3463,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1135,Z2170,Z3546⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3801⟩,⟨(R u15 Z634 15),(R (R Z1629 u28 28) u31 31),(R (R Z2752 u119 119) u125 125),Z4069⟩,⟨Z948,(R u34 Z1910 34),(R u92 Z3112 92),Z948⟩⟩,⟨⟨(R Z191 u66 66),Z1197,Z2214,Z3614⟩,⟨Z489,(R u92 Z1440 92),Z2598,Z3854⟩,⟨Z681,(R u39 Z1751 39),Z2859,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u18 Z982 18),(R u39 Z1971 39),(R u63 (R u62 Z3266 62) 63),(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2258,Z3682⟩,⟨Z536,Z1490,Z2654,Z3886⟩,⟨(R u15 Z726 15),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),(R u15 Z726 15)⟩,⟨(R Z1044 u17 17),Z2076,Z3327,(R Z1044 u17 17)⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1322 82),Z2317,Z3738⟩,⟨(R u92 Z599 92),(R u62 Z1516 62),(R Z2697 u114 114),(R (R Z4025 u48 48) u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1854 39),(R u62 Z2978 62),(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1074 u81 81),(R Z2114 u97 97),Z3472,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1083 18),(R u34 Z2128 34),Z3495⟩,⟨(R u72 Z381 72),(R u82 Z1332 82),(R Z2327 u125 125),Z3765⟩,⟨(R u92 Z610 92),Z1529,(R (R Z2721 u55 55) u61 61),Z4044⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1877 u33 33),Z3007,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1167,(R (R Z2191 u47 47) u59 59),Z3574⟩,⟨(R u1 Z426 1),(R u92 Z1426 92),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3813⟩,⟨Z653,Z1648,(R u62 Z2762 62),Z4077⟩,⟨Z953,(R u98 Z1936 98),(R Z3118 u123 123),Z953⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R Z2222 u123 123),Z3620⟩,⟨Z512,Z1447,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z707,(R u39 Z1765 39),(R Z2906 u119 119),Z4158⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2011,(R u127 Z3295 127),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u72 Z287 72),Z1280,Z2276,Z3691⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R Z2670 u50 50),(R (R Z3931 u48 48) u112 112)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1827 98),Z2958,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1053,(R Z2088 u33 33),Z3339,Z1053⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1108 82),(R u98 Z2151 98),Z3505⟩,⟨(R u72 Z401 72),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u62 Z2337 62),Z3787⟩,⟨(R u15 Z621 15),Z1540,Z2733,Z4050⟩,⟨Z926,Z1898,(R Z3092 u59 59),Z926⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2197,Z3579⟩,⟨(R u65 Z446 65),(R u92 Z1430 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨(R Z666 u79 79),(R u34 Z1723 34),Z2782,Z4127⟩,⟨Z963,(R u98 Z1943 98),(R u62 (R Z3200 u61 61) 62),Z963⟩⟩,⟨⟨(R u65 Z226 65),Z1248,Z2233,Z3641⟩,⟨(R u15 Z519 15),Z1464,(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z718,Z1782,(R (R Z2910 u88 88) u119 119),Z718⟩,⟨Z1025,(R u72 Z2053 72),Z3317,Z1025⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R Z564 u79 79),Z1503,Z2680,Z3945⟩,⟨(R u15 Z780 15),(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),(R u15 Z780 15)⟩,⟨Z1063,Z2094,Z3445,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1121 82),(R u98 Z2160 98),Z3540⟩,⟨(R (R u72 Z405 72) u88 88),(R u92 Z1369 92),(R Z2351 u48 48),Z3794⟩,⟨(R u15 Z631 15),Z1606,(R Z2749 u119 119),Z4060⟩,⟨Z937,(R (R Z1904 u97 97) u103 103),Z3109,Z937⟩⟩,⟨⟨(R u72 Z184 72),Z1187,Z2207,Z3595⟩,⟨(R u65 Z452 65),(R u92 Z1437 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3841⟩,⟨Z671,(R u98 Z1739 98),(R (R Z2800 u114 114) u126 126),(R (R Z4135 u48 48) u112 112)⟩,⟨(R Z967 u81 81),(R u98 Z1950 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1260 u17 17),Z2252,Z3668⟩,⟨(R u15 Z529 15),(R (R Z1473 u31 31) u61 61),Z2647,Z3883⟩,⟨Z722,Z1799,Z2932,Z722⟩,⟨Z1038,Z2065,Z3323,Z1038⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1306 18),Z2307,Z3732⟩,⟨(R Z590 u28 28),(R u62 Z1510 62),Z2691,Z3955⟩,⟨Z815,(R u98 Z1841 98),(R u62 Z2971 62),Z815⟩,⟨(R Z1070 u81 81),Z2106,Z3464,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1151 u31 31) u55 55),Z2172,Z3553⟩,⟨(R u1 Z420 1),(R u92 Z1421 92),(R (R Z2378 u112 112) u126 126),Z3803⟩,⟨Z643,(R Z1630 u31 31),Z2753,(R (R Z4070 u48 48) u112 112)⟩,⟨Z949,(R u34 Z1916 34),(R u92 Z3113 92),Z949⟩⟩,⟨⟨Z194,Z1200,(R Z2217 u123 123),Z3615⟩,⟨Z497,(R u92 Z1441 92),Z2610,Z3858⟩,⟨Z700,(R u39 Z1752 39),(R Z2880 u55 55),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u62 Z3268 62) 63),(R u18 Z983 18)⟩⟩,⟨⟨Z244,Z1268,Z2259,Z3683⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),Z2655,Z3918⟩,⟨(R u15 Z729 15),(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),(R u15 Z729 15)⟩,⟨(R Z1046 u17 17),Z2077,Z3328,(R Z1046 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1323 82),(R Z2323 u125 125),Z3739⟩,⟨Z600,(R u62 Z1519 62),(R Z2699 u114 114),Z4035⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1866 39),(R Z2989 u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1075 u81 81),(R Z2115 u97 97),Z3488,(R Z1075 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),(R u34 Z2134 34),Z3496⟩,⟨(R u72 Z388 72),(R u82 Z1334 82),(R Z2328 u125 125),Z3769⟩,⟨(R u92 Z611 92),Z1532,(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨Z917,Z1886,(R (R Z3016 u114 114) u126 126),Z917⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1176 u88 88) u95 95),(R (R Z2193 u47 47) u59 59),Z3575⟩,⟨(R u65 Z437 65),(R u92 Z1427 92),Z2488,Z3823⟩,⟨Z654,(R u92 Z1651 92),(R u62 Z2767 62),Z4114⟩,⟨Z960,(R u98 Z1937 98),(R u62 Z3194 62),Z960⟩⟩,⟨⟨(R u1 Z212 1),Z1239,Z2223,Z3632⟩,⟨(R u15 Z513 15),Z1452,Z2624,Z3868⟩,⟨Z713,(R Z1770 u33 33),(R (R Z2907 u88 88) u119 119),Z4160⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u39 Z2014 39),(R u127 Z3297 127),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u72 Z288 72),(R Z1282 u81 81),Z2281,Z3696⟩,⟨Z554,Z1500,(R Z2673 u50 50),Z3934⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1057,(R Z2089 u33 33),Z3341,Z1057⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),(R u98 Z2152 98),Z3517⟩,⟨(R (R u72 Z402 72) u88 88),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u62 Z2339 62),Z3789⟩,⟨(R u15 Z622 15),(R Z1548 u126 126),Z2745,Z4055⟩,⟨Z934,(R (R Z1899 u97 97) u103 103),(R (R Z3093 u28 28) u59 59),Z934⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),Z2198,Z3589⟩,⟨(R u65 Z447 65),(R u92 Z1432 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3832⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2783,Z4128⟩,⟨(R Z964 u81 81),(R u98 Z1944 98),(R u62 (R Z3201 u61 61) 62),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1251,Z2239,Z3649⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨Z719,Z1792,(R Z2911 u88 88),Z719⟩,⟨Z1027,(R u72 Z2056 72),Z3318,Z1027⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z565,(R u62 Z1504 62),Z2681,Z3946⟩,⟨(R u15 Z783 15),(R u98 Z1838 98),Z2965,(R u15 Z783 15)⟩,⟨Z1064,Z2096,Z3460,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1126 u88 88),(R u98 Z2161 98),Z3543⟩,⟨Z406,(R u92 Z1370 92),Z2362,Z3799⟩,⟨(R u15 Z632 15),Z1620,(R (R Z2750 u119 119) u125 125),Z4061⟩,⟨(R Z940 u17 17),Z1905,(R u92 Z3110 92),(R Z940 u17 17)⟩⟩,⟨⟨(R u72 Z185 72),Z1189,Z2209,Z3596⟩,⟨Z455,(R u92 Z1438 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩,⟨Z674,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u114 114) u126 126),(R (R Z4136 u48 48) u112 112)⟩,⟨Z970,Z1955,Z3264,Z970⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2253,Z3670⟩,⟨(R u15 Z530 15),Z1478,Z2652,Z3884⟩,⟨Z723,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z723⟩,⟨Z1039,Z2067,Z3324,Z1039⟩⟩,⟨⟨(R u15 Z317 15),(R u92 (R u82 Z1316 82) 92),Z2313,Z3733⟩,⟨Z593,(R u62 Z1513 62),Z2692,Z3957⟩,⟨(R u72 Z817 72),Z1850,(R u62 Z2972 62),(R u72 Z817 72)⟩,⟨(R Z1071 u81 81),Z2109,Z3465,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1153 u31 31) u55 55),Z2174,Z3559⟩,⟨(R u1 Z421 1),(R u92 Z1423 92),(R (R Z2379 u112 112) u126 126),Z3805⟩,⟨Z650,(R (R Z1631 u28 28) u31 31),(R u62 Z2755 62),Z4073⟩,⟨Z950,(R u34 Z1917 34),Z3114,Z950⟩⟩,⟨⟨(R u1 Z205 1),(R Z1205 u8 8),(R Z2219 u123 123),Z3617⟩,⟨Z498,(R u92 Z1442 92),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z701,Z1754,(R Z2881 u55 55),Z4153⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3269 63),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u72 Z275 72),Z1273,Z2265,Z3684⟩,⟨Z542,(R (R Z1496 u95 95) u125 125),Z2656,Z3923⟩,⟨(R u15 Z735 15),(R u34 Z1811 34),Z2946,(R u15 Z735 15)⟩,⟨(R Z1048 u17 17),Z2080,Z3333,(R Z1048 u17 17)⟩⟩,⟨⟨(R u72 Z329 72),(R u92 (R u82 Z1325 82) 92),Z2324,Z3745⟩,⟨(R u92 Z605 92),(R u62 Z1520 62),Z2700,Z4039⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z2994,(R u82 Z906 82)⟩,⟨Z1076,(R u34 Z2119 34),Z3489,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

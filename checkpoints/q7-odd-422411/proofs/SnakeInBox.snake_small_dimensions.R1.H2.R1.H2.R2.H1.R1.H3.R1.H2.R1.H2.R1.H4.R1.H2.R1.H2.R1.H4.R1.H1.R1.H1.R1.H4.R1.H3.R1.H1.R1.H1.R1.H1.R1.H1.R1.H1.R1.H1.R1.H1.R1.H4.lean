import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1591771 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139104933028021) (lf 141838208024582) (lf 141838208024582)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 8265136760400524181660)) (node (node (lf 5301985295) (lf 139104597410012) (lf 5301985295) (lf 5301985295)) (node (lf 132504104607917) (lf 138548666662936) (lf 132504104607917) (lf 132504104607917)) (lf 133605361361107) (lf 1013431976446263456)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282380454) (lf 131953878499386) (lf 12282380454) (lf 12282380454)) (lf 122060220809414) (lf 139104127393965)) (node (node (lf 160532187676712) (lf 3457359) (lf 160532187676712) (lf 160532187676712)) (node (lf 127008023060679) (lf 131956025983066) (lf 127008023060679) (lf 127008023060679)) (lf 999920078253867162) (lf 132507057856689))) (node (node (node (lf 9799024774) (lf 1135043461982617780) (lf 9799024774) (lf 9799024774)) (node (lf 1360113478899384334) (lf 138548129792016) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 8781587041621250719886) (lf 15101321435)) (node (node (lf 10035389090457605750792) (lf 1024113) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (lf 1089988771796639890) (lf 131407277777063)) (node (node (lf 837755303000948874) (lf 3490065) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12550815898) (lf 131954281152576) (lf 12550815898) (lf 12550815898)) (lf 136904298930391) (lf 16175194319)) (node (node (lf 12081004712) (lf 3539291) (lf 12081004712) (lf 12081004712)) (node (lf 15638012103) (lf 136354475212896) (lf 15638012103) (lf 15638012103)) (lf 123709890978005) (lf 1085497268139327664))) (node (node (node (lf 22541666230281) (lf 16712106216) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 113259898847256) (lf 1450033) (lf 1450033)) (lf 132506252353743) (lf 123710025212113)) (node (node (lf 204819) (lf 991329) (lf 204819) (lf 204819)) (node (lf 837769598330101906) (lf 1425454) (lf 837769598330101906) (lf 837769598330101906)) (lf 16443416787) (lf 132506789404873)) (node (node (lf 19193348110) (lf 3522847) (lf 19193348110) (lf 19193348110)) (node (lf 1581216) (lf 123159127523406) (lf 1581216) (lf 1581216)) (lf 136904298930389) (lf 16040714415)) (node (node (lf 127005875364007) (lf 3482023) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860459298954) (lf 2031736) (lf 119860459298954) (lf 119860459298954)) (lf 139103322218709) (lf 134156727894194))) (node (node (node (lf 24740957921293) (lf 139104597410012) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783081) (lf 126454038577176) (lf 106114751783081) (lf 106114751783081)) (lf 1728595) (lf 123709890896033)) (node (node (lf 712759) (lf 794689) (lf 712759) (lf 712759)) (node (lf 12282380454) (lf 1490998) (lf 12282380454) (lf 12282380454)) (lf 1761367) (lf 1080992019110232232)) (node (node (lf 106113677861009) (lf 3522863) (lf 106113677861009) (lf 106113677861009)) (node (lf 1745101) (lf 131955757547606) (lf 1745101) (lf 1745101)) (lf 1558296054712647706) (lf 7584161841)) (node (node (lf 15637749927) (lf 95667175669776) (lf 15637749927) (lf 15637749927)) (node (lf 15906480331) (lf 138555109113976) (lf 15906480331) (lf 15906480331)) (lf 139103322218653) (lf 136905641320629)))) (node (node (node (node (lf 1138823) (lf 1135043461982863540) (lf 1138823) (lf 1138823)) (node (lf 11879686315) (lf 1179664) (lf 11879686315) (lf 11879686315)) (lf 1504246261309063182) (lf 9298167940976811344028)) (node (node (lf 783705509597364358) (lf 1958111) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751733905) (lf 117658213859356) (lf 106114751733905) (lf 106114751733905)) (lf 133605361377491) (lf 1884387)) (node (node (lf 6107389979) (lf 3547567) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (lf 1777753) (lf 131957301805228)) (node (node (lf 1417385) (lf 3490127) (lf 1417385) (lf 1417385)) (node (lf 1035941177416278150) (lf 126458870415456) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 999920078253801626) (lf 1085498367919587536))) (node (node (node (lf 4764803079) (lf 2039929) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510375) (lf 85772107743256) (lf 97318524510375) (lf 97318524510375)) (lf 8781650092566125297806) (lf 15101321431)) (node (node (lf 12013756563) (lf 1024097) (lf 12013756563) (lf 12013756563)) (node (lf 102816619602099) (lf 136349911810076) (lf 102816619602099) (lf 102816619602099)) (lf 1089990970819895442) (lf 128108608413863)) (node (node (lf 981870491076804746) (lf 3440927) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12550750362) (lf 136352327729216) (lf 12550750362) (lf 12550750362)) (lf 123709622509721) (lf 16175194287)) (node (node (lf 1368103) (lf 3514795) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 138553498501216) (lf 14564335817) (lf 14564335817)) (lf 123709890977997) (lf 1990771))) (node (node (node (lf 5033271307) (lf 16712106200) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688721) (lf 117657945423896) (lf 62125695688721) (lf 62125695688721)) (lf 132506252353741) (lf 123710025212065)) (node (node (lf 204807) (lf 991297) (lf 204807) (lf 204807)) (node (lf 1089973376486105234) (lf 131953073193006) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 14832836821) (lf 136904835915977)) (node (node (lf 106113677893785) (lf 3326245) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953452704) (lf 1687630) (lf 12953452704) (lf 12953452704)) (lf 136904298930377) (lf 1080995317645164718)) (node (node (lf 127005875298439) (lf 3252619) (lf 127005875298439) (lf 127005875298439)) (node (lf 119860593516682) (lf 2064508) (lf 119860593516682) (lf 119860593516682)) (lf 123709890928797) (lf 133605831098546))) (node (node (node (lf 9887797121271134789642) (lf 16980541676) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 106114751783057) (lf 1245208) (lf 106114751783057) (lf 106114751783057)) (lf 63228026216531) (lf 123709622460577)) (node (node (lf 1269787) (lf 3227907) (lf 1269787) (lf 1269787)) (node (lf 12282380454) (lf 136351656640566) (lf 12282380454) (lf 12282380454)) (lf 1540279456911474758) (lf 139104396091597)) (node (node (lf 123708011454617) (lf 3522875) (lf 123708011454617) (lf 123708011454617)) (node (lf 14228750536) (lf 138552827412566) (lf 14228750536) (lf 14228750536)) (lf 121510733439131) (lf 132507192107185)) (node (node (lf 15637815465) (lf 113259361976336) (lf 15637815465) (lf 15637815465)) (lf 14832771277) (lf 139103053717661) (lf 139104664576213)))) (node (node (node (node (lf 1204359) (lf 1117027414004367540) (lf 1204359) (lf 1204359)) (node (lf 11879686285) (lf 131951059927056) (lf 11879686285) (lf 11879686285)) (lf 1504246261309030414) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 1949918) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 119857237147676) (lf 132504104607913) (lf 132504104607913)) (lf 133605092909203) (lf 1892455)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414163272303001626) (lf 123158187999296) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 123709622509781) (lf 138554371571884)) (node (node (lf 1482921) (lf 3539279) (lf 1482921) (lf 1482921)) (node (lf 4899528713) (lf 1835104) (lf 4899528713) (lf 4899528713)) (lf 1810525) (lf 1085498367919390896))) (node (node (node (lf 11208351879) (lf 136905641238745) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221931) (lf 100065759117336) (lf 131403519221931) (lf 131403519221931)) (lf 53331750412305) (lf 15101321423)) (node (node (lf 14161240211) (lf 1024065) (lf 14161240211) (lf 14161240211)) (node (lf 133603213615283) (lf 138548935098396) (lf 133603213615283) (lf 133603213615283)) (lf 14564368595) (lf 131407143526599)) (node (node (lf 1286173) (lf 3473695) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 138551351017536) (lf 68723570860061) (lf 68723570860061)) (lf 136903762043081) (lf 16040911055)) (node (node (lf 100617059377319) (lf 3424615) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 1966192) (lf 15638143177) (lf 15638143177)) (lf 139103322218715) (lf 134706483585203))) (node (node (node (lf 11476885643) (lf 16712007896) (lf 11476885643) (lf 11476885643)) (node (lf 106114751783085) (lf 119856968712216) (lf 106114751783085) (lf 106114751783085)) (lf 132506252353737) (lf 123710025179345)) (node (node (lf 450585) (lf 925793) (lf 450585) (lf 450585)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 16443449557) (lf 136905372803273)) (node (node (lf 106113677893777) (lf 3457327) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679561) (lf 119861129461846) (lf 1679561) (lf 1679561)) (lf 8265118743802991411352) (lf 1974385)) (node (node (lf 1035923583082487942) (lf 3449251) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996941) (lf 136355548954736) (lf 5167996941) (lf 5167996941)) (lf 139103322218701) (lf 139104933028083))) (node (node (node (lf 3154255887) (lf 16980541660) (lf 3154255887) (lf 3154255887)) (node (lf 132504104607919) (lf 131951596797976) (lf 132504104607919) (lf 132504104607919)) (lf 120410953392339) (lf 1013431976714764496)) (node (node (lf 3959660571) (lf 3350935) (lf 3959660571) (lf 3959660571)) (node (lf 1499314) (lf 117660227125306) (lf 1499314) (lf 1499314)) (lf 122060287959250) (lf 139104396091565)) (node (node (lf 123708011454609) (lf 3342663) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 126458467762266) (lf 56630687948871) (lf 56630687948871)) (lf 121510733373595) (lf 132507192074449)) (node (node (lf 102816082649227) (lf 117657408552976) (lf 102816082649227) (lf 102816082649227)) (lf 15906611405) (lf 139103053652125) (lf 139104664576181)))) (node (node (node (node (lf 1204363) (lf 1135041812513849524) (lf 1204363) (lf 1204363)) (node (lf 15906250925) (lf 136349106503696) (lf 15906250925) (lf 15906250925)) (lf 8191291231262545068174) (lf 9298154428528259072156)) (node (node (lf 10035389090457605750796) (lf 1024121) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8855234388183685070992) (lf 123155772080156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 981902380739747986) (lf 1612345848116068390)) (node (node (lf 120409073868947) (lf 3457297) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550815914) (lf 1572928) (lf 12550815914) (lf 12550815914)) (lf 123709622509769) (lf 16175194343)) (node (node (lf 1482925) (lf 3424599) (lf 1482925) (lf 1482925)) (node (lf 14564270279) (lf 131956428636256) (lf 14564270279) (lf 14564270279)) (lf 68725718605853) (lf 1085498367650955440))) (node (node (node (lf 13356032135) (lf 136905574121688) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 102264782405656) (lf 131403519221927) (lf 131403519221927)) (lf 62127843434513) (lf 123710025212121)) (node (node (lf 14161436819) (lf 991345) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 123156980039726) (lf 133603213631667) (lf 133603213631667)) (lf 14832804051) (lf 136905372803303)) (node (node (lf 121506840682651) (lf 3490079) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581232) (lf 117661569302606) (lf 1581232) (lf 1581232)) (lf 136903762043033) (lf 16040911023)) (node (node (lf 127005875314855) (lf 3539303) (lf 127005875314855) (lf 127005875314855)) (node (lf 113263389532298) (lf 1982578) (lf 113263389532298) (lf 113263389532298)) (lf 139103053766861) (lf 134156727894226))) (node (node (node (lf 13624369291) (lf 2072701) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849709) (lf 123155503644696) (lf 132503030849709) (lf 132503030849709)) (lf 8855378520966094717072) (lf 123709890961569)) (node (node (lf 712729) (lf 925761) (lf 712729) (lf 712729)) (node (lf 16443154611) (lf 123157516910646) (lf 16443154611) (lf 16443154611)) (lf 16443482325) (lf 136905372803241)) (node (node (lf 123708011454621) (lf 3506479) (lf 123708011454621) (lf 123708011454621)) (node (lf 1745097) (lf 1753174) (lf 1745097) (lf 1745097)) (lf 9150593986187708924056) (lf 7584161873)) (node (node (lf 11879653543) (lf 83572547584016) (lf 11879653543) (lf 11879653543)) (node (lf 14832738507) (lf 138554572243056) (lf 14832738507) (lf 14832738507)) (lf 123709890863261) (lf 136905641320661))) (node (node (node (lf 5301739535) (lf 16980476124) (lf 5301739535) (lf 5301739535)) (node (lf 106114751766673) (lf 136349643374616) (lf 106114751766673) (lf 106114751766673)) (lf 133605092925651) (lf 1013431976714764448)) (node (node (lf 6107144219) (lf 3482023) (lf 6107144219) (lf 6107144219)) (node (lf 1499302) (lf 1523770) (lf 1499302) (lf 1499302)) (lf 122060287959238) (lf 132507057627309)) (node (node (lf 1008894837687255184) (lf 3440975) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736550504451858438) (lf 1785946) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 999920078253867210) (lf 132507192074417)) (node (node (lf 95669055742090) (lf 119856431841296) (lf 95669055742090) (lf 95669055742090)) (lf 8707854109071898132620) (lf 9298167940976811344076) (lf 139104933028053)))))
set_option maxRecDepth 65536 in
private def p1591771 : Prog := (q (q (q (q (q (q (q (q (w 0x24e1408093055d 0x942075c0eb01b5 0x9ac12442518486 0xbee05780c68493) (w 0xbf612a82710499 0x14217fc04300a1 0x9c413042fd85fa 0xc0608a81a084c3)) (q (w 0xbaa131c26b04c5 0x5c406d426b845a 0x8fc12a417182ea 0x95613a8266847f) (w 0x93a12cc24304b1 0x25403442418482 0x18411e8252849f 0x8f60fa821280c3))) (q (q (w 0x33c127c099049d 0x33c04180c684a7 0x32400a80c684cf 0x27604e80ce8607) (w 0xb2a182c18d0449 0x672165c22d044e 0x6d40b880db0226 0xc1e109821503fe)) (q (w 0x98608282610499 0xc26115822705d1 0xba2185c06d00d1 0x342174c22f046a) (w 0x8c417a430d80b6 0x31a174c2e905ce 0x294067430f8156 0x90e121825a8623)))) (q (q (q (w 0x87a12dc0b70439 0x4c409440f981f2 0xc5609b821e8627 0x38a088c1110339) (w 0xc5e0a0813d01ce 0x36a136c27504d9 0x4cc06d427582d6 0x5140a380da8633)) (q (w 0xc760a980da8637 0x9d218fc12f01b5 0x73c0d1416982d2 0x45608a80da839f) (w 0x67a060c0af0181 0x68a13ac1a101f6 0x8e41664321838e 0x3640c243238456))) (q (q (w 0x4dc0f741838306 0xc9605781f2830b 0x5840af801701dd 0x2dc0f68204864f) (w 0xcae07e81c48653 0xc72196c05301a1 0x44c08a431d82a2 0x78c043832a8227)) (q (w 0x1dc03a411583ce 0x31606680c48657 0x672066c1490425 0x6bc107432f8292) (w 0xcce098820e8663 0x6e219ac1f50431 0x2dc104407980f2 0x4f219bc1ef03e6))))) (q (q (q (q (w 0x51409e43398292 0x4460c68110828b 0x14219dc01f00a1 0xcba130c01f04c2) (w 0x8ec000432f8316 0x8ee13882468003 0xca2000c2730001 0x10406242478262)) (q (w 0x31607e81e48083 0x61203fc01500fd 0x4c40f94185825e 0x71c112427183e2) (w 0x79c04381c484e7 0x7dc19841c583c6 0xcc601781268653 0x32208ac1af0229))) (q (q (w 0x544194433d815e 0x2960528068867f 0x77619381dd0665 0x59e01f816702b1) (w 0x36a017c02f0179 0x7ba0bdc17b02fa 0x7c20bec1fb023e 0x1bc05f41fb83fa)) (q (w 0x3540d881c480df 0x38409f41b1838e 0xb4077816281c3 0x4a61938129000e) (w 0x36a08ac1c70229 0x3ec07541c5836a 0x6d410a40eb8266 0xcce1038212838f)))) (q (q (q (w 0x1a21a0c2010421 0x7e410943438402 0xd1e0de821a868b 0xcd606d81bb0669) (w 0xcc60f7833103e1 0x84a1a4c0af0179 0x35c0c041ff83fe 0xd3602a80d08697)) (q (w 0xc7a1a7c1a30309 0x6ec10f431f81ee 0xd4e06c81c286a3 0x2921aac2010425) (w 0x8340f143578142 0x86a10cc1bb0432 0x4d41034359810e 0x36a1aec21106b7))) (q (q (w 0x57a1afc17702e6 0x7c20b1c163005a 0x1421b0c0ad03f2 0x8c085403f807e) (w 0x42e03580888047 0x7cc0f780b70161 0xd8e03880be8163 0x87410d80fd0301)) (q (w 0xd9605b821a8303 0xac21b3c0a1019d 0x72411243698112 0x7060e0821e86d7) (w 0x9820f1c1b503c5 0x7413d4261821e 0xf4154427b8042 0x13c0c342c18582)))))) (q (q (q (q (q (w 0x4aa1b6c19d0342 0x8121b7c15b025e 0xdc610f821b026e 0x80e10183150409) (w 0x61e0cf8275030d 0x70a0cfc0830195 0x3f610e821b01fa 0x70e0c4818b024d)) (q (w 0x84410980ed00f1 0x35c03c821484eb 0x4d613a8207026a 0x6c606b81130361) (w 0x672024c0170091 0x62c19c42078226 0x4fc00280e2862b 0x73411240e38256))) (q (q (w 0x41c11181088673 0xbac11882f8820f 0x9ac16241098612 0x7340dc426b8646) (w 0x25406742c58392 0xc8e016836e8613 0x3c600b815d01e1 0x576138820903e1)) (q (w 0x2ce059800500e9 0x2fc038c07104e9 0x4bc08b819c83e3 0xb4208bc0d701b2) (w 0x2f2104c281021e 0xdbe10882d1816e 0x322022c0450011 0x19c187807f80fe)))) (q (q (q (w 0x6f4101834686e7 0x7460e883048407 0x33a182c0ab00d1 0x33a045c30f0116) (w 0x7b409e40998132 0x27c0518304861f 0xdd618280bc868f 0x4f40a080e70631)) (q (w 0x49e0ad81268633 0x3f41b883530409 0x3600680be86ef 0xdc61bb808706e1) (w 0xc141bbc077017d 0xd761ae821486f3 0xf4152437b836e 0x842152c05105fe))) (q (q (w 0xd0c067821b03c2 0x78606780a10622 0xa4a17fc1f50421 0xaf201cc039006a) (w 0xad2147c28f006e 0xe601c828d006e 0x2ea056c0ad03f5 0x374082408b8116)) (q (w 0x10c00e8050820b 0x37e12e80de803b 0xa8a0fdc1af0421 0x72c112425d807a) (w 0xa360fa821c8397 0x7120b5c16b0639 0x7160f281e7037e 0x4d2085c10b017d))))) (q (q (q (q (w 0x5ea09ac275016e 0x8f417f828d01da 0x6e4076821283cb 0x2fa0f3c3410402) (w 0x4122427580d6 0x9160fc80688003 0xbca0cfc19f019d 0xad6172828d8456)) (q (w 0x5521a1c22905cd 0x84c108813301da 0x1fe03f80c686fb 0x8e61728239058d) (w 0xa0a01fc251007d 0x14025401d803a 0x4dc10942838006 0xdfe0db8214826f))) (q (q (w 0x1a20b7c16f06a1 0xfc134438183fa 0xbb40f082f08707 0x8c4115838585e6) (w 0xb9411c8235070f 0x7600e82be8713 0x3f21c5c23105e1 0x8c41c2438d80ce)) (q (w 0x8d411582f6871f 0xe4e1ab80ce8723 0xe560328067014d 0x2841ab80ab00fd) (w 0x97415e4357819e 0x94400e82de84bb 0x324181804a803b 0xc0e1bb80ce8097)))) (q (q (q (w 0x2f21cbc36706e9 0x82c1c24347868e 0xd1e1a380ce8417 0xa6a13bc03704ed) (w 0x3b41624385806e 0x80a162c2ff047a 0x27c067420380ce 0xbfe07d817e813f)) (q (w 0x8921b7c36f06b9 0x2ac1b943998352 0x35c076833286e7 0x2f4055835d0372) (w 0xcce032837a8373 0x55a051c0a3019d 0x50407381ad02fa 0xd6407e40e7827a))) (q (q (w 0x33c1bc80bc8283 0x29e04380a6835b 0x1d21acc395019d 0x2cc05f400f801e) (w 0x3dc0784075817a 0x3c60f082028167 0x45a07bc1e10665 0x2940674117825a)) (q (w 0x2f40ed8364814b 0xe1416b412d819e 0xdc150433380b6 0xd96087810486bb) (w 0x5721bcc0370531 0x57605781a306e6 0x36a1bdc311072d 0x26c06741b18362))))))) (q (q (q (q (q (q (w 0xc2418580be8137 0xac01681f28617 0xb60fb80cc8057 0x33615c80350535) (w 0xa6e15d8035053d 0x48606c8121064d 0xa7e117822705ed 0xae6113822905e9)) (q (w 0xb1a144c01f0511 0x89c17842bb845a 0x56400e826885eb 0x17409e8119003b) (w 0x10c17a802d030e 0x72c15881650186 0xbcc16f818b0576 0xaee15d82f2805b))) (q (q (w 0x62c08981a100ae 0x5fa016c02d02e6 0x31206bc0d501ae 0xca417f40c581f6) (w 0x8ac17241a1822a 0xb6179802d0457 0xbde1af81b30429 0x8b6114822d0591)) (q (w 0xbb4164c23505c9 0xca601082b085ff 0xbcc016822905d9 0xa7e14f82f8805b) (w 0x8ac016814905e9 0x8cc178402d85e6 0xd2a1cac2c7070b 0x8f41ca434b81aa)))) (q (q (q (w 0xe3c1724397805a 0x5f40b88180871f 0x5f601682730346 0xb7c06180430039) (w 0x5f41a5830100ba 0x9cc0d181ef0232 0xe5c0b281cb0562 0xbc411782ec803b)) (q (w 0xe3a00ec01d0187 0xe5c0bc821703aa 0xba20bec01d005a 0xb40be801d02f2) (w 0x740fe8392803b 0x760618397005a 0x5f6178823105c9 0xe3a0f4c0a103d1))) (q (q (w 0xe5c0ea818b042e 0x62c174801d005a 0x76016823d003a 0x74172814702e1) (w 0x6f40f44147805a 0x51e1c5814683df 0xb40fa81330301 0x5ec00e81470292)) (q (w 0x740a3814d005a 0xbe411982cc803b 0x62c112402d8596 0x62c0978144828f) (w 0x53600e82be828b 0x89c155838302cd 0x7f602e82f304f6 0x52c17982270535))))) (q (q (q (q (w 0xcdc08c81fd030e 0xc84158815d028a 0x53411281cb04e6 0x5160c1818b005a) (w 0x5140a5c2b9053d 0x12c15f414585be 0x4940a4821303da 0x60c0a2801d062a)) (q (w 0x5cc0bb81b0828b 0x4cc08a815682bb 0x57413540d781ae 0x1cc0604115828a) (w 0xcf400a804480e7 0x3ec06b401585f6 0x684099814f02fe 0x83c18780c8808b))) (q (q (w 0xd7c08981b506da 0x3060c581770292 0x514016814d04d6 0x35e08a81a3030a) (w 0x35c084805701a1 0x57402240fb828a 0xadc01a8296808b 0xafc060828d065a)) (q (w 0x7402281a3030a 0xdec06b814501f6 0xd606b801d057e 0xbda00ac0730029) (w 0x514016826b0292 0x5419680cc805b 0x51400e802d057e 0xb601a814a802b)))) (q (q (q (w 0x11601a822d05e5 0x894069824f03a5 0xd840c5804500ae 0x740a28035057e) (w 0xad400a81a3005a 0x4bc099813c802b 0xe441a182ea803b 0x1f41418008805b)) (q (w 0x4940f680c70192 0x73c05682528013 0x540a68395044a 0x1160a080ce806b) (w 0x68c0e980ad0725 0xba2039c015044a 0x5c401a807304e6 0xd600a814d072a))) (q (q (w 0x1ce06a831b01c1 0xc0403ec05b0199 0x4f2060c0d50636 0x3040e980450012) (w 0x3541a5831b00e6 0xe540a68225006a 0x7b40734009802a 0x114068804f0192)) (q (w 0xcb41398179044a 0x86c0ed80ce806b 0x116112813d03da 0x3ac07681ef0149) (w 0x13c064817b008a 0xd40d180ad01a2 0x541ca814d0012 0x74c04680ce808b)))))) (q (q (q (q (q (w 0x34402780cb008a 0xe540048035044a 0x5f2004c14d002a 0x8f2004c0090316) (w 0x4cc09b40358292 0x2401a81f50302 0x5400481e5002a 0x241a4814c8013)) (q (w 0x4f400e80e28013 0x86418e40158012 0xd60fd81a2803b 0xcc4022c1890449) (w 0x33a01ac149006a 0xaec108804f83be 0xd60a98335006a 0x292039c1bf03d1))) (q (q (w 0xc7415d807303f2 0x8340a983350226 0x9141984035806a 0x70c05f80b080e7) (w 0xc00380cb0656 0x21407f80f3002e 0x6fc0e28083012e 0x6dc0d781a300e6)) (q (w 0x71c06d8111042a 0xcbc0ce82230312 0x84a001c0350226 0xbbc00181f702a2) (w 0x5c418e81c68007 0xcfc1a7401782ea 0x31406d800305de 0x71c1bf80690142)))) (q (q (q (w 0xc00b82bb068a 0xd9c039403585de 0xc840c281690012 0xdfc0e380350392) (w 0xbbc00180170576 0x5c06882ba806b 0xe0018035032e 0x5e0b581c702d1)) (q (w 0x81c0ce80d903b9 0xe201ac1890392 0x8441ad80b7017a 0xd40a4804f03c2) (w 0xc0f5830d002e 0xdc14a4017808a 0x10201ac01700b6 0x59c05482690486))) (q (q (w 0xdc14582a1017a 0xd408d8039051e 0xc02d80570272 0x8a01ac2d703c2) (w 0x5418f809d0392 0x44c1038005000e 0x84c0d781310256 0x71c0c5805d042a)) (q (w 0x62c0a4813d0292 0x7ac00b8035002b 0x7ac00a40238006 0xdd200ac0170006) (w 0x16c01c836701ee 0xc0f58023002a 0x5601e80508007 0x16002802f062d))))) (q (q (q (q (w 0x5e0cc80b3020d 0xdfc0c781950039 0x8dc176401d8446 0xd52017c2c70047) (w 0x5c201ac069063a 0x88c10f819103c6 0x6f400e80348073 0x8e41c280390376)) (q (w 0xb1c11b82ed058e 0xc741ca401d8576 0x5d41a840358472 0x8c11c82bb006a) (w 0x6ec1934023858e 0x8e41838394806b 0x7415d8023005e 0x8e0c682d2803b))) (q (q (w 0xbe033820101f9 0x3240f9802b024d 0xe607c80ee8057 0x8740b082470191) (w 0x1240b0404182da 0xc6c0ce404582be 0x23c04482b28093 0xdc2027c09100d6)) (q (w 0x5d40e040518692 0x1ce0a881fe80cf 0x1a404e82d10719 0x7c408483090132) (w 0xc2c05e809d016e 0x3400b408583a2 0x6e4195800f043e 0x18c06883390196)))) (q (q (q (w 0x214169400d819e 0xa2c01b82a2801f 0x34402e82fe802f 0x23611782f0810b) (w 0x8940e682c500e9 0xc0c04282d306b2 0xbc03440858186 0x30c18180850612)) (q (w 0xbe176822905e6 0xba042c2f505e5 0x5400b402f86d6 0x9441524017851e) (w 0x10c1348158811f 0xa3c16b811b011e 0xbe01782d28087 0xbe01780230711))) (q (q (w 0x892028c051019d 0x1e2047c3890046 0x6a41b740798356 0xc641674097826a) (w 0x3414880370646 0x21c041819f043e 0x25c0d680cf00ce 0xe24186800f0046)) (q (w 0xbc06180bf011e 0x34133807e801b 0xbc1a4802f001e 0x341ab802e801b) (w 0x22006c00d013a 0x87c19e802b02b6 0x2bc1388325037a 0xc9c0988128801f)))))))) (q (q (q (q (q (q (w 0xc6c103402386a2 0xc00e402b82da 0xbe0c480408007 0x81a015c18b0055) (w 0x8c10e40418312 0xae08e802a8047 0x4040b683270046 0x3a011c16f001a)) (q (w 0x3408082030346 0x89c0b682f2801f 0xc4a03fc2f102fa 0x6ec01a802b0702) (w 0x404139800f0622 0x87c10e8189001a 0x5f4017804700fe 0x2ac045400f810a))) (q (q (w 0x214007805106b2 0xae102821c801f 0x1c00681010071 0x5f40c4807f02c6) (w 0xf41614007810a 0xbe160822f0556 0xd6143822f0509 0x33c12d804f0175)) (q (w 0xb640a381230056 0x1fc0be829d006e 0x45c02d808d010a 0x8fc00f8101008a) (w 0x3401a833b049a 0x3c03f8189005e 0x1c0be805700ba 0xae1a88326800f)))) (q (q (q (w 0x6240428023000d 0x37414c402382fa 0x95416b80370276 0x50c01080170496) (w 0x48c0e580410562 0xac08c80230242 0x174007800704e6 0x34080805b00ae)) (q (w 0x1fc0be8189010a 0xccc0be400781a2 0x1c004821e801f 0x3c0068101010a) (w 0x24024402385de 0x40401181bb05de 0x62c0428007001a 0x4f2004c00f02fa))) (q (q (w 0x66410382ef023e 0x5f40c580090336 0x2611782ed001e 0x3c4052825b0179) (w 0x7ac042817d0326 0x4b403a400f8012 0x9cc0e5817d028e 0xc140254023810a)) (q (w 0x3408080050046 0x3c40be8057000e 0xb7a002c273010a 0x96c05c40238086) (w 0x224035802302ca 0xdcc00b824d047e 0x33c04e80910562 0x3c4188800500d2))))) (q (q (q (q (w 0x5f402b805b000e 0x3c00481eb010a 0x16178822f05da 0x7c13c809d0069) (w 0x3402e80050042 0xb72002c0d102fa 0xb5413f82e106ca 0xac4048810a800f)) (q (w 0x69a004c309019e 0x9bc08281d704ea 0x3406e803f04ca 0xbac186835c801f) (w 0x822011c229046a 0x414003821f02da 0x33c053825704c6 0x8c04f83090012))) (q (q (w 0x340808063001e 0x1e0d28139046a 0xc34006810f04ed 0x79c034400980ba) (w 0xae0d28005001f 0x69c15881d90111 0xac05f806b00da 0x99412f825904da)) (q (w 0x3406e8009020a 0xac404980888013 0x96405f806b00da 0x404104810504ca) (w 0x8d40d2800f001a 0x2400780a3000a 0x8c06881a5000a 0x8a41794007800e)))) (q (q (q (w 0x3e03783788013 0x3c186806f05c5 0x882007c069046a 0x1641be815506a6) (w 0xd62011c00500ba 0x79c0d9802303e2 0x194100834106aa 0x34409c8005001e)) (q (w 0x222003c0070012 0x32c035803b05fa 0xc3400b4009817e 0x22412b82410592) (w 0x20c00480bf00d6 0xc2406782b10122 0x1e0038139009a 0x140c58149027d))) (q (q (w 0x6cc141832a8013 0x36c065816d042a 0x21c041821f063a 0xc24067806700e6) (w 0x1405f82db035a 0x240748078801f 0x260078149042a 0x2fc114802500be)) (q (w 0x2405f400f800a 0xd1c1404009800a 0x8a411a800f0012 0x2418683888013) (w 0xc241cc80748013 0x8f403d80bf00d2 0x62c0a4821506aa 0x42c158400f800a)))))) (q (q (q (q (w 0x37a00bc0910612 0x2d40f38061034a 0x6400b837700d2 0x9c00580e50022) (w 0x93411d823f0052 0x97400a810f04c2 0x3c15e829304fa 0x1c004800d0122)) (q (w 0x174002830d009a 0x8a417980cf0592 0xc24194400781a2 0x174144400b801a) (w 0xd8c0f3401185d6 0xc0c13d80690562 0x14006810100ba 0xabc04d8280802b))) (q (q (w 0x540068021003e 0x34400680110016 0xbb40038229046a 0x24404a8368800f) (w 0x80403883588017 0x240074011800a 0xab406780370546 0x1c18680570516)) (q (w 0x6a004c22901a2 0x40c07a80130002 0xc41248263004e 0x20400582570066) (w 0x6048807700d2 0x82414b80cf003e 0xd3400880530502 0x8d4004802d054e)))) (q (q (w 0x1ac003800d0202 0x4067400981a2 0xb4086801f0022 0x15c14e828505ce) (w 0x24154805300aa 0x1c006806b01a2 0x7541054001817e 0x1e11580050002)) (q (w 0x1c06880030009 0xe1c00e40018002 0x403e4003846a 0x34400e800305ca) (w 0x3a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1591771 : (runProg 5 (evenMask 217) (s1591771,get4 s1591771 0) p1591771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h16 h31 h53 h55 h59 h61 h64 h79 h92 h94 h95 h117 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s1591771 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3004,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z1076,Z3909,Z1076,Z1076⟩,Z1958,Z2377⟩,⟨⟨(R u15 Z320 15),(R (R Z3229 u94 94) u128 128),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1223,Z3939,Z1223,Z1223⟩,Z2096,(R Z2486 u128 128)⟩,⟨⟨Z628,Z3337,Z628,Z628⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z4061,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩,(R (R Z2222 u75 75) u123 123),Z2799⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1780,Z4129,Z1780,Z1780⟩,(R Z2325 u125 125),Z2898⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z3017 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3917,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,Z2007,(R u127 Z2411 127)⟩,⟨⟨(R Z378 u16 16),(R u64 (R u63 Z3266 63) 64),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1235,Z3957,Z1235,Z1235⟩,(R Z2114 u97 97),Z2627⟩,⟨⟨(R Z665 u79 79),Z3397,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z4075,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,Z2255,(R u127 Z2840 127)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3741,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u98 Z1828 98),Z4139,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2356,(R Z2911 u128 128)⟩⟩,⟨⟨⟨Z158,(R (R (R Z3119 u92 92) u123 123) u128 128),Z158,Z158⟩,⟨Z1182,Z3928,Z1182,Z1182⟩,Z2045,Z2463⟩,⟨⟨(R u15 (R u11 Z513 11) 15),(R u64 (R u63 Z3270 63) 64),(R u15 (R u11 Z513 11) 15),(R u15 (R u11 Z513 11) 15)⟩,⟨(R Z1282 u81 81),(R (R Z4029 u53 53) u117 117),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u98 Z2151 98),Z2679⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3467,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z4105,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,Z2261,(R u127 Z2852 127)⟩,⟨⟨Z961,Z3830,Z961,Z961⟩,⟨(R (R Z1903 u97 97) u117 117),(R (R Z4160 u53 53) u117 117),(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩,Z2367,(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨Z261,(R (R Z3224 u125 125) u128 128),Z261,Z261⟩,⟨Z1213,Z3934,Z1213,Z1213⟩,Z2064,Z2476⟩,⟨⟨(R u15 (R u11 Z531 11) 15),(R u64 (R u63 Z3274 63) 64),(R u15 (R u11 Z531 11) 15),(R u15 (R u11 Z531 11) 15)⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),(R (R Z4045 u53 53) u117 117),(R (R (R Z1388 u75 75) u92 92) u95 95),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,Z2170,(R Z2696 u114 114)⟩,⟨⟨Z820,Z3543,Z820,Z820⟩,⟨(R u98 Z1739 98),Z4120,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2299 u47 47) u61 61),(R u64 Z2877 64)⟩,⟨⟨(R u82 Z1000 82),Z3900,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u98 Z1937 98),Z4167,(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2371,Z2995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3013 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1103 82),(R (R Z3913 u53 53) u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R Z1982 u47 47) u55 55),Z2378⟩,⟨⟨(R Z347 u79 79),(R u127 Z3260 127),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1225,Z3950,Z1225,Z1225⟩,Z2102,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R u15 Z634 15),Z3339,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z4063,Z1447,Z1447⟩,Z2223,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u82 Z906 82),Z3686,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1795 u97 97),Z4135,(R Z1795 u97 97),(R Z1795 u97 97)⟩,(R Z2326 u125 125),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3071,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1156,Z3918,Z1156,Z1156⟩,Z2008,(R u127 Z2414 127)⟩,⟨⟨(R u65 Z449 65),(R u64 (R u63 Z3267 63) 64),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1262,Z3959,Z1262,Z1262⟩,(R Z2115 u97 97),Z2630⟩,⟨⟨(R Z666 u79 79),Z3463,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z4077,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2256,(R u127 Z2841 127)⟩,⟨⟨Z917,Z3763,Z917,Z917⟩,⟨(R u98 Z1836 98),Z4140,(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2357,Z2912⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,Z3929,Z1192,Z1192⟩,Z2051,Z2465⟩,⟨⟨(R u15 (R u11 Z517 11) 15),(R u64 (R u63 Z3271 63) 64),(R u15 (R u11 Z517 11) 15),(R u15 (R u11 Z517 11) 15)⟩,⟨(R Z1286 u81 81),Z4030,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u98 Z2154 98),Z2681⟩,⟨⟨Z815,Z3496,Z815,Z815⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z4109 u53 53) u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,Z2266,(R Z2855 u117 117)⟩,⟨⟨Z963,Z3854,Z963,Z963⟩,⟨(R (R Z1904 u97 97) u117 117),(R (R Z4161 u53 53) u117 117),(R (R Z1904 u97 97) u117 117),(R (R Z1904 u97 97) u117 117)⟩,Z2368,(R (R Z2964 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1216,(R (R Z3935 u53 53) u117 117),Z1216,Z1216⟩,Z2076,Z2479⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z4048,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,(R (R Z2191 u47 47) u59 59),Z2793⟩,⟨⟨Z822,Z3596,Z822,Z822⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4123,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,Z2309,Z2889⟩,⟨⟨(R u82 Z1009 82),Z3906,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 Z1942 98),Z2374,Z2997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3015 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1114 82),Z3914,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R (R Z1983 u47 47) u55 55),Z2379⟩,⟨⟨Z353,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z353,Z353⟩,⟨Z1226,Z3951,Z1226,Z1226⟩,Z2106,Z2594⟩,⟨⟨Z650,Z3375,Z650,Z650⟩,⟨(R (R Z1470 u31 31) u61 61),Z4070,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2250,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u82 Z907 82),Z3688,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u34 Z1803 34),(R (R Z4136 u53 53) u117 117),(R u34 Z1803 34),(R u34 Z1803 34)⟩,Z2329,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3111,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,Z3923,Z1159,Z1159⟩,Z2020,(R u127 Z2416 127)⟩,⟨⟨(R u65 Z450 65),(R u64 (R u63 Z3268 63) 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1268,Z3960,Z1268,Z1268⟩,(R u98 Z2145 98),Z2632⟩,⟨⟨Z671,Z3464,Z671,Z671⟩,⟨Z1510,Z4078,Z1510,Z1510⟩,Z2257,(R u127 Z2849 127)⟩,⟨⟨Z948,Z3787,Z948,Z948⟩,⟨(R u98 Z1839 98),(R (R Z4158 u53 53) u117 117),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2358,Z2948⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1210,Z3930,Z1210,Z1210⟩,Z2054,Z2466⟩,⟨⟨(R u15 (R u11 Z518 11) 15),(R u64 (R u63 Z3272 63) 64),(R u15 (R u11 Z518 11) 15),(R u15 (R u11 Z518 11) 15)⟩,⟨Z1288,Z4039,Z1288,Z1288⟩,(R u98 Z2157 98),Z2690⟩,⟨⟨Z817,Z3540,Z817,Z817⟩,⟨(R u98 Z1735 98),Z4114,(R u98 Z1735 98),(R u98 Z1735 98)⟩,Z2271,Z2859⟩,⟨⟨(R Z966 u81 81),Z3861,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u34 Z1912 34),Z4163,(R u34 Z1912 34),(R u34 Z1912 34)⟩,Z2369,Z2992⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1217,Z3936,Z1217,Z1217⟩,Z2091,(R Z2482 u128 128)⟩,⟨⟨(R u15 Z621 15),Z3328,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z4054,(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123)⟩,(R (R Z2219 u75 75) u123 123),Z2794⟩,⟨⟨Z823,Z3651,Z823,Z823⟩,⟨Z1763,Z4127,Z1763,Z1763⟩,Z2311,Z2891⟩,⟨⟨Z1063,Z3907,Z1063,Z1063⟩,(R u98 Z1948 98),Z2375,Z2998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3016 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1115 82),Z3916,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z2006,Z2380⟩,⟨⟨(R Z377 u16 16),(R u64 (R u63 Z3265 63) 64),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1231,Z3952,Z1231,Z1231⟩,(R Z2112 u97 97),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z663,Z3395,Z663,Z663⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z4074 u53 53) u117 117),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,Z2254,(R u127 Z2837 127)⟩,⟨⟨(R u82 Z910 82),Z3719,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u98 Z1827 98),Z4137,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2339,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3118 u123 123) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,Z3924,Z1162,Z1162⟩,Z2021,Z2462⟩,⟨⟨(R u65 Z452 65),(R u64 (R u63 Z3269 63) 64),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,Z4025,Z1274,Z1274⟩,(R u98 Z2148 98),Z2678⟩,⟨⟨Z701,Z3465,Z701,Z701⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z4103,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,Z2259,(R u127 Z2850 127)⟩,⟨⟨Z952,Z3792,Z952,Z952⟩,⟨(R (R Z1901 u97 97) u117 117),(R (R Z4159 u53 53) u117 117),(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩,Z2363,(R (R Z2959 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3177,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1212,Z3931,Z1212,Z1212⟩,Z2060,Z2474⟩,⟨⟨(R u15 (R u11 Z519 11) 15),(R u64 (R u63 Z3273 63) 64),(R u15 (R u11 Z519 11) 15),(R u15 (R u11 Z519 11) 15)⟩,⟨(R u82 Z1323 82),Z4041,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u98 Z2160 98),Z2691⟩,⟨⟨Z819,Z3542,Z819,Z819⟩,⟨(R u98 Z1736 98),(R (R Z4119 u53 53) u117 117),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2275,(R u64 Z2876 64)⟩,⟨⟨(R u82 Z997 82),Z3895,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u98 Z1936 98),Z4164,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2370,Z2994⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1222,Z3938,Z1222,Z1222⟩,Z2093,(R Z2484 u128 128)⟩,⟨⟨(R u15 Z622 15),Z3335,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),(R (R Z4060 u53 53) u117 117),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123)⟩,(R (R Z2221 u75 75) u123 123),Z2795⟩,⟨⟨(R Z825 u79 79),Z3683,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R Z1770 u33 33),(R (R Z4128 u53 53) u117 117),(R Z1770 u33 33),(R Z1770 u33 33)⟩,(R Z2323 u125 125),Z2892⟩,⟨⟨(R (R Z1072 u81 81) u117 117),Z3908,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,Z1955,Z2376,Z3003⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1591771 ok1591771)

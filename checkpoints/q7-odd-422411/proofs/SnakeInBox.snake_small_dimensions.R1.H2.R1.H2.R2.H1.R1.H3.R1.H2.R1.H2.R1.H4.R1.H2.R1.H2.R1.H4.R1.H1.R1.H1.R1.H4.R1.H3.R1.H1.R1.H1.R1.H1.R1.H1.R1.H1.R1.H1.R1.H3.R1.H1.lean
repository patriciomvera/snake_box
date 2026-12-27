import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2084314 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 62128917192783) (lf 66528306159701)) (node (lf 3154255887) (lf 8855301943827497287824) (lf 48934106488855) (lf 3309861)) (node (lf 1237015) (lf 1116998272919339160) (lf 68725718605909) (lf 136349643374616)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 127558852591782) (lf 133055269191766))) (node (node (lf 13355786375) (lf 12684992653) (lf 132506252353737) (lf 1117027414004367540)) (node (lf 927837190414786694) (lf 133602945163411) (lf 53332287348809) (lf 3342661)) (node (lf 118209782161559) (lf 35738222026797) (lf 123709890928797) (lf 105564793733166)) (node (lf 123708011454621) (lf 14564270279) (lf 136904835670185) (lf 1884262))) (node (node (lf 756688309946753158) (lf 96768768655502) (lf 12470512451469814947858) (lf 68727262249020)) (node (lf 7674566190327676371080) (lf 2007221) (lf 119311441666201) (lf 3342709)) (node (lf 14563942553) (lf 139100906021045) (lf 1761487) (lf 113262180548666)) (node (lf 56628003282983) (lf 5436448843) (lf 1974385) (lf 56628003282983))) (node (node (lf 11476885643) (lf 106114751783081) (lf 5973385237) (lf 3260675)) (node (lf 10403111059) (lf 12953510041) (lf 51133398278171) (lf 131951059927056)) (node (lf 102814874558603) (lf 532540) (lf 23757373539) (lf 133053792796736)) (node (lf 1035923583082487942) (lf 1695823) (lf 64329148424243) (lf 1035923583082487942)))) (node (node (node (lf 9799024774) (lf 95669055742090) (lf 53331750363153) (lf 68727597867061)) (node (lf 3154239495) (lf 63225610018867) (lf 48384350666774) (lf 3326251)) (node (lf 5838675991) (lf 32989308665882) (lf 53332555767837) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 66527500755017) (lf 126458467762266))) (node (node (lf 11208417415) (lf 1433647) (lf 8265082710607389065360) (lf 66528238960728)) (node (lf 44533509398543) (lf 1089973376486105234) (lf 48934106505241) (lf 3211601)) (node (lf 963870386017198226) (lf 68723570860061) (lf 139103053717661) (lf 105565330604086)) (node (lf 123708011454609) (lf 15638077641) (lf 1117024664621220008) (lf 138553901154406))) (node (node (lf 1006739467) (lf 35737416622121) (lf 133604958691475) (lf 139104664527037)) (node (lf 7674638256168252833928) (lf 3691397158) (lf 136903762026649) (lf 83572547584016)) (node (lf 1946378251) (lf 106115557138589) (lf 53332488683600) (lf 126456320278586)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 62129655382064) (lf 10847144907794660253702))) (node (node (lf 86321394720907) (lf 132504104607919) (lf 14564368595) (lf 3350935)) (node (lf 14161240211) (lf 16711606425) (lf 50583642390554) (lf 85772107743256)) (node (lf 120409073868939) (lf 106115489988768) (lf 1892455) (lf 119860592590926)) (node (lf 7046832169) (lf 43985767317574) (lf 63228495937586) (lf 7046832169)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 114912858316945) (lf 136905641320661)) (node (lf 113809185431691) (lf 11289920815357093109778) (lf 14430134471) (lf 3309875)) (node (lf 3691175943) (lf 103916399648923) (lf 105181121517887267174711324) (lf 123155772080156)) (node (lf 213006) (lf 1646665) (lf 132506789404873) (lf 136354072559706))) (node (node (lf 9740205152083657170950) (lf 26391433527310) (lf 1728595) (lf 16712114409)) (node (lf 97316511015053) (lf 7852236853) (lf 66526963769417) (lf 3244381)) (node (lf 48380189523988) (lf 68723839311917) (lf 9298167940976811344028) (lf 123157516910646)) (node (lf 1008911880453062800) (lf 8560262142083443769480) (lf 1639378441399271468) (lf 2064508))) (node (node (lf 5033385995) (lf 35737416605713) (lf 1089988771796639890) (lf 139104597409980)) (node (lf 1812127763) (lf 12282388647) (lf 136903761928345) (lf 102264245534736)) (node (lf 3959644179) (lf 139101174472861) (lf 15101305049) (lf 138550948364346)) (node (lf 127005875314855) (lf 15906480331) (lf 132507057660081) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 14832836821) (lf 3277077)) (node (lf 10182981059645553156114) (lf 12953395353) (lf 121510733439131) (lf 113259898847256)) (node (lf 981886983751221386) (lf 1745101) (lf 128108608643271) (lf 131955220676686)) (node (lf 15637749927) (lf 14027448519) (lf 133605898215603) (lf 15637749927)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 132505178595473) (lf 139104933028053)) (node (lf 113811198697611) (lf 133603213615283) (lf 1777753) (lf 3195205)) (node (lf 100615582834835) (lf 103366643761306) (lf 139103053766861) (lf 133051376877596)) (node (lf 106113677893785) (lf 7047094345) (lf 128108608430249) (lf 131956428636256))) (node (node (lf 92919001391241) (lf 96218744414351) (lf 63228026216531) (lf 2072701)) (node (lf 114908697043081) (lf 12148170901) (lf 136903762043093) (lf 3211625)) (node (lf 10805780629) (lf 106115557187757) (lf 1843415) (lf 133053121708086)) (node (lf 1482921) (lf 113263389532298) (lf 139104127393965) (lf 136355683172466))) (node (node (lf 11476770955) (lf 91882494582086001678942224) (lf 5973385299) (lf 3187075)) (node (lf 5570453523) (lf 12953510069) (lf 9150593986187843141784) (lf 119856431841296)) (node (lf 6107389979) (lf 9298023808194401697964) (lf 15101272225) (lf 123158187999296)) (node (lf 127005338427527) (lf 15906611405) (lf 132506990543024) (lf 127005338427527))) (node (node (lf 918828892453707914) (lf 132504104607889) (lf 16443416725) (lf 3178789)) (node (lf 117108525703317) (lf 864791196094234776) (lf 53332555817045) (lf 126454038577176)) (node (lf 121506840682651) (lf 56630687899719) (lf 127558852821190) (lf 119861129461846)) (node (lf 1908905) (lf 1712209) (lf 1099011914909499570) (lf 1908905))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 53331750412305) (lf 66528306159669)) (node (lf 5301739535) (lf 8855301943827363070096) (lf 47834326425623) (lf 3326245)) (node (lf 1677910035) (lf 1116998272785121432) (lf 68725718605901) (lf 138548666662936)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 127008761233574) (lf 136353804124246))) (node (node (lf 10134610055) (lf 15906349229) (lf 123709085524113) (lf 1135041812513849524)) (node (lf 927837190347636870) (lf 133603213598867) (lf 66526963769431) (lf 3162439)) (node (lf 118209782145171) (lf 35738222026781) (lf 139103322218701) (lf 1425454)) (node (lf 106113677861009) (lf 15638012103) (lf 1117024664621465768) (lf 131956831289446))) (node (node (lf 900812294115631238) (lf 96218677297294) (lf 12470512453668838203410) (lf 68727262117948)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 136903762043033) (lf 3252619)) (node (lf 14563877001) (lf 103916399599773) (lf 123159933796558) (lf 117660227125306)) (node (lf 56628540153895) (lf 6241755211) (lf 62129454063665) (lf 56628540153895))) (node (node (lf 13624500363) (lf 97318524493969) (lf 7852499029) (lf 3285391)) (node (lf 12013723795) (lf 16711688375) (lf 51133398212635) (lf 133050571571216)) (node (lf 120407060603019) (lf 4362567728) (lf 1884387) (lf 136352327729216)) (node (lf 1035927981128999046) (lf 44535523139599) (lf 63779392733266) (lf 1035927981128999046)))) (node (node (node (lf 1105927) (lf 102266125508746) (lf 62128917192721) (lf 13724936101522781667380)) (node (lf 5301723143) (lf 63225878470707) (lf 47834259308566) (lf 3178801)) (node (lf 47832447000599) (lf 32989308600346) (lf 68725987057741) (lf 113260167282716)) (node (lf 1812127759) (lf 127008023044231) (lf 66527500754985) (lf 1785946))) (node (node (lf 13355901063) (lf 26941189349391) (lf 8855378520966094717072) (lf 8121122920)) (node (lf 360297316978098184) (lf 1482805) (lf 66526426882073) (lf 3244369)) (node (lf 963870386017198214) (lf 35738221977629) (lf 139103053652125) (lf 113261912113206)) (node (lf 864779649611399312) (lf 14027399305) (lf 1941613) (lf 1966192))) (node (node (lf 1812062219) (lf 35737416622097) (lf 133605092909203) (lf 139104664395965)) (node (lf 1204243) (lf 3691397142) (lf 136904298930377) (lf 85771570872336)) (node (lf 3959660571) (lf 139101174472885) (lf 6510313560) (lf 1523770)) (node (lf 100617059377319) (lf 6241755149) (lf 62129386946608) (lf 100617059377319))) (node (node (lf 95117487743115) (lf 132503030849681) (lf 14832804051) (lf 3211529)) (node (lf 14161436819) (lf 12953493657) (lf 50033282596890) (lf 100065759117336)) (node (lf 981870491076804746) (lf 178126521466952) (lf 57731273482279) (lf 123159127523406)) (node (lf 11879653543) (lf 43985767317518) (lf 134706483716307) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 11879686315) (lf 132505178595529) (lf 136905641320629)) (node (lf 96216999387271) (lf 102816619602099) (lf 14430134423) (lf 3277117)) (node (lf 5838659591) (lf 102816351084699) (lf 139103322218715) (lf 126454307012636)) (node (lf 180238) (lf 5436416071) (lf 132506789404841) (lf 138553095848026))) (node (node (lf 84122371432583) (lf 26391433494542) (lf 50033618231379) (lf 16712114393)) (node (lf 114908697059469) (lf 7852171285) (lf 53332287234073) (lf 3318163)) (node (lf 48380189523976) (lf 68723839311901) (lf 9298167940976811278492) (lf 126456051843126)) (node (lf 1008911880453030032) (lf 50033081294923) (lf 139104396091597) (lf 133057014022256))) (node (node (lf 5033517067) (lf 35737416572945) (lf 1089990970819895442) (lf 139104597278908)) (node (lf 5570224147) (lf 12282388631) (lf 8265118743802991411352) (lf 105562780467216)) (node (lf 6107127827) (lf 139100905971869) (lf 15101305041) (lf 113262583201856)) (node (lf 127004935774343) (lf 14832771277) (lf 132506789224625) (lf 127004935774343))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 16443449557) (lf 3211543)) (node (lf 86321931657363) (lf 16711688361) (lf 14698569883) (lf 117657945423896)) (node (lf 1286173) (lf 14228750536) (lf 128108608643239) (lf 133054732320846)) (node (lf 1450153) (lf 14027448463) (lf 134156727894226) (lf 1450153)))) (node (node (node (lf 9597689991) (lf 12685025453) (lf 132506252353741) (lf 139104933028021)) (node (lf 113811198697607) (lf 133602810945683) (lf 53332287348821) (lf 3227973)) (node (lf 118207768879251) (lf 102816283967642) (lf 121510733389981) (lf 136349911810076)) (node (lf 123705863938201) (lf 5436416009) (lf 136905372803273) (lf 133055940280416))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 50033618214931) (lf 68727329366077)) (node (lf 114910844559501) (lf 16443154611) (lf 119311441764505) (lf 3244397)) (node (lf 10268876937) (lf 106115557187741) (lf 1843407) (lf 136351656640566)) (node (lf 1482925) (lf 119860459298954) (lf 138554573168844) (lf 138554706460786))) (node (node (lf 10403045515) (lf 106114751783085) (lf 6241820755) (lf 3195139)) (node (lf 10403094675) (lf 12282405017) (lf 9150593986187708924056) (lf 123154966773776)) (node (lf 85232590957988797898440714) (lf 9298023808193998979228) (lf 15101206689) (lf 126456722931776)) (node (lf 127005875298439) (lf 14832738445) (lf 132506722107568) (lf 127005875298439))) (node (node (lf 1171471) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 3195173)) (node (lf 810733705035423890) (lf 1116998272919437480) (lf 53332555817037) (lf 1245208)) (node (lf 86322065875085) (lf 56630687948871) (lf 127558852821158) (lf 123159664394326)) (node (lf 15637749897) (lf 53331750412365) (lf 133605831098546) (lf 15637749897))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 62127843434513) (lf 68727329415221)) (node (lf 3154239499) (lf 1466419) (lf 48384350765126) (lf 3162407)) (node (lf 1677910023) (lf 1531963) (lf 68725718605853) (lf 100066027552796)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1908841) (lf 138552827412566))) (node (node (lf 11208351879) (lf 15906218125) (lf 132505178546321) (lf 1135043461982617780)) (node (lf 1187857) (lf 837769598330101906) (lf 53332287348761) (lf 3342663)) (node (lf 118209782145159) (lf 68723839311931) (lf 123709890863261) (lf 131953073193006)) (node (lf 123705863905425) (lf 13490512009) (lf 1080992019110232232) (lf 133056342933606))) (node (node (lf 900812294652502150) (lf 1450033) (lf 133605092925651) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 136904298930389) (lf 3187075)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 1843297) (lf 119859250413626)) (node (lf 56628540203047) (lf 6241787981) (lf 62129655578704) (lf 56628540203047))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 6241820693) (lf 3293443)) (node (lf 14161207443) (lf 12282306713) (lf 50583642456138) (lf 136349106503696)) (node (lf 120409073885339) (lf 532528) (lf 16242229475) (lf 138551351017536)) (node (lf 1384489) (lf 44535523106831) (lf 63779392733234) (lf 1384489)))) (node (node (node (lf 1006706695) (lf 1417261) (lf 101553901283135817486237712) (lf 13724936103172250435636)) (node (lf 5301985295) (lf 63225610002451) (lf 14564384979) (lf 3211569)) (node (lf 3691175955) (lf 32438948806682) (lf 53332555702301) (lf 117658213859356)) (node (lf 1745010702) (lf 963883583378350214) (lf 13282160193960348811304) (lf 131956025983066))) (node (node (lf 13356032135) (lf 26941189316623) (lf 8855446076609906966672) (lf 8121122904)) (node (lf 360314359609671692) (lf 7852171315) (lf 66526963769429) (lf 3162451)) (node (lf 963870385950048390) (lf 68723839311925) (lf 9298167940976811344076) (lf 117659958689846)) (node (lf 1008894837687255184) (lf 15638143177) (lf 68727060930637) (lf 1982578))) (node (node (lf 5033287691) (lf 62126769446959) (lf 133605361344659) (lf 139104127525053)) (node (lf 1543675923) (lf 3691298838) (lf 123709622395033) (lf 95667175669776)) (node (lf 6107144219) (lf 106115557073053) (lf 6510313552) (lf 131953878499386)) (node (lf 96218610196615) (lf 14027432139) (lf 132507057856721) (lf 96218610196615))) (node (node (lf 95118293049483) (lf 106114751766673) (lf 16443416787) (lf 3244301)) (node (lf 7748434236364146507923) (lf 16711688373) (lf 14832853203) (lf 102264782405656)) (node (lf 981886983818403986) (lf 1679561) (lf 57731273252903) (lf 126457662455886)) (node (lf 1384615) (lf 43985767284750) (lf 134706483716275) (lf 1384615)))) (node (node (node (lf 4764852231) (lf 12684992683) (lf 114912858284177) (lf 139104664576213)) (node (lf 113809185431687) (lf 133602945179827) (lf 14430036119) (lf 3350935)) (node (lf 5838921751) (lf 103366643826858) (lf 139103053766869) (lf 1277980)) (node (lf 1745010702) (lf 5973286983) (lf 136904835915977) (lf 126458870415456))) (node (node (lf 110510650499207) (lf 25841342136334) (lf 63227757764691) (lf 16712016089)) (node (lf 114908697059465) (lf 1482931) (lf 66526963769369) (lf 3342691)) (node (lf 84122774184073) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 1490998)) (node (lf 160532187676712) (lf 50033081278475) (lf 139104396091565) (lf 136355548954736))) (node (node (lf 9597722763) (lf 62126769446953) (lf 1089990970954113170) (lf 139104060407996)) (node (lf 3422773267) (lf 100617327796375) (lf 9150593986187843240088) (lf 113259361976336)) (node (lf 3959644171) (lf 139100905906333) (lf 15101304993) (lf 117660629778496)) (node (lf 100617059360903) (lf 15906513101) (lf 132506990739664) (lf 100617059360903))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 16443482325) (lf 3277079)) (node (lf 117108257235091) (lf 16711688345) (lf 990912328639266970) (lf 119856968712216)) (node (lf 414364153013288980) (lf 1630279) (lf 128108608413863) (lf 136353267253326)) (node (lf 15637815465) (lf 13893165199) (lf 134156727894194) (lf 15637815465)))) (node (node (node (lf 10134560903) (lf 11879686285) (lf 123709085556881) (lf 139104664330421)) (node (lf 927820697673220230) (lf 102816619585683) (lf 66526426882133) (lf 3260741)) (node (lf 100615582834823) (lf 1548349) (lf 139103053766813) (lf 138548935098396)) (node (lf 106113677893777) (lf 7047159881) (lf 136905372803241) (lf 136354475212896))) (node (node (lf 110512261177481) (lf 96768768688294) (lf 63227757748243) (lf 68727329235005)) (node (lf 114910844559497) (lf 1548469) (lf 123709622509769) (lf 3285391)) (node (lf 14563877013) (lf 139101174472891) (lf 1794263) (lf 138550679928886)) (node (lf 12081004712) (lf 119860593516682) (lf 131957301805228) (lf 138555109113976))) (node (node (lf 11476787339) (lf 97318524526737) (lf 6241853525) (lf 3219847)) (node (lf 12013707411) (lf 16711606453) (lf 1794139) (lf 126453501706256)) (node (lf 102814874558611) (lf 1581121) (lf 1013430876934635680) (lf 1572928)) (node (lf 819750800968704134) (lf 15906480269) (lf 1085497268139327664) (lf 819750800968704134))) (node (node (lf 1140973579) (lf 8855301943827497320616) (lf 1761367) (lf 3227941)) (node (lf 954862087250813074) (lf 1116998272919437464) (lf 68725987057755) (lf 131951596797976)) (node (lf 121508719763613) (lf 47834057990151) (lf 1044962122311188646) (lf 1753174)) (node (lf 1400875) (lf 62127843434573) (lf 2007157) (lf 1400875))))) (node (node (node (node (lf 1204363) (lf 102816082649227) (lf 53331750395921) (lf 68727597867093)) (node (lf 5301723147) (lf 32439284441139) (lf 48384350765078) (lf 3309863)) (node (lf 3691192343) (lf 33539064487963) (lf 68725987057749) (lf 102265050841116)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 66528037642343) (lf 123159932829786))) (node (node (lf 13355835527) (lf 8707709976289488486540) (lf 132506252353681) (lf 2039929)) (node (lf 26939175854093) (lf 1089971177462849682) (lf 66526426882121) (lf 3342667)) (node (lf 819738705199775878) (lf 68723570860077) (lf 139103322218653) (lf 102266795671606)) (node (lf 123708011454617) (lf 14564335817) (lf 1117020816129196200) (lf 136354877866086))) (node (node (lf 1138699) (lf 35737416622125) (lf 133605361361107) (lf 139104664527069)) (node (lf 7674638256168252850312) (lf 1499191) (lf 123709622493337) (lf 3219847)) (node (lf 1269787) (lf 139100906021021) (lf 53332555800657) (lf 123157785346106)) (node (lf 56628003266567) (lf 5436448781) (lf 62129655578672) (lf 56628003266567))) (node (node (lf 9887797121270329483274) (lf 106114751783057) (lf 7852433429) (lf 3326211)) (node (lf 12013756563) (lf 16711606441) (lf 50583642456090) (lf 138548129792016)) (node (lf 120409073868947) (lf 12953460897) (lf 1982691) (lf 117661569302606)) (node (lf 3288670217) (lf 43435743043599) (lf 63779392602162) (lf 3288670217)))) (node (node (node (lf 4764803079) (lf 4094042157) (lf 132505178595533) (lf 139104933028083)) (node (lf 96216999387275) (lf 11289668611578937106450) (lf 14564384967) (lf 3244337)) (node (lf 5838659603) (lf 103916399648939) (lf 68725987057693) (lf 119857237147676)) (node (lf 213014) (lf 1035941177416278150) (lf 136905372803303) (lf 133055537627226))) (node (node (lf 7305658333200028598407) (lf 26391433527334) (lf 8855446076609906933904) (lf 8121024600)) (node (lf 88520417992845) (lf 4094074901) (lf 53332287332377) (lf 3342675)) (node (lf 1253401) (lf 35738221912093) (lf 8265136760400524181660) (lf 119858981978166)) (node (lf 1008911880453062808) (lf 15638012041) (lf 68727060930605) (lf 2031736))) (node (node (lf 2885902347) (lf 62125695688721) (lf 981902380739747986) (lf 139104597410012)) (node (lf 1812111379) (lf 30239925518358) (lf 136904298930329) (lf 100065222246416)) (node (lf 50031738724379) (lf 139101174472877) (lf 6510280784) (lf 136351925076026)) (node (lf 127005338443943) (lf 14832738507) (lf 132507057856689) (lf 127005338443943))) (node (node (lf 112711552835723) (lf 132504104607917) (lf 14295916693) (lf 3227925)) (node (lf 10182981059645284720658) (lf 16711590041) (lf 14832853147) (lf 105563317338136)) (node (lf 981886983818403978) (lf 1745097) (lf 57181517430822) (lf 1687630)) (node (lf 11342766217) (lf 43435675926542) (lf 134706483585203) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 11611234445) (lf 132506252353743) (lf 139104664576181)) (node (lf 113811198713999) (lf 102816485367955) (lf 972895731106496662) (lf 3178821)) (node (lf 84023517546404981246148614) (lf 103366643826842) (lf 121510733455517) (lf 131951865233436)) (node (lf 88521223381137) (lf 5973352521) (lf 136904835915945) (lf 1835104))) (node (node (lf 110511187370119) (lf 97318524477583) (lf 63228026200147) (lf 136905574121688)) (node (lf 114909770817679) (lf 12685058227) (lf 123709622509781) (lf 3178857)) (node (lf 10805780631) (lf 106115557187765) (lf 1843419) (lf 131953610063926)) (node (lf 1417385) (lf 1486237360156401674) (lf 132507057627309) (lf 138554572243056))) (node (node (lf 10403029131) (lf 62126769446929) (lf 1744981) (lf 3162371)) (node (lf 5570256915) (lf 100617260679318) (lf 9150562459341049888920) (lf 117657408552976)) (node (lf 6107127819) (lf 7084401006900703232156) (lf 15101272273) (lf 119859653066816)) (node (lf 127005875364007) (lf 14027432077) (lf 132506990739632) (lf 127005875364007))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 14832803989) (lf 3244315)) (node (lf 99516339658901) (lf 16711491737) (lf 1810525) (lf 123155503644696)) (node (lf 414364153013288972) (lf 47834058006599) (lf 127008828350631) (lf 138552290541646)) (node (lf 1384585) (lf 936862535504150670) (lf 134156727763122) (lf 1384585)))) (node (node (node (lf 11208302727) (lf 15906250925) (lf 132505178579089) (lf 1135043461982863540)) (node (lf 927837190414786698) (lf 133603213631667) (lf 48934106603545) (lf 3293509)) (node (lf 118207768879239) (lf 35738222026805) (lf 139103322218709) (lf 100067235512366)) (node (lf 123705863938193) (lf 14027399367) (lf 132506789159081) (lf 138553498501216))) (node (node (lf 110512261243017) (lf 96768768688270) (lf 63228026183699) (lf 68727262249052)) (node (lf 6493974569610265067656) (lf 1482901) (lf 136903762043081) (lf 3277173)) (node (lf 10805780617) (lf 103916399665309) (lf 1794255) (lf 105565599039546)) (node (lf 1368103) (lf 1679437) (lf 138554371571884) (lf 1368103))) (node (node (lf 13624270987) (lf 132503030849709) (lf 7852466261) (lf 3227907)) (node (lf 14161191059) (lf 12953510057) (lf 51133398278219) (lf 1179664)) (node (lf 120407060603027) (lf 4362567728) (lf 1859683) (lf 131954281152576)) (node (lf 1035927981531660455) (lf 8707854109071898132620) (lf 1990771) (lf 1035927981531660455))) (node (node (lf 1140973575) (lf 8855301943827497320592) (lf 48934106587159) (lf 3260709)) (node (lf 954862087519248530) (lf 1116992775226982552) (lf 53332555816989) (lf 133051108442136)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 131955757547606)) (node (lf 1342097980676988938) (lf 53331750412361) (lf 68727597867123) (lf 1342097980676988938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8612782570e41 0x1c84366824d0da5 0x1c8620083e88d9b 0x1bf23dfc4b50df1) (w 0x1f063da8799096a 0x1e523e1c159031d 0xc5a3dfc7a70f7e 0x5643a347c5828e)) (q (w 0x130626083728f8f 0x16a23e4c1ed05ad 0x7c42d447cb8752 0x1f3e1b683ba8f9b) (w 0x1f46208841506e5 0x1aea3e9c3df06e5 0xdac2d8869b0d86 0x1aee0fe83188b63))) (q (q (w 0x1f5e11887d5828e 0xd923ecc29f0629 0x13fc38b47db849a 0x4543e147dd8f1a) (w 0x1f8619187168fbf 0x1f8e1b083230e1d 0x6423f2c40b0a9d 0xa8c00447e782b2)) (q (w 0xe8c2ba85a68fd3 0x1fb6192835e8fd7 0x1123f7c2c10c49 0xc743e247f1803e) (w 0x1fce08381928f8b 0x19423fac2b50549 0x6d23fbc2150432 0x1d9233fc6630cfe)))) (q (q (q (w 0x1fe63ab87590a26 0x19b633686c30cdd 0x15ea337c6c30d35 0x183c2fb47fb83ae) (w 0x198c34e836a8ffb 0x1d9419d87508cc7 0x1ffe17581bc8d3b 0x1a741a883470e7d)) (q (w 0x20062cd86368d3b 0xd34401c2f10379 0x201e1a581bc900b 0x20260ae81610011) (w 0x1a0c1b586690d41 0x148c28f83729017 0x195410f8368901b 0xbc43ff480f869e))) (q (q (w 0x130625d84c09023 0x5b2409c1d70479 0xc220b6c16f000e 0xf54327416f850a) (w 0x4b240ac3730c42 0x96c1b4481781c2 0xb5a40dc34f1033 0x14641b9481d83ae)) (q (w 0x1cb4251873a8a33 0xce4408481f8e62 0x208e12d81bc9043 0x1a0a412c69706d5) (w 0x90a334c1b50cd2 0xb44004868380b6 0x80418c831501ce 0x208e1308822904f))))) (q (q (q (q (w 0x6d2414c3370379 0xc5a32ec65d0cf6 0x18418a467b867a 0x814004482b862e) (w 0x20be30785f4905b 0x22418c0610011 0x75c1204833853a 0x20de3078636906b)) (q (w 0x160241cc5b30bb1 0xda241dc1cf0b26 0x6f41a7883d84de 0x1fae0f887ea907f) (w 0x90a420c1d70b01 0x10e43c4484383ae 0xc8c38e48458f4a 0x1a0c18c4847864a))) (q (q (w 0xae407f4683840e 0x1c440a687868573 0x212e103823e9093 0x17642eb83a90b4d) (w 0x1d240a58712909b 0xe9c1d685da8e27 0x1e7c2828786909f 0x6e417e48518e22)) (q (w 0x6ec17f42fd8602 0x92c1b24301836e 0xc6407382a690a7 0x2fa42bc31510ab) (w 0x16fa42cc05900ba 0x216e2ed85d707aa 0x169c2ed485d83f2 0x16fc1b683d510bf)))) (q (q (q (w 0xa1418a4861909a 0xad415e831690c7 0x219e0f981bc90cb 0x21a612082430402) (w 0xc5c18d82150411 0x21b6362865690d7 0x21be0da80010cf2 0x2438c4b50c59)) (q (w 0x82a32bc6590cae 0x90c12086598426 0x1aee18e86ba90e7 0x10a243ac41306e5) (w 0x21de2eb85d90752 0x194a43cc4750a5d 0x146243dc5fd063a 0x11cc31045198a2a))) (q (q (w 0x21fe10c820890fb 0x220610a821b047d 0x1882441c1eb047d 0x221632a864f0586) (w 0x1c8a443c34b0ca5 0x16442ea4889847e 0x223623a86549117 0x1ab634b86c50d59)) (q (w 0x18ba447c5ff0eed 0xcf432948918b0a 0x1c9412586e09127 0x2256114824d0e4b) (w 0x169a392c6cd0e49 0x225e2ea85d903ea 0x12de25b84bd06e5 0xc0a265c4cb06e5)))))) (q (q (q (q (q (w 0xb043114899836e 0x12ac316489b8c6e 0x194c11185bc913b 0x6dc13f489f8c9e) (w 0xad417c427f8502 0x18dc0fc85a48503 0x228e0f681e09143 0x1a5a452c2bd06d1)) (q (w 0x1a5e1b5800110da 0x192c436c2c30c49 0xcf419d8534914f 0xda40f982fe8a6b) (w 0x22ae21083729153 0xc6a456c29f05ad 0xce418c48af853e 0x202e40581b49163))) (q (q (w 0xdca459c4730c9d 0xdc4299403d807a 0x11d42f945318a62 0x168425f86368a67) (w 0x22d60fc86368b43 0x1c7e38f80810d9d 0x22de1e983db0185 0x17ea45cc109031d)) (q (w 0xb6441148bb853e 0x22fe1928308917b 0x1392460c5ff0c59 0xed434b48c389fa) (w 0xe7c2c048c58766 0x88c32748c78752 0x232e19983609193 0x233615d85ef0c41)))) (q (q (q (w 0x112467c3d90b7d 0x176a468c021074a 0x56427448d38b1e 0xdac33786aa91ab) (w 0x10ec21986968cdf 0x1334263837291af 0x9142c285da899b 0x132a46cc3650c5e)) (q (w 0x106c45544cb898a 0x175410f88ce9157 0x80c0de48db8bb6 0x7640e7800911bb) (w 0x2386041819091bf 0x18ba471c14b031d 0x112472c587096a 0x239e06480c50036))) (q (q (w 0x90a474c4fd09d1 0xa7c2fa48839106 0x23b620085c491d7 0x63a477c4ff0a95) (w 0xffc2a748f1822a 0x23d627e854a91e7 0x18da350c6a106d5 0x45424448f78b9a)) (q (w 0x160c01582d691f3 0x23f60f6857a91f7 0x1a6c1b548ff8b2e 0x15ec016838c8d37) (w 0x1f342c149018af2 0x163c31b47cd8af2 0x2416307864e9207 0x189234fc69f06d5))))) (q (q (q (q (w 0x241e2f985fb0576 0xb2a356c6ad06d5 0x3e423d4909822a 0x145628a864e9217) (w 0x243630a851f0c9d 0x1c82487c4fd0a99 0x163c2ea472186f6 0x1fc60f787f09223)) (q (w 0x1c9215cc0dd0571 0x11d4453472586ba 0x19963328000914f 0x2333c6670001) (w 0x197c000465b8cb6 0x633080008cbf 0x6d2330c6790369 0x1a040da46798cfa))) (q (q (w 0xdae34c836a836b 0x1a1233ec6c50d45 0x1b1c32d46818d8a 0xdae363836a8cb7) (w 0x19e232fc6c30cbd 0x1b0c34d46798d86 0x635e80008d0b 0x1a7a332c6b30cc9)) (q (w 0x1a5434446998d66 0x199e34a86668d13 0x217a34ac46d1199 0x225c2df821f036e) (w 0x1a7e16987f48d37 0xd82351c01f03c1 0xf642ec46b38646 0x16242c5880a8d7b)))) (q (q (q (w 0x162e03082088b13 0x1b0e18b806102d5 0x21aa362c16b062d 0x1a42363c00701d2) (w 0x534478485f8cca 0x23362d9889690d7 0x17ea299c46b0a65 0x16fa236c5f508da)) (q (w 0x16fe2ea85db043e 0x199a02cc0590301 0x244e0c98113021e 0x1f32198c3310cd1) (w 0x1844481491586ea 0xdf41bb8696922f 0x246e1a683689233 0x17da48ec0eb089d))) (q (q (w 0x199c35a491f8c4a 0x248e12283649243 0x199c35749258bb2 0x249e13781bc8d5f) (w 0x22e2494c4310bed 0x163c46d492b829a 0x24be19e8654925b 0x245a498c1150325)) (q (w 0x10fc46244c5898a 0xbb417981bc9267 0x24de07c8182926b 0x6f249cc0250011) (w 0xddc462493b84ea 0x121a49fc37d127b 0x6f24a0c4ab0212 0x1ae42c6494385be))))))) (q (q (q (q (q (q (w 0x24842b046b98cba 0x251608e81449243 0x202a4a3c3490379 0xda22d7c5af0b5a) (w 0x24f24a4c26f0672 0xdfa49ec019021e 0x227a4a5c6670d4a 0x163c480494d8c32)) (q (w 0x53428284e6929f 0x61406d80fc92a3 0x1ab422049538312 0x255620085488883) (w 0x255e294852b06e5 0x22ca4acc21b0ca9 0x9c40de48b388e2 0x22cc442495b84ee))) (q (q (w 0xe142c885789167 0x257e13c836892bb 0x17524b0c3850af1 0x175a4b1c3a3073e) (w 0x176a4b2c5d90752 0x11142f9496784f2 0x185c2fa49698c2a 0xf141e183e892d7)) (q (w 0x134008866692db 0x16fa4b7c3ed07d2 0x110a2dfc36d0b22 0x25c6242848901a6) (w 0x1442139c2730379 0xeda288c6850d62 0xede1f683e9009a 0x1ac62c183a30af5)))) (q (q (q (w 0x8224b9c33d0631 0xadc153497580c6 0x25e618d831912ef 0xc624bdc1ed0379) (w 0x46c004497d82c2 0xdec242497f823e 0x1b1e07586c69303 0x181c2d7825506bd)) (q (w 0x95632286430c12 0xd7e1fe85ad0b89 0x25ea1fec5fd0c59 0xd140de45ad857a) (w 0x21ee43d83609307 0x145c1b949858c5a 0x9e42ec49878a36 0x15e401681dc9313))) (q (q (w 0xad4154498b8af6 0x43c245498d85ae 0x166c1b9498f887a 0x12fc25c83729323) (w 0x12fe2ca85788973 0x24024b0c59512c1 0xdca4c9c5790742 0x226a264c4d10992)) (q (w 0xd824cac36f0b36 0xd043294997864a 0xea444d49998c36 0x199c353499b86de) (w 0xfb41db80870116 0xb5a1dbc37b131e 0xfe446946a7853a 0xcfc1498316933b))))) (q (q (q (q (w 0x26861aa8654933f 0x6f24d1c2e70379 0x84c13d49a58c36 0x16940dc862284f7) (w 0x10de21b89328b4b 0x1762311c3f90bb5 0x41c0c7493387f2 0x26a614f8316934f)) (q (w 0x26ae30982990bed 0x14ba4d6c071017d 0x183c4828651068e 0x26c62da8650935f) (w 0x26ce1b985b31209 0x24762f9891d0be9 0x197612c865d0d19 0x1a3604a80910011))) (q (q (w 0x178c2f482ad0c19 0x183630c8372855b 0xc5a4a6c94d06e5 0x52448949b581c6) (w 0x641bf41498322 0x190a1bfc487090a 0xd3c40349b78bfe 0x26e61b7852e900f)) (q (w 0x17ca4ddc1470321 0x26fe22289bd8c22 0x176a43ac40f10e9 0x7c02149c183e6) (w 0x2716151831a9387 0x153a14dc29b0bed 0xeb43e649c78946 0x16cc44249c98af2)))) (q (q (q (w 0x16d40de49cb86e2 0xe0e1c184be939b 0x16f225fc1eb03b9 0x170c1b249cf86e2) (w 0x121a4e8c54f0c5e 0x10e424249d38872 0x275e3f4831693ab 0xb2a4ecc10913a5)) (q (w 0x185c32949db820e 0x24ee137893a93bb 0x49a4efc5b51269 0x87c32849e18052) (w 0x182430385ae93c7 0x181e10982088b5f 0x152a304c14f09cd 0x12d447a49e58a1e))) (q (q (w 0x27a60fe823e93cf 0x6f24f5c2990379 0x27be1a189ed867e 0x19824f8c32d06c1) (w 0x19924f9c2470492 0xdca4fac15302ae 0x20e24fbc5250a42 0x9240da4839883e)) (q (w 0x59418c49f9848e 0x9411b84be93f7 0x11cc23485f2846f 0x27f60498240897f) (w 0x90a4ffc25f047d 0x194a441c88303c6 0x4240c94a01856e 0x28160e7857a9407)))))) (q (q (q (q (q (w 0x1362503c5ab1265 0x251a26ac4d506de 0x9b40de44d9869a 0x246e136891a928f) (w 0x622504c2a3062d 0x239a06dc18501b6 0x282e06481fb075e 0x283610d821f0ca9)) (q (w 0x17d2507c1f103c5 0x8f2508c2990c26 0xce44144a13839e 0xc6407383149053) (w 0x285e10d85d8942b 0x6040c1822100ed 0x286e0a681909433 0x169644d85a51141))) (q (q (w 0x160c50ec1bf0599 0x6dc12f884c943f 0xf361e684289443 0x288e10d82b706b5) (w 0x17ec2f982bb0549 0x289e10c81bc944b 0x21ca4bcc20712f1 0x211c3a54a2983aa)) (q (w 0x28b610c85d69457 0x15e42c181f103b9 0x1e3420c86d8945f 0x1602518c24d0496) (w 0x7044374a33875a 0xf6429741c1838e 0x179a0e3c6530ca2 0x9c2c14a358516)))) (q (q (q (w 0x129c2d74a37804a 0x28e62dc86548b5f 0x159a51dc2230379 0x89c0de4a3d8bbe) (w 0x290630788ea947f 0x1b52521c59b0ba9 0x172a522c08d0102 0x2340c94a47880a)) (q (w 0x292e08a84869493 0x29363a0814b0e15 0x24e2527c08d0ea5 0x24e611f823d00b6) (w 0x6f2528c3390379 0x285449c4a538402 0x295e1008a558632 0x195432884750c41))) (q (q (w 0x75408e82d694b3 0x17d423687ee94b7 0xc6c10a831694bb 0xad416882fa94bf) (w 0xe240174a6183da 0x2996358838c94c7 0xc52533c60f054d 0x7b411e4a69857a)) (q (w 0xd1442b4a6b83e6 0x29be235844e94db 0x2882446c88d0c41 0x220418c4a718b6a) (w 0x29d60de8a738402 0x6f22bfc5670afd 0xad45344a7785ee 0x2236446861e94d3))))) (q (q (q (q (w 0x29e6201840b0ee1 0x29ee27e84ff0e39 0xb9453ec2db0379 0x1c6c25a86e894ff) (w 0x1e4425a86f49503 0x2a1645585da9507 0x1c1a543c42f0fa5 0x6f2544c74709fe)) (q (w 0x22d417c4a8b8686 0x2a3e0ea82d6951b 0xc5a548c0270011 0x6f2549c865054e) (w 0x1e4a54ac2df05b2 0x2a5e53d870f0a1e 0x1b8a447c88f0ee5 0x1bea54cc6e70bfe))) (q (q (w 0x84c0de4a9b896a 0x194254fc1f3153b 0xdec3954aa18c1e 0x2a961048a689547) (w 0x194c32883d90b79 0x902554c2c1154f 0x21944bd4aab83da 0x2ab6411824092f7)) (q (w 0x2142494c5fd1251 0x3a42fb4851952e 0xcdc5544aaf9412 0x29be2788a6e9553) (w 0x2ac629b8539089d 0x28dc559c1d90481 0x2ade0e689fc956b 0x8041038009037a)))) (q (q (q (w 0x2aee04780089573 0x2ae411f8abd8126 0x2afe049823a9573 0x2b0620e842306e5) (w 0x2b0e01180290481 0x994562c25f0379 0x203428c852e958f 0x2b2623a895707a6)) (q (w 0x10b6216836d085d 0x10a2217c4a30c59 0x87c11e4acb86e2 0x10042a64acd8432) (w 0x90402e820a959f 0x7b40db8a6b15a3 0x161c2e34ad383e6 0xec0a24ad5849a))) (q (q (w 0x27ee1a389fa95af 0x16fe1b788ab0b7d 0x2b263288ac90ca9 0x194256cc58f0bad) (w 0x219256dc61b0682 0x7cc2ee4add8b16 0x2b86212837295bf 0x194a571c8ab0b49)) (q (w 0xeb42d44ae586a6 0x1bb21d6c63503f2 0x1bda573c74f0956 0x1e72574c4a30956) (w 0x2ba65748701094a 0x2bae3bd84b50de5 0xaec2f780eb0551 0xdbc1b8842a95db)))))))) (q (q (q (q (q (q (q (w 0x2ba4575878295df 0x1bc4252876695d3 0x2bc6091800895d7 0x1df43cb84a50df5) (w 0x2bd61a781bc95e7 0x2bde120805d0479 0x195402b83dd00ed 0x291257cc1830312)) (q (w 0x90257dc417084e 0x216a57ec1f503e2 0x100c36f4aff8b3a 0x158c0e781bc9603) (w 0x9ce13682729607 0x2c1635080850ccd 0xd8a583c61d06e5 0xdc42694b098646))) (q (q (w 0x185428a4b0b86da 0x290e2098a428a2b 0x2aa2547c125151d 0x6dc57f4aa98376) (w 0x27c00180a095ff 0x4a4002812a813f 0x4a61518aae8143 0x16f2095c00712f1)) (q (w 0x18942fa49798432 0x7544c64aaf88da 0x1ddc20186e6961b 0x1b2c201870a961f) (w 0x2bdc10c820a9623 0xd3454a4b13847a 0x72c4264b1586d2 0x2b4411e4b1783ae)))) (q (q (q (w 0x2c6e16e89a29633 0x24e258ec2030011 0x18449c48319062 0x15ec35885a8963f) (w 0x1ea42c387bc9643 0x2c8e1a78a948f53 0x2c9636d84050ed5 0x1ee2593c0990011)) (q (w 0x1eba594c7a50b0e 0x160a595c7a10b0e 0x274c3bd4a6594ca 0x6f2596c79b0f0e) (w 0xfe434d4b2f8576 0x2cc627e87648d37 0x1762599c0e102d5 0xebc0224b359626))) (q (q (w 0x106420b81ac966f 0x2ce61ee8078882f 0x2259dc0970185 0x162c18b4b3d82ba) (w 0x1b1c102816a8b17 0x297259fc317062a 0x2cfc2fb4b41853e 0x16d432a4b3f853e)) (q (w 0x16d444689b09687 0x2d1e10c8314968b 0x2a5225bc525096d 0x1eba5a4c36904da) (w 0xa4c0de4b4b8bfe 0x1a4e33f8692969b 0xfda5a7c5870c55 0x4143334b518aee))))) (q (q (q (q (w 0x2d4e135823e820b 0xc6c18c83431699 0x2ae61318ab896ab 0x2d5e2b182c10be9) (w 0x2bc25acc4ab13a5 0x13c42274af1951e 0x29644e7862096b7 0xe2c2c049cf954e)) (q (w 0xb044e74b5d8ac6 0xc6c02d888096bf 0x86c57b4b61862a 0x2d961a0898296c7) (w 0x273c5b3c21f14b1 0x2dae003820896d3 0x24a627389290c85 0x6f25b6c28b0595))) (q (q (w 0xc5a5b7ca6914d6 0x14fc1c64b718682 0x1b1c2fb4b738a7a 0x232646486528d8f) (w 0x1da25bac2011429 0x1c3a5bbc53d0a82 0x6443f38b798296 0x2df60a5871496f7)) (q (w 0x2de25bfc41f06e5 0xcf418a4b7982b2 0x2e0e19e86509703 0x245c2c1e315ed) (w 0x175c31889b0970f 0x277c49a834f04de 0x2e26145874a93bf 0x2e2e08a81070de5)))) (q (q (q (w 0x1c525c6c2c10379 0x15c03b4b8f89fe 0x1eba5c8c1890306 0x8fa5c9c6fb096a) (w 0x2e5600180250416 0x1cd25cbc14d0e0d 0x4243a14b99859a 0x4243964b9b8dda)) (q (w 0x176a5c5cb8b0dd6 0x2341f74b9d8832 0x4541664b9f86f6 0x2e8e0f582429743) (w 0xd8a4b5c29912d5 0x2343b54ba5849a 0x2ea60408192974f 0x2eae29e81150ef5))) (q (q (w 0x10a51ac4391469 0x28fa5d6c3ab016a 0x1e8251fc05d00aa 0x1d7a5d7c3ed06f6) (w 0x1e82366c8950d9a 0x2ec61198735038a 0xda25d9c1f304f9 0x2ede0d48bb584ce)) (q (w 0x2ee618a82d10479 0x17da5ddc2ef14ed 0x9b41b44bbd853e 0x2f061bd83ec977f) (w 0x2b3244cc1bb1131 0x7341204bc383ae 0x5640408190839b 0x2f1e2838698978b)))))) (q (q (q (q (q (w 0x6f2198c32d0661 0x1a825e4c25d04c6 0x23ca5e5c50b0a0e 0x142c5e348f38962) (w 0x2f3614b8316978f 0x2c825e7c0170391 0x2d825e8c57b15fa 0x18ec2e34b61840e)) (q (w 0xf242d845c78c56 0x16c6047884a8793 0x299231dc099047d 0x143c386484b946e) (w 0x2f5604d887297a7 0x195a5ebc1d50481 0x109c2ec4bd982aa 0x2f7612b8a4697b7))) (q (q (w 0x2f7e2fd846d089d 0x22aa5f0c1eb03c5 0x1ec4f44be3898a 0x2016402836893d3) (w 0x20125f2c07b0481 0x2b44509480585d6 0x2f9e0df823c95a3 0x195a5f4c40b121d)) (q (w 0xe5c34b4beb8222 0x19544b2895697db 0xeac2ed4bef8b6a 0xc32c4bf1875e) (w 0x283e0128a0e8cb3 0x18da5f9c60f0ca5 0x6fc5894bf58c8e 0x2f660a88bd897ef)))) (q (q (q (w 0x15225f5c10d17d5 0x13f432145498962 0x222e463888a97f3 0x2fee04480850cc9) (w 0x194a5fec0eb0549 0xbc44934bff8c2a 0x5644944c0186d2 0x300e0ac816f09fa)) (q (w 0x17642ed85b71321 0x2b8620f8ae09323 0x237411f4c059322 0x301e03880c491bb) (w 0x1942604c3f30481 0x152a605c2c1057a 0x10942ed4c0d89ee 0x24dc1b94c0f8b22))) (q (q (w 0x304604687e6926f 0x1c72609c59f06e5 0x1d5a60ac7190bfe 0x128c3d74c1791ea) (w 0xa4642f82909833 0x292a42fcba10e5d 0x2e8439e4c1b89c2 0x1e4242fc85f09fa)) (q (w 0x152a60ec7bd09fa 0x24c242fc1bf10be 0x2abc3d64c1f8106 0x308e18e83609843) (w 0xa141644c25862e 0x1d7412081bf184a 0x23c439a4c278e6a 0x309c0b2885e9853))))) (q (q (q (q (w 0x217e0d88c190482 0x152c27e89310e5d 0x24c439a4c2780f6 0x30b6498872a9857) (w 0x309c29f854f0806 0x24c439e4c2780f6 0x1dd2613c07b184e 0x207a617c7910a7e)) (q (w 0x217c03d8c271262 0x204615485f88fa 0xd8c35d8230984f 0x30c6201854e8d77) (w 0x24c2619c0811261 0x309c3914c35948a 0x10e42f3485f90be 0x305e1b28c16984f))) (q (q (w 0x14fc1b28c310ea5 0x1d9260bc245182e 0x305e1228c1706ca 0x1a84333815311e1) (w 0x1e4427e854d080e 0x1f403f87750a7e 0x207c3de89310106 0x305c25184a10936)) (q (w 0x25f203fc47d10be 0xa14612485f840e 0x45447882cb028e 0x1fe03f86d30d9e) (w 0x594121809b0a85 0x8044138b5503aa 0x85c0c3497d8686 0x26ec1a18b55182f)))) (q (q (q (w 0x6f44be87230102 0x1dd24bec47d0362 0x152c2a684a30806 0xb9409c897c986f) (w 0x1fe36f807f05b6 0xc5c18d821506b5 0x197c33b815a86b7 0x21ac0468c2e82b7)) (q (w 0xa7c3d6465f9262 0x25f633289f88cef 0x88c617c2190631 0x128c4f287149873) (w 0x30ee432835a93cb 0x1c6a4f2c9e50f61 0x1d8c61ec7bd1196 0x1e5c03f819713ca))) (q (q (w 0x6000867080ff 0x8b4338c2410e45 0x8b6122807b037e 0x1b6206ac0d50521) (w 0xa460408a450a7e 0x1cd2559c09b1565 0x51c0c74c3f822a 0x94e12983649883)) (q (w 0x94c350833106c1 0x1534250849b080e 0x243a621c4fd11ea 0x644367872f0152) (w 0x51c0c7811506ca 0x85c0de40a982ca 0x2a45458319030e 0x2a2e60b83188153))))))) (q (q (q (q (q (q (w 0xbbc17b81390151 0xcd2054c19700fe 0x2a43d843358d26 0x1c2a054c07f05d2) (w 0x232c38246938666 0x1eaa622c8f1182f 0x30143b78c47959e 0x23c43824c498426)) (q (w 0x2a40a38c449897 0x29cc3914c458f62 0x313e046876e989b 0xa144844c518e46) (w 0xbbc1ad8c538e6a 0x2a662280a900fe 0x1c52622c8510a99 0x9c46024c558666))) (q (q (w 0x1fc17480a8980b 0x26c121407f8eba 0x315e12583628153 0x1b2a03fc07f0f2d) (w 0x4545244c59829a 0x3176148893098b7 0x1b9262fc81f0a95 0x30de61b854b0946)) (q (w 0x318638d8b11138d 0x143c3de8b0f138d 0x14fc61bcc3718c2 0x318e148819298c3) (w 0x1b7a632c86b0e29 0x128c2a54a7994f2 0x317c632879118cf 0x3184428847d18d3)))) (q (q (q (w 0x31860d1819905ea 0x153c0c9848107d9 0x31b61708c6098d7 0x128c3da407f80fe) (w 0x31be2a6854b0816 0x160203fc07f0f2d 0x2043914c718b2e 0x31d6116893098e7)) (q (w 0x31de0be8179062d 0x31dc1ad84ef0a61 0xd6e03f82ef18a6 0x13dc23e890918bd) (w 0xd6e1ad828500fe 0x30ea62fc9e50f5d 0xd6c63b853109de 0x1eba1adc2e900fe))) (q (q (w 0xd6c03f84f718ce 0x1da203fc79718da 0x152c2a784fd0806 0x167413b85da86b7) (w 0x97411f4c3b8832 0x42c37d4c678402 0x31e60848a4898db 0x31ee13181cb0481)) (q (w 0x5e44cc8bf3054d 0x1cba63ec34702ba 0x31fe3918c5d98ba 0x64c0408c270dc5) (w 0x1c8c3fb85fd0c1e 0x1eb2640c28514ee 0xfe42a64c838c1e 0x6f410f80c3190b))))) (q (q (q (q (w 0x15c45a84f7027e 0x183c5f98aa10122 0x31f415381b102d6 0xbbc29f831101ce) (w 0x30fc6404c8780fe 0x8645b54c8185de 0x2dae5f98655054e 0x31fa644c40b0a99)) (q (w 0xd1c0cb83191902 0x320629f878a98ff 0x22438c88d70bcd 0x63c0c9814d02ae) (w 0x11fc2f387388e33 0x1c8c6408719022a 0x14bc1df860f0bfa 0x186429f82190caa))) (q (q (w 0xa1418c81bd0fee 0x14fc63e8c7e8e33 0xd14643871898fb 0x128463e82f7037a) (w 0x1c6624c807f05de 0x247263ec1471851 0x303432a4c7f8c1e 0xc645dd8c878432)) (q (w 0xd145dd4c8b80fe 0x31f403f8c8b191b 0x30cc36d47198e32 0x23c2645c731032e) (w 0x1c643988c8b1092 0x195238cc7230a7e 0x31dc18a882b10fe 0x11fc2734849868e)))) (q (q (q (w 0x19540c784f710ff 0xbdc0de8c810432 0xbbc18b8315028e 0x183c45a81bc9917) (w 0x322c1a28a76991f 0x321c3cb4c8b85de 0xc5417782f7037a 0x1fc38c8c8b191a)) (q (w 0x321e2da85d88e33 0x1c62645c9831055 0x714119471985d2 0x324e2a0877c9923) (w 0x21464acbeb1049 0x13a450d84590782 0x15342a5839709ce 0x325e0a684ff031e))) (q (q (w 0x11641e080891609 0x139c2748a1b087e 0x13fc2a6854b072e 0x196c339443f829a) (w 0x1c646494673822e 0x2c161fe86528e33 0x128c649c54b09ee 0x326e1a387af1933)) (q (w 0x32763d6843f0e29 0x326c14f87231902 0x326e38c807f18a6 0x327e1b2822d0325) (w 0x2e8463acc7506c9 0x328e39787571943 0x328c652cc650e69 0x326c03f853f1092)))))) (q (q (q (q (q (w 0x2d1e1a28b469093 0x21fe2a5887f031d 0x152c0c784e1090d 0x329e5a38a7e9947) (w 0x260c654c3fd0ca1 0x329c25182e505b6 0x1c6464d88490f5e 0x15043be879700fe)) (q (w 0x26645b583168e33 0x27ec28e834702ca 0x13bc18c48498362 0x2eec1a282191192) (w 0x86442a49838c1e 0x82450a48558376 0x2a9c30d82a7000e 0x3ac27a485590aa))) (q (q (w 0x19342de82a707a2 0x21541a283410622 0xf442da8bba87a3 0x11f42a1807f1306) (w 0x21566468aa087a3 0xc6427b84751891 0x260e1a286550ca2 0x2eea5b5c4010edd)) (q (w 0x215415381671306 0x150c42483d115b6 0xf4638c807f08fa 0x29da2c5c58b0629) (w 0x1fc5a3858b0682 0x13bc18b485587a2 0x23461549838caa 0x167413b85d69893)))) (q (q (q (w 0xd145d287ab037a 0x215456d8983063a 0x11f42a1884907a2 0x1d7438c807f0e46) (w 0xd1461743d18f2e 0x11f438c85429093 0x2d0e1a28b4290ab 0x6f2268c4d10a31)) (q (w 0x25d427a4c2f85de 0xc5c32a86951092 0x14741a381650ca6 0x327c166497593f6) (w 0x326e650872a93f7 0x197e39d865f0e35 0x21ee277887b085e 0xa1448487db0e6d))) (q (q (w 0x21ee43d8c23062e 0x13d264fc59f0bb5 0x188a655c6530d2a 0x303465546238b0a) (w 0x26ec18c820900c6 0x128c391858b011a 0x21ec2da87af1846 0x18e4ba87231936)) (q (w 0x197c2518c231951 0x18e4ba872300c6 0x18c3a98c5b0e51 0x316c39840638e46) (w 0xf4442a80630ed6 0x18e391807f0e32 0x212452c43d185d2 0x212618b81bd053e))))) (q (q (q (q (w 0xb9416d81bd068a 0x1f6c217876290f7 0x2b543ca49758f56 0x25d43ac879d0f32) (w 0x1f6416885671642 0x17f42d58219168e 0x13bc32986551686 0xb6c5b28849037a)) (q (w 0x18c1e8885505ca 0x1d5a031c07f0e46 0x13f43c643d1921e 0x13f436c48558f6e) (w 0x11e415c49758dce 0x326e42986d495ab 0x29e42a64ca98ea6 0x1c8c52289ba9957))) (q (q (w 0x17641e98428995b 0x61c6558caf92ca 0x30e418c8213042e 0x2a2a656c343195a) (w 0x32b427b8191028e 0x2a2e3918a450686 0x1d64656c8530db5 0x1c8c38c8a8b1963)) (q (w 0x1c32545c1b10272 0x32ce3aa87851196 0x32d638b83330f6d 0x32de061805b02d5) (w 0x176410c8225142a 0xc7412283f9196a 0xd843ed83650a9a 0x1c2464b87289973)))) (q (q (q (w 0x32e665c8cbb8eae 0x153465a82451265 0x24ce1b087db06ca 0x32f638b814d0f19) (w 0x14f465c8c391265 0x1c2265cc7231966 0x1d5c5278cbf9436 0x32cc29e88511972)) (q (w 0x232c3884cb98e46 0x65c65c879f0eb2 0x18c38c813f1516 0x17642d5863e9517) (w 0x2eea65cc54d07f2 0xe3c24b4a8b9516 0x330e34c89f89983 0xd841b284ad065a))) (q (q (w 0xfec37286d911ea 0x33162a6840307fe 0x331666288530dcd 0x1d5c3698403121d) (w 0x214c4ba4cc78eca 0x32a46638cc51993 0x214c36b4cb19962 0x32c6658853d0eaa)) (q (w 0x1ddc3a988cb0e15 0x331e465870e998b 0x330a665cc970e35 0xcb425684b107f6) (w 0xd941b088f5121e 0x305e60b8cc71996 0x305c3c98a1b0e39 0x14f46628cbb011a))))))))) (q (q (q (q (q (q (q (q (w 0x32c40cb87971966 0x1c8c03187191516 0x305e031877c9517 0x32c639188530dbd) (w 0x100c2a64cb38eba 0x330e27183ea9977 0x33162ec841f0a5d 0x26c42da82710c32)) (q (w 0x1f6c3ae4cc79686 0x331c666c7ab1997 0x1a82663c53d1776 0x642284c50d0a12) (w 0x3312667c08d197a 0x26c42da8b4308ea 0x28540b54cc584e2 0xd82668c2090632))) (q (q (w 0x11c32b86610656 0xb2c086811119a2 0x91c124858b050a 0x3314391871506ca) (w 0x1f6c66787350a7a 0x19863ae87230a7a 0x1d72668c4ad1049 0x335618e8cd386c2)) (q (w 0x1df43b786618cc2 0x1c645458cb3032e 0x2a2e174806380c6 0x8d2659c8530dc9) (w 0x1f6445681fd037e 0x335c54c8cb899af 0x92c3738361063a 0x4841b282450e4a)))) (q (q (q (w 0x14f46648723148a 0x32b43918cb30e46 0x326c3914a998e46 0x32e60908cd6995b) (w 0x19a42c286030c55 0xfe41fd86a10bb6 0x152c2a684ad0962 0x91c12582490dc6)) (q (w 0x32e46558365048a 0x19a63918a45195a 0xd940de85b50e49 0x13dc32a82e505b6) (w 0x32cc3cb83470cd2 0x6c454580631532 0x19a63918719182e 0xfb21e8c53d07a1))) (q (q (w 0x329c34a849706ea 0x13dc24c86550ca6 0x1d9434e854d0a9e 0x1d4c369840307a2) (w 0x6c452286690eb2 0x2a2c3918719060a 0xf460318c170242 0x19a638588cb0eed)) (q (w 0x1a563c88a1b0e35 0x1e4a54ccc231971 0x24ca656c70f1196 0xccc60a863f0b56) (w 0x10fc3dd493386c2 0x1eee65689330e3a 0x1e7c3888333136d 0x1a5454c87bb0f36))))) (q (q (q (q (w 0x19a429e8851011a 0x84c45b88788cd3 0x1f6432a865100f6 0x29fc09f83451972) (w 0x10fc3b9829f194e 0x1c8c3b58b770e16 0x29fa34ac53d032e 0x5c11a47bb868a)) (q (w 0x55c18c866703fa 0x644350814701a2 0x64c25684b107f6 0x1eec046854b0a9a) (w 0x2d0c53f47bb8f16 0x13dc1b2824d0f1a 0xfba43cc53d0f76 0x138c35086670032))) (q (q (w 0x64447980d102ae 0x21e427d84f90326 0x6629e808d0f76 0x643888a1b0f0d) (w 0x1c8c29e808d0f5e 0x1c8c38c86690d2a 0x65c0318c171516 0x315a00cc75d07a2)) (q (w 0x13f43d84063864a 0x19a60ac887e87a3 0x1a563688c430ea1 0x1b4238cc53f18b9) (w 0x1c7c04081150f86 0x1f9c3a5471f8e46 0x1c8c38c871f0f77 0x22de00c88798efa)))) (q (q (q (w 0x1c9c3a28c970e0d 0x2a2e08a88e29267 0x312a54cc72f0e1e 0x2a64334815909fe) (w 0x2a6629f87231266 0x1cc43c387df0e8d 0x2a6629f877d1532 0x22de00c88b7032e)) (q (w 0x1d0436a80630eed 0x305e4988726982b 0x316c36780630e79 0x1df45228c15182e) (w 0x305661a873480c7 0x45460bca490edd 0x22dc3918c358e6a 0x643a548b78efa))) (q (q (w 0x1c1c0a6887e9887 0x152c1ff85089897 0x19a2284c1490a9e 0x2041488c5792ea) (w 0x315e62b86d88523 0x19a262ec24b0dbd 0xba445b4b8f971e 0x1ddc5878c6a916f)) (q (w 0x2df40c84ca7864a 0x1da40a7870a96fb 0xc943f387929967 0x315c148824b06c6) (w 0x2a5c3348cac8523 0x1b7a62bc291032e 0xc746494cb9978a 0xd8c3c884a31993)))))) (q (q (q (q (q (w 0x17f421787ae99b3 0x13dc1b1831d0ca6 0x27e266cccd90cd2 0x8ac5fd830b063e) (w 0x5640c7810f0fce 0x336666c824b0db2 0x33640cb8b8f1901 0x1df43918c4318ae)) (q (w 0x1f9a5c7c53f116e 0xc943f6830b0456 0x2e3c3cb4c4382b2 0x315e61886d0971f) (w 0x315c0cb85090e0d 0x1d3c3a084a3011a 0x329c1b145098efa 0x100c6354c57948a))) (q (q (w 0x17f421786e50eea 0xd8c522831d0ca6 0x6c462e8c570a3a 0x2e3c28485430efa) (w 0x315e00c8723116e 0x65c5becc4f16f9 0x64391850918ae 0x14263cb8b8f116e)) (q (w 0x1d7245bc1eb0bad 0x150464d45098a12 0x214c60886d8971f 0x1c8c3a5853d171e) (w 0x2fb25c7c5090032 0x152c23080cd078e 0x5d40bb87c30a9a 0x32cc385832309fe)))) (q (q (q (w 0x224046808516ee 0x14f45bd853d0a82 0x142400c874b0e46 0x1d743cb8b8f032e) (w 0x1de408a872e8033 0x2265a381bc810b 0x63c117831d0fa9 0x9c460340cd86c6)) (q (w 0x106461d8c2f078f 0x31d406644618e6e 0x33639a8723049a 0x1ec0668ca108c1) (w 0x162a066cc3f0326 0x3343be44618532 0x14260a68714819b 0x1f5639a8c651901))) (q (q (w 0x1df46588019019a 0x63c60d854a819b 0x2e3e6408c19022a 0x235c333810f090d) (w 0x17f431483990d42 0x13dc27d84f90ca6 0x6440ab854b0a9e 0x1cd25f6c1930226)) (q (w 0x13a2066c0cd171e 0x2e3e27d854d0782 0xcb44fc89f50321 0x1df24fac36106ca) (w 0xba4066c76f019a 0x306e1028318980f 0x298a61dc2e50379 0xcc08e809503b6))))) (q (q (q (q (w 0x315e01c81bc94c7 0x2f7c0048a630ac5 0x5740b0853f053e 0x28c448787b694c7) (w 0x91406383f90832 0x2401983650fb6 0x14fc0a3819100f6 0x1eaa518c15d02c2)) (q (w 0x2d345a28c658fb6 0xb9416d8a590112 0x28c65318a31068e 0x2d52531c0710309) (w 0x23d2416c1b7105a 0xfc40634c758946 0x326e0198095005e 0xb4c64d882d0379))) (q (q (w 0x91418b829d05a2 0xb941b08365063a 0x27e41b2482d933e 0x28c44164c9b8d32) (w 0x140b5482d8e46 0x317c3be4a318006 0x32c40668c07105a 0x10fc3c04c5f8032)) (q (w 0x308c3ec443f8e1a 0x32b443f843e8f03 0x1843c0443f952e 0xd843ed8cb48f03) (w 0x32b603d8190994f 0xdc41dd8c8507ee 0x228c5de85770fde 0x5ac08c86a701d2)))) (q (q (q (w 0x2a5c21f8b410f02 0x14fc51881470e46 0xf3c03d8b50887f 0x335c45188bb0822) (w 0x46435380e90a5e 0x2d1c30a816b0caa 0x1c8c14f8b3f1916 0xb6c0de83451462)) (q (w 0x1f723c0c2e50a7e 0x3141fc854d0fb6 0x89414e816b0122 0x1e0452c8b69168e) (w 0xb6c0de8345198a 0x14fc391843f05ca 0x32c40668c07105a 0x21ec62f443f8032))) (q (q (w 0x3360668c07087e 0x1dba21fc3f90191 0x85c0bf40cd819a 0x306a3c0c3430632) (w 0x2594655482d8686 0x84c0c284f7130e 0xd0c61c8319042e 0x312439148a382ca)) (q (w 0x107c4c3893692cb 0x9343bf85db084a 0x1df220fc16506ca 0x30ea49bc0cd12ca) (w 0x24dc0b2899f1146 0x3341f085430032 0x3241fc8c6a9147 0x23403887810276))))))) (q (q (q (q (q (q (w 0xd9412281bd0e46 0x25961728165133e 0x32420f83a9130d 0x1e0410981850276) (w 0x6f45aa834300e2 0x267c451896505ca 0x1c8c00c8165126e 0x107e06683e10a86)) (q (w 0x228e391808d1375 0x30f24b2c2e9126d 0x21ec20f896513ca 0x24dc06689651146) (w 0x140b840cd8efa 0x10641e3441f8006 0x19be337840c878f 0x1c8c38c871f0321))) (q (q (w 0xd8418e82268e3f 0x24de03889230b76 0x18449180c50822 0x25961e3807102e2) (w 0x6244cfc4f70a99 0x3141fc8937042a 0xf1e1e380711246 0x104449bc9230189)) (q (w 0x1c44b280f3078e 0xbdc177871f037a 0x150c656877d028e 0xf1e0a380cd0032) (w 0xf1c29f88f10e55 0x1a521e3c77d028e 0x1c8c38c871f02b2 0xf3c03280088d2b)))) (q (q (q (w 0x5fc0c280f90a5a 0x31401982130436 0xf3e34680710182 0xf3c0798c2302fd) (w 0x6021e7c0710a7e 0x3e41b9468d933e 0xfe420a84110d1a 0x1c9a1e7c071079e)) (q (w 0xf3c53b468d82b2 0x3343be80190d2a 0x265c3bb43cf85de 0x3341e383cf0e82) (w 0x5c40488936878f 0x132456b40918a7e 0x3cc06d852b12ae 0x25321e7c07106aa))) (q (q (w 0x24420a841112ae 0x205c43c83cf00e2 0x2fba048c53f083e 0x29dc1aa809104e2) (w 0x322048c87905de 0x255c20a803b1246 0x2eec1aa8071030a 0x298a048c8790122)) (q (w 0x31045dd841186aa 0x1cac28e8c15022a 0x641e380910a86 0x246066877d0e46) (w 0x308c0c243c79146 0x265c3a6441580e2 0x145c5678c050f6e 0xf842a1841509ee))))) (q (q (q (q (w 0x6403183c71776 0x33404883e10e46 0x228c2088a7680c7 0x18c28e8c1505de) (w 0x6404883e10a86 0x602031c77d0e46 0x28e2048c51701f2 0x60a1e3c3550a56)) (q (w 0x18a20ac0f706a6 0x30d40668a9905d2 0x18e174877d0e46 0x145e3be8ca10e69) (w 0x1d3a34acb2f0ca5 0x1c7e3a8874518ea 0x1e443de84fd0cd1 0x21e64cb8792902f))) (q (q (w 0x23d43db88911739 0xd94122824d10f2 0x1c7c14888170946 0x2fec5f642918a7e) (w 0xaac54489f906a6 0x17642da81bd0a96 0x1d34368841905ca 0xd94122824d0496)) (q (w 0x1d3c2518ca3021e 0x1c8c148853f0e8a 0x8ac664830a90f3 0x32040ac87e706ca) (w 0xa4443c87af0946 0x18c28b877d0e46 0x118c288422b819a 0x31ac2a5862d07f6)))) (q (q (q (w 0xc8c19288f30946 0x1dbc1b0808d09ba 0x8ac2a1874b0f5e 0x1c8c066877d00c6) (w 0x3362a0876e80c7 0x51c35d422b80c6 0x145e04682918322 0xe4c1c046bb8e46)) (q (w 0x8d41f783eb038a 0x56c35281fd00a2 0xc7419983310632 0xcc60a3830508fa) (w 0x434088819106c2 0xfaa1c0c08d0326 0x7140288789133a 0x7f40b9823502b6))) (q (q (w 0x1cbc1828319198e 0x64464681470a7a 0xe0408681110f26 0x1cbc3c686d90326) (w 0x1c8c04680630a7a 0x8d400b897c8703 0x55c0a9831903fa 0xc741968191028e)) (q (w 0x1a96046819306c2 0x6f43fb83cf14cd 0x1edc65e82ef05ee 0x167461743cf8d9a) (w 0x21e62ec85db1872 0xf3a451ccc30a99 0xc5c0a3824510f2 0x51c080853d0632)))))) (q (q (q (q (q (w 0x64445183f91846 0x1c8c126808d0326 0x93412283810d4a 0x8ac35d82490496) (w 0x66391801900c6 0x62115c53d0f15 0x2d3200cc7af05d2 0x19ca1c0c5d91872)) (q (w 0xc640fe8235002e 0x6440a3815702a6 0x19ce5f78cc4879f 0x5cc0ad80470411) (w 0xc643c986730cc2 0x4440c881470662 0xd844fd831d021a 0x1cbc391808d060a))) (q (q (w 0x1e3412586d90a7a 0x145c1228249049a 0x18c39180cd0a7a 0xac44fa8334808f) (w 0x1ada0adc08d0c56 0x7140ad858d17d6 0x55c18c81fd046a 0x286c0c888f3028e)) (q (w 0x23418289fb0222 0x9341238249063a 0x18c066804706ca 0xd8439a80190e46) (w 0x1e4c196867e808f 0x5c08b887b0cea 0x34418c81fd046a 0x91c1248191028e)))) (q (q (q (w 0x23409782911492 0x5e313831d058e 0x23409783cf1491 0x11f429e8017058e) (w 0x11c1b08723063a 0x5e0318019019a 0x1b2a00ccc110e95 0xd545f740478646)) (q (w 0x1d2c60880cc822f 0x1c8c03180170456 0x7e447e40178f2e 0x56e145830880c7) (w 0x139a123c3ff0a91 0x1eaa148c4e9086e 0x10043d5432d849a 0x1c2a19ac76f0663))) (q (q (w 0x7bc35143cf93da 0x1ec427e878a83df 0xd641108180886f 0x17d407587f486b3) (w 0x2ff42fa45178be6 0x17b432845498be6 0x5c3ae458d862a 0x189e34e8708802f)) (q (w 0x1a5a330c285059d 0x13fc3844435886a 0x19d65228bb08ce7 0x1df233fc34f1689) (w 0x1a763c5853d18b6 0x1c8c39a876f0032 0x1a8e0a581908033 0xbd41758b671021))))) (q (q (q (q (w 0x1df2352c33d06d2 0x1cd43c5853d1262 0x6640d18a45193a 0x6439180170d4a) (w 0x6f417987ae8d4b 0xc7419b8339136e 0x7f442b46b78f62 0xda412282eb0462)) (q (w 0x1aec0cc8c9c8d77 0x1ec427e86b7011a 0x1a9439a876f0d3a 0x1eb439180170032) (w 0x249c1b440198f2e 0xbc4175883e8d3b 0x6641a88c008d4b 0x24ec1b446b785d6))) (q (q (w 0x1fd665c874a8d77 0x1a8a41fcbc50da9 0x2df43a54879811a 0x228e0468b7a90f7) (w 0x1eba47ec7450ed2 0x24de3d087ab169e 0x1d243a68b4f0e9d 0x2676225849692cb)) (q (w 0x1a944cfc19910f5 0x1c8a352c723002e 0x26de00b835110f6 0x203c13684f71955) (w 0xda417882eb037a 0x1c8c352899f136e 0x238436f46a5802e 0xa40a249b78ede)))) (q (q (q (w 0x22c40a389b693cb 0xda4408826d0426 0x118449d49b7867a 0x32bc5a149f584de) (w 0xcf44fa88110b6a 0x27ee4dd8c3893f3 0x29142a684f7125e 0x2244c14a3994f2)) (q (w 0x27e451c88108113 0x6439189b70346 0x17d2352c0170d4a 0x21ea4c1c2b70586) (w 0x6f41378369069a 0x1c8c00b82f105d6 0x27e629e8c44936f 0x26da47eca1b11f9))) (q (q (w 0x26de3918017133e 0x16142b685810f41 0xfb41ba87ab0b96 0x15b6119876f037e) (w 0x15b251cc5cb0f55 0x6f41368a79148a 0xbac402824505e2 0x26dc391801710f6)) (q (w 0x20163f387508adb 0x1c8c00b899f0ad9 0xcec17586ba8adb 0x229419b89f48d77) (w 0x21ee00b89491006 0x15341fc89fb0bb1 0x200c3be853d10a2 0xbac49d807f0332)))))))) (q (q (q (q (q (q (q (w 0x5c43d81a3148a 0x15b435280190e46 0x21ee60c877c8033 0x5a410c82106d1) (w 0x26ec18c493b9022 0xce41368213148a 0x1c8c00b88211276 0x27e43be48218ada)) (q (w 0x6640d1807f14f2 0x1a942b680191042 0x1d0200cc797002e 0x29140c9456d811a) (w 0x5c17080188d4b 0x2dec47e87068033 0xcec0cc83689043 0x1fd63fa878a91fb))) (q (q (w 0x1cdc38b8c970f19 0x24cc334878a9277 0x1df440384d910a2 0x1c8c3cb853f0a82) (w 0x1762499c019002e 0x32943c5440f881e 0x14fc3be86b7133f 0x1ade00c8541002e)) (q (w 0x1a7617581990d39 0x1c7c2a584a3102d 0x15043be853f05ea 0x14fc34e871f90a2) (w 0x6400b86b70f2e 0x19a43c8469d9266 0x13dc2fe842f0e9e 0x6f410f880f0ca2)))) (q (q (q (w 0xbac0cc836905ea 0x326432f46b78efa 0x325c36c465f85ea 0x153420586cb0d9e) (w 0x197e32f8722902f 0x1df400b86b7002e 0x24cc00c853f0a82 0x10dc63746b78f2e)) (q (w 0xbd40de826d0dbe 0x1c7c175819906d2 0x1e5c29f85410efa 0x5c499869d0d6e) (w 0x66435d469d8032 0x1adc19e865e8d6f 0x15043be80170d3a 0x1c6232fc7970032))) (q (q (w 0x322436b46b790fe 0x51c2a086b70efe 0x9b4407897309ee 0x66447e88110426) (w 0x1cb464b87788d6f 0x185c55346bb8e1a 0x1df238fc1bb0e33 0x642a086b70faa)) (q (w 0x197c34e80170e46 0x1ade43182ca8cbf 0x6f232fc65f0f2d 0x5c17581991292) (w 0x267c3be472d8d3a 0x14fc2a0872d0fab 0x23d4397472d8032 0x218e484873d103e))))) (q (q (q (q (w 0x1de43bf8be90dad 0xc5414288630f0a 0x23f4408821304da 0x14fc34e882905ea) (w 0x197c00b80190a82 0x9b440b48638e5a 0x318449d83691022 0x1a74414886310a2)) (q (w 0x197c00c853f0e46 0x218c35d872d002e 0x1c8c00c853f0a82 0x1aee19c8bbe84db) (w 0xce41b482130d6d 0x45403f82eb037a 0x197c13687310ef6 0x5c00c85410d3a))) (q (q (w 0x5aa00cc01705e2 0x312a03fc3171056 0xb8400c426d8cd2 0x1f0c3764017802e) (w 0x2d0c34a40198dea 0x12940848ca28cbf 0x1a760ce8b488d2b 0x1a5434e810918c5)) (q (w 0x1adc64987828d6f 0x8a400b8ae906a2 0x5c37d46b78a8a 0xb8c35b85450452) (w 0x238c3a246b78a82 0x6600c86950e1e 0x1ba437a84ff04d9 0x1de200cc0190212)))) (q (q (q (w 0x2ba400c870d11de 0x310442440198a8a 0x1bec084877c84db 0xcf416c82df04da) (w 0x8a400b82e30032 0x151429f86b70a82 0x31e43b740198eba 0x1bc443c86ec84db)) (q (w 0x8a400b826d0dd2 0x161c37c426d8a8a 0x1dbc63c88ed0e02 0x159c2d587ab1642) (w 0xb4414f86550cbe 0x9b4424808909de 0x151411480170a86 0xb6417182df100e))) (q (q (w 0x2340c840898efa 0x1dd232fc76f04db 0x197a35bc6f1096a 0xb7c16c8849028e) (w 0x1c2c4778b768e5b 0x205c0468820902f 0x5c3968b930a7a 0x2bd404485450452)) (q (w 0x22617182d905be 0x13dc407819d14f1 0x2efa396c54b0a9e 0x30443c64817833a) (w 0x1cb639681bc9043 0x205c2da826f10ed 0x1cb40de8351078e 0x12d43a7472d8a8a)))))) (q (q (q (q (q (w 0xb7c5c9872c9053 0x8a400b82d905c6 0x1b22044c0890a8a 0x1adc20186e5096a) (w 0x1d72396c54b0a9a 0x6f200cc0190112 0x100c4ba8089902e 0x212626e854f0a96)) (q (w 0x20fc2a08bc50dad 0x1d0c2a08740907f 0x21240de8817107e 0x6f440b86c8907f) (w 0x5645e288b910c7 0x64c04086d090f3 0x6f45cd881710ff 0x5c41f847d10f2))) (q (q (w 0x1ef241fc5450452 0x1cb243cc703096a 0x150443c84fd0d3a 0x8a400b883f15d2) (w 0x20fe17182d90a8a 0x1514477c8510a95 0xca432248fd89ba 0x20a437649339502)) (q (w 0xfe44c487c09053 0x1cb42a68acf0b56 0x2ba42a086b71266 0x151411480171052) (w 0x2144114801710f2 0x23f647e84dd0a8a 0x1d9a41fc2e3107e 0x205c36c493396ee)))) (q (q (q (w 0x205c36b493b837a 0x30c449d853d037a 0x31e438149899266 0x100c63c8862936f) (w 0xb6441f89890a9e 0x218e2a28229002e 0x6f408488170d49 0x5c4c488630de2)) (q (w 0x20fc16c85450452 0x1de40848ba88d4b 0x150440bc6f51276 0x8a400b86a50a7e) (w 0x1a9641f82d90a8a 0x1514574853d1505 0x14f45e9878490c7 0x152c49dc54510a2))) (q (q (w 0x27d663c86e89313 0x8a400b89b70a1e 0x143c3bb49f98a8a 0x14fc4fcc9f90e16) (w 0x1a944c4854b10a2 0x8a400b883f10c6 0x2c3a352c2e30a8a 0x20fe2a7854b09fa)) (q (w 0x100c36c853d0dad 0x1f9442a49339266 0x152c53c853f12ea 0xb7c35247e58a9e) (w 0x1cb427e88788d4b 0xc5c493838090ab 0x11f461b854302ca 0xb642a287e51266))))) (q (q (q (q (w 0xe062a783f905c6 0xe0404489f91275 0x8a400b88630a96 0xb8c16c86a50a8a) (w 0xe0642a883e8113 0x29ec27e88490eed 0x2cdc65b47e58a96 0x8641128a31142a)) (q (w 0x259c2ec81bd1872 0x15343e0894707f2 0x1a7435b8a7b159e 0x22426e83810fca) (w 0x1a942a28229002e 0x2142044c2e305b2 0x5c574854b102e 0x152c1e885450452))) (q (q (w 0x22429f854115d2 0x8a400b82d905c6 0x42437d40898a8a 0x22616f80888d3b) (w 0x218c4c489f90a95 0x23f42a28229002e 0x6f41a688ee8d4b 0x1a923f2cae90a8a)) (q (w 0x15043f246a589b2 0x8a400b86a50a7e 0xb641718a510a8a 0x1f02044c2df0112) (w 0x1534352c6b70802 0xc623f2c5450a96 0x23943b64817953a 0x212637887750ee2)))) (q (q (q (w 0x6600c80890eb9 0x5fc0c2847701f9 0x21562c3862e8113 0x19fa1aec35d0031) (w 0x8c456467f8376 0x23be200854e91cb 0x25d43c98a8306b5 0x1e4a1adc72d0702)) (q (w 0x158c52e48fd900a 0x1d440ac8792924f 0x251e1e9852c9267 0x26261a6806d030d) (w 0x1eca48dc19d1235 0x27e63da87b71182 0x1da2528c0510d2d 0x63c046856d02b2))) (q (q (w 0x278c5534a5d8326 0x298e544874493c7 0x9d4533c59310b5 0x5343a24a7b836e) (w 0x93c5234a898e0e 0x238c3e1870e849f 0x2a6624c8c0c948f 0x2b5e37e84a50efd)) (q (w 0x2fc06283ab0089 0x20f61a6883c961f 0x2ce20fdc1fb166d 0x6c5d64b2f844a) (w 0x1b3611486cc966f 0x20b259cc5371755 0x277c33f482d82c2 0x1b1e15186c68cff))))))) (q (q (q (q (q (q (w 0x266a59fc1b7170d 0x100c5e043a7874e 0x2b2e1b78aca9337 0x1bea300c6011015) (w 0x4244714b458956 0x2b9e57387429693 0x1ea631788c10f51 0x1e4c38e80811435)) (q (w 0x4243e148c18dce 0x1c0c3a8879316a3 0x274c1bd878896d3 0x10145e04b778912) (w 0x2d165a2877c96fb 0xcf43ec8a9d06d1 0x75c5904b8785b2 0x1d0c25187469727))) (q (q (w 0x18bc3d48b288e87 0x6f40e58b188f53 0x2e765f880429653 0x27e245ec8bd1629) (w 0x22940de47a98f52 0x1e7c251878493f3 0x2eae10a81bc962b 0x25d240cc34d1031)) (q (w 0x7f4185440b8816 0xa3e302828e975b 0x23b2302c5bf06e5 0x1d0c3a745878b0e) (w 0x2ec65a287ae8e87 0x1e42300c6030c01 0x180c2c444ff89fe 0x237641188dc978b)))) (q (q (q (w 0x2a9a5e9c1bf10e5 0xb7c5c34be98fee 0x2efe1a78bbe970f 0x2c3a493c2d1124d) (w 0x6ba5f6c23f042e 0x2fbe06380c300d2 0x3125f8c56317bd 0x1f0c3b44bfb80d2)) (q (w 0x65c2084bfd8e82 0x301e22285f69803 0x1d5a0bfc19702fd 0xec06046738ce6) (w 0x30560698440981b 0x6c40a24c1988b2 0x2d4e0478b529837 0x326a466c8cd06e5))) (q (q (w 0x27c4461854d0782 0xf0625884ad09fa 0x12c613281cb0479 0x144215dc2bb1401) (w 0xf41d848c38296 0x31543ae403d8b3e 0x6cc5c84a018f62 0x39c07485fa986b)) (q (w 0x31401d8b7e986f 0x1a404788590122 0x10d2048c26b16a6 0xc946014435887a) (w 0x21660ea8bd4887b 0x2a9644c8aa50605 0xc6a5a9c3330e0d 0xb4c2fd431b840e))))) (q (q (q (q (w 0x2dfe30a8c0685a7 0xa845eac44b0bf5 0x30ee1d1838e980f 0x17d261ec21d00f1) (w 0x1cda140c8b50502 0x312e39586cf17ba 0x17e24c9c58f1325 0x220a2fcc46b08ea)) (q (w 0xafc07f4883840e 0x238436540ff828a 0x20c3654c558ede 0x64c04186d898b7) (w 0x139a62fcbfd0f86 0x20c3734c6182b2 0x31ae565894698c7 0x3242396c72d0f2d))) (q (q (w 0x31be39a87a1011a 0x1e5a63ac1f90379 0x5bc4944c819956 0x56438a832902df) (w 0xdb41b7852c9253 0x13dc0ac816e9913 0x71411a4c8b864a 0x1d74645878a991b)) (q (w 0x1f9c1f188d49917 0xf4c35e4c91921e 0x24b448b89468d7b 0x12b42208c60922f) (w 0x23d45c7810d072e 0x251e0ac87c3121e 0x2a5456580b71079 0x1af459a82410a5a)))) (q (q (q (w 0xd74391826903ae 0x11f43ba89470e56 0xc143cb85310bbe 0x13dc3cb8c9109ee) (w 0x241c2188c60928f 0x13dc4a385630a66 0x1af413c86de928f 0x14b40ac876f11c2)) (q (w 0x251c48b85630a66 0x33024a3cc8b0a72 0x282a645c00501c6 0x9e40ce85dd05ea) (w 0x17761ed83d907a6 0x251e3d889470f15 0x32460b783250eb9 0x5be194814f02dd))) (q (q (w 0xc340ca808d03fd 0x1a8406c80d30d12 0xed41d983270882 0x23546308c03095a) (w 0x1ebc4aa824702b2 0x11f43b787970f56 0x251c27b85390bbe 0x112c15240d98f16)) (q (w 0x13dc0ac8c90832b 0x91e071869e83ff 0xc9e1e983db1415 0xca631b85710be5) (w 0x1cd4344c1070f85 0x7fc17182f50df6 0xbb40ca40d981b2 0x65617185f30bea)))))) (q (q (q (q (q (w 0x1e2a0ffc08d0e45 0x1e2a06cc7b101b2 0x36427b84b71252 0x12dc54c8796896f) (w 0x10043c640d981b2 0x206440144b78ed2 0x24a60cc869f85d6 0x1d5a06cc0d90f61)) (q (w 0x2a0c2a547e38fc6 0x34c47149478f0e 0x2dea4aac70b0882 0xe5c22c895507c6) (w 0x13a42a6854b171e 0x25560ac879718c2 0x27a6185824513d1 0x25562ef84f712a9))) (q (q (w 0x2552541c26b0481 0x31824aac53908fa 0x152c5c784ad182a 0x255c0ac839117fa) (w 0x13dc23e876b0eea 0x14e418280d90bbe 0x4043e14bfd92aa 0x255c1c28c15892e)) (q (w 0x255406c8c610862 0x9ac6074c9189ee 0x191c4b18c149927 0x1eac21885f312ae) (w 0x158c2a6840118c2 0x13dc5fe87971922 0x1e2c4aa853901b2 0x258e1b689b892ab)))) (q (q (q (w 0x1c424dcc3650eb1 0x1ff25fec7590d66 0x5a123c493048e 0xbe410d87f7047a) (w 0x11ac0e382bd06ae 0x145c2b98571092e 0xca424b4c158a72 0x86c1938caa8653)) (q (w 0x11ac29781c706ae 0xb7417481af0652 0x13dc2c78bfd182a 0x91c30788b50c6e) (w 0x1af2193c539060a 0x71c15a81bd0436 0x22844b485f50a5e 0x22d44b183270ac6))) (q (q (w 0x62193c5390c1e 0x8f4391879718ca 0x6f41aa87f713c6 0x17d428b82d1056a) (w 0x255c2cd85950ac6 0x18dc45a8305064e 0x14e406c89550c1e 0xd5e40d8802864f)) (q (w 0xd76391835d0f2d 0x2ed228bc7e50f2d 0x91c24b4803833a 0x16542b8837308d6) (w 0x201c550856307b2 0x183c31b88b5032a 0x364182832712aa 0x1e5c25e880c832b))))) (q (q (q (q (w 0x1d7a06cc0d9032a 0x2a640ca42478fc2 0x12642a540d981b2 0xc9e3498776832b) (w 0x14c225ec0d90e95 0x5344d345318a72 0x1c0438d873b0d27 0x201e4a8870a8fc3)) (q (w 0x148629085250c09 0x3224238892d09b5 0x181614c8a528a4b 0x5e40be8c770632) (w 0x31ac46d85930e96 0x25560db8a6682fb 0x139a4ebc85f13ad 0xe2c08f84970862))) (q (q (w 0x51c0b0815d0012 0x181418b416189ee 0xd0c1e746058632 0x164c1ad81610c0a) (w 0x148463588db02e6 0x32ec36f41618a62 0x58424c883e879f 0x12f427b8797079e)) (q (w 0x31ac49685310a42 0x27f20b0c5310a42 0x112c2fb483f83b2 0x284c57b830f0012) (w 0xcfc45381bd039e 0x2b6440489d70686 0x20244eb8343119e 0x12f40b0826b107e)))) (q (q (q (w 0x11020b0c78b0a62 0x1ebc1e08441895a 0xe5c1fd819102a6 0x177c23e854b0a9a) (w 0x1c8c3cb876f011a 0x13dc29881610a42 0x22b20b0c7b10eba 0x2cf2092c1db024a)) (q (w 0xf063ec89a900c2 0x130c29683d30a49 0x584292c91708e2 0x5863c585310a42) (w 0x14b41e983d9112d 0x158c29985391912 0x2b1c35e489782c2 0x12f450885390a5a))) (q (q (w 0x225c0b085630a66 0x31bc1b28752914f 0xf641e985d9048a 0x158c29985390a5a) (w 0x229e453872302c2 0x229c475863111b5 0x12f429c852d07a6 0x5842b18533112e)) (q (w 0x246c0be881882c3 0x158c15a8a7b037a 0x11ac23a85330bee 0x9a429c86bd0a5a) (w 0x27ac2c540d981b2 0x5e44d4830082fb 0x148400b817d107a 0x139a0bec33b14f6)))))))))) (q (q (q (q (q (w 0x9e43918a450fae 0xf4c1ec85d9048a 0x241c21885390a5a 0xcec0be85630a66) (w 0x58406c84f7097a 0x1484292417d8a62 0x1cac3f986f08a43 0x14941e787968a4b)) (q (w 0xbd427b8723148a 0x14cc29c852d0bba 0x5f406c85210ac6 0x5f417181610a62) (w 0x275a06cc78b02c2 0x22b20b0c85f167a 0x73c638417d8926 0xe2c0ec85828a43))) (q (q (w 0x14c619883ec8a5b 0x6f22eec1ed0b01 0x41c52447d7905a 0x225e39b86fd107b) (w 0x31ba453c1f90b51 0x243a467c75d065a 0x1ec43cb87ab0802 0x36606c85390ede)) (q (w 0x1e2a46dc17906d1 0x1fcc37640d981b2 0x91418e8a5491d7 0x2914118491786c2) (w 0x11ac23a8bbc925b 0x11d44d58a8c93af 0x20c36849eb88d6 0x2846041819293fb)))) (q (q (q (w 0x294e1e983d91249 0x1a3c12c808d1435 0x26c40de81e50cf2 0xd8418e832f0656) (w 0xa640a688e106ca 0x294c297847516fe 0x3643ae87150b82 0xcbe3b78539097a)) (q (w 0x176a33ccaf70fd1 0x26c40de8593190a 0xd941b08245063a 0x14bc23a8b7f0532) (w 0xcbc3ab878714a6 0x14e425e80d909ee 0x11d66238796865f 0x13dc197868f8ede))) (q (q (w 0x258c466432f8a72 0x158c4b4852f07a6 0x1a3c29c80d9065e 0xd92197c4f70a72) (w 0x2b342c6468f922e 0x166438f81bd0402 0x7642968b5d0b22 0x1b7a2c6c34702c2)) (q (w 0xd94122824b181e 0x163439180170a2e 0x23362a687968b33 0x167c13285db07f2) (w 0x25ac27b8a71037a 0x1dbc23a89178ac6 0x36429389570b32 0x11d627b84bd065e))))) (q (w 0x1dbc39a883d0df5 0x149c23a8723002e 0x11d63ae80d9065e 0x2a9a2ccc8490ed5) (w 0x1bea424c33d0602 0x2e024b5c7af10e2 0x17bc361c33d0d86 0x9b18896))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,152283568488454),(11,15033811097),(12,100611824025647),(30,4888595568657767060404891605606545),(35,5756032705081943482384),(44,66497229585940075653529739),(49,15503999145),(63,8043627195683594010770),(66,981902378725490711),(68,465519862336850895076083253388),(72,4888602985113667842125120987603083),(79,113261375783055),(80,117659959230615),(84,932341341542989959),(102,1761358),(106,34456525915544701768908806),(108,9298253509369731408078),(109,8117414157133615882380),(127,534854175943384603354314457224),(130,1841985993033531402),(139,1139543208688459933),(146,8966158069546815512711),(148,1099011912359174291),(149,8929066404873044705419),(164,224855966588942),(173,517946946456313882),(176,8965964399368870273158),(182,119859250954395),(183,8965680620359905665053),(190,8966086009753754329254),(191,56825306493165181198278796),(202,14563418204),(218,222104838832168),(224,31131758528153741401669642),(227,76473561110659443088392348),(230,792729753027199111),(247,126455515504777),(253,128103306305670),(255,11677589519),(277,1761370),(278,3288653839),(283,100067437764751),(291,8855301932278463569979),(295,508963937799495697),(297,4362412049),(298,37783396483980339681173564),(310,5301985306),(313,106114953126033),(317,7084346957107501006992),(319,1080969475564880016),(320,616567893005251421378190950552),(327,757657087291571744494617780242),(328,34760011924701152962363398),(333,1099011913835520147),(342,112434676557185976996888658),(348,116560246309013),(349,139102986346675),(361,1094498968359329943),(382,136352328237208),(384,136351657074840),(397,842270998598467723),(403,9298086840439994327101),(404,616567893005273939377871536278),(406,131945757810735),(407,614091709883532988582043582620),(408,131947905556559),(410,131955220553809),(427,9334921794992907485337),(428,41875144472763757057525538908229812372),(429,76171477202680176610246753),(430,123158255820974),(431,563012082808250445),(437,216059672625224),(447,98531217830747915955060808),(448,76171477148607293730594907),(449,1121523315976560841),(467,1135044011537080521),(470,16108036313),(475,34760417748571573528944716),(480,8965964399369407144070),(483,139101979648157),(484,4575283473772280610860),(486,8265082710607321956496),(487,79171347513423),(488,138544975421531),(510,16442663000),(517,76170370064718250629636177),(519,1085497266461581488),(520,76472675437228434505547921),(522,76472675473257231524511897),(523,8892272009660383592600),(527,119859250946183),(534,1080987069898670224),(535,66528238903383),(538,34759827421229969580310534),(539,138553095626845),(542,8965680623108684783675),(543,6493974569610130817105),(544,2454453841690544221455374980022290),(560,8965964399369273065644),(566,133605831123122),(570,614091709883532988582043582646),(600,1085468127255675049),(603,8855419053355559501905),(604,136903762043084),(606,8966113035201688486074),(607,133605831155925),(608,119311441690777),(610,9187573055923462873301),(612,136903761952921),(613,136904298930380),(614,123709622419609),(616,9335174019114981859481),(618,1117015867454570648),(620,106115557032093),(639,9150566911255912357917),(644,10469728283),(648,37480131907821365445066780),(650,1139544312226996437),(651,9150666047629634502748),(652,139103053766856),(656,1121523314097250473),(658,927841588997636110),(662,1040455773166362759),(664,1080917242185039886),(665,133605831188693),(666,66801195268999683409158331),(676,9003105606937009897652),(694,927843781712404495),(703,1089998668676251814),(707,4464621031976145264719),(708,36573880323514957748928556),(709,846779546229653676),(710,626471110645308154308487143581),(716,74962256289213462839754830),(720,1121530462063894697),(722,623997044361407791259610415304),(726,12684984487),(727,309521584144435491192600977448),(728,842269899086766219),(735,1135039612752502985),(739,4612231016111686524976),(750,127558852591785),(764,1094498969097773234),(768,36574323099411523991601192),(770,8965964399368870363290),(771,97318457401482),(772,414381199000559645),(774,1139547611365736648),(785,132502963167313),(787,7084400972808057208860),(797,932341891634380939),(811,213856219643910),(812,102266461053063),(813,216055242899462),(814,33851841631294956146851856),(815,13824811034),(816,98409981984790),(817,220457719136328),(818,222652312666118),(819,224851335921670),(820,436899747497435195),(822,2269453),(823,33853022367048455967801360),(824,96768164479022),(825,8043645193034236928064),(826,8486430115494854262831),(827,102816619585650),(828,73449143430113391803678854),(829,1139516821147631770),(830,3187015),(831,1139543762806513837),(832,3186983),(833,846779546028261515),(834,218258695880776),(836,50031738937369),(838,837769592356388891),(839,102816082640961),(841,50031470288921),(842,53332421566489),(843,3099395317538511470598),(844,222656742391880),(845,76171477306276165669421137),(846,10201260055),(847,869290946088640665),(848,224306009833544),(849,3959660558),(850,614090803299794664214959431761),(851,842273746773524627),(854,186372858675272),(855,186368428949510),(856,127008761258150),(857,4362559517),(859,9150512885652569923662),(860,33853797224871843798024232),(861,869297544030847121),(862,132505983885488),(865,76472601740338977031028882),(866,65893393987040002136227978),(867,1099011912291958931),(870,1080969473349263407),(905,1035930179346415643),(908,9335147007960497430700),(911,1139544312495177909),(912,4169428084752130891850),(914,1080959577744744497),(918,9150593980136367980636),(929,9150593984536695742522),(960,6899861494274374975636),(980,76171477310785264599113816),(989,12482994190),(991,9150621011629736509529),(992,9150666047626010296409),(993,6107389974),(994,102816283074587),(995,1008908577555570715),(996,100617260703894),(997,1117024664621293736),(998,9150666051479267770566),(999,119860392173706),(1000,116562259992721),(1001,71334740879533037279838348),(1002,119861130215580),(1003,842272097640358027),(1004,1094478076094898346),(1005,7583834159),(1006,8855419025868775497821),(1007,50033618018359),(1008,9150404801464227528795),(1009,981890282352754747),(1010,9150666037730405523548),(1011,6107389966),(1012,1094477525801844870),(1013,136355079839911),(1014,68723839295536),(1015,138555110105300),(1016,109962371203209),(1017,3691192334),(1018,119859250855983),(1019,139104596893867),(1020,8154325639884241059904),(1021,1044962122311065775),(1022,1139547611231568050),(1023,106114416181401),(1024,1121530463808848073),(1025,869298093920854161),(1026,1135009369000992782),(1027,7600761188635789377614),(1028,102814874558598),(1029,3099395317540793450536),(1030,139103322218696),(1031,1139531664957218976),(1032,12953419929),(1033,1040432131049119914),(1034,626472622208433566263493066932),(1035,6936818043813035835546),(1036,869290946961080477),(1037,1139516820342284448),(1038,1040432131183337622),(1039,9150593984536427307062),(1040,8855419001677304782895),(1041,106114953126063),(1042,213310893555784),(1043,6936818045462169100422),(1044,9150422813660022513722),(1045,103366643826827),(1046,102815948316811),(1047,1139547611231699122),(1048,792729752087707782),(1049,842273747645841542),(1050,1040432131049119886),(1051,1139547611231748312),(1052,1139543210634641553),(1053,1085494517078286505),(1054,43434400669721),(1055,1040428282691068039),(1056,1044962120432017583),(1057,1040432130981970062),(1058,8929260079443331440723),(1059,1134992872366907451),(1060,626472622282310604104041676952),(1061,8523413693231168536719),(1062,9150670557827942449320),(1063,132505715417264),(1064,1135030266030686301),(1065,4362461201),(1066,66528037625944),(1067,8929070911221921120426),(1068,7637789816663504404615),(1069,1135039612819210412),(1070,1135039609061081257),(1071,846779546028187787),(1072,76171477306276163790143656),(1073,1116976276981891161),(1074,12550840474),(1075,12081045676),(1076,842272098110193806),(1077,50033617985565),(1078,1135043461982617789),(1079,1918659564040838266886),(1080,66528238903321),(1081,837765749099577482),(1082,132505379938511),(1083,72846488503903778604712080),(1084,9298275989428407902297),(1085,136353803935833),(1086,1117027414004408500),(1087,837748699420811286),(1088,103915594293390),(1089,69520134529876093897367686),(1090,9335169527061367455956),(1091,1139544860908855477),(1092,96768432914478),(1093,1085497268072161446),(1094,9150688575525389566132),(1095,9298248997517256466510),(1096,15637356632),(1097,1139544860908855483),(1098,1080943079768596527),(1099,8855256894083166756911),(1100,136352328163480),(1101,9298280542513307254996),(1102,66528238821401),(1103,1139544862251253964),(1104,9187577558973267247304),(1105,981870485975818287),(1106,106115020226720),(1107,136355549880520),(1108,74960522106096258303393944),(1109,132506252378321),(1110,1094477526070509718),(1111,1094477526070542490),(1112,869297544030929050),(1113,9335169527061367455961),(1114,136905573990569),(1115,1085497268139008167),(1116,5838684185),(1117,1094498968359362743),(1118,869295345141809309),(1119,562985691509047322),(1120,9298140883639952441391),(1121,307037240588872625725987315739),(1122,27506161805062804009533446),(1123,127007620407462),(1124,139104597278893),(1125,8389140509),(1126,15033139280),(1127,8855473088860210716719),(1128,109412682498185),(1129,1121528813870252208),(1130,50583642390587),(1131,27506272503542194532073478),(1132,1085481867526471745),(1133,8154330178673609777307),(1134,7121253956603356496011),(1135,8523206506205483950226),(1136,5301813265),(1137,3959660566),(1138,8965959893569615552647),(1139,515043509127709532471063355532),(1140,563003285842771994),(1141,837753097467387918),(1142,508966138500882511),(1143,62128917250127),(1144,5838921754),(1145,66526963687497),(1146,68725987041368),(1147,9187577559523492823249),(1148,48384350666807),(1149,8523413676186859257991),(1150,1135026965348057102),(1151,136904701657257),(1152,8560329705974331457736),(1153,1121530463808970968),(1154,1139547611231781084),(1155,9298276039463033012434),(1156,5838921778),(1157,73752592536779443454320793),(1158,1139544312227045589),(1159,68725987041360),(1160,1121528814205984976),(1161,224855966466058),(1162,9150666051479267770439),(1163,42041866005991375454685833940885266607),(1164,26297235985448724523532298),(1165,106114483200145),(1166,9003105606939157643476),(1167,76171477315273469722001586),(1168,459421589025406982),(1169,1450049),(1170,132506990542913),(1171,9298276039463301210279),(1172,106114617417881),(1173,50033617772569),(1174,927820691297132586),(1175,1139540462862344379),(1176,5838921742),(1177,1135026965348057115),(1178,16711688364),(1179,136355549855860),(1180,792729753094414482),(1181,1134992874514653270),(1182,27506272508047443628711959),(1183,27506272508047443628711954),(1184,66526292623385),(1185,106115154477228),(1186,65288746488181016082055303),(1187,9150593986733437321306),(1188,1085473625619144864),(1189,30830486416546749686562822),(1190,9335174029560409325768),(1191,75264524642109967228846280),(1192,68725584314397),(1193,544757697290793403921059741836),(1194,1135039612752101545),(1195,139103053611165),(1196,1139540462862213293),(1197,132503232192657),(1198,1085494518957662409),(1199,1085473625686147217),(1200,1121523315976626377),(1201,1008927827197239452),(1202,9150666050926826913850),(1203,1085495067505336465),(1204,1139544311555875029),(1205,136349643341921),(1206,51132592922694),(1207,15089796983700009967634),(1208,102158438020457321854566470),(1209,1139516821147566234),(1210,9298140877039728304144),(1211,1089975025887764626),(1212,131957301805227),(1213,102815881289882),(1214,19646963250823611354791942),(1215,118207768879242),(1216,463919145969926223),(1217,133605830926517),(1218,1139531660124684353),(1219,121510733349021),(1220,66498041301226114029617291),(1221,8560329705972183711912),(1222,8929061901822569136274),(1223,63227757641747),(1224,9187564032779745624237),(1225,75264524642109967430238414),(1226,9298280542513911234761),(1227,8389140539),(1228,1139547609687875765),(1229,3800466176182080118798),(1230,8966090515553142882451),(1231,119858982518871),(1232,1139540462862180509),(1233,136901480054956),(1234,1139547611365474472),(1235,3691200537),(1236,1094478076094898330),(1237,1121529911972421813),(1238,53199119357155448965939336),(1239,5132066197314388150353245138157755),(1240,5132056293793409743988146189066396),(1241,76473745663681218024734920),(1242,846779544618852499),(1243,9297843628468534370351),(1244,123158187999280),(1245,1269774),(1246,1121529913046376658),(1247,1121529913046393045),(1248,132506722107561),(1249,900812295659192457),(1250,1094477525197996179),(1251,66526963753040),(1252,9150666051479267909830),(1253,9335169527061703000269),(1254,1139543212782157992),(1255,76473708765688919074701484),(1256,544997683829080129),(1257,517963990832963606),(1258,517963990832963654),(1259,1094496219781619895),(1260,517963990832963609),(1261,3691397145),(1262,1139544311153000629),(1263,139104932995265),(1264,819746951604134034),(1265,1139544862250991793),(1266,65288156192370657376403591),(1267,563016480385097753),(1268,6456630674214866862095),(1269,5050921696969480116896857270435992),(1270,851283145454321821),(1271,103916399558813),(1272,8389140533),(1273,1747432393037717551),(1274,5756068745974798213148),(1275,123709890822301),(1276,869291496649851040),(1277,130304678666254),(1278,837748700830187535),(1279,1085463729074946190),(1280,138551351279677),(1281,5838675982),(1282,1044962122311000233),(1283,132502963200081),(1284,1094478076094660755),(1285,70427603630808318149271692),(1286,139102986313901),(1287,1049465169229701263),(1288,5301780497),(1289,1040428282691272873),(1290,103366643761299),(1291,1085497266528559277),(1292,544755278406032920444406988938),(1293,6107144206),(1294,11207630870),(1295,1040455772024528918),(1296,9150670557827942441133),(1297,9298023808193931911324),(1298,8966135548799832473746),(1299,130304208887976),(1300,6863013050368560021639),(1301,1135009371148263485),(1302,1085495065357689003),(1303,8523413684433464967302),(1304,119857237680263),(1305,1040450824424702118),(1306,4280162589091381600311),(1307,127008760782983),(1308,131948375310384),(1309,130304812941480),(1310,1859699),(1311,71333560143779537324466315),(1312,9335174031210079281335),(1313,1121528814205788361),(1314,113259361722383),(1315,119857236893718),(1316,5301985302),(1317,48384350765111),(1318,927843788289327131),(1319,927847080649941007),(1320,25390246454815972804149254),(1322,846779546095444138),(1323,846779546095444141),(1324,9335169527061367193780),(1325,824256600088977543),(1326,981897980947062806),(1327,102816283992218),(1328,136352328212647),(1329,8265123232005697019962),(1330,8523413693231168536710),(1332,12550840490),(1333,11745444009),(1334,76473487157030168680571050),(1335,995413179554291858),(1336,9335169526511208620205),(1337,842269349196808334),(1338,6899893027718841974926),(1339,136901278662809),(1340,1080977169931051089),(1341,1135039612752240809),(1342,100616858042521),(1343,12282331289),(1344,9150287705671201398812),(1345,1085463728604979342),(1346,1085495068646342832),(1347,39881627076877574323610770959315894412),(1348,981886983817609243),(1349,47832715681821),(1351,968374537145409671),(1352,109411206029450),(1353,8929070911221920907410),(1354,12953510060),(1355,1135026963334570077),(1357,83571004678233),(1358,98967926169768),(1359,12081045675),(1360,1139547611231781052),(1361,7600878270131204579382),(1362,74960485208100112405037194),(1363,1139544862250991788),(1364,1139542660073611445),(1365,96768768680078),(1366,869293695874416782),(1367,9298276039463032750258),(1368,123709286932626),(1369,1040445325188653191),(1370,1040455770549117063),(1371,792729753027223687),(1372,6899893027718909018257),(1373,788210208870621318),(1374,96217066512527),(1375,6494042137350181625991),(1376,123709286916241),(1377,96768768532615),(1378,1085466478122492072),(1379,132503232192687),(1380,1139540462124204220),(1381,1008923428546789520),(1382,130303873360038),(1383,62128917282895),(1384,69822329064270008021229734),(1385,12483682473),(1386,134702188167317),(1387,8855401009271242760281),(1388,1121528814205984944),(1389,1139547610761617589),(1390,842272647798948011),(1391,1085497268139327657),(1392,132505379938449),(1393,5111783787408283668599256194359496),(1394,1139544860908757149),(1395,9150548933144977547322),(1396,1117015867252736089),(1397,7896134288640320413774),(1398,134704335896755),(1399,1080981022584717456),(1400,7932924208295196156042),(1401,123159664853081),(1402,1139516821281865896),(1403,96768768655499),(1404,626464157735231702525732356240),(1405,1085491219280551951),(1406,128104850071694),(1407,1135044011469701289),(1408,79171347423311),(1409,1022416083205062823),(1410,1139531664621248600),(1411,1139545409590984885),(1412,35738087718941),(1413,1008925627905581208),(1414,73146875099735434166681735),(1415,435805674616520401644369838214),(1416,7600761199081552486428),(1417,1067455378080784550),(1418,9298167937122211668057),(1419,74962293209700666021634215),(1420,837766299459616934),(1421,16711606444),(1422,788225054022451334),(1423,792729752087707787),(1424,9150666051479267508390),(1425,139101174472887),(1426,8265069165717538734161),(1427,932341339932188806),(1428,6863013053119621095596),(1429,136354877808745),(1430,73148277209932459902959638),(1431,130302598029450),(1432,9298023757610624966720),(1433,981870491076845706),(1434,8892267494516890919078),(1435,114910240563337),(1436,120402966142999),(1437,62871780364736984255660168),(1438,842259452384067718),(1439,69519950035413761118060678),(1440,9298276039463032807607),(1441,1139543211641364653),(1442,117657945710681),(1443,1139541010403442861),(1444,47832715468825),(1445,136347831410803),(1446,842273747646120104),(1447,66528239034471),(1448,50033618018329),(1449,6862891425685662310458),(1450,6899906535768945041562),(1451,133606099296434),(1452,4464630029828476837910),(1453,8154424767462272884882),(1454,1044959922549473415),(1455,76473708779200820958167212),(1456,842270998598623371),(1457,851276548451647627),(1458,139100906021032),(1459,76473708765660331235483821),(1460,9298140900133163728983),(1461,113257281757265),(1462,63225878470678),(1463,102816082657450),(1464,1139513522210095258),(1465,120409946644614),(1466,846779546028318867),(1467,69521277926219656408457238),(1468,119857236893723),(1469,119857236893710),(1470,4169428079254035374094),(1471,1139544310817661106),(1473,1139544861982597307),(1474,69519950035413760782459014),(1475,9335146982121907085472),(1476,102262299353139),(1477,117659959230487),(1478,16443080872),(1479,53332421484570),(1480,544755279439118145865691332752),(1481,74962256293718160435437736),(1482,6862981525173181931655),(1483,837755298705260571),(1484,12214124566),(1485,963872585039691799),(1486,8892123369431062618246),(1487,463918595677175855),(1488,5838921766),(1489,797233352721899662),(1490,62126769537071),(1491,1008919572671488015),(1492,3154296849),(1493,103915929821352),(1494,94012271190042),(1495,1035875748420378638),(1496,136353804386393),(1497,1080969475564880044),(1499,1013416031648342161),(1500,6936818045462236225706),(1501,16711516313),(1502,1099011913835569335),(1503,1139516820207960209),(1504,463918595744325646),(1505,1067480117562171565),(1506,299616854830509825973505589292),(1507,1824026575072108616),(1508,98967926202513),(1509,1837537373954220104),(1510,846779546430816403),(1511,10847144907794660253719),(1512,74962256293718159898493070),(1513,837765747488931879),(1514,1094498968694833299),(1515,824255500577259655),(1516,213858971246598),(1517,1085497267669303441),(1518,508963937799643153),(1519,8966135553199758000274),(1520,1035927981732978822),(1521,9187573055923462873297),(1522,96768768655375),(1523,96768768688167),(1524,1139544862250991787),(1525,213858702778378),(1526,3570137421548684402711922130141318),(1527,4543774792309250173201555955736712),(1528,8966153567598267482258),(1529,1139547611231649980),(1530,9335174027911947329752),(1531,1067455378080784423),(1532,563013731606028348),(1533,62870636594536924620898443),(1534,1008911880117026875),(1535,1139544311153205436),(1536,76472675437226785036771473),(1537,8965680623108684742715),(1538,1121528812594897041),(1539,1094498968694874259),(1540,941366133386502310),(1541,16980476085),(1542,62871558931738411075223692),(1543,1085494517279621265),(1544,50033081147439),(1545,1085495617529675945),(1547,13824811030),(1548,34457669766817254566592535),(1549,4543794599349140874029354768793736),(1550,9298276025712023183453),(1551,47834057859089),(1552,9298276030114096889970),(1553,1548353),(1554,102816283836481),(1555,522480784801194034),(1556,12214525978),(1557,12214525966),(1558,927841584635559950),(1559,136900741759129),(1560,53332220174353),(1561,47832447180817),(1562,37222846517228019213326997614924824720),(1563,133605830647955),(1564,130304678666394),(1565,1049465170840576134),(1566,918831641232777354),(1567,12214525975),(1568,1269782),(1569,562999985562935343),(1570,9298167939323382210640),(1572,100061397245999),(1573,72543150055170422816120886),(1574,842268248410013742),(1575,13824811023),(1576,13825851407),(1577,12215279703),(1578,927827294809194522),(1579,810742501195522185),(1580,702640712814125072),(1581,702640712008826895),(1582,79169199677487),(1583,8043708259924848369686),(1584,50583642456123),(1585,1134986279256711183),(1586,16106659887),(1587,842269349196734606),(1588,5030592244737567310703811434872919),(1590,83568722632727),(1593,11677081615),(1594,15637840044),(1595,995398333932773533),(1596,47834057793561),(1597,824254950418817166),(1598,12215083095),(1599,76473745663672971553325268),(1600,1080987069696835676),(1601,139104933027954),(1602,14026547292),(1603,1139543210835968173),(1605,569517707998579937309007175827),(1606,463901001343385614),(1607,9335174031209408135340),(1609,1085494517279613073),(1610,3099395317540994605066),(1615,1085481872895901865),(1619,1135039057962213423),(1620,927847086018904111),(1621,1080977169931051100),(1622,1171482),(1624,11678122049),(1630,1080983767806246939),(1631,864776896469532686),(1637,12885827631),(1638,16107700271),(1639,8855419025868775350319),(1640,14315218390085811142728),(1641,1572924),(1642,1573053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084314,get4 s2084314 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084314 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbc529c08d07d9 0x2dc1ba82410e46 0x7b44b3858107f2 0x2dfc14c81bd0b26) (w 0x6b41b386bd0a5e 0x9a423046bd8602 0xc0435e83691152 0x13dc28b8539067a)) (q (w 0x14e406c84bd08ea 0x17f44b587968a2f 0x158c4b481c70d7b 0x12f423a833d0a2e) (w 0x204228bc53901b2 0xcf4134896794ae 0x1c7c411896694cf 0xcf428b801714ce))) (q (q (w 0x14e406c84bd08ea 0x163429c89168a2f 0x36425e851712ae 0x22a44a484608b1b) (w 0x11840ce872c88c3 0x145c29c84f70b1a 0x36425e8475067a 0x118435e884888c3)) (q (w 0x36425e84750a72 0x66434f801688c3 0x14e423a851708c2 0x11d623889ea88c3) (w 0x145e0de859d15bd 0x2ecc0fb80c91901 0x17cc2b18521035e 0x145c45a848d091e)))) (q (q (q (w 0xd141e983db037a 0x71c297864d0682 0x14e430784f708ea 0x2a8410f8a5487a7) (w 0x22d40de83450402 0xf4c26182ef002e 0x118430784bd0a72 0x28c409343d381b2)) (q (w 0x71c450846b0652 0x25cc50a853912c6 0x22d417682f5144e 0xcf45c183d90972) (w 0x183c25e83d313be 0x5a194c0d908c2 0x25e42b1828114aa 0x18dc2ca859b13c6))) (q (q (w 0x149c30783470972 0x25ca140c9570a56 0xbb451389e311b6 0x168431b859b0502) (w 0xd1c4d789570972 0xca429585290a4e 0x36425e84610c1e 0x26a403087d88503)) (q (w 0xca600b889880c3 0x1f640308a8f0412 0xcbc29383470782 0xa0406c84bd053e) (w 0x15dc26d8496865f 0x301c35382e10ac6 0x258c36189b10246 0xcf44eb829f038e))))) (q (q (q (q (w 0x48c63b8b868247 0xa7c06c832f0a72 0x2c6a091c281097a 0x4940048061068a) (w 0x158c3078bbd0896 0xa0409184bd1482 0x223c3ba40d981b2 0xa0657882d68247)) (q (w 0x1a0a197ca690379 0x21a439143d396c6 0x9be137899087b3 0xf6e30788011365) (w 0x352230c2bd191d 0x6c1d844758116 0x242439544b9804e 0x242437544bd8ece))) (q (q (w 0x145e01281e289b7 0x78c57b809d0481 0x14be2ad85d88a57 0x163611e8a0f047d) (w 0x1ddc3b48439100d 0x2ebc3be464d8ece 0x63c3e18b968d3f 0x1af629c877c8d4f)) (q (w 0x1b62396c3bd07bd 0xbb442b480198b2 0x80449a4807867a 0x8041134807900e) (w 0x223e12b83629093 0x236e25784b30d41 0xbe248bc56711fd 0x13e41e449498582)))) (q (q (q (w 0x20fc2b38a648793 0x1c40d7496784ba 0x13ec2a649738186 0x1c4424497987f6) (w 0x150464548498686 0x116c06b86969323 0x11940678696935f 0x26c62da8a1688cb)) (q (w 0x240a4b9c973018d 0x87c46949d78c32 0x33c0c749119222 0x952067c1030262) (w 0x1c58f4255864a 0x27ae10b820893c7 0x283e0d284cd0ab9 0x1d5a50bc3331749))) (q (q (w 0x2744404a4193a6 0x2a360478c6694cf 0x2a3e1e982d116c1 0x160a54cc05f0779) (w 0x8542d64adf83ae 0x16b645688af1352 0x139a00cc0190eb1 0x59c2a14af18872)) (q (w 0x23ee0ed88fa82cf 0xf6603d808d07b1 0x189a4e0c59d1381 0x13aa313c159029a) (w 0xaf43294b1f8872 0x3225c0c61b16c7 0x27fa5c1c21b0442 0x2eaa516c25f145a)))))) (q (q (q (q (q (w 0x215a5c3c2bd116a 0x18c43284b9794d2 0x290c2cd8bf49757 0xd943694a438a32) (w 0x2ed614582ce975f 0x179a5fac5130f15 0x20c36f4c15850a 0x26862da89a0988f)) (q (w 0x245e2ce8837122d 0x1dbc43a89110379 0x240c4eb89170c36 0x16d44e089a4922f) (w 0x27324d2c5d50c6e 0x1d7449289a50b3a 0x145188a92939b 0x2e2c03d819293af))) (q (q (w 0x78c2a0858b0482 0x71c2b185f913ae 0x290c4ab880d0b9e 0x16742cd899915b6) (w 0xad417781bb134a 0x273430d82dd057a 0x245f786d0838f 0x3b403d808116f2)) (q (w 0x1c8c0b68193031e 0x2e2c050895708d6 0x14fc29d8b81166a 0x16740f181fb0a82) (w 0xb7415f82b505de 0x16cc1b985cf139a 0x2060e389a50b36 0x63c5058b7910fd)))) (q (q (q (w 0x255c39181af00f2 0x14ec5c0858d1716 0xbbc4d2859b0a7e 0x6ec0e3820b05ba) (w 0x173c0408003139a 0x27342a08c0b0b66 0x10e42454081934a 0x20648b808081db)) (q (w 0x1b4c4408c731435 0x308c0de87570e12 0x255c29f83f30832 0x23dc6058ac90c9e) (w 0x104c43a8619116a 0x291c3538744838f 0x2060e380808827 0x19ca0e3c3610eb1))) (q (q (w 0x97c52b459b86c2 0x186e29d876e8b3b 0x19ce480839f0af1 0xec0a189f70ab9) (w 0x2ef2353c0710192 0x95c2e4487f8fde 0x245e584874091ef 0x15ea0b7c50502dd)) (q (w 0x2696590884b15fa 0x196612186590481 0x1f161b087c51171 0x203a4e6c5370f15) (w 0x3224ebc5270342 0x9b43914a43806a 0x289c10f861b14aa 0x30e40a381bb036e))))) (q (q (q (q (w 0x195a523c3450caa 0xadc2fb4ac982a6 0x2340c642b78586 0x2b6e0848a108587) (w 0x6a40d386cb0dd2 0x6341f3848a97df 0x159c3394c6b89d6 0x174c2b9823c98df)) (q (w 0x24c01980c698e3 0x5ec011814498e7 0x31de01980c9018e 0xc62644c5930bb5) (w 0x96c52a4c8b8676 0xe32647c2010672 0x252431b4c91804e 0x3a4279844e9293))) (q (q (w 0x260c18b85fb08da 0x145c11e44f38532 0x3ac1534517847e 0x2a60ec80a8854f) (w 0x1ae24c1cc0b14b1 0xe7c64841e983d2 0x73c64482410afa 0x2b74534457d8b26)) (q (w 0x181453785f68d73 0x4a609481b90532 0x2d6a534cae10bb5 0x29be18b85fb186e) (w 0x11ac27880e9089d 0x9044638c9088d7 0x13c60de8b031076 0x1a5a56ecc4b0e51)))) (q (q (q (w 0x23540698459009a 0x6440088b8f0c12 0x152c1cb814b031e 0x128435040d38a9a) (w 0x274c39746978936 0x312e54f836896b7 0x21ba644c37b0911 0x79c006820f055e)) (q (w 0x4cc1b280cf0262 0x17fc31f400d8326 0xabe5c58192819f 0x1222006c00d06c1) (w 0x1d1264bc9d5010a 0x6fc11947e38fc6 0x1d5c1b28cbe9933 0x5643a64c9b86ca))) (q (q (w 0xb2c3984c9d8f1a 0x6dc2da884c9943 0x3296145830c9947 0x96c10083391771) (w 0x32be02a80789773 0xc624dac0e11369 0xb440ee4cb382d6 0x8f265ac02503da)) (q (w 0x12c614984b1158a 0x1a5a496c6cd1259 0x10e43c54cb78cce 0x32ee126875c9973) (w 0x30a076c37b01d9 0x29043aa49eb93d6 0x12c265fc7611483 0x322436b44b1840e))))))) (q (q (q (q (q (q (w 0x21142434cc18dba 0x2b5c3cc48459912 0x179e65c85e695af 0x1d4a65cc205044d) (w 0x1dc43858777142e 0x1dc45d28752942f 0x29e459287989987 0x331634a878a964b)) (q (w 0x14fc3cb86fb0efa 0x14ec00b853b0a82 0xc0358b0e998f 0x264168824280d7) (w 0x6f2663ccc7040e 0xccc3654cc993fe 0x91403583611182 0x62460c36510a6))) (q (q (w 0x17642138cd786c2 0x1c8c0de895b1872 0x27c14982e705c6 0x16c18c831d198e) (w 0xd9400c405d80ba 0xc640b48c9a99b3 0x914138821b148a 0x175a66dc2051937)) (q (w 0x115423d863113f6 0x14e429b855315f6 0x132e20d88ab0996 0x1bc03283111971) (w 0x1ac21483cd0b6e 0xe9c66d84cb035e 0x3ec0de820500ba 0x331c17187230fae)))) (q (q (q (w 0xa7c17382e9053a 0x317466c40658526 0x2bc43aa406f8032 0x13dc46087610eae) (w 0x6ac037855d0a72 0x8940a381690186 0x17640fd86351872 0xba417180030bb6)) (q (w 0x1f5c10280651936 0xb8c391805d037a 0xa7c14982e7198e 0x17416884b080bb) (w 0x81c5478b6e80bb 0x1be14989a280cb 0x31e43aa85390031 0x20b450b8ca70dde))) (q (q (w 0x1bc17482e30e46 0x176663805d00ca 0xb7c16c8bb90379 0x150406c406586ba) (w 0x2ba41fe406f8a7a 0x302c44682e100de 0x247206cc6510caa 0x3ee29985f309da)) (q (w 0x218a06ccb2301b1 0x7ee2a788290fce 0x1ec2da809914f2 0xa7612d8219047e) (w 0x2ba41d889571609 0x15041f983f509aa 0x1040d6829d013a 0x86411f85b50b46))))) (q (q (q (q (w 0x1d02020c81b04b6 0xa763a4874d0b0e 0x6441cc84631185 0x152c1e2862d0fce) (w 0xa740fd86a50c5e 0x8fc03d8041012e 0x2f0c10c82e103aa 0x2a5412d8acd0b6a)) (q (w 0x3642d58b2305be 0x1063d7863900ca 0x36629f8b510f21 0x14f43c18b490e01) (w 0x30c214ec2e10f22 0x6740cc86e510c6 0x1dd414e871b117a 0x1e0a14ec7910a7e))) (q (q (w 0x23843ba854101b2 0x664372870102b2 0x1d3c14e88bd033a 0x13f406940d980ca) (w 0x1943a7871b0f7a 0x1943a7829d01b2 0x1943a540d98082 0x2ab40eb8926853b)) (q (w 0x2a6c3d443118376 0x8641708311162e 0x364556823f03ae 0xfce12d81bb0082) (w 0xa741f9807b0fcd 0x218a14ec723152a 0xee21f9c54b05c2 0x3843f784f506e2)))) (q (q (q (w 0x113415082d70bee 0x9c44888408773 0x14f41dc896687fb 0x2404e891b152e) (w 0x96c57b84f707fa 0xee60dd81d7155a 0xee41fec53f086d 0x158c1dcc2e110c6)) (q (w 0x12c602080d907e6 0x132e4268a790a9d 0x2abc4c4846f08a1 0x88c1b482d1035a) (w 0x278c02f84f50996 0x6ec16f800715ee 0xb8429e84f704b6 0x2b3426544518082))) (q (q (w 0xb7c228809d03aa 0x12c4170886304b6 0x10406c83f30772 0x1ddc20087b688a3) (w 0x2b5c2008aea8963 0x1d44351871c8997 0x1de450186f489ab 0xd6a299c53f0a82)) (q (w 0x2c5a2c3c8511236 0x29e4556823f0432 0x153c12d81bb08a2 0xfcc170858710c6) (w 0xb8c0208229053a 0x143c50186e888a3 0x114448d893b09aa 0x1041f982e10a66)))))) (q (q (q (q (q (w 0xb8c114829d00ca 0x86458b87a880cb 0x1ec556823f0622 0xee4170886300ca) (w 0x10406c829d07e6 0x96c0dd822905c6 0xd7416c89430f2e 0x19665d85ca8083)) (q (w 0x1bbc384892b0ea9 0x3663918ca70eae 0xa7640e8b611665 0x31a16ccbe31221) (w 0x28dc43942e3833e 0xc460eb8a650006 0x22b21aec61b0081 0x23921dcc02d0056))) (q (q (w 0x22e43bf43f3804a 0x6ec53644518dfa 0x1a966098a848b0f 0x8d23b0ca570e45) (w 0x165428c47a9811a 0x22f630785f29123 0x1aa07dc06f01f5 0x3ac4c8406b836e)) (q (w 0x23060cb8c7681d7 0xf235cc1bb0d71 0x11f464b403d86de 0x15f6132857c9187) (w 0x2fb22fcc5f914dd 0x65c04848e5836e 0xf6212803c8123 0x242212c25d11c9)))) (q (q (q (w 0x65c353409182c6 0x73604d81cc82c7 0xc5c449846b0bed 0x5a418d446b867a) (w 0xc6e04f802e82d3 0x352353cb650ca5 0x2424195804b0026 0xd8449888f11742)) (q (w 0xcae1168ba08027 0x2a72472c24517c9 0x2fc0c4826301ee 0x13040a24927832e) (w 0x249c0bd893b80e6 0x65c0198315062e 0x1ec04686d90e46 0x5ee08f819111c2))) (q (q (w 0x1024a1c7f30df5 0x2fbc38649678a6e 0x1b2a4c4c5390342 0x264636486d71256) (w 0x268e37a8adb0db1 0x286c4c449fb8ef2 0xd744fd89910106 0x6a40d081a712ce)) (q (w 0x27724b3c0410a72 0x22041b449898696 0x1c8c54a899184b6 0x259c1ae83e1148a) (w 0x26444fc49dd80f6 0x277416f807b04ce 0xb7e1ae81ff12ce 0x1df41708a030df5))))) (q (q (q (q (w 0x106020853905be 0xb7e373893311c1 0x272170c05b00d5 0x6cc50c435d95c2) (w 0x27765bd874a92cf 0xaec0de49f98a7a 0x1fa45bf8372942f 0xe2c5898af70b66)) (q (w 0x73c2eb8955070a 0x29b62c982651076 0x29be37a81070e5d 0x2a3e38181070e79) (w 0x1c0a093c127092d 0x2a563cf87bd10e2 0x13f437a88710f21 0x2a6e4ed86f6952f))) (q (q (w 0x2a5e54b8ad78e62 0x21a2575ca950c7e 0x47c24b8027005a 0x1a0c5f08a5495e3) (w 0xb2c39e4afb840e 0x2c145fc878a960b 0x2bec080831d1942 0x2bc41c78009092e)) (q (w 0x3ac1428541002e 0x2a5257dc5390a7a 0x1a6c3f24a95952e 0x2a5456b869b8a9a) (w 0xdc42a08a2515f6 0x17f429c89bf050a 0x25a429e84450be6 0x12fc1b7846d01d6)))) (q (q (q (w 0xc940ac8308952f 0x1e1c3a3875915f7 0x218c3164b058f3e 0x13f443c862c962f) (w 0x1a6e34d8c1d162e 0xe3c013802d0cb1 0x1a6c00b8121092e 0x2a5c020829f160a)) (q (w 0xdc41b785390a82 0x11b414289bf097e 0x14f422285f30bfa 0x2b14590465992d2) (w 0x75c00482e515ee 0x5c29689bf180e 0xbea34dc6590a72 0x1c7254bc57b03f2))) (q (q (w 0x34e3c9875101a6 0x34c1b0884716a5 0x298454b471d8eba 0x19644df846d0d36) (w 0x2bac503854c8d37 0xe041428a9512b6 0x150454a89470fca 0x14e44df846d050a)) (q (w 0x14f422285f30bfa 0x6221c0c69b12d2 0x15e0b8816d00ae 0x14f44df854106b5) (w 0x27e20b6c69b12d2 0xc0a503c723011a 0x243fd808f15fa 0xd640c147fb8a5a)))))))) (q (q (q (q (q (q (q (w 0x218c60886b686b3 0x1fec391854b1052 0x19644df854102da 0x10dc1c08c070d36) (w 0x1f920b6c9690a7a 0x2a541c0c2ff14f6 0x14e44df82850a82 0x196429e85f30bfa)) (q (w 0x11b40b6804112d2 0x1ec4ee469b888a 0x68e0d189910ff7 0x15d451385d71955) (w 0x68c04e8aad047e 0x68e0db80171046 0x68a2bac1991031 0x68e00b857510a2))) (q (q (w 0x68c0de820b1425 0x125c34d80171046 0x2894002800701c6 0x14f42a0816d0082) (w 0x11b44b484bf0a72 0x60a0b6c659088a 0xc24388831d0332 0x1cc461b8a9b02de)) (q (w 0x1d1c0ac8041144a 0x68c45f87588347 0x1e7c3c3874702b2 0x11b4142806f02da) (w 0x11142f984790a72 0x1e5a0b6c9690a7a 0x29e448741a38a72 0x8dc0de8c6713fe)))) (q (q (q (w 0xc743418a55039e 0x1fa4103829f17f2 0x14b43c585410f62 0x14f422285f30bfa) (w 0x25a4236816d0cb2 0xd8437742378346 0x21c432187bc8d37 0x5c1c046438d36)) (q (w 0x1a6e3eb8a008703 0xe2c2c18029092d 0x7740f589548053 0x2a5434d86428e23) (w 0x15ec2c9829f050a 0xa43f487e50e22 0x8dc00b8a950702 0x19640b6829f0346))) (q (q (w 0x26fc2f982850bfa 0x111425f896908da 0xa629c853d0a82 0x1f946478cd50b39) (w 0x73c0de87d710a2 0x1fa42488583145e 0x14e429e8541120e 0x19e20b6c29f0052)) (q (w 0x8de0e78a0503ea 0x6f42c988b70af5 0x23ba1c0cb430b66 0x1ebc3d5876f096a) (w 0x272424b46438df6 0x227c1b985ef070a 0xd1c0b0465980de 0x190e2a086428d37))))) (q (q (q (q (w 0x190c4ae838106e5 0x5b60b6802900de 0x6f45178c8f05f1 0x25221c0c29f11fe) (w 0x17cc318898b191e 0x6f41c0848f0922 0x5b614f816d11fe 0x2a341c0c0431835)) (q (w 0x1fa424a87d715aa 0x14e400b857905ea 0x23fc0de84c312c2 0x123e0b685f30c62) (w 0x1f5c54682b90701 0x123c24987e9191e 0x23fc4b084c3037a 0x14e40b680170052))) (q (q (w 0xf4c6478a608573 0x1fa40de8539002e 0x5c11b82b902da 0x14e43cb853902da) (w 0x1c41a1818682db 0x6fc0838660846f 0x1bec14f87350b06 0x5b429680170716)) (q (w 0x319c391416d8a72 0x1e2c21b84e68573 0x10c44178a5f028e 0x19521c0c53d0bf6) (w 0x1e5a247c345168e 0x6f424786250702 0x12442bc858303e2 0x14e40b685fb0bea)))) (q (q (q (w 0x1b9a0b6c02900de 0xe0636886d30fda 0x14b63b481590e81 0x17d2321c1590e95) (w 0x17ec24885790c62 0x207400b83028cc3 0xf2447646e78082 0xf263c587ab18c2)) (q (w 0x1d2c1e4862b0ee9 0xf262c283910b22 0x16e432a834f05f5 0x8341e483730b23) (w 0x7c40de87970c72 0x10c424885830af2 0x1b9c2a0853d0a72 0x12442bc858303e2))) (q (q (w 0x198455785390926 0x1bc2fd85f50bfa 0x6ca1e4c16d0052 0x61c0c4805b0186) (w 0x19863f687408af3 0x112c15282d10b05 0x1c460b683c90922 0x16e459082d50cb1)) (q (w 0x1c8a40cc1b70b6a 0x208e020853919ae 0xc7410a821b1026 0x1bc30788190caa) (w 0x20a6318857a9033 0x6f2417c5f305a2 0x20bc312881900c6 0x1c442f983c90052)))))) (q (q (q (q (q (w 0x20be4b58ad69033 0xdcc0fc85910379 0xa403786b10af6 0x1c442f9860f1032) (w 0x18c57a8a608b23 0x26c41ae88808d63 0x22da1aec1bd03ba 0x16cc32a835d0b26)) (q (w 0x20ba1aec95d06e6 0x1952417c1cf002e 0x6f432c85b90d62 0x183c2c8835d105e) (w 0xa403785390a82 0x142f985fd050a 0x206451280e3000e 0xd761e4816d0e22))) (q (q (w 0xd342c8c07b13f1 0x2bc11346599102 0xc32057c09d0472 0x85c0c3874b16f2) (w 0x1bc057823f03fa 0x1642057c53d0a82 0x289c112823f030e 0x96c32c8369015e)) (q (w 0x2be0ee806f05f2 0x1d2c3ae884706c1 0x61c0cb8a668473 0xbd411c807506b2) (w 0x7740378541015e 0x1d2c423875c815f 0xdcc0578828861b 0x241c47f8961037a)))) (q (q (q (w 0x1c61b80dd06ba 0x17cc40c8a25000a 0x5b41e482850e22 0x23464640af8052) (w 0x5b63b587950e62 0x1bf21aec5410a49 0x1cdc3c6874d0d12 0x1bdc34487468793)) (q (w 0x1d32358c7870e62 0xf22388c78d0fce 0x3ac2fd48198802 0xa8c2fd40eb8896) (w 0x7cc42e48298896 0x1f6c388482f836e 0x1da46218776916f 0x6445b808d0ada))) (q (q (w 0xb9c5a08b290e46 0x22ea2b6c1b70082 0x124c169417d82fa 0x20bc0f9856c85a7) (w 0x15b629c853d0a82 0xc74417cba50e21 0xe7c2bc88ed989e 0x15e6004838f00da)) (q (w 0x1d4476c8ed030d 0x15e420f838706e6 0x2bc03785410032 0x3f429c80410a7a) (w 0x15b44688c070052 0x2bdc54882408af3 0x8e424b85790e46 0x241c0de863305d2))))) (q (q (q (q (w 0x10460380290be6 0x27e22bcc17d0ada 0x5c403d809312ce 0x14f457b82410012) (w 0x2346020806f0a72 0x1c8c00c8c4f116d 0xba41b680fd11a2 0xa429e85411142)) (q (w 0x1046038539015e 0x5f42bc8aed091a 0xec43e948b785ae 0x6c468c42d0fa7) (w 0x24049820b042e 0x90411e8b13077a 0xc0c2d1801715ee 0x15e42468491116e))) (q (q (w 0x1bc29c853d0a82 0x301c02080af0052 0x5a2bcc17d0ada 0x168e181884d1626) (w 0x85c45bc18713b9 0x8f40b8807b042a 0x27e2483caf70482 0x15040d98a4506b2)) (q (w 0x2576020806f0a72 0x27e41ac8c2300ad 0x6460281b3148a 0xba407e89070e46) (w 0x15042bc81bd0b46 0x2bc014806f0a7a 0x15b40208c070a72 0x6244fc457982fa)))) (q (q (q (w 0x1c8c0d98a450b47 0x97c10e821b04e2 0x10403785390a82 0x14e412f801701fa) (w 0x14e466c8722920f 0x6cc2d149618082 0x2584121825d00f6 0x104037853901fa)) (q (w 0x84c10d821d048a 0x16e02d81708b47 0x4e60c28139030d 0x1ec02d896193ba) (w 0x84c2d180170486 0x15e40de821d0436 0x14f4014806f0a72 0x5f60be856d180e))) (q (q (w 0x1d40d981711431 0x5f2036c07100da 0x80c121417d85a6 0x124c2fd42d390e6) (w 0xd943ae42d585aa 0xd8a2d1c2450af3 0x1d2c122875d108e 0x1040ea8b1d047e)) (q (w 0x27e403d81bd18a2 0x5f42b68c070a82 0x1eee3dd878a908f 0x259e0be82d10be9) (w 0xa44b382e90c49 0xd6402d888092cf 0x80c0b849698312 0x974440823f030e))))))) (q (q (q (q (q (q (w 0x25a40d98abb00da 0x25a6020806d03aa 0x23b2417cc4f105d 0x6420f895d180a) (w 0x1b44b4872303c2 0x1bc29e8541037a 0x15b40208539015e 0x259c07e884702fa)) (q (w 0x20ba476cc070052 0xc7410d8223109a 0x78400c841f030e 0x10403689690e46) (w 0x259c07e88ed037a 0x1bc29c8541108e 0x301c29e80af0052 0x1dba036c17d0ada))) (q (q (w 0x7540fe87230f52 0x1f5c1a180090fb2 0x7823d4c1bd037e 0x1ea40b58a3116c2) (w 0x1b414f85ad037a 0x301c2b6817d05aa 0x1b6057853d0a82 0x1d9427e8acf0ea5)) (q (w 0x26e41b2875f0eae 0x5f62a085390a7a 0x323c52b859d048a 0x97446841e19102) (w 0x2ff216ac21d043e 0x249c428874b0a9a 0x85c3e983f9085a 0x6dc16a85170432)))) (q (q (q (w 0x15b60db89491102 0xbd448d8c450d61 0x1f4c1fc842d0ada 0xb5428b8219042e) (w 0x1bc29c8541145a 0x123431881b70a7a 0x7842a48a250c4a 0x7c012802d077a)) (q (w 0x77c0f18003000a 0x14f405780290a82 0x1c8a016c1b700da 0x1ec52281df85a6) (w 0x1524318862483c3 0x1ac22b6c02900da 0x14e424c84c30a9e 0xa42a486250a7a))) (q (q (w 0x1c51247a980da 0xec425c8491013a 0x150409f8197085a 0x30dc02d413f8a72) (w 0xf7c55e842c8973 0x15041b6807501d6 0x10b2075c06f0a72 0xb541d88b3f0126)) (q (w 0x4ec0798a250922 0x3ac1b9813f06b2 0x2b3426180af00de 0x5c1698a990972) (w 0x150429e802d0a72 0x152431282f50c62 0xbd411c802900da 0xa403685490c4a))))) (q (q (q (q (w 0x1ec62781de81d7 0xb429e854113ba 0x1ac440c854c827f 0xb5629c853d06ba) (w 0x9bc1fc85391199 0x246c2a081e105aa 0x152431282f5027e 0x9be016802900da)) (q (w 0x1ec427e8a6f0325 0x78429e826f0d62 0xbd409f891b0a82 0xa403685490c4a) (w 0x2720f0c539005a 0x3f4137c005000e 0x17ea16ac1b306b2 0x854225818701ba))) (q (q (w 0x1c4049823d1576 0x14f425c806f04ba 0xb5412f80ea86bb 0xb4c29e84b906ba) (w 0xa409f81e1005a 0x3ae2a0853900de 0x8f410a82170271 0x12e41ae82d501d6)) (q (w 0x14e429e854105a6 0x4fc014802d00de 0x3745ea40eb83c2 0x15b44a440fd81fa) (w 0xb5661b8a25091a 0x6dc03781b306b2 0x4fc03685490c4a 0x3ac00b80fd03c2)))) (q (q (q (w 0xb521aec0290a72 0x3ac00b81e1036e 0xa42a486250a72 0x1ea44a442d580da) (w 0xf2466184010ada 0xb540c3831d0d62 0x3f41ae8c0500e2 0x78407580170e46)) (q (w 0x15042a48625027e 0xa403785390a7a 0x6ba075c1b700da 0x153209fc1b3046e) (w 0x1eac0b681af96d6 0x61c42881ad180a 0x80410b82ff0e46 0x4fc458833903fa))) (q (q (w 0x2bc03785390a82 0x3ac0db806d0a7a 0x312a09fc02901fa 0xdca0d9c8b10672) (w 0x17641ef8a791486 0x5b41de854d07f2 0x84c10b82050012 0x181418c872303fa)) (q (w 0x71a0b6c851036e 0x1ec29241e18a9a 0x1eac53c8401018a 0x71c0f083f90bb2) (w 0x5b418e8a230442 0x4fc3c088510366 0x14e42a08a5f1872 0x1b429e80af00de)))))) (q (q (q (q (q (w 0xa407e80eb1052 0x4fe4d386f6818b 0x291439182010485 0x23415c416d80f6) (w 0x15040c8807b02da 0x7864d386f0838f 0x51c2a081c70e56 0x3ac016806d018a)) (q (w 0x96c12f817c805b 0x5c1008517048a 0x14e40db80eb005a 0xf3a016c06d015e) (w 0x1e5c062c76f086e 0x3ae29c853d0a82 0x6f429c8ab9002d 0x3ae414802d01d6))) (q (q (w 0x23437881070599 0x5f60e285411286 0x5f43b6883d0df1 0x2ae439187350a82) (w 0xb407581bd1052 0x150406280af00da 0x31629c87970a7a 0x15043d58437035d)) (q (w 0x3ae29c87970a7a 0x99413b86750e45 0x3ac0de8aff048a 0xb406285490c4a) (w 0x2bc014854100da 0x1634534826e805b 0x3252036c265047e 0x13ec1da87c311e6)))) (q (q (q (w 0x56463084eb09f2 0x1c105806c818b 0x5c0628431144a 0x1d2c3d788710df6) (w 0x14e43c5876f0e6a 0x6f43cb853d0a82 0x152430780290a72 0x2562036c0af005a)) (q (w 0x183c0368ca30b6a 0xb4057806f0a92 0x241c482884c80db 0xa403781b70b6a) (w 0x316603802d015e 0x3ae2eb81f91099 0x29141fc81fb0f2d 0x12442cf803d0bb6))) (q (q (w 0x17cc1b981bd091a 0x16cc39180170c92 0x2bc0628b2901d6 0xb42a085390052) (w 0xdcc5708c9e807b 0x291461a89f882fb 0x5c020806f0a82 0xf40de817d0a72)) (q (w 0x1c8c07e80eb0b66 0x2bc0148b29002e 0x1b40628539005a 0x3ae03680c510ce) (w 0x183c4d985a10379 0x1bc03680c501d6 0xf2036c02d0052 0x3141ed81bd03e6))))) (q (q (q (q (w 0x17cc2a48653091a 0xa4037806d0bfa 0x2e943d5403d805a 0x2ca4391801900db) (w 0x1bc329831d03e6 0x10429c803d005a 0x20843b840c5836e 0x641b2824d12ca)) (q (w 0x1040f98b290e46 0x2bc06285fd036e 0x14e401e853d0a82 0x28ec48240c585ce) (w 0x1fec11f40eb97e6 0xd5410d82151046 0x27e20bec53d063a 0x89401480fd030e))) (q (q (w 0x1bc0de817d0caa 0x12e403d802d018a 0x95c1b240fd8a7a 0x27740378138835f) (w 0x89403d84b901fa 0x3140de817d0caa 0x3f629e806f005a 0x14e407e823f0651)) (q (w 0x195410f8a270082 0x1bc07581bd02fa 0x24da062c02d018a 0x152430780af0bfa) (w 0xf601e802d018a 0x22d2062c1590615 0x183c45e80eb091a 0x1cd2075c02d00de)))) (q (q (q (w 0x5a07ec6fb13b6 0x224c66a413994d6 0xf4016806f0ca6 0x716656802e82fb) (w 0xb43618cd500fd 0x71e01e88290a7a 0x7ee3168b4f0f7d 0x7ee0fd88e10dc9)) (q (w 0x7ec3da87c10c59 0x7dc0e241fb8b32 0x20ac0a3800903da 0xb40e38347062e) (w 0x1244249803d1052 0x10a20bec17d0bde 0x176c2d98ae1073e 0x24bc17e41c58bae))) (q (q (w 0xdcc43483d5002e 0x71e216839f016e 0x24bc187813905f9 0x2bc433c41398caa) (w 0x17ec01e8539002e 0xe3c1b685bc846f 0x51c0fd42b98006 0xbf406181ad1916)) (q (w 0x1bc29c81c7046e 0x22ec07580af0052 0x150401685f30bfa 0xda417e41c7807a) (w 0xf7410481c7002e 0xe1c013837310d2 0x14e40e282b90fd2 0x3ac2a080af0052))))))))) (q (q (q (q (q (q (q (q (w 0x192401e88bb0bf6 0x1cd2014c5f3005a 0x22ec2fd82850596 0xa424b8101007a) (w 0x7b40fc81f70272 0xb4037853903e6 0x22ec2fd81b701d6 0x1ed2014c03d02fa)) (q (w 0x18b43d7413991de 0x17cc07585fd0932 0x2042014c029091a 0x5c07e417d836e) (w 0x7de24781bc838f 0x5c0fb829f05fd 0x195410f851683ef 0x123c1a28201053e))) (q (q (w 0x3ac01481f7037a 0x14e4057802d007a 0xb62b1802980de 0x51c01ec65f0e45) (w 0x7640b640af8632 0x1534428819102c2 0x167412e879714f2 0x150401680af14ae)) (q (w 0x1a9c0de85390a7a 0x51c03780290bda 0x243c431402d8632 0x2b6417f40af8a9e) (w 0x29bc1e88ace81d7 0x1dbc29e8a49112e 0x1c8c07587970a82 0x86454e8563002e)))) (q (q (q (w 0x6f429c802d0402 0xa42f686a7053e 0x2a34640402d80de 0x220411e80250012) (w 0xa8c2a082f9002e 0x2144511830f053e 0x1bc2f686a70a7a 0x6f401683390686)) (q (w 0x71a075c0290a72 0x3ac2ec85d718e2 0xc3c14f82850ac6 0x17b435382231446) (w 0xb419c834300de 0xb629c8029037a 0x14e4075c01705f1 0x71e656888082db))) (q (q (w 0x51c0b68201062a 0x5b60de802d14be 0x7de319848d0bed 0x11142ca891b150d) (w 0x1b1c2fb863702d6 0x158c52f806f0a72 0x150441583bd191e 0xc5410b82190a7a)) (q (w 0x27820fdc1f70672 0x8de24b8581136a 0x20241ef88511909 0x8dc1c2838b06e6) (w 0x7ec2f586110c62 0x85c54e8ad903ee 0x20ac18a83bd0432 0x5b46478339002e))))) (q (q (q (q (w 0x14f452f85390a82 0x1bc0de802d091e 0xc520b6c0290ac6 0x18920fdc3391896) (w 0x15dc2fb849708e6 0x5ac599823d0896 0x2d8418a83430436 0x123c014853d0402)) (q (w 0x1bc211bca5f00de 0x644046872b020e 0x8dc00b8723031e 0x51c29c854102da) (w 0x158c0de802d14be 0xf20b6c1a30052 0x5b40928809053a 0x14f452f81470a82))) (q (q (w 0xa42b181bd005a 0x125c0808412805b 0x20fc2bb80090896 0x7dc0d68aad11ba) (w 0x27e41b4807b05fe 0x96c01680410cb2 0x14f40148563037a 0x4dc4ce403d8a72)) (q (w 0x6f44c888dd0012 0xb42bb81d90ff6 0x49601485630a7a 0x247a0b6c7fb0481) (w 0x5b20fbc48d0976 0x14f412d802d024a 0xf417a81f7037a 0x49632188e0807b)))) (q (q (q (w 0x14b40f0416d8dbe 0x1e2c0b681e18e56 0xf41a688030aea 0x104016853d0a82) (w 0x246c5bd403d837a 0x1d2c3b7808d02da 0x23ac393416d8f16 0x5b439141f78fce)) (q (w 0x14f42a0803d02db 0x1e5a01ec02d037a 0x15dc24b84990a96 0x17c42b18591155a) (w 0xb415280e30052 0x14f4428803d0082 0x14f42a0816d0a72 0x5b211bc02d037a))) (q (q (w 0x9bc1b38217047e 0xd3448d8183030e 0xa9407380dd046e 0x1bc29e8541007a) (w 0xf6020802d037a 0x5041c28137092d 0x18542b1837305fe 0x194c5f985b90bd6)) (q (w 0xf41a7880f0caa 0xa40de806f0082 0x2fcc1118904807b 0xd543fd8880826f) (w 0xec409a88b68283 0x2449c808f085a 0x76424b807b0236 0xdcc11f85730aee)))))) (q (q (q (q (q (w 0x2b342f586150982 0x16d42dc8a27044a 0x15040a086550ca6 0xb429e8539002e) (w 0x1bc01481bd0ac6 0x46e0de806f141a 0x4d63bb86610ea5 0x4d41c080830f75)) (q (w 0x1d4a0a0c24504ba 0x1e2a0b6c741087a 0x6120c3c7b1121e 0x65c03880db1062) (w 0x5b6198816c846f 0xfe42ec84b70962 0x61e0a08797030e 0x2b340ec823713b9))) (q (q (w 0x14f40378141030e 0x14e400b85630a82 0x24e44b0423780f6 0x8fc03d823704de) (w 0x1bc0c38a27044a 0xf400b811b0282 0x14e401481bd005a 0x1eea08dc5410a7a)) (q (w 0x14f408d888100f6 0x14e400b802d037a 0x41c3e1878a8237 0x46c3a586fb0e6a) (w 0x1c8a08dc53d005a 0x7dc37a4187907a 0x61e391808d030e 0x4dc44c41f78e6a)))) (q (q (q (w 0x20d4391423780de 0x1f9c122807b189e 0x15043ae878b0fda 0xa763d8874b0a7a) (w 0x158a152cc4f0f75 0x22da11bc237053a 0x8541c58497027a 0x2bdc11e8009042e)) (q (w 0x1ec02d864f0282 0xb4c2f685f10542 0x15045e181d7103a 0x14e400b806f0a7a) (w 0x46c11b85630242 0xa40de802d007a 0xf61318ab6805b 0x1cfc08dc0830fcd))) (q (q (w 0x5063ab87530da6 0x2be2a780af10f1 0x8de537890f151d 0xa762ec81f50ba9) (w 0x1da43bb86b711e9 0xa9615287228573 0x15040f988ad1652 0x158c0e881b70a7a)) (q (w 0x160216ac02d0052 0xb5424a82fd83f2 0xa42b1802d03a2 0x3334569872285ab) (w 0x26ec18b42ff805a 0x1d74194c361063a 0x2bdc5ae807b0fd2 0xbfc0f981f910d2))))) (q (q (q (q (w 0xa42b1802d039e 0x5c4a1873485ff 0xd3629c82d505fe 0x313a1aec4fd0eed) (w 0xbfc391834d0a82 0xbfc53681fe85ff 0x7fe01680290ac6 0x25521a6c5ed0b15)) (q (w 0x7cc016436783e6 0x17c415181268703 0x160442781d30652 0x2b2c2d981c506e6) (w 0x15041c085db0bae 0x14e400b83670b26 0x158c17f8a6d05aa 0x3f2093c029005a))) (q (q (w 0x20e41b98b7f050a 0x1d740938277181e 0x5c16a81ff06ce 0xa42b182ff14da) (w 0x5c0fb8539005a 0xb417f8a6d0a72 0x14f4014856305aa 0xd3207ec5410ede)) (q (w 0x1dba093c893067a 0x49c02081c583ee 0x158c4aa8a6d002e 0x1bc29c853d0a82) (w 0xa40168275036e 0x7e42ed41d381fa 0x158c5818ad083ef 0xbc401641ff836e)))) (q (q (q (w 0x51c656427581fa 0x98458183170482 0x224c19e81270bda 0x3f401681b700de) (w 0x9840ff41278052 0x61e0c381e083ff 0x150409381ff0389 0x10401680290a7a)) (q (w 0x61a093c27501fa 0x1cd42a0853d0082 0xb40ff804104ea 0x3f2014c0fd0052) (w 0x1f92016c02d05e6 0x2c94057418790a2 0x61c19d88a9033a 0x74c2a08797005a))) (q (q (w 0x14e407e804104ea 0xa601481270a7a 0x24ea016cc030dd9 0xcfc0b081890066) (w 0x3dc29c801700de 0x17da07ec1970052 0xa5440e82c10926 0x1bc5c041278052)) (q (w 0x55c23a41878052 0x1a240c782cb0326 0x185c3de41c5820e 0x177c0e241d38c26) (w 0x1c0a0f0c7930556 0x1cf43bb81e105d6 0x1bc29e8541110e 0x78601482c10052))))))) (q (q (q (q (q (q (w 0x1ed20ffc2c10051 0x1c6a13ac279159e 0x9e61b4819d0d26 0x9e419b83490825) (w 0x1c04083835b04ea 0x1e4439d8775183a 0x21444a342758c72 0x292439142798692)) (q (w 0x9e42a588511006 0x18e408384b511ea 0x17dc2188950820f 0x257c0ce82b50dd2) (w 0xb20cec4fd0fca 0x1bd40ce831d066e 0x1baa016c275020e 0x9d4016872f13ce))) (q (q (w 0x18e415c863906b6 0x68c0f081ff05da 0xa42a0853d0a72 0x41e1758028805b) (w 0x62c5c78c1909cd 0x15341cb841313ba 0x41c016419d91ea 0x177c23e819c805b)) (q (w 0x14e431c88510346 0x2c243a241078a7a 0x14f408387570e1e 0x2d8a083c245005a) (w 0x1eda0f0c02900de 0x7843bb8851159e 0x68c29e8541020e 0x41e29c801704d6)))) (q (q (q (w 0x34c2a6819d096d 0x11f4083861710a2 0xa429e85410bbe 0x14e400b826b0346) (w 0x112c15e807e820f 0x41c14c81ff0bee 0x1b42083c0290a7a 0x100c58886d31612)) (q (w 0x68c2a081350a9a 0x14e429e8851005a 0x4d4225807e826b 0xaf415a81e10bee) (w 0x14f412281070582 0x2e7465541078052 0x68c01481b90a82 0x7c00d8240826b))) (q (q (w 0x12342498145026a 0xb0415a82bf0bee 0x5c014853d10a2 0xb429c81b1020e) (w 0x4d430b81e0826b 0x5b425b41358052 0x216c103854d01a6 0x2bdc0478573047e)) (q (w 0x6ec2b1883f0012 0x112c14d40d390a2 0x1504069416d8052 0xb40d180290a7a) (w 0x4d40838539002e 0x1c72069c16d03c2 0xa406985f50532 0x784428802d0346))))) (q (q (q (q (w 0xa416085390a7a 0x1f8425a86ee81a7 0x152c43c8a811196 0x68c29e8851128e) (w 0x41e069802d0a72 0x251c1b0862709cd 0xc74218859b063a 0x185c15d86530bee)) (q (w 0x1bc29e81070c72 0x14e401681a30052 0xa6403f410781a6 0x14f41b0831d1456) (w 0x41c309816d030e 0x1a4c38441078052 0x41c39487570dde 0x34e016853d01a6))) (q (q (w 0xa2083c61715c9 0x15c0c14135856a 0x23a40bd8a6e80af 0x11020bdc19107c6) (w 0x1dd45c784e7021a 0xe5c0c787690e56 0x1e4a0c3c54b0a9a 0x61c1f1817b09d2)) (q (w 0x6440c7847d0a9a 0x100446c87b682f7 0x2bc27e83f90a8e 0x23844ba80fd14de) (w 0x5ec60e818f0202 0x51c0ae882b0012 0x150409a833f062e 0xa406981070bbe)))) (q (q (q (w 0x2be29e81a300de 0x1d5a07ec35d0ed1 0x5ec07e80af1662 0x14f40d1802d0bbe) (w 0x41c00481470a82 0xc5c0ae882b00de 0x34c09a8029067e 0x139c1f180fc815f)) (q (w 0x29bc11b84eb0322 0x26ac21882ef031e 0xcfc18b8147015e 0x34c0378107026a) (w 0x150429e80290346 0x74c0b68056815f 0x209418588f3063a 0x2fac07b819703fa))) (q (q (w 0x25d41228723047e 0x304403d80870e06 0x1a240c788e106ca 0x1d94499875111fa) (w 0x13f427c84fb0e7a 0x41c07e802d015e 0x68c037802901a6 0x1d1207ec5410a7a)) (q (w 0x5ee3c9816d932e 0x34c03781070eae 0x2bc29e8029005a 0x10c4630874a833b) (w 0x16240f441d38bee 0xd94256862b0422 0x1d3c4bc8acf0c7e 0x7863a0873f0ea2)))))) (q (q (q (q (q (w 0x1f9c46a83e3030d 0x17f430981e102b2 0x15341cb82ab0bbe 0x67407e81d30a96) (w 0x1bc083813508fa 0xa40d1802d01a6 0xb605785410a7a 0x1c8c11a808d0571)) (q (w 0xcbc1e081fd03aa 0x6ec0dc853d0a82 0x6fc16e82db0346 0xb0415e865305ae) (w 0xa401682950926 0xa545ab40af80de 0xa92069c02d0052 0x14f42a080d3024e))) (q (q (w 0x62057c0af005a 0x1c8c4118a07064e 0x10429c8541024e 0x1fc03782c10ca6) (w 0xb414a82bd015e 0x34c29e844b0052 0x6416085f68033 0x66014802d052a)) (q (w 0x15942f482851039 0x1cca014c5df0abe 0x10043a9402d822a 0x2a8c016406f8ebe) (w 0x2be24384851496 0x18603082090fb1 0x1074039853b0e59 0x3f61b2875681a7)))) (q (q (q (w 0x1f9c0a08083008d 0x20c371404782b6 0x11e0ac80470fce 0x1cd402389fd13b9) (w 0x1d4c48b870a808f 0x1f2a023c0fd008e 0x3f60db83a90c1a 0x51c0a783190e95)) (q (w 0x86c10f8baa824f 0x87c55087ac826b 0x10e4304414f8436 0x1c120c3c78b02b7) (w 0x61c0cec70f146a 0x149c27b86370bfa 0x10409a8a0d0a26 0x68e545872e830f))) (q (q (w 0xd8a0c3c187029d 0x6743ae8323048a 0x17f450685130a4e 0x1ba20cec1350c6e) (w 0x144c293870f16a2 0x6760ce82e9141a 0x1d5a0adc4f702b5 0x61c0ce815b0d66)) (q (w 0x56e5068513029e 0x139a0c3cbf51419 0x84c0c38439024e 0x49e10d8a0d09ee) (w 0x1c3c18a84391829 0x149c10981270e0e 0x4d431b85fd0a26 0x53c0ad821b141a))))) (q (q (q (q (w 0x203a093c5390efa 0x16d46574135834e 0x53e5ed80c70192 0x1fa0adc2bf0289) (w 0x1f6c3b04187936a 0x1c5435987ab0e96 0x1e40a78b830eba 0x148c29380550162)) (q (w 0x205a02ac5550aa6 0x564383886516ca 0x1e60f98147029a 0x154c02a85a30191) (w 0xb6c09640558aaa 0xc00381bd01fe 0x31c0f9821d187a 0x149c29c80550182))) (q (q (w 0x15542a985230a3e 0x311c50d40558aa2 0x1c5430d8055139a 0x1ae463a40558a4e) (w 0x22542ec85db0b6a 0x154c3ae872306ca 0x5643598c548163 0x1d2c3ae85270a76)) (q (w 0x1544e6880d0076 0x285413d80b0829f 0xec0de834516ea 0x203401f80370012) (w 0x2fa20cec055029e 0xb041b28245173a 0x240ce8341142a 0xdc01d803f029e)))) (q (q (q (w 0x1fa0cec055101a 0x2c203fc341056a 0xba441387d916ce 0x6f41a280370076) (w 0x1540a7880d007e 0x161c41b82fa806f 0x1fc0de8205006e 0x149c29b819d000e)) (q (w 0xebc01f814f0aa2 0xde3ae8055101a 0x7ea01fc8e10c35 0x1f9c48486d1050a) (w 0x1c8c36c86cf148a 0x1df4408881b177e 0x14dc29d803f0082 0x155401b853905d6))) (q (q (w 0x1565bc8a88807f 0x51c02a81b30379 0x149c29b82f1007e 0xde01b82eb0aaa) (w 0xd3c1b481271151 0x139a01fc0410376 0x23c439c407f89ee 0x1043be807f0872)) (q (w 0x155445280790a72 0x10c403f40b18a4e 0x149c03c80b10bee 0x155416082b5114a) (w 0xc5c0a388f080f3 0x1c3c39781a30e8a 0x1df41a582b500f2 0x14e429b85270082)))))))) (q (q (q (q (q (q (w 0x22a429a841280f3 0x1045c581bd05e6 0x154401b803f00f2 0x149c28f85230aaa) (w 0x139a01fc5390a6e 0x1df43d684390a12 0x1e2c29384f70a72 0x27d438640798a6e)) (q (w 0x1cd203fc08d1436 0xc143ae87150026 0x177c29385f9053e 0x14e401f8079068a) (w 0xc0c2ca88368027 0x20342a880130ac6 0x1e401b803f037a 0x1ba2009c5390efa))) (q (q (w 0x4245cd86ef0d66 0x63a058c77d031e 0x1df402a814f8d3a 0xdc29b85390026) (w 0x53c3be40138a4e 0x14dc02a8539029f 0x22d20cec527006e 0x39445641a38c1e)) (q (w 0x69e5de81d1089e 0x63c1b086270ff1 0x151431c8aa7063a 0xfc01b8b8b036e) (w 0x67448e8563034e 0x4c29c85370a3e 0x291415741b380f2 0x1a9413282770e46)))) (q (q (q (w 0x24742b181a70366 0x148c28f85370a76 0x4c0ce8539006e 0xf440041a780f2) (w 0x1f6c39182070012 0x282418c875d1422 0x2e2c0c78147197a 0x61c0e582d68367)) (q (w 0x186c0d9829f00c2 0x69c323864b053a 0x149c29b8539033a 0x6dc01f80370aa6) (w 0x1bfa009c0790026 0xde39c878f038a 0x185c14c81290b15 0x6ec29c834100f2))) (q (q (w 0x1df2009c19d0026 0x27a41b1403f9172 0x1c8a03cc32316f6 0x1d2c38a80791146) (w 0x14dc02a861b0eba 0x4a665d87aa80f3 0x67603d808d1111 0x283a0d3cac1141d)) (q (w 0x238436741b3884e 0x7160c781150e56 0x63a0e5c5b30d49 0x78617881d39716) (w 0x17720fdcb8b0825 0x2344ee41ff86ea 0x14e402081e0840b 0x78629b805500f2))))) (q (q (q (q (w 0x4c17581350379 0x1bea09ac1e100f2 0x4d429b8055134e 0x1e603c80410e6a) (w 0xd4c32982c50305 0x67c63d8411037a 0x64c39186d900f6 0x5643978c791422)) (q (w 0x14dc29d81470a5a 0x1e429c877d0026 0x1f0c37a4135831e 0x1df434e8537026a) (w 0xd4445441358a72 0xd440d08bf30082 0x1eba0d0c013020e 0x17f40f0c6fb113a))) (q (q (w 0x1df400988c9026e 0xefc33142378a72 0x182c2c986bf113e 0xdd41ca845f0b02) (w 0x158c218848b090e 0x7842fe85490bee 0xb341428287037e 0x177c16386390596)) (q (w 0x165c0ff41e198da 0x152424c85630912 0xb1c0f0860f116a 0x41c11b81bd18da) (w 0x1df409a80790026 0xdc3b941e18a72 0xb1c165828b050e 0x14e43be8c6d03c2)))) (q (q (q (w 0x1d2c29d8537026a 0xdc4eb8810806f 0x315c0a2413580f2 0x1c070822500ee) (w 0x3e402b81830312 0x1de310887d06e2 0x62457c8073034d 0x1e401b819b0026)) (q (w 0x15741ea85bc81c3 0x7e454280e1027a 0xdc0cd81b703e6 0x194c30a865500f2) (w 0x32642c041e18026 0x1b341fc83a90d3e 0x1c8c2ae839f148a 0x4ec09e80bf06e6))) (q (q (w 0x36c0c4805b1272 0x87c112861b030a 0x6f451389a1078e 0x4d429c853b03c2) (w 0x66c32a80770c2a 0x194c29b8079006e 0x32442c040778026 0x3242b181f503d6)) (q (w 0xf541ee891d0182 0x16f209dc36d06e2 0x14ec324813b0366 0x66c00985370a72) (w 0xdc01c807906aa 0x30402f83de8277 0x69c560807301a6 0x4c29b813b121a)))))) (q (q (w 0xdc01c80790336 0x1e3408d86e080bf 0x223c39f40738e9a 0x1f9c447875681a7) (w 0x1b3a069c08301a6 0x1c8a08dc11505ca 0x1ec046819d1746 0xc2c0fe811b031a)) (q (w 0x34c36886d902b2 0x14e430d877d00e6 0x34e09a80370a6e 0x157414e85b30999) (w 0x1e401b819b0026 0x13c43fa87228237 0xfe4041869f0ce6 0x4ee36f85cd0ba2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152283568488454),(6,396352503014408202),(9,16980386013),(11,15033811097),(12,1990871),(20,8375646064413279936594),(22,1035927976699158551),(27,139103321931928),(30,96218610016391),(31,14361509913),(32,1581239),(35,4908882928207596766042394513768496),(42,119859250954267),(43,544759510679549847462585991314),(44,66497229585940075653529739),(45,981886983751221391),(46,9298280512273448853643),(47,76473524221658950633070737),(48,8965964399369407283372),(49,15503999145),(50,864753257842081839),(53,53199119357152700186869899),(54,131945757900847),(55,8855365002463449587776),(57,8855419042363597520975),(59,9335169517712297115828),(60,139103321931932),(63,7895909108658549153839),(64,76473745654660274002067534),(66,981902378725490711),(68,465519862336850895076083253388),(72,72845861093901949281116299),(79,113261375783055),(80,117659959230615),(84,1040445325121503367),(87,8486430115491096485970),(88,7896071256941194838042),(98,50031806079018),(102,1761358),(103,563016481593196636),(105,76473413541192857967263804),(106,34456525915544701768908806),(108,623994323392752828322057257112),(109,8117414157133615882380),(112,76472860080324952177606804),(117,8265006136217973407912),(118,4243215057748434214934),(125,134156727894237),(126,76473598076213430681436333),(127,534854175943384603354314457224),(130,1841985993033531402),(131,1139544311152943261),(139,1139543208688459933),(141,9335137992516247699625),(145,9298276038911934242894),(146,102260688936977),(147,9335174021313803460781),(148,131954280636463),(149,8929066404873044705419),(154,139103321989306),(155,1139547611231649965),(156,9150665990447714467919),(157,328071584513255002018281163217783961550927),(159,1008889885857603610),(160,8043708263226202521664),(164,224855966588942),(167,14362542106),(173,7969808679346279465096),(176,8965964399368870273158),(177,68009751991586206961049745),(179,8265105228604384698515),(180,986391134678147211),(182,981886981737496641),(183,1094443435035156509),(189,1135026965347778625),(190,12953395353),(191,56825306493165181198278796),(195,8043627195683594010775),(202,14563418204),(206,96768432398351),(208,9335146999714495570072),(209,1139547611231617193),(215,7583834129),(217,8892344074404132757649),(218,222104838832168),(224,31131758528153741401669642),(226,927841588460838938),(227,103915594293274),(229,76473450488745644277498025),(230,932341891634372743),(233,117659959230490),(239,837764649587949614),(244,33853797224871843798065196),(247,126455515504777),(251,132505111232681),(253,8043744288724418265240),(258,981886983817781295),(277,1761370),(278,3288653839),(284,138551351525532),(291,8855301932278463569979),(295,508963937799495697),(297,4362412049),(298,37783396483980339681173563),(310,5301985306),(311,113259563843727),(313,106114953126033),(319,1080969475564880016),(320,7932924208295196278922),(327,757657087291571744494617780242),(328,34760011924701152962363398),(334,132506990543017),(339,1089987120515678387),(342,112434676557185976996888658),(347,133604757184693),(349,139102986346675),(353,43433863626774),(361,837765749569536142),(364,9187573055923462873261),(367,9298140900132626858063),(368,53199119357154349924098187),(369,68009751991577410062631048),(382,127006881947814),(384,136351657074840),(390,1135012671697158205),(392,69823804974949733995307183),(397,510091144433862215064691474567),(405,47832447197199),(406,131945757810735),(407,102815881314472),(408,131947905556559),(410,131955220553809),(427,9334921794992907485337),(428,5111711971772808855189187672096916),(431,563012082808250445),(437,216059672625224),(447,98531217830747915955060808),(449,1121523315976560841),(467,1135044011537080521),(470,16108036313),(475,34760417748571573528944716),(476,1094484123408851079),(480,8965964399369407144070),(483,139101979648157),(486,8265082710607321956496),(489,842269349196906635),(492,842272097505501199),(505,1094477526070321287),(510,138552357429341),(517,76170370064718250629636177),(519,1085497266461581488),(521,119859250954262),(522,76472675473257231524511897),(523,8892272009660383592600),(527,119859250946183),(530,52896887902249042893193350),(535,66528238903383),(538,34759827421229969580310534),(539,138553095626845),(543,6493974569610130817105),(552,1080981568514555930),(560,9335174031209408209068),(562,28110329535413350150782982),(565,76473561196225635710099634),(566,133605831123122),(606,963883582169399346),(607,133605831155925),(610,9187573055923462873301),(612,136903761952921),(613,594278926599015239825683587153),(614,123709622419609),(616,9335174019114981859481),(618,1135009371148746766),(620,106115557032093),(621,819738700904022040),(633,1094498968627798197),(639,9150566911255912357917),(648,37480131907821365445066780),(650,1139544312226996437),(651,8486322025807343861928),(652,139103053766856),(656,1121523314097250473),(661,569514684466392652439331405958),(662,981897980947316763),(663,1085497267669303457),(664,1080917242185039886),(665,113809654759438),(698,869290946961055897),(700,1572912),(702,72846304045474638944657577),(703,1089998668676251814),(707,9335142475223409205418),(708,36573880323514957748928556),(709,846779546229653676),(710,8597218666330316988586),(718,1085470876840091821),(721,1573041),(722,623997044361407791259610415304),(726,1094477526070411414),(727,309521584144435491192600977448),(728,842269899086766219),(735,1135039612752502985),(739,4612231016111686524976),(755,981848498159411250),(768,36574323099411523991601192),(770,8965964399368870363290),(771,97318457401482),(781,1843278),(785,132502963167313),(797,932341891634380939),(801,12482994203),(806,76170370380021355795865678),(811,213856219643910),(813,216055242899462),(814,33851841631294956146851856),(818,222652312666118),(819,224851335921670),(820,436899747497435195),(822,2269453),(823,33853022367048455967801360),(824,96768164479022),(825,8560329705974331482318),(827,102816619585650),(829,1139516821147631770),(830,3187015),(831,1139543762806513837),(832,3186983),(833,846779546028261515),(834,218258695880776),(838,837769592356388891),(839,102816082640961),(842,53332421566489),(843,1837521980254511180),(844,222656742391880),(845,9335146978822566682758),(847,1035945567408742414),(848,224306009833544),(849,3959660558),(854,186372858675272),(855,186368428949510),(857,4362559517),(861,869297544030847121),(862,1843286),(866,65893393987040002136227978),(870,1080969473349263407),(883,614088083216596963906486075542),(904,1080983769819512846),(905,1035930179346415643),(908,9335147007960497430700),(911,1139544312495177909),(912,4169428084752130891850),(914,1080959577744744497),(929,9150593984536695742522),(960,6899861494274374975636),(989,14631256078),(993,6107389974),(994,842270992692158489),(995,1008908577555570715),(996,100617260703894),(997,1117024664621293736),(998,9150666051479267770566),(999,119860392173706),(1000,116562259992721),(1002,119861130215580),(1003,842272097640358027),(1004,1094478076094898346),(1005,7583834159),(1006,8855419025868775497821),(1007,50033618018359),(1009,981890284366561370),(1011,6107389966),(1012,1094477525801844870),(1013,136355079839911),(1014,68723839295536),(1015,138555110105300),(1016,109962371203209),(1017,3691192334),(1019,139104596893867),(1022,1139547611231568050),(1023,106114416181401),(1026,1135009369000992782),(1027,76473745659151227903459503),(1028,102814874558598),(1029,3099395317540793450536),(1032,12953419929),(1033,1040432131049119914),(1034,626472622208433566263493066932),(1038,1040432131183337622),(1039,9150593984536427307062),(1042,213310893555784),(1046,102815948316811),(1049,842273747645841542),(1051,1139547611231748312),(1053,1085494517078286505),(1054,43434400669721),(1055,1040428282691068039),(1056,1044962120432017583),(1057,1040432130981970062),(1058,73148498570792074580975638),(1060,71333523232276441975726225),(1061,8523413693231168536719),(1062,9150670557827942449320),(1063,132505715417264),(1064,1135030266030686301),(1065,4362461201),(1066,66528037625944),(1067,8929070911221921120426),(1068,7637789816663504404615),(1069,1135039612819210412),(1070,1135039609061081257),(1071,846779546028187787),(1072,76171477306276163790143656),(1074,12550840474),(1076,842272098110193806),(1077,50033617985565),(1078,1135043461982617789),(1079,1918659564040838266886),(1081,837765749099577482),(1082,132505379938511),(1083,72846488503903778604712080),(1085,136353803935833),(1086,1117027414004408500),(1087,76171477315273469722058935),(1088,103915594293390),(1089,69520134529876093897367686),(1090,9335169527061367455956),(1093,1085497268072161446),(1094,9150688575525389566132),(1095,62126769537041),(1096,9335174025712856965339),(1100,136352328163480),(1101,9298280542513307254996),(1102,66528238821401),(1103,1139544862251253964),(1104,9187577558973267247304),(1107,136355549880520),(1109,132506252378321),(1110,1094477526070509718),(1111,1094477526070542490),(1112,869297544030929050),(1113,9335169527061367455961),(1114,136905573990569),(1116,5838684185),(1117,1094498968359362743),(1118,1139547611231699154),(1119,562985691509047322),(1120,534852967607865303783185719431),(1121,8043600134497370824774),(1122,27506161805062804009533446),(1123,127007620407462),(1124,139104597278893),(1127,8855473088860210716719),(1129,1121528813870252208),(1131,27506272503542194532073478),(1133,1837521980254421017),(1135,8523206506205483950226),(1136,5301813265),(1137,3959660566),(1138,96218407903247),(1139,515043509127709532471063355532),(1143,62128917250127),(1144,5838921754),(1145,66526963687497),(1146,68725987041368),(1147,508966136890007569),(1148,48384350666807),(1149,1040455771018903687),(1150,1135026965348057102),(1151,136904701657257),(1152,8560329705974331457736),(1153,1121530463808970968),(1156,5838921778),(1157,73752592536779443454320793),(1158,1139544312227045589),(1159,68725987041360),(1160,1121528813870252205),(1161,224855966466058),(1162,9150666051479267770439),(1164,26297235985448724523532298),(1165,106114483200145),(1166,9003105606939157643476),(1168,459421589025406982),(1169,1450049),(1170,132506990542913),(1172,106114617417881),(1173,50033617772569),(1174,8855365002466603425834),(1175,1139540462862344379),(1176,5838921742),(1177,1135026965348057115),(1178,16711688364),(1182,27506272508047443628711959),(1183,27506272508047443628711954),(1184,66526292623385),(1186,65288746488181016082055303),(1189,30830486416546749686562822),(1190,9335174029560409325768),(1191,75264524642109967228846280),(1192,68725584314397),(1193,544757697290793403921059741836),(1195,139103053611165),(1197,132503232192657),(1201,1008927827197239452),(1206,51132592922694),(1207,15089796983700009967634),(1208,102158438020457321854566470),(1209,4543774792309250267780996622565512),(1210,9298140877039728304144),(1211,1089975025887764626),(1212,53332421501005),(1213,102815881289882),(1214,19646963250823611354791942),(1215,118207768879242),(1216,463919145969926223),(1217,1139547061408858300),(1218,1139531660124684353),(1219,121510733349021),(1220,1139544311153041589),(1222,8929061901822569136274),(1223,63227757641747),(1225,75264524642109967430238414),(1226,9298280542513911234761),(1227,8389140539),(1228,1139547609687875765),(1229,3800466176182080118798),(1231,119858982518871),(1232,1139543211641249949),(1233,8043465042451602530383),(1234,614090803558139187331616596134),(1236,1094478076094898330),(1237,1121529911972421813),(1238,53199119357155448965939336),(1239,28110587807869520008265734),(1243,9297843628468534370351),(1246,1121529913046376658),(1248,136905372598441),(1249,900812295659192457),(1250,1094477525197996179),(1251,66526963753040),(1253,9335169527061703000269),(1254,1843290),(1255,76473708765688919074701484),(1256,544997683829080129),(1257,517963990832963606),(1258,517963990832963654),(1260,517963990832963609),(1262,119859250954254),(1263,139104932995265),(1265,96768768565387),(1266,65288156192370657376403591),(1269,515036255499018370953050669192),(1270,851283145454321821),(1271,103916399558813),(1272,8389140533),(1273,1747432393037717551),(1275,123709890822301),(1277,8043744270030169915471),(1279,1085463729074946190),(1281,5838675982),(1284,1094478076094660755),(1285,70427603630808318149271692),(1288,5301780497),(1291,1139531664017686696),(1293,6107144206),(1294,11207630870),(1295,1040455772024528918),(1296,9150670557827942441133),(1298,8966135548799832473746),(1299,130304208887976),(1300,6863013050368560021639),(1301,1135009371148263485),(1302,1085495065290580110),(1304,119857237680263),(1305,1040450824424702118),(1307,127008760782983),(1308,131948375310384),(1310,1859699),(1311,71333560143779537324466315),(1312,65894353240215193989414934),(1314,113259361722383),(1315,1139534415548342445),(1316,5301985302),(1317,48384350765111),(1318,927843788289327131),(1319,927847080649941007),(1320,25390246454815972804149254),(1321,43985767284783),(1322,846779546095444138),(1323,846779546095444141),(1324,9335169527061367193780),(1325,824256600088977543),(1326,981897980947062806),(1327,102816283992218),(1328,136352328212647),(1329,8265123232005697019962),(1330,8523413693231168536710),(1336,9335169526511208620205),(1337,842269349196808334),(1338,6899893027718841974926),(1339,136901278662809),(1340,1080977169931051089),(1342,100616858042521),(1343,12282331289),(1345,1085463728604979342),(1353,8929070911221920907410),(1358,98967926169768),(1359,12081045675),(1362,74960485208100112405037194),(1363,1139544862250991788),(1364,1139542660073611445),(1365,96768768680078),(1366,869293695874416782),(1368,123709286932626),(1369,1040445325188653191),(1370,1040455770549117063),(1375,6494042137350181625991),(1376,123709286916241),(1377,96768768532615),(1379,132503232192687),(1380,1751950284638208006),(1382,130303873360038),(1383,62128917282895),(1385,12483682473),(1387,1008906382290452530),(1389,47834057613329),(1390,72543150100227312495427638),(1391,1040455772025577647),(1392,132505379938449),(1393,5111783787408283668599256194359496),(1395,9150548933144977547322),(1396,1117015867252736089),(1399,1080981022584717456),(1401,123159664853081),(1403,96768768655499),(1405,562999985562935346),(1408,79171347423311),(1411,1139545409590984885),(1413,1008925627905581208),(1414,73146875099735434166681735),(1415,435805674616520401644369838214),(1416,7600761199081552486428),(1418,9298167937122211668057),(1420,837766299459616934),(1421,16711606444),(1423,517963990765748250),(1424,9150666051479267508390),(1426,1080987069696835665),(1427,932341339932188806),(1428,6863013053119621095596),(1429,136354877808745),(1430,73148277209932459902959638),(1431,130302598029450),(1434,8892267494516890919078),(1435,114910240563337),(1436,120402966142999),(1437,62871780364736984255660168),(1438,842259452384067718),(1442,117657945710681),(1445,136347831410803),(1446,842273747646120104),(1450,6899906535768945041562),(1452,4464630029828476837910),(1453,65893172301802461796417558),(1455,76473708779200820958167212),(1457,139104597278901),(1458,139100906021032),(1460,9298140900133163728983),(1462,63225878470678),(1463,102816082657450),(1464,1139513522210095258),(1465,120409946644614),(1466,846779546028318867),(1467,69521277926219656408457238),(1470,4169428079254035374094),(1473,7674696810111240904840),(1474,69519950035413760782459014),(1475,1121530462130905259),(1476,102262299353139),(1477,117659959230487),(1478,16443080872),(1480,544755279439118145865691332752),(1481,74962256293718160435437736),(1482,6862981525173181931655),(1483,1089974476467519658),(1484,12214124566),(1485,963872585039691799),(1487,463918595677175855),(1488,5838921766),(1491,1008919572671488015),(1492,3154296849),(1494,94012271190042),(1495,105562780336144),(1496,136353804386393),(1497,1080969475564880044),(1498,517946396431925270),(1499,1013416031648342161),(1501,16711516313),(1502,1099011913835569335),(1504,463918595744325646),(1505,1067480117562171565),(1506,299616854830509825973505589292),(1507,1824026575072108616),(1508,98967926202513),(1509,1837537373954220104),(1510,846779546430816403),(1511,10847144907794660253719),(1512,74962256293718159898493070),(1513,837765747488931879),(1515,824255500577259655),(1516,213858971246598),(1518,508963937799643153),(1519,8966135553199758000274),(1523,96768768688167),(1525,213858702778378),(1528,8966153567598267482258),(1529,1139547611231649980),(1531,1067455378080784423),(1533,62870636594536924620898443),(1535,1139544311153205436),(1536,76472675437226785036771473),(1538,1121528812594897041),(1540,941366133386502310),(1542,62871558931738411075223692),(1546,98414076256338),(1547,13824811030),(1551,47834057859089),(1552,9298276030114096889970),(1554,102816283836481),(1555,522480784801194034),(1556,12214525978),(1557,12214525966),(1558,927841584635559950),(1559,136900741759129),(1560,53332220174353),(1561,47832447180817),(1563,133605830647955),(1564,130304678666394),(1565,1049465170840576134),(1567,12214525975),(1568,1269782),(1569,562999985562935343),(1571,9664323599),(1572,100061397245999),(1573,869298094256513184),(1574,842268248410013742),(1577,12215279703),(1580,702640712814125072),(1581,702640712008826895),(1583,8043708259924848369686),(1584,50583642456123),(1585,1134986279256711183),(1586,16106659887),(1587,842269349196734606),(1588,5030592244737567310703811434872919),(1589,3357699279667998179350),(1591,8929269093796928954574),(1593,62870636662092568835793031),(1596,47834057793561),(1597,824254950418817166),(1598,12215083095),(1599,76473745663672971553325268),(1601,139104933027954),(1603,1139543210835968173),(1604,463919145969901590),(1607,106115422871725),(1609,1085494517279613073),(1614,1080983769819512859),(1618,517946396431958042),(1620,927847086018904111),(1624,11678122049),(1625,65893393987035604089716874),(1626,98417968996495),(1627,29319735037954828017942534),(1631,73148055830977081713885206),(1632,69521130482871455388450832),(1634,119853277700121),(1636,8892141387679607881870),(1637,12885827631),(1638,16107700271),(1639,8855419025868775350319),(1640,14315218390085811142728),(1641,1572924),(1642,1573053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084314 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec29682e50389 0x34c08d88ab121a 0x14dc29d81bd00be 0xc7401b85390efa) (w 0x17e03c807706aa 0x14ec18e83610281 0x6cc09a853700ee 0x17c00989cb006e)) (q (w 0x4543e4873481a7 0x3740c0411b8202 0x122206ec2a901ce 0x1cba09ac845122a) (w 0x46c09a413b8d1a 0xf742ae849901ba 0x221444f836d07aa 0xdc0cd80130c42))) (q (q (w 0x14dc069861b00f2 0x17c2b385390efa 0x1c8c046869e81a7 0x15741fc8ad300c6) (w 0x14e42b380d3098e 0x1e401b819b0026 0xd540de861b00be 0x38202fc07900ee)) (q (w 0xd4c07b86530c3a 0x1e401b80130376 0xf5445585bc80c7 0x66c267855d0caa) (w 0x194c30c8079006e 0x1de031805f0026 0x3f40ce86730d3d 0x49c10c861b0ace)))) (q (q (q (w 0x2fcc1ea80771342 0x14e429d86550ca6 0x17c267855d07f2 0xdc0cd801300c6) (w 0x29dc02f407780f2 0x1dc1aa803700c6 0xf640c9403780f2 0x2e2c30d81ed00bf)) (q (w 0x6f417b853905ce 0x18e00980371332 0x1de3af86cd06c9 0x63a03ccb5f0ca5) (w 0x1df438a814d0236 0xd1c1a081bd0f16 0x18c009803700f2 0x322069c5390a6e))) (q (q (w 0x1b5a06ec03903e6 0x4d465f877f111e 0x454172873481c3 0x37407080fd8efa) (w 0xdb41b883dd09ae 0x155c2ac88b30b7a 0xd040de85670932 0x4c01b8079063a)) (q (w 0x14e429b80630c36 0x18841b6889e81bb 0x3162070caef102a 0x6ac07e818f1422) (w 0x1e2c00980e10aba 0x14ec29c85370c36 0x1c8c131819c81c3 0x1c8a07ec07f0326))))) (q (q (q (q (w 0x69403fcb6f00fe 0x1fa08dc5390c36 0xe40a2407f868e 0x25da03fc10100fe) (w 0xe40a280e305ca 0x227c23c807f01fa 0x46c2ae8ac1083a 0x34c18780dd01c2)) (q (w 0xd041a381bd0f16 0x14e429b803700f2 0x1e600980630c36 0x2dc403fcb8b1881) (w 0xcf44e782bb05d6 0xdc00980790082 0x63203cc53900c6 0x1cd4120811500f6))) (q (q (w 0x99417281ed0efa 0x162c0a382c1037a 0x4c3298037062e 0x1eb203cc53900f2) (w 0x34e3c5877d184e 0x194c2fe8079050a 0x1e629c85370026 0x1de43c8889d0de9)) (q (w 0x2d144ec86fa81bb 0x3743d7877d0f5a 0x1e400986530bfa 0x18e29c80630a6e) (w 0x18c03cc33d19a9 0x1e401b4063806e 0x3761dc838c80f3 0x1b12070c1d105f9)))) (q (q (q (w 0x2ab4341828504de 0x5f40d081ed0596 0x185c0de853b176e 0xdc03180790ca6) (w 0x1df408a85370026 0xa1416540e38a72 0x38c08dc58b01fb 0x1df408a803700f2)) (q (w 0x38e02087350a72 0x49e14f81870f91 0x1df209ac08d0461 0xc640a385391852) (w 0x1b7a09ec03700f2 0x1eac2e4817d880a 0x61e12282650c36 0x19520d0c40511ed))) (q (q (w 0x185c0de86150396 0x18c00980790ca6 0x1eac0d086de834f 0x61c0d381a18c36) (w 0x162c3ae86550b56 0x1e43298617037a 0x38c009803700c6 0xf434d899e830f)) (q (w 0x6f4189858b030e 0x4c03c86530c2e 0x1df429b803700c6 0x220c3c13d0a72) (w 0x4d20d5c207007a 0x6ce39187ab049a 0x185c0de8277034d 0x4c03180790ca6)))))) (q (q (q (q (q (w 0x72c0d9861a8397 0x185c0de875d0356 0x7f407180130ca6 0x61c0318a09027a) (w 0x4d20d5c03700f2 0x4d625e86df0496 0x185c0de8265034d 0x4c03180790ca6)) (q (w 0x6ac09a87230342 0x7f40c38317050a 0x1d7432a85ab027a 0x38c29d801300f2) (w 0x2b0a071c539006e 0x18409383c103e6 0x6f4071829f0f92 0x18c03c86530c2e))) (q (q (w 0x291c01b80130a6e 0x1c8a009c013006e 0x30413f40378fb6 0x40784061843a) (w 0x18e1608b628003 0x1e63ba81390f39 0x2652071c88114f9 0x11845f940f18bbe)) (q (w 0x4d62948bfe824f 0x119209cc517002d 0x244c34b413d8736 0x49e09b8126830f) (w 0x1d4a0d0cb4d05ad 0x1d7c369853b049e 0xcc4f241a78b0a 0x6ce020875c8357)))) (q (q (q (w 0x26c0ea89230481 0x5120e5c1b31962 0x181c4f541d188d2 0x7fe2a78b2c83c3) (w 0x1041c480e11549 0x8de29d80170006 0x92e16b81f91699 0x2fc2126c7db0f31)) (q (w 0x93e29f8005053e 0x1ecc10784631789 0x1f6c1b083650c5a 0x153c2a583c50c5e) (w 0x1e0c34a879084eb 0x9d629f81b304ea 0x9d438089d10df9 0x93657481b3049a))) (q (q (w 0x1e9c3d189d10f29 0x14ec0d98ae9049a 0x1e444ec8700849b 0x1c8a13ac7830f72) (w 0x19ba126c24f049a 0x152c1bc83c509f2 0x2ba437b89d50a9e 0x1bcc37c86ff0a76)) (q (w 0x72c05283e10dea 0x2502052c5c10a7e 0xac42c442778872 0x18bc27d84f9041e) (w 0x152c1b083650c5a 0x9de13b87a50f36 0x83c12486031015 0x18bc2318399078a))))) (q (q (q (q (w 0x153c1b083650c5a 0x9263c787870a96 0x2ba412482770ef9 0x9260d980a50a7e) (w 0x1e0c3c886950f39 0x934052853b0492 0x5c127853f0e46 0x248c0d940a58a76)) (q (w 0x29611b80a48493 0x2940ea82490481 0xba4052c1cb012a 0x92629d8972846f) (w 0xfda126cc650e45 0xdc41dd82490042 0x93420c8c0512b6 0x14fc00181b30082))) (q (q (w 0x6f40e58237012a 0x8605282e705ba 0x75412082dd1791 0x72c04a80a50042) (w 0x327445c86fc8043 0x2960028b0c812b 0x7420e5c00310b1 0x3942d641d188de)) (q (w 0xa7c45d8bdf01d2 0xc04c8882846f 0x291434f8ca88493 0x80412f823c849b) (w 0x7e4590424f83aa 0x47405242778af6 0x13e41ff86a084f3 0x25e446d854b0a9e)))) (q (q (q (w 0x9fe5fd800884f7 0xa1e21d810f18d5 0xa564b7896d0d2d 0x202a14cc2b51039) (w 0x83c1cb84ad0562 0xa6e1b0862f0c56 0x1a64152c4ad0a95 0x102420381b5178e)) (q (w 0x6d64f8825304a2 0x63c1b083070595 0xaa62e7858c84a3 0x82c00481191131) (w 0x5640c642af8082 0x95e12b87ec8573 0xb1627c84fb1049 0x2cea16acb5f154d))) (q (q (w 0x51c0c64045808a 0x640208b8b00f6 0xa1450184da85f7 0x19ec02080190efa) (w 0x11aa17dc07b05f6 0x7b418981bd0c2e 0xbec12042fd92f6 0x323c52a801905fa)) (q (w 0x20c39542fb867a 0x20c3ba42fd8d9e 0x204417d42ff8dca 0x1c640de42fb991e) (w 0xbec134826104b6 0x12ac3d7425b867a 0x9a455442fb8efa 0x176a187c261037a))))))) (q (q (q (q (q (q (w 0xc9e0fc81ed1812 0x6b451884170089 0x18c0bc8963165e 0x14fc19381bd10ca) (w 0x260c19e881106d2 0x201c5cb82d5040e 0xcf412d830f0082 0x13bc2a140458a76)) (q (w 0x5e6009886500c6 0x6b413781651525 0x176c12080b70a86 0x5e40de81f903da) (w 0x204416a80450026 0x1041878369100e 0x161a022c25b067a 0x10412d80450402))) (q (q (w 0x1534265854a808b 0x2de02084f715ae 0x19fc05b853f01a5 0xbd43fb892f0bfa) (w 0xa140dd821914b2 0x10419e85870cf6 0x51c02081d2816f 0x86452c82f5016e)) (q (w 0xcf402085870376 0x34e5d486d8816f 0x59627b814709cd 0x10e40b28c150cf5) (w 0x144c3918b8b01a6 0x296417a80b70352 0x86462585fd125e 0x1df43d685870fee)))) (q (q (q (w 0x6ec022833d0082 0x1fdc3078300816f 0x4c00b40d38082 0x1fc4584165808a) (w 0x10405b816501a6 0xcf43078aa680ff 0x1cd205bc9df00fe 0xcf408d40d38082)) (q (w 0x10403f80451716 0xc532404581a6 0x1fc408804481a7 0x1fe2fd87ac808b) (w 0x1eb208dc431090d 0x20c5be41658ffa 0x6a64e287ac82f3 0x19a0d6c0190f59))) (q (q (w 0x12405380ef0cda 0x19144f884330422 0x25441b1817702ea 0x24ac50d83330a0a) (w 0x1260a6818f021e 0x53402483b309d1 0x1df43c587b10a0a 0x14dc00c875d0e2a)) (q (w 0x12629d876f0026 0x210c12082dd1539 0x23439182e703ae 0x310c3a0406780f6) (w 0x29e13687770ed2 0x194410f8a5701d5 0x6405b81bd16ca 0x1943d540198026))))) (q (q (q (q (w 0x184431b8585016f 0xbd421383f91582 0x25c2a140eb899e 0x3ac39140ef802e) (w 0x15c0a288810086 0x6f4024882d01f2 0xba445a82f5025a 0x154c29c861105de)) (q (w 0xc29b855b0aae 0x1d7202bc36f000e 0xc744f1872300da 0x1a407c81890302) (w 0x156c17a84270aa6 0xba433988ce80db 0x14e466780650b0a 0x186c2b3853707f2))) (q (q (w 0x80c5dd40eb8a76 0x1b40758723047e 0x5d6560842705ea 0x1c8c213827301d5) (w 0x86c5d941779792 0x5dc07c82f50312 0x156c2a980bb1792 0x1c8a0bbc2ef084e)) (q (w 0x1b40ba80eb011e 0x109c560817705ea 0x1934623869e80db 0x14ec29b83f90a72) (w 0x85c0c441758026 0x4b20e9c23f1102 0x2cdc0a2802305d2 0x74c0de421184de)))) (q (q (q (w 0x74c126872283a7 0x5d40e9c0f90422 0x14e43d68567129e 0xbbc1b7855307f2) (w 0x155c29d8aef05ee 0x1220bac55b05ea 0x14e40ba84c503a6 0xbdc177855307f2)) (q (w 0xbd42ab853b15de 0x14ec12641758ab6 0x253a0e9c3f90a72 0x14ec39181d30ace) (w 0x11e41088cc90a72 0x2a7417a86370c22 0x2bbc17b81750ba6 0x14e429d836f05de))) (q (q (w 0xbf20bac5570ab6 0x14ec0e242119742 0x9360a385390efa 0x6f410e821b030a) (w 0xbd4177804905ee 0x154c00982e91136 0x96e0ba85570ab6 0x14e43be8c530bed)) (q (w 0x12402342739562 0x86c12681850632 0xbbc17a8a9d0506 0x9142ad85530a6e) (w 0xea421583d703ea 0x14ec0ba88ab04b6 0xd940d3404785d2 0x2ad20d3c7230d9a)))))) (q (q (q (q (q (w 0x11c17a81a70ace 0x4c2ab889b1156 0x2e8456e41a782ea 0x14ec57b824d837e) (w 0x90212dc5390efa 0x14ec12d809d049a 0x1da126c5390efa 0x93439186cd0b96)) (q (w 0x226c2c288ab034e 0x5d42ab83f90026 0x1de174804705ea 0x172c56e8c330dc1) (w 0x14e43be853b0d9a 0x9cc1378240834f 0x24742b981a70e46 0x14dc29d85850c62))) (q (q (w 0x69e16c83f90a72 0x2e8439787e70e4d 0x14ec03d809d0fae 0x12429c877d0a6e) (w 0x96e06d88de849b 0x6fc126823f1102 0xdb41eb838d0b02 0x6f4024855b0aa6)) (q (w 0x96a137c5390a76 0x93411f8881042e 0x9bc1b988c7037e 0x6f4024855b0aa6) (w 0x1604463838c849b 0x14e429d824d03ba 0x1c8c52283ec83bb 0x16041ba80270482)))) (q (q (q (w 0x8ca126c61b0a76 0x7643918a450d9a 0x69c0ee824d037e 0x14ec03b81bd05b2) (w 0x11c17a817507f2 0x1de17b82ef05d2 0x141008ab11449 0x2914391852b0a2e)) (q (w 0x186c29c85630d3e 0x69e1fc81bd0a76 0x1dc0d383a715c5 0x11c17482ef05ee) (w 0x11e2ab801302ea 0x1a7a03bc1ab03c5 0x14e4120817580f6 0xfe429c8174834f))) (q (q (w 0x5dc0d3872282eb 0xbdc03b869f011a 0x11e430d855b07f2 0x155c21185a51142) (w 0x14e40098047084e 0x18c4637407785d2 0x69e29c80770a76 0x16143918065199d)) (q (w 0x28ac062874a8357 0x8fc0fe87e30eba 0xd6405e80b50356 0x3940de8a5f028a) (w 0x11ec22a82a701d2 0xfe400981a70c6e 0x109c30d855b0aa6 0x155c17b8537008e))))) (q (q (q (q (w 0x14e417482f505de 0x1c8c55a8008816b 0x159c036817701d6 0x2d407a80f905ea) (w 0x1074213807706e6 0x5c2036c0470846 0x11241a1805b00ae 0x3e423d81810312)) (q (w 0x1240388ac10c22 0xbbc17b82f5037a 0x154c29b804700da 0x104a023c5570ab6) (w 0x2e2c17c891b0d76 0x22d40de80470ab6 0x15e2ab85370a72 0x204c3918041016d))) (q (q (w 0x16141fc821b170e 0x28e2036c5570c6e 0x16c0b8806b048a 0x14dc03680db030a) (w 0x11c2ad855307f2 0x161421384231142 0x12403885570c6e 0x11bc0c4406b8082)) (q (w 0x1c40358343177a 0x6f402b80410092 0x156c2a98611116a 0x12202bcac10aae) (w 0x1b7a035c3430672 0x186c036c6fb15b6 0x14e43be8057008e 0x14e4036877c80af)))) (q (q (q (w 0x2e5a03bc0470c36 0x2d602083391896 0x1045c585370825 0x6f405a891b0a72) (w 0x15c023855b05e6 0x2543bf40b580ee 0x32d4170806514be 0x28dc39180a30b0a)) (q (w 0x5d440986731096 0x156c1fc85390a6e 0x14ec0db82f90c36 0x28e10a821b084e) (w 0x744c6834301b1 0x2fc44080050fe2 0x88410d80a3161e 0x14dc2ad80130a72))) (q (q (w 0x109c2b381b705f2 0x2de5eb84248147 0x26b410b83150409 0x14dc3f882d1017e) (w 0x156c05b87230c36 0xb5c189841e817b 0x6141138b0f003a 0x154c29b8071135a)) (q (w 0x2f406c81b70ab6 0x156c29c8537016e 0x109c20e80130b76 0x14e400980d8816f) (w 0x15405840bd8a6e 0x14dc29c80bd0402 0x2447d88a08163 0x62402d831308f2)))))))) (q (q (q (q (q (q (q (w 0x2c44a980db030a 0x2dc0598a3f044e 0x155c2ad85530a6e 0x16ec2b381b705f2) (w 0x2d40518427083a 0x15c00983a700ee 0x172c228405b808e 0x51c23c86370b0a)) (q (w 0x14e44a981850312 0x156c2ab855307f2 0x2ec12e80d9008e 0x14dc051805b048a) (w 0x4c02b83a70a72 0x11c05a8077084e 0x28e529872280b7 0x15fc1ba838d107e))) (q (q (w 0x2c629c853b0aca 0x1a7c03d808d0ce1 0x7b40f980b111fe 0x186c02d81bd03f2) (w 0x14e402b83a700ee 0x25202bc3f90026 0x14dc391858b00ca 0x29940df8b9880b7)) (q (w 0x1eac2e58245156a 0x2e2c3be856700b6 0x2202dc53b0a72 0x2cc05c80e9005e) (w 0x60c2b9857100d2 0x1242fa85f70312 0x228402d855b0aa6 0xbb40dd83f9084e)))) (q (q (q (w 0x28415e82bf056a 0x1614023853905ba 0x15c16086370752 0x12402d402f8aae) (w 0x10ac45083d70312 0x156c2a983f90a76 0xafc15a82ed0376 0x161402382dd057a)) (q (w 0x15c16086370752 0x1c8a023c02f0aae 0x11540e980050a56 0x174c5c8847b0092) (w 0x11c20d89031156 0xaf416e8637005e 0x6ec17682c1057e 0x14dc29d80570372))) (q (q (w 0x156c2ab85530a72 0x1d4038842a805f 0x6241eb8b90808f 0x1d1202bc2bf057a) (w 0x1e4c36c878d04ae 0x14dc00981250eae 0x16e45586df0c36 0x317c391892915cd)) (q (w 0x1df42438a490826 0x16c29b853b0c36 0xae2032c02f0a72 0xb2c397872705fa) (w 0x19421885f7050a 0x1043be853b187e 0x4c017805b0fde 0x7ea032c5390a6e))))) (q (q (q (q (w 0x1040dd82eb00ae 0x1cbc15c872680af 0x159a034c2cd0422 0x2ab4391406580ca) (w 0x9dc34f807b148a 0x154c02b8069037e 0x22ac0328c3f0c36 0x16c020802f0ab6)) (q (w 0x14dc29c83f90efa 0xb7c3bb40578a76 0x1044cb875c80b7 0x5144e182d680cb) (w 0x19402d406985ca 0x19629d85370026 0xfb41f5893d0325 0x1d043a286d10106))) (q (q (w 0x1df41fc853b00ca 0x15c22b85370a72 0x714498813a80af 0x14e43be853b0106) (w 0x1f7c3a040658a6e 0x1df403287690e56 0x14dc29c80570a76 0x1b443ef86ce80cb)) (q (w 0x1df402b80650db2 0x121a02bc5390a6e 0x235c0a988c5093a 0xdf41da83b3031a) (w 0xfb41f58c3f06ee 0x14e43be83f90f5e 0x273436f8083005e 0xa7c3e240658c36)))) (q (q (q (w 0x1d60848b590f5a 0x11c00483ab1289 0xd0c0c1818902ba 0x7f40df822e808f) (w 0xc5416b87230e4a 0x2460a811d14b6 0x154c29d804701e6 0xd0c032855b0aae)) (q (w 0x1152023c057105a 0x3e4485818301d2 0x22ac5a5804680ef 0x155c2a9834300ee) (w 0x14dc3d680570ab6 0xbc0dd861f0a72 0x254438a40478026 0x11e3d68439008e))) (q (q (w 0x1ec40238a7f00c9 0x16445740478026 0x47408c80091012 0x108445580f900d2) (w 0x1242ad85570aa6 0x19402b829f0082 0x21b45588bbc80b3 0x4c2d689a90232)) (q (w 0x574558887e80d3 0x12402c8aef00d2 0x15c01780130a76 0x1e2a02cc0650082) (w 0x1df402c8537008e 0x194020875d0a72 0x1eba02cc6fb008f 0x6cc02b805900ea)))))) (q (q (q (q (q (w 0x14e43be802f00ca 0x14e429b804713f6 0x2cac3d540478c36 0x14e429d85850ce6) (w 0x15e0238427005e 0x172c1bd822d0add 0x14e434f87ab0f42 0x11c213861b07f2)) (q (w 0x2694051405780ae 0x16a43e681f106ea 0x14e429d80570ce6 0x186c211802f07f2) (w 0x14e43be8047084e 0x55c1da84ea80af 0x1960a9828680b3 0x234529893f07d5))) (q (q (w 0xf0403589ec80d3 0x3843e5858103b6 0x14ec02080dd0092 0x108c213802f0a72) (w 0x15c2b18567008e 0x2c25388c480d7 0xdd41c683e911f2 0x18bc0f285ae80eb)) (q (w 0x16142d485c50c56 0x2e840df80750b02 0x108c39a87af00ca 0x109c30d8ac108ae) (w 0x14e41fc802f008e 0x1af402b85630a76 0x210452d838c80eb 0x19403488a70e46)))) (q (q (q (w 0x5641848285029e 0x115c3ae874b064a 0x108c03a806b0082 0x11c213861b1582) (w 0x14ec29c83f9005e 0x1e2c35e80570ac6 0x11c21387ab0a6e 0x1eb2017c0130f62)) (q (w 0x17d43d640478c2e 0x1a62fb87ac80af 0x1eb2035c5df0c41 0x17b43d640758fd2) (w 0x2862f887ac80ef 0x1eb2051c5df08a5 0x11343d640b1888e 0x2d615187ac8167))) (q (q (w 0x21f205bc2a10f59 0x177c44d40b98bbe 0x2f645687ac8177 0x1eb205fc46d0f59) (w 0x24743d640c58a2a 0x37625f87ac81b7 0x4aa070c5df1319 0x177c44640e58bbe)) (q (w 0x3d650487ac81d7 0x1eb207cc7d90f59 0x26ac3d64125977a 0x51638f87ac8257) (w 0x1eb20a7cc370f59 0xf043d6415d82c2 0x5c630287ac82c3 0x48a0b7c16f0f59))))) (q (q (q (q (w 0x177c5cb41238bbe 0x5de2ef885682eb 0x1eb20c0cc7f0f59 0x20dc3d64189917a) (w 0x69e27987ac831b 0x1eb20d5c2b70f59 0x16b43d640fb81f6 0x7761f987ac83a7)) (q (w 0x1eb20f8c9bd0f59 0x1a6c3d64137826e 0x8164c487ac83f7 0x1eb2083c1070f59) (w 0x4d43d641a38346 0x8462ef8274826b 0x9e2052c5df0149 0x49c3d642278bbe))) (q (q (w 0x8de11b87ac824f 0x1eb20ffc5df03fd 0x643d640498092 0x91e123874c8033) (w 0x2172126c4ff0f39 0xaec18b4257836e 0x2c1a12dc1bb0416 0x9be32a86530b66)) (q (w 0x9ce3c384a30f21 0x1cd213ac3250c81 0x13458f42779496 0xb1432b81570322) (w 0x44c2a7854b0726 0x31a026c9d3021e 0x1a201cc03903e6 0x30fc3be4279850a)))) (q (q (q (w 0x271c126871a8507 0x80c31d424d8a9a 0xb2c5e782c8850f 0xa862d9840e853f) (w 0xa8e13880710191 0x9e2153c3a11465 0x10e41bf42798bfa 0x9fa15bc2c50cfa)) (q (w 0x6f213fc26b18e6 0x28f442542b98aea 0xaf60eb82410577 0x240a15fca3d0af9) (w 0xb06132825f171a 0x3c64a7899301e1 0x2ee1b785950175 0x1ef2166c4a313a1))) (q (q (w 0x25d42a642d5962a 0x15427342d98db6 0xbc426c42df90a2 0x21342db886085c3) (w 0x95e12b886085d7 0x116406b86af0885 0x22c1bd8c890916 0xbce0c9818f0096)) (q (w 0x4ca17cc25d1091 0x4f61e28131027a 0x57c05981ab0305 0x22e418389088167) (w 0x994120415f86c2 0x36e06e80da8357 0xc061b288e50325 0x5aa183c0b70011))))))) (q (q (q (q (q (q (w 0x55c0c84309829e 0x40c0824157810e 0x41619f8bcc8207 0x5c20d5c1cf0355) (w 0x2b842ec430f93da 0x239c10d827c862f 0xc9e0d6854284fb 0x3e418e83610365)) (q (w 0x1bc445c876681f3 0x754491823a8653 0x1ec194808d0e46 0x104010875d0322) (w 0xca612e8abe8477 0x18bc316860303d1 0x1d1c3e1878683d3 0x158c11b43338a96))) (q (q (w 0xcee4d78486866f 0x23d42a5840b0f6d 0x2c64391433d8a9e 0x2e2c0f68a4900be) (w 0xbdc0db81b905ce 0x17e0f9861b035a 0x25344e083f10a85 0x160415384d308e2)) (q (w 0x7b40fc81a31616 0x7b60d682f700be 0x3760d680dd0301 0x68c06e81ed0ac5) (w 0x36e0d680da81bb 0x1c0c02f8cc50f3d 0x3740d6878505ee 0x6060d6833681bb)))) (q (q (q (w 0x6b43be84a50a95 0x37417b86fb09fa 0x37602f87970f16 0x1e7c16a89d10ec9) (w 0x1df425188f50f6e 0x252a0d1c0dd035a 0x12c0a981ed802a 0x64c0c7848b0942)) (q (w 0x295a153c43913a6 0xd841228745063a 0xbca1a2c365132e 0x1d4c394875b022a) (w 0x65c00f89ac868f 0x2f24169871303c6 0x1ec0a386dd14e6 0x64c0c782f31422))) (q (q (w 0x151400b877d022a 0x1cd40d681b705de 0x29cc4cb8740803f 0x24c4478807b028e) (w 0xd1c00f872b0eee 0x151400b878b0a7e 0x62200fc1ad0efa 0x158c00f812709da)) (q (w 0x7e5dd84990f16 0x1e5a0b0c9ef02c1 0x1ebc4e381e38a6e 0x78c580853d0efa) (w 0x1caa1a3c53f0ede 0x14fc52688f105d2 0xd261a3853d0efa 0xd2e631850f18b5))))) (q (q (q (q (w 0xbbc0de825f190d 0xba417e434d85ee 0x1b440a586a311e2 0x153a1a7cb110806) (w 0x1c1c0c88155030e 0xd2c26a850f0a16 0x1df429f834f0a9a 0xd241a381e30a7a)) (q (w 0x79c3358030830f 0x44c05680ab0cb6 0x28441e580d102aa 0x1b2c288808311c2) (w 0xd2409784dd0e0e 0x12842a681870c72 0x1df40f1854f0936 0x21c65b40318a7a))) (q (q (w 0x238c3518113021e 0x1a5c04181488157 0xc428680ab0da2 0x14f43be854f0a9a) (w 0x29e2018c34903c6 0x61c01883f9069a 0x78c29b80170a7e 0x12942a74031868e)) (q (w 0x7f40ce86a28157 0x52c1b1830b048a 0x2fac16240ad8646 0x153c2a583ff02ae) (w 0x526133875e825f 0x61e24483e50a9d 0xfec1bd896d0a99 0x199c34386970392)))) (q (q (q (w 0x55404581870cca 0x556524818f0326 0x157448c849911f1 0x72627b85010a06) (w 0x30320f1c5631841 0x25c0cb80710fa2 0x55c03e840c812f 0xb143428beb0d56)) (q (w 0x9e416541e789f2 0x6b40d342678c5a 0x6b65ca8b18834f 0x1df213cc2dd0379) (w 0x1784243430b98fa 0xc8e085862d0596 0xd1e1c983c5135d 0x2ac2a5804b002a))) (q (q (w 0x42c24387f311e2 0xc942e3874e8693 0x1eac3ae87b106c6 0x1b920b1c163048a) (w 0x2f743d886d104aa 0x13dc0b181b30e22 0xeb42d4855d0722 0xbc29b80130c36)) (q (w 0x9c2c0858500f6 0xb5c15a83030336 0x940708049036e 0x58e02080050046) (w 0xa8c04f825f1669 0xbc181819b02c6 0xb5c15a801b0a76 0x8c01280e10092)))))) (q (q (q (q (q (w 0x58e0db8041000a 0x27dc2ae819f00d9 0x18d417485950c36 0xbc2b1858102c6) (w 0x12401385390efa 0x14011802501c2 0x1f9c5cd41638082 0x1df404f89a30602)) (q (w 0x2e0c044425580f6 0x186a151c071033e 0xbc151814104aa 0x95629d85370a72) (w 0x1cc19281af0da1 0x3ea181c36111fa 0x5fc0c284770fde 0x1d7207dc0711706))) (q (q (w 0x2b34510861b0606 0x66c17480fb013e 0xbc0b1858304aa 0x14dc20f80130a76) (w 0xad400d802700f6 0x94070804905ae 0x6e02080050046 0x1c8a04fc3030281)) (q (w 0x27c01e80fb9996 0xb942ed861b012a 0x6c0de81f303f2 0x9401182d7056a) (w 0x14ec017804100f6 0x14e43be85370026 0x1c8c1228bd68037 0xf63ed83650047)))) (q (q (q (w 0x31c0de825d00c1 0xcc17282db034a 0x2152019c02f0082 0x1d6c37787630956) (w 0xf60208095007a 0x1d6c3af81790da5 0xa1452d872480c3 0x1b4436c8afb0fda)) (q (w 0x18403981af00b6 0x1df4020803d0066 0x14ec30d801b0a72 0x1ec2019c0130a6e) (w 0x76c16b828515f6 0x2eb4121403d8026 0xb0c3818723064a 0x22e401e8101023a))) (q (q (w 0x6c29c877d0026 0xcc30d815903b6 0x21cc01b403d8366 0x6c001803d0e9a) (w 0x5ec0d9803303b6 0xce0d980130a6e 0x14ec3c58159014d 0x1043ae80130a6e)) (q (w 0x5043f6805a806f 0x7541208a83048a 0x14ec02080370e46 0xcc00d80130a6e) (w 0xd944f980228067 0x2c4f881570cae 0x1d1439f874100ca 0x14ec02080330ea2))))) (q (q (q (q (w 0x14e43be80130a6e 0x1e2a011c2e90036 0x1bb2019cb691886 0x14dc019874118f2) (w 0x14e43be80230026 0x28a2011c7230a76 0x6c01180338006 0xd413e80888037)) (q (w 0x140cf82a300e2 0x6c0d940238376 0x246428184e48037 0x16449085e8806b) (w 0xa1430d843900ca 0x15a4005811d05ae 0x26dc3bb403783b6 0x178c14785e8807b))) (q (q (w 0x199435a86910ac2 0x10e403280590cce 0x6c182800b058e 0x14ec01b803d0ad2) (w 0x14e43be861b0026 0x157c2c2857a8017 0x17fc14285e50c56 0xba408e879105ae)) (q (w 0x1de43b48c790dea 0x14ec009800b0f26 0x2e29b81db0a72 0x76c0158a3d0b05) (w 0xa4c15d88688057 0x2c391802b05ae 0x76c00d85390a76 0x6cc4918ac28017)))) (q (q (q (w 0x2c00d81db017a 0x234c39283648057 0x82430381e11132 0x3e400e811d0056) (w 0x6cc00580bd03ba 0xbc001804103b6 0x40460b400b8036 0x14dc19b401d8a76)) (q (w 0xae005801b0a72 0xcbc0f982571999 0x4c00180410412 0xde00582290036) (w 0xe8c1d788c10635 0x30e42d384cd02d6 0xc2ec85db05d6 0xbc29b8013000a))) (q (q (w 0x6c63281b70a76 0x1d7401b88990452 0xf6005801d0082 0x8c411980530381) (w 0xac40468b9f131e 0xd8c3be85e706f6 0x1d743b7803d048a 0x7402082d7050a)) (q (w 0xac3d08037041a 0x14ec00585370a72 0x5ac0cf80c08057 0x8741198319148a) (w 0xc12286070436 0x8a400d802f000a 0x32ca01ec53b0a6e 0x14e06182e30442))))))))) (q (q (q (q (q (q (q (q (w 0x8bc11981fd148a 0x6c01780050006 0x14ba02cc53b0a6e 0x30c063832d044a) (w 0x14ec0178a45149e 0x14001805280b7 0x14e00d802f0a6e 0x17641118a610629)) (q (w 0x8d40fe80530d9a 0x9401e805900b6 0x10401581bf03de 0x2c114801b005e) (w 0x940f0402b806e 0x362012c00303de 0xb5c17483130046 0x8642ec892d004a))) (q (q (w 0x4c02081fd0c0e 0x14e400e8229005e 0x2c0158b1b05ce 0xc29b853b0036) (w 0x282c0cf816a803b 0x17642ed8c39044a 0x14dc002800304e2 0x51c11d4003805e)) (q (w 0x10411480d916aa 0x1b2408486d68047 0x1d74011800310a6 0x4c02082e9182e) (w 0xac58d82e70a72 0x7429b853b0036 0x1ec0be869e8007 0x186c3d582430652)))) (q (q (q (w 0x1c8c0ea824f0402 0x2c29c801b0006 0x8e53f806c803b 0x4040498c7b0341) (w 0x1e2c3be80ed0046 0xc39181d50c36 0x14e42b182370f42 0x6c00e85370016)) (q (w 0x1f4043840c8007 0xb141b586570d52 0x522005c4f909f6 0xdec1f7401b84d6) (w 0xa7c2b585e4803b 0xc62011c2890592 0xa02012c2130436 0x75c1008207169a))) (q (q (w 0x255c137402b9026 0x13dc4c2403786a6 0xfac1e1854c807b 0x22c564405387f6) (w 0x55c0818193031e 0x25e402cc27b104a 0x16202dc4b3095e 0x152c2a784f907fe)) (q (w 0x334115897900b6 0x16e045829080b3 0x642030c14d1436 0x28f456f405b80b6) (w 0x16417486fa80db 0x9741b2814080e7 0x6742984089848a 0x1d72049c0890bb6))))) (q (q (q (q (w 0x27e10080958d1e 0x10404a40a794fe 0x24e1ba80410126 0x20c0618a7905b1) (w 0x1fdc2ed853100f6 0x6f40498213042e 0xdbc1cf83a500d6 0xb6c00b8c3b071e)) (q (w 0x9c434406b86ea 0x5c03580a503aa 0x27c0de402785b6 0x48400b8041014a) (w 0x14f42a0832705ca 0x104053406b8a72 0x1d5c0ac873e8127 0x1d5c1a28792812b))) (q (q (w 0x5fc4ba84e6813f 0x37c04f82df0c86 0x3ac328800901d2 0x38c51382170406) (w 0x1eec03d8083033a 0xc9c0de80890862 0x1ac0498041002e 0xc9c16d8027092e)) (q (w 0x1cc066853d0a82 0xb940908539002e 0x3cc073817e804f 0x89c070809d061a) (w 0x2bdc0758651042e 0xc74409802b0482 0xc9c1b28361048a 0x6cc020853d0a82)))) (q (q (q (w 0x20740de8bc303ae 0x5c090829905ca 0x9e03980270a72 0x1c412e81430191) (w 0x23244288975032e 0x2e40de84f7002e 0x152c1fc840305b6 0xb9401384990a9e)) (q (w 0x14e429e8541064e 0x1bea013c073019a 0x16a013c02700b2 0xae0c7819103ce) (w 0x541ca86570589 0x54c27183e907d6 0x2874120405b82ae 0x1c3c0cb84151792))) (q (q (w 0x2094285850d0f26 0xb2a035c45d09ee 0x1b640358657051a 0x20c043808b0316) (w 0x16437d801700f6 0x14e42a08327019a 0x2942035c53d028e 0x14c1f58111021a)) (q (w 0x16c22e806b0326 0x14e066854d0a9e 0xa2c1b2822d059d 0x1d145398bba80d7) (w 0x62c17a875700d6 0xe543c883ed00f6 0x51c02d805311e6 0x33402c86fb002e)))))) (q (q (q (q (q (w 0x14e42a0853d064e 0x1b7a029c54f0a9a 0x9042e583650036 0x15842b781bf045a) (w 0xe741f484df055a 0x243c16288f3072a 0x195c35a86c10456 0x43403d80870cce)) (q (w 0x63c0c888e10222 0x16437d801700a6 0x150429e8327019a 0x153c2a6845d0a72) (w 0x33a00dc0270e6a 0x9c39a405389fa 0x45c02987b080b7 0x1f9c4ee874f0e9a))) (q (q (w 0x88c10f8177033a 0x1ce2d581bb0432 0x180434586810045 0x83c32e82590536) (w 0xbc43af836106ca 0x8a43da81bd03ca 0x9940fb4023802e 0x5c01181bd07f2)) (q (w 0x1cc20183fb07fe 0x258c12d40238802 0xd040cb80a301d2 0x25fc430815b092e) (w 0x14f42a083270b62 0x213c1b781b90a2e 0x22629c801704d6 0x10c44b1806305bd)))) (q (q (q (w 0x14f40ad8497032e 0x2e144bf40638a72 0xebc0448063023e 0x6e42d3884f0746) (w 0x18e29c801704d6 0x65c004808f04fd 0x2014029874e8113 0x82c0ce40538fce)) (q (w 0xdc044800700a6 0x18c41f8c930b56 0x1cc01183f90bb6 0x9ac02d801b0802) (w 0x16401386fb002e 0x150429e8327019a 0x329453140078a72 0xf8c0ce84e903fa))) (q (q (w 0x9ac003805513ba 0x1bec02d801b002e 0x14e419380cd00b2 0x1c52003c5410a7a) (w 0x286c0c88147020a 0x2c1528824806f 0xdc04586570f5e 0x1c2d880090196)) (q (w 0x9ac2ed8063107e 0xfec1ff83f9002e 0x8c200807302ae 0x16437d801b00b6) (w 0x14e419380cd004e 0x100c36f85410a7a 0x6a003c0cd0036 0x1e00380cd0662))))) (q (q (q (q (w 0x8e38b87dd00c1 0x55c5f58cd1025d 0x2c15286a0806f 0x63c04581530cce) (w 0x10043da80370326 0x2e0ab83fb07fe 0x9141358269175d 0x5c003800b0bb2)) (q (w 0x100c1fc80590df6 0x14e402d80cd0036 0x5c12f8c2e800f 0x16437d800705ee) (w 0x2304404400b8a72 0xaa41778a26806f 0x2c2ec85db11a6 0x6c1fc801705ee))) (q (q (w 0x16401386fb000e 0x1e040de400b8a72 0x24079810505ee 0x31cc26185b1006e) (w 0x9e29c8017032e 0xfec1ff84010055 0x327449180268057 0x8c17a875f0056)) (q (w 0x1bec003800b164a 0xffc20083f900b2 0xc9c02d80cd0036 0x1e2c29c853d0a82) (w 0x1e29c87970a7a 0x2e1208a9f0485 0x6e0f581f50b01 0x1d2a011c8550f55)))) (q (q (q (w 0xbd43d740278f86 0x23c43be402b8946 0xde0208735000e 0x1cd408a8b6d0e95) (w 0x14e003877d0082 0x1a5c24483930a9d 0x10ba02cc50b1796 0x1df417a87af0bfe)) (q (w 0x1c02980450f62 0x5c17882b880a7 0x6642a2818301ee 0xb8427b850f0e2a) (w 0x454620850f0e2a 0x10439a80070efa 0xd5c2a2801680b7 0x1ec402982050332))) (q (q (w 0xda030c4f700b6 0x1d2c03087150296 0x1c02d87b1008a 0xac3be40378a96) (w 0xb3a015c037000e 0xde0c9807b17a6 0x2bca02dc34911f1 0x16c39a4061800e)) (q (w 0x2bcc020877d0df6 0xae2a2802b000e 0x63a031c0070ef9 0x9443a3407382a6) (w 0x20ca044c7590e62 0x2cf452f405d80ba 0x297a047c1bd0fae 0x42c09f814701fa))))))) (q (q (q (q (q (q (w 0x632049c0070ef6 0x313204fc1271122 0x64c524814700f6 0x1c17d40a3831e) (w 0x29e0038bb0814b 0x2e602089970ddd 0x1392060c7c31716 0xb7405340c38392)) (q (w 0x254013816c818f 0x14dc02088b90212 0x18429b801316d2 0x28c0de40c980c6) (w 0x6f402e8a5e8197 0xc00988b9028e 0x29c06380c905ce 0x23a063c06100c6))) (q (q (w 0x1bb417382dd00ba 0x10e44a886e90172 0x18c06386f50e06 0x18429b80130006) (w 0x231401a405d814e 0x12c21c80650916 0xd60c9808b1172 0x1cd401a8b6d0e89)) (q (w 0x14dc29d88b90a5a 0x4c5b480070efa 0x12a403085371716 0x1c02e877d093e) (w 0xfe003803e806b 0x3b439185210f41 0x122c1ba8c790196 0x1c3be861b0872)))) (q (q (q (w 0x2f2455540b990ca 0x284406587230db2 0x2e43978769107a 0x14dc29d819300f6) (w 0xd401f814710ca 0x1c02e8b8b014e 0x1e2a01ac6fb00c2 0x14dc0318109004e)) (q (w 0x23c024402780c2 0x10400182dd0cee 0x51c432403f80be 0x28c0c781bd00bb) (w 0x18c084861b011f 0x29401380b980be 0x1bb2013c03500c2 0x1c0c37a80070182))) (q (q (w 0x18401380130a6e 0xfc5c5808e814b 0x1bc4053805f014a 0x18429d8007004e) (w 0xc8c5ad4027806a 0x1e1201ac2111716 0x1d5447a854b007a 0x1c3c1877b0ef2)) (q (w 0xe4c2e181e8807f 0x424317848903fe 0x8441b28361041e 0x10401f85690366) (w 0x32030c027000e 0x14cc45c808f8096 0x274c5208b770ed2 0x1840848007004e))))) (q (q (q (q (w 0xfe0138041007e 0x9c01f80350ef9 0xf42a54035800e 0xfe0c38192807b) (w 0x6ca030c7750f3a 0x22e40c9804b001a 0x29601380630212 0xc8c395803f0e61)) (q (w 0x2943be8b8b00c2 0xd429f8007004e 0x18b431e8360806b 0xf43d840618a96) (w 0x1ebc3ae802700c2 0x1cd401ec7970082 0x29608d826680c3 0x1843d78b8b006a))) (q (q (w 0x9c003803d0efa 0xc3c1a18170806b 0x1ebc5ac878a807b 0xd403185370212) (w 0xacc233800080c3 0x4cc0988489001e 0x64c31680730096 0x14dc3c58173031e)) (q (w 0x9c03187af0092 0x18c084803500c2 0x18405287348003 0x2e2c01380630f5e) (w 0x600380010082 0x1bea007c04d13a9 0xf1419d40018002 0x152c1c980150096)))) (q (q (q (w 0x1e1c244818f0326 0x153a01ac9d303fe 0x12c00a854b068e 0x136243818f0326) (w 0x12c026800d0eb1 0x36244818f0326 0x64a030c04d0911 0x29e3ab818f011e)) (q (w 0x274c05385370019 0x3601380630212 0x2053c2dd0001 0x244419a40c184f2) (w 0x18c00080ab07f2 0x265c3a340ab8a7e 0x2ae3d885370156 0x4dc09284f70665))) (q (q (w 0x199c02c40c79906 0xccc49984e10f0e 0x63c24380d70096 0x1660c98489002a) (w 0x31c02c867714bd 0x63c0a384870862 0xb9c01380a7037a 0x67c21240a78002)) (q (w 0x20c03387231982 0x64c296807b011a 0xc29d8027031e 0xb9c00382dd037a) (w 0x12400181610002 0x19e00082e7014e 0x20e64480610ed5 0x20c3b6803f0f29)))))) (q (q (q (q (q (w 0x417380c08107 0x2e9c16881de814f 0x2ac218804d02ca 0x1ec0d984870912) (w 0x401381930106 0x42403385370a7e 0x19e053800d00c6 0x19c33b8c4114bd)) (q (w 0x18c084800d014e 0x13dc083805480cf 0x29e199818f00b2 0x9c053805d1171) (w 0x354165405d8212 0x254025808b02be 0x4240c781930c36 0xaac02e80b90e6a))) (q (q (w 0x19c031800d0002 0x16427b813680bb 0x24c39840598666 0x152c09e854e8127) (w 0x12c24480150126 0x164033818f0326 0x42406e805d037a 0x9c000800d00c6)) (q (w 0x64c0478094802b 0x18c0848027031e 0x3400080150172 0x12240268088802b) (w 0x4ac0de40598212 0x401384870862 0x2260df8ba080bb 0xdd402685810e62)))) (q (q (q (w 0x9c04185970912 0x424006805d0002 0x5429f853700b2 0x36013806300ce) (w 0x28c3b5805b0e55 0x14dc02c800d0212 0x18c03380150a7e 0x274c3a2400d804e)) (q (w 0x16650e8300802b 0x8f403a821b0629 0xada02dc20107a6 0x152c2a789d50726) (w 0xffc356897080bb 0x152c2a7896d0a0e 0xd6003803480cf 0x23e3cb802b0019))) (q (q (w 0x1b645db88811269 0x64c508872300f6 0x274c3b4872f107a 0x14dc3be8001004e) (w 0x1c0478b8b0a76 0x1d2a013c00d0082 0x186c3c587c30146 0x1c5c582ed037a)) (q (w 0x9c02f800d0082 0x6000808f0a6e 0x1bea006c02b0f2d 0x14400e40018002) (w 0x260421a80870322 0x153c089896d07fe 0x761bd8c890a96 0x5c0eb83010365))))) (q (q (q (q (w 0xfd456f40278002 0x40414c80290016 0x5c0eb8439004e 0xe540f640278002) (w 0x23c424580730096 0x9c40f81151262 0x10e400383e10ad2 0x1c2a1806304e6)) (q (w 0x12e0eb8300804f 0xa45c98ac70579 0x40423f82e50532 0x400b81b30096) (w 0xa5c6124029800e 0x2a0c0de81d90012 0x29cc17f8007057e 0x2f42025c14700f6))) (q (q (w 0x39451e804b0112 0x128c3b1806b0e86 0x51c498807b022a 0x18c014881f11e2) (w 0x5c00380270a7e 0xcac1b2404b8002 0x12c028c9310eb2 0x14fc0318029103e)) (q (w 0xaf2013c007004e 0x5c00381b31246 0x30fc03040298002 0x144398404b8052) (w 0x9c014804b00a3 0xfd4036402980c6 0x5c0eb82990016 0x174028404b8002)))) (q (q (q (w 0x40402581150e5e 0xa41f0853f006a 0x9e013856900c6 0x9c014c2e90001) (w 0x2f641af88248097 0x202ec7270e6e 0x19cc469405f985e 0x1b6003858f0582)) (q (w 0x2b3c38284f71801 0x1c9c17e8737015a 0x63c0a381930002 0x6f416981bf1742) (w 0x64c03d800105de 0xb3a039c0070efa 0x16140df805d1712 0x2ec02f890105a6))) (q (q (w 0x417b80730f62 0x28f4036807b031e 0x1d7400381930116 0xdc0df80d280bb) (w 0x1cac3a0828b059e 0xde0038a3d00ba 0xdc02ec86514e9 0x63c0c9814700f6)) (q (w 0x2b3a01bc00105ee 0x1b439b8401052a 0x454087872b147a 0x126c25080370902) (w 0xde24c80070efa 0x1d1c63388650379 0x1ec03581470db6 0x45449888f11422)))))))) (q (q (q (q (q (w 0xdc3ac876b0e62 0x1c025877d002e 0xde000802705ee 0x1d1202fc2ef0001) (w 0x6fc167828b054e 0x4ec02f81bd05a6 0x1df40c9807b031e 0x1f1c3c3406d800e)) (q (w 0x51c03d805d00da 0x15a400b818f0326 0x401382f70096 0x30fc01b853f07c2) (w 0xde003804b0efa 0x1ac290805d0e8d 0x1ec3ac873106ea 0x64c0308489028e))) (q (q (w 0x9c0008017031e 0xdc003804b0efa 0x1c025877d187e 0xde61c82f8804f) (w 0x12e3958c310d9d 0x1d0c39381150029 0x21ea00ac0070efa 0xb343c64061800e)) (q (w 0x1ce40f801c80db 0x2260c98931005a 0x1cca045c1151769 0x2a0c0df808b00e6) (w 0x400b808900f6 0x1b72039c027000e 0x266a044c733183e 0x552047c6cf05fa)))) (q (q (q (w 0x23c08a808b0386 0x2260e281510112 0x1ccc016806b1261 0xf0c1db402d8eb6) (w 0x22e3908acf0802 0x200ac53f0029 0x1c2a1408f85ca 0x28e53e80008127)) (q (w 0x1df43a087430039 0x28e04780a2814f 0x15ba055c0270f41 0x2b61bd8bc10c46) (w 0x2b43a9812304e9 0x27fc03d80ab014e 0x16ac5668219037e 0x1df45388a210f62))) (q (q (w 0x28c12f8027000e 0x28b2055c001002e 0x2b42b7807b0b0a 0x1dbc05cc25f06f6) (w 0x417480aa8177 0xb6c00040ab8f2e 0x1e2c21b8c608183 0x20415084c8818f)) (q (w 0x1e2c21c80c714e2 0x5c051825f0e96 0x1c3be80270002 0x1e5c055853f07c2) (w 0x88c1748a208103 0x5c05180010b3a 0x20601380810002 0x1c3be802d0e91))))) (q (q (q (q (w 0x1dd40398088805b 0xb4003877d014e 0x128c5dd80270102 0x1ce003877d0002) (w 0x1cc04180070505 0x1c01380810efa 0x207c3ef827280e7 0x1c3be853f002a)) (q (w 0x20403980011776 0x1df461f8034802b 0x1c00a80730a7e 0x2f0461640158102) (w 0x2ec0df824100f6 0x17641fc877d005a 0x6dc12f81390432 0x9c0008017002a))) (q (q (w 0x19541fe8081000e 0x17641fc854d09ee 0x97c09c8219042a 0x400b8015036e) (w 0x64a00ac081004e 0x543cb402d80d6 0x51c03d805c802b 0x30fc02ec18f0326)) (q (w 0x1ebc17b80070efa 0x1ae00080170946 0x1caa039c0070efa 0x20c3d08115003a) (w 0x2043be802700e6 0x1df2044c007002a 0xd4461848304ee 0x22429f8073006b)))) (q (q (q (w 0x1c00a80810efa 0xa43d740158f2e 0x1e8a039c0630946 0x1dba040c76d11de) (w 0x18c0398081003a 0x1e2a00ec027002a 0x1df4039853f001e 0x3e3cb8007003a)) (q (w 0x1d3439b81150059 0x76003877d0ebe 0x137400e808b0edd 0x9c00a87a10126) (w 0x76003800f0efa 0x1e2c39a87df0e95 0x3c00e853f0efa 0x1eaa00ec797000e))) (q (w 0x24c26e87a10116 0x9c003877d002a 0xbdc02e40158ede 0x72013c001022a) (w 0x3c003877d00d6 0x1df400a853f006a 0x3e3cb8007001e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,15100993671),(3,215),(5,98967791911054),(6,1835201),(7,15033958515),(9,2072801),(11,15033811097),(12,626472924513526810933300887666),(13,127006882013353),(15,5050889501762491855947771490811993),(16,963884132261617799),(17,131949516349528),(18,102816216883354),(19,1121499123297214519),(20,2039991),(21,1581153),(23,1843409),(24,986390583445758096),(25,837770147750068359),(27,6899870508620455297169),(28,7674606730971398152334),(30,6899870505871676227698),(31,436897548205678614),(32,1581239),(34,139102583791803),(35,139104664068210),(36,123707944304754),(37,7600878292671864176694),(38,436897548205613078),(40,1008911881861857367),(41,106113140678753),(42,119859250954267),(43,134155586650226),(44,96211629957142),(45,6899870508621059113074),(47,2039989),(48,16643792985),(49,86),(50,50033618182163),(51,309519467786277808306727280710),(52,134154512908402),(54,72543592502282775113162817),(55,8855365002463449587776),(58,842271545871089778),(59,134705409581170),(60,9150666047629634240600),(63,124258908258418),(65,8486511193478528688150),(66,981902378725490711),(71,1499305),(72,72845861093901949281116299),(74,981890284365807643),(75,524949145984545636301342449809),(79,9335174024612539990130),(80,124808731189362),(82,4464625524579582271510),(84,1040445325121503367),(86,72844274349613949215096846),(87,8486430115491096485970),(88,120410819158130),(89,544759812652633238847762882674),(90,102816350888050),(91,100617327632498),(92,72844237771386572342157350),(94,842273746773524594),(95,124259109585010),(96,1499317),(97,2509116976351068766454528062363139873332936714),(98,1139540462795399282),(109,1099002568523849842),(110,136903828775026),(119,8265123247398658908303),(120,623997044324473768516387455091),(122,846779544618819698),(125,12886327409),(126,12012937238),(127,534854175943384603354314457224),(131,1139531664151781490),(139,1139543208688459933),(145,9298276019114752237646),(148,131954280636463),(154,1139527816330846322),(155,1139547609687761010),(162,1139542659738017906),(167,124255217016946),(174,6936818041062914310258),(176,6899906534668695027826),(179,8265105228604384698515),(180,986391134678147211),(183,563012631691485213),(184,6936818041063652671602),(186,846779546498056307),(188,508963388580814865),(192,1035947773613498482),(196,1139547610090717298),(202,14563418204),(209,41875550200192757538701929353566756955),(211,124257364779122),(212,842266599142613106),(213,1085494515534733454),(214,837766299459616903),(217,1499200),(218,37783396411916697859399697),(227,103915594293274),(229,932347389729431687),(230,932341891634372743),(232,7859263322892843270280),(233,842273745968218226),(241,9298276032313120145522),(248,1121520566325100658),(253,9334894770645156020338),(284,138551351525532),(291,8855301948774091194429),(292,8486434621845811880075),(293,8597025012095827361942),(294,74961665939322517894914128),(297,4362412049),(310,5301985306),(313,9150593986729276547159),(323,932341891634405515),(334,132506990543017),(343,74960263829155178972528774),(358,544997683829071937),(361,837765749569536142),(362,9298276029016866521177),(377,4206321569051259297814),(383,1117005966950203407),(387,824257147361607794),(388,8338910191807794069618),(389,14362787995),(392,69823804974949733995307183),(395,1085497266796888209),(403,123159933730930),(414,76171182054740908705538136),(449,1121523315976560841),(483,139101979648157),(486,8265082710607321956496),(521,119859250954262),(543,6493974569610130817105),(616,9335174019114981859481),(648,37480131907821365445066780),(651,8486322025807343861928),(652,139103053766856),(700,1572912),(718,1085470876840091821),(721,1573041),(735,1135039612752502985),(781,1843278),(806,76170370380021355795865678),(820,436899747497435195),(827,102816619585650),(857,4362559517),(883,614088083216596963906486075542),(929,9150593984536695742522),(993,6107389974),(997,1117024664621293736),(999,119860392173706),(1002,119861130215580),(1006,8855419025868775497821),(1007,50033618018359),(1011,6107389966),(1013,136355079839911),(1014,68723839295536),(1023,106114416181401),(1028,102814874558598),(1033,1040432131049119914),(1038,1040432131183337622),(1039,9150593984536427307062),(1053,1085494517078286505),(1055,1040428282691068039),(1062,9150670557827942449320),(1064,1135030266030686301),(1066,66528037625944),(1069,1135039612819210412),(1071,846779546028187787),(1077,50033617985565),(1079,1918659564040838266886),(1082,132505379938511),(1083,72846488503903778604712080),(1088,103915594293390),(1093,1085497268072161446),(1119,562985691509047322),(1143,62128917250127),(1144,5838921754),(1145,66526963687497),(1148,48384350666807),(1152,8560329705974331457736),(1170,132506990542913),(1172,106114617417881),(1176,5838921742),(1177,1135026965348057115),(1192,68725584314397),(1214,19646963250823611354791942),(1216,463919145969926223),(1219,121510733349021),(1227,8389140539),(1251,66526963753040),(1272,8389140533),(1275,123709890822301),(1288,5301780497),(1291,1139531664017686696),(1295,1040455772024528918),(1299,130304208887976),(1310,1859699),(1316,5301985302),(1317,48384350765111),(1325,824256600088977543),(1326,981897980947062806),(1327,102816283992218),(1330,8523413693231168536710),(1336,9335169526511208620205),(1337,842269349196808334),(1343,12282331289),(1369,1040445325188653191),(1392,132505379938449),(1403,96768768655499),(1420,837766299459616934),(1426,1080987069696835665),(1427,932341339932188806),(1428,6863013053119621095596),(1436,120402966142999),(1465,120409946644614),(1466,846779546028318867),(1495,105562780336144),(1505,1067480117562171565),(1523,96768768688167),(1531,1067455378080784423),(1551,47834057859089),(1552,9298276030114096889970),(1556,12214525978),(1557,12214525966),(1564,130304678666394),(1567,12214525975),(1572,100061397245999),(1587,842269349196734606),(1588,5030592244737567310703811434872919),(1601,139104933027954),(1607,106115422871725),(1609,1085494517279613073),(1641,1572924),(1642,1573053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084314 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x560008c3914fd 0x25408989f112f9 0x176400a877d1266 0x8cc11a8245009e) (w 0x234524814701a2 0x56391800704da 0x66c31484990ab9 0x1934091877513ee)) (q (w 0x4c01785370002 0x161400a80070a76 0x3c40df81d71202 0xbc0038a650b7e) (w 0xc29b853b0026 0x1d2a00aca3d001e 0x763d8875d132e 0xd6007802d8026))) (q (q (w 0x80412f8be70171 0x4031803514fe 0x92a027c0150f42 0xd40568c39037e) (w 0x9142ec85db00c6 0x51c3ae810106ca 0x1c8c136808d1492 0x543d0861b009e)) (q (w 0x8ca00ac00f005e 0x75c391808d0252 0x14ec0038a65037e 0x5430d8a3d0006) (w 0x202401b404f801e 0x10e44a886df0e2a 0x1c3be80030f16 0x5e40008a7f0a6e)))) (q (q (q (w 0x1e843be87b10f56 0x1c02780150c36 0x3ec01a800f0026 0x1d4200ac0150f56) (w 0xd63c9873d0fbe 0xde0038c490ef9 0x1c541f3819b0185 0x10e443580650916)) (q (w 0x21c08a802f0002 0x186c39a878b1262 0x543be800f0a6e 0x3c00987b1000e) (w 0x564948000801f 0x10419c820102e9 0x14c3cb404f801e 0x1ffa029c00f0002))) (q (q (w 0x400782f1009e 0x13c02a8c28809f 0x1df40298537002a 0x13e003800f0082) (w 0x1c8c02080370c35 0x4027800f002e 0x1d743598714801f 0xc1c610404f8e96)) (q (w 0x97c2b181cb050e 0x3c04781bd14e2 0x176251885480a7 0x2405b81190dcd) (w 0x6f40e582d30132 0x5c0eb80c1001e 0xba400082e50002 0x1d0c01140638002))))) (q (q (q (q (w 0x8e00387490e9e 0x87c32a82d50679 0x400b800704ba 0x158c32a8c2080cb) (w 0x8fc0048a27016e 0x19a427b8065050e 0xb940de87e700f6 0x1960078001002e)) (q (w 0x1b6c03e825310dd 0xf1c09a8373012e 0xb940de80650f3e 0xc9418f83210066) (w 0x1ec008810f063a 0x3c3f387c306c2 0x5c02980230efa 0x1e32008c0070002))) (q (q (w 0x1e243c8827310aa 0x14c003877d0022 0xc9c02780630182 0x460008017001e) (w 0x1d6c3b1805d0ebd 0x30402980110eb2 0x1c3be8001002e 0xa4007832700c6)) (q (w 0x8e08a80a48023 0xce00783530289 0x13e0d583f51075 0x14e39988550e75) (w 0x1df43c587df0e69 0x34008874b000e 0x4600387d4801b 0x2c9a02ec26b062d)))) (q (q (q (w 0x8405e800b0232 0x400381d70182 0x31a43be400b801e 0xc9c00580108043) (w 0x400b800f001a 0x173c2e989248017 0xe2455981d90b02 0x3419f875d02ba)) (q (w 0x5c00783270016 0xd0c2ce40118002 0xc9c0278011037a 0x400b800d001e) (w 0x1f3c1fb40118016 0x7642c087cb0b52 0x217c0ae83890136 0x13e00781b9067e))) (q (q (w 0xd0c031c0a902b9 0x13c00781bd0402 0xe2400d81cc809f 0x68c03687568037) (w 0x13c00d81fb0f5e 0xc9c3be800b0022 0x400b800f000e 0x6e401e4011801a)) (q (w 0xbbc008401b801e 0x320c00c403d8002 0x71a00cc00f01ba 0x1dc52f8315028e) (w 0x654100800f0c6e 0x804054805b0ae6 0x3c19380dd037a 0xba401e801910a2)))))) (q (q (q (q (q (w 0x340088001002e 0x3fc0e881f08033 0x3c0008007025a 0x3c0a781a8809f) (w 0x13c31980da80b7 0x80402d81b10086 0x5c00780dd037a 0x319a021c00d0002)) (q (w 0x641c1804301de 0xf40de82010152 0x5c1748007064e 0x4406e8001001a) (w 0x18c1934019801e 0x400b83430402 0x3400c805f037a 0x46007801101ba))) (q (q (w 0x660078563034d 0x5aa01ec00f0301 0x145c012821b16ea 0x6f4100803d0492) (w 0x192461040258032 0x2fc02b8875053a 0x73400480b501ea 0x3c01e824904ca)) (q (w 0x240f981cc8087 0x400b800f064e 0x10c45258052809f 0x8403f85470fba) (w 0x10c02780b5049a 0x1df412485630612 0xc9c00c8025007a 0x340008017001e)))) (q (q (q (w 0xc9a010c011000e 0x400b800f004a 0x8406e8025801a 0x5c2010c011001e) (w 0x6f41a1803d0616 0x440108019000e 0x3c0008017001a 0x242d181cc8087)) (q (w 0xc9c021803d0492 0x5c007800d0022 0x7ec610404f8002 0x158c0278005016a) (w 0x64007804301ba 0x5c00680110042 0x2a002c7970002 0x400b8005002a))) (q (q (w 0x73403a81e28017 0x9400c80dd04c2 0x3c193800b0492 0x5400380450082) (w 0x400b800d000a 0x285c0588068800b 0x176c28c804715c2 0x2e0dd800f10b6)) (q (w 0x1cd4006c115143d 0x6b45b9800b0ae6 0x1df4649826b1632 0x5c06081bb000e) (w 0x2e00280010062 0x2c66a81450471 0x2dc40e400b801e 0x204c41f8009055e))))) (q (q (q (q (w 0x75c0de825d15ee 0x31402e4011801e 0x400b800f0b6a 0x1eba00ac1bd000a) (w 0x1d746698247059a 0x8e400a80070efa 0x2c00280010062 0x27c2688136802b)) (q (w 0x5411c800f0002 0x2e002800b037a 0x6dc0e782631631 0x1e5a00ac001002e) (w 0x401880150016 0x1474083400b800a 0x207c0254021801e 0x128c02688f8804b))) (q (q (w 0x9408a893105fe 0x3401240318efa 0x304003877d0a7e 0x216c3f58573000a) (w 0x6ec2bc82451632 0x2c0108001002e 0x2cc004400d800a 0x324c1358987035a)) (q (w 0x1400681970122 0x5c00580f70376 0x72006c00f0002 0xbbc005800d0066) (w 0x1d3a006c7970002 0x13d40a389c7117e 0x27452d82850142 0x146c1fc83cd0f62)))) (q (q (q (w 0x1764445811715ee 0x1df4007825f10ee 0x14fc00383110366 0x75c1698bc3000a) (w 0x1eba010c001002e 0x440108b25138e 0x1c3be8001002e 0x34002853f037a)) (q (w 0x30ac3be40118016 0x87c11f807b000e 0x14741aa8655144e 0x740028001002e) (w 0x2c00681bd0022 0x45402c40118f2e 0x860008017003b 0x843a98c1f0da5))) (q (q (w 0xa4003877d0e6a 0x8600880050a7e 0x261c2a6803b087d 0x612012c19709ee) (w 0x24c40a3807b1102 0x97439a802511e2 0x1df4010819700e2 0xa40008017000e)) (q (w 0x4400681bd0016 0x142005c797000a 0x1df429f808f0062 0x140058015000e) (w 0x2e000800b05ee 0x271c3ba8a110dc9 0x1dd417f83ec801b 0x342a789c70902))))))) (q (q (q (q (q (w 0x29c403387b0801b 0x1b940de837b0946 0x5c00784030dba 0x3459284dd0002) (w 0x1fb2008c0050a7e 0x6f453887b1036a 0x1d4c3a087750daa 0x5c0068b250022)) (q (w 0x1429f877d0002 0xb9416d800b000e 0x2c3d0400d8002 0x21345fb80b88023) (w 0x1c3be826b1652 0x19c3598510802b 0xfec037874d08b6 0x152c477898111e6))) (q (q (w 0x5403080790a9e 0x14fc3be84dd06f6 0xb6c0088007000a 0x5c00582e5001e) (w 0x14fc3b7800d0002 0x1cd2006c797000a 0x400b875d003a 0x3600680070efa)) (q (w 0x19c39540118052 0x1ec4041848311f2 0x7c05784310312 0x1df426e800f0002) (w 0x14fc00380110ac6 0x36006800b000a 0x1dac3988b3905e5 0x3c008800d0f2a)))) (q (q (q (w 0x14fc003877d09ba 0x74a005c00b000a 0x296c004811902ce 0x3c003867702d2) (w 0x1429f8001002e 0x128c02c87628013 0x400b803f103e 0x2c00480070efa)) (q (w 0x24003877d187e 0x128c011400d8016 0x3c00687750e56 0x1c3be80050a7e) (w 0x163cb800b0012 0x1df40008027002d 0x2439a400d800e 0xac002800b001a))) (q (q (w 0x2601680058f2e 0x214393816f0e09 0x3c02a841311e2 0x104003877d006a) (w 0x1429b80130012 0x297449487228017 0x14ec0058735022a 0x10429b80070efa)) (q (w 0x2600480050002 0x400182e502c1 0x2eba001c005001e 0x186c01c82451422) (w 0x6c0de81cf0482 0x63c03d814714e6 0x1df439a81150326 0x2401780070006))))) (q (q (q (w 0x1400080490336 0x292430d400b801e 0x363be8735022a 0x1c00587230006) (w 0x3c00280490012 0x1429b803c8007 0x158c07e8c208017 0x2c3be8735022a)) (q (w 0xc0048019000e 0x9c00780050026 0x2400587350efa 0x32007c003000e) (w 0x3c39180030016 0xe0028009000e 0x41788c8f0ffd 0x186c01b87228003))) (w 0x10400480050002 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h31 h53 h55 h59 h61 h64 h79 h92 h95 h117 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084314 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2019,Z2968⟩,⟨(R u15 Z308 15),Z1233,Z2179,Z3495⟩,⟨Z512,(R u92 Z1445 92),Z2335,Z3938⟩,⟨Z719,(R Z1770 u33 33),(R (R Z2645 u119 119) u123 123),Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1119 82),Z2054,(R Z3015 u114 114)⟩,⟨(R Z351 u79 79),Z1277,Z2228,Z3641⟩,⟨Z548,Z1502,Z2368,Z4019⟩,⟨Z819,(R u98 Z1827 98),Z2693,(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1180 u95 95) u119 119),(R Z2088 u33 33),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z401,(R u92 (R u82 Z1329 82) 92),Z2258,Z3849⟩,⟨(R u92 Z610 92),Z1533,(R u127 (R u111 Z2425 111) 127),Z4053⟩,⟨Z924,(R u34 Z1906 34),Z2859,Z924⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R u34 Z2132 34),Z3323⟩,⟨(R u65 Z443 65),(R u92 Z1426 92),Z2283,Z3914⟩,⟨Z652,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4076⟩,⟨(R Z966 u81 81),Z1958,Z2922,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1072 u81 81) u117 117),Z2029,Z2978⟩,⟨(R u15 Z317 15),Z1239,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3525⟩,⟨(R u15 Z519 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2342,Z3946⟩,⟨Z723,Z1791,Z2655,Z4127⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2059,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z363,(R Z1286 u81 81),Z2232,Z3690⟩,⟨(R Z561 u79 79),Z1510,Z2374,Z4035⟩,⟨Z823,(R u98 Z1837 98),(R Z2699 u114 114),Z4157⟩⟩,⟨⟨(R u1 Z195 1),Z1187,Z2100,Z3221⟩,⟨Z405,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2265,Z3895⟩,⟨(R u15 Z620 15),Z1538,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4059⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z940 u17 17)⟩⟩,⟨⟨Z275,Z1217,(R u98 Z2145 98),Z3328⟩,⟨(R u65 Z450 65),(R u92 Z1430 92),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3918⟩,⟨Z664,(R (R Z1656 u95 95) u128 128),Z2594,Z4104⟩,⟨(R u18 Z983 18),(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),Z2041,Z2994⟩,⟨Z330,(R Z1260 u17 17),(R u111 Z2207 111),Z3560⟩,⟨(R u15 Z529 15),Z1479,Z2354,Z3952⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1799,Z2679,Z4131⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2064,(R u92 Z3112 92)⟩,⟨Z382,(R u18 Z1306 18),Z2240,Z3745⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z1515,Z2378,Z4041⟩,⟨(R Z827 u79 79),Z1850,(R (R Z2778 u50 50) u53 53),(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),Z1196,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R u92 Z1369 92),Z2269,Z3902⟩,⟨(R u15 Z630 15),Z1542,(R u111 Z2462 111),Z4064⟩,⟨Z952,(R u98 Z1937 98),Z2901,Z952⟩⟩,⟨⟨Z287,Z1224,(R u98 Z2154 98),Z3417⟩,⟨(R Z484 u2 2),(R u92 Z1437 92),Z2309,Z3928⟩,⟨(R Z670 u79 79),(R u98 Z1739 98),Z2623,Z4110⟩,⟨(R u82 Z1000 82),(R u111 Z1989 111),Z2958,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2047,Z3003⟩,⟨Z342,Z1268,Z2223,Z3633⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2363,Z3958⟩,⟨Z815,(R u34 Z1811 34),Z2683,Z4137⟩⟩,⟨⟨Z184,Z1167,Z2076,Z3177⟩,⟨Z392,(R u82 Z1322 82),Z2252,Z3794⟩,⟨(R u92 Z603 92),Z1528,(R u127 (R u111 Z2414 111) 127),Z4047⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u117 117),Z2799,Z4165⟩⟩,⟨⟨(R u65 Z226 65),Z1205,(R u34 Z2119 34),Z3318⟩,⟨(R u1 Z426 1),(R u92 Z1421 92),Z2274,Z3908⟩,⟨(R u15 Z634 15),Z1548,(R u111 Z2468 111),Z4070⟩,⟨Z962,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),Z962⟩⟩,⟨⟨(R Z298 u66 66),Z1228,(R u98 Z2163 98),Z3488⟩,⟨Z498,(R u92 Z1441 92),Z2330,Z3934⟩,⟨Z701,Z1754,(R (R Z2641 u119 119) u123 123),Z4114⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2011,(R Z2962 u123 123),(R u92 (R u82 Z1011 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,Z2020,Z2969⟩,⟨(R u15 Z309 15),Z1234,Z2185,Z3496⟩,⟨(R u15 Z513 15),(R u92 Z1446 92),Z2337,Z3939⟩,⟨Z720,Z1778,(R (R Z2646 u119 119) u123 123),Z4122⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1120 82),Z2055,(R Z3016 u114 114)⟩,⟨(R Z352 u79 79),Z1280,Z2229,Z3642⟩,⟨Z554,Z1503,Z2369,(R (R Z4029 u53 53) u117 117)⟩,⟨Z820,(R u98 Z1828 98),(R Z2695 u114 114),Z4154⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1181 u95 95) u119 119),(R Z2089 u33 33),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z402,(R u82 Z1332 82),Z2259,Z3854⟩,⟨(R u92 Z611 92),Z1534,(R u111 (R Z2430 u79 79) 111),Z4054⟩,⟨Z926,(R u34 Z1910 34),Z2878,Z926⟩⟩,⟨⟨(R u65 Z239 65),Z1214,(R u34 Z2134 34),Z3324⟩,⟨(R u65 Z446 65),(R u92 Z1427 92),Z2285,Z3915⟩,⟨Z653,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4077⟩,⟨(R Z967 u81 81),Z1962,(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1074 u81 81) u117 117),Z2031,(R Z2990 u50 50)⟩,⟨(R u15 Z318 15),Z1248,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3545⟩,⟨Z522,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2343,Z3949⟩,⟨(R u15 Z735 15),Z1792,Z2656,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1132,Z2060,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188)⟩,⟨(R (R Z375 u16 16) u136 136),Z1288,Z2233,Z3691⟩,⟨(R Z563 u79 79),Z1512,Z2375,Z4038⟩,⟨(R Z824 u79 79),(R u98 Z1838 98),Z2753,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1190,Z2106,Z3222⟩,⟨Z406,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2266,Z3896⟩,⟨(R u15 Z621 15),Z1539,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R Z4060 u53 53) u117 117)⟩,⟨Z948,(R u34 Z1923 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z948⟩⟩,⟨⟨Z276,Z1218,(R u98 Z2148 98),Z3352⟩,⟨(R u65 Z452 65),(R u92 Z1432 92),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3923⟩,⟨(R Z666 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2598,Z4105⟩,⟨(R u82 Z997 82),(R (R (R Z1982 u47 47) u55 55) u167 167),Z2946,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1103 82),Z2043,Z2995⟩,⟨Z332,Z1262,(R u111 Z2209 111),Z3602⟩,⟨(R u15 Z530 15),Z1490,Z2358,Z3955⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1800 34),Z2680,Z4132⟩⟩,⟨⟨Z172,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2065,(R u92 Z3113 92)⟩,⟨Z383,(R u18 Z1308 18),Z2241,Z3756⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z1516,Z2379,Z4044⟩,⟨(R Z828 u79 79),Z1854,Z2793,Z4162⟩⟩,⟨⟨(R u1 Z213 1),Z1199,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z421 1),(R u92 Z1370 92),Z2271,Z3903⟩,⟨(R u15 Z631 15),Z1545,(R u111 Z2463 111),Z4067⟩,⟨Z953,(R u98 Z1942 98),Z2904,Z953⟩⟩,⟨⟨Z288,Z1225,(R u98 Z2157 98),Z3424⟩,⟨Z486,(R u92 Z1438 92),(R u111 Z2315 111),Z3929⟩,⟨Z671,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z4111⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u111 Z1993 111),(R (R Z2959 u123 123) u125 125),(R u92 (R u82 Z1007 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1113 82),Z2051,Z3004⟩,⟨Z345,Z1271,Z2224,Z3635⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),Z2364,Z3959⟩,⟨Z816,(R u34 Z1812 34),Z2690,Z4138⟩⟩,⟨⟨Z185,(R Z1176 u95 95),Z2077,Z3195⟩,⟨Z395,(R u82 Z1323 82),Z2253,Z3813⟩,⟨(R u92 Z605 92),Z1529,(R u127 (R u111 Z2416 111) 127),Z4048⟩,⟨(R u82 Z910 82),(R (R Z1903 u97 97) u117 117),(R (R Z2800 u114 114) u117 117),Z4166⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R u34 Z2122 34),Z3319⟩,⟨(R u65 Z437 65),(R u92 Z1423 92),Z2275,Z3909⟩,⟨Z643,Z1552,(R u111 Z2470 111),Z4073⟩,⟨Z963,(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128),Z963⟩⟩,⟨⟨Z300,Z1229,Z2166,Z3489⟩,⟨(R Z506 u66 66),(R u92 Z1442 92),Z2331,(R (R Z3935 u53 53) u117 117)⟩,⟨Z702,Z1763,(R (R Z2642 u119 119) u123 123),Z4115⟩,⟨(R u82 Z1012 82),Z2013,(R (R Z2964 u123 123) u125 125),(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,Z2021,Z2972⟩,⟨(R u15 Z314 15),Z1235,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3498⟩,⟨(R u15 Z517 15),Z1447,Z2339,Z3944⟩,⟨Z721,Z1780,Z2647,Z4123⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2056,(R Z3017 u114 114)⟩,⟨Z353,(R Z1282 u81 81),Z2230,Z3651⟩,⟨Z558,Z1504,Z2370,Z4030⟩,⟨Z821,(R u98 Z1829 98),(R Z2696 u114 114),Z4155⟩⟩,⟨⟨(R Z191 u66 66),Z1182,Z2093,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z403,(R u82 Z1334 82),Z2261,Z3866⟩,⟨Z613,Z1535,Z2435,Z4055⟩,⟨Z935,(R u34 Z1916 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z935⟩⟩,⟨⟨Z244,Z1215,(R u34 Z2135 34),Z3325⟩,⟨(R u65 Z447 65),(R u92 Z1428 92),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3916⟩,⟨Z654,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4078⟩,⟨Z970,Z1965,(R (R (R Z2934 u59 59) u61 61) u185 185),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1076,Z2034,(R Z2991 u50 50)⟩,⟨(R u15 Z320 15),Z1251,(R u111 Z2197 111),Z3546⟩,⟨(R u15 Z524 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2344,Z3950⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R Z1794 u97 97),(R Z2670 u50 50),Z4129⟩⟩,⟨⟨(R u65 Z130 65),Z1135,Z2061,(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188)⟩,⟨(R (R Z377 u16 16) u136 136),(R u18 Z1297 18),Z2235,Z3697⟩,⟨(R Z564 u79 79),Z1513,Z2376,Z4039⟩,⟨(R Z825 u79 79),(R u98 Z1839 98),Z2767,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z207 1),Z1191,Z2109,Z3223⟩,⟨(R u1 Z408 1),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2267,Z3900⟩,⟨(R u15 Z622 15),Z1540,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4061⟩,⟨Z949,(R u98 Z1932 98),Z2897,Z949⟩⟩,⟨⟨Z281,Z1222,(R u98 Z2151 98),Z3375⟩,⟨Z455,(R u92 Z1433 92),(R u111 Z2303 111),Z3924⟩,⟨(R Z667 u79 79),(R u98 Z1735 98),Z2604,Z4108⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R (R Z1983 u47 47) u55 55) u167 167),Z2947,(R u92 (R u82 Z998 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1107 82),Z2044,Z2997⟩,⟨Z333,Z1265,(R u111 Z2214 111),Z3613⟩,⟨(R u15 Z531 15),(R (R Z1495 u95 95) u125 125),Z2361,(R (R Z3956 u53 53) u117 117)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1801 34),Z2681,Z4135⟩⟩,⟨⟨Z174,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2067,(R u92 Z3117 92)⟩,⟨Z386,(R u92 (R u82 Z1316 82) 92),Z2242,Z3774⟩,⟨Z593,Z1525,Z2380,(R (R Z4045 u53 53) u117 117)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,Z2794,Z4163⟩⟩,⟨⟨(R u65 Z221 65),Z1200,(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1381,Z2272,Z3906⟩,⟨(R u15 Z632 15),Z1546,(R u111 Z2465 111),Z4068⟩,⟨Z960,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z960⟩⟩,⟨⟨Z293,Z1226,(R u98 Z2160 98),Z3427⟩,⟨Z489,(R u92 Z1439 92),(R Z2327 u125 125),Z3930⟩,⟨(R (R Z694 u16 16) u142 142),Z1746,Z2630,Z4112⟩,⟨(R u82 Z1009 82),(R u111 Z2002 111),(R (R Z2960 u123 123) u125 125),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1114 82),Z2052,Z3010⟩,⟨(R Z348 u79 79),Z1273,Z2226,Z3637⟩,⟨Z546,Z1500,Z2365,Z3960⟩,⟨Z817,(R u34 Z1813 34),Z2691,Z4139⟩⟩,⟨⟨Z186,(R (R Z1177 u95 95) u119 119),Z2080,Z3196⟩,⟨Z398,(R u92 (R u82 Z1325 82) 92),Z2254,Z3823⟩,⟨(R u92 Z607 92),Z1530,(R u127 (R u111 Z2420 111) 127),Z4049⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1904 u97 97) u117 117),(R (R Z2802 u114 114) u117 117),Z4167⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R u34 Z2128 34),Z3320⟩,⟨(R u65 Z440 65),(R u92 Z1424 92),Z2276,Z3912⟩,⟨Z650,Z1606,(R Z2487 u128 128),(R (R Z4074 u53 53) u117 117)⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R Z2911 u128 128),(R Z964 u81 81)⟩⟩,⟨⟨(R u15 Z302 15),Z1230,Z2170,Z3491⟩,⟨(R Z509 u66 66),(R u92 Z1443 92),Z2332,Z3936⟩,⟨Z713,Z1764,(R Z2643 u119 119),(R (R Z4119 u53 53) u117 117)⟩,⟨Z1023,Z2014,Z2965,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1063,Z2026,Z2977⟩,⟨(R u15 Z315 15),Z1236,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3505⟩,⟨(R u15 Z518 15),Z1453,Z2341,Z3945⟩,⟨Z722,Z1781,Z2652,Z4124⟩⟩,⟨⟨(R u65 Z127 65),Z1126,Z2057,Z3071⟩,⟨Z356,(R Z1285 u81 81),Z2231,Z3670⟩,⟨(R Z559 u79 79),Z1509,Z2371,Z4034⟩,⟨Z822,(R u98 Z1836 98),(R Z2697 u114 114),Z4156⟩⟩,⟨⟨Z194,Z1184,Z2096,Z3220⟩,⟨Z404,Z1341,Z2262,Z3868⟩,⟨Z618,Z1536,Z2446,Z4056⟩,⟨Z936,(R u34 Z1918 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z936⟩⟩,⟨⟨(R Z270 u2 2),Z1216,(R u34 Z2137 34),Z3327⟩,⟨(R u65 Z449 65),(R u92 Z1429 92),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3917⟩,⟨Z663,(R u92 Z1649 92),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4103⟩,⟨(R u18 Z982 18),Z1971,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1087 18),Z2040,Z2992⟩,⟨Z329,(R Z1256 u17 17),(R u111 Z2201 111),Z3547⟩,⟨(R u15 Z525 15),Z1478,Z2345,Z3951⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R Z1795 u97 97),Z2678,Z4130⟩⟩,⟨⟨Z139,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2062,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z381,(R u18 Z1305 18),Z2236,Z3706⟩,⟨Z565,Z1514,Z2377,Z4040⟩,⟨(R Z826 u79 79),(R u98 Z1841 98),Z2768,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z411 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2268,Z3901⟩,⟨Z628,Z1541,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4063⟩,⟨Z950,(R u98 Z1936 98),Z2898,Z950⟩⟩,⟨⟨Z283,Z1223,(R u98 Z2152 98),Z3415⟩,⟨(R Z483 u2 2),(R u92 Z1436 92),(R u111 Z2306 111),Z3925⟩,⟨(R Z668 u79 79),(R u98 Z1736 98),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z4109 u53 53) u117 117)⟩,⟨(R u82 Z999 82),(R (R (R Z1984 u47 47) u55 55) u167 167),Z2948,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1108 82),Z2045,Z2998⟩,⟨Z336,Z1267,(R Z2220 u123 123),Z3632⟩,⟨Z536,(R (R Z1496 u95 95) u125 125),Z2362,Z3957⟩,⟨Z814,(R u34 Z1810 34),Z2682,(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨Z176,Z1161,Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨Z388,(R u82 Z1319 82),Z2250,Z3793⟩,⟨(R u92 Z597 92),Z1527,(R u127 (R u111 Z2411 111) 127),Z4046⟩,⟨(R u82 Z906 82),(R (R Z1877 u33 33) u53 53),Z2795,Z4164⟩⟩,⟨⟨(R u65 Z225 65),Z1202,Z2117,Z3317⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2273,Z3907⟩,⟨(R u15 Z633 15),Z1547,(R u111 Z2466 111),Z4069⟩,⟨Z961,(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128),Z961⟩⟩,⟨⟨(R Z296 u66 66),Z1227,(R u98 Z2161 98),Z3445⟩,⟨Z497,(R u92 Z1440 92),Z2329,Z3931⟩,⟨(R (R Z695 u16 16) u142 142),Z1751,Z2636,Z4113⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2007 u119 119),(R (R Z2961 u123 123) u125 125),(R u92 (R u82 Z1010 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1115 82),Z2053,(R Z3013 u114 114)⟩,⟨(R Z350 u79 79),Z1274,Z2227,Z3639⟩,⟨Z547,Z1501,Z2367,Z4017⟩,⟨Z818,(R u98 Z1826 98),Z2692,Z4140⟩⟩,⟨⟨Z187,(R (R Z1179 u95 95) u119 119),Z2083,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z400,(R u92 (R u82 Z1328 82) 92),Z2257,Z3847⟩,⟨(R u92 Z608 92),Z1532,(R u127 (R u111 Z2422 111) 127),Z4050⟩,⟨Z917,Z1905,(R (R Z2804 u114 114) u117 117),Z917⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u34 Z2131 34),Z3321⟩,⟨(R u65 Z441 65),(R u92 Z1425 92),Z2281,(R (R Z3913 u53 53) u117 117)⟩,⟨Z651,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2488,Z4075⟩,⟨(R Z965 u81 81),Z1955,Z2912,(R Z965 u81 81)⟩⟩,⟨⟨(R u15 Z305 15),Z1232,Z2174,Z3493⟩,⟨(R Z510 u66 66),(R u92 Z1444 92),Z2333,Z3937⟩,⟨Z718,(R Z1769 u33 33),(R Z2644 u123 123),Z4120⟩,⟨(R (R Z1046 u17 17) u53 53),Z2016,Z2966,(R (R Z1046 u17 17) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

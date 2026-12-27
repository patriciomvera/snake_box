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
private def s1639685 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16712114409) (lf 141838208024582) (lf 141838208024582)) (node (lf 1384489) (lf 131951059927056) (lf 1384489) (lf 1384489)) (node (lf 103366643761306) (lf 2031736) (lf 103366643761306) (lf 103366643761306)) (lf 121510733439131)) (node (node (lf 918828892453707914) (lf 991329) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15906250925) (lf 113260167282716) (lf 15906250925) (lf 15906250925)) (lf 178126521466952) (lf 15101206689)) (node (node (lf 5838921751) (lf 3522847) (lf 5838921751) (lf 5838921751)) (node (lf 1466419) (lf 133053121708086) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 136905372803273)) (node (node (lf 106113677893777) (lf 3391835) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953510069) (lf 1687630) (lf 12953510069) (lf 12953510069)) (lf 981902380739747986) (lf 1666395641519816786))) (node (node (node (lf 11208351879) (lf 139104664527037) (lf 11208351879) (lf 11208351879)) (node (lf 15637815465) (lf 102264782405656) (lf 15637815465) (lf 15637815465)) (node (lf 106115557187741) (lf 136355683172466) (lf 106115557187741) (lf 106115557187741)) (lf 139103322218715)) (node (node (lf 5301985295) (lf 794689) (lf 5301985295) (lf 5301985295)) (node (lf 96768768688294) (lf 1277980) (lf 96768768688294) (lf 96768768688294)) (lf 14228750536) (lf 1884387)) (node (node (lf 50031738724379) (lf 3424567) (lf 50031738724379) (lf 50031738724379)) (node (lf 1089971177462849682) (lf 1523770) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1712209) (lf 139104396091565)) (node (node (lf 1008894837687255184) (lf 3539303) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 16711606425) (lf 138552827412566) (lf 16711606425) (lf 16711606425)) (lf 1761367) (lf 134156727763122))) (node (node (node (lf 9597722763) (lf 139104597409980) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 123155503644696) (lf 102816082665643) (lf 102816082665643)) (lf 139101174472885) (lf 9298154428528259072156)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1425454) (lf 106114751783085) (lf 106114751783085)) (lf 47834057990151) (lf 127558852821190)) (node (node (lf 10478164998020038606860) (lf 3391803) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548469) (lf 113262583201856) (lf 1548469) (lf 1548469)) (lf 132505178595473) (lf 132507057856721)) (node (node (lf 12081004712) (lf 3449251) (lf 12081004712) (lf 12081004712)) (node (lf 16711688361) (lf 136354072559706) (lf 16711688361) (lf 16711688361)) (lf 1777753) (lf 136905641320629))) (node (node (node (lf 11476885643) (lf 1024113) (lf 11476885643) (lf 11476885643)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 139100905971869) (lf 15101305049)) (node (node (lf 29139004497941) (lf 3408159) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 117659958689846) (lf 132504104607919) (lf 132504104607919)) (lf 50033081294923) (lf 127008761233574)) (node (node (lf 157231907782670) (lf 3424599) (lf 157231907782670) (lf 157231907782670)) (node (lf 1499191) (lf 1572928) (lf 1499191) (lf 1499191)) (lf 1728595) (lf 132506990739632)) (node (node (lf 127005338443943) (lf 95667175669776) (lf 127005338443943) (lf 127005338443943)) (node (lf 1116992775226982552) (lf 133056342933606) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 136904298930377) (lf 139104933028021)))) (node (node (node (node (lf 1204359) (lf 16712114393) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 136349106503696) (lf 11879653543) (lf 11879653543)) (node (lf 1548349) (lf 2064508) (lf 1548349) (lf 1548349)) (lf 1810525)) (node (node (lf 1171471) (lf 991297) (lf 1171471) (lf 1171471)) (node (lf 15906349229) (lf 117658213859356) (lf 15906349229) (lf 15906349229)) (lf 1679561) (lf 123709890961617)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 63225878470707) (lf 136351656640566) (lf 63225878470707) (lf 63225878470707)) (lf 43435743043599) (lf 136905372803241)) (node (node (lf 123708011454621) (lf 3440987) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953510057) (lf 133054732320846) (lf 12953510057) (lf 12953510057)) (lf 14832804051) (lf 1666395641519685682))) (node (node (node (lf 13356032135) (lf 139104664395965) (lf 13356032135) (lf 13356032135)) (node (lf 1908905) (lf 105563317338136) (lf 1908905) (lf 1908905)) (lf 139101174472891) (lf 139103322218709)) (node (node (lf 927820697673220230) (lf 3162371) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 96768768688270) (lf 131951865233436) (lf 96768768688270) (lf 96768768688270)) (lf 1630279) (lf 1982691)) (node (node (lf 6107389979) (lf 3473719) (lf 6107389979) (lf 6107389979)) (node (lf 1482931) (lf 131953878499386) (lf 1482931) (lf 1482931)) (lf 44535523155985) (lf 132507057627309)) (node (node (lf 160532187676712) (lf 3482023) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953493657) (lf 1785946) (lf 12953493657) (lf 12953493657)) (lf 1540279456911474710) (lf 2007157))) (node (node (node (lf 10403029131) (lf 139104597278908) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 1245208) (lf 102816082649227) (lf 102816082649227)) (lf 106115557073053) (lf 1843419)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 102266795671606) (lf 132503030849709) (lf 132503030849709)) (lf 14564335817) (lf 127558852821158)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1482901) (lf 117660629778496) (lf 1482901) (lf 1482901)) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (node (lf 16711688345) (lf 138553095848026) (lf 16711688345) (lf 16711688345)) (lf 66526426882073) (lf 139104664576213))) (node (node (node (lf 15944059559947) (lf 1024097) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 12953559201) (lf 15101305041)) (node (node (lf 3691192343) (lf 3440927) (lf 3691192343) (lf 3691192343)) (node (lf 132504104607917) (lf 119858981978166) (lf 132504104607917) (lf 132504104607917)) (lf 50033081278475) (lf 1908841)) (node (node (lf 19193348118) (lf 3473751) (lf 19193348118) (lf 19193348118)) (node (lf 170427993702422) (lf 117661569302606) (lf 170427993702422) (lf 170427993702422)) (lf 50033618231379) (lf 132506990543024)) (node (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 1414163272303001626) (lf 138553901154406) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1558296054712647706) (lf 1135043461982863540)))) (node (node (node (node (lf 1204363) (lf 136905574121688) (lf 1204363) (lf 1204363)) (node (lf 1384615) (lf 85772107743256) (lf 1384615) (lf 1384615)) (node (lf 68723570860061) (lf 133057014022256) (lf 68723570860061) (lf 68723570860061)) (lf 68725718605853)) (node (node (lf 3154255887) (lf 925793) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 119857237147676) (lf 1433647) (lf 1433647)) (lf 1745097) (lf 1013430876934635680)) (node (node (lf 3959660571) (lf 3457327) (lf 3959660571) (lf 3959660571)) (node (lf 133603213631667) (lf 138550679928886) (lf 133603213631667) (lf 133603213631667)) (lf 1504246261309063182) (lf 1117020816129196200)) (node (node (lf 123708011454617) (lf 3539291) (lf 123708011454617) (lf 123708011454617)) (node (lf 16711688375) (lf 138552290541646) (lf 16711688375) (lf 16711688375)) (lf 14832836821) (lf 134156727894226))) (node (node (node (lf 110512261177481) (lf 139104127525053) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 139100906021045) (lf 139103322218701)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 96768768655502) (lf 133051376877596) (lf 96768768655502) (lf 96768768655502)) (lf 47834058006599) (lf 1612345848116297798)) (node (node (lf 981870491076804746) (lf 3506487) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058227) (lf 133053390143546) (lf 12685058227) (lf 12685058227)) (lf 62127843434513) (lf 131957301805228)) (node (node (lf 1417385) (lf 3391859) (lf 1417385) (lf 1417385)) (node (lf 16711688373) (lf 131956025983066) (lf 16711688373) (lf 16711688373)) (lf 1540279456911376406) (lf 139104933028083))) (node (node (node (lf 10403045515) (lf 139104060407996) (lf 10403045515) (lf 10403045515)) (node (lf 95669055742090) (lf 131951596797976) (lf 95669055742090) (lf 95669055742090)) (lf 139101174472877) (lf 1843415)) (node (node (lf 14161436819) (lf 3457291) (lf 14161436819) (lf 14161436819)) (node (lf 106114751783081) (lf 105565330604086) (lf 106114751783081) (lf 106114751783081)) (lf 15638077641) (lf 1044962122311188646)) (node (node (lf 8117414157133615890572) (lf 3178821) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2007221) (lf 119859653066816) (lf 2007221) (lf 2007221)) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 56628540203047) (lf 3416479) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711491737) (lf 1835104) (lf 16711491737) (lf 16711491737)) (lf 136904298930391) (lf 139104664576181))) (node (node (node (lf 24740957921293) (lf 1024065) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 100066027552796) (lf 15906218155) (lf 15906218155)) (lf 12953460897) (lf 15101304993)) (node (node (lf 5838675991) (lf 3473695) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 123157516910646) (lf 106114751733905) (lf 106114751733905)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 19193348110) (lf 3490135) (lf 19193348110) (lf 19193348110)) (node (lf 170427993604118) (lf 119860592590926) (lf 170427993604118) (lf 170427993604118)) (lf 63228026216531) (lf 132506722107568)) (node (node (lf 819750800968704134) (lf 113259361976336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 103366643826858) (lf 1966192) (lf 103366643826858) (lf 103366643826858)) (lf 1558296054712582170) (lf 1117027414004367540)))) (node (node (node (node (lf 9799024774) (lf 139104664527069) (lf 9799024774) (lf 9799024774)) (node (lf 1450153) (lf 100065759117336) (lf 1450153) (lf 1450153)) (node (lf 106115557187757) (lf 136355548954736) (lf 106115557187757) (lf 106115557187757)) (lf 123709890977997)) (node (node (lf 5301739535) (lf 925761) (lf 5301739535) (lf 5301739535)) (node (lf 1360112928808026126) (lf 126454307012636) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1745101) (lf 1859683)) (node (node (lf 6107144219) (lf 3408183) (lf 6107144219) (lf 6107144219)) (node (lf 837769598330101906) (lf 119859250413626) (lf 837769598330101906) (lf 837769598330101906)) (lf 1504246261309030414) (lf 139104396091597)) (node (node (lf 123708011454609) (lf 3457383) (lf 123708011454609) (lf 123708011454609)) (node (lf 16711606441) (lf 1753174) (lf 16711606441) (lf 16711606441)) (lf 16443482325) (lf 134156727894194))) (node (node (node (lf 80396297311661228071944203) (lf 139104597410012) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 32438747488267) (lf 119856968712216) (lf 32438747488267) (lf 32438747488267)) (lf 139100906021037) (lf 139103322218653)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96218677297294) (lf 136349911810076) (lf 96218677297294) (lf 96218677297294)) (lf 56630687948871) (lf 1612345848116068390)) (node (node (lf 10478164998020038606868) (lf 3522871) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16443154611) (lf 136351925076026) (lf 16443154611) (lf 16443154611)) (lf 132506252353743) (lf 138554371571884)) (node (node (lf 1482925) (lf 3424627) (lf 1482925) (lf 1482925)) (node (lf 12953395353) (lf 133055537627226) (lf 12953395353) (lf 12953395353)) (lf 1540278906820018198) (lf 136905641320661))) (node (node (node (lf 11476787339) (lf 1024121) (lf 11476787339) (lf 11476787339)) (node (lf 102266125508746) (lf 133051108442136) (lf 102266125508746) (lf 102266125508746)) (lf 139101174472861) (lf 1843407)) (node (node (lf 15944596496403) (lf 3391773) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783057) (lf 113261912113206) (lf 106114751783057) (lf 106114751783057)) (lf 15638143177) (lf 127558852591782)) (node (node (lf 157231907782670) (lf 3457359) (lf 157231907782670) (lf 157231907782670)) (node (lf 16443220149) (lf 126456722931776) (lf 16443220149) (lf 16443220149)) (lf 132506252353681) (lf 132506990739664)) (node (node (lf 100617059377319) (lf 85771570872336) (lf 100617059377319) (lf 100617059377319)) (node (lf 864791196094234776) (lf 1884262) (lf 864791196094234776) (lf 864791196094234776)) (lf 136904298930389) (lf 139104933028053))) (node (node (node (lf 918828891648401546) (lf 991345) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685025453) (lf 102265050841116) (lf 12685025453) (lf 12685025453)) (lf 106115489988768) (lf 15101272273)) (node (node (lf 47832447000599) (lf 3490079) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 1490998) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 19193315342) (lf 3539287) (lf 19193315342) (lf 19193315342)) (node (lf 1396146124410372118) (lf 126457662455886) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 50033618214931) (lf 1990771)) (node (node (lf 1035927981128999046) (lf 1179664) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 103366643826842) (lf 1982578) (lf 103366643826842) (lf 103366643826842)) (lf 1558295504352788506) (lf 136905641238745)))))
set_option maxRecDepth 65536 in
private def p1639685 : Prog := (q (q (q (q (q (q (q (q (w 0x99a185c04b00b5 0x8cc120422f845e 0x90606280fc8467 0x916122826b0479) (w 0x31a133c04b00b9 0x3ac038430d8196 0x95e1358256861f 0x942116c22d0491)) (q (w 0x62c094424984ea 0x28408f4251831a 0xc3a188c115042a 0x8c4126430f81de) (w 0x8fe11f80dd0463 0x8ec126c27104b1 0x8ea189c16d04b3 0x2c40384315845a))) (q (q (w 0x2be00a80ae8163 0x3f2058c0b50161 0x98218bc0ff0032 0xc5402b431984ea) (w 0x51c12b823c80af 0xc7605d811e8637 0xc4c02f431f822a 0x24c05781008643)) (q (w 0x76409a81c48127 0x2d405640af83b6 0x4dc0ee407780ee 0x1bc07c41338266) (w 0xc4064413580da 0x9ba064c0fd0202 0x4fc0e7413784e2 0x91a0e2c1dd03b2)))) (q (q (q (w 0x3fa0e7c26d04ea 0x1c2123c0cb01a2 0x9cc115426f810e 0x1ac00082430457) (w 0x90e13a826c80d7 0x2aa0e7c1cf01b5 0x7f2136c09b013e 0x9c610a820f01ae)) (q (w 0x732139c0c301f5 0x59c10a41cd83a6 0xc8e085821283a7 0x4a20c3c1870251) (w 0x34408f432582f2 0x41158254864f 0x4240c840018242 0x21c07c41218216))) (q (q (w 0x554094422b823e 0x36006812884ab 0x8120b3c16703c9 0x9d411c43298116) (w 0xcb6051820e8657 0xcbe06d831500bd 0x2130c32b04c1 0xc92000c15f02b6)) (q (w 0x54c12a415b82ee 0x33c06b80fc82bf 0x956022805a81af 0x36a118c23104b9) (w 0x96402f425d862a 0xc4c02d431582d6 0x74410243138082 0x93e129824e83a3))))) (q (q (q (q (w 0x812129c04100b5 0x7b41074325837a 0xcc602080da8657 0x3a199c1bd03ad) (w 0x9d411b400f846a 0x3e135800e846b 0x76a0e6c13f0399 0x6404a42378282)) (q (w 0x25602680fe8033 0x59a135c04704a5 0x7bc192416782c6 0xcd601a816084eb) (w 0x1c213ac17704e9 0x5ea19bc0ed01e2 0x24003433984c2 0x69c0f581e0800f))) (q (q (w 0x2ec083811e83c3 0xcee0fb820e820f 0x616023818502f5 0x1c219ec13704c5) (w 0x2c03e433f821e 0x4a2005c1b30362 0x434109407d8382 0x72c038434183f2)) (q (w 0xd1601d805a8687 0xcaa1a3c1c90421 0x79a1a4c129038e 0x6a419ac1e5066a) (w 0xcee19d81288697 0x7721a1c0870685 0x6a40b3434d810e 0x49c0e3827082cf)))) (q (q (q (w 0x9c60ae816a824f 0xc5601e815d0629 0x84a1a7c03b065d 0x72419b435183ea) (w 0x83c0ff81d686a7 0x1240bd41ff838e 0x3360668212841f 0xc820c3c165030d)) (q (w 0x28410a4321807a 0x1e40544355813e 0x40401880fc86af 0xd6604f81da8063) (w 0x1c21adc04700b9 0x30c0f1435d813a 0x6c00e806a86bf 0x1ae0e081d6803b))) (q (q (w 0x96014802504f9 0x2ac0548015000d 0x244003c1010062 0xc606880fc802b) (w 0x7f20dcc12b0371 0x9b408041d383a6 0x6ac0da40918122 0xc60658030836b)) (q (w 0x7720e9c1d303f5 0x3b403841fb82be 0x38c070807083fb 0x9f604c807084db) (w 0x7b41084361810e 0x4ec09c800086c7 0x4ee04280ac8273 0x642058c0b10159)))))) (q (q (q (q (q (w 0x25a091c123024a 0x7620c8c0ad002e 0x641234365837a 0xda6128821286cf) (w 0xa2208cc1190425 0x2a21b5c2cf02e6 0x9200bc0ad002e 0x7121b6c14f02ae)) (q (w 0x1e403841c58386 0x2840e640798352 0x71603681c4839b 0x2a400b809d012d) (w 0xb9409782fa802f 0x5e00b81da812f 0x1a60a8814f00d1 0x85200cc01901fd))) (q (q (w 0x74c1a3414f8392 0x27407e41518392 0xdc01c801c83a7 0x9c200ec051009e) (w 0x43419f403782e6 0x13e06180da8073 0xada028c32d0425 0xa9206dc2df00ea)) (q (w 0x174133810d808a 0x2e0de800a84cf 0xda2086c04b0219 0x75a15bc2010382) (w 0xade15b82150336 0x2ec0ec8201068d 0xb7e1a98337022a 0xcb6020803b0519)))) (q (q (q (w 0x1540298013003d 0x7e023829e8027 0xcb4143803d0571 0x15602080dc80a7) (w 0xbda06ec15d06bd 0x2dc08f432d825e 0x7a219fc067016f 0x4bc0a340c5818a)) (q (w 0x6460c88356868f 0x7ea009c0d30025 0x7b410940d38382 0x4cc0a0812886a7) (w 0xd4063413383b6 0x4ce0b28132818f 0x76c0ee81cb00f9 0x354068821080fb))) (q (q (w 0x17c12280a682cb 0x28c04e8100814f 0xd5e05682b0848b 0x976020825d04a5) (w 0xd7e051809f06c9 0x17a1b4c1f100e1 0xca4038436f8052 0x43c0e9437183da)) (q (w 0x6600c80fc83a7 0xb620a7c10f029d 0xc32114c2f50452 0xd60f281e7006a) (w 0x31e0f280c703cd 0x7620dcc0730371 0x4540a8430d8146 0xb7c180415180e2))))) (q (q (q (q (w 0x88410d830305fa 0xbd4114822506e7 0xdde110830086eb 0x13607f83170099) (w 0x402034c06903b5 0xb7c0a8427d84fa 0xb1a071c0e101c6 0xa920a8c29f008e)) (q (w 0x47a18bc2550616 0xc72186c0bb061a 0x49406941138226 0x49601e825481a7) (w 0x5b417c812f05c5 0x33c06642f984e2 0x6cc04181c4819b 0x5ea005c00b037a))) (q (q (w 0x20e18582610096 0x8da067c2170601 0x86417e413d827a 0x88e11183008367) (w 0x8de180821f05f9 0xbb6178821f05d9 0x2da07dc04b01f5 0x11c1a2406180c2)) (q (w 0x2de14c82af0586 0xc7616c821d0605 0xb56179821d05a9 0x6da150c1850541) (w 0x9c13d41b7810a 0xec11f836e84f7 0xafc17b829300ea 0xde6014814680eb)))) (q (q (q (w 0x56a0b2c16500e1 0x87416941ff83fe 0xcdc18e42d385d2 0x56c0d483330396) (w 0x72e0bc834902be 0x5d40e581930669 0xb1410e82b48397 0xa2c10e829a856b)) (q (w 0xbec10e82d68517 0xba605c82b085af 0x1f20e5c2030395 0xda419a407d8176) (w 0x684100830c85f7 0x8140f8826e861b 0x34c03581c10142 0x7ec1a181d680d7))) (q (q (w 0x7c4100806b0252 0xb42069c1cb02be 0xd2a10ec2e5043a 0x6540c980d3064a) (w 0x3a414540d38396 0x3a6020803d056a 0x1cc0598091002d 0x6bc01180430562)) (q (w 0x8bc02f805b06de 0x5bc12f825b0466 0x32c0ac807101d2 0x4bc0d481e703ca) (w 0x246169821d05ae 0xd4c0e480d106e1 0x97415f40b38656 0xa341a782b88397))))))) (q (q (q (q (q (q (w 0x10c15880250396 0xd40608101000e 0x76c1ae81a903ce 0x39408e811b00ce) (w 0x2cc04880ed01e6 0x6ec1948275034a 0x65c0ca81ef040a 0x31a003c0d302ee)) (q (w 0x68403881070352 0x246196816e806b 0x9d407680e50069 0x5dc0f780070652) (w 0xc2c13d403581a6 0x6b4134823300be 0x8140dd81e5034e 0x1cc1ab40b383de))) (q (q (w 0xd1c0d7802306da 0x4bc0a48257045e 0x31419882b4834f 0x5640f480b30182) (w 0x69c125825b02de 0x4bc0c982d501d2 0xd4169821d05ae 0x55c0e881d50656)) (q (w 0x65c0dd8195000e 0x7bc13a8177040a 0xbea003c2ff01a6 0x9640b740358352) (w 0x9440ad806a8167 0x1ae0c5818d02be 0x31610281c104a1 0x1c4069c0630225)))) (q (q (q (w 0x7c407881930246 0x1ac18e81c1040a 0x59a074c2ff000e 0x4a400382ff04ea) (w 0x3c403880bb027a 0x1ac18e80ed01d2 0xd205dc2ff000e 0x4cc0a080bf0666)) (q (w 0x1ac18e807d0252 0x5e40ba817705fe 0x61c00380bb0346 0x1e00380bb02f2) (w 0x1c201ac00900fd 0x56c0768325061a 0x3c41b281dd027e 0x6840ed406b837a))) (q (q (w 0x1f604d809d023e 0x1fc00480ab066e 0x2616f81c500d6 0x24054807d03f9) (w 0xa82004c2df038a 0xb6c17282dd02ba 0x9cc07282ba80d7 0x49408282390492)) (q (w 0xb7c15282f3051e 0x18c0328007021a 0xc2c00f407d8326 0x7840d8401f80b6) (w 0x5bc0b8812b064a 0x8ec121824d04e2 0x394029801f0472 0x18c0328169037a))))) (q (q (q (q (w 0xa9a03fc00702ba 0x1ac04b812f030a 0x5bc0cb815d02d2 0x8e411d8319049a) (w 0xb7c0ae807f003e 0x1ae03180070326 0x1f60c9807d058d 0x1f403580e500a5)) (q (w 0x654173806502d2 0x29c03a80da80d7 0xd94034802500a6 0x46c064808d06ba) (w 0xac407880ed023a 0x654072806700c6 0x19400381df00d6 0x9405c8008804b))) (q (q (w 0x6cc181400981ca 0x1a6013805e804b 0x7dc07b808703f5 0xd62035c0d505be) (w 0x2cc02c40758392 0x37c0dc816e80fb 0xd3203fc22d049a 0x11412e40978386)) (q (w 0x81204ec0c3008b 0x1ae0e180e700d6 0x1ac0cc819f03fd 0x7e4068821280d7) (w 0x25c0cf8328814f 0x1ae07a806a812f 0x2ce0e1808703b1 0x1c205dc26102fd)))) (q (q (q (w 0x82404b80a7814e 0xb6411180a3041a 0x55419d40978452 0x59403a819b02a6) (w 0x8a416c82230166 0x81c0624075812e 0x724035815b014e 0x88c03a82b7038e)) (q (w 0x89c17e82d90452 0x1a2035c31d05b2 0x84203ac0270636 0x2ec13540978402) (w 0x4e40a240a3808e 0x4b4126825702d6 0x1d411d823d0262 0xbaa03ac02700be))) (q (q (w 0xcf40bd40a78312 0x2ce060804303c6 0x7e18b801f058d 0x5aa05dc19705c1) (w 0xc42062c173007a 0x8da068c18f00c6 0x1a206dc06b01ca 0x19413b8285007a)) (q (w 0x6fc0ee406980ce 0x2ac01a80a881bf 0x34c009822a806b 0xcda009c10900c6) (w 0xc2069c009020e 0xcc0b0403186ce 0x13a019c1630302 0x39e132824f0082)))))) (q (q (q (q (q (w 0x1aa074c361023d 0xc4c16040f581e6 0x1b40e480ae81ef 0x5b4118804e815f) (w 0x82082c173007e 0x46016802f0022 0x8610980d70191 0xdda016c14f01b5)) (q (w 0x16a017c2f501ca 0x5340a3405b8466 0x33e06783028193 0x8aa06bc0bb005d) (w 0x2403540db81aa 0xc603780308013 0x3fc191803303d1 0x64c01740338216))) (q (q (w 0xa0c10f828081ff 0x18c03482a2820f 0x5a034c35b032a 0x3fc175401780f6) (w 0x426085824081ff 0x23c15882e9002d 0x3c04681090592 0x1d40a580010036)) (q (w 0x9fc17f82f70272 0xc84096812f0262 0x35c0b9803d018a 0x11c11d824d047a) (w 0x1a40d082e70526 0x19403380cf01fe 0x18c15480d7005e 0x610f82fd005e)))) (q (q (q (w 0x60008195005d 0x40ef80e3019d 0x6180821f05fa 0x2ba007c11106a1) (w 0x38403880ad00f6 0x9e408380b900ee 0x40118029004e 0xbc06b8067019e)) (q (w 0x418f80ce8003 0x87c155400184da 0x411b4017855e 0xb2c10f82ce8003) (w 0x607280008037 0x1aa017c15d0671 0x334038403d8002 0x43c0e9821480cf))) (q (q (w 0x99c0a8805c80d3 0xc002802a80bb 0x16036830e8007 0xae0ed808903ad) (w 0x64203ac08b03b9 0x2d403681a900f2 0x1de0fa811880db 0x10c02481010591)) (q (w 0x27c05080968093 0x2841b182fe80f3 0x37415f407b813e 0x5741078263026e) (w 0x73c06e408985d6 0xa9414e803f0186 0x8140f58089050a 0x6240c7818301e6))))) (q (q (q (q (w 0xfe000807906aa 0x1ea044c09d0575 0xd5201fc06b007e 0x3f4164408d814e) (w 0x5ea047c1e30182 0x4dc04740498092 0x2340ae804904c6 0x8140f581830132)) (q (w 0x12603c809f06aa 0x40407e815d0165 0x264024829f054a 0x7ac0c4818f0306) (w 0x27c1aa8079040a 0x654173807b007e 0x1260328310807f 0xa7c123803904f9))) (q (q (w 0x21c02180470096 0x11c025829e8073 0x1c418f8236808f 0x1ac07780eb01ea) (w 0x4340a84065833a 0x47c01f822a80f3 0xfe000806f022a 0x60c0bd805b04c9)) (q (w 0x654032800100a6 0x5f4096813880b7 0x8e418983190262 0xb0414b825302e6) (w 0x60c02d815d05c6 0x654032800105ce 0xbc05b406f832e 0xb9c0c1806f0612)))) (q (q (q (w 0x19401c80ed0002 0x63c0ce8327032a 0x1ee04182ce805f 0xbc0f4815900b5) (w 0x32c193818f0072 0x312017c19d01aa 0xcc0ac801f04b2 0xc2019c2e703d2)) (q (w 0x22416382ed0172 0xbc4147803305de 0x32c06a802f054a 0x14c173832701da) (w 0x63c0ce80650002 0xca017c1950326 0x22402282ef0182 0xbc41058121058e))) (q (q (w 0x1c414780f10456 0x14c17382a50576 0xcc415940318002 0x304124822d01f6) (w 0x7c01982390476 0x42019c00105ce 0xa52006c0bd001a 0x40298033043e)) (q (w 0x7409880c88023 0xabc14c8307004e 0x8d412b80110506 0x3400f8239047a) (w 0x48401580470176 0x8ac081820b041a 0x60c038808101e2 0xc4000805305ce)))))))) (q (q (q (q (q (q (w 0x19401f819b005e 0x62c0c6819d0332 0x360ca8193031e 0x1bc184815d00f5) (w 0x3c41158121008e 0x402982e70306 0x19401f802f0062 0x62c0c6819d0332)) (q (w 0x340ca8193031e 0x67401f802f00e2 0x3603580650332 0x4d2008c15f0055) (w 0x7600680010092 0x68404581dd046d 0x7b400e8071023e 0x21c006806b001e))) (q (q (w 0x34007801d00e2 0x8da00ec06b03da 0x45410480710022 0x3c0f681f3003a) (w 0x6da008c00d00d6 0x6fc0a483790256 0x8da00ec0bf01be 0x8f412b801d066e)) (q (w 0x1b4158802900ba 0x6a400080c70326 0x1440388001018e 0x34035800f0022) (w 0x8b4027400f8176 0xdc16140118476 0x93400080110576 0x1cc0da401d8476)))) (q (q (q (w 0xbe402a812b037e 0xb04184817301ee 0x8b4126801d05de 0x9e00082550476) (w 0x4140bf814300b1 0xa740ae801d01ce 0x9c15282ad055e 0xb9c0cb82930002)) (q (w 0x14c0c9800f00f2 0x3bc05d81950002 0x28a013c06b05be 0x57418a83130286) (w 0xb3414f836b0566 0xb7c0138289058e 0x1e4000819505ce 0x3bc05d8193001e))) (q (q (w 0x3c400d402780d6 0x5a00dc02700d6 0xb9c078801d024a 0x407780530326) (w 0x3c41844017832a 0x7a00ec305043e 0x7400b82870022 0x3bc02980270036)) (q (w 0x3c0c9806b0002 0x1240384011832a 0x44035800d01d6 0x93403f80908023) (w 0xd14061815d0476 0x1e414982ff05d6 0x402982e70326 0x4405d819500d6))))) (q (q (q (q (w 0x415f800f0356 0xafa007c2c900d6 0x45c1154011807a 0x45c03183530002) (w 0x84a00bc00d00ee 0x1ac08b806301b6 0x4406c800f001a 0x80c0e681a48023)) (q (w 0x18c08f82150426 0x44035800d022e 0x3441874011801e 0x3e035800f0022) (w 0xd0403880f100d5 0x82008c00f001a 0x8da00dc0010216 0x4ec07c401d8022))) (q (q (w 0xcfc05c800301aa 0x64c0cb8019009a 0x68403a401f8002 0x19c06680bf01d2) (w 0x1840094021801a 0xc3c00c8001003e 0x49c007801b0042 0x341098011003a)) (q (w 0x42c035401180d6 0x4600780110027 0x2c2009c013001d 0x8c01482b1010a) (w 0x30400180948037 0x21419780b10126 0x65c19f8005002e 0x4c10981f500e2)))) (q (q (q (w 0x64c006800f0022 0xe0ca82e70082 0xc00c80c1065d 0x84c0fa80710036) (w 0x3400780110026 0x2ec0ca82e70082 0xcc2001c001057e 0xafc014804100ae)) (q (w 0xc035400585ce 0x34007802d0007 0x85405080148023 0xc006800f021e) (w 0x65400282b08027 0x10c03480c10176 0x340878215048a 0x44009800f0006))) (q (q (w 0x161b9806a8007 0x89414c82df0529 0xa4410d829b0442 0x3e0018374801b) (w 0x1f2002c2250009 0x574097804b0052 0x65c17382e100a6 0xbd40358001032a)) (q (w 0xbac00582f7000a 0x77c0c981ab01ea 0x405282df000e 0xbf400282f500d6) (w 0xe0018302800f 0xb240038301042e 0xc02003c00505ea 0x3c181821701a6)))))) (q (q (q (w 0xbd403582fd000e 0x8640014007800a 0xe00282f5000e 0xb12002c00d00d5) (w 0x1ac00082bd0436 0x2e0078024800f 0xd2006c00f019d 0x47c078833706be)) (q (w 0xec11f805e8023 0x1cc00680f3000a 0x2e405580230152 0x1c03580030562) (w 0x240084005801e 0xac400080b9000a 0x94006806b0006 0x26c19b4001801e))) (w 0x2e4000800d023e 0x600182b100d6 0x2c000800906e9 0x1a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639685 : (runProg 5 (evenMask 217) (s1639685,get4 s1639685 0) p1639685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h64 h79 h92 h95 h117 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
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
  have good : Claims4 f s1639685 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u92 Z3112 92),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z970,Z3914,Z970,Z970⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z4160 u53 53) u117 117),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2309⟩,⟨⟨(R Z298 u66 66),(R u64 (R u63 Z3270 63) 64),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1115 82),Z3949,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u111 Z2470 111)⟩,⟨⟨(R u15 Z531 15),Z3467,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1235,Z4047,Z1235,Z1235⟩,(R u98 Z1948 98),Z2690⟩,⟨⟨Z817,Z3735,Z817,Z817⟩,⟨(R u92 Z1421 92),(R (R Z4109 u53 53) u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R Z2112 u97 97),(R (R Z2933 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3221,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1009 82),Z3924,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1529,Z4165,Z1529,Z1529⟩,Z2358⟩,⟨⟨(R u15 Z320 15),(R u64 (R u63 Z3274 63) 64),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3956 u53 53) u117 117),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z628,Z3575,Z628,Z628⟩,⟨(R Z1285 u81 81),(R (R Z4060 u53 53) u117 117),(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2011,Z2794⟩,⟨⟨(R Z825 u79 79),Z3792,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u92 Z1430 92),Z4123,(R u92 Z1430 92),(R u92 Z1430 92)⟩,Z2170,(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3225 u125 125) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1051,Z3931,Z1051,Z1051⟩,Z1539,Z2380⟩,⟨⟨(R u65 Z449 65),Z3337,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1210,(R (R Z4029 u53 53) u117 117),Z1210,Z1210⟩,Z1764,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R Z695 u16 16),Z3591,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z4067,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,Z2047,Z2897⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3861,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u92 Z1438 92),Z4131,(R u92 Z1438 92),(R u92 Z1438 92)⟩,Z2223,Z2995⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u64 (R u63 Z3266 63) 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1103 82),Z3938,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1545,(R u111 Z2462 111)⟩,⟨⟨Z471,Z3462,Z471,Z471⟩,⟨Z1217,Z4039,Z1217,Z1217⟩,Z1854,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z3719,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1341,(R (R Z4074 u53 53) u117 117),Z1341,Z1341⟩,Z2064,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z950,Z3900,Z950,Z950⟩,⟨(R u92 Z1444 92),Z4155,(R u92 Z1444 92),(R u92 Z1444 92)⟩,Z2266,Z3004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z3113 92),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z997 82),Z3916,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1500,(R (R Z4161 u53 53) u117 117),Z1500,Z1500⟩,Z2329⟩,⟨⟨Z300,(R u64 (R u63 Z3271 63) 64),Z300,Z300⟩,⟨(R u82 Z1120 82),Z3950,(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u98 Z1735 98),Z2472⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,⟨Z1248,Z4048,Z1248,Z1248⟩,Z1971,Z2691⟩,⟨⟨Z819,Z3737,Z819,Z819⟩,⟨(R u92 Z1425 92),Z4111,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R u98 Z2148 98),(R (R Z2935 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3222,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z3925,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,Z1530,Z2367⟩,⟨⟨(R Z348 u79 79),Z3317,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3957,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1746,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R u15 Z634 15),Z3577,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z4061,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,Z2015,Z2795⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3830,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u92 Z1432 92),(R (R Z4128 u53 53) u117 117),(R u92 Z1432 92),(R u92 Z1432 92)⟩,(R (R Z2193 u47 47) u59 59),Z2965⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3226 u125 125) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,(R (R Z3935 u53 53) u117 117),Z1063,Z1063⟩,Z1540,(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨(R u65 Z450 65),Z3339,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z4034,Z1212,Z1212⟩,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z720,Z3620,Z720,Z720⟩,⟨(R u92 (R u82 Z1328 82) 92),Z4068,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩,Z2051,Z2901⟩,⟨⟨Z917,Z3866,Z917,Z917⟩,⟨(R u92 Z1439 92),Z4132,(R u92 Z1439 92),(R u92 Z1439 92)⟩,Z2233,Z2997⟩⟩,⟨⟨⟨Z249,(R u64 (R u63 Z3267 63) 64),Z249,Z249⟩,⟨(R u82 Z1107 82),Z3939,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u92 Z1644 92),(R u111 Z2463 111)⟩,⟨⟨(R u15 Z518 15),Z3463,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1223,Z4040,Z1223,Z1223⟩,Z1867,Z2647⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3721,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z4103,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,Z2065,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z961,Z3902,Z961,Z961⟩,⟨(R (R Z1470 u31 31) u61 61),Z4157,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R (R Z2299 u47 47) u61 61),(R Z3013 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3118 u123 123) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u82 Z998 82) 92),Z3918,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1510,Z4162,Z1510,Z1510⟩,Z2339⟩,⟨⟨(R u15 Z308 15),(R u64 (R u63 Z3272 63) 64),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,Z3951,Z1129,Z1129⟩,(R u98 Z1736 98),(R Z2487 u128 128)⟩,⟨⟨(R u15 Z621 15),Z3540,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1274,Z4049,Z1274,Z1274⟩,(R (R Z1982 u47 47) u55 55),(R Z2697 u114 114)⟩,⟨⟨Z822,Z3741,Z822,Z822⟩,⟨(R u92 Z1427 92),Z4113,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u98 Z2154 98),(R (R Z2959 u123 123) u125 125)⟩⟩,⟨⟨⟨Z186,Z3223,Z186,Z186⟩,⟨Z1023,Z3929,Z1023,Z1023⟩,Z1533,Z2369⟩,⟨⟨Z404,Z3333,Z404,Z404⟩,⟨(R (R Z1180 u95 95) u119 119),Z3958,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1751,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z666 u79 79),Z3578,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1319 82),Z4062,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2021,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u82 Z906 82),Z3835,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u92 Z1433 92),Z4129,(R u92 Z1433 92),(R u92 Z1433 92)⟩,(R (R Z2195 u47 47) u59 59),Z2992⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3227 u125 125) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1072 u81 81) u117 117),Z3936,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,Z1541,(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨(R u65 Z452 65),Z3366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1213,Z4035,Z1213,Z1213⟩,(R u98 Z1837 98),(R Z2644 u123 123)⟩,⟨⟨Z723,Z3632,Z723,Z723⟩,⟨(R u92 (R u82 Z1329 82) 92),Z4069,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,Z2054,Z2904⟩,⟨⟨Z935,Z3875,Z935,Z935⟩,⟨(R u92 Z1440 92),(R (R Z4136 u53 53) u117 117),(R u92 Z1440 92),(R u92 Z1440 92)⟩,Z2255,Z2998⟩⟩,⟨⟨⟨Z261,(R u64 (R u63 Z3268 63) 64),Z261,Z261⟩,⟨(R u82 Z1109 82),Z3944,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u92 Z1649 92),(R u111 Z2465 111)⟩,⟨⟨(R u15 Z519 15),Z3464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1225,Z4041,Z1225,Z1225⟩,(R u98 Z1942 98),Z2678⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3722,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z4104,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,Z2076,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z964 u81 81),Z3906,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z4158 u53 53) u117 117),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2300 u47 47) u61 61),(R Z3015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3220,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z3923,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1528,Z4163,Z1528,Z1528⟩,Z2357⟩,⟨⟨(R u15 Z309 15),(R u64 (R u63 Z3273 63) 64),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3955,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,(R u98 Z1739 98),Z2488⟩,⟨⟨(R u15 Z622 15),Z3574,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1282 u81 81),Z4055,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R (R Z1983 u47 47) u55 55),Z2793⟩,⟨⟨Z823,Z3789,Z823,Z823⟩,⟨(R u92 Z1429 92),(R (R Z4119 u53 53) u117 117),(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u98 Z2160 98),(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨Z218,(R (R Z3224 u125 125) u128 128),Z218,Z218⟩,⟨Z1037,Z3930,Z1037,Z1037⟩,Z1535,Z2371⟩,⟨⟨Z405,Z3335,Z405,Z405⟩,⟨(R (R Z1181 u95 95) u119 119),Z3959,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1763,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R Z694 u16 16),Z3579,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u82 Z1323 82),Z4063,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2045,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u82 Z910 82),Z3837,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u92 Z1437 92),Z4130,(R u92 Z1437 92),(R u92 Z1437 92)⟩,(R (R Z2196 u47 47) u59 59),Z2994⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u64 (R u63 Z3265 63) 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1074 u81 81) u117 117),Z3937,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,Z1542,(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z460,Z3452,Z460,Z460⟩,⟨Z1216,Z4038,Z1216,Z1216⟩,(R u98 Z1839 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z3684,(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u82 Z1332 82),Z4073,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2057,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z948,Z3896,Z948,Z948⟩,⟨(R u92 Z1441 92),(R (R Z4153 u53 53) u117 117),(R u92 Z1441 92),(R u92 Z1441 92)⟩,Z2261,Z3003⟩⟩,⟨⟨⟨(R Z296 u66 66),(R u64 (R u63 Z3269 63) 64),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1113 82),Z3945,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R (R Z1656 u95 95) u128 128),(R u111 Z2466 111)⟩,⟨⟨Z522,Z3465,Z522,Z522⟩,⟨Z1226,(R (R Z4045 u53 53) u117 117),Z1226,Z1226⟩,(R u98 Z1943 98),Z2680⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3724,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1367 u31 31) u59 59),Z4108,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,Z2077,Z2912⟩,⟨⟨(R Z967 u81 81),(R (R Z3913 u53 53) u117 117),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z4159 u53 53) u117 117),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2302 u47 47) u61 61),Z3111⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639685 ok1639685)

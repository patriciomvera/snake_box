import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138554572243056) (lf 90119) (lf 90119)) (lf 1384601) (lf 53332555800609) (lf 3318163)) (node (lf 11745222795) (lf 14564270217) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 14563877015) (lf 118211795902611) (lf 68727597867093) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 136904298930391) (lf 3408153) (lf 16107044931))) (node (node (lf 4765048839) (lf 12550774941) (lf 106994141352965631956762658) (lf 3228009)) (node (lf 5570256915) (lf 7315628109) (lf 68727060930667) (lf 136349106503696)) (node (lf 14698373275) (lf 14832804051) (lf 136905574121688) (lf 12483674170)) (node (lf 102816082665643) (lf 12765570287955624935450) (lf 3162419) (lf 123159664394326))) (node (node (lf 900812294652502150) (lf 1745101) (lf 57731273482311) (lf 3391859)) (node (lf 117108525670547) (lf 53331750412365) (lf 9298240007367613317292) (lf 136349643374616)) (node (lf 53328528777241) (lf 12617996333166656897046) (lf 1711438235534524508) (lf 12214452278)) (node (lf 96218677297294) (lf 68725718605853) (lf 3227973) (lf 136354072559706))) (node (node (lf 24740957888523) (lf 126457260597382) (lf 62129454243913) (lf 3375485)) (node (lf 14429659287) (lf 132505178546321) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 1876137) (lf 66526963769431) (lf 8658034785) (lf 123157785346106)) (node (lf 837769598262853778) (lf 139103322218653) (lf 3178833) (lf 16242221170)))) (node (node (node (lf 1204359) (lf 1531963) (lf 106390194929471084095537184) (lf 3473761)) (node (lf 114908697059469) (lf 58829174317131) (lf 59930565173323) (lf 102264245534736)) (node (lf 50029725442059) (lf 981902380739747986) (lf 112434676557187076642734132) (lf 15436374118)) (node (lf 3288670247) (lf 136903762043033) (lf 3178785) (lf 14362001486))) (node (node (lf 10134610055) (lf 2072733) (lf 1089997568963535010) (lf 3457387)) (node (lf 12013707411) (lf 14832771277) (lf 68726792478765) (lf 11678187544)) (node (lf 10478164982626875817996) (lf 16443449557) (lf 2072763) (lf 14631157850)) (node (lf 129205167055019) (lf 14832853147) (lf 3408183) (lf 128657222615126))) (node (node (lf 2885804043) (lf 1630279) (lf 1612345298024710182) (lf 3178869)) (node (lf 30238247673875) (lf 62128917192783) (lf 13577380161132188991568) (lf 100066027552796)) (node (lf 319523) (lf 119311441748119) (lf 2072813) (lf 12214640694)) (node (lf 96218677297294) (lf 68725718556701) (lf 3162439) (lf 126458870415456))) (node (node (lf 112710479093899) (lf 7047028807) (lf 66528037642313) (lf 3473789)) (node (lf 118209782145171) (lf 1728595) (lf 16443662547) (lf 1425571)) (node (lf 56628540153895) (lf 66526963769429) (lf 3293443) (lf 128655343566906)) (node (lf 1499191) (lf 8265136760400524181660) (lf 3359063) (lf 16913309820)))) (node (node (node (lf 1335443) (lf 1414164371814563866) (lf 123709823844560) (lf 3162467)) (node (lf 114358941237388) (lf 58829174300683) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 10537361555) (lf 5973385299) (lf 1135043461982748884) (lf 16107462768)) (node (lf 15637749927) (lf 123709622395033) (lf 3326245) (lf 1876046))) (node (node (lf 13355901063) (lf 581699) (lf 860261) (lf 3375473)) (node (lf 14161207443) (lf 14832738445) (lf 110016824881924623227781164) (lf 117657945423896)) (node (lf 990878240020267148) (lf 9003002018649834406036) (lf 1925339) (lf 15436464230)) (node (lf 1417261) (lf 53332555817045) (lf 3391803) (lf 138552827412566))) (node (node (lf 9597722763) (lf 56630687948871) (lf 127558852821190) (lf 3408249)) (node (lf 47832447000599) (lf 62128917192777) (lf 132506990739664) (lf 117658213859356)) (node (lf 1368227) (lf 118761685926038) (lf 1056863) (lf 131953610063926)) (node (lf 32439284441139) (lf 139103322218715) (lf 3342667) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 14027399367) (lf 136905372803303) (lf 3383707)) (node (lf 118209782145159) (lf 63228026216531) (lf 133605898215603) (lf 12483584058)) (node (lf 100617059377319) (lf 53332287234073) (lf 3449251) (lf 138550948364346)) (node (lf 1396149973036613654) (lf 6510338139) (lf 3539287) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 12550758555) (lf 123709823844560) (lf 3424615)) (node (lf 1812127763) (lf 5436448843) (lf 15906726059) (lf 126453501706256)) (node (lf 12550627475) (lf 6241853525) (lf 1693423836756607064) (lf 16644333688)) (node (lf 58827831877675) (lf 1794139) (lf 3162411) (lf 16241279054))) (node (node (lf 22541666230281) (lf 11953940565911115726914) (lf 1908965) (lf 3482023)) (node (lf 15944596496403) (lf 12322848423588720623630) (lf 139104396091597) (lf 126454038577176)) (node (lf 1261710) (lf 52232775720983) (lf 2072701) (lf 16644423800)) (node (lf 15906218155) (lf 68725718605909) (lf 3350935) (lf 126458467762266))) (node (node (lf 11476787339) (lf 127008023060679) (lf 127558852591782) (lf 3506553)) (node (lf 10268893331) (lf 123709085556881) (lf 132506990739664) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 53332287348821) (lf 8658067577) (lf 12482797626)) (node (lf 63225610002451) (lf 139103322218709) (lf 3408207) (lf 15705350250))) (node (node (lf 9731956875) (lf 14564335817) (lf 136904835915945) (lf 3506559)) (node (lf 10330573015638421454868) (lf 102157552558725185994768402) (lf 66528306159701) (lf 14362632278)) (node (lf 100617059360903) (lf 123709622509781) (lf 3383707) (lf 15033172035)) (node (lf 100617260679318) (lf 6376087631) (lf 3440987) (lf 136355146301546))))) (node (node (node (node (node (lf 286727) (lf 136355683172466) (lf 286727) (lf 286727)) (lf 2039977) (lf 53332555735073) (lf 3375457)) (node (lf 11745222791) (lf 15638012041) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 972861642219094152) (lf 133605361377491) (lf 68727597867061) (lf 1876003)) (node (lf 8486285992611741450374) (lf 123709622509721) (lf 3490073) (lf 16241279043))) (node (node (lf 9597689991) (lf 16980074653) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 5570453523) (lf 100344827939109294114947084) (lf 62129722712141) (lf 138548129792016)) (node (lf 8043618171440365453450) (lf 16443416787) (lf 2072819) (lf 1425475)) (node (lf 96218878664843) (lf 12765570287405265141786) (lf 3309875) (lf 14362124374))) (node (node (lf 1138699) (lf 1876173) (lf 1612345848116297798) (lf 3424627)) (node (lf 116558434312338) (lf 62127843434573) (lf 1974385) (lf 138548666662936)) (node (lf 53328528777233) (lf 12617996333166656798742) (lf 1711438235534458972) (lf 117659958689846)) (node (lf 11745444006) (lf 68725987057749) (lf 3260741) (lf 138553095848026))) (node (node (lf 24740957921293) (lf 1646665) (lf 62129454243881) (lf 3391869)) (node (lf 118207768879239) (lf 132506252353681) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 1876141) (lf 53332287348761) (lf 8657969249) (lf 12483076154)) (node (lf 1089973376418857106) (lf 139103053717661) (lf 3162451) (lf 16643981413)))) (node (node (node (lf 1335431) (lf 32439015923739) (lf 106390194929471084095471648) (lf 3490145)) (node (lf 114908697059465) (lf 58829979623499) (lf 59930564976683) (lf 9664225296)) (node (lf 50031738724379) (lf 1089988771796639890) (lf 136905641320661) (lf 15704342563)) (node (lf 7046766631) (lf 136904298930389) (lf 3178789) (lf 14630469710))) (node (node (lf 11208351879) (lf 16979959965) (lf 1089999767986790562) (lf 3506539)) (node (lf 14161191059) (lf 15906513101) (lf 68727060930637) (lf 100065759117336)) (node (lf 10537361549) (lf 14564368533) (lf 1990891) (lf 15033811040)) (node (lf 129204361715851) (lf 14698569883) (lf 3506487) (lf 131955757547606))) (node (node (lf 5033287691) (lf 47834058006599) (lf 128108608643239) (lf 3277173)) (node (lf 47830433718291) (lf 53331750412305) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 352291) (lf 119311441649815) (lf 2072797) (lf 15369420854)) (node (lf 62125695672337) (lf 68725718491165) (lf 3211591) (lf 128657893703776))) (node (node (lf 95118293082253) (lf 5973352521) (lf 66528037642281) (lf 3506557)) (node (lf 12282159239) (lf 50033618231379) (lf 134706483716307) (lf 12214255651)) (node (lf 56628540137479) (lf 53332287332377) (lf 3326211) (lf 131953878499386)) (node (lf 30239992635415) (lf 9298167940976811344028) (lf 3408215) (lf 128658296356966)))) (node (node (node (lf 89070240874630) (lf 11584834533905444192282) (lf 15101296856) (lf 3309923)) (node (lf 114358941237384) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 10537361547) (lf 6241820755) (lf 2039929) (lf 16241279011)) (node (lf 1384585) (lf 136904298930329) (lf 3162407) (lf 15435874382))) (node (node (lf 13356032135) (lf 614467) (lf 893029) (lf 3408241)) (node (lf 12013756563) (lf 44535523139655) (lf 139104396091627) (lf 119856968712216)) (node (lf 10335993998) (lf 1761367) (lf 1925307) (lf 15704899690)) (node (lf 3288703019) (lf 53332555817037) (lf 3473723) (lf 123159932829786))) (node (node (lf 10403029131) (lf 47834057990151) (lf 127558852821158) (lf 3424633)) (node (lf 47832446984211) (lf 62128917192721) (lf 16175169768) (lf 119857237147676)) (node (lf 1400995) (lf 118761685827734) (lf 1056831) (lf 133053121708086)) (node (lf 63225878454323) (lf 123709890977949) (lf 3375437) (lf 138553498501216))) (node (node (lf 1171471) (lf 14564270279) (lf 132506789404873) (lf 3408255)) (node (lf 7896026202252887867526) (lf 50033618214931) (lf 1099011914909499570) (lf 639011)) (node (lf 96218610196615) (lf 66526963769369) (lf 3482023) (lf 639043)) (node (lf 11437260579116744491030) (lf 6510338135) (lf 3178841) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 1532077) (lf 1859683) (lf 3457383)) (node (lf 3422740499) (lf 6241755211) (lf 15772442795) (lf 128652524994576)) (node (lf 14698111123) (lf 7852499029) (lf 1693423836756508760) (lf 16912449571)) (node (lf 58827831861259) (lf 51133398278171) (lf 3244331) (lf 16643981390))) (node (node (lf 40133852274697) (lf 1679561) (lf 1941733) (lf 3506545)) (node (lf 29139004497941) (lf 12322848423588720590862) (lf 139104396091565) (lf 128653061865496)) (node (lf 1228942) (lf 48934106488855) (lf 68727329366109) (lf 16912859260)) (node (lf 1417357) (lf 51133398294557) (lf 3547567) (lf 128657491050586))) (node (node (lf 13624270987) (lf 118210990497927) (lf 127008761233574) (lf 3539321)) (node (lf 118207768879251) (lf 132505178579089) (lf 1990771) (lf 126454307012636)) (node (lf 1384611) (lf 66526426882133) (lf 8658067569) (lf 12482887738)) (node (lf 92487031301390908245950482) (lf 123709890928797) (lf 3440975) (lf 16107044965))) (node (node (lf 96216999387275) (lf 15638077641) (lf 136905372803273) (lf 3539327)) (node (lf 10330573015638421454856) (lf 102158438002440724053245970) (lf 66528306159669) (lf 14630469667)) (node (lf 127005875364007) (lf 136903762043093) (lf 3178773) (lf 1876035)) (node (lf 1499305) (lf 6376054863) (lf 3473755) (lf 138554169589866))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554706460786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2039961) (lf 53332287299617) (lf 3408225)) (node (lf 783705509597364358) (lf 1663051) (lf 9150666052578913616040) (lf 11678122000)) (node (lf 1269787) (lf 120410953375891) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 8486322021408760414342) (lf 136903762043081) (lf 3522841) (lf 16643981379))) (node (node (lf 10134560903) (lf 1417373) (lf 133606435250403) (lf 3359083)) (node (lf 10134659219) (lf 14027432139) (lf 62129722712109) (lf 85772107743256)) (node (lf 1286173) (lf 14295916693) (lf 2072811) (lf 1425486)) (node (lf 129204361732267) (lf 14832853203) (lf 3506485) (lf 15369683030))) (node (node (lf 1006739467) (lf 1876181) (lf 1612345848116297766) (lf 3506547)) (node (lf 116558702747794) (lf 44535523155985) (lf 62129722695761) (lf 10940022812)) (node (lf 53328528744465) (lf 12617996332616565440534) (lf 16980549853) (lf 119858981978166)) (node (lf 11745443982) (lf 68725987057741) (lf 3293509) (lf 15033213024))) (node (node (lf 42334217707533) (lf 5436416071) (lf 66527500755017) (lf 3416479)) (node (lf 12282159251) (lf 1008921229187940496) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 125355869667490) (lf 66526426882121) (lf 3162371) (lf 15369453626)) (node (lf 7852171315) (lf 139103053652125) (lf 3195219) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 1414164371814629418) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 79724123619464) (lf 58829979639883) (lf 1630362445917470794) (lf 9664315408)) (node (lf 50031738707987) (lf 1089990970819895442) (lf 139104933028053) (lf 15704809578)) (node (lf 7046832169) (lf 123709622493337) (lf 3260709) (lf 15033172046))) (node (node (lf 13355835527) (lf 138550948757660) (lf 1876069) (lf 3244397)) (node (lf 10403111059) (lf 14027432077) (lf 68727060930605) (lf 102264782405656)) (node (lf 14832345243) (lf 16443482325) (lf 1990875) (lf 1425509)) (node (lf 6862972516324592599178) (lf 990912328639266970) (lf 3522871) (lf 133055269191766))) (node (node (lf 2885902347) (lf 56630151028807) (lf 128108608413863) (lf 3252619)) (node (lf 30238247673863) (lf 62127843434513) (lf 13577380161132188794928) (lf 10469531676)) (node (lf 417827) (lf 118761685926086) (lf 16980549853) (lf 126456051843126)) (node (lf 62125695639569) (lf 123709890978005) (lf 3293511) (lf 131956428636256))) (node (node (lf 112711552868493) (lf 7047094345) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 14429642887) (lf 63227757764691) (lf 16309313715) (lf 12215148598)) (node (lf 10846928731713944436742) (lf 66526426865689) (lf 3350935) (lf 133053390143546)) (node (lf 1396149973036711974) (lf 9298167940976811278492) (lf 3424599) (lf 131956831289446)))) (node (node (node (lf 1105927) (lf 12550758555) (lf 15101296848) (lf 3342691)) (node (lf 114358941221000) (lf 119860459298954) (lf 15906726115) (lf 9664503824)) (node (lf 12550643867) (lf 7852433491) (lf 13872528070710125199448) (lf 16241680498)) (node (lf 1908905) (lf 9150562459341049888920) (lf 3211559) (lf 15704342606))) (node (node (lf 7305658333200028598407) (lf 680003) (lf 958565) (lf 3441009)) (node (lf 14161240211) (lf 44535523106831) (lf 132507057873101) (lf 123155503644696)) (node (lf 10335993998) (lf 52232775721043) (lf 1794235) (lf 16107552880)) (node (lf 7315234859) (lf 68725987057755) (lf 3506491) (lf 14630559834))) (node (node (lf 11476770955) (lf 56630151012359) (lf 1044962122311188646) (lf 3449251)) (node (lf 47832446984199) (lf 101553901350691461164236816) (lf 16175169744) (lf 123155772080156)) (node (lf 1466531) (lf 118211594469526) (lf 778303) (lf 136351656640566)) (node (lf 32439284424723) (lf 139103053766869) (lf 3457357) (lf 15436914790))) (node (node (lf 43431850270731) (lf 15638012103) (lf 132506789404841) (lf 3441023)) (node (lf 1253401) (lf 63227757748243) (lf 2007157) (lf 1335374)) (node (lf 127005338443943) (lf 66526426767385) (lf 3514795) (lf 14362001475)) (node (lf 12282388631) (lf 6510338127) (lf 3359067) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 1532061) (lf 63229100089443) (lf 3506535)) (node (lf 5570224147) (lf 6241787981) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 12550627467) (lf 7852433429) (lf 16712114393) (lf 16912769148)) (node (lf 10994520700901422022666) (lf 12765570287955625001034) (lf 3309867) (lf 16912449614))) (node (node (lf 110512261177481) (lf 1745097) (lf 2007269) (lf 3539313)) (node (lf 46731190542357) (lf 12322848423038629232654) (lf 132507057627309) (lf 131951596797976)) (node (lf 10335993998) (lf 52232641470487) (lf 14020102025498824900700) (lf 102266795671606)) (node (lf 1941677) (lf 68725718605901) (lf 3178821) (lf 131956025983066))) (node (node (lf 11476885643) (lf 127008023044231) (lf 1908841) (lf 3187075)) (node (lf 10268893319) (lf 132506252353737) (lf 64329148555347) (lf 128653330300956)) (node (lf 1417379) (lf 48934106603545) (lf 8658067553) (lf 117660227125306)) (node (lf 92487031319405306755432466) (lf 139103322218701) (lf 3457359) (lf 16108003440))) (node (node (lf 9731956871) (lf 14027399305) (lf 136905372803241) (lf 83572547584016)) (node (lf 119307280507029) (lf 102158438020455122562727954) (lf 68727329415253) (lf 14631067738)) (node (lf 127005338427527) (lf 119311441764505) (lf 3277079) (lf 15435874371)) (node (lf 1499289) (lf 1843297) (lf 3490139) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 136351657033880) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 1187857) (lf 50033081294923) (lf 1925227) (lf 100065222246416)) (node (lf 50029725442067) (lf 133605092909203) (lf 112434676543674628493180980) (lf 15435874339)) (node (lf 1384489) (lf 119311441666201) (lf 3522845) (lf 16912449603))) (node (node (lf 13355786375) (lf 2072749) (lf 1053968771944571042) (lf 3391851)) (node (lf 10403094675) (lf 14832738507) (lf 68726792478797) (lf 10939990040)) (node (lf 10478164982626875818004) (lf 14832836821) (lf 2072795) (lf 14362722390)) (node (lf 102816082649227) (lf 121510733439131) (lf 3359031) (lf 126458199326806))) (node (node (lf 1812062219) (lf 125358554317000) (lf 1612345848116068390) (lf 3539315)) (node (lf 1237015) (lf 53331750412361) (lf 62129722695729) (lf 11678220316)) (node (lf 1297089471455625232) (lf 119311441748167) (lf 16980484317) (lf 123157516910646)) (node (lf 11745411214) (lf 68725987057693) (lf 3342661) (lf 15369764960))) (node (node (lf 95117487743115) (lf 5973286983) (lf 66527500754985) (lf 3441021)) (node (lf 14429642899) (lf 1080978823225868432) (lf 1666395090623021106) (lf 1425443)) (node (lf 1368103) (lf 66526426882073) (lf 3187075) (lf 126456320278586)) (node (lf 1387172460461703188) (lf 9298167940976811344076) (lf 3342675) (lf 16912449637)))) (node (node (node (lf 1335435) (lf 1414164371814629402) (lf 123709890961617) (lf 3539297)) (node (lf 936828446616682632) (lf 50033081278475) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 50031738707979) (lf 1744981) (lf 1135041812513980628) (lf 16107044899)) (node (lf 1384615) (lf 136904298930377) (lf 3309861) (lf 827470))) (node (node (lf 11208417415) (lf 4228341815) (lf 827491) (lf 3285391)) (node (lf 12013723795) (lf 15906611405) (lf 62129722466349) (lf 10201186328)) (node (lf 14832345229) (lf 14832803989) (lf 1990843) (lf 1876142)) (node (lf 8633913990596238000266) (lf 1810525) (lf 3359035) (lf 136353804124246))) (node (node (lf 5033385995) (lf 43435608825863) (lf 127008828350631) (lf 3375481)) (node (lf 47830433718279) (lf 62128917192781) (lf 13577380161131920359472) (lf 10469621788)) (node (lf 811043) (lf 972895731106496662) (lf 16980484317) (lf 128655075131446)) (node (lf 1466419) (lf 123709890977997) (lf 3342663) (lf 133055940280416))) (node (node (lf 918828891648401546) (lf 7047159881) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 14429905047) (lf 63228026200147) (lf 16309182643) (lf 12482723875)) (node (lf 10847144904496058220550) (lf 66526963769417) (lf 3416479) (lf 136351925076026)) (node (lf 1396149973036711958) (lf 9298154428528259072156) (lf 3490135) (lf 133056342933606)))) (node (node (node (lf 1543626759) (lf 1532075) (lf 15101264080) (lf 3359079)) (node (lf 1204243) (lf 1679437) (lf 130307900334251) (lf 15369109520)) (node (lf 14698127515) (lf 5704933397) (lf 1693423836756607080) (lf 16643981347)) (node (lf 1400875) (lf 9150593986187708924056) (lf 3309863) (lf 16107044942))) (node (node (lf 13745036271623) (lf 811075) (lf 1876195) (lf 3457393)) (node (lf 14161436819) (lf 12322848423588720623686) (lf 132507057873069) (lf 15369175064)) (node (lf 1261718) (lf 48934106587207) (lf 1135040162709586106) (lf 16241770610)) (node (lf 1417387) (lf 53332555816989) (lf 3522875) (lf 15369715802))) (node (node (lf 10403045515) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 3473785)) (node (lf 10256632912558071889926) (lf 132506252353741) (lf 16175136976) (lf 10469810204)) (node (lf 1859747) (lf 1777753) (lf 210015311609918) (lf 138550679928886)) (node (lf 63225878470707) (lf 139103053766861) (lf 3359055) (lf 15704342629))) (node (node (lf 43431850270727) (lf 13490512009) (lf 136904835915977) (lf 3473791)) (node (lf 48930482233367) (lf 63228026183699) (lf 68727597867123) (lf 14362001443)) (node (lf 127005875314855) (lf 103972048137830297449857048) (lf 3547567) (lf 14630469699)) (node (lf 12282290327) (lf 6376087639) (lf 3391835) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 2072763) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 3422773267) (lf 7315529805) (lf 1941613) (lf 133050571571216)) (node (lf 14698111115) (lf 14564368595) (lf 16712016089) (lf 12215238710)) (node (lf 10994736873683535806474) (lf 12765570287955625000986) (lf 3326251) (lf 119861129461846))) (node (node (lf 900812294115631238) (lf 1876169) (lf 1892455) (lf 3359091)) (node (lf 10182981059645553156114) (lf 1712209) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 18143888220177) (lf 12617996333166656897094) (lf 1711438235534524524) (lf 12214362166)) (node (lf 96218744414351) (lf 51133398229021) (lf 3195205) (lf 133055537627226))) (node (node (lf 15944059559947) (lf 117661167575174) (lf 66528037642343) (lf 3219847)) (node (lf 12282175639) (lf 123709085524113) (lf 64329148424243) (lf 131951865233436)) (node (lf 1417385) (lf 53332287348809) (lf 8658034801) (lf 119859250413626)) (node (lf 133602945163411) (lf 123709890863261) (lf 3490127) (lf 16241279077))) (node (node (lf 11745239183) (lf 15638143177) (lf 132506789159081) (lf 85771570872336)) (node (lf 10268893321) (lf 133605092925651) (lf 68727329415221) (lf 15033172003)) (node (lf 127005875298439) (lf 123709622509769) (lf 3375385) (lf 15704342595)) (node (lf 2039991) (lf 53332555800657) (lf 3539291) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202616483f5056d 0xd32405c279048d 0x19c430b480d8492 0x1f2422f87d08c2f) (w 0x1f341b986bc901f 0x195432948118ffe 0x194c32a86349027 0x205621284508c6b)) (q (w 0x205e32986550c0d 0x117c28a4819881a 0x15e433785569037 0x207e338864e903b) (w 0x19ba410c6710c05 0x155c30188238ce2 0x193a413c40d104b 0x19c42d748298c2e))) (q (q (w 0x1fb416986988b5f 0x1714300858e9057 0x186a416c23902b2 0x20be224861b8ae6) (w 0x155c411c8230c9d 0x169a419c81b1063 0x644242481f903e 0x20de152880a906b)) (q (w 0x19bc41cc6710c61 0x20f62ba86589077 0x20fe3de83b70dbd 0x19ea420c6790aad) (w 0x4e2421c5570aee 0x211e09d8845815a 0x4f22d0c65d0b41 0x1134241484981de)))) (q (q (q (w 0x140c29f484b84ea 0x9e41a9484d8ab2 0x18d4265484f84e2 0x1564250845f0a36) (w 0x214e23884d290a3 0x181242ac391082d 0x4ea42bc6630cca 0x38409b485981c2)) (q (w 0x1d0a42ec72710b7 0x217e09b80df01c2 0x4a430c6f90025 0x1c7c37688638102) (w 0x1c74431873a90cb 0x219e2bc866090c7 0x1772434c60d0c15 0x8143f2486b8c72))) (q (q (w 0x21be16e841690db 0x17d22efc60d0bbd 0x21c630185f58ce2 0x16c2439c5750b69) (w 0x21cc2fe45b18cca 0x1bf637e801290e7 0x4a43ac5f50cc1 0x1c0400948778e3a)) (q (w 0x21ee378801290f3 0x155a43ec1110226 0x210c2d646758cea 0xf741ec82469087) (w 0x2206100816490ff 0xd32441c17b0385 0xfec3cf48858606 0xfcc3c4488787f2))))) (q (q (q (q (w 0xfec3d048898f1a 0x4a444c88907ea 0x222e12387058e0a 0x223608d811f0025) (w 0x14622d3c6710b4d 0x15d42d5483d907a 0x17b632a85ec8aeb 0x193c2f4c6710bd1)) (q (w 0x22463768012911f 0x176a41ec83d0bdd 0x68c0e248938bda 0x225e1eb8246912b) (w 0x1d1c3a183610ea9 0x226e2f486029133 0x220244ec6650cc5 0x1cf43a586ed0436))) (q (q (w 0x1e9437c81648ddb 0x22062de82388df3 0x1c763f4871d02c9 0x59244fc2010a52) (w 0x1d943b888a1844e 0x1642378c2010de2 0x4e22b6c1590ada 0x36409b45918102)) (q (w 0x7e2452c1191147 0x1bf2453c15102aa 0x22a6090811d0232 0x83c455c5b10b51) (w 0x175a0f9c1f3115b 0x46c09b486790ce 0x22c633885d6915f 0x22d615d88b38c06)))) (q (q (q (w 0x17ac45bc6650bed 0x22e6178839e8bd7 0x22ee2ae85590fa1 0x22f62af85630fa1) (w 0x1c043e388a10fa5 0x1b0c2ad86bc8e03 0x22fe17887b89143 0x117c22348c18fde)) (q (w 0x231637480129187 0x4a453c8a70025 0x10743e546f58dea 0x60e0a88182918f) (w 0x1354269827b0905 0x19e630686789193 0x22f43e685610ffd 0x232e13f84d6917b))) (q (q (w 0x15cc31b48cd84f2 0x1c9c1b087388ae7 0x1f4c1e087b28c6f 0xaac26048cf8daa) (w 0x19c431248d18876 0x132431a851a8c4b 0x23560af820691a7 0x232321c6550c85)) (q (w 0x12fa02ac05500b2 0x235e26b84d30552 0x12fa338c6710c7d 0x65426b84d30556) (w 0xfc43c548d982c2 0x39c09b48db87ea 0x237e33285a891bb 0x146a470c111026d)))))) (q (q (q (q (q (w 0x15c433348e38c9e 0x4a2b8c6530a82 0x1eaa329c0ed01ce 0x12fa472c2bf09aa) (w 0x117c46948e78876 0x1942469c5510942 0x39c45748e9913a 0x23b6063813a91d7)) (q (w 0x23be3c683f90f65 0x162c478c65d0ac9 0x1462479c159000a 0xdcc28c44f989f2) (w 0x23de332864091eb 0x7ba47cc6710c9d 0x193c2d485190672 0x18fc32085790ade))) (q (q (w 0x146219cc5550aa2 0xcf419a81ef103e 0x15542a8833909ca 0xce60148136866b) (w 0x1e6c19ec4f70f39 0x159c2b280048adf 0x159e08b81388acb 0x13922bcc89d0c65)) (q (w 0x207c28d463f89ee 0x54c0e4464183e2 0x236c47748fb82a2 0x15540eb821291b7) (w 0x15de2bb85b691df 0x4ea2dbc4f70a81 0x31c09b48fd81da 0x2406063813c91ff)))) (q (q (q (w 0x10a2481c0310275 0x1982214c157086e 0x13dc19a45af8b5e 0x117c28d433583ae) (w 0x241e27a84e2920b 0x7122ebc8390bad 0x22ac0f648398352 0x242e0eb84e69213)) (q (w 0x83244bc3d5112d 0x18e431448ab9156 0x7122d9c5b30c53 0x23ec374490d836e) (w 0x75c10748fb8026 0x24460e28736921f 0x189a489c1c50e3d 0xfd437a46278cca))) (q (q (w 0x16cc247491590f2 0x127c26845b38422 0x178e32e85e2922f 0x117428d49198b7a) (w 0x247614080949237 0x150a48fc16703e1 0x9cc13049218942 0x24961aa83511247)) (q (w 0x1862493c4a10999 0xf3c12346198caa 0x24a61bc84128cab 0x24ae017803306a9) (w 0x213c1a88327048d 0x1740e2492d8552 0x24c61e68412925f 0x104a499c11b0279))))) (q (q (q (q (w 0xdfc12349358642 0x2d4091493786f2 0xe3c123493986a2 0x23e647c85189277) (w 0x10522fbc8df0bed 0xc8412348df854a 0x143e2878520927b 0x146249fc3cd0ca9)) (q (w 0x15542d9494186ce 0x250e08f81388b67 0x120629081950901 0x12424a2c1ab0391) (w 0x6f446849478c52 0x60e0c7818291a3 0x1a9c009494983f2 0x1e441fc87b68d4f))) (q (q (w 0x253633085429297 0x2424a7c3f90e51 0x23c42de495180f2 0xdc2dec239000a) (w 0x3ec05e80b90076 0x1c92478c13f01f2 0x754479494f929e 0xfe43e0495383a2)) (q (w 0x8741f749558f36 0x24d41a84957843e 0x56e0ad8012926b 0x256637e83f90de9) (w 0x91a4adc3f90e49 0x1e409c495d85ba 0x1d141fc874092bf 0x1abc1fc86b292c3)))) (q (q (q (w 0x105c154841292c7 0x8ec120839512cb 0x1e2c1fb878892cf 0xfec3c84969910e) (w 0xfec393496b8f4a 0xfec430496d8e4a 0x9e4209496f8dea 0x25ce1e88971882a)) (q (w 0x25d63ca83fb0f51 0x25de3d583fb0f2d 0x1b424bcc27b082d 0x1ca24bdc79f0216) (w 0x109a4bec72707ee 0xf41234427886e 0x9cc12f403d82c2 0xfac12083ec92ff))) (q (q (w 0xfb6306863a87d7 0x10a231dc1950a41 0xb6420a4981889e 0x155c41185189307) (w 0x10224c2c4f71047 0x22dc3394987904a 0x262e2ab839d1313 0x26361f8855d076a)) (q (w 0x7ba4c7c03901f5 0xbc40eb839f0bee 0xa3c2de45f7845e 0x9c422c4991850e) (w 0xe041a8499384f6 0x12fe15784be932b 0x265e249820b09cd 0x12324ccc2f10e85))))))) (q (q (q (q (q (q (w 0x9dc020499b8942 0x135a13bc193004e 0xbac2de499d88e2 0xe34123499f85e6) (w 0x117426b49a18722 0x24ee1c5893a9347 0x12724aec2d712b9 0x9e441b82470556)) (q (w 0xdcc40c851a934b 0x8c020481988be 0xe824d3c0950122 0x21c420449a9876a) (w 0x183432249ab873e 0x17424d6c5fd09c2 0x14149856b0b72 0xfb61f6860a8527))) (q (q (w 0x174623082d10991 0x17ba421c84303dd 0x26be0f785758aea 0x18e433bc6770aad) (w 0x1cd22eec2bd0bba 0xb2426449b189ae 0x26d6163840c9367 0x19e62ab86790bdd)) (q (w 0x19cc2ab49b78686 0x26ee1e389869373 0xedc39d82230d8d 0xed44c34223876a) (w 0x198c3328672937b 0x14f44dfc5570ce7 0x171e2e382389383 0x10424e1c0ff0119)))) (q (q (q (w 0x208420349c5857e 0x18342f7466f8cde 0x155c33985428bdf 0x208615f84168ce7) (w 0xca44e3c32d0825 0x272e15f82b69393 0x15dc33d49cd882e 0x206c31a84c8939f)) (q (w 0x18d6398873508be 0x210a2d6c5bb0b59 0x21fc20949d181a2 0x2236374888c93a7) (w 0x27561a6803106a1 0xfb626483ed080d 0x4da4ebc2c90e49 0x198c2a149d981ba))) (q (q (w 0x19ac2a146638cca 0x104a305c60b0c1a 0x9841a6466586ae 0xd5c1a649db93aa) (w 0x277e1c0841093bb 0x155a438c8710815 0x117c221483b9076 0x181c2f6834093c3)) (q (w 0x11e40c7845293c7 0x17062e0823893cb 0x15e626485790a79 0x1144229803304bd) (w 0x114441a845a93cf 0x27a62388520906b 0x1cea329c6e90ca5 0x27ae2ad86e98a46))))) (q (q (q (q (w 0x101a4f6c2bf0829 0x8e244dc3431136 0x62c23745c58b8a 0x276a0c5c4430892) (w 0x19bc2ab446f8702 0x246648c82388cdf 0x17f245ac8b50819 0x273c2ab45fd8c1a)) (q (w 0x27be1178720939f 0x83a4f8c37913b5 0x209420549cf939e 0x155c4c4839e93e7) (w 0x105419384169313 0x27de22e84d293eb 0x20224fcc251056d 0x15c09d49fb84a2))) (q (q (w 0x1c7a4ffc13713fb 0x55c2134a0183fe 0x78e0aa81e2884f 0x10aa0c0c1510301) (w 0x54c0d6442b82ae 0x6be0a981ae835b 0x212a0c2c1510309 0x5540f0484b8872)) (q (w 0x144621e851083c3 0x1302242c4390909 0x10e424144c18876 0x67e0a5819e8907) (w 0x141a40dc55f1035 0x8c412b4507886a 0x11b6218846c84af 0x1412284c4350a11)))) (q (q (q (w 0x5340ee4505886a 0x76e0a681da83bb 0x12c20b6c14902d9 0x8d417e44b18866) (w 0xbe611a82f885fb 0x67217dc23505f5 0x5240b7419d8296 0x10860a7842082df)) (q (w 0x108a20fc14f083d 0x7f43764423829e 0x23d62b088f48ddb 0x26a2501c0811289) (w 0xf6c20949a987e2 0xa4e1198292940b 0x26420f9c22f03e5 0xfc44de49918466))) (q (q (w 0x267e11a899e937b 0xfb244dc3f31135 0xfc44d543ed8ac6 0x20662b088189357) (w 0x122b4c5690009 0x162c0ac40058ad6 0x162e2c681588ad7 0x79a0acc58f02b1)) (q (w 0x16fc11c41e78b4a 0x8e62e182388b1b 0xa8a2c7c5d50545 0x19ec2ab42a38ba6) (w 0x163e31c858e8aaf 0x16122c1c60d0b05 0x16ec2c345858b76 0x169632e86108b0f)))))) (q (q (q (q (q (w 0x164a2ddc65d0b91 0x19742cc45938cba 0x16fe32f85e48b33 0x18822c6c65f0b19) (w 0x19342e045c38c9a 0x162e317858a8b83 0x173211cc62f0471 0x18042b445c98c02)) (q (w 0x171630085c48ad3 0x122cfc5b90b3d 0x54400940058b72 0x55e0ab801282a3) (w 0x4a0a9c1530025 0x574009415582aa 0x16e6384801282bb 0x4a2e6c7150025))) (q (q (w 0x1b1400945d38e22 0x179638c80128bab 0x4a300c70d0025 0x2c0b240138d06) (w 0x3e00781648017 0x1082008c01102c9 0x8dc20f4165846e 0x108611b8422883f)) (q (w 0x107a0b2c42f02c9 0x10bc210441f885e 0x108e21b842a8843 0x26f2215c1911095) (w 0xfdc2fb460d8aba 0xc8418f84128bef 0xd941ad85c48c23 0x18be30984208c43)))) (q (q (q (w 0x1ba231cc28d13f1 0x1ccc22f84c90942 0x22dc2ec464d8a56 0xa3431c83a10cbb) (w 0x14ac39982bf0e4a 0xf6c363810b082e 0x1c9232fc3af064e 0x6c4416467b8c72)) (q (w 0x2c281846508ce 0xef40fd85190a36 0x41402b83a102aa 0xd0c063813b026e) (w 0x176c45b85ed1026 0xa3412886390bb2 0xd5c15f81df0e4a 0x8bc20984150e3e))) (q (q (w 0x1b9c391872d0e5e 0x1c8439d852b0e66 0x1b164f6864c8d07 0x135a33dc2bf0cf5) (w 0x1354473815f0906 0x1b1439a867b0e13 0x1a0c33b886b0ae6 0x91c18787390cbe)) (q (w 0x14ac39987290e5e 0x1cc4393897d0e42 0x1a0e1178a008cbf 0x1b1c362c10b041d) (w 0x16c433d841107b6 0x1a0c33b89b910d6 0x1c9c4be865f0716 0x1ca439782470e62))))) (q (q (q (q (w 0x1c840e7852b0e66 0x1c36077871e8cbf 0x7d40f04711845e 0x91c4f8865e8e2b) (w 0x14bc29184f30e5e 0x7ba32fc52b084e 0x1b1c068810b115a 0xcc41a883db0e4e)) (q (w 0x78435480a9015e 0xe2c0ff82050e3e 0x197c2a985590e72 0x14bc0e7873b0e42) (w 0x91c21384f30a46 0x272429587290e5e 0x91c308872f048e 0x982054c52d0e5e))) (q (q (w 0x1c4409d8355005a 0x8bc38f81fd072a 0x90429789650e42 0x2d409b43318152) (w 0xac0fc46118162 0x4dc02b871f118a 0x13bc390813b045e 0x184418483490a5e)) (q (w 0x2a44b282410662 0x3c00581548663 0x197e34187208c23 0x1cd2198c3310a5e) (w 0x193615f82d70c9a 0x1b1436383df082a 0x19dc4dc85730b62 0x14bc39081cf12b6)))) (q (q (q (w 0x1ca4054842709e6 0x1a0e39883310a56 0x1b1a38cc3af0829 0xebc1ef839f0216) (w 0x17f432684151097 0x1ce433b88410ae6 0x14bc390895b05d2 0x2a439887390d06)) (q (w 0x1052326c3310e52 0x1b1436383df0cf6 0x19dc4dc886b0b62 0x25941c0872712fa) (w 0x13cc29781cf0e42 0x1ca405484270e62 0x1934198852b0e66 0x22b645b89b88d07))) (q (q (w 0x2a24c5c28d1315 0x252438f49bd92ca 0x21042f7834101a2 0x1aa400480b1016e) (w 0xe4c393897d0612 0xba44de83570702 0x2a4120864d0d06 0xabc26a40b78662)) (q (w 0xb5c20a82d70613 0x148c39d855b0e6a 0x135205bc0a9016e 0x119c41643318972) (w 0x148c288446588ca 0x2a605b80a90482 0x26f2233c3af0a81 0x2a605b80a90a3a)))))))) (q (q (q (q (q (q (q (w 0x168a05bc83b0999 0x14b4054451d8ad2 0x146444783408153 0xb5c4f587348b47) (w 0x1a0e08281388c9b 0x18a433b488f80e6 0x25f639987351336 0x37c1a083670d51)) (q (w 0x1d409d899f018e 0x1a14129824b00e6 0xafc17182b70572 0x26e411784170e3e) (w 0x1c84373872d0e4e 0x9244e649bd8e72 0x1cd44f489bd069a 0x19842a184a1094e))) (q (q (w 0x22dc2fa886b0bda 0x42c1d085fb0bf2 0xf6c190832d0d8e 0xa3439083af064e) (w 0x150c43a83a0937b 0x11624e4c3c10216 0x1cc22e813b03ee 0xadc15c84c90492)) (q (w 0x18ac31385df0c66 0x25fc01689028c57 0x18ac4cd841b106a 0x1c84397822f0e3e) (w 0x18ae39a84a10e4a 0xadc4e6c2491069 0x21044be85df0836 0x24ec31589f18e5e)))) (q (q (q (w 0x1b1c4f68a0506f2 0x1c8439a84a11392 0x1ca439289bd051a 0x14bc291873b0a5a) (w 0x1ccc054872f048e 0x142c4f4462b8a56 0x94c12585bc8a17 0xae405c804513f3)) (q (w 0x21ac0938129056e 0xe842ff85fb0b0e 0x1161e0810b027e 0x15c088817f02a1) (w 0x281609d813703f2 0x44c09c80510261 0x3ac0728156940f 0x2a276c4ed140a))) (q (q (w 0x77c0aa8475044a 0x281c27684f313ce 0x27242538044940b 0xb8c3428a050d8e) (w 0x8bc20a871f057e 0x1b9c391872d0e5e 0x1c84291873b0152 0x1ca4392828d0a5e)) (q (w 0x1c9c29587330a5a 0xe8c1de899e808b 0x1d409c81050742 0x1a14129824b00e6) (w 0xafc17182b70572 0x2816373872d082a 0x26e442088b70bbe 0xca439386a9008a))))) (q (q (q (q (w 0xde4195831f071a 0xa344de862b0826 0x2a429587330e4a 0x1cec3978247061e) (w 0x14b4394852f0a46 0x116296872912b6 0x20d2315c83b0991 0x30a41dc2490836)) (q (w 0x256e09b8131014a 0x1c924dec3df1305 0x2c4624a09851a 0x1162505c00f0022) (w 0x2836124845d02ce 0x2402507c24b133d 0x267c1d18341020a 0x1cc00d80750496))) (q (q (w 0x177c2f782b9056e 0x26e4420828d116e 0xafc16c86850e4a 0x1ccc14b86e70e5a) (w 0x3bc1a9490186ae 0x284e00481229423 0x1cca50ac0730275 0x259a50bc52b1412)) (q (w 0x135a50cc0ef01be 0x17e439a88131236 0x1b1c4e483a10942 0xebc1ef82a9142e) (w 0x148c39d852b0e66 0x4144b283570e72 0x8bc38f8a19026e 0x246e29780450e42)))) (q (q (q (w 0xb409184ed1069 0x260c16b80850012 0x4dc02b891b082a 0x8bc38f8a190276) (w 0xe6402280a90e5e 0x19ca276c52f0e42 0x1ccc39a86738942 0x285c45683a09237)) (q (w 0x1b1c08583af09da 0x114297872107be 0x1c9414689f0942f 0x11405482bf05ae) (w 0x148c39d852b0e66 0x13b650b841509da 0x25941c089010e4d 0x11429784ed0cbe))) (q (q (w 0x267448d40458a56 0x11439d8415075e 0x148c29784ed0cbe 0x1ca2022c0a90a56) (w 0x11602284ed8a5a 0xd5205bc4a1016d 0x14b44a7490184ba 0xe2c2854045808a)) (q (w 0x156439a873913e3 0x1cbc12386e90ab6 0x1ce250bc0a9008a 0x1cec39a8559133a) (w 0x2a4397887f13d6 0x10540228a170c9a 0x1160228a170c9a 0x1502054c0e702a5)))))) (q (q (q (q (q (w 0xbdc4c8464d913a 0x19ec32e839c93d7 0x1c9414683f905e2 0x286e12482b68cf7) (w 0xe7a50ec9f5048d 0x17ac1a04a1f90ea 0x219c15b45eb873e 0x219e250828d0a7a)) (q (w 0x4dc12480c70689 0x1384082841b106a 0x288639782f1073e 0x18722d1c0d10b45) (w 0x944221839d0bfa 0x80c505461d851a 0x127c26a4a238e5e 0x289e4098516944b))) (q (q (w 0x1cc422f85410cce 0x219a514c73509ee 0x1cbc3998423139a 0x1cd439b873909ee) (w 0x42c50f854090cf 0x17d43388a20939b 0x128429e86610bd2 0x273439085330e66)) (q (w 0x1cd439c84f705e2 0x1984388881c943f 0x219c29987210a82 0x287c39383510e4a) (w 0x13dc1d782bf1452 0x105c02287370e72 0x1b1c1908327129e 0x1cec1e6872907b6)))) (q (q (q (w 0x287e397824707b2 0x190c24f86670a79 0x107433d84e109aa 0x273439085330e66) (w 0x1cdc39c84f705e2 0x1c9a33dc731008a 0xc9c1d7867b13b6 0x1ca41ed86c70642)) (q (w 0x91c1ec873b079a 0x17e233dca1f0e5e 0xa3422e839d144e 0x1c9c178872513ce) (w 0x11439b83af09ee 0x1384244853c943f 0x17d4338889d073a 0x288627b864f0ca2))) (q (q (w 0x14cc3998423143d 0x1c9c17889cd0e42 0x1ca41ed86c7075e 0x1cdc39c84f7079a) (w 0x91c1ec873b008a 0x1c8233dc67b0e5e 0x75c38647118e22 0x19b42bb87110d8a)) (q (w 0x1c3627b87210a82 0xafc15b864d0bb1 0x1ccc20b828d075e 0x1c94124870d0a66) (w 0xebc33d834d06a2 0xf6c3638321064e 0x1ce427b83cd0e52 0xf6439d80450e6e))))) (q (q (q (q (w 0xf344a7872f048e 0x26e233dc72f048e 0x42c1cf88b70cbe 0x289e1788a1f8e42) (w 0x18c42fa8a090739 0x12841d782bf0992 0x289c2998733082e 0x1b1c39d83af0e6a)) (q (w 0x18743924a0985e2 0x287c2998733083a 0xbc450489e90e62 0x1b1c1ec83af0e4e) (w 0x1cdc1e6872907b6 0x19ec290845d008a 0x1cbc1238327065a 0x1b1426f839e8c3b))) (q (q (w 0x16c445b8a098a82 0x42c40e89b90cc2 0x289e390865f143f 0x208426485d7056d) (w 0x14cc39984a1051a 0x1cdc39a8725144e 0x148422e86c7008a 0x11ba2ebc34d0492)) (q (w 0xebc30e85d713d2 0xf6c1ec873b0642 0xcb433d83cd0e52 0x253c3978247064e) (w 0x175e3978247079a 0x104a30ec8350e61 0x279c398467b8bae 0x289e330853e9043)))) (q (q (q (w 0x18d627b84a10c69 0x542410c45d1041 0x15c428c4a2b8056 0x28be1258990945b) (w 0x13d42704a3184a6 0x28d62e286229467 0x4ea31ac6350e69 0x2b44624a3780fa)) (q (w 0x187251cc35113aa 0x1876397824904a2 0x25b251dc1950909 0x1c3251ec41306f2) (w 0x1494299873b0782 0x28fe1e089cc8e1b 0xcfc270841b0c39 0x146432785e90ce2))) (q (q (w 0x264230ec7250e72 0x2814129824b0196 0x17a42fa833f0682 0x187428c864f1162) (w 0x1c9418786e70e5a 0xe3435485d705e2 0x1cbc12383790e4e 0x1cdc27b867b06ae)) (q (w 0x23b230ec739008a 0xae41a088ed80e6 0x17ec2fc886b0bda 0x290611486c6940b) (w 0xa3450283a30216 0x149429487330e42 0xafc1ab861d0e76 0x1c9c17885d7082a))))))) (q (q (q (q (q (q (w 0x1cbc123867b06f2 0x187639280450e6e 0x281625684ab1059 0xd04521c10511fd) (w 0x291e2118834948b 0x1ce431a8a3b13cd 0xaec47683428c6b 0x4ec08f808491db)) (q (w 0x116c0bf81f7026e 0x23b412482510e62 0x146432788b10bd2 0x8bc38f863505c6) (w 0x13dc39082bf0e4e 0x1c9439c80450e6e 0x11439b84f71046 0x1ccc211873b0e72))) (q (q (w 0x1ca429885350a4e 0x1142eb84150c3a 0x91c33d837906ae 0x28f4123461d8e5e) (w 0x175e30e85d70e5e 0x19ea30ec4a10991 0x1cbc12385d70716 0x19ee17483508c6b)) (q (w 0x28261e0810b1411 0x17e251ec9650c69 0x26b41ce4a498c86 0x4dc07e8130935b) (w 0x145420e882081fb 0x108c1468a21135a 0x28fc39085330e66 0x13dc392872705e2)))) (q (q (q (w 0x204c28c48218e6e 0x26b627b84670cce 0x26b2510c58511e1 0x11439b8a3d06ae) (w 0x9241aa49ad8e72 0x273403982e90576 0x1c3445887210276 0x150443386610a66)) (q (w 0x1c941e088211452 0x1c3639c873709ee 0x1c8411781fd0e3d 0x208408a80fc9043) (w 0x219e016835481fb 0x1c4446289cd8276 0x44408a8113061a 0x1b1c07e896712b6))) (q (q (w 0xafc15682d70e1a 0x90402289ad082a 0x28f41ab87290c6a 0xb4186835481fb) (w 0x4ec02b80850012 0x1c7c4b38a19026e 0x1c8416c822f1042 0x1cec1ee8529082a)) (q (w 0x18d4120804501fa 0x1c3622e84d081fb 0x261439c47118a2a 0x26b61ab80450e6e) (w 0x20d4398845f11c5 0x20742ef82b70492 0xb5c14687351082 0x10543998423057e))))) (q (q (q (q (w 0x11439c872f0a4a 0x26b439d863507ba 0xd5c394872501fa 0x172c12b40fd947a) (w 0xba41a649ad8b1a 0xe74514c2491433 0x12340da84b09497 0x1cbc5054a4d8926)) (q (w 0xbee48c82fa9417 0x101a04cc0990009 0x21a419f839d0566 0x26e442085ed116e) (w 0x6c12b49198cea 0xb2415c880904af 0x19be164866e949f 0x18b452684dd1045))) (q (q (w 0xa344c582ef0b82 0x1aa2526c9b90c4e 0x1352528c35101c2 0x29562038a53857e) (w 0x246252bc4b309a9 0x142e74a5985e2 0x293c17b80470036 0xe741d088090572)) (q (w 0x3841a845cf8592 0x91a52ec2e914b7 0x4d21f1c3e307ca 0x262a1f2c10500e6) (w 0x8045054a5d94ba 0x11042644a5f844e 0x18c42468a4f1012 0x210440e86270bbe)))) (q (q (q (w 0x21a452a4a619372 0x265c1d14a639082 0xbbc17b85bc932f 0x124c251819b132e) (w 0x117c20e824d0992 0x92400d88350e62 0x1cd416488090572 0x1b9c391872d0e5e)) (q (w 0x95a532c28d0e72 0x163415c82b70b96 0x29a61b783ff14cf 0x217452a83730d51) (w 0x262c1d082f1020a 0x21a44dc88b7051a 0xedc5204a559082 0x2956394873714aa))) (q (q (w 0x2952522ca450745 0x19dc2b98a650a92 0x190c31388410bbe 0x19d44dc88b70846) (w 0x1c8429287330e72 0x1ca429187370a52 0xb1c1608a4c94ab 0x295439d4a4d880e)) (q (w 0x26e252ac7250e56 0x29ae27b8a658c9a 0x29aa536c4a10a79 0xff452a4a6f876a) (w 0x295639c8a6f0732 0x1cca538ca4b1011 0x29d639d8a738a4a 0x1aa45378a5f0e75)))))) (q (q (q (q (q (w 0x297e39c866f06e6 0x29be39c8a6f14e9 0x67400282f7132d 0x95420e84930092) (w 0x202415c8a69094a 0xd84537828d14c2 0x190c2fe85df0dce 0x171c4dc86270cea)) (q (w 0x17042cd858d0b96 0x98c391872d0766 0x1ce4164884114aa 0x56253aca5f0762) (w 0x111426784fb0312 0x129422f841d1036 0x18641648a61149e 0x19dc2b986751026))) (q (q (w 0xe8c0238098894b 0x6c25282f10682 0x29bc14688090572 0x17142e385cb14ea) (w 0x297c1d983b10b1a 0x17bc2fe8a5504c6 0x1cb416488410bbe 0x26639c86e70e46)) (q (w 0xd4c1a680b10619 0x1cea27dc259094b 0x22742db85cb8a4a 0x293e39987391372) (w 0x114252ac10510b9 0xe8252fc25908e6 0x1aa4527828d14aa 0x21042fe836106e6)))) (q (q (q (w 0x12cc5314a4f8e72 0x117448b4a558e76 0x295427b85150a7a 0x26e444e86751026) (w 0x21044348407057e 0x1ccc4c28a4c94ab 0x21044348a4f14aa 0x1cd439c87230e5a)) (q (w 0x50452040998132 0x1b1c114873a9483 0x26604c83b5076e 0x1cca526c25908a1) (w 0x1aa452e8a4f8a56 0x295639b835706e6 0x297613a827109a1 0x1ce404c8a550c6d))) (q (q (w 0x135413d84d294ab 0xae412b82b694c3 0x298e52a866e84af 0x1cea537c52b0e6d) (w 0xc54123853d0972 0x12e624f872f061e 0x2904354838714b5 0xc5425c853d0e76)) (q (w 0x28416382c105f6 0x227443483a1080e 0x21044c382e9116e 0x1ccc146898b1372) (w 0x1c8c396849f14de 0x26453744b98666 0xbec18a871094eb 0x28415f82c70582))))) (q (q (q (q (w 0x22dc43483a1080e 0x19d44dc88411026 0x29d4399828d1316 0x1c8c39683330972) (w 0x1cd452a80990e72 0x5c15e44b994c6 0x592388c2530686 0x298e15e849304a2)) (q (w 0x1c442b28047009a 0xb042e288810c26 0x21a41d08407058e 0x17b445b86270bbe) (w 0xa3433a89b91082 0xbcc1758a6f0e66 0x1cb425c87271232 0x295404c86e70e46))) (q (q (w 0x1cdc1da86e88973 0xada04cc4b90132 0x1214ec29d0536 0xaec15b804b002e) (w 0x12e2938728802f 0x179a25cc24908a1 0xd0c04e82fd002e 0x13b439b409d867e)) (q (w 0x1ba629687368bcf 0x179c29389850e75 0x179e04c87290e72 0x149c39d4a558c6e) (w 0x138405182f894df 0x3c448042f989c6 0x107c2448a269203 0x1714309833314d2)))) (q (q (q (w 0xda4391872d078a 0x14c4399448986de 0x177c17c8489083a 0x19d4420881d0c86) (w 0xf1427b88810bc6 0xccc39487230e5a 0x179c537836906de 0x2643948a550e72)) (q (w 0xa8414d848c8913 0x14b424487368537 0x18b2150c0990e52 0x29ac39b44898b86) (w 0xd5c1b98a508b87 0x18dc15085c30606 0x1ce42f380990e52 0x1cec04c804a8543))) (q (q (w 0x14c4394404b8542 0xa8627b8a6c8133 0x170e22d827508a5 0x110a2f3c9e30811) (w 0x9741a9462d8e1a 0x96e12d82468e1b 0x105a4f1c9a10825 0x257420a4a2786ae)) (q (w 0x29561d78a6494a3 0x1cac397824114a1 0x232c2084a658096 0x1cac53285d705ba) (w 0x128429f4a658096 0x13dc532873514d3 0x227439c873b0e6e 0x119c29887331372))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc27b89b9113a 0x25c2532c7390e76 0x13dc53280fd14aa 0x12c39587390e6e) (w 0x29962958a558e76 0x1cbc4ae88cb082d 0x1cac52a8045047a 0x299448d48cb8096)) (q (w 0x25c2465c8cb0e76 0x295402288cb075e 0xcfa465c04b0e56 0x9444db491b84a2) (w 0x29561288342936f 0xb0e16184ab0991 0x18d2494c92914a1 0x299620882dd05ae))) (q (q (w 0x29d611e82710949 0x135a27dc23d09f5 0x29d420b447388e6 0x25c429380fc94ef) (w 0xd6c129899081fb 0x4dc0638341068a 0xe7c1ce8105020e 0x19d44dc85ed116e)) (q (w 0x1ce4373872d05e2 0xdfc53b4a7984c6 0x1b1c3948a790e4e 0xebc43f83e107a2) (w 0x1cac465872f01fa 0x2952025c7370096 0x148c02540fd818e 0x4244cf404b9196)))) (q (q (q (w 0x50410286a89197 0x29de076870c94ab 0x1aa403c81450d09 0x4dc42e81390ca6) (w 0x28d423646538e4e 0x9bc1e183c508db 0x1334205840d031a 0x21042b988690992)) (q (w 0x1cd416484a10cee 0x143c19183ac84df 0xadc1ab828513d2 0x21044358869081a) (w 0x267415f84710cee 0x11440198249111a 0x12c397847108a6 0x102a191c4230e56))) (q (q (w 0x9ba51ac3c70c16 0x1c8c396843f0646 0x1ccc395804b0a26 0x39c393426f8e76) (w 0xa403c8251118a 0x188c09b81390316 0x1c8c39683c30b8a 0x1a1416082c9058e)) (q (w 0xd8c35443238596 0x231407380d90e4e 0x4dc09c802900f2 0x144c19189870c47) (w 0x19d430c873b0096 0x150a191c2cb0d0a 0x45c36383c7144a 0xafc16487350646))))) (q (q (q (q (w 0x29e64dc889d0e76 0xeb453dc32512b5 0xa140288a0710ba 0xaec15c808504a2) (w 0x4e431180730052 0x1b1c53ec117026e 0x29e4205840d078e 0x19dc420886b10d2)) (q (w 0x1cdc1378731083a 0x264399872b0e52 0x31c4db426f8e76 0x194c4ce81370e62) (w 0x1cd452a86c7022e 0x12c15f84050592 0x29e603982ba936f 0x114408b82490272))) (q (q (w 0x29fe52a84710d8e 0x2234540c0730271 0x114412480330576 0x1284264845d08a6) (w 0x21ac2b98a7f0e6a 0x2a0e025867714ff 0x29f4329825111d9 0x29543634a7d822e)) (q (w 0x19dc2f6886b14fa 0x26dc54187310cea 0x1ca4025873b04de 0x26439984230e56) (w 0x78e0f181f884df 0x11241a982510e4d 0x3ac0fc81670066 0x26de0e781d70e3e)))) (q (q (q (w 0x9be394852704dd 0xafc164899d0e69 0x21a453f840a94fb 0x12c39986771082) (w 0x1cec1d7804b14fa 0x1c844db820e94fb 0x22360828121111a 0x102c4c3832306ae)) (q (w 0x26e42d886750c32 0x4da191c84110d2 0x1b1c08b865301fa 0x29e207ec40514aa) (w 0x2234329813904a2 0xc8c07e840706ae 0x18642d8886b10d2 0x26e433b88410bda))) (q (q (w 0x29f4398841d0cea 0x149c1d787330096 0x1cdc04c842304de 0x91a04cc7290e56) (w 0x293207ec38506f6 0x9cc4f3426f88ee 0xcb4287432388a2 0xe1623889e906f7)) (q (w 0x101619382a91015 0x202e11e847b0a1d 0x143a446c4b509a1 0x63423649b788ee) (w 0x13fc0e984e2831b 0x1cb42cf856d033a 0x13f429e446d8dce 0x118c23685c70786)))))) (q (q (q (q (q (w 0x123c26484cd0366 0x128414882890ba2 0x1cb439a897d0592 0x1984318841d0e46) (w 0x189c33a8643103a 0x602236c7331372 0x115c017818f03ee 0x15a42cb4a4d86a6)) (q (w 0x9ec287416d82da 0x104c04c4597847a 0x18d42cb841694ab 0x2643948a55079e) (w 0x104a52ac72f0096 0x2643948a5507a2 0x19d432184e094ab 0x132422e845094f3))) (q (q (w 0x92412884a10e62 0xafc4ae88ed0e6a 0xe2c3978357082a 0x17bc2ef881d0c62) (w 0xe0439387331082 0x108c1e7873b0096 0x1ca4397893b0a62 0x149c04c804b14aa)) (q (w 0x23fc1a240998e52 0xd12476c73104a2 0x1cd412982c9002e 0x13d404f89e91322) (w 0x10fc20f84e109ce 0x184c2e382f10dce 0x1c8c39682870b8a 0x17bc2fe8643073e)))) (q (q (q (w 0x210433a898d0bbe 0xbc452c835f06b2 0xed424387370096 0x295639580990e76) (w 0x12dc4f2c9e51415 0x29f623884d3092a 0x44c1cf82e91471 0x1b1c2058653020a)) (q (w 0x210450f86030bfa 0x287e39383b5103a 0x1cd416480990e6e 0x1cec0258a5514fa) (w 0x28e629987210e56 0x9441cf8a430689 0x21042fe85ef05e2 0x183252ac7370132))) (q (q (w 0xe7c08286530c46 0x1a1440589db05d2 0x287c16482cb0e6a 0x21042fe804b0e5e) (w 0x1cc452a87270e6e 0x28e404c873b076a 0x149439585330e42 0x1c844258a648c47)) (q (w 0x18d442085fd0a66 0x12c311872f1016 0x212e04c873705e2 0x287e11e82410c69) (w 0x92c1a2809b002d 0x28e630986150b8a 0x740f5828f02d9 0x111c15b809b0312))))) (q (q (q (q (w 0x28e420f8251068a 0x132429d84e109ca 0xebc1dc89c5099e 0xbc437387230e5a) (w 0x26dc51e401d8586 0x188c0258a1f0e5e 0x741cf810511da 0x17bc2fe86190c86)) (q (w 0x210433a86310bbe 0x143c39a845d103a 0x12c243872f1096 0xbc439d8623143e) (w 0x28f200ec0990e6e 0x1294397850f04ea 0x743938a1f0732 0x149404c86230096))) (q (q (w 0x128426e8578803b 0xa3439a897d0592 0x1cdc04c83b51316 0x129c2de416d8e66) (w 0x123412a824d009a 0x1cc420e84430926 0x189c4d4816d08e2 0xbbc17b85fd0c32)) (q (w 0x262c42086751372 0x12c37387230e5a 0xed4399828d0e6e 0x1cd20b6c45d0132) (w 0x14f424f84a109a6 0x2074330852109ea 0x2641da87330096 0x74395873b02da)))) (q (q (q (w 0x1b1c1158a0a8313 0x99c2e7422b876e 0x8ac4c5866f05e2 0x11c423c87351012) (w 0x12c3738723087e 0x177c0c4872b051a 0x7439988410bfa 0x122bcc7370132)) (q (w 0x1c844cb819b05ee 0xecc1d885290b8e 0x124c37387230e5a 0x1450c898a800b) (w 0x94412a824d0e4e 0x1cc420e84430492 0x186432186270af2 0x210433a89b90bfa))) (q (q (w 0x74399828d0e6e 0x11740c4872b0132 0x173e25d89e48af3 0x133426482690319) (w 0x173c39a82c91012 0x144c391872d093e 0xafc50d418d887e 0x115a134c4d108a2)) (q (w 0x2024124822b031e 0xecc0c682690e6a 0x75c50043b18762 0x1c8429084f509c6) (w 0xec4398841d0a52 0x19d431885df0c86 0x108c39b881d1082 0x26400e8733051a))))))) (q (q (q (q (q (q (w 0x15e402581890e56 0x29c413487348763 0x9bc1238297031a 0x17f417882ef0e4e) (w 0x21044c586310bbe 0x108c39b872f103a 0x26400e8733051a 0x148428683b10e56)) (q (w 0x6360c4804b0af2 0x138c10585290e41 0xe84249852109ea 0x26e42fe86430c4e) (w 0x1cc420e88410cea 0x6242bc83b1031a 0x1ccc14687370096 0x27120c4c099003a))) (q (q (w 0x137429e418d875e 0x1984264818d1316 0x1cdc40e897d0c62 0x12840c48099051a) (w 0x11c400e87330e6a 0x12c397850f08ba 0x82e39d8189143e 0x92412884a50e4d)) (q (w 0x123424f862d04d3 0x25f430c862712ba 0x1cc420e86751372 0xe64397873b0416) (w 0x74399828d0e6e 0x82e0c48a1f0132 0x11dc0c4872f13a6 0x12e415b43b18096)))) (q (q (q (w 0xbc44c583af138a 0xec439b88410bbe 0x1ccc04c828d0312 0x277a25cc01d0846) (w 0x293443f82491396 0x177c25c872704de 0xa34211872f1082 0x82c04c801d0e66)) (q (w 0x9be02581890762 0x6d40c584890961 0x124c136829f098a 0x189c15b8443091a) (w 0x19d44dc85df0c32 0x1cc420e82691082 0x287c105853904de 0x74399828d0312))) (q (q (w 0xe6402585130e5a 0x27aa00ec7370132 0x27c4c8418985de 0x62427084e709fa) (w 0x1a1416d84d68417 0xe24354860d028a 0x1cd4393847101fa 0x12c397866f14b2)) (q (w 0xed400e83570e6e 0x9be2e582698132 0x11e439a822b0cdd 0x741ab809908e2) (w 0x8ae02582690e76 0xadc39a82bf09ad 0x177c22882491012 0x8ac13784231082))))) (q (q (q (q (w 0x8ac1468a728457 0x1cac134873b0132 0x3f425a84d48457 0x101c39a8727057e) (w 0x1cbc1da866f14b2 0x1cac00e83570096 0x1cdc04c881d0c06 0x9be520840884d3)) (q (w 0x246a134c2690b95 0x14137429f85e2 0x1cec2218255049a 0x1ccc0b6828d083a) (w 0x180c395845d04d2 0x190c30c85fd103a 0x1aa44dc86270cea 0x17bc14f87270712))) (q (q (w 0xd5c11587311082 0x7402587370132 0xec615f84d882db 0x1cac1da846d080e) (w 0x741ab881d0c06 0x1074246849f02da 0x1cc439b89b90c4e 0x9a4399828d0456)) (q (w 0x9bc395416d8132 0xe24354881d0c06 0x21042f7829f0e4e 0x2641ab822b0e62) (w 0x5b439d801d0e6e 0x934002426f8096 0x93620e828d04aa 0x112416380190009)))) (q (q (q (w 0x9bc12682b7057a 0xa3420e816d0e76 0x190c31382690e66 0x26e42ef85fd0c32) (w 0x8ac39888410cea 0x1639b80990e56 0x5b600e851f0095 0xe7c067824b0415)) (q (w 0x190c1a0833f073a 0x210433a85ef0bfa 0x2574446420b85e2 0x93608281368457) (w 0x33c12589910746 0xd0419f80c70196 0x82c2f785fd0772 0x1cb4191841b1082))) (q (q (w 0xe4c35483570dce 0x141c0872705e2 0x26439b801d0096 0x19e414f416d82da) (w 0x1cc40b685ca8417 0x141c087270416 0x1cdc04c801d06ae 0x17f4522416d8096)) (q (w 0x1ccc14688410bde 0xe0439382f102da 0x26400e8357000a 0xfb2002c04b0e6e) (w 0x11ca00ec2c90942 0x414329409984f2 0x210430685fd1352 0xccc2958733051a)))))) (q (q (q (q (q (w 0x5b61ab872b000a 0x298a134c52b0009 0x171402680470c26 0x26a416382c1133e) (w 0x17f431384070e22 0x26e430185df0bde 0x1ccc146881d1082 0x1c9c48c82eb04d2)) (q (w 0x1c8c39683b502da 0x1cac00284db0dce 0xb2430e416d86ae 0x140b684ec84df) (w 0x5b600285230e76 0x101c29e82bf122d 0xfb61da86030cc2 0x11c44f484f5103a))) (q (q (w 0x5b4025866f0e6a 0x293a236c72b076a 0x1cd4318847984de 0x12c22e8471103a) (w 0xada244c72b000a 0x28417d82c704ce 0x262c25389a90622 0x14f42958733051a)) (q (w 0x177c2fe852109ea 0x1cb440e88410cc2 0x12c00284db0e46 0x11b439583b502da) (w 0xba44ed446d8912 0x1cd2258c7331316 0x2074318872b08f2 0x11e6002845d0e76)))) (q (q (q (w 0x11e423d852b0961 0xed40b6804b000a 0x1cec23687270e56 0x14f42508a4e88db) (w 0x5b4236852109ea 0x1cac1da804b000a 0x11e639d881d0cc2 0xadc188826705f5)) (q (w 0x26a405083b1080e 0x1ccc146898b094e 0x127c23c873504d2 0x11b429084f50a7a) (w 0x180c33085df0bfa 0x1c8c396881d1082 0x5b4025800509b6 0x99e395873b076a))) (q (q (w 0xb0402380190b79 0xaf417582f3058e 0xa344c586391352 0x21042fe85df076a) (w 0x9442238a4f04a2 0x122433a87310c32 0x1b9c391872d08ba 0x12a188c72b000a)) (q (w 0x272a0b6c16d0a42 0x127c1f684d1066e 0x1cd41da86610a7a 0x1ccc146898b0942) (w 0x5b427a853d04d2 0x207442086610bbe 0x99c188872b076a 0x148c00284ed0e76))))) (q (q (q (q (w 0xe3c4bc416d800a 0x12c002816d008a 0x1284134873284cf 0x13d440e86610a7a) (w 0x1141c782670a42 0x1cec025816d000a 0x9a623d84d684cf 0x1cbc133873512ba)) (q (w 0x5b40028045143e 0xebc20942678096 0x14022838f04ce 0x12025c04b02da) (w 0x2382002c04b0a46 0x1434240404b81ce 0x794284416d847a 0x102a133c4e109ce))) (q (q (w 0x1022188c2d30286 0xba41aa4337902e 0xfb61138a0a8763 0x6021f4c23d07d1) (w 0x117422c41818056 0xc1c074835088db 0x7d60fa84f288f3 0x4da23dc30706a1)) (q (w 0x6f426a44898166 0x12e623a84d28963 0x1032262c8310a35 0x9b422144d986c2) (w 0x13b6072813684db 0xc32284c19b0925 0x9fc41a450d863e 0xbc41a0457988a2)))) (q (q (q (w 0x173e08881348b97 0x168a311c2f1067d 0x842316c4f705e2 0x21fc20a465390e6) (w 0x1c92342c38f0cf3 0x152426a4005800a 0x157439d85630e6a 0x202628f84d28e23)) (q (w 0x1524269847d07d9 0x212e1968246902f 0x1cd42b088170e71 0x1cac2ae873b0ac6) (w 0x1ce423e8a0a902f 0x142ad87350ab2 0x156c26a873490e7 0x12f4439488d800a))) (q (q (w 0x156c39a872f1276 0x105c00285590e72 0x135c0028817111a 0x1cec002855b0e6a) (w 0x34408585f6897b 0x1c7c39387210bef 0x7fc354846f0436 0xc8436382051446)) (q (w 0x11c420983af07b6 0x1cbc4ae838b0e52 0x285c39b85590e72 0x205c25e82dd05ae) (w 0x1439d855b0e6a 0xe2c4e3852090e7 0x21cc00285590e72 0x156c39a84bd12ba)))))))) (q (q (q (q (q (q (q (w 0x1440b872f0e76 0x1a163428416897b 0x1ce425e88170e5e 0x18e2439c0050abe) (w 0x279c398829f1126 0x1c9429287330846 0x147c398c7370e4e 0xd5c13c8381008a)) (q (w 0x1cbc4e9488d857e 0x1cd42af8739111a 0x15142094893800a 0x142af87390a42) (w 0x21cc446889304f6 0x1ca439a855f0e72 0x21ce25e8005102e 0x19e6397827f0cf1))) (q (q (w 0x19e426885470829 0x12f40028817082e 0x6541f6467990e6 0xafc1ab83790e62) (w 0xb74022872f12ba 0x19e44ae83d90826 0x1ca439784bd10e6 0x8421f6c005102e)) (q (w 0xabc26844bd8aee 0x29ba398c2470cf3 0x205e1f680050aba 0x24ec1c583cf14a1) (w 0x156c2ac87350e72 0x205c3958a6f0e5e 0x143a40bc3ed000a 0x105c39548738a5a)))) (q (q (q (w 0x1c4640b80050e22 0x1cac39a893112b9 0x1cbc39d855d0ab6 0x1c4440b83ed000a) (w 0x1022002c3ed0a4e 0x28ea1f6c3c70c16 0x86c511460b84fe 0x1440bc65f0e23)) (q (w 0x224e4eb8406911b 0x1c82335c66b10d2 0x594297848f0332 0x22042e385a50ada) (w 0x11a416785030a02 0x132c266851908d6 0x181c31285731026 0x1c8c39686030c12))) (q (q (w 0x214425085530dce 0x7ec38f42cf8e6e 0x8943908a0b045e 0x13dc51644cb843a) (w 0x19ac2a146e78aa6 0x1cdc29587330942 0x132c36383c70dce 0x132e1ab80050aa6)) (q (w 0x131e2a184c70a35 0x1cd444684cb0e71 0x2812265c72b0e76 0x16da335c5030a02) (w 0x1cb6302889d0aa6 0x21462a9846b0a35 0x16c06183250759 0x37c01488c5140e))))) (q (q (q (q (w 0x45c38f813709da 0x874390822f0ace 0xed41e387290d8e 0x42c1cf40c3875e) (w 0x14ac1678732911b 0x204c28c84f70e6e 0xb3e00285530c0e 0xb3c44e8813098d)) (q (w 0x142a986050c0e 0x154c40b87391126 0x1cd400280c3000a 0x40c19280c48187) (w 0x23140168023069e 0x229409d8115023a 0x8bc39080e110ba 0xd8435481fd0e3e))) (q (q (w 0x205c39c863706e6 0x1cac39d80050186 0x2c40a840c38996 0x1fc38f42cf805e) (w 0xd3e0888890864b 0xe0c1a944c780ae 0x18de07086aa8997 0x18da399c05d02a5)) (q (w 0xff43aa889906e6 0x11a42358a048c6f 0xd3e089834e8e6b 0x21761ef83db048d) (w 0x1d2c008800f1121 0x22661db89aa9127 0x71a462c00b1125 0x106c22848e180fe)))) (q (q (q (w 0x6ae0d581c491db 0x195248bc3c10d91 0x6bc0e14655864e 0x246e0ba84529233) (w 0x238a498c1150271 0x46409b49798bd2 0x23163a588c492fb 0x2312449c2251125)) (q (w 0x20a42234997844a 0x6440c248298a36 0x4ec0168352936f 0x271e0ba81c2938b) (w 0x1d024e5c21b1189 0x6ec03749d78592 0x16640cf49df8262 0x279610088c48b33))) (q (q (w 0xd4a1bdc37b0a41 0x1902167c34d059e 0x114422d845d02ce 0x28060af88c893d7) (w 0x222448a88eb11b5 0x24ca502c0810106 0x24ac0e3493381ce 0x236c499811f122a)) (q (w 0x236c1d58a051112 0x236e0cb88ee9113 0x222650288890271 0x21e2286c50d06a5) (w 0x2bc0aa48ef81da 0x72e0e58158922b 0x24ce0a981510391 0x281607680e70df9)))))) (q (q (q (q (q (w 0x285e46884b70459 0x1caa484c909041d 0x39c3534a199112 0x22243924a1b8d62) (w 0x78a444ca1907ea 0x107427041838306 0x288e0eb84e49433 0x7b251cc8f709c9)) (q (w 0x9fc1a94a3b83ae 0x248a51ec4d114ba 0x248e1aa8351005a 0x60e0c1802b03c5) (w 0x2906015802d08b5 0x1daa522c2cd0f19 0xc9c1a84a4d89aa 0x3944304a4f8602))) (q (q (w 0x340794a5581d6 0x23a429f4a59800e 0x2976238845291d3 0x298e27b83731459) (w 0x1bf24d1c2bf1345 0x1f0a532c0d901ba 0x23ca537c7bf09ee 0x138a02fc05f00c6)) (q (w 0x94415d4063883a 0x133e16684ce91e7 0x4da022c0451111 0xf1c2044a71822a) (w 0x29f62ad84c894e7 0x26ca53fc2c90571 0x21c41d049b38ac6 0x21c62aa8553076e)))) (q (q (q (w 0x16760ce85690b39 0x1f84007800b0b99 0x70c0db81ae9507 0x444528764950b) (w 0xe84080824c950f 0x1b644ab83c10826 0xe642aa8243048a 0x54c0e14957843a)) (q (w 0x2c0a8800f0016 0x227c4ab8a89801e 0x2c43d49578402 0x70a545c765001e) (w 0x14bc3f04a8d82a2 0x1f9436c83c10b6e 0x255c2fa86611512 0x227c50582050aa6))) (q (q (w 0x8bc5438a8b043a 0x227e10081fd118a 0x4e406e80810e09 0x255e3db8121026e) (w 0x2c547c5350df9 0x2a2c44f8957001e 0x23141178a0b150e 0x21ea44fc20103fa)) (q (w 0x2044328a91845e 0x4dc09c80dd1527 0x2a5e041813a952b 0x2a444484a9981ba) (w 0x1d7c11787449523 0x2a6408f8a909537 0x46c4514a95952a 0x2a560fe8a95153b))))) (q (q (q (q (w 0xafc16684d50ea1 0xe8432e82b8953f 0xd544cc4aa18aaa 0x1d4c4c084f7147e) (w 0xa343a7852b093a 0x154c54f8aa1050a 0x71403981bd0aaa 0x70c1e0810b036e)) (q (w 0x1a1c06c8137016a 0x1b243ab88650e82 0x89410286ed0eaa 0x2a640e2807f044e) (w 0x86c41081fd036e 0xafc1668a4c9333 0x1d742fa88b8949b 0x26042db83550cc2))) (q (q (w 0x1da4295849d0eda 0x29345508285051a 0xf0408280b50386 0x1b2c3ad8689026e) (w 0x8bc06c86f10ede 0x20403f89991522 0x2a6c54c81c500e6 0x6dc0de8821152a)) (q (w 0x15542a9821b044a 0x180245cc20503fa 0x29363ec8a99001e 0x2a244ab828d0f21) (w 0x7124abc533149a 0x2a560d38a4d8102 0x282c54389571515 0x22e4462889f045e)))) (q (q (q (w 0x71244fc20103fa 0x20c06e8133042a 0x2a543828a888267 0x1912099c8a50266) (w 0x15c51548b990d2 0x4ca4abc1c50386 0x282a099c2010436 0x8040998a2b8436)) (q (w 0x2192410c821150f 0x2a7e451890d0106 0x279454f81b712ad 0x2a6a551c1fd1042) (w 0x2a7c551811b1332 0x7f4543882113ca 0x22742db876c9333 0x102c3b486050a56))) (q (q (w 0xb2c5508143051a 0x1cc03f875b0d12 0x154c08d81c51536 0x255c08283c70aaa) (w 0x2040418150953f 0x228c0db890d0386 0x8940db86cb153e 0x2a8e0088a8a953f)) (q (w 0x1d84378876f153e 0x20844cc822f0eca 0x8140fe889f150e 0x69c0a946f18402) (w 0x227e0088a889043 0xe9e1d383210619 0x117c2a988e90a2d 0xaac47349998942))))))) (q (q (q (q (q (w 0x21c2543c4d309ae 0x54a438c28d0596 0x71c0d18a898106 0x42c4384a9f8386) (w 0xcde19b851890e3 0x13b2552c5c304bd 0x114a553c1f90166 0xbc451f4aa9884a)) (q (w 0x2ab60c781c29557 0x70225dc4bb1401 0xb4c3cb4aaf831e 0xedc3724ab18596) (w 0x46443c4ab3876a 0x24ca55ac761023a 0x24044914ab7823a 0x2aee04181c69573))) (q (q (w 0x48a55ec02b0275 0x3bc09d4abf8606 0x248c0bd80849583 0xafc16489b09587) (w 0x102430188b10576 0x1ca43638725076e 0x1c9603985550aa6 0x26c636381410d51)) (q (w 0x2b1635681410d95 0x1c961ab89b10e49 0x175c16c806d0129 0x10ac392872b1416) (w 0x46c088855303fe 0x9dc124835104e6 0x248c0bd8ac30de2 0x2cc0fc8ac1031e)))) (q (q (q (w 0x3bc45380b506aa 0x9de2a9889884e7 0x10ae37183730d49 0x175e3e083730d65) (w 0x9ce07789fd04e5 0x22d2392c95d09ad 0x22662aa85530596 0x1a243b7876106e6)) (q (w 0x206245ac6ad0eb6 0x9cc09b481985a6 0x51440c427381de 0x4ec2778ab893fb) (w 0x9cc00481f903c6 0x9cc0778abd01de 0x2a4e0418a9284e7 0x231255cc2730276))) (q (q (w 0x2ae2545ca8b045e 0x7040d18a9101da 0x9cc1018a931516 0x1d841db86ca9573) (w 0x23141178764957b 0x6dc0e14ac78022 0x80c55c8ac71593 0x92444c4ab984e6)) (q (w 0x22661a8835506ae 0xd4409f83810e8e 0x4dc26380b50d92 0x1cc03f87410d0e) (w 0x8bc00480e7038a 0x2b2c54981c49597 0x9cc11786f10d56 0x80c11788c5036e))))) (q (w 0xe0455a4acb84e6 0x2d409f83511132 0x2b1c11281370d96 0x2a4c3ad868901ce) (w 0x2266039808300fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,11677712446),(5,125355869667463),(7,125355869667467),(8,125355869667475),(9,657604719695413264),(11,67963555842068352477073370509482319890),(14,2535581007247940333295042699133007),(30,954875282531164297),(34,133604085973087),(37,14429692051),(42,94017976098952),(47,16616688715103144019930474951534026758),(49,13651113095330943262770),(76,132506655072457),(78,31243321877580584061201579937868077580969868541986),(84,968367938263400582),(91,316950433158366405036788400176),(97,1135039062526509150),(126,1121521666105204940),(153,12550791321),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(178,194621209362531),(182,76473745650164372365574357),(183,1324114368224616454),(192,819750800968704143),(193,599232499111764944048062873743),(194,1035927981128999046),(196,2332724719933924086383570313297926),(197,7302553858654636807934968194465862),(198,123709554401361),(206,1342104577746755594),(207,1342130966025822218),(213,129204361478283),(214,837765199746654346),(215,1053944578930204810),(229,1000289707586574404255930925073),(237,11289920813158069854226),(238,11289920815357093109778),(240,102266796662930),(241,8929061901822569136274),(243,1927604415746162708),(249,2176963526167573512214),(250,9003105606938620518551),(261,2596433186609757704566984049025086),(273,842268794340221019),(277,72846451646456524242059469),(284,14794739153262386675778),(294,1228827),(299,6775131975356348764950071230414920),(301,8412683688093364576391),(307,921139219441970303187357958226),(308,136905372598473),(310,13208332681419164295238),(311,911162559152462534475478999119),(313,118209983733823),(315,240187873930756292923244126234),(329,262466865186225991416331452422),(333,1630361895557636173),(334,12322848430735546228806),(335,846785747288966696202599587919),(336,940873120095347694268727517276),(337,124523344331401877609070604),(353,111225898334040836526432333),(359,972895730300936330),(380,916177787583101432530488442964),(381,2312442308819152052944432278290450),(382,12470512453668838203410),(388,132505983910093),(392,871548477452536443168008413201),(401,1044962122311344342),(402,100065290084406),(408,139104395854029),(410,37783396492989189209940023),(411,316949224343182218854402818080),(412,10335936647),(414,1134973634403524686),(423,819741454247182390),(445,76171514204269013838307544),(450,623997044361412295409798979800),(467,1089992620019769490),(472,118210788769875),(497,1139536064882999453),(498,10066550799),(500,8265136760399987286172),(501,1135030266232520860),(502,316950432973853928303955804189),(514,125359158403281),(527,194620672491619),(528,194621209395299),(529,16242262243),(531,15705358563),(532,16242229475),(533,9150287705671201398812),(562,20106703344301110340738612848971055138),(563,1711489363026616436),(566,127006881923177),(567,9187514500331140169928),(569,132506654998729),(572,1094493471136735379),(573,1094493471136465043),(576,75264635363109006095352008),(577,1117020816129196200),(578,1117024664621220008),(580,12013715603),(594,8929206035155875692742),(600,16174940333),(604,132506990731433),(605,9335169526511209054381),(606,1950092727471652890),(607,9298226494919463903404),(608,1135039063399170220),(610,4722911475605470642238),(611,6715321993193522774070),(613,1013428126947156118),(615,111225898279992691517685777),(620,871548477747684348347026112544),(630,12282183827),(636,13872528070710057959509),(637,8929264583050610270409),(642,13724918087124272185396),(643,13724936101522781667380),(644,13355924648406880313355),(645,9187573055923462799573),(646,73148055835491134084399250),(647,76171514204269013838266580),(648,138555110105300),(654,11326598117525976858630),(683,237503102304318),(690,14351864145614343323654),(691,14698127502),(692,14942159955973048975366),(693,14315123789751604543522),(694,15089887040847405711394),(695,1135043453391888462),(696,1697927436652413020),(697,3481969),(698,2810167),(699,3547451),(700,74962256293719262833090758),(705,3514649),(706,3547417),(707,3547421),(709,14794739135668052885538),(710,14499591248083033849922),(711,128452353245149422426865676),(712,11745312907),(713,3186983),(715,76171514204266814009647305),(716,1751958532116537354),(718,163425616233561760373040824326),(719,3350827),(720,3186995),(721,2596448045819238029366478682644505),(722,3187043),(723,3383607),(726,3547447),(727,3121467),(728,3416379),(729,32644945174231755805507610),(731,14020102025499160502364),(732,1035908187906162790),(733,3187015),(734,2028448957264014187361744988487686),(735,3219795),(736,14647165200672710262850),(737,127008761258150),(738,14942313105852063088706),(739,15052993570294320398402),(740,3318087),(741,103367400751576146292432918),(742,1089951383434608754),(743,86321730314382),(744,111225898279994892151955529),(745,1080944184179867760),(746,702641815480746012),(747,9150566928848098377817),(750,38689094571379048176926734),(751,3514703),(753,3187027),(754,1116972981198831736),(755,2596388618048186536256528225402902),(756,3383639),(757,232760536037206414168659542038),(758,3449175),(759,3514711),(762,3383643),(763,284754017687187866719820685337),(766,3514715),(768,1053922586415644778),(773,136355549880537),(774,4612122917624927993888),(776,1026919132875260050),(779,3383655),(780,3449191),(781,3481959),(782,111225898334040836727963728),(784,122408203798455938494070850),(785,103367400751576146292432966),(786,3383659),(787,3416427),(788,3481963),(789,38689795678274732618809406),(790,21270183533375360018037615293094092825),(791,222109000089699),(794,1013422079767593088),(795,9150404798711757217846),(796,826976288808761382545797021775),(797,136905573990569),(799,13651153631026661179442),(800,316949223900419811094057762838),(801,3449203),(806,1878071421747232860),(809,1562783159517790234),(810,8412728729038447386824),(814,2842959),(815,136901681332287),(817,1878071421747167324),(818,15101296729),(821,20771641895413477735266988153133924386),(823,316946805790553202896428195902),(824,3383667),(825,38690238422652149052440638),(826,230906032537662),(827,233105055793214),(828,1085495068377874637),(829,118761685434451),(833,1163291),(834,1139547610225058000),(851,684627416971264024),(866,11584965139944509423645),(883,4612231017210393067583),(884,14698266738),(886,10268131382),(888,1253439),(890,80273610948686),(892,117659288272982),(894,981864992377716826),(896,123156577615968),(898,125903880405126),(900,623996742093032377856596476104),(902,1040450275608019079),(904,16711639214),(906,102266595106962),(908,15101198429),(910,138550009200764),(914,1085495068847775956),(918,13023964332520536506431),(920,72846340947973834312122568),(921,94018647244934),(922,20771641885508748347590385332159676450),(1028,136905372827865),(1029,76171514204273961640591561),(1030,118761685925959),(1031,9150621011627119288416),(1032,9150666047626010296409),(1033,3449209),(1034,1094503917638443206),(1035,16711532607),(1036,299615645461932319826990276625),(1037,13872496542763753201752),(1038,227057741840446),(1039,3088695),(1040,842269349062525062),(1041,4722911482202540408894),(1042,194072393007166),(1043,38689205319405182097276960),(1044,38690090808164963303604262),(1045,8855473062466563088465),(1046,2028448957264014187371642338213922),(1047,1914086473058533414),(1048,207266532540478),(1049,316949224343254281396377288766),(1050,74962256293719262832951494),(1051,1026940026280878283),(1052,129205167054990),(1053,74962256293719261087293511),(1054,1544805049053380696),(1055,8855419025868775497821),(1056,235304079048766),(1057,4722789855323169898518),(1058,10134642830),(1059,1204366),(1060,118209782169742),(1061,1103507267864068296),(1062,1711436585998581813),(1063,118211527385238),(1064,13872496541112807710761),(1065,136905372827879),(1066,123709018415257),(1067,3121505),(1068,14429659278),(1069,14429667481),(1070,1026944424931295389),(1071,84672663699510),(1072,963850593868234838),(1073,1134987380043858044),(1074,819735406127923254),(1075,968389378673074311),(1076,3514721),(1077,3481935),(1078,15369183352),(1079,132506252411081),(1080,2170458015464327364691360416505873),(1081,76171514159230817937326292),(1082,3121499),(1083,1134987379708313724),(1084,1008886590141939808),(1085,837749804301860922),(1086,837755852756664378),(1087,1139536065151606984),(1088,14315123807345938333762),(1089,127005875364010),(1090,1094495120471548102),(1091,119861129502799),(1092,1835103),(1093,7822338331537795268742),(1094,104575551798932480008347677),(1095,221199),(1096,819735405792378934),(1097,819747501695352886),(1098,96218878427275),(1099,1139536064883155144),(1100,41376582547438998849343180455226589209),(1101,316941969902780279295553617942),(1102,3416445),(1103,125356071026856),(1104,1135039057694302232),(1105,10336018579),(1106,12550611091),(1107,824241204979908742),(1108,102814740168794),(1109,1400653572932517930),(1110,190773858123838),(1111,14698070163),(1112,3383631),(1113,2892111),(1114,41210611589643249142477381064867446798),(1115,3416411),(1116,3039585),(1117,136354475286653),(1118,136355549806721),(1119,8486484121853924925523),(1120,8929260079443331440723),(1121,13208413754460270542886),(1122,100067102228534),(1123,8634085096041432768608),(1124,9150670557827942875304),(1125,16617195862012035563948715911860674566),(1126,16175014089),(1127,9298167939323382202461),(1128,138554573168849),(1129,309521583996834513707028119632),(1130,136351657074840),(1131,76171219020335037466517676),(1132,1135039612953395369),(1133,94906986144187786790887450),(1134,14429667475),(1135,123709823754443),(1136,11745411217),(1137,1855553423341846616),(1138,1062967167320506449),(1139,1135037413930401964),(1140,1697927436652413036),(1141,14698602643),(1142,127558852591715),(1143,8265109701964690702432),(1144,381132868086438622483239765877504878977034),(1145,100949106390486919353589774),(1146,1693419988130209817),(1147,3416435),(1148,1670905838619754584),(1149,80273879416966),(1150,14429569159),(1151,1261591),(1152,1040449725516931207),(1153,13355827335),(1154,13872528070709923864664),(1155,1666466560019808306),(1156,2287662007757924778010),(1157,13651108582383788974135),(1158,11745468558),(1159,11585073226335566356506),(1160,133052316631154),(1161,100066967797814),(1162,98416425255046),(1163,6715317473097865191478),(1164,8633913992245572583562),(1165,1044962122311000233),(1166,977395481838755980),(1167,1396207697866973206),(1168,14020102025498623565916),(1169,1035946125889290383),(1170,1035946125889290374),(1171,111225898334040836727767088),(1172,1085492869623152855),(1173,118211594215559),(1174,8412710711340798976150),(1175,96217670467723),(1176,12550643854),(1177,788210208669253766),(1178,1013428677844312214),(1179,1026944424662982860),(1180,539807147055622696829560471690),(1181,1121521666642092236),(1182,1026942225236984008),(1183,1026944424931451080),(1184,13872528070710125060121),(1185,14698004619),(1186,1058442130840731787),(1187,1914089222441615402),(1188,8486326530506415587462),(1189,15369715807),(1190,1855553423610314844),(1191,14631157855),(1192,114358941221003),(1193,16616688732438838669006218255830958086),(1194,136354072559711),(1195,96218677207186),(1196,981864992377716831),(1197,8117522241875204046988),(1198,1085492869623087313),(1199,10335953035),(1200,119858982019126),(1201,119856968753176),(1202,15101264077),(1203,1117016417008984216),(1204,14631485535),(1205,15369683039),(1206,14362722399),(1207,963850593868234847),(1208,15101296841),(1209,139103322202313),(1210,128657222615135),(1211,131955757547615),(1212,1544805049053282392),(1213,8043744272225300602907),(1214,12550586515),(1215,119311374540934),(1216,133056142303399),(1217,123709823754385),(1218,38690238458685344117882942),(1219,38689205319407381657403424),(1220,38689094629935189986885658),(1221,316944992291134308760995618878),(1222,4612122917624525439038),(1223,84628054184646193696653329),(1224,2028466290842674116885172300431366),(1225,127007620407462),(1226,1121520016703504534),(1227,100066833702966),(1228,37783396497502685784498239),(1229,13356005721448725102666),(1230,136905372786896),(1231,2028466291749516060052333485178886),(1232,1026944424662892697),(1233,16174096465),(1234,71032804635589902595661994),(1235,7674746346957826039948),(1236,12765709902292852490266),(1237,316941969902793790644325449754),(1238,2069053393575331976329668780900358),(1239,1544768760739938326),(1240,783712107270774817),(1241,13577312604388730871887),(1242,871548476862227118711013711904),(1243,1049465169229701254),(1244,228707009282110),(1245,316950432568012044583183843357),(1246,123708816728209),(1247,209465555796030),(1248,38690238436163497690366014),(1249,689133765847531660),(1250,118761685434503),(1251,127005338452137),(1252,316950432973840415854866948125),(1253,102816552386614),(1254,118211594076295),(1255,4722789855323438333978),(1256,38689094607401247119392793),(1257,1139536065151566024),(1258,118761685926023),(1259,819717261098623030),(1260,10336018567),(1261,1035946675981140168),(1262,118211594469465),(1263,66498447057536491931697290),(1264,13208413754460270772294),(1265,1026944424864219289),(1266,100067102105654),(1267,1044962122311319752),(1268,1121530463808970968),(1269,4685796227187843842207020829040662),(1270,15101296721),(1271,102266258841655),(1272,9187573055923462873301),(1273,38689205319407381120532512),(1274,15101239504),(1275,16175169641),(1276,16617114724944771795730637837180223498),(1277,100949475365906288218857546),(1278,36574175471427285135073297),(1279,1228939),(1280,9150670557827942875309),(1281,129204361674891),(1282,981902926401323098),(1283,120956816359563),(1284,517286693199637728055689100903967705489437),(1285,11678351528),(1286,127000640020519),(1287,16617195862012035674647215093927985158),(1288,118761685827767),(1289,8043618171440365387911),(1290,1228815),(1291,9298226495467944362140),(1292,13651113095330943262802),(1293,5608490317826732245016),(1294,1026944424058912968),(1295,123709353738368),(1296,589385676642052962122825025625747024388106),(1297,13651113095329265180727),(1298,16174940269),(1299,15101198425),(1300,118761684885575),(1301,12550783144),(1302,4722929499351305388120),(1303,16617195862012337906097615151594356742),(1304,2028466291749552967052931537059858),(1305,1666466560019808338),(1306,316950432973853928303418933277),(1307,10067517575),(1308,1878064824006098994),(1309,11437499273745889943590),(1310,8892393611251523592342),(1311,316950433268988321034756644893),(1312,127008760782983),(1313,221207),(1314,1008868445381074961),(1315,614091408353126426117320278214),(1316,3039579),(1317,856719797112265680849350508615),(1318,11745443979),(1319,995413729444282515),(1320,1085492869623152852),(1321,16175169617),(1322,963870935705796694),(1323,139104396075216),(1324,963870386017198219),(1325,118761685926041),(1326,1121528813870399654),(1327,1085494518957662409),(1328,16175169737),(1329,38690238458685344319242265),(1330,981868841540862042),(1331,3724363299977574514294826827821740273871421506),(1332,14020102025498824941675),(1333,38690238458685344117915710),(1334,114852675792886373922201692),(1335,9298249004114326233178),(1336,12550643862),(1337,871548477895258300936769241117),(1338,8929206035155875668169),(1339,127008090284167),(1340,38689906390261073732845630),(1341,66498705311953524133896332),(1342,13577366650333306880080),(1343,100949475338883040650280974),(1344,1261583),(1345,1089965679099134066),(1346,1053944579131490442),(1347,1135039612953886892),(1348,788223952833077386),(1349,6863008545121410105407),(1350,788223403077222534),(1351,842253403929231450),(1352,6863008530825745580095),(1353,6863008546769201127487),(1354,12550791307),(1355,11745280135),(1356,11745304711),(1357,981886985562701887),(1358,14698094739),(1359,96218878623890),(1360,227808473242741080245412249614),(1361,1026922981165957178),(1362,8523413693230698774662),(1363,100616455241875),(1364,1094503917638443174),(1365,2596457949340327102683570799861789),(1366,11745444009),(1367,96218677321870),(1368,131947905556497),(1369,1134992874514653275),(1370,1008891537675518010),(1371,6899870498724112351366),(1372,9187446924893568155711),(1373,11745411207),(1374,8264979100320718872634),(1375,601703846640862854327546560650),(1376,14429905038),(1377,4361238054916127136373138932187270),(1378,6862891440531216744481),(1379,6863008545121410113599),(1380,11745468582),(1381,9187446924893567311931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc54588951521 0x1ab444c813b01ce 0x80c3788ab91596 0x2a4244ac65f04e6) (w 0x4e407380ed125e 0x9cc38f88998276 0x12cc2694ab9845e 0x2ab429281ae8967)) (q (w 0x4dc2638207045a 0x20c432808101ce 0x225437888d51572 0x131e11782730e3e) (w 0x20c55cc18f0309 0x1dc2565c1c50386 0x146c27b845d0966 0x1034303881311ea))) (q (q (w 0x2043ad81af0596 0xdcc4f785550aa6 0x2b3e0c78206959b 0x12640d74ad1838e) (w 0x63c0c288c9000e 0x6bc295876c95a7 0x2b4c0e38081159a 0x15543b388190ed6)) (q (w 0x1bc4356876511aa 0x206639e89ef0ede 0x6bc124849b08b5 0x1cc04081bf116a) (w 0x27bc46a881915a2 0xff404382730e7a 0x206637884c7112a 0x70a45ac0cd11e1)))) (q (q (q (w 0x1cf44f78819159e 0x1bc4263889504e6 0x4e40738a929033 0xe84174810506a2) (w 0x2a6c3b4828b073a 0x27bc2aa852d0a56 0x24dc20983af0e7a 0x299a566c765052e)) (q (w 0x1d6c22f8469051a 0x155415f82d70ed6 0x72a533c7630eb2 0x11a449381cb8b8a) (w 0x24a2568c55310a2 0xebc49048d791ae 0x227453389370826 0x2b4431886331162))) (q (q (w 0x1d943ac83330aa6 0x18ce15f86ef0ec6 0x266c2b6861502c9 0x17ec2c7862900ca) (w 0x18cc56683bd0516 0x2a6c3778763057e 0x1db429587690a5a 0x8b2032c45f10a2)) (q (w 0x105c20a893707be 0x2144234866b00ca 0x1db429588d70ed6 0x14e428184f70a02) (w 0x1d8c3b2875911aa 0x146413986f10dde 0x131c3b7851b08ba 0x114a032c553112a))))) (q (q (q (q (w 0x148c2928423159e 0xf64392428b88ba 0x117c3b5856d9252 0x1dc4145c28b0ece) (w 0x154c28d845d00ca 0x22543b787650de2 0xa2a032c273098e 0xa2e3b7876508ba)) (q (w 0xb342c7c28d056d 0x108c22882490eb6 0x148c2928a9b0ed2 0xae2319c5550a4e) (w 0x1d6c1668851851a 0x11140b381c700e6 0x22c42aa8769083a 0x14944758a9b0c2e))) (q (q (w 0x1d9c3b688991526 0x27bc2b6876b0c66 0x15b645887650e7a 0x15b4319c195040d) (w 0x2254378828b0a46 0x2a4a2b6c273098e 0x63c0e3822d0096 0x1bc444a88d5040e)) (q (w 0x9cc263873d13de 0x194327856d1133 0x19626388190ec2 0x148c1e88a7510fd) (w 0xd5c20984171132 0x1d9440c876100ca 0xd5c28d4065898e 0x15b41f0864f0826)))) (q (q (q (w 0x22543b785530516 0x5143b0813f0d96 0x131c37886ad00ca 0x6ba032c89904e6) (w 0xa2e09c8aaf00ba 0x39c076892f10f5 0x1a2403f813b0272 0x131c39e89ef00ca)) (q (w 0x3b455b406584e6 0x19409d813901ce 0x15b608c88dc898f 0x20c03f80810025) (w 0x2256101800a9033 0x22660d3856d1511 0x226409d80ed02a5 0x2a3403281a70ada))) (q (q (w 0x15b426380810106 0x88c37344c780ca 0x1ca439b872b06e6 0x1bc439c86a90e76) (w 0x1e403e88a68447 0xb409e489981de 0x131c38848d786a6 0xf1c3e1471180ca)) (q (w 0x1e6246ecab30da6 0x13dc3fb492f867a 0x1a8c27b869e93df 0x2a2627b87be94cf) (w 0x2a362aa8553066d 0x1b9a557c52900c9 0x1cec39c87370782 0x25941f746c78d8e)))))) (q (q (q (q (q (w 0x88c50f8ab78826 0x154c10e86c706ae 0x1ca42978711155e 0x88e26380650a6a) (w 0xd9c2aa85530c59 0x17ae2aa85ea8c5b 0x1d32388c5350e51 0xab40384aaf84a2)) (q (w 0x1b1a566c08d0126 0x87c39c83670a5e 0x88c3938817043a 0x1b1e38886f10d52) (w 0x179e2aa85530bcd 0xfba388c253141d 0x8540e04817864e 0xa3c143899e959f))) (q (q (w 0x4ec0178ace850f 0x1b1c0418139159f 0x2b4e08e813895a3 0x4456ac2171559) (w 0x20435386b70436 0x2b5e56886f10d8e 0x1a9a56cc1190271 0x2b5c56886f115a6)) (q (w 0x3ca568cad715b2 0x1b1c0418137098e 0x131e09c8ad101ea 0x131a568c0830391) (w 0x2b3e3638083159e 0x85410d8aad113d 0x131c567811d0e0a 0x10e44f342158d8e)))) (q (q (q (w 0x2b3e21b84c7847e 0x240c78011030a 0x8ec11e83ee95a7 0x233e46e88ce95af) (w 0x70a56ccad712e1 0x1b1c2b6821b15a6 0x199210ac217042a 0x6a45434217875e)) (q (w 0x5f40e346658386 0x14bc21184528d8f 0xb7c1234ad38a66 0xbc0e34adb85b2) (w 0x10a256fc02915bb 0xb92570c49d0a56 0xb242054ae38482 0x71c02c81ae95cb))) (q (q (w 0x63c0af8aad15cf 0x2bae4ae847295d3 0x177c15c4aed847a 0x2bbe1fc828d1082) (w 0x139a578c0730389 0x25742084af38c86 0x2bde14683a095eb 0x2ada170c2e1048d)) (q (w 0x98257cc413065a 0x2bee18684a50012 0x18ae2ad84a10c55 0x182a57ec27f0909) (w 0xd9c2d14aff8a3e 0xec01c882c8b47 0x134c23888d49603 0x1f4c2b088069607))))) (q (q (q (q (w 0x20bc33b48bb9176 0xd9c356482f883a 0xd9c3554b058ede 0xbc44464b078eaa) (w 0x176429588b70ea6 0x26443a782530576 0x15540858aa1051a 0x2c2611787490dd6)) (q (w 0x2b5a585c203132d 0x9ec290854d10e6 0x104c585874b047a 0x1fc173454d882e) (w 0x2b2c486847115af 0x14844628b0d836e 0x1534123832d0c76 0x1d2c4b284170826))) (q (q (w 0x19603287428a9b 0xd5c2a6874706c6 0x1c01982ce8c77 0x82431d871e859f) (w 0x9ec242463b845e 0x18ec5838064961f 0x19611782090d56 0x5ec0df8a1715c1)) (q (w 0x2cc14681f90f52 0xa543c484ed1542 0x20c040886114aa 0x9cc3cf82bf00e6) (w 0x18ee0fb81c0837f 0x4e452a8a1780ba 0xf6c4bd81bf0276 0x1e94123887f079a)))) (q (q (q (w 0x6fe1048273075e 0x285c09683a90245 0x104c09d813901ca 0xd9c2f24a1786ae) (w 0x6f44644aa18d4e 0x8b40bd8b1182c6 0x13b4059811103f2 0x7fc2a58aa101ca)) (q (w 0x20c040807f05ce 0x104c4b28417142e 0x19410481bf06ae 0xd5c2098965082e) (w 0x18ee0d1863a837f 0x20c07581790069 0x46c1138ad8806b 0x8fc27680110222))) (q (q (w 0x3c31d813a942f 0x2a84430463b8102 0x7fc01a8a170c76 0x8fc138827d04e6) (w 0x8241ab8417037e 0xd9c35a403580ca 0xd8c3e841bf86c2 0x1eba31dc1bf0d82)) (q (w 0xdcc3584b1384e6 0x2c4c1398b158f42 0x82401a81ff0c76 0xd603281fb00ca) (w 0x212a139c0e5154d 0x105c4b2841304f6 0x8f412082e69097 0xdec2878411154f))))))) (q (q (q (q (q (q (w 0x46c08f81508a1f 0x18ec58a87ae962f 0x2c6e14687fa9633 0x9d61a6827513b5) (w 0x2c763e583630d75 0x2c7e35f83630f9d 0x70a590c1bd113d 0x5ec464405980b2)) (q (w 0x57c0db81bd0386 0x1c9c077884e9647 0x91c0ff873906ce 0xd5c50f8965082e) (w 0x197c39c472f8e5e 0x1aa4397872b06e6 0x154c1048065006a 0x1640e340358de2))) (q (q (w 0x8ec4d0886e80b3 0x197e0c881c680cb 0x180223ec47d150d 0x1f6444a800f0022) (w 0x5d444f472f8406 0x275e4eb8750909f 0x105a50fc45f0e99 0xdfc32a4b25926e)) (q (w 0x1d2c1fd89610e86 0x3744484b279112 0x2d41d34b2981b2 0x12fe21d84be874f) (w 0x279252ac0ef14a9 0x6fc58a49e583fa 0x37e06f8b28837f 0x1842493c55b124d)))) (q (q (q (w 0x15642db46118022 0x2c562ad89208b6f 0x28da2e5c3f70b95 0x58c25d4b2981ba) (w 0x2a2e5638a8a8977 0x29d231cc3f90c71 0xfe414f4a7584f2 0x202e11f880a853f)) (q (w 0x2b92061c8890185 0x8d417d4ac78ac6 0x5b6122816c85f7 0x82a137c56304dd) (w 0x52c2ce420b87f2 0x212e21c884a8b3b 0x11f2438c14310e1 0x157c419447d82be))) (q (q (w 0x26162ac89849067 0x72337c5630cdd 0x10c439a401d87ea 0x19ae219866a8e6b) (w 0x2b0a232c43108c9 0x157c4714ac38056 0x17462b185d091c7 0x188a161c55b0585)) (q (w 0xfd453f462387ee 0x2b1e1fa8ac694ff 0x21ca150c55f0541 0x58c50048738a4e) (w 0x19be1fa866e9403 0x28d24c5c3f91315 0x15645314a358aba 0x2a8e3b28aa294c7))))) (q (q (q (q (w 0x20f2433c02910cd 0x238a41ec62309ee 0x2b963aa874d08be 0x22ba595c1af1595) (w 0x188c1a18a9b018e 0x155415d85db0bda 0x2ba425987568bb7 0x235428c889f09ee)) (q (w 0xd42a986f10c66 0x144c117874b0e3e 0x28fc27e8b08915f 0x14c43a282f10782) (w 0x2bfc3ab89e70846 0x1b242a68227071e 0x130c1018997113e 0x25c3a585550aa6))) (q (q (w 0x1d34125833309b6 0x1cc54985db04a2 0x82438f8741006a 0x12542114a3f845e) (w 0x1d4423884d308a2 0x924128874d147e 0x1d0403980350bb6 0x136c117871f1526)) (q (w 0xe042a644958412 0x8bc38f84950e86 0x1bc446a884e892b 0x1d44471845d08b2) (w 0x924128874d115e 0x1d5411187430bb6 0x193c3a58035092a 0x824549874100e6)))) (q (q (q (w 0x1aaa24ac22f0e3e 0x154c20681450de2 0x1fc34380350aaa 0x245a2edc22f0e3e) (w 0x2ba43ab8b151126 0x14ac29187450e9e 0x6f440448938a5a 0x2ba41038a8b0a9a)) (q (w 0x1bc4449852b0ea2 0x176c3a384950ea6 0x1984117871f0106 0x3ca24ac2090c06) (w 0x88c0e386f1005e 0xbe09d8139015a 0x12542edc22f0e3e 0x6540c78458892b))) (q (q (w 0x1d0c128874d0492 0x22c42aa82bb0446 0x9da404c22f092a 0x1d4c3a2810b05e2) (w 0x12843a7852b0a62 0x2c0c3ab8751146a 0x265c0de82270d92 0x9443a688091516)) (q (w 0x88c3558743028a 0x1a1c15d80350de2 0x1554039871f00fe 0x8243a084951162) (w 0x9de11787470bb6 0x2642404c5250ead 0x24ec2a6489385d6 0xeb457483cf040e)))))) (q (q (q (q (q (w 0xd044498a9b0a62 0xd406380ad0162 0x17a43a486eb0e96 0x25c129824b0de2) (w 0xaec15c82851526 0x1254458855500e6 0x1d0c13b802f0e82 0x8bc38f82090446)) (q (w 0x224c1dd888c84ef 0x46c36487451322 0x25c13b81370222 0xaec15c824b04a6) (w 0x1cc3a08a930e86 0x1c7c2aa802f0446 0x8bc10487490dd6 0xbe24a85f51162))) (q (q (w 0x2c8213bc0071425 0x1d4426a84d7032a 0x1d0403f8687059a 0x1d2c01782bf0bb6) (w 0x282a017c22f0e3e 0x135421c81bd113e 0xbc0fd822f89ae 0x154c1f64495857e)) (q (w 0xb2c35143ed8aaa 0xb2c367454d8f3a 0x7ec44f45db8cfe 0x22be11d88e69127) (w 0x111a473c93b082d 0x108248bc61704a2 0x5c14f84490c2a 0x180c45885e90c2e)))) (q (q (q (w 0x15542a984071136 0x284e15282948843 0x1ee251fc11b09d9 0x1f2434c86db10e2) (w 0x10843e74b038fd6 0x230417882510e26 0x17b414f4421846a 0x26ac2fc87c90f9e)) (q (w 0x15542a98421073e 0x10860fd8a0a853f 0x181c40989f70a35 0x6f44d88739081a) (w 0x154c37881ff0842 0x125401780350aaa 0x17e61128420892b 0x230621c843b09a5))) (q (q (w 0x29840bd81ff0905 0x6dc0de81c309a6 0x26ae460889f005e 0x27de3ce82510fe5) (w 0x26ae01781fb1355 0x26ac01785f90929 0x259c16e8634892b 0x88c0fd81ff045e)) (q (w 0x26ac01785530de2 0x8bc24a872a845f 0x9841a9422f9356 0x6dc4418a00892b) (w 0x22bc24149ab837a 0x22be08884ec8907 0xba530c1df03f1 0x126c2114b0983fe))))) (q (q (q (q (w 0x114c2e184848937 0x170e0728152890b 0x9cc44980830e09 0x1640e3802f1592) (w 0x117c4bc83429643 0x25e62aa855304a2 0x27b2596c10b0741 0x117c40349ed875e)) (q (w 0x44c09c4b2f8fe6 0x542599c0811663 0x2cd609b813b00ae 0x105420b854b102d) (w 0x152e50b896705ce 0x1e843c6891711c5 0x1f3440787c90fa2 0x46c0b380350a96))) (q (q (w 0x88c59a81370222 0x5c40bc817b0de2 0x4ec03f822f1612 0x152e0178b2103ee) (w 0x1e7c11382251565 0x89437248178df2 0x227c0a083b5044e 0x9443c886af0f16)) (q (w 0x111c203840d102e 0x238c32c861710d2 0x15542a9845f0a36 0x1e5c47987aa888f) (w 0x23cc3cd48178aaa 0x155440b84471626 0x152c0b380350412 0x88c59a81370236)))) (q (q (q (w 0x2c240b881790de2 0x7dc09d8073045e 0x1f9240bcb21005e 0x89c44987dd088e) (w 0x22c43018407119e 0xd42aa8553102e 0x46c2a583fd02ce 0x88c59a81370222)) (q (w 0x2c240b881790de2 0x2c8401781f7045e 0x21c4295829e888f 0x2c0c34c8141076e) (w 0x1e9c3c987b90db6 0x59c01a84470d72 0x4142a583fd012e 0x2cd409b81110236))) (q (q (w 0x5e40bd86f10446 0x2c840fb813b00fe 0x1fc09d429f805e 0x1e6c16686a1088f) (w 0x154c414454b8ffe 0x285c4b38a1c902f 0x1fc0dd80909053 0x1f34165869d10e3)) (q (w 0x1f743cb80111052 0x20a43c64893857e 0x20a43d049178f22 0x245e48b82510f4a) (w 0x1e4434688710021 0x205c48b82c905a6 0xd459a889308be 0x88c15f817902ce)))))))) (q (q (q (q (q (q (q (w 0x2c840fb81710a96 0x8bc584829f005e 0x20a416487c88a97 0x152c44987d50f26) (w 0x7dc11186f1166a 0x2c24117829f057e 0x2c840bd817902e2 0xb9c2084171805e)) (q (w 0xa7e11e82410642 0x5c429c822f0185 0xebc37386e8845f 0x259c31a8ad912e2) (w 0x8bc2fc86f10446 0xbc01a85530a72 0xd658481710e72 0xd439d82270841))) (q (q (w 0x1a4a017c171005e 0x117c4014035948a 0x117c3fc41718fde 0x44499422f8fd6) (w 0x3c00885e48a97 0x116a2fcc7e50016 0x2044a14635954a 0x205e040813a8dd3)) (q (w 0x1504414c66b0a85 0x1eb427b87b090e3 0x245e14684929127 0x2a32270c2f109c1) (w 0x24da50bc373078e 0x13dc3f44a1d87be 0x2a0a522c7e50fc2 0x442f2887709ee)))) (q (q (q (w 0x2a36522800b001e 0x2c007801102ad 0x5ec2424aa5886e 0x2c2600881509607) (w 0x2c4e34f82cd0f31 0x2c8640084f70ff9 0x2cd637183c10f81 0x2cde37083c10f7d)) (q (w 0x1d522c3c5870cd9 0x2c1c3a14b3989ee 0x2cee22f8516960f 0x17a0d9c1b30b39) (w 0x4a409380b90176 0x15542a9831080bf 0x49e2418a868173 0x16da094c55914d5))) (q (q (w 0x272188c40910ae 0x6a44e3409d84a2 0xd9c06886408907 0x215e0eb81ee8c83) (w 0x105a535c4171111 0x24dc1a64b3d8702 0x9c41d286b10d6e 0x1adc1e783cd048e)) (q (w 0x1abc1fd89631112 0x258c1e7893714d6 0xfec35888890d6e 0x3b450d4b3f8d5e) (w 0x443534a1b8666 0x1adc00586b7001e 0x3c00586009683 0x54a5a1c7d90022))))) (q (q (q (q (w 0x1bd25a2c0110016 0x1e44008800f0016 0x140178720968f 0x1e3414687b28e43) (w 0x2d2e460889e9693 0x70a505c2031416 0x2d3e0b38b4d832e 0x282a49ec93d13a9)) (q (w 0xedc37e4a0b844e 0x21e25a8c5d510f2 0x2d4e00780110016 0x2d562ea81430025) (w 0x2d5e0a181410cf9 0x28ea5acc561104d 0x6bc0e24a3b805e 0x2d6e0c280070056))) (q (q (w 0x21463a788510e81 0x4a2a4c54909a5 0x1f1c5a94b5d801e 0x4400585b896a7) (w 0x2d863ea8b5f801e 0x2212541c0111505 0x19da442c27104f2 0x273a5b1c02f0ab6)) (q (w 0xca428849cf805e 0x288e1788a228653 0xfa5b2c4ff02b1 0x40c045c27d0116) (w 0x36409d8137014e 0x10f421c8520814f 0x94414687ea887b 0x2be25b3c2bb0572)))) (q (q (q (w 0x1d6a2a2c4130a8a 0x71257cc02f042a 0x194c1d04b6980fe 0x26e4335864c8ca7) (w 0xf6c3d5824704c6 0x1fc4ef84d3075e 0x296443081ad014a 0x1dd409b81390052)) (q (w 0x82401786f70f4a 0x6b62ac8187093e 0x1712326c8310a2d 0xf0c2e346f78786) (w 0xdbc4da4831878a 0x1bde1e286f6936b 0x4e25b5c1111145 0x18a42474b6d80fe))) (q (q (w 0x22e645c84e296df 0x257a520ca410c69 0x5041f6495f8226 0x12845b78b6287db) (w 0x12f625e855696e3 0x2dce20983db15b5 0x26f44d08b75882e 0x2de602e886096ef)) (q (w 0x21822e7c0d90b9d 0x2dee0418081153a 0x2b40e28adf16f1 0x150c24583a096f3) (w 0x27c64f8895c8917 0x1be25bec2250df1 0x271a5bfc2250402 0x70a573c17515ce)))))) (q (q (q (q (q (w 0x24341164b8182ce 0x67a5c2cb7f1707 0x6dc5c0419f8b3e 0x27ca2cfc22d03da) (w 0x22243d082d3078e 0x1ebc58c8b58970f 0x2e1a5acc7a11112 0x2a9c41b4b878ab6)) (q (w 0xebc20a8413075a 0x1e841658b589713 0x20740d6894c96b3 0x4c41d783d312d2) (w 0x259c09b806f014a 0x21840888b59035b 0x20c2ac868f0f12 0x1640e387af00fe))) (q (q (w 0x63c1018aad032a 0x25360178b7d044a 0x16b45bd89690aad 0x14e40178b850b3e) (w 0x2dfc3ae87ad03ae 0x2dee10287af0ab2 0x198415c8b1511c9 0xe842fd85f510d6)) (q (w 0x1cc3c48969051a 0x25ec0de890d0782 0x2ba45be86f90da2 0x14b4295879f0f52) (w 0x2e2458a48e58eba 0x14c409b87a90162 0x1eac3cf8105170e 0x1b14107868f10c2)))) (q (q (q (w 0x1fc041808110a6 0x23542d8889d1596 0x16a40db81bd121a 0x25342cf86d1045a) (w 0x23943d68b7b03ae 0x14e43a1802f0f4a 0x6b43d040b18eba 0x1a3c43081450222)) (q (w 0x1ebc03f80830ab2 0x2ab40ca8059038e 0x2df4112818f0406 0x1a3a0d6c6b1005e) (w 0x8b409f890d00fe 0x6b635881ad0da2 0x21842ab8a9d110d 0x2042d685590f12))) (q (q (w 0x2e142cf87af0106 0x14e40178b7f040a 0x1eb40eb81ad0eba 0x1d0c3ae80b111ca) (w 0x2b6c20b40b18a72 0x1e245ac868e835b 0x221e23a84b28b3f 0x135a472c02f1039)) (q (w 0x26da141c28304fa 0x2c64411494d8056 0x2d661db888c936f 0x29445bdc38b0825) (w 0x2de65bc813896ff 0x4ea4dbc889136d 0x10544444b7996f2 0x243e017890e970b))))) (q (q (q (q (w 0x104c20a838d15b5 0x2e2e52c81229713 0x2ba25c6c1d7139d 0x167a259c1950966) (w 0xbc5bc820100fe 0x5043ae82270df2 0x89c37c82010d62 0x2c43d882290da2)) (q (w 0x157c59d459f8f42 0x259c56b81c696f3 0x1be4100818f0966 0x167c4b88415044e) (w 0x12f25c7c0b10f62 0x25a40178aad032e 0x1be425987ab0abe 0xf444bd87af044e))) (q (q (w 0x1ec42cf83e10eba 0x1be22cfcb8f0162 0x1ec42cf82270406 0x89c37c40b18162) (w 0x233415782468b3f 0x22ac0f6497b89aa 0xdbc20341ed805e 0x242601789089157)) (q (w 0x24ea5c7c93b10dd 0x2e4620a841707be 0x1052058c0b10e4d 0xc9c4bd4b9385c6) (w 0x2e56212863492f7 0x139a16dc2db05c1 0x16448c42e1883a 0x11fe23f82469233)))) (q (q (q (w 0xb645cbc93b0825 0xb7c43f4b99882a 0x21525cdc6851732 0x7ec2cf4b9d85be) (w 0x13dc372459f8162 0x7725d0c6e1173f 0xed43e041dd8a3a 0xbc4272451d900e)) (q (w 0xd84165879a9747 0x1ffa5d2c4090816 0x8d41a24a25944a 0x27c0ee4ba78462) (w 0x6f442941dd829a 0x10241b086a09753 0x176c26c4ba5974a 0x153426c4bab8dc6))) (q (q (w 0x2e945d583c7100e 0x1a34164869c89b3 0x9445a34ab19562 0xf1c39680b8974b) (w 0x1cb62ad87cc8173 0x10341da82cb0f15 0x3c5a24bab8812 0x2a0e3f08a82968b)) (q (w 0x2eb635183b50d21 0x8d43bb898b0efd 0x1e2c08586ce975f 0x10d421885149763) (w 0x2c0088b5c9767 0x22ae16388aa96bb 0x6261d08189073d 0x2ed6193832f0205))))))) (q (q (q (q (q (q (w 0x1e5a224c2510891 0x4c25dbc7950942 0x442ea4bb9880a 0x174a5ddc00f0016) (w 0x2ef6007800b0022 0x2efe0eb82f109cd 0x1ed437d87771059 0x1f6c3c0882c9783)) (q (w 0x6f45434bc38e1e 0xed43dd4bc589a6 0x18e43a64bc78ff6 0x43408785689793) (w 0x2f2e17685bc821b 0x1fe25e6c1bd09a5 0x2f3e3fd87f51416 0x1d9c3b58b3b0edd))) (q (q (w 0x158c2ae880097a3 0x2f5610a872097a7 0x44007800b0df9 0x2ef63ee8bbc97af) (w 0x1e6a5ecc2510fd9 0x2f5a5edc6af06e6 0xdcc3b74bd78f6e 0x1a841b9867c97bb)) (q (w 0x10242058bdb0596 0x2d7634b8b5c97bf 0x2d5c35281450cfd 0x2d040a08bba96af) (w 0x1b0c1b9880697c3 0x2f765ee86ac97c7 0x15325f2c3c70dc5 0x2f9e2068409076a)))) (q (q (q (w 0x2fa640083c70dbd 0x2fae5ef83b517c5 0x2fb636183630f61 0x2f9a5f2cbe5100d) (w 0xb244084be797d6 0xff4204840b17b6 0x1abc0a086ce97b7 0x1acc1da86c297d7)) (q (w 0x2a0a5f7cbad028a 0x50436f4bf1930a 0x50436c4bf38d7a 0x1e4a5f0cbe11682) (w 0x1e6c346879713fa 0x2edc2a149fd8d5e 0x224c2a04bf58f3a 0x209a5fbc7b10f5e))) (q (q (w 0x175c5d54bf98592 0x2f7c5f38bad0f86 0x1c745f885f88baf 0x2f9e112800e9757) (w 0x2fc63cc82cb0d3d 0x1eac3d388931065 0x1ff25fdc7af1632 0xec25fec801130a)) (q (w 0x11421d8c0c70492 0x2ff43ff4bff8872 0x1a74533881a97fb 0x2c22415c6a11056) (w 0x1312584c00f0016 0x2af43af4c0188be 0x57c23a8a86957b 0xc41a5897e9807))))) (q (q (q (q (w 0x301622f862a92ff 0x1ff43fa8b2100c5 0x27be25089ee980f 0x1fbc3f584f714d1) (w 0x2702534c7ed0fe6 0x1b645dd4c098942 0x20ac1698be89777 0x20743278987104e)) (q (w 0x1b445c387b085a7 0xb4c1b0868f0f56 0x176a169c51307fa 0x209c2a6c54d078e) (w 0xf1c21545db930e 0x2d5c2ed8bdf17c6 0x1eaa2edc81d0c06 0x1ea2415c6bd06c6))) (q (q (w 0xd8c3ae4b1d963a 0xd8c3684b878d5a 0x1e44a14bdf8d4a 0x302e0758a3697d3) (w 0x2b02606c4f71065 0x19bc5f54ac19132 0x303e4c38beb97e6 0x21222bc4f108ad)) (q (w 0x15c09144f180ae 0x24413e80409823 0xbc2624041811a 0x21ec2e98c1388be) (w 0x285a60ac5b90bca 0x1db43b786cb09ee 0x305e01786ad0ee2 0x1b8c4018a090f81)))) (q (q (q (w 0x4ea60cc76f100e 0x3bc278c13709e2 0xbc5628c169837 0x8e011808a958b) (w 0x83a045c0e11435 0xbc108420f805e 0x84e01782128423 0x1b12106c02f0419)) (q (w 0x10f443946c5805e 0x286e11f8aec90e7 0x163a479c3fb11e5 0xfc45ac458f87f2) (w 0x8ae121822a87e3 0x22aa4dac3f51369 0x230446448ab8ac2 0x165e11f85969193))) (q (q (w 0x285a14fc31f053d 0xbc3294a178282 0x29e00480a68ca7 0x254a1fbc3f716cd) (w 0xbc25e4953829a 0x28260178a08897b 0x1772145c15f0515 0xfcc26c45dd87f2)) (q (w 0x17e09f805e87e7 0x19226cc55517a9 0xbc42b4065847e 0x26d62b089b490af) (w 0x2bda1fac3f51155 0x9e42cb48ab87f2 0x20f62ac883c8b2f 0x25ea05bc55b016d)))))) (q (q (q (q (q (w 0xfe40c4497b9182 0x2761fd809c8313 0x29ca571c23d15c5 0x170a539cbbb17c2) (w 0x301c3f645c381d6 0x188c3ba4aed8ffe 0x14323bac2310f06 0x2d12286c867005a)) (q (w 0x5143564af78372 0x2aac3594b598d12 0x2d9e1b386c29557 0xe525eac95f10f1) (w 0xb9c603c41713ea 0x2c143ae4c1792ce 0x4a401786e7183b 0x2c1455586a48dcf))) (q (q (w 0x22b2555c4f706ce 0x42c3724c1f805e 0x1d7c1e086ca9843 0xbc460f888c9847) (w 0x307e3e08b350ede 0x1be401783671045 0x2a8c5a08a8d0bf2 0x2a865508c14984b)) (q (w 0x201a60ac1bb0081 0x308a60fc6e3183e 0x2aac3738823005e 0x261459746e789ee) (w 0x7ec6124aab898a 0x309e10d8a82984b 0x105a614c2250bf1 0xe345284c2b9342)))) (q (q (q (w 0x9443dc4c2d8826 0x30c61a185cb185f 0x150a619c2cd11e5 0x203c2624c358796) (w 0x24744d341bf837e 0xf2c2e2491d882e 0xd9c35d45c582b2 0x4455049a78f52)) (q (w 0x2a8637c800b001e 0x2eea61bc8e91035 0x2a3438e8b41142e 0x1f3460687c8942f) (w 0x1d82606c7d30f9e 0x5c261cc75d06c2 0x1ae261dc4c51556 0x1ec261ec7a706ce))) (q (q (w 0x16dc3614b6796ce 0x2e43654c3f8d7e 0x1db43b587610d12 0x2d8205cc02f0ee2) (w 0x14fc33388131036 0x2ef45a084a106ce 0x2d0c37c8a8d0e3a 0x13dc61b481b8436)) (q (w 0x1dac3b384a1160a 0x1da43ae87710eda 0x28ae5158720986f 0x2b160178ac50ec1) (w 0xfa093c1271191 0xf045d0403f8506 0x14fc54485430a7e 0x17e450b8baa8507))))) (q (q (q (q (w 0x2c6410d81fb16a6 0x6542424a1783fa 0x5ec2118ad31513 0x87450b4ba18a66) (w 0x30345ab82d2942f 0x2f9449040b98172 0x30ec3e888070ff2 0xb4e40e8bfd0cc2)) (q (w 0x2e658c807f0171 0x14c405c8c1f1005 0x2b145fd82d3121a 0x7f40db88831632) (w 0x7f461240b9845a 0x285c05c822505a7 0x14cc40d40b98186 0x7ec21085f91742))) (q (q (w 0x1b9a061c21b03fa 0x1dc43b68c370a62 0x2ff2210c02f0eba 0xd9c61f46e79876) (w 0x104c1d789bf17ee 0x108621086e706ae 0x10544b88ad71219 0x1fe458a83af12ce)) (q (w 0x307c40e86610a62 0x201c3ff876f005e 0x89421088030f5e 0x30c39080b905a6) (w 0x126c0e140b983fa 0x2e4581817b05a7 0x2e6061872103f6 0x30e0fd8b4b1455)))) (q (q (q (w 0x58c10d8b230e41 0x2c5205cc0b90186 0x2d9c1ab862b031a 0x636600845f134e) (w 0x10863e983610f61 0x18143aec89d1629 0x14b43af83b50812 0x132240dc52b0ed2)) (q (w 0x22742b98b1513da 0x128428d86510cae 0x1dc43b7888388be 0x14ac3b48c1d0ed6) (w 0x2a8a490c02f0ece 0x7ec3658a17844a 0x24843b0881b0282 0x3074356876b0ee2))) (q (q (w 0x206e05c852f005e 0x70c0fd81b71545 0x1c84017881b02f6 0x56240dc0b90a5e) (w 0x261c37b8aa10362 0x11a4383877d0faa 0x30040df850308d6 0x2ecc0fd89b70a36)) (q (w 0x56658c881d0c9e 0x1f44306852d0f81 0x206c05c852f02b2 0x30043f941599632) (w 0x206c0ac8921900e 0x14b43de41599632 0x56440087cd0c1a 0x56658c881b0172))))))))) (q (q (q (q (q (q (q (q (w 0x1fc6058c1514e5 0x1f424dbcb5703f6 0x89455041bf837e 0x3004562c7d514e7) (w 0x30a2591cb1903f6 0x26dc5918b6783f6 0x20743018721037e 0x2e429789211632)) (q (w 0x6fe0ac8b191036 0x7ec490c2251779 0x5640df87cd17e6 0x150c0d885c482b3) (w 0x1f5436d866b1542 0x140c28087070efa 0x1464600846b08d2 0x193c5d981fb0a36))) (q (q (w 0x2e4297881d0cc2 0x14b459a41bf9036 0x1fe425085c58a86 0x6fc0c68c3c8efb) (w 0x2074330852b0efa 0x6fe0ac80b91036 0x6fc403818d0fe5 0x2e440e86610a56)) (q (w 0x2b120c6c1591036 0xafc31541bf83f6 0x30041ab89a7082e 0x29ca0dfc1bf08be) (w 0x269e3f2877d83f6 0x1b0c59783670989 0x6344d381bf0f62 0x206c05c852f0a56)))) (q (q (q (w 0x129c61a415982b2 0x140c28081b108ca 0x7ec4a08aa10a36 0x2074330864f0dbe) (w 0x1f743c0870f1036 0x14ac3fa87ed1002 0x1af41b380b90a5e 0x1df40ac87ab0ffe)) (q (w 0x2e429781590fba 0x63602c8a8482b3 0x7f40ac41bf82f6 0x14bc390852b037e) (w 0x2c4444f41598172 0x24623bec8c103f6 0x1df439041918322 0x56605c81590a5e))) (q (q (w 0x6bc2e18a61153d 0x1c840bd81c300b2 0x2e429581590a5e 0x1f7460487d88173) (w 0x29d41238a450fd2 0x104c1d783db07a6 0x120acc965082e 0x19322e1c0b90446)) (q (w 0x1f443e984f7101e 0xc32326c7cf0f9a 0x22644918121053e 0x193409d81370ada) (w 0x176c05c80ef0446 0x15b409b8ac1022a 0x176e05c80ef0446 0x2a3428b845f16c1))))) (q (q (q (q (w 0x14bc2ed477d977a 0x13dc4cc45db83fa 0x1db43b587690ece 0x1932407c02f0ee2) (w 0x13241b982bf082e 0x18c427b89ef0d7e 0x193c28b86e706ae 0x924508464d903a)) (q (w 0x20143fd841d13c2 0x7f405c845f0c9a 0x1b9c1ab86750c32 0x29a2326c5db101e) (w 0x270240dc81d0cc2 0x119436f84a70796 0x145c1b681d302b2 0x1af4576876b1022))) (q (q (w 0x1e044008b210fea 0x206c32687fd0e1e 0x23dc1ab877d0362 0x20744dc86e70c9e) (w 0x7f42ed80b9101e 0x13fc416415983f6 0x150c29f829b0636 0x1c5c231846103a7)) (q (w 0x107425087e30f0a 0x18a447286610362 0x2e04222436d96c6 0x18a4247819706da) (w 0x2d8c250841d0c36 0x1dbc3fc87390bf2 0x200c40387ff0fe2 0x5662ed81fb02b2)))) (q (q (q (w 0xdb62a1852d1845 0x150c1e0852d0f71 0x7d60fa8350888b 0x12840ac822506d9) (w 0xdb62ed81fb1546 0xd5c1b984170ec1 0x204c264851b057e 0xdb433486670ae6)) (q (w 0x117c0fe85db0d5a 0x8945a9436d8942 0x2c5446783ff08c7 0xd5c15f852d082e) (w 0x2074600862b0cc2 0x7ec0ac836d005e 0x73c279436d88be 0x1b7417f86c5039f))) (q (q (w 0x2594209822507de 0x1f2c27a852d0f76 0x193c1ab83730a2e 0x155c40e8c010aee) (w 0x1da435d8b43005e 0x176c21380b906da 0x117c0fd81fd02b2 0xfbc17f81f486db)) (q (w 0x14b44b28413044a 0x2f8c28b87d309ea 0x2074600864f06ae 0xdb43b8871d005e) (w 0x176c21380b908be 0x7d60fd81fd02b2 0x111436d822516bd 0xbc250881d0cc2)))))) (q (q (q (q (q (w 0x1fcc3ea87670fd6 0x7ec0ac85db03ea 0x42c24584bc83eb 0x200429687bd0782) (w 0x22dc40e86610fea 0x1b7a1b6c02f1372 0x1dac5de836d044a 0x5642ed81fb03ea)) (q (w 0x19845b385c483eb 0x12843b7802f103a 0x7d440387ff0ff2 0x20720acc5db02b2) (w 0x13dc5e8864f0446 0x230c3c941f58eda 0xd4c1428249057a 0x1cc0b381f7093a))) (q (q (w 0x6940e281c3037a 0x2d8c435861b0e42 0x1df437383570852 0x7d4017881d0c9e) (w 0x7ec2ed80b902b2 0x104c1d7812883ef 0xd5c0fb88110ffa 0x2e40fa802f0dce)) (q (w 0x2cb205cc5db03fa 0x14c424e87c3050a 0x104c46883af036e 0x2f8c45b87d3082e) (w 0xbc55589b906ae 0x1dc4372871d100a 0x176c21480b91002 0x7d60fd81fd02b2)))) (q (q (q (w 0xdfc56c8885082d 0x56429581f483ef 0x7ec112877c83eb 0x2e43b888e50c9e) (w 0x56429581f50bb6 0x5642988c188173 0x207433085570aee 0x1dbc01789b9116e)) (q (w 0x2e45b380b90bb6 0x24d205cc1590a56 0x56616c8adb126e 0x15c0048abf10cd) (w 0x113c19484f283eb 0x9cc23c81df06aa 0x15c0fa88a7060e 0x77e07781370276))) (q (q (w 0x97457f845703f1 0x229c433870d02fe 0x22bc09b81130276 0xb4c58141f581de) (w 0x170c05c817b03f6 0x109429781be850b 0x170c0fd8b03050a 0x7d40ef40b98172)) (q (w 0x7d61ab867a837f 0x91a142c3c10b6d 0xb4e1e683cf1436 0x7ec46481bd0185) (w 0x6dc44f42d98172 0xb640bd81c303f6 0x2e605c85c31182 0xdb639082d98a52))))) (q (q (q (q (w 0x17e45b083671825 0x2d0437c8aa3177a 0x2e40fe81fb044e 0xd843e643ff85b2) (w 0x1dba222c7ff0f56 0x304c5de44579872 0x7ec5518b610bf2 0x119605c82d9044e)) (q (w 0x17e41b981fd1681 0x119411381fb0e02 0xc32232c0b90a72 0x104c07483d107b2) (w 0x9241ab8353069a 0x2a0c20e89e1098a 0x19d430c845f1686 0x22aa074caa3005e))) (q (q (w 0x148c07445c38216 0x89c0fd8b610bf2 0x2e41ff852505b2 0x89c5de40e988ca) (w 0x3a605c80e903f6 0x2e407484bb0185 0x108c0fd8b0281d3 0x3a4292836d0a46)) (q (w 0x89c44f40e98172 0x15240fd843906da 0x6aa074c0b901d2 0xb2447942d980f6) (w 0xffe4af85d286db 0x119608c81150ba9 0x12ee08d8a55114d 0xca22e2c65d0b1d)))) (q (q (q (w 0x17922edc4f30a46 0x9443cc464d92be 0x8f418f84948cbb 0xbc4170431f861a) (w 0xd0c32e87ee85c3 0xc7c49244958b96 0x19761988246863f 0x12ea334c4b71401)) (q (w 0x2f2a25dc333023e 0x20c4b6471785ea 0x2bb2075c0eb0276 0x1ce62a88b2111f2) (w 0x20c0f181211091 0x5e6078800902f2 0x60c49583ab1091 0x5e4078800903c6))) (q (q (w 0x5e6296853501d6 0x974181842308b5 0x3ac0bc817f1202 0xbfc12d41798a62) (w 0x222449b89d506a6 0x3ac078813a82ff 0x1ee41fc87928307 0x8ec54b804483c7)) (q (w 0x11607580f102fe 0x60c12dc0090a19 0x3ac0788179008a 0x1e5a022c1791296) (w 0x1a42075c7bd07f2 0xfe453740f187f2 0x3bc4b44179925e 0x205c4a441838a5a))))))) (q (q (q (q (q (q (w 0x249418388a709de 0x11429689690306 0x92417489dc8307 0x204c4f08a190a2a) (w 0x198433386170ce2 0xa8422f841d0aa2 0x1f643f48a450fca 0x14363ea87dd0fc2)) (q (w 0x1e6a333c3810879 0x4da3bec7af07f6 0x25ba25dc0ef0976 0x1f560228a3f1286) (w 0x25bc3ea808112d9 0x12ec02287d5947e 0x165c17344bb808a 0xc7c05a84ec901f))) (q (q (w 0x12ec4b480ef124a 0x19720c1c0450306 0x134218fc37906fe 0x1d7a276c4390876) (w 0x1e7232ec75b07f2 0x150a40bc7c307f2 0x206e3c586cf0782 0x222443f85471479)) (q (w 0x15e65ff85788a8f 0x1f5602287d512d1 0xc0e1818347148d 0xd1e1fc82cd0d21) (w 0x206a078c0f10d19 0x2474561468d976e 0xac4453827302ee 0xe0c49b83a700ae)))) (q (q (q (w 0x222420b81370276 0x12ec077894b008a 0x5de5c281830faa 0x21fc453856d037d) (w 0x4ec1c0837f00ae 0x22240bb8417026e 0x12ec077894b008a 0x6fe5c281830faa)) (q (w 0x4ec05a805712b1 0xfe4369481b826e 0x13b4494482d8d9e 0x21260df88890faa) (w 0xd4c277844d03f1 0xf7c0ef41f986a2 0x135c4ce81f9126e 0x21242a381770a5e))) (q (q (w 0x222427687d501de 0x25620bbc1bf0306 0x306c02b817b04e6 0xde456d81370276) (w 0x3bc0bb80451112 0x206a0c1c94b0306 0x104c4444045808a 0x25a40c18412837f)) (q (w 0x24b20c1c4bb1112 0x252c4b480ef008a 0x1160bb81830976 0x91a0bbc0c710ad) (w 0x60e1c0837f0fca 0x77e2a883570a31 0x22d20fcc81f10ad 0x3b451b42738002))))) (q (q (q (q (w 0x13b6088895a8977 0x13be089806912b5 0x97409d802b08b1 0x2c9c3a0454781da) (w 0x143432a47d5808a 0x31c1a589eb0e12 0x14b41d48423026e 0xebc1ab85550aa2)) (q (w 0xde41e7818307a2 0x28b20c1c5311112 0x5e440b83af06ae 0x60c4aa894b10fe) (w 0x22245c285510faa 0x19561fc87ba8a1b 0x3ac5db87098942 0x15442b8851a9037))) (q (q (w 0x15445d787728ae3 0x10d4478481f8aaa 0x31c0f881490ae2 0x1554003804309e2) (w 0x146c32d85ad0b0a 0xfe437d45718aa2 0x160c44e88f10d1a 0x59c0f885ab0b52)) (q (w 0x1544218845d08b2 0x247a22cc82d0aaa 0x15c432d81c90b5a 0x16162aa85510a36) (w 0x212622f845903c5 0x4ec063834b0b0a 0xa5c1ab805d00ae 0x20b4444894b126e)))) (q (q (q (w 0x10c07880eb103e 0xd2c42485708b0b 0x161409b8591018e 0x24dc14b83570086) (w 0x207c41688891296 0x14f22b8c0f101d6 0x194444e868d0e12 0x161607585510a32)) (q (w 0x52c0a681ed0ddd 0x150c2c3805e829b 0x15440b7814d0cd6 0x198c2c0405f886a) (w 0x17c00182730cd6 0x11ac23488810b26 0xe28084350aa2 0xfe41a3861d0f75))) (q (q (w 0x195c44e85730d1a 0x3ac2a8851b0ca2 0x4dc082800280bf 0x78c2a3895901ce) (w 0x15c402f845d08be 0x252c49b829701e2 0x3ac40f882d1112 0x253a001c3570b0a)) (q (w 0x12ec4ac80e7088e 0x14bc4bd800312a2 0xe0c59f83af0a1a 0xac443f881712aa) (w 0x22244a5893707be 0x5365c287d50306 0x53429581791459 0x25541d783570aa2)))))) (q (q (q (q (q (w 0x22244a5887f102e 0x5365c287d50306 0x60e39a8b150e15 0x29aa0f6c6550f29) (w 0x23ac382414d829a 0x14360708446868f 0x25a42b8c93f0829 0x536444814d12d6)) (q (w 0x1e722b8c96b0ae1 0xd9c357458187f6 0x11ee073847a8b0b 0x161e0a8815b0909) (w 0xfe63cc83f90f7d 0x25a42c9c37f082d 0x5fa30ec889029a 0x5fe11f823b01da))) (q (q (w 0x164e0a685931111 0x1e622c0c5810f61 0x187232ac7ad07f6 0x14c44ba46638a5a) (w 0x127c26889770542 0x77c328889d0a7a 0xebc331865509ee 0x1544535897104fe)) (q (w 0x1df430e814d1112 0x22244b985930b02 0x2c020a6c61d029a 0x77e07c80fb0176) (w 0x1143a183fb0e81 0x1abc1fd86b08a7b 0x105c1c089688b27 0x15c230ec14d1112)))) (q (q (q (w 0x53420b838f0702 0x7ca0a6c61d1112 0x7240b3844f039e 0x47402e85370cba) (w 0x25842c88081020a 0x276c196887f008a 0x39c4ac80c7069a 0x24f41238321125a)) (q (w 0x252c444840f12d2 0x73e4a7814d0552 0x2042918b3103ed 0x5fc23d8959129e) (w 0x103c4b481cf14ea 0xd320bfc14d1112 0x9ec138852109d2 0x25a44948888839f))) (q (q (w 0x11a45e041f39296 0x7442c181e683ef 0x2f0413985030176 0x16cc0cd81990aca) (w 0x256409b8097020a 0x1144b08969140a 0x79e3bb88810df6 0x2584063834b08b1)) (q (w 0x24dc14b8357008a 0x25a41bc8adb01e2 0x27fc444814d1296 0x16940b281e70086) (w 0x11ac3bb85471102 0xf24218845d08d2 0x494001805f0782 0x24dc14b865d1036))))) (q (q (q (q (w 0x7b41ab88d303c6 0x3ac0228961057e 0x104c1bc8adb01e2 0x5344a5896902fe) (w 0x182c2a340039112 0x13bc4ad811112b2 0xab40f18003105a 0xd5c1bc893711a6)) (q (w 0x222407a852f0826 0x252c4b4814d057e 0x5fc0f980eb12aa 0x104a001c4db03da) (w 0xc4b1805f8706 0x5fc40b89691112 0xd5c47485188007 0xc0bc8551037e))) (q (q (w 0x7cc4aa88171036 0x271c587400382fe 0x3c4427845281e3 0x13c402b8227035e) (w 0xd2c12e813b026e 0x139a078c14d0af2 0x19c442b89e10762 0x107447185a70c2e)) (q (w 0x75c07881e308be 0xde456d85290cba 0x108c1fc841306ae 0x252c4b4814d0a46) (w 0x3ac4aa804512c2 0xc0f6817f03e6 0x3b44ac40039112 0x104a075c96901ce)))) (q (q (q (w 0x222400180f18702 0x13ca001c17f12d2 0x174a0bfc321065a 0x104a0f1c119023a) (w 0x3cc09d41e790ba 0x14b400141ed908e 0xb7449f892883e7 0xd2e0a6888904e7)) (q (w 0xd321d8c0ed1389 0x24fc1d2845984e2 0xe960a68889081e 0xeb412e811f0ba5) (w 0x20dc39c83030af2 0x6fc4b8835706f2 0x1ff43b581d7074a 0x14d41a587510ffe))) (q (q (w 0x108c475814d008a 0xd2e00188890a5a 0xd2c274c8c10fb9 0xeb408f85cc8697) (w 0x1fbc2bc830304ba 0x154440187f71106 0xd5c4b884230986 0x6fc1bc814d106e)) (q (w 0x222400188eb074a 0x12842a888e884bb 0x1802181c5510a32 0x4ec09b8867023e) (w 0x215c27280c705d2 0x196c32785ad0ce2 0x1d3c3b481d70a32 0x1142a884f70606)))))))) (q (q (q (q (q (q (q (w 0xc0e001853511d6 0x1794272c0ed1399 0x13be47583ad023e 0xd261d58349026d) (w 0x20dc12e830309de 0xe940df835706f2 0xd2c001814d1112 0x139443b41f383e6)) (q (w 0xd2447583ad023e 0xe940df8379106e 0xc0a6888903e6 0x9762c8873683e7) (w 0xd1a181c8d50459 0x90c1738be90976 0xd2c26181f3047e 0xc2938003029a))) (q (q (w 0x24fc442859683e7 0xe0421e814d07a2 0xe0400184131112 0x1d6a0f9c88903e6) (w 0x14d405883fb066a 0x1df429e80450b02 0x7cc001852d0caa 0x21ca19ac0030a4e)) (q (w 0x103c1e6893f04f6 0x222419a8003029a 0x2b2a1a3c1f312d6 0xc8c5a38349836e) (w 0x132422e820312da 0xcd415f80450aa2 0x14b421181f3029a 0x16b442b434b8006)))) (q (q (q (w 0x14b432a834b0c7a 0x29444bb853d0006 0x222419a84130716 0x29445db81f312d6) (w 0x3441a384130716 0x25ac2c985810eb6 0x2c41fd83350a7a 0x7ce444804503e6)) (q (w 0x149c0f985350005 0x81419a40038006 0x7ce29580038006 0xcd642b8a43121d) (w 0x16dc33685ad0aee 0x205c1d781f307f2 0x255432e804512c2 0xd2e2988002868f))) (q (q (w 0x4141074347868e 0x1e42d481390b62 0x31c07582e703de 0xc84237892d13d2) (w 0x29d40eb884b048e 0x19740f983f906f6 0x15544b4894b12c2 0xaa4444840f008a)) (q (w 0x80c44f40eb829a 0xd1c29880ea83df 0x41446d40eb8006 0x31c20d8137134a) (w 0x15dc338885709c6 0x146432d864f0b5a 0x75c0df835706f2 0x25540f983f902f2))))) (q (q (q (q (w 0xc0a688890aa2 0x25844a5896901d6 0x25a4078865d008a 0x14cc1a580eb1112) (w 0xe00185250006 0x2adc09180e7149d 0x344ab4045825a 0x171445540eb80ba)) (q (w 0x3c63af875b0ed2 0x5362af85591001 0x3c401789570009 0x2adc190834d0492) (w 0x114006811300ba 0x14bc2958523075e 0xc20b82bf020a 0x11e446b88a6808b))) (q (q (w 0x55c0bf40f181de 0x39c0768179922a 0x1142918137156e 0x16e460285e4837f) (w 0x25744c98bbd039e 0x180443b8a911116 0x1c140ad815102ba 0x4dc15f80e701da)) (q (w 0x6fc1ed83df082e 0x14bc295852301e2 0x1f0a078c003008a 0x22b445541bf9842) (w 0x7ce2c88720839f 0xc297804501e2 0xb40148352808b 0x15642ad87fe81e3)))) (q (q (q (w 0xd2e00180e9068f 0x26fc346855b0f2d 0x13521d2c003068e 0x1141f58225097e) (w 0x5e21d5c52b0a46 0xc844af835101ce 0xeac15483e715c6 0x148c02283eb0762)) (q (w 0x17d4525858e82f3 0xeae001828d1162 0x1bd40f9c11303e5 0x7cc43c43f98006) (w 0xffc55843fb8006 0x15744f983ff8592 0x11ec1d883f907f6 0xebc001802f0a5e))) (q (q (w 0xfe2237c52307d6 0xfe6297847b0762 0x1a7407081450d79 0x174c089895f026e) (w 0x13963308b1488f3 0x13941d581f30df9 0x1aea0f9c0030762 0x4dc34d80e1028a)) (q (w 0x7cc300811312be 0xec41fd83ff08f2 0xfe4295852f08f6 0x148c1f583af08de) (w 0x21dc4318b3083e7 0x7cc291847b0762 0x148c02283eb02f2 0xb241d584e483e7)))))) (q (q (q (q (q (w 0x1da43b881790ed6 0x7cc3b0875f0eb6 0x14ac29183af008a 0x223c45540458a5e) (w 0xa3445885f50572 0x3b42ea41798006 0x42c09b859101ce 0xc45641f3820a)) (q (w 0x194a1fcc8ab0757 0xffe14680030216 0x114237c40f12f5 0xf9c154897a88f3) (w 0xc9c291847909df 0xe943ce4479808a 0xd1c01783aa874b 0x7ce0f988aa8a7b))) (q (q (w 0xd1c01786730f79 0x7cc39045478006 0x7ce001853d0a8e 0x201c0df814d039d) (w 0xc01781f30f86 0x14040c18542839f 0x1314411866103a2 0x42c3a7881d139e)) (q (w 0x1fe436e83470696 0x1dfc3fd87bb0fea 0xc01783a5039e 0x1fa41a582068307) (w 0xdfc0c1885d02c2 0xd5c1d783810706 0x156c01786728307 0x17d427241cf8006)))) (q (q (q (w 0x39c07683fa83e7 0x7cc4558105026e 0x1ecc3c687cb0f9a 0x11e40c183eb0fa6) (w 0x14bc2958523075e 0xc9c2774183808a 0x2d1a0f9c52307fa 0x4da1d2c2250406)) (q (w 0xe941cb80e1025a 0x2ef2096c3fd064e 0x2ef21d2c2250402 0x8941d283970406) (w 0x20921cbc3fd0592 0xd5c1cb8407005e 0x7cc5e9812d0006 0xf9c11d83eb075e))) (q (q (w 0xc9c291818307fa 0x10144bd412d808a 0x7ce29787650307 0xc0a1cbc17909c9) (w 0xe0c1bf885d0696 0xd2e3b887650702 0xd2c3b082c9072d 0x1d7c1d781f30ed6)) (q (w 0x14bc3b485230ee2 0x114096875b0a56 0x21bc42e40458a5e 0x8ec11e83e6825b) (w 0xd2e154830883e7 0x105a061c0030185 0x5a40f8439785be 0xf9e03c8600874b))))) (q (q (q (q (w 0x1c521fdc95f0c01 0x10f424040af815e 0x2c5443a88aa88f3 0x13be00188e48903) (w 0x27ca29ec14d100d 0xb243de45478006 0x82439045518f16 0xa344cd45558006)) (q (w 0xfa611d83e88ae3 0x16065a985610bf1 0x15c22c9c37f10fd 0xd1c29e45a78836) (w 0x14f60018720868f 0x1c322d4cadf0e19 0x45442d45b381c6 0x182e16487f48b8b))) (q (q (w 0x1e743ca8bb7091d 0xaec146860a8c2f 0x12305c003057a 0xc9c4ed40058006) (w 0x1cb43e9461d8642 0x27f43c6463d97a6 0xc40e46538006 0x196e00189888cab)) (q (w 0x1144ed861d15f5 0xa142d786c48c3b 0x217450e84fa850b 0x83c2d785b68cbb) (w 0xcde0018336841f 0x103219fc003067d 0xc204440d8006 0xe8600183a08813)))) (q (q (q (w 0xe721cfc003073d 0xc205439d8006 0x101e00184068817 0xd121a1c0030685) (w 0xc1a043458006 0xe8e00183a28683 0xaea15cc0030571 0xc15b42bb8006)) (q (w 0xaf600182bc856f 0x26122d7c003130d 0xc42145b78006 0x19ce00189d08cc7) (w 0x155a346c0031045 0xc33a45578006 0x1bee00189b88ceb 0x19da382c0031081))) (q (q (w 0xc12b46778006 0x168e00185a284af 0x282200bc003002d 0xc4e447098006) (w 0xa76001829c8e1b 0x209a38ac0031469 0xc44647218006 0x18ae001862a8e5b)) (q (w 0x29e239cc003105d 0xc41947438006 0x1f5600188508efb 0x4a23f4c0031381) (w 0xc4e741298006 0x206e0018b62902f 0x122a40ec00316e1 0xc05b448b8006))))))) (q (q (q (q (q (w 0x12f600184bc816f 0x2f6a40fc003174d 0xc5c648238006 0x1b9e00186e6904b) (w 0x2ff2413c0031801 0xc604482d8006 0x20ce0018c30905f 0x28aa2ebc0030bad)) (q (w 0xc26248378006 0x210600189ba898b 0x3a2421c003181d 0xc05c40e98006) (w 0xc4600183108173 0x2fe224ac0030929 0x4240ee40038006 0x1ff4505880483bb))) (q (q (w 0x1872424c5630aba 0x25ec20a461d927e 0x894541484b882e 0x714002484f8406) (w 0x612431c07310a3 0x24340e1802b03fe 0x2a0c0af8ba9036e 0xd0a433c7370406)) (q (w 0x26bc1a048738bde 0x230452848758aa6 0xb74134488396f6 0x784057848884d3) (w 0x27a4190842709e6 0x148c2a28ab703fe 0x219c297852b1106 0x217455b40af844a)))) (q (q (q (w 0x2bc552861102fe 0x148c1348203087a 0x220c49f88671106 0x135a057c269087a) (w 0x220c057840f0a3e 0x5fe0688874815f 0xae0e2802b0309 0x7860e1894d0389)) (q (w 0xfde14683f70f51 0x103e5de855b0e39 0xa412d44898406 0x1516223800484b7) (w 0x1972308c3d114e9 0x219e3f0865d87a6 0x3b443ac0e70b99 0x1cda444cb310276))) (q (q (w 0x1cda446c7f71406 0x25ec20b488f8106 0xc4c05085bc9133 0xc4e25b88528143) (w 0x229e09b81110b99 0x22b603e80790b99 0x1c1445ac869080d 0x1cda461c56106c2)) (q (w 0x1732469cb310102 0x23246bc0dd01b2 0x4e4095c0250256 0x51434f88ad0b9a) (w 0x236e46988d70d7e 0x4e4472c07f0e6d 0x51434f88db015a 0x234e46988d70d7e))))) (q (w 0x1e409c805d1221 0x50c35f869f11ae 0x234e46986e10282 0x4da46dc2011505) (w 0x8e991a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,38689795628726339617931296),(2,1425470),(5,125355869667463),(7,125355869667467),(8,125355869667475),(9,657604719695413264),(11,8296332496021207130562548075782162),(14,309519165923820841466545766479),(17,114910240563337),(21,8486322025257252487335),(23,516155),(26,1008885488952279121),(30,954875282531164297),(31,1085459878837821574),(32,6198790635633893277830),(34,133605495619799),(37,14429692051),(42,94017976098952),(44,11745411211),(47,123709823836313),(49,13651113095330943262770),(50,132506252288153),(69,118207634554904),(76,132506655072457),(78,3813882065134531181969828853543102339344777250),(80,16617236416925606785221221818539524102),(83,972892429752672403),(84,968367938263400582),(87,136905372737650),(88,117660227911766),(91,4612194984014522073136),(92,138555109597312),(97,16174735532),(111,84122774093878),(116,16644497536),(117,11745321099),(120,118761685377159),(126,1121521666105204940),(134,122407096840672632358789126),(147,76171477306278366437277864),(148,563016481593065534),(149,5792975780109901480071),(150,8892357587952935305373),(153,12550791321),(166,138554572284025),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,8412728725739240865937),(173,92918531571846),(174,95117554827398),(178,194621209362531),(182,9335174029561080512725),(183,1324114368224616454),(184,9150675058121249792105),(187,1396198905330753591),(188,15237492540627860717647),(191,38991104701387015014727705),(192,819750800968704143),(193,132506453778649),(194,1035927981128999046),(196,57491443542417847953778846112267059206),(197,7302553858654636807934968194465862),(198,128655344132262),(200,8634125667475574325417),(206,1342104577746755594),(207,1842030524663947274),(213,129204361478283),(214,1026944424595849361),(215,1053944578930204810),(217,19949416066653954139832326),(223,9298140883638609731611),(229,153824246902122092289668271055942659096593),(231,563012083009683515),(233,284382826461062936443496834307393108806680231052378146),(237,11289920813158069854226),(238,2312420019852856447709170094006278),(239,25577393810344079191474193376373097957513098346513),(240,1049465169229766826),(241,1080966725309087856),(243,1026944424595751069),(246,963870386017124486),(247,136904499912876),(249,1135030266232520905),(250,118207567044691),(251,36223917336507185890803143574433398824),(252,1697920285397147670),(261,316947410474810426097557692478),(262,172627285393450),(263,37783396492987538063376410),(264,172627285327898),(265,1414162721943142426),(266,12550848575),(267,15100256345),(273,1761343),(277,8892389116998885998797),(279,9150639029324163661929),(284,14794739153262386675778),(294,1228827),(299,827042477460455760500823244872),(301,1089990971020664967),(302,133051242864754),(307,921139219441970303187357958226),(308,136905372737737),(310,13208332681419164295238),(311,111225787599529900205940815),(313,8892357587952801079505),(314,1049465171511795922),(315,981886983818403975),(321,7707939644315490162491626085097580),(322,37783396492986988307562525),(323,2028466291749516073564784185065478),(325,1053944579131515022),(329,262466865186225991416331452422),(333,1630361895557636173),(334,1504253408134668358),(335,1080987619922960528),(336,114852565094406983399596124),(337,124523344331401877609070604),(347,1504246261309063238),(348,1504246261309063182),(349,1504246261309030414),(350,1504245711217672206),(353,13577366650333038239821),(359,118761685573767),(361,8892371100401353335003),(364,129204361502859),(365,1085492868750647441),(368,111829881547431942942285874),(380,916177787583101432530488442964),(381,282280555275775397087943393298),(382,12470512453668838203410),(385,9298276008123998371992),(388,132505983910093),(392,316950433453550340663233151008),(393,1121528814138876077),(399,76473450448213247967027408),(401,1044962122311344342),(402,100065290084406),(404,138555110105305),(408,139104395854029),(410,1414300715014643767),(411,38690090862204860565749792),(412,10335936647),(414,1134973634403524686),(415,1540279456911474758),(416,1540279456911474710),(417,1540279456911376406),(418,1540278906820018198),(419,138555110064257),(420,126456052441261),(421,16175046861),(423,819741454247182390),(438,100949475365906288218857486),(445,76171514204269013838307544),(450,623997044361412295409798979800),(459,123709555286161),(462,1558296054712647754),(463,1558296054712647706),(464,1558296054712582170),(465,1558295504352788506),(466,11437445230550092947478),(467,133055739748507),(469,23287824446),(472,14497276039),(497,1139536064882999453),(498,10066550799),(499,8633733831765856927850),(500,1008927827197239452),(501,1135030266232520860),(502,37782916796574629567373337),(504,12765583798204147130397),(505,7140032177224344669734709418975264),(506,12987052816778924777545),(507,6774904233079173723743311811403790),(508,38689574245281106233901082),(509,8633783371911648034922),(511,32342160285471893740666909),(514,125359158403281),(515,12987084341976316444752),(516,12987084341976316444704),(517,12987084341976316379168),(518,12987084341976047943712),(519,1135039059036799105),(527,194620672491619),(528,9298167937122211668057),(529,16242262243),(531,15705358563),(532,16242229475),(533,9150287705671201398812),(542,16711983320),(546,9150666047630171045977),(547,11745280145),(548,13208332681419566997542),(555,9150593984536695742522),(556,972895731106586825),(561,123156577886304),(562,842258351731556380),(563,1711489363026616436),(566,127006881923177),(567,132506252452057),(569,132506654998729),(572,9187577558973267247304),(573,133605160050835),(574,1135044011470176425),(575,8892380107599735521449),(576,37783101309053563839307802),(577,1058472918575866025),(578,9150666051479267508390),(580,1135044011402559617),(581,7708172342585058639872490431930394),(586,103372086837060417840930838),(589,16242204843),(594,8929206035155875692742),(600,16174940333),(601,1139543209359564969),(604,132506990731433),(605,14429593735),(606,70372703944730),(607,1135037413930541228),(608,1135039063399170220),(610,576527279736946750),(611,127008962789590),(613,1013428126947156118),(615,111225898279992691517685777),(620,12215238719),(624,13651113095330339184727),(626,1855551773537558620),(628,1876080),(630,8117522241875069788300),(631,27717009467),(632,95667579125894),(636,13872528070710057959509),(637,8929264583050610270409),(642,13724918087124272185396),(643,13724936101522781667380),(644,13355924648406880313355),(645,9187573055923462799573),(646,118209245290641),(647,5111783787408652635012525719224464),(648,138555110105300),(654,9298276025712023183453),(670,1523886),(674,10067517502),(675,4722803382616404246560),(676,16980517096),(677,68915228853171165716365446),(678,9297861653862831333457),(680,1080983763846643793),(682,1425467),(683,28992077886),(690,14351864145614343323654),(691,14698127502),(692,14942159955973048975366),(693,14315123789751604543522),(694,14429937811),(695,1135043453391888462),(696,109412398870107956041179215),(697,3481969),(698,2810167),(699,3547451),(700,9150666051479267909830),(704,1117015864434294913),(705,3514649),(706,684613669787197518),(707,74962256293718157952106630),(709,14794739135668052885538),(710,14499591248083033849922),(711,12322906976431257542726),(712,11745312907),(713,9335079445721964552407),(715,1135044011537080521),(716,1751958532116537354),(718,19949416044135956002979846),(719,139102583734358),(720,3186995),(721,38690090862199362336251929),(722,3187043),(723,109416162059945487457017935),(724,1040450275608223879),(726,3547447),(727,4722803382616941117472),(728,3416379),(729,1040450275608043655),(731,563016481593032766),(732,1035908187906162790),(733,3187015),(734,2028448957264014187361744988487686),(735,3219795),(736,14647165200672710262850),(737,104576031414278396255363101),(738,118210050629785),(739,15052993570294320398402),(740,3318087),(741,12618090910408166268950),(742,1089951383434608754),(743,86321931640974),(744,13577312604388663763017),(745,1080944184179867760),(746,702641815480746012),(747,7140032177226632102037444595818528),(749,9150679559528766914738),(750,38688983890914605919617038),(751,3514703),(753,3187027),(754,1116972981198831736),(755,240188176162233725026115518486),(756,3383639),(757,227808473537925018619830550550),(758,3449175),(759,3514711),(762,3383643),(763,284754017687187866719820685337),(764,136350985945208),(766,3514715),(768,1053922586415644778),(773,827016490425324027076103684110),(774,4612122917624927993888),(776,76473487328188397346496713),(779,109417084915129649931599914),(780,3449191),(781,3481959),(782,69521647356570215791648968),(784,122408203798455938494070850),(785,12618090910408166268998),(786,3383659),(787,3416427),(788,3481963),(789,4612194984016132833342),(790,309521584070549423609587621913),(791,222109000089699),(793,136355079700632),(794,1040455773099180166),(795,9150404798711757217846),(796,100949254004974105169363023),(797,1117015863091470423),(798,138554573062273),(799,13651153631026661179442),(800,316949223900415307494430392345),(801,3449203),(806,9150292205975515480184),(809,74962256289213459215810638),(810,27717009470),(813,4722780864068645797914),(814,73148535509391543813988509),(815,128104850071694),(817,576494840855281686),(818,76171219011303095642980518),(819,136904567431383),(820,1117025214511497389),(821,2535600817311215543840439949131810),(823,4169401060405654708286),(824,3383667),(825,4722758330125778305049),(826,28186771518),(827,28455206974),(828,1085495068377874637),(829,118761685434451),(833,1163291),(834,1139547610225058000),(838,576527280542253118),(851,684627416971264024),(866,1414180314733232157),(867,127005338222727),(883,5111781311528574055189794104475710),(884,14698274955),(886,10268131382),(888,1253439),(890,80273610948686),(891,122408351372412926619615298),(892,117659288272982),(893,27918336062),(894,981864992377716826),(896,123156577615968),(898,28723642430),(900,7708172398800220013494626989596701),(902,38690238400125353480118301),(904,2028466291749516073565333873770506),(906,4612172460518826835997),(907,19109680895795185690677187267669344262),(908,15101198429),(910,138550009200764),(912,4722803380417380991008),(914,1085495068847775956),(918,12765561280206010277917),(919,136904902541418),(920,72846340947973834312122568),(921,94018647244934),(922,2535600816102142132265419658395682),(924,38689869460746876463071270),(929,4722888963654916128830),(942,1878069771674411100),(954,12618662935181008764995),(958,4464634545523806371902),(1002,100953939833753197487767566),(1012,4722929496601989447742),(1028,129204831092790),(1029,9298280542513911234761),(1030,118761685925959),(1031,76171514204273410609610896),(1032,9150666047626010296409),(1033,3449209),(1034,1094503917638443206),(1035,70372704010266),(1036,96217066496016),(1037,233104854622267),(1038,4612194984015730008106),(1039,188022327369750),(1040,842269349062525062),(1041,871584749912845593437014818848),(1042,576523978181894170),(1043,4722911480553876947006),(1044,517250467903359840429511331488498450759714),(1045,8855401009271242760281),(1046,76171477310785256679997502),(1047,38690238436166247341850686),(1048,123315045737123898500644930),(1049,846820508149126327687409426454),(1050,74962256293719262832951494),(1051,1425576),(1052,129205167054990),(1053,74962256293719261087293511),(1054,37783396492986990254022726),(1055,8855419025868775497821),(1056,38690238350584107506073629),(1057,594258372572334214981888966718),(1058,10134642830),(1059,1204366),(1060,1121529356780191841),(1061,16175079632),(1062,1711436585998581813),(1063,136905439289458),(1064,11409670206),(1065,136905372827879),(1066,123709018415257),(1067,1396179110363324438),(1068,14429659278),(1069,14429667481),(1070,1026944424931295389),(1071,84672663699510),(1072,963850593868234838),(1073,11409014799),(1074,819735406127923254),(1075,73148535495878545505493106),(1076,3514721),(1077,3481935),(1078,15369183352),(1079,132506252411081),(1080,63140926257734355373512043279721758754),(1081,1932092624492609558),(1082,8929192488617697656946),(1083,1134987379708313724),(1084,1008886590141939808),(1085,837749804301860922),(1086,837755852756664378),(1087,1139536065151606984),(1088,14315123807345938333762),(1089,136905372737756),(1090,1094495120404390089),(1091,1139543212648358057),(1092,1089989317860900978),(1093,7822338331537795268742),(1094,1089962378617831530),(1095,133050504634482),(1096,819735405792378934),(1097,9298249001915302977622),(1098,136904499888263),(1099,1139536064883155144),(1100,132506252452048),(1101,316941969902780279295553617942),(1102,3416445),(1103,125356071026856),(1104,1135039057694302232),(1105,10336018579),(1106,12550611091),(1107,8928931279289554354290),(1108,102814740168794),(1109,12765628834750780792858),(1110,1089951383904444530),(1111,12282208403),(1112,3383631),(1113,2892111),(1114,15827882929327587393616),(1115,3416411),(1116,1589834447854518322),(1117,138555109933185),(1118,136355549806721),(1119,8486484121853924925523),(1120,1974501),(1121,4464548965584940433470),(1122,100067102228534),(1123,8634085096041432768608),(1124,1117025214578606248),(1125,16617195862012035563948715911860674566),(1126,16175014089),(1127,1135030266030686301),(1128,138554573168849),(1129,1089954130602762273),(1130,136351657074840),(1131,1089955232597753970),(1132,1135039612953395369),(1133,133052450938994),(1134,1135026963334570077),(1135,123709823754443),(1136,11745411217),(1137,1855549574514278488),(1138,133050638917746),(1139,1121521666642018508),(1140,1089955779870203937),(1141,14698602643),(1142,127558852591715),(1143,8265109701964690702432),(1145,12322888959833724805134),(1146,1693419988130209817),(1147,3416435),(1149,80273879416966),(1150,14429569159),(1151,1261591),(1153,13355827335),(1154,13872528070709923864664),(1155,1666466560019808306),(1156,265742617940377626),(1157,13651108582383788974135),(1158,11745468558),(1159,1414193508872806426),(1161,100066967797814),(1163,13355924648408021327914),(1164,1053944579131539622),(1165,1044962122311000233),(1166,8301971674260969758860),(1167,1396207697866973206),(1168,131952670908528),(1171,13577366650333239574576),(1172,1085492869623152855),(1176,12550643854),(1177,788210208669253766),(1179,1026944424662982860),(1180,539807147055622696829560471690),(1181,1121521666642092236),(1183,1026944424931451080),(1184,13872528070710125060121),(1186,1058442130840731787),(1187,1914089222441615402),(1193,2028404386284037923462673126735878),(1195,96218677207186),(1197,8117522241875204046988),(1198,1085492869623087313),(1199,10537279627),(1202,15101264077),(1203,1117016417008984216),(1208,15101296841),(1209,139103322202313),(1212,299615645461891783585207672854),(1214,12550586515),(1215,14564253847),(1216,133056142303399),(1217,123709823754385),(1221,38689574245281106435366974),(1222,4612122917624525439038),(1223,84628054184646193696653329),(1224,2028466290842674116885172300431366),(1226,1121520016703504534),(1227,100066833702966),(1229,13356005721448725102666),(1230,136905372786896),(1231,2028466291749516060052333485178886),(1232,1026944424662892697),(1233,16174096465),(1236,12765709902292852490266),(1237,1117025211021385901),(1238,2069053393575331976329668780900358),(1240,783712107270774817),(1241,13577312604388730871887),(1242,12987052816778052313120),(1246,123708816728209),(1249,689133765847531660),(1251,127005338452137),(1253,102816552386614),(1257,1139536065151566024),(1259,1080963972637270070),(1260,10336018567),(1261,1035946675981140168),(1263,66498447057536491931697290),(1264,13208413754460270772294),(1265,1026944424864219289),(1266,11543978038),(1267,1044962122311319752),(1268,1121530463808970968),(1270,15100256337),(1272,75264598474125008059506897),(1274,15101239504),(1275,1135033558256771143),(1276,16617114724944771795730637837180223498),(1277,100949475365906288218857546),(1279,1228939),(1281,129204361674891),(1282,981902926401323098),(1283,120956816359563),(1285,16980582641),(1286,127000640020519),(1287,16617195862012035674647215093927985158),(1289,119860794843274),(1290,1228815),(1291,102265856958522),(1293,132506655137993),(1294,8412728729038313152669),(1295,8486321995566612815926),(1296,589385676642052962122825025625747024388106),(1297,111829918476942290041921591),(1298,1117007064851153005),(1299,15101198425),(1300,118761684885575),(1303,16617195862012337906097615151594356742),(1304,2028466291749552967052931537059858),(1305,1666466560019808338),(1308,1878064824006098994),(1309,1396179110363324454),(1311,14698340499),(1312,1040455773099180175),(1313,221207),(1314,1135043461781430389),(1316,3039579),(1318,11745443979),(1320,1085492869623152852),(1321,16175169617),(1323,139104396075216),(1324,963870386017198219),(1325,118761685926041),(1326,1121528813870399654),(1327,1085494518957662409),(1329,4612231017210728644633),(1330,981868841540862042),(1331,9298248963432396005392),(1334,114852675792886373922201692),(1336,12550643862),(1338,1089990971021205705),(1339,127008090284167),(1341,66498705311953524133896332),(1342,13577366650333306880080),(1343,12322934001327489499150),(1344,1261583),(1345,133052451061874),(1347,1135039612953886892),(1348,9150666052579115155622),(1349,837769597793140799),(1350,9298276038909652959349),(1351,842253403929231450),(1352,6863008530825745580095),(1353,6863008546769201127487),(1354,12550791307),(1355,11745280135),(1356,11745304711),(1357,981886985562701887),(1358,14698094739),(1361,102266125484090),(1362,15235121320),(1363,131955691233424),(1364,1094503917638443174),(1366,11745444009),(1367,8486321976872633163830),(1368,131951059804241),(1369,1134992874514653275),(1370,1008891537675518010),(1371,9298172442927037055132),(1372,126456052375686),(1373,11745411207),(1374,8265123232005697019962),(1379,12987016787981905813536),(1380,11745468582),(1381,126456052441258),(1382,6346382602622079156360),(1383,15504023766),(1384,96218677297287),(1385,127558852501670),(1386,12550791337),(1387,8855378519866314449039),(1388,1135030815786868892),(1389,1026944424327389329),(1390,96217402032263),(1391,11745288327),(1392,1062978720112394410),(1393,123159598211216),(1394,124528510041295342369701942),(1395,8634116660276319584425),(1396,128655344132265),(1397,8892371100401353261257),(1398,7505115550093248009750285254524978),(1399,38689574240771459292577806),(1400,11745443855),(1401,1896078671618916402),(1402,8892357587952868196564),(1403,130307430113448),(1404,12214452287),(1406,1117024664621359272),(1407,16108036313),(1410,9150422813659485626426),(1411,9150548930945954291766),(1412,125355869667495),(1413,136901412757558),(1414,616564567204769796147144679597),(1415,1117024664621293736),(1417,1089950282312196177),(1418,1711436585461702748),(1419,120407731691654),(1420,1117015867252736089),(1421,9298212923638247186507),(1422,8634085150470546735193),(1423,8929233021562488823895),(1426,1026944424528707788),(1428,10268844167),(1429,70730646787499311108554890),(1432,10537255051),(1433,11745337483),(1434,9150566931049000927325),(1435,8929206002164486258781),(1436,9150404784419448447030),(1437,13872528070710125273191),(1438,136904298914000),(1440,94569275523096),(1441,128654404550762),(1442,125355869692072),(1443,11544100942),(1444,1008926170479853643),(1445,132502896607400),(1446,11745411115),(1447,11744403495),(1448,67707889381477186628796509),(1449,123156846411872),(1450,47153494062834282639663137),(1451,702645114417979425),(1452,6862873421734660751393),(1453,579425458483194356601281904807),(1454,94569275457552),(1456,126455381295206),(1458,1000293334991506301463919132706),(1460,11745443985),(1461,10537345171),(1462,11745312913),(1463,1914089222441812010),(1465,8412728726288996737169),(1466,1026944424595398801),(1467,1026944420635943057),(1468,1693419988130340967),(1470,117659019747414),(1471,1121528813669064924),(1473,1135009372424077454),(1475,7896044216647773003834),(1476,1026944424863801489),(1477,4422095188154644224748008728879250),(1479,9187564041576979726537),(1480,1121521666642018461),(1481,132506252443793),(1482,8966176092743229816966),(1483,1121521666642116812),(1484,1121521666642116753),(1485,1139547610225057937),(1486,123708548259985),(1487,9297861641219789971484),(1489,13651113095329869389874),(1490,774711501797384263),(1492,136905372786861),(1494,9298140877039728304144),(1496,981870485908709403),(1497,1693423836756484184),(1498,995412625906122888),(1500,68916778546300497022845068),(1501,94569275555868),(1502,131952939434096),(1503,111829881506892948957519927),(1505,594245071879327059109264850984),(1506,138554640253160),(1507,9298212975316300472413),(1508,6774894315047802002097637035728950),(1510,16175136941),(1511,1053910490579599466),(1514,8264848490437457002592),(1515,119858311528538),(1516,8855473044873370263623),(1518,9150422813660022513722),(1519,7895909108658951888924),(1520,6346436651865592307745),(1522,9298275991627162722397),(1523,125355601141899),(1524,14698029195),(1525,594258372572194600644392763425),(1526,9298122867041077305433),(1527,76170370100764090078830625),(1528,1089950282312065105),(1529,8855139800492855271457),(1530,114857251103395483231158350),(1537,1135039612953878697),(1539,9150598488137800417432),(1544,8043618171440365453455),(1547,74962256266689966742110352),(1550,9150548933144977547322),(1553,8043618171438351753274),(1555,133053457694834),(1557,1026944424058912921),(1558,1085492869623152793),(1559,8486484108109022879815),(1561,100949475365900790123339790),(1564,8265105217604838694970),(1566,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c608184050129 0x15c088888f0b99 0x111c39b488f8276 0x223c37081430d3e) (w 0x4ea447c8d311d2 0x234e09b8111115a 0x4e4423812b0b99 0x4ae4af88d311ca)) (q (w 0x195434686611051 0x81c3b68187005e 0x200c3898783043a 0x53442e826301d2) (w 0x200c1f088050986 0x10541d787e11722 0x234e1ab888f0f9e 0x1732472c279182d))) (q (q (w 0x20404182ad09da 0x2394444893706f2 0x4ac44787cf109e 0x1f8446984050986) (w 0x2aec00244ed8e6e 0xbc54185cd031e 0x8744ef876d0222 0x29444b3832b140e)) (q (w 0x213c11287e11252 0x223c3e784ed0ffa 0x13b43fe846f0256 0x1eb2237c88f0f9e) (w 0x5c433588671282 0x1e0c26684cf08d6 0x1f8442e82630e26 0x200c1f088050ab6)))) (q (q (q (w 0x13340e68870899b 0x193c330884f1006 0x1c4c3c186550c62 0x217413183af0d3e) (w 0xf84402855b0fc2 0x13363cc888f0f9e 0x854276c1ff01d1 0x156c266802f0eda)) (q (w 0x4b415f88050ffa 0x11bc209841707c2 0x223c3e787e10256 0x8543b6412b8d7e) (w 0x1664324446f805e 0x7942568505051e 0x150c2a083a1097a 0x1db2256c10b0d8a))) (q (q (w 0x2c543fb84ad0a66 0x19542fe85770cc2 0x7fc23787050aae 0xebc18787990a26) (w 0x2b6c20983cd0f7e 0x4ac370813f0d3e 0x223c3e787e10d7e 0xdd41d2866a895b)) (q (w 0x1b9c28b84c901ee 0x1c4c3c187ef02e2 0x16b440185390986 0x195432786310aae) (w 0x79439a828281ef 0xd9c339894111c6 0x193c29c87130f06 0x1cda1bac6550cc2))))) (q (q (q (q (w 0x22b42e68167128a 0x56406380e703e2 0x3dc1ba87ad14ee 0x16b43308b150fee) (w 0x1d4c23785570caa 0xf34256880301d2 0xc3c15f8413075e 0x1b8409f869f15b6)) (q (w 0x223c3e786bf0256 0x2b4c18143758fc2 0x16b422e81f102ce 0x4ac2ab80f7098a) (w 0x3a43a9846f0a72 0x1d4c06888030d7e 0xe2c1bc80e90f5a 0xafc56d837506ae))) (q (q (w 0x1a7c44787cf0fc2 0x1afc09586e1027e 0x11ac234882881ef 0x1954262868d0cc2) (w 0x1e0c40180e908de 0x4241d043758e26 0x92c1298287133e 0x17bc2fe83430682)) (q (w 0x1d4c23780d10e0a 0xa5c1e787bf03fe 0xdd41c0893b0f5a 0x105c20a8357075e) (w 0x1c4c3ef87e101ee 0x1afc370888f0f9e 0x77207bc7990256 0x94c14383a10216)))) (q (q (q (w 0x17f40f283430682 0x19cc382868d0bde 0x1efc3a9846f01a2 0x200c07482630f5a) (w 0xebc43f859307a2 0x105c20a868506ae 0x1c4c3c187df0fc2 0x1b8435f888f0f9e)) (q (w 0x12bc15141dd8256 0xbf4030828f077e 0x178c2b2858b0472 0x192432582530146) (w 0x79428383430682 0x1a342f7846b08d2 0x19cc3828655098a 0x1eb43a9846f01a2))) (q (q (w 0xe2c1bc880301d2 0xc3c1ec841306ae 0x1f840ee82bf15b6 0x1f3c38987830fbe) (w 0x1b8409f869f111e 0x3dc40286bf0256 0x2e6c40240618f32 0x1f842af855b1006)) (q (w 0x1a7c030888f0f9e 0x1afc09586e1027e 0xb8c44c8b9280c3 0x1a7c03087fd01ef) (w 0x1afc09586e1027e 0x2682030c88f0f9e 0x1f8420b84150612 0x4ae030888f0f9e)))))) (q (q (q (q (q (w 0x77646b8a4d0e6d 0x77409d80230205 0xcbc10088db036e 0x4ac4ae838d0826) (w 0x18444787cf0fc2 0xc5439a84c48257 0xf041cf83570a82 0x1e0c3df8ab70506)) (q (w 0x1b8444787cf0e26 0x198438285fd100a 0x814401855f0caa 0x184378812b0ffa) (w 0x173454c873683bb 0x205c0e881dd153a 0x157c0fe8753154e 0x1ff403082051006))) (q (q (w 0x4dc02b81050256 0x309c3b682250276 0x772141c22702be 0x7f43a9881703a2) (w 0x18410288030abe 0x105449f812b0ffa 0x1f3c3f089f510aa 0x23c20e8c061111e)) (q (w 0xa0c5c48adb065e 0x89c3b681d10046 0x1f841128c270376 0x1f3c09d815f00c2) (w 0x74609b8105111e 0x89c4028b151119 0x16b433081f102ce 0x104c1d785570caa)))) (q (q (q (w 0x74406388d70202 0x8143a988030abe 0x223c3e786f103fa 0x4ae09587fd00c2) (w 0x236a0e8c6550cc1 0x200a030c0610256 0x2502095c5611092 0xbc432d41dd89ee)) (q (w 0xa8e17883a28507 0x152a18ac93f0825 0x70a005c00f0016 0x75c3b5402b8056) (w 0xdd60e48004865f 0x22aa0bfc2f102fd 0x6d410843a58bfa 0x24dc13f8322877f))) (q (q (w 0xebc1ce427f848e 0x12be56d8414895b 0x104a264c1d71211 0xe5c4e944cd87c2) (w 0x31606281028a0b 0x274a081c2750a41 0x11c2b2427590de 0x13464ae84d08a0f)) (q (w 0x71a2a5c2f1073d 0xbc41a2458b80e6 0x279c13884508b33 0x20a62ad879c8c93) (w 0x14fa424c5ef0689 0xfdc15c41d183a2 0x213e51c86fa87ef 0x156405c485585e2))))) (q (q (q (q (w 0x167c3d881ff0f5e 0x3dc3d040b98162 0x1b4410086b10282 0x2e410d821d0df2) (w 0x1ec42ad84ec8173 0x2e43d580b10b3e 0x167e5b687268173 0x1c4430807d0119)) (q (w 0x259c2cf811d0232 0x1b4435881410f42 0x80c10e82010326 0x2e605c821b0df2) (w 0x1ac22cfc9470ced 0x2df4368813f03fa 0x7f605c868f03f6 0x1be409f82010d61))) (q (q (w 0x2c410e821b0da2 0x2e605c868f03fa 0x7f6032885d1859 0x2ee2358c3b50811) (w 0x11d426b47a18112 0x8f413c80c490c3 0x97e016825e818b 0x19da433c21b0df1)) (q (w 0x156c0e848718c52 0xedc1d041d18942 0x223606384469113 0x2c2447c2150161) (w 0x80c43348998a66 0x14b43cf48d38162 0x2c5429f83c11126 0x1ebc44786550cc2)))) (q (q (q (w 0x1b442ad84a111a6 0x1ea410f821d0f62 0x2c2368c0b11132 0xf6457547b1843e) (w 0x9c412f488f90fe 0x5d443081c708aa 0x219c058425f88ea 0x300c37c4455938e)) (q (w 0x2c444c84550342 0x11563d886d10f56 0x6a40d088d9024d 0x14cc54348618a26) (w 0x218401581e102be 0x1ec436887ab0162 0x177c38246d188aa 0x1e940d081ee8f63))) (q (q (w 0x1e94101802a8f4b 0x115405886d10f5e 0xa342cf40b18e4e 0x167e1da854688ab) (w 0x1d3c178828d0745 0x14f2368c7450e82 0x89c462821f0966 0x157c2ac87510eae)) (q (w 0x85439e47278eaa 0xd7c2e347a5805e 0x24143a6435986b2 0x18e23d7c7550abe) (w 0xf1c2a348618f62 0x42c44448678aba 0x21ce43987049113 0xab4098489384a2))))))) (q (q (q (q (q (q (w 0x23f244cc9df082a 0x22cc20348d38106 0x13dc3f448b38c72 0x19ee33d839e91b7) (w 0x23963fd83c10db9 0x12249c8710925 0x153c25f487189b2 0x15d442b44bf837a)) (q (w 0xd9c06883430a9f 0x1ff405788028aeb 0x1c2057c55b0ab2 0x1c6049809500a2) (w 0x284a474c4ef0ed9 0xb843c4405b80b6 0x1e2c3cc87950f26 0x231e46387c891e3))) (q (q (w 0x23e642e89bd172d 0x1f322ccc2510b31 0xd43e6482b9056 0x19c02049019562) (w 0x26c43954067800e 0xcde2b083368e57 0x6b22b0c4f71745 0x27c44ce41ad887a)) (q (w 0xb3415d490582c6 0x244606883429213 0x7a410a491586c6 0x2be42a984ec9247) (w 0x249629587ca89db 0x24ae5de855f0bf1 0x1c72414c8290f2d 0x2012496c5f90ab2)))) (q (q (q (w 0x11fc39240af815e 0x24be1b0840888ff 0x2bda49ac3610819 0x2fa4300443b8876) (w 0x250e54e8b29127b 0x1192115c2410455 0x68c5264465823a 0x1ac62ae86b08347)) (q (w 0x7721ffc3c107fd 0x23040c141dd8ab2 0x19e0af80668307 0x13b21bdc43d06f5) (w 0x9f4062494592f2 0x9f64148bf4818b 0x2102414c55b105d 0x1564188482f8aba))) (q (q (w 0x28611a80a08623 0x1b9a38bc2350e2d 0x4fc0ef414d829a 0x1b9e225849c83bf) (w 0x209a244c489068d 0x156446d48278abe 0xe2b180029083 0x4da0a6c5130299)) (q (w 0x13ac1a648db822e 0x251e08586d489d7 0x1a820dcc1b91191 0x1e7a464c6a30ab2) (w 0xfde1fb82bb185e 0x30c0fd89ab106d 0x1dac2af876e8187 0x24ae113892a906f))))) (q (q (q (q (w 0x30c074834703f6 0x1b942ad86de8187 0x30e0ff80c281d3 0x7ee16484a10e29) (w 0x1f4c3b081cf1249 0x30ca0ffc8cf0f9a 0x15342d747158f62 0x14c402d454d8e42)) (q (w 0xed4359492595c2 0x1034205836317da 0x69401549498666 0x253658d87c29297) (w 0xd615c8a7f0069 0x253e3c583b50f39 0xa4a4a8c251067d 0x7c14c804f0566))) (q (q (w 0xe741cf863f0136 0x17a42fa86710682 0xa4e1b083b505e2 0x1e5a14ccb371009) (w 0x59c1ba467197b2 0x2556230871686eb 0x1cc619384050e61 0x1ae24acc0c30161)) (q (w 0x25441a0874d01a2 0x258e5b6800492c3 0x20c24b4c2c90ed5 0x20c6204840d058e) (w 0x23e65c882df11f1 0x26f4592893716e5 0x11c4398838492d7 0xa160eb82848e63)))) (q (q (q (w 0x1eba2d1c2f10b45 0x25b606189e5160e 0xae24b7c4a50f59 0x10744f04975851a) (w 0x128453e497784a2 0xf8436c887e92f3 0xf601e807092f7 0x1e243c588550f31)) (q (w 0x1fd417087ec80e3 0x1e263d587fd0f7a 0x1eec3cf89770f71 0x2c3c20b479f8f82) (w 0x30c10a485595fa 0x261e0688892930b 0xafc1b9899d0d41 0x262633e85470b5e))) (q (q (w 0x6c08481070365 0x163c4558491124e 0x22c42fa86250ae6 0x128456386030c12) (w 0xf1c345869d1202 0xbea0d9c28d0d26 0x187c083818b083a 0x17f430d858d1156)) (q (w 0xad41b5836306e6 0x1c1433b82c1058e 0x1a642a385af131a 0x1a2c0d984c31312) (w 0xf1c2ae82090d2a 0x62e33e828d0d26 0x177c347880d0579 0x16bc382835706c6)))))) (q (q (q (q (q (w 0x222417486890316 0x1a4c1e3855d073a 0x15741d5867d051a 0x14bc34f418b8d26) (w 0x6ce414899b09ba 0x17842b2802103e1 0xfbc14b81b305aa 0xafc13289f5082a)) (q (w 0x31c0398975057a 0x1a2c1fe81370272 0xa341cc85390d02 0x177c4c580c30d0e) (w 0x1bec31385570b5a 0x1c142fe88ab020a 0x3845ab818a8043 0x1a7c178868f026e))) (q (q (w 0x41c01086930a5e 0x17f445581050212 0xf0409287051316 0x86c1018b5c8043) (w 0x261429c80211192 0x1c3423888c88043 0x135426b849f03c2 0x7140398975057e)) (q (w 0x1434e85fb10d6 0x42c0cb84811156 0x84344802f07fe 0xf0414685390186) (w 0x214c155899c8043 0xbfc1be8350820f 0x1da420e87668317 0xaae42e84148367)))) (q (q (q (w 0x2da454c80d90e65 0x1215ac44716da 0x2e7449f42d58106 0xdae27b8a2285f7) (w 0x1b1a1bec3b51185 0x51439043ab8106 0xce42b344918596 0x13843d14339822e)) (q (w 0x10d421787b50fbe 0x1a842b086a2885f 0x24d43e444e18d22 0xd022b0c7a70fe2) (w 0xaa433c458d8bde 0x10f40ac84168bc3 0xc565ce83148bf7 0x1b8a304ca8908a5))) (q (q (w 0x74420f461f8b6e 0x2cec33a864305f2 0x184c2f186550c9e 0xd841b786f71102) (w 0x2acc1e183c50c3e 0x14e42af86cd0dae 0xdbe36a86e309ee 0xdbc1e1c1290dc5)) (q (w 0x187e1ab85b686df 0xf0c1b783af0826 0x39c2f2436f8dc6 0x41442d43c381da) (w 0x22c0a280128cf3 0x297a340c0e701da 0x135c123827109d6 0x41c07e850b13d2))))) (q (q (q (q (w 0x2972083c4711182 0x276a275cb09154a 0x1e4033445988b2 0x1a2e112801080cf) (w 0x184c27e841f0e85 0xa3c14685691322 0x69c054863489fb 0xc622d81c90062)) (q (w 0x4e42c8808310f5 0x69e06184d88153 0x5041b180d10bcd 0x15a437886ac8ad3) (w 0xbc39e876d05e2 0x14ac10a83b50186 0x88c05845698186 0x22d22b4c0c30ad2))) (q (q (w 0x20f432786590526 0x1dbc22b84f70a32 0x2c41da83fd0aa6 0xa4e01780c30dde) (w 0x1db41498203142d 0x2614365852b005e 0xa4e2b48487005e 0x44c09d80ed1521)) (q (w 0x1b2c02580a91526 0xbc2b48293130a 0x7ba149c1a70186 0x2ae40e34569834a) (w 0x179e00480c300fe 0x4e442380eb10f5 0x2b7c0d38985005e 0x1ab232cc1a70276)))) (q (q (q (w 0x88c37880b10c5a 0x30c295876d0e7a 0xbc3b78985005e 0xa5424e462d930a) (w 0x112e57f844b12ca 0xa5c0848a210be1 0xd5c49d85eb0b96 0x2ea4225850f05e2)) (q (w 0x308c068802b0386 0x2c40de81a50d96 0x88c0f7868b0d5a 0x1db431682050406) (w 0x20454986890a56 0x1cf43b0865900fe 0x1bbc3b187590eca 0xbc1cc8293130a))) (q (q (w 0xa4e0d380c30a72 0x104c55b832d0a41 0x424510866c8897 0x1dac0108481162a) (w 0x10142f0891d0043 0x1d643b186ef09da 0x2c406882930ed2 0x1cf437886ad0446)) (q (w 0xd5c0dd8c230d96 0x894225893b052e 0xe6406182031516 0x42601787650a72) (w 0x4242578a510041 0xd5c1c5893b052e 0x1d8c37784ed0896 0xa4c3b487650eb2)))))))) (q (q (q (q (q (q (q (w 0x1ab411180b101a2 0x308c365873d0de2 0x14e41cc802f044a 0x8606182031516) (w 0x4260db8ba903c1 0x147c4b28b0d082d 0xe641128ad90042 0x30c1018a8b0a72)) (q (w 0x4243b54021834e 0x1da4276845d003a 0x30c1018a8b0526 0x1d845c383b5034e) (w 0x88c01786f10042 0x1894476899a803b 0x22cc12486030ece 0x1dac164889b080e))) (q (q (w 0xed45c3801d179a 0x2a2c06880210ec2 0x88c37880b10d5a 0x30c39e85530406) (w 0xbc1498769051a 0x2ba4103401d89da 0x30c37881a70526 0x30c10a801d803a)) (q (w 0x69e10d8a868043 0x230410d8195113d 0x14e40d3c1a70527 0x1f2c1fc878c8897) (w 0x147e2ae859e8a1f 0x2304061810903dd 0x6e60dc81e08abb 0x77e0ef831701f1)))) (q (q (q (w 0x4e4076811d0b99 0xc243fe43178276 0xafc5898b25082a 0x2bc38285df12ea) (w 0x1e6429a85290f7e 0x1cc45685330fee 0x11bc3f0856d062e 0x232c37043098186)) (q (w 0xf7c14b898b1156 0x27d43f7827f075e 0x9441298417082a 0x25d415e82bf0496) (w 0xa3438285df0bfa 0x1f843ef87130f32 0x2bc3fb84230f7e 0x30c23785330a52))) (q (q (w 0x9fe18487ad00e6 0x1efc057829907f1 0x72e23481ca8613 0x11ba18bc17d15a1) (w 0x2042e643f98186 0x24fc616446f8106 0x2e3c49f406580ca 0xd0a2cfcb7f079e)) (q (w 0x229a2f0c25106c2 0x1cdc54c8b3311ae 0x1efc1db85ae8bd7 0xfe408a81210dc2) (w 0x1eb458f81390256 0x18439b808301da 0x1a7a2f8c8d707fa 0x2c7c3cc849116da))))) (q (q (q (q (w 0x173408c80e70f5a 0xfe446b86bf0be2 0x17c609583fd0e6e 0x17c412ec11d04b9) (w 0x14d413f81388be3 0x17342f887cf015a 0x14a4057425d84ba 0x484184879884ff)) (q (w 0x24c409c8529020a 0x14cc01487f707f2 0x9762f887cf04ba 0x30c3a9891f038d) (w 0xfe42ab85ad018e 0x30c3a945cd8e6e 0x16562df85948be3 0x14040b7828705fa))) (q (q (w 0x94c0f8898f0682 0xd9c61989410496 0x1eb448482b90ea6 0x2c4c04b80e50d7e) (w 0x11bc46b80e70d3e 0x1734039807f0102 0x193c2f785ad0f32 0x1c142ab886b0afe)) (q (w 0x1c4c402881b0caa 0x18439b83f90fbe 0x200c12e876d018e 0x16f22dfc52501cb) (w 0xa4414480f9063a 0xd9c4a0824b04a6 0x2c4c3d689090572 0x177c03f80e70d3e)))) (q (q (q (w 0x23a4382857f0c9e 0x1c4c03985bf0fee 0x1cdc1fc87df0f06 0x1afc12e80c700c2) (w 0x211404b87991006 0xfe42d68556863b 0x16540b745bf8abe 0x71c39b416f85fa)) (q (w 0x7c439b846f02ce 0x31c1fc831d0b7e 0x1f3a17ec8030abe 0x219a18ec12b015e) (w 0xd9c48845958592 0x14e418e84bc8b7f 0x1cdc1a4822c8a73 0x17ac35f43498186))) (q (q (w 0x6422e6c80306e6 0x89c541419182be 0x82429285490322 0x189639b8539100a) (w 0x65c0d485390ed9 0x149440241a98e6e 0xfe42a383b50c5b 0x129232cc12b00c2)) (q (w 0x95c124843f02da 0x1e641cc828d0b1e 0x1eb440188810b76 0x1afc58f837306e2) (w 0x1b8432c87f70bd6 0xed41d983b7100a 0x21ac1fe87df0f06 0x151c18c83570cee)))))) (q (q (q (q (q (w 0x18409583f90e42 0x149c3df43718986 0x13d40e843b386e2 0x1c8422e83570a42) (w 0x1fdc1d988050c56 0x17341fc80610256 0xecc40288670dc2 0x4ac03083f90e42)) (q (w 0xdc61b887bf0a62 0x1efa1d9c5eb0dc1 0xfe42a383b50a62 0x16ee316812b00c2) (w 0x149c3df83b70765 0x1c8440183730d7e 0x4ac03083f90a8e 0xece1b887fd1416))) (q (q (w 0x1c02c80c30309 0x14d40db8737035e 0xdc43fe85bb08fa 0xecc40283b50f7e) (w 0x4ac03083f90a8e 0x18b4061802a8c5b 0x1ff439b85bb08fa 0x2f12316c3b306e2)) (q (w 0xdc43fe862d08e2 0x1b842e683b30b76 0x1c841d9880510ce 0x186095806107f2) (w 0x1ff426a81bd1505 0x18415f87990592 0x4ac03f865e8257 0x2fc416487fd09ae)))) (q (q (q (w 0x18415f87370f32 0x4ae24b825e80c3 0x20e40cb86250ed9 0x1f3a0dec737038a) (w 0x2c4a1b8c0610826 0x19dc435858f088e 0xe044bf88030abe 0x92412c887f06e2)) (q (w 0xfe43f084510f32 0x1eb429387bf0846 0x1f3c29287f70ffa 0x2bf212cc73700c2) (w 0x21fc1b843b38702 0xecc3f0852709f6 0x1cdc29285290322 0x1843e787ad04b2))) (q (q (w 0x964447892884b3 0x1eb403087cf0fc2 0x1f3c3f0892884b3 0x2a0a1d9c7ad00c2) (w 0x16c4c0849d096e 0x6a40de81c3138e 0x1db429b810b082e 0x1b841a6835104ba)) (q (w 0x13ec123885d0642 0xb4c1a581830f7e 0x1843e787e10766 0x96440287ad0e6e) (w 0xb6443a8158837b 0x16a429884fb05ce 0x1cdc3f084050552 0x6f43d680610f9e))))) (q (q (q (q (w 0x70c0bd830282b3 0x2874370810b0352 0x1f8420b83830702 0x1eb439b80610f9e) (w 0x1db40ac8259100a 0x56629887bf0a66 0x5643fb875d0df5 0xc7440283f9075e)) (q (w 0xdc40de87fd04b2 0x2ab424d891a82b3 0x6f41128a8315fe 0x81a0bdc73702b2) (w 0x6f6061830315aa 0xe0412c873702f6 0x1f3c3d681590706 0xbac39a415980c2))) (q (q (w 0x196c2a1854103ca 0xa6408288e30d8a 0x22742f581370dc2 0x39437d86550b62) (w 0x14941ca855f100a 0xfe43c187131006 0x1efc120823b0eda 0xd5c0ac83330a62)) (q (w 0xae415f82aa81cb 0x14e41d080490532 0xbcc4c8899f021e 0xd04129824b05d6) (w 0x1f7c38980d110e6 0x1efc03087cf0fc2 0x21ac33a85ed100a 0xfe437d88b70cee)))) (q (q (q (w 0x1e640ac85f1063a 0x39429283930d7e 0xa5c11d876d06ae 0x39603087cf0a62) (w 0x39403089650f9d 0x16e02d86e681cb 0x2a0c0d2890d0386 0x104c20b837b11a2)) (q (w 0x14c4292893b0406 0x1cdc03087cf0fc2 0x2b5a0bdc7fd01ca 0xe64541822515b2) (w 0x1843e78737082e 0x2ab424d860883cb 0x3940f24259831e 0x5ec39b82590ffa))) (q (q (w 0x7944868a8283cb 0x7960bd873704b2 0x2a0a12cc2fd026d 0x201439b81a9155a) (w 0x7944d0817b11aa 0x1f3c3fe80e50fc2 0x9620d4c0c300c2 0x7944d081a9020a)) (q (w 0x39403087cf0fc2 0x30c3a9817b0ffa 0xd040b781f08353 0x140412981d508d6) (w 0x198c26285ef0b5a 0x1c142ab868d10e6 0x268435f879901a2 0x1f3c1fc87e106ae))))))) (q (q (q (q (q (q (w 0x157c0ac843f00c2 0x19ac0e684ce82df 0x150c28085030e6a 0x1bec2b9889d0a82) (w 0x98c16f869f1036 0x105c1d7893f0f32 0x6a43df816f0826 0x1e0c38980c30ea6)) (q (w 0x1843e783f90fc2 0x200c2af80e50eda 0x149440287fd02f6 0x4ac25c40e58a66) (w 0xccc1128a83155a 0x4ae072873702b2 0x14cc11688871505 0x16a095c12b01ca))) (q (q (w 0x70c26984d50a62 0x4ac0d284b7121a 0x4b202dc0e50e6e 0x9744be40e58306) (w 0x16423781b7035e 0x1cdc02d81c70386 0x41458b83088257 0x16b40f880c7026e)) (q (w 0x89c18e87990aae 0x5d40be8a83044a 0x1cdc1fc812b02ce 0x1843e7805b0fee) (w 0x1ff202dc0c30ea6 0x12cc1ab8803104e 0x87c54184130406 0xfe43f0822710fe)))) (q (q (q (w 0x1843e7805b0fde 0x11745e2412b8e6e 0x536262814d02b3 0x5be3d689870f31) (w 0x200c10283810d7e 0x1fbc1fc8357029a 0xc7403087cf00b6 0x134c1498348829b)) (q (w 0x217425f8b150ffa 0x19840a68413075e 0x4ac402831d0caa 0x1f3c39b83f90fc2) (w 0x4ae3fb805b00c2 0x53603084170f9d 0x9a423f81b9024d 0x8f411d895d09ae))) (q (q (w 0x5ee5138826824f 0x1fbc03087cf07f2 0x49c3fe880300b6 0x4ac39b805b03d2) (w 0x6963f080610f9e 0x8ec0d2893b0299 0x1f8403087cf0256 0x18ac2cb8170829b)) (q (w 0x49c3fe814d057e 0x1f3c39b87e1100a 0x1fdc0f4805b00c2 0x25ba093c3f90256) (w 0x16c3f787bf0c72 0x8f43fb8973029b 0x49c1fc87050bbe 0x1e641388279057e))))) (q (q (q (q (w 0x49e03087cf0256 0x105c592835702dd 0x1afc02d87ef07f2 0x1843e7823b1856) (w 0x49e09581270fc2 0x200c2af88cd0ff9 0x2bc3f084170d0a 0x1db20b7c0610f9e)) (q (w 0x22dc13f88ab0216 0x1b843df814d0bb2 0x25c41d783e107a2 0xafc13c82710f32) (w 0x8f409380af02de 0x1843e787f70256 0x1f3c29280ae824f 0x41432d40af80c2))) (q (q (w 0x1dc15b8139050e 0x94438a85df00e6 0x1c4c3df896f0e0a 0x16c3f783f90fbe) (w 0xafc2988263047a 0xb743fe827104f2 0x2bc16f869f0f32 0x1843e78971075e)) (q (w 0x23344374077824e 0x200a057c0610f9e 0x2bc3fe88e702f6 0xfe43f0823b00ee) (w 0x16c3f780610f9e 0x2174299834880ef 0x16c3f0841310fe 0x1dc09380610f9e)))) (q (q (q (w 0x1fbc1fc882706ae 0x1264556406180b6 0x19a4541819509a6 0x1ff439b812700b6) (w 0xaa030c51300c2 0x1cdc02d87e10ad2 0x200c09381e90406 0x24a202dc5f100c2)) (q (w 0x16dc02d40618d6e 0x14ac1c086c106ae 0x1dc29286c280ef 0x2be29986ac80ef) (w 0x1aca03bc077005e 0x14a429a86c30042 0x1772093c02f0d5a 0x1144124897f142a))) (q (q (w 0x1954327851508ba 0x1acc27b8559051a 0x14d402d84230d86 0x1b041ab852f0a52) (w 0x1abc03b86bb0702 0x127c268412b824e 0x74429f845d0d7a 0x16a0a6c6b70a2a)) (q (w 0x53427b816f8a5a 0xe04360837906ae 0x49c32a86610c9e 0x1b0a0a6c0770d76) (w 0x5360a681718a4e 0x1b040a6855902e1 0x21ac2c7414d8702 0xb3441a86770492)))))) (q (q (q (q (q (w 0x19f20b8c4c30abe 0x24a435e8171095e 0x1b041bc85230846 0x53435981270702) (w 0x21fc03b86bb0d5e 0x16a0bdc37f0d6e 0x1841d780450252 0x53409383810d82)) (q (w 0x5c2030c17b0d86 0x18a42d341a58846 0x19f42ac867702e2 0x128438686a512d6) (w 0x1b0c2ac80610d7a 0x534359828d02f6 0xdfc35b812b0d5a 0x1dc35d83810d82))) (q (q (w 0x742030c1270d5e 0x1144c1412b89ee 0x18ac166867d0a5a 0x1abc35d86b7126e) (w 0xe04360845f00ee 0x1b0a03bc0610d72 0x49c35e80770a46 0x13dc29486c280ef)) (q (w 0x1af41ab81270efa 0x1dc02d83810d82 0x131203bc0610d72 0x117c03b86ad005e) (w 0x1ae41ab86bd0abe 0x1861c086c100c2 0x16c19885b70d85 0x24a203bc02f0d82)))) (q (q (q (w 0x1ab403b852d008a 0x24dc030837912ba 0x1de1ab83810d6e 0xde4030895d063d) (w 0x261434640618d6e 0x1b0c2ac807706ae 0x5361c086c100c2 0x13dc0b8c52f00b5)) (q (w 0x184361814d02f7 0x1861c086c100ee 0x145a03bc17b0d81 0x49c32a864f02b2) (w 0x1b0c03b86c10ab2 0x14ac02d40778a66 0x19842338412829b 0x1b0c2ac80610caa))) (q (q (w 0x1dc356802f0d82 0x2bd417f845880ef 0x14b402241598822 0x13dc02d815902f7) (w 0x1b0c03086b700ee 0x18420940778d82 0x18740bd880a82b3 0x1dc03086b702b2)) (q (w 0x5ee030841680ef 0x3be14280ef0d55 0x2ba0d4c7b10b1d 0x9240d486bb01de) (w 0xc843528351069a 0x1b042ac892907b6 0x257415f80610d5e 0x8402d817b0d6e))))) (q (q (q (q (w 0xe1420940af8d86 0x18403b86b7015e 0x2bc13986b2815f 0x1aca057c6b702f6) (w 0x1abc35d852d0352 0x924093852b0ab2 0x142c17f86c1069a 0x5ec15f895d015e)) (q (w 0x18435b86c300ee 0x1de03086b704ea 0x24fa045c08b088d 0x164435440af910a) (w 0x5ee22386a881df 0x1aea0dcc41d0ae1 0x16c27b88290a66 0x1dc29786c30d7a))) (q (q (w 0x1b0420983af024e 0x1120e8c52900c2 0x86c5a040af815e 0x104a0e8c1d10406) (w 0x79603086b7015e 0xaa4407861105cd 0x156c085882484b3 0x21fc35286b30d86)) (q (w 0x9641cb896b127e 0x1adc0f2805b02b2 0x1ab406186ab00c2 0x105c03b86bd03a2) (w 0x156c40b415980c2 0x63c5a6800484bb 0x15dc0eb8207041a 0x30c35581270aae)))) (q (q (q (w 0x74435681e500b6 0x1af40ac86c10abe 0x186030841700ee 0x4a4412839b109d) (w 0x83203bc4f703ae 0x15dc0acca3b169e 0x54a0e8c1d70b5a 0x22a0f2c1130222)) (q (w 0x1a9a045c6a91666 0xce4475811701de 0x12ec47586a681df 0x1ad40778b5717d2) (w 0x1744ab86a881df 0x12ec35380790272 0x9a4073817a84d3 0x9a6061887082f7))) (q (q (w 0x9ce35e80d10ea1 0xbc435983670f81 0x2e4213ac343068a 0x24b213cc3db12ba) (w 0x2bc398427f82c2 0x1a72149c43d0c3a 0x1d4214cc6a30ab6 0xaa606187570ab6)) (q (w 0xb4e3ed855b0fcd 0x30c3a8855f0ea9 0x2b6c1c9891c85fb 0x89c2c042ff835a) (w 0xc76291805a8613 0x89c5de856316a5 0x103a18fc63d0406 0x4e2198c16102c6))))))))) (q (q (q (q (q (q (q (q (w 0x81a1a4c8470246 0x58c13f43718186 0xe042e580b084ff 0x5fc058438586ae) (w 0x10f45eb83570702 0x21b435b81d70a4e 0x30c291889f00b6 0x144c1138553000a)) (q (w 0x2d2c495417f8406 0xe561138553000a 0xe54292821f15d1 0x5fe2a9800502fe) (w 0x22f410f84b30611 0xc262a9800502fe 0x5fc1848a0b063d 0x30c505872682ff))) (q (q (w 0xc2410182fc8613 0x89c061817f118a 0x89c1018aa282ff 0x20da17ec21f02fe) (w 0x5fc55182fd0966 0x154c0028227043e 0x394060813082ff 0x20c181815303ca)) (q (w 0x9fc3928aad0186 0x8ac03781c70cca 0x1640af8201178a 0x65426b82e3031e) (w 0x22ec1a38553000a 0x3061b8805982fe 0x2ed40e180d902a1 0xfbc01f81b70346)))) (q (q (q (w 0x2a6449680650696 0x30461680f703fa 0x22ec1a3827f00b2 0xfe0bf8553000a) (w 0x154c4284059840a 0x2f0c2ad871a8183 0xec05d80bd03be 0x3e41a082970072)) (q (w 0xfc1ab893b01f6 0x5fc19882d30c7a 0x17bc40f8583027e 0x2a9c29683ee8073) (w 0x259420b8413101e 0x59c0f885ab0072 0x3a431e82a9007e 0x154c002807f0532))) (q (q (w 0x2c401cc1c302fe 0x6c406180c701ce 0x20c040815d044a 0x154c00284890182) (w 0x34401c403b82fe 0x4dc05a89950162 0x20c040815d0076 0x12240d882250182)) (q (w 0x30c31e88a10552 0xfc0bf8553000a 0x2ea4015403980b2 0xfc061820303de) (w 0x154c00280391182 0x5a40b589528073 0xfc0db81ee8077 0x154c00288c10072))))) (q (q (q (q (w 0xfc0db8488807f 0x1f0201cc03902fe 0xfe01c87f915de 0x12344c5853b0e85) (w 0xa3401086770c52 0x9b40d440598072 0x16742cd82550b82 0x18641468493033a)) (q (w 0xfa05dc0390cea 0xbbc05d804914a6 0x129c254805905ee 0x6e424687ff093e) (w 0xa3433b84930c52 0x107440387c10042 0x14cc3fc85290a6a 0x1e143f8852f00b6))) (q (q (w 0xe43cd82090fc6 0xaf413289ac80b3 0x1e140008049007e 0x1f0414684870fc6) (w 0x12657882bc8003 0x16742cd85c1049e 0x1e142538001033a 0x6d438285df0fc6)) (q (w 0x18a448b828d091a 0x601c87c10cee 0x150459a82210bf1 0x201c00084dd0072) (w 0x1e6c10489c70a52 0xbbc17b86550cc2 0x16421f87c105e2 0xb3451240018072)))) (q (q (q (w 0x1f0401f8455057e 0x65c29a80390ff2 0x14cc3cd898500e6 0x2cd205dc07f0d42) (w 0x14a440384730556 0xb3416587ff0fa2 0x401f898b057e 0x14bc02d85350f82)) (q (w 0x1f9403980bb00b2 0x14cc3cd89850ff2 0x601c807f0d42 0xe0c18a80451711) (w 0x2ee0a286a680b3 0x2a6c00ec01d0ee1 0xe438240bd805e 0x39611787f48183))) (q (q (w 0xe417884f70e85 0xef425587e881d3 0x28c415c417f8072 0x6d6279805a833b) (w 0x108a0dcc42500b5 0x136c18641df89b6 0x8ae01c840c8443 0x1462117c0390811)) (q (w 0xe428d424f8072 0x99601c851484ab 0x16a136c4db0615 0xe42a1427f860e) (w 0xaa601c840a8533 0x1502169c039080d 0x136c29b42ef8072 0xbf626d842885ef)))))) (q (q (q (q (q (w 0x16ba183c03909f1 0xe433143098072 0xc3601c86728617 0x16a18ac4db0949) (w 0xe432a431f902a 0xd1e01c868c8663 0x19d21a5c0390aad 0xe437d43718072)) (q (w 0xe6e01c8676872b 0x1c221d9c0391315 0x136c2cb43f98072 0x102626d8a74880f) (w 0x13ba105c0390415 0xe4390440b8072 0xdee26d837a881b 0x1ce21d3c4db074d))) (q (q (w 0xe43a1440f8072 0x108e26d8a668823 0x2912212c0390a8d 0x136c546442989b6) (w 0x119e01c864088b3 0x1772235c039102d 0xe4245446f8072 0x122601c8bb288e7)) (q (w 0xfca245c0390979 0xe441143f38072 0x126601c8824892f 0x74a24dc4db1059) (w 0xe42eb41d38072 0x129e26d8aec894b 0x1312255c4db0ee9 0xe442144b78072)))) (q (q (q (w 0x125626d84948973 0x96a25ec5db00b5 0x11402d425b89b6 0x12fe01c865a808b) (w 0xa0a23dc47b00b5 0x2aa402d42838072 0x133e01c8892898b 0x1152249c0390925)) (q (w 0xe443044558072 0x135601c892e89a3 0x252226ec03910e5 0x136c47844ef8072) (w 0x13e6482805a89e7 0x15320ffc1ff00b5 0xe438a44fb8072 0x145626d87888a17))) (q (q (w 0x1c228bc03914d9 0x20c2038c03909b6 0xe42d145198072 0x148e26d87308a37) (w 0x1582287c0390a1d 0x136c217452b8072 0x62e0c5805a885f 0x16a27ec03909f9)) (q (w 0xe42484107820e 0x14b626d865c8923 0x692297cb9500b5 0xe40d441a589b6) (w 0x2be057805a8353 0x1da12cc4db04b1 0x16402d40398072 0x16e17d8b8880b3))))) (q (q (q (q (w 0x1d8409283f903fd 0xe5444e88b70b62 0x1de3e987b30042 0x245a0ffc29f0441) (w 0x57c46c4221883a 0x14a429981a6853f 0x177c4ba8a8e85f7 0x1bd42e980c1059a)) (q (w 0x8542b680130c02 0x4e45b680730102 0xbec29980c311a6 0x136e198866085f7) (w 0x841e083a50181 0xe942948876874b 0x18044548465020a 0x234c08e86f50a66))) (q (q (w 0x84208ec2fb0232 0xbee08583c108e6 0x1b220d5c0810355 0x47c089874507f2) (w 0xe6c20e8b6e8a6f 0x1ecc1b087c08a73 0x1d6c22a875e8a77 0x14010872888ab)) (q (w 0x743af453f8e76 0x14a448c401d805e 0x75c18545418a4a 0x150656485408a87) (w 0x1d7c017800502ce 0x16b451d85270a52 0x1d7c017831d0696 0x1d122a3c5270a52)))) (q (q (q (w 0x151e29385470186 0xc222a6c4bb17a9 0x1d6a2a9c761157a 0x155e3b587610006) (w 0x12c4af84bb1121 0xd3c25d86868ab3 0x1d1c3d283e90922 0x157e0a083088ab7)) (q (w 0x1aac2ad81170d92 0x1e941bf83870e8e 0x1aaa1c3c357075e 0x4a43aa83890abe) (w 0x24fc3ab86c90e8e 0xebc3a58897022e 0x295c3a7455b86ae 0x19bc2fe87511156))) (q (q (w 0x4143a383eb0182 0x10141ab83af0e82 0x15862ad87450e96 0x158e3aa85b70ead) (w 0xd5c3d2838107ba 0x21a41fa81888ad3 0x1a1a0c4c0c10bfa 0x1aac12d80910922)) (q (w 0x540c487550712 0x15a43a38561069e 0x91c158855b0e8a 0x4143d286eb0e92) (w 0x10141ab83af0e82 0xe9c1a883270e96 0xe9c3a08351070e 0xa0c1d487448313))))))) (q (q (q (q (q (q (w 0x4143d281890162 0x4043554189875e 0xd5c3d283090282 0x164c4d08b8a8203) (w 0x4043a383d107ba 0x1d2c3648189015a 0x1d540948757075e 0xa0a080c7a5075e)) (q (w 0x217c35541898216 0x164c3a383090282 0x1d5408081290eae 0xccc1ab83af0e96) (w 0x1d1a080c6c90f4a 0xe241c086ab0abe 0x1e941ab83af0202 0x50441741018d92))) (q (q (w 0xea608e8004870f 0x40608083f58f4a 0x156e3aa87a50c3d 0x151c47181a5143d) (w 0x156c3ab85250e9e 0xd5c52887510e82 0x1d541bc837f0f4a 0xfd439e83810816)) (q (w 0x24dc08089830d0e 0xc3a841018e96 0xedc293874486ff 0xd5c1c383090eae) (w 0x4043a381410f4a 0xf1c09443f58d92 0x157e11389e48ab7 0xe243aa855b0eae)))) (q (q (q (w 0x4043a383f50d56 0x2242080c7a50d92 0x2ca41faca9d17d2 0x15860a186ab0d0e) (w 0x92c3a045698282 0x160e51787408b03 0x1cf408585250da1 0x1d1406085fd0a52)) (q (w 0x40405887a50d92 0xf3c46f45978a4e 0x1c5a2cdc74b1276 0x22440cd80150b02) (w 0x41429b811b0422 0xba43758749075a 0x14d42cd873d0e9e 0x24ec14b83cf0a62))) (q (q (w 0x17f419886610e96 0x1d141a0834b0aee 0x137406085ef0b96 0x165c3ab87a506ae) (w 0x20ba26ec1010162 0x13743a383870ac2 0x1b241ab85cb0e8a 0x165c3ab80c10bde)) (q (w 0xe1e3d281010162 0x15c08d82d51121 0xa0a26ec13b026e 0x13743a283c1049a) (w 0x1d5c3648387018e 0x1e9408080b10b2e 0x4042db87548203 0xd5c3d285970eae))))) (q (q (q (q (w 0x1d140d28bc88203 0x2c429285270e9e 0x1d441c987550706 0xafc5bb868703fa) (w 0x1e9406085df0556 0x4043a583910e82 0xe741dc8238834b 0x26c06b84fd0afa)) (q (w 0x172c311863f003e 0x1cfc375874905e2 0xa5c1c180b101ea 0x3042fe85ef1342) (w 0x1df43a083710c86 0x1d5c59c826508d2 0x1e94198864f034a 0x4040fe875106ae))) (q (q (w 0x26e1c987550e96 0xeb409880ab04d9 0xab404d8745022e 0xe3442e82ab054a) (w 0x1d2c1c183911342 0xab44ad409b8202 0x1e844ef40ab848e 0x9041bc832b14b2)) (q (w 0x105409c81370156 0x35e08b83d312e2 0x6ec028808900dd 0xa8a044c131026a) (w 0x32c04481050b06 0xcfc1a0801f018e 0x30417885ef0bfa 0xc3c1bc832b0162)))) (q (q (q (w 0xd5c37587490482 0x35c3a286ab0f4a 0x40420a874b0136 0x172c2f68370803f) (w 0x31c07680b10113 0x4d416a813a826b 0x26c06b8745069e 0xd5c08087a50e96)) (q (w 0x25c420a801f0156 0x7e04d81010e96 0x10141f08b910ac5 0x1e941ab874b003e) (w 0x5d4470401f8202 0x101413883528137 0x1d1a055c0e10e96 0xf8c43f86c90282))) (q (q (w 0x8a436441358e96 0xc72123c141034b 0x1a1c1cb82658b2e 0x1d1c1f086c9027e) (w 0x4d63558135048e 0x804123c2271189 0x9942824135826a 0x1d2c36481410e8e)) (q (w 0x9b6114855f0d56 0x50c3a382650825 0x9b434382290d92 0xf043a24135826a) (w 0x5343a78b1502de 0x7c3a883310cc2 0x1e943a5896514a2 0x1b2412081350eae)))))) (q (q (q (q (q (w 0x1b4192809084cb 0x1aac0a1868713ca 0x1b2413287470282 0x1d542ad814c80db) (w 0x4d43ab87a5040a 0x2463a381410d56 0xcc43308b150e9e 0x1a1c03682db0ea2)) (q (w 0x9943a38143078e 0x1d5c3d2874b0482 0xb4a036c6c9026a 0x11cc3a742658c06) (w 0x122c04886610bfa 0x1bb408583310182 0x1d143a383c70f4a 0x4d43ab8b2907ea))) (q (q (w 0x2463a58b890d92 0x140c33087350531 0xf041a38331096e 0x1bac18185350e8a) (w 0x4d43ab87a50e7e 0xd5c5c98751061e 0x2e6420984af0eaa 0x1aac0a087470e96)) (q (w 0x1d1a048c6c90122 0x4fc0a186ab13c6 0x1b243a580910d0e 0x15a41f5406d80da) (w 0x1b2403681350e8e 0x140c05181da8123 0x4a4085846b0e5a 0x8143aa86ed05de)))) (q (q (q (w 0xcc406086610bfa 0x16c3a283af0f4a 0x168409a87570e96 0x21c07a81470b12) (w 0x244364806d07fa 0x259c10182fe810f 0xac44b2801f008a 0x1b43a58241079e)) (q (w 0x11e2051c0870122 0x51e05881890a5e 0x22440a380e70bf5 0x1fc03e81810e9e) (w 0x1d1408583490902 0x1d043a8873d00ce 0x272c462893f065a 0x80c16f8adb05c6))) (q (q (w 0x1e943a588e71276 0x1b41d781350eae 0x1b2405180870122 0x11a43358298828f) (w 0xcc447183470cc2 0x1d4409480af160e 0x1bac1f789f505c6 0x1d5c3d2874b0e7e)) (q (w 0x24403683af026a 0x81c0c387550146 0xf20c0c087028e 0x60449f83cd05be) (w 0x1d2c0a388d5040e 0x28c043809100da 0x37c02e8912810f 0x1a1c09f86ab0276))))) (q (q (q (q (w 0x28e3648139010e 0xd0a0a3c14d0e9d 0x1d0406383410e22 0x1c021808109e2) (w 0x51a021c6eb0e92 0x4143a083af1156 0x17f402180df026e 0x1d1405880c10bde)) (q (w 0xf3c1ab801f0706 0x1d2c6158417052e 0x1a1c09f86ab0f4a 0x1b240368091010e) (w 0x37443240438146 0x2adc5da80d901bf 0x80401181350732 0x1d2c02184050146))) (q (q (w 0x21c343813f0d56 0x8e364806d0122 0x24fc54e80df0189 0x28c04880230e8a) (w 0x1aac3a5806d0086 0x1b240438687027e 0x8c11289e48047 0x1b63a582aa8087)) (q (w 0x25b4043c09b0e3d 0xb8c3a88997044a 0x23e43d283310c9e 0x8c048c74b12d6) (w 0x28c4b8806c8147 0x4bc04a40a38046 0x28c42e84050502 0xa6204ac0230e96)))) (q (q (q (w 0xcc41a3866b0cc2 0xc9c131847f0ea2 0x1bac1d7885d07be 0x1d5c3d2874b0e7e) (w 0x61c1ab8023026a 0x13143a740a38eaa 0x4d43ab8b150f5e 0x1d42062c6610c9e)) (q (w 0xa6424f80c509a6 0x7c1ab81350eae 0x70c38f40df8cc2 0x277c0828211032e) (w 0xcac1a58a070aee 0x63c3d282d714a2 0x28c20a821d0e7a 0x1d2c01189970406))) (q (q (w 0x249c42681ca825f 0x13143a784a112f2 0x37c1de83b90f5e 0x1d24318864f0cc2) (w 0x7c1ab873f0dd6 0x1d2c01180d70e8a 0x1d540c381350eae 0xcc40218415057e)) (q (w 0x80c051812f0ea2 0x1e944cb818f032a 0x25604a80230d0e 0x312051c40703cd) (w 0x63c0228b070662 0xf4c13d89970252 0x104c20b83af10ba 0x4d43ab87a50e96)))))))) (q (q (q (q (q (q (w 0x2543aa80430046 0x1d2c0968412818b 0x2c2c01140df8046 0x25406f8751018a) (w 0x209c043874c812b 0x1d542ac8b190f4a 0x5143438b0b132e 0x10c35580950e8e)) (q (w 0xdf404e40878046 0x131426b874d057e 0x177c2f78501053e 0x1cfc37580c1068e) (w 0x2c6405887570f4a 0x4d40c787550ab2 0x65404387510e82 0x5143438b0b132e))) (q (q (w 0x1aac04a87470046 0x14c414f409d8086 0x298c1da8745018b 0x265c0438751013a) (w 0x2543a38b0b0eaa 0x1aac01181350eae 0xcc457240238086 0x20ec2b840438f4a)) (q (w 0xf941d040878352 0x31c0678991057a 0x94426782eb05e6 0x1aac375874912c2) (w 0x3042fe85ef0bbe 0x1d4204ac74d0f4a 0x1d0404a81cf0132 0x5343a780b1160e)))) (q (q (q (w 0xf4c3a283e10eae 0x10541d78c0704c6 0x23e45ba801f0122 0x2463a58b7712d6) (w 0x7c04881710e79 0x11aa048c74b16ea 0x16842b281db021e 0x140c01b80bf0af6)) (q (w 0x1bac1a380fb01f2 0xcc42bf80230e7e 0xd0417582f3024a 0xde06085ef0112) (w 0x2c204ac01f0299 0x1d4450e8a1b155e 0xafc16684150556 0x3042ef87d5057a))) (q (q (w 0x2543d2874f051a 0x244343874b0e8a 0x2563a580d70e82 0x4ec09c8add069d) (w 0x25604a80730e3e 0x3b40588b07006d 0x4ec09c80c7069e 0x1e9403989310e7a)) (q (w 0x1d143aa80910d0e 0x104c266875707a6 0x32c27e40378d56 0x10c143831f0682) (w 0x2c458382530a16 0x1aac39f86eb0e92 0x177c15d82b90bde 0x112021c7a50182))))) (q (q (q (q (w 0x177c3ea80430812 0x24434387a50182 0x9ec1318271057e 0x13343ab83d30e8a) (w 0x1d041ed895d0ea2 0x105c3a5841310ba 0xc7c3a64037806e 0x10e3a087d50a16)) (q (w 0x2a6459985cf1121 0x13f204cc0730e3e 0xbc4141863f013e 0xaec285804304a6) (w 0x2ac05880990572 0xdc401b85df0c86 0x1d143a887410182 0x9c44ae826304f6))) (q (q (w 0x21741e983db057e 0x104c20b8757075e 0x1cfc3758749099a 0x24434387a50e96) (w 0x5343ea40378eaa 0x1d1406085df0087 0x1b415f809902de 0xdc00f80950722)) (q (w 0x283c1a140378f4a 0x1d409d80c70682 0x177c2f7804300e6 0x1e9437587490182) (w 0x256c058834f002a 0x101414b82ad0e82 0xe4c1c0893b0716 0xafc048868706ae)))) (q (q (q (w 0x5bc3a280371722 0x5e433040438e96 0xafc0a6874f0a2e 0x1d142668757075e) (w 0x9e43a8874102de 0x217413d852109ea 0x10c3a58b910826 0x13340514043806e)) (q (w 0xdc5c88043003e 0xf4c022401f8e96 0x1d8455e8424806f 0x1b6294853c8087) (w 0x154a048c2bf05a5 0xaa04ac76f1872 0x1eca04cc15f0342 0x14a43b3409d928e))) (q (q (w 0x2d643b0409f805e 0x4ec34088788147 0x39c47740ab91fa 0x1b403f8092817f) (w 0x21fc2828adb0502 0x1262049c3d900db 0x1b642948aa30216 0x30c09a822902c2)) (q (w 0x1b2049c093044e 0xf441ec80930f6e 0x1b4c09f86b280db 0x17dc34440938d22) (w 0x30c09a80b90a52 0x102459240cb827e 0x1a5c43f80cb019f 0x24c1ee83af027e)))))) (q (q (w 0x33a065c22907a2 0x8a436c83d107ba 0xc32067c0cb12f6 0x14a4365802f03ae) (w 0x4d406580cf0172 0x32e114806d0186 0x2e429481890d59 0x32c09380610d4a)) (w 0x8a41d7806d0126 0x6d87a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995523670302840),(1,4169401058206027333664),(2,1425470),(5,1026916933852004494),(7,125355869667467),(8,125355869667475),(9,657604719695413264),(11,8296332496021207130562548075782162),(14,138553096355903),(15,123707273224246),(16,8389353535),(17,12214255649),(21,1035927981598785704),(23,516155),(24,69823804853335500283633806),(26,100953570727747032017616910),(27,1013431426622922866),(28,37783396492986988508962871),(29,2089335797133432116889645822042122),(30,64080743203938902759145617),(31,614088989689316964235102109710),(32,6198790635633893277830),(33,554663030919910761391278473248),(34,121510666362994),(36,12323213264636560883782),(37,14429692051),(42,94017976098952),(44,8412728725735482728562),(45,1026944424796692625),(47,123709823836313),(48,123709487775768),(49,13651113095330943262770),(50,1085492869623144601),(51,95117957537931),(54,9335065932719427837985),(56,65894352897941621638152242),(59,76171182081803194372718621),(67,33069240163725754648991737571337750102851581501502),(68,4243161012903638188054),(69,968360241749172248),(72,1585381974309830744),(74,5030592244737567328718207595266080),(76,1035930730847658157),(77,127005338443921),(78,8265123215508995792923),(79,139103656788031),(80,2028471242300489109506482273075206),(81,8264979098125117898785),(83,972892429752672403),(84,837765748294303802),(85,67707778655975648854622241),(87,8412728729038178885746),(88,14362787926),(91,4612194984014522073136),(92,14362001441),(93,45944568216195854193926161),(94,1135026965348532287),(95,1008924524165546080),(96,3506238),(97,183),(98,138554640130217),(114,9150666053128802877545),(116,37783396492990838746046526),(117,11745321099),(119,8265127751547974066200),(120,118761685377159),(123,16175079569),(126,1121521666105204940),(128,977381185167450166),(129,9187577553474769576146),(131,1121528813870309490),(132,9187564044322872877229),(134,122407096840672632358789126),(142,14429937839),(148,563016481593065534),(149,4612231017211802509374),(153,12550791321),(154,139100435169313),(166,1925234),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,94912114609267250804744242),(173,92918531571846),(174,95117554827398),(178,194621209362531),(182,9335174029561080512725),(183,1794162),(184,1532018),(187,1396198905330753591),(189,118207701721112),(191,4612208498112677388350),(193,16175046873),(194,1035927981128999046),(196,34760011924705550338056221),(197,968391028141899890),(198,128655344132262),(200,1053970418393014441),(206,454633859402235799525011484646539853447182),(207,1842030524663947274),(209,11745468555),(210,139100435169308),(211,1135039612953518255),(212,3948013103325702045758),(213,15772016779),(214,1121520016770629777),(215,1053944578930204810),(217,8634112156672665083962),(218,1099002567986659442),(220,129208120270962),(222,1135043457284538520),(223,9298140883638609731611),(232,1950154853636857911),(233,34714700491650171653799959228928220677404614787106),(238,13872514559911175839769),(239,15705333875),(240,1049465169229766826),(241,1080966725309087856),(242,94018781536390),(246,963870386017124486),(247,136904499912876),(249,1135030266232520905),(250,118207567044691),(251,36223917336507185890803143574433398824),(252,1697920285397147670),(253,37783101309056311812685853),(254,1085492869622636697),(255,72543851193611646823170163),(261,34760417753075723381891134),(262,172627285393450),(263,37783396492987538063376410),(265,1414162721943142426),(266,12550848575),(267,15100256345),(272,109412029908202684592807978),(273,1761343),(277,1585320401054597152),(279,1585320401323098144),(284,14794739153262386675778),(291,139100436103222),(294,1228827),(295,206716307144792),(298,206716307046488),(299,827042477460455760500823244872),(300,616566683415326501548720259187),(301,981902925864427635),(302,563012079788113946),(303,8892371099301103132841),(306,1855536378965327952),(307,921139219441970303187357958226),(308,174),(311,111225787599529900205940815),(313,8855256894083166822423),(314,846825948315481241548315213846),(315,981886983818403975),(318,14020660535082456154190),(319,118211661160562),(321,4243165518152533000218),(322,37783396492986988307603485),(323,2028466291749516073564784185065478),(325,1053944579131515022),(329,5111783787105867728240463497011400),(332,208915598770268),(333,1630361895557636173),(334,1504253408134668358),(335,138554640253097),(336,114852565094406983399596124),(337,12765664862997775466522),(340,1585320401323032608),(346,11745304721),(347,1504246261309063238),(348,1504246261309063182),(349,1504246261309030414),(350,1504245711217672206),(353,13577366650333038239821),(359,118761685573767),(361,1585320401323098192),(364,129204361502859),(365,1085492868750647441),(368,111829881547431942942285874),(375,208915598835804),(379,1135035763589070963),(380,916177787583101432530488442964),(381,940939013525403961419945697309),(382,15436898419),(383,75264044999734753347379340),(385,9298276008123998371992),(387,1693419988063027285),(388,436899747295903776),(389,34088551858198),(390,391847256133091353),(392,37783396492990289057349664),(393,1121528814138876077),(394,8043753311868605218931),(395,127005338452103),(398,2072690),(401,1044962122311344342),(404,138555110105305),(407,8855274888140710928435),(408,3383358),(410,1414300715014643767),(411,4464634536726975152160),(412,14698127495),(414,1134973634403524686),(416,1540279456911474710),(417,1540279456911376406),(418,1540278906820018198),(419,66528238829630),(420,981886983818297482),(421,3539006),(428,123314123386405015691821122),(437,916113412467674390415538610231),(438,100949475365906288218857486),(439,74959156763271189135605788),(440,3440702),(442,93468018327591),(445,9298280537015010918515),(446,37783396411922196894187582),(447,594266228560839708080760864800),(450,846826250805483333048840445974),(458,3407934),(459,123709555286161),(461,3473470),(462,1558296054712647754),(463,1558296054712647706),(464,1558296054712582170),(465,1558295504352788506),(466,4612167953620597448730),(467,121510196109427),(468,14429937726),(469,15503581319),(472,14497276039),(473,3948017612972844769342),(479,1414190210337841178),(481,1117010915222438008),(499,8633733831765856927850),(500,1008927827197239452),(502,37782916796574629567373337),(504,12765583798204147130397),(505,871585959133831136440144814112),(507,827014676889565655717609332750),(508,940939013525403965817992208413),(509,8633783371911648034922),(511,37782879876059936313393181),(515,1135044009322422387),(516,981902930294153331),(517,3383355),(518,436897547735777312),(519,4243233078742872473638),(520,522480785270915134),(527,194620672491619),(528,9298167937122211668057),(529,9297807598024261525520),(530,436899746759032864),(531,15705358563),(532,1135043460908097651),(533,9150287705671201398812),(535,1666451723256750181),(541,15906201768),(542,16711983320),(546,9150666047630171045977),(547,11745280145),(548,13208332681419566997542),(549,1085496165607530621),(554,65893319844240297764012074),(555,9150593984536695742522),(556,9298276000426477133939),(561,123156577886304),(562,102814740168732),(563,36573843357957120254591001),(566,127006881923177),(567,3357663246472329019406),(572,9187577558973267247304),(573,118761685409906),(574,1135044011470176425),(576,37783101309053563839307802),(577,1058472918575866025),(578,9150666051479267508390),(580,206716307021912),(581,3959767066),(584,3579064710501731868689),(585,481939041164967978),(586,103371643597288691664085014),(587,106394622792095407274688544),(588,63225878470682),(589,76171477301709337948520510),(594,871585959134110364018242494496),(595,7505115550093174195750185911320626),(597,12618536779965616816195),(598,1558366973212639306),(600,16174940333),(601,1139543209359564969),(603,66527433523262),(604,72541305245629223711473726),(605,14429593735),(606,9150602993386829267058),(607,414381199000584218),(608,1135039063399170220),(611,127008962789590),(612,517946396431925274),(613,1013428126947156118),(615,3800425643785434152982),(616,32342566113845914806902846),(618,12987052816778924843040),(620,12215238719),(621,3121214),(624,7505115550092362133623752429551632),(626,1855551773537558620),(628,1876080),(629,9187564043226448232616),(630,639039),(631,871585958027008451779867836448),(633,916146359718113035512695078962),(636,9187564043226246914162),(637,76168082668444313947979808),(642,1139536065151565969),(643,117570471080877648846643206),(644,13355924648406880313355),(645,34155954825249060804501518),(646,118209245290641),(647,70730425021196976469295130),(648,138555110105300),(650,7505085835300621971024521898885170),(652,8276094665860160089353458796740640),(653,36574286205931623916429337),(654,9298276025712023183453),(655,4612122917624391122976),(657,623997044324473769616368795763),(661,871584749544235018415329902624),(662,69823878811473873017741427),(668,4243237584543737692202),(669,9150593986729276547159),(670,1523886),(671,16913219758),(672,16979976358),(673,517948045967941654),(674,10067517502),(675,2072666),(676,16980517096),(677,12765664863547799822362),(678,8265109705263225643104),(679,1544797898066550806),(680,1080983763846643793),(682,1425467),(683,72543814155940685725253664),(685,4612231017210728398877),(686,136905372803247),(690,14351864145614343323654),(691,14698127502),(693,14315123789751604543522),(694,14429937811),(695,1135043453391888462),(696,109412398870107956041179215),(697,3481969),(698,36574249186331140179812377),(699,3547451),(700,9150666051479267909830),(706,684613669787197518),(707,74962256293718157952106630),(709,11745411087),(710,1932092624492707862),(711,12322906976431257542726),(712,11745312907),(713,9335079445721964552407),(714,37783101264010418793480221),(716,103367400792108542871592982),(719,1121528813669064923),(722,3187043),(726,3547447),(728,3416379),(729,1040450275608043655),(731,563016481593032766),(732,1035908187906162790),(734,2028448957264014187361744988487686),(735,12618117929805699014681),(737,104576031414278396255363101),(738,118210050629785),(739,15052993570294320398402),(740,3318087),(741,12618090910408166268950),(744,13577312604388663763017),(745,1080944184179867760),(746,702641815480746012),(751,3514703),(752,103367622153040725921095702),(753,3187027),(754,1116972981198831736),(755,126455582449809),(756,3383639),(758,3449175),(759,3514711),(762,3383643),(766,3514715),(768,1053922586415644778),(773,827016490425324027076103684110),(774,4612122917624927993888),(779,109417084915129649931599914),(780,3449191),(781,3481959),(782,69521647356570215791648968),(784,122408203798455938494070850),(785,12618090910408166268998),(787,3416427),(788,3481963),(789,4612194984016132833342),(791,222109000089699),(793,136355079700632),(794,1040455773099180166),(795,9150404798711757217846),(797,1117015863091470423),(799,13651153631026661179442),(801,3449203),(804,1044962122311319761),(806,9150292205975515480184),(809,74962256289213459215810638),(819,136904567431383),(820,1117025214511497389),(823,4169401060405654708286),(824,1080990361923018823),(828,14429659163),(829,104580053358461655569883162),(832,7932780074412939157537),(833,1163291),(834,1139547610225058000),(837,125355601141907),(856,12987070831177367224352),(866,1414180314733232157),(884,14698274955),(888,1253439),(890,80273610948686),(891,122408351372412926619615298),(892,117659288272982),(894,981864992377716826),(896,123156577615968),(907,2332724718724998253256490438705158),(908,15101198429),(910,138550009200764),(917,1008901984512835617),(918,12765561280206010277917),(919,136904902541418),(975,59487983428382150590640564383324520527),(1028,129204831092790),(1032,9150666047626010296409),(1033,3449209),(1036,96217066496016),(1038,4612194984015730008106),(1040,842269349062525062),(1043,544997684231733310),(1044,4612208498113751253054),(1045,8855446079355061403737),(1047,4612122915973915475997),(1049,846820508149126327687409426454),(1055,8855419025868775497821),(1056,4612231017211466842174),(1059,1204366),(1060,1932092074401251350),(1061,16175079632),(1062,1711436585998581813),(1066,1117024664621424808),(1067,1396179110363324438),(1068,14429659278),(1069,14429667481),(1070,1026944424931295389),(1073,11409014799),(1076,3514721),(1077,3481935),(1079,132506252411081),(1083,1134987379708313724),(1084,1008886590141939808),(1085,837749804301860922),(1086,837755852756664378),(1088,14315123807345938333762),(1089,136905372737756),(1092,12765583798203610259485),(1093,7822338331537795268742),(1094,11745239063),(1098,136904499888263),(1099,1139536064883155144),(1100,68010194627865137105731722),(1102,3416445),(1103,125356071026856),(1105,10336018579),(1106,12550611091),(1108,102814740168794),(1109,12765628834750780792858),(1111,12282208403),(1112,3383631),(1115,3416411),(1116,1589834447854518322),(1119,8486484121853924925523),(1120,1974501),(1121,4464548965584940433470),(1123,8634112177563386011744),(1127,1135030266030686301),(1128,138554573168849),(1129,14429839495),(1133,14698127510),(1134,1135026963334570077),(1136,11745411217),(1137,1855549574514278488),(1138,9298212941231439978587),(1139,1121521666642018508),(1141,14698602643),(1145,12322888959833724805134),(1146,1693419988130209817),(1147,3416435),(1148,1121521666641600657),(1149,80273879416966),(1150,14429569159),(1151,1261591),(1152,131956428898385),(1153,13355827335),(1155,1666466560019808306),(1156,12322933991431280402446),(1157,13651108582383788974135),(1158,11745468558),(1159,1414193508872806426),(1162,12618009843414642122777),(1163,13355924648408021327914),(1164,1053944579131539622),(1168,131952670908528),(1169,12549873719),(1170,8707921675161204768911),(1172,1085492869623152855),(1176,12550643854),(1177,788210208669253766),(1179,1026944424662982860),(1180,539807147055622696829560471690),(1182,8634062595088545005674),(1183,1026944424931451080),(1185,1053962719596781674),(1186,36574175471422336863297558),(1189,8671005642625088069800),(1190,9298212975317508284491),(1191,1135026959375114318),(1192,12618036865563303231567),(1194,156548666258980209387730866219538066784262),(1196,1753174),(1197,8117522241875204046988),(1198,1085492869623087313),(1199,10537279627),(1201,10335952958),(1202,15101264077),(1203,1117016417008984216),(1204,8855274878243026100282),(1205,1026944424528289937),(1210,12322906976431257542670),(1211,886401642377635721902182555727),(1217,123709823754385),(1218,1531967),(1224,2028466290842674116885172300431366),(1226,1121520016703504534),(1227,100066833702966),(1229,13356005721448725102666),(1230,136905372786896),(1231,2028466291749516060052333485178886),(1233,16174096465),(1236,12765709902292852490266),(1241,13577312604388730871887),(1242,12987052816778052313120),(1249,689133765847531660),(1251,127005338452137),(1259,1080963972637270070),(1260,10336018567),(1261,1035946675981140168),(1264,13208413754460270772294),(1267,1044962122311319752),(1270,15100256337),(1275,1135033558256771143),(1276,16617114724944771795730637837180223498),(1277,100949475365906288218857546),(1279,1228939),(1281,129204361674891),(1282,981902926401323098),(1283,120956816359563),(1285,16980582641),(1286,127000640020519),(1290,1228815),(1293,132506655137993),(1294,8412728729038313152669),(1299,15101198425),(1300,118761684885575),(1303,16617195862012337906097615151594356742),(1305,1666466560019808338),(1309,1396179110363324454),(1311,14698340499),(1312,1040455773099180175),(1313,221207),(1316,3039579),(1324,963870386017198219),(1325,118761685926041),(1330,981868841540862042),(1336,12550643862),(1339,127008090284167),(1341,66498705311953524133896332),(1344,1261583),(1347,1135039612953886892),(1349,837769597793140799),(1354,12550791307),(1355,11745280135),(1356,11745304711),(1358,14698094739),(1361,102266125484090),(1362,15235121320),(1368,131951059804241),(1369,1134992874514653275),(1370,1008891537675518010),(1379,12987016787981905813536),(1380,11745468582),(1381,126456052441258),(1382,6346382602622079156360),(1383,15504023766),(1387,8855378519866314449039),(1388,1135030815786868892),(1392,1062978720112394410),(1393,123159598211216),(1395,8634116660276319584425),(1396,128655344132265),(1401,1896078671618916402),(1407,16108036313),(1410,9150422813659485626426),(1412,125355869667495),(1418,1711436585461702748),(1419,120407731691654),(1420,1117015867252736089),(1422,8634085150470546735193),(1426,1026944424528707788),(1428,10268844167),(1429,70730646787499311108554890),(1432,10537255051),(1433,11745337483),(1438,136904298914000),(1440,94569275523096),(1441,128654404550762),(1442,125355869692072),(1443,11544100942),(1444,1008926170479853643),(1448,67707889381477186628796509),(1450,47153494062834282639663137),(1451,702645114417979425),(1453,579425458483194356601281904807),(1454,94569275457552),(1456,126455381295206),(1458,1000293334991506301463919132706),(1461,10537345171),(1462,11745312913),(1467,1026944420635943057),(1468,1693419988130340967),(1473,1135009372424077454),(1475,7896044216647773003834),(1480,1121521666642018461),(1484,1121521666642116753),(1485,1139547610225057937),(1487,9297861641219789971484),(1490,774711501797384263),(1494,9298140877039728304144),(1496,981870485908709403),(1501,94569275555868),(1503,111829881506892948957519927),(1507,9298212975316300472413),(1510,16175136941),(1511,1053910490579599466),(1515,119858311528538),(1518,9150422813660022513722),(1519,7895909108658951888924),(1520,6346436651865592307745),(1522,9298275991627162722397),(1523,125355601141899),(1524,14698029195),(1525,594258372572194600644392763425),(1527,76170370100764090078830625),(1529,8855139800492855271457),(1537,1135039612953878697),(1544,8043618171440365453455),(1547,74962256266689966742110352),(1550,9150548933144977547322),(1553,8043618171438351753274),(1558,1085492869623152793),(1561,100949475365900790123339790),(1566,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f8401e82db17d5 0x14a45ef86cb005e 0x8f411d81410db2 0x12ec47585d48127) (w 0xebc1f48be90126 0x504114806d044e 0x4ec03f872a8127 0x64c04640cb81ce)) (q (w 0x1e409c805317c2 0x89c25d80cb0baa 0x153c2e540cb8282 0x14a45ef80d10d96) (w 0x225c36980cb0172 0x4d40a086d90126 0x24e114806d0186 0x3443b0802f0a85))) (q (q (w 0x30c09a80b90a52 0x21e2065c06d0126 0x33e25d8be911d6 0x2ad401785250a1d) (w 0x12ec05f8137020a 0x1caa067c0cf0f66 0x1e409c805d038a 0xebc04980cb019e)) (q (w 0x243a02ec22900da 0x1cb408585ff0aee 0x2c64048409385e2 0x16d4101803d10d2) (w 0x30c09a890f17c2 0x4145b6872a807b 0x1acc1ea83d7007a 0x2e429486ad0126)))) (q (q (q (w 0x17435a86a502f6 0x30c09a83af044e 0x1b5201ec22900da 0x2d5c34986b5027e) (w 0xf6114806d007a 0x17636581430d11 0x1b6176831b0821 0x1dc203bc0770da9)) (q (w 0x1d5c36188070aea 0x1d041bf87468123 0x16dc3e040938046 0x32e06880890f86) (w 0xdc2067c0d110ad 0x75c0ac40d78c86 0x1d845c3855681bf 0x3ee28e87d081f3))) (q (q (w 0xa8c300828d0de9 0x43e08281191152 0x43e08788b70729 0x77c087817d0061) (w 0x30c10a80b1152a 0xc629981390276 0x120c0ba81df0c69 0x2a94263410f8106)) (q (w 0xc6018810f113e 0x14a401885350a7d 0x43e54e80a88063 0x47e08d811f10f5) (w 0x2c52092c3c10a95 0x2614545412789b6 0x14e2096c16302c2 0xcc4471412f8942))))) (q (q (q (q (w 0x51e1c18a5a826b 0x8a424c810b0db1 0x30c3a58547063a 0x49a0acc5290eca) (w 0x1f640b787b7076a 0x1c740618a8b029a 0x13a40b1816102b2 0x138c37b8b6482eb)) (q (w 0x4bc20e85d10332 0x1edc29887d90942 0x1dec381842d076a 0x18c40eb81590e3a) (w 0x190c0ba87650816 0x2d840b48a8b06e2 0x10dc21c816708a6 0x30c3a5816102c6))) (q (q (w 0xd5c3378790825f 0x28ec0978179887a 0x5d41a585ad0e96 0x5843b280c31516) (w 0x10a45bc412f82c6 0x114c5b0812f0fca 0x10e421b8a3b02ce 0x102c32781590e96)) (q (w 0xd2c2d681750eca 0x58406181631516 0x5e422c412f89d2 0xed446087dd1052) (w 0x14cc3db87d90042 0x1c74097853502e2 0x860b1816102b2 0x4be061812d0009)))) (q (q (q (w 0xafc20b8383040d 0xe6c124886b0576 0x10e40b0843708a2 0x199c3c880c3025a) (w 0x6ba0acc0210f8e 0x58c0e08acd043a 0xd5c4714175825e 0xb9c48484171162)) (q (w 0xb401381750d2e 0x92413080070066 0x130c2438243047e 0x1f1c33387e508be) (w 0x1e440ac8b610042 0x4d2013c16102c6 0x8fc173841706ae 0x1f94061812d0486))) (q (q (w 0x130c01087c70cce 0x1ec02a81c4805b 0x36c07180ff1116 0x9c01682070996) (w 0x914121823f08be 0x199c3f2812f0186 0x5645b080210f8e 0x23043ee816102c6)) (q (w 0x1edc01c814c804f 0x14cc298871d0eca 0x58401387d90a4a 0x30c096874b02c6) (w 0x843e386670fca 0xb60398858804f 0x30c0b08207004e 0x9e01087c70cce)))))) (q (q (q (q (q (w 0x22341a14033959e 0x30cc5ae841706ae 0x17b409788c10fba 0x23cc15f825106e2) (w 0x58c37c803316c2 0xe6c435879102c2 0x30c01087c7025a 0x2d6c0e34055804e)) (q (w 0x4bc061814d02e2 0x1cc019816102c6 0xd5c267407b80aa 0xb9c09d8417018e) (w 0x1f1c0968243047e 0x1be43c880c30042 0x58c0198b61004e 0x15403988c102c2))) (q (q (w 0x1d9409087b68043 0x41406384990b32 0x1e443a58b6d088e 0x9c1b885ed0df2) (w 0xcc5b080c3025a 0x8403d816102c6 0x21240604021825e 0xce2108806804f)) (q (w 0x10741b881d715e5 0x15630085b910f6 0x6d203dc1d70c7d 0x2f9a06dc14d084e) (w 0x844b540e38042 0x84112889e825b 0xa7c25a84d2825f 0x8449b4135832a)))) (q (q (q (w 0x586010895c82b3 0x3a008c0210021 0x8407e400f8042 0x58e010892881fb) (w 0x22520bac0210d09 0x8444f41798042 0x6060108b9082fb 0x2d120c3c02116ed)) (q (w 0x842c941938042 0x6be010893e832b 0x21720e0c0211439 0x8400541cb8042) (w 0x73e01081ee8017 0x18720edc0210a09 0x840fe41e78042 0x7f60108b2483df))) (q (q (w 0x23e2108c0211611 0x84291423b8042 0x8fe01084ea847b 0x192120c0210d15) (w 0x842cf40658042 0x9160108b988487 0x2e6a130c0211859 0x8402d426d8042)) (q (w 0x166010805880b7 0xbfa13cc0210a59 0x84473427b8042 0x2be01080ae8503) (w 0x5ba010c021010d 0xbec3d9800503a2 0xd2c2fe86610aee 0xbc3e580c10662))))) (q (q (q (q (w 0x21e36a80c30e8e 0x5f2151c0d103e1 0xaae11282a595d2 0xaac57480870e01) (w 0x143a043c7610aaa 0x45409087b3119e 0x41406182150a52 0x14d45a442ad810e)) (q (w 0x3043e685df006a 0x21c10a8529034e 0x30c3e5807300fe 0xd615681390f1a) (w 0xd0a0d3c21f034d 0xe8414382b301aa 0x17bc20182c7097e 0xaea10fc0c10bfa))) (q (q (w 0x69c391419d833a 0x65c0244287890e 0x1dcc06084930bbe 0xa1c3ac802f0a7a) (w 0x12611b82330462 0x73a097c201025d 0x8dc48542878626 0x5343bf42ad846a)) (q (w 0xd5c25542b18092 0xed43bc81630826 0x1e1c3bb839d075e 0x17bc2fe85250a62) (w 0x8d411982ad0c8a 0xac615880490efe 0x1dfc15885330eb1 0x35c15640498092)))) (q (q (q (w 0x248c3ac40d7805e 0xac606082ad805e 0x1dfc4cd85290f0d 0xab41cd8629046e) (w 0x1243c080d70eb2 0x35c3ac85330466 0x8cc34183a28093 0x5bc3bb40d7846a)) (q (w 0x12415885fd01ae 0x8c43b982bd00e6 0x12615885df0466 0x1cfa06bc0730acd) (w 0x21da024c0490186 0x1932118c0ed01ce 0x64a119c04b0976 0x57c4a54235836e))) (q (q (w 0xab64c18158846f 0xc2420683b70aa1 0x89c2598a8a8563 0x14c457442b38186) (w 0xb1e0618243040e 0x2f3200ec0c50039 0x7454582070212 0x85437882b30186)) (q (w 0x7606184d90186 0x2a2a062c1af0825 0x14a40618203044e 0x57c37882068213) (w 0x2b9c04f42b38186 0x1ab460e80d1128a 0x1dbc1598a8b0402 0x1dac29e80b10212))))))) (q (q (q (q (q (q (w 0x88c294873d003a 0x27e29280c3005e 0x104c22e826f0ec1 0x9241d7857908a2) (w 0x22742b985bf0542 0x194432b87670bd2 0x30740ee89450c9e 0x743b584ed0ede)) (q (w 0x1ab4068809f0ee2 0x30c39e82230162 0x4260ef802f0ed2 0x31623b8aff0189) (w 0x1924191837b0831 0x2e1c1f640c5818a 0xaa0eec02f0d5a 0x1b2c0ee8761018a))) (q (q (w 0x80c5458225036e 0x1da40ef84a10212 0x1dc400e876b0a7a 0x27c06180bd005e) (w 0x30c05e85310446 0x2a6408f401d813e 0x14f405e801d021e 0x85404f80c3005e)) (q (w 0x5bc05e401d8186 0x27c4c2801d0186 0xbe22f8254803b 0xe8c023829d0b79) (w 0xd6c4c8846f073a 0x7402482f106ca 0xe8c28385f2808f 0x1244c88377057a)))) (q (q (q (w 0x53c2248706813f 0x7406040bd8292 0x42600e834a818b 0xd12087c04913f1) (w 0x77600e840f03d6 0x1af43e6882b0921 0x4dc063830a83d7 0x28fc3a881d70236)) (q (w 0x740b785350ed6 0x3042ef819c842b 0x1eac50a8223803a 0x104c20a8383057e) (w 0x20fc1dd87cd0f2e 0x1f6c3878097075e 0x1b7c10a80d90f7a 0x1512150c8a30222))) (q (q (w 0x5343fa42b3803a 0x62406085fd1156 0x1ef43cb81470f56 0x78c3b580b5020a) (w 0x44436f82150012 0x62600e82a11146 0xa0a15ec2050889 0x87c1324283803a)) (q (w 0xccc15e82b10662 0x4143de87db0e1e 0x743cb87cd0dbe 0x9242ef860a843f) (w 0x1ef41aa814d0182 0x743cb8215016a 0x1cc10f87ab0932 0x1dac08280d90276))))) (q (q (q (q (w 0x44410a800903c6 0xa8406187511146 0x8ba0c4c1890f9a 0x258a0f1c83f17e6) (w 0x20ac0f1421f803a 0x4444b142658f9a 0x740f542a1803a 0x16940b2891683d7)) (q (w 0xb1408788810336 0xbac0a682230fea 0xd0c1a084cf0496 0x1e5c3ed870f0b96) (w 0xe6c31480c10bde 0xaf600e80490f7a 0x1ffc11182bf0301 0x1cc15e836706ba))) (q (q (w 0xa8434e81eb0272 0x25c02587ab04e6 0x62435e87db0e1e 0x4443cb82150f7a) (w 0x22bc3a841e983d2 0x7d41f841e983d2 0x1ef43e6826503c6 0xf7424d41e38dbe)) (q (w 0xaec15f8415008a 0x26541ab81590492 0x743cb835106aa 0x4dc1a480b500e6) (w 0x3407380c10bbe 0x7410a81e90412 0x105c15f822283d7 0x1a7415e835706ba)))) (q (q (q (w 0xd24039800500fe 0x340f587ab04e6 0x1af43ed870f012e 0x7a43cb82090312) (w 0x7406182150f7a 0x1f3441582b0801b 0x17f40f141eb803a 0x7419880c10c06)) (q (w 0x1f345f981eb01ce 0x8540f486df001a 0xea43b5400d8312 0x5c20f1c01d001a) (w 0x20ac06182730112 0x8543de81e30f56 0x74006876b0312 0x340b8876a83c7))) (q (q (w 0x259456b800483d3 0x7a42e58357082e 0x31c3d580c10bde 0x4dc2948ad90ada) (w 0x46410a87bd0272 0x740f1800d0ed6 0xafc0ce8796800b 0x2241ab835d082e)) (q (w 0x1ef43ed870f012e 0x1cc06381890d7a 0x29c407387ab1262 0x78c00280c10bbe) (w 0x7410a800d0ed6 0x16006876b02e2 0xc22006c01d03e1 0x742db40c1803a)))))) (q (q (q (q (q (w 0x78e00e860c8313 0xc320f4c01d0615 0x7419841eb803a 0x7d600e866e83e3) (w 0xe52104c01d06e1 0x741cd4223803a 0x9ce00e83b284cb 0x8e2150c0490c41)) (q (w 0x12444042398092 0xaf602485c68563 0x5a162c0490ac9 0x7410540178092) (w 0xb5600e840c8417 0x103a16bc01d0c55 0x7420842db803a 0xb8e00e842485bf))) (q (q (w 0x4a2179c01d08cd 0x742374129803a 0x2de00e80b685ff 0x209a086c0490219) (w 0x1240e94309803a 0xc2e00e84b683a7 0x12e2186c01d105d 0x74001430f803a)) (q (w 0xc4e00e84be8007 0x230a18dc01d10c5 0x74420431f803a 0xc9600e84ce8647) (w 0x124a193c04906b1 0x742684331803a 0xd0e00e84fa867f 0xd1a1a2c01d0a15)))) (q (q (q (w 0x740384347803a 0xd2e024851880e3 0xdf21a7c01d06e9 0x741b74359803a) (w 0xd9600e859486b7 0x5fa01cc01d0071 0x7401f417f803a 0xee024803a807f)) (q (w 0x3a2024c01d0351 0x7409540e9803a 0x3e600e80f88257 0x820d4c01d0ab5) (w 0x7402a4021803a 0x9e00e802680ab 0x155a044c01d0111 0x7428f4367803a))) (q (q (w 0x49e00e812686df 0x2521b8c01d08a9 0x740494095803a 0x32e00e80ca8127) (w 0x1b2021c01d0085 0x74151406d803a 0xa8e08e8268803b 0x265a1bac82104d1)) (q (w 0x30c0f643778186 0xc0e061830283db 0x9a21bdc1c704d1 0xa74193437d8106) (w 0xc9e069833b002e 0x7a406284df0b19 0x142219dc0d1068e 0x1cc0e4437f8522))))) (q (q (q (q (w 0xa661df8298870f 0xe2e34c81450d71 0x135a05dc0bb0025 0xb142b5438d8c66) (w 0xb4c15f838c858b 0x7d435e80c510d2 0xe4636186b3076a 0xe4e13480d9088d)) (q (w 0xe56134807f1265 0x8360cb81d70419 0xcda197c32f0ea1 0x2a1a19bc76f17ba) (w 0xc2a1ccc14d044a 0xe76350839b86e6 0x11741ce839b0465 0xa8c0a283030732))) (q (q (w 0x10ac467830e8733 0x7d42e9430f87fa 0x2ac44af84bb0dea 0x1bf21cdc04b05a6) (w 0x257c25d8877076a 0x1a821cec04b175a 0xe741cd83730466 0x5040a28399061e)) (q (w 0xc740b781f10c06 0x108c1b98346861f 0xdcc0c443478d42 0x12ec4af823310ee) (w 0x5140258229068e 0x1fc1344233861e 0x215c06382b2868f 0x1b942d685290d96)))) (q (q (q (w 0x10ac37181890212 0x504187823316ae 0x2f82119c0c30046 0xc3e10186cb0436) (w 0xc3c112821d1545 0xc3e11982030282 0x22ac30084990299 0x12c25d80c30046)) (q (w 0xe6606285fd12be 0x1bf41cc82290739 0x2d1c10f8105022e 0x514025822512be) (w 0x8cc18782030976 0x6ec1a38040861f 0x8cc10184bb1776 0x1a02020c30f0282))) (q (q (w 0x9a2119c13b1662 0x2d5c02582331032 0xc4a020c1450082 0x5ec5ab430f85d2) (w 0x1b0c5f7812882f7 0x38a189c6c10452 0xc4c12d80bb0406 0x8cc02583fd01de)) (q (w 0xc4e020817b0116 0x5ec10182251681 0x29ec1a643998082 0x9240288057140e) (w 0x177c07882bb0176 0xc741c880c506ae 0x1abc02282cb0732 0x19f411980730626)))))))) (q (q (q (q (q (q (q (w 0x3bc0bd804b0116 0x10606183fd0082 0x1532028c0610d69 0xdf405540618096) (w 0x184025811310f2 0x2ccc13440618082 0x18409b80bf0117 0xb6401a40618082)) (q (w 0x1b5409f869304d2 0x2ae020805100c2 0x1a4c05580bf0565 0x14403086d5027e) (w 0x65415640618082 0x6243b840ab83b6 0x4fc36540bb8ede 0x7044ad40bf8d12))) (q (q (w 0x56c10340ef86f2 0x12c061838111a6 0xf4c204413f9666 0x104c20b80370396) (w 0xa4c12c4037827e 0x2bc01e8303080e 0x105c134811d006e 0xc7201ec0610826)) (q (w 0x5dc18e413f8932 0x42408285ad026e 0xf41c08303027e 0x30c0118037017e) (w 0x474030804100a2 0x2ac5c1403d84d2 0x47401e807f025a 0x70a01ec06104d2)))) (q (q (q (w 0xc84290834d089a 0x9141cb81e7065a 0x6dc0dd838104f6 0x4b4116830302be) (w 0x18615684128083 0x2fe372835b0dbd 0xe0c20b80af0825 0x4fe0be8268815f)) (q (w 0x4201ac03504d1 0x149c091415f8402 0x474113815f0452 0x216c42c805704d2) (w 0x384159411d807a 0x5ee1be885882ef 0x814288830f0369 0x21e40b78bd7076a))) (q (q (w 0x55c43b815502b6 0x41442c805702be 0x384057818b10b6 0x2be01e811d02f6) (w 0x36c2278ac90109 0xd541c48329097a 0x57413f80b308f6 0x15c0bb817b015e)) (q (w 0x38408e885b10b2 0x70c13440af807a 0x132402e8ab48167 0x9a428681c302ce) (w 0x442b68105036e 0x30c01180af0402 0x2dac42d80b5028e 0xa8c0914011807a))))) (q (q (q (q (w 0xf1c02f887881b7 0x47c0eb820f075e 0x4142ea80db0242 0x51c0f781fe80bf) (w 0x36e07088db025a 0x4861cf8a490c7d 0xba41a883570311 0x36c43c83b50242)) (q (w 0x171437e887b03ae 0x21dc082805f11b6 0x47405782050bca 0x15c00880c30046) (w 0xf4070885b10b2 0x4601e885906fa 0x4ea01eca9904d1 0x10240e5405f86fa))) (q (q (w 0x2be0ac8413008a 0xe0c089806901dd 0x39c180835080d3 0x3be00285d281b7) (w 0xe52057c0af03f9 0x47625d804b12be 0x2d0a090c3610615 0xce449e412d8402)) (q (w 0x4dc06c83fa828f 0x44c088860082ab 0xf9a0aacb2902aa 0x89409640298052) (w 0x300c0fa87f4825b 0x4c41148241075e 0xc943f58137014a 0xff458e81110f2a)))) (q (q (q (w 0x1d3c00880b901a2 0x29609686bb0186 0xa609b80290271 0xafc169831d178d) (w 0x9409d408f811e 0x44c300807d011e 0x22406288690052 0x34405281470f76)) (q (w 0x2c7405c80c30e9e 0x4b435d83fd0022 0x59c236830a804b 0x344397800d0ff2) (w 0x30c08485ad0e9e 0x1ac3ca83250fd6 0x17bc48a8249004a 0x1aec58e80d1018a))) (q (q (w 0x1d3c05c83fd025a 0x1aea012c0110186 0x9434d8145025a 0x4ec02989c2804b) (w 0x50c34d80790272 0x9436e81410d76 0xa41c986008053 0x1a6c0a086bb1652)) (q (w 0x9601286dd0286 0x4cc07580d90245 0xa61348b6d088e 0x1eec1db802505c5) (w 0x5544a1802880d7 0xb5416587948053 0xa6014869b004a 0x3c402b80b50c01)))))) (q (q (q (q (q (w 0x1ea442c8a5b10b6 0xd5c10287f906c2 0x164413440298052 0x14a422587fa80af) (w 0xc14073835080f3 0xb3c07881c680fb 0x1f43748600811f 0xff41ab8b1d011e)) (q (w 0xaac36e407d8052 0x149c29a87fb061a 0xc2a03ec07d004a 0x78c5e782d51346) (w 0xc3fa87bb004a 0x23e3ca807d004a 0x41c269843b0055 0x11f403c82f70aba))) (q (q (w 0x1e63fc80c31416 0xdbc36e82290ff5 0x943ca82c900d6 0xdcc03c87f50f76) (w 0x23c0148b1d0d76 0xa613483fd00fa 0x6600c801b05b5 0x6e026804f0661)) (q (w 0x9a2026c3631681 0x82c3a6404f8342 0x9a2035c7410e8a 0xc4004079838a) (w 0x224419878a80fb 0x82406885ed0113 0xa43e5406b80d6 0x23e01582688053)))) (q (q (q (w 0x9a4052c0c3046d 0x2a941088a40820f 0x115c0f187708223 0xc3f6412d8ebe) (w 0xcbc28a41318f26 0xaf2099c22311ee 0xbb4144801708c2 0x27ec164844305ea)) (q (w 0x2f412889511066 0x186406285ef0bbe 0xd9a00bc41d0412 0x1c5c013414188ae) (w 0x48622f81208287 0x1fc43fc82c9067d 0x51e3cd87c10ffe 0x1d420aac2730f35))) (q (q (w 0x1d04364874f03f6 0x2b1c26a879a82b3 0x57e24487e282b7 0xaa20bbca290b1d) (w 0x1ffa0bec2c1078a 0x26ca0adc4d502b6 0xd2a0c5c4310866 0x5f44da82bd06d2)) (q (w 0x6561da82ee82fb 0x1dbc3b8875f09ee 0x6520d0c1f10cc2 0x123a0cac1f10cc2) (w 0x18ba0ccc1990952 0x1245a341b58542 0x1dc20ddcb4317ae 0x1d6a0e1c75f06de))))) (q (q (q (q (w 0xba451941c592d2 0x1c6a0edc9db08f2 0x52c0a7870b103a 0x104c1cb81ae8297) (w 0x1e5417d86ce83cf 0x8ac358855083eb 0xafc4ce89d683f7 0x243413441fd8186)) (q (w 0x6de0db891883ff 0x22e2108c5850f35 0x5f630a817d083e 0x138c3e184f70f81) (w 0x13dc0fc88f48457 0x7e63e086b30f86 0x227445b85b103e9 0x8ce143826883eb))) (q (q (w 0x6ba11bc33b0d59 0x6be0f38245071e 0x2d82012c0250f95 0x90611281e78402) (w 0x2e2122c201168d 0xba090c0110242 0x1e5c3c9879b0422 0x1d7c2cc875a805f)) (q (w 0xc243b7427b8ece 0x1e7213fc7670ed6 0x6520fac78b03ea 0x2a5c2f2419589ee) (w 0x2a6435e42878786 0x3c210ac2150ba6 0x12ec09d834306ae 0x73a076c33901da)))) (q (q (q (w 0xa4e13481cf814a 0x1bf2154cbdd06cd 0x12c165887706de 0xab64a788dd073a) (w 0x9a20e1c1c50385 0x81427742bd8356 0x73c06f81a08583 0x4242bb85ad0a4a)) (q (w 0x12c0a940df84d2 0x2944698acb045a 0x149406182690356 0x126452180268343) (w 0x1f243c682f104a2 0x256406f87610f66 0x47a06fc5310342 0x93a0d0c137152e))) (q (q (w 0x1dc43b7845709ee 0x2ca0e7c1f10c9e 0x23f2059c15302a2 0x474559415184b6) (w 0x38425281f9092e 0x19ec2a84153818e 0xab406082e306ae 0x54c09b89ff020a)) (q (w 0x70c06285fd10d2 0x7e6298852502a2 0x3ec1b081fb00f9 0x180a03ec15b129e) (w 0x2564096807d0816 0x3ee298852503f2 0x174c37a83650ba9 0x2ec433d41f990ee))))))) (q (q (q (q (q (q (w 0x7e400280e7158e 0xd5c4808551023a 0x17f415680c105c6 0x7a20fcc0c510d2) (w 0x75c0fc89ff018e 0xb020fcc1510386 0x290409d41fb8aa2 0x7a420d80c7049f)) (q (w 0x28ec0b381fb177e 0x75c43485ad0c86 0x70c06281090412 0x149407d81f912b2) (w 0x118a07dc0df0a62 0x1b5401c87d10406 0x75c08485770d8a 0x3ec3b087b30fa6))) (q (q (w 0x8aa07dc5310a4a 0x24e20fcc1d7177e 0x384097835701d6 0x9a419b831110b6) (w 0x1dc43b783b509ee 0x233c10741fb8ebe 0x1bf409b804b020a 0x83e3e087c3140a)) (q (w 0x4dc115c1050931 0x67c0be42318462 0x1b8c5cf86cf051e 0x84c1d0829902be) (w 0x17d444e88130d8a 0x180c30286070aee 0x75c118822f0c1e 0x2d41a88357119e)))) (q (q (q (w 0x12c0738137020a 0x2ce0eb820f0166 0x3841348b330605 0x5440fd80b313fe) (w 0x37c292843f090e 0xad41f940b38a62 0x106c12f8207025e 0x744307864703f2)) (q (w 0x2cc4ac812d04d2 0x3ec29285310186 0x2f3411f40b381be 0x2562073c20308e2) (w 0x1ad443c851b0096 0x9a41d5812f1666 0x1f4427b82850daa 0x2cc3b087b30fa6))) (q (q (w 0x14c407d852501ce 0x68413440b381be 0x25d206fc2a901c2 0x1d6c0e282a9005a) (w 0x59c48c402d8ebe 0x4b6115859081f7 0x28ec134822701f5 0x16b406285df005a)) (q (w 0x4c207dc0290212 0x75c1b084f3002e 0x4cc0a0842f028e 0x30c29380fb12b2) (w 0x2cc10486430052 0x1e6c19e8062802f 0x117c13740638f26 0x234c14388770b72))))) (q (q (q (q (w 0x18c0f8863104d2 0x3ee104864303ae 0x129c07d86e904d1 0x190c47580df03ae) (w 0x2f9206fc0290412 0xd8429588f301ae 0x129c03180030592 0x25640a0815b03ae)) (q (w 0x31443485df01be 0x35e01482090c86 0x2b1c156800901f5 0x54c253806313fe) (w 0x1f40e1895903ae 0x21a4014801701ae 0x2cc1048643018a 0xb4400d80a08013))) (q (q (w 0xb5406082970932 0xba4081835701fa 0x5ac27184e709ea 0x1e5c0eb8a3b083a) (w 0x1d6c3c9878f0de6 0x82432181090b5a 0x117416b8266802f 0x144c081852105d2)) (q (w 0xb7c0bb82f88037 0x178c325801b09ea 0x76c13182b10472 0x2b1c1ab83190536) (w 0x1dac0d98367038a 0x31443485df0ec6 0x88c31382090c86 0x241c081401b8666)))) (q (q (q (w 0x1542dc82e9083a 0x15646988eb0dd2 0x89c18a82490375 0x2ccc156406382da) (w 0x80c02a806311ba 0xc1648ac706ae 0x82432180c510d2 0x4b42e9405591a6)) (q (w 0x9a44698055000a 0x2400b801b03ae 0xb12004c0b30052 0x185c0cc84ff0336) (w 0x139c17a85270f3a 0x5a40b584f309c6 0x1bcc0eb8a3b083a 0x16b43ad87930f1e))) (q (q (w 0x189c10486430212 0x50a00bc9590446 0xc9c14e82910032 0x27ec1b68ac706be) (w 0x1dac1b381c504a2 0x21a42ef87630ece 0x82430c80bd018a 0x2b1c19388568033)) (q (w 0x177c00182c90316 0x4242d680c510d2 0x85200dc1f10c62 0x19c409989150dd2) (w 0x2f400c82690036 0x30c0048959002e 0x186406285ef0052 0x2cc01a80b30412)))))) (q (q (q (q (q (w 0x216c2d9811e8013 0xaa40a0802d06ae 0x644242401986ce 0x28ec134816708a6) (w 0x6408485ad03be 0xa406285df0012 0x2a413440198166 0x2a0200dc8eb023e)) (q (w 0x1d7c021897510fa 0x3142ef8a770036 0x81407c401b8eb6 0xd9c0e283570036) (w 0x15043ce401b8052 0xaea016c79705ae 0x924480802d0b16 0x114c22d88e108ba))) (q (q (w 0xa451d826902ce 0x16b406285df03be 0x2cc00c801b0212 0x2605980350012) (w 0x89c00cc2a504d1 0x2a4469811e8037 0x10e134802d91d6 0x9a402ac0c31595)) (q (w 0x1d7c110819700c7 0x88c31380290086 0x1d7a050c7670eb6 0x82c13480c70342) (w 0x2844ac84570bc2 0x17bc3ad87670ede 0x152050c087018a 0x28ec1348167036e)))) (q (q (q (w 0x28608485ad0142 0x9a4054c23500a9 0x28406fc20301af 0x152423a8aa28143) (w 0x47c42d40f9844e 0x23d417b86ad01da 0x3e40e7877109ee 0x28407380870ede)) (q (w 0x632050c1f10c9e 0x28451d826902ce 0x2405981090b5a 0x194c0b388e08013) (w 0x29412286af05e6 0x1e5c3cd879308be 0x240a640a184d2 0x3b6004831c8167))) (q (q (w 0x240207cc00902dd 0x1e2c0fa836f023a 0x3ee111875b0f3a 0x216408980f10559) (w 0x233c08e84a510b6 0x21a40018ac706ae 0x19e44d44003818a 0x1ef40f1828d1022)) (q (w 0x256407d80031002 0x3142fe886900fa 0x253c13e40038052 0xab2078c1f10cc2) (w 0xd5c10180e30762 0x47448082d505c6 0x200417d86de81c7 0xb8c56381c50aa2))))) (q (q (q (q (w 0x31443485fd11ba 0x7c433081090aee 0xb24101892081f7 0x38c4ac820509de) (w 0x31443480f101f6 0x2cc07c80030052 0xe059803501da 0x5ec097800f0109)) (q (w 0x474252820110b2 0x7d43ad400f844a 0x216c6088858810b 0xd5c23d830301c7) (w 0x21a400788dd0182 0xaac134400f818a 0x14ec17d86e281db 0x15dc330803306c2))) (q (q (w 0x7c404a80c10bfa 0x23744ac80c50212 0xc74014800f01da 0x39c06b400f810e) (w 0x3e400780338406 0xe00480b30006 0x1d5410181fd01ad 0x30c3a2819506de)) (q (w 0x53406187470a62 0x30c00185250eae 0xa3444481a48013 0x3142fe85270e8a) (w 0xa43a087470e7a 0x3e06180030012 0xddc09b82030c6d 0xdbc3a28117010f)))) (q (q (q (w 0x30c3a389d70126 0x1d5c004874702b2 0x24e0618003001e 0x45c09b86370311) (w 0x30c3aa81a90d92 0x26a431b824c812b 0x2543a2828d03c6 0x30c06285fd0066)) (q (w 0x1d1c00787570126 0xc00480290e82 0xce0b7800f8186 0x26a43648105010d) (w 0x1d1414681e305f6 0x17f42bb86610066 0x1cf4062810903e2 0x1d5c01487410e8e))) (q (q (w 0xc004800f063a 0x9543b740038186 0x19fc17d86908013 0xa7c015400f8d46) (w 0xae0cb82690186 0xcfa019c22703cd 0x307413f4087859a 0x1fe42df86ba8127)) (q (w 0x104c12c831c812b 0x2ae59e83810156 0x9ea059c1050505 0x28ea060c6ad01a2) (w 0x15dc10685ad069e 0x13cc1fb80730212 0x8144ac80c103ae 0x149c10486430bde))))))))) (q (q (q (q (q (q (q (q (w 0x5d415f80ab063a 0x3c629280c50bbe 0xb9a07cc50d0081 0x259420b835304e2) (w 0x1f02070c0e10706 0x3ee3b7880707f2 0x38401bc0370605 0x11a07ec26901f2)) (q (w 0x82c12880d301aa 0x177c3af875b04f6 0x11e06285fd0bde 0x1cc1a2856f00e1) (w 0x75c10684e10392 0x11c3b7407191c2 0x4242bb80710dde 0x824321842f12b2))) (q (q (w 0x22fc03d87f2808f 0x3ba038c7670fe2 0x80454c8185008e 0x190c4ac80710186) (w 0xa5457040478412 0x24c4b3820d0982 0x15dc05281ab008e 0x53407e82690212)) (q (w 0x25dc2f240478a62 0x85437a86010b72 0x186413486e91532 0x1c654e80f50412) (w 0x5ba03dc2cd05ad 0x16c070895900e2 0x1bd403d860080b7 0x234c22f801310ee)))) (q (q (q (w 0x129c37480f9050e 0x23ac02181d704d2 0x4e104864302de 0x110c144843512a9) (w 0x266c1bf84e309ce 0x24420e84a702d6 0x16b406181d71476 0x88c31386430212)) (q (w 0x2541048619017a 0x10e06285ef04a2 0x2564049802f02de 0x16c0f8864f0026) (w 0x1fcc095816e8027 0x4c3f687f10fd6 0x1641d38a5a8027 0x3841c1885b00c2))) (q (q (w 0x48c029808c805f 0x1fc0c380d901fe 0x1eea029c44716da 0x1da43fc87fb06d6) (w 0x25dc0fc876e80b3 0x4cc02c8017083a 0x278202cc9590186 0xb0c12888e3036a)) (q (w 0x1fd43fd80e50f2a 0x16e31887d70ff2 0x1dc43ad807b0d11 0x1f0c166804880c3) (w 0x1ee351879d13ee 0xb5c15f8a270611 0x1b7a046c45f00f6 0x20042e982fb1666))))) (q (q (q (q (w 0x16002876b0f7a 0x1e6c3e080870d41 0x14c02d8005011a 0x15dc06285fd1532) (w 0x18640f886610212 0x9a401789590412 0x824321861900b2 0x1b6a029c02f0026)) (q (w 0x1fac3f982fb0482 0x17f402987670f72 0x19840848577018a 0xdc029c01303e2) (w 0xa2c103403784d2 0x2caa02cc0c300fe 0x305c56c82251666 0xdc029801300b2))) (q (q (w 0xd22009c2690186 0x104a01bc23b00fe 0x14e1c08b3d04b2 0x127202cc8d11249) (w 0xa0420a82af054e 0x8340b381c900b2 0x14c4ac80c11476 0x17bc0d58037040a)) (q (w 0x4242bb85ad018a 0x16613482fd0a62 0x1161c080450825 0xc9202cc0590299) (w 0x2564063841306ae 0x2c5401681a1075e 0x1dc43ad876904d2 0x5c3ca402d8ed6)))) (q (q (q (w 0xafc1c388f2802f 0x162c479405b882a 0x16c1e78281057e 0x59c4ac820d002e) (w 0x177c51d805304d2 0x4242bb85ad018a 0x7c433081af005a 0x33c35c402d80b2)) (q (w 0x14c01689590ece 0x16b40d7820502de 0x10452c402d8212 0x9a40618037088e) (w 0x1060168037840a 0x15c422082cd056d 0x1da40308689051a 0x1dac3b8875f0eb6))) (q (q (w 0x89415f81ba80b7 0x1eea03fc2030302 0x74a043c6dd0d8a 0x66422184a108c2) (w 0x1fc043841d00f6 0x5c0a4816904a2 0x28ec4ac8133085e 0x16b4061805303ae)) (q (w 0x7c433081090aee 0x16c10486430c32 0x88c313802d0082 0x23602c80c50bbe) (w 0x80c1128ba500fd 0x6c401d800c80ff 0x2d0c1a2807501a2 0x1fd434d86bb010e)))))) (q (q (q (q (q (w 0x1ec400403b8fae 0x4e413b81ec80eb 0x20c619800480f7 0xec007807b00e6) (w 0x9a4101807f010a 0x16c046804512b2 0x17f42ef8041040a 0x4242bb85ad018a)) (q (w 0x88c31381f10cc2 0x2d8201dc02d00b2 0xbec36d82250406 0x1d9c3dc87eb0fe6) (w 0x3142fe802d0076 0x7c433081090aee 0xcac44c402d80b2 0x72c041841303ca))) (q (q (w 0x5840c7822d038e 0x2940d5884b05ba 0x9a407b80550152 0x19416382688077) (w 0xe0c05a8a5a8083 0x72a02ac0e310b6 0xc0c0b181c110de 0x307411b876e80b3)) (q (w 0xebc177405b92b2 0x2ec27b83570826 0x198429287710ede 0x161a032c14d03e2) (w 0x104c034807f82ae 0x12e13c804b015e 0xc2c17f84691321 0x1e741ab8249060e)))) (q (q (q (w 0xd441aa87e70f86 0x1fc07780b504ba 0x4dc4ff8073020a 0x31c06680c90276) (w 0x12c05f80fb10ae 0x1940eb8a3b0292 0xff4017815100a2 0x16b406285fd0a4a)) (q (w 0x198432781090aee 0x12e0a6853103e2 0x107c30982a10311 0x1d7c27b80e902fe) (w 0x1463b587710ede 0x19643b80dd049d 0x93a003c0070c69 0x432034c00714ca))) (q (q (w 0xe424c85e5002a 0x184c0a7806500d2 0x1c21f8487083e 0x4242d68a3b02ce) (w 0x190c4ac81f90836 0x116a003c14d0412 0x59c52086351206 0x7e451d841b002b)) (q (w 0x12c4ac842f00a2 0x42410485ad0c86 0x5342988487087e 0x5cc13440398a4a) (w 0x14604082688097 0x9a2032ca0304d1 0x78413440698516 0x2e005826880ff))))) (q (q (q (q (w 0x9a2040c0eb04d1 0x271c13440838346 0x2462f38268811b 0x9a2049c1bd04d1) (w 0x26c13440018002 0x26604c8268812b 0x9a204dc31704d1 0x238413440a5834e)) (q (w 0x2be1d582688153 0x2e2002c00504d1 0x12c09f40b58022 0x12e10f80a9162e) (w 0x23ec19280dd0c75 0x4ec08d80c70173 0x240447980730272 0xe2a05dc0b50096))) (q (q (w 0x12c019c7c90066 0x8a4091404b8176 0x2e2048c21f0122 0x4e409d80c7015a) (w 0x2e605a88f300e6 0x12c04889010066 0x28400180c50bbe 0xc05a82bd020e)) (q (w 0xd1c0c7800a8067 0x1e6a025c1070152 0x2463c687970242 0xaf402589010171) (w 0xc06285df0122 0x1e4c16483588123 0x1fc43f687b90fe6 0xcc29880910f92)))) (q (q (q (w 0x21da019c003016a 0x233c5b586fd06b2 0x7cc4ad4091863e 0xdf41728ae303ca) (w 0x4d41bd838d00de 0x35c1168201031e 0x30c33482bd00c6 0x149401985310096)) (q (w 0x1ab406e811e8067 0x1cc48a81390276 0x1dac3ad836d04a2 0xa4c019404b8ec2) (w 0x12e02587668067 0x35a031c34700f1 0xe2a037c34700d2 0x12c00b80710086))) (q (q (w 0x17bc2ef80350022 0xcc293806f018a 0x35a00bc003016a 0x5c0b74043853e) (w 0x37c01985270086 0x12e019801a802f 0x1a4031c23500c5 0x4843de4069868e)) (q (w 0x1d448083590f72 0xd4014814700d2 0x12c02180b5002e 0x5e2037c0030066) (w 0x29640798123044a 0x87c1a3813b015a 0x1c600880c3040a 0x2fbc5ab8b151241))))))) (q (q (q (q (q (q (w 0x80c0388075040a 0xd4014804300de 0xcc00b81f10cc2 0x5e0258003016a) (w 0x21ea019c09500c5 0x17401e8b6b0116 0x18d2025c7610146 0xe44357405d807a)) (q (w 0x106c02e8b1900c7 0x14c427081f9028a 0x75c00880c30a4a 0x28ec0b382090c86) (w 0x53405a81090b5a 0xc00b80330096 0x1b5409287d280bb 0x2dac29287b3013a))) (q (q (w 0x1ad401e8879153a 0x59c032805d03d6 0x88c2d688b71476 0x12c0eb80b50212) (w 0x5c0a680030066 0xb4c112804c80bb 0x180c1028bef16ae 0x14c401980b503e2)) (q (w 0x1da026c5250406 0x1494480804d08c6 0x17429882030466 0x13600b80030066) (w 0x5bc0ef80151475 0x5608485ad0022 0x1cc1658091007d 0x7fc0428b57001e)))) (q (q (q (w 0x198400c80ed015e 0x22dc084857703e2 0x6c00a80b50446 0xa401a80330096) (w 0x560018017009a 0x54014c08100ad 0x894088800a802b 0x8145ab400b8406)) (q (w 0xd401980150016 0x5c0018011009a 0x561b180ca8023 0x5e20d81f90371) (w 0x30c00880230005 0x16fc506801c8007 0x1dbc3568b050012 0x149402380028013))) (q (q (w 0x44292803a8023 0x10401c40118006 0x1dba00ec0110006 0x211a019c7710252) (w 0x5c00381671482 0x15405880331476 0x30c0f78261075e 0x82432181090b5a)) (q (w 0xc0a680390a4a 0x16a003c01d0022 0x53401c852500b2 0xcd400380110006) (w 0x53408485ad0aee 0x2a8c033887a800f 0x14c25d81ad01b6 0x12b2008c0030702))))) (q (q (q (q (w 0xd740ec8413145e 0xd040f4838504a6 0x2c417880d1004e 0x1d7c3ad86ad0022) (w 0xc06186ef0ec6 0x4606285fd0bde 0x16b42bb8205066a 0x14c407382030212)) (q (w 0x1e00380df029a 0x10c00940178036 0x4e00b8003000e 0xdec06381670019) (w 0xb344ba80730276 0x3142ef80690d12 0x1da43af81090b5a 0x1dac293875b000e))) (q (q (w 0x4c0468484801b 0x8340b3800703be 0x4242bb85ad1476 0xc8c10b8188803b) (w 0x1dac250816f0067 0x5c3b8876f0ed2 0x279a01ac003000e 0x234076885515b2)) (q (w 0xdc40cb802f0006 0x1d7c2b8841b0942 0xc11186270eb6 0xe63b487710ed6) (w 0x24166846904ad 0x193c034868900c2 0x16b406285ef0bbe 0x7c43ad843f0212)))) (q (q (q (w 0x5c3b780070ed2 0x184c2e480390026 0x1d7c146857102ca 0x1d6c2508033006a) (w 0x1dc43b4876f0ed6 0x5c21f82230c4e 0x2600180070026 0xc6a00ec16f003a)) (q (w 0xbac245819d032e 0x1b740ea872d0216 0x2c4076808711ca 0x3142fe85df005e) (w 0x2406181090aee 0x743dd870b0fae 0x1a434d82cd002e 0x1c3ca87f50006))) (q (q (w 0x1c07680170126 0x94c251899e8067 0x163c24683a30496 0x1f9c3e1894d037e) (w 0x21340fb403586fe 0x1b4c1e583c90f82 0x2c5416b8199039a 0xd405b84a10042)) (q (w 0x279c0a582cd0836 0xf40588855000a 0x189c2ef802f0402 0x7c4330800f15b2) (w 0x3142fe81090aee 0x30c111808500d2 0x3b401980930006 0x4c0048007002e)))))) (q (q (q (q (q (w 0x29c0ae4009803a 0x6425880830306 0x300c0018261015e 0x4c00380170012) (w 0x6411283028013 0x2600b80070012 0x8340b3809b0c69 0x15dc00680139476)) (q (w 0x77c02981090b5a 0x1c13680f1063a 0x1c62006c0090006 0x198422e8b150c92) (w 0x77c02981f105ae 0x1c3b480030012 0x1d6c3b58689059a 0x2401681af02de))) (q (q (w 0x5e00687710006 0x2410182050021 0xebc0934011802e 0x2c6118b148033) (w 0x4402281f10cc2 0x1dc43b4876b002e 0x24006802d000e 0x15dc00940118006)) (q (w 0x77c02981090b5a 0x4e0018009000e 0x3401681af02de 0x5e00880030012) (w 0x5c003800d05ed 0x240068036803b 0x672010c003002e 0x1cb40ea807305d6)))) (q (q (q (w 0x1b74472808700f6 0x1eec38587d70f2a 0x3142fe85df0162 0x30c00381090aee) (w 0x8434d82cd0016 0x1fd400e8205008a 0x3401680070f2a 0x5c00880030012)) (q (w 0x25c1e4810e803b 0x1bf4144829109ca 0xae43da87c30da6 0x52c166890912ea) (w 0x1cc1be8051000a 0x2c03d8085001e 0x198411180b1040a 0x3142fe85df03e2))) (q (q (w 0x11406181090aee 0x5c00e80210026 0x1c006802d0022 0x8fa002c0090006) (w 0x8f4441400b89f2 0x282c6018a1b0016 0xc003800501be 0x4a440440058012)) (q (w 0x7c0808413075e 0x1d54001814d0186 0x1d02003c0c3000a 0x1d5c29387450b86) (w 0x40420983af0252 0x30c3a7801f0d92 0x3142fe831d0013 0x14061873d0eaa))))) (q (q (q (q (w 0x2c52005c0070006 0x2c3ab82d713da 0x1d34001875108be 0x7c4330874f0eaa) (w 0x2e00280c3000e 0x1c005801b0085 0xfe429887448017 0x42433085fd0aee)) (q (w 0x1b2439e840b018a 0x14943ab8003003e 0x360a680c3000a 0xafc058833f0e89) (w 0x5d43a080ab0a4e 0x1d3c005874d0006 0x3e00280c3001a 0x7c08080190825))) (q (q (w 0xf0424040118186 0x1d040b787450216 0x1b2439e80110027 0x1d440078757003e) (w 0x30c002800d0e9e 0xffc3a2400f8006 0x90c3a087570056 0x343a7800f1416)) (q (w 0x7c364873d0016 0x2e00180c3000a 0x2600485fd0189 0x1d1408583a50e81) (w 0x2418e816f0eae 0x1cf43aa80070e9e 0x30c002801f0d92 0x30c12340078006)))) (q (q (q (w 0x49c3ab40098406 0x40420983af0012 0x1d3c0738751003e 0x4c3ab40098186) (w 0x343a78009063a 0x2c00380e70ea2 0x1439e801f0d92 0x2ca001c0c30006)) (q (w 0x84424a4005875e 0x166437a40078f16 0x94461e40098dfa 0x1e00382751066) (w 0x1abc35985990d71 0x3142f780888017 0x3e2998002801b 0xa008c1150005))) (q (q (w 0x46400140138432 0x6629a8002802f 0xa00dc1710005 0x86c001401d809e) (w 0x864528002803f 0xa015c8a90005 0x874001402d88ca 0xce2948002805f)) (q (w 0xa000c0010005 0x264001403586ea 0xe61518002806f 0xa018c0310005) (w 0x1e7c3de4003814a 0x1fc543403b8f16 0xc03e4037806e 0x7c430180b10066)))))))) (q (q (q (q (q (w 0x772001c039001e 0x1e3412882e105e2 0x1f243d987cb007f 0x17b432180030e8e) (w 0x6400780b10412 0x445aa40038072 0xf401089ff026e 0x3403180c70566)) (q (w 0xe40588023002a 0x10041788154802b 0xcc00a853b06c2 0x3c00180250162) (w 0x1eca00ac0190072 0x190c00a87c9007e 0x9401182090bda 0x2c400c800f0006))) (q (q (w 0x1bd2001c01b0072 0x414016802b074a 0xa00ac0170102 0xd8c03540038186) (w 0x14400485b88047 0x2c06c803500f2 0x2c40118137018e 0x6401c80c50bde)) (q (w 0x8c00540098036 0x4f4063801b0017 0x242f7837d13b2 0x6401c80b1018a) (w 0xac5a8854a8013 0x5c0408011020a 0x31c06e800a8023 0x17f400885ef00be)))) (q (q (q (w 0x2c400c8009018a 0x27a004c01b0072 0x344069826b00da 0x9cc2ef85fd01aa) (w 0x31446380270092 0x3c178820b0f96 0x1ecc37f87c50e8e 0x6c3e4878d04a2)) (q (w 0xe405880190012 0xe06180030a26 0x2600e82030325 0x87c173802f15b1) (w 0x1420b89650066 0x5c30040058826 0x27dc09b805f002a 0xd5c1a08623018e))) (q (q (w 0xa401d82f1000a 0x3142f780b10066 0xe400782650c36 0x1c01086f4800b) (w 0x1cc000837d07ee 0x4dc09c82bf018e 0x2c401c8057082e 0x3c06285ef0bbe)) (q (w 0x1400140018072 0x4c01b40058032 0x32003c033001e 0x1c000835711fe) (w 0x640588003000a 0x23a000c01b0072 0x30c00082030012 0xe400f80308003))))) (w 0x1b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h80 h88 h95 h96 h97 h103 h111 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4164,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 (R u92 Z1437 92) 96),Z2448,Z3756⟩,⟨(R u79 Z340 79),(R u98 Z1840 98),Z2696,Z3898⟩,⟨(R u92 Z601 92),Z2094,Z2977,Z4000⟩,⟨Z964,Z2255,Z3433,Z4095⟩⟩,⟨⟨(R u1 Z104 1),(R u94 Z1534 94),Z2512,Z3795⟩,⟨(R u1 Z424 1),(R u34 Z1922 34),Z2755,Z3916⟩,⟨(R u79 Z660 79),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),(R Z4018 u23 23)⟩,⟨Z1051,(R Z2300 u61 61),Z3553,Z4115⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1739 98),Z2597,Z3835⟩,⟨Z492,Z2013,Z2805,Z3938⟩,⟨Z790,(R Z2193 u59 59),(R (R Z3200 u30 30) u61 61),(R Z4038 u103 103)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2339,Z3635,Z4131⟩⟩,⟨⟨Z255,(R (R Z1795 u97 97) u103 103),Z2653,Z3873⟩,⟨(R u79 Z545 79),Z2056,(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R u82 Z909 82),Z2229,(R u63 Z3270 63),Z4056⟩,⟨(R Z1282 u90 90),Z2371,Z3689,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,Z2458,Z3761⟩,⟨Z383,Z1855,Z2706,Z3902⟩,⟨Z627,(R Z2112 u97 97),Z2991,Z4006⟩,⟨(R u18 Z971 18),Z2259,Z3469,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u94 Z1542 94) 96),(R Z2538 u97 97),Z3806⟩,⟨(R u65 Z440 65),(R u98 Z1942 98),Z2762,(R Z3922 u23 23)⟩,⟨(R Z695 u30 30),(R u98 Z2157 98),(R u127 (R u125 Z3154 125) 127),(R Z4024 u23 23)⟩,⟨Z1064,(R u125 Z2312 125),Z3574,Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1746,(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨Z515,Z2019,(R Z2880 u55 55),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),Z2200,(R u125 (R u94 Z3212 94) 125),Z4042⟩,⟨(R (R Z1181 u95 95) u119 119),Z2348,Z3642,Z4135⟩⟩,⟨⟨Z282,(R u34 Z1802 34),Z2664,Z3877⟩,⟨Z554,Z2064,(R u125 Z2944 125),(R Z3982 u23 23)⟩,⟨Z926,Z2235,Z3325,Z4060⟩,⟨Z1341,Z2377,Z3716,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1471 u30 30) u61 61),(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨(R (R Z403 u80 80) u88 88),Z1868,(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u79 Z645 79),(R u34 Z2119 34),(R Z3017 u90 90),Z4010⟩,⟨(R u82 Z1000 82),Z2267,Z3496,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u65 Z447 65),(R u98 Z1949 98),Z2779,Z3929⟩,⟨(R Z719 u80 80),Z2166,(R u127 (R u125 Z3164 125) 127),(R Z4028 u23 23)⟩,⟨Z1076,Z2330,Z3591,Z4123⟩⟩,⟨⟨(R u65 Z221 65),Z1763,(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨Z522,Z2028,(R (R Z2906 u119 119) u128 128),Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3235 63),Z4046⟩,⟨Z1236,Z2358,Z3670,Z4139⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1826 98),Z2678,Z3881⟩,⟨Z558,Z2076,Z2958,Z3986⟩,⟨Z948,Z2241,Z3333,Z4064⟩,⟨(R (R Z1366 u28 28) u59 59),(R u63 Z2385 63),Z3724,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u125 Z1493 125),(R (R Z2487 u80 80) u128 128),Z3787⟩,⟨(R u1 Z417 1),(R u34 Z1906 34),(R u125 Z2735 125),Z3912⟩,⟨(R u79 Z656 79),(R u34 Z2128 34),(R (R Z3094 u28 28) u59 59),Z4014⟩,⟨Z1032,Z2276,Z3517,(R Z4111 u103 103)⟩⟩,⟨⟨Z158,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z460,(R Z1982 u55 55),Z2793,Z3934⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2177,Z3177,(R Z4032 u23 23)⟩,⟨(R u82 Z1109 82),Z2335,Z3613,Z4127⟩⟩,⟨⟨(R u65 Z232 65),Z1780,(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R u79 Z539 79),Z2052,(R (R Z2911 u88 88) u128 128),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z2224,(R u63 Z3265 63),Z4051⟩,⟨Z1251,Z2367,Z3682,Z4144⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1836 98),Z2682,Z3885⟩,⟨(R Z588 u28 28),Z2086,Z2968,Z3996⟩,⟨Z960,Z2250,Z3341,Z4085⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3737,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4165,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u96 (R u92 Z1438 92) 96),Z2450,Z3758⟩,⟨(R u79 Z343 79),(R u98 Z1841 98),Z2697,Z3899⟩,⟨(R Z613 u80 80),Z2102,Z2978,Z4002⟩,⟨Z966,Z2256,Z3437,Z4097⟩⟩,⟨⟨(R u65 Z115 65),(R u94 Z1536 94),Z2513,Z3799⟩,⟨(R u1 Z426 1),Z1929,Z2756,Z3917⟩,⟨Z669,(R u98 Z2151 98),(R u127 (R u125 Z3151 125) 127),(R Z4020 u23 23)⟩,⟨Z1052,(R Z2302 u61 61),Z3560,Z4116⟩⟩,⟨⟨Z194,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R (R Z509 u66 66) u90 90),Z2014,Z2859,Z3939⟩,⟨Z792,(R Z2195 u59 59),(R (R Z3201 u30 30) u61 61),Z4039⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2341,Z3637,Z4132⟩⟩,⟨⟨Z261,Z1799,Z2654,Z3874⟩,⟨Z547,Z2057,(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨(R u82 Z912 82),Z2230,(R u63 Z3272 63),Z4057⟩,⟨(R Z1286 u90 90),Z2374,Z3697,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1464,Z2459,Z3762⟩,⟨Z386,Z1860,Z2710,Z3904⟩,⟨Z628,(R Z2114 u97 97),Z2994,Z4007⟩,⟨(R u18 Z974 18),Z2261,Z3488,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),(R u94 Z1546 94),(R Z2539 u97 97),Z3808⟩,⟨(R u65 Z441 65),(R u98 Z1943 98),Z2767,Z3923⟩,⟨(R u94 Z705 94),(R u98 Z2158 98),(R u127 (R u125 Z3161 125) 127),(R Z4025 u23 23)⟩,⟨Z1065,(R u125 Z2321 125),Z3578,Z4120⟩⟩,⟨⟨(R u1 Z207 1),Z1751,Z2624,Z3847⟩,⟨Z516,Z2020,(R Z2881 u55 55),Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),Z2205,(R u125 (R u94 Z3213 94) 125),Z4043⟩,⟨Z1198,Z2349,Z3644,Z4136⟩⟩,⟨⟨Z287,(R u34 Z1810 34),Z2665,Z3878⟩,⟨(R u79 Z555 79),Z2065,Z2946,Z3983⟩,⟨Z937,Z2236,Z3327,Z4061⟩,⟨Z1355,Z2378,Z3718,Z4153⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1473 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3773⟩,⟨(R (R Z404 u80 80) u88 88),Z1875,(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨(R u79 Z646 79),(R u34 Z2122 34),Z3071,Z4011⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2268,Z3498,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u65 Z449 65),Z1959,Z2781,Z3930⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2170,(R u127 (R u125 Z3165 125) 127),(R Z4029 u23 23)⟩,⟨(R u18 Z1077 18),Z2331,Z3594,Z4124⟩⟩,⟨⟨(R u65 Z225 65),Z1764,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z528,Z2031,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3236 63),Z4047⟩,⟨Z1242,Z2359,Z3671,Z4140⟩⟩,⟨⟨Z300,(R u98 Z1827 98),Z2679,Z3882⟩,⟨Z562,Z2077,(R Z2962 u123 123),(R Z3993 u103 103)⟩,⟨Z949,Z2242,Z3335,(R Z4079 u103 103)⟩,⟨(R Z1367 u59 59),(R u63 Z2388 63),Z3725,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u94 Z1528 94) 96),Z2488,Z3789⟩,⟨(R u1 Z420 1),(R u34 Z1910 34),(R u125 Z2744 125),Z3913⟩,⟨(R u79 Z657 79),(R u34 Z2134 34),(R (R Z3096 u28 28) u59 59),Z4015⟩,⟨Z1043,Z2283,Z3521,(R Z4112 u103 103)⟩⟩,⟨⟨Z159,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z471,(R Z1983 u55 55),Z2794,Z3935⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2179,Z3194,(R Z4033 u23 23)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2336,Z3620,Z4128⟩⟩,⟨⟨(R u65 Z233 65),Z1781,(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨Z542,Z2053,Z2912,Z3955⟩,⟨(R u82 Z901 82),Z2226,(R u63 Z3266 63),(R Z4053 u103 103)⟩,⟨Z1259,Z2368,Z3683,Z4145⟩⟩,⟨⟨Z329,(R u98 Z1837 98),Z2690,Z3886⟩,⟨(R Z590 u28 28),Z2088,Z2969,Z3997⟩,⟨Z961,Z2252,Z3412,Z4088⟩,⟨(R u96 (R u92 Z1425 92) 96),(R u63 Z2399 63),Z3738,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4166,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 (R u92 Z1439 92) 96),Z2453,Z3759⟩,⟨(R Z349 u103 103),Z1852,Z2699,(R Z3900 u23 23)⟩,⟨Z618,Z2103,Z2989,Z4004⟩,⟨Z967,Z2257,Z3439,Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u94 Z1540 94) 96),Z2525,Z3801⟩,⟨(R u65 Z434 65),(R u98 Z1932 98),Z2757,Z3918⟩,⟨Z671,(R u98 Z2152 98),(R u127 (R u125 Z3152 125) 127),(R (R Z4022 u23 23) u103 103)⟩,⟨Z1053,(R u125 Z2308 125),Z3569,Z4117⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R (R Z510 u66 66) u90 90),Z2015,Z2871,Z3942⟩,⟨Z795,(R Z2196 u59 59),(R u125 Z3209 125),Z4040⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2343,Z3639,Z4133⟩⟩,⟨⟨Z263,(R u34 Z1800 34),Z2655,Z3875⟩,⟨(R u79 Z550 79),(R Z2059 u103 103),(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2231,Z3317,Z4058⟩,⟨(R u18 Z1297 18),Z2375,Z3699,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1469 u30 30) u61 61),Z2460,Z3763⟩,⟨(R (R Z400 u80 80) u88 88),Z1866,(R (R Z2721 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨Z637,(R Z2115 u97 97),Z3003,Z4008⟩,⟨(R u18 Z983 18),Z2262,Z3493,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),(R u94 (R Z1551 u90 90) 94),Z2541,Z3813⟩,⟨(R u65 Z443 65),(R u98 Z1944 98),Z2768,Z3924⟩,⟨(R u94 Z707 94),(R u98 Z2160 98),(R u127 (R u125 Z3162 125) 127),(R Z4026 u23 23)⟩,⟨Z1070,(R Z2324 u111 111),Z3579,Z4121⟩⟩,⟨⟨(R u1 Z211 1),Z1752,Z2630,Z3854⟩,⟨Z520,Z2021,(R Z2883 u55 55),Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2217 u111 111) u123 123),(R u94 Z3222 94),Z4044⟩,⟨Z1201,Z2356,Z3649,Z4137⟩⟩,⟨⟨Z289,(R u34 Z1811 34),Z2671,Z3879⟩,⟨(R u79 Z556 79),Z2067,(R u125 Z2956 125),Z3984⟩,⟨(R Z938 u23 23),Z2239,Z3328,Z4062⟩,⟨(R (R Z1363 u28 28) u59 59),Z2379,Z3719,Z4154⟩⟩⟩,⟨⟨⟨Z88,(R u94 Z1481 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3774⟩,⟨(R (R Z405 u80 80) u88 88),(R (R Z1900 u97 97) u103 103),(R u125 Z2731 125),Z3910⟩,⟨(R u79 Z647 79),(R u34 Z2125 34),(R Z3092 u59 59),Z4012⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2273,Z3500,(R Z4109 u103 103)⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u65 Z450 65),Z1965,Z2782,Z3931⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2171,(R u127 (R u125 Z3166 125) 127),(R Z4030 u23 23)⟩,⟨(R u18 Z1083 18),Z2332,Z3595,Z4125⟩⟩,⟨⟨(R u65 Z226 65),Z1765,(R Z2643 u119 119),Z3861⟩,⟨Z532,Z2037,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3246 63),Z4048⟩,⟨Z1247,Z2361,Z3675,Z4142⟩⟩,⟨⟨Z304,(R u98 Z1828 98),Z2680,Z3883⟩,⟨Z565,Z2080,Z2965,(R Z3994 u103 103)⟩,⟨Z950,Z2243,Z3337,Z4081⟩,⟨(R u92 Z1370 92),(R u63 Z2390 63),Z3733,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u94 Z1529 94) 96),Z2499,Z3791⟩,⟨(R u1 Z421 1),(R u34 Z1916 34),(R Z2749 u119 119),Z3914⟩,⟨(R u79 Z658 79),(R u34 Z2137 34),(R u92 Z3113 92),Z4016⟩,⟨(R Z1044 u23 23),(R Z2297 u61 61),Z3524,(R Z4113 u103 103)⟩⟩,⟨⟨Z186,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z472,(R Z1984 u55 55),Z2795,Z3936⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2183,(R Z3198 u61 61),Z4034⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2337,Z3632,Z4129⟩⟩,⟨⟨(R u65 Z237 65),Z1792,Z2647,Z3866⟩,⟨(R u79 Z543 79),Z2054,Z2920,Z3956⟩,⟨(R u82 Z902 82),Z2227,(R u63 Z3267 63),Z4054⟩,⟨Z1260,Z2369,Z3684,Z4146⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1838 98),Z2691,Z3895⟩,⟨Z595,Z2089,Z2971,Z3998⟩,⟨Z962,Z2253,Z3427,Z4091⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2435,Z3739,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R Z1444 u90 90) 92),Z2456,Z3760⟩,⟨Z353,Z1854,Z2700,Z3901⟩,⟨Z625,Z2106,Z2990,Z4005⟩,⟨Z970,Z2258,Z3458,Z4101⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u94 Z1541 94) 96),(R Z2537 u97 97),Z3803⟩,⟨(R u65 Z437 65),(R u98 Z1936 98),Z2761,Z3921⟩,⟨(R Z694 u30 30),(R u98 Z2154 98),(R u127 (R u125 Z3153 125) 127),(R Z4023 u23 23)⟩,⟨Z1063,Z2309,Z3572,Z4118⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨Z512,Z2016,Z2872,(R Z3943 u23 23)⟩,⟨(R (R Z802 u15 15) u32 32),Z2198,(R u125 Z3211 125),Z4041⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2345,Z3641,Z4134⟩⟩,⟨⟨Z276,(R u34 Z1801 34),Z2656,Z3876⟩,⟨(R u79 Z551 79),(R Z2060 u103 103),(R (R Z2938 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨Z917,Z2233,Z3318,Z4059⟩,⟨(R (R Z1311 u28 28) u30 30),Z2376,Z3706,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1470 u30 30) u61 61),Z2472,Z3764⟩,⟨(R Z401 u80 80),Z1867,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨Z638,Z2117,(R Z3016 u90 90),Z4009⟩,⟨(R u92 (R u82 Z998 82) 92),Z2266,Z3495,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u65 Z446 65),(R u98 Z1948 98),Z2769,(R Z3928 u103 103)⟩,⟨(R u94 Z717 94),(R u98 Z2161 98),(R u127 (R u125 Z3163 125) 127),(R Z4027 u23 23)⟩,⟨Z1074,Z2329,Z3589,Z4122⟩⟩,⟨⟨(R u1 Z212 1),Z1753,Z2636,Z3858⟩,⟨Z521,Z2025,(R Z2884 u55 55),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2218 u111 111),(R u94 Z3223 94),Z4045⟩,⟨Z1235,Z2357,Z3651,Z4138⟩⟩,⟨⟨(R Z296 u66 66),(R u34 Z1813 34),Z2673,Z3880⟩,⟨(R u79 Z557 79),Z2070,(R u125 Z2957 125),Z3985⟩,⟨(R Z940 u23 23),Z2240,Z3331,Z4063⟩,⟨(R (R Z1364 u28 28) u59 59),Z2380,Z3722,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u125 (R u94 Z1482 94) 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3784⟩,⟨Z406,Z1905,Z2733,Z3911⟩,⟨(R u79 Z648 79),(R u34 Z2126 34),(R (R Z3093 u28 28) u59 59),Z4013⟩,⟨Z1023,Z2275,Z3505,(R Z4110 u103 103)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u65 Z452 65),(R Z1979 u55 55),Z2783,Z3933⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2172,(R u125 Z3175 125),(R Z4031 u23 23)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2333,Z3596,Z4126⟩⟩,⟨⟨(R u65 Z231 65),Z1770,(R Z2644 u123 123),Z3862⟩,⟨(R Z533 u15 15),Z2051,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3953⟩,⟨(R u82 (R u65 Z866 65) 82),Z2223,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4049⟩,⟨Z1248,Z2363,Z3680,Z4143⟩⟩,⟨⟨Z307,(R u98 Z1829 98),Z2681,Z3884⟩,⟨Z572,Z2083,Z2966,Z3995⟩,⟨Z952,Z2249,Z3339,Z4083⟩,⟨(R u92 Z1375 92),(R u63 Z2394 63),Z3735,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 (R u94 Z1530 94) 96),Z2511,Z3794⟩,⟨(R u1 Z423 1),(R u34 Z1917 34),Z2753,Z3915⟩,⟨(R u79 Z659 79),(R u98 Z2145 98),(R u92 Z3117 92),(R Z4017 u23 23)⟩,⟨(R Z1046 u23 23),(R Z2299 u61 61),Z3525,Z4114⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1737 98),Z2594,Z3833⟩,⟨(R Z484 u2 2),Z2011,Z2804,Z3937⟩,⟨Z788,(R Z2191 u59 59),(R (R Z3199 u30 30) u61 61),Z4036⟩,⟨Z1167,Z2338,Z3633,Z4130⟩⟩,⟨⟨Z249,(R (R Z1794 u97 97) u103 103),Z2652,Z3868⟩,⟨(R u79 Z544 79),Z2055,Z2922,Z3957⟩,⟨(R u82 Z906 82),Z2228,(R u63 Z3269 63),Z4055⟩,⟨Z1277,Z2370,Z3686,Z4147⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1839 98),Z2692,Z3896⟩,⟨(R u92 Z599 92),Z2093,Z2972,Z3999⟩,⟨Z963,Z2254,Z3432,Z4093⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2446,Z3741,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

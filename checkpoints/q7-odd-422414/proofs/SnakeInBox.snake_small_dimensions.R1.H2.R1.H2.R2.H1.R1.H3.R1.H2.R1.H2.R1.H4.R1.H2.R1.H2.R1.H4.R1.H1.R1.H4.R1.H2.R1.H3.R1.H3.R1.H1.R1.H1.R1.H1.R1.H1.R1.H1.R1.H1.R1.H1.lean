import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2081568 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082649227) (lf 132505178546321) (lf 2072701)) (node (lf 1140973575) (lf 1466419) (lf 8120901657) (lf 3309941)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 127008828350631) (lf 1982578)) (node (lf 1812127759) (lf 56630687883271) (lf 1974385) (lf 1812127759))) (node (node (lf 10134610055) (lf 12684992683) (lf 133605361377491) (lf 3227907)) (node (lf 114910844559497) (lf 837769598330101906) (lf 50033282596890) (lf 136349106503696)) (node (lf 119307817394313) (lf 32989308665898) (lf 132506789404841) (lf 138554572243056)) (node (lf 30239724216359) (lf 14564270279) (lf 64329148424243) (lf 30239724216359))) (node (node (lf 900812294652502150) (lf 26391433494542) (lf 14832836821) (lf 3309867)) (node (lf 12013707411) (lf 16443187381) (lf 6241755165) (lf 119857237147676)) (node (lf 3959644171) (lf 8389107771) (lf 59380809351242) (lf 3959644171)) (node (lf 1035927981531660455) (lf 129206375243915) (lf 68727597867061) (lf 1035927981531660455))) (node (node (lf 13624500363) (lf 7583703085) (lf 119311441748119) (lf 3260747)) (node (lf 1677910035) (lf 101167352135830) (lf 753744) (lf 131953610063926)) (node (lf 414364153013288980) (lf 851282596235411612) (lf 13429734148749316948012) (lf 414364153013288980)) (node (lf 15637815465) (lf 13758980237) (lf 1135043461982617780) (lf 15637815465)))) (node (node (node (lf 9799024774) (lf 837765199746654346) (lf 131955422724240) (lf 68726725247036)) (node (lf 9961448974183116652550) (lf 63225878470707) (lf 136903762043081) (lf 3219847)) (node (lf 1253401) (lf 136901614297257) (lf 127558852591782) (lf 126458467762266)) (node (lf 1745010702) (lf 118210990497927) (lf 62129655578672) (lf 1745010702))) (node (node (lf 13355901063) (lf 11879686285) (lf 1089988771796639890) (lf 3350935)) (node (lf 7674638256168252850316) (lf 4094074931) (lf 14698569931) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 136905372803241) (lf 7969822190145161576596)) (node (lf 56628540137479) (lf 15638077641) (lf 63228495937586) (lf 56628540137479))) (node (node (lf 5033287691) (lf 97318524477583) (lf 14832803989) (lf 3277113)) (node (lf 14161207443) (lf 1499191) (lf 139103053766861) (lf 133051376877596)) (node (lf 102814874558611) (lf 8389107765) (lf 130307900334251) (lf 102814874558611)) (node (lf 1384489) (lf 128657491845258) (lf 136905641320661) (lf 1384489))) (node (node (lf 112709673787531) (lf 97318524526737) (lf 14430134423) (lf 3342673)) (node (lf 47832447000599) (lf 3825655861) (lf 133606435250403) (lf 1523770)) (node (lf 121506840682651) (lf 4026990640) (lf 132507057873069) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 66528238960728) (lf 8560118009301034123400)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 63228026216531) (lf 139104127525053)) (node (lf 95667109314694) (lf 133602945179827) (lf 136903761928345) (lf 100065222246416)) (node (lf 88520954929289) (lf 833265998702641304) (lf 62129454243913) (lf 136354072559706)) (node (lf 10805805200) (lf 1646665) (lf 132506789224625) (lf 10805805200))) (node (node (lf 110510650499207) (lf 15906218125) (lf 7852433491) (lf 3178789)) (node (lf 1812111379) (lf 4094074901) (lf 1810525) (lf 126454038577176)) (node (lf 1269787) (lf 103366643826858) (lf 1117024664621465768) (lf 1269787)) (node (lf 127005338443943) (lf 15638012041) (lf 133605898215603) (lf 127005338443943))) (node (node (lf 10403029131) (lf 96768768655502) (lf 48934106587207) (lf 3178821)) (node (lf 7748434236364146507923) (lf 30790016974870) (lf 139103053652125) (lf 1425454)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 129758144512170) (lf 120409073885339)) (node (lf 3288670217) (lf 7315497035) (lf 134706483601589) (lf 3288670217))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 5973401685) (lf 3211609)) (node (lf 5838659591) (lf 8120639543) (lf 1892455) (lf 131953878499386)) (node (lf 121508719763613) (lf 696397) (lf 139104396091597) (lf 121508719763613)) (node (lf 10994520702001000833034) (lf 1712209) (lf 136905641238745) (lf 10994520702001000833034)))) (node (node (node (lf 9597689991) (lf 3288702989) (lf 12470512451469814947858) (lf 139104060407996)) (node (lf 114909770817679) (lf 102816619585683) (lf 1794139) (lf 126453501706256)) (node (lf 119307817394325) (lf 1116994424494424216) (lf 13282160193960348811304) (lf 138553901154406)) (node (lf 1482921) (lf 5973352521) (lf 132506722107568) (lf 1482921))) (node (node (lf 110511187435657) (lf 26941189316623) (lf 7852499029) (lf 3326245)) (node (lf 3422773267) (lf 12148170901) (lf 6241869853) (lf 138548666662936)) (node (lf 6107144219) (lf 1548349) (lf 1925227) (lf 6107144219)) (node (lf 127005875364007) (lf 1486237360156401674) (lf 133605831098546) (lf 127005875364007))) (node (node (lf 11476787339) (lf 3288719401) (lf 48384350765078) (lf 3342661)) (node (lf 117108525703317) (lf 101717107957911) (lf 1135028616763637916) (lf 117659958689846)) (node (lf 981886983818403986) (lf 139100906021037) (lf 1941613) (lf 981886983818403986)) (node (lf 11342766217) (lf 7315628109) (lf 139104664330421) (lf 11342766217))) (node (node (lf 918828891648401546) (lf 1080961229026328744) (lf 8120901717) (lf 3342697)) (node (lf 100615582834823) (lf 8120639541) (lf 56631426072614) (lf 1785946)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1135039063399415980) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 5436416017) (lf 136905574121656) (lf 129204361732267))))) (node (node (node (node (lf 1138823) (lf 129205167055019) (lf 131955422757064) (lf 68727262249052)) (node (lf 3154255887) (lf 32439284441139) (lf 103972048106303450790821912) (lf 3342709)) (node (lf 819738705199775878) (lf 101717107974297) (lf 127558852821190) (lf 2031736)) (node (lf 213014) (lf 1468220762355195910) (lf 62129722499121) (lf 213014))) (node (node (lf 11208351879) (lf 11611234445) (lf 133605092909203) (lf 3285391)) (node (lf 6493974569610265067656) (lf 1089971177462849682) (lf 14832853203) (lf 138548129792016)) (node (lf 119309428072601) (lf 32989308665882) (lf 136904835915977) (lf 138555109113976)) (node (lf 56628003282983) (lf 15638012103) (lf 63779392733266) (lf 56628003282983))) (node (node (lf 1138699) (lf 25841342136334) (lf 16443449557) (lf 3277107)) (node (lf 14161191059) (lf 12685058197) (lf 8389369885) (lf 126454307012636)) (node (lf 6107127819) (lf 68723570860085) (lf 59380809351210) (lf 6107127819)) (node (lf 1035923583082487942) (lf 129207314768011) (lf 13724918087124272185396) (lf 1035923583082487942))) (node (node (lf 7453250302387237781643) (lf 3288670225) (lf 14564384967) (lf 3293515)) (node (lf 1677910023) (lf 101167352037526) (lf 720976) (lf 133053121708086)) (node (lf 414364153013288972) (lf 1135011022429913260) (lf 13429788193594314162220) (lf 414364153013288972)) (node (lf 12416524425) (lf 14832771277) (lf 2039929) (lf 12416524425)))) (node (node (node (lf 1105927) (lf 1053937981860438154) (lf 1728595) (lf 139104664527069)) (node (lf 96216999387275) (lf 11289920815357093109778) (lf 119311441666201) (lf 83572547584016)) (node (lf 396347555212083220) (lf 136901614297241) (lf 127008761233574) (lf 128657491050586)) (node (lf 88521223381137) (lf 127008023044231) (lf 62129655382064) (lf 88521223381137))) (node (node (lf 13356032135) (lf 15906250925) (lf 1089990970819895442) (lf 3244303)) (node (lf 7674638256168252850312) (lf 4094107701) (lf 14698569883) (lf 1245208)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 132506789159081) (lf 7969822186296669536392)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 134706483716307) (lf 10847144907794660253702))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 16443416725) (lf 3309881)) (node (lf 12013756563) (lf 31339772796951) (lf 121510733389981) (lf 136349911810076)) (node (lf 120407060603027) (lf 4094009373) (lf 130307900137643) (lf 120407060603027)) (node (lf 3825541159) (lf 1679437) (lf 136905641320629) (lf 3825541159))) (node (node (lf 95118293049483) (lf 132503030849709) (lf 14430036119) (lf 3162451)) (node (lf 3691175955) (lf 66524279136309) (lf 15705358563) (lf 119859250413626)) (node (lf 103914386186389) (lf 491576) (lf 139104127639757) (lf 103914386186389)) (node (lf 1400875) (lf 14832738445) (lf 66528238960696) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 4094009387) (lf 63227757748243) (lf 139104597410012)) (node (lf 1187857) (lf 102816485367955) (lf 1117012018962530504) (lf 102264245534736)) (node (lf 119307817394327) (lf 1116994424628740264) (lf 66527500755017) (lf 138553095848026)) (node (lf 10805772432) (lf 5436416071) (lf 132506990739664) (lf 10805772432))) (node (node (lf 92919001325703) (lf 8707709976289488486540) (lf 6241853525) (lf 3195173)) (node (lf 1812127763) (lf 7852236853) (lf 6241869909) (lf 128653061865496)) (node (lf 1946378259) (lf 103366643826842) (lf 1080992019110232232) (lf 1946378259)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 134156727894226) (lf 100616656707719))) (node (node (lf 11476770955) (lf 96218677297294) (lf 48934106488855) (lf 3195205)) (node (lf 86321931657363) (lf 30790016876566) (lf 1135028616763703500) (lf 131953073193006)) (node (lf 120409073868947) (lf 103916399665309) (lf 129758144315562) (lf 120409073868947)) (node (lf 7046897705) (lf 6241787981) (lf 139104933028053) (lf 7046897705))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 5973401673) (lf 3342681)) (node (lf 5838921751) (lf 66524279136297) (lf 57181517660230) (lf 136351925076026)) (node (lf 121508719730837) (lf 178126521466952) (lf 139104396091565) (lf 121508719730837)) (node (lf 10994736881380184383498) (lf 7583965261) (lf 136905641238713) (lf 10994736881380184383498)))) (node (node (node (lf 10134560903) (lf 7315267629) (lf 12470512453668838203410) (lf 1139544861982818492)) (node (lf 97316510998665) (lf 133603213631667) (lf 50583642456138) (lf 128652524994576)) (node (lf 101715094446217) (lf 1531963) (lf 13282196226605859799080) (lf 136355146301546)) (node (lf 1482925) (lf 7047094345) (lf 1085497268139327664) (lf 1482925))) (node (node (lf 110512261177481) (lf 216198623455920142) (lf 14564368595) (lf 3309863)) (node (lf 5570256915) (lf 16443154611) (lf 8389369941) (lf 100066027552796)) (node (lf 50031738724379) (lf 4094124085) (lf 59930565173323) (lf 50031738724379)) (node (lf 127005338427527) (lf 1486246156249423882) (lf 2007157) (lf 127005338427527))) (node (node (lf 13624270987) (lf 3288719377) (lf 48384350666774) (lf 3211591)) (node (lf 954862087250813074) (lf 101717107859607) (lf 1794263) (lf 119858981978166)) (node (lf 981886983818403978) (lf 139100906021021) (lf 68727060930667) (lf 981886983818403978)) (node (lf 15637749927) (lf 14027432139) (lf 1135043461982863540) (lf 15637749927))) (node (node (lf 918828892453707914) (lf 1080961229026328720) (lf 5973385241) (lf 3309933)) (node (lf 118207768879239) (lf 3825541145) (lf 128108608643271) (lf 1884262)) (node (lf 8117414157133615939724) (lf 14228750536) (lf 1080994218401956012) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 7583965201) (lf 136905573990584) (lf 102815948431499))))) (node (node (node (node (lf 1204359) (lf 129204361715851) (lf 114912656949392) (lf 68727262249020)) (node (lf 3154239499) (lf 63225878454323) (lf 136903762043093) (lf 3252619)) (node (lf 963853893275631750) (lf 136901614297269) (lf 127558852821158) (lf 2064508)) (node (lf 213006) (lf 1468229558448218118) (lf 62129454063665) (lf 213006))) (node (node (lf 13355835527) (lf 15906218155) (lf 133605361344659) (lf 3293443)) (node (lf 7674566190327676371080) (lf 1089973376486105234) (lf 14832853195) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 32989308600346) (lf 136904835915945) (lf 6789122479188201341064)) (node (lf 30239724199943) (lf 13490512009) (lf 63779392733234) (lf 30239724199943))) (node (node (lf 1812062219) (lf 97318524510375) (lf 14564368533) (lf 3309875)) (node (lf 10403111059) (lf 16443220149) (lf 139103053766869) (lf 128653330300956)) (node (lf 6107389979) (lf 68723570860077) (lf 58830449360938) (lf 6107389979)) (node (lf 1035927981128999046) (lf 119860459298954) (lf 13724936101522781667380) (lf 1035927981128999046))) (node (node (lf 86321394720907) (lf 7583703081) (lf 14564384919) (lf 3342667)) (node (lf 3691192343) (lf 100617260679318) (lf 1859683) (lf 136351656640566)) (node (lf 88521223397525) (lf 1135011022027194524) (lf 139104396091627) (lf 88521223397525)) (node (lf 15637881001) (lf 15906513101) (lf 66528305946681) (lf 15637881001)))) (node (node (node (lf 1006706695) (lf 1053944578930204810) (lf 63227757764691) (lf 139104664527037)) (node (lf 96216999387271) (lf 102816619602099) (lf 136903762043033) (lf 85771570872336)) (node (lf 396347555212083208) (lf 136901614280857) (lf 1908841) (lf 131956025983066)) (node (lf 88521156264080) (lf 117661167575174) (lf 62129386946608) (lf 88521156264080))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 5973385299) (lf 3244315)) (node (lf 7674638256168252833928) (lf 3825639445) (lf 14698504347) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 136904835670185) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 15638143177) (lf 134706483716275) (lf 100617059377319))) (node (node (lf 5033385995) (lf 96768768688294) (lf 9003002018649834406036) (lf 3277117)) (node (lf 14161240211) (lf 31339772698647) (lf 139103053766813) (lf 138548935098396)) (node (lf 102814874558603) (lf 8389107757) (lf 129207851638955) (lf 102814874558603)) (node (lf 7046766631) (lf 5436448843) (lf 139104664576213) (lf 7046766631))) (node (node (lf 112710479093899) (lf 97318524493969) (lf 972895731106496662) (lf 3227987)) (node (lf 5838659603) (lf 3825655849) (lf 16242229475) (lf 126456320278586)) (node (lf 121508719730843) (lf 491568) (lf 139104127639725) (lf 121508719730843)) (node (lf 58827831877675) (lf 15906480269) (lf 66528238829624) (lf 58827831877675)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 63228026183699) (lf 139104597409980)) (node (lf 44533509398543) (lf 133603213615283) (lf 977398781112287384) (lf 1179664)) (node (lf 119307280507017) (lf 1116994424628740248) (lf 66527500754985) (lf 128658296356966)) (node (lf 160532187676712) (lf 5973286983) (lf 132506990739632) (lf 160532187676712))) (node (node (lf 110511187370119) (lf 1433647) (lf 7852466261) (lf 3260709)) (node (lf 3422740499) (lf 12416622771) (lf 6241869901) (lf 131951596797976)) (node (lf 1946378251) (lf 103366643761306) (lf 1117020816129196200) (lf 1946378251)) (node (lf 127005875314855) (lf 1663051) (lf 134156727894194) (lf 127005875314855))) (node (node (lf 13624254603) (lf 1450033) (lf 47834326425623) (lf 3227973)) (node (lf 117108525670547) (lf 30239925518358) (lf 995415378645057692) (lf 102266795671606)) (node (lf 120409073868939) (lf 139100906021045) (lf 1062978719843958954) (lf 120409073868939)) (node (lf 11879653543) (lf 7315529805) (lf 139104933028021) (lf 11879653543))) (node (node (lf 112711552868493) (lf 132503030800529) (lf 8120901719) (lf 3318163)) (node (lf 100615582834835) (lf 66524279136281) (lf 57181517660198) (lf 138550948364346)) (node (lf 6936696433977169445004) (lf 1679561) (lf 132507057627309) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 5436448785) (lf 136905641107641) (lf 102816082665643)))) (node (node (node (lf 11208302727) (lf 7315365933) (lf 133605092925651) (lf 3162371)) (node (lf 97317584773261) (lf 133602945163411) (lf 50583642456090) (lf 131951059927056)) (node (lf 119309428007061) (lf 33539064422427) (lf 136905372803303) (lf 138554169589866)) (node (lf 12081004712) (lf 7047159881) (lf 1990771) (lf 12081004712))) (node (node (lf 900803498022609030) (lf 26391433527334) (lf 14832804051) (lf 3162411)) (node (lf 10134659219) (lf 12685090997) (lf 6241820701) (lf 102265050841116)) (node (lf 3959644179) (lf 4094124077) (lf 59930565173291) (lf 3959644179)) (node (lf 127005875298439) (lf 129207314784459) (lf 68727597867123) (lf 127005875298439))) (node (node (lf 11476885643) (lf 7583703087) (lf 47834259308566) (lf 3342663)) (node (lf 954862087519248530) (lf 100617327796375) (lf 1786070) (lf 126456051843126)) (node (lf 981886983751221386) (lf 139100905971869) (lf 68727060930637) (lf 981886983751221386)) (node (lf 12416589993) (lf 14832738507) (lf 1117027414004367540) (lf 12416589993))) (node (node (lf 1171471) (lf 1080961229026295952) (lf 8120901705) (lf 3342701)) (node (lf 118209782161559) (lf 8120639529) (lf 128108608643239) (lf 1917034)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1135037413930401964) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 12396716465226405969936) (lf 136904768684216) (lf 129205167038635))))) (node (node (node (node (lf 1204363) (lf 129205167022219) (lf 131955422757008) (lf 68727262117948)) (node (lf 3154239495) (lf 32439284424723) (lf 119311441764505) (lf 3187075)) (node (lf 963870385950048390) (lf 101717107875993) (lf 1044962122311188646) (lf 136353804124246)) (node (lf 180238) (lf 127008023060679) (lf 62129655578704) (lf 180238))) (node (node (lf 11208417415) (lf 12685025453) (lf 981902380739747986) (lf 3326211)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 14832853147) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 32438948806682) (lf 136905372803273) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 14564335817) (lf 63779392602162) (lf 56628540203047))) (node (node (lf 2885804043) (lf 97318524510351) (lf 16443482325) (lf 3211577)) (node (lf 12013723795) (lf 16443154581) (lf 121510733455517) (lf 131951865233436)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 130307900334283) (lf 85232590957988797898440714)) (node (lf 1035927981531652230) (lf 128656552321162) (lf 139104933028083) (lf 1035927981531652230))) (node (node (lf 95117487743115) (lf 7583703057) (lf 14430134471) (lf 3211601)) (node (lf 5838675991) (lf 1515577) (lf 63229100089443) (lf 138550679928886)) (node (lf 103914654638235) (lf 4094107697) (lf 132507057873101) (lf 103914654638235)) (node (lf 15637749897) (lf 14027432077) (lf 66527500640313) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 63228026200147) (lf 139104664395965)) (node (lf 79174434898054) (lf 100617462112403) (lf 136903762026649) (lf 95667175669776)) (node (lf 119307280507029) (lf 136901614182553) (lf 66528037642343) (lf 133055537627226)) (node (lf 10805805208) (lf 126457260597382) (lf 132507057856721) (lf 10805805208))) (node (node (lf 84122371432583) (lf 15906349229) (lf 6241820755) (lf 3277083)) (node (lf 1543675923) (lf 7852204085) (lf 990912328639266970) (lf 119856968712216)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 1117024664621465800) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 14564270217) (lf 134706483585203) (lf 96218610196615))) (node (node (lf 9597722763) (lf 96768768688270) (lf 1761367) (lf 3350935)) (node (lf 14161436819) (lf 30790016974886) (lf 139103053717661) (lf 100067235512366)) (node (lf 120407060603019) (lf 8389107741) (lf 129758144512202) (lf 120407060603019)) (node (lf 3825606697) (lf 6241755211) (lf 139104664576181) (lf 3825606697))) (node (node (lf 112711552835723) (lf 132503030849705) (lf 1777753) (lf 3293523)) (node (lf 3691175943) (lf 3825655833) (lf 16242262243) (lf 128655343566906)) (node (lf 103914654638229) (lf 458800) (lf 130307900154029) (lf 103914654638229)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 66527433523256) (lf 58827831894059)))) (node (node (node (lf 4765048839) (lf 4094042157) (lf 12470404365078758055954) (lf 139104597278908)) (node (lf 88520417992841) (lf 133602810945683) (lf 1117012018828214424) (lf 119856431841296)) (node (lf 101715631349909) (lf 1116994424628641944) (lf 66528037642281) (lf 131956831289446)) (node (lf 1417385) (lf 7047028807) (lf 132506990543024) (lf 1417385))) (node (node (lf 92919001391241) (lf 26941189349391) (lf 5973385237) (lf 3309861)) (node (lf 5570224147) (lf 12685058227) (lf 8389369947) (lf 136349643374616)) (node (lf 3959660571) (lf 102816283967642) (lf 1117024664621220008) (lf 3959660571)) (node (lf 100617059360903) (lf 58829979607051) (lf 134156727763122) (lf 100617059360903))) (node (node (lf 10403045515) (lf 3288719405) (lf 48384350765126) (lf 3293509)) (node (lf 99516339658901) (lf 101717107957927) (lf 1135028616763703452) (lf 1490998)) (node (lf 981870491076804746) (lf 103916399599773) (lf 129207784521898) (lf 981870491076804746)) (node (lf 12416524455) (lf 5436448781) (lf 136905641074869) (lf 12416524455))) (node (node (lf 112711552966797) (lf 797232803100295312) (lf 5973401625) (lf 3309929)) (node (lf 118207768879251) (lf 3825639449) (lf 57181517430822) (lf 1753174)) (node (lf 8117288054694580748428) (lf 1745097) (lf 139104127393965) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 7583965257) (lf 136905574121688) (lf 96218878664843)))) (node (node (node (lf 13355786375) (lf 11879686315) (lf 133605361361107) (lf 3187075)) (node (lf 97317584773257) (lf 133603213598867) (lf 50583642390554) (lf 133050571571216)) (node (lf 101715631349897) (lf 270248416591036442) (lf 132506789404873) (lf 136355548954736)) (node (lf 1368103) (lf 14027399367) (lf 64329148555347) (lf 1368103))) (node (node (lf 900812294115631238) (lf 26391433527310) (lf 16443416787) (lf 3244331)) (node (lf 10403094675) (lf 12416622741) (lf 8389369933) (lf 1277980)) (node (lf 6107127827) (lf 4094124061) (lf 59930564976683) (lf 6107127827)) (node (lf 819750800968704134) (lf 120410282221707) (lf 68727329415253) (lf 819750800968704134))) (node (node (lf 13624369291) (lf 3288702993) (lf 14564384979) (lf 3244363)) (node (lf 1237015) (lf 101167352135846) (lf 753752) (lf 128655075131446)) (node (lf 1286173) (lf 139100905906333) (lf 68727060930605) (lf 1286173)) (node (lf 11879653513) (lf 15906480331) (lf 1135041812513849524) (lf 11879653513))) (node (node (lf 1140973579) (lf 1080961228892078224) (lf 5973286937) (lf 3285391)) (node (lf 118209782145171) (lf 8120639513) (lf 128108608413863) (lf 1966192)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 1135039063399170220) (lf 8117414157133615890572)) (node (lf 129204227498123) (lf 132505178579089) (lf 1121530463204868280) (lf 129204227498123))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a3e133825d0d1d 0x1ac2392c3a706f5 0x1ad2393c50f0902 0x60a394c71f0902) (w 0x314199472b828a 0x1cbe27485028e5b 0x17a2398c48b06f5 0xfec34c47338a1e)) (q (w 0x19d431b47178e2e 0xdcc39ac1950cae 0x1ce60eb82e08e6f 0x1c9239dc1db0a6d) (w 0xfbc1bd473d87b6 0x1d0610182528e7f 0x4c43a1c1eb0669 0x3e40db82e28e8b))) (q (q (w 0x1d262d5854e8e8f 0xcc23a5c1310669 0x9741b7474d8536 0x1b1e19f86c68e9f) (w 0x6123a8c0df05c1 0x7bc11f4753828a 0x1d5e14f80088eab 0x17823acc2f1059d)) (q (w 0x74020475b8582 0x1d7e1cf838e8ebb 0x1d86127805b0aa5 0x1d8e0fc826b0ad2) (w 0xa823b2c0e5030d 0x89430a4767856a 0xd041b547698442 0x1db62b285928ed7)))) (q (q (q (w 0x17f23b7c1b90a09 0x171c2db4771891a 0x1dd629385f68ee7 0x1dde0a5814f0011) (w 0x1de60a4814d0011 0x932243c4870e61 0xb9c16947318372 0x56c00381588ef7)) (q (w 0x56e140832282b3 0x93a3bec0c5020d 0x6e4172477f83ee 0x1e0e264837a8f03) (w 0x1b6636c84750dc9 0x6723c2c48d0bf5 0x1a24319478783b6 0xb82319c1950c8e))) (q (q (w 0x188c32146478616 0xdca311c6350516 0x18a431c46438ca2 0xab439a4629832a) (w 0x15c12942ad86e6 0x32c16b80090c73 0x1cd60fa83350662 0x1e1a3c4c5c70bf5)) (q (w 0x1e2e2fd85fd0b96 0x1e36199805d0661 0x9323c7c2010011 0x80c2a947918406) (w 0x1e562e385b48f27 0x17da3cbc4e90aa1 0x148428447998b8e 0x6e4129479b8362))))) (q (q (q (q (w 0xd0419f86cc8f3b 0x1e861a7836c8f3f 0xc023d1c20104a5 0x18e419a46338c66) (w 0xae406e46398402 0x1e9e26581768f4b 0x5f23afc75f0b31 0x14d23d4c4d106be)) (q (w 0x1eae2cb85950752 0x1eb607a829905c1 0x1ebe1d383ad0b31 0x1ec602f855309dd) (w 0x1ece110822f0aa5 0xc923dac3e50afd 0xc523dbc34703de 0xdba18ac3170332))) (q (q (w 0x164051431784b6 0xf942be47b980a6 0x1ef62cc85950f77 0x1efe0cb819b0625) (w 0x1f0615a82bd0665 0x18c43e1c6870c39 0x17b23e2c1950002 0xce419947c78902)) (q (w 0x1f2e22280dc8f93 0x187630f861d0001 0x1ada30fc21f0419 0x1d0a3e6c2ef05e2) (w 0x16f430347cf8672 0x1f4e17a87c68fa3 0x1f5602e805f0aad 0x16542cb83a90809)))) (q (q (q (w 0x16402d85568faf 0x1f6e178836e8fb3 0x15423eec50f0bdd 0x7ac12947df8aca) (w 0x1f8e22384d48fc3 0x1f962dd83390c2d 0x1e0a3f3c5650c25 0x16ec30b4783898a)) (q (w 0x89c12747e98962 0x10fc21447eb8442 0x1fbe1d781e88fdb 0xb3a3f8c51f0b25) (w 0x9542cc47f3834e 0x1fde22386188feb 0x19ae32886870cd5 0x7a23fcc5bd0e09))) (q (q (w 0x1a723fdc3a50746 0x974369c6d304b6 0x1a3c36947fd846a 0x1b4e2ad86088d1f) (w 0x70a3ffc55b0b15 0x11041bd48018e72 0x165c0f085349007 0xebc1bd45358b26)) (q (w 0x89c1b048058886 0x20260cb8318900f 0x177a405c43d06f5 0x20362fb85fd0582) (w 0x9ee13e819704f5 0x14ca13ec2b50621 0x203e2fb85fb03ca 0xdcc00087c30ca1)))))) (q (q (q (q (q (w 0xa0c14387c48ca3 0x183c16285e08f87 0x204e14d82e49023 0x184a40ac29b066d) (w 0xb141b248178886 0xec1bd48198c1e 0x206e1d0838c8077 0x135e26b837909b1)) (q (w 0x16ca26cc3fb09c5 0x12242fb481d888e 0x7942fd481f8a5a 0x20c34848218bee) (w 0x188c0ca46cf8d9e 0xf8c1f580a68c47 0x3fc08080089047 0x209e0738182904b))) (q (q (w 0xb82414c29b0b71 0xd04191482b851e 0x20be2de85ec905b 0x1422418c4b70935) (w 0x16ca419c3a9073e 0x8bc0ce483589d2 0x20e61a7836a906f 0x20ee15d85af0bb9)) (q (w 0x166241ec3e90af9 0x8ac41e483f8a3a 0xdea420c5990b26 0x210e3d785950aea) (w 0x211615d82c50661 0x17ba423c1370305 0x102424c50f0902 0x212e05680a90032)))) (q (q (q (w 0x1992426c4b7093d 0x41dd86270c9e 0x21462b5854e909f 0x161a429c29b0b69) (w 0x18a288c51107ee 0x81c40a485580ca 0x216625784dc90af 0x61a42dc4b109bd)) (q (w 0x130c26f485d80fa 0x21861c7846c90bf 0xb8a431c4b70c05 0x137a432c1b3060e) (w 0x19641b94867896e 0x21a6079845a8cb3 0x822435c2070ead 0x17ea436c2a1000e))) (q (q (w 0x9c0e1486f8616 0x21ce16f82e110e3 0xb7c170819910e1 0x21d6079818290e3) (w 0x17f243bc1dd05c5 0x21e6292850503ae 0x21ee2e582910b69 0xe3232ac65506e5)) (q (w 0x21f628185050056 0x1cee281873b0a15 0xa8243fc2c50665 0x14742fb48818652) (w 0x22162e386129107 0x292443c5f505c1 0x76c2994889805e 0x22362dd86069117))))) (q (q (q (q (w 0x223e2e582910b6d 0xdca448c145093d 0xaec2f046578cae 0x165a449c5b30b72) (w 0x73428d489587fe 0x6720e6c4f309f2 0x19ac1b948978a52 0x131626286128cd7)) (q (w 0x15442a780610789 0x226e25b84e09133 0x227619482210411 0xdba44fc51d0b25) (w 0x9c16f48a185de 0x17c1e248a385c2 0x1d760ec875c914b 0x20423d2c0c10f49))) (q (q (w 0x1dc3d44811888e 0x219607c88648f53 0x2312c6250001 0x188400046278c4e) (w 0x188631881948003 0x652318c6350329 0x194c1b941958c6e 0x18d6343863c86e7)) (q (w 0x19b21b9c68906e5 0x1a1400046378d0a 0x18f634286548003 0x18c2329c67f0cc1) (w 0x19d433146318cfe 0x198633a866e8cab 0x195a312c6750c49 0x193c31346578cea)))) (q (q (q (w 0x193e21f883a8c4f 0x1d9a331c05d0f61 0xd9c2f5466d85b2 0x70a337c5890c0a) (w 0xcfc1b54675803a 0x1a161f485968cff 0x1a1e21380cf0b69 0x144e28985150e6d)) (q (w 0x55a28ac22106c9 0x884105468980ba 0x19123d8c3370666 0x4dc19146458c4a) (w 0x14d2453c33f1077 0x10f440e48a98ae2 0x16d421f85b8903b 0x1664115857c9157))) (q (q (w 0x8bc2bd457d8b26 0x3b431348ad8c2e 0x18a2457c18701e2 0x172444148b1869a) (w 0x32606484269167 0x16da213c78d0415 0x6d418c48b58816 0x210245bc81305c2)) (q (w 0x9541b648b98a3a 0x22f628e85991177 0x180a45fc1d505bd 0x14ee24d85a30a76) (w 0xdb2460c0df0305 0xd6c30b48c38672 0x155c112857e918b 0x3a60748458918f))))))) (q (q (q (q (q (q (w 0x1d42464c0230011 0xce41b548cb8502 0x233e2dd85a2919b 0x2262468c6570ced) (w 0x195c33d48d38aca 0x1cda2b0c21d0ac2 0x16922aec55f0aba 0x22b4309455f8502)) (q (w 0x22b62e986128cf7 0x17ea46ac13110e9 0x235e30382e70b76 0x186246cc34106d9) (w 0xf742a748db858a 0x1066335841891bb 0x19ae26784d106f5 0x19f246fc2270c31))) (q (q (w 0x110440b467d8c52 0x23862ad8602902f 0x238e1c3851f0a05 0x1652472c3870a05) (w 0x224a473c5970752 0x13a42a748e989d2 0x17bc15785c491d7 0x173420e85b28b8b)) (q (w 0x17162e285e891db 0x106a477c1b505c5 0x106e22b845b016e 0x153a1e3c3df078d) (w 0x150222bc567077a 0x12ba1e7c3d9079e 0x1412478c1550786 0x21c2479c50b0746)))) (q (q (q (w 0x164a438c5e10eb6 0x1d243f348f587e2 0xf7444c47498aca 0xa8a47bc4e911d6) (w 0x23e619b8335056e 0x23ee1d383ad0ed9 0x81c47ec14d0669 0x240606980d091ff)) (q (w 0xcd22f2c5e50c0d 0x147c2be490383fa 0xa6c16f457d86ea 0x4bc05e80dc920b) (w 0x1f941b540bd825a 0xdea483c5ed0fcb 0x1382484c4cb098e 0x22f645e890b87e2))) (q (q (w 0xb9417182b50549 0x243e23785fa921b 0x24461b584df05ce 0x1172489c2e706dd) (w 0xdea22ec41301da 0x12141bd49158a4e 0x148c47249178912 0x140c1d0887c91cb)) (q (w 0x1244247837a9233 0x247615d85de9237 0x1c9248fc46f09bd 0x1862392c44107c6) (w 0xdea490c56d0f66 0xc142fc49238ad6 0xef442849258baa 0x15b41ac861890a3))))) (q (q (q (q (w 0x17541aa8616924f 0xcd406582a29253 0x2032496c3311257 0x11b2497c3770752) (w 0x17ec171843f09fe 0x24c618580fd0bfa 0x11b2499c3050bf5 0xa3419949358816)) (q (w 0xb142ef493786a6 0x24ee09881829273 0x15b449ec35f0c31 0x250618485fc927f) (w 0x7742fe49438a4a 0x15944a2c5290b2a 0x252601b812c928f 0x206a4a5c3f10b31))) (q (q (w 0x118c281494d8052 0x221e44385b4929f 0xcc2499c5cb1265 0x16e24a8c29b03fa) (w 0x1e0c4424953884a 0x255e139859a92ab 0xcca4acc22f0c2d 0xa542db495b8536)) (q (w 0x1c4051495d8b96 0x18541ad84d492bf 0x18524b0c5c7110a 0x15c444249638ae6) (w 0x1a1c2d9496586f6 0x259e14d88728d0f 0x203a4b4c56706f5 0x3a24b5c3770ba6)))) (q (q (q (w 0x22b41bd40e988ee 0x4d445748ad8f06 0xaec43f4135830a 0x23ec40b849290ff) (w 0xdcc32d48af8aca 0x25b61bb84d48cb7 0x25be13082650c51 0x170a4b8c0f3030d)) (q (w 0x200a4b9c6570d02 0x10d44b9480387ba 0x17242d949738566 0x180a4bbc41d12eb) (w 0xdea4b9c60912e6 0x205e2b288fb102e 0x25e62fc81dd0b31 0x16da4bdc29f066d))) (q (q (w 0xf744054297852e 0x1a0632b86809017 0x25f628183ad0e75 0x25fe292830f0bf9) (w 0xdba4c0c1d5037d 0x161627185ef0b0a 0x17da2f7c7570665 0x17542fd49838c16)) (q (w 0x261e1158614930b 0x17e44c4c4430bbd 0x26360f585429317 0x12724c7c3e100f1) (w 0x10dc156413b8276 0x5840e7821907ae 0xcfc1b6421982c6 0x264617f86e4855b)))))) (q (q (q (q (q (w 0x155a4c9c203066d 0x120426f499589d2 0x266617f836a932f 0x266e09e81410c4d) (w 0x267617c834906d5 0xd241b582af0c0d 0x95c12c8620933f 0x4fc0a186249343)) (q (w 0xcec17b836a9347 0x95c12c8194934b 0xcd415b8336934f 0x26ae0a883349353) (w 0x92601182491301 0x16ca4c0c1910249 0x9424d6c4430876 0x80c19a49af811a))) (q (q (w 0x26ce27489ac9363 0x185a4dac26b049d 0x187c12949b7856e 0x6c4282461f84a2) (w 0x32621d80c89373 0x155c2a883df0789 0x171634085c48877 0x5fa340c29f0665)) (q (w 0x212a05fc17b017e 0x26ee05681e70762 0x26f6113822b0c31 0x231a4dfc1db0389) (w 0xdea463c8eb09d2 0x172c2da49c1875a 0x6c412649c3852a 0xcd40658330938b)))) (q (q (q (w 0x27261138596938f 0x5dc0bc822d00f1 0x273609c81849397 0x272a4e7c19f0481) (w 0x15642a149d18326 0x275615d82a293a7 0x275e0cb826b0f55 0xd924ecc3db0809)) (q (w 0x224edc227056e 0xaec15049dd818e 0x1f124efc5b90b66 0x80447c49e18426) (w 0x279613388d893c7 0x16524f3c1b905c5 0x76c0df49e9844a 0xe1c4f5c5030a16))) (q (q (w 0x27be1f4857e93db 0x185c30a83e909a9 0x196e32d838293e3 0x22824f9c289059d) (w 0x29c34a49f584ba 0x24e6307893893ef 0x142a4fcc22f0afd 0x14124fdc023004a)) (q (w 0xba43e249fd8a3a 0x28062bb861893ff 0x70a4b4c7af12d1 0x139c2d24a0389fe) (w 0x281e2e38852940b 0x17e2504c5270b25 0x15524e0c7671382 0x18541ee82b71102))))) (q (q (q (q (w 0x185a440c56b0c26 0x12a42ab83290946 0xeb434385f90ece 0x33c440837b122e) (w 0x26b42e385b50b66 0x15b41ac86149103 0x20843b382b5033a 0x16cc06788810bf6)) (q (w 0x155a440c5c70b6a 0x1a1a505c55107be 0x16cc1de8a0d88be 0x97411f4a0f935a) (w 0x29c03e86ff1423 0x285604186949427 0x284c508c6ff1422 0xdec2a783ed0da2))) (q (q (w 0x14cc0f081e7135a 0x217c35f4a13875a 0x11bc50cc705142f 0x287643386f89437) (w 0x283c5094a1f8e0a 0x26b41bd81eb0406 0xeb429981990542 0x283e2da85b3019e)) (q (w 0x26b41d68a0b06f5 0x288607984589427 0x1272507ca0f1425 0x7f42aa4a13896e) (w 0x1254187819d0ade 0xdec15a8375077a 0x1aaa2aac0cf0ece 0x124436b86f701d2)))) (q (q (q (w 0x26b420584210aaa 0x16d42d98a0f0bf2 0x3a64d685b3141a 0x155637481370d7d) (w 0xadc15c817d1431 0xfb42b78525033a 0x128c47588c71232 0x117c34384a90956)) (q (w 0x11bc2da85b31102 0xf9420148c7935a 0x117c34384a90a9e 0x3a41d389ad0b66) (w 0x7742fc40e9918e 0x6741bd852d0f5e 0x27042ab89c303fa 0x117c34384570952))) (q (q (w 0x16cc06789ad01d2 0x15a42a840e98b6a 0x22964528334918f 0x107c2a8822f0aae) (w 0x6740fe8a0b06f6 0x17ec3b38821056a 0x16cc07485b5019e 0x270607982d0883f)) (q (w 0x28362d984a90d0d 0x2292507ca15030d 0x107c1bb8a0d0842 0x282c2ab8551045e) (w 0xad40ce876703fa 0x33c07488210bf6 0x1b42074c5b50b66 0x9742c4441f941e)))))))) (q (q (q (q (q (q (q (w 0x1f40538a148843 0x15444fc8334914b 0xd0419049f99416 0x7c43128640941b) (w 0x93402b88c88c83 0xcd44e388c9849e 0x1772511c1f51433 0x289630c8615088e)) (q (w 0xb92513c26b1191 0x1d6a514c1b701f2 0xcca3adc5b51156 0xc4a515c3370442) (w 0x28b60eb82b505ae 0x1412517c8f30719 0xaf41984a3189d2 0x28d606685b69467))) (q (q (w 0x28de0ee81d70499 0x177251cc3591259 0x256430945dd8fee 0x94c0fc861e8fef) (w 0x28ee2b989d692b3 0x7e451ec56d0aa1 0x7d43f58334947f 0x28ce15a8a329483)) (q (w 0x290e0ee81d70495 0x1bfa2edc5dd0bb5 0x12e436645dd87f6 0x12043524a45896e) (w 0x120435746a58d96 0xad41724a478e22 0x292e25c86bc9493 0xb92526c5650b29)))) (q (q (q (w 0x130c3894a4f836e 0x1c02522ca450d82 0x171c30a47f98ff2 0x294e27386dc94a3) (w 0x28c05583e700f5 0x4b43e5812494ab 0x295e1f4857a8f97 0x10ea52cc1d704a1)) (q (w 0x80c2ab4a5b8406 0x22d62dd88b494bb 0x28da3f7c3ad0fdd 0x28d43404a5f8406) (w 0x185452b86168d03 0x295e0d789ae946b 0x234530c08b0011 0xea42c7840294c7))) (q (q (w 0x9c128458f87ca 0x299e4ee8a658042 0x1352534c2e305be 0x111c33583e30f06) (w 0x29b60fc88c694d7 0x17e42fd83ad1115 0xddc44585fc94df 0x29c653785df0886)) (q (w 0x101e20383750811 0xcca204c3790809 0xaec162884500ba 0x894115824c94e7) (w 0x94402c820c94eb 0x75c0cb8a3714ef 0x143c2c44a7983ba 0xd6c4d54a7b84ba))))) (q (q (q (q (w 0x159446d87e69357 0x1854535861891b7 0x29f628e859494d7 0x29fe2ea83550c29) (w 0xb8a540c1dd0b35 0x10041bd4a8388ca 0x161e2ad8586950b 0x150a543c35d0c2d)) (q (w 0xe843974a8983de 0x14942824a8b875a 0x23cc16b85fc951b 0x147c1bd4a8f8a46) (w 0xd7c30d451f8ace 0x139c27c461b8cd6 0x11d423b86b69523 0x1ab624086ac9527))) (q (q (w 0xaec2d780cf0549 0x2a4c3568706952b 0x1aac23b86f68d5b 0x1c1e15d82de88ef) (w 0xa92549c0590499 0x2a5e17182df018e 0x2a6601980fb0259 0x9423b0c2050ec1)) (q (w 0xfb403c4a939526 0x5e40bf861900a2 0x17e422189689537 0x9424b4c5fd0f7a) (w 0x1ef254ec1e103b6 0x99c2c54a9f8a52 0x13ac0d8819c9543 0x2a9610188449547)))) (q (q (q (w 0xdea553c05500f5 0x35c0974aa98bae 0x196404286269557 0x17662ec837a955b) (w 0x2aae48d830d1555 0x24e2064c4610191 0x1544c74461888e 0x13162e684c49273)) (q (w 0x293a4c7c1f91369 0x65c54f4a4f8202 0x24c62428930953f 0x278a340c29f0d01) (w 0x8942bd49e3800e 0x43158088955f 0x22ac2f085b48113 0x24360db890c8c57))) (q (q (w 0x672558c34f0c0d 0x139c27a4ab3953a 0x2a4c112820c956b 0x67c1284ab7849a) (w 0xf6c1e24ab980fa 0x2af60dc8a6e9577 0xb8a066c0cd0b71 0x23cc29b4abf957a)) (q (w 0x18410445378a0a 0xb82560c5510a9e 0x15fa561c5f90576 0x142a562c5511416) (w 0x3140ab4a2f945e 0x2b260fc824c958f 0x1ea565c3b10081 0x76c3de4acd87da)))))) (q (q (q (q (q (w 0x2b4607e82e0959f 0x18623adc29b0eb5 0x8941984ad38ae6 0x2b5e146819c95ab) (w 0x193256cc43f0bbd 0x143c2f5464d8c62 0x2b761018a1895b7 0xcd256fc0e30c4d)) (q (w 0x93a570cad706ae 0x2b8419b4ae384e2 0xd4c146832e95c3 0x2b960468252865f) (w 0xa6c482802705c1 0x6cc56b82e095cf 0x25bc32c4ae9804e 0x13ac1c5850895d7))) (q (q (w 0x8c01082e295db 0xea41d385fc95df 0xa6c14685de95e3 0xcdc02b87ea95e7) (w 0x2bde0db825295eb 0xcc2197c14d065d 0x89c5494af595ea 0x2b14115855095f3)) (q (w 0x2bf607f82e095f7 0x2b5a57fc1b905bd 0x2c0617082e3036a 0x181a581c1b5145d) (w 0xb4245ac49d116a 0xb6c1884b058512 0x220c28482c103ae 0x1474232846b0bfa)))) (q (q (q (w 0x28cc51b819c960f 0x2c2e184819c9613 0xd541994b0d860a 0x2c4618885fa961f) (w 0x2c4e18381ad05c5 0x101258ac4db0df1 0x2c5e2ca85990ae2 0x2c6637d81a70dad)) (q (w 0xdec2b88a6b0b2d 0x4dc3604b1b8ba6 0x2c7e0c28753163b 0x146a590c5c70bf1) (w 0x51458e48d191a2 0x240e28a92963b 0x5e402880789647 0x4e435e4b2582fe))) (q (q (w 0x2ca60d38240964f 0x2cae34986ed0106 0x2782596c0f305a5 0x2cbe120823d008e) (w 0x28f2598c1d504a5 0x89c1264a3d83fa 0x2cd612e836c9667 0xb8a59bc2ef06d5)) (q (w 0xfb42bf4ae995d2 0x72c15781949673 0x3dc07d80089677 0x29cc3968008967b) (w 0xb7c1708027058a 0x61a396c2bb0582 0x69c38a4b3f8106 0x1c5612087550dbe))))) (q (q (q (q (w 0x2a405281df04f1 0xc34187819c8eab 0x2d0e14d85b69683 0x29d2404c19b1011) (w 0x6bc1284b458372 0x5140418184968f 0x2d2e12e823c9693 0x22c25a6c4bb0cad)) (q (w 0x11f432b48b18692 0x2343ab4b4f88f2 0x1a0a5a8ca9304a2 0x9b40ce4b5392de) (w 0x12ec32c4b5584d2 0x2d4c2e14b57897e 0xf0c2ab4b53855e 0x2d3625f8b4c96b3))) (q (q (w 0x2d6e0de80f905c5 0x14da5aec59d152d 0x18a25afc505153a 0x2bd2175c2f305d6) (w 0x52400442f38402 0x2d86102824e95eb 0x27ec5174b638fb2 0x2d9e3138b5696cb)) (q (w 0x157623c847d0ab9 0x137a175c2eb0cb1 0x14622f2c36b0bca 0x50430e4519834e) (w 0x2dae28e85f896d3 0x61a546c1b11519 0x8943de4b6d81be 0x9ac0ce4b6f94fa)))) (q (q (q (w 0x13d25b9c26f16e3 0xef42a945138a26 0x7125bbc56716eb 0x1f41284b7983aa) (w 0x2df653b89c496f7 0x19425bfc0ef0c39 0xd1c41d4b818732 0x20ee1af819c868f)) (q (w 0x106424e4b8386ba 0x1864473866a970b 0xb9c1b54b878ae6 0xec41d585989713) (w 0x2e361f98aea9717 0x16da4dfc023137d 0x2e0c30b4b8f8946 0x2e4648d85fc9707))) (q (q (w 0x2e4e18785710a52 0x185a5cac0d302f1 0x293453c4b978b8e 0x97446c4b9983ca) (w 0x13e41cb851a9737 0xb340c3439789ea 0x90c0c082d489f3 0x2da609e8b688a37)) (q (w 0xc825bfc0eb16fd 0x37c3bd4b9d83de 0x2e7e27488808ef7 0x18923f8c8330fe1) (w 0xa82419c087010a 0x15942cb4ba1819e 0x12dc0a288b49747 0x2e9e2748a2e974b))))))) (q (q (q (q (q (q (w 0x2e960a2815b1749 0x120a5d4c1f90aa5 0x154a338c3730ce2 0x24525d5c21f0456) (w 0x24562cb85990aea 0x2454542c3ff1509 0x22364468910975b 0x279c16f8a9314cd)) (q (w 0xaec53849118372 0xaf430a4a6794de 0x2e661378b98975f 0x29a25d7c2c1175d) (w 0x239c5354a699526 0x22b622b88ac9763 0x19aa5d9c0f50011 0x1e245908b97075a))) (q (q (w 0x14cc1d685fa976b 0x13da492c9250baa 0x19f42b14bb7833e 0x148c24885fc8ac7) (w 0x7942ca467d8616 0x2eee0d68a969773 0xd8a5dec19f152d 0x25a42ca4bbf81ae)) (q (w 0xa2e322828a92d3 0x1b6c322c2f11659 0x12dc32286e69783 0x12dc38846459782) (w 0x23341994bc38e46 0x2f141408758978b 0x1b5c128819f05e2 0x191426f4bc78e06)))) (q (q (q (w 0x219c3884bc9833e 0x2f1c0a88bc90e46 0x99c1b64bc984a2 0x67454e87bd0e3e) (w 0x80c0fa833906a6 0xa0416a4bcb849e 0xcca5e7c19f179b 0x3cc5e58bcf1276)) (q (w 0x9445e484750db2 0x13725e4c191089e 0x25c436b4bcb889e 0x54426e4bd180fa) (w 0x2f5623a870297a7 0x1f6a5e4cbd11791 0x1f3c11f4bd784b6 0x2f5c36b47cf86da))) (q (q (w 0x2f243688bd78e06 0x2f663ed86d69793 0x2f245edc70304aa 0x7ac0cf823a9793) (w 0x4c406f833505c6 0xdb40c281870672 0x1b445eec25b0477 0x6dc3c78ae097bf)) (q (w 0x5443d68a69035a 0x6dc3c74bdf97be 0x28543688251049e 0x1eb45e58bdf00fa) (w 0x2f7e0db8a688f1f 0x2f76368808317b9 0x67247ec20111f9 0x9ac1378201065e))))) (q (q (q (q (w 0x1eb426c86ff0012 0x230c47e432f8e8e 0x1b4412a823a89b3 0xcbc5f0c6d10106) (w 0x534570432f8f1e 0x240d682010f1f 0x2f765ee8bdf14d2 0x1eb43a384d90011)) (q (w 0x13665ee8be104aa 0x2f260c88bc90f5a 0x2ae64b88ab91659 0xb4409882811789) (w 0x1a4417880f310ea 0x2f764338696978b 0x1b8a5e4cbc90d29 0x102c20885b710ea))) (q (q (w 0x19165e08645093a 0xb0432288750dc9 0xcb40cf81d70626 0x93c128813102a2) (w 0x2f5c3688bd1178e 0x9541b7464597b6 0x6425e0c2e70dc7 0x1a82322cbc90c8a)) (q (w 0x672322c645178a 0xc5c3684bc583ea 0x7d45e98ae0978f 0x2b84111817c97a7) (w 0x6745e98bc697af 0x2f6e0c882e7089e 0x2f6a5ebc35717ad 0x2f243228303060e)))) (q (q (q (w 0x2f5c0a88bdc97b7 0x1a840ce84750322 0xc1c1818bdb0d46 0x19165e481170c8a) (w 0xbc45e4c85f0d75 0x230c1994bdb88ea 0x3cc12a82d10502 0x235423a8bc91572)) (q (w 0x11d45ed885f0d76 0xccc28a83369573 0x2ae655c87048a2b 0x9425e4c85f0e45) (w 0x9b428a8bcf10ba 0x3040954bcf8332 0x22c04b800913ba 0x14540ce8a41011a))) (q (q (w 0x2ae43814bdb8316 0x51a5eec6450316 0x219c316c0010c5a 0x60c0d280850172) (w 0x217c59682d1030e 0x11d436b82f101e6 0x2f8618d8705034b 0x2f765ee86d10e06)) (q (w 0x5545f1ca4509bd 0x6b41348ad7066e 0x8040458253049e 0x1d1c3d684750012) (w 0x22c45d824e97cb 0x1b2c004834f0402 0x1eb43a38be50e46 0x285e23a8a1697cb)))))) (q (q (q (q (q (w 0x8bc5f3c2250669 0x285e50b870497d3 0x96412b899f0c65 0xb2408487a106d6) (w 0xd3c2618be50da2 0x62c50b87230d96 0x1e863228bdd0c67 0x1b2a4cfc7c10a29)) (q (w 0xb9c50b87231072 0x19140c587a117bb 0x1e865eb819c8c8b 0x99c0ce85290dc1) (w 0x2d340ca4be58d22 0x86c5f282e917d7 0x25c404a86948437 0x2f961b684e30dae))) (q (q (w 0xdb430281cf0435 0x11cc2fd85fd0b76 0xdac4468be508de 0x8e412886d08437) (w 0x2f9612a807d033e 0x86a145c0b90515 0xccc19c835306ae 0x1b4410186fc97db)) (q (w 0x2f9428d4bef942a 0x1a440798183030e 0x7d4368836d04b6 0x86c1ab833503d6) (w 0x86e0c58bed0502 0x24e4247842910b1 0xaec149817d0bf6 0xd4c42cc0d7052a)))) (q (q (q (w 0x2fb4227821b0336 0x2a8210dc6450316 0x164c38683fb0ab6 0x12bc1f683e70d2e) (w 0x16bc0be893900f2 0x17e42fe89890232 0x2fbc3688201153a 0x62c4b8807d142a)) (q (w 0x1b421f3c19d066a 0x14a454e8717034e 0x11bc16a85fd12fe 0x25c403e88671136) (w 0x19140c5819d07ce 0x113c42c80f30502 0xf9e19c818b0c8a 0x3cc1f381f5083d))) (q (q (w 0xcd4322818b17da 0x2a7a10dc21b0672 0xc5c37086d10406 0xc041b7825504ce) (w 0x4240e486310c92 0x96c11f43e78bc6 0x7d436886cf0c63 0x86c36b4649833a)) (q (w 0x96c46486d08437 0xf5430146cf84aa 0x11c45ab865909c2 0x98c1b7471788e6) (w 0x86c46a86d690b3 0x1c5e45887168437 0x1a4436d80951135 0x60c079836f030a))))) (q (q (q (q (w 0x67204ac1510262 0x88c0ce48d586ae 0x25446a833502fa 0xb9c186830f022e) (w 0x2560c586450436 0x1c1210dc64d06a1 0x285411d4095812a 0x1d1c36786d106a3)) (q (w 0xc2c19687ad0012 0x2304170464d8d2a 0x62c098814d0c9a 0x2f5c56b464d8616) (w 0x44c08c82e303b6 0x1b3e18585fb0bf2 0x5f23d0c8650f41 0x181a550c33500a6))) (q (q (w 0x1a3c1b64bd7896e 0x76c0f08529049a 0xce41ab832915ae 0x17f43d080091542) (w 0x1b3c579898901b2 0x1eb40c5829b051a 0x1e1c2fe46cf8616 0xb7c1a983570226)) (q (w 0x1934367833305c2 0x25604a86450616 0x269a2b7c56f0aa5 0xd3c35f464d85d2) (w 0x1e861a7888c8d9f 0x1afa550c2e90c41 0x80c57247a18f42 0x1e8426186be95cb)))) (q (q (q (w 0x223204ac645012a 0x19161a784c38986 0x1aea5f6c2811381 0x1bea5f7cbed1072) (w 0x17ea5f8c6ff0a3a 0x14b42fe4bf39236 0x89c53e4bf586f6 0x2543824bf7845e)) (q (w 0xb1408985fa812b 0xc2c28a833305c2 0x67c025824297f3 0x2ff61398bac97f7) (w 0x17ea5ffc1fd0add 0x96c1b64c01923e 0x30161d8803e9807 0x1ef22eec5dd0d29))) (q (q (w 0x29cc0ce4c078a3a 0x302e0ed82e29813 0x1b44318c0830c61 0x303e0f581f5181b) (w 0x17f2318c1eb0c61 0x304603e8a9d123e 0x25c41a6834907cd 0x149428443e7911a)) (q (w 0x1b4460883e69827 0x303c14a819d0c62 0x17ec223891c87cf 0xf9e25883e7123e) (w 0x1a52318c98b0bf9 0x5a419a870507ce 0xf9e04a819102e2 0x1c0a48ecbe512e1))))))))) (q (q (q (q (q (q (q (q (w 0x303e4e0898b85e2 0x303c36cc6d909bd 0x25414084b1089e 0xbc416843e787ce) (w 0x1b9c39180f3181f 0x12c40c587a09823 0x1e86382809507ce 0xbc09588bb14c9)) (q (w 0xae414989e30012 0x2f242378bdb052a 0x2ae43658bcf069e 0xf9c0c584d7094e) (w 0x25414087a11822 0x694381429381e6 0x304418d82930da2 0x1b42149c2810f42))) (q (q (w 0x69618d81a51572 0x30440d282930dc9 0xa041f3818b0f42 0x5c40b483328527) (w 0x17ec237885a87cf 0x14540cd83331032 0xa4c1f384d7094e 0x69438147a1812a)) (q (w 0x2ae45f086d0834b 0xf9c3d081a50e46 0x1a420d2c0950526 0xcd40f58bed0c92) (w 0x2540c8817102d2 0x694187830d05ce 0x62c5f787048527 0xa4e0d282e70526)))) (q (q (q (w 0xf9c28a84a709ad 0x69404a830d0526 0x113c4e086d88527 0xa0417380950962) (w 0x267a149c1a50526 0x14561f384d7094e 0x69604a81a50526 0x3002149c44715e5)) (q (w 0x69414984b10616 0x13643504649812a 0xcbc34a44d988ea 0x62c26c818b034a) (w 0x2f4c606432f834a 0xa3422786a1033a 0x11d426f44d983d6 0x62c25884d90db3))) (q (q (w 0x2540b48171066a 0xa64324832f060e 0x18cc0d2432f834a 0x2f74324832f0322) (w 0x18ca197c649065e 0x135c0c884a717f2 0x25419783e70a2a 0xfb42a74095834a)) (q (w 0xcbe25b86f8834b 0x17e422083ad0929 0x9a412744d98bf6 0x1a9a319c1f50a2b) (w 0x18b2324c7cd1322 0x6b412847a18176 0x21dc12847cd84da 0xc342fd4819835a))))) (q (q (q (q (w 0x15ac03c49918baa 0x1c069820b02fa 0x2e5c30c82a3044a 0x1e94063812a933f) (w 0x20843c485d30546 0x6744c88037061e 0xc3c0954ab99322 0x20840ce4bc9806e)) (q (w 0xd640ce4bcf8b8e 0x15c430c4bd38f1a 0x6725edc66b06f6 0x226a5eec35906aa) (w 0x2dfc3214be187f6 0x10b41e6808517db 0xe6424e849f139a 0x12e40c184e109be))) (q (q (w 0x21c5564bef8272 0x273420a842d079a 0x137c1cc849d093e 0x2ab609c84b909c2) (w 0xbf417c834b0329 0x2fe612e874f06da 0x96c11d82e7062d 0x2fe433383fc8477)) (q (w 0x17a41cd865706e6 0x12f426086170b76 0xdce26f84e30962 0x17a63ed8be5030d) (w 0x672333c91d06dd 0x2b5248ec3070606 0x1cb430a4ad586b2 0x24741704bf986aa)))) (q (q (q (w 0x30361a785e4923b 0x544494899f0665 0x6444d584cd06b6 0x30462868588933f) (w 0x30562e385590bf2 0x8943fb84a70669 0x97460a4c1786b2 0x305451086e0982b)) (q (w 0x14a427585b30816 0x11bc09185f90a4a 0xa5460b8ab9033a 0x24aa60bc18b0b8e) (w 0x271a495c19b044a 0x175415180070416 0x12ba495c92b146a 0x15ec15183df019e))) (q (q (w 0xd641aa832b0c22 0x246c55c492b9256 0x24ac2b885731833 0x254368818b182e) (w 0x15b42b58c189257 0x113c26e818b1256 0x132460c492b812a 0x305e528888506b2)) (q (w 0x88c01c890b014d 0xcd42588783043e 0x7a260cc3590c32 0x27ac19c81c71176) (w 0x14277820b138e 0x12bc2f883bd000e 0x67448d87830c26 0x124409081231036)))))) (q (q (q (q (q (w 0x33c0488c191572 0xa8c002800702a6 0x62c4958a7f182e 0x25422784dd133e) (w 0x48e21383308243 0x1bfc2b88b8917e5 0x48c19c860d166a 0x29a0e3cad50da2)) (q (w 0x1df4010858f03c2 0xc3c01b8bc90bfa 0x6742e980dd1236 0x54c56689290c2e) (w 0x1374199878d094e 0xa8e2b58ad5089e 0xce4213cb350dfd 0x71c2b282a30efb))) (q (q (w 0x113c26e899f0316 0x71e09080950da2 0xa8e30c84a70665 0x206e2e38b8f1109) (w 0x24ae29482750b29 0x2cd437f89c7833a 0xa8c19c83591573 0x267c09081c714fe)) (q (w 0x254368844f09ba 0x71e1ac89028243 0x2452481c35917cd 0x258c10f85d31762) (w 0x24561ac8903066a 0x24aa4cfc35915a5 0x129c4cf492b9726 0x12443c14915922a)))) (q (q (q (w 0x24540ce89291322 0xbc43484b8f9256 0x152c1054b938d42 0x193c48184af00c2) (w 0x54430b83330c32 0x193e4d584cd06b6 0xbc42f4c5e905a5 0x1b5c38180f31763)) (q (w 0x17b43f484de9793 0x2f9e29585988fd3 0xf1a090c1211791 0x1fb425780610a96) (w 0x54430b8b970c32 0xf1e4d584cd06b6 0x152e2ac8c110bf9 0x6cc0048155095d))) (q (q (w 0x15dc1ef828d033a 0xb8417187830852 0x44c248848f1236 0x113c12e8c150a96) (w 0x48a1efc30b0f5a 0x24ac48a856515ae 0x48e36883df0dfe 0xb8a1efc7ed095d)) (q (w 0x17ec2fc81130f0e 0x48c1ac83550c1a 0x7ec4ee41138616 0x14b40958ad701f2) (w 0x246c1bd85fd0072 0x111c19a80dd0616 0x185415184a70992 0xc2c3d683c70c32))))) (q (q (q (q (w 0x154a091ca7f089e 0x29fc55c42a38786 0x44c091833906b2 0x3e457441138da2) (w 0x44c0c841238616 0x48418587ad078e 0x44e04a844f09ba 0x67414d89031449)) (q (w 0x13261ac84298666 0x1c0c35f847506e5 0xdce049864f0da2 0x55419588a30011) (w 0x1e1e1f884e28a97 0x7540298059014e 0x1c0c0ce800908ea 0x2b9c17083370222))) (q (q (w 0x4463d6829b120a 0xbe41e984bd0a25 0xdac27184df04ae 0x1c0437e84e706da) (w 0x13b437d8b590a27 0x1fb61718b01033e 0x61c37d8be50a25 0x144e2778b0306da)) (q (w 0x1844478840b08b1 0x1fb406f85130546 0x67423a88650012 0x1eb422787030d7e) (w 0x1fb61aa83590672 0x144a478c0950652 0x6740048475040e 0x144e22787030d7e)))) (q (q (q (w 0xb84451833701be 0xd542a5811111e2 0x1b441b9833906b2 0x6443d680950c9e) (w 0x2f2c04a81130c9e 0x29ec37d41118242 0x1fa22a5c7030dfe 0x14dc2a548f188ea)) (q (w 0x2b543a682d709de 0x267c4938559044a 0x10a40ce84a70c32 0xc1c1818bdd0853) (w 0x4840898bcb0222 0x132204ac0950da2 0x226c3824111832e 0x1b5c5f786be8227))) (q (q (w 0x2fc2090c18b162a 0x1a5412d8be11652 0x285458a87050dae 0x152e22587a48993) (w 0x902481c05702ad 0x1a5412d831709f2 0x13e63688a150dae 0x24562cb83ff09a9)) (q (w 0x1962090c1210ded 0x245225ec4c1097a 0x258c2b9899f088e 0xbc41b544c184e6) (w 0x1b4409084f8922b 0x96c1a84121812a 0x1b44090830b0d2a 0x25604a86f686a3))))))) (q (q (q (q (q (q (w 0x24c427f842b08d9 0x152c095802f0386 0xa6c2fd82e303b6 0x2b4424680fd0ee2) (w 0xd440c5809509b6 0xd46090830b0f5a 0x1a52215c9cf05c5 0x90a11dca150476)) (q (w 0x1d3440981eb033e 0x24c611d86d089f3 0x48227cc0fd09f1 0x2b5448e49319262) (w 0x1afc60687049357 0x289626d8a450e06 0x1f410f88230fc5 0x13e43a686190c2a))) (q (q (w 0x26ac48e811f06b2 0x2ab4380829b15a2 0x3f43688b150d7e 0x247227cc4db0316) (w 0x13e451247e395ae 0x62c090809506a2 0x28544b840959262 0x1b4437b81218dae)) (q (w 0x1c1426186be86a3 0x15540c144c38f3e 0x247636b84f981e6 0x25437b83510316) (w 0x61c06f842a9263 0x26ae04a86e88857 0x149c294883b1635 0xc2c2fe85fb1322)))) (q (q (q (w 0xdb41a087049077 0x29fe12d8694944b 0x62c2614ab9944a 0x10aa261c6d11572) (w 0x17c45c14ab9942a 0x20ec2488b170a52 0x133455c82550d1e 0x1b4426e830b0322)) (q (w 0x130e49889ab0986 0xc92156c2ad0d7d 0x8dc35f8555067e 0x20ee2aa81848d1f) (w 0x62c347c2ad0d1e 0x26ac04a86d10986 0x26ae1af8ad28987 0x10aa13bc1e104ed))) (q (q (w 0x1d4a569c5ed05ce 0xd0446c8325046e 0x11d45694ae9828a 0xce430b85bb0e06) (w 0x2894266836d142a 0x137437b819114fe 0x1b4449884c30dd2 0xc7411f4931812a)) (q (w 0x23c4365431d830a 0xce43cf833f06ce 0x8dc2aa832491e3 0x1bfc5d186fc944b) (w 0x23c4512883a94ff 0x1ba4498818b055a 0x130c04a86f70da2 0x130e0ea8594855b))))) (q (q (q (q (w 0x20ee0cf82e705c5 0x2854478c7531629 0x90441d836e9263 0x1b4449886e89077) (w 0x2e02498c2ad012a 0x137c21b80af07ae 0x5840b1872b09c2 0x2c7435f833f0972)) (q (w 0x136c0438085162a 0x1b4437484db163e 0x24c40c582ad012a 0xb9c0ad8ad0812b) (w 0x58628e85fc815f 0x58e368823b06a1 0x180c30383d50ac1 0x8f419c87448477))) (q (q (w 0x2882156c36d0306 0x8dc28d433f8f42 0x60c156862d0172 0x8de04280870636) (w 0x2cb219fc33f0305 0xd4607982ad0c9a 0xdb4174834b0c41 0xd445f286670342)) (q (w 0x60c09988330c3a 0x4ce0798085010e 0xe142e1845d0c49 0xd3432e8683032a) (w 0x2dfc16941a19162 0x1f6c1a482391342 0xd2e04284b70bca 0x12d427083cd093d)))) (q (q (q (w 0xe164d1818486a3 0x69c1b681a10e2d 0x8dc239847117ca 0x21c079831b067e) (w 0x126417682e9010a 0x686382815f0bc6 0x6840798667046d 0x3cc0c3815f0932)) (q (w 0x2e541e341a18dee 0x5440d0835b099a 0x1afc32287048343 0x68409986be846f) (w 0x1bdc04a86d10dae 0x1bdc079818709ba 0x4ce37b8bc90dae 0x68601b81d50145))) (q (q (w 0xd6419fc1fb0669 0x10de038817a87af 0x1176001800502ad 0x4b409284450f49) (w 0x146e01780f91146 0x15860ce8ad7161d 0x2b84038821f0145 0x219457781230b87)) (q (w 0x1640d04123805e 0xccc19b8357033a 0x19449b829b120a 0x2b840fd819c8343) (w 0xfc40564607926e 0x11bc0f084e30c8b 0x4ba333c5fb0bf2 0x199c4c485df0896)))))) (q (q (q (q (q (w 0x1940d08607006e 0x54449b81230012 0x170c0ce41238f5a 0x24dc017886515de) (w 0x170e19c88ba8343 0x12c41f8817b015a 0x181c01b84df09c6 0x11d40d0800900ca)) (q (w 0x1bdc3d681230e06 0x216c0bd412382a2 0x67423a82210446 0xc2c183870315c2) (w 0x54449b86f70246 0xccc14c83c68247 0x544091835b0c9e 0x285c1ac84288247))) (q (q (w 0x1f8c18583030e06 0x68607c88650a36 0x5541e3c1530011 0x45413c80a28853) (w 0x17ec3f1887316d6 0xcdc02980590332 0x9e60cd828d0e5a 0x146e14d8c151035)) (q (w 0x100c2fc83bf07bd 0x28c57881e10f06 0x1f421543bf814a 0x250c4b580bc87bf) (w 0xf7c1df80691236 0x67412e80370a36 0x8dc5c783d70dfe 0x1eb4004842904f2)))) (q (q (q (w 0x137437b81230342 0x25436881630266 0xcdc0ea87b880d3 0x144a11bc29b120a) (w 0x8dc3f683290ea2 0xce41aa819d006e 0x1c0c50b837307ae 0x10a43d6800900d2)) (q (w 0x4cc37b81230342 0x137404a86d102c6 0x44442f870480d3 0xc0c381819d08ea) (w 0x10a4034830b060e 0x1bdc09186bf0342 0x2540b1813309ba 0x88c0ba40698da2))) (q (q (w 0xcfa088c357066a 0x22c45ab412386ae 0x58e15d819c8267 0x686001800502b9) (w 0x17ea11bc3390465 0x2aac48d80391552 0x21409e89fe84f3 0xdac12b8259010e)) (q (w 0x23641a081870306 0x1ba436b870501e6 0xcfe03486f70da2 0xd7413c84d10c2d) (w 0x6721b9c30d0baa 0xf5e1bd83bf8a5a 0xf7e2fe85fb0ba6 0xd7c21b44299236))))) (q (q (q (q (w 0x5ec0398428886f 0x1bfc12e836d0672 0x10dc5a0819d1256 0x4841b980f31276) (w 0xcfc26e86d7099a 0x48637b86d1012a 0x8ac09683ef1235 0xbc05280ad0042)) (q (w 0xdec29385fc867f 0x14a42fe44299236 0x5ec5df8176886f 0x1cc48d812e8a27) (w 0x34c0ce8177006e 0x165c13b85928a37 0x364223817884ef 0x17f42fd83bf06f6))) (q (q (w 0xc2c13c891b06c6 0x1b446018694877f 0x177e38286e90682 0xfc4327c46f09c5) (w 0x3e4017833f025a 0x52c25384ad0012 0xcfe038830b029e 0x1b44333cb9b0dfd)) (q (w 0x3640bb46838dd2 0x10a434140d9898e 0x2eb434144298616 0x10a4265817b044e) (w 0x366038833f01b2 0x53c0a588650011 0xc2c13c83bf033a 0x67406b812484f3)))) (q (q (q (w 0x2407c8865005e 0x1cc289814f0296 0x177c06c82790996 0x1a404a84dd0e0a) (w 0x4b206cc1210616 0x19f41d8887305ba 0x17f42fd85d306f6 0x280213cc30b1236)) (q (w 0x2a5a19fc35f09a2 0xd7c19f8bb504f2 0x9e6185819b032e 0xc2c48d899107bd) (w 0x1e240ed8a96877f 0x10a60ce83df8bfa 0xb8c15281db1641 0x1b40bb810f05c2))) (q (q (w 0x10a40ce88650012 0x1b628d84d10616 0x43e34a825b1571 0x674432877700d9) (w 0x9e41df810f06e6 0x25406c84dd099a 0x48418580690da2 0x1b434786e880db)) (q (w 0x1c0a036c0690da2 0x2f2437b40d99762 0xb8c5fd8624821f 0x61c06f80f101da) (w 0x3b40c14121830a 0x10ac043883316d2 0xb9c17e8621032a 0xdb419e833b06de)))))))) (q (q (q (q (q (q (q (w 0x1fa438242798da2 0xa9619c834106ce 0x18141c985bd0835 0x269c2ac8661169a) (w 0xfc425d82f90b2e 0x11d427185e506d6 0x2e4419437384aa 0x7bc5ce8121064a)) (q (w 0xb9c17c8a7f134e 0x11d4271836b07e2 0xdcc382825d04aa 0x11d424c86ff054a) (w 0x1ba4381827904ba 0x1bdc036810f09ba 0x269a034c6d100d2 0xeea036c349070a))) (q (q (w 0x20c424e855b009a 0x120c1ea842d07fa 0x19a433980930c06 0x22c426485bb0cca) (w 0xb9c17687710bf6 0x219c44d839906de 0x1b5c246844f0212 0x1b4458a8705096e)) (q (w 0x108429486fe8243 0x1434107821d033a 0xbb417487710436 0x2c545f7836f05ce) (w 0x1b4409086011322 0x1a436b848d0636 0xdc41fe412186da 0x219c44d83990906)))) (q (q (q (w 0x223445886730cd2 0x2e1c0ce421d896e 0x1c144c8892b06b6 0x1a545f786bf043a) (w 0x97412d82590dfe 0x42436b812104aa 0x123458a844f0da2 0x534303412180d2)) (q (w 0x742a5821d8012 0x1eb43b885fb03b6 0xb8c170812d0252 0x25409080fd0616) (w 0x1f3a090c069091a 0xe3a13cc1850262 0xa961e2846d0006 0x36606c80ef0709))) (q (q (w 0x1d62090c1210e05 0xd2c11c821b0552 0x95c5f782f106d6 0x14621a5c7db04b2) (w 0x1fa42f582cf08fa 0x269c38282b30552 0xd2c06c806d0cee 0x97412c833901de)) (q (w 0x178c3ed836b0bd2 0x86a036c31b05e2 0x60410980b71426 0xab411e8b2f155a) (w 0xb8c14d819f0e02 0xb9c17c82fd15a2 0x3f458a831b06de 0x84e1b68279010e))))) (q (q (q (q (w 0x11f44d1835107f9 0x219c44d89a70cd2 0x96c12e83491162 0x2e1c260421b84b2) (w 0x1f8c183894884f3 0x1c143f4846f04f2 0x95403686d70436 0x96c34a825d0dfe)) (q (w 0x1c1210dc3670672 0x12c425b85bb118a 0x2ab424e85a70d7e 0x18943808183016e) (w 0x269c140829b1346 0xdac17382f915a2 0x1d0c1214279962a 0x61c0c280150262))) (q (q (w 0x86e19c821b010e 0x9e6043808504f1 0x14e41ab835b159d 0x7ac0f9833515c2) (w 0x61412181310286 0x1c0455686bf04f2 0x268414d819f0c6a 0xb9c17c8ad105c6)) (q (w 0x95c37f821b06d6 0x3f4109825504ba 0x136c58a806d0dae 0x48404a86d10636) (w 0x280c236406d80d2 0x4b454a81db003a 0x1dc456885fb05c6 0xbb41b741218616)))) (q (q (q (w 0x2dfc4d0862103e7 0x1d4c04282138306 0x1b5c368833d0676 0x19341b5421b828a) (w 0x1cac075883306da 0x1ba436b821b0ea6 0x1a40368b150da2 0x3f424681208437)) (q (w 0xc0c1488ad08243 0x86c09087028487 0x2560368069012a 0x84c4d3808501b1) (w 0x51419e833b0fb6 0x2c542f186e90dae 0x36448a86d681b3 0xeec25040d98da2))) (q (q (w 0x20cc19380b703de 0x2b440ca82810caa 0x2141b782e705fa 0x51418e818306a2) (w 0x1fa2090c33b067a 0xd9c4d38351169e 0x51419c87050242 0xd0419d86d1162a)) (q (w 0x1b404a80d90dd2 0x2bc1b5412180d2 0x2c5409086e9028a 0x1a4036809501b2) (w 0x1b618388ee80d3 0x1c40fe85690465 0x2be57985fa812b 0x3660f281d70a09)))))) (q (q (q (q (q (w 0x17ea090c30f086d 0x2252109c30d0b96 0x12dc38c421b8ace 0x15941d48a6a84af) (w 0x1bfa13cca4d1746 0x672156c6fd0ab6 0x1b5a17cc6bf06a6 0x76433a431d9316)) (q (w 0x1c7425b870a8697 0xd8c116817686e3 0x15441108ac086e7 0x16d40678766870b) (w 0x2e842da43bb8b66 0x8bc2a843bf8b66 0x106e20584ae87fb 0x1942210c86b1415))) (q (q (w 0x16b42fc4429881a 0x10de25286188857 0x120e0a183b70941 0x672250c29d0011) (w 0x131e0f084c1843e 0x1a52264c1370309 0x2b6c37945139692 0x4a228cc6ed0de2)) (q (w 0x1b5a28dc46908be 0x26c1f745df81e6 0x1d4c37a409b8142 0xb844518bb28143) (w 0x181e1e180088bd3 0x18d6199878d02ad 0x1c0a326c94f10f1 0x1bca32ac6ab0902)))) (q (q (q (w 0x195426f46618902 0x19ce18289848cd3 0x19d64ca822511d5 0x1a0e35c84810e45) (w 0x1bda330c6610d51 0x136c523468f962a 0x155441346ad8d5a 0x12dc38247178d56)) (q (w 0x12dc341471989be 0x182238cc7190cd2 0x36a38ec705055a 0x5d60ba817b0892) (w 0x28722e2c4390b89 0x1c6638c8713148e 0x1c4a050c0a10e25 0x134a396c6f5028a))) (q (q (w 0x144c37c474387c6 0xd1c36545138dd2 0x1be21a3c6f30e46 0x60c365c6e9028a) (w 0x1d464c38a348e8b 0x1ef23b3ca4b0dd5 0xfdc2e247a18a42 0x138c26f873307e6)) (q (w 0x3d441545c58a1e 0x1fa65388a968f9f 0x1b06423872b0d81 0x22316c4130c59) (w 0xeac02047ed840e 0x2b2a1d5c0a30152 0x8c4566481b83ce 0x20ae1188b38904f))))) (q (q (q (q (w 0x1932091c14d0245 0xc14561464d8a4a 0x25613980949063 0x2c8a1efc30907bd) (w 0xd5c04a4833832e 0x21ae1d3892e812b 0x2e1a1efc19907bd 0xddc204488d86be)) (q (w 0x2256112819c8813 0x1b34451c0831399 0x1e42351c6a30e26 0xa640044791835a) (w 0x23be0dc853691d7 0x196a495cb8b007d 0x2eea00bc4f5002e 0x228c349465b8332))) (q (q (w 0x21ca349c6eb0d7a 0x29dc12648a3917e 0x12f403f8626917f 0x24be14c8afc897b) (w 0x24c616f82450661 0x2d824a4c29d15f9 0xbfc3a7494f8116 0x29c032818e930f)) (q (w 0x200440940658156 0xd044cc48018536 0x265645886589317 0x268619a83590ac1) (w 0x6740d68a431209 0xcdc1aa835900ae 0x269e14d82010e9a 0x15864d081fb0ac1)))) (q (q (q (w 0x2686069818b0249 0x2d624ffc85d0495 0x10742db4a01840a 0x80c14c83369407) (w 0x287603e8b6c942f 0x254a512c0b70831 0x112c0be4953853a 0x274e0f589d29487)) (q (w 0x2b8a523c191024d 0x285c0044a4b8116 0x29de06f8744942f 0xdea42cc2fd10b1) (w 0x195c59d48a99152 0x9bc0d6824c94ff 0x2aae18182e0952f 0x1ba2556c56913ad))) (q (q (w 0x2b0612a8ab991b2 0x4aa4dbc2bb136d 0xeca1d0c3a1074a 0x2c9201dc52b0076) (w 0x195427143a58326 0x95e12b87089587 0x134a066c0cb0199 0x104c2144acb903a)) (q (w 0x10a61a08ba48827 0x2b9a566c0210c3d 0x7745e24acf8eb6 0x5f2569c25104a6) (w 0xd3c35e4ae382a2 0x2c0e10083368d7b 0x16e2501c5cd1405 0x2c5614e8b0f8846))))))) (q (q (q (q (q (q (w 0xe3a58bc80905c5 0x8a403d4b1b8746 0x208413e85b49647 0x1edc35d427d8bf6) (w 0x165a35dc6e70dbe 0x51424e47b7956e 0x2cb62048742964b 0xd040a2815b1169)) (q (w 0xdd41bb84d282b7 0x2cbe0128008916b 0x2b2a250c08d0941 0x2b2e47b84e907d2) (w 0xdaa0adc4b102b5 0xf8c3424b3991ae 0x22e445987428d0b 0x2cee1f485348e87))) (q (q (w 0x2d261ee8bab0d09 0x218600280c710c1 0x19b25a7c5291281 0xc2c568466d818e) (w 0xf8c1f589ba96b3 0x17dc27d85b296c3 0x1c140ad86f89703 0x106405b884682b7)) (q (w 0xd441cc842d0d7e 0x51459284e109be 0x94220cc59d0962 0x113c20c4b8384e2) (w 0x1da459986148833 0x67417285ad168a 0x3f458981b911de 0x2c92477c0690486)))) (q (q (q (w 0x137c1a88479144a 0x19ac0a283910e8a 0x1674258844f0e06 0x106620c831b02b6) (w 0x2cce06980f7024d 0x239a20cc4190df1 0x23b426a4b878aca 0x23de47b84e907d2)) (q (w 0x2c924b6c37512d9 0x2e2e39580df126a 0x1dca5c7ca15163d 0x1a2336c4690cda) (w 0xc441138769049a 0x10f44f882bd06c2 0xeec27e84fb08da 0x2e065c0846c972b))) (q (q (w 0x2d845cdc5dd09c1 0x13544f88361044e 0xc2c0c78b81087a 0x12c428e8b951266) (w 0x19b42e388210bee 0x1a125b0c31b0f12 0x27c415a819d044e 0x203c47685b509aa)) (q (w 0x1e244b68b6109d6 0x1bfa5b0c5c71042 0x9343688b818e9e 0x6741af87690ea2) (w 0x16d41dd82d7056a 0x19ac293852309d6 0xb9c410831b16c2 0x10642e385f70f12))))) (q (q (q (q (w 0x202c15243bb82b6 0x2ebc0ce87b307ba 0x23dc407856514a2 0x171c410878912da) (w 0xe8c5c586f8854b 0x19b41dd82a50cd6 0x10642e387890bee 0x247c0ad831b0962)) (q (w 0x19241b7415b8962 0xeee3678704854b 0x1afa20cc15b0dd1 0xab4301466d939a) (w 0x110445c84968d9f 0xa545e2480b916a 0x5c41f3833516c3 0x65c3d0417182d2))) (q (q (w 0x17be47e85ee87cf 0x11e423e83f50e6d 0x13841a4834d04c6 0x1a542f287db10ce) (w 0x12723d0c7030dae 0xe2c07d846d0816 0x4c40a681490012 0x2d8419941498962)) (q (w 0x12c43d04b61866a 0x20241008b089717 0x241407f80fd0012 0xa6c0dc8a4f05ca) (w 0x2c245c587049613 0x22e659688b90832 0x2cb62f78a5716c1 0x219c19c846f0292)))) (q (q (q (w 0x1c1438186690bca 0x6ec4d741498962 0x2421185b6935f 0x6c44e28a930652) (w 0xd5c1a98811033a 0x20f453e87790bde 0x26bc3bc85ef06ae 0x135c20c88b904e2)) (q (w 0x1e84382483d8df2 0x1ec63ab87b09173 0x20f45c5c0690cd1 0x404409483d8962) (w 0x2bd25cec1bd172b 0x2e863a6895b00ba 0x123426983e31015 0x1d0e41e87430882))) (q (q (w 0x134c1f188b51675 0x202e3a184eb103a 0x270c2698b730d09 0x1d0c275881d0832) (w 0x2284355483d9016 0x165c12a8b3b8dae 0x134c1f483e300d2 0x20f43a184eb103a)) (q (w 0x221e064888696e7 0x2d3c4b385f31081 0xa6c4148853110e 0x106426983e316e6) (w 0x13ac40e880b107a 0x1d9435547438e86 0xda241ec6d71017 0x9540a443698c92)))))) (q (q (q (q (q (w 0x1c0c36b87a10fb6 0x52658484b10e0a 0x1e8647e8af50bdd 0x204a0a4c1490dd1) (w 0x2d0c0da884188d2 0x259e2588b8a910f 0x5260ad84d70292 0x842928bc504a5)) (q (w 0xe2c0dd846d0a12 0x804068800895eb 0x14242d68a3708d6 0x6c429288210bfa) (w 0x5b40b98357033a 0x5b64ae8af50f42 0x1c1437e82ad0a85 0x2bd6098849c82e7))) (q (q (w 0xd4c46a4b098666 0x16c42d588211612 0x5b6258816d0816 0x5b246ac1b11825) (w 0x5b625886e9123e 0x2c261c581bb0a15 0x1e841ab8a8d0339 0x1ba40b689c31612)) (q (w 0x52626b814902b6 0x1bfc36b89f50d55 0xcca4e1c6d102db 0x2e840b649f58ef2) (w 0x1ba45ce816c951b 0x2a3403486d102b6 0x52437480690da2 0x5260ad874309ae)))) (q (q (q (w 0xb7a0b6c4b10e39 0x2a3614d8b0d036a 0x1d0c0a4833902d9 0x5b619c871c8293) (w 0x1be25b9c1230339 0x23444441498292 0x2b3c33488b90316 0x5b43d0488989d6)) (q (w 0x1d0c37484b11112 0xfac1f1815b09ae 0x524275881d09a6 0x5b637c84b11716) (w 0x1bec288897309bd 0x12c438282ad0dfe 0xf2c0b685e30b3a 0x524275881d09a6))) (q (q (w 0x1d9435441498e86 0x95419c8a1882db 0xbc43ed82ad86d6 0xfa41ee879287d7) (w 0x1c0c1f586d68e87 0x10f42238b4307d7 0x524101874309a6 0x2d0a444c9670832)) (q (w 0x284245cc43d088e 0x2c645a547558eaa 0x4424b3c1eb0dfe 0xa7c0b8819d144e) (w 0x111c4ae85b71042 0x134c48b843d0892 0xb4a0b8c2030e86 0x1aac59c836701ca))))) (q (q (q (q (w 0x1c1436b8b191676 0x25744108b1086cf 0xd9a224c43d088e 0x271c13b43678962) (w 0x117c5ff83e912ba 0xd9c40189170e4a 0x135c0b880690da2 0x222456586e9116a)) (q (w 0x203a0b8c15b0292 0x22d42698917088e 0x154c4b386d084ef 0x9dc1f483dd0e86) (w 0x22240ad86e902e2 0x1fb20adc1491596 0x2ffc5868ae7125e 0x134c1f483dd0aa6))) (q (q (w 0x52444484191172 0x3ac5c2414982b6 0xd441cc815b88f2 0x5c627084df0306) (w 0x1be438186bf0272 0xd9e549875684ef 0x12c422782770dad 0x23dc0a442778b3a)) (q (w 0xab6156836e888f 0x2d84596852b0bb9 0x9541f881310766 0x13840b8848b006a) (w 0x1c0c36b86690fb6 0xe242ce844f0df2 0x9dc1ad866b0f42 0x2e2c25881490832)))) (q (q (q (w 0x95445041718962 0x1594535853484ef 0x1126220844889a7 0x6742948a811641) (w 0x13ac46a89c289af 0x208422f84630b66 0xd641f1819d09ae 0x27c426a861106aa)) (q (w 0x2862224c5c70892 0xd640fa8a510456 0x26440348821033a 0x171c20c8449091a) (w 0x1dca224c14902e2 0xca441084d788be 0xd641ee8553033a 0x27c426a861106aa))) (q (q (w 0xd644b145358b8e 0x2574410880f033a 0x25b429a843d0882 0x171c20c8449088e) (w 0x1a221ec14902e2 0x2abc275827d1432 0x17dc29185270ea2 0x11062e3835b122e)) (q (w 0x1524223ca330339 0x207c22088810ada 0x19ac2e384d1176a 0x1344267896106b6) (w 0x52420c8171087a 0x256c344874c82e3 0x10f658a88531022 0x11064ad805d0e99)))))))))) (q (q (q (q (w 0x9ac57f8baf0339 0xc644a480088893 0x11240348bf917a6 0x22a42c98b9d0a42) (w 0xf8c45c829b0d0a 0x209440943e387d2 0x221a224c1b9134e 0xa6c3c68bd30c1e)) (q (w 0x14d614d88b6899f 0x1ec429a80ff02ad 0x23bc2248bf9099e 0x22e426a83e9173a) (w 0xfa4275843c87d3 0x5244b684d507c6 0xf8e0b884191172 0x2b9c10580691011))) (q (q (w 0x2e843a68441149e 0x106414d83e306b6 0x25421f1c1710292 0xc1c0ce43e986b2) (w 0x19a41218ad1087b 0x5241f4829b0962 0xf8e0b8841907c6 0xd541ac8a8d0339)) (q (w 0x108c5ce80090882 0xb82220c5c71686 0xfa458687890192 0xa6c5a1844109d6) (w 0xf8c20c85c7140e 0x1c0a064c14902e2 0x3fc00441498ff2 0xb8207fc2e5149e)))) (q (q (w 0x5c60ce8ad71466 0x5c40d68a3705c5 0xf8e0108af682e3 0x1b521f4caf90c71) (w 0x1dd44b244199656 0xaf45e744418b8e 0x133e2e488208893 0x135601280190765)) (w 0x14d637b89c10dad 0x942308c0230389 0x1a160e28a93011e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,257522661627163368079881732167),(29,4888595568657767060404891605606545),(50,62870636558501530330816648),(52,1425561),(54,1040432130579177622),(68,1697181528371671154694),(74,8892389092256384262289),(77,71334740848004539675189385),(80,1135026965348057102),(87,623997043402050974995499638963),(94,534854176828936409132123234440),(95,8117414157133615882380),(100,133605495619799),(102,133605830647955),(108,127008761127081),(116,9187577560622870315190),(127,7932924208295196278922),(135,16644751542),(136,6899861494274374975636),(137,16912179280),(144,1121528812863299737),(145,102815948316811),(153,563001085544341544),(154,224855966588942),(157,414381199000559645),(164,138555110080629),(172,119859250954395),(173,164715608954881166892338476180098538225687),(176,1121528813870317752),(177,134702188298408),(182,837753097467387918),(184,6899906538517992652950),(185,1135039063196975146),(186,465519862336850895076083253388),(202,222104838832168),(208,119859250946183),(210,1058470171004977293),(227,1139539910891774106),(230,108807751488354105707528262),(249,3691380777),(265,1121529912375025817),(268,1866202061346350925282251137851418),(269,1085496716571312273),(270,6899906534668695126150),(283,8707655931444491026493),(285,309520072802661997625461055560),(289,1094492919233421465),(292,100067437764751),(299,1135033564565127261),(315,11878719513),(316,1139543212648005808),(317,131953275027600),(318,75264635376617605148623000),(325,34456525915544701768908806),(329,9298262516566905512115),(331,1099011913835520147),(337,1062978719373934731),(338,136351656902704),(342,102816082640952),(373,36573105438660073663946796),(377,842270998598623371),(380,851283145454321692),(394,136351858475160),(395,3758481425),(398,16644489273),(407,14630756445),(415,139101979648157),(419,9298276008122253246514),(421,126455515504777),(424,6107537434),(435,73449143430113391803678854),(436,1116992773347049520),(440,1135035763588415581),(441,5111711970866114490478215791067284),(450,8707921672960839467182),(459,108807751488354105707266086),(464,7416487435122425118868),(466,544755279439118144216088346768),(469,435805674616520401644369838214),(477,16912711741),(479,9003105606937009897652),(483,986391133134340230),(487,58830449516621),(491,9187528003982458257580),(495,9335174016363987919017),(497,824254950485975175),(499,9298244509318174343337),(500,842269349196906635),(501,1116995524140327082),(510,1058470169930997930),(515,16107839632),(516,14295900304),(521,34759827421229969580310534),(524,69520097636370898410143791),(525,990912328102002771),(527,11678122006),(528,73450914529229594131062918),(531,16106618927),(532,133599052128315),(533,9187573050975391776947),(539,1139540462795317436),(541,1058470171877130378),(542,833266548458487961),(544,76473745663681218024767700),(547,842274846687969448),(548,76473745663667472048791724),(555,1085496717980950733),(558,119857237680263),(560,134706416558269),(571,14362542169),(577,58829979664395),(579,119311441690777),(592,73448995856160250357997706),(606,28110181767801028426719238),(608,98967926169768),(609,1085497268139008167),(610,1139544312226996437),(611,128105185681579),(612,3959660558),(615,1121529912375287977),(617,76473708761182573486997692),(618,8560262142083443318919),(619,9335174031209475530930),(620,9187577548526832779416),(636,102265051078711),(648,62129655570505),(649,119859250855983),(650,788225053955334286),(652,74962256289192566078259256),(653,7933050312382290796692),(655,8892398125847945208020),(666,117659958444082),(667,9150666051479267508390),(669,37783212025555049519997010),(677,134702188167317),(682,12483526683),(686,37783396483989686670753832),(687,98414076256354),(688,9334894775043940892811),(689,37480832969660159670714408),(695,1058458625931321514),(702,9298244509318174605513),(706,66528037503032),(707,563012083009781840),(711,15906709713),(737,1548465),(738,4575337528514627559512),(748,1139545409590984885),(749,9150688575525389566132),(750,16107307089),(751,12214525975),(754,68727597662268),(756,828762948696744074),(759,73449180359629785277874310),(771,1058466322579603590),(776,1035927981128999055),(781,9335151509361906786461),(782,213856219643910),(783,8633913992245169733770),(784,213308745809960),(785,34456525915544702910005266),(786,222652312666118),(787,224851335921670),(788,224853617901608),(789,9298276039463032750258),(790,2332699959924212464562009437978630),(792,9298280542513306992820),(793,842269349196734606),(794,8043627195683594010770),(795,3252563),(796,846779546028261515),(798,218258695880776),(800,17531121683048928624328710),(801,213310893555784),(802,6493974569610130817105),(803,1121496924475826326),(804,136351656902713),(806,1121523315976626345),(807,1777744),(808,3099395317538511470598),(809,3285323),(810,16644243545),(811,222656742391880),(812,224306009833544),(813,8929061902373466005673),(816,1116994972370542650),(817,1090000867430719627),(819,131949784424495),(820,16644243548),(821,139103053611165),(822,10469728270),(823,4612231017761558331496),(824,36271058496239748084465688),(825,1139547609419407541),(826,1094503917571096749),(829,9335151511563212128460),(830,1121523314298642585),(831,3959881757),(832,1099011912359174291),(833,1135043455740772441),(834,69519950035413760782499974),(835,9003105606939157643476),(839,737366),(841,8043618171439626534959),(849,9298140883639952441391),(850,1116978479696125980),(854,136349643128921),(861,623992508675596551167242788890),(862,837755300986986554),(864,119857236893718),(867,1080949679992578107),(869,14631256091),(871,1080992561818927196),(873,563012083009683516),(876,8120926295),(881,1450040),(899,1103483076057931942),(906,70730646769417284110114830),(907,102265051611223),(908,138555109884056),(910,1135039063196926012),(915,8486186887577791701081),(916,1117024659184681049),(917,6107389974),(918,1135026965348057115),(919,1094503917638443206),(920,1040432131049119914),(921,544999334170386520),(922,56826413437437686706446470),(923,3099395317540793450536),(924,824256599686439062),(925,9150666051479267770566),(926,119311240405195),(927,71334740879533037279838348),(928,1058448728514674830),(930,14631256086),(931,828762948495417479),(932,76473524293741835720483018),(933,103366643761179),(935,7583760431),(937,6107389966),(938,4868293340527363173793438630273066),(939,1094477525801844870),(940,66524144877606),(941,76171477315281164759933111),(942,109962371203209),(943,8892375605098747134086),(944,1062978716488294539),(945,1085496714558021771),(946,3691192334),(947,981886983817895994),(948,139104596893867),(949,8389091384),(950,1139543212648366288),(951,1044962122311065775),(952,1121523864993988761),(955,120407060603014),(956,102814874558598),(957,101714959458342),(958,16107675695),(959,792729753295634571),(960,1040432131183337622),(961,139103053766856),(962,1121530462063755417),(963,1712216),(964,1139547611231617208),(965,9187573042176412975271),(966,103366643826827),(967,6899906535768945041547),(968,8670811988390934077609),(969,1062978718233223343),(970,1139547611231699122),(971,1094504467595583658),(972,1139547611231748312),(973,1085494517078286505),(974,1040432130981970062),(975,138548934582331),(976,8965964399368870273158),(977,842269348726947979),(978,116560246309013),(979,66196252509633430609363084),(980,9334975834338937225364),(981,9150670557827942449320),(982,842274297670213779),(983,132505715417264),(985,129206173802669),(986,1135039063399211180),(987,72846414644858892733243558),(988,6494024117452704669832),(989,1135037413930442924),(990,9298244509318241452204),(991,136351858475181),(992,102816753819802),(993,17833685210871661313736710),(994,1918659564040838266886),(995,66528238567449),(996,102816283836477),(997,455616342022563348727372857480),(998,824254950418817166),(999,828762948898070675),(1000,563016481593065532),(1001,66528238559257),(1002,129207784136843),(1003,1085497266260017296),(1004,129207784038539),(1005,8120623152),(1006,544997684231733304),(1007,1139543212648317098),(1008,96218408665131),(1009,6899906536868456636566),(1010,139102985822264),(1011,1139544862318485724),(1012,5111783787408652625982233968566452),(1013,103915594293390),(1015,8006792252681929171110),(1016,1085497268072161446),(1017,463901551636135983),(1018,132506722107441),(1019,139104597278893),(1021,7416487435123968778406),(1022,131951059410991),(1023,563012083009585200),(1024,73450729886136376067539078),(1025,121510599155912),(1026,134704738697353),(1027,851282596235452572),(1028,136351858401432),(1029,10200997902),(1030,9298280542513307254996),(1031,9187577558973267247304),(1033,1094477526070509718),(1034,1094477526070542490),(1035,1139543212648243404),(1036,824254950418858126),(1037,128103306305670),(1038,133605831188693),(1039,1121530462063894697),(1040,136905573990569),(1041,8154384215269987958920),(1042,118209782145162),(1043,130302598029450),(1044,1094498968359362743),(1045,138554573168781),(1046,68723436568602),(1047,563016481593032760),(1048,1121523862846480534),(1049,69519950035413761118060678),(1050,1099011915513651410),(1051,130304812941480),(1052,8389066781),(1053,824241198402494478),(1054,12215058446),(1055,1121528813870252208),(1056,8966086009753754329254),(1057,8892375597952793968813),(1058,134702725243050),(1059,3959660566),(1060,544997684231471129),(1061,515043509127709532471063355532),(1062,68725584248858),(1063,3911052058430999183366),(1064,1139539913509396685),(1065,1099011914909311159),(1066,61057026490673648194666635),(1067,8966176068551893532811),(1068,8120508433),(1069,1810520),(1070,1171478),(1071,8389328925),(1072,69521204589670402100715667),(1073,68727262249051),(1074,100616656593031),(1075,8389353560),(1076,48384350666807),(1077,1135044011537080521),(1078,56221766037669437796352171),(1079,1121530462130856089),(1080,623996742240588306150480822446),(1081,8486331036855090659496),(1082,5838921754),(1083,824256049930616982),(1084,1121523315976634537),(1085,1121529913046130869),(1086,1044962122311319752),(1087,134702725243034),(1088,9335174031210683580598),(1089,1121530463808970968),(1090,1139547611231781084),(1093,1080992019110232231),(1094,1139543208688459933),(1095,1121529911972389045),(1096,50583642390587),(1097,9298276039463033012434),(1098,130304208887976),(1099,1121528814004240556),(1100,1062978719844090060),(1101,8389353552),(1102,851278747542053002),(1103,1121528814205984976),(1104,3691380761),(1105,8486331036855090684078),(1106,7674638245172531814415),(1107,3959832605),(1109,133605831123122),(1110,626472924403067052012930293960),(1111,9335169526511544508630),(1112,224858516987944),(1113,9187573055923462799573),(1117,1450044),(1118,1121528813869301820),(1119,8633913992795529773222),(1120,1237018),(1121,1548336),(1122,1139544860908806301),(1123,1085496717980573866),(1124,792729753094414482),(1125,101167351095319),(1126,1548344),(1127,134697892724818),(1128,36271907132035531643879464),(1129,9335137998015014060236),(1130,1121523314097250473),(1131,9187451394952519974969),(1132,8389091376),(1133,1139543212648267957),(1134,1062978719844114637),(1135,1139540462862213293),(1136,563013732679901276),(1137,1085494518957662409),(1138,1121523315976626377),(1139,132506990485680),(1140,76171477315286115515269330),(1141,842273747645841542),(1142,1139544311555875029),(1144,14428889102),(1145,127008761258150),(1146,132506990739537),(1148,8929066404872709161106),(1149,1139543212648243401),(1150,846779546028187787),(1151,1058449279075721355),(1152,63475173277808086433841299),(1153,981870491076804751),(1154,1094477526137757862),(1155,1139531660124684344),(1156,121510733349021),(1157,1712220),(1158,73146875099735434166681735),(1159,136905573728345),(1160,1040432681274704047),(1161,1515568),(1162,8120664119),(1163,136903762043084),(1164,1044962122311344342),(1165,136903761952921),(1166,102266796474455),(1167,1777756),(1168,1139539913106604205),(1169,1139541013624946888),(1170,626472924366146514227314466984),(1171,1139539913106481325),(1172,1139547609687875765),(1173,8892123369431062618246),(1174,8929070911221921120426),(1175,968376736571383955),(1176,56826413432934087280435375),(1177,1121529912375042229),(1178,972895730300797011),(1179,842273747780214938),(1180,111611974123661),(1181,1269782),(1182,1139540462862180509),(1183,1139539913106366621),(1184,1121523865061089449),(1185,1121523315305275561),(1186,1121528814205862057),(1187,9335174030111171870889),(1189,132506721845329),(1190,119311374540951),(1191,1058442681200550027),(1193,1094498968963309715),(1194,9335174031210750632136),(1195,8892393620597372199057),(1196,6862977020473640075402),(1197,1094478076094898330),(1198,1121529911972421813),(1199,53199119357155448965939336),(1201,1139544862318100653),(1202,76473745663681218024734920),(1204,76171514199765411257778348),(1205,9335174029561080512725),(1207,224857711607857),(1208,5838921742),(1210,1121529913046376658),(1211,1121529913046393045),(1212,9187577559523157213353),(1213,1094477525197996179),(1214,9150666051479267909830),(1215,1121523315305160857),(1216,55616343775557155709649032),(1217,9335174027911947329752),(1218,1139547609419415733),(1219,66528037167129),(1220,1135041812513890484),(1221,68727597391897),(1222,94015492808802),(1223,1085496714558021774),(1224,1139547609419391129),(1225,1058448728716075162),(1226,4612064362582361219112),(1227,8120926233),(1228,8120664089),(1229,224854087524358),(1230,8389599285),(1231,1139543211641364653),(1232,55616380669045303061651592),(1233,222657211752454),(1234,3959857177),(1236,102816485294234),(1237,1139543211641249949),(1238,133605831155925),(1239,1040428282691068039),(1240,1058449279075868826),(1241,1094503917571219669),(1242,1085463729074946190),(1243,139102986346675),(1244,1044962122311000233),(1245,70427603630808318149271692),(1246,139102986313901),(1247,1049465169229701263),(1249,131953610571928),(1250,1040428282691272873),(1252,1085497266528559277),(1253,544755278406032920444406988938),(1254,6107144206),(1255,91812442529806),(1256,544755278295338944103755939978),(1257,130303604383842),(1258,1103514961828012178),(1259,9150670557827942441133),(1260,114912589840528),(1261,1135011021960126620),(1262,98416425255046),(1263,8966135548799832473746),(1264,18438037404183536125165574),(1265,8929066404873044705419),(1266,68727060520977),(1267,1040432681274695830),(1268,1085495065357689003),(1269,8523413684433464967302),(1270,69823804979450584575099014),(1271,1135039063399309484),(1273,517946396499173414),(1274,846779546229514374),(1275,7674638246272312606736),(1276,76171182131347188388020378),(1277,127008760782983),(1278,1121528813870399654),(1279,792729753094504470),(1280,1058470171944280203),(1281,1139544310817661106),(1282,522480785875066930),(1284,1121528814205796553),(1285,129207784546474),(1286,68723436568618),(1287,9664061462),(1288,131951059394602),(1289,68725584314394),(1290,9664061455),(1291,71031291808897980798419078),(1292,846779546095444138),(1293,16913211548),(1294,1237135),(1295,16913219672),(1296,48384350765111),(1297,846779546095444141),(1298,34457559077345613054541847),(1299,8892118868581959295122),(1300,824256600088977543),(1301,102816283992218),(1302,136351858450599),(1303,1040455773099180166),(1304,1094503917638443174),(1305,102816753819818),(1306,9335151511563211866284),(1307,101716571013289),(1308,76473487157030168680571050),(1309,9335169526511208620205),(1310,1139539913509134509),(1311,1139539913509036205),(1312,842269349196808334),(1313,74054823978158554413744268),(1314,138553096110173),(1315,65287750332474189107298440),(1316,833266548525547670),(1317,1085463728873414795),(1318,1139543212648366256),(1319,968374537145409671),(1320,1139547611231781052),(1321,8486321992267675230262),(1322,435806883542358030672054009992),(1323,792729753027223687),(1324,833262699832221838),(1325,8670987648018593210506),(1326,1058470170803527855),(1327,1058448729185837225),(1328,788210208870621318),(1329,96217066512527),(1330,96768768532615),(1331,623997044361407791257462661287),(1332,828762948562706598),(1333,1139540462124204220),(1334,1085496717980590253),(1335,9187577558973266985127),(1336,623997044361407791257462669479),(1337,134702725243019),(1338,130303873360038),(1339,14631256215),(1340,1053944579802652841),(1341,544997684567400495),(1342,1121528814205984944),(1343,35364179619045444489150503),(1345,977399328988913830),(1346,132505379938449),(1347,1139544860908757149),(1348,486447590205251631),(1349,1094503917571219657),(1351,75264155684704996470218931),(1352,517972787932479526),(1353,96768768655499),(1354,134704335896755),(1355,1085468127255675049),(1356,65289927187896921448718471),(1357,626464157735231702525732356240),(1358,128104850071694),(1359,9298280541963685331113),(1360,1747427995192492072),(1361,8634098642579275219111),(1362,1103511113872875695),(1363,918845935957803149),(1364,1121531011081502901),(1365,824258249557745814),(1366,9150670557278186627245),(1367,1080994218401956011),(1368,68727262117917),(1369,1049437680969285774),(1370,517972787999858726),(1371,8744810635517526139046),(1372,12483272752),(1373,119860794843274),(1374,75264635363083714307678375),(1375,75264635363083714307678358),(1376,12483698813),(1377,16644243536),(1378,9298240006267967209642),(1379,981870491076845706),(1380,1058442681200779430),(1382,70729023424472431063023751),(1385,6899915548466227757198),(1386,1139541010403442861),(1388,1135041812513841332),(1389,544999334170386488),(1390,1058449279075877039),(1391,1841985993033531402),(1392,6899906535768945041562),(1393,66499000599488434212601996),(1394,8670811983992216232071),(1396,68725584125999),(1397,4169342504813331906609),(1398,8634121186418619629703),(1399,101167351849095),(1400,136903225057464),(1401,9298262511619103187123),(1402,85218325913682),(1405,9298240006267967250602),(1406,968375087236792467),(1407,1040432681274720431),(1408,8523238036351483216022),(1409,842270998598467723),(1410,517946396499173398),(1411,9187564043225575653527),(1412,1040455773166362759),(1413,1121498024323219628),(1414,136901614297260),(1415,1094498968694833299),(1417,824254950418882710),(1418,1094498968694874259),(1419,9150409314410643521686),(1420,126456051392551),(1421,128108541304966),(1422,119857236893723),(1423,119857236893710),(1424,1139547611231748280),(1425,918831641232777354),(1426,50583642456123),(1427,837755298705260571),(1428,463901001410535438),(1431,109411206029450),(1432,797233352721899662),(1433,65289927079803932852248712),(1434,7583793199),(1435,4026982425),(1438,118207768879242),(1439,3154296849),(1440,136901614207129),(1442,1067480117562171565),(1443,792729753027199111),(1444,1085496717645291693),(1446,222659493994568),(1447,1121528812863414441),(1448,73449143430113391803678865),(1449,36272091640024608841080881),(1450,98967926202513),(1451,224308761436232),(1452,1121514516997619865),(1453,1040432681274515591),(1454,6863017558368784269427),(1455,74962256293718159898493070),(1457,1058470169058599051),(1458,1040455773099180175),(1459,4612104892776360001542),(1460,213858971246598),(1461,1121530463808970936),(1462,1237006),(1463,623997044324487282614945054891),(1464,1085466478122492072),(1465,842272097640358027),(1466,1062978719374221482),(1467,1085496717511073962),(1468,1035927981732978822),(1469,96768768655375),(1470,579425760714622238660811366566),(1471,213858702778378),(1472,16106586159),(1473,1085463728604979342),(1475,1139543212648112304),(1476,1515580),(1478,4169342507562110976049),(1479,981870490337894447),(1480,1121523864255791257),(1481,1116992772810154000),(1482,8966085996559346221191),(1483,1139547611231649980),(1484,9335137971074227364009),(1485,16107307100),(1486,8966158069546815512711),(1487,9335174031210683621558),(1489,1139543212648169648),(1491,8966176092743229816966),(1492,1062978718233125037),(1493,129206173704365),(1499,91816201084998),(1500,1085497264984948905),(1502,8929061902373466046503),(1504,1515697),(1505,1135043460169924701),(1507,11677401105),(1508,16644489303),(1510,98409981984790),(1512,12214984791),(1514,16643727447),(1515,68727262109756),(1516,12214804528),(1517,9335137985368885264541),(1518,139100906021032),(1519,828762948562706567),(1521,138553096110168),(1522,3288653839),(1523,1085481872895901865),(1524,130304678666394),(1525,4612104892778641981480),(1526,3099395317540994605066),(1530,9187451442788792991913),(1531,1121528813870096557),(1534,1121528812594897041),(1536,136905573728348),(1537,4026916881),(1538,1049431081818857606),(1539,76171514199766513923522732),(1540,1103484724587069579),(1541,1049439880529387670),(1543,66524144877590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081568,get4 s2081568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2612689bf049d 0x1c960c1872b164d 0x19623a1c19f072d 0xc423a6c47b08fe) (w 0x244436847518582 0x2cd41b582e704aa 0x1c1c2fd477386da 0xa3c57e4707860a)) (q (w 0x29c038818e851f 0x13841ec858a8eeb 0xf6c20143d987e6 0x1fb6118817c8f63) (w 0x2b823fcc0e10c4d 0x15c448b481182a2 0xc245a7859512d2 0x1942443c1970a52))) (q (q (w 0x2782217c42f0176 0x2cc02580150396 0x61c0c28241047e 0x15cc4e440158556) (w 0x2ae3ba80aa8167 0x20fa11fc5d31105 0xdb2120c89f0456 0x60a00ac36f002a)) (q (w 0x2c6070810b0162 0x36a155c3e50aa5 0x5ec22282b90232 0xcd4199805302fa) (w 0x195a3bac14d000e 0x10da444c3f707e6 0x10de2b68bab044e 0x18ca454c08f0fd5)))) (q (q (q (w 0xb5c17948b58116 0x6dc47548b787d2 0xb8245cc2e305c2 0x54c26e48ef8612) (w 0x23de4c6892c82a7 0x4824a4c52912f1 0xaf430b49519236 0x259e2ea85fb12c3)) (q (w 0x25b6113822d0159 0x6724b9c3dd0789 0x27a44da4979931e 0x260c2cd498d84d6) (w 0x22b62b288ac9307 0x13ba4c7c1310309 0x14a43cc8879128e 0x1a541358bc6928f))) (q (q (w 0x6742b98bfd14fa 0x220c2ea8947047e 0x1b5211fc16105ce 0x1c5638a86ed1652) (w 0x1baa4a3c7830c2d 0x2262360c6c10e4a 0x258a392c54f07b6 0x6742fd82e7119a)) (q (w 0x1a524d3cb4f0ce6 0x2ff436889bf862e 0x68c11e49c194da 0x15141e8856304b2) (w 0x1afa0d1c1ef1512 0x1b44135888d0cfe 0x139c2d282850346 0x160430089c10dfa))))) (q (q (q (q (w 0x9ac51141ef841e 0xa042f98872847b 0x9cc54285a51306 0x1bf427383170d2a) (w 0x1b442b986191382 0x7bc3748359047a 0x174c2e384ed0e02 0x67437d89a70b76)) (q (w 0x18620f7cb4f0ce6 0x15cc3ef8b490442 0x12c43a684de850b 0xbec31485730c32) (w 0x19cc0ce820f05ee 0x174c1bd83cb169e 0x7bc17385fd0a4e 0x29a22b1c23f134e))) (q (q (w 0x1ba40d186d10e86 0x139c2b1822706b2 0x19e41bd82850dfa 0xbdc2fe86290a4e) (w 0x178c0f782e705f6 0x83c37d85810c02 0x171c27687010ba6 0x2d3c339819d134e)) (q (w 0x2ef427a41a3847e 0x21ca0f7c70109ce 0x7bc1ac823d0abe 0xdec14286fd09ce) (w 0xc2c2fe850d0a4e 0x67437d81a30d56 0x174c2dd8b4f0ce6 0x269c2e3870109da)))) (q (q (q (w 0x11b437b41a3847e 0xb441be80df08aa 0x17ec28682e709e6 0x16a42dd840b0bee) (w 0x1b5c37d82890b4a 0xdba0f7c23f0346 0xb9c1f882858fea 0x1e0c29385ff09c2)) (q (w 0x23d427042f78962 0x67222ac4b10c16 0x157e30c8359128a 0x157c2ac860d11ed) (w 0x68c2ea81ef0dd2 0x14a422a455f8e02 0x183c2ea823d033a 0x17f43bd846c88ab))) (q (q (w 0x13d4548850d06fa 0x1bdc22a86d11632 0x102c0f786e90df6 0x1b5c11f85bb0b46) (w 0x11562af87010346 0x1e0c2b1c90b1411 0x168c22a84110df2 0x182c25887010b76)) (q (w 0x274c30a44118abe 0x1b441b58339055a 0x143417384f51632 0x1ba420885f70bf6) (w 0x68c37d870103de 0xd6415041ef847e 0x26445a080cf12c6 0x171c13e85b30b6a)))))) (q (q (q (q (q (w 0x7ba0d1c1a30f12 0x13ac0d1870109ce 0x68e11f86fb0a72 0x1843f382f712e5) (w 0x1bf43ef85650a9e 0x158c1bd41ef8346 0x293213ec4b107ba 0x8840ce85291176)) (q (w 0x174c13e86190672 0x1f7c2a781ef0baa 0x7be0d186fd0aca 0x1e2452882e71199) (w 0x1bf42b281ef09da 0x29a20d1c23f0346 0x8fe18481ef835a 0x9f643e839f0a05))) (q (q (w 0x13ca17bc25d0dfd 0x78429843dd86fe 0x11565ec87028823 0x157e37c8b250dd1) (w 0x14522b1c2890dad 0x29040ce451583f2 0xc601880ac8bab 0x2b616282b70b6d)) (q (w 0x17f215bc1f907f9 0x9321fec2e3129a 0x166227ec59109fa 0x1f040ce45918a42) (w 0xe36012838c8bff 0x17f2305c0690929 0x8f2307c5f70ea2 0x156c302462997ee)))) (q (q (q (w 0x8bc1158adc8ce7 0x93c308824c8cf3 0x19fe48d87888c23 0x188a1fdc3fb09c1) (w 0xb3c16982a9016a 0xdbc132826106d6 0x188e10182ac816b 0x1d0e2b583bd0f25)) (q (w 0x1d461aa88450c29 0x944283839f0719 0xe3629081b10b22 0x582283c6e30b2d) (w 0x16622c8cb6b1312 0x1f40c2477b950a 0x10b402486508f27 0xd4409d8891016e))) (q (q (w 0x4dc0c18185001e 0x2de27084df0732 0x11c00781ed0f89 0x4de0c18185064a) (w 0x1f1209dc1dd0981 0x74400682170562 0x4341b780b10216 0xd04304400d830e)) (q (w 0x42e2de86028163 0x4361fa83f90c85 0xdaa0e8c4e90875 0x61c0c18045001a) (w 0x94c045827e801b 0xbfc00641ed9526 0x85e17886f2801b 0xac60cb85730f55))))) (q (q (q (q (w 0x27123e2c289064d 0xcec31047f584de 0x21ce0c08b7f0646 0x60c1688b691541) (w 0x1caa3e1c7c310e6 0xd4095487381ca 0x2e8c0f0876c806b 0x93c0ea87408edb)) (q (w 0x32c481487d8406 0x4ac04b81288197 0x224602d8aba812f 0x209e4138b7500f5) (w 0x14cc1bb83ad015d 0x2be146829b0c62 0xa3454b8b710499 0x182e232860a91eb))) (q (q (w 0xdd4557885b0c31 0x18c42378443092a 0x78413785fd0bf2 0x2f7c1f184c10652) (w 0xb74146829b0e82 0x23ac08080f915de 0x5440bc485b85b2 0x294591835b099a)) (q (w 0xd6c2668ae282a3 0x2760a8818f013a 0x60c105860d0e95 0x54613d88fb1412) (w 0x7a40a8809d09b9 0x2bc41ba8aef032e 0x63a04ec3ad0bf2 0xcd430c80a502d2)))) (q (q (q (w 0x2ac260822b0452 0x67420f828d06b2 0xeb4318809d02a3 0x2bbc16e80df0536) (w 0x2bc442d801b0202 0x3e41bb80db05b2 0x276146829911d6 0x17f4579852d02a1)) (q (w 0x2bbc06f809d0bf6 0xb64578885b0036 0xa3447580f906ee 0x5463da8724813b) (w 0x16a422d837f085d 0x61c0c183cf010a 0x1bf423b84e709be 0x126434787010df6))) (q (q (w 0x3e400580df0502 0x137414d88eb0202 0x11620b4c8eb0202 0x61c0c180850c5a) (w 0x209c4fb441f90be 0xca41ad81e11806 0x174c4a385f90672 0x22b40ce837b0806)) (q (w 0x107c3828a3d10a2 0x1264347870108ee 0x2c06f828d0636 0x3e404e801b15de) (w 0xa6c08084ed05b2 0x40426e816911d6 0x5a642d86d111d6 0x71c3c1866b02ad))))))) (q (q (q (q (q (q (w 0xce45eb41c7924e 0x18b608084dc883f 0x16942dd8a1b0bf5 0x71c31688110e02) (w 0x1394277819d03fa 0x5a428585090a4a 0xa6414d8281013a 0xa416e82d9051a)) (q (w 0xf84553402991d6 0x5a61ed82aa813b 0xbdc0e3c3bb06d9 0x65c49d85608557) (w 0x1a7c502869887b7 0x61c041862d8d36 0xffc2cd469b84ea 0x454402803d0ae2))) (q (q (w 0x1b4201ec1e9075e 0x16ec01e826f0d36 0x6742948b4f0bf2 0xa3414d828107b6) (w 0xa400182dd01be 0x80447a403d85b2 0x13bc4fe803c822b 0x58201ec2dd0536)) (q (w 0x154c27683c1102e 0xf410387df0aca 0xf616c80290536 0xebe48b891b0209) (w 0xebc1edc3790c15 0xb7408a80030532 0xa6c01e86310a4e 0xffe014828d05b2)))) (q (q (q (w 0x18b22cdc0690209 0x4c419a822d0146 0x61c0c1807d0106 0x166c07e8041031e) (w 0x1b44294852701be 0x17ec2dd84ed118e 0x62650a81888107 0x9cc4ed83350262)) (q (w 0xa041ff878f0106 0x7ec00180df0532 0x1b443188529033a 0xa6c146803d0b22) (w 0xb7401482d9022a 0x1c3c502870a807b 0x1b2450286c48107 0x1c22041c0830272))) (q (q (w 0x60c04186c30272 0xa4c5218af28107 0x8042e1824a87ff 0x20a2cdc2dd0052) (w 0xb7431c45c38b76 0x2ba305c6d10052 0x28743ce824b03c2 0xb64146829b0c62)) (q (w 0xa4100803d05ba 0x16c02783ee8497 0xebc230860d0b36 0x9b42fe85f9080e) (w 0xc14c829b03c2 0xb641958561007a 0x1b44125860b0052 0x80416e80df13fe))))) (q (q (q (q (w 0x36a027c6d10052 0x14b4335817d00d2 0x13443ba424b8bfa 0x28d42e9824b075e) (w 0x158419a819700a6 0x92e00188ff029a 0xc1d7837507b5 0x41426d8082875f)) (q (w 0x15dc0ce894300d2 0xa3414c829b0502 0x8d4014800301be 0xb642fd85bb009e) (w 0x148c0aa808287b7 0xf6c557837b066a 0x174c2dd80df0502 0x92c1d785fd0bf6))) (q (q (w 0xf40278235051a 0xb6414d82990052 0x249c2b583d68107 0x174c2fe86190106) (w 0x8d414683af0bf6 0xb6414c8029009e 0xcd409888c08107 0xdec4118a0e8497)) (q (w 0x15840f0852d03ce 0x20c1258059065a 0xebc2fd85fd0ba6 0xb6401480df0532) (w 0x8ca041c04f046a 0xa4c60043af83f6 0xa4e04182d90962 0x17ec08c844501b5)))) (q (q (q (w 0xa641ff817d02f6 0x14c19a4119851a 0xa4149814d0232 0x17ea08cc2d90106) (w 0x41426d84650b86 0xa04292811900d2 0xa400180df0532 0xb64318804f046a)) (q (w 0x41614d8083051a 0x28bc08cc46b0a15 0x6740fd824a829b 0x416014828d020a) (w 0x2eac40d80ab0311 0x37c292819d00d2 0x1ff40e34189846a 0x2bc0f081e7014e))) (q (q (w 0x1442a9858f0312 0xcd4098805700be 0x18c4082820711fe 0xc146829b0106) (w 0xf402782d90052 0xa601e804f0efa 0x27e201ec3a90f61 0xeaa027c2070faa)) (q (w 0x70a033c00300ce 0x1a32041c2e30b22 0x19c1b586a3069e 0x2be1b7831704aa) (w 0x41618485290c61 0xc0828b890105 0xce414d828d0052 0x62602c8057066a)))))) (q (q (q (q (q (w 0x63419a8155015d 0x7ec057c273044e 0x18c19583ae831b 0x10144ec857500de) (w 0x21ac0c6818f00ce 0x2dcc0ce81fb0312 0x20c18582e70da2 0xa6c0148003020a)) (q (w 0x29c4df4063851a 0x16642cb881b0462 0x2bc18582e70006 0x6745b981fb00c6) (w 0xb9c18586d10312 0x41400180290106 0x287a031c29b051a 0x494237849509b6))) (q (q (w 0x102457987a50bf6 0x149c2cb80290322 0x9ac3188be91256 0x5c45b982d7144e) (w 0x18c1008a4b022a 0xa3414c829b020a 0x29c2031c0030052 0x5c41f488b70372)) (q (w 0xa4146829b0402 0xa3458582e28107 0x2c0453340af8052 0xa414d80af05ae) (w 0x48c15586d0815f 0x18e0318083015e 0x322041c2030aa1 0x128c34340af89b6)))) (q (q (q (w 0x1ab2064c81d0b66 0x41627186610ea6 0x177208ac2911555 0x1aa20b8c3f10b2e) (w 0xbcc56341899092 0x123c188418d8f02 0x2ff42e488b316d6 0x17fa0e3c1970336)) (q (w 0x27ec4ac424b83ae 0xa360dc8a2f0006 0x22fa149c7ff0e09 0xc8a14cc19d035a) (w 0x222a18bc1831196 0xa4171432389fe 0x2054110824a8657 0xa6c17082e512b6))) (q (q (w 0xd3e0cd8a388497 0x23ca1d4c4750e65 0xcac16f43af8376 0xf5e29485988657) (w 0xf6e0d983090655 0x16ca1ffcaff00d1 0x2bc06444458b8e 0x118618187ce8193)) (q (w 0x19a041c6790105 0x33c4304067832e 0xee1bb803a819f 0x93a1c6c26f0719) (w 0xc14492448f8406 0xee200803a892b 0x29f441f81c70f75 0x14b61ba852e89a3))))) (q (q (q (q (w 0x4ba0aac1551605 0x2f7430b45618322 0x164612a8b7a8aeb 0x19a191c3a30645) (w 0x2a1404743a380ae 0x170e58f86e88b37 0x1f6443e45ff89b6 0x18b64db819c8c17)) (q (w 0x93c28f822b15f6 0x6c410287d90f2e 0x2c24397850b0012 0x108c233841d0b6a) (w 0x18c6057883509d2 0x2b12305c60b14b5 0x1cbc10287970a3e 0x23a421184670012))) (q (q (w 0x2c240cd85d10b9e 0x14844dc451f89d2 0x152451b45d1833a 0x2aec2a946798b2a) (w 0x7e43b1826b0b2e 0x280c1bd46878ad2 0x2adc54985710eae 0x16541f383870716)) (q (w 0x1484137879b0362 0x1a6e0278a5a8d1b 0x93a2bfc57f1131 0x1a8e3ec869f95f6) (w 0x1c942cb84c70b25 0x1c12361ca0b0ace 0x23b426d86f910c6 0x156420e85b30b76)))) (q (q (q (w 0x1b161bc84db1132 0x1b6a364c02508d9 0xcd2387c6af01ca 0x1b9a397c43b0faa) (w 0x1d2e39186b90fa6 0x1abc38887d30db5 0x3941684775896e 0xac569812a8f07)) (q (w 0x3ec236801f004a 0x18e45bc8a18803f 0x303c373478f8402 0x303c36d47238e46) (w 0xce43918bd70e22 0x24236878f01be 0xa04034801f071e 0x1d2a391c4db019e))) (q (q (w 0x1c8c3a5c6690eea 0x112c2dd897713be 0x23b426d841d0b66 0x26b41bb88ab019e) (w 0x1dd617f85ec8e47 0x1dd23cbc6af0d5a 0x1e5c25b86b90d06 0x187a3bac6691786)) (q (w 0xe3c012802b0006 0x1dd403480fd08da 0x26b41bb87230536 0x16cc2dd88ab12ee) (w 0x23b426d86c5083a 0x2a4c5b885368e47 0x3f40dc800900da 0x1a45848977162a)))))))) (q (q (q (q (q (q (q (w 0x79418947758e46 0x187c04780970f2f 0x2dc366479b8a0a 0x1af2366c7130dea) (w 0x1af636685e50f3e 0x1ed652287b1868e 0x4ac094803f0316 0x31c3cd81b1145a)) (q (w 0x2c243ba89df000e 0xa044d6837700d2 0x16cc22589771156 0x23b426d86c5083a) (w 0x1440bf46c58e46 0x1afa028c15d02b2 0x5e23bac7051562 0xbfc379437386e6))) (q (q (w 0x25dc33446a98d52 0x262c375479b8d8a 0x2f0c38284b70d5e 0x23b426d86c50f36) (w 0x177444d46c592ee 0x9240ce8633136a 0xce431c8a190362 0x1d5c100829b17ae)) (q (w 0x16ec58486f90e0a 0x1c8c26d841d0b66 0x92647688ab0d8a 0xe2c285802708d9) (w 0x924034874a8e47 0x16cc2dd86c50536 0x107447688ab12ee 0x2914334424989b6)))) (q (q (q (w 0x27ac0d88b73083b 0x224c3ab84670a16 0x1b1614d824909b6 0x6c44dc81e106cd) (w 0x1484261850486cf 0x1d2e4cf8571033a 0x6741bd860b13d9 0x92426d8a3d0842)) (q (w 0x25f4236479b8536 0x19ec1bd85af070e 0xbd42f64387815e 0x1aac38184810dae) (w 0x119c2d985bb05eb 0x40c1c383750e76 0xdea240c29f0536 0x1e6c24088e30e96))) (q (q (w 0x12063628249015e 0x19ee2d985f108d9 0x19ec22f85af0bf5 0x40c32685030622) (w 0x612362c29f0536 0xe8e09883a3142a 0x29437e83f10525 0x32c1d1825504f6)) (q (w 0x1b4437f81fb066a 0xfa4368877d031e 0x1114307851d09fe 0x1bc362846308ce) (w 0x1d5c1bd8b730842 0x1934472819d0082 0xa6c12484db0902 0x32e01f8a4680df))))) (q (q (q (q (w 0x11ac5b9854b116a 0x239403485030eae 0xa4e326819d091a 0x22d42a5803f0ac1) (w 0x240ce806916e6 0xa7c2d982930be6 0x1bc326848d11ca 0x22d43d280ca8527)) (q (w 0xa4c234875716e6 0x1934472848d033a 0x32e03780690492 0xd6430c822b1445) (w 0x644516851b1126 0x2dcc1f488b50f4a 0x6740348249015e 0xd9c065806f0eae))) (q (q (w 0x5f2037c06f00d2 0x2f32065c07106ae 0x1b5c285819f01ca 0x1a41c586ab0536) (w 0x1c12037c06f1612 0x1862149c6f91426 0xa4a1b3c35915aa 0x102c51583a38262)) (q (w 0x2bc1b385b909b6 0x140c28581db033a 0x1be03785b908ce 0x108620586cb0525) (w 0x136c03785b90f2a 0xb8403483188903 0x12cc17545618f02 0x1c0c2af85eb096a)))) (q (q (q (w 0x14341c886f90dae 0x1b16324836a85d7 0x2a1418981910a36 0x37430c83390166) (w 0xdec39d833f0aee 0x76c0ce820f05d6 0x102c233850b0a06 0x142c0ed856109b6)) (q (w 0x18ac23484670a06 0x16d421185bb0902 0x1bc12480af0b72 0xc4e5c7869285d7) (w 0x5fc02b80a70325 0x29142f2448182fa 0x1c1424083470776 0x2bc11582310b1e))) (q (q (w 0x1ed21a3c4db00d2 0x2b04382448189b6 0x5f402e82330ac3 0x120403580af068e) (w 0x1c0c4cc86aa8467 0x17ec1198339068f 0x92406d881b08be 0x6740de82d70012)) (q (w 0x6e40348a95036a 0x140c21182a10a16 0x1bc175828108ce 0x142c0da819d0fee) (w 0x108c2338a950542 0x8ce175806f015e 0x15b429b82dd070d 0xa860cb85730aee)))))) (q (q (q (q (q (w 0x1cc41a3c069068d 0x186419c8221044e 0xa8605785c70542 0x142c2f9846b05c5) (w 0x13fc2fe458f8a0a 0x19ec28144ff88c6 0xb7416b84ff0bcb 0xb8a2c7c5b30b1e)) (q (w 0x67406c81b50232 0x9242c785e10542 0x46611985b305d6 0x6740f3812b05e9) (w 0xa8628285c70b76 0x2a1412683130da1 0x18640598221044e 0x65c3d485770a6e))) (q (q (w 0x23cc1bd85c70542 0x141428584630f2e 0x33412480af09b6 0x4644ef80c70182) (w 0x16cc2e382eb00de 0x166c3f542a18466 0x2ce0ce81bf0166 0x186405985210985)) (q (w 0x2ce471837b0ae2 0xbd60d8806905e9 0x1fac04780970d89 0x18642318339145a) (w 0xe1c1ba85770e76 0xbd40ce81bf147e 0x2bc2e382a10166 0x142d985bb0492)))) (q (q (q (w 0x277c06380c1000e 0xbac03782330232 0xa8619086e88167 0xbd6374879f06d5) (w 0xdcc0be818b1151 0x2bc18882f500ee 0x7420dfc2e7037e 0x6fc27f432183f2)) (q (w 0xe1e3cf86e8837f 0x2640f581770542 0x1d413483ef049a 0x2bc53a861f011e) (w 0x1aaa03ac4db0792 0x2c7435d82f505de 0x5f204cc4db0dd2 0x26403b81778efa))) (q (q (w 0x2bc03a80690da2 0x1040558a1080eb 0x87c03486d10122 0x744190803d03d6) (w 0x141428e80750cea 0x6741bd85e5037e 0x2cc449864d11ca 0x1c06680c1018e)) (q (w 0x8cc08c89df000a 0x136c03782eb0502 0x2c7c20c403d8492 0x36c0be87fd142a) (w 0x13c3ea87d900ca 0x2254118843b000e 0xec444c822f0456 0x65c299837515e2))))) (q (q (q (q (w 0x1ea032c6d100d2 0x26ec3dc809d034a 0x79c0f5818f1422 0x544368806903c2) (w 0x17cc032819d158a 0x2bc124803d01d2 0x20ac44c406f89b6 0x2854053807580e6)) (q (w 0x784037883d00fa 0x1940a8819d03ce 0x2bc26d80690da2 0x3a42f9803d0492) (w 0x1bc443986b480cb 0x1842037c6e10e1a 0x2760ce809983f2 0x372055c4c715f5))) (q (q (w 0x1bc2059c54b161e 0x1be208cc70d0ea6 0x6962ee81138226 0x4ac09680b30316) (w 0x3a4124883d167a 0x2a74549807d09b6 0x2ac04e81db03ce 0xf42f885f300ca)) (q (w 0x1774271406581d2 0xfb41f0854e8157 0x1f405380aa837f 0x74413680aa83a3) (w 0x7e40ce8151037e 0x17f423789171416 0x4ec57d41d189b6 0x4ec52c809c8277)))) (q (q (q (w 0x7e40ef819c8467 0x12243ae8a0b04a2 0x17f43b881d1122e 0x2aa0e8c07d0466) (w 0x4ec2fe823388de 0xa8657d84c104da 0x16e2175c7711079 0x1382190c423019e)) (q (w 0xc3c41e43b1948a 0x744150809d05d6 0x229441e41d1807a 0x6fc0a881e30276) (w 0x4ee26d81970afe 0xcb406d817d17c5 0x16e4436829f0652 0x4ec2fe846f08be))) (q (q (w 0x65c562857f037e 0x1a412480af09b6 0x157a09dc1d10da2 0x277c0be840b148a) (w 0x136c00281a101b6 0x78e0348249015e 0x2405382330641 0xdd40f180910082)) (q (w 0x88c11287251132 0x7f410f822103fe 0x136c0ce8069007a 0x282c48b860e8083) (w 0x744034813b0082 0x5f420e404180ca 0xcb406d857f037e 0x10ec44e806903fa))))))) (q (q (q (q (q (q (w 0xefc211804f0d36 0x10431585e11126 0x10612480af09b6 0x21c40fe83db0339) (w 0xa6c429843b0012 0x63c3aa404f809e 0x6fc3ea87d902fa 0x5442bf820906c6)) (q (w 0x1a406d86d1015e 0xf40208b15009e 0x1960f584db0492 0x63c1ba884b1421) (w 0x5740be87251132 0x8840ff8223044a 0x7ac0328197043e 0x1a406d86d1015e))) (q (q (w 0xf40208b15009e 0x144a032c4db0492 0x8bc0be818f0756 0xc3ea87d900aa) (w 0x155c2a88afb032e 0x13c0328ac50876 0x136c03486d101b6 0x2c5401e8249015e)) (q (w 0x7e434f404f8082 0x37c03e8819033a 0x1a6c02086c10b86 0x572032c4db009e) (w 0xadc1b1413b8faa 0x64c03a817c82a3 0x2bc06d806506e6 0x54458a813b0492)))) (q (q (q (w 0x10402784db0d36 0x7e4351843a80cb 0x3f4589819d00eb 0x136c020804f00ca) (w 0x13e03e85c28083 0x214c00483db0bc1 0x285441e4065962a 0xe240dfc03b0277)) (q (w 0x1b44034837b122e 0x92421d820900ca 0x1b0c44c8569033a 0x16e2032c4db0082) (w 0x1c620e8c423053e 0x8240e8800900ca 0x1b0c44c85690876 0x196020806909b6))) (q (q (w 0xec1b183a50625 0x2bc4ef845f08ce 0x1b4444c8569033a 0x36c02086c306f6) (w 0x81c0348249000e 0xc4a0f1c4db00ca 0x7fe22f84670076 0x245c4a0420989b6)) (q (w 0x5f410488930543 0x81c02981e306c6 0x36c3ea86d1015e 0xdec2958069000e) (w 0x15a40ce824900ca 0x10426d86c31132 0xa840ff889280a7 0x2bc42b836302fa))))) (q (q (q (q (w 0x1c06d87d50da2 0x9241bd852b00d2 0x1b0c44c8569033a 0x155c02a804109b6) (w 0x6fa029c06500a6 0x1a4368845f08ce 0x15a40ce824906f6 0x10426d86c31132)) (q (w 0x7743af405580a6 0x224c48b85fd08da 0x14ac029810300aa 0x194001800706f6) (w 0x67401e824900d2 0x10436188990ad2 0x5d41d8405389b6 0x1e40c980050342))) (q (q (w 0x2a141028251011e 0x54451b81d707e2 0x1ebc4a885fd07ae 0xefc1bd85e10a56) (w 0x14c305826f0492 0x1b0c44c8569033a 0x1c6202ac4db0082 0x6b44438a69060e)) (q (w 0x674029826f00aa 0x136c36188990ad2 0x75454140418082 0x2a7c029c309169e) (w 0x1960ea887680ab 0x1943de81e51815 0x65c02a889308d2 0x241453b82e280ab)))) (q (q (q (w 0x2ba4382407989b6 0xa6436886e90df2 0x5460cb83090eb6 0x5d637486670e09) (w 0x11a440041bf8da2 0x6cc0d681bf1052 0x9240208055007a 0x78e420882880ab)) (q (w 0x11a42dc82d900f1 0xb8a0ffc05500f3 0x1540ff806502a2 0x94202ac04109b6) (w 0x5d43688a93165e 0x16cc44985f508da 0xb8c0f18b150492 0x2344e885fe82a3))) (q (q (w 0x944004815d00fa 0x6fc05784db1526 0x203c185837501b6 0xb8c58a803d0492) (w 0x78c0a88a9508be 0xecc39f41ff85ca 0x64150c4070413 0x24046820d0446)) (q (w 0x9441268ab70792 0xc6429880691526 0x54422f846703fe 0xf412480af09b6) (w 0x78c02a8b150082 0x2adc034415185c6 0x170a0ffc3190f56 0x88411182d982fa)))))) (q (q (q (q (q (w 0x944126815d00fa 0xdcc2ff42eb9526 0xc4e0578193142a 0x17fc1b988cd00a1) (w 0x1b445fe8193142a 0x7fc18580db05d6 0x2bc26d8151033a 0x2c54020803d0492)) (q (w 0xb8c17381e300aa 0x7fe0bf85fe82a3 0x9cc3688193142a 0x2bc1358229044e) (w 0xbae135806901b6 0x9a403e819303fd 0x2bc06d81bf04a6 0xbac10f82270452))) (q (q (w 0x7fe02b815c837f 0x170c0bd811702f9 0x1a4129807d03fe 0x8a4113821f037e) (w 0x2bc1718151033a 0x15458a84db0492 0x5744e5415183c6 0x1c403580770326)) (q (w 0x6fe26d874480d7 0x94a03cc07902a1 0x16e20a8c61f03ee 0x1dd20f1c2dd08d2) (w 0x136c52285b50b76 0x2a542fd848085bb 0xc6616b828108be 0x1ba412a879f06d9)))) (q (q (q (w 0x7dc0044389849e 0x5d21c4c1b70712 0x1b4450a83d797fa 0xc64449819d0712) (w 0x9242ff807d05ba 0xb7603c8055162a 0xc6638587530ddd 0xe2626d84210b65)) (q (w 0x1dc42d78b1b08d9 0x17841858b59091a 0x92403481b70712 0xe2603c81e3007a) (w 0x5fc1b981ff0fd5 0x5f40fb815c87b7 0x1ac13487eb049e 0x6dc1ed819314c2))) (q (q (w 0xf5c189415d80d6 0x57436881c30342 0xf405784db033a 0x36c16e807900aa) (w 0x7de58a82490712 0x89c11787ab02e9 0x1b440e181a102fa 0x7dc0ce806b02ba)) (q (w 0x2bc16e838901b6 0x2c5426d803d0492 0xe8a02ac07900aa 0x154414824b0816) (w 0x15626d807903c6 0x11b42d789130bf5 0x117c1d9406b922e 0xdec03588930822))))) (q (q (q (q (w 0x8ac198840707de 0x18cc11e82550452 0x1fac0578a2303ea 0x8ac13482a080f3) (w 0x10844ef415d8452 0xf240138079000a 0x8c01584db0006 0x65c0e081c5003a)) (q (w 0x92401e804100aa 0x13dc1ca867080f3 0x1384271843304ae 0x4620e0c5e30a1a) (w 0x1c1428683190b0e 0x1e4034815100fa 0x1aca08cc4db0082 0x46403786b90b0e))) (q (q (w 0x143402a804109b6 0x1bac166876a8233 0x1c140c384b70db6 0x7de0a886d083c7) (w 0x70212bc07d142a 0x138412b83cb03c6 0x4642938bfd06f6 0x136c020803d089e)) (q (w 0x1541df85e100f2 0x1c3c0c341198492 0x138438284b70383 0xa865fe825703c7) (w 0x1c4c37a88730dcd 0x1bc27083710b0e 0x136c08c81090542 0xefc2f080790082)))) (q (q (q (w 0x466286824900aa 0x119c047800713bd 0x62c20383b309aa 0x3340ff411f823e) (w 0xb7602d83c88543 0xc841f78a63080d 0x1de057837500ee 0xecc419808d080d)) (q (w 0x34c4ef846702ba 0xdec08f83730236 0x123401e80af00ee 0x54416e82a114ea) (w 0x136c020807900d2 0x1541df85e10be6 0x1de17382f50492 0x170c03e817503ed))) (q (q (w 0x2ff412b85c2823f 0x1e402084db023e 0x92402a83bf0bc2 0x14003808e823f) (w 0x64c1b980db02bb 0x5f406085b883ef 0x93453082210846 0x2bc1348071011a)) (q (w 0x46212bc4db0542 0x9ac03b87710bba 0x7dc02a83bf0bc2 0x54426d82a104ae) (w 0x92408f804100f2 0x1edc2ee4077815e 0x45c3b8811907e2 0x884111817b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x95c0fb8077049a 0x2bc26d81510542 0xefc2f080790082 0x1de08f824900aa) (w 0x36e06d80c1161d 0x8bc30781710231 0x277c028845f044e 0x136c0c98373019a)) (q (w 0xefc2f08197015e 0x1a406d811f00aa 0xa4a028c24900ee 0x4c406689df0816) (w 0x1c40bb805509b6 0x1b4406d805117fa 0x178408f807700d2 0x15412480af077e))) (q (q (w 0x64c065818e80a3 0x92406d8051015e 0x1774018837a80ef 0x13841f8859707de) (w 0x88c0fd80090792 0xc65228335043e 0x1774054807d1079 0x8b427083f10b2e)) (q (w 0x444522803113b6 0x2bc5158be900ee 0x74402a84db0082 0xc612480db00a2) (w 0x1b8403bc0e50305 0x1dc35540a98d6a 0xc409880778dae 0x1ac208403180aa)))) (q (q (q (w 0x101c1f784870412 0x8400c80250662 0x89c134826b011e 0x184412982550452) (w 0x29d41f481f50792 0x1e4028803100d2 0xf412480af032e 0xc602a84db0082)) (q (w 0x1460b781650bdd 0x692035c89b0df1 0x50c5f6407989b6 0x1c0c0c2818708f2) (w 0x219c1288a9f00fa 0x9bc03583f907ea 0x1b5c0ce87050d2a 0x10403c806b8df2))) (q (q (w 0x1a4018805509b6 0x2a4c046800880f3 0x1a4065c26d04a2 0x7440188079033a) (w 0xb4c153828a80f3 0x1aac072818305aa 0x16744058085010e 0x1b5c066c6fb034e)) (q (w 0x74418d80cb0da2 0x1540188079033a 0x1ac0d240cb807a 0x32c36b80cd0da2) (w 0x15426d8041007a 0x1ae03c831b0062 0x265203cc32f0e09 0x1c741f983f7086a))))) (q (q (q (q (w 0x138426f87050d9e 0x7543de86ff00f2 0x1ac0ce81c903b6 0x1ae018804109b6) (w 0xd0c39b85110e11 0x156c33986eb068a 0xdc425b84bb097e 0x1bfc0e487050d9e)) (q (w 0x1c52065c4db033a 0x9bc13a86d1142a 0x32c0ce8a9f04aa 0x1ac1df85bb0bc2) (w 0x92402080550062 0x1dec0ae4031807a 0x106137824f0d12 0x7ac126819f0eb1))) (q (q (w 0x3c3e14055864e 0x1cac3a98137067a 0xa1c2dc840b0906 0x9bc02a82810506) (w 0x1c0c3e986ab00d2 0x72436b86cb0dd2 0x67426d86f90dfa 0x15601883bf0b8e)) (q (w 0x154158857311bd 0xf405783bf0b8e 0x22143d540558062 0x2bc0cb857305d6) (w 0x2c54018803d0492 0x2a1450a810480d7 0x165c1f886d100d2 0x28541f881048197)))) (q (q (q (w 0x119c295803b0b32 0x16cc1bd819d08be 0x15c436880690c1a 0x92403582990196) (w 0x2a145f340cd8062 0xe942ff410586f6 0x41403480af142a 0x32c2b880cd033a)) (q (w 0xa6403486d101b6 0x15403580310492 0x17fc4618a9a8197 0x1b440c98a1501b6) (w 0x194137827501fa 0x1ac0188249015e 0x1ac065819d04aa 0x207c0ce40cb80aa))) (q (q (w 0x1ac06585c712ca 0xc412480af00aa 0x67403280cc80ab 0x117c234806b0882) (w 0x16ec2d983bf0c2e 0xc412480af00aa 0x1c7c4cc86b480ab 0x22ec14c406b966a)) (q (w 0x1ae0cb806b0da2 0x32e03480fd1625 0x285417181d9014d 0xdbc41d82e700fa) (w 0xa6436882f700ca 0xfb453b819700ca 0xce430c857b07ca 0x136c01880af00d6)))))) (q (q (q (q (q (w 0x1ae065819700aa 0x1114066c45f07bd 0x2212035c03100d6 0x93a088cb97106e) (w 0x89c1108347009e 0x46626d833906be 0x17fc0c780a31429 0xd2c06d81a102fa)) (q (w 0x93c03486d10386 0x8c444a803d0492 0x67408c86190456 0xc403580af0222) (w 0x1d4c37c40a389b6 0x1f447886e8823f 0x28c0348b16826f 0x8ac44a8137049e))) (q (q (w 0x4440ce81190c32 0x29dc018806b015e 0x1c9c2f5406b89b6 0x21cc35b40a38bda) (w 0x1bc05186e50e22 0x85c36a406f8a32 0x1b84178871e8233 0x1bec56d8702826f)) (q (w 0x16ec0b8c31d0dfe 0xefc2e3803d02ef 0x15602a803100d6 0x1ae01e8177077d) (w 0x1bfa0bbc6c311a5 0x37c40c86d114f6 0x64e3a9872b00fa 0x1bc435486610fb9)))) (q (q (q (w 0x21220c9c6f90326 0x64c37d41a185fe 0x15b40ce80cb0e06 0x136c0bb88990ab2) (w 0x16bc36488188327 0x32c5278101092e 0x8841e0819d0012 0x1864309854f070a)) (q (w 0x64c1ba8a0b0ad6 0x924057806b162a 0xc402a8177007a 0x334088406b89b6) (w 0x15403584451102 0x208202ac031015e 0x171c222811108be 0x642035c031015e))) (q (q (w 0x28dc0958129006e 0xca406e86c500d2 0x214c30b833906b6 0xc412480af0b6a) (w 0x11a4035805503a2 0x15c59888c8819b 0x64202bc33702ae 0xcc0168127011a)) (q (w 0x15c1008009035e 0x74412484db0166 0x16bc233846900aa 0xb202bc069019a) (w 0x6bc01981310f26 0x15c1ad87a10666 0x1a423384690062 0x15e06685af00aa))))) (q (q (q (q (w 0x18d4088c6491199 0x1ac02a81d109b6 0x2a405187028327 0xec1d240a38c92) (w 0xee0cb857106f6 0xccc09886190146 0x15c06d819306b6 0xc401e8249015e)) (q (w 0x16ec233806b00aa 0x204a02bc0cd0b5e 0x3342d780570e72 0x101202bc05508d2) (w 0x16642b88a85073e 0x1a418a40a38b2a 0x28dc03440a995a6 0x33630c8329062a))) (q (q (w 0xdd42bd82070e5d 0x2a20c9c003071e 0x28c0c98757004a 0x1ac26d803d0492) (w 0x183402a88290b72 0xc52054c5b30062 0x1ac02a882901f6 0x74400480a908da)) (q (w 0x1a408141a780aa 0x11b40d380030c72 0x794066860d0152 0xc405781dd03ae) (w 0x16e40cb806b03a2 0x15402b88290b66 0x77c0c880bc8153 0x18e4549835b04da)))) (q (q (q (w 0x1d5c02a41a780d2 0x22c0c841c38b72 0x7641ad824f017a 0x8040d3878f03aa) (w 0x92403480fb0386 0x15c4148031007a 0x15ea05ec0a900aa 0xcd4563803b0a5a)) (q (w 0x2e0201dc1970416 0x233430c803b02ee 0x9440f486490da2 0x1ac26d8031015e) (w 0x36c23580a9007a 0x8401380030492 0x20a405e81030036 0x6e02a81d100ae))) (q (q (w 0x1ac01dc6490dc5 0x6c02a8829017a 0x1b8c5a3401b80ae 0x65c0c98757004a) (w 0x28a05ec6490c32 0x15c4137837b0a56 0x44430c80bd0147 0x16e426d8031015e)) (q (w 0xf403580551052 0x92402b801b08da 0x1ac43f986a6817b 0x1e0c3e386e481b7) (w 0x1b4406dc64901b6 0x16e414080bd01f7 0x15441485b30b76 0x2f602b803d00d6))))))) (q (q (q (q (q (q (w 0x162c37087db0e3d 0x94412a826d0bba 0x64c3ab802b004a 0x2bc30c85590146) (w 0x1a401e8829032e 0x16e400d846d017a 0xc402a806b00ae 0xe3a015c24909b6)) (q (w 0xd6c05983a1003e 0x11b405e80690056 0x15c2d980a90036 0x154018803d0492) (w 0x76404589808037 0x260200fc24d049e 0x70a015c1df04da 0xac126801f035e))) (q (q (w 0x9241ad80b308ca 0x16cc30680cd0652 0x6c22f85b91052 0x2bc018805500d6) (w 0x1ac19c86c500d2 0x6c22f80551052 0x55c22e878e803f 0x15e22f81c28057)) (q (w 0xb9c051c5ed0e05 0xb40468191024a 0x11bc02b8033035e 0x1ac2dd846308ca) (w 0x80412485b30166 0x117c414802b066a 0x136c01e81d10036 0xcd2015c055003e)))) (q (q (q (w 0x2a603e8247131e 0x7a4196811d02f9 0xfb429780a91432 0x6bc01684870ae2) (w 0xac47e80570066 0x1194035803d0916 0x6c22f85b908c6 0x2bc018801f0c32)) (q (w 0x9bc3d7402b80aa 0xac24b83750af6 0x15412484db0c16 0x186400d819700d6) (w 0x7e0578031003e 0x16ec00f806901f5 0x16e42d988290502 0x15401e801b08be))) (q (q (w 0x16ec06d401b80d6 0x6741ac86d10c2e 0x67200fc2810536 0x7e034801f06ce) (w 0xa6c30c822b0c21 0x6741b3835903ea 0x154035801b003e 0x6e057803d0062)) (q (w 0x8f40ce82690349 0x15d40ce84db1446 0x7e057801b0b5a 0x7c015c06900ed) (w 0x7e14d83350262 0xb637387830d71 0xc6271889b0d59 0x165c1f88649005a))))) (q (q (q (q (w 0x13ac034817314fa 0x7f40fa82250982 0x674272801f03d6 0x16b42ba829b0502) (w 0x19a200fc0af0036 0x136c52283111802 0x2445a8b9a805b 0x1a43f5824d0046)) (q (w 0xca414d829f005a 0x15d426d8a4513b6 0x7c1ab80af0b5a 0x1b12011c01b033a) (w 0x165c2ca84fd00d2 0xa6c275802314fa 0x8bc4ed83290672 0xd5c05785ad0aea))) (q (q (w 0x8e00d819d003e 0x122439e85970a65 0x19a42fd85f9090a 0x1ecc04e80690622) (w 0x8bc522802309d2 0x15d400f835713b6 0x2bc26d85ad0536 0x1b4200fc01b033a)) (q (w 0x17d4170809d084e 0x16dc1c785e108da 0x108c2cb837506f2 0x2455d83c5158e) (w 0x8bc3d9845d00be 0xcc419c8357044e 0xd9c26d81fd09d2 0x67400f8a2b015e)))) (q (q (q (w 0xeac50840238036 0x2440f582230982 0x109c19c878d0662 0x117403486d1031e) (w 0x67400f8a2b09b6 0xcc43c987ea805b 0x28ac098802d03ea 0x183a016c19d003e)) (q (w 0x102403484c11086 0x9040e386290662 0x11b201ecbf70a3a 0x17ec2d580559182) (w 0x245c3c383ee80af 0x1a4188805708de 0xe2c0fa82250446 0xd5c3bc83c90662))) (q (q (w 0x4c401e802d0246 0x67400f84db1456 0x6c01184eb015e 0xf622185e0805b) (w 0x108c28085b708da 0x89c0ab8ac7049a 0x7d4179833106ae 0x2bc1b3801b09b6)) (q (w 0x4c4016802b1456 0x13ac0ce801f1456 0x1bfa015c01b0046 0x26643698703117a) (w 0x1bf438286ab0776 0x1de4522818d00d2 0x136c515802b173a 0x2bc0ce801f06ce)))))) (q (q (q (q (q (w 0x7e00d802309d6 0x1b52011c4e90139 0x2212015c75302da 0x1faa016cb97045e) (w 0x11b2027c35f009e 0x121c1278501143a 0x15dc44a8a750b56 0x1a402786190c2e)) (q (w 0x674275801f09b6 0x2bc4de80af0036 0x2ae4382404f833a 0x17e48a871080af) (w 0x27941a0870d14fa 0x1ae36d86eb0d2e 0x1aa03bc4290dd1 0x1c12035c7051136))) (q (q (w 0x136c048c6f900ee 0x2a6178876a813b 0x136c00f804f0121 0x89c30c8056809f) (w 0x13c01182550456 0x6c0ce80af00d2 0xd0459b4023803e 0x1c1436b86e90d56)) (q (w 0x1ba443986aa809f 0x8c059c6f90dae 0x6fa011c4db003e 0x1fdc2d682e101be) (w 0x244057802d1012 0x47416c409189b6 0x88c110838b08da 0x1584549824d0012)))) (q (q (q (w 0xa7403e81ff0c26 0x279c0a885ad0b62 0x13a45a281b90f02 0x3f403480af09b6) (w 0x93c03e811e817b 0x1a405e84eb03f2 0x6c0ce80230122 0x7c2b0801f09b6)) (q (w 0x253a066c01f0dd2 0x45c4b640db84d2 0x2404780d10236 0x89c3f587611122) (w 0x56430c82e1149e 0x24fc2b685ad0b56 0x13ac06687f71242 0x24403480fd017a))) (q (q (w 0x136c0ce801f0046 0xb9200fc01b015e 0x6b43e688250942 0x9b452b4023803e) (w 0x2f63fd838e8123 0x2f423687ef092d 0x263c06840bd862a 0x1f404880bd01a6)) (q (w 0x17345b6826d04a2 0x221430983610b5a 0x80c2a4807d0c32 0x65c057824d04a2) (w 0x24211802309d2 0x9b44a7801b0122 0x3dc4d040bd803e 0x1be324806e819b))))) (q (q (q (q (w 0x185a068c0cd0b85 0x1f9403740fb919a 0x1524127406f8c92 0x3441b0807d0c32) (w 0x2bc26d806f019a 0x7640488009032e 0x76c0eb8b21149a 0x8c00d84e9017a)) (q (w 0x1be00f826d129e 0x80c03e898f12f5 0x244004806f091e 0x1be00f826d129e) (w 0x2f61b28add0b85 0x346101877912f5 0x1baa07ec7530381 0xae26d80fd0056))) (q (q (w 0x2fc5998073090d 0xd8c01580370316 0x2bc26d80bd01a2 0x2440048023032e) (w 0x1bc00f826d129e 0x136c06680b28057 0x2f600f81d903ae 0xdd41c7891f08d9)) (q (w 0x100a05fc4db148a 0x121c053846d073e 0x63c07b80bf00f6 0x9440ec80bd14aa) (w 0x65c015807d091e 0x24211802309d2 0x9b44a7801b0122 0x1a22015c06f003e)))) (q (q (q (w 0x1ee2cb85990a92 0x226c237872d00a9 0x1724324405589c6 0x11b4226876b01ee) (w 0x15423787130dd6 0x35421180af09c6 0x4141bb838f09b6 0x15600f809104da)) (q (w 0xec2053c485099d 0x11b4062899300aa 0x2421184db019e 0x2441bb838f00de) (w 0x86c082807b07e2 0x8c00d84e90056 0x193c00f826d129e 0x13a4015807b07e2))) (q (q (w 0x9b44a7801b0046 0x207c4914023803e 0x2bc2e38885014e 0x2e4c1b5402b803e) (w 0xdaa02ac36d04ce 0xce4037c055026e 0xdba05fc617017b 0x1bc408c80c584ce)) (q (w 0x1fc3e186d6819f 0x1fe3a28753001e 0x1c3438882670fb5 0x33c19e807f0db6) (w 0x1a745c98ada80ff 0x1bc03f86a10d32 0x13a42a4860d0662 0x1862037c5ad0b76)))))))) (q (q (q (q (q (w 0xac05f806f017a 0x7c0e480af09b6 0x136c08980230036 0x1e440ee890480df) (w 0xac561407f835a 0x2f613388d90e0a 0x8fc16f81e10855 0x2fe0d68197161a)) (q (w 0x1a8434c81a10d15 0x2f600d84e9017a 0x177405e872909c5 0x1bb40c486f0817b) (w 0x2fc05e86f30d52 0x177403780cb00fe 0x8c00d84e9003e 0x29a42a48bb880df))) (q (q (w 0x1fe13781ad152e 0xbc444d876b0dd5 0x1d2436b8bc30142 0x138c270846f08da) (w 0x80c050c0af09b6 0x23c03e8a65004a 0x93454982510a9a 0x11b406f82d4804b)) (q (w 0x28205ec2810b62 0x2f44c985b708d2 0x232403e83a70dae 0x159c020824f080a) (w 0x1d7c2f085490a8e 0x76c0d78a4d0b2a 0x1ec2048025033e 0x7c037826f00fe)))) (q (q (q (w 0x8e011801b09d2 0x14a4015867912d1 0x7c13781970036 0x941f88022804b) (w 0x1bc137807f00f6 0x8e00d84e9003e 0x9627180310d05 0x106526803180d2)) (q (w 0x14ac018811109a5 0x6c274801f0082 0x1f9a018c02300d2 0x241416f83630b5a) (w 0x1060cb81db03ca 0x20543bc81b31729 0x16541b283630a92 0x6c0578041149a))) (q (q (w 0x92020c01f032e 0x134c012406f949a 0xc4020806f0a56 0x1a400d84e9003e) (w 0x1f9c01240318046 0x1a427488a30b5a 0xce41b4404183ba 0x1040f185650c32)) (q (w 0xc412a8275142a 0x6c00f80af09b6 0xc601186d100d2 0x10600f82750275) (w 0xe7c2d58b6d08d9 0x285448b837b1042 0x16642ca8a850ace 0x1a4368801b0082))))) (q (q (q (w 0x7c05385290046 0x14c44340418062 0xc600f80310082 0x1062cb81e10b25) (w 0x14a4029c4db0e31 0xfc43b6802300d2 0x17f2037c01f0062 0x16640ee8719122e)) (q (w 0x1db4020856700de 0x7c26d803107e2 0x2d2018c02300d2 0x1bfc58c86ab05de) (w 0x1674027831b0dae 0x1aac4c38702809f 0x394006406f8dfe 0x1ad4370871f0e52))) (q (q (w 0x13c01586490e9e 0x1a4368801b09d2 0x2a0a006c0310046 0x1e2a015c82114de) (w 0x16b447782df08ca 0x65c00d8b0d0056 0x1a4037402b803e 0x3401580230da2)) (w 0x3600d84e90062 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(6,133606435119284),(10,3221610510),(11,257522661627163368079881732167),(13,133605831139508),(15,133605092655272),(18,138555109343312),(20,1121499123834839191),(22,1139547611231649965),(26,65289410679054060817121415),(29,136351657107608),(30,1135043461982658740),(32,132506990543017),(40,73449143412090745748889734),(41,138555109859480),(42,1116992772810612796),(43,16912957488),(47,1117012560395599927),(49,9298280512273448853643),(50,100617193595030),(51,53199119357152700186869899),(52,1425561),(53,5111751597642273347255029975875664),(54,1040432130579177622),(55,136355549216815),(58,76171182131347190468436141),(59,133603146047579),(60,16913219677),(65,1058470169796796589),(68,1697181528371671154694),(72,96218610016391),(74,8892389092256384262289),(75,65288783350142316842197135),(76,71032878224385271357874344),(77,71334740848004539675189385),(78,138554774315194),(81,136347227193400),(83,1121529912308179113),(84,68727597391927),(85,16107307096),(86,133604757184693),(87,16309264599),(88,68726725247035),(89,119859251167384),(91,50583642267677),(98,7583760401),(100,134156727894237),(101,118209782292633),(102,64986551913254707258335368),(108,127008761127081),(109,1058442131310518411),(116,9187577560622870315190),(125,139104597278776),(127,7932924208295196278922),(133,563016481593196636),(134,213310893596689),(135,16644751542),(136,136352126910616),(138,1094475326912929942),(144,1121528812863299737),(153,563001085544341544),(154,224855966588942),(164,138555110080629),(166,1040455769877831814),(168,8633913992245639692430),(169,117660294799507),(170,986391134678147211),(173,164715608954881166892338476180098538225687),(174,9866182799),(176,1121528813870317752),(177,134702188298408),(180,129206643695786),(184,1117024664419745908),(186,138554572750895),(187,9335137998015014060212),(202,222104838832168),(209,139104932995288),(230,108807751488354105707528262),(232,1094498968694907027),(246,72542006312016154497171595),(247,828762948562706601),(249,3691380777),(265,1121529912375025817),(268,1866202061346350925282251137851418),(270,6899906534668695126150),(281,16107905168),(283,8707655931444491026493),(285,309520072802661997625461055560),(286,1085470876840091821),(287,1121496924341788841),(288,1121528813870252205),(289,1094492919233421465),(293,1094477526070411414),(315,11878719513),(316,1139543212648005808),(317,131953275027600),(318,1044962122311319761),(322,132506722107448),(326,69823804974938738677637293),(327,968375087236817043),(331,1099011913835520147),(332,70729023460508926341406892),(337,1062978719373934731),(338,136351656902704),(341,138554572505135),(342,102816082640952),(347,1058470169931014317),(378,138550948626488),(380,851283145454321692),(395,828762940777127962),(398,16644489273),(401,131957033328807),(405,1121499123901980838),(415,139101979648157),(423,9335142475223409205418),(424,6107537434),(440,1135035763588415581),(451,138550948626493),(454,8892371099301103132841),(459,108807751488354105707266086),(468,544999334170386519),(471,1040455772226838663),(477,16912711741),(479,9003105606937009897652),(483,986391133134340230),(487,58830449516621),(492,7583932464),(494,468430992672743497),(497,824254950485975175),(499,9298244509318174343337),(500,842269349196906635),(501,1116995524140327082),(509,7584055313),(510,75264192524140601371189414),(511,1040432681274720409),(516,14295900304),(521,34759827421229969580310534),(525,990912328102002771),(527,103912238383195),(535,28110587807869520008265734),(539,1139539913039290541),(542,833266548458487961),(546,1139547611231699154),(547,842274846687969448),(548,76473745663667472048791724),(554,16644489264),(555,1085496717980950733),(560,100617461899411),(571,14362542169),(579,119311441690777),(586,76473745650164369345388712),(606,28110181767801028426719238),(608,98967926169768),(610,1139544312226996437),(612,3959660558),(616,5111783787710920992413176068178065),(619,9335174031209475530930),(620,9187577548526832779416),(636,102265051078711),(643,132506990542904),(650,1058442131310518414),(653,7933050312382290796692),(655,614092315158176105130213417135),(666,117659958444082),(667,9150666051479267508390),(669,37783212025555049519997010),(677,134702188167317),(682,12483526683),(686,37783396483989686670753832),(687,119859250430034),(689,100063276130355),(695,1058458625931321514),(702,9298244509318174605513),(706,66528037503032),(712,96218407903247),(737,119859250954254),(738,4575337528514627559512),(744,8892371099298821431468),(746,6899893027718841974926),(748,1139545409590984885),(749,9150688575525389566132),(750,16107307089),(751,12214525975),(756,828762948696744074),(771,1058466322579603590),(776,8486322025807343861928),(781,9335151509361906786461),(782,213856219643910),(783,8633913992245169733770),(784,213308745809960),(785,129205167054904),(786,222652312666118),(787,224851335921670),(788,9187564043223696793773),(790,1139531664017686696),(792,9003105611887832391855),(794,8043627195683594010770),(795,3252563),(798,218258695880776),(800,17531121683048928624328710),(801,213310893555784),(802,6493974569610130817105),(803,1121496924475826326),(804,136351656902713),(808,3099395317538511470598),(809,3285323),(810,16644243545),(811,222656742391880),(812,224306009833544),(813,8929061902373466005673),(817,1090000867430719627),(821,139103053611165),(822,10469728270),(823,4612231017761558331496),(825,563013732679901244),(830,1121523314298642585),(831,9335174031208602861721),(832,1099011912359174291),(833,1135043455740772441),(834,69519950035413760782499974),(835,1085496717443719341),(838,73451135926201571194822825),(839,737366),(850,1116978479696125980),(854,136349643128921),(862,9298140900133432139868),(864,119859250954262),(867,1080949679992578107),(869,14631256091),(870,9298140900133432164444),(871,1080992561818927196),(873,563012083009683516),(876,8120926295),(899,1121515066753458342),(903,981884784526180375),(907,102265051611223),(908,138555109884056),(913,8523413694331284504711),(917,6107389974),(920,1040432131049119914),(921,544999334170386520),(922,56826413437437686706446470),(923,3099395317540793450536),(928,1058448728514674830),(929,9335110967619747274927),(931,828762948495417479),(932,76473524293741835720483018),(934,224306345377817),(935,7583760431),(936,1139540460647653546),(937,6107389966),(939,1094477525801844870),(940,66524144877606),(942,109962371203209),(945,1085496714558021771),(946,3691192334),(947,981886983817895994),(948,139104596893867),(949,8389091384),(950,1139543212648169641),(951,1044962122311065775),(952,1121523864993988761),(953,127005874855996),(954,138548935032924),(955,120407060603014),(956,102814874558598),(959,792729753295634571),(960,1040432131183337622),(962,1121530462063755417),(964,1139547611231617208),(972,1139547611231748312),(974,1040432130981970062),(976,8965964399368870273158),(977,842269348726947979),(979,66196252509633430609363084),(981,9150670557827942449320),(982,842274297670213779),(983,132505715417264),(984,76171477202669181761978418),(991,136351858475181),(992,102816753819802),(994,517946396431958042),(996,102816283836477),(997,455616342022563348727372857480),(998,824254950418817166),(1000,563016481593065532),(1002,129207784136843),(1003,1085497266260017296),(1005,8120623152),(1006,544997684231733304),(1007,1139543212648317098),(1008,96218408665131),(1009,6899906536868456636566),(1012,5111783787408652625982233968566452),(1013,103915594293390),(1014,71636972226331059042861204),(1016,1085497268072161446),(1018,1085494515534741673),(1019,139104597278893),(1020,1841985993033465862),(1023,563012083009585200),(1025,121510599155912),(1027,851282596235452572),(1028,136351858401432),(1030,9298280542513307254996),(1033,1094477526070509718),(1036,824254950418858126),(1042,118209782145162),(1046,68723436568602),(1047,563016481593032760),(1048,1121523862846480534),(1052,8389066781),(1055,1121528813870252208),(1058,134702725243050),(1059,3959660566),(1062,68725584248858),(1063,3911052058430999183366),(1066,61057026490673648194666635),(1068,8120508433),(1070,1171478),(1074,100616656593031),(1075,8389353560),(1076,48384350666807),(1079,1121530462130856089),(1081,50031738937369),(1082,5838921754),(1084,1121523315976634537),(1085,1121529913046130869),(1086,1058448728514699406),(1087,134702725243034),(1089,1121530463808970968),(1092,222658688614481),(1094,1139543208688459933),(1095,1121529911972389045),(1098,130304208887976),(1099,1121528814004240556),(1101,8389353552),(1103,1121528814205984976),(1104,3691380761),(1107,3959832605),(1111,9335169526511544508630),(1112,224858516987944),(1114,842269349196734603),(1116,6899911046515867697290),(1117,1450044),(1119,8633913992795529773222),(1121,1548336),(1122,1139544860908806301),(1124,792729753094414482),(1126,1548344),(1127,134697892724818),(1128,36271907132035531643879464),(1129,9335137998015014060236),(1130,1121523314097250473),(1131,9187451394952519974969),(1132,8389091376),(1133,1139543212648267957),(1134,1062978719844114637),(1136,563013732679901276),(1137,1085494518957662409),(1138,1121523315976626377),(1139,132506990485680),(1141,842273747645841542),(1145,127008761258150),(1148,8929066404872709161106),(1150,846779546028187787),(1152,63475173277808086433841299),(1155,1139531660124684344),(1156,121510733349021),(1158,73146875099735434166681735),(1159,136905573728345),(1160,1040432681274704047),(1162,8120664119),(1163,136903762043084),(1164,1044962122311344342),(1165,136903761952921),(1166,102266796474455),(1167,1777756),(1172,1139547609687875765),(1173,8892123369431062618246),(1174,8929070911221921120426),(1175,968376736571383955),(1176,56826413432934087280435375),(1177,1121529912375042229),(1178,972895730300797011),(1179,842273747780214938),(1180,111611974123661),(1182,1139540462862180509),(1183,1139539913106366621),(1185,1121523315305275561),(1188,1121530463808782505),(1189,132506721845329),(1191,1058442681200550027),(1192,1121528812057993369),(1193,1094498968963309715),(1194,9335174031210750632136),(1195,8892393620597372199057),(1198,1121529911972421813),(1199,53199119357155448965939336),(1200,1139544860908789941),(1203,1139547609688113333),(1205,9335174029561080512725),(1207,224857711607857),(1208,5838921742),(1209,121510666264714),(1210,1121529913046376658),(1212,8892389088408227872910),(1215,1121523315305160857),(1218,1139547609419415733),(1222,1085495065290580110),(1223,1269774),(1224,1139547609419391129),(1225,1058448728716075162),(1227,8120926233),(1229,224854087524358),(1230,8389599285),(1231,1139543211641364653),(1233,222657211752454),(1234,3959857177),(1236,102816485294234),(1237,1139543211641249949),(1239,1040428282691068039),(1240,1058449279075868826),(1241,1094503917571219669),(1242,1085463729074946190),(1243,139102986346675),(1249,131953610571928),(1254,6107144206),(1255,91812442529806),(1258,1103514961828012178),(1259,9150670557827942441133),(1260,114912589840528),(1262,98416425255046),(1263,8966135548799832473746),(1265,8929066404873044705419),(1266,68727060520977),(1267,1040432681274695830),(1271,1135039063399309484),(1273,517946396499173414),(1274,846779546229514374),(1277,127008760782983),(1280,1058470171944280203),(1282,522480785875066930),(1285,129207784546474),(1286,68723436568618),(1290,9664061455),(1291,71031291808897980798419078),(1292,846779546095444138),(1296,48384350765111),(1297,846779546095444141),(1298,34457559077345613054541847),(1300,824256600088977543),(1301,102816283992218),(1303,1040455773099180166),(1304,1094503917638443174),(1305,102816753819818),(1306,9335151511563211866284),(1307,101716571013289),(1309,9335169526511208620205),(1311,1139539913509036205),(1312,842269349196808334),(1314,138553096110173),(1316,833266548525547670),(1317,1085463728873414795),(1318,1139543212648366256),(1321,8486321992267675230262),(1325,8670987648018593210506),(1326,1058470170803527855),(1327,1058448729185837225),(1329,96217066512527),(1330,96768768532615),(1332,828762948562706598),(1333,1139540462124204220),(1334,1085496717980590253),(1336,623997044361407791257462669479),(1337,134702725243019),(1338,130303873360038),(1340,1053944579802652841),(1342,1121528814205984944),(1343,35364179619045444489150503),(1346,132505379938449),(1347,1139544860908757149),(1349,1094503917571219657),(1351,75264155684704996470218931),(1352,517972787932479526),(1353,96768768655499),(1356,65289927187896921448718471),(1358,128104850071694),(1361,8634098642579275219111),(1362,1103511113872875695),(1364,1121531011081502901),(1365,824258249557745814),(1366,9150670557278186627245),(1369,1049437680969285774),(1370,517972787999858726),(1374,75264635363083714307678375),(1375,75264635363083714307678358),(1377,16644243536),(1378,9298240006267967209642),(1380,1058442681200779430),(1382,70729023424472431063023751),(1385,6899915548466227757198),(1388,1135041812513841332),(1391,1841985993033531402),(1392,6899906535768945041562),(1394,8670811983992216232071),(1397,4169342504813331906609),(1398,8634121186418619629703),(1402,85218325913682),(1405,9298240006267967250602),(1408,8523238036351483216022),(1410,517946396499173398),(1411,9187564043225575653527),(1412,1040455773166362759),(1414,136901614297260),(1417,824254950418882710),(1422,119857236893723),(1424,1139547611231748280),(1435,4026982425),(1438,118207768879242),(1439,3154296849),(1440,136901614207129),(1442,1067480117562171565),(1446,222659493994568),(1448,73449143430113391803678865),(1449,36272091640024608841080881),(1450,98967926202513),(1451,224308761436232),(1452,1121514516997619865),(1453,1040432681274515591),(1454,6863017558368784269427),(1455,74962256293718159898493070),(1457,1058470169058599051),(1458,1040455773099180175),(1459,4612104892776360001542),(1460,213858971246598),(1461,1121530463808970936),(1463,623997044324487282614945054891),(1467,1085496717511073962),(1470,579425760714622238660811366566),(1473,1085463728604979342),(1475,1139543212648112304),(1476,1515580),(1478,4169342507562110976049),(1480,1121523864255791257),(1483,1139547611231649980),(1484,9335137971074227364009),(1485,16107307100),(1487,9335174031210683621558),(1491,8966176092743229816966),(1492,1062978718233125037),(1493,129206173704365),(1499,91816201084998),(1504,1515697),(1505,1135043460169924701),(1508,16644489303),(1512,12214984791),(1514,16643727447),(1515,68727262109756),(1517,9335137985368885264541),(1518,139100906021032),(1522,3288653839),(1524,130304678666394),(1525,4612104892778641981480),(1530,9187451442788792991913),(1536,136905573728348),(1538,1049431081818857606),(1539,76171514199766513923522732),(1540,1103484724587069579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9a011c0fb02e9 0x1b44173802301f6 0x204c17185ad0532 0x65c057806505ca) (w 0x6c00684eb036a 0x1bc3684023803e 0x142429081e11526 0x119423588251286)) (q (w 0x7c06581b50046 0x8e00d800d09d6 0xae46a84630bf9 0x136c05940318a4a) (w 0x16443a9404f8046 0x1be418e86e906de 0x1a453c81b10062 0x13ac00f84db009e))) (q (q (w 0x13e011801b001a 0x16ec237831d0145 0x108c27d85b708da 0xdc5a8800903d2) (w 0x2cf40278023135e 0x13ac00f81b11526 0x1f2a01bc01b001a 0x5bc19940658322)) (q (w 0x11b409581650b62 0x194055846f1532 0x23c0ae838b0066 0x2a4c1288b3d006e) (w 0x3427581b1009e 0x642019c01b003e 0x118c096812b00a2 0x9b42848aed08d6)))) (q (q (q (w 0x13c01981e103be 0x34275801f0362 0x8c01d40338036 0x273435640378066) (w 0x2314012403b8d4a 0x11b42d580ab0076 0x1f4047838b14ca 0x177401b8a9304a2)) (q (w 0x13ac0d8804f015e 0xcc00d801f001a 0xce44c78332804b 0x94403e803786d6) (w 0x6c4027826d16a2 0x6c00f800d09d6 0xce01180330c92 0x9601982330049))) (q (q (w 0x2bb403e8757006d 0x7740f28ad31526 0x6c4027802505ce 0x6c00684eb003e) (w 0xb9c1dd836a804b 0x118c01885250f32 0x7c00684eb11aa 0x1e82019c01b004a)) (q (w 0xc41738033119a 0x942928aed009e 0x34275801f0362 0x1a44e140258036) (w 0x2b0a012c023004a 0x16641f88a85014e 0x39459f869504ea 0x1a436886d70d56))))) (q (q (q (q (w 0x8c01285210d1a 0x7c00d800d09d6 0x13ac5518b7c801b 0x135c4b3401b832e) (w 0x7e00680af136e 0x2892011c6810c69 0x6041a8849d085a 0x13841cc86c10b86)) (q (w 0x1804522802590ce 0xc6227859d09b6 0x1be2019c09b090d 0xee26d80318062) (w 0x13e15e82c30a35 0x2bc4db86170b6e 0xec3828051801a 0x1b3401286f88077))) (q (q (w 0x173c037ca4500cb 0x136c2ce844f0076 0xf24019403b801a 0x80c09481250af2) (w 0x173c5398845167a 0x2bc26d82c1058e 0x1a4138800d0336 0x108c02786348067)) (q (w 0xec14a80330b6e 0x4aa019c00d09b6 0x108c31a82bd0586 0xa542db845f08d2) (w 0x4aa01dc00d09b6 0x1b32027c45f08d2 0xc630b8a450062 0x3405784db015a)))) (q (q (q (w 0xb0c30b806e80f7 0x1674227807b009e 0xec00680af09b6 0x13c15e8030809f) (w 0x3405784db0076 0x173c52287748063 0xcc04f80310b76 0x4ba018c00d09b6)) (q (w 0x4b2019c12508ca 0xae42db845f08d2 0xce0068033058e 0x108c28d82c30c69) (w 0x15c14a85b70077 0x95400684db00a2 0xfa027c0310322 0x2cf400281290916))) (q (q (w 0x66426d8a730c6a 0xfe16282c70576 0xcc02785cf00ae 0xc40c88255001a) (w 0x15c2118634809f 0xaf415a80510b6e 0xc40c8804f0582 0xc600684db04aa)) (q (w 0xa5416082bd0045 0x8c14a803a8047 0x16da01dc4db001a 0x8c019803b007e) (w 0x8e00684db052a 0x299401dc92b1735 0xb1c26f846f0252 0xc4034800d0332)))))) (q (q (q (q (q (w 0x64401984db148a 0x340cc803a807f 0x7400c82508077 0x17742bc806a809f) (w 0x13c342892b0c62 0x66426d8033007e 0xc4034800d0336 0xea011c1910046)) (q (w 0x117c2348127009e 0xb0415a82bf0b6e 0x3426d8a450046 0x8e0c8803100d2) (w 0x64401185cf00a1 0x2c741924023801a 0x93c0f5855f0ece 0x102c22f8469012e))) (q (q (w 0xce41aa82bd0586 0x136c4db86170b6e 0xc4034800d015e 0x1dc37c40338046) (w 0x22c12782010d9a 0x291427589af0012 0x184410180648077 0x6642ce844f0c62)) (q (w 0x29140188069001a 0xa5a01fc4db0066 0xea027c00d0846 0xc403484db007e) (w 0xee02780330046 0x16d414082950f61 0xcc522800d0076 0xc343c2403389b6)))) (q (q (q (w 0x1c42019c00d0066 0x9636686bd004a 0x11b404b850104a1 0x108c0e880f709d6) (w 0x167422780250c6a 0xb0415d80230062 0x137c23782c5058e 0x136c03485cb148a)) (q (w 0x9600680330b9e 0x25c01781c504a1 0x147c4a78b3d0256 0x291426f846f004a) (w 0x172c16082c70b9e 0x1a401880230066 0x8e006819909b6 0x137c34188390d49))) (q (q (w 0x136c52280230c92 0x173c0888616804b 0x8c00680af004a 0x117c5c485fa8047) (w 0x8c00685cb0b6e 0x9415a8c00804b 0x7c522800d0b96 0x18d2012c4db0046)) (q (w 0x9419c8387052a 0x172c027801f09b6 0x2a1a00fc00d0046 0x17c36d40238b9e) (w 0x7c011809c804b 0xc60068295015e 0x1b5c381835102b5 0x13841cc81830df2))))) (q (q (q (q (w 0x1e4227803389be 0x8c09884db0b3a 0x341a98333015e 0x127201dc01f0062) (w 0xc340c1870f00f2 0x2574205845f0bf6 0xccc098803b0b96 0x2bc011803106a6)) (q (w 0xee26d800d003e 0x3400f802300f1 0x1aba01fc4db015e 0x2cdc17385cb0f0a) (w 0x1bac1a0876b004a 0x2bc01186db0e26 0xec26d800d003e 0x16dc205855e803f))) (q (q (w 0x1ba40a28032804b 0xfc012859d0b96 0x34018844f003e 0x14a00fc03b09b6) (w 0x185c22f89330486 0x11a417082c1057a 0x2bc006801f0522 0x223c2e78718804b)) (q (w 0xa4412180250b6e 0x3626d800d003e 0x7e2a788950aad 0xc0c23087470011) (w 0x13a443c801e804b 0xce2868bb68063 0x7b201dca210dad 0xe6410c403f840a)))) (q (q (q (w 0x14613781ee809f 0xbe046802f12bd 0x14e36f87db0e35 0x67202bc05b12e5) (w 0x29413d405f927e 0x5c27940658452 0x1ae1858b5a802f 0x2da037c2c112c1)) (q (w 0x2c4c3f140778972 0xf341ea854080f7 0x74c0e584f480ff 0x29f41f2883e8137) (w 0x2e5c2248788813b 0x28652986de813f 0x27a051c61100d1 0x2374469409f805a))) (q (q (w 0x19fc26c40a58aca 0x79c60240a78b8e 0x26cc545837a815f 0x2d623a84e28167) (w 0x8da05bc0051219 0x2f61b7836b04aa 0x236427085830161 0x27ec0dd8b5e8163)) (q (w 0x14140f28536817f 0x34623a87dc819f 0x2b1205bc0f9016d 0x2045b440d58106) (w 0x138a07bc1870306 0x35207dc5830aba 0xbec1b740d58406 0x179c46840fd84b2))))))) (q (q (q (q (q (q (w 0x264a081c1d3073a 0x9140b4410593ba 0x4462b3809d113e 0x241a089c30d1721) (w 0x147413e41178962 0xad43c041198482 0x4763fc874c8237 0x1fb208fc51d16dd)) (q (w 0x11e426f41238896 0xfd40ca8b4d0cae 0x267442c825f07f2 0x7840ea8508824b) (w 0x2407a8808824f 0x16f4339412d841a 0xd0446b876a825f 0x12cc25a8642826f))) (q (q (w 0x5162dc87008277 0x17f2006c00d0e01 0x5661878157953a 0x1420adc26b1591) (w 0x22c42a4051860e 0x5a6148870082cb 0x1c020b6c5cb0e01 0x16dc380416f8b9e)) (q (w 0x5d6274870082e7 0x13ba0c0c7570e01 0x16b438041898b3a 0x6462d88700831b) (w 0x1c020c9c5ab0e01 0x109438041a18b8e 0x69e14d8700834b 0x1c020d9c5c90e01)))) (q (q (q (w 0x167433141bf853a 0x70e2ce84ec8383 0x1c020e3c59d1019 0x1d2438041c9898a) (w 0x74649987008397 0x278a074c0e90e01 0x16742ed41d38b3a 0x7662ce8a7083ab)) (q (w 0x1c020efcb210e01 0x255438041e393be 0x7a643d870083cb 0x1c020f6c7890e01) (w 0x167449641ef973e 0x7ee1df870083ef 0x196a0fec59d0fd1 0x254c38041ff8b3a))) (q (q (w 0x5262ce81488403 0x1c02103c4450e01 0x16744ea42098f32 0x85e2ce8ad88417) (w 0x1c0210cca310e01 0x134438040ad815a 0x32606487008437 0x23e2110c24b0e01)) (q (w 0x16741a742238b3a 0x8c64ba87008453 0x1c02016c02d0e01 0x8c38040318062) (w 0x29e05387008047 0x2da059c0b30e01 0x27c38040b78b3a 0x8ce5d38700813f))))) (q (q (q (q (w 0x1c02109c2130e01 0x8441b64115822a 0xb2c310833d063e 0x1bc2108c2ed05d2) (w 0x62c3d342378d8e 0x185c2b885d88483 0x139c2a142438c32 0x91e37d86fd048b)) (q (w 0x1f12124c3410c09 0x143c55a424b83d6 0x9660cc849484af 0x12cc12fc3f71719) (w 0xdac27184df0676 0x247c0d1427586de 0x9f6200895684f7 0x9f2141c1310835))) (q (q (w 0x19ac4d5427d8a4e 0x4aa13ec57304fa 0x7d430840af815e 0x139c37e4287832e) (w 0x82629182088517 0x152c06e80c30289 0x168a061c44b058e 0xf7206ec40d0872)) (q (w 0x7e40c442918736 0x674128824d16ca 0x8140c4424d8372 0xdea149c009145e) (w 0x20fc2048493013a 0xb040ce42958f5e 0x9bc13581611106 0xa661738316852f)))) (q (q (q (w 0xa6e17884750b09 0x162212fc25f09c1 0x10e45a9429d8ab2 0x19cc369836b06da) (w 0xa86166836e853f 0x2ea2153c7f50339 0x9bc12842b18ad2 0xdbc2c88186856b)) (q (w 0x28041e38a168573 0x38456f42bf836e 0xee4329862e8587 0x15141e8804d028e) (w 0x6c415a4147848a 0xb165428596856b 0x67216cc00d09b9 0x80c43e8a411352))) (q (q (w 0x2660cb809885bb 0x862172c42f08b1 0x1f40ab42198a4a 0x6d41fe850882af) (w 0x21e2175c5250612 0x238402942f382ea 0xd2407d40538b7a 0x14c1328bd70c06)) (q (w 0x14e2de88e10e16 0x19bc23e85170e6d 0xbc4417834d0692 0xdc436d812f0ab6) (w 0x14c25d84bf096e 0x9940f940538b7a 0x97c44487fe81f7 0xd242df80fb032a)))))) (q (q (q (q (q (w 0x1c6c36988e1069a 0x1c140298bc30dca 0xeb4401856e80a7 0x7b43b480a709d6) (w 0x68401680c903be 0x29605288da814f 0x9ac4da88950b2d 0x3ee57d80988193)) (q (w 0x163417681330e41 0xb9c2fe850d0dae 0x1774270836f06da 0x10dc134826b025f) (w 0x2d9a099c09904aa 0x71409b813d0016 0x11452081510dd2 0x25c443a807d0262))) (q (q (w 0x4cc0cb86d70e0a 0x1bdc239806905b2 0x81a005c00d08de 0x13ac005809f0946) (w 0x11cc03482d90266 0x2e237800d0dee 0x2d040ce815712e1 0x84c005809f8dae)) (q (w 0x11bc00686f700d2 0x15443f682f48017 0x7e415b82e70182 0x58c2fe81810012) (w 0xdec0a28523075e 0x129425484ad0366 0xc40748a01077a 0x5ca006c1ef02ea)))) (q (q (q (w 0x70c0df837b0366 0x6dc00487ab11ce 0x1a1c1de84a90372 0xac4536815b04d6) (w 0xc62b481970ec6 0xdaa060c0b50e05 0x12f436c40e98532 0x1bdc07880ed0992)) (q (w 0x60c35f86e909b6 0x1c0c34a855507f2 0x1bdc381847509c6 0xa04453413389b6) (w 0x21d406f86d70c8e 0x1ba435f8555108e 0x4ce09984db0dee 0x4cc26d87170ded))) (q (q (w 0x296c3ea81d2826f 0x296052817682af 0x56e034830b157d 0x1d3200dc1990035) (w 0x5de27184e1096a 0x1b5437389e50d21 0xa4c0b441818dc2 0x24441ff80f50982)) (q (w 0x6e4175806b13ce 0x1a426d830b0f3a 0x2403181548343 0x1a418587470f5a) (w 0xe4c1e9842e80c7 0x17b42d082d08367 0x2ad437e41d385e2 0x9fa0f9c50d03df))))) (q (q (q (q (w 0x5961028bab02ca 0xa8a103c74d10cd 0x245c441425f840a 0x245c0b0427f813a) (w 0xb0413f409d813a 0x7840154161813a 0x89c19a402b83ba 0x4440c441dd843e)) (q (w 0x118c48b85090a06 0x147426d82d9052e 0x46e08d89e68223 0x20920f0c1b9029a) (w 0x27d435f421f807e 0x7d41f5429785f2 0x2cf424580348533 0x24a414b8931054a))) (q (q (w 0x18b403782c70486 0x267c12a826f033a 0xd6c47e84b1118a 0x12e435f84db00f2) (w 0x174201ac44f0d1e 0x7ac12388e30486 0x156401a82479432 0x267c35f835b0c32)) (q (w 0x1a3c25880790972 0x136c16c8189089e 0xb640c48246806b 0x18642ac899f09b6) (w 0x24a44988454848f 0x9bc0ce862d00de 0x91e4cf824704aa 0x13841b5804f06d9)))) (q (q (q (w 0xd6c35f813909be 0x113c34782470672 0xedc313404f806a 0x127c00784150cb2) (w 0x27340c1849d06a2 0x40c14242478272 0x139c03f80170a1a 0x1afc33588e30df6)) (q (w 0x11f423c83f1048e 0xb6438184df09c2 0x1604227868f09b6 0x624027827b0207) (w 0xd437e84db05b2 0x18a40888c06809f 0x180c2df8016848f 0x165c2cc85590a1a))) (q (q (w 0x1964207853a802f 0x26c2fd88b10b76 0x9541b6836f05ce 0x11bc1cc807f002e) (w 0x139c44d84df07e2 0x136c16c82470df6 0x13c38280350dfa 0xc7200bc44f0d1e)) (q (w 0x104283819d004a 0xeec2ac823d11fa 0x1f4408583f10672 0x5c381889b0e32) (w 0xb6401a804f0e0a 0x5e227868f09b6 0xce42078af51361 0xd629c8bd70476)))))))) (q (q (q (q (q (q (q (w 0x5244a484470bf5 0x11bc1cc80350b76 0x1e444d886707e2 0x1a1c10185810e0a) (w 0x70c3a882a6806b 0x1a1c10187df0aca 0x136c16c8017006a 0x115200bc44f0d1e)) (q (w 0x7ac12782550222 0xb6408d86d70f8a 0x37c3a9807d0d96 0x113c34784db0e56) (w 0x213a01ac0170dd2 0x213424e8049082a 0x672020c70500f2 0x2940e182b5006a))) (q (q (w 0xd4403e800f0082 0x14e434387530e56 0x1ba4227868f05b2 0xd626d80170d96) (w 0x1061ae866b0485 0x16ec17085630b49 0x67430b862d00de 0x40c24481a2809f)) (q (w 0x1bec273804f0962 0x6741ae804111c6 0x1bf426d82d90312 0x37c03b86bf006a) (w 0x1ba4227868f0e56 0x92c36b4041802e 0x13e1378819049e 0xedc20784150ca1)))) (q (q (q (w 0x219c426849d0732 0xd4438280791136 0x104135888c80df 0x37c007804f00de) (w 0x1d4c39586bf00fa 0x113c34782d900ee 0x136c00b86cb0dd2 0x201a00bc0350dfa)) (q (w 0x186c30a873106b2 0xd60dc8a750ed2 0x186434a807907f5 0x154c02b822704d2) (w 0x7e453a879d0e62 0x87a020c1b909b6 0x2c3448889e70056 0xb640e181b90312))) (q (q (w 0x49c01f402b89b6 0x24444f3846b104a 0xb640e181b90312 0x32c0ce403f89b6) (w 0xb9c2c286550606 0x1040158703007e 0x136c16c81c30312 0x1ba2015c0170dfe)) (q (w 0x1c1403c803f8162 0x17cc0ce80350e6a 0x5344f380d9019e 0x1dbc479833903c2) (w 0x136c0dc87731612 0xd601580170dfe 0x1da43558b5903a9 0x93c3a682d7044a))))) (q (q (q (q (w 0x1c1403e896f04a2 0x1dac3a9833b06a2 0x288c37486cb04ea 0xdbc1b582550672) (w 0x1a3c26d82d905ce 0x66c00b86ff089e 0x17f423282e08083 0x2ad42d2850d0502)) (q (w 0x16ec51f86fd09ce 0xb640cf8abd03b2 0x13e0cd86fb09b6 0xb64027832b16b9) (w 0x2092027c19b09b6 0xb641718b5d07d2 0x1d202bc19b09b6 0x67c12b86fd147e))) (q (q (w 0x104027870300ae 0x5c37f84db05b2 0x10601a86fb0056 0x2d8c2a882550539) (w 0x143c12b86fd040a 0x1e4604803e809f 0x1c0c12c8abd0e0a 0x6741478009009e)) (q (w 0xb640cf81ad036e 0xac00b86ff09b6 0xae02080350df6 0x60c03e87a30d95) (w 0x37c08089dd030e 0x136c01582e305be 0x23ac3a986e88057 0x2a4c03e808d01fe)))) (q (q (q (w 0x1a54227868f04a2 0xdbc12a86ff018a 0xd600b802b05ce 0xc1438186550b09) (w 0xb6c0ce82d71556 0xac1738035035a 0xae00b86ff0082 0x28cc1018a3500a5)) (q (w 0xa640ce82c1057a 0xab201ac1d70dfe 0x1aac01a8b4103ea 0x27cc16986e901ca) (w 0xd60cf86d705ce 0x8a40fb841f0e09 0x169a01fc19b03ea 0x1cac14480df126a))) (q (q (w 0xc8c2dd803f0dd2 0x1a3c3b88785091a 0x5c01580350dae 0x10622784db05b2) (w 0x1ba40c181311455 0x104355887301ca 0xac36b844f0d1e 0x39417782d2809f)) (q (w 0x1c1403c86ce80a7 0x16ec0ce8991154a 0x1dc43c2848d03b6 0x67c36b80530d56) (w 0xb6400b802b006a 0x842027c04f09b6 0x3c07580470c3a 0x27cc3a9872b0f8a)))))) (q (q (q (q (q (w 0x2baa007c6e90d96 0x1d64154847d08f2 0xc7448a85850fb6 0x222023c7030dae) (w 0x1261fd849f0092 0x13c37f8351008d 0x67c26d82d9001e 0x1b5c227868f002e)) (q (w 0xce448a40478056 0x1c0c02381310666 0x1b5c0cf800f009e 0xb64227868f0056) (w 0x4e4024400f89b6 0x11e35f866d0972 0x1e1402081db02c5 0x394355831d0ee2))) (q (q (w 0x3c14082d5059e 0x136c16c819f006a 0x3e01586d7002e 0x2acc0ae81e70199) (w 0xaec105803f033a 0xc743b887850b76 0x1a3c26d82d905ce 0xacc5024035889e)) (q (w 0x268c31d81950356 0x99413086fd030a 0xdbc1b5862317ca 0xb641408035059e) (w 0x3bc075804709b6 0x5c37f802b0dae 0x106227868f046a 0xa845f282cd006d)))) (q (q (q (w 0xccc0468778806f 0x1a5412a833904a2 0x126062836f06d6 0x1bec584897f052d) (w 0x13940ab86fd156a 0x14342dd803f0b4a 0xc743b88785091a 0xdc02482e70596)) (q (w 0x3ac023815f0082 0x1a3c26d82d901de 0x5c37f8235089e 0x5e007802b0dae) (w 0xae41b680350f91 0x4e412886bf04aa 0x61c0c1807d0262 0xac227868f002e))) (q (q (w 0x9dc1284017801e 0x5c355876500fa 0x5e007802b0dae 0x1d4c3e2807d0fc1) (w 0x3c00b86e90d96 0x136c16c802b0dae 0x652007c44f0d1e 0x3a44d2833d01fa)) (q (w 0x21407086d70c4a 0x1d4c3958873010e 0x97441f86fe802f 0x1b2c00b402b84aa) (w 0x113c34784db0dd2 0x3c03486ab0da2 0xb9c4e7832a802f 0x3c368801706de))))) (q (q (q (q (w 0x2b841c58778806b 0xc2444a86bf08da 0x9fc4e6843f0886 0x2c1c0b0809d14fa) (w 0xac34a86ff150a 0x1a3c12a825b04ba 0x1a43688035089e 0x1de201ac017001e)) (q (w 0x85c2218be90e46 0x2a1453e827f0312 0xac37f809504fa 0xdbc3a7819d04aa) (w 0xb641738309060a 0xd450a801709b6 0x872015c00f0da2 0xcac49781bd036a))) (q (q (w 0x192015c0170056 0x704472875d14d6 0x8ac13981dd0556 0x136c16c8067044e) (w 0x1a40c780170da2 0x11942fd4037801e 0x2401b8b011812 0xcac49781bd036a)) (q (w 0xd450a807d002e 0xd6015800f0da2 0xeec37f857314f9 0xdac3a7819d04aa) (w 0xb9c184830506de 0x3c368802b006a 0x60c1a8811c8057 0x4e4043808509be)))) (q (q (q (w 0xd635f866d0972 0xfdc2e98bdb0dfd 0x4ec1ad88c50722 0x137c38284b1006f) (w 0x47430e820702ee 0x60c1a880e10586 0x12c401b8078807f 0x139c11d8704806f)) (q (w 0x73424d81a30b3e 0xe0c1f983cd0dfe 0x11bc23d847f0e9a 0x19740bb803709be) (w 0x268c30e86270cee 0x21c042803f027e 0x2fa444b40378bc6 0x5dc1f885970b32))) (q (q (w 0x50c31386ff126e 0x38412a825d0262 0x61c00a818501c6 0xac37d8035006e) (w 0x113c34784db05b2 0x1b4400b80690d56 0x45c4cb4015801e 0x1c0c38c865505fe)) (q (w 0x1a435584db002a 0x8e44504015801e 0x3940c382ef05a6 0x1a435580150dae) (w 0xb8a007c00f0da2 0x6a404440159492 0xae2e08bea802f 0xd600880131521))))))) (q (q (q (q (q (q (w 0x137c51b890f0e05 0x18243828bdd0db2 0x14fc25784b10d1e 0x7ac19a8339076a) (w 0x3c40c340378df2 0xd431f8637082e 0x150410a864103e2 0x1b4409886e9006e)) (q (w 0x16a405d84310816 0xde27385a50b76 0x3c41c0847308b5 0x197c34780010c7a) (w 0x9142a283d10772 0x2ec2d28431006e 0x151201bc4e70b52 0x1bda01fc04b009a))) (q (q (w 0x401a84db026a 0xf441dc865f0cca 0x7ac1228545028e 0xdc14080b9066e) (w 0x1be409884e7007e 0x175c0e340018dd2 0xa2416a40358bee 0xfe00786f6806f)) (q (w 0x2fd2020c00f08ed 0x672023c74314be 0x3c26e40498fee 0x261425387c08097) (w 0x21fc2fd404d92ce 0x14e098804f8f82 0x5e0a0813d002d 0xb9202bc1d308b1)))) (q (q (q (w 0xe4c009804507a6 0x116c0c1818709be 0x6cc271406589c6 0x61c022801309be) (w 0x192009c4590306 0x106020803f01ce 0xbca033ca8f06f5 0x3c29281751232)) (q (w 0xae40cf82d280df 0x514033800c80eb 0xef425480b30462 0x360378175003e) (w 0x1aaa033c0331061 0x3d414940418082 0xb9c3ce8b5b13ce 0x3c0c382b900fa))) (q (q (w 0xfa037c1b90082 0x2f04126407797aa 0x37c03689e70236 0x104034800f00de) (w 0x1be2ef806480db 0x1de01f807700da 0x440d586250c75 0x4f458282d505da)) (q (w 0x8d436b86e90512 0x60c0c3804509e2 0x13e02785d48023 0x61c098807d0022) (w 0x177c020897f0306 0x1a4237800f0dee 0x46020807700da 0x4400780650ded))))) (q (q (q (q (w 0x3c03686f70bbe 0x60c14184588023 0x10421e8b5c80db 0x1d0203bc19d035a) (w 0xafc03d83e3011e 0x10401280770406 0x57411140779402 0x80c52e84ad05ba)) (q (w 0x70c03b81c30dd2 0x25e407a8b1280ef 0x23c02080250012 0x1e65008041016e) (w 0x216381847500c9 0x1dc18d80791791 0x3c26e8aad007e 0x10403480110386))) (q (q (w 0x177406086f680ef 0x67203bc00f00ee 0x1e6020802500a2 0x3cc01b40879402) (w 0x11d40798056806f 0x21c01f87030dae 0x70c00784dd155a 0x15e02080690022)) (q (w 0x1ec2568ae50209 0x1040418a5d057e 0x10403486e91402 0x21e00784dd0386) (w 0x264c140831d0a69 0x1a43748a5d095a 0x21c26e81c30082 0x1de007801100ee)))) (q (q (q (w 0x16ec0a48b130091 0x1b641d480f50962 0x1bec3818009004a 0x2dc37f804100d2) (w 0x1a40e184dd1402 0x1bfa024c00f0082 0x12438186d70536 0x15c03b831b0dee)) (q (w 0x2aa2024c00f0022 0xc3408985fb0a4e 0x1044a8891b033a 0x1a40248a6d08ae) (w 0x70c00784dd0082 0x28fc0ce40578022 0xc2c01281ff03fa 0x4ba03bc1c30082))) (q (q (w 0x12c4133809f12ce 0x1a5437f846f08e6 0x1bdc2ee84e309c2 0x2804024805700ee) (w 0x440e1800f09ba 0xda043c04100d2 0x1b5c43a8971002e 0x21c04986e90df6)) (q (w 0x15c03b86f7046a 0x3c26e8a010092 0x10403480110386 0x7e451f80fa802f) (w 0x28040248077002e 0x3c26e804100d2 0x5e00880570386 0x246c4b580470339)))))) (q (q (q (q (q (w 0x35450584a51252 0x5c101808314ba 0x3c26e804900ae 0x440e1804100d2) (w 0x10418381fe802f 0x3b4078861c808f 0x374321804300ca 0x9423a86d90522)) (q (w 0x67438184e700fe 0x1bdc37d86fd0182 0x3c0208069008e 0x1c1a024c011002e) (w 0x10418585fd0066 0x37c033801480af 0x5602b846f00ca 0x11bc22888cf10dd))) (q (q (w 0x37432840578082 0x19426f80ed079e 0x24273804300ae 0x541bf83810dfa) (w 0x1240ce84610df6 0x1a402380b70dee 0x4400b800f0082 0x11e00886fa802b)) (q (w 0x156437481490491 0x4451d89d70e0a 0x1260208069002a 0x15c286894b09c5) (w 0x1bf42738a91156a 0xc2c5ae819f008e 0x540cd826b0092 0x3c37b804100d2)))) (q (q (q (w 0x5540044047802e 0x137423a87030052 0x37c07a80f900ca 0x3c020806900f6) (w 0x12618588b88053 0xd64117806313ad 0xa40258041047a 0x11c0208069007e)) (q (w 0xb1c05740478022 0x7142fd85fd1706 0x1c0c0908b41033a 0x104034846f08ea) (w 0x1c08386f70022 0x1640078003008e 0xec258841a80af 0x174030805709be))) (q (q (w 0x12c00780470dee 0x35c05785fc80af 0x1c0c090819d061a 0x41c37b846f08ea) (w 0x3c0018047000e 0x1a402b8a4b026e 0x712003c04b0082 0x16c127825304de)) (q (w 0xec258840b095e 0x4dc0a7800709be 0x1a400180571496 0x4402386f70082) (w 0x187a001c04b001e 0x2b32003c1c5011e 0x741294027804e 0x35c013812b0032))))) (q (q (q (q (w 0x4dc003819d061a 0x1c0c090861104e2 0x104034846f08ea 0x3c02386f70022) (w 0x5c001820d0096 0x3c02386f700de 0x67c5e882508007 0x143437b86fb03de)) (q (w 0x9ac05182250b2a 0x1040348003032e 0x11c0078011002e 0x67402988748007) (w 0x1e00786f70dba 0x61c098807d009d 0x143401a40198306 0x2840ce84f3009a))) (q (q (w 0x1bdc00c845301e6 0x484003846f001e 0x1a423784750e06 0x3c26e86f70082) (w 0x3c03786f6800f 0x5c0088007008e 0xa1a003c003008e 0x104034800704d6)) (q (w 0xe0088003008e 0x7ca003cb570e09 0xc2c2fe8b5d033e 0x10423786fb17aa) (w 0x760cd80170022 0x34439980dd14fd 0x1bfc273825707ee 0x138c1e986fb0dfa)))) (q (q (q (w 0xa2c2d2402789be 0x2afc32385bb0502 0x37c01387030616 0xfc00e80650df6) (w 0x1a400880170006 0x5600a820f0082 0xcac2fe84530065 0x11bc5ea830b0032)) (q (w 0x12200ec04100d2 0x37c2ee8703116a 0x7403284e3004e 0xa40cb820f0df6) (w 0x104034803f002a 0x5600880170006 0x2f9402283d90825 0x21d401b81a90b52))) (q (q (w 0x1ba4273828912e2 0x11cc37f86fd0dae 0x4400186fb00de 0x3c00a86f7002e) (w 0x1b5c00088748007 0x12c24c86fb0dfa 0x440208069046a 0x3c00a86f7002e)) (q (w 0x562000c0030636 0x3cc4b8801900fa 0x21a423780038082 0xc0c0b482de8023) (w 0x5600080410372 0x104186816d16d5 0x14402040178002 0x765a2893c8033))))))))) (q (q (q (q (q (q (w 0xcfc335891b0411 0x9e0008041005a 0xe32014c341053d 0x6e007826f0036) (w 0xdaa016c2710589 0xd61c38033863a 0x1bdc03480151239 0x25a01bc041001e)) (q (w 0xf40048145018e 0x14543df8a3f0186 0x7ec50080bf0952 0x7c0ce828d14da) (w 0x1a4000800f02ea 0xee02580410266 0x2409681bf0f01 0x2a4c5348731135e))) (q (q (w 0x40dc819d04d2 0xb60e4802c807b 0x10403480010ae6 0x1160ce803f8096) (w 0xcc11b829b0e05 0xce00786f70dae 0xec01e8035008a 0x12c020813300d2)) (q (w 0xc2c4884035806e 0x401f821a8077 0x10403482690076 0x3c27c86f6807f) (w 0x9a401a803b0dae 0x4cc0348037033a 0x22fa01ac04b0082 0x6c413680910466)))) (q (q (q (w 0x1a4000800f032e 0x4cc01a80378082 0x8a01ac04b0082 0x3c087403b899a) (w 0x1040348015008b 0x5fc25580ac802b 0x2ac0c580730482 0x11bc248891b1212)) (q (w 0x12c00a8213002e 0x4020803501ae 0x129409185e0802b 0xadc51f8551095a) (w 0x7c0fc828d03f6 0x1a4000800f02ea 0x5e025819d0082 0x4c405a882d0de5))) (q (q (w 0x28a41408191095e 0xfc44ec8705011e 0x1fc44468a930996 0x413587d70b2e) (w 0x12c007828d0dee 0x1a40dc8151168a 0x133400e401f8082 0x76025804100d2)) (q (w 0x1bcc38f89e50d41 0x177400e8705016a 0x104034803d003e 0x5c0ce800f0dee) (w 0x15f200bc035002a 0x12c448484e107e2 0x5e00b8044803b 0x6443bb805b095d))))) (q (q (q (q (w 0xffc48481bf0012 0x1ac33e828d0342 0x1a4000800f0616 0x12ba00fc04b0082) (w 0x64c047805b003a 0x29d444188c90376 0x165414a811f02ba 0x46428e826b131a)) (q (w 0x12c0208069001e 0x1cda00ec0270002 0x3cc03a81cf05d2 0x12fc0208069025e) (w 0x11cc38285dd09c2 0x2ac0c0846f08e2 0x83c00786f7003a 0x9c0208069001a))) (q (q (w 0x67401a8001003e 0x7600b804b002a 0x1b5436f80290dc1 0x138401c8644807b) (w 0xe60c584b11212 0x4c403e87eb02f5 0xf401c887512e2 0x62c0388269007e)) (q (w 0x178c00786f7003a 0x1c140208069001a 0xd4000801f004e 0x12c00b8015033a) (w 0x562668612801b 0x6400bc5dd0181 0x104034800f0dee 0x34007810f006e)))) (q (q (q (w 0x11bc4348180803b 0x25fc00d81df06fa 0xbac187852511aa 0x6c401b801d0432) (w 0x1040348001001a 0x185a006c00f0dee 0x253c25182551186 0x5bc3a3800902e6)) (q (w 0x4181846102d2 0x6e025804100d2 0x17a411682e70179 0x2425281bf0c32) (w 0x145406d8553011a 0x6c0ce81f90ada 0x10403480010266 0x8c02f401b8096))) (q (q (w 0x12c000801b099a 0x9b44a780088037 0x1b200ec04100d2 0x4dc266801f97aa) (w 0x37c07a8607003a 0x1a400d8b1310ca 0x3c37b804b0082 0x9c44a780788037)) (q (w 0x22ec4a7401d955a 0x9e0208069004a 0x240df8b890bd1 0x67428a80db011a) (w 0x1a40998387004e 0x400d804b0082 0x3c04286f6804f 0x10408a80df006b)))))) (q (q (q (q (q (w 0x2ab400b40378002 0x1040348037033a 0x5e006800f0dee 0x1ddc1e18165129d) (w 0x1a418180250e8e 0x240201bc04b0082 0x6940df80f50296 0x9a406d802f0012)) (q (w 0x62c00e8037033a 0x1040348027002e 0x5e000800d0096 0x181c12f89ef003d) (w 0x6406f80f50012 0x5c0cb8b1310ca 0x12c02080690036 0x4a200bc00f0dee))) (q (q (w 0x12bc010816702d6 0x276455981cb011e 0x2e1c526827904be 0x9bc5cc85650eda) (w 0x104034800f115e 0x1334011893f033a 0x660258001026e 0x34c0be833900a9)) (q (w 0x12b430389390dfe 0x1bdc02085df003e 0x12c09b8017001e 0x153442e82528037) (w 0x140d784a903c6 0x1a42ef801b003e 0x5c00786f70082 0x1334011893f033a)))) (q (q (q (w 0x12c00c8001026e 0x42b2802c800b 0x66025804100d2 0x10403484370131) (w 0x64019401b8096 0xec00ec017000a 0x6c0258001033a 0x7ea00dc00d002e)) (q (w 0x7e000860d0a8e 0x16ec00c800d02e1 0x694257801f002a 0x52c069818b02f2) (w 0x4136894f0012 0x10403480050122 0x5c00d8199099a 0x1c0a002c04b003a))) (q (q (w 0x1b5c38286e90152 0x792002c005002e 0x7b4248891b0ad6 0x25e200ac0010082) (w 0x1bfc03e82130242 0x1944f2818708de 0x1a5402080690002 0x1c1400786f70dd2)) (q (w 0x12c020830b002a 0x2ddc2994015800a 0x124448d82050bf2 0x6640e8802502da) (w 0xc2c02580690002 0x6fc2f440178082 0x1d1c00080db0012 0x9b411f40198082))))) (q (q (q (q (w 0x1a400b8019033a 0x280200cc0410616 0xc4004815b031a 0x2c4c323819d037e) (w 0xc2c3a3804b0002 0x5200dc04100d2 0x5c00c801b01be 0x19200ac005001a)) (q (w 0x3400280410016 0x3c37b80150bbe 0x49446c40058002 0x1a540ce8a3b0e0a) (w 0x3042ee86e90e06 0x3c37b804100d2 0x37c5898115001a 0x1040348001010a))) (q (q (w 0x1bea00ac00f0dee 0x298c0644017801a 0x171417e802a8033 0x1bfc399858507ee) (w 0x11d436c83f10032 0x67410787030182 0x80400786f7002e 0x2c4c00a804b09d6)) (q (w 0xd406f811500d2 0x4020800d000a 0x1dfc0ce4015808a 0x5e0458b550f9a) (w 0x4340f6800709c1 0x11c423980811336 0x61c0c180f708de 0x1812003c00100ca)))) (q (q (q (w 0xc041cb853d055e 0xd040148a0d04c6 0x29c38288d90ed6 0xa040cf864b0cee) (w 0x191c1718625033a 0x37c07680f11626 0x10c00b8695000e 0x1bec37486fd0012)) (q (w 0x178c00786f70212 0x13ac10081e90592 0x12c000800d000a 0x1a400a830b0e8e) (w 0x2c03740058082 0x1437b80010082 0x1600a800d001e 0x2407a81530441))) (q (w 0x3c0d381551452 0x12c02080690002 0x1e00280450003 0x1bdc020800300d1) (w 0x4c0084003801e 0x1bdc079804100d2 0x1b5c001846f001e 0x280070002)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h112 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u111 Z2382 111)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2081568 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1063,Z2056,Z3177⟩,⟨(R u15 Z305 15),Z1235,(R u48 Z2242 48),Z3848⟩,⟨Z558,Z1418,Z2636,(R (R Z4111 u39 39) u103 103)⟩,⟨(R u15 Z735 15),Z1766,Z2859,(R u15 Z735 15)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1107 82),Z2102,Z3321⟩,⟨Z398,(R Z1282 u81 81),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3916⟩,⟨Z609,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2680,Z4164⟩,⟨Z922,(R u98 Z1827 98),Z2922,Z922⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2154 98),Z3524⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R u48 Z2344 48),Z3951⟩,⟨(R u15 Z632 15),(R u32 Z1504 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u15 Z632 15)⟩,⟨(R Z965 u81 81),Z1888,Z2978,(R Z965 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1197 32),Z2200,Z3666⟩,⟨(R u15 Z513 15),(R (R Z1390 u95 95) u123 123),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4046⟩,⟨(R (R Z694 u16 16) u142 142),(R Z1547 u96 96),(R Z2776 u50 50),(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R Z3017 u114 114),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1070 u81 81),(R (R Z2062 u103 103) u112 112),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z323 u39 39),Z1248,Z2257,Z3868⟩,⟨Z565,Z1429,(R (R Z2645 u119 119) u123 123),Z4127⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1781,(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),(R Z2114 u97 97),Z3328⟩,⟨Z403,(R u18 Z1293 18),(R u111 Z2313 111),Z3924⟩,⟨Z614,Z1478,Z2691,Z614⟩,⟨Z937,(R u98 Z1837 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z937⟩⟩,⟨⟨(R u1 Z207 1),Z1161,(R u98 Z2161 98),Z3585⟩,⟨(R u65 Z447 65),Z1341,Z2363,Z3958⟩,⟨Z650,(R u32 Z1513 32),Z2733,Z650⟩,⟨Z970,(R (R Z1904 u97 97) u103 103),Z2994,Z970⟩⟩,⟨⟨Z277,Z1211,(R u111 Z2209 111),Z3696⟩,⟨Z522,(R u32 Z1395 32),Z2525,(R (R Z4053 u39 39) u103 103)⟩,⟨Z701,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2783,Z701⟩,⟨Z1021,(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),Z2076,Z3223⟩,⟨(R (R Z352 u79 79) u103 103),Z1265,Z2269,Z3901⟩,⟨Z596,(R Z1441 u96 96),Z2653,Z4131⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1799,Z2904,(R (R (R Z827 u79 79) u96 96) u112 112)⟩⟩,⟨⟨Z174,(R u82 Z1121 82),(R u34 Z2125 34),Z3488⟩,⟨(R u1 Z411 1),(R u18 Z1305 18),Z2329,Z3934⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),(R Z2695 u114 114),Z618⟩,⟨Z950,(R u98 Z1841 98),Z2958,Z950⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1180 u95 95) u119 119),Z2172,Z3632⟩,⟨Z455,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2375,(R (R Z4022 u39 39) u103 103)⟩,⟨Z654,Z1525,(R (R Z2748 u119 119) u125 125),Z654⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),Z3001,(R u18 Z982 18)⟩⟩,⟨⟨Z287,Z1218,(R u48 Z2224 48),Z3726⟩,⟨(R u15 Z530 15),(R u32 Z1401 32),Z2594,Z4061⟩,⟨Z713,(R u34 Z1723 34),Z2793,Z713⟩,⟨(R Z1044 u17 17),Z2011,Z3111,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1088 18),(R Z2088 u33 33),(R (R Z3227 u125 125) u128 128)⟩,⟨Z388,Z1273,Z2276,Z3912⟩,⟨Z604,(R Z1446 u96 96),(R Z2670 u50 50),Z4157⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨Z185,Z1135,(R u34 Z2134 34),Z3496⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R u48 Z2333 48),Z3939⟩,⟨(R u15 Z622 15),Z1500,Z2700,(R u15 Z622 15)⟩,⟨Z961,(R (R Z1874 u33 33) u39 39),(R (R Z2964 u123 123) u125 125),Z961⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1187 32),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3641⟩,⟨Z498,Z1370,(R Z2379 u112 112),Z4039⟩,⟨(R Z667 u79 79),Z1535,Z2753,(R Z667 u79 79)⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z3010,(R u82 Z999 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1230 u96 96),(R u48 Z2235 48),Z3800⟩,⟨Z546,(R u32 Z1407 32),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z4104 u39 39) u103 103)⟩,⟨Z720,(R u98 Z1739 98),(R Z2801 u114 114),Z720⟩,⟨Z1053,(R u48 Z2029 48),(R (R Z3119 u123 123) u128 128),Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1064,(R (R Z2058 u103 103) u112 112),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z308 15),Z1236,Z2247,Z3849⟩,⟨(R Z559 u79 79),Z1423,(R (R Z2641 u119 119) u123 123),(R (R Z4112 u39 39) u103 103)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1768 u33 33) u39 39),Z2875,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1108 82),Z2106,Z3324⟩,⟨Z400,(R Z1285 u81 81),(R u111 Z2303 111),Z3917⟩,⟨Z610,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2681,Z4167⟩,⟨Z924,(R u98 Z1828 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z924⟩⟩,⟨⟨Z194,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2157 98),Z3559⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R u48 Z2345 48),Z3955⟩,⟨(R u15 Z633 15),Z1507,(R (R (R Z2722 u55 55) u61 61) u181 181),(R u15 Z633 15)⟩,⟨(R Z966 u81 81),Z1898,(R Z2989 u50 50),(R Z966 u81 81)⟩⟩,⟨⟨Z244,(R u32 Z1199 32),(R u111 Z2201 111),Z3668⟩,⟨(R u15 Z517 15),(R (R Z1392 u95 95) u123 123),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4047⟩,⟨(R (R Z695 u16 16) u142 142),(R Z1548 u96 96),(R Z2779 u50 50),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),Z3071,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1072 u81 81),Z2064,Z3220⟩,⟨Z329,(R Z1260 u17 17),Z2258,Z3895⟩,⟨(R (R Z588 u16 16) u140 140),Z1430,(R (R Z2646 u119 119) u123 123),Z4128⟩,⟨Z814,Z1792,(R (R (R Z2883 u55 55) u64 64) u184 184),Z814⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R Z2115 u97 97),Z3385⟩,⟨Z404,(R u18 Z1299 18),(R u111 Z2315 111),(R (R Z3928 u39 39) u103 103)⟩,⟨Z615,Z1479,Z2692,Z615⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),Z2946,(R Z940 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),(R u98 Z2163 98),Z3586⟩,⟨(R u65 Z449 65),Z1344,Z2364,Z3959⟩,⟨Z651,(R u32 Z1514 32),Z2736,Z651⟩,⟨(R u18 Z972 18),Z1905,Z2995,(R u18 Z972 18)⟩⟩,⟨⟨Z281,Z1212,(R u111 Z2214 111),Z3697⟩,⟨(R u15 Z524 15),Z1398,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4055⟩,⟨Z703,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2787,Z703⟩,⟨Z1023,(R u98 Z1949 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1081 18),Z2080,(R (R Z3224 u125 125) u128 128)⟩,⟨Z353,Z1267,(R Z2270 u112 112),Z3902⟩,⟨Z598,(R Z1442 u96 96),Z2655,Z4132⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),(R (R (R Z828 u79 79) u96 96) u112 112)⟩⟩,⟨⟨Z175,Z1126,(R u34 Z2128 34),Z3489⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u48 Z2330 48),Z3935⟩,⟨(R u15 Z619 15),(R (R Z1496 u95 95) u125 125),(R Z2696 u114 114),(R u15 Z619 15)⟩,⟨Z951,Z1850,(R (R Z2959 u123 123) u125 125),Z951⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1181 u95 95) u119 119),Z2179,Z3633⟩,⟨Z486,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2376 u112 112),Z4030⟩,⟨Z663,Z1532,(R (R Z2750 u119 119) u125 125),Z663⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z3003,(R u18 Z985 18)⟩⟩,⟨⟨Z288,Z1224,(R u48 Z2228 48),Z3732⟩,⟨(R u15 Z531 15),Z1403,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4063⟩,⟨Z716,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2794,Z716⟩,⟨(R Z1048 u17 17),(R u48 Z2025 48),Z3112,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1089 18),(R Z2089 u33 33),(R Z3229 u128 128)⟩,⟨Z391,Z1274,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3913⟩,⟨Z605,Z1447,(R Z2673 u50 50),Z4160⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R Z2911 u128 128),(R u82 Z910 82)⟩⟩,⟨⟨Z186,(R (R Z1150 u31 31) u151 151),(R u98 Z2145 98),Z3505⟩,⟨(R u1 Z424 1),(R u82 Z1323 82),(R u48 Z2341 48),Z3944⟩,⟨Z628,(R u32 Z1501 32),Z2706,Z628⟩,⟨Z962,(R (R Z1875 u33 33) u39 39),Z2965,Z962⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1190 32),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3644⟩,⟨(R Z509 u66 66),Z1375,(R u127 (R u111 Z2420 111) 127),Z4040⟩,⟨(R Z668 u79 79),Z1536,Z2755,(R Z668 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R Z3013 u114 114),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1232 u96 96),(R u48 Z2236 48),Z3816⟩,⟨Z547,(R u32 Z1411 32),Z2623,(R (R Z4108 u39 39) u103 103)⟩,⟨Z721,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2802 u114 114),Z721⟩,⟨Z1057,(R u48 Z2031 48),(R (R Z3120 u123 123) u128 128),Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1065,(R (R Z2059 u103 103) u112 112),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z314 15),Z1242,Z2252,Z3854⟩,⟨(R Z560 u79 79),Z1424,(R (R Z2642 u119 119) u123 123),(R (R Z4113 u39 39) u103 103)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1769 u33 33) u39 39),Z2878,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),Z2109,Z3325⟩,⟨Z401,(R Z1286 u81 81),(R u111 Z2304 111),Z3918⟩,⟨Z612,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2682,Z612⟩,⟨Z934,(R u98 Z1829 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z934⟩⟩,⟨⟨(R u1 Z205 1),Z1156,(R u98 Z2158 98),Z3560⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2361,Z3956⟩,⟨(R u15 Z634 15),Z1509,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u15 Z634 15)⟩,⟨(R Z967 u81 81),(R (R Z1900 u97 97) u103 103),(R Z2990 u50 50),(R Z967 u81 81)⟩⟩,⟨⟨Z275,(R u32 Z1200 32),(R u111 Z2203 111),Z3670⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),Z2488,Z4048⟩,⟨Z698,(R Z1552 u96 96),Z2781,Z698⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3087,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1074 u81 81),Z2067,Z3221⟩,⟨Z332,Z1262,Z2259,Z3896⟩,⟨(R (R Z590 u16 16) u140 140),Z1436,Z2647,Z4129⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z1794 u97 97) u103 103),(R (R (R Z2884 u55 55) u64 64) u184 184),(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨Z139,(R u82 Z1119 82),(R u34 Z2119 34),Z3445⟩,⟨Z405,(R u18 Z1302 18),(R u111 Z2317 111),Z3929⟩,⟨Z616,Z1490,Z2693,Z616⟩,⟨Z948,(R u98 Z1839 98),Z2947,Z948⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1177 u95 95) u119 119),Z2166,Z3602⟩,⟨(R u65 Z450 65),Z1349,Z2365,Z3960⟩,⟨Z652,(R u32 Z1515 32),Z2745,Z652⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2997,(R u18 Z974 18)⟩⟩,⟨⟨Z282,Z1214,(R Z2220 u123 123),Z3701⟩,⟨(R u15 Z525 15),(R u32 Z1399 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4059⟩,⟨Z707,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2788,Z707⟩,⟨Z1032,(R u98 Z1950 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨Z363,Z1268,(R Z2271 u112 112),(R (R Z3906 u39 39) u103 103)⟩,⟨Z600,(R Z1443 u96 96),Z2656,Z4153⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z176,Z1129,(R u34 Z2131 34),Z3493⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R u48 Z2331 48),Z3936⟩,⟨(R u15 Z620 15),(R (R Z1497 u95 95) u125 125),(R Z2697 u114 114),(R u15 Z620 15)⟩,⟨Z952,Z1852,(R (R Z2960 u123 123) u125 125),Z952⟩⟩,⟨⟨(R u65 Z227 65),Z1182,Z2185,Z3635⟩,⟨Z492,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2377 u112 112),Z4034⟩,⟨Z664,Z1533,(R Z2751 u125 125),Z664⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3004,(R u82 Z997 82)⟩⟩,⟨⟨Z289,Z1227,(R u48 Z2229 48),Z3756⟩,⟨Z541,Z1404,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4064⟩,⟨Z718,(R u98 Z1735 98),Z2795,Z718⟩,⟨Z1051,(R u48 Z2026 48),Z3113,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1094 18),Z2093,Z3317⟩,⟨Z393,Z1277,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3914⟩,⟨Z607,Z1455,Z2678,Z4161⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),Z2912,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3517⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),(R u48 Z2342 48),Z3945⟩,⟨(R u15 Z630 15),(R u32 Z1502 32),Z2707,(R u15 Z630 15)⟩,⟨Z963,Z1886,Z2966,Z963⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1191 32),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3651⟩,⟨(R Z510 u66 66),Z1381,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z4044⟩,⟨(R Z670 u79 79),Z1545,Z2767,(R Z670 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R Z3015 u114 114),(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R Z1233 u96 96),(R u48 Z2240 48),Z3817⟩,⟨Z548,(R u32 Z1412 32),Z2624,(R (R Z4109 u39 39) u103 103)⟩,⟨Z722,Z1746,(R Z2804 u114 114),Z722⟩,⟨Z1058,(R Z2034 u39 39),(R (R Z3122 u123 123) u128 128),Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1069,(R (R Z2061 u103 103) u112 112),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z317 15),Z1247,Z2253,Z3866⟩,⟨(R Z564 u79 79),Z1428,(R Z2643 u119 119),Z4122⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1780,(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),(R Z2112 u97 97),Z3327⟩,⟨Z402,(R u18 Z1290 18),(R u111 Z2306 111),Z3923⟩,⟨Z613,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2690,Z613⟩,⟨Z935,(R u98 Z1836 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z935⟩⟩,⟨⟨(R u1 Z206 1),Z1158,(R u98 Z2160 98),Z3582⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2362,Z3957⟩,⟨Z643,Z1510,Z2732,Z643⟩,⟨(R Z969 u81 81),(R (R Z1901 u97 97) u103 103),Z2992,(R Z969 u81 81)⟩⟩,⟨⟨Z276,(R u32 Z1202 32),(R u111 Z2207 111),Z3690⟩,⟨(R u15 Z519 15),Z1394,Z2499,Z4049⟩,⟨Z700,(R u32 Z1617 32),Z2782,Z700⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z3091,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,Z2070,Z3222⟩,⟨(R (R Z348 u79 79) u103 103),Z1264,Z2265,Z3900⟩,⟨Z595,Z1440,Z2652,Z4130⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z1795 u97 97) u103 103),Z2897,(R (R (R Z826 u79 79) u96 96) u112 112)⟩⟩,⟨⟨Z172,(R u82 Z1120 82),(R u34 Z2122 34),Z3446⟩,⟨(R u1 Z408 1),(R u18 Z1303 18),(R Z2327 u125 125),Z3930⟩,⟨Z617,(R Z1494 u95 95),(R Z2694 u114 114),Z617⟩,⟨Z949,(R u98 Z1840 98),Z2948,Z949⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1179 u95 95) u119 119),Z2170,Z3613⟩,⟨(R u65 Z452 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2374,Z4017⟩,⟨Z653,(R u32 Z1516 32),(R (R Z2747 u119 119) u125 125),Z653⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2998,(R u18 Z981 18)⟩⟩,⟨⟨Z283,Z1215,Z2223,Z3704⟩,⟨(R u15 Z529 15),(R u32 Z1400 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4060⟩,⟨Z709,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2789,Z709⟩,⟨Z1038,Z1955,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1087 18),(R Z2086 u33 33),(R (R Z3226 u125 125) u128 128)⟩,⟨Z384,Z1271,(R Z2275 u112 112),Z3908⟩,⟨Z603,(R Z1445 u96 96),Z2665,Z4154⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨Z184,Z1132,(R u34 Z2132 34),Z3495⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),(R u48 Z2332 48),Z3938⟩,⟨(R u15 Z621 15),(R (R Z1499 u95 95) u125 125),(R Z2699 u114 114),(R u15 Z621 15)⟩,⟨Z960,Z1872,(R (R Z2961 u123 123) u125 125),Z960⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1184 32),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3639⟩,⟨Z497,Z1369,(R Z2378 u112 112),(R (R Z4038 u39 39) u103 103)⟩,⟨(R Z666 u79 79),Z1534,(R (R Z2752 u119 119) u125 125),(R Z666 u79 79)⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z3007,(R u82 Z998 82)⟩⟩,⟨⟨Z293,(R Z1229 u96 96),(R u48 Z2230 48),Z3799⟩,⟨Z542,(R u32 Z1406 32),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z4103 u39 39) u103 103)⟩,⟨Z719,(R u98 Z1736 98),Z2799,Z719⟩,⟨Z1052,(R u48 Z2028 48),(R (R Z3118 u123 123) u128 128),Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1103 82),Z2096,Z3318⟩,⟨Z396,Z1280,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3915⟩,⟨Z608,(R (R Z1468 u31 31) u157 157),Z2679,Z4163⟩,⟨Z917,(R u98 Z1826 98),Z2920,Z917⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3521⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R u48 Z2343 48),(R (R Z3949 u39 39) u103 103)⟩,⟨(R u15 Z631 15),(R u32 Z1503 32),Z2710,(R u15 Z631 15)⟩,⟨(R Z964 u81 81),Z1887,Z2971,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1196 32),(R u111 Z2197 111),Z3665⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4045⟩,⟨Z671,Z1546,Z2768,Z671⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R Z3016 u114 114),(R u82 Z1008 82)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1234 u96 96),(R u48 Z2241 48),Z3823⟩,⟨Z554,(R u32 Z1413 32),Z2630,(R (R Z4110 u39 39) u103 103)⟩,⟨Z723,Z1754,(R Z2805 u114 114),Z723⟩,⟨Z1059,Z2053,(R Z3123 u128 128),Z1059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

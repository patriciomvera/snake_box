import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1872136 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 120410416439435) (lf 3383707) (lf 9518817198302440800262)) (node (lf 119309428072601) (lf 120960977617050) (lf 1597626) (lf 119309428072601)) (node (lf 12416524455) (lf 15772442795) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297257) (lf 3350935) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13355901063) (lf 120410953392339) (lf 117658213859356) (lf 13355901063)) (node (lf 8043618171440365453450) (lf 14832738461) (lf 1876163) (lf 8043618171440365453450)) (node (lf 12684992683) (lf 1892559) (lf 12684992683) (lf 12684992683)) (node (lf 8389107741) (lf 3293509) (lf 8389107741) (lf 8389107741))) (node (node (lf 11745222791) (lf 1540279456911474710) (lf 15436374118) (lf 11745222791)) (node (lf 1319069) (lf 827491) (lf 138552290541646) (lf 1319069)) (node (lf 1466419) (lf 134156727763122) (lf 1466419) (lf 1466419)) (node (lf 1646787) (lf 3490139) (lf 1646787) (lf 1646787))) (node (node (lf 47830433718291) (lf 14564384921) (lf 15704899690) (lf 47830433718291)) (node (lf 1876141) (lf 15503777959) (lf 16108003440) (lf 1876141)) (node (lf 16443187381) (lf 136905641238713) (lf 16443187381) (lf 16443187381)) (node (lf 118211393151111) (lf 3457393) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1597575) (lf 8634058123378647646346) (lf 13087473688) (lf 1597575)) (node (lf 10537361555) (lf 68725718605909) (lf 1876154) (lf 10537361555)) (node (lf 15637881001) (lf 139104396091627) (lf 15637881001) (lf 15637881001)) (node (lf 1116994424628641944) (lf 3383707) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 1138699) (lf 133605361344659) (lf 131951865233436) (lf 1138699)) (node (lf 121508719763613) (lf 9298154428528259072156) (lf 16107724912) (lf 121508719763613)) (node (lf 15906349229) (lf 1974385) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021021) (lf 3457359) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10134659219) (lf 119311441748119) (lf 16644333688) (lf 10134659219)) (node (lf 417827) (lf 1941733) (lf 128657222615126) (lf 417827)) (node (lf 102816619585683) (lf 68727597867061) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745101) (lf 3342691) (lf 1745101) (lf 1745101))) (node (node (lf 14429659287) (lf 16711885001) (lf 16912859260) (lf 14429659287)) (node (lf 100617059377319) (lf 66528037642281) (lf 131956831289446) (lf 100617059377319)) (node (lf 101717107957911) (lf 136905573990584) (lf 101717107957911) (lf 101717107957911)) (node (lf 8486466154191170060422) (lf 3424627) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 1335443) (lf 15906611405) (lf 133051108442136) (lf 1335443)) (node (lf 102814874558603) (lf 68725718605853) (lf 16241868914) (lf 102814874558603)) (node (lf 129205167038635) (lf 8855504637150434525356) (lf 129205167038635) (lf 129205167038635)) (node (lf 102816351084699) (lf 3326245) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11476787339) (lf 14564368595) (lf 1491107) (lf 11476787339)) (node (lf 10805797007) (lf 1769632) (lf 117661569302606) (lf 10805797007)) (node (lf 96218744414351) (lf 1666395641519816786) (lf 96218744414351) (lf 96218744414351)) (node (lf 21475328056) (lf 3424599) (lf 21475328056) (lf 21475328056))) (node (node (lf 12013756563) (lf 118761685827734) (lf 1425475) (lf 12013756563)) (node (lf 1466531) (lf 1612345848116297766) (lf 15369715802) (lf 1466531)) (node (lf 6863008549520194945170) (lf 9298276040563618513076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630279) (lf 3457383) (lf 1630279) (lf 1630279))) (node (node (lf 118209782145171) (lf 1558296054712647754) (lf 14362787926) (lf 118209782145171)) (node (lf 100617059360903) (lf 136904835915945) (lf 131957099724906) (lf 100617059360903)) (node (lf 101167352135830) (lf 1711436585662906428) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638143177) (lf 3424633) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 10134610055) (lf 113813011087502) (lf 12483526684) (lf 10134610055)) (node (lf 14698111115) (lf 14832853149) (lf 13826023502) (lf 14698111115)) (node (lf 8633859947400709554314) (lf 1974447) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103366643761306) (lf 3440961) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 16443449557) (lf 13825761358) (lf 13624500363)) (node (lf 10738679950) (lf 133606435250403) (lf 128656685744206) (lf 10738679950)) (node (lf 792729753094504590) (lf 134706483716307) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1663171) (lf 3359067) (lf 1663171) (lf 1663171))) (node (node (lf 46731190542357) (lf 14564384981) (lf 14631157850) (lf 46731190542357)) (node (lf 1417385) (lf 15638257863) (lf 133055537627226) (lf 1417385)) (node (lf 12416622771) (lf 1693419988130267192) (lf 12416622771) (lf 12416622771)) (node (lf 113812943986823) (lf 3391851) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 118209782145159) (lf 121510733439131) (lf 15704965226) (lf 118209782145159)) (node (lf 8486285992611741450374) (lf 8855486620552901755048) (lf 136355548954736) (lf 8486285992611741450374)) (node (lf 8120639513) (lf 139104597409980) (lf 8120639513) (lf 8120639513)) (node (lf 58829979639883) (lf 3391869) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1138823) (lf 129207314768011) (lf 85772107743256) (lf 1138823)) (node (lf 972865490711134356) (lf 120960977551514) (lf 13825949774) (lf 972865490711134356)) (node (lf 15637749927) (lf 1062978719843958954) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297241) (lf 3449251) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13356032135) (lf 133605361377491) (lf 10469810204) (lf 13356032135)) (node (lf 10478164998020038606868) (lf 16980353181) (lf 15436636262) (lf 10478164998020038606868)) (node (lf 15906218155) (lf 1892527) (lf 15906218155) (lf 15906218155)) (node (lf 139100906021045) (lf 3359055) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13892706439) (lf 1540279456911376406) (lf 15704809578) (lf 13892706439)) (node (lf 1319065) (lf 958565) (lf 119861129461846) (lf 1319065)) (node (lf 1378130076700524562) (lf 133605831098546) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1745091) (lf 3539291) (lf 1745091) (lf 1745091))) (node (node (lf 10268893331) (lf 136903762043081) (lf 16107552880) (lf 10268893331)) (node (lf 1876149) (lf 1044962122311188646) (lf 16242221170) (lf 1876149)) (node (lf 12685058197) (lf 136905641107641) (lf 12685058197) (lf 12685058197)) (node (lf 127008023044231) (lf 3482023) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1204363) (lf 7315497035) (lf 113259898847256) (lf 1204363)) (node (lf 10537361547) (lf 51133398294557) (lf 15436562534) (lf 10537361547)) (node (lf 1400875) (lf 139104127639725) (lf 1400875) (lf 1400875)) (node (lf 1116994424494424216) (lf 3522841) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 9597722763) (lf 8043744303020015894674) (lf 133051376877596) (lf 9597722763)) (node (lf 8117288054694580748428) (lf 14832836769) (lf 16241942642) (lf 8117288054694580748428)) (node (lf 8707709976289488486540) (lf 202317723697256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 139100905906333) (lf 3490127) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10403111059) (lf 119311441649815) (lf 16912769148) (lf 10403111059)) (node (lf 811043) (lf 2007269) (lf 131955757547606) (lf 811043)) (node (lf 133603213631667) (lf 139104933028083) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876173) (lf 3359079) (lf 1876173) (lf 1876173))) (node (node (lf 100615582834823) (lf 14564270233) (lf 1523894) (lf 100615582834823)) (node (lf 96218610196615) (lf 13282196226605860028456) (lf 133056342933606) (lf 96218610196615)) (node (lf 101717107859607) (lf 136904768684216) (lf 101717107859607) (lf 101717107859607)) (node (lf 8486466157489704943750) (lf 3506547) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 1597587) (lf 1695823) (lf 10940022812) (lf 1597587)) (node (lf 12550627475) (lf 14832853205) (lf 16644522104) (lf 12550627475)) (node (lf 102816082649227) (lf 1974507) (lf 102816082649227) (lf 102816082649227)) (node (lf 846779546229620890) (lf 3162419) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13624270987) (lf 14832804051) (lf 1523875) (lf 13624270987)) (node (lf 10805764239) (lf 1859683) (lf 119860592590926) (lf 10805764239)) (node (lf 11745452199) (lf 1666395641519816754) (lf 11745452199) (lf 11745452199)) (node (lf 614467) (lf 3473751) (lf 614467) (lf 614467))) (node (node (lf 14161240211) (lf 118211594469526) (lf 1597614) (lf 14161240211)) (node (lf 1859747) (lf 1612345848116068390) (lf 126458467762266) (lf 1859747)) (node (lf 8929043885775664726162) (lf 9150688575524852891828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 56630687948871) (lf 3506535) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12282159239) (lf 1558296054712647706) (lf 14631223386) (lf 12282159239)) (node (lf 127005875364007) (lf 136905372803273) (lf 133056611369066) (lf 127005875364007)) (node (lf 101167352037526) (lf 1711436585126035516) (lf 101167352037526) (lf 101167352037526)) (node (lf 127557845983430) (lf 3449251) (lf 127557845983430) (lf 127557845983430)))) (node (node (node (lf 11208351879) (lf 925775) (lf 10469531676) (lf 11208351879)) (node (lf 14698373275) (lf 16980353237) (lf 14362894422) (lf 14698373275)) (node (lf 8633913990596238000266) (lf 1925351) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102816283967642) (lf 3522881) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 112160656171146) (lf 16443482325) (lf 14362632278) (lf 112160656171146)) (node (lf 10738647182) (lf 8634112179769926238370) (lf 131955220676686) (lf 10738647182)) (node (lf 132503030849709) (lf 134706483585203) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 3391835) (lf 1728707) (lf 1728707))) (node (node (lf 954862087250813074) (lf 136903762043093) (lf 1425509) (lf 954862087250813074)) (node (lf 1482921) (lf 15638257831) (lf 138553095848026) (lf 1482921)) (node (lf 12685058227) (lf 1693419988130136120) (lf 12685058227) (lf 12685058227)) (node (lf 127008023060679) (lf 3457387) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 48929945346069) (lf 121510733373595) (lf 16107618416) (lf 48929945346069)) (node (lf 3825541159) (lf 1630362445917470794) (lf 138554572243056) (lf 3825541159)) (node (lf 101717107974297) (lf 139104597278908) (lf 101717107974297) (lf 101717107974297)) (node (lf 50033081278475) (lf 3416479) (lf 50033081278475) (lf 50033081278475))))) (node (node (node (node (lf 1204359) (lf 8043708269824413548682) (lf 10939990040) (lf 1204359)) (node (lf 1269787) (lf 120410617757850) (lf 14362820694) (lf 1269787)) (node (lf 12416589993) (lf 1941613) (lf 12416589993) (lf 12416589993)) (node (lf 833265998702641304) (lf 3482023) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 891803995751956615) (lf 120410953375891) (lf 126454307012636) (lf 891803995751956615)) (node (lf 1279072875734867994) (lf 139103053717661) (lf 15705071722) (lf 1279072875734867994)) (node (lf 12685025453) (lf 1695919) (lf 12685025453) (lf 12685025453)) (node (lf 103916399599773) (lf 3408207) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 13892968591) (lf 1540278906820018198) (lf 16107462768) (lf 13892968591)) (node (lf 10805813401) (lf 1876195) (lf 15369683030) (lf 10805813401)) (node (lf 102816619602099) (lf 2007157) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679561) (lf 3318163) (lf 1679561) (lf 1679561))) (node (node (lf 10268893319) (lf 16711885013) (lf 16241770610) (lf 10268893319)) (node (lf 1026919682631073954) (lf 1908841) (lf 16913309820) (lf 1026919682631073954)) (node (lf 16443220149) (lf 136905574121688) (lf 16443220149) (lf 16443220149)) (node (lf 7896134315035445444742) (lf 3359091) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 1335435) (lf 14832738507) (lf 126454038577176) (lf 1335435)) (node (lf 12550643867) (lf 68725718605901) (lf 15704997994) (lf 12550643867)) (node (lf 102816082665643) (lf 139104396091565) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399648939) (lf 3522845) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403029131) (lf 8929188018558074372242) (lf 1425443) (lf 10403029131)) (node (lf 8117414157133615939724) (lf 1802456) (lf 16644595832) (lf 8117414157133615939724)) (node (lf 11879702695) (lf 132506990739632) (lf 11879702695) (lf 11879702695)) (node (lf 851282596235411612) (lf 3359063) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 12013723795) (lf 118761685926086) (lf 1491118) (lf 12013723795)) (node (lf 1368227) (lf 1892455) (lf 133055269191766) (lf 1368227)) (node (lf 133602945163411) (lf 136905641320629) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876181) (lf 3408231) (lf 1876181) (lf 1876181))) (node (node (lf 12282159251) (lf 9150562459341049888920) (lf 1597622) (lf 12282159251)) (node (lf 100616656707719) (lf 136905372803303) (lf 136354877866086) (lf 100616656707719)) (node (lf 100617327796375) (lf 2072701) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270279) (lf 3539315) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 873787397950750854) (lf 183623744045126) (lf 11678220316) (lf 873787397950750854)) (node (lf 14698111123) (lf 14832853197) (lf 16912957564) (lf 14698111123)) (node (lf 129205167022219) (lf 1974503) (lf 129205167022219) (lf 129205167022219)) (node (lf 103366643826858) (lf 3375425) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11476885643) (lf 16443416787) (lf 1597475) (lf 11476885643)) (node (lf 10403111055) (lf 63229100089443) (lf 15369617486) (lf 10403111055)) (node (lf 11745452175) (lf 1666395641519685682) (lf 11745452175) (lf 11745452175)) (node (lf 811075) (lf 3490135) (lf 811075) (lf 811075))) (node (node (lf 14161436819) (lf 1777753) (lf 13825851470) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 1612345298024710182) (lf 128657491050586) (lf 10773348927599370633250)) (node (lf 8929061900174174208146) (lf 9298262528114529304756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211393167559) (lf 3309929) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14429642887) (lf 1558296054712582170) (lf 1876150) (lf 14429642887)) (node (lf 127005875298439) (lf 136905372803241) (lf 138554169589866) (lf 127005875298439)) (node (lf 100617260679318) (lf 139104664395965) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663051) (lf 3187075) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13355835527) (lf 1728595) (lf 13087506460) (lf 13355835527)) (node (lf 120409073868947) (lf 14832803997) (lf 14631329882) (lf 120409073868947)) (node (lf 7315234859) (lf 1925327) (lf 7315234859) (lf 7315234859)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349))) (node (node (lf 11745222795) (lf 1761367) (lf 14631067738) (lf 11745222795)) (node (lf 10335993998) (lf 8929260084949279064226) (lf 133054732320846) (lf 10335993998)) (node (lf 131953275027628) (lf 134156727894226) (lf 131953275027628) (lf 131953275027628)) (node (lf 1859779) (lf 3440987) (lf 1859779) (lf 1859779))) (node (node (lf 954862087519248530) (lf 14564384969) (lf 1876142) (lf 954862087519248530)) (node (lf 1876137) (lf 15504007367) (lf 15436914790) (lf 1876137)) (node (lf 16443154611) (lf 1693419987324829752) (lf 16443154611) (lf 16443154611)) (node (lf 118210990497927) (lf 3506539) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 10330573028832560988180) (lf 120960977617098) (lf 16241836146) (lf 10330573028832560988180)) (node (lf 7046766631) (lf 1630362445917274154) (lf 136355683172466) (lf 7046766631)) (node (lf 136901614297269) (lf 139104060407996) (lf 136901614297269) (lf 136901614297269)) (node (lf 129207314784459) (lf 3441021) (lf 129207314784459) (lf 129207314784459))))) (node (node (node (node (lf 1335431) (lf 8634004080183119200394) (lf 11678187544) (lf 1335431)) (node (lf 50029725442067) (lf 1810525) (lf 14631256154) (lf 50029725442067)) (node (lf 15637815465) (lf 68727060930667) (lf 15637815465) (lf 15637815465)) (node (lf 1116994424628740248) (lf 3547567) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 204807) (lf 133605092909203) (lf 128653330300956) (lf 204807)) (node (lf 121508719730843) (lf 139103053652125) (lf 16107044931) (lf 121508719730843)) (node (lf 15906250925) (lf 1080992568866095278) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021037) (lf 3440975) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 927837190347636870) (lf 119311441748167) (lf 16241680498) (lf 927837190347636870)) (node (lf 1335331) (lf 1908965) (lf 126458199326806) (lf 1335331)) (node (lf 133603213615283) (lf 68727597867123) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745097) (lf 3514795) (lf 1745097) (lf 1745097))) (node (node (lf 12282175639) (lf 14564368537) (lf 16644423800) (lf 12282175639)) (node (lf 1368103) (lf 66528037642343) (lf 128658296356966) (lf 1368103)) (node (lf 101717107957927) (lf 136905574121656) (lf 101717107957927) (lf 101717107957927)) (node (lf 8486430125394151096454) (lf 3391859) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 1597579) (lf 15906480331) (lf 131951596797976) (lf 1597579)) (node (lf 102814874558611) (lf 51133398229021) (lf 16107651184) (lf 102814874558611)) (node (lf 102815948431499) (lf 139104127393965) (lf 102815948431499) (lf 102815948431499)) (node (lf 103916399648923) (lf 3178789) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10403045515) (lf 8929206032956583854226) (lf 1425571) (lf 10403045515)) (node (lf 10805797015) (lf 1802400) (lf 16913031292) (lf 10805797015)) (node (lf 11879702671) (lf 1990771) (lf 11879702671) (lf 11879702671)) (node (lf 1135011022027194524) (lf 3408215) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 14161207443) (lf 118761685926038) (lf 1523886) (lf 14161207443)) (node (lf 1400995) (lf 1612345848116297798) (lf 138552827412566) (lf 1400995)) (node (lf 133603213598867) (lf 139104664576181) (lf 133603213598867) (lf 133603213598867)) (node (lf 1026937276964864194) (lf 3424615) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 14429642899) (lf 1794139) (lf 13825917006) (lf 14429642899)) (node (lf 127005875314855) (lf 136904835915977) (lf 138553901154406) (lf 127005875314855)) (node (lf 101167352135846) (lf 1711436585663037532) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638012103) (lf 3375481) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1105927) (lf 13893165199) (lf 12215091228) (lf 1105927)) (node (lf 12550627467) (lf 16980353243) (lf 13825065027) (lf 12550627467)) (node (lf 8633913991695816810658) (lf 1974479) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103366643826842) (lf 3408193) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 13624369291) (lf 14832836821) (lf 1597603) (lf 13624369291)) (node (lf 10738679958) (lf 106994141352965631956762658) (lf 126457662455886) (lf 10738679958)) (node (lf 11745419407) (lf 1666395090623021106) (lf 11745419407) (lf 11745419407)) (node (lf 1630403) (lf 3539287) (lf 1630403) (lf 1630403))) (node (node (lf 15944596496403) (lf 66526426882073) (lf 14362722390) (lf 15944596496403)) (node (lf 1417379) (lf 15638257891) (lf 131956025983066) (lf 1417379)) (node (lf 7852171315) (lf 9298276040562678857908) (lf 7852171315) (lf 7852171315)) (node (lf 127007486189767) (lf 3359083) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 14429905047) (lf 1558295504352788506) (lf 15436529766) (lf 14429905047)) (node (lf 6715398561535624495238) (lf 136904835670185) (lf 133057014022256) (lf 6715398561535624495238)) (node (lf 1515577) (lf 139104597410012) (lf 1515577) (lf 1515577)) (node (lf 50033081294923) (lf 3375485) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 11208417415) (lf 63228026216531) (lf 113260167282716) (lf 11208417415)) (node (lf 120409073868939) (lf 16980353229) (lf 1597541) (lf 120409073868939)) (node (lf 11879686315) (lf 1925295) (lf 11879686315) (lf 11879686315)) (node (lf 8389107757) (lf 3178821) (lf 8389107757) (lf 8389107757))) (node (node (lf 13892706443) (lf 1540279456911474758) (lf 1335397) (lf 13892706443)) (node (lf 10805813401) (lf 8929278099347788546210) (lf 136353267253326) (lf 10805813401)) (node (lf 131953275027624) (lf 134156727894194) (lf 131953275027624) (lf 131953275027624)) (node (lf 1459221260487196738) (lf 3473755) (lf 1459221260487196738) (lf 1459221260487196738))) (node (node (lf 1237015) (lf 16711885015) (lf 15436464230) (lf 1237015)) (node (lf 1482925) (lf 15504007335) (lf 15705350250) (lf 1482925)) (node (lf 12685090997) (lf 136905641238745) (lf 12685090997) (lf 12685090997)) (node (lf 127008023109831) (lf 3539307) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 101715631349911) (lf 990912328639266970) (lf 16912924796) (lf 101715631349911)) (node (lf 7046897705) (lf 1630361895557480490) (lf 138554706460786) (lf 7046897705)) (node (lf 101717107875993) (lf 3162371) (lf 101717107875993) (lf 101717107875993)) (node (lf 120410282221707) (lf 3539325) (lf 120410282221707) (lf 120410282221707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a1e5c4010795 0xfcc1f84387870e 0x14061e583ee8737 0xb541e8c38507a1) (w 0x141608081708a07 0x52283c14b0329 0xe4a0a7c0d1029e 0x1dc05e439387ea)) (q (w 0x142e0b083568a13 0x542174c2e90655 0x48c1bc415182b2 0x9ac158450d8242) (w 0x1a603480ba8a1f 0x144624d843b0029 0x11b4218803d0029 0xf8c1d44513889a))) (q (q (w 0xeae1e383aa8a2b 0x5228bc4010771 0xfda21ec49d087a 0x12bc00a45198a2e) (w 0x10cc00a444b8896 0xa7c15744338902 0xac41358267039e 0xa7c14d81ce8a37)) (q (w 0xb2c0d683788a3b 0x6b607080e30592 0x147e0dc81bb04f9 0x148616482cb06ed) (w 0xeb2291c3f30761 0x10c400a43ad8802 0xfec1fc443188da 0x131421d80e487f3)))) (q (q (q (w 0xb2416583788877 0x3541c08390898b 0xe4601e80b88703 0x14960498063016d) (w 0xcfa293c34b06d1 0xc40cd45298596 0x14b604d80bc8a57 0x14be01f803d08a9)) (q (w 0x14c606680d102e9 0x26c04b80930879 0x25c01e80bc8a67 0x6dc0dd82528a6b) (w 0x25c04984308a6f 0x14ee02280bc8a73 0xeea1d1c4010745 0x14f61d783bb87f6))) (q (q (w 0xd2c1b2453f84e6 0x7a60db81e88a83 0x150e275821f09a5 0x151620a81a108d1) (w 0x10be21784530029 0x14dc298c5310029 0x126421c80148a8f 0xb14165833c8873)) (q (w 0x3e606680f88a93 0x152e16382cb06cd 0xf5a1c2c38507c1 0x36c0c343d78802) (w 0xfcc1f441878312 0xf8620083e48313 0xd721f2c149032d 0xe0c1fe43e987de))))) (q (q (q (q (w 0x65a1c1c3f106e2 0x4621f8c15902be 0x10060cb819b0242 0xf9a1bfc3f506fd) (w 0xfec1e643f587f6 0xcdc16a83e787ce 0x153e04d82808a9b 0xaf22a8c34706e1)) (q (w 0xd7215ec0d3058a 0x8e41a9455385ce 0x155e1f183da8aab 0xdf41bb816506a5) (w 0xf661fd83d88ab3 0x66a1fdc2350459 0x8ec1be455b8136 0x6e40dd82848abb))) (q (q (w 0x10c022842e8abf 0x66c06784008ac3 0x158e18383728803 0x93c0ea8259039d) (w 0x8cc156456584a6 0xfcc1e745678462 0x141628280f8879f 0x73a123c2470559)) (q (w 0x8c1294569852a 0x8dc0e7456b803e 0x6c01182188adb 0x15c601182508adf) (w 0x15ce12c825d039d 0x73a2bac1e104a5 0x3640c5457784d2 0x15ee10682808af3)))) (q (q (q (w 0xd941b5816106a9 0x15a614985688afb 0x15fe1a3825706b5 0x4f609f80d90279) (w 0xbe209fc1590309 0x16061b283690212 0x522c1c50502e9 0xdca202c409080a)) (q (w 0xe7a1c4c38907ee 0x60df800106fe 0x1f402c8057004e 0xc8c18f82ba804f) (w 0xdd40b2835680b3 0xd94165857c80fb 0xe7e0a5817486ff 0x6ba204c14b0335))) (q (q (w 0xaea2bec37502ca 0x7b40f242bb858a 0x161610d846283cb 0xc74189858788aa) (w 0x162e11d833c8b13 0xdea2c6c0c30a49 0x98c1b2458f852e 0x4241b442f785ee)) (q (w 0x15ec142459186ca 0x164e0a583428af7 0x60fb81fb0001 0x81a0fbc25f049d) (w 0x1656140827d006e 0x165e0ae833b06a5 0xee22ccc09b032d 0xbea1c4c2710712)))))) (q (q (q (q (q (w 0x99c0e743b9860e 0x9942bb426b84d6 0xf6c1f183be8aef 0x6521edc2ff04e2) (w 0x94a2cdc15d02ca 0x52c19f459d83be 0xfcc1d382148b3f 0x45420443b18762)) (q (w 0x168601f80bc87e7 0xab21dac3c70769 0x8522d1c2390476 0x93a1d4c3e30752) (w 0x2da1f1c24d0042 0x79c12645a58186 0x97c15645a787c6 0x16ae00f80f88b53))) (q (q (w 0x11522d6c16f02e2 0x36c2d545af8436 0xab206dc16f02e2 0xc742d745ab8422) (w 0x16ce17382ce8b63 0xd922dac165032d 0x8d41b245b785da 0x16ee1b181708b73)) (q (w 0x16f615682a10a89 0x6fa081c10305f1 0x5e420341bf8742 0xd0c0ae83568743) (w 0x3f417545bf867a 0x169a07ec2cf05aa 0xf1c1e042eb84be 0xf1e04f82848783)))) (q (q (q (w 0x1706227814b0899 0x113a2e1c0770899 0x95415845c58136 0x77e0ef824c8b8f) (w 0xaf22e4c0ed02e9 0x34c15d42bd837a 0x55606881548577 0x8aa07bc0cd01ed)) (q (w 0xb2c1a9422b8376 0xd56165835486a7 0x7aa15fc0d3057d 0x3440a941eb836e) (w 0x8be0dd822e82a7 0x46a08bc0cf022d 0x33c08c411b819e 0x8160dc82048233))) (q (q (w 0x79a116c1bb0459 0xb2c1a841e7836e 0x142e165850a86a3 0x8221abc2cb06ad) (w 0xb2418842098372 0x81e0dc82068623 0x54217cc2c705f1 0xfc2b0415181a2)) (q (w 0xfee0dd83fa8ac3 0x1622aac2cb0aa9 0x6dc0f2405981a6 0x165e165859683cb) (w 0x50a03ec23b00f9 0x32c15b40c98192 0xade29b85648287 0x352000c1b30001))))) (q (q (q (q (w 0xe741c540d5871e 0xe2e1ce838c8367 0x520dfc3c5037d 0x34c00a40cd819a) (w 0x31e063801481a7 0x52067c0cf0029 0x35c00a40d181a2 0xe3621f801481af)) (q (w 0x521c7c4410029 0x111400a439d888e 0x104e2098014878b 0x5221fc4490029) (w 0x1c07240158886 0x3600680e4800f 0x392008c01101c9 0x6d40a140e5886e))) (q (q (w 0x6f415d41438582 0xafe16282be836b 0x165a02cc2c500b1 0xb2c03e42c1846a) (w 0x34e0de80d280fb 0xe32063c435018d 0x1284072438d893e 0xe3e251838e81cb)) (q (w 0xf121cec4ab0739 0x107420943c58952 0x1076256843e8827 0xe9200ac4a50029) (w 0x5a40a844358776 0x114c15d833c886f 0x11740e785a30b12 0x11740e7856708a6)))) (q (q (q (w 0x740f3443f88a6 0xaec2e0833e8883 0x342221c58908a6 0xaba222c00d000e) (w 0xc5c22a4447850e 0xaec2e083428893 0x15962c4849f88a6 0x37c2cbc0350231)) (q (w 0x1f41ab8197032a 0x13c2c145a38a3a 0x4840d745cb800a 0x21420481970b9b) (w 0xfdc2de83708b9f 0xd342e782730a2e 0xa8428e85a308d2 0x113c22682ad050e))) (q (q (w 0xd1422c845d08a6 0x15940e4833b043a 0x16f62c4843f0886 0x117422985a3089d) (w 0x584080818a8b47 0x9b4124817102ea 0x168c157844d0186 0x2c02984008b47)) (q (w 0x97c115844f0b9f 0x7242c485bd0b46 0x110c2b2833b087e 0x26c0ff82828887) (w 0x5c400f842f0acb 0x30c136836302de 0xabc156844f089a 0x114c15d85c1067e))))))) (q (q (q (q (q (q (w 0x10fc14a81c90b12 0x127c22182290446 0x8cc2c542298b12 0xcfc11a83428577) (w 0xea61d483be887f 0x1152221c53d04ed 0x4a418841df83be 0x1b4069449f86f6)) (q (w 0xc542c3458980e6 0x8aa114c2290642 0x58c02d458b809e 0x2dc05580ad0092) (w 0x16e01881188093 0x2ae0fc832108a9 0x340088007085d 0x58e10e8340815b))) (q (q (w 0x9c22d1c1e304a5 0xe841ac4435886a 0xdc41fe839b0186 0x8dc14382b10a8a) (w 0x8a42328347053a 0x11740e7829b08d2 0x117c23182e708a6 0xad4189846086b3)) (q (w 0x170c15b43a18662 0xe8410f84570b4e 0x15141b883f707c2 0x8a423283470466) (w 0xa6c234829d08be 0xd64143829308b2 0x11740e7823708ce 0x146413842b788a6)))) (q (q (q (w 0x115418381f906de 0xd6618d832108c2 0x87c10d81df08ad 0xa1c234834706b2) (w 0x118c114846508ce 0xa4c22c8233046e 0x114c22e81cf0536 0x77e15b8315056e)) (q (w 0x73c11d82370b01 0xade0ef845308ba 0xd6618381f90711 0xc6c190846108aa) (w 0xe86234821f0a8a 0xe8422b82d90499 0x8dc14382b706ca 0xa7411d82330536))) (q (q (w 0x11740e7829308b2 0x77c114846508a6 0xf041e942b788c6 0x7e40e982cf04e2) (w 0x118422a82b5059f 0xe8610f8313062e 0xe8422b831705d5 0x8a4232836505ca)) (q (w 0xa4c22c8233050e 0x8dc15b85b708be 0x114c22e81cf0476 0xe1c0d841df83be) (w 0xab2149c3ff046f 0x1b421742b783be 0x77c15743a180e6 0x6841c1835a87c3))))) (q (q (q (q (w 0x117a1adc3470522 0xe6418d839b0aa6 0x67409481b10622 0xd6c234837b06ee) (w 0x118c060841502f2 0x99c11c840707c2 0x11740e782b704aa 0x119423381df08a6)) (q (w 0xd6c20a42678452 0x95c0bc80c10707 0xeca1ccc0c3080e 0xad411f82fb0aae) (w 0x112410f81f903a6 0xc24230831508be 0xe642348377060a 0x954114846503be))) (q (q (w 0xadc12c84570472 0xf84229845d039e 0xa02133c46704ce 0x73c15682310b8a) (w 0x11640ef845308ba 0x30c03441df84ce 0x6030800080d3 0x11740e78265056d)) (q (w 0xdda030c1df08a6 0x1542e541df893e 0xade0c483bc84cf 0x2b217dc01d04a5) (w 0xa9c0e740ad88ba 0x13c11742a5854a 0xcfa1ccc251049a 0x83c103434f869e)))) (q (q (q (w 0x1e42d1439b8066 0xff60ed824c87c3 0xffe0cd81a70231 0x36e1ab850b01b5) (w 0x112608a80910331 0x8fa24fc05102e1 0x304158455383a6 0x16de02a85ce8b47)) (q (w 0x14c2dec2070505 0x172e2ca822d0016 0x2b22e7c14b02dd 0x77412845d1834e) (w 0x5cc0ac81548ba7 0x74c10a415582ea 0x98c12d81ce8bab 0x4040b580f684b7))) (q (q (w 0x3de12882e3003e 0x5ae18581a706f9 0x6540cc805102a5 0x175e18d82bc82a7) (w 0xda22ecc14902e9 0x5941aa45db82fa 0x177e0c0836a8bbb 0x72403045e185e2)) (q (w 0xc4c2c245e3838e 0x179e01081e48bcb 0xcfa2a9c21f0aa5 0xd342ed45bb8b76) (w 0x4a6094837a8bb7 0x6622f4c14b032d 0xc341bc45eb8136 0x17460af85d08bdb)))))) (q (q (q (q (q (w 0x9422d6c14b0b59 0x17be1b281ef00ee 0x17c61138071049d 0x7ca2f9c231045d) (w 0xed41f545f585de 0x17e60e483108bef 0x8fa2fdc21f0481 0x1b405b45fd843e)) (q (w 0x9c429e82448bff 0xabc134851c8c03 0x49c1bc46038562 0x181e11c83548c0b) (w 0x332304c0670175 0x662305c01f009e 0x86c23d460d8226 0x184610d846e8c1f))) (q (q (w 0x11fa309c035019d 0x4540cd46158342 0xa8414e81ce8c2f 0x186e04d82848c33) (w 0x11d4008800d0861 0xa7c30a84168c3b 0x1c30e44178542 0x17f410f853e8c2b)) (q (w 0x187606080b88a7f 0x8c42c5461f811a 0xfa61d683e88b17 0x154a1d1c3a30429) (w 0x154a310c1d30762 0x8fa221c21f0886 0x185211fc2770a7a 0x1404169447588ea)))) (q (q (q (w 0x14060bc82e706ba 0x14f6092812706f9 0x18560a3834d067d 0x188e0cc80510329) (w 0x182e126860b04a1 0x1896026801901a1 0x6ba1f3c3e70665 0x18a6092862782b6)) (q (w 0x942315c16d0335 0x134068462d8be6 0x18c60f681e68c5f 0x942319c253049e) (w 0x18d60f085750462 0x94231bc06f016d 0x6d231cc1f103de 0x177231dc3150626))) (q (q (w 0x7431845dd86ea 0x1442318c253049e 0x65a31ec07300da 0x8cc14143ff87fe) (w 0x18ba31fc3c7045a 0x18be0b9816f00e6 0x7a2320c30f06f9 0x7b40f4464383de)) (q (w 0x21c02b80a283d3 0x21e1a5859e80af 0xa0a322c21b0905 0x2da0fec1fd052a) (w 0x17542744647811a 0x1c1ce45d58976 0x10ca324c4e3001a 0x192e244800d000e))))) (q (q (q (q (w 0x193603280410175 0xc64327c21b091d 0x194e008864a8ca3 0x8ba32ac0970331) (w 0x158a13cc2790466 0xa4e0d082910526 0xdf41bc823b06a5 0xcfc21f850a8caf)) (q (w 0x196606180ba8a17 0x5d232dc0c30c99 0x19c2d2465d80a2 0x6c02280f88cbf) (w 0x198e191844c8cc3 0xefa332c15f0329 0x69c0a945038a06 0x15762ae83528ccf))) (q (q (w 0x16da094c12906ed 0x2f2334c19b0222 0x144c05c466b8082 0x19c032806300fe) (w 0x56433240638b4a 0x14e432d844c80cb 0x4e22d2c06308d6 0xd4232dc1050202)) (q (w 0x19c32c43518aba 0xc64247455d8b4a 0xe9c1e782d305ce 0x18c424281d3042a) (w 0x19c07380f30916 0x120c2d281830926 0x12340fc8175008a 0x14c2418487063e)))) (q (q (q (w 0x1140498051012a 0x18c2ae85a500ce 0xc3410d83c485a7 0xd6c25781a706f2) (w 0x104c04184ab04aa 0x2342c9805d06a6 0x10e40dd81c30a66 0x34c06b841d0866)) (q (w 0xf4058804505a6 0x18c0bb855d0082 0x1694033818302f6 0x1744187837881af) (w 0x954135835b08d2 0x178c02e83530106 0x119c22980e102ee 0x18c202ec465082a))) (q (q (w 0xe7c02e408387c2 0x5fc0bd80b10036 0x11642d2818300ce 0x24c04b842f0b8a) (w 0x35c031844f011a 0x1762d280670cb2 0x35e04984890021 0x19620c1c0410a8d)) (q (w 0x14c405680670082 0x39406b864b012e 0x5fc0bd806300ba 0x62a02ec5a500ce) (w 0xc940f3406384be 0x7b4028817501e6 0x151c0298253049e 0xb842c140d780ee)))))))) (q (q (q (q (q (q (q (w 0x94c028817501ae 0x35e03b854700a6 0x11e31880f3008d 0x404023859d0cc1) (w 0x5fe02c833e82f7 0xb4e031826b82c2 0xb862d485410551 0x8bc170826b0315)) (q (w 0x79c0e281c70c72 0x2c29b805d04a2 0x3cc31981010116 0x26403b8167089e) (w 0xb4c117426b81ae 0x174319826b0462 0x35c04c800b0a6e 0x113c079810100ee))) (q (q (w 0x9ae227832502ce 0x1252169c3250c65 0x49409383790526 0x121c325848d091e) (w 0xc94319833b0832 0xc7c09c83230632 0x5540ac844f0cb6 0x22c04c826b02ea)) (q (w 0x35c005802f006a 0x5d206bc07702ee 0x1143188055026e 0x142403b803d0a8e) (w 0x191424740d781ae 0x113c19180d684d7 0x3c40ac817481af 0xa4e02e844f0316)))) (q (q (q (w 0x10409c831f0235 0x3640828101089e 0x1dc149411b8006 0xcf208dc0d70236) (w 0x282149c24f06c6 0x16414982230182 0x1040aa80bd0176 0x1408d844f01e2)) (q (w 0x1dc29b80d70006 0x35e19182d28143 0x50a050c0a108d5 0x18da08dc3810792) (w 0x57c0c941438126 0x55632d818502b2 0x88e2b580230c59 0x81e142857b040d))) (q (q (w 0x2f2142c0750cd5 0xa14067806f026a 0xea2149c0a10226 0x151a169c27103a2) (w 0x4c23682e180ee 0x28408982850526 0x24c2a385388527 0x11bc18c860e861f)) (q (w 0x3c40ba433d864a 0x44c187833d0703 0x2841498191015e 0xf2602085128527) (w 0x2ec05c80750a71 0x2ea1f0c1430792 0x50c1f080770306 0x50e05081130526))))) (q (q (q (q (w 0x25c01e850902a9 0x196c032818482ab 0x17405081430792 0xbe42dc822e8307) (w 0xc8c18c81dd049e 0x52c01280630316 0x3c4032865b0136 0x151c02082850702)) (q (w 0x50c0aa818300ee 0x6620c1c05d0142 0x11c2ec42938162 0x97c0c34047800a) (w 0x50c0aa824f008e 0x28404980bd008a 0x11e02e818300de 0x11c02ac0550335))) (q (q (w 0x2840a181830126 0x8c12f8250808f 0x62c04b80930a8e 0x4040b380650336) (w 0x113403b805d0142 0x159c1174143808e 0x1dc05085d9073e 0x15620aac047089a)) (q (w 0xc8418d82830736 0x36406e81af052e 0xb641bf41838316 0x97c0568251034e) (w 0x5641cf81830302 0x113402e8175031e 0x85c0f784408307 0x2b412881a706fe)))) (q (q (q (w 0x5641cf818104be 0x15ca0c3c44d02ea 0xa0c2ac82ad041e 0x36406e81af052e) (w 0x3040c181870316 0x63c0ac839f0a6e 0x884226805d02ea 0x63c05e80b702aa)) (q (w 0x1134050807702ea 0xe8c1ca4155808e 0x116422a81b10156 0xf1c0f3831b08c2) (w 0x742a38033007e 0x93c12981d103da 0x6740c780bd02aa 0x5d405085d902ee))) (q (q (w 0x2ae023844d00ee 0x10c00e862d0105 0x2ac14940838a8e 0x20a0aac0a10286) (w 0x55405b80970136 0x1dc0a185d9073e 0x20e0508047089a 0xe7c2ec8279048d)) (q (w 0x11920aac44d00ee 0x119c23484590706 0x954155855506f6 0x78c0aa824f05d6) (w 0x151c01281e103ba 0x142430f80970136 0x14dc0bb80830176 0x56405085d9073e)))))) (q (q (q (q (q (w 0x11c226807702ea 0x151a041c1430156 0x5d2055c031003a 0x25c0c885470ad6) (w 0x1dc12980ab0a12 0x17640bd80bc8287 0x50c002800b0126 0xfc4056414380ee)) (q (w 0x40422681490cd2 0x50c03b80930bb2 0x284023844d0106 0x5ee02e806282ab) (w 0x37408c81fd0ae5 0x8bc0ac817b01b2 0x6c118839f02ea 0xc4055854704a2))) (q (q (w 0x50c03b8537017a 0x284023844d0106 0xc0419f40ab82aa 0x62c06f81610232) (w 0x4440da417b80ba 0x5ec0be85bb015a 0x8c1288231045e 0x151c0ba80f50202)) (q (w 0x2ac04b809b0322 0x1dc041814302aa 0x11e02380a1089a 0x662041c4350429) (w 0x28604b80b90062 0x2ae05c8625032d 0x9d20a1c34b06f1 0x28405541558752)))) (q (q (q (w 0x2ae10883108143 0x24c0bdc1350335 0x61e04980b88307 0x78622683c90171) (w 0xef429185c70485 0x11bc0e981f904ea 0x17c191832508ee 0x11cc05d831f08f2)) (q (w 0x2141f084710136 0x11341e48447089a 0xd140b141e183c2 0x78e10d84b282c7) (w 0x61c0f041fd89ae 0x7140e382a8830f 0x61c0c181e0841f 0x13405b4183889a))) (q (q (w 0x60e0f080930306 0x2ae1bc80ab06f5 0xd9c1b481f10205 0x71c081836a830f) (w 0x40e0c383550472 0xcb20f0c2e70655 0x7e413a421185e6 0x3561c980d4842f)) (q (w 0x73a110c28706f9 0x87c300423985de 0x1cc0788024848f 0x33431740258082) (w 0x9e62a3851084eb 0x9fe14a81ff04fd 0x87c2fd85f7066d 0x25c04982788527))))) (q (q (q (q (w 0xdaa14ac0770a12 0x9da16cc24d03de 0xcae0fc82b50a06 0x74c195831f0949) (w 0x3cc255838f043e 0xc9424c85390b26 0x33406985110376 0x25c2998093061e)) (q (w 0x2f4187c0e7010a 0xdfe192846e8657 0x16215fc1bd057d 0x9242c54059837a) (w 0xe0e11d85dc8493 0x11121c9c0770c79 0x1e41c0439b8022 0x98e13182d88703))) (q (q (w 0x16fa16cc51f0b29 0x152c0c343a38a92 0x18e0408062830f 0xe6a040c51f0b95) (w 0x9ec104439b81ca 0x12243294209806e 0x10fc1ab833e84f7 0xbee00c82fa86af)) (q (w 0x18821e3c319089d 0x56c0b843c983f2 0x10d60f3825087c3 0x17fa220c01902e5) (w 0x3cc0c344458112 0x1b40a68174888f 0x11be03680ce88db 0xf12257c21b096d)))) (q (q (q (w 0xfa412145038082 0x17fa1f4c1d305ce 0x2da24fc06d093e 0x3c4066451380ce) (w 0x87c11f45318c5e 0x4b432e80bc847f 0x2f2097c06d025e 0xe4c29b453380da)) (q (w 0xbfa2a0c0090a22 0x11c0b842ff83f2 0x159e02581968abb 0x142a2bdc597032d) (w 0xd442f6450b8296 0xa842b94351861a 0x4e40b381948b17 0x167610d84bc8b2b))) (q (q (w 0x4406945a589ee 0x16a61628007001a 0x3321cdc1450735 0x8d41aa45b98022) (w 0x16fe2bb82ac8b77 0xc0a2e2c0530685 0x7c0b845cb8bae 0x5c22ebc14b0b9e)) (q (w 0x7e00f80ed0736 0x94c29b81ed0ad9 0x17e41a941ed849e 0x110229bc0ab0cae) (w 0x5141aa44418036 0xf9c168456d8296 0x12e025819a87cf 0x177629b81270cad))))))) (q (q (q (q (q (q (w 0x5c2167c21f059d 0xeb42fd45f980e2 0x5cc077839a8bff 0x58c1b8460182e2) (w 0x181c1b5416384e6 0x6042d4460f86ce 0x8d41f1462182fa 0x65a1aac60706aa)) (q (w 0x16d42cf43e38346 0x1b403984048b6b 0x4400380ce8c4b 0x57c08080e50c63) (w 0x10e231bc17502e2 0x12d4008800d000e 0xb3e15a82ce896b 0x340088007071d))) (q (q (w 0x44324463d89ba 0x51e0a3834e8c8b 0x14c21a7c1110a0d 0xb1c1b2464980da) (w 0x70c1d142c78596 0xd020e1c1bd0376 0xc0408c43418296 0x30c287430180b2)) (q (w 0x15e606f85788a1f 0x46a050c0a1016d 0x28208dc3470692 0x322050c08d0182) (w 0x1742bc40c981aa 0xd1e176836681ab 0x8ae1a1843f0455 0x58e1fc83bb02c5)))) (q (q (q (w 0xac21a4c21b0961 0x30415782a10aee 0xc6c15f82e2855f 0x5840af8378887f) (w 0x194e15a83368c97 0x19760ad815f02dd 0x66a2aac5550559 0xd022e6c1970b9a)) (q (w 0x68420f4661843a 0x8ee11d856c883f 0x18c2332c38306d1 0x652318c0e5001a) (w 0x138c322457b8af6 0x10a40d084fa8c8b 0xbb6176836a8cd3 0x19b6006839b07c5))) (q (q (w 0x50a1a7c1a7069d 0xda20d5c30b0356 0x74c16a456d8ada 0x1c00883c48cdf) (w 0x8341be4011801a 0x74c15a854c8ce3 0x19ce28c836e8a9b 0xe7a008c4e10021)) (q (w 0x8c31946758032 0x16e2129c17304a6 0x39600680e5000e 0x86010824b03c9) (w 0x822125c56309ad 0x1dc2ae4209841a 0xdfe1bf844c841b 0x15022aec0670c49))))) (q (q (q (q (w 0x8f414a4541801e 0x159e0268566852b 0xf822dac1450b69 0x37c1a843e182be) (w 0x32e065811a86a3 0x40a08dc1210c6d 0x4c2a041038a96 0x32e16180ca8a83)) (q (w 0x11ba161c0330c7d 0x7242de446f80e6 0x726103822d0466 0x2c404d82230529) (w 0x7431640b180ee 0xad41c7422385f6 0x127c220854685f7 0x1dc05b80bb005e))) (q (q (w 0x127e00582c2805f 0xa4a2dcc3490995 0xc7410245bd856a 0xe140f042058b96) (w 0x18960a480d083c3 0x103626382570819 0x14c4078803d0529 0x834023814902e6)) (q (w 0x150611e854100ee 0x17e21fec3fd039d 0x11c01745f98292 0x173c099859a8c5b) (w 0x1640bf850b06ae 0xd5a099c1c30296 0x52c1f981b50b6a 0x52c282839e82ff)))) (q (q (q (w 0x80c10083268b9f 0x52403885828c6f 0x34c285827480e3 0x14142ec41c38386) (w 0x8ac1ba828284eb 0x66c0da80390b3e 0x19b21bac3f3032e 0xdd2282c199034e)) (q (w 0x43c33643758296 0x2c1ba45058a0a 0x65c0a480ce86eb 0x234209450b8332) (w 0x24c1e2466d8126 0xe4c2a34677812e 0xf42844095812a 0x2fe05f85128cf3))) (q (q (w 0x8bc0e382310869 0x9d60a48274886b 0x18ca329c21f0ca5 0x2c31f4435886a) (w 0x157c2f5850b0072 0x1836306850a8abf 0x80e00582030c7d 0xffa33dc0310a11)) (q (w 0x5fc0e143ff81a2 0x8f404c809482ff 0x26602885c4812b 0x70e2af867b0bd5) (w 0x15d22e2c0c10175 0x15d60028635045e 0x66a111c0050445 0x89c1a146358226)))))) (q (q (q (q (q (w 0xc740da414d829a 0x19f61fd81de8cf7 0x18fe005809f0c7d 0x93213ec1ff04f9) (w 0x151a0dbc1bb036e 0x2f414182250066 0xce03b80950c66 0xb6204ac17906b5)) (q (w 0x25c295422584fa 0x18fa13ec2950296 0x75c2fa42018402 0x1fc293820e83af) (w 0x184423d407f818a 0xa5610d84e8818b 0xcfa16cc1a10ac5 0x4fe1b48591027e))) (q (q (w 0x123424782d90929 0x85c26d42d98832 0x13521adc4f50982 0xeec1ad82730496) (w 0xbd42ef424b87f2 0xff62a483fc86b7 0xd5e07182c506ad 0xa84163823906c9)) (q (w 0xb1c1574239853a 0xd0c0268436855f 0x85a026c24f04c6 0x1602131c3070ce6) (w 0x146410b4343858e 0xc8c07b44378ac6 0x7e41dc40f786d6 0x135603c85d28773)))) (q (q (q (w 0x1fc19f8169027d 0xbbc31c81b50c06 0xd9416385270a3a 0x97428e407f8696) (w 0x36a0d6c1ad027f 0x113406dc59f0296 0xf1c18a81b50632 0x97431d82ba84bb)) (q (w 0xe8c15983b884bb 0xd641fb821d07ae 0x106424781a105b2 0xb66241848d092a) (w 0xf5e10783230451 0x11e423f835908f5 0x4cc143841706fe 0x6d41d1821d064e))) (q (q (w 0x97416c82a907ae 0x107c26042a9850e 0x93416e85a685b3 0xaa411982bb04b2) (w 0x15c42e74233841e 0xc7c114424d873e 0x8ce1198259841e 0x83c114813308e5)) (q (w 0x1132099c233090e 0x2bc12642298632 0x1854114814b0b9a 0xc540da83c70632) (w 0x8ce099825f0562 0x8f403b827d04f1 0x98c3348370849b 0xe041bf847908fe))))) (q (q (q (q (w 0x94428b81e707ee 0x173404280af04e6 0x97c1a1834504d6 0xd3419382eb043a) (w 0xbac12f83430676 0x83c14383d703fa 0x97c15882330266 0x1002057c2590266)) (q (w 0x8741694133829e 0xe7a0f3c24f04a2 0x33a03cc0f500f2 0x141c2f48035011e) (w 0x2bc12f85a2841f 0xba4065423384ba 0x155c1fb83b906de 0x67c1df8517070a))) (q (q (w 0xc1c0fc835904e2 0xa842c583fc8197 0x124c065821d053a 0x120c2468495091e) (w 0x32e16682870912 0x18640ed85c304a1 0x67e19182c50b16 0x1e42cf807d041d)) (q (w 0x34a0cfc19f0cc6 0x67c065408f811e 0x3da065c0af0466 0xce430c82ef03b6) (w 0x97c11c83fd058e 0x23a07bc29d0542 0x3bc0b7408f8122 0x32a048c14b0c42)))) (q (q (q (w 0x8cc0fe80af01ee 0x9c40f083be8197 0x124c24581f9060e 0x120c2468495091e) (w 0x167c0c140f7850e 0x2840da80a900fa 0xaec1d1821d01ee 0x2bc11980cb036a)) (q (w 0x1f42cf847281ef 0x3dc24381b50142 0x18e2050c0cb015e 0xda41b2815102d2) (w 0xfdc1b78345067e 0x87411382710a2e 0xa1c12f8619009a 0x125424781f9060e))) (q (q (w 0x6d42448483091a 0x4d40a7819a809b 0x23430f83910082 0x28402683270182) (w 0x13605782330196 0x102407bc113019d 0x5341078327014e 0x186423981b509aa)) (q (w 0x32c268823304be 0x2bc050804d090e 0x113c050c31f009b 0x32e050844c814f) (w 0x17c426a808f02fd 0xd5c06d858b0c32 0xa74065814b0636 0x284053804d015e))))))))) (q (q (q (q (q (q (q (q (w 0x13412f82ae809b 0xc4c327404d815e 0x8a4062408f8906 0x1fe12f807e8143) (w 0x184a053c3c704d5 0x4fc2f4850709aa 0x167c165807d0a3a 0xb5c0f9407d829a)) (q (w 0x6d428e813f03b6 0x284026807d058a 0xd428340a7814e 0x23c05340358bd2) (w 0x17c426a824c811f 0x1f4162851d027e 0x1f6050808f009a 0x147203fc04d00fe))) (q (q (w 0x12241a581ad0bde 0x23e026807d0142 0x96c17b85db04f5 0xd2c15381ab054a) (w 0x28403f808f0912 0x16a203fc04d00fa 0xd40d181a70122 0x89c043807901a6)) (q (w 0x5c203cc34b0682 0xd3c31085270492 0x52c1a08079036a 0x1f403f834b010e) (w 0x10c2026c04d0142 0x2400780130b26 0x13424081bd0376 0x1e604d8282809b)))) (q (q (q (w 0x1dc03981eb03e5 0x1fe33282ac80fb 0x61200cc0190445 0x86c27b408782c2) (w 0x17840f282e2811f 0x18ac09c409185e2 0xbe2050c113013e 0x25c30b40a78c72)) (q (w 0x3161d88244815f 0x2c2065c0c10c8d 0x52402540db8bae 0xa5c14c85cc8097) (w 0xcdc15b8276827f 0x3c40a480cc829b 0x16ca066c17302e2 0xa640d7414f87a2))) (q (q (w 0x586314813882a3 0xa0a0bfc26d0b55 0xdd411581af0152 0x6162f4814b036a) (w 0x67e1d783bb04e1 0x6bc14b867d0449 0x16d40c241ab8182 0x55c06441ad836a)) (q (w 0x2b2064c3370662 0x3cc07783e10242 0x55e1cf84090bd2 0x66c0a482c301a1) (w 0x78604d855f0242 0xa5c2c783fb0a9d 0x142c1f085cc83cb 0x7e404141fd8292))))) (q (q (q (q (w 0x86418e8208841f 0x36e06d81728413 0x24c0238325089a 0x24c06d422380ea) (w 0x18b40c140db80ea 0x8a62fb8244844f 0x8ce19283170279 0x57c2c881210c61)) (q (w 0x69c0cc423986d2 0x46401c863e8493 0xecc28a85d4849b 0x93e0fc821f0482) (w 0x852128c1b70935 0x45a12cc3dd0756 0x25c2824117849a 0x96e10f8244849b))) (q (q (w 0x97618b831908a9 0x19020b1c29102c5 0x179c1b54263834e 0x21c1b5426b82e6) (w 0x30c28d408786ca 0xd1c30382ec84db 0xfc4184859684f3 0x7ca032c64b00ca)) (q (w 0x2920f9c51d0556 0x75a052c2910342 0x19dc30641d784d2 0x42134c0f10952) (w 0x3a413481a3034e 0x440af817084d3 0x9ee07484e10736 0x83a13ec0f10ced)))) (q (q (q (w 0x135c0e98291043e 0x14ec26581e10976 0xc7c2788541017a 0x10a413e840909ee) (w 0x12a413d8121034a 0x13ec07984e901e2 0x12a430640f384d2 0x3c433b80f301e2)) (q (w 0x6962ec850281e7 0x4409281210272 0x7860af853501e6 0x14d407981a50cb5) (w 0x6940c68174834b 0x12a406680f303c2 0xad40a641a58a6a 0x13a404284f103f2))) (q (q (w 0xc8c05e831f0976 0x5241e28041064a 0x135c10f85350282 0x150426581a50bd6) (w 0x5d4079839f09ee 0x19ac1e2414d81e6 0x5d429a81490322 0x18d2079c0f3029a)) (q (w 0x1b403983c50cee 0x3cc0b4814d81e6 0x18fc0ff81aa834b 0x93c09284d703c3) (w 0xf41c882570272 0x1dc317840f0996 0xc7c25d84f100ce 0x17c25483250646)))))) (q (q (q (q (q (w 0x51402584f9034a 0x13dc0c780f302da 0x14c20a6c14d0296 0x12a4025814d0caa) (w 0x11ba0a6c1a501e6 0x3cc254814d0226 0x3cc2548648829b 0x594223420f834a)) (q (w 0x3a40c985050206 0x69407984e102da 0xc33b8409029a 0x40e10781130646) (w 0xe0c149822509ad 0xdac1b3825507f6 0x6640928011020e 0x5142788325056a))) (q (q (w 0x5bc18f81390282 0xc8c27b84e90206 0x19dc01e84cb0812 0x694079805f00ee) (w 0x44c0058003029a 0x87c0cf4011841e 0x16dc10341038bfa 0x66204ec00b013a)) (q (w 0x18ba0a6c1a9011a 0xde0cc8153006e 0x15b20a9c1150ca9 0x183c17c81c703e2) (w 0xc6419181450296 0xbec00a419382d2 0x10ba0cfc31f0646 0x8a419b41a58292)))) (q (q (q (w 0x74c30d843d043e 0x504191819f071e 0x3440dc81bb00be 0xe7419284390726) (w 0x3460d2814b0292 0x12e425b86530961 0xda20cfc4b3097a 0x6962dd822d0462)) (q (w 0x98a0d4c1d304b5 0x1cc06841b9853e 0x117c2de845881a3 0x71e232845708c2) (w 0x95400781cf04fe 0x25c02f814104ca 0xc641798149034a 0x183c068831300ee))) (q (q (w 0x5a40a282790a96 0x8ec15641f18296 0x7c60b481f106d2 0x10fc189854f038d) (w 0x5342be83170042 0x95403b805f0332 0xc542af81c68043 0xfec010818d022a)) (q (w 0xbd41ad836704aa 0x25c0f8824d01b2 0x5042a5831900ee 0x5a402f81490296) (w 0x86068800302da 0x86401c807f006d 0x190c01f800f028a 0xc940e3403786d6))))) (q (q (q (q (w 0x1dc0a0814b00be 0x5b40b48036807f 0x52c03b80d10006 0xde190803f04aa) (w 0x86c25985bd0971 0x1fe257859d007f 0x10fc19380110692 0x5361b5826b04aa)) (q (w 0x4e4083824d0325 0x152c068816d0226 0xac405985af02d2 0x1dc01b814d06be) (w 0x17c0b4816d0042 0x1fa059c14b0282 0xdc059836904aa 0x5040a5805f02d2))) (q (q (w 0x1fc008846280ff 0xc8c2c3407f8042 0x16e4010803700fe 0xde03b8021006e) (w 0xdc18f85b108c5 0x15a42a740378042 0x93430781a505de 0x5242a586370122)) (q (w 0xc0b68169028a 0x80c15f8021001e 0x1dc100863f012e 0x1fe06880370296) (w 0x1fc05081250355 0x18fc05c820103fe 0xdc101855f0586 0x5240a58077012e)))) (q (q (q (w 0x840688003028a 0xde11a822e8043 0x18c203fc10f0255 0x2b2048c10107e2) (w 0x68c0d3818f0b92 0x76410440a1889e 0x48c0dc837d00c2 0x18622781950af6)) (q (w 0xd4c1b1856f02e5 0xa1c0fa837b055a 0xfac1e0827304ee 0x1840a08145066e) (w 0x28418e8461056a 0x2ec1118457043e 0x11641d08561085e 0x21404d80970126))) (q (q (w 0xc8422f85e308ca 0x95c0e34061889e 0x794233831d0143 0x142402f802108ae) (w 0x5040a48561017a 0x114c1368407032e 0x184227832108ba 0x119c10080a08167)) (q (w 0x841d08457063a 0x158405e850900be 0xc8422781410292 0xecc0a784668143) (w 0x87c23182450bbe 0x74432181e9056a 0x8642308459062e 0xe8401c831d0402))))))) (q (q (q (q (q (q (w 0x113c05e805f00e6 0x115c190845f08ca 0x34418e805a81a3 0x2b4050820d0336) (w 0x18405981a3034e 0x117422a826d080e 0x61202dc44f08a6 0xe841f980390642)) (q (w 0x48405e80b900da 0x52c10683e30812 0x9d2030c44f0bd2 0x14bc2b083a102ae) (w 0x113c22a80610086 0x3d433d406180b6 0xe84217839f0143 0x26c04b80930456))) (q (q (w 0x16c0a5820d00c2 0x8aa02dc455089e 0x52c1cf820d0142 0x5dc2a281b080c3) (w 0x1182050c44d02e2 0x50419b82b5063a 0xef41c381890142 0x115c10f82730786)) (q (w 0x119423482910aea 0x23420a806108be 0x116404b83a1085e 0x1134042809b0126) (w 0x5ba030c321089e 0xc5c1908177030e 0xd1423380270042 0xdc42a883730416)))) (q (q (q (w 0x6cc1dd83f904e2 0x10b42fd83b7075e 0x17c22d8451089e 0x8e2050c291043e) (w 0x65c0cd85cd02ca 0x95412b84670042 0x30420a85450142 0x113c197820108b2)) (q (w 0x115c203846908ba 0x2e41d0802900ee 0xa6226806d0ac2 0x48401c83210359) (w 0x119420485e907e6 0xe842b080b90052 0x1134227806d00ee 0xf8406085cc8053))) (q (q (w 0x10c2b0850b0292 0xa405b85a1017a 0xa62268453089e 0x2f402181fd0ac1) (w 0xa405f80670b42 0x1154229805b00c2 0xc94014c44f089a 0x4dc2ec84388087)) (q (w 0x88416c405b8082 0xf0409381b104e6 0xfb41f584b5070e 0x87c0cf85950cb6) (w 0x5040c88145031e 0x3c41cf8175097a 0x24c04684b30872 0x16c05e80850136))))) (q (q (q (q (w 0xc7c19180cd02ee 0x120c2a084b10932 0x14d4021837f0052 0x18602184830052) (w 0x12fc12b81e1007d 0x197409281410042 0xe44306819b0976 0x126418f81390632)) (q (w 0x102c02f85410962 0x25c20484bd00ce 0x120c0898323096e 0x1cc03684390a5e) (w 0x10c014837f00c2 0x10e404b81130c56 0x120c030807300da 0xfe014837f0086))) (q (q (w 0x19d2021c02102e5 0x4842b340618036 0x16a429440a18096 0x52c20481210122) (w 0x164a059c15f0202 0x33606780d30376 0x164a068c5070ace 0x12c02780a10602)) (q (w 0x2cc2f4400b8016 0x12e0a5817102ea 0x26402c82df0b9d 0x1400581750096) (w 0xa5c2df400b8296 0x28606f86668133 0xe40ef82c10335 0xa5c14082830aca)))) (q (q (q (w 0x10c0b740b3813e 0x41e03980bc8087 0x53e04d814d8082 0x3b40abc1810085) (w 0x34601a80d081db 0x113a0afc0970cd9 0x1403841858ba2 0x61e0db860a80e3)) (q (w 0xfa0aac155007d 0x1413a40838106 0x67e10d803e8327 0x1920d1c3e9007d) (w 0x25c0e1406581be 0x16e192805a834b 0x127a017c0db005d 0x24c05840db813e))) (q (q (w 0x16e01e805a8163 0xdda04fc09f0c69 0xb2c16484e3009a 0x6ae12c82fe809b) (w 0x18120d6c5d70b9d 0xb6c02141b7824a 0x6dc1b084810142 0x73c0928143023e)) (q (w 0xa6c14f812701c2 0x9720dbc2ef0a7a 0x94425182f9059e 0x70424e84ab094a) (w 0xb3c14a41bb85ca 0x147417982e5007e 0xa1c14b81b70376 0x50c070853d01b2)))))) (q (q (q (q (q (w 0x11820e0c125024e 0x6641b080970a62 0x11e424683790c46 0x2140cc848c8387) (w 0x47c0e081c2838f 0x49c0a181b70376 0x3641438297024a 0xc940f141c18a7a)) (q (w 0x147417984d7027a 0x49409381430376 0x6dc07080d9050e 0x70629e82970382) (w 0x23c25e83250279 0x70409281270286 0x6dc0dd851d05e6 0xa5c09281270286))) (q (q (w 0x38429e80d9050e 0x4f61cc84cc811f 0x10c0a080e707cd 0xad41a28361032a) (w 0x131c264847106f2 0x4f41cc82e5090a 0x6ec28e81ef011e 0x47c07080d9036e)) (q (w 0x49c0a1829b050e 0x23e29e8297024a 0xc7c1028153089d 0x50c14f811f011e) (w 0x14f414b8125024e 0x7e42e584f2811f 0x2140aa413d83ea 0xfc0e9813d0332)))) (q (q (q (w 0xa1c08f84eb0922 0x49c0a1829709b2 0x169209ec53d024a 0x147409e831503ae) (w 0x50c29e80e10956 0x3ca09ec125024e 0x12cc22c813b0436 0x121c0ca81690466)) (q (w 0x49429e8297023e 0x1232079c08f06d6 0xc8c18f848b056a 0xcc40a08195089e) (w 0x172c0e3413b866a 0x9cc13881f503f2 0xef40c4813a82ab 0x87c0a1803f02aa))) (q (q (w 0xd14143811f01e6 0x494093853d06f2 0x50c08f80a081e7 0x3cc2358125024e) (w 0xadc19940a1827a 0x131c26482b5042e 0xfc22b8323063e 0x6640ca80850282)) (q (w 0x28424284c3099a 0xa5c0a18287023e 0x49c0928379068a 0x4bc13340a18a7a) (w 0x21c03e81ed086a 0x76c0ea81dd0a1e 0x8f412883990a3a 0x3640a1808f0142))))) (q (q (q (q (w 0xa6c092812701c2 0x1f629e8297053e 0x21e0e982b50b65 0xf242518323085d) (w 0x127424d84a50956 0xab412a85770012 0xdc0fb824d007e 0x4a40dc80e101b2)) (q (w 0x654010862302d6 0xde0d3837d0246 0x38401b851f0131 0x4a406f85550372) (w 0x23e109803e806f 0xd8c00480f90085 0x26607080d90aee 0xc2c08881530409))) (q (q (w 0xdc14b81a70372 0x15dc03e807e8143 0x6e4070800f005a 0xd8c021402d834e) (w 0xec095807d025a 0xc9c0868199005a 0x6e406f865706f2 0x28401b82a3034e)) (q (w 0x86c02d402d811e 0x4dc195403b8b2a 0xee01d817301e2 0xec0b680b50271) (w 0x6640ca83270022 0x69c01681270246 0x1612016c08f0142 0xb6016803f0646)))) (q (q (q (w 0x240078013085d 0x4c108851c8027 0xc5418c809900fa 0xb41a8830d0bda) (w 0x69c0dc80e1006e 0x15e403586588027 0x3340a185d700c2 0x141c01a800b0246)) (q (w 0xb42005c1a70026 0xe3a009c0ff01f6 0x19c326858d0a6a 0x1041c7402d8186) (w 0x2dc05d8093006f 0x5240bd403b8a6a 0x11dc22f8093017a 0x117c29a838f0916))) (q (q (w 0x744012405b8916 0x13ac016840d047e 0x3c41cf80bd010a 0x134c0fc8541098e) (w 0xc7c273803f029e 0x122c22f805b0082 0xe6c0ba402588ee 0x9427680430302)) (q (w 0x3c424584dd0016 0x13bc23b845f00b6 0x9dc1e1838b014a 0x150c273808503f2) (w 0xe7c18f80bd09a6 0x16c0788041029e 0xfc01d80c1084a 0x122c22f8541098e)))))))) (q (q (q (q (q (q (q (w 0x17fc1ca402588ee 0x14c027804a805b 0xee0a585930456 0x13e03680730825) (w 0x1054203809508cd 0x16e2a8846680a7 0x34404b865d0b99 0x52c1cf80730742)) (q (w 0x19841ed4061889e 0x10242e6810b02ca 0x7e40a58035012e 0x24c0994035807e) (w 0x18407a8035085e 0x119414882b908c2 0xacc1918415089e 0xd6331836d037a))) (q (q (w 0x11940a5820d0075 0xd41918061889e 0x118a01ac26f0cc6 0xc6c18a846106b2) (w 0x151401f8457043e 0xd419184150522 0x984029406b86da 0x7e40f3825504be)) (q (w 0x14e20a8291007e 0x1dc029831b08c1 0x198c01a832300d6 0x14e0608182806b) (w 0x187a035c03508d6 0x170420484010062 0x90203ec44f011a 0x30405b805f0b8e)))) (q (q (q (w 0x9c41de8523011a 0x7e42278457043e 0x304113407f807e 0x118403e846500fe) (w 0x1f6191844f0636 0xd203fc0cb089d 0xe8203ec06b00fa 0x2fc05b80490056)) (q (w 0x23406085e30c3e 0xa1c191802b889e 0xd601a806b00fa 0x10cc03980410b89) (w 0x10ca024c0890116 0x1ae0248533020e 0x10421980c10889 0x1872035c46b00d6))) (q (q (w 0x11ac024806b007a 0x1ae01e861e8093 0x31203ec0cb0091 0x541ce81f9043e) (w 0xe4c18f803b03a6 0x17c03680730b12 0x1ac2a0803f00fa 0x12203ec26f0092)) (q (w 0x111401b405380a6 0x1ac03e80c10c3e 0xde01a804900a6 0x15c06480130361) (w 0xe1c1c583d10312 0x4741e183bf077a 0xa441ed82710712 0xfc0fc82b50342))))) (q (q (q (q (w 0xf3c1dc80fc8027 0xe941d383d507b2 0xf2412b8215037e 0x20c144828d056a) (w 0xfc0fc81d3043e 0x5d4078830e8093 0x15e0e9824680a7 0x541ce821f0025)) (q (w 0x31c1c6831f0076 0xe3c2c483930aba 0x1b42a0803504de 0x5b40b0401380e6) (w 0x44c04b860d0336 0x3e039800f007a 0xdb40078013009d 0xf04138400f806e))) (q (q (w 0x194c10f81f907d6 0xe3c288839d002a 0x46a009c1410292 0x66c2e6819701c6) (w 0xfc025831f0026 0x4c02940158a82 0x54187839f063e 0x150401b8035007e)) (q (w 0x4e148800f06da 0x13cc1cb821f0495 0x5dc21b81b10992 0x21418c81730022) (w 0x150401f821304de 0x3c41cf81a10522 0xdb40078013063e 0x3c0098041017a)))) (q (q (q (w 0x12432f84028027 0xc7c213841b0846 0x1504210804b0856 0xea413b4015884a) (w 0x10ac213821f03f2 0x57c078839f063e 0x10840e98015010a 0x3c29a8013084a)) (q (w 0xdc01a803f0a82 0x194401f400f867a 0x1ec122400f801e 0xef41c585230146) (w 0x87c29f82730786 0x25c220842e8027 0x113429285130c12 0x56007844f00ba))) (q (q (w 0x87410f825308ad 0x5201bc03f0426 0x54c23040158186 0x36422b81af0a9a) (w 0x39c07c842f086a 0x64c2208141028a 0x2f401b817102e6 0x113401f821304de)) (q (w 0xde197844f08be 0x4541b983050605 0x7e41d7846107f2 0x87c041824503ea) (w 0x170c1d0845703a6 0x117c226803f00be 0xa441b68545089e 0xcbc15e800f082a)))))) (q (q (q (q (q (w 0x1794230404f806a 0xdc02384570092 0xd422f803f009e 0x101c1b6845108b6) (w 0x11ba01bc00f002a 0x102402581b5022a 0x114c226846500c2 0x9bc01b8049889e)) (q (w 0x19ba01bc00f006a 0x58c0738457079a 0x17041cf82b3041a 0xfc137846500c2) (w 0x151420a803508be 0xdc04b83a1010a 0x3c226836d089e 0xfc0e98012809f))) (q (q (w 0x115c023802e8027 0x25c217804f0026 0x101c01b80850126 0x10542a28291002a) (w 0xd422f844d06da 0x1422009c00f089e 0x1dc03884350032 0x113401f821308ae)) (q (w 0x56024832f089e 0x3c22682870055 0x8402d40198026 0x118422480af033a) (w 0x15c1d781f907f2 0x113402f83a1048a 0x87c01f845f03a6 0x4c0468049002a)))) (q (q (q (w 0x9bc01a800f089e 0x3c009807f0032 0x4e022859c801f 0x11f408384ab0c19) (w 0xcac2ec839c8033 0x95c0d1402b8a6a 0x4c05e402f82f2 0x119404f847d08de)) (q (w 0x1364248819b0956 0x5d2009c4ff001e 0x11f408980e908de 0x4c1f1863108ca) (w 0x138c0cb819b0242 0x62009c4910956 0x119423e860d0082 0x12440c684910956))) (q (q (w 0xf41ce40198026 0xbc20840358082 0x17c033803789fa 0x41c32d802b0086) (w 0x133419184eb006a 0x11f42a0814901d2 0x56c0d3864508ca 0x4c24880190332)) (q (w 0x8401b84ea8033 0xac191805f00ce 0x5240a784cd006a 0x1244232847d0a82) (w 0x13fc00784d90026 0x2c00340138032 0xc7c09c85dd01da 0x51400780f109fe))))) (q (q (q (q (w 0x11f426c839d006a 0x63c04d809708ca 0x124427180510322 0x14a00cc0130652) (w 0x119423e839d00e6 0x4c24880970126 0xc6427b40138032 0x55a009c4650026)) (q (w 0x166c1cd853701d2 0x5fa00cc0ab032a 0x2aa010c311038a 0xae2bd853702ba) (w 0x72201ac2970501 0x52c009403781b6 0x13e1f98012808b 0x1562028c39f0025))) (q (q (w 0xcbc0404057865e 0x1862d6801280b7 0x4a035c5d70025 0xcbc1aa40718b3e) (w 0x1f60a3801280f7 0x81203fc32f0b95 0xcbc06d4081865e 0x22e19780b08113)) (q (w 0x4a047c32f0349 0xcbc21f4095869e 0x27e20480128133 0x4a050c32f022d) (w 0x12c00940a3819a 0x29606880128097 0x4a055c32f0be5 0xec00940b1835a)))) (q (q (q (w 0x4e23680128077 0xaa00cc32f0031 0xcbc01b402b865e 0x11cc007847e806f) (w 0x3940dc8572816b 0x2ac05a807d009a 0x8c07581870ad6 0x24002800301e2)) (q (w 0xa1404d832500b2 0x6442628018800b 0xe04004c00b031e 0x1d4142833d00a2) (w 0x66002831f0632 0x29c03183650315 0x5640c8807b0cb6 0xa140b980510702))) (q (q (w 0x1a400283230632 0x6402080750176 0xa1404d8019016a 0x25c1708538800b) (w 0xe3a00cc0050126 0x15406b40238646 0xb842184041826a 0x2f40028040809b)) (q (w 0x14026801900de 0x1433c833c800b 0x7e422c40058032 0x661ee82fd007e) (w 0x106234800f08b1 0xa5c22c81f90205 0x11840108057050e 0x95c0e885e30636))))))) (q (q (q (q (q (w 0x3bc08484670132 0x115c014845d0302 0x174203844d062a 0x5d407a842e8043) (w 0x9341f883a10126 0x117401080ad0736 0xb40d84021889a 0xac059819d08b2)) (q (w 0x119c12b81790636 0x101c12680ef0086 0x180402f80670742 0x117422b83150042) (w 0x189a010c323089a 0x17ac2ad80370c3e 0xa410980a1013a 0x8419180410136))) (q (q (w 0xa5c29040218636 0x16c0a8860c8053 0x72c014809b029e 0xfc10984a1039a) (w 0xc7c2a082cb00e2 0x11d40568489058a 0xa607080e301ba 0x139429082870105)) (q (w 0x1344007821f03f2 0x10ec26f81d30052 0xc8c2a0831f0c7a 0x11d4056848900e2) (w 0x37416582c5007e 0x34014c0e101c6 0x1e0148006801b 0x7a015c0290735)))) (q (q (q (w 0xa4318401f8052 0x1360148504805b 0x24202ac02903e5 0x7c02140298052) (w 0x125a02bc0df02fa 0xc6425383250436 0x3b4003405988a2 0x118c008848e800f)) (q (w 0x4202dc21b0023 0x11ac1e38063833e 0x86c18a801080d3 0xa5c313406f807e) (w 0xcc04780d90152 0x5400d842f01f2 0x5cc058808b0a12 0x18b410680050bf2))) (q (q (w 0xfc109823d00ee 0x14b2002c06f00d2 0x18a00ac0690112 0x1534230801b8626) (w 0x115c00a8459043e 0x50401f845f000a 0x56001806f0b06 0x6a422c80a10ab5)) (q (w 0xad416a83d3076a 0x17c0b680af08c2 0xc07c80d9002a 0x1422b81d300d2) (w 0x39c01f806f08be 0x5629680688007 0xc2c040867100fd 0x87c2a684610222))))) (q (q (q (w 0x540208459034e 0x5c4220801f0282 0x39c00183a1085e 0x1422b8069007e) (w 0xd2001c06f08be 0x194c19b8459043a 0x11a41898461056a 0xeb41fa83ef0afe)) (q (w 0x95c0088243075e 0x504203802f02f2 0x119c02f8067012e 0x10c0b9862f02de) (w 0x74c22980690006 0x1bc22f800508ae 0x2a42be4003807e 0xe403880b90506))) (q (q (w 0x12404f81b50062 0x29406c8097009e 0x1ac0588061085e 0x1162002c06f00d2) (w 0xdc29640158792 0x1a401f82130136 0xe0018004803f 0x1a4001806d0325)) (q (w 0xc6402d400380de 0xe0018005807e 0x119c00882570a01 0x2542d4862100ca) (w 0xec0738101036a 0x74c166804700a2 0xc02e8407007e 0x19c0690082))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16617195862012337906097594810025304070),(1,1507511),(2,1499311),(3,9187320822455069933703),(4,5132043911671789953787130092413043),(5,139100771770541),(6,98967590600843),(7,1024091),(8,16107626608),(9,100616455217266),(10,539794449644812114969198518351),(12,15791394807478903201834),(13,1925303),(15,8634062632472275992691),(16,1040449174217523315),(17,788210208400785510),(18,15436267622),(19,381132868086438622484051445136945460723722),(20,6899915544067912818842),(21,842273747646120104),(22,98967590625448),(23,4464621029226291863574),(25,65893209461037073903181911),(27,4746626129676830125962894312071283),(29,8338910223695779127410),(31,78),(32,16913219758),(34,102816619585650),(35,1761465),(37,842273745968218226),(38,9334894775043940892811),(40,842273746773524594),(41,6899906540167461298326),(42,9335097457919907086497),(43,1121499123834855559),(44,67),(46,1515673),(52,186),(60,120960977551547),(67,886401642377635721902182555727),(76,1044962120431878259),(79,842273747041992818),(81,56524034345510701504708722),(86,98967724851368),(87,129205167079563),(103,873792345753075846),(105,124804368777350),(106,16644513965),(123,7158178969948368552070),(140,1053937981860438154),(159,8154447271714434203802),(166,100617059254407),(194,1139514621990125736),(213,32342381646400779262148650),(217,3547417),(245,1035945575865442438),(283,29058629688),(292,1139513521673158810),(383,13355924648408021327914),(405,6899870505321450553478),(414,1491119),(455,1035908187906162790),(457,100615448510550),(464,100616992120970),(474,3514711),(484,34760565381073157921366095),(485,3383655),(498,846779546565034131),(504,102816753819802),(511,5132029044302060292531397067882630),(514,684627416971264024),(526,1116972981198831736),(535,95667310641286),(542,981864992377716826),(545,284757342233196325944452268058),(549,1134987379708313724),(646,139104596893867),(648,963850593868234838),(666,102816082477195),(671,34760011924706101771681818),(681,103367400792108542938767439),(685,120409074057386),(686,100615448510488),(708,124806851911818),(716,120409141239986),(742,9298001285247925452954),(748,842273746773524627),(782,10537353358),(786,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872136,get4 s1872136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x9a003c057000d 0x7ec1db81b30002 0x110c2a9828f0516 0xfc0e981770a7e) (w 0x101c00b842d08b6 0x602c800300ba 0x95c005800708cd 0xc02e840700d2)) (q (w 0x10540198001000f 0xe84217804108b2 0x26c04b8085000a 0x6034808d0126) (w 0x117c020800b0041 0x1a404d8003008e 0xc8c012400b8002 0x25c011401780e6))) (q (q (w 0x2c00b80690126 0x3d422f400b8002 0x34c2c4805100a6 0x400580450076) (w 0x26c04b8003008e 0x14a000c0690126 0x14426783190012 0x130c078800f063e)) (q (w 0x422b85110726 0x1a404b809b0126 0x534000c003008e 0x2e2ec85108013) (w 0x2403485350656 0x5e001804708ae 0x1b40b480f70335 0x126c0008069002e)))) (q (q (q (w 0xc02384570012 0xbfc11b83de802f 0xf41c9800a8047 0x1a422b8009002e) (w 0x66a005c003008e 0x5c01e86250002 0x115c00480690936 0x2a012c003008e)) (q (w 0x115c00b80250262 0x28a005c003008e 0x1a408980090026 0xfc0fc81aa8027) (w 0xc1f88068802f 0xbc20e40258002 0x1b42ae838f0302 0xc6405e801100be))) (q (q (w 0x4d40108025005a 0x2408681130026 0x4001804700d2 0x1e400c40138016) (w 0x17341968055060a 0x74c121861d076a 0x84c22f81eb064e 0x2e42298047007e)) (q (w 0x1184039805f07e2 0x2f40b483a1015e 0x101c12b80690002 0x66005800300ba) (w 0xec22c82b30045 0xc0238177007e 0x65c0ce80af08c2 0xa0a011c00100d2))))) (q (q (q (q (w 0x640108023027e 0x604082810908ce 0x5a40878039001a 0x1a405e83f10742) (w 0xc0858001008e 0xfbc1e58086801b 0xb9c02f835d0096 0x5dc034803f005e)) (q (w 0x2c12b80010006 0x36009800c8033 0x5c1f2803708b1 0x118408c82b50242) (w 0x42c00180470426 0x3401883a10096 0x74c00080690026 0x117c00d803f0016))) (q (q (w 0xd8404c40178026 0x33c020801d0a1a 0x176406a8111006e 0x11c01f82130042) (w 0xe8402584530006 0x1a4009800d0062 0xf22006c0170002 0x116402683ff000e)) (q (w 0xfc10980370082 0x4001804700d2 0x2f423084530016 0x4034809f01b2) (w 0x84c01b8014800f 0xc0238069007e 0x2f4230800b0002 0x2b40c0846704ae)))) (q (q (q (w 0x17640ba8145000e 0x4006809f0016 0xc02e840700d2 0x1a2003c01b08be) (w 0xc6c01b400b8336 0x8405e82490082 0x2c0a48169000e 0x27c023803f0426)) (q (w 0x1a40018001001a 0x5a418f801e800f 0xc023855b0292 0x4034800d013e) (w 0x6040154013800e 0x112c00c81a7095a 0x1294191800f071e 0x1894202843d063e))) (q (q (w 0x5a418c85350022 0x1740cd81990292 0x4034800d0006 0x1e00980070012) (w 0x40348185032d 0xc00381670202 0x4840144009800a 0x2c00480410b32)) (q (w 0x40038167000a 0x1132000c0690006 0x1067a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h79 h95 h96 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872136 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1893,Z3881,(R (R u1 Z18 1) u2 2)⟩,⟨Z610,(R (R Z2325 u111 111) u125 125),(R Z4052 u29 29),Z610⟩,⟨(R u82 Z998 82),(R u119 Z2739 119),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1429,Z3328,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z129 65),Z2091,Z3950,(R u65 Z129 65)⟩,⟨Z669,(R u112 Z2370 112),Z4090,Z669⟩,⟨(R u82 Z1107 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1516 32),Z3639,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2193 u47 47) u59 59),Z4006,(R u79 Z343 79)⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 (R u18 Z2551 18) 34),Z4113,(R u112 (R u79 Z807 79) 112)⟩,⟨Z1235,(R (R Z2961 u123 123) u125 125),Z1235,Z1235⟩,⟨(R u98 Z1730 98),Z3739,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z516,(R u112 Z2256 112),(R Z4029 u23 23),Z516⟩,⟨(R u82 Z912 82),(R u119 Z2639 119),Z4146,(R u82 Z912 82)⟩,⟨(R u82 Z1329 82),Z3112,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1790,Z3829,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1903,Z3927,(R u65 Z27 65)⟩,⟨(R u79 Z645 79),Z2335,(R Z4058 u29 29),(R u79 Z645 79)⟩,⟨(R u82 Z1011 82),Z2781,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1445 u96 96),Z3341,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨Z194,Z2109,Z3957,Z194⟩,⟨Z713,Z2380,Z4096,Z713⟩,⟨(R u82 Z1120 82),Z2859,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1536,Z3684,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z434 65),Z2200,Z4014,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u82 Z2586 82) 98),Z4119,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1273,Z2978,Z1273,Z1273⟩,⟨(R u98 Z1739 98),Z3774,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z545 79),(R u112 Z2266 112),(R Z4033 u23 23),(R u79 Z545 79)⟩,⟨Z948,Z2665,Z4154,Z948⟩,⟨Z1370,(R (R Z3120 u123 123) u128 128),Z1370,Z1370⟩,⟨Z1796,Z3837,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1948 98),Z3937,(R u65 Z31 65)⟩,⟨Z652,Z2339,(R Z4062 u29 29),Z652⟩,⟨Z1058,Z2802,Z1058,Z1058⟩,⟨Z1490,Z3496,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2145 98),(R Z3984 u27 27),(R u65 Z232 65)⟩,⟨(R u79 Z752 79),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z4103,(R u79 Z752 79)⟩,⟨Z1167,(R (R Z2933 u59 59) u61 61),Z1167,Z1167⟩,⟨(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z3719,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2221 u111 111) u123 123),(R Z4020 u23 23),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2616 u55 55) u59 59),Z4126,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1282,Z3013,Z1282,Z1282⟩,⟨Z1746,Z3789,Z1746,Z1746⟩⟩,⟨⟨Z554,(R (R Z2297 u47 47) u61 61),(R Z4039 u27 27),Z554⟩,⟨Z960,Z2682,Z4158,Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3200 u61 61) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3860,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2006 u104 104) u111 111),(R Z3945 u29 29),(R u65 Z125 65)⟩,⟨(R u79 Z659 79),(R u112 Z2359 112),Z4080,(R u79 Z659 79)⟩,⟨Z1072,(R u127 (R u119 Z2841 119) 127),Z1072,Z1072⟩,⟨(R (R Z1497 u95 95) u125 125),Z3616,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2157 98),Z3994,(R u65 Z239 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2525,Z4109,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2946,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3733,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z472,(R u112 Z2250 112),(R Z4024 u23 23),Z472⟩,⟨(R u82 Z906 82),(R u119 Z2626 119),Z4130,(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1779,Z3803,Z1779,Z1779⟩⟩,⟨⟨Z558,Z2309,(R Z4045 u27 27),Z558⟩,⟨Z966,Z2696,Z4163,Z966⟩,⟨(R u32 Z1413 32),(R (R Z3225 u125 125) u128 128),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1866,Z3874,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1898,Z3918,(R u65 Z24 65)⟩,⟨(R Z613 u68 68),(R (R Z2326 u111 111) u125 125),(R Z4053 u29 29),(R Z613 u68 68)⟩,⟨(R u82 Z1000 82),(R Z2751 u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1430,Z3333,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z130 65),Z2102,Z3953,(R u65 Z130 65)⟩,⟨(R Z694 u16 16),(R u112 Z2371 112),Z4092,(R Z694 u16 16)⟩,⟨(R u82 Z1109 82),(R u127 (R u119 Z2850 119) 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1533,Z3680,Z1533,Z1533⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2195 u47 47) u59 59),Z4008,(R u79 Z344 79)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 (R u18 Z2561 18) 34),Z4114,(R u112 (R u79 Z810 79) 112)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2964 u123 123) u125 125),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1732 98),Z3741,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u79 Z539 79),Z2257,(R Z4030 u23 23),(R u79 Z539 79)⟩,⟨(R u82 Z914 82),(R Z2644 u123 123),Z4148,(R u82 Z914 82)⟩,⟨(R u82 Z1331 82),Z3113,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1792,Z3830,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1911 34),Z3928,(R u65 Z28 65)⟩,⟨(R u79 Z646 79),Z2336,(R Z4059 u29 29),(R u79 Z646 79)⟩,⟨Z1023,Z2788,Z1023,Z1023⟩,⟨(R Z1446 u96 96),Z3439,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),Z2112,Z3958,(R u65 Z221 65)⟩,⟨Z719,(R u112 Z2474 112),Z4098,Z719⟩,⟨Z1126,(R (R (R Z2881 u24 24) u55 55) u64 64),Z1126,Z1126⟩,⟨Z1546,Z3686,Z1546,Z1546⟩⟩,⟨⟨(R u65 Z443 65),Z2205,Z4016,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2587 82) 98),Z4120,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1274,Z2992,Z1274,Z1274⟩,⟨(R u98 Z1740 98),Z3784,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z546,(R u112 Z2267 112),(R (R Z4034 u27 27) u29 29),Z546⟩,⟨Z949,(R Z2673 u36 36),Z4155,Z949⟩,⟨Z1375,(R (R Z3122 u123 123) u128 128),Z1375,Z1375⟩,⟨Z1798,Z3840,Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1958,Z3942,(R u65 Z32 65)⟩,⟨(R u79 Z656 79),(R u112 Z2356 112),(R Z4063 u29 29),(R u79 Z656 79)⟩,⟨Z1063,(R u127 (R u119 Z2834 119) 127),Z1063,Z1063⟩,⟨(R Z1494 u95 95),Z3553,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2148 98),(R Z3986 u29 29),(R u65 Z233 65)⟩,⟨(R u79 Z755 79),Z2488,Z4104,(R u79 Z755 79)⟩,⟨(R u119 Z1168 119),(R (R Z2934 u59 59) u61 61),(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3721,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2222 u111 111) u123 123),(R Z4021 u23 23),(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2619 u55 55) u59 59),Z4127,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1285,Z3015,Z1285,Z1285⟩,⟨Z1763,Z3791,Z1763,Z1763⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2299 u47 47) u61 61),(R Z4040 u27 27),(R u79 Z555 79)⟩,⟨Z961,Z2690,Z4159,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3201 u61 61) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1850 u68 68) u104 104),Z3861,(R (R Z1850 u68 68) u104 104),(R (R Z1850 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u40 (R u8 Z2021 8) 40),Z3947,(R u65 Z126 65)⟩,⟨(R u79 Z660 79),(R u112 Z2367 112),Z4082,(R u79 Z660 79)⟩,⟨Z1074,(R u127 (R u119 Z2843 119) 127),Z1074,Z1074⟩,⟨(R (R Z1499 u95 95) u125 125),Z3619,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u98 Z2160 98),Z3996,(R (R Z295 u66 66) u72 72)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2537,Z4110,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1212,Z2948,Z1212,Z1212⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3735,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2252,(R Z4026 u23 23),(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u119 Z2627 119),Z4132,(R u82 Z907 82)⟩,⟨(R u82 Z1319 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1780,Z3806,Z1780,Z1780⟩⟩,⟨⟨Z569,Z2311,(R Z4046 u27 27),Z569⟩,⟨(R u18 Z972 18),(R (R Z2721 u55 55) u61 61),Z4164,(R u18 Z972 18)⟩,⟨Z1423,(R (R Z3226 u125 125) u128 128),Z1423,Z1423⟩,⟨Z1867,Z3875,Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1900,Z3921,(R u65 Z25 65)⟩,⟨Z618,(R (R Z2328 u111 111) u125 125),(R Z4054 u29 29),Z618⟩,⟨(R u82 Z1007 82),Z2753,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1441 u96 96),Z3335,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R Z139 u68 68),Z2103,Z3955,(R Z139 u68 68)⟩,⟨(R (R Z695 u6 6) u16 16),Z2374,Z4094,(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z1113 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1534,Z3682,Z1534,Z1534⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2196 u47 47) u59 59),Z4010,(R u79 Z346 79)⟩,⟨(R u112 Z816 112),(R u98 (R u82 Z2577 82) 98),Z4117,(R u112 Z816 112)⟩,⟨Z1262,Z2965,Z1262,Z1262⟩,⟨(R u98 Z1735 98),Z3756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z543 79),(R u112 Z2261 112),(R Z4031 u23 23),(R u79 Z543 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2647,Z4152,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1332 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1794,Z3833,Z1794,Z1794⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1936 98),Z3934,(R u65 Z29 65)⟩,⟨(R u79 Z647 79),Z2337,(R Z4060 u29 29),(R u79 Z647 79)⟩,⟨Z1051,Z2794,Z1051,Z1051⟩,⟨Z1478,Z3458,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z225 65),Z2114,(R Z3981 u23 23),(R u65 Z225 65)⟩,⟨Z721,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z4100,Z721⟩,⟨(R u119 Z1162 119),(R (R Z2911 u104 104) u128 128),(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R Z1547 u96 96),Z3716,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2217 u111 111) u123 123),(R (R Z4017 u23 23) u27 27),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2594,Z4121,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1277,Z2995,Z1277,Z1277⟩,⟨(R u98 Z1742 98),Z3786,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u79 Z550 79),Z2273,(R Z4037 u27 27),(R u79 Z550 79)⟩,⟨Z951,Z2678,Z4156,Z951⟩,⟨Z1381,Z3177,Z1381,Z1381⟩,⟨(R u98 Z1827 98),Z3841,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1984 u7 7) u47 47) u55 55),(R Z3943 u23 23),(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z657 79),(R u112 Z2357 112),(R Z4064 u29 29),(R u79 Z657 79)⟩,⟨Z1069,(R u127 (R u119 Z2837 119) 127),Z1069,Z1069⟩,⟨(R (R Z1495 u95 95) u125 125),Z3614,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2151 98),Z3990,(R u65 Z237 65)⟩,⟨(R u79 Z761 79),Z2499,Z4107,(R u79 Z761 79)⟩,⟨(R u119 Z1171 119),(R (R Z2935 u59 59) u61 61),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3722,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2223,(R Z4022 u23 23),(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2620 u55 55) u59 59),Z4128,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1286,Z3016,Z1286,Z1286⟩,⟨Z1777,Z3799,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2300 u47 47) u61 61),(R Z4043 u27 27),(R u79 Z556 79)⟩,⟨Z963,Z2691,Z4161,Z963⟩,⟨(R (R Z1393 u95 95) u123 123),Z3222,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1852,Z3866,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2064,Z3948,(R u65 Z127 65)⟩,⟨Z663,(R u112 Z2368 112),Z4084,Z663⟩,⟨(R u18 Z1083 18),(R u127 (R u119 Z2846 119) 127),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1500,Z3620,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z340 79),Z2170,Z3998,(R u79 Z340 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2538,Z4111,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z2959 u123 123) u125 125),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3737,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z510 u66 66),(R u112 Z2254 112),(R Z4027 u23 23),(R Z510 u66 66)⟩,⟨(R u82 Z909 82),(R u119 Z2632 119),Z4142,(R u82 Z909 82)⟩,⟨(R u82 Z1323 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1781,Z3808,Z1781,Z1781⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2323 u111 111) u125 125),(R Z4047 u27 27),(R Z588 u16 16)⟩,⟨(R u18 Z974 18),(R (R Z2724 u55 55) u61 61),Z4165,(R u18 Z974 18)⟩,⟨Z1424,(R (R Z3227 u125 125) u128 128),Z1424,Z1424⟩,⟨Z1886,Z3876,Z1886,Z1886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1901,(R Z3922 u23 23),(R u65 Z26 65)⟩,⟨Z625,Z2329,(R Z4055 u29 29),Z625⟩,⟨(R u82 Z1009 82),Z2755,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1443 u96 96),Z3339,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z2106,Z3956,(R u8 (R u4 Z146 4) 8)⟩,⟨Z707,Z2375,Z4095,Z707⟩,⟨(R u82 Z1115 82),(R u119 Z2855 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1535,Z3683,Z1535,Z1535⟩⟩,⟨⟨(R Z349 u72 72),Z2198,Z4012,(R Z349 u72 72)⟩,⟨Z830,(R u98 (R u82 Z2583 82) 98),Z4118,Z830⟩,⟨Z1268,Z2966,Z1268,Z1268⟩,⟨(R u98 Z1736 98),Z3763,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z544 79),(R u112 Z2262 112),(R Z4032 u23 23),(R u79 Z544 79)⟩,⟨Z917,Z2652,Z4153,Z917⟩,⟨Z1369,(R (R Z3119 u123 123) u128 128),Z1369,Z1369⟩,⟨Z1795,Z3835,Z1795,Z1795⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1937 98),Z3936,(R u65 Z30 65)⟩,⟨Z650,Z2338,(R Z4061 u29 29),Z650⟩,⟨Z1057,Z2799,Z1057,Z1057⟩,⟨Z1479,Z3488,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z231 65),Z2115,(R Z3982 u23 23),(R u65 Z231 65)⟩,⟨(R u79 Z751 79),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z4102,(R u79 Z751 79)⟩,⟨(R u119 Z1165 119),Z2912,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1552 u96 96),Z3718,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2219 u111 111) u123 123),(R (R Z4018 u23 23) u29 29),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2615 u55 55) u59 59),Z4123,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1280,Z2998,Z1280,Z1280⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3787,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u79 Z551 79),Z2276,(R Z4038 u27 27),(R u79 Z551 79)⟩,⟨Z952,Z2681,Z4157,Z952⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3858,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨Z88,(R u119 Z2003 119),(R Z3944 u27 27),Z88⟩,⟨(R u79 Z658 79),(R u112 Z2358 112),Z4079,(R u79 Z658 79)⟩,⟨Z1071,(R u127 (R u119 Z2840 119) 127),Z1071,Z1071⟩,⟨(R (R Z1496 u95 95) u125 125),Z3615,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2154 98),Z3992,(R u65 Z238 65)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2512,Z4108,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u119 Z1174 119),(R (R Z2938 u59 59) u61 61),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3724,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z460,Z2233,(R Z4023 u23 23),Z460⟩,⟨(R u82 Z902 82),(R u119 Z2621 119),Z4129,(R u82 Z902 82)⟩,⟨(R u18 Z1297 18),Z3017,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1778,Z3801,Z1778,Z1778⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2302 u47 47) u61 61),(R Z4044 u27 27),(R u79 Z557 79)⟩,⟨Z964,Z2693,Z4162,Z964⟩,⟨Z1394,(R (R Z3224 u125 125) u128 128),Z1394,Z1394⟩,⟨Z1854,Z3873,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2076,Z3949,(R u65 Z128 65)⟩,⟨Z664,(R u112 Z2369 112),Z4089,Z664⟩,⟨(R u82 Z1103 82),(R u127 (R u119 Z2847 119) 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1515 32),Z3632,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2191 u47 47) u59 59),Z4003,(R u79 Z341 79)⟩,⟨(R u79 Z804 79),Z2539,Z4112,(R u79 Z804 79)⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R Z2960 u123 123) u125 125),(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3738,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩,⟨⟨Z512,(R u112 Z2255 112),(R Z4028 u23 23),Z512⟩,⟨(R u82 Z910 82),(R u119 Z2633 119),Z4144,(R u82 Z910 82)⟩,⟨(R u82 Z1325 82),Z3111,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1789,Z3809,Z1789,Z1789⟩⟩,⟨⟨Z597,(R Z2324 u111 111),(R Z4049 u27 27),Z597⟩,⟨(R u18 Z985 18),(R (R Z2726 u55 55) u61 61),Z4166,(R u18 Z985 18)⟩,⟨Z1428,Z3317,Z1428,Z1428⟩,⟨Z1887,Z3879,Z1887,Z1887⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

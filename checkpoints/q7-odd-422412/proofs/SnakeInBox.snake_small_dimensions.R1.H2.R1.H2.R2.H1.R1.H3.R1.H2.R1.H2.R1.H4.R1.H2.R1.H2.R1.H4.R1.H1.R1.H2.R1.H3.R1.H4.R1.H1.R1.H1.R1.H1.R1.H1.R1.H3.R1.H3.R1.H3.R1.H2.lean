import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2561603 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816082665643) (lf 15906480331) (lf 141303419314353)) (node (lf 11745222795) (lf 16174686383) (lf 16443449557) (lf 7785513052)) (node (lf 101715094462601) (lf 66524816023607) (lf 122610245066907) (lf 3309923)) (node (lf 1859747) (lf 1745097) (lf 66528037642343) (lf 119858981978166))) (node (node (lf 10134560903) (lf 7315234859) (lf 4966629390) (lf 134706483716307)) (node (lf 3422740499) (lf 102816485367955) (lf 119311441748119) (lf 3350935)) (node (lf 50031738707979) (lf 1116994424628740264) (lf 761941) (lf 100065759117336)) (node (lf 30239724199943) (lf 118210990497927) (lf 136905372803241) (lf 827456))) (node (node (lf 1138699) (lf 26941189349415) (lf 63228026216531) (lf 8121131061)) (node (lf 86321931657363) (lf 12416622771) (lf 66526426882133) (lf 3211559)) (node (lf 121506572230805) (lf 103366643826858) (lf 106993846205060452603936802) (lf 12482723870)) (node (lf 6715398561535624495238) (lf 14564335817) (lf 129207851638955) (lf 128657491050586))) (node (node (lf 7453250302387237781643) (lf 96218677297294) (lf 1089990970954121427) (lf 141303956283609)) (node (lf 47832446984199) (lf 30790016876566) (lf 136903761928345) (lf 3309881)) (node (lf 17044175241230) (lf 103916332548268) (lf 57731273482311) (lf 14362632278)) (node (lf 11879653513) (lf 120410282221707) (lf 130307900154029) (lf 11879653513)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 14027432077) (lf 1153054011597390000)) (node (lf 14026924173) (lf 1466419) (lf 16443416725) (lf 2105567)) (node (lf 972861642219094152) (lf 66524816023593) (lf 8191345281055680184474) (lf 3342697)) (node (lf 1482915) (lf 1876181) (lf 66527500754985) (lf 136351656640566))) (node (node (lf 11208351879) (lf 11879686315) (lf 663625) (lf 134156727894226)) (node (lf 5570453523) (lf 133603213631667) (lf 122609976631495) (lf 3162395)) (node (lf 102814874558611) (lf 1531963) (lf 121510733389981) (lf 15369175064)) (node (lf 88859811084653856798556166) (lf 126457260597382) (lf 9150634525732254580904) (lf 16107044928))) (node (node (lf 2885902347) (lf 26391433527310) (lf 102157552558725185994768402) (lf 134706483601589)) (node (lf 954862087250813074) (lf 12685090997) (lf 66526426882121) (lf 3162411)) (node (lf 121508719730837) (lf 102816283967642) (lf 1053968771944571042) (lf 14630469662)) (node (lf 1384489) (lf 14564270217) (lf 1062978719843958954) (lf 15705350250))) (node (node (lf 112711552835723) (lf 35737416622121) (lf 1744981) (lf 141303956185305)) (node (lf 118207768879251) (lf 100617327796375) (lf 1794139) (lf 3260741)) (node (lf 532511) (lf 4362575929) (lf 57181517430822) (lf 15704342563)) (node (lf 15637749897) (lf 119860459298954) (lf 1067481769849749676) (lf 15637749897)))) (node (node (node (lf 89070240874630) (lf 129204361715851) (lf 8707854109071898132620) (lf 64329148555347)) (node (lf 96766553849992) (lf 32439284424723) (lf 48934106488855) (lf 3162371)) (node (lf 972878684850651272) (lf 101717107974297) (lf 999919527894007962) (lf 3309941)) (node (lf 1482925) (lf 6912811079) (lf 108807751456828358694338600) (lf 15369453626))) (node (node (lf 13356032135) (lf 12685025453) (lf 7583965257) (lf 133605831098546)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 999917878962176198) (lf 3293473)) (node (lf 120409073885339) (lf 32439015923739) (lf 14967070935) (lf 136349643374616)) (node (lf 127005338443943) (lf 5973286983) (lf 59930564976683) (lf 15704342595))) (node (node (lf 11476770955) (lf 97318524510351) (lf 118211795902611) (lf 2039929)) (node (lf 47830836387863) (lf 16443220149) (lf 8120901657) (lf 3178801)) (node (lf 990895282651873428) (lf 4362575931) (lf 860261) (lf 15704342558)) (node (lf 3825606697) (lf 6107537483) (lf 7315742797) (lf 16643981413))) (node (node (lf 1171471) (lf 62126769446953) (lf 6241853525) (lf 1153058410180968632)) (node (lf 118209782145171) (lf 828762948696850582) (lf 50583642456138) (lf 3162443)) (node (lf 1297071879068287000) (lf 581699) (lf 128108608413863) (lf 16241680498)) (node (lf 58827026571307) (lf 5436448843) (lf 62129454063665) (lf 58827026571307)))) (node (node (node (lf 4764852231) (lf 8633913990596238000266) (lf 5033746447) (lf 63779392733266)) (node (lf 114361021612168) (lf 92487031319405306755432466) (lf 48384350666774) (lf 3260675)) (node (lf 32437673615371) (lf 136901614297241) (lf 761947) (lf 3219847)) (node (lf 1368103) (lf 6912794631) (lf 132506789404841) (lf 136351925076026))) (node (node (lf 11342651529) (lf 15906349229) (lf 1728595) (lf 66528306159669)) (node (lf 12013756563) (lf 7852171315) (lf 999917878962077846) (lf 3260709)) (node (lf 981886983818403986) (lf 32438948806682) (lf 729169) (lf 286750)) (node (lf 100617059360903) (lf 14027399367) (lf 59380809154602) (lf 131955757547606))) (node (node (lf 13624270987) (lf 96768768688294) (lf 133605361377491) (lf 66528238960728)) (node (lf 47832446984211) (lf 31339772796967) (lf 136903762043081) (lf 3277107)) (node (lf 2080595991) (lf 4362575925) (lf 1908965) (lf 12482723875)) (node (lf 12416524455) (lf 7181262859) (lf 7315497005) (lf 133056342933606))) (node (node (lf 25840603750407) (lf 11879702701) (lf 14832804051) (lf 7852630109)) (node (lf 963870385950048390) (lf 35737953558581) (lf 122610379350227) (lf 3342675)) (node (lf 811043) (lf 630857) (lf 1044962122311188646) (lf 119858445107246)) (node (lf 58827026554891) (lf 7315529805) (lf 62129386946608) (lf 58827026554891))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218878664843) (lf 13758980237) (lf 1153054011597586640)) (node (lf 11745222791) (lf 16174686381) (lf 14564368533) (lf 7785513020)) (node (lf 119307280507017) (lf 66524279136297) (lf 122610245001371) (lf 3342691)) (node (lf 10773348927599370633250) (lf 1876169) (lf 62129454243913) (lf 126456051843126))) (node (node (lf 11208302727) (lf 4094042157) (lf 1712209) (lf 134706483716275)) (node (lf 5570224147) (lf 133603213615283) (lf 122610110881991) (lf 3162391)) (node (lf 85231410240267290920763402) (lf 1116994424628740248) (lf 761933) (lf 10201071640)) (node (lf 56628540203047) (lf 127007083520135) (lf 132506789159081) (lf 1876032))) (node (node (lf 1812062219) (lf 26941189316623) (lf 50033618214931) (lf 112434528969722038816768052)) (node (lf 117108257235091) (lf 12685058227) (lf 5973401673) (lf 3260711)) (node (lf 103914386186381) (lf 103366643826842) (lf 106994141352965631956762658) (lf 524318)) (node (lf 8486322024707362447522) (lf 15638077641) (lf 129758144512202) (lf 131956025983066))) (node (node (lf 10537246859) (lf 1450033) (lf 981902380739747986) (lf 136905641238745)) (node (lf 84022336846697872777953286) (lf 30239925518358) (lf 1117012018962530504) (lf 3350935)) (node (lf 253981) (lf 103916332548252) (lf 57731273482279) (lf 14630469667)) (node (lf 15637815465) (lf 129206375243915) (lf 132507057627309) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 129204227498123) (lf 15906611405) (lf 1153054011328954544)) (node (lf 14026924169) (lf 32439284441139) (lf 9003002018649834406036) (lf 2097374)) (node (lf 972878684850667668) (lf 66524816023577) (lf 999920078253867162) (lf 3244397)) (node (lf 1417385) (lf 125358554317000) (lf 66528037642313) (lf 12482773050))) (node (node (lf 13355835527) (lf 12684992683) (lf 7583965257) (lf 134156727894194)) (node (lf 10134659219) (lf 133602945163411) (lf 122609976631447) (lf 3244315)) (node (lf 120407060603027) (lf 33539064487979) (lf 121510666338508) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 126458200121478) (lf 9150666052578913616040) (lf 16241279040))) (node (node (lf 5033385995) (lf 26391433494542) (lf 102158438002440724053245970) (lf 136905641074869)) (node (lf 954862087519248530) (lf 12416622741) (lf 66526426882073) (lf 3244331)) (node (lf 121508719730829) (lf 1548349) (lf 1089997568963535010) (lf 827422)) (node (lf 3288670247) (lf 15638012041) (lf 129207784521898) (lf 16108003440))) (node (node (lf 11611119757) (lf 62125695688745) (lf 5973385299) (lf 141303956185273)) (node (lf 100615582834823) (lf 828762948696850582) (lf 51133398278219) (lf 3293509)) (node (lf 237593) (lf 4362575921) (lf 56631426072614) (lf 15704809578)) (node (lf 8560118009301034123400) (lf 128656552321162) (lf 1080994217999302828) (lf 8560118009301034123400)))) (node (node (node (lf 1105927) (lf 129205167022219) (lf 5436432455) (lf 64329148555315)) (node (lf 114358739894408) (lf 63225878470707) (lf 47834326425623) (lf 3187075)) (node (lf 1269787) (lf 136901614297269) (lf 1810525) (lf 3342709)) (node (lf 1876141) (lf 56630687899719) (lf 108807751488355205353373736) (lf 126456320278586))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 16174948557) (lf 2007157)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 8191327264458147414166) (lf 3178789)) (node (lf 120409073868947) (lf 32989308665898) (lf 14967062742) (lf 10469228572)) (node (lf 100616656707719) (lf 7047028807) (lf 58830516477995) (lf 16643981379))) (node (node (lf 13624254603) (lf 97318524477583) (lf 133605361361107) (lf 66528306077785)) (node (lf 47832447000599) (lf 16443154581) (lf 103972048106303450790821912) (lf 3211569)) (node (lf 990895282651873420) (lf 4094124085) (lf 893029) (lf 16107044894)) (node (lf 7046832169) (lf 7181279307) (lf 7315742765) (lf 16644874360))) (node (node (lf 25840603750411) (lf 11215908654132681343016) (lf 7852466261) (lf 1153058410180837560)) (node (lf 118209782145159) (lf 101167352037526) (lf 50583642456090) (lf 3342667)) (node (lf 319523) (lf 614467) (lf 127008828350631) (lf 16643981347)) (node (lf 58827831877675) (lf 6241755211) (lf 62129655578704) (lf 58827831877675)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 5369315398) (lf 63779392733234)) (node (lf 114361021595784) (lf 102816619602099) (lf 47834259308566) (lf 3285391)) (node (lf 50029859659787) (lf 136901614280857) (lf 6241869909) (lf 85772107743256)) (node (lf 30239724216359) (lf 56630687883271) (lf 136904835915977) (lf 548928))) (node (node (lf 13490135177) (lf 15906218125) (lf 50033618231379) (lf 7852679253)) (node (lf 14161240211) (lf 4094107701) (lf 999917328870719638) (lf 3309861)) (node (lf 981886983818403978) (lf 103916399648939) (lf 6174736464) (lf 1335326)) (node (lf 127005875364007) (lf 14564270279) (lf 58830449360938) (lf 14630559834))) (node (node (lf 11476885643) (lf 792729753094504590) (lf 120410953375891) (lf 66528238960696)) (node (lf 30238650327047) (lf 30239992635415) (lf 119311441666201) (lf 3309875)) (node (lf 2080595983) (lf 4362575917) (lf 1941733) (lf 12483584058)) (node (lf 11342766217) (lf 58829979607051) (lf 110016382146554406048989228) (lf 131957099724906))) (node (node (lf 2080497671) (lf 132503030849709) (lf 16443416787) (lf 7852630077)) (node (lf 1253401) (lf 66524279136309) (lf 122610379350219) (lf 3211609)) (node (lf 1368227) (lf 696397) (lf 127558852591782) (lf 102266795671606)) (node (lf 58827831861259) (lf 7315628109) (lf 132507057856721) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 14832771277) (lf 1153054011597586608)) (node (lf 95667109314694) (lf 16174686377) (lf 16443482325) (lf 7785381948)) (node (lf 119307280490633) (lf 66524279136281) (lf 120410684874907) (lf 3211625)) (node (lf 1384611) (lf 1745101) (lf 62129454243881) (lf 128655075131446))) (node (node (lf 13355786375) (lf 7315267629) (lf 663629) (lf 134706483585203)) (node (lf 3422773267) (lf 133602810945683) (lf 122610110881943) (lf 3211543)) (node (lf 85232590831888008332066826) (lf 1116994424628641944) (lf 761885) (lf 117657945423896)) (node (lf 56628003266567) (lf 127008023044231) (lf 136904835670185) (lf 15435874368))) (node (node (lf 2885804043) (lf 25841409253391) (lf 63227757748243) (lf 136905641320661)) (node (lf 99516339658901) (lf 12148170901) (lf 8120901719) (lf 3309863)) (node (lf 121506572230797) (lf 103366643761306) (lf 106994141370980030466244642) (lf 548894)) (node (lf 8486285992611741450374) (lf 14027399305) (lf 129758144512170) (lf 136354072559706))) (node (node (lf 11610988683) (lf 35737416622125) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 84023517438318590189256710) (lf 101717107957927) (lf 977398781112287384) (lf 3178821)) (node (lf 4362330137) (lf 103916332482716) (lf 57181517660230) (lf 14631067738)) (node (lf 12416524425) (lf 129207314768011) (lf 1080994218402152652) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 102816082649227) (lf 14832738445) (lf 9445818463007429755056)) (node (lf 14026907785) (lf 63225610018867) (lf 1761367) (lf 17249018097)) (node (lf 7969822186296669536392) (lf 94298575369917379513745432) (lf 999920078253801626) (lf 3309933)) (node (lf 1482921) (lf 1630279) (lf 66528037642281) (lf 119859250413626))) (node (node (lf 11208417415) (lf 11611234445) (lf 925777) (lf 134156727763122)) (node (lf 10403094675) (lf 133603213598867) (lf 118211661586583) (lf 3277083)) (node (lf 102814874558603) (lf 33539064487963) (lf 121510666338460) (lf 128653061865496)) (node (lf 100617059377319) (lf 1646665) (lf 1925227) (lf 16643981376))) (node (node (lf 9597722763) (lf 25841342136334) (lf 102158438020455122562727954) (lf 1103514964915290292)) (node (lf 1237015) (lf 16443187381) (lf 8120901717) (lf 3309867)) (node (lf 846763051944411276) (lf 35738222026805) (lf 1089999767986790562) (lf 1875998)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 1941613) (lf 16241279077))) (node (node (lf 13758603405) (lf 62126769446959) (lf 6241820755) (lf 136904835801273)) (node (lf 118207768879239) (lf 101167352135846) (lf 51133398278171) (lf 3342661)) (node (lf 532509) (lf 4362543153) (lf 128108608643271) (lf 16107044899)) (node (lf 1400875) (lf 128657491845258) (lf 1974385) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 6862972516324592599178) (lf 5436432399) (lf 64329148424243)) (node (lf 936845489046913160) (lf 63225610002451) (lf 48384350765126) (lf 3195139)) (node (lf 32437673615379) (lf 101717107875993) (lf 6241869909) (lf 3252619)) (node (lf 1876149) (lf 6912925767) (lf 136905372803303) (lf 128655343566906))) (node (node (lf 10268778631) (lf 15906250925) (lf 16174948553) (lf 8121131123)) (node (lf 12013723795) (lf 1482805) (lf 999917878962176150) (lf 3195173)) (node (lf 120409073868939) (lf 32989308665882) (lf 761945) (lf 10469507100)) (node (lf 127005875314855) (lf 7047094345) (lf 59380809351242) (lf 14362124374))) (node (node (lf 10403045515) (lf 96218744414351) (lf 120410819158163) (lf 66528306077753)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 136903762043093) (lf 3244337)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 958565) (lf 16241279006)) (node (lf 7046897705) (lf 7181393995) (lf 7584194637) (lf 128658296356966))) (node (node (lf 2080497675) (lf 11216124826914795126824) (lf 7852499029) (lf 1121530463204868280)) (node (lf 819738705199775878) (lf 100617260679318) (lf 50583642390554) (lf 3162451)) (node (lf 352291) (lf 680003) (lf 127558852821190) (lf 16644333688)) (node (lf 32438747488267) (lf 7315497035) (lf 62129655578672) (lf 32438747488267)))) (node (node (node (lf 4764917767) (lf 3288703019) (lf 5369315342) (lf 63779392602162)) (node (lf 1204243) (lf 100617462112403) (lf 122610110882003) (lf 3293443)) (node (lf 50031738740763) (lf 136901614182553) (lf 6241869901) (lf 10200793112)) (node (lf 56628003282983) (lf 98531217821732469624815622) (lf 136904835915945) (lf 14362001472))) (node (node (lf 13490266249) (lf 8707709976289488486540) (lf 63227757764691) (lf 7852679221)) (node (lf 14161436819) (lf 7852204085) (lf 1777753) (lf 3326245)) (node (lf 981886983751221386) (lf 103916399583387) (lf 1859683) (lf 11677319198)) (node (lf 127005338427527) (lf 15638012103) (lf 130307900334251) (lf 15369715802))) (node (node (lf 13624369291) (lf 96768768688270) (lf 133605092909203) (lf 66528238829624)) (node (lf 47830836371463) (lf 30790016974886) (lf 136903762043033) (lf 3211577)) (node (lf 2080563215) (lf 103916399665309) (lf 2007269) (lf 524323)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 132507057873101) (lf 136355146301546))) (node (node (lf 3154239495) (lf 11879702697) (lf 14295916693) (lf 7852499005)) (node (lf 84122774184073) (lf 35737953558569) (lf 121510733439179) (lf 3318163)) (node (lf 1400995) (lf 11953940565911115726914) (lf 127008761233574) (lf 12214337590)) (node (lf 90068884478223274941366282) (lf 14027432139) (lf 132507057856689) (lf 90068884478223274941366282))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 15906513101) (lf 1085497268139327664)) (node (lf 11879440525) (lf 1080961229026328744) (lf 14832803989) (lf 7248511036)) (node (lf 828746454143238280) (lf 66524816023605) (lf 999920078253867210) (lf 3309929)) (node (lf 1417379) (lf 1876173) (lf 66527500755017) (lf 131953610063926))) (node (node (lf 10134610055) (lf 7315365933) (lf 7583965261) (lf 133605898215603)) (node (lf 5570256915) (lf 102816619585683) (lf 119311441649815) (lf 3277079)) (node (lf 85232590957988797898440714) (lf 1116994424494424216) (lf 121510733455517) (lf 119856968712216)) (node (lf 56628540137479) (lf 117661167575174) (lf 8855486620552901755048) (lf 15704342592))) (node (node (lf 5033287691) (lf 26391433527334) (lf 63228026183699) (lf 136905641320629)) (node (lf 117108525703317) (lf 16443154611) (lf 5973401625) (lf 3326247)) (node (lf 121508719730843) (lf 846779546229620890) (lf 133606435250403) (lf 14362001438)) (node (lf 8486322021408760414342) (lf 15638143177) (lf 129758144315562) (lf 15704342629))) (node (node (lf 95118293049483) (lf 62125695688749) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 100615582834835) (lf 101717107957911) (lf 1117012018828214424) (lf 3195205)) (node (lf 253977) (lf 103915929829532) (lf 57181517660198) (lf 15435874339)) (node (lf 15637881001) (lf 128657491853515) (lf 1080994218402152620) (lf 15637881001)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 15906480269) (lf 1990771)) (node (lf 14027202697) (lf 63225878454323) (lf 48934106587159) (lf 17249009904)) (node (lf 972878684850667656) (lf 94300641436780481642561560) (lf 990912328639266970) (lf 3285391)) (node (lf 1876137) (lf 5839069255) (lf 108807456308923179341512744) (lf 12483076154))) (node (node (lf 13355901063) (lf 15906218155) (lf 7583965261) (lf 1099011914909499570)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 122609976533143) (lf 3293467)) (node (lf 120407060603019) (lf 33539064422427) (lf 121510666272924) (lf 131951596797976)) (node (lf 96218610196615) (lf 5436416071) (lf 59930565173291) (lf 14630469699))) (node (node (lf 10403029131) (lf 97318524510375) (lf 133605092925651) (lf 1117027413064843444)) (node (lf 30238650343447) (lf 12685058197) (lf 8120901705) (lf 3326251)) (node (lf 990878240020267148) (lf 35738222026797) (lf 827491) (lf 15435874334)) (node (lf 7046766631) (lf 1663051) (lf 7584194667) (lf 16242221170))) (node (node (lf 13758734477) (lf 62126769446957) (lf 7852433491) (lf 1153058410180968664)) (node (lf 118209782161559) (lf 101167352135830) (lf 50033349713947) (lf 3342663)) (node (lf 532505) (lf 35738154893360) (lf 128108608643239) (lf 16107462768)) (node (lf 32438747504683) (lf 1679437) (lf 62129722695729) (lf 32438747504683)))) (node (node (node (lf 2617368583) (lf 8633859947400709554314) (lf 5436399631) (lf 63228563054643)) (node (lf 114361021612172) (lf 92487031301390908245950482) (lf 48384350765078) (lf 3227907)) (node (lf 50029859659795) (lf 136901614297257) (lf 6241869901) (lf 3187075)) (node (lf 1026919682631073954) (lf 5839052807) (lf 132506789404873) (lf 131953878499386))) (node (node (lf 92919001325703) (lf 12684992653) (lf 131955422757064) (lf 66528306159701)) (node (lf 14161207443) (lf 4094074931) (lf 972895731106496662) (lf 3227941)) (node (lf 981870491076804746) (lf 32989308600346) (lf 761937) (lf 119857237147676)) (node (lf 127004935774343) (lf 7047159881) (lf 59380809351210) (lf 126458199326806))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 133604958691475) (lf 66528305946681)) (node (lf 47830836371475) (lf 1499191) (lf 119311441764505) (lf 3162419)) (node (lf 990895282651824268) (lf 4094124061) (lf 1876195) (lf 16643981342)) (node (lf 11879653543) (lf 6107521035) (lf 7584194605) (lf 131956831289446))) (node (node (lf 3154239499) (lf 11216124835161333661736) (lf 14564368595) (lf 1153058409375531192)) (node (lf 963853893275631750) (lf 1515577) (lf 50033282596890) (lf 3293523)) (node (lf 417827) (lf 811075) (lf 127558852821158) (lf 11677466670)) (node (lf 58827831894059) (lf 6241787981) (lf 62129655382064) (lf 58827831894059)))) (node (node (node (lf 9597689991) (lf 4094009387) (lf 5369282574) (lf 63228495937586)) (node (lf 1812127763) (lf 133602945179827) (lf 119311441748167) (lf 3326211)) (node (lf 50031738707987) (lf 833265998702641304) (lf 6241869853) (lf 10939990040)) (node (lf 56628540153895) (lf 127008023060679) (lf 136905372803273) (lf 14630469696))) (node (node (lf 900812294652502150) (lf 1433647) (lf 63228026200147) (lf 8121131093)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 5973401685) (lf 3162407)) (node (lf 1286173) (lf 102816351084699) (lf 63229100089443) (lf 12214255646)) (node (lf 127005875298439) (lf 13490512009) (lf 130307900137643) (lf 126458467762266))) (node (node (lf 13624500363) (lf 96768768655502) (lf 133605361344659) (lf 66527433523256)) (node (lf 47832447049751) (lf 30790016974870) (lf 136903762026649) (lf 3277113)) (node (lf 17044242358287) (lf 103916399599773) (lf 1892455) (lf 1335360)) (node (lf 12416589993) (lf 129207314784459) (lf 132507057873069) (lf 12416589993))) (node (node (lf 3154370575) (lf 132503030849705) (lf 14832836821) (lf 7315628093)) (node (lf 119307280507029) (lf 35737953558553) (lf 122610245066955) (lf 3162467)) (node (lf 1466531) (lf 1679561) (lf 1908841) (lf 117659958689846)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 141303419347121) (lf 90068884532266470469812234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a3efc42d0835 0x44c1a147e18782 0x1f962a385748fc7 0x19623f3c4db0715) (w 0x7742d547e98b02 0x1fb6208838a8fd7 0x1fbe07382ab05dd 0x91a3f8c20f04c1)) (q (w 0x6e417947f38346 0xe3424a47f581d6 0x1cf410787408fef 0x1fee07684b88ff3) (w 0x1d043fec1f70491 0x20060de857a8fff 0x200e0bf82ad0021 0xa5c35987170dad))) (q (q (w 0xc0416e42978306 0x20161a8836e8daf 0x1a0a403c2cd0c9d 0x12e2404c64106a6) (w 0x197a405c3b90782 0xee41d4480d8b02 0x1f0c13d8604901f 0x1f8a408c5cd0b9e)) (q (w 0xb0415747e38696 0x20560dd85769027 0x4240bc4dd0ced 0xc5408347618ec2) (w 0x206e19882e29033 0x1e34095812f0021 0x1d94008481d8eb6 0x4c4094812d0ecb)))) (q (q (q (w 0x1d7c008481d903a 0x1d6e3ad80108ebf 0x1af41be86a10dd9 0x1f9e26b87e6903f) (w 0x4e2410c4590961 0xcd209cc13b0016 0x2cc07c413b8512 0x2096101825c9047)) (q (w 0x19ca413c1bb05e9 0x7740cb482989ba 0x1b7438c86b49057 0x1a6c36c482d8306) (w 0xdf234dc6b90532 0x1a8435e46b98dca 0x15413046a18306 0x1574323882a8d7b))) (q (q (w 0x1b660bd86730cee 0xd02415c55d0c55 0x12d2417c34300b6 0x5fc17a483188b6) (w 0x83c12c483382f6 0x20de10785c6906b 0x1eda41cc5470b89 0x15ea3dbc7b90b2a)) (q (w 0x32a3dcc1b10b32 0xb3e16784870292 0x98241dc1bb0af5 0x11043df483d8376) (w 0x11043d547d98fb2 0x1af41a2483f8f3e 0x20cc00846bd841a 0x1d5429f87509067))))) (q (q (q (q (w 0x32e16280ca9083 0x18a2421c529029d 0x182a422c5570aba 0x114425a480f901e) (w 0x712424c4d7108f 0x77430541c582f6 0x18141e185a89097 0x1574338484d8c12)) (q (w 0xa9c177484f8ab2 0xf1c305485181ce 0x171c2a648538782 0x101c2f5485580ba) (w 0x7dc19b48578ab6 0xc940c6832290b3 0x14402b80908647 0x216e2e68604864b))) (q (q (w 0x21760c581910641 0x217e0f682890681 0x17a2430c1e70799 0xb241a148638ab6) (w 0x1c5c34848658582 0x60c00186b310cf 0x21ae0f881f910d3 0x1d5a31bc6370cb9)) (q (w 0x7dc126486d8c6a 0x21c60cc856a90df 0x1a4634986910005 0x1872349c6330d05) (w 0x8a410c48738c6a 0xbfc180873090eb 0x70e0bd81c285ff 0x932398c3050e39)))) (q (q (q (w 0x173434348778346 0x21ee0d1856a90f3 0x152e0c085570a95 0x21f602d805d0b95) (w 0x21fe02b80590b95 0x982440c6330c35 0xc043a1488383da 0x1f9c07484b2910b)) (q (w 0x221e2bf83cc8967 0x972444c1330a15 0xcd2445c22b0462 0x7dc2dc488d8526) (w 0x224623d8464911f 0x1bd2449c1a305b9 0x1bc237ac6e50e2e 0x173c34346f18e2e))) (q (q (w 0x225e18287ac912b 0x17da44cc4590a21 0x11fc1c5489b8b9e 0x18d433787ac913b) (w 0x78c2d4489f8c66 0xc9a450c6030c12 0x171c3d348a38316 0x19dc166864c914b)) (q (w 0x14fc3d348a78cde 0x79c2d348a98f4a 0x712455c66f0ce6 0x22be17788ad83b2) (w 0x1c7c00848b185ea 0xc43386e48e3f 0xa4443446e586fa 0xb4432748678516)))))) (q (q (q (q (q (w 0x6160c280109167 0xd2245ac2a905e9 0x207c0c148b78552 0x15262ab8548903f) (w 0xf60c7803d0715 0x14ba45cc3bb074d 0x1fea296c52d070a 0x1214314452f8fce)) (q (w 0x22ee229850b0ff7 0x22f633781e70ce5 0x25234dc69b0305 0x142a45fc405081a) (w 0x18c2460c51107fe 0xa7417748c38552 0x231e31a865c918b 0x13ca464c51909e1))) (q (q (w 0xf5c37248cb8882 0xee42bd48cd87a2 0x151c31448cf8786 0x141c02e83ea91a3) (w 0x102c2f448d38a16 0x12b4253848a8bd3 0x235e216841c91ab 0xfa46cc5cf0b69)) (q (w 0x182a46dc025077e 0x237e34488dd8b2a 0x1b92470c11d09e9 0x17a221dc4430876) (w 0x238e3058603046a 0x16ea472c3690cb9 0x80c0cb48e787aa 0x23a60de81b10022)))) (q (q (q (w 0x23ae16382d10681 0x26c04b801f007d 0x23be28c84f491db 0x1a12478c2f70cb9) (w 0xaa431548e591ca 0x23d61b5868691e7 0x193a47bc42d0be5 0x23e63148631058e)) (q (w 0x1dda47dc5190d01 0x126247ec73d02d2 0x34c24c48ff81be 0x240e03180609203) (w 0x15da482c213116d 0x24260da89078b32 0x712485c4e90a65 0xe5424c490d83ae))) (q (q (w 0x24461d484b6921f 0x244e0d9831505e5 0x41a376c6ed06f9 0xe141f44915806a) (w 0x17ac0db8906922f 0x14f42e54907832e 0x246e2c085649233 0x17ee34685fb0cdd)) (q (w 0x23da48ec68d0d15 0x1ec0b0491f8b02 0x248e10988029243 0x12c2492c4230835) (w 0xbc25a49278752 0x19142fd49298962 0x249e49489268bf7 0x17da495c263012d))))) (q (q (q (q (w 0x12f429d492d885a 0x24c601681c4925f 0xce2499c2ed05de 0x6344984935823a) (w 0x1592498c2ed05de 0xd4419949378afe 0x24ee1ca84949273 0xbca49ec4391191)) (q (w 0x76433b493f83be 0x23da4a0c59d0aee 0x6d42bb49438afe 0x18aa4a3c59d128b) (w 0x14ea4a4c647053e 0x253628c894b885a 0xe9a4a7c68f0d15 0x15d44a8c5770062))) (q (q (w 0x15d43f5857c92a7 0x1654346866e8fd7 0x24be216892e92ab 0xdf24abc1dd0b4d) (w 0x14f431449598dd6 0x2576219860892b7 0x144237ac6f506f9 0xe543ef495f826a)) (q (w 0x258e06f82de92c3 0x122a4b2c5d50be5 0x17c1f44967818e 0x1a124b4c5c50b86) (w 0x1bf438685db044e 0x1bae212837d0dd6 0x1fa24b2c42d12c9 0x247e4a5891f0cf2)))) (q (q (q (w 0x106a4b5c5130a75 0x15fc32c496d872a 0x25c61e787de92df 0x180a4b9c38d0fbd) (w 0xb417649758b2a 0x1741f4497785de 0x32e05780ca92f3 0xaca2a4c1810a91)) (q (w 0x5ec0e042b382fe 0x19362ae864c8383 0xac22a6c1810a99 0x5f410a42b182fe) (w 0x8660be8218842b 0x71a10bc17d042d 0x5fc15741c782f6 0x201e2ae8806855f))) (q (q (w 0x169a327c55d0c9d 0x15642d545a78ab2 0x17ae2ad85ea8b57 0x179a2f2c55b0bc9) (w 0x15642d445e78ab6 0x204e0bf88128b53 0x21d244cc5311131 0x1214459487582fa)) (q (w 0x7f60ba81fc9167 0xe722c7c5510b1d 0xdcc1ee439d86e2 0x7fe0ba81fe87bb) (w 0x164a2c8c5510b21 0x155432145938aa2 0xa660bb82988c87 0x11322edc5530bb5))))))) (q (q (q (q (q (q (w 0xdd4224444d86ea 0x112e1ba844a8893 0x6a20d5c1730355 0x5e42a141a982e6) (w 0x15060bc85408a87 0x21222a2c1790a89 0x3ac489484981d2 0xa5e0bb82969227)) (q (w 0x2152474c17d11d1 0x5d443548558302 0xdce1b988cc90d7 0x240221dc3750875) (w 0x2448348cd898e 0x1a7634e80029203 0xa34fc69f0005 0x1a5c00146958d2a))) (q (q (w 0xe34c80028d2f 0x60a34cc6b30305 0x1adc0c146b38d6a 0x60e35d81828d6b) (w 0xdf235bc6e706f9 0x1c5c37f437d8dd2 0x1a8e38b86a28d77 0x1afa354c7170d51)) (q (w 0x1c5c36446bf8e2e 0x1a5638c86948d93 0x1ada359c7190d65 0x1c5434b46b78e32) (w 0x1ad638a86b48d2f 0xa361c70f0d85 0x1c3c1be40038e1e 0x1abe37e86ae86fb)))) (q (q (q (w 0x1bda358c6fd0d61 0x1bf434e46e78dfa 0x1ba637e89588d3b 0x1b3a363c6e30d8d) (w 0x1b8c34f46cf8dc6 0x5ee0bd80108d3f 0x420c4c1890021 0x5f400841818302)) (q (w 0x5fe0bf801082fb 0x420c3c1870021 0x1dc400846e38e76 0x1bf63b780108def) (w 0x4237fc7750021 0x240cb40118ed6 0x3600681968013 0x150a007c00f032d))) (q (q (w 0xddc2a0419786ee 0x150e1bb85448a83 0x15020cbc54f032d 0x153c2a145418a9e) (w 0x15162ab854c8a87 0x21522a6c55d1165 0x156c480470f80b6 0x1c5e33c85f28e2b)) (q (w 0x13dc24d815f0841 0x1cee0df82ae8e33 0x2f40bf83a508c5 0x1dbe1ea896c8ed7) (w 0x7123b8c2e71025 0x240bf47758046 0x102c3044855801a 0x161c2c4881e9167))))) (q (q (q (q (w 0x241e02d82169203 0x85a4acc8ad05e9 0x25b61a483430456 0x1f8e34287e309e5) (w 0x18c23fdc4790ff5 0x1a824bdc62b08f6 0x147c343497d86b6 0x19144aa497f86ae)) (q (w 0xe5c1c786e49303 0x256e21c895a9307 0x18b24c2c0bd08c5 0x10e431649878c9e) (w 0x262e0f9881e9313 0x2636338856f05d9 0xdca471c59511c5 0xf54278498f888e))) (q (q (w 0x264e2e685c29323 0x172c4cac22f0bd5 0x26660698496932f 0x19724cdc02902f5) (w 0xe3c1b9499d860a 0x1c1a4d0c397133f 0x1a7c38447078dd2 0x176c374870c9347)) (q (w 0x1acc382858e8e1b 0x269e2e78682934b 0x207e2eb85d5103d 0x17ca4d4c2630bf1) (w 0x18cc33949ab8b9e 0x26be01584ba935b 0xe7237ac6f50895 0x7542c749b18032)))) (q (q (q (w 0x1a024d9c65d0cb2 0x74432d49b58c6a 0x1faa4dbc58d0bf2 0x173c34049b98952) (w 0x12c405b84669377 0x1c2c2ed49bd8972 0x1c2e16383428bb7 0x15d24dfc43909e5)) (q (w 0x10cc1c549c1873e 0x18241e186049387 0x112c3738700938b 0x26c420d444b832e) (w 0x8c04949b1883a 0x27262a388f8938f 0xe5c24c80150841 0x27362a385c29397))) (q (q (w 0xbca4e7c0ef0971 0xfcc20d49d1836a 0x5434f49d387ee 0x275620f841b008e) (w 0x125424c80a30899 0x11344ea86f893af 0x276624a84990146 0x276e2ee83df0b85)) (q (w 0x107c20d804707b9 0x2776201809287bb 0xfee1fd83f30b69 0x1a2a4efc6a10e11) (w 0xe40f549e18a62 0x4d41f2850e93c7 0x15f41de857693cb 0x193c403893093cf)))))) (q (q (q (q (q (w 0x27a6168864e9263 0x151c4e683ff12d1 0x27b61d284b893d7 0xd241a282c30561) (w 0x27c6096834493df 0x30405f49f38426 0x143405d846493eb 0x15fc1c6857493ef)) (q (w 0x9c4184880493f3 0xfa4005846293f7 0x27fe06e837293fb 0x207c184827106dd) (w 0x1a1c34286410c7e 0x170c10485ea9403 0xe7c4de4a038b96 0xf3c2864a058702))) (q (q (w 0x28261f5850c940f 0x216a505c2a905d9 0x149c1c5485b84c6 0x102c4ca4a0d8a52) (w 0x19c24cac5c30b96 0x7f2507c2f70c66 0x1ae2508c6b50d96 0x1642509c3dd0de2)) (q (w 0xdb416e47078e0e 0x15d401881c0942b 0xb041594a178aee 0x238a50cc2f505e6) (w 0x35c24d48e38d1a 0x167c1c54a1b888a 0x136426a838a943b 0x287e0ae841e89b3)))) (q (q (q (w 0x172c2f0805b0429 0x166c4e04a218b86 0x148425f853a9383 0x15d41dd89529447) (w 0x138426f838a944b 0x229e24288a6944f 0x28a62ca868d12aa 0x1f8623f84050fc1)) (q (w 0x142a4fbc9f70a0d 0x2e41584a2b8256 0x264a516c341068a 0xa9c17a4993879e) (w 0x11ec2b884b6945f 0x3bc33b867305e6 0xc4c3394a318632 0x28d621c84b69467))) (q (q (w 0x28de1ae829b0685 0x19da51cc2d10c99 0x28f62ce8a3b862e 0xc7451fc039021d) (w 0x290e29e85c49483 0x263a522c42d1355 0x108c305498f887e 0x292601788b8948f)) (q (w 0x24ea525c4a30ae9 0x108c3044a4d8882 0x28ce3238a32949f 0x108c528c2830c11) (w 0xaa4104834094a7 0x295e4a08a1694ab 0x183252cc45f0c61 0x141a306c5e30506))))) (q (q (q (q (w 0xd0a52dc40b0802 0xa8c3164a5d8552 0xa2416e4a5f8c8e 0x298e035809094c3) (w 0x29962ef82830c09 0x261631489850c55 0xe2a533c2a91265 0x8bc10a4a698bba)) (q (w 0x29b61ad886894d7 0x1b4a537c64b0ce5 0x71213ac2750d66 0x532538c5a10b2a) (w 0x177c5284a7380d6 0x2666263899894a3 0x29d633b831914ad 0x143253bc2d10685))) (q (q (w 0x30c05f4a79941a 0x29ee31a86848187 0x29f613782710d41 0x29fe2c4819f0acd) (w 0x1c4637487110c85 0x14ea540c3ff1139 0x11cc3884a838846 0x19143144a85857e)) (q (w 0x1a02544c44f150f 0x1442542c687150a 0x18a2545c45f0266 0x77c3054a8d88a6) (w 0xdfc1c284e2951f 0x138e1e384e29523 0x18b2549c2c3055d 0xab41a44a958c66)))) (q (q (q (w 0x1a242ca8a74952f 0x2a6e0fd85ba9533 0x119a54ec45f1455 0xf1c3f54a9f88ee) (w 0xc7433b4aa18aea 0x75c0e04aa38b3a 0x2a9e2208496954b 0xd0a554c5810bf1)) (q (w 0xa241764aab9006 0xe2c2058602955b 0x28e62428a38955f 0x1acc139c6d304e5) (w 0x2ac6240864c8da7 0x78c2d54ab38ce2 0x18fc40f4ab5878e 0x151c3f54ab78c82))) (q (q (w 0x193c0c885ea9573 0xb405b817a9577 0x2afe0b4873e957b 0x1e22560c1ed0491) (w 0x83c1a4430b8616 0x2b0e2a385ca8f13 0x972562c3570d0d 0x163440f4ac783da)) (q (w 0x29414b4ac98b16 0x45408c869e9597 0x2b3e15e8684959b 0x2b4613282690d31) (w 0x2b4e08b811b0d39 0x2b5613282690305 0x2b5e1a282c30691 0x94e01482531549)))))))) (q (q (q (q (q (q (q (w 0x2a9624084770c51 0x18256cc08304bd 0xa0412e4adb8422 0x2b7e107834495bb) (w 0x972570c5471549 0x21d41304ae384f6 0x2ec283487584be 0x1a344ba4ae58a1a)) (q (w 0x2b9e0d8857692eb 0x172c2e2840107d1 0x2bae156834295d3 0x2bb60a980ad02ad) (w 0x265e4e68547132d 0x2894577c3c70715 0x18aa578c54715c2 0x1a02579c2a30c8e))) (q (q (w 0x256c46c4af58ca6 0x2bde0d8825892b7 0x2be61a280b90681 0x19ba1abc3570e65) (w 0x2af425c48a7914e 0x9ec4264afb8962 0x6641304afd8316 0xe2c23f850a95ff)) (q (w 0x2c0e16183669603 0x5fa582ca9f0971 0xb1c1574b07816a 0x1a0a584c6310c52) (w 0xeec1d44b0b8ba6 0x2c3e25d84b5161b 0x11643184b1188b6 0x2c5610689ee9627)))) (q (q (q (w 0xbca580c8c11601 0x5ec1304b178376 0x8bc3024b1982fa 0x15f40ee81c09637) (w 0x29ac2e14b1d8aea 0x6744344a6b8b96 0x1b2434c4b1f834a 0x2c8614982dc8d93)) (q (w 0xdde1bb854f10d1 0x2c32591c2410665 0x2c3625d84b50056 0x15f2592c2390bd5) (w 0x2c02593c0290056 0x2c0625d84b5073e 0x15f2594c39f0971 0x11e42864b2b805e))) (q (q (w 0x2ab2596c95f08ca 0x91c1998aad8332 0x2cc623c8464965f 0x15da599c0b70c59) (w 0x6641234b358b2a 0xa2c1a98332966f 0x29a64298a689673 0x186a59dc5710389)) (q (w 0x2bbc3384b3d8a7e 0x2bbe1578813032a 0x172a59fc4ff0d15 0x26125a0c5c50802) (w 0xf7c5a1c68b093a 0x1f5a5a2caa50c52 0x1c447b878710ee 0x173420788fd012a))))) (q (q (q (q (w 0x2a941c5857f0b86 0x169c0f181e90ab2 0x10b42fc47d7878e 0x2d261ca841e968f) (w 0x7b41078b450fad 0xabc2ac8aa50716 0x2f41e385a7031a 0xe2a3ebc62b0c52)) (q (w 0x156455283c71682 0x2d2e06f8496968b 0x17223ebc7d71689 0xc7442a85e10412) (w 0xdfc1c383df09ca 0x144c4a54b458582 0x2d3e03f841e969b 0x11645a28b3f1405))) (q (q (w 0x1f5c3388813154a 0x2d0c3158629017a 0x1d4a3ebcaa50c52 0x15fc47b87b71696) (w 0x1edc47b87868f6f 0x273451285cd0afe 0x1a2c24e898509fe 0x12f431484390abe)) (q (w 0x101c21b47b7954a 0x12744c284ff0b86 0x1a2c1e08aa50c52 0x19c23dbc7b70fae) (w 0xe2c2d2885303be 0x2bcc104855b10aa 0x13fc57785c30b96 0x247424e898513b6)))) (q (q (q (w 0x18a405e8aa50f6e 0x177c2e247b78c56 0x280e4bc83448faf 0x114c2e282390b96) (w 0x21541048b410716 0x19cc40988bd0582 0x19bc2ac862b017a 0x2c72577c6290f6e)) (q (w 0x2d0e1f48005074e 0x2cfe3148b3f1309 0xe0459f84591405 0x172c2e2823915de) (w 0x215440982091682 0x156445e86730582 0x18a405e87b70cde 0xe5421047b78c56))) (q (q (w 0x2bbe0b687329407 0x2d042e5850512f1 0x2c941a24979867e 0x1d0a592cb410b8a) (w 0x25e45924b3f80fe 0x172a4bcc62b0c52 0x2437b4b4592e2 0x1d6a37bc7cf001a)) (q (w 0x1d6e3c8800d0012 0x240be817b04b1 0x1d340064b51801a 0x2d563a6800896a7) (w 0x2d4e5aa8b530dc5 0x97412c80551335 0x1d6e007875a9337 0x2d425aacaf91335)))))) (q (q (q (q (q (w 0x2d541a24b51801e 0x2d445abc20116ab 0x3c5a94b598e9a 0x3c3af4b538e9a) (w 0x804106800916b7 0x345ad4b5d8f46 0x266a5adc7a30012 0x9e44cd4b5f84f6)) (q (w 0x6e407582f496c3 0x18ac4bd880696c7 0x2d9e203886296cb 0x1e7a5b4c6050c16) (w 0x8ac1a14b6b87aa 0xb941904b6d8692 0x14425b7c1d90582 0x279c1d34b71817a))) (q (q (w 0x2dd62a3857c96e7 0x2dde3d283950f39 0xd025bcc5470aed 0x76412c4b7b8592) (w 0xe342be4b7d83be 0x2e0623c846296ff 0x2e0e130820510e9 0x2e16100888b0689)) (q (w 0x106a5bdc2c116f5 0xf5420e4b8787aa 0x2e2e22e8b0e9713 0x2e3628888c107d5) (w 0x13ca5c7c1b905e9 0x149439b4b918a32 0xf4421d47378a32 0xe40834b9387ae)))) (q (q (q (w 0x2e5e040825c972b 0x76412f4b99841a 0x2e761078ae89737 0x26225cfc20f0b95) (w 0x173c3a849898c66 0x9641078b689743 0x12d449480f49747 0x2c9c0de825e974b)) (q (w 0x2ea60d78ad8974f 0x804106817d16a6 0x2eb6040817a9757 0x2eac12e82590106) (w 0x20c04086e29757 0x6bc0418256975f 0xb412f4bb184fa 0x8bc5a94bb3804e))) (q (q (w 0xbb45d98b06976b 0x6445ac4bb785e6 0x2d6611c82350316 0x255a5dcc2050fad) (w 0x2eee3388673078e 0x12041c089570ced 0x14325decbbb0c9a 0x2f061f28bbf825e)) (q (w 0x2f0e2e2805f0b85 0xb44475805b0685 0x15c10c48eb858e 0x62c5be8bc584be) (w 0x2d4a5e3c1df03b2 0x4225e4c283050a 0x16543024bcb8076 0x2f3e466871c979b))))) (q (q (q (q (w 0x1d225e8c4a505e5 0x18bc3aa4bd387aa 0x2f561ea84f48c5f 0x142a5ebc4350715) (w 0x1c1d44bd98262 0x16da5edc467137a 0x14643a44bdd83ee 0xf1c1dd87e497bf)) (q (w 0x2b843a688f897c3 0x2c5354be38a8e 0x2f960da81b1055e 0x18c4323892316a6) (w 0x15da5f3c5470c52 0xd2c0aa4be98b3a 0x2f942bb4beb8e66 0x8bc4918b530b32))) (q (q (w 0x151c4e685cb132e 0x434398865a97cb 0x151c314863317c6 0x14c458047318eae) (w 0x79c0f487309603 0x8540d885770afe 0x1cc602f854716a6 0x2c041f4838511f1)) (q (w 0x81450b83bd074e 0x2d439f87310316 0xa9415580b9015e 0x151c3a68007017a) (w 0x79c179473180be 0xe143b588f897c7 0x17c3a6876b87d2 0x5541ab4bed8a8e)))) (q (q (q (w 0xce4089833306af 0x2f8c5a9822d0456 0x18a43248489055e 0xf7c1c587fb08a6) (w 0xc4017895317da 0x1cc437183a50746 0x7b42a3874d0e82 0x2f3a398c28900be)) (q (w 0x114c3148489021a 0x1d341ef838b15e2 0x1dac3a3838d0a8e 0xbc5a9895303ce) (w 0x1cfc1d283a3004a 0xa8c15488030412 0x17c2a3874d0e62 0xe9c00384628e63))) (q (q (w 0xe9422e86e28ed7 0xe2c1ef876a979f 0x25a422f86e297c7 0x2f3c5f1837f0746) (w 0x17c398863112f6 0x1cc62a3874d0b7e 0x2fb622f83e50dc5 0xe8c47c89fd93fa)) (q (w 0x2d043a68381073e 0xe9a5f7c5470e62 0x1c05c80b51602 0x62c3eb85aa9603) (w 0x1b8c1d2871512a6 0x114c31486491602 0xe2c4bd85c507ca 0x1d343988b4117de))))))) (q (q (q (q (q (q (w 0x147c5f54b018a8e 0x18cc24486810d06 0x1741d3844f0c52 0x1d241f4800500a6) (w 0x2fbc1c587fb1602 0x1cc42e28b410b9a 0x2f9228fc5470e9a 0x25ec22786290c92)) (q (w 0xbba398c547070a 0x285c14f8b0196ca 0x2525f2c18d0b56 0x15dc0f18beb83d2) (w 0x2d4c31582af036a 0x23e42568be50c9e 0x1cc41c585dd080e 0x8441098051074e))) (q (q (w 0x1d34002800b10fe 0x147c2e589cd045e 0x1cc447c4be58a8e 0x151c3a683a5179e) (w 0x1dac47c47318a3e 0x97c10a476b8a8e 0x265c38a85fd0546 0x2c9c2e589cd045e)) (q (w 0x1dac2a3897b070a 0x1cc44a983a70ae2 0x147c2a3874d17ca 0x18a432487148ed7) (w 0x25238ac38508a6 0x103c20385ab03c6 0x9438a838b13b6 0x1d344a983a7164e)))) (q (q (q (w 0x147c2e589cd045e 0x1cc238ac76b0a8e 0x1dac38a889900b6 0x1c562a3851f0b96) (w 0x1cc612382630129 0x21fc10880510e7a 0xee428f85cb03da 0x1c544f38199077e)) (q (w 0x117c47c451f8a8e 0x2674177873e8ed7 0x2c4086871d0996 0x23e440380bd157a) (w 0x1b8c3b589850c66 0xefc4f387470a3e 0xe041dd839f0746 0x151c3a687570e2a))) (q (q (w 0x1a344a08b528163 0x27342e58997045e 0xdfc1dd83a313fa 0x2c432386450a8e) (w 0x27342ce8bb48a3f 0xe2c5f189531682 0x151c3a68bcf0a3e 0x147e05886470c8a)) (q (w 0x16742bb803117cd 0x151c4e6822f16a6 0x248c10a47158162 0x16742bb80310362) (w 0x1dae058854716a6 0x285c01882ab0dc5 0x25cc3a948078aee 0xf3c1fe840112ea))))) (q (q (q (q (w 0x1d341c58b410e2a 0x151c05886470c8a 0x1a0c28983568e2b 0x173411d82390d02) (w 0x62c40382050b8a 0x1a342f543578a8e 0x2d4c3b589410b8a 0x2e4057874106ae)) (q (w 0x166c1d186e31006 0x18c438a837f0776 0x151c31986470a3e 0x266438e43578162) (w 0x1cfc3db8669021a 0x18ac14f82c1058a 0x147e2a386290872 0x245a38ac66b05e5))) (q (q (w 0x1a2c5358be309fe 0x2f415787151706 0x151c4a986290c56 0x1dac10489788ed7) (w 0x16742ca851f16a6 0xc4012802f12a6 0x1d1c37183a3164e 0x18a43158bcf017a)) (q (w 0x2c42a3874d06ae 0x1d4c1c68b4486af 0x151c1ab820b0fae 0xa7c4a38b530747) (w 0x2c9228fc5470162 0x2d645a9476b8d1a 0x166c3b5894114ae 0x2d0402e838b0776)))) (q (q (q (w 0xabc49185cb0b8a 0x151c3a686450c8e 0x2c41ab800b000a 0x24e43a0476b8a3e) (w 0x1d0c5a081ed1246 0x1edc3468bc30bd6 0xa2428f876b0746 0x2c41ab80050a8e)) (q (w 0x75c0ed80948747 0x1445a988570a3f 0xe7c4fe476b845e 0x1d342e58b410716) (w 0x25ec3188357000a 0x1daa403c5470746 0x15dc02f89cd10fe 0x201c1058b530b3a))) (q (q (w 0xe8c315864706ae 0x25023b5c5470162 0x1774346838b10a6 0x16742bb81d70ed6) (w 0x17c10589cd16a6 0x18ac4bd8647100e 0x1d3405883570746 0x165c1c540b18a8e)) (q (w 0xdfc4cb43578bba 0x191c1d1c3570b56 0x2d4c14f862b12f6 0x84410589cd163a) (w 0x7743a6800500be 0x2c43f285470afa 0x2f40de86e28ed7 0x2bcc314862b042a)))))) (q (q (q (q (q (w 0x6f410a48078c8e 0x18ac05e82a30dc6 0x19241d149178c52 0x16fc5a98807122e) (w 0x15f40ee874d045e 0x1dac05887e50a8e 0x1cfc182865a8747 0x1cc2182c757037e)) (q (w 0x165c1c583fd0806 0x43438e45bf8e9a 0x8c2df8aa1060a 0x15fc39e8b1d164e) (w 0x27340f681990fca 0xbbc16986330746 0x1d3432488f9157a 0x201c48b82c7059a))) (q (q (w 0x2c42be876b0322 0x23243a443058a8e 0xc140de8bed0b7f 0x245c32488f90872) (w 0x15f43a68191100e 0xf3c3b580b10a8e 0x1b8a182c3a3139a 0x1cee05e87318e76)) (q (w 0x166c1c583df0b7d 0x1cec315897b0c9e 0xf3c3b5874d0872 0x2d4c10483a3139a) (w 0x151c2be81dd060a 0x2c721d1c0b10fca 0x15f439880070556 0x16fc1d186308b7f)))) (q (q (q (w 0xc145a982050412 0x151c2be81dd0ed6 0xaba182c0b10fca 0xe8e0c881bb16b2) (w 0x2c42df887f0129 0x2c9c04a45bf8a8e 0xe8c2df82a9163a 0xf0c1e5864f0c56)) (q (w 0x15f40ee85ab0702 0x8d40c880b10fca 0x17145a085eb0476 0x232204ac547060a) (w 0x1d2421c85cb079e 0xe2c322862908a6 0x2d0405887e50b36 0x2543a68547060a))) (q (q (w 0x14c02e8154812b 0x1ccc5a181bd0dc6 0x113c229874912fe 0xb0c16286290e82) (w 0x25ec324829f0546 0x1f5c1ab8b530ff6 0x7743a680950b2e 0x2d0405887e50afa)) (q (w 0xc142e285cd0b96 0xa944bd40958a8e 0x1d343eb835716a6 0x2c43f2857d03ba) (w 0x2542a383050b8a 0xe043228ab88747 0x23e42cd838a8b7f 0x1d3405e86290b7e))))) (q (q (q (q (w 0xc145a080b10fca 0x2561d180950a8e 0x25ec1c5859b1575 0x2d041d180950c56) (w 0x2c43f283050b8a 0x4f204ac74d0a8e 0x19dc3ab40b180ba 0xd92182c4bd098a)) (q (w 0x15aa1b1c3630322 0x2f415943658a7e 0x249a1d1c2c70c4a 0x9622dfc4b1077a) (w 0x2d4159473180ae 0x43a39dc2f305da 0x97a3b5c03701da 0x2543aa47318e62))) (q (q (w 0x29a248bc74f100f 0x19dc5b486710902 0x78c0ee825e9247 0x25e62d08b6892e7) (w 0x155c2a481b116a1 0x1564272866e92ff 0x13961c1855d0712 0xd0c1a2820d160d)) (q (w 0xdc41c78706933b 0x146447247078aa2 0x27f6325838a91cb 0x44252bc0cd021d) (w 0x289c18d8a69818a 0x17a62ad85e89543 0x20824abc55912ad 0x10cc30648218a62)))) (q (q (q (w 0x215600788548c1b 0x2e3a55dc20515c5 0x155c3874b4381e6 0xdde0bc83768e1f) (w 0x23e21abc55b06ad 0xdd437a48f9908a 0x1c462aa87108deb 0x25e25a2c84f1775)) (q (w 0xe5438349798316 0x2a860ca8aa08e0f 0x207a518c4d51461 0x1544564481f8aa6) (w 0x2ade2a98ab69593 0x240258fc173163d 0x64c57e49018aa2 0x2c560058b1495fb))) (q (q (w 0x1d6a4bcc68d12f1 0x193c315475b8f22 0x9c4d7479192f6 0x2d660dc8a18935f) (w 0x25463f2854712a1 0x8625c7c53f0acd 0x2ed612c8731045e 0x18225ddc3950ad1)) (q (w 0xb0c1774bcf8d1a 0x2f962ad896897c7 0x2fb62ab8be7870e 0x2fbe2ac855b0c09) (w 0xbca5f8c3a90971 0x80c0c34bf3804e 0x2fd614f82ab16b6 0x266a5fbc5cf0b6d))))))))) (q (q (q (q (q (q (q (q (w 0x279c2d54bf980b6 0x20c0be4bfb8aee 0x15fc1c6883a97fb 0x1acc36e830c9077) (w 0x3006313854a97ff 0x17142e1805f0429 0x16464ef85909807 0x5ea1c9c3930875)) (q (w 0xb1c17749df8372 0xa7c2a24c058ce2 0x17145a085ea980f 0x302e0078b189813) (w 0x22925b9cb730af9 0x13da452c3cf07aa 0x83c5aa4c0d87aa 0x30461e5803e981f))) (q (q (w 0xd0a609c0b30685 0x3bc1774907920e 0x305e2de8604982b 0x152260cc2a916c9) (w 0xaa45058791036a 0x307622086189837 0x307e53381d71415 0x1f3e3e986350f9d)) (q (w 0x3c37f86350ded 0x1bde3e78009001a 0x24006800f0301 0xa6c42a46ff8aae) (w 0x1f4e007817a8f9f 0x1d52610c47b0c99 0x2dc41a14c2390da 0x6f42a54b718266)))) (q (q (q (w 0x309e22c8928984b 0x2d4a614c1310a19 0x38a615c0990072 0x1f3a352c6950d4a) (w 0x30b61a4834506be 0xd02617c08304c1 0xb41774c318552 0xbba619c2a91416)) (q (w 0x30d601681b30f9e 0x1b8a61bc0830dc5 0xeec44e4c399766 0x9721ddc4b50976) (w 0xe942bd4c3b84f2 0x3ac0864c3d8a92 0x2fce0148bf2987f 0x1932620c08104c1))) (q (q (w 0x222a326c2a90536 0x982621c34900aa 0xa045cb4c458372 0x310e6218340988f) (w 0x312660482350b89 0xbba625c28104bd 0x6ec1764c4d81e2 0x13cc4c48684989f)) (q (w 0x314653d87549313 0x266a51ecab31479 0xe544ec4c538266 0x21e643c860893b3) (w 0x31563aa80950ea1 0x315e3388ab10ced 0x207c56484c90cb1 0x316e14982de98b3))))) (q (q (q (q (w 0x31765bd8b7d0dfd 0x317e18983170dfd 0xe9a53bca7711e5 0x17c44c4c618a62) (w 0xc7c3394c6380b6 0x34007871e98cb 0x1ca639480090e52 0x3c00680090021)) (q (w 0x6b417947c98f92 0x80457c4c67862a 0x3c004817c98d3 0x31b637f879098d7) (w 0x285a637c29d05d9 0xf544704c718b2a 0x6640f6825898e7 0x37c067872498eb))) (q (q (w 0x31de06684b48e4b 0x14014821904b9 0x1c84068877e98f3 0x33c39540d18e4a) (w 0xa2449940cf8346 0x1dfe053861e8e4b 0x116446083bb0a15 0xf1c4104c7b8a62)) (q (w 0xf044104c7d877a 0x15b42df43c18772 0xe2c54087fb1042 0x142c460889918fa) (w 0x1082410c4590a62 0xb8263ec39500fe 0x2c1c25a4c7f81be 0x172c60083489903)))) (q (q (q (w 0x1a244af81350426 0x320e0f682469803 0x17fe2e285ff1891 0xb8a642cc3505e5) (w 0x27e04f8c878522 0x17aa599cb071665 0xaf40c14c89881e 0x2f32645c555039a)) (q (w 0x3b40be4bcd8d1a 0xc4c07a4c8d81d2 0x323e00580050636 0xb444758c1302f5) (w 0xb3417682ef005a 0x10340a84c91858e 0x534036852a9927 0x15643374c9582a2))) (q (q (w 0x68c3ea4c978aba 0x1f5612587fd0f0a 0x2f7264cc1df050d 0x2c1574c9b8b9e) (w 0x24c0f08286993b 0xaa431641e1812e 0x328605a84b4993f 0x228a651c689017a)) (q (w 0x8d404b48a38322 0x144c0a94ca58476 0x1e740b48746994f 0x32ae29086e89953) (w 0x25f22ecc5d90d0d 0x10bc376497d86b2 0x32be31f86f4995b 0x2962658c23916a9)))))) (q (q (q (q (q (w 0x148c4804cb3855a 0x2b2e5658336996b 0x226a65bc5371129 0x14843764cb9885a) (w 0xf942e54cbb8a46 0x32ae2918caa997b 0x32fe0df80eb05e5 0x65a660c60f0e75)) (q (w 0x162c3764cc38e02 0x92400b81aa998b 0x16645734cc7848e 0x332e15083429993) (w 0x25cc5fd4ccd8252 0x2bd429d4ccf8aee 0xc0c17d86a095eb 0x220e44185b699a3))) (q (q (w 0x2c1a621c20d1885 0x1cc458b82ed0056 0x2fec0f181e712e6 0x334e40a81bb0afa) (w 0x1a0a66ac1ed1671 0x53266bc5f50caa 0x4a41a14cd980c6 0x1a6435f8cc699b7)) (q (w 0x337e0d1856699bb 0x972670c4390c31 0x339643f8ce38422 0x279c2be8b27074d) (w 0x2040318ada99cf 0x33a60978adb87ca 0x20925dbc731176d 0x6ec5db48258102)))) (q (q (q (w 0x23dc4c988d699d7 0x30061f28c0099db 0x1a42677c2810e61 0x16543384cf18232) (w 0x2fa60d88be899e7 0x1ad42ed4cf58a8e 0x33de1178b688bb7 0x1eda67cc1ed1271)) (q (w 0x20e42a385cd0d26 0x17741ef85c68d27 0x33f601d838a99f7 0x33fe318897b08c5) (w 0x182a680c19905c5 0x36c3484d038772 0x289c4c0838a9a0b 0x237e46f8433086a))) (q (q (w 0x1a62683c0c101f1 0x31416a46bf8d7e 0x342e51386769a13 0x25d2686c48302ad) (w 0x150a687c5cd0846 0x74126856b03ee 0x1aec35180e5002a 0x2c84145829115a2)) (q (w 0x760d182dd05c2 0x27e148809f0669 0x39640282d9048d 0x102c1c546a39272) (w 0xb72429c60910a6 0xb8a688c3030336 0x33c20afc24d02be 0x173c2fa4cf1822a))))) (q (q (q (q (w 0x345667886989a27 0x57c1aa81a10336 0x57e19c83331672 0x14ea682c0d51a09) (w 0x14643424d17899e 0x346e0fb83329a33 0x1a7268ec2630495 0x91a68fc07900e6)) (q (w 0x2f41574d2183de 0x349606887469a47 0x2202429c47f10a5 0x4744c448818a7a) (w 0x151c5b94d278a32 0x47409d8d269a53 0x34ae10285c69a4f 0x134e35b86fb09a5))) (q (q (w 0xa5c58f8269048d 0x8a411a85c68df7 0x182c2f18a1c963f 0x10cc5eb45e38c12) (w 0x25a2f1c5e3143b 0x14fc5fb4bd780d6 0x6340f18a3c9a5b 0x28f658f82871932)) (q (w 0x2ef2392c7251a35 0x187a58fcb45058e 0x6645da4b458a7e 0x1d860738760977b) (w 0x4324a2c1e71289 0x10d43054d2f8076 0x138433b4d318b2e 0xbb2699c3190b36)))) (q (q (q (w 0x159269ac2c30592 0x144c4704d378722 0x34ee1ea888e9a73 0x1cea69ec05907d1) (w 0xc445344d3f835a 0x350e06283609a83 0x432491c9230c09 0xa241714d458046)) (q (w 0x35261008b689a8f 0xbd24f8c20d13e1 0x3c004800d02f6 0x1aac0934d4b8f9e) (w 0x8bc1a241278d2e 0x10e45a54d4d8472 0x90c12f88fc9a9f 0x90e13180710332))) (q (q (w 0x1d526a8c5a10c15 0x1d2461985191196 0x44c09681310dc6 0x17842e34d5390a2) (w 0x21ee1ca887a8bc3 0x355614285a11245 0x125a6abcb8511f9 0x30ba6acc439097a)) (q (w 0x14943994c2f841e 0x8e41188bcc9ab7 0x357e1ef8a269abb 0x12240bf8035187d) (w 0x214434486730c9a 0x8242f04c3f8632 0x16be2d7861a8bc3 0x3266fc54319bd))))))) (q (q (q (q (q (q (w 0x77417948eb91d6 0xf3c0f689189ac3 0xe5463e824d0ad6 0x16742bd49198346) (w 0x3596242864c9ac7 0x1cfa6b3c2011875 0x20c0bf4d6980fe 0xbfc18587209ad7)) (q (w 0xbfc44b87228617 0x344069871c85ff 0x8243eb40d3891a 0x19dc240864c8faf) (w 0x97a240c59519e6 0x31aa44bc27d035a 0xc6c3394c6b801a 0x35be0d1824a9adb))) (q (q (w 0x279a6b8c1d7142d 0xa1442a4d73836e 0xc446a54d758506 0xd926a5c2ef062a) (w 0xd026bbc1a3072a 0xa143024907920e 0xc126bcc6890b42 0x15fc52343058afe)) (q (w 0x35ee136892c948f 0xbb26bec3e50b8d 0x3ac6424d7f82f6 0x32163448319109e) (w 0x23ba6c0c26d167d 0x12240654d8387aa 0x1c2e1ae870a9b0b 0x361e42a8c6b0691)))) (q (q (q (w 0x1ec26c4c4250dc9 0x1ec61ba87af1322 0x362e0ba81730499 0x28c40638d450389) (w 0x3bc17981dd09ba 0x28c618c8689102e 0x351615485471601 0xc54142884b05e5)) (q (w 0x1f3c6a5484b8d12 0x363e0da873a9b1b 0x36462aa85510cb1 0x1b926c9c5950ced) (w 0x1bac3404d95822e 0x19dc2bf85f88dd7 0x2f5e1418bd69b2f 0x241a6ccc70b0ce5))) (q (q (w 0x103451349078546 0x1c2c0a8814d0ce6 0x31418d835d0d12 0x5f401a80908e17) (w 0xd1457582070452 0x13d26cdc35f00d6 0x25445584d9d87e2 0x1a24679867709c2)) (q (w 0x75c0484ab18b2a 0x81c1a24d9f8072 0x1400381369b43 0x369610485c49b47) (w 0x43c08384830195 0x32e01a80eb12ee 0x30b403582290121 0x31ac02b8d9e9b4f))))) (q (q (q (q (w 0x282c1a1834906be 0x367e0318a370552 0x244c5f98da70011 0xc926d3ca37006a) (w 0xaa4505834903ae 0xd14116814c9b53 0xd7c6d04dab86be 0x36be56083449b5b)) (q (w 0xa42a488cf0135 0x366c47c838b006a 0x8a427c85291006 0x31c06082b10412) (w 0x36b41a1834502a6 0x64c1af806b1b56 0x131446344f98262 0x36c61638854919f))) (q (q (w 0xc940f18ab31475 0x213c103800d0072 0x4f2559c6890632 0x19ca6d9c005000e) (w 0x2a84513803b13fa 0x1a2453249fd8d12 0x36d6036814e94cb 0x289c1c5859f0ced)) (q (w 0x168433b4db78d12 0x54c6a1814e9b73 0x104457680b09a87 0x169442a89328163) (w 0x1a2418c884f1a66 0x31c24281509b77 0x19dc3398dbb0716 0x213c4fe8a2706c2)))) (q (q (q (w 0x53a6ddc6890632 0x41a6dec527018e 0x5fc6bf4dbf818a 0x3706097812b1aff) (w 0x19cc53886450e75 0x6442f184df0cee 0x370e3448319109e 0xe7251fc315147d)) (q (w 0x1b3437781ff10ee 0x45c08d8ad30d3e 0x2cec25b439d86e2 0x43c1d181dd0046) (w 0x205c60a867305e6 0x3bc34484dd0632 0xc4414f8c149677 0x371e062810a9b8b))) (q (q (w 0x27426e4c3b50e21 0x25dc0be49d1862a 0x29426e5c341105e 0xc444994a518d12) (w 0xd2c1b58dae9267 0xbbc0738cfe9b5f 0x373e03180929b9b 0x32fc2ca8dc31245)) (q (w 0x9326e8c3190d12 0x2ab60fb8d1b155a 0x36ee035806d1b75 0x8f26e9c4330fcd) (w 0x375603582090bbe 0x30526ebc64d0ce5 0x28c43398dd98c9a 0x28c634484dd0632)))))) (q (q (q (q (q (w 0x28c417980cb14e1 0x3bc3448319102e 0x376e1af8d4a8197 0x3bc51f8dd31095) (w 0x37760ec85769ba7 0x2a62058c0b102a5 0x182a6efc595144a 0x15fc5e485b3124a)) (q (w 0x15a457982470ad6 0x1d3c2a481a3072a 0x241a492c7510d12 0x249446f8bc90506) (w 0x1d343a88cb90ea6 0xd1428185ca920f 0x91c2b581ed0a7a 0x2543a781a3072a))) (q (q (w 0x377c3a74907920e 0x151465c8d770ea6 0x24963aa87470ea2 0x2d4007831d1729) (w 0xd1415882090182 0x2bbc098870b0686 0x1d344838925172b 0x248a483c7470e7e)) (q (w 0x241c3a04925863a 0x29b41b749078a66 0x197416f864101b2 0xa8c5a981c90602) (w 0x4c41a18d9b0512 0x231c0b687550e66 0x1cfc3ab8301098a 0x1d0439c87450e96)))) (q (q (q (w 0x1f448385330e8e 0x2bba483c07100ee 0x14cc3a083450262 0x1cf4483824903da) (w 0x1aac091490782d2 0x1aae05381238d2e 0x14640b6899111de 0x366e0fc8a6d87aa)) (q (w 0x1b8a6f0c53d0ad5 0x66417980eb1566 0x354c1a281ed048e 0xaa414d816d0e66) (w 0xc6442887471b96 0x21045b9874e9bc7 0x66430d82f71b4e 0x15141238635118e))) (q (q (w 0xa2415481ed0eaa 0x14cc0988343068a 0x13140b687330e9a 0x369e3a38de30eae) (w 0x8240be89130f9d 0x4c41a18345054e 0x1ccc6d389f30a66 0x1b8a6d3c74d02da)) (q (w 0x352c6f1c0eb01ce 0x30c452a82a90426 0x5a46d3873c9a97 0x366c03e824a9b4f) (w 0x10c1244de5848e 0x241c6d387409bcf 0x379c477490782d2 0x37940d08d9b14da))))) (q (q (q (q (w 0x1d243a2873907aa 0x29b63a8873f0a62 0x91c2b381ed1485 0x2d1c3a94a438346) (w 0x1734521874f0b2a 0x19cc2bf86330d02 0x14c45ef8689102e 0x68c3a74d9b89ba)) (q (w 0x28b4144809505ba 0xc745a982090682 0x1cfc6cd82f70636 0x1b5c42f82469b37) (w 0x14e44c789b090bf 0x18d44638619099e 0x1c0c37787550a82 0x66c3a7897d012a))) (q (q (w 0xdbc42f81a10346 0x12346cd87570602 0x16b439f874b0e72 0x345a377c5310e92) (w 0x263c279485f8852 0x1bbc536498f89ea 0x73c1bb46ef8e82 0xd641ad807700fa)) (q (w 0x29ec6d7865b0c36 0xbdc08980a70c6a 0x13d43ab87550512 0x32c45a82f505e6) (w 0x37944c887530332 0x1d1439c87411972 0x2f7c3a483d501de 0x361460a49b18a62)))) (q (q (q (w 0xc6451886730216 0x28c6077868909ba 0x36924d8c9b10ea1 0xc5430d8b530a7a) (w 0xbd417982890536 0xd14089898e94db 0x91c12581ed00fa 0x133c2e68a6d0332)) (q (w 0x21b43ab88e50d02 0x1d2c39c8bdf1462 0x1d346a5875501de 0x1bbc4d885310e92) (w 0x5a439e89070e82 0x181426f85fa8ddf 0x2d4c2bf85e30c16 0x68c1ca8af30ad2))) (q (q (w 0x1a2446f874f0a92 0x31c43a745fb8e9a 0x17ec3aa85451aee 0x9b43a9826312f2) (w 0x14ea2fdc73f0ea2 0x108c0c884f91ab6 0x15fc3058b690a66 0x1d5c18084c50cbe)) (q (w 0x1d4c13186890bf6 0x13e639f874704da 0x2bcc532892516a5 0x15ac2b4853d0afe) (w 0x2543a781a3072a 0x1d345ca874d0d12 0xc746dc45fb8e7e 0x191c33948e58d12)))))))) (q (q (q (q (q (q (q (w 0x17744ae49078636 0x17ec29949258d12 0x17ee0b487470e7a 0x161c3058cbb1505) (w 0x197c350874f0afe 0x19743aa8641012a 0x9941318689118e 0x1d2c3a2873904d2)) (q (w 0x1d5c262826d0ea6 0x26c63ab830112bb 0x13e439f87470bf6 0x5a439e826d0ea6) (w 0x5a4377874104c6 0x18142e688f48bf7 0x2eea47ac2630d12 0x131432f4a6d8346))) (q (q (w 0xe542b54a838602 0x23d628c88f4972b 0x21041ca89370ced 0x12042f1874f09be) (w 0x21446e582a90f9e 0x1d1c344831912f2 0x33dc30244818e9a 0x197c3aa857f1862)) (q (w 0x1d5c262836d118e 0x1d1c13186890902 0x30fa240c26d0ea6 0x372c6b2889113ca) (w 0xc6451388510ce6 0xdb44ae48918d12 0x352c49285331122 0x1d043a687530902)))) (q (q (q (w 0x120613682630e8e 0x42a448c36d118d 0x289c6db86730912 0x1bba49bc6890632) (w 0x17ec0b4873d0902 0x10741218a148903 0x16e42e686090846 0xd0c1a2828903da)) (q (w 0x98c34488ef0226 0x1cfc3a4875107aa 0x18cc6b642438a62 0x17342ef868116a6) (w 0x68c2b3853d12d2 0x1a242ca85a10e9e 0x337c3a745fb8afe 0x1d5456880950d76))) (q (q (w 0xc0432d886d0c82 0x23d42bf85fb0eae 0x90c2d689250fce 0x1d2c39c826317be) (w 0x1d2413687530e9a 0x1d52121c73f0a62 0x196c319886d193e 0xdb44c8857f0872)) (q (w 0x308a4f2c75711ea 0x15fc3a8865b1a96 0x1d5c47a836d13ca 0x1d241218bdf1462) (w 0x14c43a0874d0ea6 0x1cf4377826d0902 0x32dc44d424382d2 0x15fc521874e8903))))) (q (q (q (q (w 0x17345a986710b3a 0x1a1c1af835d05ee 0x5b4319873306de 0x1a243a48bdf1a32) (w 0x1bbe1a584810ea2 0x1c1c35086f307b9 0xbf417c85d70baa 0x288c1b78d7b0bf2)) (q (w 0x1bbc274842d0902 0xd2c3a587390ca2 0x231c2c089168ddf 0x1bce18084c50cbe) (w 0x1d4437986ef0ead 0xd2c39e87530902 0x2f244bc87568ddf 0xd7c1ae830116a6))) (q (q (w 0xd2c0b6873306de 0x289c4728b528de7 0x1ccc492835f06ba 0x1bcc4f2c74d02da) (w 0x5b41ae87328de7 0x1bbc3798a159792 0x1bbe0b487470e7e 0x1bbc3ab830106dd)) (q (w 0x1bbe0b4873f0696 0x1bce1af835d16a5 0x9b43a989e509f1 0x1bbc13181690e7a) (w 0x1cfc37784f91362 0x5a439e87470e82 0x1f840a744f98486 0x26c606381108ddf)))) (q (q (q (w 0x1a2429d8a471505 0x12f46cb49e5898a 0x290e21686891296 0x137457788bd0de5) (w 0x1d2468c86330d12 0x26c25ddc34b0a62 0xe40f3838b0fce 0x1bcc30289c507de)) (q (w 0x1ccc13186e90ea6 0x5b41b78ad51402 0xc04320863f10be 0x1a1c2e68bbb0eae) (w 0xd2c3448bdf1a32 0x1d343a587450e72 0x1cf429887490e7e 0x5a427c874102d2))) (q (q (w 0xd7c57744f98486 0x28f442b809a9363 0x30241f28d7d0a96 0xe46cf8ab300c6) (w 0xd2c3a984810ea2 0x32143718689109e 0x13e418c88511362 0x1d2412186f306ba)) (q (w 0x193417649c582d2 0x248c33884df03ae 0xc6442785a111ca 0x242c4e24a3d8d12) (w 0x1d1c3798d53147a 0x13e418c82431362 0x242e0b48aef02d2 0x248c3e78a7105d9)))))) (q (q (q (q (q (w 0x98c1368753147a 0x1cf44d88c851216 0xc64427824302d2 0x186a485c68909f2) (w 0xd2429e886d0512 0x24141098c090eaa 0x26c63a984810ea2 0x18c04d8dbd1439)) (q (w 0x26c42998a150072 0x244c4288d530dc6 0x1ccc1af86f3062a 0x1d1c3a6834b02da) (w 0x36a444887549363 0xe44288d530dc6 0x2bbc37983151226 0x1d1c3ab84c51362))) (q (q (w 0x13e412181691216 0x1cca448c1690e82 0x1d540b682a91bb6 0x28c45ef875714f6) (w 0x14c43a680ef0696 0x90c0b488910e82 0xc1424c424389f2 0x1a4407080190ad2)) (q (w 0x7d417e82f90d32 0x1a246b78247100a 0x27c3a587450e72 0x42a00cc3510346) (w 0x49204fc4df018e 0x223430f80a70882 0x1aa43aa85410526 0x1d4434c86930d76)))) (q (q (q (w 0x7dc17e82f90e9e 0x201400c81ed03ea 0x1d2c39c86890d46 0x14ca00cc3510e7e) (w 0xe040638157141a 0x9b43a9806b0bc6 0x1d34344880504c6 0xbdc1b68018860b)) (q (w 0x4fc654821b060a 0x1a8c0f78018860b 0x29b43a740198e7e 0x1d4c491857f0b2a) (w 0x1a2400c826304da 0x13e609f873f0e9a 0x13e418d831d16a5 0xc16654830509f3))) (q (q (w 0x144c089823b02a5 0x7dc19b860516d2 0x1d4c3a8857f13ca 0x98c136895d1506) (w 0xc143ab8301100a 0xd4439f8ca90d12 0x90c0b4873d15de 0x1a244278d54860b)) (q (w 0x2400786fc8d27 0x110430f46a3801a 0x165460246a98526 0x357c33b46fd9562) (w 0x17e42e6857f0b8e 0xc64427842d1af6 0x357c2e348918d12 0x1a1c31985cd0ce6))))) (q (q (q (q (w 0x242e344884f0d0a 0x17743418a271359 0x248e344884f0b9a 0x171c2818dbb02a5) (w 0x1d4c48585131246 0x7b40fb87511122 0x2bbc18c8329165e 0x5a439e824306a2)) (q (w 0x1d444bc87249217 0x3ac6e18b528e4b 0x24946bc893713fa 0x1d4c6e887251246) (w 0x2bbc485826304da 0xc64427853306a2 0x90c19483050d12 0x3162485c1690e7a))) (q (q (w 0x252c6bd8a230cf2 0x176a33cc4c5085a 0x26b629d8687084a 0x32ac29b838f07b9) (w 0x13a433c89ad0a46 0x1a640c186f10a66 0xc2459781f703de 0x1ce440282f7060e)) (q (w 0xd44262874b0e8a 0x7dc5658d1a87bb 0x197446387510c82 0x994134836d12ba) (w 0x1d5c1a884c507ba 0x242c1eec2d70e96 0x90c65481690e7a 0x76c3ba4305860a)))) (q (q (q (w 0xdbc17b80188cf3 0x1d3c2bf8a6c8033 0x9b43a98d5d0c0a 0x13e411882390032) (w 0xd2c1b1813f0d12 0x6639f83291952 0x1d4c302823916d1 0x25742bf826304da)) (q (w 0x1d5c1808a83100a 0x32a4344873f0032 0x36ec6de8db68033 0x248c2e3850307be) (w 0x7dc3a888910ea6 0x1d341948b2f03da 0xc6412181690e7a 0x3ac6e1836089f3))) (q (q (w 0x1c94492893713fa 0x98c13687531ba2 0xf7418c853309f2 0x5a439e874d0032) (w 0xca41b1834b1952 0x1f0200cc3050486 0x8dc0a743058a32 0x2c8c590423786c2)) (q (w 0x2f440943638526 0x18aa1eec6290c56 0x245a27cc6291a46 0x1ce4180801d06c6) (w 0x14f4317401d8e96 0x16ec21c86110512 0x7dc1ea89911a36 0x17ec39f462f8c66))))))) (q (q (q (q (q (q (w 0x1d343f385311676 0x2546e9884c8bf7 0x21b400e87550e7e 0x182421985fb0eae) (w 0x98c136875311ea 0x123419480fb0d12 0x1d4434385cd0e9a 0x2f7c1a88d190c5e)) (q (w 0x20a200ec5310e92 0x7bc59745fb8d12 0xc2450089ad0e7e 0x1d5c42f86570602) (w 0x201417b82bd0bf6 0x3464319862f003a 0x1d2c3a48bdf06a2 0x6429887390e8a))) (q (q (w 0x6612181690e7a 0x171200ec2091459 0x109421d42438472 0x18be42f89910a76) (w 0x932378c6350c31 0x1c960d181f7167e 0x31f443d85b30499 0x1e9c0d18743167e)) (q (w 0x11bc68c473d8eee 0x1a441a286b90696 0x7e40538113084a 0x10741d7839903da) (w 0x108412688c911de 0x14c459f879f07aa 0x1c943c5873d0f3a 0x68c3cd875d0f42)))) (q (q (q (w 0x1c963d287a70eee 0x1df43a18b3f1231 0xe641ce473d8f4a 0x107421088e10852) (w 0x2a123bac51911de 0xecc209853b15ea 0x17342b3856b0c1e 0x172c2e3853d0a96)) (q (w 0x14643ba83cf07a2 0x35bc12681ed043a 0x1e742988b3f0f3e 0x1e6c3ae87a10e7a) (w 0x1df43d281a30e86 0x1df43bb87250b5a 0x1a2452947258032 0x1dd6416830e8e7b))) (q (q (w 0x262414c31d16b5 0x2c9c01181991a3a 0xe342118b1d0afa 0x15fc52287a8905b) (w 0x14cc26e8a751532 0x107a448c68909d2 0x1ea421689ab13f2 0x22443cf85311bbe)) (q (w 0x643bb8b3f0e4a 0x1084416841c9123 0x25ac287482d8eee 0x125c08984130872) (w 0x37c262816111fe 0xf543cf85310f3a 0x22443d6882d079e 0x2cfc39287430efa))))) (q (q (q (q (w 0x1ea2448c0190eee 0x235c20e85b51a1e 0xa8c2cc8b5a91eb 0x7b41a486030e7a) (w 0x108c089878b0b9a 0x23842da85bb0f52 0x146446b841d11de 0x2cfc3a1868907aa)) (q (w 0x1c2c3c5490b8a7a 0xa1414187fd16b6 0x237e3d188df04c6 0x288c20f826b0e0d) (w 0x1ea421689ab1136 0x194447a83d311be 0xf3c289850e91bf 0x49a47ac41d0a76))) (q (q (w 0x104c2dd81f703f2 0xe5c21c80a711ea 0x1eb426288ff092e 0x58439a811311be) (w 0x14c43ce80df02c6 0x14f42a2890b0f3e 0x1e6c3ae8b3f1122 0x1e9c39287430efa)) (q (w 0x23da448c0190eee 0x1ea446fc82d1326 0x137453a8a990afe 0x1c9434484e90a66) (w 0x643bb8b3f1122 0x1a245128a749217 0x245c2bf88de922f 0x1e7c2988ddf0f52)))) (q (q (q (w 0x2cfc44887251216 0x1e2a485c0190eee 0xd2c1498b5b003a 0x205c68c861b0636) (w 0x1df43d58689113e 0x4741ce401d89ba 0x7b412681a1131e 0xec42e685d70b8e)) (q (w 0x252c47b841f079e 0x16543d4842d11ae 0x2a8c28c801d0afe 0x13a4299848d09ba) (w 0x1d0c3ae87a10d12 0x14f43bb8b3f0b5a 0x1c9448585470f56 0x7600c877d1122))) (q (q (w 0xa4c62d8a0f0c35 0x20a4558439d8d12 0x29941ce878b0e16 0x290a1cec7a30b2a) (w 0x57c17b8cbb0482 0xa4c62d8acd05c6 0x49c052877e8e17 0x12c1cb838f0e16)) (q (w 0x1ea421688d7083e 0x58c0898735073a 0x14c43ce80df02c2 0x1d743d0801d0f3e) (w 0x1ddc59f87430f36 0x242c2a387ab0a7a 0x643be88910e4a 0x1eac546879e803b)))))) (q (q (q (q (q (w 0x1a1c31986350a32 0xad40c182230d06 0x16642348b5b0dd2 0x1ea4212842906ae) (w 0x15fc1c688df083e 0x6640cd85770afa 0x17341178249049a 0xf3c2e585c303da)) (q (w 0x1e6c3ae87a1105a 0x263a1cec77d0eee 0xd0c089816101b6 0x146468c885f0696) (w 0x14dc37540db8c6a 0x44c1c788f5085a 0x131421e816111fe 0x1e7c298879d01be))) (q (q (w 0xa4c21c878b01b6 0x18d430d86190512 0xe7429e85470f56 0x1df43cd875d0f42) (w 0x1ddc59f85ad0e86 0x1c9400c801d0f5a 0x137454c401d9122 0x268c2c940db9bbe)) (q (w 0xf6421481a5039e 0x2d2450d83650aca 0xe7629f839518fa 0xe743ce80cb1675) (w 0x19443cd875d0bda 0x1ddc00e8b3f0e86 0x14c43cf40cb8032 0x235c5a483d50f3a)))) (q (q (q (w 0x2cfc06587a9085a 0x1dda065c0190eee 0x33c40b0439d967e 0x9dc17986d1019a) (w 0x88c0cc81a5033a 0x7dc55687fd049a 0x307c4bc8a668b27 0x10b43d485930f16)) (q (w 0x1e9c3cd875d1692 0x17ea368c7770f4a 0xc645448b3b1bb2 0x1c2c368879c8e17) (w 0x32c3d5839d0e86 0x1e9c3d2801d0632 0x1b92065c0190a92 0x10a40d286d1887a))) (q (q (w 0xd9424a83d907a6 0x131463e8b491436 0x374c6c6470b872a 0x7dc2e6878b0e7a) (w 0x235c2dd85b50f52 0x3bc3cf83d51712 0x2cfc385879d0a62 0x1e843d1853f0e86)) (q (w 0x1c2e3bb879b0eba 0x1e2c31988f10b25 0x10b421c88c30c52 0x1e6c3ae841f092a) (w 0xe7426283950e86 0x742a4870b0f56 0x1ddc3d380cb0f5a 0x1e2a2c9c0190f4a))))) (q (q (q (q (w 0x8e41178d3b1862 0x374c5ad873d0b9a 0xf5420e88d70f52 0x1e742988dc50f3e) (w 0xe743bb87a30b26 0x32c3d6870b0f56 0x6400e87a50f4e 0x36dc5378b5a8197)) (q (w 0x177c2ee8693144e 0xf3c21685c30f52 0x1e8c3448c7d083e 0x1d0c18c8593872a) (w 0x1c2e00c801d0eee 0x1e74392ca311675 0x741ce870b0eff 0x152c00c80cb0f4a))) (q (q (w 0x36340208a6a873b 0x1bb42ef884b0d3e 0x37421e85c30f52 0x10b42128429019a) (w 0x126424a83cf0846 0x1e8c63e841f1436 0x1ddc3cd875d0f42 0x131459f8743072a)) (q (w 0x152c3d587a50eee 0x18d447d470b8f5a 0x1714416c5cd1053 0x82449a878a9123) (w 0xa2418a831110aa 0x9340cc82f505e6 0x2cfc3cf889103da 0x1e7429880ef0e86)))) (q (w 0x152c1ce87ad0e16 0x1ddc00e87a30f56 0x19c21cec0190196 0x6642bf82ed0c46) (w 0x164c29e856b0aca 0x1d0c1ca83190d12 0x643bb8b3f0efe 0x593803a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(12,122607224692801),(14,122607761735833),(30,116561924137097),(74,133606435250206),(79,9187437916593593720982),(88,4787193425973211725245750300614796),(97,64383048328715367900954771),(101,1053968771608592537),(103,69518842685763405895426071),(104,963870386016215063),(105,819738700904062999),(109,75264524642109967832563865),(114,19647221532264442089562154),(145,1338782645162543749576811622776838),(147,1825580289944514897476308764278790),(156,119859250954395),(157,98410317701146),(175,2028404386284037918960722901221407),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(212,10847144907794660253702),(213,10847144912192706764806),(224,819750800968704134),(225,1035927981531660455),(226,1035923583082487942),(227,1035927981128999046),(240,8855373999772133343372),(254,10994736874783114616842),(255,10994736881380184383498),(266,837765199746654346),(267,1053937981860438154),(268,1053944578930204810),(283,66497893785832964094115988),(289,1058470169930997930),(297,100067437764751),(313,14462535611105562427432),(314,277328793864097632646026559522),(331,282280554095039643588122443794),(332,11289920815357093109778),(343,837769598330101906),(344,1089971177462849682),(345,1089973376486105234),(359,121508719665298),(383,136349642858551),(386,128657491050589),(389,1116992773347090489),(401,136351858475160),(402,96768499998856),(427,8892398125847945208020),(433,34758831188952601950822447),(434,517972787932479526),(441,247615514018863101733507317766),(443,29922832695026112912244742),(446,14794739153262386675778),(457,17115838912022541379696567684838801414),(462,1089997568627556505),(465,134704335896755),(477,68916963067816319242567830),(480,1094495120404390089),(494,9003105606937009922230),(509,58830449516621),(541,2028466291749516060052333485178886),(548,12470404365078758055954),(549,34458149440711615975153682),(550,12470512453668838203410),(576,62129588109360),(601,564567761230167837053526679699),(617,2434136767347830231678982132613144),(620,1121521666105204940),(625,1117020815256895700),(626,1153058409174188184),(636,9003105606937009897652),(655,936841642433953932),(662,14832844956),(663,68916963040788673358667911),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,16242229475),(678,136355885326525),(711,13282160193960348811304),(712,2434149150677748454006948261855266),(713,75264598447099008624304231),(723,1080992019110232232),(724,1117020816129196200),(725,1117024664621220008),(727,4280162598988328353835),(735,8597218688323234226386),(748,50582702751789),(749,2271899778577775211286597128749090),(752,1058458625931436205),(753,77380440019377843288277165),(754,131957302051020),(755,131957302050988),(756,130307833176236),(757,131957301805228),(765,9187577549626411516057),(767,1157554312018534570),(774,1153054011328929965),(791,20106743901690259815036421606855491590),(795,544998782736703544),(801,13724918087124272185396),(806,1103498469489172659),(807,136355885252788),(828,126455515504777),(840,14351864145614343323654),(841,9187564038825448931497),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,8855464075063215849584),(850,1338772741642229448518014897045510),(852,4243192539750297198647),(853,1683603422718953213516427619811334),(855,3318043),(856,3318049),(857,14499591230488700059682),(858,14647165183078376472610),(859,14499591248083033849922),(860,14315123807345938333762),(861,3187043),(862,846779546028261515),(863,10884029392041627942946),(865,3285287),(867,3350823),(868,11031603344631304355874),(871,3350827),(872,156546505898354161178027518096747805097990),(873,247607352588871974385875222562),(875,544971292731129894),(876,77380440028378443594170535),(881,80273610948638),(882,2028448957264014187361744988487686),(883,3318099),(884,14942313105852063088706),(885,2353036844632617677339224235900994),(886,15052993570294320398402),(887,68916778546300497022845068),(888,66528171802706),(889,851283145185796126),(890,282280555275775397087943393298),(891,9150675030637351862389),(893,10414347790484321837123991943414690491953320181770),(894,348490520837052408215250724378568931090582),(895,124806650757288),(899,36271648796553706417479720),(902,2271899778577775247328590166507564),(903,1090000867430719627),(904,297140974714950986839901093940),(906,9482747978299311702166),(907,526983285789401168),(908,3357699279667662995487),(911,684627416971264024),(914,9187482969634042658969),(916,810742502202212376),(920,96768768655499),(923,14631010397),(925,8929061902373466046630),(926,1085497267535061073),(941,837768498281513018),(943,80273610948672),(944,64684283546847403920375894),(946,981864992377716826),(949,7969961814928823361671),(951,481941791085092944),(952,837771247530205330),(954,2434136759790973803798492227059736),(964,1058448728716075162),(968,1117026313418735794),(984,128657490935875),(987,77380440032896890051510454),(988,1085494517078286505),(996,1053941280395296874),(999,8412557571359201657000),(1001,68915413320611904489603206),(1002,70730646769417284110114830),(1003,1085496717980688557),(1004,8929260079443331440723),(1007,7583907910),(1008,125359158403281),(1009,6899883988078893424722),(1010,1094503917638443206),(1011,1026940026482163865),(1012,544999334170386520),(1013,74962256293719262832951494),(1014,584376615431939793531317059724),(1015,1094475876802961555),(1016,1058448728514674830),(1017,463901001410535466),(1018,828762948495417479),(1019,109407313256530),(1020,1058439924568932382),(1021,133605831188693),(1022,481917598943272974),(1023,6862670706971515273230),(1024,1044962120431952007),(1025,1094477525801844870),(1026,35738087784496),(1027,129208119345182),(1028,66527701721141),(1029,999917328803635350),(1030,544997684231733304),(1031,77380144830941365928329350),(1032,633895425855220990427710447706),(1033,837771247731761298),(1034,1044962122311065775),(1035,9445854489604284416153),(1036,6752269523437428572296),(1037,2176963522319282823190),(1038,707150362641645626),(1039,279807395206457740615961870370),(1040,8966167083895043580058),(1041,963870386218524806),(1042,96768768712843),(1043,1040432131183337622),(1044,66528171884635),(1045,133606032556210),(1046,130300249006171),(1047,103366643826827),(1048,8191340775807120490643),(1049,824241204979908742),(1050,1058448728581857446),(1051,1062978718233223343),(1052,1094504467595583658),(1053,1040432130981437511),(1054,1040432130981970062),(1055,1089990962430238784),(1056,1089999759597133854),(1057,8080597228530393317516),(1058,16309330130),(1059,8191327264458348347539),(1060,999917329071677587),(1061,72846008816487621385724054),(1062,633900262407324427256386158760),(1063,140754200338616),(1064,842274297670213779),(1065,77380144812922020824744112),(1066,1026919683100868776),(1067,131957301846188),(1068,481918149437284378),(1069,1153054011328143409),(1070,136351858475181),(1071,8120926281),(1072,65289669010057027776749704),(1073,130307833036972),(1074,102816753819802),(1075,16616688732438838669006218255830958086),(1076,2028404384168011861222355525255174),(1077,2170465435547780508135207559380998),(1078,136347294523422),(1079,481917598876090382),(1080,91816133935174),(1081,66528171671602),(1082,8633913992245169733770),(1083,463901001343385614),(1084,9445818447610507919420),(1085,463924643527843887),(1086,129207784136843),(1087,129207784038539),(1088,134705409056818),(1089,6457108101409060773986),(1090,66524279136286),(1091,7969930299079226622057),(1092,8191345281055680061587),(1093,103915594293390),(1094,517946946456313882),(1095,486447588594638895),(1096,8670987621625884467291),(1097,463901551636135983),(1098,62129588371516),(1099,100617059377294),(1100,1094495120404332698),(1101,62129588273200),(1102,1026942225639637192),(1104,633900262407324427256386420936),(1105,136351858401432),(1106,1062942976655319104),(1107,77380440023883643013013720),(1108,1053968764360220736),(1109,633900564749477809754446954696),(1110,1035929630799093894),(1111,69519986937908557633470598),(1112,8486326530506415587462),(1113,9445818454759481909424),(1114,1094477526070509718),(1115,1094477526070542490),(1116,119311374540934),(1117,8966135555399117086874),(1118,1153058410180837545),(1119,995408229403050120),(1120,999919527894032538),(1121,1094498968359362743),(1122,828762948898046099),(1123,66528171720760),(1124,6107578442),(1125,517964540790104090),(1126,47833453879321),(1127,66528171712568),(1128,1099011915513651410),(1129,8634076146574324023500),(1130,73752592532275843088703636),(1131,7583907854),(1132,62129588420682),(1133,109412682498185),(1134,9445854494553160679600),(1136,414381198463688735),(1137,75264524655623515829674192),(1138,9187564038827596390553),(1139,58830449500202),(1140,69823878608786598065922194),(1141,9039931519648602062987),(1142,7674746351356946350220),(1143,6107512858),(1145,1099011914909311159),(1146,8080619744874832986126),(1147,7584186472),(1148,1117026313418997970),(1149,7785513051),(1150,1425454),(1151,396364600662482975),(1152,2454431560583041301546289728946210),(1153,7453250304037310546059),(1154,8966176068551893532811),(1155,9445854495651665453209),(1156,1085494518957400233),(1158,1035925232752582790),(1159,56630755123222),(1160,69521204589670402100478086),(1161,100616656593031),(1162,828746454143238279),(1163,616564265785070723571404619929),(1165,544997684231815238),(1166,16712081630),(1167,66528037625944),(1168,17044175241223),(1170,1085496717779509424),(1171,8486502191785355919560),(1172,999917878962176135),(1173,114358739894321),(1174,7584186416),(1175,14563549276),(1176,74962440756647601322213550),(1177,69519986951421556008747161),(1178,409860005039521823),(1180,35738087735338),(1181,56630755123282),(1182,14160715850),(1183,824256049930616982),(1184,9445854489055267061929),(1185,15637291116),(1186,1040455771153162409),(1187,1121523315976364201),(1188,1121529913046130869),(1189,7584055384),(1190,7584047192),(1191,16644964574),(1192,8966176093294126874824),(1193,1044962122311319752),(1194,1121530463808970968),(1195,1080992019110232231),(1196,69520060747405050101547142),(1197,9003105544809300516938),(1199,8191340772507713495179),(1200,62129319895114),(1201,391843957598208031),(1202,7584153677),(1203,73752592536779443454320793),(1204,1062978719844090060),(1206,8633918497494601515146),(1207,128101225758808),(1208,13624025158),(1209,128104850071694),(1210,1121528814205984976),(1211,101167352135815),(1212,1121528814071316649),(1213,133605831123122),(1214,15089887047995372142626),(1215,70730536080009972552138919),(1216,9187573055923462799573),(1217,2028456387322249135360833805762570),(1218,9003105606939157643476),(1219,9150679551831715512498),(1220,8965919311140156309530),(1221,145657470096019569166547312004427082432546),(1222,633900564749437275705580118194),(1223,284756435575738605669514952710),(1224,58830046847058),(1226,1080993118353596618),(1227,8966198612941531087050),(1228,47834259185689),(1229,792729753094414482),(1230,6936818041062713122950),(1231,2028466291749552949036331521163270),(1232,247615514129584100224161562642),(1234,2271889873848535090615370251567138),(1235,63779258589244),(1236,97314363211856),(1237,62129588469840),(1239,999917328870269063),(1241,108807788399861599707005000),(1242,66528171884636),(1243,544999334170198057),(1244,5030631862748350063649442055741640),(1245,63779258589276),(1246,73148203422957272563351750),(1247,116004651491354),(1248,1121523315976626377),(1249,1085492868750647496),(1251,936840541244588167),(1252,74962366992199753001500882),(1253,48384350699527),(1254,1094504467595583690),(1255,8191327264457341984921),(1256,1040432130579177622),(1257,6241755206),(1258,123615616849935886723506194),(1259,102158438020457321854566470),(1260,2312449737668461176812097617018914),(1261,1085496717980950733),(1262,936861436059173000),(1263,824254950284607626),(1264,17181663447),(1265,8560118009301034123417),(1267,127008761258150),(1268,136355885252797),(1269,8966180598543021744346),(1270,8523395679932774531207),(1271,8929066404872709161106),(1272,846779546028187787),(1273,1058449279075721355),(1274,63475173277808086433841299),(1275,73148203431966121018425546),(1277,544997681681358889),(1279,16617195862012337758510131421869432850),(1281,56630687907854),(1282,73148535482366097423524041),(1283,999920078253408331),(1284,70730351792736861997449354),(1285,1094477526137757862),(1286,1026942225773822109),(1288,2150183021712667094620374800023562),(1289,2150183033198864495656684560629826),(1291,8560329705972183711912),(1292,8929061901822569136274),(1293,517961790601289747),(1294,132506453704913),(1295,43985162985495),(1296,71032730754029767500349595),(1297,5839167568),(1298,1044962122311344342),(1299,1121521666105114777),(1300,75264561580636860640370904),(1301,8191345281055679815827),(1302,8929070911221921120426),(1303,842273746773524627),(1305,9445854495651665469621),(1306,972895730300797011),(1307,842273747780214938),(1308,134706416558269),(1309,9445854489604351516841),(1311,972878136168620182),(1312,1121515065813704854),(1314,7584178280),(1315,1153054007570014289),(1316,119311374540951),(1317,8560329705974935527639),(1318,517970588104065111),(1319,1153054011597127761),(1320,1085496717779533997),(1322,8966176069101918019757),(1323,972878684850552855),(1324,1094498968963268755),(1325,1067475172176052429),(1326,1094478076094898330),(1327,1121529911972421813),(1328,98410049232934),(1329,792728652710264968),(1332,7969822201690302128264),(1333,8670987639222433071242),(1337,846771848238809236),(1339,73450582312183786861117594),(1340,68916963058801972490772634),(1341,66528171753532),(1342,123616834470152191827386402),(1343,544992186337779753),(1344,1026942225639629000),(1345,544992735355478071),(1346,2434171435411844410366175868420162),(1347,1121529913046376658),(1348,1121529913046393045),(1349,8966117539350199099539),(1351,9445818460806795698345),(1352,136354006221005),(1353,851282596369686674),(1354,133604757094517),(1355,1094477525197996179),(1357,481939041164943371),(1358,8966117539901095518355),(1359,1089990971155439762),(1360,9187397382547679944840),(1361,9445854489054595588249),(1362,133605831155925),(1363,517963990832963606),(1364,544997684231667760),(1365,8965964399367460831366),(1366,55617339692522069169659918),(1367,633898146455062674582663725256),(1368,5050916749441116791397261772226713),(1370,1117024664621359281),(1371,299616854756740847033538379810),(1372,614091710584585833374241325254),(1373,1085496714558021774),(1374,116009685147786),(1375,12214345782),(1376,94011465785358),(1377,1094503917571096746),(1378,59379802398749),(1379,96768768458795),(1380,299615645683329272013247643682),(1382,123615100291544634567647238),(1383,50581561876533),(1384,117269494144196338226946082),(1385,122407096840658888262115334),(1386,122105197422654854925770786),(1387,102816485294234),(1388,96768768655495),(1389,8670956099179688181899),(1390,132502896590990),(1391,1058449279075868826),(1392,1094503917571219669),(1393,1085463729074946190),(1394,999920078253801619),(1395,1044962122311000233),(1396,1058470171877130378),(1397,1094478076094660755),(1398,990895282651816076),(1400,73450914551760238665187532),(1401,1121529913046163637),(1402,544994935586914384),(1403,1040428282691272873),(1404,103366643761299),(1405,8191327264457341853834),(1406,77380403125894095123636397),(1407,96218677100583),(1408,9150679559526484951190),(1409,103915862720668),(1410,599230082440861471039386992786),(1411,98416425255046),(1412,8966135548799832473746),(1413,63778855551021),(1414,8486502191235264069775),(1415,8486502191235264069766),(1416,69521425968616430548181126),(1417,1094498968963571890),(1418,8929066404873044705419),(1419,1040432681274695830),(1420,788210208669253766),(1421,9445818460804648116395),(1422,8523413684433464967302),(1423,5192913425823259307701112717861031),(1424,517946396499173414),(1426,8855495625550381531290),(1427,127008760782983),(1428,8523395679932774949014),(1429,1040455769877831815),(1430,4908892835657731691631724427624587),(1432,1089992620221554834),(1433,9003105565702706249862),(1434,1121528813870399654),(1435,91812442529834),(1436,32439284441130),(1438,522480785875066930),(1439,4295352335),(1440,129207784546474),(1441,968374537145409671),(1442,517972787932577842),(1443,7584153648),(1444,56630687957006),(1445,396364601467789343),(1446,14831984728),(1447,43985163116575),(1448,8412526042313250930856),(1449,98967590600734),(1450,846779546095444138),(1451,846779546095444141),(1452,73146875099735434166681735),(1453,98967590600768),(1454,6899893027719043416128),(1455,8892118868581959295122),(1456,788225053955416210),(1457,824256600088977543),(1458,1117026313418776754),(1459,130307833077932),(1460,9445818461907917865132),(1461,119853948690496),(1462,102816283992218),(1463,136351858450599),(1464,8191340768108727459987),(1465,1040455773099180166),(1466,1094503917571063974),(1467,126458199072832),(1468,1094503917638443174),(1469,102816753819818),(1470,101716571013289),(1471,127008760971335),(1472,995415378779332754),(1473,6862977020473640075402),(1474,842269349196808334),(1475,58829979648070),(1476,58829979648014),(1477,73450730043779953600913542),(1478,8634076146023963771018),(1479,517972787999858726),(1480,6107578394),(1481,247615514129579596624601300998),(1482,56631426211878),(1483,96768768688267),(1484,102816149790859),(1485,833262699832221838),(1486,8670987648018593210506),(1487,1058470170803527855),(1488,128650444644382),(1489,633898146454878002256446587046),(1490,67103352950441142543122578),(1491,1040455770549117063),(1492,96768768680071),(1493,6899893028269067485214),(1494,788221753809821830),(1495,96217066496030),(1496,96218677321863),(1497,96768768532615),(1498,8744810635517526139046),(1499,828762948562706598),(1500,1085496717980590253),(1502,8744810635517526138919),(1503,8191345281055142944907),(1504,8670969634721742692491),(1505,129758144512139),(1506,70729023428980979902275750),(1507,1053944579802652841),(1508,132503232192542),(1509,972888030699503764),(1510,1121528814205984944),(1511,1121528814205796528),(1512,8228225256203448934566),(1513,119853948690462),(1514,58830046847002),(1515,1085481871016697998),(1516,8191345281055680061597),(1517,4908912643605202259445476209877192),(1518,486447590205251631),(1519,14630494238),(1520,1094503917571219657),(1521,851281496925184150),(1522,1058471821681836236),(1523,129207986045146),(1524,1121523315976298665),(1525,8597119583839509921932),(1526,15772459226),(1527,140753663467696),(1528,69521425955105635021537414),(1529,101167351849095),(1530,601694174053664785228046057536),(1531,62129588420650),(1532,792729752087707787),(1533,9150666051479267508390),(1534,788223952833077386),(1535,2028399433919380983149711151349784),(1536,9482684926257677164683),(1537,8707921672960638042284),(1539,1053967119656853683),(1540,1080993118353195178),(1541,564555066033151200969620537478),(1542,58829979664410),(1543,1058449279075877039),(1544,1049431082355728518),(1545,846779546229465235),(1546,968375087236792473),(1547,77380144844453266201116843),(1548,9150679559526753444023),(1549,614091710363008705866069606569),(1550,522480785270988887),(1552,134706416476340),(1554,1089995916138832007),(1555,8966117539351138852999),(1556,8191345281055143190685),(1557,62870784240555355209318430),(1558,68915671624569631903293594),(1559,1058448728514674823),(1560,1094478076094898346),(1561,1094477526137757831),(1562,68915671629080378624761991),(1563,788210208736362526),(1564,6494042126903478927390),(1565,96218878656654),(1566,8634121186418619629703),(1568,96218677297291),(1569,842270998598623371),(1570,824254950485901447),(1571,132502896590987),(1572,1080993118353236138),(1573,132502896558222),(1574,968375087236792467),(1575,1040432681274720431),(1576,1089937636451647518),(1577,8080516174183870578843),(1578,127001244287006),(1579,9445854495102983405748),(1581,517946396499173398),(1582,8375664084311025746090),(1583,1121521114201645228),(1584,1004423126850265222),(1585,1094495120404078731),(1586,633900564749369696971889377432),(1587,824254950418882710),(1588,846779546028318867),(1589,1026919682631098536),(1590,9150679534237381918888),(1591,828762948898177171),(1592,75264524642109965081100456),(1593,481935743770910751),(1594,96768767647783),(1595,999917878962176023),(1596,70729023428980979902242951),(1597,8966144560948835467414),(1599,391843957598109727),(1600,67103352950441142341681286),(1601,94011465785382),(1603,265742617134940179),(1604,131957301543053),(1605,14905496164052754554914),(1606,968367938397724810),(1607,1121498024188764299),(1608,134702725259445),(1609,7564011833272860573837),(1610,8043735282622997414036),(1611,140754200338648),(1612,1080965627274182828),(1613,508965588342104111),(1614,837769598330101899),(1615,1099011913835569335),(1616,8191327264458147258515),(1617,1157543865919889555),(1618,130306087952526),(1619,846763051944345693),(1620,1753174),(1621,1824012830908153922),(1622,123314603015258981840519234),(1623,2454461274469120495468819977404434),(1624,8744598960837414461610),(1625,1094498968963342483),(1626,2454431560583373378968413519839266),(1628,7584178224),(1629,1837523629790265410),(1630,1058470171944239243),(1631,1040432681274515591),(1632,6863017558368784269427),(1633,222109000056931),(1634,1010195646232350740450671951938),(1635,88859811120687052400967720),(1636,1085494518957334697),(1637,846779546430816403),(1638,846779546430840979),(1639,74962256293718159898493070),(1640,123617129618052973334986786),(1641,9150666051479267631279),(1642,94012204048437),(1643,4464621031973259255856),(1644,846763051944411275),(1645,846779546229514387),(1646,16949685320931284596141119062757670946),(1648,116006262300770),(1649,1058442681200525451),(1650,1058470169058599051),(1651,1040455773099180175),(1652,1058466320700645515),(1653,1040432681274704047),(1654,1058470164830158862),(1655,132502896558219),(1656,117570471193471488694116358),(1657,9445854496203099398328),(1658,9187573052624927580329),(1660,94012606734386),(1661,1085496717511073962),(1662,1026937276964479113),(1663,8966135553199758000274),(1664,91812912316438),(1665,9445818460806326050992),(1666,117570471175457090184601610),(1667,64684246671374755394920582),(1668,73751411801025943633633433),(1669,77380439978845446105137305),(1670,8117544790661948219532),(1672,544965794837422121),(1673,62129588469808),(1674,16616688732437931716369072554770653190),(1676,7785373756),(1677,481918149437308975),(1679,122406174417886809864421391),(1680,265738769448411174),(1682,963870386016665623),(1683,1094424741257109535),(1684,8966176092743229816966),(1685,1062978718233125037),(1686,517976086736068650),(1687,7969898764532966408340),(1688,1153054011261788336),(1689,9445854489053589069977),(1690,103916131229862),(1691,57181517660233),(1692,995345550394482719),(1694,119860459298959),(1695,73146875104243433854066857),(1696,7969817698090674757768),(1697,66497783042305482468565132),(1698,74962366992199750249799830),(1699,98409981984790),(1700,633898146528867646581897552043),(1702,130304678666394),(1703,950307905725718559),(1704,9445854494551616913577),(1707,842268248410013742),(1708,119311172296726),(1710,1121528813870096557),(1712,1049439880529387670),(1713,1121523314097201318),(1714,1103503417291497651),(1715,102816082665614),(1716,100059182391311),(1717,806240550365814922),(1719,463901001410535438),(1720,70126220951324129169359015),(1721,1040455772226789511),(1722,1085492866602918065),(1723,4243233078744013266991),(1724,1121528814205919401),(1725,62129655259183),(1727,828762946549137542),(1728,62125695688719),(1729,7181393946),(1731,8412557569709464420506),(1732,2028448958775171461880031456870406),(1733,3154403342),(1734,68915671624570731414888598),(1735,73148535320217816925634729),(1736,8121000024),(1737,9445854494553160745144),(1738,136128068440738034159215693611858126782470),(1739,77380439906763656703639600),(1740,633900563716221425554539389082),(1742,414381198933598234),(1744,846779545893945483),(1745,119857237680263),(1749,842268248611438740),(1750,842268248611438731),(1752,1103507265045233832),(1753,119859250946183),(1754,990904628500709524),(1758,8080633257327412322444),(1759,6789217056979600720008),(1760,8080502667232071082118),(1762,1094492919233421465),(1763,7969822201690302128278),(1764,2434178864865653283477311055216692),(1765,6936818046012461826194),(1766,601707171445247327774319198361),(1767,936835043686441096),(1770,72846451448275597360734365),(1771,633900563716334017194692632755),(1774,1044962122311082153),(1776,124801482539046),(1777,824242854582894622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126424a80a30d49 0x2d6c14f89328d4b 0x3343d48a511096 0x2d2424c8423085a) (w 0x1eb426287a5072a 0x32c1ce8593167e 0x643bb801d0f4a 0x173431f86808e17)) (q (w 0xf4405185c70dea 0x23bc42f84f3079e 0x4740f681610a32 0xaa40cc878b049a) (w 0x183c3d08c1505e6 0x14c43cf874301de 0x18fc32e477f8f3a 0xf4405186f508d6))) (q (q (w 0x1464477885f09e6 0x183c3d0811d02c2 0x1e74298879f0e86 0xd7c6d183489097) (w 0xaa452a82091162 0xc545ad884b0f16 0x14c43bb877f05ee 0x1c2c3ce8dc501de)) (q (w 0xe742c987ad167e 0x643d2801d0eee 0xe4c24c40cb8196 0x1e4039815d092e) (w 0x56c6ce4073898a 0x131403985170a76 0x1e60b1873480e7 0x14ca1c9c1f71269)))) (q (q (q (w 0x235a1cec01d0e4a 0x66447b824d0b62 0x245c5b987a90afe 0x1e9c3bb854501b6) (w 0x6d43068b5a8b27 0x19dc2bd8647144e 0x1e8c344859519e6 0x6400e83190196)) (q (w 0x245c2bf89aa8b63 0x1c1a306c42d0a62 0x81c475470b87a6 0x15bc09a86710692) (w 0x2144505875f036a 0x14f464d878b0552 0x164c2d887a90c1a 0xe742988c61167e))) (q (q (w 0x1a2469987770f46 0x740658319197e 0x1bf22c9c0190f4e 0x33b22d8c3190d12) (w 0x36c48b87a90afe 0xcc6198824c81b7 0x66430d878b02c2 0x15ec3198c91019a)) (q (w 0x16546798ab10b62 0x1a2469983a70eee 0x26322d8c319197e 0x186430f86330512) (w 0x28346e0850f0872 0x235c1e781630e6a 0x36c29e85b10f52 0x1a2469987a30f56))))) (q (q (q (q (w 0x2cfc3a18319197e 0x151c06d45b18eee 0x1ddc1ce8b3f0b62 0x32c00c87250b26) (w 0x74c43540db803a 0x2cfc06e824d0496 0x126424a84450e86 0x15dc2ba8199071a)) (q (w 0x197431c865f0afe 0x1e6c3d087ab0a8a 0xb942bb439d8f4e 0x18cc32f862b0afe) (w 0x12622c9c2f70cba 0x15d41c683bf14ae 0x19642bf8a2512a6 0x1e743d585450c6a))) (q (q (w 0x23cc64887908b63 0x9340fb878b0552 0x18363bb8b730332 0xe5c02081f7024d) (w 0x6241268163014e 0x66424b849902c2 0xbbc17680cd01ce 0x1d0c3cd875d053e)) (q (w 0x345231cc777167e 0x5841a98355072e 0x3341448d1b0932 0x306c17982ed0f16) (w 0x1d743d081c9036a 0x14ea37ec7a70f36 0x1ea42e6867f0e7a 0x19fe5568c9b17ba)))) (q (q (q (w 0x1d7c11581350691 0x1e2c15488511b96 0x18e437e8b5b0cfe 0x2cfc2d8860d0a7a) (w 0x32fc29984e90e86 0x1e7426280cb003a 0x1e9c06d87770f5a 0x7e431745b18032)) (q (w 0xf5428c89cb0b76 0x216c3d4460d898a 0x1a2464d87fd17ba 0x327c2808b6c8c5f) (w 0x2cfc317878b0552 0x15fc29e860d0f3e 0x197c5ad85930c66 0xc54188839d0cba))) (q (q (w 0x1e7426285b105ee 0x32c00e875d0f42 0x1e9c3bb80db0f5a 0x16bc126439d8032) (w 0x1eb43d586350d02 0xaa41c9878a8b5f 0xbcc14481990b5e 0x1e7c3a180ef182a)) (q (w 0x12f451a45af8a62 0x108446388c9071a 0xe4a2d8c7ad0f56 0x30645b2878b0512) (w 0xd0411c86048727 0x93412581ed04c6 0x235c3d4460d8d12 0x22d40cc856f0c1a)))))) (q (q (q (q (q (w 0xe4c470878b0552 0xc541888b5b0b62 0xf5428c85af05ee 0x3bc3a18b3f0f3e) (w 0x32c00e839d0a62 0x643d3877701b6 0x2a9c0ac84f28727 0xf6c27b439d8882)) (q (w 0x362447a43db8236 0xe5c1c781130092 0x93421c8445087a 0x66424b849902c2) (w 0x16be17782ed019a 0x289417483bf021d 0x14f45b9857512a6 0x15fc2d782890c36))) (q (q (w 0x1d743d086350cb2 0x1e7426287ab0f36 0x2cfc3a180db0f5a 0x32fc00c87770a66) (w 0x231a2d7c01d0196 0x13142d7860d85ee 0x643d587ad0f3a 0x18d430d45af81b6)) (q (w 0x7b4448853d0c5f 0xbcc1448199049a 0x1e7c3d680ef182a 0x2b0231cc7ab0a62) (w 0x173438685c70bde 0x196c34083cf07a2 0x18d42d8885f099a 0x2d6c10d8519118e)))) (q (q (q (w 0x18e417b83150622 0x14c40778b3f0f3e 0x1e6c3d087ab0b5e 0x36c3d6801d0eee) (w 0x16be00c83930b5a 0xf9431882ab02fd 0x9340f68ac309fe 0x643bb8533167e)) (q (w 0x7465f8b730332 0x32c1c985af0a8e 0x743ce84c50b26 0x151c00c80db0f5a) (w 0x164e1c980cb0b5e 0x16c656183cf11dd 0x4742d881ed0671 0x3514580878b0512))) (q (q (w 0x14c407787430f3e 0x742d785470b26 0x641c980db0196 0x76096875e8033) (w 0x78c065c22918d5 0xe4e0d18b8e81b7 0x23fa2c9c07f0499 0x19722d7c4c5072a)) (q (w 0x7045fd45b1898a 0x19fe42a8cfe8c73 0x1bf616182d10c55 0x1c96255849d0215) (w 0x1d0239ec85518d9 0x2f9c635477f80fe 0x5ea425c6ff15d2 0xbbc176897701ce))))) (q (q (q (q (w 0x1cbc0b787a890b7 0x5a40b387229123 0x5a40b7871c913f 0x1a24525894091bf) (w 0x3c37f867e91d7 0x3400487648cff 0x58c38d4765801e 0x5ac399471b82ce)) (q (w 0x1a8a0b5c71b0e3a 0x1ef43b246a38f96 0x2b0c11789cc8e37 0x1cee69a873a8e3b) (w 0x8fc00c889f0e85 0x54c24380c88ecb 0x9c45a47bd829a 0x23c603581568f97))) (q (q (w 0x14aa47ac11d09e5 0x3cc0c0490b880a 0x6346c7491781e2 0x248e10985ca9233) (w 0x24ce42a80091161 0x1f4e00680090fa5 0x2da249ac2c70565 0x99c0c149378b32)) (q (w 0xbc25388b892bb 0x25ae0ea8bfe894f 0x269a462c0e71189 0x22543a949778c6a) (w 0x264e0f18576931b 0x26544fb49a3836a 0x35fa4d6c38507be 0x22543e149b18426)))) (q (q (q (w 0x279615b8296938b 0x179c2f284071949 0x25c1e2803e8bcb 0x7a460843c58122) (w 0x27f611d8c8893f3 0x2082500c531184d 0x5cc64548218ab2 0x28561ae8ccc941f)) (q (w 0x2092518c68d19e5 0xb5c069482584f2 0x28d60968dac81a7 0x304a475c59d11d5) (w 0xa6c53b4a3d816a 0x292e0038b329487 0x2132528c2831ba9 0xb245f1484d97de))) (q (q (w 0x16462a8859094a7 0x176a386c5530e19 0x62c34945db8aa6 0x219e0bb88668d27) (w 0x306a0c9c1930bc5 0x213c58f45e3831a 0x29461af8a5094ab 0x64a429cbef10a5)) (q (w 0x276c4d641938506 0x295e02c8b2c935b 0x119423c83851411 0xac5824a09971a) (w 0x8bc6354a65935e 0x29b6114821694cf 0x174c21e828f1201 0x2f7430c861b0ba2))))))) (q (q (q (q (q (q (w 0x1d3a537c6350a7e 0x8e46044a71872a 0x29de153817e94eb 0x29ea546c1bb17f5) (w 0x63469f4a998a26 0x2ac622c8506955b 0x6aa559c7fb11f1 0x1acc14b86c10002)) (q (w 0x2f1412c400182ee 0x2b061538c4c8d67 0x31aa565c0b31339 0x6b43984aef8402) (w 0x2c160408ce29603 0x20c258fc17d1811 0x10b45a44b2381e2 0x2cce319865c965f))) (q (q (w 0x2cee44f88df0e85 0x9325c7c1db0389 0x1e425ddc2471b02 0x24145e2c5491486) (w 0x22bc45a4be38552 0x3c445848af8552 0x18d468c4be7854e 0x21444568a2e97ff)) (q (w 0x5a43a948ad81ce 0x20ce0778832945f 0x58c5f1812d0e69 0x2f8a602c7430ebe) (w 0x5a43718733025a 0x35fa5f1cc0502da 0x2252602c1811832 0x4a400e4c118a32)))) (q (q (q (w 0x763a181630e6a 0xd141a182a702f9 0x1cd6077876082c7 0x32a439180ef1061) (w 0x134625e84c509a2 0x1d0a3b0c0c1020d 0x12d4654407980f2 0x32f2418c4bd098a)) (q (w 0x20cc38f4c138422 0x83c15383489067 0x62407d83269837 0x20ce4198d7f030a) (w 0x1e40b681690e65 0xb0c1628cd900f3 0x5a43a747338566 0x5a43714c1f8f4a))) (q (q (w 0x1e7a613c75f1847 0x308a61fc7a7181a 0x7603c801d0252 0x2c3a611c2c502a9) (w 0xaac52c49bf937e 0x31360b4875694b3 0x119c1c0847717e1 0x20ce5f3883297e3)) (q (w 0xd225a2c4411689 0x306e60d820f02fe 0xaa41a4820f1789 0x2fc65f88b0e978b) (w 0x2c0262cc9910ea1 0x17fc6724b0184fe 0x2e3c3b045ff8422 0xd4468c4c6185e6))))) (q (q (q (q (w 0x1e4263ec63518db 0x32160c0818902fe 0x322613f81ad04b1 0x2cb257ec5df15f9) (w 0x58c1a2805f0016 0x168c01e83cc9917 0x324662388fc807b 0x32de3d28a4d0f55)) (q (w 0x32f605c80bb0c61 0x249a666c0bb161d 0x2f543a84cd988fe 0x338e3a48bdf19bf) (w 0x32de0b48cb70f3d 0x1d52672c4c51951 0x32dc3a4874f149a 0x33b64368618996f))) (q (q (w 0x1d0c3a0886d18d9 0x32da636c7490eaa 0x2d6a65bcca9098a 0x3bc5f84cf382d2) (w 0x2ffc3cf4cf79676 0x32540b4834b0f56 0x2124687c07918da 0x32dc67b8be70182)) (q (w 0x725f3cb3b00f2 0x33da00ec079025a 0x2cec65b80ef199a 0x22b45f14be797ce) (w 0x6741864be39676 0x197c32c8569057a 0xfc4249843b0b0e 0x1464477853b09e6)))) (q (q (q (w 0x1a7437084c51b22 0x4740b080d701ba 0x1e2c3cf874300e6 0x10416b879b0eba) (w 0x1ce65484c51b22 0x240414b83090cbd 0x346c2e98337014a 0x1b861a88d9103ee)) (q (w 0x1c340d282651a41 0x1b841ca885f0d4a 0x1a1c320863f07f2 0x2f7c29d83511a32) (w 0x1d143a484c50082 0x1cc0b487410e72 0x183c2f682d71952 0x1ce60f8b3b01f6))) (q (q (w 0x474370c519137d 0x26fe3c5879f0e86 0x7dc68d85d30df5 0x37842e146fb86a2) (w 0xdcc1e781a50732 0x2c3c21c885f09e2 0x18fc2e686fb0ea2 0x3464343811f0c82)) (q (w 0x183c5ef83510dc2 0x1d143a587490082 0x1bee0b487410e72 0x309c03980ef137e) (w 0x307c59d894f05ae 0x32a4262893a937f 0x2fc21c845d196f 0x26fc15580e70182)))))) (q (q (q (q (q (w 0x2cec03c8c1f17c6 0x1e7a4dfcbe711fa 0x3bc37d80ef0dc2 0x253c16b8c2700e6) (w 0x7460f8b3b0226 0xbc45c7810680e7 0x2e405980ad12b2 0x26fc59d88fd00e6)) (q (w 0xd2c54c407397ce 0x2b62328c8b17b2 0x136c3f383e114f1 0x24cc1038c2c8dc3) (w 0x22c414d86e1147e 0x1eac05686e181de 0x1bee0318dbd0f46 0x1d3437080ad0ea9))) (q (q (w 0x18c6de86fb02d2 0x2b603c8b3b184e 0xc3465d835314f5 0x231c32c81d50b0e) (w 0x1a5434f86dd0c6a 0x2ddc24c8a1b01ba 0x1e6c0208ca9098a 0x1e2c3d5875d0f42)) (q (w 0x1b7607788b0861b 0x3ec16b8743061a 0x2b43998b3b183e 0x1972186c073184e) (w 0x92c2b5836d0c22 0x12543528015034a 0x10426283950932 0x6960b487390e8a)))) (q (q (q (w 0x1d540d286dd1951 0x2b4399830d02d2 0x2cec07d82d7184e 0x2b603988fd183e) (w 0x31820d2c8ad1675 0x1eac26888c705ee 0x2b403c8b3b01ce 0x86c601430d80e6)) (q (w 0x148429185cd0e1a 0x29bc53d86830ea2 0x21b432c83510b0e 0x23f439c87450bda) (w 0x32a22c3c4c50e82 0x5a43aa85871622 0x2b407381a5061a 0x307c59d894f0a96))) (q (q (w 0x152447c40ad80e6 0x12520d2c51107ca 0x32da186cca916ee 0x36f40d2843908b2) (w 0x307c03c8b3b00c6 0xaac07389f4834b 0x2b40d28c2708be 0x2b603980791676)) (q (w 0x696097812b184d 0x1ce0398079015a 0x1e9c056c53f11cd 0x239a2c3c7ab0f3e) (w 0x5a43a487511082 0x1fec29545878b0e 0x10cc2c38d430c23 0x80c10680970a92))))) (q (q (q (q (w 0x18c0408b0503da 0x307c03c8b3b188e 0x14fc37845878502 0x33b2352c7ab0f4e) (w 0x1a940b487551082 0x306c15380bf0872 0x309c06080e7183e 0x1962352c0791676)) (q (w 0x10e41fa88311202 0x13cc340835306aa 0x146431a8a7b11de 0x1d743cd8d0f08d2) (w 0x1e7c3c5811d0f56 0x309c06080e70e86 0x161c35280791676 0xfd64a78073183e))) (q (q (w 0x1a941fa816918d9 0xfd64a780730b0e 0xdfc20285a90c0d 0x1ac11c814f0a56) (w 0x6b41888c9506c2 0x2fc17a82ef08ae 0x3041fa8bc50556 0xa042c38c2701ce)) (q (w 0x253c0398b3b00f2 0x161e5fc8c2687eb 0x14ec47783f11201 0x197432f86410c7e) (w 0x1b7610d85a98a32 0x1e6c3ae879f16b6 0x1ce436e8b528dc3 0x1b840b487490e8a)))) (q (q (q (w 0xbbc0d682f70622 0x2cc05d883105ea 0x307c14085870172 0x1cc1fa81131676) (w 0x5a43d143f5929e 0xec4e145878e9a 0x2041928dbd012e 0x1b761408c4700c6)) (q (w 0x161c36e8bc50d49 0x1cc1fa8b3b00f2 0x2ee442a46a5929e 0x14fc3b087a70072) (w 0x18d4463861b05ee 0x39c05f829d0512 0x116c18646e18182 0x13443d586e10872))) (q (q (w 0x88465a430d8a96 0xc1c21e8a7b0d06 0x196430e83511272 0x1ce43a2886d0b62) (w 0x13445878ca889a3 0x30407380bf0512 0xc340b487410eaa 0x1e42c386dd184e)) (q (w 0x1a944a780731676 0x32a2186c3f5183e 0xc3421c845b1276 0x307c2c386dd184e) (w 0x253c0398b3b00f2 0x2c8c672430d87ea 0x1b74613830d097a 0x253c59d80790b0e)))))))) (q (q (q (q (q (q (q (w 0x2fa186c07307ea 0x304186845f0556 0x253c36e8c2701ce 0x161c03c8b3b00e6) (w 0xfd403c81a507ea 0xc3622286d080e7 0x2bba1fac3511a4d 0x134612f826103be)) (q (w 0x29922d8c0310971 0x8341a446a5800e 0x1b8622e86308da3 0x4d459646f18556) (w 0x4d428646fb8016 0xef41d4473387c2 0x34e0698d249063 0x21061c2845311a5))) (q (q (w 0x22b60c08187163d 0x16542bb81d712f1 0xbfc3be48b198e2 0x234e4e287c085ff) (w 0x240601580270971 0x35ba499cc590e91 0x5a43d3495980fe 0x1d240b4879e937f)) (q (w 0x27164df87509387 0x16e45ea832f1129 0x5a44c64a1b8b9e 0x252c3d4498d86a2) (w 0x1d4a4c6c9c5131a 0x2622532c7c318e6 0x155c5f2413b8276 0xdfc1c0852a94df)))) (q (q (q (w 0x2c46323895495df 0x1e9a58fc11d0275 0x21e2596c74318e6 0x174437a48798a26) (w 0x47c2da85d190be 0x14f43ab813b1266 0x14ac23487fb1302 0x183c2898879080a)) (q (w 0xa043a883d50e96 0x643454879891a 0xd4459d8879171f 0x144c63989be90f3) (w 0x2f8e1408b8e978b 0x14ac202840b0c12 0x21e459d85490ff6 0x270c2898b2d178a))) (q (q (w 0x151c205861090f3 0x20c55d461193d6 0x22f4155817f10aa 0x14ac23c84850c5a) (w 0xa043458925160a 0x72c43449eb9466 0xdbc2b38399044a 0x194c32b853d0aca)) (q (w 0x108c202853b12d2 0x190434385cd1142 0x4ec68c8121023e 0x1d2c1a885130eae) (w 0x1d3c3a687390e8a 0x171c69e825a8243 0x159c20282050332 0x15fc29e860916a6))))) (q (q (q (q (w 0x22f43db85cd0636 0x18cc34386730cde 0x1d3428989eb1a32 0x2f8c5c786110e9e) (w 0x18445778b3b0242 0xd4458f835110f2 0x7f419c41218a26 0x1bd437680a90d9e)) (q (w 0xa04492852b08d2 0x10e44938019047e 0x23d442f83d707a2 0x123409d835511c2) (w 0x16b4577860f0a26 0x1bd232bc11d0c22 0x204c2b2809d0722 0x19bc316853d0afe))) (q (q (w 0x11a424287fb0ce6 0xa044f589250a56 0xf4421c89270032 0x144c24688e111ea) (w 0x184457783290c1e 0x1e9459d86570f5a 0x1e8c3d0879b0e86 0x48643c86110242)) (q (w 0x270a1c8c4051165 0x174434341218242 0x4ec68c811f0c7e 0x1d443a5860f1266) (w 0xd4424687570ba3 0x144c1a88b1f0a26 0x1a3432bc513165a 0x159432a88049027)))) (q (q (q (w 0xdcc3868399044a 0x47c31f868710be 0x1d3c09d8d191192 0x1d2c3a287390eae) (w 0x1d0a32ac35111ea 0x170c29e865511ea 0x14ac1f7840b07fe 0x1844493843908f2)) (q (w 0x17b428988130b5a 0x484346868915de 0x14f455941219386 0x238c4c0890a8e1b) (w 0x101420588a09027 0x1c05a891090d3 0x22862d08a3a90f3 0x4ec5ea83510f4d))) (q (q (w 0x242e1ea8a1a9167 0x1fc0fe49eb94ca 0x28c367833902c2 0xd5437a86ed0152) (w 0x349c26683d707a2 0x217c08e88e111ea 0x1f6c3ee87511296 0x12343d889eb0f8e)) (q (w 0x7f609085130c1e 0x252c4dd86531355 0x1f143e08653885a 0x144c0fe86cf8f86) (w 0x217c55b41fd8242 0x1ec608e87450e72 0x1d4c3d889fb0e85 0x4ec3438685023a)))))) (q (q (q (q (q (w 0x207c33d89b68f63 0x252c42f88f7099a 0x1ea43d28581085a 0xd441a9875d0f36) (w 0xfd43ab467b8f62 0x184433d87b18f5a 0x19ee0fe81210a26 0x1f1e0ca85570f21)) (q (w 0x207c34282bb0cb5 0x150c2b381cb156e 0x17e426686b90d76 0x10b448f88f710be) (w 0x16b4307851312ca 0x16043b187bb0f5e 0x1f0c0fe86110f7e 0x7f633d87c50242))) (q (q (w 0x22cc08e89eb0ea1 0x18442b3c1210a26 0x1d8e1db8d368cf7 0x7b419982b90e22) (w 0x11cc2e185c70a7a 0x102c1a8894b1a32 0x1d4c3a283cf07a2 0x13c4295874f0e86)) (q (w 0x144c21c847911ea 0x1d8c37a49b78ca2 0x252c19c846b0152 0x14f40f6811d11ea) (w 0x171c3d487430f4a 0xd441f783ff0b86 0x1a1429585cd0aa6 0x22ac31984850d02)))) (q (q (q (w 0x26dc42289270d12 0x123433d856715de 0x7f4090860f0a26 0x7f605a87708243) (w 0x22aa2b3c3191829 0x15b4314467b992e 0x2e843a947638cde 0x48609089c28ee3)) (q (w 0x1d0c3ab83510ba1 0x195a2e8c8b3023a 0x263232bc9c30c22 0x144c308865711c6) (w 0x14ac2028387097a 0x270a32bc12108fe 0x19522e8c48d0ba2 0x18fc42f87430dea))) (q (q (w 0x346408e811f0aaa 0x15aa08fc60f0276 0x3054209877d05b2 0xbdc14488e10a76) (w 0x1e9408e85a90672 0xd543ae879b0e86 0x7b4246811f06a2 0x17b42e185c70a7a)) (q (w 0x1d4a08fc7b10b5a 0x307c48f87a907ea 0x12f428987b1023e 0x139c1ff840b07de) (w 0x144c2e889c308fe 0x48423f852b15de 0x137459d411f8cae 0x47e090811f0277))))) (q (q (q (q (w 0x2242090c42d0f85 0xf5446c42d99296 0x16a608e874287eb 0x285a297c3a10a5d) (w 0x17462ab818f0ab2 0x15d232ac2811a61 0x155c2ac88450952 0x30407481088caf)) (q (w 0x224621687528f63 0x309a455c26d06dd 0x2ed430248b38102 0x23cc154893091c3) (w 0x2644319895a931b 0x22ba4adc3d51376 0x1d4a2d8c8b50b62 0x1df24dbc75112b6))) (q (q (w 0x27ae59f87a510ee 0x139c295838711c5 0x2152471caef08fe 0x2e924fdc2a30402) (w 0x62c49b4a1b9942 0x29964f88aaa926f 0x204e3468c971025 0x2aae3c581690e81)) (q (w 0x27ec1a14ab3823e 0x6f456c49fb868a 0x4a40be899a9577 0x11743164ad9825a) (w 0x2bdc398833b02fa 0x161c5a84b1f8362 0x2f342a68b1f165b 0x29941ae835f0bd2)))) (q (q (q (w 0x2acc1408abb15b2 0x200c4b64ad98a5a 0x18c03582169743 0x6fc07988b4978b) (w 0x16c094817c97c7 0x2425f2cc3114ba 0x10144714be783ca 0x204c23f84dd0a56)) (q (w 0x108400b81229027 0x309c1c682e10082 0x24a425880cd01d2 0x1ce43a28b3b096a) (w 0x19741f78cae802f 0x29c00b84bd0fce 0x264421c8bd510be 0x1d2c39f83d50602))) (q (q (w 0x12340b487510eae 0xd2c64a40179676 0x11a431f80ff1a32 0xe3437a84b10976) (w 0x108408980a7084a 0x10e45ea885f083a 0x1e9c59f83d51322 0x6400b87a10f5a)) (q (w 0x12342e888fd1676 0x47c09f860f0a26 0xc9200bc52d15b2 0x31ac2f181df03ca) (w 0xd741af896d0692 0x2f8c3e38be5028e 0x2b6455580170552 0x204c4e1811f0a5a))))))) (q (q (q (q (q (q (w 0x24cc4c889be802f 0x23e421c85130ba3 0x1bd600b85490ff6 0xe422e8c4390ba1) (w 0x15243fd852b0502 0x1f1e37a868d002e 0x2cec26e85d1124d 0x204e00c8b3a8ba3)) (q (w 0x2bbc3e385130ba2 0x228200bc0170dea 0x5c4e145d18d1a 0x10e438683f4802f) (w 0x144c3ca87971322 0x1c3609481808deb 0x25ca3e3c9f114ca 0x6f461e85ab0106))) (q (q (w 0x2aec58f48a18f8e 0xd7c2a6873d04fa 0x1a2c32b88a106ba 0x23e22a6c6f50d1e) (w 0x195c2a687fb1372 0x1ea22a6c68f0d16 0x253a37ac7a712b6 0x12ac45a48a1802e)) (q (w 0x153440988a091c7 0x47c296801715de 0x1c0c53e889a8a9b 0x10b41ac88d9032e) (w 0x1e2c3cb83d5112a 0x157c3ac87950f1e 0xc7401c811086b3 0xd7c37f8b3b0eb3)))) (q (q (q (w 0x297c49487c70292 0x167416a86fe8f1f 0x20040a082010cd6 0x1f1c1a18341074a) (w 0x602335c6210c4e 0x834474859d187a 0xd741af834918d6 0x1174313866b028e)) (q (w 0x1a2c3c7866b8aae 0x1e3e289860f06b2 0x2bda450c3a51001 0xd7c19d800d04fa) (w 0xab445087c70302 0x1e3c33086690c5a 0x1a2c3358a5f0aae 0x19ae289860f06b2))) (q (q (w 0x167413082010dfd 0x6f425b857b004e 0x2fc0c0478f874a 0x188c5be84af041a) (w 0x167445e86770af6 0x5241af86ff0362 0x297c3c787c7028e 0x44c279478f8d12)) (q (w 0x1bfa4dcc3431143 0x22f44dc835d06be 0x1e3c21c86270c42 0x8f2310c6890a26) (w 0x167437f820104f2 0x1e3e3e381bd187a 0x1e3a3e3c1b11ac5 0x297c3e386ff06be))))) (q (q (q (q (w 0x1274251840b081a 0x155c335862109b2 0x1886289860f06b2 0x19ae1d281bd0af9) (w 0x200c094817d0681 0x26e64f88a650f1f 0x51c1af8be91b0d 0x14ac1c3866b1372)) (q (w 0xd6431087fb15e6 0x5c08f860f0a26 0x1e5a1acc52d0a9a 0x200a310c79507ea) (w 0x29961a08345025a 0x188c33a831d1749 0x1bfc51e8217105e 0x5f251ec4b514be))) (q (q (w 0x28f4103880319b6 0x15b44948be514ca 0xd6429e86210962 0x153408f80170a5a) (w 0x1c36096870c9253 0x22fa51ec7711af5 0x85c114818b007e 0x2c1568085068e)) (q (w 0x137452f870d0f7a 0x1ef62ab84d9081a 0x12ec010c0210125 0x10343de83a5135e) (w 0x2bbc49484d90fc2 0xd6429e86210aae 0x47c00b852d0a9a 0x1d440b3872c8f7b)))) (q (q (q (w 0x20bc0c0492991ce 0x27b44808020905f 0xd1c0f689288043 0x20bc01084dd1142) (w 0x189c2958405081a 0x1ef421c845d08f2 0x5c2a6853d0c42 0xd644098513023e)) (q (w 0x286c005896c8043 0x15c0f047bd974a 0x14ac1a48405105f 0x117423c86270302) (w 0x14f408f86210f7a 0x6d417647bd8eb2 0xd22450c2a918be 0x32640f2896d064a))) (q (q (w 0x1a2445e86770c46 0x1884450859d0f7a 0x51c09d811f0a7a 0xd7437f81490296) (w 0x14f4310802106be 0x153408f80170a5a 0x6dc2bd413b86b2 0x167409d8623874a)) (q (w 0x841ae835f0dfe 0x5c08f853d0c42 0x32e2010c52d0a9a 0x1e5c47e813b84da) (w 0x1e3a310c7950f16 0x377433a478f825a 0x1e562ce8ba50c4a 0x15dc0eb81db117d)))))) (q (q (q (q (q (w 0x15c1038c6b0b3a 0x1e3c1a183451006 0x1ef63108af3070e 0x141d28afb0af9) (w 0x1d643ca47bd8f7a 0x34417800b0692 0x1d661af8af31742 0x1d645d089470019)) (q (w 0x15e23acc35f15e6 0xe940048afb0b3a 0x5241af8759000a 0x10141c387bd028e) (w 0x5263108af3081a 0x2e822bcca350019 0x271c2be47598f1e 0x1d623c7c3a5164e))) (q (q (w 0x15e43c78ba1028e 0x10141c3814911d6 0x5263108af3081a 0xb6626e84bd05b1) (w 0x1fec29581490a26 0x47c2a683590042 0x15ea010c0170a5a 0x26e41d281bd1286)) (q (w 0x5241a588d28293 0x5263e187c10b9e 0x173c0a48d7b0ef1 0x1e343cf87c10f86) (w 0x14b408f85130042 0x5a437a4021802e 0x23e421c85131266 0x5c01085490ff6)))) (q (q (q (w 0x52600b85130d9e 0x19ea1acc20d02f9 0x1ea22a6c9270c4a 0x256c4db862182d2) (w 0x1b3e2898017138a 0x252c4d585831509 0x10b42e787bb0f5e 0x183c289852b07de)) (q (w 0x1f0c3e086510ff6 0x52436787bf002e 0x9ca00bc0210a92 0x17e453f86b70bae) (w 0x20da010c9650be6 0x2eb20a4c40b07fe 0x9fc12c825d035e 0x1ea2139cafd10aa))) (q (q (w 0x26a45d545d7945e 0x10b460f81690b02 0x10b42c080208d9f 0x1e6c3d2877d10be) (w 0x8611f86cf0f42 0x84367cc4d0f59 0xab434482730bae 0x18b429e89270546)) (q (w 0x12143fd847f193e 0x14ac537846908f2 0x83c57786110292 0x8655980170a26) (w 0xdba139c47919b1 0x1dac18546f59256 0x27ac37f86f505ee 0x24041a1834b06ba))))) (q (q (q (q (w 0x189c2798c850226 0x144c493843908ba 0x91c0d18c1e8c4f 0x197c2bf860704c6) (w 0x2afc62689eb0602 0x84c31384bd13d6 0x17842e385c303da 0x1014205840d07fe)) (q (w 0x2acc29682730a56 0x184401088fd15de 0x33c3a74627802e 0x33e16f82dd0346) (w 0xc2c067816f0e41 0x1df417f8892819f 0x18b414480cf0f4a 0x21a42958479090a))) (q (q (w 0x23f431386890032 0x5c3088aef0042 0x33e0108813129e 0xbfe1c383890a55) (w 0x139c0d98dc50dfd 0x20cc48b85b1116a 0xffc2f085c70426 0x9cc295898d0816)) (q (w 0xc2e00b861115de 0xe1e23c8485193d 0x22bc45a802903c1 0x1a2443485e10956) (w 0x101417f8aef0616 0x327c29583ff081a 0x5c30883871262 0x8417f80cf0552)))) (q (q (q (w 0x98c64140219566 0xffc20583910b8e 0x10e431987e2819f 0xb64493867b0a9a) (w 0x2acc010891d0a26 0xb6600b8aef0c22 0x11740be890103c1 0x27aa185c213124e)) (q (w 0xc2c26e84e791be 0x17842e381ed11fa 0x2acc0a482d90d1a 0x103420584050042) (w 0x1844139852b07fe 0x36aa16ccaef002e 0x22f415686ff16be 0x12143fd8a5f0c5a))) (q (q (w 0x14ac26c8479090e 0x1a2417f820f0292 0x68c0b7872a8617 0x22f463240cf819e) (w 0x5be23c848514be 0x98c12480cf1ad1 0xffc2e381ed0722 0x171c0f689eb0816)) (q (w 0x5bc295840b07fe 0x171c6bc8c6a819f 0x12742f0840b14be 0x23f40678a8109b2) (w 0x2bbc296830b0032 0xb643448aab05fe 0x47c00b80210c22 0x1364242867a819f))))))))) (q (q (q (q (q (q (q (q (w 0x5be17f8aef0a56 0x6447e81ed09cd 0x102c1ff81490b8e 0x47c55580cf02de) (w 0x1a2400b86110042 0x2b044d840cf85b2 0x171c2f08c5f1866 0x14ac20583ff0b86)) (q (w 0x5c0108ab3070e 0x200a00bc9c3019e 0x16c61840218e62 0x9cc5ed40cf94ba) (w 0x5f208fc017124e 0x52617a8b4301e2 0x23f20b7c0271889 0x34c39f42d984ba))) (q (q (w 0xa40e340d181a2 0x108c0388b4881a7 0xc2e01386a485ff 0x8f21c3c68d1b25) (w 0xb34610440d8402 0x53a1c3c955070e 0xb3418f448780c6 0x153667588fc89cf)) (q (w 0x9645b982050a89 0x211a2d8c2791576 0x1ac20645e181e2 0xb1c610440d86be) (w 0x2252308c2ef096a 0x8ec0aa46278a26 0x1a960988c2c8477 0x1d5237ac1df1559)))) (q (q (q (w 0x29c372472182d2 0x734123475988da 0x1e3634688dc8ef3 0x6d42cc831513c5) (w 0x25d411a878c8f1f 0xa0c2ef8bcc8f2b 0x184630886748f5f 0x5823dec4c50a75)) (q (w 0x1f8408847bf80fe 0x1fee08e81608fc7 0x26a390c7210f55 0x171a417c1090fc2) (w 0x2c5fc4833880e 0x53c082809a906f 0x7b419b484780da 0x224e0c685aa90d3))) (q (q (w 0x1e7a450c1f70671 0x2043af48af954e 0x234e0408d66917f 0x237609980b71719) (w 0x1eb2313c34b0c4d 0x6ec2be48eb80e6 0x24ae18882ee9253 0x23924a1c1330a65)) (q (w 0xc643be48e5944e 0x340048c0a92b7 0x9ec58d8ae292db 0x22f41158c6a92eb) (w 0x31aa45ec6730592 0x28b24c6c31d0636 0x88419b49a996f6 0x2cc3af49b1844e))))) (q (q (q (q (w 0x11865ed8460936f 0x341a4e3c59f0c15 0x7ac088810f005a 0xa1418e8039102e) (w 0x1dea4f1c5a10ba2 0x1dee3ea87931ade 0x25a23c9c4410935 0x2d5a3eac5c307fa)) (q (w 0x6b45db4a1b84f6 0x15d252fc317146b 0x31aa532c9530772 0x124c2104a6f840a) (w 0xb9433b4a7f82c2 0x166e344859b13ce 0x146c27b83db1b29 0x26441cb838f0a3a))) (q (q (w 0x18b21edc3d50e32 0x90a28dc2d10586 0x153c30c4243840a 0x5e42dd451d8aaa) (w 0xdc41ed4a8582ea 0x2a1422087190a3a 0x106424d437187aa 0x30921edc4f702c2)) (q (w 0x19da20ccc2f0546 0x26228ec2f31492 0x2062524c083006a 0x23f201bc03701d6) (w 0x22437748199492 0x2a162cc860a8ddf 0x10ce03684330135 0xa1a559c0c1029d)))) (q (q (q (w 0x250255fc18d0322 0x139c33b4a25944a 0x140423144e78cde 0xd0c318897b0176) (w 0x303a37ec2a30dfa 0x2bda560c239046a 0x9624c9c1b11326 0xac2069c25d01a6)) (q (w 0x74c4d24ad9817a 0x18146588b68934b 0x2bf61ea85b895c7 0x2b8a58dc3df1851) (w 0xd745a84ae39a92 0x20fc61f4b1f86be 0x2d7e2208c0c907f 0x2e863a487510eaa))) (q (q (w 0x2e9625f84c30dd9 0x32a5d6c42b1959 0xd443434bd583be 0x2f8e21d849497b7) (w 0x20f25fcc54715d1 0x6141434c0b964e 0x4743cb4287830e 0xa4c19c47978f86)) (q (w 0x309613682469843 0x1132614c27f15ed 0x113624c849b08d6 0x2f6c34184750c85) (w 0xff44ee446b86a2 0x9740eb87f08c87 0x3ac39a49dd841e 0x42c1e4889c8e6b)))))) (q (q (q (q (q (w 0x4a40a643c9820e 0xc4414d82ee913b 0x3116131809a987f 0x375a429c7e110a5) (w 0x315c2d38381078e 0x21521e3c29b0552 0x322412c8c4784f6 0x215c3ea4c598536)) (q (w 0x1d3c0b3872a90af 0x29dc0758b3a8e57 0x3186136889a94ef 0x1e723c9c3950f25) (w 0xff441948af915e 0x1e40968c2c9067 0x315c2d08855040e 0x1a3442782a90536))) (q (q (w 0x125a62bca7705ce 0x1f66654890f0fb2 0x20f412b827d078d 0x29dc10682e705d2) (w 0xf1e53b808118ae 0x23f223dc47b08cd 0x12844af43c7878e 0x128600281351916)) (q (w 0x11ee54f847b0ce5 0x2cea54fc3e30b8d 0xf1e1e3823f171e 0x2e3e03c812d090d) (w 0x31c07f864d0ce9 0x135433a4c6585ce 0x319407b80c90912 0x14173829b054e)))) (q (q (q (w 0x2d2460f4c6594ee 0x10dc1c289bd1952 0x78c1d4809b0846 0x30b42d2859d03d2) (w 0x2e3c63285590cd2 0x1a2400282a90a1a 0x15402c807118ae 0xf1c03c8a77009a)) (q (w 0x44408f80f6809b 0x16942ce81e914f2 0x1a242ac8669185a 0x1f62167c345059e) (w 0x2cea52bc05514ae 0x15ec52b8c5781de 0xb3c33a84bd094e 0xd1403c804d1472))) (q (q (w 0xa9c154805900aa 0x1417482e7019a 0x1361e3868914ee 0x2a02167c1350fb1) (w 0x1f64285895f0b0e 0x137c2708465059e 0x129c2bd8c5701ee 0x1a2400280cd097a)) (q (w 0x19342448b8e81ef 0x242167ca771aca 0x18c232c1e903c6 0x156403c812d185a) (w 0x19d2026c04d14ee 0xa9c154804d01ee 0xf1c53b82e905ce 0x28f43a1404d859e))))) (q (q (q (q (w 0x325403c40f78ea6 0x1f6407784d50192 0x19d42bb84bd0942 0x2152250c545019a) (w 0x17c250855908ca 0xcfc103821300a2 0xb3c02680570676 0xa9c15483c70d12)) (q (w 0x29dc17482e70536 0x84c43e8b24809b 0x1403283c4859f 0x1196136824a878f) (w 0x1286427831909c9 0x5a26ac20f0b89 0x24aa272c68913c2 0x1314487464d853e))) (q (q (w 0xc5c0da8a0a8fb3 0x24ae13c88fc909f 0x260451884df063d 0x64434681930c8a) (w 0x2194635431f8316 0x2c9c5c144df83b2 0x257e0dd8b73000a 0xebe1d783b30be5)) (q (w 0x27865a881ad0d65 0x23ea518c113029d 0x15c44ab48fb8b9e 0x13602682f292af) (w 0x28f6018802f1169 0x197a3e5c0290f95 0x1bfc4154a578996 0xaa445b822b09be)))) (q (q (q (w 0xbd452e82c903b2 0x1eaa26fc2a905de 0x1eae3d387a5167a 0x32a415c1bd13cd) (w 0x1341764a7784fa 0x2a060d98317009b 0x622adc55b14cd 0x2c5254a67989e)) (q (w 0x2c8e2988b229497 0x227a558c5311561 0xc444624b3d81f6 0x1e3e142878e918b) (w 0x14ba0c9c68d0325 0x63c472452f86fe 0x237600588dc831f 0x214a26acac109a9))) (q (q (w 0x62c1e3485397de 0x229e64b88a6878f 0x2842139c38104e5 0x2f443c48e582ea) (w 0x26962a889a490f3 0x1d6201ec3810079 0xdd4186475986ea 0xdd6107825c861b)) (q (w 0x14ba039c65100e5 0x325c45e43838706 0xf621a803c8a5f 0x1b7245ec68d13c5) (w 0xc7c5b346dd825e 0x1b4218fcbcd0f1a 0x221439f46d1826a 0x278e13289a4910b))))))) (q (q (q (q (q (q (w 0x422503ca070839 0x2c2a508c06d0fce 0x1b5413b4ac186aa 0x2fb400642778d6a) (w 0x44c65346b59096 0x255a36ac4f709e2 0xff41f343bd877a 0xf1e02a83c687cf)) (q (w 0x27723b1c6450ec5 0x1ad2425cb9d10fe 0x1e424abcbb91992 0x81426a8bf9193a) (w 0x151c4ab86b5151a 0x1a2413f89369617 0x30b61678b9c96cf 0x972632c5eb12d1))) (q (q (w 0x180a636c87f1892 0x17743ea860901b6 0x108c5a746039682 0x1f940eb838d150a) (w 0x23f435a859916f2 0x25a434489570bbe 0x25604a83850a62 0x2c2c00c88db0131)) (q (w 0xfa40c5823510fe 0x1fac4cb85eb086e 0x2a241c48381012a 0x2561c2853112d2) (w 0x97400c803f0131 0x8bc574800510fe 0x17ac21b818b046a 0xe041c2853112d2)))) (q (q (q (w 0x1d9400c88de807f 0xac25b47eb847e 0x97c5db817d05ce 0x9fc64481ad1602) (w 0x21e422787eb11fa 0x2a941c0897b012a 0x25a401f85df0d6a 0x5aa3f5c531070a)) (q (w 0x237e19f88db82a2 0x237c574887d0689 0x177c35a884b0032 0x3d425b48df92d2) (w 0xcec57480050752 0x2c24425801911be 0xfc2ef86b50fd6 0x14c44b4809510f2))) (q (q (w 0x2a941c2838109ca 0x113c314848912f6 0xc4268810c807f 0x3b425b80250056) (w 0x2545c7817e812b 0x2c2459d88790032 0x18a4244838909ca 0xe044bd8879089e)) (q (w 0x1443a4095954a 0x12dc1d4802b0062 0xaa459d801901de 0x25ec5528381012a) (w 0x1cf2018c03f089e 0x27443988bfb04f6 0x1bc407781bb02fe 0x19ac544897b0712))))) (q (q (q (q (w 0xc8204ac0310032 0x4362bb810b03ce 0x2d40868b6f0215 0x25ec55280951612) (w 0x113c31484891512 0x55a04acb3b0062 0x13e09e8139009e 0x1cf2086c23702a1)) (q (w 0x2d540d882531ace 0x34641a581398d7a 0x8de401820d0552 0x4e610682a90271) (w 0x1f0c39b8b670af1 0x4e41a589a70d0a 0x19ac40182370f82 0x18a43198a890712))) (q (q (w 0xc4298803f089e 0xc6409897b012a 0x6c457381e30041 0x18a433184b68043) (w 0x644698802807f 0x8459d865710aa 0x23c2010cb3b0032 0x324272816b06be)) (q (w 0x6dc42a82ad0062 0x641d2857d0cae 0x3032010c0210cd6 0x1f0a04acb6d0226) (w 0x2562bf8095148a 0x2543e0830509e5 0x14c421c8b6d0226 0x18c425485750b2a)))) (q (q (q (w 0x21f41048bf8812b 0x1f4c5b6864f012a 0x12a42ba857d03ba 0x14c401086310c56) (w 0x2d82010c6570062 0x36cc09e8b1d0406 0x4e602c8c3a812b 0x2c7409c808100c1)) (q (w 0x7743e9800500d2 0x5aa034c57d0aea 0x61a037c06f029e 0x25433588e900d2) (w 0x12ac315866505de 0x1f4c01889c10716 0x15f432b857503ba 0x84318845d0952))) (q (q (w 0x32403740698a62 0xbbc04a80690032 0xe2c255862b0cca 0x7743e980311382) (w 0x12a42be86570aea 0x1394010863108ba 0x47460640698a62 0x1a6034879080df)) (q (w 0x55a04ac01902d5 0x19e04a806709ca 0x8c409cc3c70219 0xc4064809500ce) (w 0x21540df82e51afe 0x6ec00c8657036a 0x12a422e82af0afa 0x19e272802100d2)))))) (q (q (q (q (q (w 0x15f433284af05e5 0x15c433b40958aee 0x15d20dbc6890946 0xba417281b7007e) (w 0xc43278629012a 0xfe033862900d2 0x2bc272810d00f1 0x19c01f8b09197a)) (q (w 0x34a010c02100d2 0x19e35a803f840a 0x3122034ca771891 0x3234087409581b6) (w 0x7a460487311676 0x254033818b03ba 0x8433186651026 0x1a243db853117da))) (q (q (w 0x103c20185c2812b 0x6de5ea8c4881b7 0x2fb40db8b9b00cd 0x14c45f68068836f) (w 0x7a640b8b3a80d3 0x21e431842378d12 0x20c45642e588ba 0x6dc632837f05ca)) (q (w 0x302410882370cce 0x14c403480670316 0x204c34487b70042 0x30b44094069812a) (w 0x14c4034864f09f2 0x2a0463540698062 0x2ba40be89310412 0x2fb416782a911e6)))) (q (q (q (w 0x36c43f81e0812b 0x25442b8c65042a 0xc401080690de2 0xdfc47640958a62) (w 0x8b411787d512d2 0x6404a818b0452 0x14c1e240958a62 0x31240c5800510fe)) (q (w 0x2546048ae90b96 0x4f204ac5310032 0x90c1b040db90fa 0x139406488da836f) (w 0x6dc37880db0062 0x1a404a8531185a 0x8146368ae8836f 0x6dc0778c670d6a))) (q (q (w 0x1a62988069012a 0xe2c26c83a10079 0x25a42ef86b50062 0x1a43448bed0c06) (w 0x59c38f40958a62 0x18c211bc6e3036f 0xf2167c45d055a 0xe2c47c83a1093a)) (q (w 0x8541678237012a 0x177c35a803115d2 0x1a245f6860312d2 0x25603480190a62) (w 0xf624e84a90079 0xf447c84d91475 0x1ad4018838b0b46 0x2fb430189690bbe))))) (q (q (q (q (w 0x85603485310d12 0x1ad4018803d0715 0x2fb430189690bbe 0xf603485310d12) (w 0x19dc25b81df101d 0x3d401e88f909b2 0x2c1c585a3042a 0xc400c8095000a)) (q (w 0x25a42ef86b50042 0x1a43448bed0c06 0x28746a8403d8a62 0x9fc01884f90c9e) (w 0x177c35a803d1096 0x1a245f6860312d2 0x2ff204ac53100d2 0x97c5808c890de2))) (q (q (w 0xf413f8095035a 0x180c4b485df0d6a 0x1a4298868917da 0x17440eb8bd0807b) (w 0x24fa034c979062e 0x79c6b0409583ae 0x23e4255809516d2 0x1a60c5868900d2)) (q (w 0x2cea07acc5705e5 0x13c46d4215862a 0x1fc2328620846f 0x6b447e876501ee) (w 0xc401e80690332 0xb9647188c280d3 0x12ac31882e701e9 0x85417940f580d2)))) (q (q (q (w 0x61a034c06901ea 0x36cc08640f58272 0x32429884e501ea 0xc6403c86f10062) (w 0xc442288f910aa 0xbcc17a82e500d2 0x856035809a81eb 0xf2c1e1885500f2)) (q (w 0x1a24337867b192e 0xe8c24e80690042 0x3d617a82e501ea 0x97a173c3cd0fd9) (w 0xc9c00c87311ad6 0xbd403486f101ea 0x2ed400c40f585e6 0x64c3448327109a))) (q (q (w 0x1a2407a8bef10aa 0x1a401e80210062 0x3d617982f505ca 0x8da182c58710a9) (w 0x8c427285310192 0xe8e02a813c8713 0xc141c482790031 0x1bc401882f501ea)) (q (w 0x2c1a07ac2e500d2 0x139411b82310272 0x1bc406482e50a62 0x18c4034884510aa) (w 0x3cc07780310956 0x80c13040f381ea 0x3cc0b5413990ea 0x18c2079c0f501de)))))))) (q (q (q (q (q (q (w 0x1d6a07ac2e90956 0x7b41018bf51272 0x9e418242378512 0x5ec11b808104ba) (w 0x6e403486f10c56 0x12da11bc0f30032 0x137440b86251062 0x8dc32783190ace)) (q (w 0xc434480190372 0x2cec07980f50042 0x18142c980f6846f 0x7b4117822911fa) (w 0xd7c0bd8c310372 0x1f4c0cc86890af2 0x368c62181c48453 0x1f4c3328229026e))) (q (q (w 0x137c2ae864f05de 0x3d411b88f30552 0x14c4378806901e6 0x1a601e80210062) (w 0x9e4069822d0121 0x1a244ba40f38316 0x8c01480f281eb 0x1a40c581c3038e)) (q (w 0x32f41d140f38042 0x5540578630826f 0x964459822b08ba 0x139413c806b0106) (w 0xf409c8531026e 0x1b82079c07901e6 0x24a064c0c9015e 0x139c4fc85a70786)))) (q (q (q (w 0x32f409b8b09093a 0x14c401086891b66 0x64c07980190316 0x1a401884f90c9e) (w 0x324086807900d6 0x139403c80f30032 0x9e406940c98062 0x32459d80190402)) (q (w 0x32603480210316 0x97c39880830309 0x18c2079c01904fa 0x232421c884510aa) (w 0x3cc3e4871b07aa 0xb3c0648531007a 0x2d4c0b3872881e7 0x2eac04181b6826f))) (q (q (w 0x55613e825f0e62 0x10e4397897911f1 0x1cb41ea88c911ae 0xe6409141b78e4e) (w 0x24cc09f80a70842 0x5ac67183d503f2 0x1d143a4875117be 0x98c0ba81b702ce)) (q (w 0x59e2988d6f10ee 0x1dc499813f0d55 0x2f7c0b58ce300fa 0x1fc29887450e72) (w 0x25e20b3c72b02ce 0x1e1c47c81b7850a 0xf5446488d70872 0x1cfc3c0878500fe))))) (q (q (q (q (w 0x55447e853102ce 0x4dc16783290062 0xf403480c901e6 0x161c3e940218042) (w 0x7740eb8b6881e7 0x204a09bc68901e6 0x5565a981d71756 0x205c28c86530f59)) (q (w 0x76459d89bf1386 0x5a4298868903ba 0x175c0aa816916b6 0xf41678021026e) (w 0x7640f440218192 0x4de34487d303ba 0x97c3d8876b1165 0x6401c831d09ba))) (q (q (w 0x7a20aacb3b00f2 0x1a240aa81e303be 0x1c6c47d86a282ab 0x4dc0aa41678f92) (w 0x55608e8d82826f 0x4de298813702cd 0x3c1ea893d1611 0x13e42ae81b70f92)) (q (w 0x193c09b81b70e36 0x8427c86330aba 0x14c401e80690192 0x54c03c40218062) (w 0xf644287568063 0x1bfc409827916ad 0xd7c03c40698042 0x1a601086ff00d2)))) (q (q (q (w 0x2cec00c80831acd 0x261a064cb6d003a 0x19a09bc49d09ae 0x20dc0c040678a8e) (w 0x2aec0358aed02a6 0x9e42a484e500f2 0x59e01086ff0032 0x1a1c0dbc5191385)) (q (w 0x18841fa88108387 0x18140e18771138a 0x8ac11c82590ade 0x152413c81670696) (w 0x1bfc29e85310d12 0x19a0b3c0190042 0x14c400c816704f2 0x19e59d80210dfe))) (q (q (w 0x4ee4e2813b0c41 0xaac13c87311ad5 0x151c0dd88270272 0x244209cc0ef0032) (w 0x159c32781370702 0x3bc22e82ab0c5a 0x1a40338b3b0272 0x2c1209bc0210dfe)) (q (w 0x277c12c416784f2 0x814155827902ce 0x2cec00c81390a92 0x1a401080670dfe) (w 0x4dc0b381808387 0x152400c81c31686 0x1a40338b3b0272 0x2ea2033c0210dfe)))))) (q (q (q (q (q (w 0x3a43b0406984fa 0x83c3868a96826f 0x1ec403687e68273 0xd8459d803915da) (w 0x155c27280790272 0x8403481850316 0x4e6033827d160a 0xe40e1c7e70f61)) (q (w 0x4e440941c59676 0x3de09d80f68273 0x278447e8765126e 0x155c3448095116a) (w 0x4e42a481b50316 0x1d9204ac0670042 0x78c39888fd01ee 0x12bc48b857b0b32))) (q (q (w 0x152403381b5012a 0x19da04ac0210272 0x1a242ce87c70946 0x2bdc09b817c81ef) (w 0x9f455d80390e62 0x15240d880791676 0x4ee01080670272 0x128c0c087b100f1)) (q (w 0xc8c398857b187a 0x4ec0ef81e703ca 0x152403381b1012a 0x2cea04ac0210272) (w 0x19c04a80f7063a 0x204c01081390a92 0x18cc1a58d188043 0x55c01a8a1080cf)))) (q (q (q (w 0x654272835d1372 0x25601080c50032 0x3de08384a50221 0x18b424e84ab021d) (w 0x8407b82d3058a 0x2fe07480be81ef 0xa94027c04f02a1 0x14c415182c50586)) (q (w 0x4e6272802100f2 0xb340368cfd01ed 0x146c31681570c92 0x2cec0628139032a) (w 0x3de272802100f2 0x1c9404a82c9009d 0x31407b84ab08ba 0x139429880791676))) (q (q (w 0x9fc62340218042 0x14345988510812b 0x170c2ad85ca81ef 0x23143fa8d7e8273) (w 0x9fc0f5413b8622 0x37c3a741958362 0x1f8455741dd8f06 0x10b43d441e588fe)) (q (w 0x151c4a0813883d3 0x191c4a487b68453 0x12541ca81dc845b 0x84462041dd892e) (w 0x8de48787a4845f 0x85e06782171861 0x2d4a162c27f1469 0x41a167c27904fa))))) (q (q (q (w 0x2d4057833b16fa 0x10845b98a7085a7 0x1c412a85bb0a7a 0x3142172c1ed0e8e) (w 0x22243c8875717be 0x10243f0897f144e 0x1d3404c809104be 0xb3c5d580390316)) (q (w 0x23745e982e48647 0x4dc08880b70646 0x3045d480390ec2 0x4a43c487510692) (w 0x1d22191c2cf1756 0xf540448a1d1b7a 0x71443182e50c0e 0x79c268868f0866))) (q (q (w 0x1d44191831d03b2 0x4a416987890692 0x1d343448bab1752 0xb3c03c80390316) (w 0x331432f42e58696 0xdbc291853514fa 0x269c320863f112a 0x1d2c39c87450ea2)) (w 0x191c7530e86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(11,133605495619799),(12,14966702233),(14,12550627462),(16,16309280983),(24,120958896783500),(27,824251650810216583),(30,136351656124446),(31,71032878224385271357874344),(38,1121499123901980838),(39,66498963705999737037684882),(51,16443220059),(52,11745435783),(55,481935193411117087),(57,1035949972367917177),(60,156),(74,8892357563211104788655),(79,9187437916593593720982),(86,517972787932651562),(88,4787193425973211725245750300614796),(95,64987511238522682488291475),(97,64383048328715367900954771),(100,122608097312941),(101,1026919682966642856),(103,1094478076094898315),(104,117659959230487),(105,8486322025807343861928),(109,8670987648018525937810),(114,19647221532264442089562154),(121,98967590600871),(122,8892375601248845799566),(123,73148203427459771806204050),(134,8117405160929477476500),(143,69521425977625283500105928),(144,131956025802833),(145,1338782645162543749576811622776838),(147,1825580289944514897476308764278790),(155,7932928700348475007112),(156,1058470170803470504),(157,824258249356419210),(164,64986515114354248252702858),(170,58829979475999),(175,2028404386284037918960722901221407),(177,6936818045460759527558),(179,129204361732235),(181,1278104),(183,824254950485975175),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(199,9187564038826791084185),(201,136905372631213),(202,72846340961464289745772680),(203,194621209362531),(210,120407060603014),(212,10847144907794660253702),(213,10847144912192706764806),(219,1785949),(224,819750800968704134),(225,68916704736806203980669064),(226,8412683683692968910995),(227,1035927981128999046),(238,1035927975759634514),(240,8855373999772133343372),(242,77380144830940267893432520),(244,16106790976),(254,102266997989527),(255,10994736881380184383498),(266,936845491127427208),(267,73450877464594764998754476),(268,1053944578930204810),(276,633900564712561804157841391796),(278,9445854495652940890293),(279,129204361674891),(283,1035876298645831702),(285,71636972226331059042861204),(289,1058470169931014317),(297,100067437764751),(313,1035949974918717653),(314,277328793864097632646026559522),(315,277328794306833002863205351458),(323,8855234388181939994758),(331,282280554095039643588122443794),(332,11289920815357093109778),(343,837769598330101906),(344,1089971177462849682),(345,1089973376486105234),(354,1085468677548400809),(359,98967926202398),(361,467997858736663329067597193352),(364,96768432914478),(370,636358308837555280245563793438),(371,321265106610177820609422879338280969666696),(383,114908562514007),(386,98968060395688),(389,8929224050653896237191),(390,2332724718724998253256490438705158),(399,75264598474126657527922864),(401,8855491064217869942814),(402,96768499998856),(408,2176945510119796596750),(427,8892398125847945208020),(428,842269349062525062),(433,34758831188952601950822447),(434,517972787932479526),(440,517972787127312415),(441,247615514018863101733507317766),(442,1058448728581857422),(443,29922832695026112912244742),(446,14794739153262386675778),(449,999917328266371207),(451,9187568552323835429075),(456,1153054010590732464),(457,4243233079294842822703),(462,4243165518152600313887),(465,981886983751221391),(471,62129655324743),(477,68916963067816319242567830),(478,131957033328807),(480,1094495120404390089),(484,68916926097749931902288020),(493,3357699279664776953878),(494,9003105606937009922230),(499,128657491894475),(509,58830449516621),(518,8707705472689995358365),(524,71032767566441576284938375),(537,1085480221950582920),(541,2028466291749516060052333485178886),(548,12470404365078758055954),(549,34458149440711615975153682),(550,102158438020456770957393938),(560,599232500440088166436014022856),(565,112434528956207939050758196),(573,77380440023875945290465426),(576,62129588109360),(579,990878240020267147),(592,1153058409174188215),(595,14564253847),(601,564567761230167837053526679699),(617,2434136767347830231678982132613144),(618,1058470169796796589),(620,1121521666105204940),(623,1094477526070411414),(625,1117020815256895700),(636,9003105606937009897652),(653,133604757184693),(654,633900564306638841349722792102),(655,936841642433953932),(662,14832844956),(663,9445854496201421332651),(672,194620672491619),(673,194621209395299),(674,16242262243),(676,15705358563),(677,16242229475),(678,1040432681274703918),(685,130304208887976),(691,1121514516997619865),(707,229),(711,13282160193960348811304),(712,297137347494716228791800496162),(713,25841342136351),(717,616563963369134864528970277043),(723,1080992019110232232),(724,50032074514459),(725,1117024664621220008),(727,544992185599582239),(728,8929264580848835207334),(735,8597218688323234226386),(747,1966192),(748,50582702751789),(749,277331515939561726010775109666),(752,8191327264458348617875),(753,74962366987671961165291689),(754,131957302050958),(755,131957302050988),(756,130307833176236),(757,131957301805228),(765,9187577549626411516057),(767,1157554312018518155),(769,633898146565743141774102732980),(774,101712946683992),(776,5050919224414168924528865281761430),(785,1044962121572753543),(787,121508719370347),(791,66528171802674),(795,544998782736703544),(796,614090803558139169737283010694),(801,112713566109832),(806,1094475326912929942),(807,136355885252788),(809,66528037658716),(810,1153054011261788335),(821,1040455773166362759),(828,126455515504777),(831,73450656238788712510881960),(840,14351864145614343323654),(841,1121528813333184681),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(850,68916852234211894783967389),(852,4243192539750297198647),(855,3318043),(856,3318049),(857,8633913992795529773222),(859,14499591248083033849922),(860,14315123807345938333762),(861,3187043),(863,10884029392041627942946),(865,3285287),(867,3350823),(868,11031603344631304355874),(871,2031736),(872,986391134678147211),(873,247607352588871974385875222562),(874,6936682913828210098250),(875,544971292731129894),(876,77380440028378443594170535),(878,72846193333463555530498187),(881,80273610948638),(882,2028448957264014187361744988487686),(883,3318099),(884,14942313105852063088706),(885,2353036844632617677339224235900994),(886,15052993570294320398402),(887,68916778546300497022845071),(889,851283145185796126),(890,8929061901823307538601),(891,9150675030637351862389),(893,73148203427459771806474379),(894,8966135555948537143477),(895,124806650757288),(899,36271648796553706417479720),(901,297137952068374072137322389544),(902,1022419930287661190),(903,1090000867430719627),(904,297140974714950986839901093940),(906,9482747978299311702166),(907,526983285789401168),(908,3357699279667662995487),(910,1094503917571096749),(911,684627416971264024),(912,1982578),(920,96768768655499),(921,8191345281055344517259),(922,824242854582894678),(925,8929075414271926919334),(940,2028471242300489109506482273075206),(943,80273610948672),(944,6789108968389319221384),(945,633900564712543781512793440455),(946,14965801007),(951,481941791085092944),(952,131957099700254),(954,2434136759790973803798492227059736),(956,256731570193645609),(957,70730646787499302584705038),(959,102258474082319),(964,1058448728716075162),(966,1121528813870252208),(967,1085494516071604377),(968,1117026313418735794),(969,517970588104056854),(970,1121528813870252205),(971,8855419042361449373723),(981,8929278100439850025010),(983,1121528814138876077),(984,7969961800084342595720),(987,77380440032896890051510454),(988,1085494517078286505),(990,66526628208720),(991,25840603840534),(995,1121523314097250473),(997,1094477526070321287),(999,8412557571359201657000),(1001,1026919682631073959),(1002,1062978719844090065),(1003,1085496717980688557),(1004,66527366406166),(1007,7583907910),(1008,125359158403281),(1009,68916926120267930039124104),(1010,1094503917638443206),(1011,1026940026482163865),(1012,544999334170386520),(1015,1094475876802961555),(1016,1058448728514674830),(1017,463901001410535466),(1018,828762948495417479),(1019,109407313256530),(1020,1058439924568932382),(1021,409860003764289550),(1022,481917598943272974),(1023,6862670706971515273230),(1024,1044962120431952007),(1025,1094477525801844870),(1026,35738087784496),(1027,129208119345182),(1028,66527701721141),(1029,999917328803635350),(1030,544997684231733304),(1033,1826990),(1034,1044962122311065775),(1035,9445854489604284416153),(1036,936845489785069614),(1037,2176963522319282823190),(1038,707150362641645626),(1039,279807395206457740615961870370),(1040,1094502817254269082),(1041,963870386218524806),(1042,11745468555),(1043,1040432131183337622),(1044,66528171884635),(1045,1040455772226838663),(1046,130300249006171),(1047,564567457559610160777958359176),(1048,128108541304966),(1049,129206643695786),(1050,1058448728581857446),(1051,96768768565387),(1052,1094504467595583658),(1053,1040432130981437511),(1054,1040432130981970062),(1055,8929278093840834101274),(1056,8966171584196203208917),(1057,8080597228530393317516),(1059,544759209186050283942687490201),(1060,999917329071677587),(1062,77380403125894095123644584),(1063,9187573050422951600297),(1064,842274297670213779),(1065,1153054010590830768),(1068,481918149437284378),(1069,828762948696744074),(1070,136351858475181),(1071,8120926281),(1072,65289669010057027776749704),(1073,130307833036972),(1074,102816753819802),(1075,2028404386284037923462673126735878),(1076,94012271190042),(1077,2170465435547780508135207559380998),(1078,136347294523422),(1079,481917598876090382),(1080,91816133935174),(1081,66528171671602),(1082,8633913992245169733770),(1083,463901001343385614),(1085,463924643527843887),(1086,129207784136843),(1087,129207784038539),(1088,134705409056818),(1089,6457108101409060773986),(1090,100063678767134),(1091,7969930299079226622057),(1092,8191345281055680061587),(1093,103915594293390),(1094,517946946456313882),(1095,486447588594638895),(1096,16106790942),(1097,1117024664621220021),(1098,62129588371516),(1099,100617059377294),(1100,1094495120404332698),(1101,62129588273200),(1102,6936818031166705787020),(1103,1245215),(1104,481917599077490714),(1105,136351858401432),(1106,1062942976655319104),(1107,9445854495102983708888),(1108,1053968764360220736),(1109,508942496047759407),(1110,1080993112984207494),(1111,8043744249685446492182),(1112,75264524655623515695136942),(1113,96217066496134),(1114,1094477526070509718),(1115,1094477526070542490),(1116,119311374540934),(1117,8966135555399117086874),(1118,9187564034976151478425),(1119,788210208736329792),(1120,999919527894032538),(1121,1094498968359362743),(1122,100617461899411),(1123,66528171720760),(1124,6107578442),(1125,517964540790104090),(1126,47833453879321),(1127,66528171712568),(1128,1099011915513651410),(1129,102816082665611),(1130,73752592532275843088703636),(1131,7583907854),(1132,62129588420682),(1136,633898146528867646032141738150),(1138,262473513392659557448776220682),(1139,58830449500202),(1141,9150621010532305518656),(1143,6107512858),(1146,414381199000559647),(1147,7584186472),(1148,1117026313418997970),(1150,1425454),(1151,396364600662482975),(1152,999917878961627271),(1153,7453250304037310546059),(1154,8966176068551893532811),(1155,9445854495651665453209),(1156,1085494518957400233),(1157,508965587939713083),(1158,1035925232752582790),(1159,56630755123222),(1161,100616656593031),(1162,828746454143238279),(1163,1022435325195247754),(1164,8929264565456276480169),(1165,544997684231815238),(1166,16712081630),(1167,66528037625944),(1168,17044175241223),(1169,1058470170803527819),(1170,1085496717779509424),(1171,8486502191785355919560),(1172,1040455772025577647),(1173,11879686190),(1174,7584186416),(1175,14563549276),(1177,1053962165746810910),(1178,1103514962096447634),(1179,9445818461907850756265),(1180,35738087735338),(1181,56630755123282),(1182,14160715850),(1185,1004420377198420115),(1186,1040455771153162409),(1187,1121523315976364201),(1188,1121529913046130869),(1189,7584055384),(1190,7584047192),(1191,16644964574),(1192,8966176093294126874824),(1193,1044962122311319752),(1194,1121530463808970968),(1196,463901001410535455),(1197,1121498022309003318),(1198,1000289707586574404256400736290),(1199,69823804974938738677637293),(1200,62129319895114),(1201,391843957598208031),(1202,7584153677),(1203,73752592536779443454320793),(1204,1062978719844090060),(1205,2129900615736198756450881027457048),(1206,8412526041763293757582),(1207,128101225758808),(1208,13624025158),(1209,128104850071694),(1211,544998784414605372),(1212,1121528814071316649),(1213,133605831123122),(1214,15089887047995372142626),(1216,9187573055923462799573),(1217,2028456387322249135360833805762570),(1218,9003105606939157643476),(1220,8965919311140156309530),(1221,145657470096019569166547312004427082432546),(1222,9187505471138766872729),(1223,284756435575738605669514952710),(1224,58830046847058),(1225,1040455770481967273),(1226,1080993118353596618),(1227,8966198612941531087050),(1228,47834259185689),(1229,792729753094414482),(1230,6936818041062713122950),(1231,2028466291749552949036331521163270),(1232,247615514129584100224161562642),(1233,1040455771018895529),(1234,277330306866150144393750085666),(1235,63779258589244),(1236,8929070911222122463402),(1237,62129588469840),(1238,73148683074335284833992909),(1239,999917328870269063),(1240,59927343505434),(1241,108807788399861599707005000),(1242,66528171884636),(1243,698140964632444992),(1244,8965964399368870273158),(1245,63779258589276),(1246,73148203422957272563351750),(1247,15704342559),(1249,1785946),(1250,1917034),(1251,9445854494551617118384),(1252,74962366992199753001500882),(1253,48384350699527),(1254,1094504467595583690),(1255,8191327264457341984921),(1257,6241755206),(1258,123615616849935886723506194),(1259,102158438020457321854566470),(1260,2312449737668461176812097617018914),(1261,1085496717980950733),(1262,1058448728514699406),(1264,579424854020289055635369484460),(1265,2271889873847502041422045460684834),(1266,282280554353303067819310907410),(1267,127008761258150),(1268,136355885252797),(1269,1035927974148694058),(1270,8523395679932774531207),(1271,8929066404872709161106),(1272,846779546028187787),(1273,1058449279075721355),(1274,63475173277808086433841299),(1275,73148203431966121018425546),(1277,73450656103665879947215002),(1278,16108069005),(1279,16617195862012337758510131421869432850),(1280,1094495120471548039),(1281,56630687907854),(1282,73148535482366097423524041),(1283,8191345281051921088526),(1284,599233709365912283561411625098),(1285,1094477526137757862),(1286,1026942225773822109),(1287,1819518574713471015),(1289,2150183033198864495656684560629826),(1290,102816485187731),(1291,8560329705972183711912),(1292,8929061901822569136274),(1293,1085470876840091821),(1294,132506453704913),(1295,43985162985495),(1296,71032730754029767500349595),(1297,5839167568),(1298,77380439978847096849219753),(1299,1121521666105114777),(1300,75264561580636860640370904),(1301,8191345281055679815827),(1302,8929070911221921120426),(1303,16107044929),(1304,990878239617548315),(1305,9445854495651665469621),(1307,842273747780214938),(1308,134706416558269),(1310,1094484123408851079),(1311,972878136168620182),(1312,1121515065813704854),(1313,8966135536155247419546),(1314,7584178280),(1315,1153054007570014289),(1316,936845491261612167),(1317,134156727279763),(1318,517970588104065111),(1319,1153054011597127761),(1320,1085496715363328157),(1321,103916131229846),(1322,633900564675690833456655655079),(1323,544992735355404313),(1324,1094498968963309715),(1325,1067475172176052429),(1326,1094478076094898330),(1327,1121496924341788841),(1328,98410049232934),(1329,792728652710264968),(1330,1044962122311319761),(1331,8523400165938068603033),(1332,7969822201690302128264),(1333,8670987639222433071242),(1334,1053939631262097546),(1335,8670996634326321684648),(1336,126449676247070),(1337,846771848238809236),(1338,8855504637700055998634),(1340,68916963058801972490772634),(1341,66528171753532),(1342,123616834470152191827386402),(1343,3210107308278544547854),(1345,544992735355478071),(1346,9445818460257039810729),(1347,1121529913046376658),(1349,8966117539350199099539),(1350,74962256293718160435437736),(1351,9445818460806795698345),(1352,136354006221005),(1353,851282596369686674),(1354,133604757094517),(1355,1094477525197996179),(1356,121504155983932),(1357,481939041164943371),(1358,8966117539901095518355),(1359,1062978718434410635),(1360,9187397382547679944840),(1361,9445854489054595588249),(1362,133605831155925),(1363,517963990832963606),(1364,544997684231667760),(1365,1523770),(1366,8929061902373466005673),(1368,1094495670428688586),(1369,8117274542246364078220),(1370,1117024664621359281),(1371,299616854756740847033538379810),(1372,614091710584585833374241325254),(1373,127005405601927),(1374,116009685147786),(1375,131953543487662),(1376,63778855542829),(1377,1094503917571096746),(1378,59379802398749),(1379,96768768458795),(1380,299615645683329272013247643682),(1381,6936818041062511763590),(1382,123615100291544634567647238),(1383,50581561876533),(1384,117269494144196338226946082),(1385,122407096840658888262115334),(1386,122105197422654854925770786),(1387,102816485294234),(1388,1089987120515678387),(1389,8670956099179688181899),(1390,132502896590990),(1391,1058449279075868826),(1392,1094503917571219669),(1393,77380144839949663889391791),(1394,999920078253801619),(1397,1094478076094660755),(1398,990895282651816076),(1399,14832845001),(1400,73450914551760238665187532),(1401,1121529913046163637),(1402,544994935586914384),(1403,1040428282691272873),(1404,103366643761299),(1405,8191327264457341853834),(1406,59380809293866),(1407,96218677100583),(1409,103915862720668),(1410,129204428857483),(1411,98416425255046),(1412,8966135548799832473746),(1414,8486502191235264069775),(1415,8486502191235264069766),(1416,9187573055923462799541),(1417,1094498968963571890),(1418,8929066404873044705419),(1419,1040432681274695830),(1420,788210208669253766),(1421,71032583247640519358505117),(1422,8523413684433464967302),(1423,68915745429563624255717533),(1424,517946396499173414),(1425,986407080079843475),(1426,8855495625550381531290),(1427,127008760782983),(1428,8523395679932774949014),(1429,1040455769877831815),(1430,810744701695393960),(1431,62129319895054),(1433,134698295296056),(1434,1121528813870399654),(1435,91812442529834),(1436,32439284441130),(1437,152),(1438,253977),(1439,4295352335),(1440,129207784546474),(1441,968374537145409671),(1442,4243233078744281964594),(1443,7584153648),(1444,56630687957006),(1445,396364601467789343),(1446,14831984728),(1447,43985163116575),(1448,8412526042313250930856),(1449,98967590600734),(1452,73146875099735434166681735),(1453,98967590600768),(1454,6899893027719043416128),(1455,517972787127312410),(1457,824256600088977543),(1458,1117026313418776754),(1461,119853948690496),(1462,102816283992218),(1464,8191340768108727459987),(1465,1040455773099180166),(1466,1094503917571063974),(1467,126458199072832),(1468,1094503917638443174),(1469,102816753819818),(1470,101716571013289),(1471,127008760971335),(1472,995415378779332754),(1473,6862977020473640075402),(1474,842269349196808334),(1475,58829979648070),(1476,58829979648014),(1477,73450730043779953600913542),(1478,8634076146023963771018),(1479,120958829625483),(1480,6107578394),(1481,247615514129579596624601300998),(1482,56631426211878),(1483,96768768688267),(1484,102816149790859),(1486,8670987648018593210506),(1487,1058470170803527855),(1488,8929278093840833822746),(1489,633898146454878002256446587046),(1490,15052993573043837698114),(1491,1040455770549117063),(1492,96768768680071),(1493,6899893028269067485214),(1494,15053052125886106181698),(1495,96217066496030),(1496,96218677321863),(1497,96768768532615),(1498,8744810635517526139046),(1499,828762948562706598),(1500,1085496717980590253),(1501,62125561430054),(1502,8744810635517526138919),(1503,8191345281055142944907),(1504,8670969634721742692491),(1505,129758144512139),(1506,1053937981793214605),(1507,1053944579802652841),(1508,132503232192542),(1509,972888030699503764),(1510,1121528814205984944),(1511,1121528814205796528),(1515,1085481871016697998),(1516,8191345281055680061597),(1517,59379802447931),(1518,486447590205251631),(1519,14630494238),(1520,1094503917571219657),(1521,16617195864489124568339110882378334214),(1522,8965964399369407144070),(1523,833262699429347468),(1524,1121523315976298665),(1525,8597119583839509921932),(1528,599232500440088165882096926854),(1529,101167351849095),(1530,601694174053664785228046057536),(1531,62129588420650),(1533,9150666051479267508390),(1535,66528171745340),(1536,9482684926257677164683),(1537,8707921672960638042284),(1538,74962366776000577105117318),(1539,1053967119656853683),(1540,1080993118353195178),(1541,8523413676186657964167),(1543,1058449279075877039),(1544,62129588363324),(1545,1058470171944280203),(1546,968375087236792473),(1547,77380144844453266201116843),(1548,9150679559526753444023),(1549,71031291808897980798419078),(1550,522480785270988887),(1551,1884262),(1552,517946396431958042),(1553,66497856869826268782346380),(1554,508942495175229478),(1555,9799024774),(1556,1085494515534741673),(1557,62870784240555355209318430),(1559,1058448728514674823),(1560,1094478076094898346),(1561,1094477526137757831),(1562,68915671629080378624761991),(1563,788210208736362526),(1564,6494042126903478927390),(1567,842273747780182166),(1570,114358605643825),(1572,1080993118353236138),(1573,132502896558222),(1574,16643981377),(1575,1040432681274720431),(1577,8080516174183870578843),(1578,127001244287006),(1579,14429905047),(1580,596756014607177867081553363110),(1581,517946396499173398),(1582,8375664084311025746090),(1583,1121521114201645228),(1584,508965587134193711),(1585,1094495120404078731),(1587,824254950418882710),(1588,846779546028318867),(1589,1026919682631098536),(1591,828762948898177171),(1593,481935743770910751),(1594,96768767647783),(1595,999917878962176023),(1596,70729023428980979902242951),(1597,8966144560948835467414),(1598,544998782937866299),(1599,391843957598109727),(1600,67103352950441142341681286),(1603,265742617134940179),(1604,1085468127255675049),(1606,968367938397724810),(1607,1121498024188764299),(1608,132502560792622),(1609,7564011833272860573837),(1613,508965588342104111),(1615,1099011913835569335),(1617,1157543865919889555),(1618,130306087952526),(1620,1753174),(1621,1824012830908153922),(1625,1094498968963342483),(1628,7584178224),(1629,1837523629790265410),(1630,133605830647955),(1631,1040432681274515591),(1632,6863017558368784269427),(1633,222109000056931),(1635,88859811120687052400967720),(1636,1085494518957334697),(1637,846779546430816403),(1639,74962256293718159898493070),(1640,123617129618052973334986786),(1641,9150666051479267631279),(1642,94012204048437),(1643,4464621031973259255856),(1646,16949685320931284596141119062757670946),(1647,1053892896446726170),(1648,116006262300770),(1649,128657490427930),(1651,1040455773099180175),(1652,1058466320700645515),(1653,1040432681274704047),(1655,132502896558219),(1656,117570471193471488694116358),(1657,98967590600735),(1658,9187573052624927580329),(1660,94012606734386),(1661,1085496717511073962),(1663,8966135553199758000274),(1664,91812912316438),(1665,9445818460806326050992),(1666,117570471175457090184601610),(1668,73751411801025943633633433),(1669,77380439978845446105137305),(1670,8117544790661948219532),(1672,544965794837422121),(1673,62129588469808),(1676,7785373756),(1677,481918149437308975),(1679,122406174417886809864421391),(1684,8966176092743229816966),(1685,1062978718233125037),(1686,517976086736068650),(1687,7969898764532966408340),(1690,103916131229862),(1692,995345550394482719),(1696,7969817698090674757768),(1699,98409981984790),(1702,130304678666394),(1703,950307905725718559),(1707,842268248410013742),(1708,119311172296726),(1710,1121528813870096557),(1715,102816082665614),(1719,463901001410535438),(1720,70126220951324129169359015),(1721,1040455772226789511),(1722,1085492866602918065),(1723,4243233078744013266991),(1725,62129655259183),(1727,828762946549137542),(1729,7181393946),(1733,3154403342),(1734,68915671624570731414888598),(1736,8121000024),(1739,77380439906763656703639600),(1740,633900563716221425554539389082),(1744,846779545893945483),(1752,1103507265045233832),(1754,990904628500709524),(1758,8080633257327412322444),(1759,6789217056979600720008),(1760,8080502667232071082118),(1763,7969822201690302128278),(1764,2434178864865653283477311055216692),(1766,601707171445247327774319198361),(1767,936835043686441096),(1777,824242854582894622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8c19187f904b1 0xc740ec81e70eae 0xca40c5823f05ee 0x7416987888713) (w 0xe41ba80831756 0xf419142d3859e 0x1d3c3e38a850eae 0x1d1c25e86ef121e)) (q (w 0x4440668de3094e 0x1d341c48761026e 0x304094800b0072 0xf4406432380f2) (w 0x289c3a787530eae 0x12f420481b115c6 0x264048825f12e6 0x3041918111112e))) (q (q (w 0x1e401c874d1756 0xd2c172838905a6 0x224444d42d3859e 0xc8c1b586090ea6) (w 0x20437187510e86 0x110449942e58106 0xb943448b710e92 0x2240e283eb0e8e)) (q (w 0x53428985e900da 0x1b8c3aa80c102a2 0x20c040801d1372 0x303c03c818b0e9a) (w 0x7643f181508113 0x2eac12f81290182 0xb3c01c80990e9a 0xb3c03c82d30112)))) (q (q (q (w 0x3122044c18d1676 0xb3c1a086e30832 0x303c4f98af90502 0x716194823f0ff2) (w 0xb7c1b683690901 0x1b8c01a8107019a 0xa6c15082c10e7e 0xa6e06287430512)) (q (w 0x4c43a48afd0ea1 0xa6c1a0834303da 0x7143a887530ee2 0x1e404486f313e2) (w 0x4c4671429b9676 0x30e41e442d38226 0x21940a8806d0542 0xa04169814d0686))) (q (q (w 0x2cec3a680c50536 0x1e437989f1038a 0x30dc2f2429b8112 0x1ac11e8c691436) (w 0xa6c1678b530402 0x22437981c513e2 0x30444e408980f2 0xa6e01a8a62838b)) (q (w 0x79451442d38106 0x15c417941e58b2a 0xb9607783190972 0xc8e1ca853f1235) (w 0xb2e08782cb0211 0xe9a1bac0590821 0x79c2bd4389947a 0x17da1e2c1b51416))))) (q (q (q (q (w 0x8cc04943c784da 0xf2e18c8cbe8467 0x2e2a1f5c899002d 0x36321fac0070042) (w 0x364643440398ce 0xfc41fc85b4881f 0x2f34203878c87e3 0xaac059882687f3)) (q (w 0x11962a38cbc8833 0x8422784d70969 0x2f8457d89e68903 0x12762a38021073e) (w 0x844bd8aa51901 0x276c30144a5889e 0x7dc0728d1a8953 0xf7433940e586a2))) (q (q (w 0x12ae069801887bb 0x12be07480ed0ebd 0x108443b85b310f5 0x2ddc21044d1872a) (w 0x47436681fe89cb 0x58410e811b15a6 0x1e2a273c8771ade 0x5843be811d116a)) (q (w 0x139e3ae879b09ce 0xce40ce822313c9 0x67619b824d0492 0xf44214853917c5) (w 0x7d45bb84e51692 0x22d43c5811d033a 0x139c06f80d70efa 0x16b4307807111fa)))) (q (q (q (w 0x9c009875d0f42 0x1e943ce879f0e86 0x20c014802b16ea 0x1e7c0ac84e6833b) (w 0x1d0c00985ad00e2 0x1e9404188fd004e 0x2e44014802b16ea 0x844d784390f3e)) (q (w 0x11644d7419d833a 0x14e449d43398a62 0x141c5a4843909cf 0x1e943ce84e5079e) (w 0xce459d80830032 0xa40158b75033a 0x256c3d6455780e2 0x12f426280df021e))) (q (q (w 0x2d6a2b7c93b0936 0xdc14185718622 0x108c0f4809b0792 0x14445a481450282) (w 0x1e743d184e5079e 0x2d220a0c5290f4a 0x1df406f84990a72 0x155c2b784390282)) (q (w 0x2cec0418b770032 0x67419c879d00f2 0xac5ba87a50e86 0x1c40138029003e) (w 0x154095875e803f 0x51640187888283 0x14441e7807109c9 0x2d220cec01f0282)))))) (q (q (q (q (q (w 0x67421c807109ce 0x67603c855f091a 0xa0406688531795 0x283429c81e9046e) (w 0x13941e7850f1692 0x3042af848d0f46 0x64040875f08be 0x1a2403c81411676)) (q (w 0x50600f8071033a 0x2dcc14480df1a01 0x117c52c86310efa 0x1e942a3887f0ebe) (w 0x1d0c00f848d0282 0x2d42328c7a8283 0x151c43f8b130ebe 0x5043ce801f0f46))) (q (q (w 0x1642578b3a833b 0x1e743d18c7b1132 0x2cc58644e58282 0x7c27280550ebe) (w 0x5043ce84590a62 0x1a340f2401f833a 0x2b845f0838a8283 0x79628c87bc833b)) (q (w 0x1a2422a8a0d1455 0x139e5d4880289cb 0x1ed22abc4770211 0x153c3dd87cd183a) (w 0x79c3e7456f8aaa 0x15662ac82f305ea 0x31341368aa9183d 0x1c5ac4575945e)))) (q (q (q (w 0x17461888dbe8af3 0x137a23ec47d0aad 0x230c67f80bb016e 0x2c0c56f45578552) (w 0x2ecc47e45e98f12 0x97c30085768c07 0x2caa302c1bd164e 0x6f46674621805a)) (q (w 0x79c5fd4625964e 0x11c434046578aee 0x25f4376863f0cba 0x19962fa858b06de) (w 0x17122bcc0eb0af1 0x347c661466794ea 0x19be0fb87fd0fe6 0x1aec68f8877032d))) (q (q (w 0x99c13586990306 0x19be0fb8c9b0cde 0x234233dc9ab0ea5 0x2cd2330c68b0cc2) (w 0x19da340c7d30dfe 0x168634685a1151e 0x1a8e1578a931845 0x1c0431d85410c31)) (q (w 0xf5c1ea869d06e6 0x1ad6038841e8d57 0x184c235c71308d5 0x2ce42db893914fa) (w 0x1aee1a889a70b9e 0xb7a235ca7d08d5 0xbe4145833502b2 0x10c437646bd86a2))))) (q (q (q (q (w 0x1af45ed83f714fa 0x184c6e485f48dc3 0x2ce42db89390d76 0xfdc1a889a708ea) (w 0x262a309c5cf17b6 0xbf41fb8613076a 0x11d4402889b0bea 0x173c5ed8351134e)) (q (w 0x16ce2d9841a8c27 0x1a7420f80150931 0x236427580a70892 0xecc1db85b30c3e) (w 0x1f443d987730dda 0x2f6c1a889a708ea 0x1be43cc81fb0b9e 0xfec29f8590814f))) (q (q (w 0x2f6c2f880a706f2 0x1e642e7846b14fa 0x9c43b9826f0306 0x1b843ab40a78fa2) (w 0xa4c44680a71356 0x1dcc30986bb08d6 0x269c23a87d10f66 0x1f742e78bdb06a2)) (q (w 0x1af43ab40a78f32 0x16da053c799014e 0x303a0fdc17502f2 0x9be10786671892) (w 0x1fc2138cb070f11 0x342a1fdc02d004e 0xb52224c6890636 0x11d606282d58636)))) (q (q (q (w 0xf6a275c31905dd 0x209a06bc44301ae 0x122411d43db8582 0x6e40dd80728913) (w 0x78c0eb857a8b67 0x1af61188c5c8be3 0xd02226c6f90899 0x6ec12c8c4f0d7a)) (q (w 0x77c13c87ce8d7b 0x83c0dd82590f46 0x2fcc0408d7e8dc3 0x6ec3f882a70dc2) (w 0x5bc43e875e8dc3 0x209c3c486bd0166 0x26da059c20f0dc2 0x22fc41e416f80aa))) (q (q (w 0x21c0a6816a8dc3 0x2ac13c8b5b1a6a 0x2df40b786e101ce 0x313c0dd883d04b2) (w 0x39c59d4087904e 0x209c04382110ebe 0x317c52b87ac810f 0x15f4391879d0afe)) (q (w 0x3ac5a18b830af6 0x21c002802f004e 0x6ec4138c4f05ee 0x2cf43a140278166) (w 0x2ae13c8b5a810f 0x2cc37a8027053a 0x8bc0bf416b8eee 0x15e401381bb02d6))))))) (q (q (q (q (q (q (w 0x1ddc05980870e46 0xb0418a8a6e8167 0x1c8c0598ceb04b2 0x9c0dd87a3010e) (w 0x79c5fa40878eee 0x6ec6758259174e 0x2d6c11a88388167 0xa7c05981e30196)) (q (w 0x6ec3d18b790a8e 0x9e3bb8087004e 0x12f420f8ca3149d 0x1eb432b8b730cbe) (w 0xe3440a857f0376 0x151459380711252 0x1ddc67582f7004e 0x10845918b6a810f))) (q (q (w 0x9c3d381bb16e6 0x19b43bb8929071a 0x2c9c0388815010e 0x1ddc67580270a8a) (w 0x2c9c5da8219030e 0x15140dd825100ae 0x2dca043c777004e 0x9c2a281bb18ae)) (q (w 0x2c50c80050eee 0x9c0dd808710ea 0x268c5d940878eee 0xcfc3e78559133a) (w 0x1e8c04382010676 0x9c2a288150376 0x34d456540878eee 0x2ce1068b5d0312)))) (q (q (q (w 0x8640c380e71145 0x2cc32b8cef02d7 0x209c627802f128a 0x9c2a28929010e) (w 0x2dca059c7770376 0xc4c06587310292 0x209c01781bb0f46 0x21c62789451252)) (q (w 0x2cc3bb80270a8a 0x6ec0788b72810f 0x9c2a28c0b117e 0x2ce3bb8087107a) (w 0x2c5c41382c10155 0x21c12c89930166 0x9c3bb81bb0a8a 0x2ce41d8498810f))) (q (q (w 0x313c675829f0129 0x5be0ef857081e3 0x7b463188e70f3d 0x1e9c48b8081107a) (w 0x195c29e8827004e 0xa7c62783130376 0x9e413e8b5b010e 0x197a10cc7770502)) (q (w 0x8643ce84cb0166 0x5bc18987230f5a 0x209c62780cd05ee 0x9e413e8b5b053e) (w 0xc9a059c0870eee 0x1ea20b7c16b10ca 0xc4c2ad8bcd17ee 0x7b467587a702de))))) (q (q (q (q (w 0x209c07380270832 0xaac0a48b730a7a 0x96439880870ebe 0x1ddc0598abb0376) (w 0x327c2658b3282df 0x5bc18b8bc70f5a 0x2dc073879d0e46 0x1d7c15588270292)) (q (w 0x9643988abb05ee 0x9c04380b319d6 0xd12013c7770376 0xf3c0f6850d0c4e) (w 0x2ce2e788d90b6e 0x5be2a389db15e1 0x29ec44684ed0c39 0xcca10cc6350526))) (q (q (w 0x9461498b2118ea 0x106a14ecb750e41 0x126c26185391726 0x13d2189c395121e) (w 0x1ae2193c41b0a6e 0x14ea265c5150a2e 0x2f6a276c517084a 0x7dc0af45178b9a)) (q (w 0xa2c148866e8ab3 0x1c822adc5590526 0x2b2457a45719626 0x196c29c8535099a) (w 0x36c2266c635118e 0x1458e455d8aba 0x196e31887208c4f 0x196a336c8670665)))) (q (q (q (w 0x185e21c853d0c2e 0x1fea337cd710aed 0x1b7c18746e180fe 0x1bc621c849a8ddf) (w 0x1c8237cca970e41 0x27a457543f587ea 0xab465e862b12f6 0x1e545888680855b)) (q (w 0x17e41b6865e8e27 0x335a215c58b0856 0xdbc1838309103e 0x2d6a38dc6ed14fa) (w 0x2e64273472384fa 0x139e151872316b6 0x234c13c82d31005 0x5a4273889f00f2))) (q (q (w 0x139c00c889e89cf 0x139c044881289cf 0x269c05b8a9489cf 0x1ea43af834b0ec2) (w 0x1a43498b991372 0x2d6c18e827d0072 0x3240448169137e 0x342205bc4e700f2)) (q (w 0xc6c323807906ba 0x204c59d84e7016e 0x33ac14f82ce816f 0x2ebc56340c9989e) (w 0x1d0c14482ab1272 0x20dc27f806089cf 0x216c6e682030102 0x1ac27382038c62)))))) (q (q (q (q (q (w 0x15244a482cf13c2 0x2dc03c87410192 0x8434484a11026 0x309a064cb3b0632) (w 0x80c1558bf5172e 0x12844f08a5f00d6 0xc643fa80210d12 0x9c2a4894900f2)) (q (w 0x9f40554203847e 0x9c2a489490406 0x8fc05b80c902d2 0xb3a055cb3b1026) (w 0x32613c827d19e6 0x5a44df8d130f51 0x1cfc30987528407 0x1d1439c87510e82))) (q (q (w 0x15fc10187430e96 0xad418d86470ce2 0x1a2413182810192 0x2cec05580b70ca2) (w 0x1ad412e42039026 0x74c35d870703da 0x148c290867b1136 0x1d4c3b88bdb0a6e)) (q (w 0x80c0108ca90ca2 0x1cfc3a887390e96 0x1d0c05b87410156 0x191c5a842cf9026) (w 0xa244bd862b0326 0x152406981ed1272 0x1d04167831f12f2 0x161c05b80ab0e86)))) (q (q (q (w 0x2d6a167c2031026 0x128632386450326 0xf763148d5907b9 0xc7c4bc85490942) (w 0x1a241ee44a18d12 0x66440d816087bb 0x7b412e825900e2 0x15841d7859089cf)) (q (w 0x226c4d588ff03a6 0x2b044dd85370a6a 0x2fdc29e83dd0c66 0x1ea42e784e71672) (w 0x1d743c580df0942 0xb3c0b489bf0efa 0x8465486510406 0x2ae40980ab016e))) (q (q (w 0x2de3a188050e81 0x13da101c2250bb5 0x35a112c11b07ae 0x268420e40d7822e) (w 0xf5e03f8b4f059f 0x23421eec35d0dfd 0xb12250c9c90c92 0x20448142c5862a)) (q (w 0xa4c12282e289cf 0x20e439042459842 0x8b62a3822c8a43 0xaca22cc4590e41) (w 0xa7c39042b38c1e 0xa8e1518720853f 0x1c82152c2a50e41 0x18ac39045618c8e))))) (q (q (q (q (w 0x18a631487208c57 0x1c82316c62d0e41 0x200c39045478a8e 0x151630785448c63) (w 0x119a158c60f0561 0x113c39044678c1e 0x114e2298720889f 0x1c8222bc4570e41)) (q (w 0x1174390445f88be 0xaa6154872088bb 0x1c82322c6450e41 0x1b6439042ab8556) (w 0x1926307870e8c8f 0x152a33dc8990e41 0x230c390454b8c1e 0x1ad645d87208d27))) (q (q (w 0x1c8235dc8f90e41 0x22d439046d9920a 0x1c8e4e487208e1f 0x1c82392c60f1379) (w 0x1f9439047279302 0x1cae3078a288e53 0x2812396c9cd0e41 0x183c4fb472f8c1e)) (q (w 0x1cf64c287208e6f 0x1c823a6ca330e41 0x2ae439047559516 0x1dae54e87208eb7) (w 0x1c823b9c60f1431 0x265c39047778f6e 0x1e1e57987208f07 0x229a3cac60f1629)))) (q (q (q (w 0x183c51c47998c1e 0x1ece57887208f47 0x1c823dacb650e41 0x1e4439047b79832) (w 0x1eee4a887208f23 0x1c823e3ca010e41 0x183c37b47c99866 0x1f3661887208def)) (q (w 0x1c823e8ca0b0e41 0x2c2439045e38bc6 0x1f764c487208fa7 0x1c823f1ca430e41) (w 0xf0439047e59042 0x1fae65987208783 0x1c823f6ca4b0e41 0x33fc39047f19292))) (q (q (w 0x1fee3078a548ff3 0x1c82401cac30e41 0x33d439047ef8fde 0x13e627c8720901f) (w 0x1cea38ec71d0e41 0x183c4d6473b8c1e 0x204e30789189023 0x1c8240ac60f1559)) (q (w 0x183c185481f94b2 0x20863078bf08617 0x1bea41ccc050e41 0x5c39046fb8c1e) (w 0x20ee4dc8720802f 0x1c82420c8410e41 0x33c39048459562 0x212e5f28720819f)))))))) (q (q (q (q (q (q (q (w 0xe1a42ac9fb0e41 0x22dc39043878c1e 0x1bd630786f490af 0x1842433c60f1411) (w 0x19fc39046118c1e 0x21d630789a88cff 0x118243cc60f1459 0x183c2d844618c1e)) (q (w 0x1bf637e87208b63 0x1c8244ccb790e41 0x146c390489f94ba 0x228e3078ba08a37) (w 0x1c82427c84f0e41 0x183c23d431f863e 0x1eae30787aa88f7 0x27ba26fc4df0e41))) (q (q (w 0x1f2c39048a78c1e 0x22d651e87208f97 0x1c823b1c7630e41 0x183c07b48b7950e) (w 0xf161e2872081ef 0x1c8241fc60f107d 0x8a439043eb87d6 0x85e10b87208453)) (q (w 0x1c82010c0210e41 0x127439043898712 0x5063078140893b 0x1c82232c4650e41) (w 0x7c390419d833a 0x15be307856e803f 0x1c822bcc60f0af1 0x12943904145828a)))) (q (q (q (w 0x12062408720894b 0x24d220cc4190e41 0x183c56c48bb8c1e 0x155e2ab8720917f) (w 0x1c82330c6610e41 0x183c04343398672 0x3c60788720810f 0x1c82307cd290e41)) (q (w 0xab4390416f82de 0x1c4e3898720855b 0x1c82461c9070e41 0x2ac390464d8c9a) (w 0x128625087208157 0x34ba116c22d0e41 0x20c4681472189c2 0x19d2468c4b70752))) (q (q (w 0x9e40064675897a 0xafc30e48db84fa 0x54a147c28f1a36 0x1eaa09ecaed027a) (w 0x1df215fc77d0526 0xe4e3d287a70726 0x1cda3d5c85f131d 0x1df223bc50708ee)) (q (w 0x41404948dd82d2 0x237646e873e91bf 0xd82471c6350cb1 0xb2419048e98462) (w 0x23b6144862c8643 0x271a478c4390c51 0x151c13748f38502 0x6f429e888291f3))))) (q (q (q (q (w 0x1822441c0830c4a 0x2c843a048fb8462 0x804069490398fe 0x10bc29d40d38316) (w 0x8561418214920b 0x582406c4c51019 0x283c30d4245848a 0x18cc47649078a82)) (q (w 0x1e36140878c91db 0x292404b806302f5 0xb72488c2811896 0x30841b481ed15fe) (w 0x151248bc293111a 0x97c12c8ce7040a 0xc540dd8b511233 0x2dcc10885449237))) (q (q (w 0x1d9401349319632 0x83c2a28ce68ecb 0x187249ac25904be 0x110444688cb0cfa) (w 0x8840ff493f8526 0x1d5c26284969283 0x1740a749458e8e 0xba43fc405380a6)) (q (w 0x14e02980789293 0x5a4a8c2890c55 0xe14294895788ce 0x12a62c384a892b7) (w 0x25ce1c283df0e6d 0x1f9a1c5c5870715 0x161c25947e78b0e 0x1c8e2c387228967)))) (q (q (q (w 0x32007c587001d 0x161c004400d8b0e 0x1cae2c3872a8013 0x1f8226cc58709b1) (w 0x161c50647e18b0e 0x25ee2c38a2692eb 0x1eca3adc5870eb5 0x161c3e747b38b0e)) (q (w 0x25fe2c38c348f9f 0x31aa1ddc5870775 0x161c53c49818b0e 0x1b762c386dc930b) (w 0x35d242ac58710a9 0x161c4c649878b0e 0x262e2c38a1c9313 0x25b2417c587105d))) (q (q (w 0x161c33f496d8b0e 0x1a962c386a48cff 0x32a4c6c587163d 0x161c1e440cb8b0e) (w 0x263e2c389e08793 0x100a4cbc58718b1 0x161c17344038b0e 0x2562c3809485cf)) (q (w 0x6720a0c5870281 0x161c340419d8b0e 0x11262c384488d03 0x1282272c58709c9) (w 0x161c07844a18b0e 0x1c4e2c3871281e3 0x236a0b7c58702dd 0x161c0e148db8b0e)))))) (q (q (q (q (q (w 0x161e2c3891a8387 0x103248dc6330c51 0x146c0a8440d84f2 0x12624cec12b08be) (w 0x13d45c9841301c2 0x268629b842909e6 0xb72167c2cf083d 0x5a43cd49a98332)) (q (w 0x25d409581508f37 0x1d163cd8744935b 0x97a3cdc5df1a55 0x1c341b349b784fe) (w 0x58e4f981629373 0x304c60d813302f5 0x16ac3dd49bd8372 0x285a3ddc5eb0316))) (q (q (w 0x27062a3818d053e 0x270409c81b5055d 0x5324e0c5471132 0x332a4e3c05b00a2) (w 0xd7c63449c986ba 0x26da4e4c9c916b6 0xf7442a49b78362 0x18264c5860887bb)) (q (w 0x26024e6c0210a65 0x77c5f349d18622 0x1f2600487cb0f92 0x1fe42b381650e3d) (w 0x1c34371875f1072 0xaa409681310252 0x50c1ae835f0f92 0x20fc3ce41438f9a)))) (q (q (q (w 0x159e325838a82cb 0x84c104897f02f9 0x1e7642988d08e3f 0x27745c28ad712d9) (w 0x11740be47c9841e 0x30e22880c28f9b 0x1fe629584790775 0x226201fc18b007d)) (q (w 0x151c51248398b3a 0x26e40a2483f8d12 0x62c0c68b9f181e 0x6d428e857a91a3) (w 0x14762ce8689062e 0xe2a4bfc5470f21 0x67459449b99682 0x1f324eec0210716))) (q (q (w 0x1f3601084b513da 0x1d6c2ee86430e59 0x198c33487768eb7 0xa740df80230eb6) (w 0x2c9c24e819d0e52 0x8400289ed074a 0x129439140238a8e 0x12762a3800b08ba)) (q (w 0xabe15788931381 0xabc3c8818d0c71 0xdfc5a084010422 0x151c3e9844f13ba) (w 0xabe011849d115a 0x6744ee844f0969 0x248c15744a58042 0x151c2ee88ad0802))))) (q (q (q (q (w 0xabe011849d094a 0x344e089a317d5 0x10062a3887f0f22 0x6345fd81990b25) (w 0x177415788070802 0x1cb4203805111fa 0x17c108820b0426 0x7b4011849d02fa)) (q (w 0x17e2a384a51682 0x151c4a387f10019 0x3428f8838855f 0x1e2200c54710fe) (w 0x10042b0862b0d46 0xfac2e18407055e 0x1441f1820b0426 0x12945a0800b10fa))) (q (q (w 0x1982028c05f0a8e 0x1440be87cd08ba 0x2d04011802100be 0x1a42028c547094a) (w 0x17e3a2807d00ee 0x13dc02189d30dc9 0x13041b9842109e2 0x10e3a284410992)) (q (w 0x1d9a157c279007d 0x10060b98179172a 0xabe00c82af0155 0x2cb412f831d0c8d) (w 0x307c5a480c900e2 0x230c65482af0a72 0x8425e80190d12 0x171411d8078855f)))) (q (q (q (w 0x61c1028243015e 0xe2c32d882b0aba 0x13ec27f85030c8a 0x8a43bb8c1307be) (w 0x18b2057c6890a8e 0x1bd42c342298c8a 0x63400c8531102a 0x10863a289828477)) (q (w 0xa72252cc6f1981 0x8e011802d074a 0xe961af820910f1 0x200c2a3805d1649) (w 0x16ec3ed405d8426 0x144c28783cf0b82 0x147e0f6853d0d0a 0x5322aec7090b1d))) (q (q (w 0x69c34e458780da 0x37c4b182e3141e 0xb6c24d45938e8a 0x3a41dd42db86ca) (w 0x18ae2118c448777 0x142c4b984550715 0xaac275445592ea 0x117405f463981ce)) (q (w 0x19863a2886a8c8f 0xa331c7450d2d 0x1d1434e40038e8a 0x1a163a2869e8cd3) (w 0x1ba21bec74506f9 0x1d1435c46978e8a 0x1a7e3a286ec8d3b 0x1a42351c7450d6d))))))) (q (q (q (q (q (q (w 0x1d1434a46918e8a 0x1ade3a289d48d2b 0x284a35cc7450e21 0x1d1455b46e58e8a) (w 0x1bb63a28acc8dd3 0x276237ac7451955 0x1d1465d47118e8a 0x57e3a2815e8eb7)) (q (w 0x34123b3c7451a3d 0x1d1467847cd8e8a 0x49e3a281268fb7 0x48a375c7450dd5) (w 0x1d1426941238e8a 0x20ae3a28ba489a7 0x184a41cc7451759 0x1d1433246138e8a))) (q (q (w 0x1aae3a286aa8ccb 0x19b22adc7450ab5 0x1d14265466d8e8a 0x1c6e3a2871a8997) (w 0x1562266c7450999 0x50c42b45598e8a 0x197447682de8287 0x8601086fc8e8b)) (q (w 0xe9237ec9571701 0x31e435943a58322 0x1e2c446877c90d7 0x32c498829e90f3) (w 0x2c5c6758a6701ce 0x20f40dd851d0796 0xa7e00c85310632 0x190a28ec4590a15)))) (q (q (q (w 0x185416f487f806a 0x17d230ac3010cba 0x23f22b1c2470ac6 0x20c62548938f7e) (w 0x14f4438826091db 0x23c22ffc2110bfe 0x21c63f4893b0c66 0xcd2478c3d91535)) (q (w 0x532498c3330092 0x7924abc8db018a 0x1a4434c49839342 0x274e14087a89383) (w 0x22ca4eac5470fa5 0x171c4e248b38106 0x270c1f48d8313b3 0x8e41158c270256))) (q (q (w 0x53c0ab8113106e 0x31c169806b070a 0x4424eec0791676 0x42a4efc31d12f6) (w 0x32a426e87350632 0x223446586cf11ba 0xa243ee473594f6 0x2cec0638735066a)) (q (w 0x2aac005851900f2 0x2e4539800e8e6b 0x115c11442a5854a 0x32a407484808fbb) (w 0xa943ee86cf03ca 0x10b403c8b3b018e 0x237450f8c5a8fbb 0xea417b88490eca))))) (q (q (q (q (w 0x114425b810b071a 0x232c65480e909ae 0xd2c1a887430fba 0x31c1c08aab0e6a) (w 0x146421680791676 0x7946544735800e 0xa8416a80bf0d9e 0x1ac2428479001e)) (q (w 0x270c094889d02a2 0x2cec0638381135a 0xd442d442d580f2 0x270c16a8aab0e6a) (w 0x31c1c0834b135a 0xb5621680791676 0x9c37089ff11dd 0x10a44d088dd11d6))) (q (q (w 0x1c36781e5098a 0x4743d0875d013a 0xa9411485a98e86 0x32a429988cb08ae) (w 0x1d0c08e851908d2 0x31c1c089ad1386 0xb72114c0791676 0x23741498c2118ea)) (q (w 0x212400c87650502 0x120408583a905ee 0x3a426b8451096e 0x1d0c08e80070452) (w 0x31c1c089ad1386 0x962114c0791676 0x143a152c5cb0ae6 0x12061c0812b12ea)))) (q (q (q (w 0x2924287c063184d 0x22cc03c8b3b012e 0x22f432586808ae7 0x1bfc09c464b92aa) (w 0x122c28989b48d03 0x12740858451059a 0x17341088c8d02fa 0x31c2e185cb0cd6)) (q (w 0x2cec26b864b0d9e 0x122e3cd868100f2 0x1a242b68c170549 0x3a42288849096e) (w 0x271c12e42a589ae 0x42c01a82c90312 0x127626b80c70212 0x12740768b050311))) (q (q (w 0x1a0424582a51166 0x2cec03c879b0502 0x614108825a854b 0x16640e186231166) (w 0x2cec15280390362 0x616140838500f2 0x22640ca84c50c19 0x6140d885991952)) (q (w 0x10cc06389df0d9e 0x2cec13f80790072 0x190439c8202830b 0xd441b78bdb084a) (w 0x14640f2865d11fe 0x2aac4e185330b52 0x237422b88d10902 0x7ac17b8315118e)))))) (q (q (q (q (q (w 0x11a40e485ad0bda 0x31c4ef86cf098a 0x9fc03c80390866 0x22cc04080831676) (w 0x61460f8ca9072a 0x2d43c4810c830b 0x1d8423f80e71046 0x61205ac0c70222)) (q (w 0x22cc05a81d903ce 0x2cec01c818d0106 0x231c388418580f2 0x79447f8739007a) (w 0x23740cac395098a 0x11a404c88970846 0x10cc06389df0d9e 0x9fc59d803900f2))) (q (q (w 0x20c05a88b28407 0x16640f38c1f0406 0x1e459d8039031a 0x2e8c1b041e79952) (w 0x62c0c689ad09ca 0x61212dc38104fe 0x2d40ec825b07d2 0x63404180811166)) (q (w 0x1e401c8433018e 0x2d60f38b3b04fe 0x2d44db8203183d 0x143c04840b59952) (w 0x70c08488b301da 0x10cc06380b509ae 0x9fc03c8b3b0072 0x6164c58572816b)))) (q (q (q (w 0xeac5be85bd1991 0x168c30383cd0222 0x117c35d41e784fe 0x2df446385bd0e7a) (w 0x80e0c6864f05ee 0x80c08380cd121d 0x79c45c87b9183e 0x168c36784c50c0e)) (q (w 0x262c1c589df1952 0x61400380c10386 0x1e401c8433016a 0xcca05ac27f1676) (w 0x79e1498c5b06d2 0x1e4a101c0cd05c5 0x14d4465425b819a 0x5740ad8aa704ff))) (q (q (w 0xd860a488dc854b 0x134a1d5cb1711f9 0x13644aa43cd876e 0xa0447e43e987f2) (w 0xf6e1ed8b1687f3 0x115e3cf811d0f15 0x1c150801d0685 0x227403681c28903)) (q (w 0x260403c80390182 0x6457c8c690902 0x1a416980088903 0x6403c8c270192) (w 0x1b412780908917 0x21d425187e70066 0xd409d81070596 0x1e461380c501da))))) (q (q (q (q (w 0x14c44e6848b1166 0x1e2019c4810032 0xce00c803313e2 0x93e07680350595) (w 0x3a408582f7016d 0x252c25e824f0dc6 0x98c019853117be 0x175c03c80c9018a)) (q (w 0x42a240c0190502 0x1cfc0778311125e 0x5342898113122e 0x2c0318081009e) (w 0x14c44e687430902 0x32406280331556 0x6414085d700f2 0x13c4528d388903))) (q (q (w 0x23ba24ec00b138e 0x237461081ed114a 0x17dc2e6849d0276 0x10b42408169023a) (w 0xa0406485d7018a 0x14c44e189cd04c6 0xcc00c8aab00f2 0x6de29881b68903)) (q (w 0x2f2c16689670715 0x127605d87e70216 0x4f4027815100da 0x1e406280330a62) (w 0x8a42eb44a3895e 0x175a114caab05aa 0x8a41c58391099a 0xbdc18d86cf066a)))) (q (q (q (w 0x93c0858bcb184e 0x31415a818d0902 0x1d744e1811d00f2 0x4ec46e8293095e) (w 0x645558531139a 0x5a425180330d12 0x12be4a585d685ab 0x128c16a84bd10a6)) (q (w 0x12043448169036e 0xb5653d86ce836f 0x1214074879d07d2 0x14ac1a886e308a2) (w 0x27344298391049e 0x1d0c24080331556 0x14c42898689036e 0x9441b580b68723))) (q (q (w 0x1b8c074810b05ee 0x175c4a584bd049e 0xcc55585130722 0x1d0c03c80c50902) (w 0x6dc00c813b11ba 0x12720dbc531139a 0x13c0a8806d01d2 0x14c406281b7027a)) (q (w 0x70a0dbc0790066 0x1ac0368b2d0072 0x6dc245848100f2 0x1cac42e42518032) (w 0x1cd41d485d7104e 0x1f9c29583c9096e 0x44c00389c3139a 0x3c0a680b90176))))))))) (q (q (q (q (q (q (q (q (w 0x3a4417803b0072 0x94409e80c10902 0x6dc24585310066 0xd821c8c01900f2) (w 0x25c0f682551842 0xe442058405047a 0x44c05c8039001e 0x9440a6813d105e)) (q (w 0x6dc24580e90182 0x2aac03c8531139a 0xce24080330032 0x101401d80c70715) (w 0x15cc048814d0062 0x2c0318081106e 0x6403c84810066 0x97429782d48067))) (q (q (w 0x1e8c289834b0d12 0x20429889cd0066 0x19cc16a41b78032 0x1a240db80c90592) (w 0x1e8c289834b0032 0x6de29889cd0066 0x12f43f08911095d 0x144c29681b70102)) (q (w 0x6de00580190a62 0x26020c2c2810309 0x9740a78039018a 0x18c04088370122) (w 0x223446e423d80f2 0x121c60a8aab0226 0x31416182c906ba 0x204445823d0192)))) (q (q (q (w 0x6429889cd00f2 0x6de0db80330696 0xb242fd8bff0d9d 0xd2c00c80c905a2) (w 0x14c44e680331386 0x237410c86ce84a3 0xd7460a85fb1556 0x270c1a582c305a2)) (q (w 0x14c44e6803300f2 0x146447d84ae84ab 0x2cb444582390116 0x4dc0858039097a) (w 0x95424580e90182 0x270c0db80190d12 0x944298803300f2 0x270c1a58bfe8117))) (q (q (w 0x6de29889cd0066 0x8ac14989a904b1 0x23744c68b2d1556 0x6dc3678319063a) (w 0x94404582f70592 0x273400c803300f2 0x18b2019cb3b0a62 0x582045c2cd0582)) (q (w 0x2f7a0dbc2450efe 0x582122ca7b169e 0x3b448a42518f9a 0x1a643ed825084ab) (w 0x7d40f7819b0342 0x2612128c2490496 0x1bd40c1425d87c2 0x6040bf87908583))))) (q (q (q (q (w 0x2642048090859b 0x2cec43f87e686c3 0xce619c87c7108a 0xce44ba84db1675) (w 0x25d219cc0790f8e 0xcc59d80790706 0x10442e6892c8723 0xf2601989af0a0a)) (q (w 0xa143bd85d10011 0xf242a585d714d6 0xa407680050af6 0x141420882350056) (w 0x23f40988339135e 0xcc03882630106 0x1b404d83910126 0x2cec01a80790fce))) (q (q (w 0xa42fe8ab48053 0xcc4d785050822 0x24c04d84dd0722 0xd403c87e700da) (w 0x25dc4e240299676 0x1e40198b1b0bae 0x2414288e90696 0x210c0a980c50462)) (q (w 0x1b3c036809b0052 0xe4419c84dd0fce 0xa659d803500f2 0xe2c00483a110c1) (w 0x24a19cc06d00d6 0x31c19c83919202 0xa41278109021e 0x2cec03c80ed006a)))) (q (q (q (w 0xd41c840298066 0xce21c8cb3b0066 0x93c0878109018e 0xe4459d80ed006a) (w 0xc840ab433980f2 0x2406285d104aa 0x13740768215050a 0x1f9c03680350136)) (q (w 0x4f212ac33900f2 0x2afc00287cb11d2 0x1b404980830136 0x1c46b7413d80f2) (w 0x104411a85e68643 0xc8460f805107da 0x256c12a813d11ba 0x1401989af0616))) (q (q (w 0x98c0768029000e 0x24c04188fd0136 0x1e43f3806d006a 0x2cea002cb3b0672) (w 0x77c0654029806a 0x271209ec25f04c2 0x98c211889b1066 0x93c08781df0196)) (q (w 0x24041c1838b06c2 0x424063898b0bae 0x1e459d802901da 0x1a3a014c033000a) (w 0xa426b898b09ba 0xcc34580051676 0x116c0958508800b 0x2efc61340298066)))))) (q (q (q (q (q (w 0x1e400280330052 0x165c1cf857a8053 0x98c1298d6f183e 0x24c04d88fd00e2) (w 0x309c031898b030a 0x2cec01d8079000a 0xe3444340cb85ae 0x1c4131841f0bf2)) (q (w 0x15ea076c0930136 0x35bc1258c1f0332 0x12e412082028213 0x1d0c3ae87a102be) (w 0x182101c03304da 0x4240388b3f19f2 0x42603c80630406 0xc94199834b12ad))) (q (q (w 0x42447e84e703da 0x10b407683c30772 0x2aac14980cb0bae 0x1e40028c2700c6) (w 0x253a065cb3b0076 0x202c0068319042a 0x3bc2e88a3f021e 0x149c01980cb11ba)) (q (w 0x25d401d85290fce 0x4bc01483eb1676 0x32e03c8005184e 0x3044ba87e71795) (w 0x14a406580ed81d2 0xa603c8b3b0052 0x121c0a980c511d1 0x226c2eb40cb80c6)))) (q (q (q (w 0x108c4c582630213 0xe2c01d80930122 0x1641f08dbd138a 0x1e459d806307ca) (w 0x3b629480ec8407 0x3b40a882c30219 0x309c060845b017e 0x1e459d80050406)) (q (w 0x1403c8029034a 0x107c315824a8053 0x22341b48c5a817f 0x1024559846681db) (w 0x309a0a8c385080a 0x1fe42f080c7090e 0x1401981510716 0x69659d80ef00f2))) (q (q (w 0x23f41c382450d9d 0x16c1c2883d086e 0x2ec61384670746 0x2e1c4e28051034a) (w 0x270c555842306a2 0x141d4838d0052 0x127c59d80ef0772 0x270c2118b86834b)) (q (w 0x142101c38d0052 0x1b3c10189c518fa 0x3bc0d284b509ba 0x270c5558b3b0066) (w 0xee400283a90052 0x271410c8050834b 0x137425386cf170e 0xea41c68b3b0846))))) (q (q (q (q (w 0x21ca101c3b9000a 0x12d402884390526 0xd4410c42418066 0x90407484ad13aa) (w 0xa44e18aab1676 0x177c325424191ba 0x916203838b086e 0x262c0a080c7090d)) (q (w 0x15c07e8090849f 0x101441984870196 0x1f54324824f086e 0x275403c80631676) (w 0x91407484ad184e 0xd4410182410d9e 0xa44e181a511ba 0xee400283a91556))) (q (q (w 0x119a122cb3b00f2 0xe140a8c1510176 0x12d40288387086e 0xcc12086cf048a) (w 0x141d480791676 0x23741a882030772 0x2aac01489c3034a 0x6945c389c4834b)) (q (w 0xe3401489c30846 0x80e01984ba834b 0x17bc4e281fb0e35 0x1442aa86410c7e) (w 0x197432f836f0856 0x1b3c25e83010432 0x8661a88b3b09ba 0xf6c0dd88db0e61)))) (q (q (q (w 0xf542e7888f11fa 0x14422e89c5184e 0x86446e89c3000a 0x270c2eb891f183e) (w 0x2cec26e86cf097a 0x262c03c820302a2 0x2cec3f383ef09ae 0xdbc131809082a3)) (q (w 0x53c180834b0746 0x3a407f88dd009e 0xa40a8810301de 0x1b3c0d28aab00f2) (w 0x1f9c20487e109ba 0x113c25841519676 0xcc4e742038066 0x11e451880ec8433))) (q (q (w 0xcc25c84b1019a 0x262c120c0c70406 0x18c59d821911ba 0x323c534424580f2) (w 0x2712047c8db011e 0x95c1ea81c70a42 0x101c089805b09ee 0xec07e8437029e)) (q (w 0x20404780910072 0x23e03c80631676 0x14ec2ea84730799 0x35ec68c826d0bf2) (w 0x1b843a5875317be 0x19441a8808f11fa 0x270c211848d129e 0x91459d821901f6))))))) (q (q (q (q (q (q (w 0x3345558005184e 0x1bf439284390972 0x69401981510962 0x309c03182410052) (w 0x23745558079000a 0x2cec0d281510432 0x23c07484b8811f 0x2cec01981a502a2)) (q (w 0x53c05d84b4811f 0x2f2c046838b080a 0x30407480330f62 0x21e45a78026811b) (w 0x5560aa89c482a3 0xe341d4815108ca 0x270c5558423000a 0x23c3a1802908ae))) (q (q (w 0x55c1a5814f09b6 0x3043f384090fc2 0x2ec25d80791676 0x1f9c3f08409029e) (w 0xcc07480c1011a 0x270a046c0791676 0x262c3d48029129a 0xb8a0a8c4bd011e)) (q (w 0x2e1c15d88e5039a 0x6dc6108c5b043e 0x3bc46e88790526 0xcc23384b5019a) (w 0x1d0c01484570f42 0x6943968154834b 0xea41c583fd080e 0x2cec211838d0772)))) (q (q (q (w 0x1d0c01489c31556 0x2346138041011e 0x270a046c151000a 0x1d0c01484571722) (w 0x5442588439011e 0x13a046c08d0066 0x1e4019800b023e 0x114425941518052)) (q (w 0x21e41a58151184e 0x1401983a90432 0xe043a1802908ae 0x2cec06384d7070a) (w 0x24841b9415180f2 0x1b3c0668447099e 0x1fe447a84f50a76 0x270c01985130e56))) (q (q (w 0x12d4077887882ab 0x2cec01988f50872 0xd2c28c87431556 0xa422b89c3009e) (w 0x2aac0aa80790e86 0xa422b87a10eba 0xcc0a888490e86 0x31c26b8469070a)) (q (w 0x259a0a8c0791676 0x113c424804f00ce 0x31c21b8151002e 0x2341c0838509ae) (w 0x2cec03c89c3011e 0x19e21180290066 0xdfc1c283a90e49 0x152c002803312d2))))) (q (q (q (q (w 0x270c36788290b9a 0xcac68c408d8052 0x271429f80ad0c36 0x300a047c6cf0c6a) (w 0x175c30382810506 0x12f432c87e90afe 0x18d42a58067011a 0x1b3c414808f0b9a)) (q (w 0x2aac01489c3183e 0x23e07483f4811b 0x10442ee891f0bad 0xdba056c6cf07c6) (w 0x1cc423803d04c6 0x13dc3a1834b0226 0x27141ea806f0daa 0xcc25e87e7015a))) (q (q (w 0x18c3678c1f000a 0x24c1d180ca80df 0xea41df80ad8136 0x10e403781518972) (w 0x5c0338033161e 0x18c01489c31556 0x1459d808f184e 0x23f2037c08d00f2)) (q (w 0x98c46d80711ade 0x31407e809b0126 0x10e45c8415580c6 0x40c49341a59386) (w 0xe8c049803b034a 0x23740aa814f0226 0x309c031806f01de 0x19c0028033183e)))) (q (q (q (w 0x23c014801700f2 0x2372037cb3b011a 0x33407782f718b6 0x70c41888210cee) (w 0x9cc1bf803b0e4a 0x140198017023e 0x23659d84dd00f2 0xbdc23d85bf102d)) (q (w 0x33407788dd18b6 0x137400280331042 0x2c3c5e58460834b 0x69407480c11092) (w 0x137403c80050066 0x2ec6da41a59676 0x30442484b50716 0x2aaa0dbc03301d2))) (q (q (w 0x696014806f034a 0x121c47483a3012d 0x2372120c063009e 0x5440aac0ef02aa) (w 0x23c61380630482 0xcc04681a51186 0x2aac03c8029000a 0x19c59d84dd183e)) (q (w 0x18c056408d80de 0x53c0aa84b8811f 0x307c01983a30752 0x23c01d806309ba) (w 0xa403c8005184e 0x2b6033806f1676 0x3f41308abf0481 0xea410c84b9038e)))))) (q (q (q (q (q (w 0x2b404b80cb00b6 0xcc04780390076 0x1a3459d84dd0052 0x146138063011a) (w 0x236033806f00f2 0xcc0468aef023d 0x1bc59d84dd0052 0x12e45e583a8811b)) (q (w 0x137404680e90182 0xcc0378b3b00f2 0x26444ec406f800a 0x534164800f0456) (w 0x42c01c84390176 0x3a401987b1096a 0x23601489c30182 0xa0425e896f0c0d))) (q (q (w 0x18d4289892f0bae 0x9444b540ad8d9e 0x1d0c3ae8b3f0cb2 0x154c113835306a2) (w 0x231c4da8a7b04c6 0x2b447e8085012e 0x12f426e86cf0c6a 0x102c1ff8017011a)) (q (w 0x141c58aab00da 0x2c07d80670052 0x23628980331092 0x112a08fc4db1795) (w 0x13d427b85b508da 0xfb41ea84110b9a 0x2c2af8465138a 0x5464e18113013a)))) (q (q (q (w 0x20b420883cf064d 0x1b3c25d838d02a2 0x137408980bb1386 0x23403681b7029e) (w 0xa4246811f0716 0x1bc42480e900ce 0x23603c80c10066 0xc6430883bd0ee5)) (q (w 0x237405dc0ef0432 0xb540a0888d023f 0x1cbc289808d1556 0x1bc0198029002e) (w 0x2aac1a889c3023a 0xec43ef41518052 0x18ec2e384d3079e 0x252c0f685cd0baa))) (q (q (w 0xa4c49c8bdb1a32 0x271408f835114f6 0x1b3c0a085d71822 0xd440a8874b14f6) (w 0x2344e18aab01f6 0xa400b872f0a26 0x47e0378033091a 0x17ca05dc0330175)) (q (w 0x229426985cd076e 0x7b421f84f507a2 0x237461084f31296 0x175c0f486510176) (w 0x270c55580fb0d1e 0x1e8424680170a26 0x2343a1802908ae 0x31dc0b040bb823e))))) (q (q (q (q (w 0x1eac279807b0872 0x1d743a180330d9e 0x15b42e441518f42 0x17cc25883cf0b9a) (w 0x7b421c89c509ea 0x237461084f31216 0x2ec3cc857f05ca 0x5440a085d703d2)) (q (w 0x1cbc08f874308ae 0x2aac0198513002e 0x2ee03780291386 0x119c04780fd0969) (w 0xb24120411f818e 0x119c063810b009e 0xa401980ef096a 0x234613807900ce))) (q (q (w 0x22320a0c0bb000a 0x13c0a8c1130696 0xa4019811f029e 0x309c0318aab00ce) (w 0x2ec03c8005011a 0x23a08fc14111ba 0x2354101408f81fa 0x50644783f881fb)) (q (w 0xe2c20885cd0bca 0xb44164810b01fa 0x8c44e2800d07aa 0x25c40180390076) (w 0x13c1d1805b0126 0x2aac033814f00a6 0x18c03780291386 0x1e4002808d184e)))) (q (q (q (w 0x23a027c11f0176 0x234613802900ce 0x1e402780bb000a 0x26c0ef810e80b7) (w 0xdd404b408f8072 0x23c00688e90472 0x16c25c839f0716 0x18c037803300ce)) (q (w 0x2ec002808d184e 0x1e402780c7018a 0xe2c11a80b080b7 0x25c01c803b001a) (w 0x16c01883a30126 0x2ec02780c5018e 0x1403c8c2700c6 0x13e04680670052))) (q (q (w 0xc40ab83a311bd 0x10a4375405b80f2 0x10fc3a18b4f085a 0x13cc1ea855306a2) (w 0x23f419389b514f6 0x534056838d0226 0xcc08181050976 0x135c1c5840b0a26)) (q (w 0x1b3c03c84db0c6a 0x6c05f408f89ba 0x1d7422b87bf0f56 0x154c1a8838d0e86) (w 0x3fc4da8a7b0976 0x2041d188fd029a 0x1bf4047809300e2 0xcc02d8513002e)))))))) (q (q (q (q (q (q (w 0x270c55584d700ce 0x18c26e86cf0052 0x1e4002808d184e 0x32c423401b809e) (w 0x1ff202dc0791532 0x200c42389c504c6 0xe8c47e805b002e 0x1c402c80570102)) (q (w 0xa4555806f00ce 0x1b3c26b84db0716 0x140468c2709ba 0x6c1a5804f00f2) (w 0x17340a085e6811f 0x14c4e2841107aa 0x18c4e1801700a2 0x14c20840ad80f2))) (q (q (w 0x16a029c07900c6 0x2b44168053028e 0x25c08181050462 0x6c1a5808f0126) (w 0x309c1c586cf00c6 0x137403c8aab1386 0x23402784d709b6 0x1bc0338029000a)) (q (w 0x1646e7401b9676 0x25d4613803b0782 0x147433d88c10776 0x14019813108b2) (w 0xa600d80791676 0x18c027c01702a5 0x191a029c01b025a 0x309c31881290182)))) (q (q (q (w 0x1e459d801b000a 0x4b4109834880b7 0x19e00d807900b6 0x1ac41b680d502e1) (w 0x1b3416e82e30cc6 0x5d40ff83990d96 0x35bc43b80bf043a 0x23f40388c1f0346)) (q (w 0x3ec27380611006 0x18c020813f1676 0x12c2020c5ad00f2 0xe2c04983b9127a) (w 0xf3c1f180590fce 0xe403382890082 0x14c1af835d001a 0x270c59d83290066))) (q (q (w 0x237410980630052 0x1e402d812d0db2 0x5c5c740418036 0xa459d8041018e) (w 0x10603c805b0036 0x35bc173839f183d 0x98c0f187e70716 0x50c46e809b0822)) (q (w 0x31c03884e711fa 0xd740068039171e 0x18400b803106be 0x16c031812d0052) (w 0x14e59d801b00f2 0x179c02984231711 0x1c402089c51386 0x18400b803106be))))) (q (q (q (q (w 0x16c031812d0052 0x26a029c0790036 0xe4029898b050a 0xd7c1ae80c7001a) (w 0x2cec00b8031171e 0x18c00d812d0052 0x532029c07900b6 0x2252030c0c506ba)) (q (w 0xc403f834b17be 0xa142eb80170492 0x3401c832504c6 0x7b4103820d11fa) (w 0x18402089c50052 0x1e402d812d00c6 0x24a00bc01b1676 0x13a033c03907ce))) (q (q (w 0x164033800d06be 0x104030801700a6 0xa402d812d00c6 0x5e03c8b3b0036) (w 0x714613812d1b41 0x6c002806b06be 0x6a014c0791676 0xa142194041868a)) (q (w 0x2a7c41689c2809f 0x175c4bb89c504ba 0x13743f386cf009e 0x4b400b803309b6) (w 0x2cec014800d0072 0x13e03c801b0696 0x4b400588a7002d 0x28fa00bc01b00f2)))) (q (q (q (w 0xa4006801701de 0x184020804f1676 0x6c59d8079025a 0xa142118108802f) (w 0xc944e2809304c6 0xe400b821300ae 0x6c0968061001a 0x3601480791676)) (q (w 0xe409b81df105d 0x304030814f001e 0x34613812901d2 0x1e459d801b000a) (w 0xa84061400d8052 0x2f2c01c838b001e 0x70c09480e90182 0x18c0368c270fce))) (q (q (w 0x2cec03c8029001a 0x1a1a002c01b000a 0x17d40c185370446 0x259437486970be6) (w 0x1c5c3de400d8c7e 0xbec32c800d0862 0x36262865f0606 0x1b7c1aa85d906f9)) (q (w 0x2b3a00bc30f0eea 0x125a00bc0170576 0x16ea00dc43d097e 0xb8a014c0490096) (w 0xa4c171404181be 0x14e0e88778809f 0x366202bc0330a65 0x23f202cc68910ca)))))) (q (q (q (q (q (w 0x80447e405b84f6 0x1be144861680cf 0x2360d1887b05c6 0x23f2047caa70f89) (w 0xd7c42a40ad8f92 0x185424b40b187ba 0x30e47c88fc8177 0xe2a065c27d14bd)) (q (w 0x114c45b40d58b36 0xcc2ce883e81d3 0x196c06a80ae81df 0xf7c27f819d116e) (w 0x2be07785470272 0x1d1c3a78a4d0e91 0x1c9c23f8d0c81ab 0x3be03581931aba))) (q (q (w 0x14f40378d010af9 0x3f633486c480df 0xa7c58b80e7175d 0x224207fcb3b0632) (w 0x582081c4230f1a 0x1b0434a80750232 0x316c17183030352 0x27240bd41098526)) (q (w 0x2d1a08fc1b1037a 0x15ec13189d30afe 0x4c43ca811f126a 0xe5c22281091556) (w 0x37c47f8b4b071a 0x5a43ae87650efa 0x2cec00c823f098a 0x14cc65480790abe)))) (q (q (q (w 0x33a42a241378066 0x4dc36741418276 0x2dcc0a08b52826f 0x6ec11d85790b62) (w 0x19720a0cb3b0066 0x5040a3c03d10da 0x1b3c09b8089098a 0x32a403c8b3b0032)) (q (w 0x1d9209bc0330a66 0x14d400b414182d2 0x2cec07d84bf0986 0x1d7432880331952) (w 0xaf4377414f8f42 0x1bc0d4861b0d86 0x23fc5a5838d072e 0x316c17181cd029e))) (q (q (w 0x8fc59d80fb0526 0x32a406f86510abe 0x25ea037c1690066 0x3141ae80611926) (w 0x47c49a80c900b2 0x1bc55581310f2a 0x14cc59d801902d2 0x50446e81370066)) (q (w 0x3534206405980f2 0x9844408ce680c3 0xbdc0f681990ce6 0x1a2462d81e705c6) (w 0x1502037c2930066 0x106c381882b07a6 0x124406c86b70c3e 0x157c25e806f091e))))) (w 0x47e14980331952 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(2,215),(4,98967590600839),(6,36574175475932533560369186),(7,98967590600851),(8,1053922586415644778),(11,163352153338187453136410934093309165191192),(12,14966702233),(13,63227757764630),(14,12550627462),(15,1058466318552809536),(16,1017936123883069554),(17,1058472920454586482),(19,127005874454574),(20,58830448975883),(24,120958896783500),(25,1827031),(27,824251650810216583),(30,136351656124446),(31,8671005642625155195053),(32,391843407506751519),(33,20106906160966786723153420287257755654),(38,1121499123901980838),(39,517946396431925270),(40,1058472920454709362),(41,31339235852329),(43,1827034),(44,127008559226911),(45,132503030833198),(46,8855495628299160346738),(47,1751926095852224527),(48,842269349196832922),(51,102815948431406),(52,11745435783),(55,41376907157610496052416094640294780950),(57,1035949972367917177),(60,156),(67,1040432126954569774),(68,12550791198),(69,115461137539186),(70,3800421137985172791318),(71,74961444137018329305636886),(74,1085466478256726191),(79,9187437916593593720982),(83,74962034730069013874352183),(85,136904902959218),(86,1058448727105191982),(87,616565172479421921543098589298),(88,68613440133636077340803186),(89,67103463504774004277600354),(90,132506923163817),(91,102258339872798),(93,36574249190844086058672150),(95,5165700868674058240014),(97,8855495628299160141870),(100,12081045679),(101,136901480013993),(103,846779546564911218),(104,117659959230487),(105,8486344547104082747565),(106,8486484176280622923806),(107,50033617788947),(109,8670987648018525937810),(114,3947895998188907528239),(116,1121520566727778418),(118,4243043903368260173846),(119,9187564043222757122162),(120,8892371076209278574706),(121,98967590600871),(122,8892375601248845799566),(123,67103463626397585247453299),(126,1328580582980009990),(127,75264155671195845647523870),(129,1121523312552976414),(132,164715775311125497603479633633888740458502),(134,8117405160929477476500),(143,2776757235179877617203041547608398320355434530),(144,131956025802833),(145,143611321533501596293037899782),(147,222846737750257574251306500102),(155,136354945818739),(156,1058470170803470504),(157,824258249356419210),(158,833264898855452814),(161,842273747042017394),(162,71031291772857637833588850),(163,9150404782220290752542),(164,64986515114354248252702858),(168,851265549442179127),(175,247605841542282424690913067039),(177,71031328720404924974973062),(178,8634058128870299140122),(179,129204361732235),(181,5030616993865876554747850454548614),(183,72846451641947976275509362),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,132505379659922),(195,95117554827398),(196,99515601338502),(199,9187564038826791084185),(201,136905372631213),(202,614073270074917066411139006519),(203,194621209362531),(206,1058472920589369458),(212,10847144907794660253702),(213,10847144912192706764806),(224,819750800968704134),(238,1035927975759634514),(240,8855373999772133343372),(242,66526561099856),(244,16106790976),(253,7248633891),(254,102266997989527),(255,10994736881380184383498),(266,1085481871016697992),(267,70729097265501268822294642),(274,50033282244619),(276,64382236708012617877684285),(278,9445854491254625575026),(279,129204361674891),(281,936846040883118216),(283,1035876298645831702),(286,8117360122185431326859),(289,1058470169931014317),(301,680106772564500567),(302,67103463585864089290883211),(311,1080993118353318063),(312,71031291772857638706036870),(314,277328793864097632646026559522),(315,277328794306833002863205351458),(319,517963990900072474),(323,8855234388181939994758),(327,4243233067197262110767),(331,282280554095039643588122443794),(332,11289920815357093109778),(333,6494033123003228864647),(334,1058472919313989746),(337,102816485367922),(338,517963990765395983),(340,102816619585650),(341,100617327632498),(342,1117016964952383602),(343,75264118777687355249541209),(344,819754100241612915),(345,837768498751094899),(351,70730646769448624687939643),(352,30226576909051202770370594),(354,1085468127255666841),(357,972877035583225992),(358,9150395788766475239538),(359,247615514129584102970457473038),(361,6494042138998845153415),(364,96768432914478),(365,284758551601733291993645637683),(383,114908562514007),(386,98968060395688),(390,2332724718724998253256490438705158),(393,31133529613766840287412230),(399,75264524655623512742297714),(401,4464630041924447559767),(402,96768499998856),(408,2176945510119796596750),(427,8892398125847945208020),(428,842269349062525062),(433,34758831188952601950822447),(434,517972787932479526),(440,517972787127312415),(441,247615514018863101733507317766),(443,29922832695026112912244742),(452,7896107292887120011378),(453,14228750536),(457,70730646769448074193928239),(462,4243165518152600313887),(466,8670811987840976789619),(469,1040432681274490926),(471,62129655324743),(482,8523287577596651708530),(483,508966136890007599),(485,1121523313090437255),(491,2028466291749552971541135518588946),(504,58830449418317),(508,16174686254),(509,1058448728514551943),(512,15435751459),(513,6899906538517992513686),(519,391845606865551379),(524,8523220017003292156018),(528,247614305093047990154204168202),(533,544997683224977473),(541,2028466291749516060052333485178886),(548,9187523506430144848025),(550,123314639863712781514752018),(553,120410819158130),(554,4766915968432169989640401739473011),(555,981886977643372571),(559,120410684416114),(562,1058472916428152946),(565,19940732411275647949252554162543403042),(570,75264635128894884081279129),(571,67103500542411981167607923),(574,959382729375531144),(580,606662256222175263997708968090),(592,9150643533480057020530),(594,6863017558367844589683),(596,9445818462457271263412),(597,69521462695449952620183705),(613,1747451637243011144),(616,3948067150367910387726),(618,1058470169796796589),(623,842273745968218226),(625,1117020815256895700),(629,1121496924475826326),(630,6107627597),(636,9003029023752843591794),(651,130298302439483),(653,115461405974642),(655,4868340395850673491004256299122748),(672,194620672491619),(673,194621209395299),(674,15705333875),(675,129208120270962),(676,15705358563),(677,15436898419),(678,1040432681274703918),(683,8338910223695779127410),(684,264949393729525270725957795871),(685,279806791333785190817274806303),(686,15053047625036465766440),(688,136905640812658),(689,34156139364758386114945066),(691,1121531011081502901),(695,119861129666661),(696,1017933926738837618),(698,9150666050919712956463),(700,6863013050369298194547),(707,923341288241315988),(711,13282160193960348811304),(712,297137347494716228791800496162),(713,19442048741961762173820298255419981834),(720,1121528812863619241),(723,1080992019110232232),(725,1117024664621220008),(727,544992185599582239),(728,8523359628592948756595),(729,999899734335611001),(744,6752323568832181616776),(747,1966192),(749,277331515939561726010775109666),(753,74962034734607802572284018),(756,8670811983992618975386),(757,131957301805228),(760,127006882013353),(767,77682154668162577408516166),(769,96767157788718),(770,9482711948405666865287),(772,1153054011597422768),(775,8671010163816297185394),(777,19940712114008344683219228701697114146),(784,127008760848519),(786,9150666051479267565703),(787,8523413684433464967307),(788,134155586912370),(790,134154512908402),(791,66528171802674),(792,842271545871089778),(795,544998782736703544),(796,1121496922798055538),(801,112713566109832),(802,136905641074802),(806,824258247879999602),(807,136355885252788),(809,66528037658716),(810,1153054011261788335),(811,9150666051479267647654),(813,124258908258418),(816,264949393471234821048244518918),(818,20106865615957339651758356902892077090),(819,1080993118353334442),(820,1823976541990764550),(821,1040455773166362759),(822,2028389531003566467373077434023942),(823,8560329705972183736494),(826,1121530463204606041),(828,126455515504777),(831,8043744285425212391538),(832,1058456975187476648),(834,1841990940500246534),(840,1751918947952836614),(841,1017928977057505394),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,1747451636638908488),(847,1837523629186318408),(848,15089887040847405711394),(849,1769969634775760968),(850,8080516178031825715357),(852,4243192539750297198647),(853,19109721492803252088451594549830238214),(855,3318043),(856,3318049),(857,8633913992795529773222),(858,8338928240844812271730),(860,36272091640008665385730100),(861,1117016966630621298),(862,69823841746828046554751146),(863,10884029392041627942946),(867,3350823),(868,11031603344631304355874),(871,2031736),(872,986391134678147211),(873,247607352588871974385875222562),(875,544971292731129894),(878,8892317028064202793099),(880,409860004838105110),(881,80273610948638),(882,262473514794783263629966377030),(883,3318099),(885,287235942948317587565823270984),(886,15089702383366206349318),(888,116004315774998),(889,851283145185796126),(890,222657816272968),(891,9150395803062139527283),(892,842266599142613106),(893,67103463626397587461988467),(895,124806650757288),(899,36271648796553706417479720),(901,297137952068374072137322389544),(902,1022419930287661190),(903,842273746773524594),(904,282281462117732077247570509858),(905,75264524642104469267742834),(906,9482747978299311702166),(908,3357699279667662995487),(910,1058472919582482546),(911,71031291813405979613388946),(912,9187383873397796814996),(913,9150643533480191475826),(916,1058473471284658290),(918,1062978720179503218),(920,96768768655499),(921,8191345281055344517259),(923,67103500542410331765948531),(925,6973707030560253460595),(930,63473070155292609173970966),(934,9445854480806043885682),(938,8191340768108660023410),(940,2028471242300489109506482273075206),(941,224307083714632),(943,80273610948672),(945,633900564269754368099884785778),(947,14942074387581001416719),(949,8191345281052122964082),(951,481941791085092944),(952,131957099700254),(954,2434136759790973803798492227059736),(955,77380440032892491400659058),(961,8855495628300301713522),(963,1121520564580032626),(964,1058448728716075162),(967,1085494516071604377),(968,1117016964482875506),(969,517970588104056854),(970,6899902034917157068915),(971,8855419042361449373723),(983,1121528814138876077),(985,8671010165468786425970),(986,1117016964818419826),(987,9150602976892477169778),(988,1085494517078286505),(989,5030631864561997070001467347763314),(990,66526628208720),(991,25840603840534),(997,842273745229897842),(999,842273747646120104),(1000,842274297670320242),(1001,8338874179505261527154),(1003,1085496717980688557),(1004,66527366406166),(1007,7583907910),(1008,14832836817),(1009,8338770595064497520754),(1010,1049459124130234482),(1013,1017933924859535474),(1014,134150553231474),(1015,828762947018973298),(1016,1121520564311597170),(1017,463901001410535466),(1018,828762948495417479),(1019,109407313256530),(1021,633900564601858795876440662131),(1022,481917598943272974),(1023,6862670706971515273230),(1024,1044962120431952007),(1025,1058472919582457970),(1026,35738087784496),(1027,129208119345182),(1028,66527701721141),(1030,544997684231725112),(1031,9187537021625127215218),(1032,71032730830600308893786227),(1033,8523233532751855820915),(1034,6863017558368448749683),(1036,936845489785069614),(1037,2176963522319282823190),(1038,707150362641645626),(1039,1017933924591100018),(1042,11745468555),(1043,1040432131183337622),(1050,1058448728581857446),(1052,1837530777085706321),(1053,6936818041062914310258),(1056,8634076146574324047986),(1057,8080597228530393317516),(1061,6936818045460960821362),(1062,77380403125894095123644584),(1063,9187518983037898793074),(1064,842274297670213779),(1066,6936818041063652671602),(1067,842273747041992818),(1068,481918149437284378),(1069,828762948696744074),(1070,136351858475181),(1071,8120926281),(1073,130307833036972),(1074,102816753819802),(1075,579423041849184339849221587059),(1076,94012271190042),(1077,8633913992795529773191),(1078,136347294523422),(1079,481917598876090382),(1080,68308773433764872922529879),(1083,463901001343385614),(1085,463924643527843887),(1086,129207784136843),(1089,74962256293690119667155051),(1090,100063678767134),(1092,8191345281055680061587),(1094,517946946456313882),(1096,16106790942),(1097,95659592204310),(1098,62129588371516),(1099,100617059377294),(1100,1058473471284396146),(1101,62129588273200),(1103,846779546565034098),(1104,481917599077490714),(1105,8634058074442594238490),(1107,6899902032168378056819),(1108,1053968764360220736),(1109,508942496047759407),(1110,1080993112984207494),(1111,8043744249685446492182),(1112,75264524655623515695136942),(1113,11745247375),(1114,896319142465953906),(1116,119311374540934),(1117,1103484175300837491),(1118,9187564034976151478425),(1119,950359589014364275),(1121,9445854480805909438578),(1122,100617461899411),(1123,66528171720760),(1124,6107578442),(1125,517964540790104090),(1126,47833453879321),(1127,66528171712568),(1129,102816082665611),(1131,7583907854),(1132,62129588420682),(1133,98967926202507),(1134,1490998),(1136,633898146528867646032141738150),(1137,66528171851864),(1138,262473513392659557448776220682),(1139,58830449500202),(1140,103916332548273),(1141,9150621010532305518656),(1142,132502896558215),(1143,6107512858),(1144,58830449238027),(1145,9445854494551617118383),(1146,414381199000559647),(1147,7584186472),(1150,1425454),(1151,396364600662482975),(1153,6862706757209615163430),(1154,62128581705805),(1155,8194969976183617383572034726232103),(1156,1085494518957400233),(1158,1035925232752582790),(1159,56630755123222),(1161,100616656593031),(1164,69823362081938135823204467),(1165,124258907758706),(1166,16712081630),(1167,66528037625944),(1168,17044175241223),(1169,1058470170803527819),(1170,1085496717779509424),(1172,1040455772025577647),(1173,11879686190),(1176,32989308665867),(1177,1053962165746810910),(1179,9445818461907850756265),(1180,35738087735338),(1181,56630755123282),(1183,4243161012352003268634),(1184,10994750418568285085706),(1185,1004420377198420115),(1186,1117010360835227670),(1187,1121523315976364201),(1188,559614792110191595643278082162),(1189,7584055384),(1191,16644964574),(1192,134155586125875),(1193,1044962122311319752),(1196,463901001410535455),(1198,1000289707586574404256400736290),(1199,69823804974938738677637293),(1200,62129319895114),(1201,391843957598208031),(1206,810744151738220686),(1208,13624025158),(1209,71032583247640519962632307),(1210,121510733349021),(1211,544998784414605372),(1212,1121528814071316649),(1213,136903761952921),(1214,15089887047995372142626),(1215,9150643533478043730034),(1216,98967590625448),(1217,299611716010256178269749788698),(1218,8191340768109532520602),(1219,132503232209073),(1220,1121498023584948377),(1221,16174973137),(1223,70729023460508926341406892),(1225,1040455770481967273),(1226,1080993118353596618),(1227,72844680538322124993282214),(1228,47834259185689),(1229,792729753094414482),(1230,66499000567946743542603890),(1231,2028466291749552949036331521163270),(1233,1040455771018895529),(1234,277330306866150144393750085666),(1235,63779258589244),(1237,62129588469840),(1240,59927343505434),(1241,108807788399861599707005000),(1243,1085494515534733454),(1244,1058470171474722986),(1245,63779258589276),(1246,71032730817071915745009831),(1247,15704342559),(1248,247603725516224686323537100806),(1249,1785946),(1250,1917034),(1253,48384350699527),(1256,6826119560573819879577),(1258,71032915243979706371031154),(1259,102158438020457321854566470),(1261,1085496717980950733),(1262,990909027822461101),(1265,2271889873847502041422045460684834),(1267,127008761258150),(1268,136355885252797),(1269,1035927974148694058),(1274,63475173277808086433841299),(1278,16108069005),(1281,56630687907854),(1283,8191345281051921088526),(1287,1819518574713471015),(1290,102816485187731),(1291,8560329705972183711912),(1296,71032730754029767500349595),(1297,5839167568),(1307,842273747780214938),(1311,972878136168620182),(1312,1121515065813704854),(1314,7584178280),(1315,1153054007570014289),(1318,517970588104065111),(1320,1085496715363328157),(1321,103916131229846),(1325,1067475172176052429),(1328,98410049232934),(1329,792728652710264968),(1330,1044962122311319761),(1333,8670987639222433071242),(1334,1053939631262097546),(1336,126449676247070),(1341,66528171753532),(1343,3210107308278544547854),(1345,544992735355478071),(1350,74962256293718160435437736),(1352,136354006221005),(1356,121504155983932),(1360,9187397382547679944840),(1361,9445854489054595588249),(1363,517963990832963606),(1365,1523770),(1369,8117274542246364078220),(1373,127005405601927),(1374,116009685147786),(1375,131953543487662),(1376,63778855542829),(1378,59379802398749),(1384,117269494144196338226946082),(1386,122105197422654854925770786),(1387,102816485294234),(1389,8670956099179688181899),(1390,132502896590990),(1391,1058449279075868826),(1394,999920078253801619),(1403,1040428282691272873),(1406,59380809293866),(1410,129204428857483),(1411,98416425255046),(1421,71032583247640519358505117),(1424,517946396499173414),(1426,8855495625550381531290),(1430,810744701695393960),(1431,62129319895054),(1435,91812442529834),(1436,32439284441130),(1437,152),(1439,4295352335),(1440,129207784546474),(1442,4243233078744281964594),(1444,56630687957006),(1445,396364601467789343),(1446,14831984728),(1447,43985163116575),(1449,98967590600734),(1453,98967590600768),(1455,517972787127312410),(1457,824256600088977543),(1462,102816283992218),(1464,8191340768108727459987),(1465,1040455773099180166),(1467,126458199072832),(1469,102816753819818),(1471,127008760971335),(1478,8634076146023963771018),(1481,247615514129579596624601300998),(1484,102816149790859),(1486,8670987648018593210506),(1487,1058470170803527855),(1491,1040455770549117063),(1492,96768768680071),(1495,96217066496030),(1496,96218677321863),(1499,828762948562706598),(1500,1085496717980590253),(1501,62125561430054),(1502,8744810635517526138919),(1504,8670969634721742692491),(1505,129758144512139),(1506,1053937981793214605),(1508,132503232192542),(1511,1121528814205796528),(1515,1085481871016697998),(1516,8191345281055680061597),(1517,59379802447931),(1518,486447590205251631),(1519,14630494238),(1524,1121523315976298665),(1531,62129588420650),(1533,9150666051479267508390),(1536,9482684926257677164683),(1537,8707921672960638042284),(1539,1053967119656853683),(1540,1080993118353195178),(1545,1058470171944280203),(1551,1884262),(1552,517946396431958042),(1554,508942495175229478),(1555,9799024774),(1556,1085494515534741673),(1557,62870784240555355209318430),(1559,1058448728514674823),(1567,842273747780182166),(1573,132502896558222),(1575,1040432681274720431),(1577,8080516174183870578843),(1578,127001244287006),(1581,517946396499173398),(1584,508965587134193711),(1587,824254950418882710),(1593,481935743770910751),(1599,391843957598109727),(1604,1085468127255675049),(1608,132502560792622),(1618,130306087952526),(1620,1753174),(1628,7584178224),(1632,6863017558368784269427),(1635,88859811120687052400967720),(1636,1085494518957334697),(1640,123617129618052973334986786),(1641,9150666051479267631279),(1642,94012204048437),(1646,16949685320931284596141119062757670946),(1647,1053892896446726170),(1648,116006262300770),(1651,1040455773099180175),(1653,1040432681274704047),(1661,1085496717511073962),(1672,544965794837422121),(1673,62129588469808),(1676,7785373756),(1677,481918149437308975),(1686,517976086736068650),(1696,7969817698090674757768),(1699,98409981984790),(1703,950307905725718559),(1707,842268248410013742),(1715,102816082665614),(1719,463901001410535438),(1721,1040455772226789511),(1723,4243233078744013266991),(1725,62129655259183),(1733,3154403342),(1736,8121000024),(1739,77380439906763656703639600),(1758,8080633257327412322444),(1760,8080502667232071082118),(1763,7969822201690302128278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561603 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223449883ef0eb1 0xda44bd8397071e 0x316c0378499092e 0xa4c0198ca91676) (w 0x50618d8dc680df 0x240c17b836d1b2d 0x24640c981990bae 0x5040648b5313ba)) (q (w 0x32a459d86891546 0x53e08187430066 0x1b40ab81511085 0x3245d7809082a3) (w 0x54406280c1020a 0x3340a7897b00da 0x47c29d851300de 0x3fc0818aab11ba))) (q (q (w 0x1d2c39c87430112 0x64299813700b2 0x16601980791676 0x1be45780bb011d) (w 0x2cec09d82c51659 0x37c027408f9826 0x140c6178270809f 0x13545cf89bd0806)) (q (w 0x23a05dcc131676 0x159a047c2811772 0x262422486730b3e 0x63c4bd84ab165a) (w 0x3fe59d80190d12 0x40e59d83151029 0xe545a48a470ad1 0x15fc07a41058d12)))) (q (q (q (w 0xe54082856900e2 0x9ec06940f584f6 0x19c41638cc081a7 0x4e2082c31905da) (w 0xe542eb810312e2 0x304c04780bb0276 0x2cec00c8c1f0a66 0xcc65480590a96)) (q (w 0x1a2414088e0811f 0xc8c08286ce8177 0x6434480bb0bae 0xe541b281991676) (w 0x16460f80331952 0xc545db40bb938a 0x28dc03080c916b6 0x2ec044813102d2))) (q (q (w 0x15941b2857f0332 0x14cc03c853f072a 0x16459d8019183e 0x23c4e280331952) (w 0x131447f814680c3 0xa044ed80ff0d9e 0x152c59d80191772 0xe54299806111ba)) (q (w 0x16460f80331952 0xdac0ad8742811f 0x2ee1498c210666 0x17dc05d8b9f1555) (w 0x170c2e585cd03da 0x258421683cf1692 0x2cec00c808f0bae 0x18446e8ca90a96))))) (q (q (q (q (w 0x23e02c8c1f0066 0xa0462582ff0c15 0xb6c30f40bb8d12 0x160c1e983d9061a) (w 0x15fc05d85d712c2 0x15940cc81a70aa2 0x64200839506ca 0x18446e8ca91676)) (q (w 0x16460f853f0066 0xdca02cc08f138a 0xdc43c0406188e6 0x3cc5b9408f8f0a) (w 0x245b940bb8012 0x2ee01980ba8013 0x2252064c5810019 0x40e3a18bdf06a2))) (q (q (w 0x82082c2810c11 0x8602c818d0162 0x5f43128281174d 0x304c27f845f1006) (w 0x6402c85470942 0x209a08fc0571676 0x2ea09bc16b0556 0xc6467540bb8dfe)) (q (w 0x1a430786b2828f 0xcc0c581b104fa 0x53e59d801900b2 0x21ac0a8c99d0311) (w 0x1b7432a828112ea 0x3140c880570d12 0x16459d801900f2 0x220c11e815082a7)))) (q (q (q (w 0x194c2e782630a26 0x1b3c4e285d71972 0x15c02c811f02a6 0x2cec06280190322) (w 0x140428d411f80f2 0x25d4036884302ae 0x47c46184e112f6 0x1e406280570d12)) (q (w 0x193a08fc0591676 0x171428184fb0912 0x8144af84f90486 0x16401985470272) (w 0x15c05d8b3b0032 0x25d40958ab282a3 0x1ac36e8655184e 0x64344827b05a6))) (q (q (w 0x54e03c80571676 0x162c0fd88090581 0x32e42e78d9103a6 0x175c2628653148a) (w 0x54c55586cf138a 0x2ec10d80331952 0x54603c811f02a2 0x2cec00c80af0155)) (q (w 0x15c0a8811f00b2 0x13fc32d40af829e 0x16437f83050d02 0x2c140be8258823f) (w 0x53e59d801904fa 0x4ec3fa8dc115b5 0x15c59d80190622 0x39c09589f482a3)))))) (q (q (q (q (q (w 0xb4c166845f0556 0x54408f827902ce 0x15c59d801900f2 0x39c0a7412b80b2) (w 0x4ac6338913035a 0x2372095cb3b0032 0x16f4314414f81be 0x10e431984ab109a)) (q (w 0x77432e8281016a 0x247c47f8753007a 0x237460f84c5072a 0x6402c86890d9e) (w 0x2bc0198ca91676 0x33ec2d340b58256 0x13844bd82110ce2 0x6343a6813b0ac2))) (q (q (w 0x15c00c80590d12 0x216a095cb3b0632 0x1640b381870556 0x47a09dcb3b0fea) (w 0x64095813b0196 0x2bc59d831900ae 0x249407f40cb816a 0x2cec00c8281007e)) (q (w 0x3fe157890e807f 0x16459d814f183e 0x2d405780331952 0x288c388411f8196) (w 0x1d3c157803f1122 0x16459d811f0e72 0x32c0198ca909d2 0xfe02b80af016a)))) (q (q (q (w 0x263c4268bbd01e9 0xcc65486890502 0x21c406685d70c9a 0x22cc26287d9112e) (w 0x207c6548b3b0032 0x307c36780590a92 0x2bc0198057007e 0x10e448d865c816b)) (q (w 0x16447f81dd007a 0x237460f8395098a 0xcc65480b50d9e 0x2ac057803f0a92) (w 0x215a01fc059007e 0x6040be86930a02 0x250c26f40ab80b2 0x1b445b180ab01ce))) (q (q (w 0x6402c80330552 0x2db2055c0571676 0x9e40418c530c62 0x16410088d31ace) (w 0x2be02b8b3b0032 0xd2c31989a70a3d 0x271422f862d126e 0x309c5b986311076)) (q (w 0x1a45cc883515ee 0x1a2405d81b104fa 0x4c401080af0066 0xfc02c805700f2) (w 0x2372010cb3b0032 0xcc0558ca90b5e 0x2cec00c803f0112 0x15e3678021183e))))) (q (q (q (q (w 0x32a446e80df01fd 0x16404480330156 0x307c59d8019007e 0x1c0a00cc0570042) (w 0x10ea010c5430d0a 0x7f43da40338236 0xe9a01fc54700a2 0x24a44f3803f0c0a)) (q (w 0x151c0dd80f10d16 0x10540f2403f8032 0x237406f816111de 0x1465486cf023a) (w 0x9641a8886880af 0xa0402b81bb004e 0x2e4a02bc11d047e 0x23bc3d084f310be))) (q (q (w 0x1465481690a32 0x1fc3708d8b01ba 0x1b3c08e805711fa 0x270c0028ca91556) (w 0x9642d889d080af 0xa040dd878f19d6 0x37c0288ca880b3 0x4dc0be4069819a)) (q (w 0x1cc455d8259007e 0xfe14081bb01e2 0x10b41528515059d 0x1b6a055c0051952) (w 0x151c66940af8cd2 0x15442a985f4816b 0x1d421084988177 0x14ec28a82cf02ba)))) (q (q (q (w 0x35c21684c509da 0x1e843ae80051952 0x1eb402b87a90f3e 0x36f44c5405782d2) (w 0x1b32065c06b17ae 0x644a740f58cd2 0x226443e87e481ff 0x8c2b882e9160e)) (q (w 0x300a011c54700a2 0x279c5fd87bb0316 0x29ac45683df037e 0x2d42a3881f0046) (w 0x114c23289d48047 0x14600c85470d6a 0x126c24b84c10841 0x46408a850b0872))) (q (q (w 0x2d600c87bf0226 0x2d40898427140d 0x11f208fc0190f7e 0x10f424b412b806a) (w 0x1ef42e886eb019a 0x252c3d0878f16b6 0x1ef209bc635098a 0x6c09dc6350dd6)) (q (w 0x85409b88dd01be 0xeb401d85d7086a 0x1e8428989751296 0x1465484c51676) (w 0xdec291813a826f 0xf3c53f413b86f2 0x14f4085861908ee 0x641c58953018e))))))) (q (q (q (q (q (q (w 0x2d6c21a8214818f 0x564063803b0ba2 0x15fc09d80b5019a 0x18d4463865905ee) (w 0x1d74043878f167e 0x32a42628b3b0f42 0x1eb403c813712e6 0x15c2d681690f16)) (q (w 0x31e00c85ed000a 0xe5c22280b50211 0x131447f861d0276 0x237431a829301be) (w 0x32a42af85ed018e 0x4dc3d0875d000a 0x5a43c587ad00f2 0x309a05ac0570b5a))) (q (q (w 0x1cdc57285070256 0x47c20e80cd079e 0x2cec3d0875d167e 0x31e00c80051952) (w 0x2d2c1cb84450211 0x21c46e80df11fe 0x2d43d481e9018e 0x16b42af81371782)) (q (w 0x1e43c5875d00ae 0x1eb40028ca9098a 0x1ca205ac01902d2 0x1cb43c183570fee) (w 0x14a4391843909fa 0x1465484c50a4e 0x298c5ad40c78f5a 0x1e3c6a0897f130e)))) (q (q (q (w 0x23746a789d48217 0x13140b7810b023f 0x7c3d680051952 0x1dac5e08c27006a) (w 0x2d40b48079018e 0x7e00c8b3b00ae 0x1dac00f8023023d 0x1e402b80c71782)) (q (w 0x1eb40028ca9098a 0x7e00c80b502d2 0x1bda011c0fd0355 0x9432c8a630ba2) (w 0x2dcc673857f01d6 0x98c0cc85770afa 0x242459f87fd10de 0x1eb43c58545010e))) (q (q (w 0x156408440258f4e 0x2d2c47f8445072e 0x14654829301be 0x6ac14786be816b) (w 0xf641c78397061a 0x2d3c135826707a6 0x7a43fe88d710de 0x21c0128b3f0f52)) (q (w 0x1e426280b511ba 0x1e9c0028ca91676 0x1d743d0878b0f5a 0x9600f855f02d2) (w 0x1a2a01fc03f11f9 0x30943b640878032 0xe5c01140b582e6 0x1efc24c8119022a))))) (q (q (q (q (w 0x88c15b80008047 0x8c0ac88591142 0x1314124824d0396 0x157c59f80051952) (w 0x1eb43d0875d004a 0x1e2c01381f705ae 0x600f81690f4e 0x29fc2dd81991035)) (q (w 0x104c20b857b0a7a 0x149c29d85970d76 0x10e406f851312ea 0x8e47f838d1696) (w 0x142c0c281131125 0x1e2c01188410ed6 0x10e406f80790f4e 0x32a4262877d1696))) (q (q (w 0x7c0128001000a 0x640b487ad00ae 0xf3c29e88d88047 0x144c3b585070fa6) (w 0x10e401187a91296 0x32a403c84c51696 0x1eb402b8025000a 0x43be801f0f4e)) (q (w 0x16da000c01902d2 0x142a011c1f30ba6 0x186c21c832d1532 0x6408986350c32) (w 0x9e08288fc804b 0x1a0a02bc08311f9 0x10a041c5550aa6 0xe5406b879301ba)))) (q (q (q (w 0x13242154043949a 0x1132063c0051952 0x126c03a80a90d0a 0x7aa03ac1611242) (w 0x6cc51f848309c6 0x2d6c01b8285062a 0x7a401a82150ba2 0x23745a488eb0846)) (q (w 0x243c47f80cd02ba 0x1eb42628b3b0f4a 0x640028b771952 0x5a40008079006f) (w 0x2a62d087128003 0x3762b0831b0ce1 0x263a07ec0191239 0x1432082c8db104a))) (q (q (w 0x114c3b14109932a 0x279c017838b0e2a 0x22b40df8899053a 0xf7c1f2819d01fa) (w 0x251c40f87f10272 0x4bc12e410b8a8e 0xc5c40a411f8032 0x5e45fb87688257)) (q (w 0x2a440ce413782ea 0x2d2c1f98758829f 0x23fc4a5838f072e 0xe342bd41518096) (w 0x19a4381890682a7 0xccc08a86ed03de 0xa4c4468d1b1262 0x42208ac1a102e6)))))) (q (q (q (q (q (w 0xcc417141098032 0xf7c1c589e70332 0x37c089815b0212 0x43a0aac0051952) (w 0xa2417b865b157a 0xec0cc82e305c2 0xf7c3d9838b13ce 0x1efa0acc54707ca)) (q (w 0x151c47e80df02aa 0x14446e80051952 0xe343138a6a82ab 0x48446b8b4f079e) (w 0x23f40ad811d0f2e 0xf5c25f81508243 0x37c0b0811711ae 0x860bc802082a3))) (q (q (w 0x1efa064c0c91951 0x14064415d81be 0x140ae8ca88193 0xa34330415d91ba) (w 0x23424d4167852a 0x173c2928ac4811b 0x5be2a0861e82d7 0x14420bcc0190a19)) (q (w 0x64283417b8032 0x61e00c850a830b 0x1d520c7c0190d69 0x6452d41a58032) (w 0x6c600c88888357 0x2f620d9c01915c9 0x645c641b78032 0x71600c8b708387)))) (q (q (q (w 0x20420e3c0191309 0x6403941cb8032 0x77600c873280e7 0x219a0efc0190df5) (w 0x6407b41e38032 0x2ce00c80b281ef 0x25ca0f3c0190b65 0x6458d41ef8032)) (q (w 0x6600c845483f7 0x7020d6c1ad11f9 0x84447e41c1847e 0x80610288fc83fb) (w 0x23f2101c20f11f9 0x6f447e41b98372 0x6be0d788fc837b 0x23f2102c80111f9))) (q (q (w 0x98447e420f84b2 0x83610688fc8423 0x2120ddc1bb11f9 0x20447e4085847e) (w 0x85613e88fc8103 0x288210cc23f142d 0x1ee447e4223847e 0x8ae3ca88fc844f)) (q (w 0x23f2118caf711f9 0x266c47e42359762 0x8ee5ce88fc8473 0x23f211ecb6311f9) (w 0x8fc0f0424195ba 0x90e66488fc83c3 0x300a122cc5311f9 0x203c47e424f847e))))) (q (q (q (q (w 0x94e54688fc84a3 0x23f212acc8911f9 0x1b7447e42579826 0x97611f890c84b3) (w 0x22c212fc23f0cf1 0x20ec47e4261847e 0x9ce42a88fc84e3 0x23f213ccbe911f9)) (q (w 0x2aec47e427b8cd6 0xa0611f8bc484fb 0x23f20a4c14911f9 0x2b7c47e428392da) (w 0xa7e3c488fc851f 0x29b2150c23f157d 0x8fc14342a5847e 0xaae61488fc850f))) (q (q (w 0x23f2157cc4f11f9 0x22447e42b7932e 0x85e11f82168113 0x23f2117c22f11f9) (w 0x2ea447e4095812a 0xaf64c988fc8577 0x23f2160cba711f9 0x51447e42c38af2)) (q (w 0xb1620c88fc828b 0x23f2137c26f11f9 0xfec47e42c78bd2 0xb3611f866e8593) (w 0x23f2168c6bd11f9 0x79c47e40f181e2 0xb4e1ac88fc83cf 0x23f2069c0d311f9)))) (q (q (q (w 0x26f447e42d591e6 0xb964db88fc85b7 0x23f2058c0b111f9 0x17fc47e413d827a) (w 0xba647688fc85cf 0x5520a3c14711f9 0x4ac47e4155847e 0x48611f81208257)) (q (w 0x23f202cc05911f9 0x146544105820a 0x1d2c39c80c8847f 0xbee467823e8193) (w 0x18ba004c6ff0011 0x157c62a85410526 0x2b04436819685ff 0x173c40481830046))) (q (q (w 0x163437a870105fe 0x157c4a5800d0b16 0x13143a9874b0e72 0x151a006c23f0eae) (w 0x181a17fc53d0d52 0x65421185370a2e 0x24ec2bf865d08de 0x8fc1318a83098a)) (q (w 0xd44064875306de 0x1d5c3a78743007a 0x32600082d70e82 0x6561ad826506dd) (w 0x2d4a185c1990421 0x186a187c1411482 0x3d2188c5550a9e 0x5d410f81ff0142)))))))) (q (q (q (q (q (q (q (w 0xb741708045002a 0x68c6b787f31642 0x4440608286802b 0x7fe59f8b2e81eb) (w 0x5613680151155 0x7b41e785cd0b91 0x2f7c49c88c917b6 0x110449f811d0e86)) (q (w 0x476149823f1386 0x126c4ca84390309 0x1d0c3ef80df079e 0x144c01841858f52) (w 0x199c2e689fd17b6 0x22340f681130b8a 0xe540c283511272 0x2aac149823f023a))) (q (q (w 0x5ba10fc54b183e 0x1a643488703088a 0x5c16f416f8d42 0x130c2b58075033e) (w 0x37c29e815b0a6a 0x6145978a230e22 0x1e843d481e90e86 0x8fc1ca8b3b01f6)) (q (w 0x1754372407589d2 0x1c4429a84c317b6 0x5a42eb88911446 0xd44041823f072a) (w 0x19442d684e900ea 0x1d611f8401183e 0x2cbc06f807b0625 0x8fc3d087a90e86)))) (q (q (q (w 0x171c66a86b880f7 0xf3c1e885cd0986 0x25845ed894b1446 0x175c5ef88911a32) (w 0x1ec1a8823f02d2 0x2aac20080751386 0x8fc10f8651183e 0x73400b40758192)) (q (w 0x258c00d85350986 0x1d0c06f88ff009e 0xc4459d80fb047e 0xc356401b8526) (w 0x24c406c80e1024a 0x1d20adc2df066a 0xbea03ac0c901fa 0xb5c0cfc757110a))) (q (q (w 0x201210fc075003e 0xb8a143c35106c6 0x3ca17dc0e10342 0xb2c42e81d983b2) (w 0x87c40342cb821e 0xe2a00fc075003e 0xec3af834b0452 0x44449c83330c42)) (q (w 0xc6c062897b0282 0x2aac59d80790526 0x2f0c13c898103da 0x3f460485eb049e) (w 0x5f2088c075003e 0x6cc43e822304f6 0x2d040e58109132a 0x1d408889db07be))))) (q (q (q (q (w 0x44c21c817a8223 0x17041498c210c3e 0xb8a0d9c53d03da 0x235c24980710616) (w 0x171c1e785d70fbe 0x2aac149861f0366 0x175418641cb8a7a 0x1dc1c783c70e72)) (q (w 0x1f7c2168b3f00fe 0x171c1e785d711ae 0x6cc17d861f0622 0x72c29e8aab0526) (w 0x17ac0028ca90222 0x1e2088c01f01fa 0x44400281ef0a52 0x47417f89c28223))) (q (q (w 0x44408ec075047e 0x47455541119556 0x5c363875a823b 0xe5c1c781cd0352) (w 0x6c07d804f12c6 0x1d7411f8b3b0e86 0x45200bc2930f42 0x13c4b18161065e)) (q (w 0x1d0c59f80df02be 0x1e2c14987a10eba 0x5c03a855f047e 0x157c3c581e91446) (w 0x1d411f801f0ca2 0xbe417e88e4802f 0x24e419a815b0092 0x16b439c874b06a2)))) (q (q (q (w 0x5a40b684e9047e 0xccc0ba816e8093 0xbf417d89310622 0x124143836905f2) (w 0x2aac149823f0b5a 0x44410d855f002e 0x1d400f87af00ea 0x54a00bc11d0222)) (q (w 0x6f40c440498332 0x424340829d08ca 0x6140ac838d0e3a 0x9442a3805104ae) (w 0x16b462a80691676 0xb5c03a8017000a 0x2e4a028c01f047e 0x2484477894b0986))) (q (q (w 0x270c22b851911ea 0x1d743d087a900a2 0x31540348aab047e 0x5a400b80750b5a) (w 0x1d400b85ad18aa 0x1efc0aa812080a3 0x16b462a8aab00d2 0x1d400b80510a8e)) (q (w 0xee4054405185ae 0x12a4322819d0716 0x165411687770e52 0x5c2a380510d1a) (w 0x5e16b8075003e 0x164c3ba811901d9 0x13c4b18173039a 0xa4c188823f01be)))))) (q (q (q (q (q (w 0x184c1b6815a803f 0x1d0c3a9873906a2 0x18d4011863d003e 0x1114188861b0d52) (w 0x8fc149853f0c3e 0x1e459d813f01f6 0x5c4e28c1f1556 0x1a6000886c80a3)) (q (w 0x11140e781a71381 0x187c31e83650aca 0xafc5bb802311e2 0x1d743d287a71152) (w 0x1d6149831105ae 0x19440cc8b7f0035 0x1d743a18001009e 0x6e00b823f0a8a))) (q (q (w 0x27142eb8977014d 0x13e5558351002e 0x258c0ad84e90205 0x269c31e861306da) (w 0x1e409f8311047e 0xa4c49c817506a2 0x6c02786510bae 0x2aac0288017138a)) (q (w 0x233435881708037 0x1462178664809f 0x2032053c0010e85 0x8fc3a786cf007a) (w 0x3400082d70ea6 0x1b4a006c0011556 0x22542c2835306aa 0x14e429a89ab1136)))) (q (q (q (w 0x2a45bb88fe8153 0x1ea43d0875d1556 0x5c002823f0f4e 0x1642054c7430f4a) (w 0x130c44a835306aa 0x1c1a076c23f0a6a 0x3b447f853b0a46 0x32e45228a2303a6)) (q (w 0x343288aab03d2 0x8fc3d387a90eba 0x1d0c054855f002e 0x60c1cd804e8153) (w 0x11c135826706ee 0x68c43b8563081e 0x11bc35c4047847e 0xebc37a89bb120a))) (q (q (w 0x5c42638999119a 0x11c0cb87010d62 0x2fdc0b58b390b72 0x2a40fb823f0ab6) (w 0x1e843d487a70b9e 0x5c555801b0eba 0x56a023c00d0ca2 0x226c1b6846b0516)) (q (w 0x173c44a85370a32 0x20c0b68169026e 0x27142eb823f06a2 0x6c555800d0ca2) (w 0xb82006c047002e 0x1fca00dc0e10342 0x492023c1f104ca 0xd944468a0f0d5e))))) (q (q (q (q (w 0xe541a8801f02b6 0x18f4222840111e2 0x186c30f80750c6a 0x2d1409f80fb0046) (w 0x307c03c8b3b0a7e 0x5c4e2823f000a 0x64a00fcaab0526 0x31cc5ad89c301d2)) (q (w 0x243c25e85351186 0x1d0c1fc80df12f2 0x271411f85491676 0x1e2c00b868d0f4a) (w 0x13e00f80a7001a 0x13c0fb82d713d5 0x13e00b89c50f16 0x6ac08f845f184d))) (q (q (w 0x64c16a881910c6 0x1a34074898b004e 0x9e1fc8b3b00f2 0x329404b806d10c5) (w 0x108c5018bcf00e2 0x9c4e1876f07aa 0x152403c8c1f07f2 0x7c00689c5047e)) (q (w 0x2b4200fc0c9002e 0x21dc0bb829100be 0x20c07289391672 0x7c0fb8c1f06a2) (w 0x5c4e2804f1556 0x24e429e8950803f 0x190413a81f30046 0x74c463865d0c66)))) (q (q (q (w 0x8fc2f68a83098a 0x1d4439c874b016e 0xb5c555803d0eae 0x29c00b800d0002) (w 0x197c0e982468047 0x275a013c3030336 0x2b544d286e70766 0x25f42ae404f84ca)) (q (w 0xa400d866c80eb 0x5dc3508703032e 0x99413488590106 0x3941a889391672) (w 0xc0455581f7050e 0x8c11f801f0abe 0x1d5c00b89c5014e 0x3f400640178002))) (q (q (w 0x12420f400d802e 0x252430740178496 0x13aa00dc5470216 0x8443fd89c304b6) (w 0x2040fe82e704ae 0x307c1ca8b3b0632 0x26e200fc54b047e 0x3c04f87210402)) (q (w 0x309c07380c1118a 0x152c18c8079003e 0x237407f82c30256 0x243a00fcb3b001a) (w 0x15fc06688bb0cea 0x159417982ed094a 0x27141b2853f0332 0xe5459d8319003e))))))) (q (q (q (q (q (q (w 0x237407f823f183e 0x204173401f801a 0x3ac0dc82f28047 0x18e40118c268053) (w 0x2cec18c8029010e 0x309c3f881048047 0x152459d83190052 0x307c11f83950046)) (q (w 0x7c3f7800d11ba 0x3446e8b3b0632 0x974048401f81fe 0x1c405f402384be) (w 0xe540cc825f0046 0x2d3a011c23f183e 0x270a024c74303d2 0xcd408984ef02f6))) (q (q (w 0xa2424d843906a2 0xc6417982ed019a 0xf3c11f83951676 0x17242e68d7a8107) (w 0x7b40fb853d138a 0xe545558bbb0ad6 0x6640414091847e 0x1244b083cf0122)) (q (w 0x2aac60f8395003e 0x3fc00688dd047e 0x241178c06803f 0x24ac10a80e702fe) (w 0xeac157802916e6 0x7c00281bb028e 0x237459d83190bae 0x270a024c0ff001a)))) (q (q (q (w 0x18c0a68441025e 0x60406282890c3e 0x330417684a50a7a 0x1e40028b730e76) (w 0x2cec1e5823f0632 0x782041c00d11ba 0x5340ab87e100aa 0x64452980c50282)) (q (w 0x237418c82ef0566 0x15603180ff001a 0x270c08983cf01ed 0x2cfc37087bf11ae) (w 0x24655580050e86 0x126c24c84c30619 0x17e42ea81d50e0e 0x1f44488d7b1446))) (q (q (w 0x2ec402824b00fe 0x154066809104da 0xf2c03c8651184e 0x5d400688dd1676) (w 0x20c0cc8bbb03ea 0x3fc2eb823f003e 0x25a02acaab0092 0x534086840511d2)) (q (w 0xc1405c838b00d6 0x21404f82ef0e42 0x2c07380c1118a 0xf2c024807900aa) (w 0xc642eb801f1026 0x3fc00688dd1676 0xbc42e882b28017 0x1c0df80eb006a))))) (q (q (q (q (w 0xc202ac00d11ba 0xf8c04f86670a56 0x309c06d80650416 0x18e433f81390036) (w 0x42c2a381b50fe2 0x2c18c80050c1e 0x7c59d83cb00f2 0x3fc00688dd0bae)) (q (w 0x271429e8bdc8017 0x1240028b731556 0x2c4e285cf0796 0x237459d85d7003e) (w 0x2eea00dc0ff001a 0x27140fb801b0332 0x175c0248aab0016 0x1cc0f382e88017))) (q (q (w 0x1d5c006873f0037 0xfa00fc0010016 0x2cec00f800b00b2 0x1400680010e7e) (w 0xdac0258336803f 0x7d403b82491406 0x28c07186a70006 0x8fc006890f1276)) (q (w 0x1d5c03984c50026 0x1ce43a0800d0e7e 0x1d3c00f823f0e86 0xe59d80fb0002) (w 0x1d5c26280690cb9 0x2cdc5b940138002 0x144e2854503ee 0x93c29e80248063)))) (q (q (q (w 0x176c2e6821b1362 0x29ec09d868317be 0x15401885ad00d2 0xbdc1b683070612) (w 0x1d043ab85ed0026 0x8fc3a1874b0e72 0x4e005800100f2 0x1d0c0098369119d)) (q (w 0x4e0008757047e 0x2941328269052d 0x346c42c836f0572 0x33740e78246804b) (w 0x941a7834d06d6 0x960fb865d0cbe 0x1f436280a50cd1 0x331c68d885900ee))) (q (q (w 0xdb41b483090ffe 0x4c62a81f7004a 0x1d043ab800d098a 0x8fc3a1874b0e72) (w 0xc00f80010abe 0x3f400540019676 0xe19480018002 0x2e000854b04dd)) (q (w 0x4c405680570289 0x2c0438c0100f2 0x22fc0e1400b8002 0x456b83490456) (w 0x4e1518000801b 0x200fc35d0001 0x84c00040258412 0xfe10180008063)))))) (q (q (q (q (q (w 0x2024c6310001 0x4cc0004055826a 0x196098800080b3 0x2034c33f0001) (w 0x4a4000406b825a 0x20e1a0800080e7 0x2048c3450001 0xd0c0004097868e)) (q (w 0x28e1a48000813f 0x2052c0030531 0x19c00040a78552 0x2a6106800080cf) (w 0x2056c2a70001 0x81c00040b78676 0x2ee1af80008173 0x207205fc33d0001))) (q (q (w 0x214400040c18006 0x36e38780008193 0x2071c1a50001 0x1be400040e58362) (w 0x3ee592800081db 0x2081c7870001 0x8ec00041058456 0x4366ab80008217)) (q (w 0x2088c1b70001 0x2dec000411590ca 0x4763db80008233 0x208fc7cf0001) (w 0x178c00041218fa2 0x4a60e28000824b 0x2095c7e30001 0x1fac000412d942a)))) (q (q (q (w 0x4c61228000825f 0x2093c003024d 0xc091413394a2 0x4d637980008247) (w 0x209bc1dd0001 0x74000413983be 0x4ee1388000803b 0x20a3c70d0001)) (q (w 0x212c00040cf819e 0x54e1398000829b 0x20aac9230001 0xa3c000415790ae) (w 0x56e14f800082b3 0x20afc6a50001 0x213c000416b913e 0x136026800082df))) (q (q (w 0x20b8c2b70001 0xc34d4173914e 0x6063eb800082ff 0x20c1cc3f0001) (w 0x22d400041858f96 0x22604480008323 0x20c9c3c50001 0xe240004197842e)) (q (w 0x5160a28000833b 0x20d0c26f0001 0x155c00041a5858e 0x6a61648000834f) (w 0x2059c0b30001 0xb4400041ab855a 0x6ce56b80008363 0x25020dbc2d30001))))) (q (q (q (q (w 0x34c00040038006 0x6fe0fd800081a7 0x2061c0c30001 0x2c400041c585b6) (w 0x50e0a180008163 0x20e5c71f0001 0xe94000416382c6 0x602e8000839b)) (q (w 0x307c032853f0165 0x2c2eb89c500f2 0x2ce10a82ba80bb 0xe540e180df0de1) (w 0x307c03281cf8112 0x237411f80a900f2 0xc0416f41d58016 0x28c06f8289006e))) (q (q (w 0x1b3c03c80650112 0xde46e823f03aa 0x5f42d281af03d5 0x16e41e780e3038e) (w 0x262410a80390b9e 0x1e459d85d700ca 0x7b403380a91302 0x43a071c103138a)) (q (w 0x12407c813712f6 0xc7401c82350a26 0xd2c05d8305112a 0x19404880a301da) (w 0x38c03c8b3b0bae 0x144e280370206 0x2e005854900ba 0xde18b81ad0099)))) (q (q (q (w 0x57c0648029036d 0x1e407f80370632 0x2602005c00b1676 0x52c04d40298166) (w 0x149c0d2405d86ce 0x83c0ed805d1316 0x2f404a800f01ca 0x5140ac81730366)) (q (w 0x964120805702b6 0xfc59d807900ca 0x70a007c00b01a6 0x17629f863519c2) (w 0x307c0328259039d 0x23740078b3b00f2 0x712007c00b047e 0x56c0ab81710a96))) (q (q (w 0x6e41754091807e 0xd9c08c81890352 0x4c402d811f0106 0x57c048805500b2) (w 0x1e4202ac03f04aa 0x16e07e80a70256 0x1e460f825900b9 0x16c36789c51676)) (q (w 0x2c02a854901fa 0x180c17a4055801e 0x8e403481b70372 0xfe4007805500b2) (w 0x21f4085400b8016 0x3c082810a801f 0x270c3ae807a801f 0x23740058169183e))))))))) (q (q (q (q (q (q (q (w 0x152c00740558112 0x15c0a38144801f 0x1e464882410216 0x154005803f001e) (w 0x1df42d787a4801f 0x14e447f40558f5a 0x270c3b78089072a 0x8fc46e89c5183e)) (q (w 0x622007c00b001e 0x1b3a02cc06b00e6 0x6e00780ff0036 0x1c6202dc0fd0341) (w 0x2241ca844107aa 0x8fc4e28c1f1386 0x6c005854b00b6 0x8f40a380b080b7))) (q (q (w 0x1459d8079034e 0x6c01b805b014e 0x2602005c00b001e 0x3e0af801f0176) (w 0xb6410881d70505 0x2bf200dc1b3021a 0xde3a887490ee2 0xa60338029036d)) (q (w 0x16e10a892b023d 0x3ca02ec45f0385 0x8c2034c0bb003e 0x78a03dc305042a) (w 0x2a400581b704f6 0x1e7a041c03f0a8a 0x2463a187a706e2 0x260204dc3711385)))) (q (q (q (w 0x9f412181b7025a 0x19c2a2807907f2 0x2c607f800b007e 0x6cc18281cd00f1) (w 0x2c07f82ab02b6 0x3404d40b38162 0x2cc11f89c50112 0xac113409b8162)) (q (w 0x2dc024815305ca 0x270a059c0a90016 0x1e4402e853d11ce 0x1e44e2801f0052) (w 0xfc05480b3013e 0x17607f809b03da 0x83c0de8c910091 0x1740d980a3012a))) (q (q (w 0x17600580ff0136 0x59204ac06500f1 0x8fc04a88a302d2 0xfc02e8113000a) (w 0x6f417480fe8137 0x2fc04d80790276 0x22b204dc05d0016 0x842059c07300d6)) (q (w 0x81205bc1bd00ae 0xfe410740bd8c02 0x3045af8010817f 0x46089807300d6) (w 0x8e4108802b0179 0x740058007037a 0x17404d808701fe 0x195c4d1854c8057))))) (q (q (q (q (w 0x6c202ec1bb04a6 0x151401f820f00b6 0x2c015805d0376 0xe044f487ec80b7) (w 0x64c0c2819d02fa 0x5ac08a8981027a 0x524033812101b6 0x1ae05481bb014e)) (q (w 0x16ac1c0809508c5 0x4f40c9857b0116 0xb140be81850322 0x6c4054814900d6) (w 0x17402d80a70242 0x16e005802b0376 0x16c0dd80b1017d 0x180a02ec00b0056))) (q (q (w 0xb140be8191017a 0x4740d880a900d6 0x21c05380f101b6 0xac0dd805b00ba) (w 0x344c3e1402b8016 0x37c24d84410f82 0x15fc1c68037011e 0x15f40418ca904c6)) (q (w 0x6f413d82c10aee 0x15140f6800b000e 0x4b403c4037807e 0xfc2a282791302) (w 0x6dc01580670016 0x18840834037806e 0x1644c48035018a 0x260401b80791676)))) (q (q (q (w 0xfc033854504f2 0x23a01bc02b0016 0x73403d403f8082 0x222020c15b00f2) (w 0xfe04b8289007e 0x1e411f819900d2 0x151415e800d16e6 0xdc05b80050082)) (q (w 0x2cc03c40418016 0x16e0058037016e 0x10402d801100f1 0x2c01b80b7047e) (w 0xdc02d81b28023 0x7c01f40418022 0x2dcc0cc800d047e 0x1e40058545000a))) (q (q (w 0x2c01b80b70022 0x16403c400d8082 0xdc05b8011001a 0x204024400d8016) (w 0x4ea008c01b0146 0x14f413c401b8176 0x6c0f689810b6e 0x842008c00b0022)) (q (w 0x1c0de80570052 0x74008401b8016 0x27142eb85cf0036 0x34061802b00f2) (w 0x7c23a40118016 0x4c2b080791676 0x3f4015800d0022 0xc6459d400d8056)))))) (q (q (q (q (q (w 0x2c01581bb009a 0x37c037400b801a 0x32a43d6877d098a 0x461448096801b) (w 0xe11086c90005 0x4e14682f905b9 0x91c029876712b9 0x28a00dc1a310ee)) (q (w 0xa54146801b03da 0x68c63f82e30512 0x37c3d2875d0f42 0x2c46e823f02d2) (w 0xf1c29b86868037 0xda417e80450006 0x9b40098c250496 0x1d3c3a181a3002a))) (q (q (w 0x16b400d87390e96 0xe00585d711ba 0x1614171839b02cd 0xe4c0d18d2d06ca) (w 0x5a43d287a10f4e 0x237411f800b01be 0x68c53883648027 0xc009874f0ea2)) (q (w 0x175c46e823f0016 0x460f680108027 0x74410e87a104ed 0x17b46b7887706da) (w 0x5dc146807f002b 0x37c0d182e105c6 0x307c005823f11ba 0x221446740298026)))) (q (q (q (w 0x25ec45e402b8eae 0x1a3425480791676 0x152c0c08b53033e 0xfe6bb8750806f) (w 0x2374014874f006e 0x4e009800b047e 0xa63f981ed0365 0xde0058959183d)) (q (w 0x2c01b80290e9d 0x52014c01311ba 0xb8c1b68177167e 0x37c60f81a318fe) (w 0x237411f82b50016 0x25ec0a040158026 0x7c06287570b0e 0x3340688079119e))) (q (q (w 0x1d0c0d1836d05c2 0x4c00580150e9e 0xa446e823f000a 0xfa001c0030027) (w 0x8fc00985d70036 0x23740058003183e 0x5d405a875c8007 0xf9401885c68027)) (q (w 0xc5c0da804c802b 0x7e47187ac8037 0xe5c07b809d024d 0x235c5a783cf0096) (w 0x1403c813f085a 0x44c274875d047e 0x37c005802982c2 0x20e41674037847e))))) (q (q (q (q (w 0x1c042a0861908e6 0x126c1cb86690d0a 0x110455381170236 0x1e8401b879f02c2) (w 0x37c0058b3f0eba 0x175c0b485ad047e 0x1ea201bc55f11ba 0x37c014cb3f0052)) (q (w 0xfe005823f11ba 0x8fa006c0050019 0x5a401f80370122 0x1a8c21287bc806f) (w 0x163c0c387050a26 0xecc1818439087a 0x23fc4638b4b003e 0x44c07e87ad098a))) (q (q (w 0x2c59f87a102c2 0x17b42af823f01be 0x7c07e800c803f 0x360b488dd006e) (w 0x267c16783f709e1 0x2a00fc3970842 0x34001811302ba 0x12445a68178801b)) (q (w 0x7a446b8b4f079e 0x2cfc014807900ca 0x5a4005823f0f52 0xb3c25f839c8053) (w 0x1ea411f81e90156 0x4c59f879f01ae 0xa411f800b0ade 0xc640264013800a)))) (q (q (q (w 0x4e0b480128053 0x7c355847109e1 0x2a9c24d83b1072e 0x2e40f1401f8882) (w 0x27c056811f004a 0x1943c7800f02be 0x3e00280791676 0x4cc0c180f30011)) (q (w 0xdc400f89bf019a 0x157c03c8b3b0f1e 0x270c06b8441044a 0x14007823f0ade) (w 0x2c009807f1b16 0x97c0874009801a 0x33425e83190052 0x10c3c98a4d0d9e))) (q (q (w 0x15bc60f8b3b1386 0x24a009c005047e 0x4a401d80850296 0x3dc09c81c7000e) (w 0x280c21183cf02f2 0x1e459d8065169e 0x1fc11f8395000a 0x1e0048c1f0016)) (q (w 0x1fc0038d8b0025 0x1e005800d0012 0x2601280bb012d 0x6402f83ad0d39) (w 0x1bfa006c065013a 0x26416682330be2 0x240e480f28027 0xac41c687070af6))))))) (q (q (q (q (q (q (w 0xf3c3218aa10fbe 0x3437180f7006a 0x14328801700e2 0x1c3a58739047e) (w 0xac2bf80650016 0x35ec2e685d5002a 0x32e42fc87511446 0x9b459d8079047e)) (q (w 0x2600580070e86 0x106c1d6829500c1 0xe9c30c861f092a 0x8642bd853d071a) (w 0x3d2006c4410382 0x78404c88b900c6 0x56002800b0026 0xa540918bdf1195))) (q (q (w 0x14532853d0c3e 0x1c3a484410e72 0xe400a4019847e 0x340c6818b063a) (w 0x1e43a58739000a 0x6403887491676 0x15fc00b807700fa 0x24136823f0bf2)) (q (w 0x2c3a988dd1122 0x36003874302da 0x4c4bd802f061d 0x24c150823300da) (w 0x6400680350132 0x23740b68b3b00f2 0x5c03e807700e2 0x224400485f90afe)))) (q (q (q (w 0x1c3a1875304da 0x17c167400d8016 0x1ef431b80d90996 0xf44a280c7098a) (w 0x1d24220800d0eae 0x8fc00288dd0012 0x1d4c3a1874b0e72 0x2600388910016)) (q (w 0x740b1889b0ea1 0x1e400d83cb026a 0x2c3a1826d1676 0x22443a9800901fe) (w 0x9fc06a4009800e 0x1408980650e92 0x72c07d400d847e 0x3240cc83650ea2))) (q (q (w 0x1d3c2a583190052 0x342ba8003000e 0x1d0c11f889114e2 0x2c0038b3b00f2) (w 0x21b468c40038012 0x22141b4800f0e92 0x3f43ab84c5118e 0xc0038743047e)) (q (w 0x10e454c81108013 0x231c06a893b06d2 0x1407e8757098a 0x1d3c00180790e86) (w 0xe11f80070012 0x232003c2610015 0x35cc4c04009872a 0xf7c012817d0716))))) (q (q (q (q (w 0x3ec081812f031e 0xc2a380010212 0x3603a836e8003 0x6fa004c0090015) (w 0xf940aa400f8a52 0x603280008027 0x8fc0f48b3f02a1 0x44e187a10eba)) (q (w 0x237403c800b0bae 0xb4165400181fa 0xe2c61389e70076 0x3c009818f0356) (w 0x151c03c8b3b00ca 0x160018005029e 0x109421483970065 0x260c0f288ff092e))) (q (q (w 0x13143d0875d01be 0x14007c9c3047e 0x646e80010d9e 0x307c11f81ff0015) (w 0x230c5ad40058002 0x1a3459d8003117a 0x4c25e82368027 0x1e400285d70266)) (q (w 0x446e823f01be 0x1402a823e800b 0x82000c1690002 0x2443d807d01b2) (w 0x35bc02280030016 0x68c11f826d184a 0x3f43a940058016 0x1d0c46e85ad000a)))) (q (q (q (w 0xc00088070e9e 0x2840ca817e800b 0x162432086d705c2 0xf4262865f0cba) (w 0x1d3c0d180050d9e 0x1ce43a58743100e 0xc00588dd0002 0x3ac0be4001847e)) (q (w 0x762002cb3b01ce 0x1406d82ef0c9a 0x29c0a18031004a 0x1e40008b3b0006) (w 0x3bc14286fe8003 0x165406e8007063e 0x1e59d80030d1a 0x2d3c51181d30e15))) (q (q (w 0x7a447b8cb911ae 0x175c2e7823f167e 0x1e432889c5000e 0x307a009c0010016) (w 0x237406f80130012 0x3182009c169047e 0x1e400385d71122 0x44e280130e86)) (q (w 0x298404b40078016 0x7b444a834b06d2 0x2c6308c250a6e 0x1c40658c2a802b) (w 0x1d4c4c58bc909a2 0x40c07481a3002a 0x1940038549183e 0x271400180791676)))))) (q (q (q (q (w 0x8fc46e80130e86 0x48a00ac0010016 0x110c24789cb00ee 0x337c1ea800909a2) (w 0x1e409f89c51266 0x4005823f0e72 0x1c60f8bdf1386 0x1e46e8013002a)) (q (w 0x1c2434f863f1365 0x23641f881f119a2 0x1d1435d853d0b76 0x26001800b0abe) (w 0x307c32d81a31a8d 0x1ef41d680090a92 0x144c2938975079e 0x2d2c21c811102f6))) (q (q (w 0x27143ae87a1098a 0x2c06f80070d9e 0x19411f88dd0002 0x3c0b4800300f2) (w 0x5a446e80070d9e 0x31842c680508013 0x1ce42eb877104da 0x131432f87430e96)) (q (w 0x9a007c9c5047e 0xed403a8d110022 0xdbc1a5867d0f7a 0x2c2748065009e) (w 0x190431f865f0006 0x2ba008c4c50cba 0x28405281f901c2 0x66c688802705c2)))) (q (q (q (w 0x32009c0030016 0x270c0f283b513c6 0x1d0c3a580790022 0x4c00785ed0cbe) (w 0xf4262865d0c82 0x1c36780090e72 0x44e2800b11ba 0x2840bf400d847e)) (q (w 0x68c02386d705c2 0x19743208013001a 0x1d2c3a1803d098a 0x1c36780090e72) (w 0x271411f800311ba 0x12003c0010016 0x36c0908101064a 0x934124819904c6))) (q (q (w 0x7b459d80030016 0x5bc18a8124800b 0xa6a004cb3b0006 0x33c0cb814d054a) (w 0xc0a18b3b0016 0x240118120801b 0xa0459d8913062a 0x400580070286)) (q (w 0x32004c00300f2 0x14038807f026a 0x1e400381430012 0x80030016) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1051,(R u98 Z1937 98),Z2903⟩,⟨(R u72 Z329 72),(R u72 Z1218 72),(R u98 Z2157 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z599,Z1401,Z2315,Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),Z2652,Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1083 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2946⟩,⟨(R u1 Z420 1),Z1267,Z2200,Z3328⟩,⟨Z638,(R Z1442 u96 96),(R u62 (R u48 Z2341 48) 62),Z3923⟩,⟨Z934,Z1781,Z2691,(R Z4071 u96 96)⟩⟩,⟨⟨Z194,Z1130,Z2076,(R u62 Z2978 62)⟩,⟨Z486,(R u82 Z1316 82),Z2226,Z3500⟩,⟨Z704,(R (R Z1495 u95 95) u125 125),Z2511,(R Z3965 u79 79)⟩,⟨Z964,(R u98 Z1836 98),Z2745,Z4128⟩⟩,⟨⟨Z244,(R (R Z1181 u95 95) u119 119),(R Z2111 u97 97),Z3109⟩,⟨Z532,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2269,Z3586⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R Z1548 u96 96) u126 126),Z2597,Z3996⟩,⟨(R u82 Z1008 82),Z1887,Z2789,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,(R u98 Z1944 98),(R Z2909 u119 119)⟩,⟨(R u72 Z383 72),Z1235,(R u98 Z2163 98),(R u127 Z3251 127)⟩,⟨(R Z613 u80 80),Z1412,Z2324,Z3800⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2656,Z4048⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u48 (R u39 Z2016 39) 48),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z426 1),Z1274,Z2207,Z3441⟩,⟨Z650,Z1447,Z2364,Z3933⟩,⟨Z940,(R (R Z1795 u97 97) u103 103),Z2697,(R Z4075 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2086,Z3001⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2231,Z3517⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),(R Z2537 u97 97),(R Z3971 u79 79)⟩,⟨Z970,(R u98 Z1840 98),(R Z2751 u125 125),Z4144⟩⟩,⟨⟨Z283,Z1187,Z2117,Z3114⟩,⟨Z542,Z1381,Z2276,Z3637⟩,⟨(R u48 (R u16 Z787 16) 48),(R u16 Z1618 16),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4007⟩,⟨(R u82 Z1012 82),(R (R Z1900 u97 97) u103 103),(R Z2804 u126 126),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1065,Z1955,Z2920⟩,⟨(R (R u72 Z400 72) u80 80),Z1247,Z2179,Z3317⟩,⟨(R Z617 u80 80),Z1423,(R Z2328 u125 125),Z3848⟩,⟨(R u82 Z910 82),(R u39 Z1752 39),Z2671,Z4058⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u48 Z2028 48),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z441 65),Z1285,(R Z2217 u123 123),Z3473⟩,⟨Z654,Z1464,(R u127 Z2420 127),Z3938⟩,⟨Z950,(R u34 Z1801 34),Z2710,Z4093⟩⟩,⟨⟨(R u65 Z226 65),Z1158,Z2094,Z3071⟩,⟨Z519,(R u82 Z1332 82),(R u48 Z2242 48),Z3545⟩,⟨(R Z720 u80 80),(R u62 Z1504 62),(R u34 (R u18 Z2557 18) 34),(R Z3976 u79 79)⟩,⟨(R u18 Z981 18),(R u39 Z1854 39),(R u62 Z2761 62),Z4149⟩⟩,⟨⟨Z300,Z1200,(R u34 Z2128 34),(R Z3119 u123 123)⟩,⟨Z554,(R Z1391 u123 123),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3661⟩,⟨(R u16 (R Z798 u8 8) 16),(R u34 (R u1 Z1663 1) 34),Z2630,Z4012⟩,⟨Z1027,(R u34 Z1906 34),Z2878,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1074,(R u39 Z1971 39),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R (R u72 Z404 72) u80 80),Z1260,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3323⟩,⟨Z632,Z1430,(R u62 (R u48 Z2332 48) 62),Z3868⟩,⟨Z917,(R u39 Z1765 39),Z2680,Z4063⟩⟩,⟨⟨(R u72 Z184 72),(R u82 Z1120 82),Z2064,Z2969⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),(R Z2221 u123 123),Z3493⟩,⟨(R Z667 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 (R u16 Z2453 16) 48),(R Z3961 u79 79)⟩,⟨Z960,(R u98 Z1826 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),Z2102,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z528,Z1343,Z2257,Z3559⟩,⟨(R u16 Z725 16),(R u62 Z1513 62),(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨(R u82 Z998 82),(R u39 Z1868 39),(R u62 Z2773 62),Z4155⟩⟩,⟨⟨Z317,(R u72 Z1211 72),(R u98 Z2148 98),(R u62 Z3194 62)⟩,⟨(R Z564 u79 79),Z1395,Z2303,Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),(R Z2644 u123 123),Z4024⟩,⟨Z1039,(R u34 Z1917 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1052,(R u98 Z1938 98),(R Z2906 u119 119)⟩,⟨(R u72 Z332 72),(R u72 Z1224 72),(R u98 Z2158 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z600,Z1403,Z2317,Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2653,Z4044⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2011,Z2947⟩,⟨(R u1 Z421 1),Z1268,Z2201,Z3422⟩,⟨Z639,(R Z1443 u96 96),(R u62 (R u48 Z2343 48) 62),(R Z3925 u96 96)⟩,⟨Z935,Z1782,Z2692,(R Z4072 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1135,Z2077,Z2989⟩,⟨Z489,(R u82 Z1319 82),(R u48 Z2228 48),Z3503⟩,⟨Z705,(R (R Z1496 u95 95) u125 125),Z2512,(R (R Z3966 u79 79) u96 96)⟩,⟨Z965,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z4129⟩⟩,⟨⟨(R u72 Z275 72),Z1182,(R Z2112 u97 97),Z3111⟩,⟨Z533,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2270 u112 112),Z3613⟩,⟨(R u48 (R u16 Z781 16) 48),(R (R Z1549 u96 96) u126 126),Z2598,Z3997⟩,⟨(R u82 Z1009 82),Z1888,Z2795,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1059,(R u98 Z1948 98),(R Z2910 u119 119)⟩,⟨(R u72 Z386 72),Z1236,Z2166,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R Z614 u80 80),Z1413,(R Z2325 u125 125),Z3813⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u39 Z2017 39),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1277,Z2209,Z3445⟩,⟨Z651,Z1452,(R (R Z2376 u112 112) u126 126),Z3934⟩,⟨Z941,(R (R Z1798 u97 97) u103 103),Z2699,(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2088,Z3007⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),Z2233,Z3521⟩,⟨Z717,Z1500,(R Z2538 u97 97),(R Z3973 u79 79)⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z4146⟩⟩,⟨⟨(R u72 Z287 72),Z1189,(R u34 Z2119 34),Z3115⟩,⟨Z546,(R Z1388 u95 95),Z2281,Z3639⟩,⟨(R u48 (R u16 Z790 16) 48),(R u16 Z1620 16),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4008⟩,⟨Z1021,(R (R Z1901 u97 97) u103 103),(R Z2805 u126 126),Z1021⟩⟩⟩,⟨⟨⟨Z88,Z1069,(R u39 Z1959 39),Z2921⟩,⟨(R (R u72 Z401 72) u80 80),Z1248,Z2185,Z3318⟩,⟨Z618,Z1424,Z2329,Z3849⟩,⟨(R u82 Z912 82),Z1754,Z2673,Z4059⟩⟩,⟨⟨Z139,(R u82 Z1114 82),(R u72 Z2053 72),Z2965⟩,⟨(R u65 Z443 65),Z1286,Z2218,Z3488⟩,⟨Z663,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2430 u79 79) u103 103) u112 112),(R Z3940 u79 79)⟩,⟨Z951,(R u34 Z1802 34),Z2719,Z4099⟩⟩,⟨⟨(R u65 Z227 65),Z1161,Z2096,Z3085⟩,⟨Z522,(R u82 Z1334 82),Z2247,Z3546⟩,⟨(R Z721 u80 80),(R u62 Z1507 62),(R u34 (R u18 Z2560 18) 34),(R Z3977 u79 79)⟩,⟨(R u18 Z983 18),(R u39 Z1855 39),(R u62 Z2762 62),Z4150⟩⟩,⟨⟨Z314,(R Z1203 u8 8),(R u34 Z2131 34),(R Z3120 u123 123)⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z2636,Z4013⟩,⟨Z1032,(R u34 Z1910 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R (R u72 Z405 72) u80 80),Z1262,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3324⟩,⟨Z633,Z1436,(R u62 Z2335 62),Z3918⟩,⟨Z922,Z1766,Z2681,(R Z4065 u96 96)⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1121 82),Z2065,(R u62 Z2971 62)⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),(R Z2222 u123 123),Z3495⟩,⟨(R Z668 u79 79),Z1478,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z3962 u79 79)⟩,⟨Z961,(R u98 Z1827 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4125⟩⟩,⟨⟨(R u65 Z237 65),(R Z1178 u119 119),Z2103,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z529,Z1355,Z2258,Z3560⟩,⟨(R u16 Z726 16),(R u62 Z1515 62),(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨(R u82 Z999 82),Z1872,Z2776,Z4158⟩⟩,⟨⟨(R u39 Z318 39),Z1212,(R u98 Z2151 98),(R u62 Z3195 62)⟩,⟨Z565,Z1398,Z2304,Z3726⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z4034⟩,⟨Z1043,(R u34 Z1922 34),Z2897,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,(R u98 Z1942 98),(R Z2907 u119 119)⟩,⟨(R (R Z352 u79 79) u103 103),(R u72 Z1227 72),(R u98 Z2160 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z606,Z1404,Z2320,Z3794⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2654,Z4045⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u48 (R u39 Z2013 39) 48),Z2948⟩,⟨(R u1 Z423 1),Z1271,Z2203,Z3424⟩,⟨Z640,(R Z1445 u96 96),(R u62 (R u48 Z2345 48) 62),Z3929⟩,⟨Z936,Z1792,Z2693,(R Z4073 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),Z1141,Z2080,Z2994⟩,⟨Z497,(R u82 Z1322 82),(R u48 Z2229 48),Z3505⟩,⟨Z706,(R (R Z1497 u95 95) u125 125),Z2513,(R Z3967 u79 79)⟩,⟨Z966,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z4131⟩⟩,⟨⟨(R u72 Z276 72),Z1184,(R Z2114 u97 97),Z3112⟩,⟨Z534,Z1369,(R Z2271 u112 112),Z3632⟩,⟨(R u16 Z783 16),(R (R Z1550 u96 96) u126 126),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3998⟩,⟨(R u82 Z1010 82),Z1898,(R Z2800 u126 126),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1063,(R u98 Z1949 98),Z2911⟩,⟨(R u72 Z392 72),Z1239,Z2170,(R u127 Z3295 127)⟩,⟨Z615,Z1415,(R Z2326 u125 125),Z3816⟩,⟨(R u82 Z907 82),Z1746,Z2665,Z4055⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u48 (R u39 Z2019 39) 48),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z437 65),Z1280,Z2211,Z3446⟩,⟨Z652,Z1453,(R (R Z2378 u112 112) u126 126),Z3935⟩,⟨Z948,Z1799,Z2700,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2089,(R Z3016 u126 126)⟩,⟨Z512,(R u82 Z1329 82),(R u48 Z2235 48),Z3524⟩,⟨(R Z718 u80 80),Z1501,(R Z2539 u97 97),(R Z3974 u79 79)⟩,⟨(R u18 Z972 18),Z1850,Z2753,Z4147⟩⟩,⟨⟨(R u72 Z288 72),Z1191,(R u34 Z2122 34),Z3117⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),Z2283,Z3641⟩,⟨(R u48 (R u16 Z793 16) 48),(R u16 Z1623 16),Z2623,Z4009⟩,⟨Z1023,(R (R Z1904 u97 97) u103 103),Z2859,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1070,(R u39 Z1962 39),Z2922⟩,⟨(R u72 Z402 72),Z1251,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3319⟩,⟨Z630,Z1428,(R u48 Z2330 48),Z3854⟩,⟨(R u82 Z914 82),(R u39 Z1763 39),Z2678,Z4060⟩⟩,⟨⟨(R u72 Z172 72),(R u82 Z1115 82),(R u72 Z2056 72),(R u62 Z2966 62)⟩,⟨(R u65 Z446 65),Z1288,(R Z2219 u123 123),Z3489⟩,⟨Z664,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 (R u16 Z2448 16) 48),(R Z3946 u96 96)⟩,⟨Z952,(R u34 Z1811 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4116⟩⟩,⟨⟨(R u65 Z231 65),Z1167,Z2097,Z3086⟩,⟨Z524,Z1337,Z2252,Z3547⟩,⟨Z722,(R u62 Z1509 62),(R u34 (R u18 Z2561 18) 34),(R Z3978 u79 79)⟩,⟨(R u18 Z985 18),(R u39 Z1866 39),(R u62 Z2767 62),Z4153⟩⟩,⟨⟨(R u39 Z315 39),(R Z1205 u8 8),(R u34 Z2134 34),(R Z3121 u123 123)⟩,⟨(R Z559 u79 79),(R (R Z1393 u95 95) u123 123),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z4014⟩,⟨Z1037,(R u34 Z1911 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1077 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z406,Z1264,Z2197,Z3325⟩,⟨Z634,Z1440,(R u62 Z2337 62),(R Z3919 u79 79)⟩,⟨Z924,Z1770,Z2682,(R Z4068 u96 96)⟩⟩,⟨⟨(R u72 Z186 72),Z1126,Z2067,(R u62 Z2972 62)⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2223,Z3496⟩,⟨(R Z670 u79 79),Z1481,Z2488,(R Z3963 u79 79)⟩,⟨Z962,(R u98 Z1828 98),Z2733,Z4126⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1179 u95 95) u119 119),Z2106,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z530,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2259,Z3582⟩,⟨(R u16 Z729 16),Z1532,(R u98 (R u82 Z2587 82) 98),(R Z3987 u96 96)⟩,⟨(R u82 Z1000 82),Z1877,Z2782,Z4160⟩⟩,⟨⟨(R u39 Z319 39),(R u72 Z1214 72),(R u98 Z2152 98),(R u62 Z3196 62)⟩,⟨Z593,Z1399,Z2307,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),(R Z4035 u96 96)⟩,⟨Z1046,(R u98 Z1932 98),Z2898,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,(R u98 Z1943 98),(R Z2908 u119 119)⟩,⟨(R u72 Z382 72),(R Z1230 u96 96),(R u98 Z2161 98),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z612 u80 80),Z1407,(R Z2323 u125 125),Z3799⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2655,Z4046⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),(R u39 Z2014 39),Z2958⟩,⟨(R u1 Z424 1),Z1273,Z2205,Z3427⟩,⟨Z643,(R Z1446 u96 96),Z2362,Z3930⟩,⟨Z937,(R (R Z1794 u97 97) u103 103),Z2696,(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,Z2995⟩,⟨Z498,(R u82 Z1323 82),(R u48 Z2230 48),Z3506⟩,⟨Z707,(R Z1498 u125 125),Z2525,(R Z3970 u79 79)⟩,⟨Z967,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z4143⟩⟩,⟨⟨Z281,Z1186,(R Z2115 u97 97),Z3113⟩,⟨Z541,Z1370,(R Z2275 u112 112),Z3633⟩,⟨(R u48 (R u16 Z784 16) 48),(R (R Z1552 u96 96) u126 126),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4005⟩,⟨(R u82 Z1011 82),(R (R Z1899 u97 97) u103 103),(R Z2801 u126 126),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,(R u98 Z1950 98),Z2912⟩,⟨(R u72 Z398 72),Z1242,Z2174,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R Z616 u80 80),Z1420,(R Z2327 u125 125),Z3823⟩,⟨(R u82 Z909 82),(R u39 Z1751 39),Z2670,Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u48 Z2025 48),(R Z2963 u125 125)⟩,⟨(R u65 Z440 65),Z1282,Z2214,Z3447⟩,⟨Z653,Z1455,(R (R Z2379 u112 112) u126 126),Z3936⟩,⟨Z949,(R u34 Z1800 34),Z2707,Z4083⟩⟩,⟨⟨(R u65 Z225 65),Z1156,Z2093,(R Z3017 u126 126)⟩,⟨Z518,(R u82 Z1331 82),(R u48 Z2240 48),Z3525⟩,⟨(R Z719 u80 80),Z1502,(R u34 (R u18 Z2551 18) 34),(R Z3975 u79 79)⟩,⟨(R u18 Z974 18),Z1852,(R u62 Z2755 62),Z4148⟩⟩,⟨⟨(R u72 Z289 72),Z1197,(R u34 Z2125 34),(R Z3118 u123 123)⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),Z2294,Z3651⟩,⟨(R u48 (R u16 Z796 16) 48),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2624,Z4010⟩,⟨Z1025,Z1905,Z2872,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1072,(R u39 Z1965 39),Z2932⟩,⟨(R (R u72 Z403 72) u80 80),Z1259,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3321⟩,⟨Z631,Z1429,(R u48 Z2331 48),Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1764 39),Z2679,Z4061⟩⟩,⟨⟨Z175,(R u82 Z1119 82),(R (R Z2058 u103 103) u112 112),Z2968⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),(R Z2220 u123 123),Z3491⟩,⟨(R Z666 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 (R u16 Z2450 16) 48),Z3951⟩,⟨Z953,(R u34 Z1813 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4118⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),Z2100,Z3087⟩,⟨Z525,Z1341,Z2253,Z3553⟩,⟨(R Z723 u80 80),(R u62 Z1510 62),(R u98 (R u82 Z2577 82) 98),(R Z3979 u79 79)⟩,⟨(R u82 Z997 82),(R u39 Z1867 39),(R u62 Z2768 62),Z4154⟩⟩,⟨⟨(R u39 Z316 39),(R Z1208 u8 8),(R u98 Z2145 98),(R Z3122 u123 123)⟩,⟨(R Z560 u79 79),Z1394,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3704⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),(R Z4019 u96 96)⟩,⟨Z1038,(R u34 Z1916 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1081 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z417 1),Z1265,Z2198,Z3327⟩,⟨Z637,(R Z1441 u96 96),(R u62 Z2339 62),Z3921⟩,⟨Z926,Z1780,Z2690,(R Z4069 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1129,Z2070,(R u62 Z2977 62)⟩,⟨Z455,(R u18 Z1306 18),(R u48 Z2224 48),Z3498⟩,⟨Z671,Z1490,Z2499,(R Z3964 u79 79)⟩,⟨Z963,(R u98 Z1829 98),Z2736,Z4127⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1180 u95 95) u119 119),Z2109,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z531,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2265,Z3585⟩,⟨Z735,Z1534,Z2594,(R Z3988 u96 96)⟩,⟨(R u82 Z1007 82),Z1886,Z2783,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1215,(R u98 Z2154 98),(R u62 Z3197 62)⟩,⟨Z595,Z1400,Z2313,Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),Z2647,Z4039⟩,⟨Z1048,(R u98 Z1936 98),Z2900,Z1048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

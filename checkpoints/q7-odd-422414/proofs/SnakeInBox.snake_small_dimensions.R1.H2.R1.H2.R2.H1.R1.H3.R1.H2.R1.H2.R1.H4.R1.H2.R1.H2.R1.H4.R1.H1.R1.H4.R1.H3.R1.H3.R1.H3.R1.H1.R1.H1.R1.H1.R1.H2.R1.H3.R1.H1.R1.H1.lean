import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2521448 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816619602099) (lf 66526963769369) (lf 3506487)) (node (lf 1187857) (lf 1126003273486450858) (lf 12987084341976450695256) (lf 3482023)) (node (lf 12416393353) (lf 1663051) (lf 13429788193594314162220) (lf 136351656640566)) (node (lf 1384489) (lf 114912858284177) (lf 16846250171) (lf 1384489))) (node (node (lf 10134610055) (lf 16443154581) (lf 8265118743802991411352) (lf 3359055)) (node (lf 10403094675) (lf 139100905971869) (lf 1612345848116297766) (lf 3187075)) (node (lf 102814874558611) (lf 6241755211) (lf 13577380161132188991568) (lf 126457662455886)) (node (lf 58827831877675) (lf 5839151123) (lf 1139548161054703836) (lf 58827831877675))) (node (node (lf 2885902347) (lf 1515577) (lf 6510321693) (lf 3490139)) (node (lf 954862087519248530) (lf 47834057990151) (lf 136905372803303) (lf 1179664)) (node (lf 1826967) (lf 12322848423588720623686) (lf 203417436438578) (lf 128658296356966)) (node (lf 7315365933) (lf 14564368533) (lf 8657969249) (lf 7315365933))) (node (node (lf 112711552966797) (lf 1116994424628641944) (lf 1826911) (lf 3309929)) (node (lf 14429642899) (lf 1646665) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 12081004712) (lf 44535523155985) (lf 2039929) (lf 12081004712)) (node (lf 1450033) (lf 999917878962176150) (lf 3522845) (lf 1450033)))) (node (node (node (lf 9799024774) (lf 102266662445202) (lf 123709622509769) (lf 3440955)) (node (lf 10035389090457605750792) (lf 1126002723126591642) (lf 15101305041) (lf 3391859)) (node (lf 1269787) (lf 58829174300683) (lf 139104127639757) (lf 126456320278586)) (node (lf 12416524455) (lf 132506252353741) (lf 14020102025498824900700) (lf 12416524455))) (node (node (lf 13355901063) (lf 11437260579666835947558) (lf 9150593986187708924056) (lf 3490127)) (node (lf 12013723795) (lf 4228341815) (lf 127558852821190) (lf 3441021)) (node (lf 837755303000948874) (lf 7315628109) (lf 13577380161131920359472) (lf 138552290541646)) (node (lf 58827831861259) (lf 14228807826) (lf 1139544861982818492) (lf 58827831861259))) (node (node (lf 10403045515) (lf 66524279136297) (lf 68725987057693) (lf 3408225)) (node (lf 47830433718279) (lf 118211393167559) (lf 136904835915945) (lf 128652524994576)) (node (lf 1286289) (lf 114912858300615) (lf 8121131093) (lf 136355146301546)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3293443) (lf 15906218155))) (node (node (lf 1140973579) (lf 11584834534455804051482) (lf 778327) (lf 3441003)) (node (lf 14429905047) (lf 7047159881) (lf 138004616011979) (lf 117658213859356)) (node (lf 3691307015) (lf 53331750412305) (lf 13872528070710125199416) (lf 3691307015)) (node (lf 132503030800529) (lf 1777753) (lf 3309863) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 12416622771) (lf 136903762043033) (lf 3350935)) (node (lf 11879456911) (lf 68723570860077) (lf 7181492323) (lf 3539315)) (node (lf 1946378251) (lf 113813212455051) (lf 132507057627309) (lf 1835104)) (node (lf 15637815465) (lf 132506252353681) (lf 139105067245789) (lf 15637815465))) (node (node (lf 900803498022609030) (lf 101717107957927) (lf 1558297154291384394) (lf 3424599)) (node (lf 14161436819) (lf 1679561) (lf 127558852591782) (lf 3408255)) (node (lf 10478164980977407000588) (lf 13758980237) (lf 132506990739664) (lf 131955757547606)) (node (lf 102266125508746) (lf 6241853525) (lf 210015311609918) (lf 102266125508746))) (node (node (lf 13624369291) (lf 101717107875993) (lf 123709890863261) (lf 3539297)) (node (lf 100615582834835) (lf 127008023109831) (lf 1080992019110232232) (lf 100065759117336)) (node (lf 1843345) (lf 999913480378728646) (lf 13724936103172250435636) (lf 1843345)) (node (lf 15906349229) (lf 12617996333166656897046) (lf 3449251) (lf 15906349229))) (node (node (lf 5301723143) (lf 103916399648923) (lf 15101321423) (lf 3178861)) (node (lf 48929945346069) (lf 15638012103) (lf 1126029664987136202) (lf 138548935098396)) (node (lf 10847144912192706764806) (lf 62127843418129) (lf 136905641238713) (lf 10847144912192706764806)) (node (lf 1466419) (lf 66526963769431) (lf 3457327) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 136904298930377) (lf 3293509)) (node (lf 1812127763) (lf 139100906021045) (lf 1892455) (lf 3375481)) (node (lf 10404224881745549475850) (lf 128656552321162) (lf 1974385) (lf 2031736)) (node (lf 8560118009301034123400) (lf 5839167571) (lf 139104664527069) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 101167352135846) (lf 1810525) (lf 3359067)) (node (lf 99516339658901) (lf 1630279) (lf 62129454243881) (lf 3539327)) (node (lf 1269911) (lf 15906611405) (lf 7852417075) (lf 128657893703776)) (node (lf 1417261) (lf 16443416787) (lf 8658067569) (lf 1417261))) (node (node (lf 24740957921293) (lf 136901614182553) (lf 1008927826794610844) (lf 3408231)) (node (lf 14429659287) (lf 1035945575865450695) (lf 59930565173323) (lf 123155503644696)) (node (lf 160532187676712) (lf 999913480378695822) (lf 138555110105300) (lf 160532187676712)) (node (lf 1360113478563840014) (lf 119311441649815) (lf 3490065) (lf 1360113478563840014))) (node (node (lf 13892722831) (lf 102816351084699) (lf 1827023) (lf 3375473)) (node (lf 101715094462613) (lf 15638143177) (lf 1126029114627145898) (lf 123157516910646)) (node (lf 100066833784966) (lf 132505178595533) (lf 136905573990584) (lf 100066833784966)) (node (lf 3959873587) (lf 66526963769429) (lf 3359031) (lf 3959873587))))) (node (node (node (node (lf 1138823) (lf 100617462112403) (lf 123709622509781) (lf 3522871)) (node (lf 44531361898509) (lf 1126003273486450842) (lf 12987084341976450695248) (lf 3506545)) (node (lf 14564139161) (lf 5302231115) (lf 139104396091627) (lf 138550679928886)) (node (lf 7046766631) (lf 132506252353743) (lf 138555311341754) (lf 7046766631))) (node (node (lf 11208351879) (lf 9002857885867424759956) (lf 9150593986187843240088) (lf 3408207)) (node (lf 12013707411) (lf 139100905906333) (lf 1612345848116068390) (lf 3375485)) (node (lf 102814874558603) (lf 7315497035) (lf 13577380161132188991536) (lf 128656685744206)) (node (lf 3959775243) (lf 679955) (lf 1139548161054703804) (lf 3959775243))) (node (node (lf 9597722763) (lf 31339772813337) (lf 6241820701) (lf 3539291)) (node (lf 954862087519273109) (lf 56630151012359) (lf 132506789404873) (lf 113259361976336)) (node (lf 14966546575) (lf 12322848423588720623630) (lf 203416228479026) (lf 131956831289446)) (node (lf 11879686315) (lf 16443482325) (lf 3162371) (lf 11879686315))) (node (node (lf 774704907479523466) (lf 1116994424494424216) (lf 794719) (lf 3342697)) (node (lf 118209782145171) (lf 5436416071) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 1368103) (lf 53331750412361) (lf 66528306077785) (lf 1368103)) (node (lf 3288702993) (lf 972895731106496662) (lf 3178789) (lf 3288702993)))) (node (node (node (lf 1105927) (lf 1482805) (lf 136904298930391) (lf 3473723)) (node (lf 9731956877) (lf 1548349) (lf 15101272273) (lf 3424627)) (node (lf 32437539397651) (lf 7181262859) (lf 139104127639725) (lf 128655343566906)) (node (lf 11342766217) (lf 132505178579089) (lf 14020102025498824769596) (lf 11342766217))) (node (node (lf 13356032135) (lf 11437260579666835947542) (lf 6376104019) (lf 3539279)) (node (lf 14161207443) (lf 516155) (lf 127558852821158) (lf 3473789)) (node (lf 1286173) (lf 14027432139) (lf 132507057856721) (lf 123159664394326)) (node (lf 102815948431499) (lf 14363025554) (lf 1056863) (lf 102815948431499))) (node (node (lf 11476787339) (lf 66524279136281) (lf 139103322218709) (lf 3440993)) (node (lf 47832447000599) (lf 127007486189767) (lf 136905372803273) (lf 131951059927056)) (node (lf 1843357) (lf 114912858300559) (lf 8121131061) (lf 138554169589866)) (node (lf 12685025453) (lf 1761367) (lf 3326211) (lf 12685025453))) (node (node (lf 43431850270727) (lf 11584834534455803985946) (lf 778319) (lf 3457387)) (node (lf 118209782145159) (lf 5973286921) (lf 138004616011947) (lf 123155772080156)) (node (lf 6912663591) (lf 62127843434513) (lf 13872528070710125068344) (lf 6912663591)) (node (lf 97318323159184) (lf 53332287348821) (lf 3359023) (lf 97318323159184)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 136904298930389) (lf 3547567)) (node (lf 14026940559) (lf 68723570860061) (lf 194620672491619) (lf 3309941)) (node (lf 3959660571) (lf 129206509461643) (lf 1135039063399415980) (lf 1884262)) (node (lf 12416524425) (lf 8265082710607389065360) (lf 139105067180253) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 101717107957911) (lf 1558297154291384346) (lf 3473751)) (node (lf 7748434236364146507923) (lf 1745097) (lf 127008761233574) (lf 3441023)) (node (lf 10478164998020038606868) (lf 14832771277) (lf 132506990739632) (lf 136353804124246)) (node (lf 128655344107691) (lf 7852499029) (lf 2056415) (lf 128655344107691))) (node (node (lf 13624500363) (lf 136901614297257) (lf 139103322218653) (lf 3162467)) (node (lf 118207768879251) (lf 118211393151111) (lf 1117020816129196200) (lf 1245208)) (node (lf 10537345169) (lf 8191291231262545068174) (lf 139104933028053) (lf 10537345169)) (node (lf 2886000655) (lf 12617996333166656798742) (lf 3482023) (lf 2886000655))) (node (node (lf 9731956875) (lf 138001394393267) (lf 1843423) (lf 3244397)) (node (lf 48929945346057) (lf 13490512009) (lf 1126029664987136170) (lf 102266795671606)) (node (lf 100616656707719) (lf 62127843385361) (lf 136904835801273) (lf 100616656707719)) (node (lf 3691421747) (lf 53332287348761) (lf 3506479) (lf 3691421747)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 123709622395033) (lf 3342661)) (node (lf 3422740499) (lf 103916399599773) (lf 57731273482311) (lf 3408249)) (node (lf 10537361555) (lf 128656686538890) (lf 70926084186217) (lf 2064508)) (node (lf 1400875) (lf 696403) (lf 139104664527037) (lf 1400875))) (node (node (lf 2885787659) (lf 101167352135830) (lf 6510321749) (lf 3391835)) (node (lf 810733705035423890) (lf 47834058006599) (lf 66527500755017) (lf 83572547584016)) (node (lf 1269903) (lf 8707854109071898132620) (lf 6644457523) (lf 131956428636256)) (node (lf 3288703019) (lf 14295916693) (lf 8658067553) (lf 3288703019))) (node (node (lf 95117487743115) (lf 833265998702641304) (lf 1135030266232471708) (lf 3424615)) (node (lf 100615582834823) (lf 963883583378350214) (lf 59930565173291) (lf 126454038577176)) (node (lf 1417385) (lf 999912930287337614) (lf 138555110105268) (lf 1417385)) (node (lf 1360121175547920398) (lf 118211661586583) (lf 3522833) (lf 1360121175547920398))) (node (node (lf 13892706443) (lf 138001260109995) (lf 1843297) (lf 3408241)) (node (lf 12416393367) (lf 14564270217) (lf 1941613) (lf 126456051843126)) (node (lf 126455112851590) (lf 114912858316945) (lf 136904768684216) (lf 126455112851590)) (node (lf 3691405331) (lf 53332287332377) (lf 3408183) (lf 3691405331))))) (node (node (node (node (lf 1204359) (lf 102816619585683) (lf 136903762043093) (lf 3359035)) (node (lf 10035389073414974177288) (lf 1126003273486385306) (lf 12987084341976450662480) (lf 3539313)) (node (lf 119309428007049) (lf 7181295691) (lf 132507057873101) (lf 1523770)) (node (lf 7046832169) (lf 123709085573265) (lf 2072701) (lf 7046832169))) (node (node (lf 13355835527) (lf 1499191) (lf 9150562459341049888920) (lf 3440975)) (node (lf 14161191059) (lf 851282596235411612) (lf 1612345298024710182) (lf 3391869)) (node (lf 12550627475) (lf 6241787981) (lf 13577312604388730732592) (lf 131955220676686)) (node (lf 7181131819) (lf 118211795902611) (lf 1139548161054572732) (lf 7181131819))) (node (node (lf 11476770955) (lf 66524279136309) (lf 6241755165) (lf 3318163)) (node (lf 1237015) (lf 56630687883271) (lf 132506789404841) (lf 117657408552976)) (node (lf 122056126677134) (lf 12322848423588720590862) (lf 2007157) (lf 138553901154406)) (node (lf 12684992683) (lf 14832803989) (lf 3187075) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 1531963) (lf 6510338135) (lf 3359083)) (node (lf 12282159239) (lf 7047028807) (lf 1630361895557480490) (lf 1277980)) (node (lf 3691323431) (lf 44535523123217) (lf 70926621024345) (lf 3691323431)) (node (lf 7583703057) (lf 999917878962077846) (lf 3326245) (lf 7583703057)))) (node (node (node (lf 2617319431) (lf 3825639475) (lf 123709622509721) (lf 3506491)) (node (lf 97316511015053) (lf 33539064504349) (lf 1013431976714764496) (lf 3473779)) (node (lf 1946378259) (lf 12175328513094859710474) (lf 139104396091597) (lf 1687630)) (node (lf 15637749927) (lf 132506252353737) (lf 14020102025498287898684) (lf 15637749927))) (node (node (lf 7305658333200028598407) (lf 11437260579666835849238) (lf 6241804315) (lf 3359063)) (node (lf 12013756563) (lf 516151) (lf 1044962122311188646) (lf 3359103)) (node (lf 51129237069845) (lf 14832738507) (lf 132507057856689) (lf 126458199326806)) (node (lf 129205167038635) (lf 1744981) (lf 1056831) (lf 129205167038635))) (node (node (lf 13624270987) (lf 101717107974297) (lf 123709890928797) (lf 3490145)) (node (lf 47832446984199) (lf 113812943986823) (lf 136905372803241) (lf 136349106503696)) (node (lf 1253521) (lf 114912858267791) (lf 8389566549) (lf 136355548954736)) (node (lf 11879686285) (lf 48934106587207) (lf 3350935) (lf 11879686285))) (node (node (lf 5301739535) (lf 11584834533905444192282) (lf 6376054863) (lf 3506539)) (node (lf 7896026202252887867526) (lf 14027399367) (lf 130307900137643) (lf 128653330300956)) (node (lf 6912532487) (lf 62128917192781) (lf 13872528070709319761976) (lf 6912532487)) (node (lf 131953275011216) (lf 48934106603545) (lf 3408175) (lf 131953275011216)))) (node (node (node (lf 2617434119) (lf 12148170901) (lf 123709622493337) (lf 3178821)) (node (lf 7674638247921714299016) (lf 68723570810909) (lf 1884387) (lf 3342709)) (node (lf 3959644179) (lf 128656686547147) (lf 1080994218401956012) (lf 1917034)) (node (lf 15637881001) (lf 8855378520966094717072) (lf 139105067180221) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 101717107859607) (lf 1558297154291318810) (lf 3490135)) (node (lf 15944596496403) (lf 1745101) (lf 1908841) (lf 3473791)) (node (lf 10478164998020038606860) (lf 15906513101) (lf 132506990543024) (lf 138552827412566)) (node (lf 128654404575370) (lf 14564368595) (lf 2048222) (lf 128654404575370))) (node (node (lf 7453250302387237781643) (lf 136901614297241) (lf 139103053717661) (lf 3342691)) (node (lf 10268893319) (lf 127007486173319) (lf 1117024664621220008) (lf 113259898847256)) (node (lf 15100780697) (lf 936862535504150670) (lf 139104933028021) (lf 15100780697)) (node (lf 4228177935) (lf 12617996332616565440534) (lf 3547567) (lf 4228177935))) (node (node (lf 113809185431691) (lf 138001394393259) (lf 14967038159) (lf 3309933)) (node (lf 48932092846103) (lf 14564335817) (lf 1062978719843958954) (lf 1490998)) (node (lf 127005875314855) (lf 62128917192721) (lf 136905574121688) (lf 127005875314855)) (node (lf 3959857203) (lf 48934106505241) (lf 3522863) (lf 3959857203)))) (node (node (node (lf 11208302727) (lf 16443187381) (lf 136904298930329) (lf 3162439)) (node (lf 3422773267) (lf 139100906021037) (lf 57731273252903) (lf 3424633)) (node (lf 10537361547) (lf 1679437) (lf 62129722695729) (lf 117661569302606)) (node (lf 3959791659) (lf 5704933395) (lf 139104664395965) (lf 3959791659))) (node (node (lf 1812062219) (lf 101167352037526) (lf 6510321741) (lf 3440987)) (node (lf 954848893111279762) (lf 56630151028807) (lf 66527500754985) (lf 85771570872336)) (node (lf 1826971) (lf 1695823) (lf 203417436569682) (lf 136354475212896)) (node (lf 7315234859) (lf 14832836821) (lf 8658034801) (lf 7315234859))) (node (node (lf 112709673787531) (lf 1116994424628740264) (lf 1135030266232406172) (lf 3457383)) (node (lf 118209782161559) (lf 1035941177416278150) (lf 59930564976683) (lf 128653061865496)) (node (lf 1482921) (lf 1712209) (lf 136355885252788) (lf 1482921)) (node (lf 1360121175547887630) (lf 999917878962176198) (lf 3522841) (lf 1360121175547887630))) (node (node (lf 13892706439) (lf 138001260109979) (lf 106390194929471084095537232) (lf 3441009)) (node (lf 14563877015) (lf 15638012041) (lf 68727060930667) (lf 128655075131446)) (node (lf 1035927981128999046) (lf 123709085573321) (lf 16980599019) (lf 1035927981128999046)) (node (lf 3959840787) (lf 66526963769417) (lf 3424567) (lf 3959840787))))) (node (node (node (node (lf 1204363) (lf 100067639189650) (lf 119311441764505) (lf 3391803)) (node (lf 10035389090457605750796) (lf 9224218816401005428890) (lf 15101305049) (lf 3359091)) (node (lf 7969822186296669536392) (lf 5302214667) (lf 132507057873069) (lf 123157785346106)) (node (lf 11879653543) (lf 132505178595473) (lf 68727329366077) (lf 11879653543))) (node (node (lf 11208417415) (lf 31339772796951) (lf 9150593986187843141784) (lf 3457359)) (node (lf 10403111059) (lf 1135011022027194524) (lf 128108608413863) (lf 3416479)) (node (lf 12550627467) (lf 7315529805) (lf 13577380161132188794928) (lf 136353267253326)) (node (lf 7181000715) (lf 14363033811) (lf 1139548160517701820) (lf 7181000715))) (node (node (lf 13624254603) (lf 31339772715033) (lf 8389369885) (lf 3375457)) (node (lf 47830433718291) (lf 12027736546106405347334) (lf 136904835915977) (lf 126453501706256)) (node (lf 1286297) (lf 12322848423038629232654) (lf 8389599349) (lf 131957099724906)) (node (lf 11611234445) (lf 16443416725) (lf 3227907) (lf 11611234445))) (node (node (lf 1171471) (lf 11584834534455804051498) (lf 6510338127) (lf 3391851)) (node (lf 14429642887) (lf 4899528713) (lf 138004616012003) (lf 113260167282716)) (node (lf 6912548903) (lf 62128917192783) (lf 13872528070710125199448) (lf 6912548903)) (node (lf 132503030833297) (lf 999917328870719638) (lf 3162407) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 136903762043081) (lf 3522875)) (node (lf 9731956873) (lf 33539064438813) (lf 1859683) (lf 3506547)) (node (lf 32437539397643) (lf 129206509478091) (lf 139104396091565) (lf 1753174)) (node (lf 12416589993) (lf 132505178546321) (lf 139105067245805) (lf 12416589993))) (node (node (lf 756688309946753158) (lf 11437260579116744491030) (lf 6241738779) (lf 3408215)) (node (lf 14161240211) (lf 178126521466952) (lf 1044962122311188646) (lf 3383707)) (node (lf 51129237069837) (lf 15906480331) (lf 132506789224625) (lf 128657222615126)) (node (lf 129205167022219) (lf 7852433491) (lf 778303) (lf 129205167022219))) (node (node (lf 11476885643) (lf 136901614297269) (lf 139103322218701) (lf 3514795)) (node (lf 10268893331) (lf 127008023060679) (lf 132506789159081) (lf 138548129792016)) (node (lf 1843353) (lf 113813078204559) (lf 8389566517) (lf 138555109113976)) (node (lf 15906250925) (lf 12617996333166656897094) (lf 3416479) (lf 15906250925))) (node (node (lf 5301723147) (lf 103916399648939) (lf 15101321431) (lf 3539307)) (node (lf 1253401) (lf 14564270279) (lf 138004481728683) (lf 136349911810076)) (node (lf 56628540137479) (lf 53331750395921) (lf 136905641238745) (lf 56628540137479)) (node (lf 131953274978448) (lf 53332287348809) (lf 3440943) (lf 131953274978448)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 136903762026649) (lf 3227973)) (node (lf 1204243) (lf 103916399665309) (lf 1917155) (lf 3252619)) (node (lf 3959644171) (lf 113263389532298) (lf 1135037413930401964) (lf 1966192)) (node (lf 15637749897) (lf 1728595) (lf 139105067049149) (lf 15637749897))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 1558297153620230170) (lf 3539287)) (node (lf 29139004497941) (lf 14228750536) (lf 66528037642343) (lf 3506559)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 132506722107568) (lf 126458870415456)) (node (lf 1053944578930204810) (lf 14832804051) (lf 8658067577) (lf 1053944578930204810))) (node (node (lf 15944059559947) (lf 136901614280857) (lf 139103053652125) (lf 3359079)) (node (lf 12282175639) (lf 127008023044231) (lf 1925227) (lf 117657945423896)) (node (lf 123155772539024) (lf 999913480378728590) (lf 136905641074869) (lf 123155772539024)) (node (lf 1360121175547920422) (lf 122610110881943) (lf 3383707) (lf 1360121175547920422))) (node (node (lf 9731956871) (lf 138001394393243) (lf 1827031) (lf 3342701)) (node (lf 10330573028832560988180) (lf 15638077641) (lf 1126029664986939562) (lf 113261912113206)) (node (lf 127005875298439) (lf 123709085573325) (lf 136905574121656) (lf 127005875298439)) (node (lf 3557187603) (lf 66526426882073) (lf 3309875) (lf 3557187603)))) (node (node (node (lf 13355786375) (lf 16443220149) (lf 136903761928345) (lf 3162443)) (node (lf 10134659219) (lf 139100906021021) (lf 1612345848116297798) (lf 3449251)) (node (lf 12550643867) (lf 5436448843) (lf 70926084186193) (lf 123159127523406)) (node (lf 7181017131) (lf 712787) (lf 139104127525053) (lf 7181017131))) (node (node (lf 5033287691) (lf 100617260679318) (lf 8389402717) (lf 3473755)) (node (lf 954862087250813074) (lf 56630687948871) (lf 13282196226605859799080) (lf 100065222246416)) (node (lf 1237135) (lf 44535523139655) (lf 203417436569650) (lf 138553498501216)) (node (lf 7315267629) (lf 16443449557) (lf 8658034785) (lf 7315267629))) (node (node (lf 112711552835723) (lf 1116994424628740248) (lf 1135028616360984732) (lf 3506535)) (node (lf 12282159251) (lf 1035945575462789254) (lf 1630362445917470794) (lf 131951596797976)) (node (lf 1482925) (lf 53331750412365) (lf 138554908508340) (lf 1482925)) (node (lf 1360121175145234446) (lf 8191327264458147414166) (lf 3244315) (lf 1360121175145234446))) (node (node (lf 927820697673220230) (lf 846779546229620890) (lf 12986944728738600517712) (lf 3457393)) (node (lf 12416393365) (lf 8560262142083443769480) (lf 13429734148749316948012) (lf 131953610063926)) (node (lf 126456052375686) (lf 132505178595529) (lf 16980598971) (lf 126456052375686)) (node (lf 11289668611578937106450) (lf 53332287234073) (lf 3473719) (lf 11289668611578937106450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd023a8c1e50d81 0xada3a9c36708ce 0xbb41ab475585ea 0xae41ee475786b6) (w 0x1d6e3a885288eb3 0x17ba3aec6af0cad 0x100436f475f8d3e 0x1a7236fc74d0e76)) (q (w 0x1abc2f5473b8d3e 0x1d3634f864a8bd7 0x15ac24287618d3a 0x175c35685b08ec7) (w 0x1d9e35786988ecb 0x191c3b4c6af0d59 0x1db6242876b8b62 0x19723b7c6af0c09))) (q (q (w 0x1dce25287718ba6 0x1a623bac1890475 0x1d9c2fc47698ed2 0x1dde0c684d48ecf) (w 0x1d523bcc02106b1 0x1df61ac877b8656 0xb4c15b83110011 0x1abc33c477f8592)) (q (w 0xada356c6ad0f03 0x15aa1bdc37b0702 0x193c2ec43818ec2 0x75a3c1c6830bb3) (w 0x17ac33c478582d6 0x1e2635b85b08f0f 0x12123c5c0c50475 0x1df41ad478d86ea)))) (q (q (q (w 0x1d6e25b875a8efb 0x1ba23c7c1a503b5 0x100436b8441028e 0x1ba6242848307e2) (w 0x14ca3c8c0e90289 0x195a3c9c537066a 0x7242d147958f02 0x140c2984797838a)) (q (w 0x1e6e26085328f33 0x1c123bdc3b50ef5 0x19323cec71b053e 0x1a04313479f8c9e) (w 0x18a632786288c4f 0x17442fe47a18be6 0x1e9635786388f47 0x1a9c30347a78c8e))) (q (q (w 0x1eae3d286a28f53 0x179415785cd0c35 0x1ebe16883508f5b 0xada359c6b30b61) (w 0x17c23d8c44f0896 0xddc15b47b38ba6 0x8b23dbc70d0f6b 0x1a7c31847678ece)) (q (w 0x18b6357862c8f73 0x1a0435a47bb8d32 0x7742f8c5b10be2 0x17d62ea85f48f7b) (w 0x191a3dfc7b90c49 0x1a9c35247c18c5a 0x1f1620885788f87 0x16d23e3c615055d))))) (q (q (q (q (w 0x17342f247c988e6 0x1a242a045cd82b2 0x15fc2da45e58b9e 0x1f362f586468f97) (w 0x1c343e7c07b0011 0x1f4e15686f48fa3 0x49c3eac1250011 0x9a43d485fa8faf)) (q (w 0x9a23ecc1f9045e 0x11c42da47db83f2 0x1f7e35786208fbb 0x18ea3f0c3450c8e) (w 0x1f8e317863b8d4e 0x16dc38c47e58866 0xadc1c4848c8fcf 0x15ec2a984cb0f62))) (q (q (w 0x196c25147e98af2 0x1fb61cf84328fd7 0x1faa3f7c5bd0e31 0x16fc38c47eb8ba2) (w 0x1dc431947f18e22 0x1d7c2fe47f38946 0x1fd62ca85b48ebf 0x1ce23fbc4690e1d)) (q (w 0x85406047f98922 0x115c1518136842b 0x101c1d283e08ff7 0x14cc17b84d2880f) (w 0x193c35b47fd8a6a 0x344102823a8d6f 0xbd417c85368fff 0x19fe2e9867e9003)))) (q (q (q (w 0x200e02884f7092d 0x1bae37584470e7d 0x20160e281d109ed 0x174434e85470ad5) (w 0x19963578664900f 0x97a404c2d506b1 0x148a12fc26102ba 0x1a7c34542618f0e)) (q (w 0x1a1a406c6091017 0x13ec29946af8d5e 0x20462a3858a901f 0x7aa409c0050251) (w 0x1abc33c4815831e 0x1a2435385fa902f 0x66c0f882809033 0x207634c856c9037))) (q (q (w 0x1a742c585d10d51 0x39c07080088d53 0x84410c8282903f 0x1f6614987d89043) (w 0x6940ef875f0451 0x170a411c5af03f2 0x42f188258d42 0x67c0d3882782b2)) (q (w 0x20ae2a4856a9053 0x1a22416c4010ad5 0x1abc34c482f8d4e 0x20ce0f085349063) (w 0x196241ac1a503bd 0x2344c6890d4e 0xb7a2e1c5c50b86 0x1f0c33d45c585da)))))) (q (q (q (q (q (w 0x20de01483588cf7 0xd5a41cc5470a81 0x17b22e2c35b0b8a 0x8aa303c6070d4e) (w 0xdfc15b483b83f2 0x16bc0fc826c907b 0x17562ea860e907f 0x512307c24b1059)) (q (w 0x5ac252482d818a 0x1dbe3b786a29083 0x772421c5d30bfd 0x79429447878f0e) (w 0x12dc2b6484586ea 0x211e28184f28adb 0x1682310c7810c41 0xefc2ae47818a06))) (q (q (w 0x208e0b588229093 0x212e21c85450b49 0x182c426c6810cd5 0x168241fc83f09ca) (w 0x1972427c5a7043e 0x69427148439086 0x199e353866690a3 0x1a7c33448538bf6)) (q (w 0x14f426f868b8d16 0x215e34584e490ab 0x14c242cc5d504cd 0x1e40ab485b8986) (w 0x217e1e185a690bb 0x123230fc6a10c3d 0x14dc38b48618706 0x15b62d5856c90c7)))) (q (q (q (w 0x15d2432c4fd0b19 0x14a438c8867896a 0x14c438b48698eb6 0x21b6125871890d7) (w 0x2cc10d83c10185 0x160c0da827e90df 0x98c057815f0432 0x8ec1f3830f0312)) (q (w 0x100c20480e3056e 0x16d4004840d0816 0xd2c1a7804d091a 0xb2420182b690e3) (w 0x512439c3e707c2 0x1f5c2c1487588c2 0x100c2da82b7061e 0x2bc1f383e10592))) (q (q (w 0x21c443a80510012 0x21c63fb80e908c2 0xf8443bc2ef05b9 0x11ac386487987ce) (w 0x21d41a783e690f7 0x21f623080ad0162 0x243e8805110e9 0xcf4074887110fa)) (q (w 0xf92438c7f710f6 0xf9243ac4090592 0xed41db848d0692 0x21fe43a8873056e) (w 0x98c10c821d0b51 0x102c43e823b0312 0x12344388009081a 0xddc196832f0622))))) (q (q (q (q (w 0x21ec074846110fe 0x21c63fb84630e22 0xf9c1da80050751 0x1fdc230802b07ca) (w 0x21c64388881804e 0x149a441c4630e21 0x121c1f0488589fa 0x1a7e34f865a910f)) (q (w 0x12dc27d826103b9 0x18c38b833b0ea2 0x56c0c3818d0f26 0x1e40a5848702f6) (w 0x16ac0a2806700f6 0x220443881630b5e 0xb44389887306ee 0x1c64235870d07ce))) (q (q (w 0x118407483e10816 0x98623187110fee 0x2b43bac77502f5 0x9841ab80e90fa2) (w 0xf9c43982d106ee 0x1c34440887108c2 0x1c443fb80e908d6 0x82411d426188c6)) (q (w 0x22260bd815d0312 0x220413080af0fae 0xd6a445c7f701d2 0x2bc3e8888b05a2) (w 0x220443887f708c2 0x222e130846b0e1a 0x8ec0c487af02f5 0x1f441d280b10f6e)))) (q (q (q (w 0x21d4130888b028a 0x118407484630e22 0x1c3444088710fee 0xdf43db426188d6) (w 0xa4c37247b78e1a 0x12dc3b3856890e3 0xf2438c85450496 0x6240c680bb0af6)) (q (w 0x1b4c389817d02ba 0x52c06280e105a2 0x118443983dd029e 0x1bd40b185af0b56) (w 0x12243fb840304c2 0xcf43db83830e2e 0xac1ef417d86ee 0x1edc201817d004e))) (q (q (w 0x5f619e87f708c2 0x1d9e013802b07cd 0x220a440c3bd056d 0x9840bf417d82fa) (w 0x11843fb817d0f5e 0x8c01583529117 0x21ec230817d1116 0x1ebc03e817e82fb)) (q (w 0x11ac38687b706ae 0x222e13087f708c2 0x1f46386807d0fa1 0xac446c2d102fd) (w 0x11ac38687d106b6 0x1fdc230888b074a 0x5f6441817d04c2 0xac130888d0fed))))))) (q (q (q (q (q (q (w 0x151c2ba87189117 0x222c43d488d8a8a 0xc3c24b84a89117 0xf9c0c683a5056e) (w 0x11ac386881f02f2 0x24445826108c2 0x223e3fb817d009a 0xc5c388881f10e9)) (q (w 0x5f43fb846108c6 0x5f4026888f0562 0xf7a447c26102fe 0xd643db83a50806) (w 0x11ac231870d0e22 0x222c3fb8461103e 0x5e2447c009111e 0x125c2548891831a))) (q (q (w 0x222c130831302fe 0x11ac386817d111e 0x1d9c3bd83e484c3 0x222c0be87f708c2) (w 0x148a0bec261004e 0x1dee0eb84a109b6 0x222c230817d06b1 0x5f643d82610046)) (q (w 0x14c429a819109a5 0x222e1f3870e84c3 0x11840948469015e 0x14418c488f80a2) (w 0x1bd4248883e9127 0x1c3c1688713047e 0x5f40948469015a 0x1c1402881090602)))) (q (q (q (w 0x14438a888f0636 0x223e187887a907f 0x22562018409056d 0x1c4244bc051062d) (w 0x11a4231870f10fe 0x223e230888f112e 0x223c38a81a5107d 0x8f437a483f8e0a)) (q (w 0xc6a44bc2410496 0xb4c1f3489980a2 0x118c0a587109137 0x4943bf8358913b) (w 0x11a415a832b0e1e 0x227441f88990632 0x20fe0288461111e 0x512447c419056d))) (q (q (w 0x16d241fc461107e 0x20c42b5489988c2 0x15fc38d85470a7a 0x1c4c24888230e0a) (w 0x8fc24b86f50966 0xf9c43e8897072e 0x102c36987191132 0x123438a814f07d2)) (q (w 0x16ac230832d061e 0xd2c1a7806702fa 0xcf43e884690e1e 0x11a4387887f107e) (w 0x22541ef434b88c2 0x20c627d883287bf 0x98a1a5c34b1105 0x8fc37a483f82b6))))) (q (q (q (q (w 0x21f62a081f103f2 0x21ea435c4fb10d5 0x694382434b8696 0x21fe27b871490f7) (w 0x1f441d287b706a1 0x1c3c231871106b6 0x1c34230834b08d2 0xddc1a8489988d6)) (q (w 0x1c3c388889907be 0x11ac23484630e1a 0xada1efc34b08c2 0x12dc4354899876e) (w 0x1a8c2b48589096a 0x157a435c5ab0d32 0x22762ba857b043a 0x1a8c2eb868710f9))) (q (q (w 0x5f42d582930b16 0x134c29987168d0f 0x1c540ad81cd09fa 0x1c1419d858100c6) (w 0x162c2c4829309f6 0x15ac34d85cf0d4a 0x151c38c86e50b56 0x11ac38687af088e)) (q (w 0x1b9423084690e1e 0x1a642b645cf8e32 0x181429b85d70e2e 0x98c136818f032a) (w 0x8fc11e820303e2 0x44c0d288230dea 0x15fc2be87050e2a 0x1f442da85cf0e36)))) (q (q (q (w 0x1c4c2d7806700f6 0x1c3c235870d0f5e 0x1b94230834b08d2 0x5f43698719112e) (w 0xfa444a840b06ae 0x12340a5814f02a2 0x1c3c235870d10ea 0x15b6230834b08d2)) (q (w 0x7840f285350e2d 0x160434387048b9f 0x124425a8715111a 0x174432d84a50946) (w 0xce42e781dd0bde 0x1b941cb83b7056e 0x16bc243814b07c2 0xd2c3d787130572))) (q (q (w 0x21d43d8871b0872 0x16d403c86c100ce 0x1184234870f0ada 0x173e1ef846b0e1a) (w 0x1bd411f80b1110d 0x5f43e885cf02d6 0x11ac38687af0e26 0x11841a584690e1e)) (q (w 0x11ac38683570ada 0x1c121a5c34b08c2 0xfdc2b5456d8506 0x7b2302c5470b9f) (w 0x21a20f6c1ef02b6 0x6620f7c7510b56 0x8a42518241096a 0x8fc37a81f902d6)))))) (q (q (q (q (q (w 0x5f42d7815d0412 0x66638283df0572 0x151c38a857d0e35 0x225c24f85690922) (w 0x13442ba8719096e 0x17e432b869d0332 0x19e433e85d70ba2 0x16d4369803103de)) (q (w 0xae42d58461029e 0x1c4c38b82ed06ba 0x5f41ef81ed0fae 0x5141a58383070a) (w 0x100c43983a50772 0x1edc23082d105a6 0x1c341bb83df069a 0x220c23587f70696))) (q (q (w 0x1c4c24887148063 0x7be2bc87188333 0x13f429e88170a4d 0x12321a5c5ab111a) (w 0xf7e231871108c2 0x17e42eb854710d5 0x3142d7824b045a 0x8b232dc16b0062)) (q (w 0x90433ec4a31086 0x1c642ba8579096a 0x1dfc1e1816b0cb6 0x1bd406285af06ae) (w 0x10e406c86d301d2 0x118401880e10fa2 0x1c6c16887130572 0x11ac38682c90f62)))) (q (q (q (w 0x196e1ef84630e22 0x12d4343c5450ae9 0x1a8c29185890d3b 0x15ea3bfc5ab0cf2) (w 0x8b42518241096a 0x1dfc2eb85f90cae 0x19743bd46578b5e 0x17442e986790bde)) (q (w 0x17e42fe85ff0bae 0x16ac12584b7045a 0xea22e8c16b0b5e 0xf7c32d83dd076e) (w 0xf7e01880e108c2 0xf6444a831106a5 0x1c44386846107be 0x11ac3e8881f08c6))) (q (q (w 0x13421a9c03101c2 0xf7e2ba8579032a 0x12cc38985d10e32 0xc4c38a84970ea2) (w 0xdf401880c502fa 0xd6c1c18717070a 0x207c23083dd0772 0x3a437a80e10fa2)) (q (w 0x100c01880d90da6 0x11ac38683530f6e 0x128a0bec4630e22 0x16ae2d585290f2a) (w 0x13f432b842b0695 0x15d42a9871b0922 0xc406285ab096a 0xd2e38b875102d6))))) (q (q (q (q (w 0xd2c38c81e50ba1 0xd743698031018a 0x1c5c1c286c10f6e 0x1c44235870d0706) (w 0x44c3ec434b88c6 0x52c2c086e50e0a 0x15d42a9871b0b6a 0x16ac25a84b70e32)) (q (w 0xd2c38a875102d6 0x5f415c82d10e26 0xe141c184030e2e 0x1bd41a9835d0f6e) (w 0x1c3438880e901b2 0x16bc230846b08c6 0x138a018c031018a 0xc43fb417d909a))) (q (q (w 0xd2e1be87b48063 0x13c21a9c38306a1 0x6240bd442b8b02 0x17463ba823e8b57) (w 0x174e2eb86a30b19 0xabc00088250c29 0x17be1c682b68baf 0xf942fcc3b50751)) (q (w 0x9430ac3e70bfb 0x196e3d681588caf 0x1c6a32ec3bf0b41 0xbbc16d477b8b76) (w 0x116c15a845c8eff 0x1176327868288b7 0x1a0e2ba81950af1 0x1e561f382ef07c1)))) (q (q (q (w 0x15aa101c2030475 0x151c3b4c5b10ed2 0x1ed63b584808f5b 0x10c43ecc63b0d61) (w 0x16ec21f87f78b62 0xc1c2eb481788c6 0xbb425843038606 0x102c1f0481f85ee)) (q (w 0x209619c85169047 0x174e21885d30c71 0x18e61ed83d90791 0xd21a9c47106a5) (w 0x64c00fc01f05e6 0x21a6260853685e7 0x1f061e987c10909 0xe661d083990bad))) (q (q (w 0xe8620d8415056d 0x17ba20ac413111d 0x73c412441b8712 0x18fa2f7c5370a62) (w 0x1394218866b0d02 0xada340c3050cd7 0x21ae40085330a22 0x21f623a82d107cd)) (q (w 0xd5a441c43f0869 0x1202443c0510092 0x1a3a447c4330f4e 0x225e320853d0c9e) (w 0x1426187850909e1 0x120222ec45d0c99 0x1ed2318c6310e9a 0x1314255464d8882)))))))) (q (q (q (q (q (q (q (w 0x61c0bd474d82ea 0x16c435b8634913f 0x228635885b08d6f 0x1ac2451c43f0f69) (w 0x1a962d886a50d4e 0x15d230dc61b055d 0x193c31a46a78a56 0x1ac62ea86b88c6b)) (q (w 0x180a452c5b104da 0x8ac35c86038c26 0x32c125822b8b62 0xf7401483e0914f) (w 0xd5c01283509153 0x22b614982689157 0xf72457c3831155 0xb7a458c8a905ba))) (q (q (w 0xd52459c3511156 0x123245ac47505be 0x9c0bd48b78816 0x120a45cc2390476) (w 0xcd424648bb8f4e 0x1ab42d848bd8672 0x22fe25b849e8d5b 0x8ea460c18f0479)) (q (w 0x6242bd48c38156 0x12aa462c4c90956 0x232626488c782ea 0xb6a30bc617055d) (w 0x232e25484ab0056 0x12ca466c2d50965 0x14823bbc4a90eee 0x13042ba48cf896a)))) (q (q (q (w 0x234e18788b291a3 0xaba46ac2b70696 0x60c25f42af8c32 0x22c230cc49f094a) (w 0x1f8424248d78816 0x190632786408fc3 0x4da327c6b10b61 0x14c18b46b180ca)) (q (w 0x159a46cc4f309e2 0x193c13448db8d36 0x16c43ec84328c9f 0x237615f83408fb3) (w 0x21823a9c2bf0ea5 0xb441ee486188e2 0x2386260853091bf 0x8e2471c2b90689))) (q (q (w 0x852472c23b004e 0x11d43d742158146 0x22de23788b68f5f 0x1fea203c0d3080d) (w 0x11d444d406180c2 0x21d623788748ff7 0x22ba307c5bf0c1d 0x118c441489b88e2)) (q (w 0x1e362e0878c9107 0x1ba2457c4770289 0x11943e046e988c6 0x228e23188a28f83) (w 0x2447c463111d 0x172c00045c98b92 0x62e380008b97 0x16c20acc5e302b1))))) (q (q (q (q (w 0x1ad42d845c78d72 0x176e30985da8b63 0x17822eec6130bb9 0x1a8432945e18c26) (w 0x184e350861c8bc7 0x22f3c6a10bcd 0x1a5c30b40018d2e 0x172632285c88c2f)) (q (w 0x172a157c645055d 0x16fc37445cb8c22 0x18762de875a8c23 0x21ca322c04f1005) (w 0x16ec451465388de 0x1a8618288dc8d2f 0x14da35ac63b0c45 0x145c0e7815b09a6))) (q (q (w 0x22b235cc26109a7 0x8c11f46e98226 0x200e19c85348eb7 0x12ee25d84bd0cb5) (w 0x21ce00280ab0ba1 0xa2414181c50369 0x22b600380af1147 0x17da46ec6ad0a4d)) (q (w 0x1efc1a348e78b92 0x23ae286826091d3 0xd641a8804d0631 0x14dc0e7851691db) (w 0x74428a48ef8a62 0x47c14148f18b4a 0x39406f800891e7 0x23de02581b491eb)))) (q (q (q (w 0x2246ec4fd11b9 0x8e247cc0e301d6 0xb5c1f348fb830e 0x14f4405862485af) (w 0x23fe35a843091fb 0xf423d5c7ab0865 0x10ca480c4330fc6 0xf52481c68f0c82)) (q (w 0x81a482c2b9018a 0x241e1428281024a 0x127c21886410cbd 0x162a484c305057e) (w 0x1eae14981130f56 0x10c429e84d90b11 0x189c1a344d98f86 0x243616f83589217))) (q (q (w 0xc64487c04d0006 0x10ca489c8b31223 0x24562c586e90a72 0x1e2a48bc0cb07a1) (w 0x1aa42b5478b83e2 0x246615d83028d53 0x198a330c2af0cc1 0x140c46c491b8b96)) (q (w 0x13fc1578674923b 0x213431941c18382 0xafc24883cf09be 0x2432157c39f060a) (w 0x1eaa27fc00300f6 0x31c1814675888e 0x243627e85208f57 0x168248fc21902c1)))))) (q (q (q (q (q (w 0x24862a988f191e2 0xf82491c4c11195 0x44c48a4925872e 0x2c44394915888e) (w 0x169a494c3a9124f 0x87c2ae492b843e 0x24be239848c925b 0x10c2498c80b0c79)) (q (w 0x12d42984897912e 0x1fde18287f69267 0x24b62d0892d0b4d 0x16d249ac32d09e1) (w 0x3641f0493788ee 0x115c15b493988ee 0x173433b493b88aa 0x19761de865c8cef))) (q (q (w 0x2ac1d4493d925a 0x12a249fc3e507ba 0x123c29f49418986 0x25162c085b49287) (w 0x12a24a3c4930a7d 0xbb42984949859e 0xbdc299494b85e2 0x3c1a3494d8a6a)) (q (w 0xd02007c2c107a6 0x7fa190c3250642 0x3ac16b4325844e 0xb5e2e6866281d7) (w 0x12aa10ac215020d 0x6d21e9c4b305e2 0x127a4a7c289053a 0x84c10349339266)))) (q (q (q (w 0xa244a9c28512a3 0x255e4a583dc92ab 0x256617a82f90f31 0xa124abc50312ae) (w 0xf3a091c1af0246 0x2c4456495b857e 0x25760d68284915b 0x257e15982ed127d)) (q (w 0x258615982cf127d 0x130e15884c311dd 0x120a4b1c29d02c1 0xac0bc49658ed6) (w 0x8224b3c4ab0952 0x25a611f823d0422 0xf924b5c0e502ee 0x15e24b6c2cf081e))) (q (q (w 0x19c471496f87d2 0x15da471c14507ca 0x132c15b49718482 0x103c20282b692e7) (w 0x25de26384a892eb 0x232a4a4c4c71291 0xada4bcc4a905de 0x227220bc41f082e)) (q (w 0x1304468897b8786 0xef4199875492fb 0xacc265889c8eab 0x2606282853092ff) (w 0x260e28588050b4d 0x26162aa824f0aed 0x261e285829d0b4d 0x26262aa82990b49))))) (q (q (q (q (w 0x262e14280ad040d 0x2636359880b0a79 0x120a4c7c4b50951 0x81411f499186ce) (w 0xa0a4cac0e31327 0x157a4cbc2970402 0x10fc4b24999843e 0x142c15185a69337)) (q (w 0x15f42da499d8afa 0x26861298160933f 0x13244d1c2530af5 0x14cc0c7857a934b) (w 0x5824d3c503099a 0x70c0f549a98aaa 0xcac19688b69357 0x13440ae855e935b))) (q (q (w 0xa84151816089a3 0x26c623b83dc935f 0x256a4d9c4731179 0x106c4c0495b873e) (w 0x1ade35b895a9303 0x259a4dac4430bad 0x9542bc49b7918a 0x24361b3890c9373)) (q (w 0x168a4ddc8050509 0x8644b149bd8a1e 0x24561498914937f 0x22ca4e0c2d10951) (w 0x127a4e1c35105de 0x271e15c89c58922 0xf924e4c5570af1 0xf7a3bcc2d30ef2)))) (q (q (q (w 0x273615b89cb8aa6 0xada4e5c2b31395 0x187c18649cf8772 0x1254278430d8f8e) (w 0x1334260817a8c3f 0x150c107855093a3 0x154c15b49d38a7a 0x245e1f9891693ab)) (q (w 0x172a490c921056d 0x7cc29f49d783f6 0x5c163454f8a9e 0x1e02163c3d1079e) (w 0xb2449f49d98afa 0x12c1ab49db8566 0x277e074887c93bb 0x11623b0c7610901))) (q (q (w 0x8c0bc49e18566 0x2206196888093c7 0x27963c486410869 0xf824f3c31306ad) (w 0xcbc29849e981c6 0xde426087af13d7 0x27be187835093db 0x234a41ec3791079)) (q (w 0x197415b48d38562 0x14da32ec50312b2 0xcbc26949f1831e 0x27ae4f588ee89a7) (w 0x2262269c4d304c1 0x131c2ba4899865a 0x27d61f8848493e7 0x237a466c1771199))))))) (q (q (q (q (q (q (w 0xb4423a83e50156 0x12a417c877693ef 0x27ee31a868e93f3 0x1e44fec47906b1) (w 0x280603c835693ff 0x24b615a850d1259 0x25da501c50f02c1 0xcd415b49778596)) (q (w 0x281e15a8514940b 0xdd43c6845d0a51 0x282e1cf83d09413 0x10c2506c39f079d) (w 0x1f8c1ea4a0f873e 0x284e1cf8a118862 0xac4177895911d9 0x28562cc857492b3))) (q (q (w 0x15da50bc5550af1 0xf0c15b4a19877e 0x16843aa85749437 0xc1447f86a0943b) (w 0x2886314866c943f 0x14c2511c5d504d5 0x127a512c2b70672 0x130425448439086)) (q (w 0x28a61bb8414944f 0x14c2515c5c90d25 0x14342d08a2d8ade 0x28c61df855e945f) (w 0x8e411e80df0411 0x16b42a386a89467 0x19619880648d53 0x22198c1130865)))) (q (q (q (w 0xa4c2c64a358156 0xf941da877c8b1b 0xa2251bc7fb05a6 0x151c3804a39835e) (w 0x114422682b68e03 0x65c2bd444d891a 0x223a0cbc01f05e6 0x123c4c742f38882)) (q (w 0x263e14f828488a3 0x1f96506839f0fc9 0x105251dc57f0b4d 0x10c251ec4131302) (w 0x256a3d3c4810f4e 0xf3a474c2bf11d2 0x109a3f1c4370fc6 0x282a211c4230566))) (q (q (w 0xa02213c7890c6a 0x14d251fc285015a 0x125c2594a418396 0x4140c980369487) (w 0x24ce3b88932820b 0x18a522c69f0941 0x25ec2ba4063839a 0x227426883de92f7)) (q (w 0x1346344853c87bf 0x90429e88190459 0x1a262ba857b0a8a 0xa9a40cc32b0725) (w 0x8dc1444a478426 0x292e05480089493 0x12ca526c52f0ae9 0x8a2448c4a91122))))) (q (q (q (q (w 0x181c1354a4f83f2 0x1fec1da83e48c0f 0x123c27242d385a6 0x294e16884b294a3) (w 0x25a252ac2d11121 0x59c41348899112 0x7e42a0416782da 0x296624a84f494af)) (q (w 0x96a52dc5f503ad 0x29762bc86830432 0xf9c1f0802510ed 0x8c01284b290ef) (w 0x2986030816094bf 0x3b24a7c94f0505 0x512531c003000e 0x3945254a6591ea))) (q (q (w 0x1cda533c23d0472 0xbc41ac4a6982d6 0x12aa477c37f11de 0x1f44044a6b8982) (w 0x69424884e094db 0x29c616587b094df 0x259a539c2d51485 0xcb418c4a75892e)) (q (w 0x29e617882de94ef 0x209a53dc2ef05bd 0x4ca02bc05700b2 0x1f7202cc10d016a) (w 0x132c29848278afa 0x13cc19784f894fb 0x2a0615f834494ff 0x14a2541c3670d85)))) (q (q (q (w 0x29a437c4a8586d6 0x2a1e0c7857694d3 0x1892544c50709e5 0x21642e347eb8fd6) (w 0x128c0ea876490b3 0xafc3ef875d068a 0x110445d843483ab 0xd0a3aec5af0b5a)) (q (w 0x1e943f646b58d6a 0x22ee3cf868e8fdb 0xd0a545c3f1111d 0xdac18288850c42) (w 0x168c1e1855c951b 0x2a32548c5a7151f 0x1c5a546c5af0b5a 0xcd428b4a938ffa))) (q (q (w 0x1f4a54ac5330a6e 0x2a3438b4a9784aa 0x33c0928144951b 0xc141b4875c9533) (w 0x2a6e15587048ebb 0x1f4c06b8a9d9326 0x2a8606b823e953f 0x1c4438683690c21)) (q (w 0x53c23b84790d82 0x1c42551c145029a 0x11dc239870f07e2 0x11241b48482954b) (w 0x53c37286c10e22 0x2a8c3e88147029a 0x124429f868f0f3e 0x35c2d785ad0a8e)))))) (q (q (q (q (q (w 0x15042238902954f 0x4242d7811f0dca 0x1c3c08189389207 0x2aa64818397073e) (w 0x95438c8aa71536 0x2a7c55081f10a8e 0x1c4c3e982550e32 0x15ac3dd895a953f)) (q (w 0x11e4552870f0e1a 0x9042d785ad08ee 0x1c44089875c8f77 0x5340a786e50d82) (w 0x1d842b54aa1828e 0x2a9e38783f10ec3 0x1b943888939088e 0x16b40a3814f0206))) (q (q (w 0x5ea555c2410b5e 0xa5432d4aad8046 0x120c2c584bd06de 0x1cec32386a30ad2) (w 0x18f43d283fd07f2 0x5140848433111e 0x1c441cb8447155a 0x53c55586e50d82)) (q (w 0x16bc2d68147029a 0x5840dc80d70482 0x1f4c3dd8189049a 0xa563898547153e) (w 0xa5614a8a970e31 0xaa410882190ad9 0xa0a12ec6f504ba 0xaac3828289038a)))) (q (q (q (w 0x974126823102c2 0x201c31e425d8312 0x2a9412e81091106 0x1c341828a970e32) (w 0x16cc23984790e22 0x2a6a12ec2410b5a 0x1f4c0bb836f8fae 0x1f7c1828342897b)) (q (w 0x16b41b484830c8e 0x27dc553456d8b5e 0x151c2b6870d0fa2 0x1b9436087110892) (w 0x51c0a6814f0206 0x35c38c814500ce 0x97425e87d304aa 0xa5412085af0b5a))) (q (q (w 0x1f4c54e87d084bb 0x1eee1cf870e8cb7 0x1e94219839710fa 0x42422485af0c8e) (w 0x1c3423c865b028a 0x11e4536836e900f 0xd74403848286df 0x11e432d814506de)) (q (w 0x11242d785ad0e1a 0x196e084875c86df 0x11dc3878305141d 0x191c3d2865b028a) (w 0x1b041b783690906 0x1b9422485af029a 0x16b40a78711028e 0x196c033856c8cb7))))) (q (q (q (q (w 0x1b04388844906de 0x5340a780fb0dca 0x97612e8295028e 0xe0214ac3d305b5) (w 0x16b40a28aa3154a 0x8fc0f88aa886df 0xaac382854706de 0x9043e982550e32)) (q (w 0x128425b8a9286df 0x123c21a863f0ee2 0x16bc40284f30602 0x1c4c0e881cb0e32) (w 0x12f408f86e5088e 0x8c414482810212 0x160412a836f02c6 0x9441268161035a))) (q (q (w 0x1c543e982ab0e0a 0x1f5c144436f84ba 0x222a1c0c2310046 0x240c0128397073e) (w 0x8fc0f881430fae 0xf941d58aaa8287 0x111c35483e9154a 0xa2c11f82050482)) (q (w 0x50c142829b0dca 0xe0412a87190a8e 0x1c542c081ad06de 0x944126816104ba) (w 0x9415587050fa6 0x134402456d86de 0x50c142856d0012 0xe0411f82050a8e)))) (q (q (q (w 0x1c642c081ad06de 0x954128870502c2 0x1c543e982ab049a 0x51c372414384ba) (w 0x1c4c15f870e84bb 0x1c3c15f870c86df 0x1f4a1c0c47708f2 0xa020a1c14301ae)) (q (w 0x2a3c4c3456d8432 0x58414e850b0afa 0x93412a82510e0a 0x50c38d87d30556) (w 0xa7412a8a908cb7 0x9440b081430e36 0xae425946a9849a 0xabc18287e30e26))) (q (q (w 0x2a94387870d073e 0x16d42d7847708f2 0xa040848231092e 0x1aa427d81c9050a) (w 0x1c540a1871b053a 0x58412a87190cb6 0x1c32128c24d04a2 0x1c142da84791542)) (q (w 0x94632d871504a2 0x196e2d6839f1515 0x1c6c128857f1535 0xa7448341438286) (w 0x50e0a187d284a3 0x22b2354c85f0ab9 0x13ca3aec289035a 0xda43f048078a16))))))))) (q (q (q (q (q (q (q (q (w 0xb7415983a88fc3 0x8442b6485f87ca 0x156e354855a8adb 0x1aa61b483750e49) (w 0x1bc621f84410de1 0x98a075c0eb10ed 0x1212392c1570816 0x16bc2d6878d1506)) (q (w 0x222e43e8aac9107 0x217a481c5ad05e5 0x106c29b485f8bf2 0x16bc2d687e0930f) (w 0x283e05882088fc3 0x1bd24b5c00512d5 0x12aa154c7050552 0x1f7c1a14a6d892e))) (q (q (w 0x2a2e18283409507 0x1d9c547c02b0bf9 0x21be43783e09527 0x10c415c890b0c7d) (w 0x41617d81049217 0xbee4fb85731381 0x21bc54bc3a5056d 0xa9c22d81d10676)) (q (w 0x5240a8808b0126 0x252417d807f0636 0x4940bd814504fe 0x125c2bf8005000e) (w 0x62413184770b02 0xf9425385748117 0x2a761d483b9076a 0x2a74039872507c1)))) (q (q (q (w 0x514011817b0012 0x98c23b82770536 0x2a4c00442778312 0x9fc54ec1271527) (w 0x11dc045816104ee 0x8c40c480e90286 0x2a4a045ca9b0fa6 0x86413f8127024a)) (q (w 0x3a454d84770116 0x1b92045c7d30462 0xfa4205871105e6 0x1d9c015839707ca) (w 0x49c092811f0012 0x15b414482630212 0x16b40c482310116 0x3a40a18a9b08ee))) (q (q (w 0x1dc004408b8fa6 0x22ec2a0427780e6 0x11dc13985b485e7 0x1f4c074823f1536) (w 0x1c940ca84aa84e7 0x98a2b6c3e110ee 0xe5425588d1032a 0xedc1f2848d05ba)) (q (w 0xacc15a83b9076a 0xc03d856d0752 0x17f4075456d88ee 0x15b4004807d004a) (w 0x52c1428581092e 0x8fc10884770276 0x22c4c9827704e6 0x1f4c54d814301d2))))) (q (q (q (q (w 0x15b613e85b481d7 0x3a423b8725847e 0x11dc07587910fa6 0x3ae04587d31536) (w 0x2a6c23b856d0f21 0x1f4c074808b047e 0x2a4e09b81568adb 0x9400481270086)) (q (w 0xed41dd83b707ca 0xea413b80e908ee 0x6542b982628777 0x21dc2c084970956) (w 0x24093807b050a 0xeec1f083e7004a 0x84413980eb0ada 0x2a6c045823f1326))) (q (q (w 0x1f4c07484770286 0x12c01280088117 0x243b3823e81d7 0x3ac3c8812704f2) (w 0x84623b80e907ce 0x624445814900fd 0x8144c9886f028a 0x8440028007024a)) (q (w 0x582108c0e908ee 0x8143ae82739042 0x116c19d43bb8fa6 0xc6c0a481510126) (w 0xadc0e382fb00fe 0x57c0e482631292 0x15fc2c08497036a 0x21cc0a281890776)))) (q (q (q (w 0x4941028993074a 0x3a423b8005000e 0x2a6c3e9808b0422 0x3ac2fe41c78286) (w 0x8440748477028a 0x50c54d87d30116 0x2a3c11f40eb838e 0x3ac09382790012)) (q (w 0x3a40458211038e 0x2a6c23b81430fa6 0x3ae23b89448117 0x5120e3c0250289) (w 0x39c0e3421180fe 0x23fc1a341c788ee 0x16bc48042798b5e 0xeee3188a0a8637))) (q (q (w 0x240a2b6c4910df5 0xce428a45fd873e 0xac4159845e8c63 0x1bae37886ea8ebb) (w 0x168c318c6310b49 0x21be2c08a6c8ecf 0x24ec19987b108b1 0xad41c948738786)) (q (w 0xf3c3df83409117 0x83404d83248f7f 0xacc20d84c28137 0x140c4958780841b) (w 0x168c43985a6864b 0x155414c85a28987 0xfcc3b647818afe 0x23fe20d848c90e7)))))) (q (q (q (q (q (w 0x15da480c5030b45 0x24ae2aa85a90432 0x10d24a4c5f50c6d 0xe3c15b4a6d860a) (w 0x235e23788d6871f 0xb72268c4d1093d 0x2a3e1d4893f000a 0x15cc0ca82f909a9)) (q (w 0x2a860d284e0953f 0x23b245ac8b506ad 0x16cc45982df065a 0x1dee3bd87109547) (w 0x2a9649d82a30b51 0x1dce24887730b61 0x2796155811313c9 0x2a9e1f883f70db1))) (q (q (w 0x2a9c37083f30e79 0x1cac20086d69553 0x283e10b8a0e8daf 0x16d2555c39f0a81) (w 0xad41ca4aad8b22 0x1b5c3994aaf8566 0xfcc38e46d79552 0xbc445847338daa)) (q (w 0xee41d44ab187ba 0x2ad61ae848c9567 0xad422585150b51 0x282c4fd8542956f) (w 0x1f5c3c849fb873e 0x23be15888ee9573 0x1b5a55dc4cd1529 0x108255ec3e90af6)))) (q (q (q (w 0x19255fc2b1056a 0x15fc4c44065808e 0x1e4623b87909313 0x48a46fc47511bd) (w 0x16e444241238b02 0x2b061bf8a7c910b 0x2042169c47505a5 0x16e443248118b6e)) (q (w 0x282e2348a0a90cb 0x1a82192c57d0649 0xbd44af46a188d6 0x256e235895a92bf) (w 0x276a3bcc4750ef1 0x15f44c149db88ea 0x256617a89589307 0x264230ac5b30c29))) (q (q (w 0x15f432e49918b82 0x24362e0890c8cbb 0x2aea35bc46b0d6d 0x16dc3d64abb82b6) (w 0x235623888d48f5b 0x3a340c46b0d01 0x11a43f1400f88da 0x28462348a108fc7)) (q (w 0x24223dfc46d0f7d 0x11dc471490988da 0x245e232891691c7 0x276a506c4691419) (w 0x119c4c84ac3881e 0x264623b8ab888cf 0x1f923fbc46b0fed 0x11b447447e588d2))))) (q (q (q (q (w 0x287e2368a1e91d3 0x284a51bc475146d 0x11b41574a1388d2 0x75623681d4855f) (w 0xd1228ac1c90a29 0x119415f836900da 0x1ac16083449573 0x12442504ac58b5e)) (q (w 0x204e0018812958f 0x1b3e39483690d9d 0x1af635e83690dcd 0xc5a101c0df0405) (w 0x1ee44ad46e78656 0x84c11d4ac98c4a 0x824002817a9597 0x220c35486ca959b))) (q (q (w 0x220e2d785ad090a 0x1c441b581510d81 0xafc2d787530682 0x13be27784968b5f) (w 0xf4e25583d309a9 0x6c226ac1751465 0x1d4e27984f100a6 0x178e0ac85e3128d)) (q (w 0x8ea4a3c4c10aed 0x2b462bb8acf842e 0x12ca569c2931021 0xe7c2a14295852a) (w 0xc18985c495ab 0x2b6606f814495af 0x10da56dca0b0e55 0xc142724add860a)))) (q (q (q (w 0x2b86045823a95bf 0x2a42571c0dd0475 0x143c2d34a918afe 0x143c2ad89bc95cb) (w 0x1e0e3c1808895cf 0x157a574c20102c1 0x2f41114aeb8772 0x11c424589c295db)) (q (w 0x2d405b805695df 0x221202bc1350266 0x221205ac8650cf6 0x80413f40b78cfe) (w 0x48413f4135852e 0x5cc574823a8243 0x15fc2d1467b804e 0x22122adc55b15e3))) (q (q (w 0xfdc5054af386d6 0x15fc3188af095eb 0x156c503855c8c63 0x15e2318c6310afe) (w 0x8f2503c553077a 0x15ea57bc0230042 0x8ea57cc2f705ea 0x5d45744afb81c6)) (q (w 0xa5257ec23b047a 0x1a944084aff82ea 0x28c42bd46a58b6e 0xa641414a318aee) (w 0x18a41a34b018afe 0x27dc0044b038f12 0x14dc286839293ef 0x1a2c29f4b058a66))))))) (q (q (q (q (q (q (w 0x211a345c4911542 0x7e434548478afa 0x2c1e26089668d17 0x8a2584c3050e3d) (w 0x12440b58aa110a6 0x1982429c1f9055a 0x61425f8323075e 0x13942a1853f05ca)) (q (w 0x214c0eb84a1094a 0x1dc43d98491034a 0x17ec41785ff109a 0xab40b581f90452) (w 0x19860b5867c8bf7 0x259233ec0c507c1 0x16fc3b648538b7e 0x293e1558a4e8b7f))) (q (q (w 0x6940b581d70ebe 0x1be438387390e6e 0x1e841a1475f8552 0x296c2e34b0b83b6) (w 0x193e155864e961b 0x8f2403c1ad100d 0x15543f84b0f8cf6 0xe7c52b4b118ef6)) (q (w 0x25be2a2896e94af 0xd0c15f83050e81 0x1d4438b4b13868a 0x1bf40b58740962b) (w 0x20fa58bc1dd0f1e 0xdac46e483f82be 0x440b84b198b72 0x1732008c1d703b6)))) (q (q (q (w 0x4258dc249048a 0x1382008c1590bce 0x10fc24144e1909a 0x288e51185c68bcf) (w 0x179a407c4b5101d 0x1d922f3c5b906ea 0x11041984b1d8556 0xebe1d78550963f)) (q (w 0x143426684170af5 0x132c4c34b2184b2 0x1f6e15587da930f 0x562327c1f90c9d) (w 0x11044b24b23851e 0x8a2593c2ab164b 0x148a114c24902ca 0x69442c424989fa))) (q (q (w 0x143415b45238556 0x2ca62a9883c90b3 0xebe29f83af0a85 0x14d240fc81f10b5) (w 0xe0c29b4b2b8a06 0x70c0e784f6965b 0x14dc2888972965f 0xe2c1c749738a6a)) (q (w 0x99a598c973071f 0x8642d14b33834a 0x12442a14b35843a 0x2ce64a684c2966f) (w 0x16a259dc495108d 0x231a59ec4390516 0x19dc28048c7832a 0x2cfe18083548cef))))) (q (q (q (q (w 0x13925a0c4790b69 0x2d0e24888a10cce 0x2d1610982190471 0x1e3a428c30510a1) (w 0x2aaa303c1a50c0e 0x1c6c32386af0a8e 0x2d1e2d9828303e2 0x1c625a4c6970e35)) (q (w 0x1c6a5a3c481168e 0x120432487c31022 0x19265a3828b0e32 0x19243e1c3f10e31) (w 0x192609e86eb0ef6 0x12c2408c0c51415 0x51c3244b478572 0xfc41b487268c93))) (q (q (w 0xa9a5a5c4810906 0xa9e1418289038a 0x7241424b4d8b66 0x19263248710969f) (w 0x2d460e881cb0f35 0x8ec10f80fd0af1 0x9542d98b4d0506 0x2d4e182871481fb)) (q (w 0x120c32387d30ec9 0x1b94224870d06d2 0x1dec36084790e36 0xc0a5aac14d028e) (w 0xaec0868b578a9a 0xd0c56284330a82 0x1f7c3d286af068a 0xe7c4b2806d0c8e)))) (q (q (q (w 0x3f41b481f10906 0x4f4378870d0dca 0x1dec3608479028e 0x5345aa871b0c92) (w 0x19264b7854081fb 0x1b3207ec0fd0e21 0x2d2c240896f87e2 0x1bbc35e89f4958b)) (q (w 0x1d3c36789f49697 0x27d65628b4b0892 0x1aa436183670d95 0xa140e88a468d53) (w 0x1b2e1f986d28d87 0x10fc2404a478eda 0x1ccc1b4899a96ab 0xbe4210499b8d2e))) (q (q (w 0x2d662bc8577077a 0x14da5adc43f0775 0x2d761c384cd03d2 0x1b3a436c86d0da5) (w 0x1aea5afc48516aa 0x1b8c23c81491336 0x1dec07e83cb07e6 0x1db25b0c6971337)) (q (w 0x11e45b081490d9e 0x1502367c77b1336 0xaec063834316ae 0xeec3ef86af002e) (w 0x10fc1cf86470fc2 0x1c345aa836900da 0x1b4c38d83f30d82 0x1dec36784790292)))))) (q (q (q (q (q (w 0x2462367c0fd03e2 0x4342a689198192 0xeec50685410862 0x1b94386839f0bfa) (w 0x191c35787a50c5a 0x1c6c2a6c7b50902 0x11e437586cb0da6 0x7c43bd80fd0d9e)) (q (w 0x155412b85788d9f 0x2d563dc8a0a9337 0x1ef25abc0c1020d 0x61c4b347bd82d6) (w 0x151421c876096c3 0x1d862d98af10b4e 0x16cc0af81c91315 0x1c0da8a3e9317))) (q (q (w 0x262c3b38555040e 0xafc3b9498b8b66 0xa744ae4b6382d6 0xd9c3b6495d8b66) (w 0x16cc14e8b4e96cb 0x105c4cd8206969f 0x262c0da850d000e 0x262e5a785b3050a)) (q (w 0x1b0437283691649 0x296c328499b8e1a 0x51c23c899a94b7 0x2c96388899b829a) (w 0x70c2a98b3912e5 0xa745a78285137a 0xa644c549738b66 0x25cc590850302c2)))) (q (q (q (w 0xe7c179847e9317 0x15dc2bd854507d2 0x1e040b08259099a 0xbce4b981f11316) (w 0xfa40ed87cd08fd 0x1334299857b03c2 0x5840cd82591642 0x25cc1798b010512)) (q (w 0x1c5c1b4806d0882 0x170438686c10dca 0x4f40a687110b66 0x2c9407e8479028e) (w 0x1f3614e8ae485e7 0x2d2a2adcb4f0ab5 0x1fc43b58ac50882 0x11e40a3814d0e22))) (q (q (w 0x1ed2179c2f30ed7 0x212e2d987691096 0x36e12a80db161d 0x1aa458a8a5b0909) (w 0x15ec1f4841f160a 0x58c12a8187031a 0x2c5452d84829317 0x169c21c89730d52)) (q (w 0x66c4c58ae9169e 0x262e0b185b3050a 0x26f6386806d0d81 0x2b162fa8a5b83ba) (w 0x1aa458a84850ca2 0x15ec1f4841f160a 0xa740b08187031a 0x58c10082551316))))) (q (q (q (q (w 0x2c84299498b8e22 0x36c0b089d1030e 0x8042e0871712e6 0x8ec11e898b0e22) (w 0x95409e8141029a 0xbce17980fd08f2 0x2c14159880116ad 0x16cc2ad81609317)) (q (w 0xbcc3b5455b853a 0x1c54350871285e7 0x220c32387df0e1a 0x41c1f486a98d52) (w 0x25cc004801d02ee 0x2bc40d583c30182 0x2d3c4ae82850b4e 0x8f43ff85b3053a))) (q (q (w 0x1f4c0a1823b0402 0x29fc20b476b8e22 0x2c143548009035e 0x12542bd83e9083e) (w 0x36c57e8187031a 0x1ffc2d9876b02c2 0x50c11d8201047a 0x156a06dc7110fa6)) (q (w 0x6bc318441f82b6 0x1c422adc5b3050a 0x16bc38946318f86 0xc043ef870d0e2e) (w 0x1aa444184f90c8e 0x262c2ad826f0c62 0x61c0c684950012 0x58457e867b0316)))) (q (q (q (w 0x80438880db083e 0x5040a6823b047a 0x1f4c3ff8147027a 0x16cc07e82f30286) (w 0x16cc48340db88f2 0x2841e380c081fb 0xbce199839284df 0x1c3a1e3c5c30ce1)) (q (w 0x1c3a06dc47701b6 0x20542bd441f88ee 0x51c59386e48ab7 0x1c1423c870d06d2) (w 0x295c4988b1e8b5f 0x2ae2318c545073e 0xdbc25a816b0fd6 0x1aa646885750e26))) (q (q (w 0x191c38987df1571 0xfa4081847f128e 0x1b9422086310d52 0x11e43868369028e) (w 0x16bc3f885c10e2e 0x1bd4388870f0d82 0x16be0a680db0e0a 0x266a318c2a315c9)) (q (w 0x1aa606d87111536 0x2c7c1a283cd08fd 0x17cc31d86290f3e 0x20621e6c4410bda) (w 0x140c27b8b2b129a 0x69438a45f38b66 0x7740cd81e10be6 0xda403683cd03be)))))))) (q (q (q (q (q (q (q (w 0x1c3411e86c102c6 0x11e40a0814d0dca 0x170412a8717028e 0x1c14354877b0fe2) (w 0x2a6c38785af0e22 0x15ea06dc47701b6 0xc9c0e043cd8982 0x265a0e0c5890b16)) (q (w 0x2ba4580458b8b66 0xa644b145af82c2 0x1dae266857a8d53 0x77a3e1c00305b9) (w 0x177c08c45f18be2 0x9643b547eb8002 0xa5e14b816084b3 0x2b523b5c54514ad))) (q (q (w 0x220e247881983f2 0x262e08a81170b91 0x11042d2879d0dc9 0x265e2c285b30872) (w 0x1b02403c5b3100d 0xd741b4853503ce 0x2b5640381609337 0x16b42a1880d04d9)) (q (w 0x2b9622086e4901b 0x241625989050479 0x266a574c50d11c1 0x266e1b387170a1e) (w 0x202c505878b0a85 0x5823c5c39f0f72 0x2b1a580c1910386 0x8545714b0582d6)))) (q (q (q (w 0x14d210ac2b301ba 0x47c4104b0f86f2 0x10043934b218b66 0x100435d4b258daa) (w 0x120c59283690d9a 0xd9c43146bb8902 0x93c50b46cd86ba 0x5844cd876c90c7)) (q (w 0x1b4c1f984790e1a 0x11dc387847b01b6 0x93c4258718942f 0x36c36983f3142e) (w 0x90423b870f08f6 0x1934372484b935e 0x1b4c1f9884b0c9b 0x11dc387847b01b6))) (q (q (w 0x11dc523870e9097 0x16940628ace935f 0x1ed43dc84391416 0x26bc4cd81610d66) (w 0xfcc23c870d0b66 0x26be23b870f0da6 0x191c22081130fd9 0xa7424286e50e0a)) (q (w 0x19323f6c99b0546 0x1c3c3f681610542 0x11e4386884b135e 0x11ec06d86d307e6) (w 0x1c3a3f6c4770e1e 0x654366847710e6 0x1b4c23c870d031e 0x212e3f6847b01b6))))) (q (q (q (q (w 0x1b340c681410479 0xda438b86c103d2 0x7a623c870d06ce 0xfcc3f6884b0eda) (w 0x1c3c23d80db0da6 0x4242fe47ed88ee 0x98c59088210dca 0x1c3c36983f30b66)) (q (w 0x2aaa425ca9b08ee 0xa140f887970a8a 0x1b92439c5b30506 0x21cc084811f0bfa) (w 0x266c24286470d5e 0x1c34425824f02c2 0x36c36983f308f2 0x2a6c23b870f08f6))) (q (q (w 0x1eaa425ca9b137e 0xeec41584310192 0x1c3449d82e1073e 0x11dc38783f308f2) (w 0x246648c84308f57 0xe7c1dd8a0d021a 0x1b9422c83ad0cb6 0x1e9439d83390f56)) (q (w 0x192c2d289970c5a 0x1d8c24285450c8e 0x1c342d9847b0ec2 0x11dc38783f308f2) (w 0x11ec06d86d30556 0x94c38c82411536 0x212c0c781950d9a 0x283219cc4790e1a)))) (q (q (q (w 0xe7c1dd882b1232 0x18b43d2873b00b2 0x1944323864b0bc2 0xa7c3728441090a) (w 0x1c6436683390516 0x212c129818f032a 0xfcc23c870d0482 0x1c3c23d80db0da6)) (q (w 0x121202cca9b08ee 0x5844cd88731176 0x11e4386811f0b16 0x11ec06d86d307e6) (w 0xce654d84770e1e 0x424062887315f9 0x256c2fe83bb0e26 0x1204323862d0d5e))) (q (q (w 0x1c3419c86e50882 0x36c36983f308f2 0x16423b870f08f6 0xce654d86a91536) (w 0x123c38981751209 0x192c316878b12b6 0x121422cc39f0c8e 0x1b4c1f984790e1a)) (q (w 0xce40f484770e1e 0x11ec06d87ed00b2 0x1b8c200874e80b3 0x1cd219cc6bb087e) (w 0x2d7a328c6e307e6 0xd9c36f43398672 0x11ec2408483164a 0x1aee08f82848d53)))))) (q (q (q (q (q (w 0x205a36fc4750e1d 0x11f41cf8a0d067e 0x1acc3b287b90c8e 0x10fc23c870d1536) (w 0x11dc38783f30e36 0x11ec06d80590da6 0x162e08f858a867f 0x3240ff811111cd)) (q (w 0x2d6c2a685fd0132 0x82c2c586e50d2e 0x11e4132822502c2 0x1c3c1f9871b087e) (w 0x11ec06d86d308ee 0xa6c36782828133 0x7fe2d9847b023e 0x17f40f881091699))) (q (q (w 0x10fc23c86970a9a 0x57c36983f30e36 0x1c3c04c81ff0dca 0x11ec06d833f08ee) (w 0x654366409980b2 0x11e438681e9031e 0x11e422c870c83d3 0x15aa0ffc4770e1e)) (q (w 0x65438c8423111a 0x1cec0ff824104a6 0xfcc0f4847d0c96 0x26423b870f087e) (w 0x36c02c871b0da6 0x155c210405988f6 0x65628187528133 0x7a611a83db0965)))) (q (q (q (w 0x25202dc05b0129 0x25843bb41ff803e 0x222219fc2d113f2 0x108e49389690056) (w 0x2a0a22cc15d09a9 0xf9223ec64706d2 0x6bc27c44d585a2 0x15ae3b2881c8a9b)) (q (w 0xf841f382ef0851 0x10a62628a9485df 0x1ebc29a832f11d9 0x754323458b85a2) (w 0x1dfa0eac367090a 0x13da366c02907b2 0x1ab454246cf89f6 0x12dc42246ad83ca))) (q (q (w 0x22e45668a328ea7 0x1d8e0f28a088ec3 0x299a10ac21505b9 0x5123bbc00902ee) (w 0xcb4449478b80f6 0x886110826e8f57 0x2b8206dc46101b5 0xaac134426f81d2)) (q (w 0x9ae155826a84d3 0x99a136c2ab04d9 0xaac37442678556 0x1ba6155878e88c3) (w 0x2a2a3c7c46d1501 0x118c58f47ed88d6 0x21161278ad0903b 0x181a2f3c4630bcd))))) (q (q (q (q (w 0x15f40ca46078556 0x16f62de8752832b 0x2b2a3a9c57f129d 0x57c573484b8432) (w 0x224e159898690e7 0x22923dec2ad0f79 0xaac58b48a58556 0x198615686609177)) (q (w 0x288a473c4691625 0x118c1dd49058556 0x118e2368b628777 0x2c0a236c2ab1229) (w 0x11944fa491588d6 0xcfe23a833e88cb 0x8a241dc2ab1075 0x11ac5364229855a))) (q (q (w 0x24661558b3288d7 0x2372234c46913f5 0x79c59848dd8b72 0x118e1568462929f) (w 0x222a4b0c3690685 0x66c0ec488b8566 0x265e0748a9c930f 0x14d24cdc1c902c1)) (q (w 0x12dc3b149af8a1e 0x27d60e181b4937f 0x13624fcc1130dd9 0x14f226cc63b105e) (w 0x1cec40585670936 0xe7c21987e50c7a 0x27ee21c8ab48937 0x22504c36b0f1d)))) (q (q (q (w 0xfc439a4a17840a 0xc0427a47358e7e 0x1cfe2238ad289eb 0xcea47dc8fb1171) (w 0x81457d405f80be 0x1c5c4df86c09447 0x62c0bd49bf8e26 0x81407185d0948f)) (q (w 0x2a06505870e94db 0x3443ff85ab1325 0x8fc058896881a3 0x2a2e0a48ae49507) (w 0x314074870f0776 0x8143ba8992952b 0x51403980090eeb 0x26fe3eb89bf152a))) (q (q (w 0x51c03d8a470429 0xf940458009047a 0x1b4c06880dd1322 0xfa41f884010e1e) (w 0xa742d74215937e 0xeea4dfc57f050a 0x8543824a478882 0x2a5436042158556)) (q (w 0x100438984b70ec6 0x1cc0a24a958da6 0x2a540048a9d8fae 0x1c4c25b87630d82) (w 0x512555c6d30802 0x1c3455ac7d700f2 0x2aac536870f03aa 0x12dc3b186c1152a))))))) (q (q (q (q (q (q (w 0x75636984010e26 0x1c3c06888e30fa1 0x19e41f483f10fbe 0x1b041ba85bd0ec6) (w 0x1f5c06b8145029a 0x16ba068c713096e 0x7522d7c9bf0356 0x263c0ab40d181a2)) (q (w 0x15fc0a280730096 0x1d8e50b828283ab 0x109a068c0d10e2d 0x11ec074870f0dae) (w 0x109e06b80c5042a 0x1f4436084b70d59 0x1c0a280730e26 0x26fe03a89e6931f))) (q (q (w 0x109e2138215131d 0x52403c8ae50d51 0x19e42de86c1029a 0x37c0a287650c8e) (w 0x109c10a87130012 0xd544e38714884f 0x2d941ae870d137e 0x1acc34f84b70b7e)) (q (w 0x1b4c06e88888d53 0x263e1f884010e1e 0x19e42de86c10d52 0x12400387130eca) (w 0x46c37245bd80a2 0x1c3a354c7b50882 0x26fe1f483f107c2 0x2405380af0d52)))) (q (q (q (w 0x85406884270b7a 0xa7c3b140d18e2e 0x2b7438642158afe 0x34438c44278e2a) (w 0x16f61f4867c81a3 0x1f7c3608ab90fa1 0x3143238a9d028a 0x1c2208a470902)) (q (w 0x1e7413f467d8e26 0x11a41dd81f1087e 0x17140a28053018a 0x1efa234c26500f6) (w 0x1c341b78369060a 0xe7c389849108d2 0x11a60a486c10e1e 0x1e74180843f0ba5))) (q (q (w 0x48c27c84fb0516 0x9942c081af09e6 0x48c23487148247 0xe7c1f8867d0dca) (w 0x21da091c4950e1e 0x1e44074807b10be 0x2772091c123000e 0x37c3ba426580a6)) (q (w 0xe7c59b44698012 0x48e091846889e7 0x11a638987730e29 0x1c50580c51111) (w 0x1c3c1f887890c6a 0x22222e9c1231536 0x48c2e9800701d2 0x19f642f88788ba7))))) (q (q (q (q (w 0xada354c7d10f21 0xc2c5a1476391d6 0x1f1c38a85c3034a 0x282c506801705c6) (w 0x18d44088889012e 0x120421e843b0f12 0x2a6c3b28647090a 0x1e7609187050e1e)) (q (w 0xb1c08b8309086d 0xb8c3e386130b86 0x25c5058a0d002e 0x1e74004839f0e82) (w 0x1e2432086350e1e 0x10ec24285d30e0a 0x1d943238481087a 0x1d8a184c1231536))) (q (q (w 0x16543584407880e 0x55c15a82610a1e 0x299403c840705de 0x28c4ac85b501c6) (w 0x249c2e883e110f2 0x11ec184800901c6 0x10e40688b490ba6 0x191c242835d0902)) (q (w 0xbbe0918a9b0eca 0x3a41f28423137d 0xfa41f883098e1e 0x2d22177c12305de) (w 0x714439440787e2 0x11ee2be8195108e 0xc222e9ca9b1691 0x2a6c24a847b080e)))) (q (q (q (w 0x125423d85d307d2 0x48e06882ef0246 0xd44158832f04c1 0xde43b142ef91da) (w 0x7140ca4309856a 0x2c44614407908e 0x174e493888888f7 0x48a358c36f0e19)) (q (w 0x1d0609187d5024e 0x19363a08a9b0c99 0x48c326811d0011 0x1742326c741131e) (w 0x48c32680a7015a 0x14402485c4814f 0x1c4c53787048093 0x124456f41238e2a))) (q (q (w 0x1c62326c7150e1a 0xddc18c40a7814e 0x8fc015835b06b2 0x141d487fa8e83) (w 0x1432b42d385a6 0x1e7605f81368caf 0x194a3eac2050ea5 0x276a329c875152e)) (q (w 0x79c02d47fb8812 0x204603f879080b7 0x237c19f81e90af1 0x1166463845883d3) (w 0xc6242fc2c90f61 0x13044bc48758006 0x12ac0c38aba9187 0x15ea463cb070982)))))) (q (q (q (q (q (w 0x2314260855704b6 0x1a9c2d448eb91a2 0x25464a88288931f 0x22be073807d115d) (w 0x1bd23b2c0310ec9 0xcb418a49bf90da 0x9401083e4938f 0x1e441f282dd13b7)) (q (w 0x1b458549dd81d2 0x1b423e848293cf 0x17c223ec03106d2 0x200a2f8c03102d6) (w 0xcb459788038666 0x268e26689a294cb 0x1142537c5e70d81 0x1fb426f890d0572))) (q (q (w 0x1aac3ef86650cfe 0x219427e83670d46 0x9545714451860a 0x1aae2dc87168ccb) (w 0xf923f7c7ef0e2d 0x277407481290f86 0x1f0e281894c8253 0x1c5a486c2b113c1)) (q (w 0xc43da49dd8b82 0x1f9e3f3871a8f6b 0x1b04182806d068d 0x2786018870d0e2a) (w 0x1b04182836b13cd 0xc458a87150e2e 0x1b1c0b586be93cf 0x11f6182847c8d7f)))) (q (q (q (w 0x1b02214c15b0851 0x11f6386871508fa 0xf841f283971215 0x1aac38d490b8062) (w 0xedc1de88b08d57 0x1d0c0b586fe952b 0x2a6e49c86d2952f 0x14c23ecc0310fb1)) (q (w 0x1ad42184aab899a 0x2a3a35ac031060a 0x118254ac8b1152a 0xf3a3b7c73f0ede) (w 0xc424243cf8062 0x12060188480890b 0x10d23c6c0310f19 0xc421944358062))) (q (q (w 0x10c601884308867 0x11fa241c0310905 0xc41ea447f8062 0xf4601883d087ab) (w 0xd0a21bc031086d 0xc41a243438062 0xd060188340868b 0x1eb21a3c031068d)) (q (w 0xc411547ad8062 0x229e01888a68457 0x1da233ac0310ce9 0xc42e347698062) (w 0x1ace01886b28b8f 0x1e22450c0311141 0xc42d847898062 0x225e01888968b63))))) (q (q (q (q (w 0x11b2452c0311149 0xc4190446d8062 0x238e01888e28643 0x19aa55cc0311639) (w 0xc4163466b8062 0x1db6018876c858f 0xcc24f2c03113c9 0xc43b943318062)) (q (w 0x2636018898c8ee7 0x2c2a4b2c03112c9 0xc43524abb8062 0x2b2e0188b188d4b) (w 0x214a2dfc0310b7d 0xc429148538062 0x237601888dc8a47 0x2d0a566c031164d))) (q (q (w 0xc45864acf8062 0x1ef601887bc95a3 0x162482c0311209 0xc432740598062) (w 0x126e018849a8c9f 0x2582356c0310d59 0xc419c49618062 0x15ae018856a8673)) (q (w 0x11a226cc03109b1 0xc421344698062 0x34601880d0884f 0x1e9a569c03116c9) (w 0xc405347a78062 0x29e08484368063 0xf3a56ec6410f11 0x52c37247f38fe6)))) (q (q (q (w 0x22cc0018a7695c3 0x22641ee4a779546 0x14ac46c4aa386a6 0x239c3974ae38712) (w 0x200c22f48e7860a 0x195a22fc46f11fe 0x15fc12846578042 0xf3410e8aea84a3)) (q (w 0xffc30d4ae791a2 0x87412d43fb87f6 0xc140d28aba843b 0x125c273879a87ff) (w 0x16d412d88eb031e 0x2aee1c48ae891d7 0x3a41f083b71251 0x26943bf84ae9253))) (q (q (w 0x2514521477f8992 0xb564b5817705aa 0x19e424183290a4d 0x273a194c36d0c8e) (w 0xdb62bd85790996 0x120a02fc51100bd 0x4821afc35f087a 0x143c5204121840a)) (q (w 0x273e2a988d08a23 0x73e47081cf10d1 0x2906002892710f1 0x1e6a0eac12703a9) (w 0x11d426a4ae98a0e 0x49c2c08a3889ab 0x2bae0d288a49473 0x25dc0c48a19056d)))))))))) (q (q (q (q (w 0x197250cc4c90956 0x2bee28188e106f2 0xfa408382210af1 0x265c00e870f0bfa) (w 0x1f440a281090fae 0xaac38287ff047a 0x7606b81430dca 0x3140748a470e1d)) (q (w 0x265c2fe870e8443 0x8143e881450212 0xaac382823b047a 0x5123ffc5ad0442) (w 0x1c3c2fe810910ba 0x16b411087ff0116 0x88619e86e50e22 0x1c423ffc14f0da5))) (q (q (w 0x54442ec6e50882 0x5343694b038292 0x2c3638883f31617 0x2842589c1490dc9) (w 0x2c5e15f83051606 0x52c372810d1369 0xda41b2806b0e22 0x109c01e8b170d82)) (q (w 0x18ec3f683470642 0x2844319862f0c4e 0x135c182833d07aa 0x189c4f0403d857e) (w 0x51408484270c7e 0x212035c473018a 0x53c1ae86d301e6 0xf3c09783e9091a)))) (q (q (w 0x176c31d87b9084e 0xd1c31586230c4a 0x10e419e806b00ce 0x3ce57084730102) (w 0xa14333819b0c99 0x15fc14f811f0c46 0xda438d86e50d42 0x3cc388843f0882)) (w 0xc1419e82ab0e0a 0x3ce01e82bf09ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(7,103375480398456633684475911),(8,6125540258811161372208434004705320),(14,616561241699318965457675468863),(15,109412682498185),(24,74961887318280646809354337),(30,3948067150369722589206),(36,69521425946094034700296326),(43,5760432126539666074735619711574022),(44,122607828467809),(45,72845455256518530608226440),(47,72845898136035275971076235),(48,9334975834338937225364),(49,797222905616375946),(50,111611974123661),(53,579423948063618446329373048855),(69,14429921343),(76,616568194535689516738900566168),(77,1378133375638200343),(83,190225914150986),(90,37783101309053563100954672),(91,15680295474736128458800),(104,614090803521227667738425557089),(109,15034212505),(117,15772344507),(121,264950301678412711492497956881),(126,8228094636420958159018),(130,119309427933321),(144,6936818045461833425043),(145,1630431723405131884),(148,38219808108603426351866514908080472210),(154,6899906541816393212058),(161,12416393279),(172,213308745809960),(179,3800263490556664102922),(190,1914089222441615402),(202,9335137998015013798060),(203,1121515067826962569),(204,15705358435),(224,63140926257732844179407098236942032968),(227,118210855911559),(231,1121528813870252205),(234,76472823231872248994513035),(244,4949502224333669549936963355074711),(246,16107577488),(247,134154915610744),(255,515043206896254624415253381260),(257,101167352160403),(262,9298244509318174744777),(264,67102983740807103183405190),(266,76471457997153916479946886),(270,1103483625746530456),(272,554664240620615266093675249727),(276,1396182408629731369),(277,4722645736836559159318),(292,111225898334040836727963696),(296,9334894774494990540970),(300,1121528812863299737),(302,1253404),(303,136351858475160),(304,9150670557827942711496),(306,999913480378474635),(307,1414163272303001642),(308,1414163272303001626),(309,1414163272302936090),(310,1414162721943142426),(311,118209782366271),(313,9224214311701463761050),(315,9799082127),(316,27808319472989616575340558),(330,8523413693231168536710),(331,851283145454321821),(339,76171550850030591093735578),(340,12483739711),(343,3984978661712146915407),(355,846849518089030855946956030024),(361,118211392749703),(362,1040453573606301831),(363,198465338834984),(375,614091105900292574227858055366),(377,8265136755452319170704),(381,75264155684704447117074579),(385,3099408829990284967942),(388,76473708761179823164465352),(390,32039633624114613744893962),(397,27808540869951695685369878),(402,1139543212648267957),(404,15200693639617891115056),(408,1558296054108479517),(412,871585959134056320822714302561),(415,9150666051479267893455),(416,1504246261309063238),(417,1504246261309063182),(418,1504246261309030414),(419,1504245711217672206),(421,123709286916303),(425,1085491219147604166),(431,1585337444088799309),(438,9187564034978970435768),(439,126458199138375),(445,116562259992721),(448,14966120519),(455,132505379938449),(460,3210107309380807507974),(464,123709622419609),(471,112443752373287389384572978),(477,4722803382616941322262),(483,200662080110598),(486,1121528813870317752),(487,1540279456911474758),(488,1540279456911474710),(489,9150666051479267508390),(490,1540278906820018198),(495,76171514195260714266558664),(509,1837521980254421017),(511,32341717509561583334195214),(515,9335137998015013822650),(522,136904298930380),(523,136903761952921),(525,132506252378321),(527,1826902),(529,8486452642841659629718),(531,1558374127755739162),(532,9298244509318174343337),(533,1062978719843958971),(536,190221686292554),(537,190221686292506),(538,190221686226970),(539,190221015138330),(550,8302034751047790559389),(552,571966081251154743316080877628),(556,1040455771220271273),(557,138553499295900),(558,3023201),(559,623994625882471168857473417372),(560,1414199006430904349),(561,4722848424660461805623),(562,7140032177226189398194074076061783),(563,1585329197751697487),(564,8634112124783807676454),(565,1558304301116940314),(566,114860719424489438734409757),(573,116010826260627),(574,8634004047192736407644),(575,1585320401323098192),(576,1585337444088905816),(577,1585337444088905808),(578,1585337444088873040),(589,316949224343209239352386969626),(605,36573880323514957748928556),(606,127004801458239),(609,9335178530960275210428),(616,4280113056093288677446),(617,623996742093032377856596467912),(618,1040450275608486038),(620,126035239624321693385457746),(624,1914089222441812010),(631,16846184619),(633,1666390692912095282),(634,1062978719843696715),(639,69521425946094587946270859),(644,9335178530411660304589),(648,1139543210836074669),(650,1080994218401956011),(657,576519580202524722),(678,9224430507025579335819),(679,1666400588180938805),(685,9187523502580042137744),(693,4722911475605067776056),(694,1035927977034801206),(709,596757829619396427690647609520),(710,114852675792881974466011165),(725,126456253702278),(727,9334894775043940892811),(728,28455206974),(734,999917328869826583),(735,544988887132012606),(737,213856219643910),(738,69521425946094037854437510),(739,28992077886),(740,222652312666118),(741,224851335921670),(742,224853617901608),(743,113643749955257344492765209),(744,1035928531555762310),(745,8486452635694632452230),(746,3547451),(747,3099395317538511470598),(748,3514641),(749,3547409),(750,3547417),(752,3547421),(753,916110691831119367050493263912),(754,229255959691314),(755,1585335795895246865),(757,3383599),(759,9298244509318241820880),(760,4722830387719816167438),(761,5132046387855465218671620260184208),(762,3547439),(764,14564352146),(765,36271907141053175118102583),(766,3579064714899845521434),(769,3547447),(770,113643749973274491781316633),(771,3947873480190300733454),(775,13872496542762679066649),(776,1585384724699553872),(777,3187015),(778,1130521717258764434),(779,218258695880776),(780,891425031574052344718489616454),(781,224306009833544),(782,13577452223124608966736),(783,1126029664987168970),(784,3023183),(787,3481935),(788,3514703),(790,3383639),(792,9335178533709792256157),(794,3514711),(796,73752592532275843088703636),(797,3416411),(800,3514715),(802,1126029664449683595),(804,13651712112013326565426),(806,1630431721793839146),(807,576493741612130330),(808,9298122867041077305433),(809,8302003220902327795859),(811,122060220260487),(813,4464548965584940294170),(814,1139543212648243404),(816,3837386676579871416342),(818,1121514516997619865),(819,3416427),(821,3948044635120364765226),(826,4722929496600244346909),(827,37480832969660159670714408),(829,6899911046515666509959),(830,69521425950597084236365958),(831,3481969),(832,3948044635120364806186),(833,136905573990569),(835,136904768684149),(836,5050894460773104542368099266248726),(837,4280131072691156770871),(843,68725987016766),(846,136903694131305),(847,3449191),(848,12322906983028797079631),(850,563016480049315900),(851,9187577559523492823249),(852,968374535534559310),(853,16913399937),(854,4722875446807444832273),(855,3383667),(856,126458200178759),(857,28186771518),(858,3948017608024908226574),(859,4722830402015615115326),(860,623996742093032377856596476104),(861,1126003273486385309),(862,7600761199081552486428),(863,1035927979517337616),(865,623997346408156535358923964570),(869,83569393999959),(870,119310837670039),(871,1126029113016270957),(875,1117015867252736089),(879,14966972502),(883,114912791191690),(884,1360145915297792014),(885,138553498763357),(888,138548934877277),(896,1116992771535577142),(914,8191196642473814483094),(921,7896134288640320413774),(922,9298167937122211668057),(925,3449209),(927,1711436585998180381),(928,38884482968577557014465697944012144775),(934,1085494518957400233),(936,9664602161),(937,9335106446426121650314),(938,14832836817),(939,999912930287362190),(940,999917878962176071),(941,824256598411174023),(942,138553297805468),(943,579425459885164924444906815536),(944,8486340044604436807848),(945,76473708761179823500034248),(946,27717009470),(947,76473782561672416254722220),(948,4722911482202137542712),(949,1666466558140440631),(950,576514084523606078),(951,563016477834625053),(952,3481959),(953,4722848424659320815654),(954,8486344547652093501574),(955,1040432681274458250),(956,972895730972352647),(957,16913268865),(958,8191331766408306016398),(959,5050891987919620723782104919621766),(960,1139547610761617589),(961,13614057440757258764296),(962,11142297325370740178986),(963,1661862350581710862),(964,28723642430),(965,999912927065718923),(966,1585329197751664657),(967,12322888959833724805134),(968,118209782169742),(969,132506722082992),(970,999917328870744214),(971,1139548161054187691),(972,1139543212648366288),(973,1121528814205984944),(974,4462655056206179551408873255616652),(975,3514721),(976,2744623),(977,3449143),(978,3383643),(979,4722803382616941281354),(980,3416379),(981,128657693171867),(982,563016479780880440),(983,1040449725382910154),(984,139103322218696),(985,3481903),(986,576514084792107070),(987,123709286916174),(988,3449175),(989,1753171),(990,576517380843634702),(991,26599578134329822517215302),(992,38689205292383034577305622),(993,1139543212648112304),(994,1121530462063755417),(995,213310893555784),(996,2048225),(997,16980361403),(998,9335178533709792370861),(999,113809252540550),(1000,9799065678),(1001,1491007),(1002,76473192009125537338515594),(1003,12550627462),(1004,576511335341735962),(1005,1414163272303042586),(1006,16779059407),(1007,3383631),(1008,29319698108434588064948238),(1009,3247018815225405685786),(1010,414379550068752410),(1011,16913465473),(1012,76473745654665222811222200),(1013,2139948428184489377798),(1014,1504261104783188038),(1015,16644964481),(1016,16644833409),(1017,31435871735624144177905702),(1018,139104127533245),(1019,4722848418612812308542),(1020,1053965465020031072),(1021,123709488226505),(1022,9150670557827942449320),(1023,1843224),(1024,132505715417264),(1025,132505983885488),(1026,1126029113016426669),(1027,9335110971469245931693),(1028,8523395675534191083655),(1029,3449203),(1030,38991473613737846349578266),(1031,132502963200105),(1032,64987363687088090344669318),(1033,102265051635847),(1034,101716705247376),(1035,563003285238792254),(1036,1666385744035799095),(1037,1126003273485410347),(1038,1558298802887548957),(1039,1085497268072161446),(1040,1126002723596443802),(1041,9187491980683735875734),(1042,1135037413930541228),(1043,139103993340111),(1044,3947837442596651810822),(1045,13872528070708245995576),(1046,122056126611479),(1047,3416435),(1048,132505110683697),(1049,132506990542897),(1050,11142315339769518014478),(1051,8191291231259122057351),(1052,1666400589724663858),(1053,1396148323836420118),(1054,132505379938511),(1055,136351858401432),(1056,1612345298024710199),(1057,1400676665629884486),(1058,1121523862846480534),(1059,1139543212648317098),(1060,136355885293748),(1061,103916131229846),(1062,3481963),(1063,1139548160517701813),(1064,1630362445917315131),(1065,544988887400448062),(1066,4280131072690821414986),(1067,1670894292203814954),(1068,1139543212782420168),(1069,1085497268072218825),(1070,15033663581),(1071,9335065932723656450247),(1072,1085491220020134095),(1073,1139547609419407541),(1074,14020088508102268911676),(1075,136905573990505),(1076,1121528813870252208),(1077,8892375597952793968813),(1078,136349642858551),(1079,1130531065322496166),(1080,85770296074299),(1081,9335178537559492362413),(1082,128656552321159),(1083,69521425950599287017750671),(1084,69521425950599287017750662),(1085,12483125291),(1086,1040449725517127830),(1087,1126029662772084842),(1088,121510599155912),(1089,1666456662535790647),(1090,13577366650333239574576),(1091,999913480378343563),(1092,8486340044052466122886),(1093,1008923428546789520),(1094,127557845360757),(1095,4722803382616941281306),(1096,1040455772025569414),(1097,1121528813467541680),(1098,123709622509772),(1099,522471439019425866),(1100,121510196502728),(1101,1085491219147604103),(1102,1135044010866049236),(1103,126455716831366),(1104,27918336062),(1105,9224425981983864340618),(1106,576493191252230170),(1107,38690090731581227435180057),(1108,999917878962176135),(1109,999913480378728583),(1110,1126028563864576147),(1111,118211392782471),(1112,69521425955105635693084872),(1113,69521425946094587946287304),(1114,69520909405732027682111622),(1115,1121520017039089872),(1116,1035929081647349928),(1117,91282533493058972573630478),(1118,1067476821644869837),(1119,13208413754460270772294),(1120,824256049930616982),(1121,75264524642109967430238414),(1122,1121523315976634537),(1123,76171514199766513923932342),(1124,1121523315976364201),(1125,8560329705974331457736),(1126,1040455772629557383),(1127,13577853047339735679056),(1128,1121530463808970968),(1129,71032878404550149388493005),(1130,71032878418060948539039944),(1131,75264118786712700272099528),(1132,9224435015574619799756),(1133,15348267596606889328728),(1134,4612194984014522073136),(1135,1040450275608510671),(1136,1121528814205984976),(1137,100953275899619970961244239),(1138,101167352135815),(1139,827014676889547567651753648142),(1140,3800425643785434251278),(1141,41377110001515388099490273241574310040),(1142,8634076139976448901318),(1143,76171219020329538498928782),(1144,76473782561672416254984396),(1145,1126003273486450845),(1146,12282159242),(1147,128654404575375),(1148,118209782145162),(1149,1035929081647349937),(1150,184175983083602),(1151,8892344075504718643412),(1152,9335178535360469491900),(1153,3579064712151066451994),(1154,576493741612023834),(1155,9224218816401273946282),(1156,264950604278852041717978906703),(1157,549710667369743574252695142414),(1158,123160135016604),(1159,569519521350406864456052703371),(1160,4746653366775841286068112920764616),(1161,579425459811504063240736440520),(1162,4722722307926835838990),(1163,12618009843415447429145),(1164,1414189110893436978),(1165,198463056855046),(1166,76473782548158868056817868),(1167,103916265373864),(1168,626473226929687874697927688392),(1169,75264524642109967228846280),(1170,999917878961684563),(1171,126457998663827),(1172,8486502194534202138807),(1173,9335174027362191507637),(1174,9335178537559492624589),(1175,123709823844560),(1176,3039579),(1177,128457260727661745998151750),(1178,9224435015574619922637),(1179,2048215),(1180,118761685926041),(1181,139103053611165),(1182,9335178537559157080281),(1183,999917878962192582),(1184,1085494518957547718),(1185,203424885801010),(1186,15772401851),(1187,1121530463808970936),(1188,2810159),(1189,132506990485703),(1190,132506990485680),(1191,1121528812594897041),(1192,75564837437447382915825810),(1193,75564763627951440673325202),(1194,9224214310052061986962),(1195,76473450479736795956920521),(1196,9335137990867584409801),(1197,1540287703315832911),(1198,9335110969817562456218),(1199,122060220801225),(1200,12322861933837510909966),(1201,1139514622124392616),(1202,576514084792041534),(1203,1044962122311057576),(1204,837770147146154130),(1205,127006076756103),(1206,9187519002281500024982),(1207,9150233632238566301712),(1208,136905574121529),(1209,76473745654664120950431898),(1210,136903762043084),(1211,1121523315976560841),(1212,8560329705974532849870),(1213,1135044010866090200),(1214,9298280541963484373208),(1215,1135044011470029001),(1216,8892389116998885998797),(1217,1139539913106604205),(1218,1139547610493149365),(1219,1360181098931601422),(1220,1139547609687875765),(1221,222655064268806),(1222,576524530555174974),(1223,626472924513770026206316077244),(1224,968376736503939206),(1225,842273746773524627),(1226,968376736504135827),(1227,67103315930837361144062098),(1228,138554908508349),(1229,130304208887976),(1230,1139539913106366621),(1231,16980467934),(1232,1121498024323219628),(1233,1121528812863414441),(1234,1121523315305275561),(1235,9335174030111171870889),(1236,1139547611365474472),(1237,97318256050320),(1238,1121520016703463627),(1239,1139543210835968173),(1240,118761685926086),(1241,130307229155533),(1243,9187523510829668040886),(1244,1121530462130856089),(1245,75566534605458907585659034),(1246,13825605647),(1247,136351656902713),(1248,1044962122311327951),(1249,69521425959608685430431946),(1250,1612347497450889286),(1251,128657693196491),(1252,1121515068766748853),(1253,9335174029561080512725),(1254,76473745650164371560169672),(1255,9335174030110903435477),(1256,1121528814004134022),(1257,112443752373287389384835154),(1258,1139547611365736648),(1259,1842002487586930694),(1260,1139544862318485724),(1261,999917878961627271),(1262,16107184225),(1263,1040449725517127863),(1265,100066833784975),(1266,576511334804840477),(1267,8855491076863528779818),(1268,8191327264458147291283),(1269,9298244509318241714379),(1270,9187564043225576104141),(1271,8670969628123868012742),(1272,1085495067505270953),(1273,1121530463137759433),(1274,128654740119690),(1275,8523368657784717525126),(1276,1053928081825685531),(1277,1013431976445321297),(1278,114363102445710),(1279,114363102445713),(1280,999913480378728593),(1281,1139543212782157992),(1282,130306356682952),(1283,1139547609755197624),(1284,100949475365900790123339790),(1285,188022394642454),(1286,188022394642502),(1287,134704335896755),(1289,414378999440523286),(1290,9335174027911947329752),(1291,842273747645841542),(1292,75264155684705546628858025),(1293,134705007132872),(1294,76473782584192613549408465),(1295,32342566118349514568499279),(1296,2974031),(1297,968376736571383955),(1298,8892375600151817486536),(1299,1121528813870399686),(1300,1121520016837714127),(1301,205060126621702),(1302,9187582063123053093072),(1303,626473226929692370600772370637),(1304,1135044010865787060),(1305,837770698043064486),(1306,116008611299462),(1307,968387729405624455),(1308,129205167079563),(1309,1139540462862303419),(1310,9187564045425740357849),(1311,1126003273486385299),(1312,69521425950597086450991251),(1313,128658364219558),(1314,1896072624640639014),(1315,4722803380417850482710),(1316,75564763632450092297044119),(1317,98416425255046),(1318,9187577559522083479729),(1319,1396148323836420134),(1320,1630427866859126826),(1321,1040455773166624934),(1322,8523413693780991590534),(1323,1666395639640449079),(1324,1062978720112394410),(1325,11142761241212805840934),(1326,9187577545776375971992),(1327,127008760782983),(1328,76472122066435818657104020),(1329,963870386017198219),(1330,9224457533572421099693),(1331,101167352037514),(1332,1035951071812124711),(1333,1121528813870399654),(1334,8486470650642897723526),(1335,1585346242061148257),(1336,9335092956520846581959),(1337,1053969320290599047),(1338,1053969871657156776),(1339,5091464235976380812002496802840776),(1340,1049465171377447046),(1341,1035947225669755014),(1342,1121528814205796553),(1343,1126029114627170474),(1344,188030850367510),(1345,950361788238839958),(1346,111225898279992691517685777),(1347,1121530463204548777),(1348,9224457533572756381866),(1349,9731579997),(1350,594249001736804539895533150222),(1351,569519521424225368697598492872),(1352,9335169523759611076788),(1353,554663635456598577389639958668),(1354,69521425977624183921295560),(1355,1080990366620844071),(1356,999901931882307726),(1357,118761685925912),(1358,8191196624330463207558),(1359,131957033476281),(1360,1630362445917470779),(1361,4888617854601268415683221889024198),(1362,9335151509361906786461),(1363,1008889887535603799),(1364,1117015863091470423),(1365,1121528814205796521),(1366,139104664404189),(1367,1080981022584717456),(1368,70428415494743934782554318),(1369,16443400338),(1370,8191286716664311324806),(1371,626471413208890032881357258924),(1372,27717009467),(1373,9335174030110903509197),(1374,8560298174177856389209),(1375,1008925627905581208),(1376,1121528814205788361),(1377,136903627759817),(1378,15975808188524708364326),(1379,1612347497450889254),(1380,1508762505924239439),(1381,37783101309046415067316241),(1382,576514083986563101),(1383,4722848424659589251114),(1384,576494840385454118),(1385,4722875442959758254142),(1386,76473229078276062672486568),(1387,71032878404550149320851595),(1388,999899732926161038),(1389,12618581870388051640342),(1390,23287824446),(1391,1630361895557521450),(1392,1843228),(1393,619042866094341096473919889614),(1394,10469777501),(1395,9298280541963484332243),(1396,9187564045425672847533),(1397,576519580135342106),(1398,4949432886693967323635782427803794),(1399,8486515703133926711498),(1400,1139544861982556347),(1401,111225787599529898527817745),(1402,1540297598852866070),(1403,101167351849095),(1404,136903225057464),(1405,76473745654670720973349071),(1406,8523238036351483216022),(1407,69823804974949733793865862),(1408,128105185681579),(1409,1187933),(1410,1612347497450889271),(1411,9187564043226314096808),(1412,1008919573410086987),(1413,1187864),(1414,123155033825367),(1415,1085497266461581488),(1416,134705208270977),(1417,1187868),(1418,16107307057),(1421,1842038771873669164),(1425,14314948153214964662301),(1428,9335174032310597722319),(1429,1139543212648169648),(1430,1085495068646301872),(1431,1126029113016328365),(1434,1139548160517415093),(1437,1139543212648349866),(1438,1139544861981777981),(1439,936862535235256395),(1440,2048207),(1442,103916131229862),(1443,127558852329543),(1444,138544975380542),(1448,1121528813870096557),(1449,15704121419),(1450,231453103939606),(1452,75264635291046463315312792),(1454,1121528812259319953),(1456,8560329705972183736487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521448,get4 s2521448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ce0798b030d81 0x2c32190c6cb0e21 0x18f43dc83cf02a2 0xafc18280f30862) (w 0xda40358710936b 0x287c03389b50d82 0xc1401e80f304f2 0xf615f833d09ae)) (q (w 0x4c413c80830681 0xf5406380f10606 0x18f42f086270f72 0xfb421986430c7e) (w 0x11cc4a2406b87ea 0x3ce02c89448107 0x20e2d680830e22 0x3ca098c75b0ba1))) (q (q (w 0x196c38c40f38b5a 0x1b4c1f985fc84f3 0x1ee4035895a8683 0x1ac41cf84330c7a) (w 0xfb6387870d0e26 0x1ae1cf806b0fc9 0x125c01b82fd095d 0x1f4c01bc945134a)) (q (w 0x1c141f483f70e32 0x98a1fac0ef0556 0x4140c98201006e 0x32c37a8777047e) (w 0xae401683f50636 0x3bc1f684bd00d6 0xaac382870d0016 0x4ec09e81390212)))) (q (q (q (w 0x1c3c1cf80050006 0xda4241402d8102 0xb4369814f0e22 0x1e9432385ad0e1a) (w 0x424387839f0866 0x5341a08710805b 0x42401686c102a2 0xe7c01e402d8e1e)) (q (w 0x1ae1b586c0806f 0xd0a040c4910e25 0x24c421b40ef860a 0x48209ec543020b) (w 0xf438a41938536 0x1c142c08201873e 0x111c570431b8556 0xfd621f871107db))) (q (q (w 0x2da32dc0df0fa5 0xf5438b86330ea2 0xd5c15c835d0706 0x20c38a80c506b6) (w 0xe7c0a8813f0282 0x1c443e4857f0e36 0x1f4c06b86d307e6 0x2a3205bc2ab0e0a)) (q (w 0x8d41e689bd162a 0xf2c05b870d052a 0x20c24b871501ca 0x1c6c0a886c107d2) (w 0xfdc38c87c90afe 0x35c36983f30e22 0x2de15587050fa6 0x1c4c2e2831b0e19))))) (q (q (q (q (w 0xfcc38887c9016e 0x35c36980e50796 0x2de09f81410fa6 0x1c143e980830401) (w 0x18ec21842018556 0xfd41cf83050c5e 0x20c38a80c51416 0x1d6e15587050fa6)) (q (w 0x1c4c38d8aff0b5d 0x1f5c38682010eb6 0x2405b8083092e 0xf2c32d87d301ca) (w 0x2232100c2ab0e0a 0xfd426c84fd119e 0x16d438b857f0e36 0x1f04388848b0706))) (q (q (w 0xd6c1ab82b906ba 0x18cc317867f0402 0x16b405b8a0b073e 0x1f4c0418715018a) (w 0x4fc0a082ab0e0a 0x8063e5871a816f 0x18bc31d843107ea 0xaac38280c51416)) (q (w 0xe7c05b83010282 0x1c5c0f288848f83 0x19fc1ac835d0706 0x10c4509863f0572) (w 0x1b042bf871b07ea 0xfcc38881510b6a 0x35c36980c50f82 0xaac38280830e2a)))) (q (q (q (w 0xc0409f81410fa6 0x7ba0a0c39f016e 0x1d6c4cc83e907ee 0x8d411b871b04fe) (w 0x1c4c57f82950b5e 0x1c3418a8037056a 0x1b4c3eb83cb0282 0x20c24b871501ae)) (q (w 0x2dc02982ab0e0a 0x196c3e980e50012 0x221431083428107 0x1b0458a89bd06d6) (w 0x8ea05bc7170e1a 0x191c308414184a6 0x1c441b489610fbe 0x175a0f2c3cb08e6))) (q (q (w 0x2143df80c905ce 0x111422183f715ea 0x1b4c088812f021a 0x1c440a5814f0dca) (w 0x191c21884370c22 0x1f7c2ed863b0f72 0xd0c31586230c4a 0x175a042c39f0796)) (q (w 0x110c088810d0192 0x1ee421884371416 0xe7c31186250c76 0x12d426c88da83df) (w 0x1c6c25483f50a8e 0x25143e58715092e 0x1c4c0f783470572 0xfa437286d311d2)))))) (q (q (q (q (q (w 0x1c44246814b029e 0xd741b0836506d2 0x1c142d681e5010a 0x1c12042c39f0556) (w 0x1e3a0f2c2ab128a 0x79438a42379592 0x1b4a042c085060a 0x1b941818147018e)) (q (w 0x15020f2c4410876 0x20ac2a485f70136 0x16b415583030b92 0x16b402c409b860e) (w 0x1f4c173c4730e22 0xaec04d4085810a 0x18b4357873b141a 0x1e9c24086470c96))) (q (q (w 0x17f4220810d0192 0x1b4c55386e5148e 0x5440a681490e22 0x21204dc39f0b5a) (w 0xcf404d86c1137a 0x4361f88902810b 0xd860428b410e19 0x1a6c11d82410b9d)) (q (w 0x1f4436984d9040a 0x16b40a2814f07ea 0xe7c04182ab0e0a 0x151c38687d308f2) (w 0x1b4c1fb849a86cb 0xb540a783f50e26 0x151c1b281090fae 0x1c541b0857f0e36)))) (q (q (q (w 0xaac38285ad128a 0x21438687d308f2 0x47c08686e485ab 0x1c1403e81450212) (w 0x43623c80830556 0x208409a858111ed 0x50c41f826302ae 0x8144c9823b02ea)) (q (w 0xc455a81450fa2 0xb54388810d0fae 0x21438684790fa6 0xaac38285ad0ac2) (w 0x1faa042c39f0106 0x1e9c44780c90616 0x6b421f87150776 0x4ac10a81930e36))) (q (q (w 0x1b4c0ab816107e6 0x8ec0a08143049e 0x1ec03c8097040a 0x1c140a287d100fa) (w 0x1641cf80830556 0xcf43e985ad0e22 0x3cc25e8a72821b 0xaac382810d0fae)) (q (w 0xd020c9c7d30e22 0x47c3bb86e50286 0x1c140848125024e 0x1fac44742158556) (w 0xc1c0f282d5818e 0x1f7c31683431416 0x12143f086470576 0x55c1b483f30256))))) (q (q (q (q (w 0x1dc0a186c10da6 0x16b4155800b15ee 0x2e0338711073e 0x10fc16082d50775) (w 0x7541f9871b0fc2 0x1b0403f86d30072 0x1c140958149028e 0x19c386839f0556)) (q (w 0x1c443e98059028a 0xa9a095c0830b5a 0x8ec2c0899f049e 0x2418282050e2a) (w 0x55c1f98a9d0f4e 0x20c15587050da6 0x11042d687d300b2 0x26ea0eac7110dca))) (q (q (w 0x11f40d6804d0b02 0x50c0a68afd00fe 0x4ac372844103aa 0x1c3410a81450016) (w 0x20c15587050326 0x16b43888059073e 0x3cc38a400b8fa6 0x1c14086870d006e)) (q (w 0x1c4c3e987110556 0x74365410d8016 0x1b9438a85fd007a 0x434084811f01e6) (w 0x1f4c02c800b0e26 0xe7c15587050b5a 0xcf4016400b8e22 0x15fc51f401d8796)))) (q (q (q (w 0x2140058718805b 0x9f43a0870c807b 0x49c2da89450636 0x20c23981450fae) (w 0x1c6a079c2ab0e0a 0x3cc389410d87ea 0x13da095c03d0fa6 0x134025814b0d86)) (q (w 0xaac38287d70012 0x1f4418d85b48327 0x1c4c0958131040a 0x11cc04182ab0e0a) (w 0x1dfa095c7d3007a 0xb6c51341d582ea 0x16bc38d80b7041a 0xcf4182807f03aa))) (q (q (w 0x297c3eb81510796 0x1c143e989450e2a 0x73a0eac4730556 0x30c05941e58706) (w 0x261c13f4215874e 0x2d4342828b0bea 0x104c246835d110a 0x79438b8b15042a)) (q (w 0x1c6c12783f502c2 0x1f54464823b02c6 0x1f4403d82051326 0x5440a581d50e1a) (w 0x19c52f87d7029e 0x125c38a80830796 0xaac382812b128a 0x11cc3e980850e32))))))) (q (q (q (q (q (q (w 0x12f43924085807a 0x1f4c0958085028a 0xaac382803d08e6 0x164388403d8106) (w 0xdc0ea871280b3 0xde0058715092e 0x762042c2e70b69 0x58c26d84fb1066)) (q (w 0x1a8c05b88970b12 0x26c2a382950bea 0x1c6452f86430f4a 0xdc389843106ba) (w 0xcf418d83050d6a 0xf421c83cb0b5a 0x1c542bf871b073e 0xaac3828581092e))) (q (q (w 0x2c54124403780ce 0x12a425a8a270e2e 0x1c542bf871b0b5a 0x26e15587050b02) (w 0x26c24384a712f5 0x1cec30287190016 0x16b431f863d0cfe 0x125c2bf871b007a)) (q (w 0x26e15587050b02 0x12244bd84a706a1 0x2d601e800b090e 0x2a9c47b81350441) (w 0x1c6441f826306ca 0x26c2188301016a 0x5d412081430da6 0x1dd410289930476)))) (q (q (q (w 0x1c343e8807d00f2 0x51438d8715006e 0x2142d9857f0b02 0xf421c82ab0e0a) (w 0xde3e98083073e 0x1f5c01e84390039 0x1c1401b811f0dca 0x2c13c401d8556)) (q (w 0x42401e84390e22 0x3cc37a400b806e 0xd6415c83d50196 0x53c40486d30e26) (w 0x1f4423c800b0912 0x18f43dc801d0e1a 0x4943eb839f0866 0xf421c80370212))) (q (q (w 0x24da005c2ab0e0a 0x265c11e401d8c2a 0x1f4c073812508ee 0x2c387808b0fae) (w 0x17a01bc2ab0e0a 0x242c24388950916 0x1340338305016e 0x16bc38d83f515fa)) (q (w 0x8f423b867d02ea 0xcf457b807f01d2 0x5440458a230d52 0x2c38780370f22) (w 0x64a01ec2ab0e0a 0x16bc01e87150b02 0x9bc23b867d02ea 0x2bdc03f80e9047a))))) (q (q (q (q (w 0x22c51186a9067a 0x1c3c01b879102a2 0x1f4c15587050016 0x1c3c07487d2806f) (w 0x251423e403d8016 0x1aa413b833d087e 0x288c11e8997028a 0x11dc2d6871b0fa6)) (q (w 0x1c14005870f0116 0xf401b87110556 0x2c38784770f96 0x1f4a005c2ab0e0a) (w 0xe7c3ec403784de 0x27744a387f0807b 0x13342b8876080bf 0x20e2aa88e10a62))) (q (q (w 0x25340f089bd0dd1 0x2774041838f0986 0x16cc2d185530e22 0x21638287f10ef6) (w 0x63c045c0db04b5 0x1554261894d15f2 0x19da04dc5b30b46 0x2d63698243048e)) (q (w 0x1c5406d85fb0246 0x58418e8a650372 0x29f438984cd056e 0x1bd404d88e10a62) (w 0x27742e085850ac2 0x154c2aa85a70e22 0x1fc43bd85b30b46 0x193438940b78e0a)))) (q (q (q (w 0x1c5425481a501e7 0xbdc1768705092e 0x20c2618553107a 0x1dec3f885a3016e) (w 0x4ae38889dd0b66 0xe5c1cf83e30e1d 0xc042588897046a 0x211c597848f092a)) (q (w 0x268c0b081c30256 0x1d544a682f715f2 0x2dc04184c305da 0x15542a2871113ba) (w 0x169c21c87f10b46 0xd0a05bc5b30ef6 0x1c545978301137a 0x1c344d1808502c2))) (q (q (w 0x1d542fa8629129a 0xd741c784c3107a 0x2dc041866f0cda 0x15542d3871113ba) (w 0x1dec2d985a30aa6 0x191418b40838fe2 0x5844ae8807165e 0x20f43aa894d1346)) (q (w 0x15542d384c30666 0x2162d985a30aa6 0x2384555849515a9 0x16cc2d18555010a) (w 0x1c341cf86de810b 0x1a3c320846b0866 0xa0408481f10a7e 0x12440b081c312e6)))))) (q (q (q (q (q (w 0x23842988713099a 0x168c2aa85450a6a 0x1c542d985a70872 0x1c444ee8083010a) (w 0x2432042c7f10ef6 0x268c0b08973023e 0x20c04284c30eaa 0x15542d3871113ba)) (q (w 0x1fc43bd85b30b46 0x17ec05a868a8107 0x241c06d87150e0a 0xc740dc81c314ca) (w 0x1c4c26682b702c2 0x14d4470853114fa 0x154c04186f50136 0x168c2d385450aaa))) (q (q (w 0x16143f885610b66 0x1c444ee85c10ef6 0xe8c1858a2a8107 0x207421a83af02de) (w 0x1dc4320880b0942 0x1244305860d0c12 0x158438a81f90fb6 0xa2c38885850fe2)) (q (w 0x1b94089820b0e26 0x220430f877b0542 0x86442785790872 0x12d42668161043e) (w 0x23842988a7d0a22 0x27743bd87f10b66 0x15e2042c0830e22 0x87c10c884f0eaa)))) (q (q (q (w 0x11dc210409b8b66 0x154c06d857b15f2 0x13342998a1d031e 0x27743bd87f10b66) (w 0xe041a240b58e22 0x124429f868d0c4e 0x17cc0fc806d0e2a 0xe3c41e86c10e1a)) (q (w 0x1dec3f885450aa6 0x2de1ae871113ba 0x16843aa808b0af1 0x26c2d98225016e) (w 0x1c140e581c502b6 0x27745a88713053a 0x1dec04187f10e22 0x1c3c1f987e48117))) (q (q (w 0x1b4c08984770702 0x10e43aa857904aa 0xa7438285b30b42 0x1c444ee8b510e26) (w 0x20c15186e50fe2 0x2de04586f50ef6 0x128432f862901dd 0x58c03687150922)) (q (w 0x28cc360870d0be6 0x154c2b8838f107a 0x12d404586f5016e 0xa745a885330e26) (w 0x1c444ee81c50396 0x1dec041809b06ba 0x2d40b0406d8fe2 0x1dec3f8809b00da))))) (q (q (q (q (w 0x35c5ac406d8106 0x21437a823b07ae 0x84c42787050af2 0x58414c821f0432) (w 0x1b42988511099a 0x16cc38889dd0106 0x1cda036c77b0fe2 0x20e15c82bf0962)) (q (w 0x2162668a870a6d 0x10c2045cb550c79 0x32c182808b073e 0x11e4387870d07e6) (w 0x169437a843908ee 0x95c10c824f0da6 0x140c38a87f10b66 0x1c443bd806d13ba))) (q (q (w 0x11e4386408b9622 0x1c4c38782af0137 0x15e402f83e912ea 0x13ec3f88b110116) (w 0x277428187150a1a 0x17e388877b00da 0x22e15c84a906dd 0x1c541ae87ed0135)) (q (w 0x1b43bd89dd0a06 0xfcc50686330c4e 0x12ac04040b58e22 0x14dc2a281870a7a) (w 0x18bc41780b5010a 0x5842668715141a 0xfcc3f8850f00be 0x1b44ee8503092e)))) (q (q (q (w 0x206388839f0ef6 0x125c040808b0135 0x17c0b084cd0a06 0x2774036877b0a1e) (w 0x206388870f0fe2 0x202042c41704b1 0x58404286d308ee 0x2774287850d00be)) (q (w 0x1fc43bd806d0e22 0x1b61cf843680bf 0x2342040c4911211 0x17a042c4c1147a) (w 0x125c4bc405f88e6 0x26e1e385008117 0x18ec1cf83ed0861 0x2354386895b0c5e))) (q (q (w 0x1c4c1f484190826 0x1aac38d8a3d0982 0x1dec3f3840b0e1e 0xfb41988ae0816b) (w 0x2d4180842b0e0a 0x1c344ad862f0c76 0xe7c389849511aa 0xfa451e85050982)) (q (w 0x102c38784130832 0x1dec35587e7082a 0x61c0f540b58e36 0x13040f288690956) (w 0xc04182870d15de 0x299a05bc1510816 0xc4403e857313a2 0xe241a9835913d6)))))))) (q (q (q (q (q (q (q (w 0x4ac46186b08257 0x282c15c80cb0dea 0x10541f4805f079e 0x2d424b841d0da6) (w 0x1aac205870f073e 0x10c2095c77b0fce 0x4ac317863b016e 0x1c5420a838907da)) (q (w 0xe7c05a84970e36 0x1f9c355840b0e1e 0x25ec43040b58ef6 0x1dec3f386ab016a) (w 0x4ae0a8877a816f 0x32c37a894512d1 0xac014814f0da6 0xae453c8a13000a))) (q (q (w 0xcb418c83010872 0x21844be88b3121e 0x17c3bd8383016a 0x1f9c38780b70996) (w 0x118438241358d56 0x2cc0f8871b0dca 0x26ac54480090b02 0x4ec09f807d03d6)) (q (w 0x2d4430897d092a 0xd643bd87e70d56 0x1134266812b026a 0xf1448783191132) (w 0x190c2ea832d056e 0xe0c45983010862 0xe7c21c897d00be 0x1f9c38780b70996)))) (q (q (q (w 0x2d4355877b10c2 0x4d63e4877a8257 0xc64095853509d2 0x132c459890f065a) (w 0xe0c430897d016e 0x1dec3f386ab00be 0xcb418b40b7816a 0x1dec06587fe8257)) (q (w 0x5be08986e48287 0x10ac52c81c30361 0x25f424a88bd1006 0x1aac05a805f091a) (w 0x1b4a0c9c77b0fce 0xf5407886f51372 0x17543dc81330fb6 0x1f94321863d0bc2))) (q (q (w 0x1b9408983310526 0x1f9c1cf80b50e36 0x1c142c0813481e3 0x64c15b83c301e2) (w 0x1c4c15f84390256 0x1d7405b870d12fa 0x1c3c05a805f091a 0x4ae3bd87e70d56)) (q (w 0x3c2099c5810a99 0x20bc09987050ed6 0x284c1ea83010c5e 0x23ea099c39f0286) (w 0xadc2af8803042e 0x1c1407883c30ae2 0x4cc37a894512f6 0x125421c875d0256))))) (q (q (q (q (w 0x12344be8713057e 0x1aac05a877b00be 0x1c3c05b870d0fce 0x1c52078c77b0296) (w 0x17bc25a839f0102 0x10e405b870d0e1e 0x17c246897d0e26 0x1f9c35580b50ef6)) (q (w 0x7c409840f181e2 0x1bd42ba85450a82 0x1ee41ea80c50286 0x1e3c3118625105e) (w 0x1c3c3f38713057e 0x19c1ae80b70e1a 0x7840ee412b816a 0x6240b085070a66))) (q (q (w 0xd1415c84b102c6 0x1a4434685f50c4e 0x15ec465848f0a7a 0x4ac46885450aae) (w 0x1c3405a87e70b5a 0x106c1c6835d016e 0x19c3bd86ab01e2 0xf22095c70f073e)) (q (w 0x25a411f85710146 0x50c37a823d1506 0x106c05a87e70912 0xf54062877b0d56) (w 0x58c571839f0b02 0x18943dc869f0946 0x1c4c24a82bf0f1e 0x19c09584b50982)))) (q (q (q (w 0x2dc386870f0fce 0x1dec35580f106ba 0xf54084882c8257 0x189431d87b90866) (w 0x17c2da41338c46 0xd140868132826b 0xd7405b870d137a 0x17c09580f10722)) (q (w 0x1dec355870f073e 0x1a440f08ac4821b 0x139c0b1853d0a66 0x232c2588545091e) (w 0xafc38984c111a2 0x4d41cf810d0572 0x1c3c05a87e70b5a 0xe341c880b70e1a))) (q (q (w 0x4363bd86ab01e2 0xae415f8a270e25 0x1c3c3f386ab0257 0x1fb2099c0b70e1a) (w 0x15d42a2839f11fa 0xd74386870f016a 0x248c38984910266 0x2dc078838d092e)) (q (w 0x1f9c355810d0e2a 0x18a43f641438ef6 0x50c25a849f0cbe 0x1244099835d0e1a) (w 0xe3424b89230e26 0x43438a80b701e2 0x2de3bd87e70d56 0x1dec1c183911379)))))) (q (q (q (q (q (w 0x83c0b340f18d56 0x128402081bd013a 0x2b7c26f853d0a86 0x199c417869f086e) (w 0x124431186250c76 0x3c41a1409d860a 0x1c341ae8305013a 0x15d425a83970e26)) (q (w 0xe0c4bf88d70772 0x2dc3bd86ab0836 0x13d2086c0b50fce 0x189c0ef83430336) (w 0x5ac52785ff0f66 0x16b40a581290dea 0xe94389870d06ba 0x1604382836d0482))) (q (q (w 0x235c1dc86a711b2 0xe0c24a83890836 0x1f9c05a80b712fe 0x1c5402f877b0d56) (w 0x23aa078c0f1021a 0x155c1f080fb01d2 0x3c44688ae7079a 0x17c3f380b5016e)) (q (w 0x3c63bd86ab0836 0x1c4c49486610de9 0x2a8c15c897b096a 0x1aac4bf897d152a) (w 0x9041db83e1018a 0x3c424683c30af2 0x1f9c05b805f0ef6 0x57c40a410d816a)))) (q (q (q (w 0x53c12d41338122 0x57c0f541338266 0x50e04885790abe 0xd5c0a189290265) (w 0x43422f82b7135a 0x13344be8a95089a 0x17c078848d12f6 0x2d43bd80b712fe)) (q (w 0x30205ac6ab0fce 0x24e406c8107014a 0x2941f040b782ae 0x46c0b080e100c2) (w 0xf8409c8a60814b 0x51c05280bf0752 0x2c4402f80b5016e 0x13343bc82b70066))) (q (q (w 0x15ec2bc883d0996 0x29602f80b50fd2 0x2de43087fb0f61 0x58205fc0b50fe2) (w 0x30628785751622 0x3c605a8ac10996 0x43605f88150149 0xe5c372863b1039)) (q (w 0x1d7c45d89390bda 0xd5c033892904b6 0x2bc4423832d0e0a 0x2a9428881c30b52) (w 0x78424a810d02be 0x14c42b889ed0482 0x63c07882b70a1a 0x17c41e80b5016e))))) (q (q (q (q (w 0x2162052c0bf014a 0x29429b85350996 0x29605a80bf107a 0x24fa05bc9dd0e21) (w 0xd2c246885f00be 0x17c05a80a5016e 0x29740af8ab6814b 0x125c0f4810d84b6)) (q (w 0x154c2bc80fb0d06 0x2d44e584d5016e 0x17c05a899f0fde 0x14441a4880481f7) (w 0xedc2d1816107ba 0x140c4ec857d166a 0x154c2bc868300be 0x4ce07d80bf016a))) (q (q (w 0x2d402f85970b69 0x3e404f80ba8287 0x1bd207cc3e10792 0x64e38987150bf6) (w 0x6c638283db0846 0x1c140dcc2410325 0x6c41f280e9037b 0x2a9414e814301f2)) (q (w 0xacc10c81610a1e 0x1a0c02f85610a32 0x4cc2a985790482 0x29407d80bf139e) (w 0x93c0c940f9816a 0x143c2bf81610e0a 0x14641db85a90b4a 0x15e412086830ac2)))) (q (q (q (w 0x2fc4e781330aa6 0x20ea0a1c0b501f6 0x1c5437a84911086 0x1f2c38241b18e26) (w 0x12d405a805f0362 0x3142bc82410aea 0xf841ee82b901d2 0x273c09980f90286)) (q (w 0x29407d80bf0aa6 0x7aa052c0b500be 0x2a940ab40bf8a22 0x15bc26681eb01f3) (w 0x20f428685350a62 0x104420280b512ea 0x29420580b7081e 0x1e044b18af081f7))) (q (q (w 0x21242d44133816a 0x6c60f5815f0a22 0x143429a8531098a 0x10243b187b1056e) (w 0x1fc43f783830806 0x29605a80a501f6 0x253405a89ab1675 0x252c1778531099e)) (q (w 0x17c43087b110b6 0x2d43f787f10706 0xf3c2b289c481f7 0x18fc31e87710f72) (w 0x1c6438986e50662 0xae422984390e2a 0x1ec422788ed0596 0xe0c02f80b510c2))))))) (q (q (q (q (q (q (w 0xe7c38787ef0fe2 0x1f5c14241d58e1e 0x167c05281d50e0a 0x140c47682cd0b26) (w 0x21843d8844f01f6 0x1fc41c1805f016a 0x9940da41d58fde 0x143c28181d503b3)) (q (w 0x1fc43f7838301f6 0x15d207dc0b500be 0x756297883d0aa6 0x17c13287cb036d) (w 0x2d20f4c1c3016a 0x3ec0f481ed03aa 0x7a63db80b683ab 0x86434181c502c1))) (q (q (w 0x112c28a85a90af2 0x2dc1bb81e90aa6 0x1b2a0f6c33d016a 0x191c37a847f04aa) (w 0xcc440687a503f2 0x1b942488113073e 0x281c38887150e26 0x56c28781330e0a)) (q (w 0x10e405a85530336 0x8562668132841f 0x6cc35382178a66 0xdfc1ae893b041e) (w 0x273c2a980a50e1e 0x2d40ea8383107a 0x16a2107c0fb03da 0x6ca10fc50f038a)))) (q (q (q (w 0x154c107821f0f96 0x2d402f81ed107a 0xc6445941ed81f6 0x14dc132850d0996) (w 0x3ea107c8690a6a 0x5448d421f8aea 0x18d4252861907aa 0x1a34347830b0ee2)) (q (w 0x1d0c248853d0cd6 0x138200ac7310e8e 0x14f4268868d0a36 0x5438a87130922) (w 0x25c10f85450f76 0x22cc53c800905c2 0x23b418c82b91156 0x10e40cd856104ca))) (q (q (w 0x83c05b848d089e 0x29407d81d503da 0x15e200ac0b500be 0x29c4476421f923e) (w 0x123422780150443 0x7540f6820f016e 0x3ec05280b500be 0x5441380b4802b)) (q (w 0x1a0c10f41d5816e 0x234a0f6c7970b46 0x2b0441e82b711c2 0x83c2a981ec841f) (w 0x140c05280fb00be 0x5405a857d03aa 0x17540d2826a802b 0xe7c089881d0c86))))) (q (q (q (q (w 0x2a940eac7110dca 0x1c142bc821902c2 0x1c3c2998217099a 0xadc2a98a4d014a) (w 0x3ec1bf80b506f2 0x1a9c14583830e2a 0xdfc1bc82b70aa6 0x11fa0f6c0b501f6)) (q (w 0x1b4c3d283f30c8e 0x1b9412a839f0662 0x10e449d81930e22 0x1a9c10b85a90e0a) (w 0x29340f685790482 0x1c3c1ae85190ac2 0xadc4e78553014a 0x3ec1c1837f06f2))) (q (q (w 0xadc4e78b3b016a 0x3ec05a837f06f2 0x13344f841ed802a 0x14342658912841f) (w 0x2cac29a88690a6e 0x2d4288891e842f 0x16a42be8a76843f 0x130429685710b46)) (q (w 0x14c2121c2170996 0x29410f82430182 0x7b4107805f016a 0x132c50a40c181f6) (w 0x30443087b11582 0x15ea060c0b501f6 0x14440b042478a5a 0x92605a85a7109e)))) (q (q (q (w 0x1bd424888571031 0x1c142aa8761034a 0x1c4c124857f0af2 0xc64196870f0e2a) (w 0x1334180890f108e 0x238429888b3092a 0x85c06082471582 0x29405a805f03da)) (q (w 0x268200ac01501f6 0xbc447640c1849e 0x2dc246844f0aea 0x2ab402f80b5133e) (w 0x5405b848d0f62 0x7b602f80fb016a 0x15e2123c29d0509 0x17c4cf8683021a))) (q (q (w 0x43605a8553016e 0x96600a814b016d 0x43605b814f0219 0x16a40d2828b04d5) (w 0x15fc27d87150e0a 0x1d443e48525133e 0x190c31f85d50cfe 0x112c1ae805f086e)) (q (w 0x154c2ba84b50e2e 0xcf400a80b703d2 0x7b418080fb016a 0x260c48f85a484df) (w 0x181a13bc0b50afa 0x9e63a8814500ce 0x297405d80df0142 0x1c5438b805f01fe)))))) (q (q (q (q (q (w 0x15fc10c828b0e0a 0xe7c13782771242 0x1a0c2bc80a50e1e 0x7a422580fb0aa6) (w 0x7b41be833d06ee 0x96405a8015016e 0x9e602f827881ff 0x17ac27d86790a49)) (q (w 0xa2c0b181dd0b52 0x9e454180670ea2 0xeac05780ab028a 0x29405a805f0b5a) (w 0x19c3c3852484f3 0x8fc0a281630ea2 0x27c05180a109f6 0xf2407f80bb0b52))) (q (q (w 0x434127825504f2 0x248438a857f0e0a 0x17c2d6826f04ee 0x96438b844b06ba) (w 0x15d425a85790d06 0x154c052870f073e 0xdf40f480fb016a 0x2dc0f68377067a)) (q (w 0x15fc3ee409f802a 0x1b9404f81130e0a 0x2d400a80b704b2 0x1fbc20c80b6802b) (w 0x1fc4107821e813f 0x17c4ac809e8143 0x14d205dc015016a 0x143419d815500c6)))) (q (q (q (w 0x18e3d882b7084a 0x44c0d281f104d9 0x4fc2ea86e50166 0x283431b814b0276) (w 0x1c03183b50782 0xd4c15c801507d2 0xe0c02f80bb06ae 0x1c14052870f0fe2)) (q (w 0x4d42be87150afe 0x226c1ab87cf016a 0x18e02f87f10706 0x104c4598abb056d) (w 0x20544a340fb8706 0x73c28682b7077e 0x18c459821711c2 0x2d405280150176))) (q (q (w 0x93c58340ff80be 0x143c5a885a8821b 0x125c50c810d02c2 0xde432e8755128e) (w 0x5441e83bf016a 0x5560ea8704821b 0x16a455281330516 0x2ec05a815b0a1e)) (q (w 0x541df80a50e1e 0x5c51541d58e2a 0x28344e98115022e 0x1ee4405826b1416) (w 0x69433786690baa 0x2d42c287050246 0x1c54248870f073e 0xa840aa41ed8e26))))) (q (q (q (q (w 0x5842d481330516 0x2d42bb84cd0a56 0x14ca0aac7150e1e 0x8640b0818f0fea) (w 0x64a0c7c0b500be 0x16942bf87050182 0x5541208573031e 0x1d542b0851903aa)) (q (w 0x20f41df83790cba 0x2ec07d80ff021a 0x17c05a80a5002a 0xcf40f4406380c6) (w 0x1ba44a48a0c8183 0x1f7438a857f0e0a 0xae40338751133e 0x294387835106ae))) (q (q (w 0x17c05a80c107d2 0x2dc3f780150826 0x18e031871700c6 0x4bc25081d3010d) (w 0x69c06380170fd6 0x10c428f851b034a 0x13945058a0d086e 0x213431a864109be)) (q (w 0x1a3434785db0ee2 0x5e248839f0d22 0x1754372811304d5 0x694272866f0296) (w 0x16a42bf828b0e0a 0x5c29e85450b42 0x1b4c197839f0922 0x1c5c58a841d082a)))) (q (q (q (w 0xc041f480b5016e 0x220436080a50e1e 0x5e05d801500c6 0x15bc26680bf0b51) (w 0xde428682170a62 0x5405280b500be 0x105440a8154817f 0x29402f8319121e)) (q (w 0x220405f82b7077e 0x30600a80630176 0x30429984fb03d9 0xa841518161099a) (w 0x2d409b828b053e 0x124023856107d2 0xc6400180a500be 0x2fc15b83c1075a))) (q (q (w 0x5403180bb1102 0x2fc20b841502ae 0x18c4408713002e 0x5e26b80bb002a) (w 0x1fbc18483831221 0x17c26b80170fe2 0x18c05d80a5016a 0x1fbc20980b6802f)) (q (w 0x2d4187865d056e 0x11e03180bb002a 0x5e02380170e29 0xf044a380a11525) (w 0xadc20b8051077e 0x220428680650632 0x43457d88e1039e 0x5405a87f1016e))))))))) (q (q (q (q (q (q (q (w 0x12600b80630176 0x2542032c11315c1 0x143c14c81610e9a 0x2d42bf85a10b4a) (w 0x1943f140bf8fde 0x1c3c38280c1873e 0xd6415c8497017e 0x14c02680510706)) (q (w 0x11c18c87ef000e 0xad41df83bd0826 0x541f480a500be 0x12400b80630602) (w 0x2d40d88534808f 0x1463f78531098a 0xe0c1d08881065e 0x5405287ef084a))) (q (q (w 0x12400b80630176 0x80c44840fb808e 0x27e207fc57d092e 0x17b43d482691232) (w 0x2cc58a81f103ba 0xa8c061813b027e 0x16a414580ff02c2 0x2a7c26481630012)) (q (w 0x297c25484b30ade 0x10742d68067069e 0x11c1d3857d092e 0x1c14188832f014a) (w 0x18c00a84151576 0x15fc07d80170092 0xae40604017816a 0xfa438280170efa)))) (q (q (q (w 0x11c0318301002a 0x29405a857f0e1e 0x22043ee804900be 0x5405d80630092) (w 0x2da00bc151002b 0x11e00a8387070a 0x14d44a5809106b1 0x5e00b80b68093)) (q (w 0x6e2024c0490f61 0x15844708579049e 0x1243f8870502c2 0x14d4298819103ce) (w 0x15fc00a85930b22 0x11c09a80b50afa 0x12600b851900be 0x2c442bc80a10b51))) (q (q (w 0x2d429a81e702c2 0x12424687f116ba 0x5c00a805f008e 0x86c0a183c880c7) (w 0xadc2ba85790486 0x14342ca858f02c2 0x2d7407880630a1e 0x54024848d0fe2)) (q (w 0x17c0238135016a 0x21340914049802e 0x14b4319898512ce 0xae43878217141a) (w 0x14340b088ed12ea 0x11c2bf84fb0a1e 0xfa42be849700be 0x2d7405a81350092))))) (q (q (q (q (w 0x18e00b80150fe2 0x25d453d88751385 0xae43be40a191da 0x1a7c45d849f00ce) (w 0x29633786690bea 0xc0419d808d06ad 0x28415a80a509ca 0x12440d282131172)) (q (w 0x15cc38981610b52 0x7840f384b50ade 0x18c29a853111c2 0x1fc4382871516ba) (w 0x2d42be857f002a 0x5c02f8047026a 0x18e00a81510092 0x256403188811401))) (q (q (w 0x5402380170092 0x11aa00ac0b500be 0x5438640178c82 0x13ec4998632808f) (w 0x124415f82af12b6 0x199c0d28ade8093 0x1244023849f0cb2 0xe8c0fe813c80c7)) (q (w 0x6a40d0809a811b 0x9ac59e846a8137 0x19b42ea8641014b 0x23404d8adf0cde) (w 0x14f2059c3050b0a 0x19a4340880b0766 0x26c3e38adf0736 0x2cc08b81150b86)))) (q (q (q (w 0x161403182bd0586 0x11c05b8519016a 0xecc42a409b8922 0x19a4405842d13a6) (w 0x6a405240b389be 0x45404640a5822e 0x10dc0598430811b 0x172c34a861b0736)) (q (w 0x6415e80a5011a 0x1a7c32084a1093e 0x19bc334866d0baa 0x12d42b7809b09be) (w 0x25d418e850d0a62 0x161424880490e1e 0x158405b83e9016a 0x1c5402383050fe2))) (q (q (w 0xcb430f40198e26 0x15f432e8503145e 0x2dc3f880b50032 0x2aac2b781328033) (w 0x1fc405a85030f32 0x15bc10a408d816e 0x26e05b87f10a62 0x1c3c02383e9055d)) (q (w 0x13ec2868975014b 0x1c1404687150136 0x1fc405a87130032 0x25d40454019816e) (w 0x130447087990a1a 0x1fc400a80b50032 0x544de4019816e 0x15f41ff87148117)))))) (q (q (q (q (q (w 0x23602380b50b5a 0x26e05a805f0f95 0x26c382808d0b69 0x640f0835d00be) (w 0x1e6c11b87128167 0xd7402380b70fe2 0x29446187128177 0x188c33384df091e)) (q (w 0x11c00a83050686 0xe2c32e871506ba 0x1c3c05d84fb016a 0x2cc3f8838f080a) (w 0x29600c80b707d2 0x2ee2d4856f0f25 0x6941a18a2109c9 0x101c38a8491060a))) (q (q (w 0x11c05b80b50e0a 0x30414f81568183 0x8dc38784110176 0xcd43cd8713092a) (w 0x2d405980a50726 0x2dc3f883e9002a 0xbd43aa835d008e 0x4ac3df40a58032)) (q (w 0x1c3c1ae83e9073e 0xe3c18287f1080a 0x641c5865d0e2a 0x125c02380b7016a) (w 0x294045838b0cba 0x6600c80b7016a 0x32c37a40a58916 0x1416d40b38da6)))) (q (q (q (w 0x14dc0c380bf095a 0x584389819b098a 0x143c14c82af09c6 0x15fc49e85a509f6) (w 0x10dc08480650e0a 0x18cc317884d0c76 0x2941df82b307d2 0x125c38a8047060a)) (q (w 0x1974201870f073e 0x2d400a83bd056a 0x214205dc0190826 0x17d442681d71062) (w 0x69421b86430c7e 0x4d42bf870500ca 0x1c4c15c84b302c6 0xe7c05d895b141a))) (q (q (w 0x1c3c38a8305092e 0xad420180470cba 0x641f480b50b5a 0x54402840bb814a) (w 0x25e2028c0a50032 0x2fe15b889505f2 0x2fc227850d00a1 0x2d405d8019002a)) (q (w 0x1c4c024870e80a3 0x125c02887630812 0xfa405a857d0e2a 0x1c3400c80bb014a) (w 0x10e42184051802a 0x18bc27d863b127a 0xc144ad82af073e 0x2d444a87130e1e))))) (q (q (q (q (w 0x54386801907d2 0x113c49640c18e2a 0x30424b80be8187 0x2d402880c30cba) (w 0x14600c80bb002a 0x28ba05dc019082a 0x29405a80bb089e 0x1bf205fc01900a2)) (q (w 0x58c2ea8b450fb6 0x1bb43f986370226 0x1241cf895b0e16 0x2d415082bf0516) (w 0x1c4c0b080150e1a 0x6442b785a90a22 0x143429a8531096a 0x125c05d88c3089e))) (q (q (w 0x2fc2bf857d0e1e 0x5405a80510816 0x126052801907d2 0x582028c1511379) (w 0x17a414e81710302 0x76c0cd85c9050a 0x4440a2806703ba 0x15fc02f85ad0212)) (q (w 0x15c36040a5816a 0xa2c14e81610302 0x113c4c4841d0da6 0x27c3f78413056e) (w 0x15e05a80190092 0x1514271881b0a81 0x15c2d385a509f6 0x113c2bf8989014a)))) (q (q (q (w 0x2d404f8413056e 0x190c2f085f5162a 0x314405863f109a 0x1ee450580cb018e) (w 0xfa41cf84310c7a 0x102c387841d0da6 0x15e02480190fde 0x15c38281a513cd)) (q (w 0x189c3dc800f12b6 0xe7c218863f0c7a 0x16b40a581510dca 0x1fbc205870f07d2) (w 0x12418284d70032 0x15fc0898704801f 0x17c0a585b50dca 0x46421b4057816a))) (q (q (w 0x188c15d863b03de 0x41a187bf0bbe 0x1b040d281a706d6 0x5438b89e7137a) (w 0xc1426b831d07d2 0x324063839f0b5a 0x1b4c205870f02a2 0x104c04f82b7083a)) (q (w 0x600c80490fde 0x4b4264897101ed 0x150437281610a8a 0xa140f8829f053a) (w 0x177420e86d30512 0xf44317882f0c6e 0x4241f4840b0e1e 0xadc22789890afe))))))) (q (q (q (q (q (q (w 0x12404f87ef0826 0x69438280b50032 0x18ec21b800f0336 0xfa400083d10c5e) (w 0x1fbc205870f073e 0x618280490032 0x1242d6815113cd 0x626b80010032)) (q (w 0xfa400a89bd11d1 0x643f7840b0e1e 0x1240008713060a 0x267a000c01902a2) (w 0x6605a800f80be 0x602380010e2a 0x296a024c39f07a9 0x1c5204fc0150b5a))) (q (q (w 0x182c27b86270fda 0xa2c1528269038a 0x29605a884f0b4e 0x4fc09c80550011) (w 0xe5c1f088a901c2 0x18ec13684370336 0x1fb431586230baa 0x2942be8715060a)) (q (w 0x2d4382811303f2 0xae40a586e506ba 0xadc19b88bd127e 0x540a88aaf12be) (w 0x402f80b7091a 0x1bd405a805f0f96 0x15d42c88134814b 0x112c49f82f10177)))) (q (q (q (w 0x405a805f0f62 0x204205fc7ef016e 0xea40028007015e 0x5440748aaf07c2) (w 0x17c05f848d014a 0x29605b8001002a 0x8fc2bf82710b4d 0x94015896b028a)) (q (w 0xbb416d82d901ca 0x2d44cf8a42817f 0x1e841a140c180be 0x58c3a889bd013e) (w 0x267c38a83050182 0xdac00a80b500be 0x124447e409f8d82 0x272060c39f0d42))) (q (q (w 0x1c5435080c10d3a 0x1fbc00087130032 0xe7c38b86c106d6 0x27a00cc0a50e1e) (w 0x2d402f848d017e 0x1c5c05b8001002a 0x10e44de86b4813f 0x17c4cf8715013e)) (q (w 0x1b041b58015016a 0x27e387839f0e2e 0x2d43d884c70175 0x2ee05b87ef0002) (w 0x1c14089810514ad 0xe7c2a281350afe 0xc1405b814b0dca 0x2d437a899f0e2a))))) (q (q (q (q (w 0x29742d440bf80be 0x27c05d814f017e 0x1fbc00080b50032 0x66052870f016e) (w 0xa0a04fc1890961 0x5dc11887050fae 0x125c4de84af07fe 0x58428587510e2a)) (q (w 0x163c2cd809f04b6 0xbb457c85750aaa 0x12341ca814f098e 0x1fbc00a80b50b5a) (w 0x22f438b86c106d6 0x27e000805f016e 0x27c3d8859913e5 0x2dc3f78001016a))) (q (q (w 0x2d42c78134813f 0x12342c98134814b 0xadc052857505ee 0x6445e809f1396) (w 0x1fbc00080b500be 0x6605b8151016e 0x5405a800f138d 0x267c18a400f8032)) (q (w 0x123400a80190656 0x402f80b7001e 0x15c4519400f816a 0x234455885748033) (w 0x22c426089b6813f 0x2d404f858f1296 0x402f83dd002a 0x1fb44fd846a814b)))) (q (q (q (w 0x17fc30086270c82 0x1c1438a89bf1076 0x3a405287f10dea 0x24e41f082b9018a) (w 0x15f4387849707ba 0x2d402f81350afe 0xe7c1cb800f0002 0x26e04d8704816f)) (q (w 0x2d202bc0570fe1 0x17c00a809f155a 0x125c05240bb8002 0x3a409a80b50afa) (w 0x2dc02b870f07c2 0x3c000805f073e 0x252c2614057872e 0x24fc2c8859d0a62))) (q (q (w 0x17c1db83a70aea 0x29605a87f10002 0x154c0e5838f0ab5 0x2d400085a10b4e) (w 0xffc1c7808a816f 0x15d438287150aa6 0x78405b857f0afa 0x294298853306ba)) (q (w 0x3c00080b50b5a 0x2a3c1d340a58fe2 0x64c1d28128816f 0x58435082a30e1e) (w 0x90410f821906ba 0xad42a9836d0b52 0x1c1438a809d016e 0x5402f857f0afa)))))) (q (q (q (q (q (w 0x158402b85190002 0x1c4c26684cb096a 0x1fc400780a50982 0x154c05b40bf816a) (w 0x30405f85a08183 0x400a80b500be 0x3c05284c10996 0xedc05b40bf8fe2)) (q (w 0x29426584c1017e 0x3c000801500be 0xb0c4c540a58fe2 0x1904349849f086e) (w 0x19a433685510d3e 0x1c1424884df10aa 0xeb41db820b1312 0x130415b81610e26))) (q (q (w 0x161425a84cb099a 0x1fc42b0800f016a 0x215205fc715060a 0x418284910d0e) (w 0xb3c1d340c18fe2 0x1c4c4e784a9056e 0x1c5405f84970182 0x13ec287850d0a06)) (q (w 0x3c00080b5014a 0x16d2052c7f100ae 0x26a05fc8d10b1e 0x7841ae871507fe) (w 0xe3c2d6879b0116 0x273c02f80bf11c2 0x3c00080b50fe2 0x26e05a805f133e)))) (q (q (q (w 0xcac1968aab0491 0x2d42be84f1123a 0x18a05fc7f1002a 0x12d4558870f057e) (w 0x4d42bf85310e0a 0x400a80b500be 0x1c4c24a80bf0e2a 0x18e00780a50136)) (q (w 0x2ac404e86a10e1d 0x400a805f096a 0x22c046409d8e26 0x7840b08553129e) (w 0x274299892b0aea 0x405a857f0e0a 0x4d41ae87f1001e 0x2fc38a805700c6))) (q (q (w 0x3c052809b092a 0x15fc0de857a80c7 0x1fc42b08001016a 0x18c26689a3026a) (w 0x125405f85190002 0x18e00787f10136 0x1c3c2a288670101 0x18c21c80bb112e)) (q (w 0x2fc38a83050922 0x125438980570002 0x3c3f880a50136 0xafc04f870e80c7) (w 0x1514334869f093e 0x30442a84df096a 0x140c38a83050922 0x26c389806309f6))))) (q (q (w 0x2d402f87f1014a 0x15c0078001002a 0x22e20d88e080c7 0x24fc25a80810e1d) (w 0x216c4a585310e26 0x112c2c987b10912 0x17c00080570872 0x2d409a857d0e2a)) (q (w 0x142007c063001e 0x12341ae8343002a 0x10dc31f8627001e 0x15fc3828065060a) (w 0x15c031805f0002 0x2d409a857d0e2a 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1056847),(5,63),(8,6125540258811161372208434004705320),(11,1932103070188691482),(12,75264672225047763846856870),(14,118210788769938),(15,109412682498185),(22,1139514072368496787),(24,74961887318280646809354337),(27,14429863999),(30,576511335677280282),(35,1056846),(36,188022327394326),(44,123160269086848),(45,72845455256518530608226440),(48,9334975834338937225364),(50,15099977755),(53,79172421165135),(54,190221350682650),(65,70125962426643834552836167),(66,9187577559523358728417),(69,9187564045975429062868),(76,616568194535689516738900566168),(80,616564870211069025041126121676),(83,190225914150986),(89,100065759387671),(91,69521425955103986492752072),(104,614090803521227667738425557089),(109,15034212505),(117,15772344507),(119,1504261104783187982),(121,1630431723405295658),(124,626471413061271030548827144336),(126,8228094636420958159018),(144,6936818045461833425043),(152,1035928531555762319),(160,1121496924475957398),(172,213308745809960),(179,3800263490556664102922),(183,10469466139),(190,1914089222441615402),(202,9335137998015013798060),(203,1121515067826962569),(204,15705358435),(224,63140926257732844179407098236942032968),(227,118210855911559),(231,1121528813870252205),(236,8634076139976448639147),(242,9187564043226247192749),(255,515043206896254624415253381260),(256,14899699836),(262,9298244509318174744777),(263,1121528812326559913),(264,67102983740807103183405190),(267,626472924403003990072066957488),(270,1103483625746530456),(272,5132029055486026292725938774466764),(276,1396182408629731369),(277,4722645736836559159318),(289,42041886283446800802382559208141193401),(291,9335178504019824165018),(296,9334894774494990540970),(302,1253404),(303,136351858475160),(304,9150670557827942711496),(306,999913480378474635),(307,1414163272303001642),(308,1414163272303001626),(310,1414162721943142426),(313,9224214311701463761050),(330,8523413693231168536710),(331,851283145454321821),(340,12483739711),(355,846849518089030855946956030024),(361,118211392749703),(363,198465338834984),(377,8265136755452319170704),(381,75264155684704447117074579),(385,3099408829990284967942),(390,32039633624114613744893962),(400,123155503587415),(402,1139543212648267957),(404,15200693639617891115056),(412,871585959134056320822714302561),(415,9150666051479267893455),(417,1504246261309063182),(418,1504246261309030414),(419,1504245711217672206),(421,123709286916303),(431,1585337444088799309),(439,126458199138375),(445,116562259992721),(460,3210107309380807507974),(486,1121528813870317752),(488,1540279456911474710),(489,9150666051479267508390),(490,1540278906820018198),(495,76171514195260714266558664),(506,1024093),(509,1837521980254421017),(515,9335137998015013822650),(522,136904298930380),(523,136903761952921),(525,132506252378321),(527,1826902),(531,1558374127755739162),(532,9298244509318174343337),(536,190221686292554),(537,190221686292506),(539,190221015138330),(552,571966081251154743316080877628),(556,1040455771220271273),(557,138553499295900),(558,3023201),(560,1414199006430904349),(561,4722848424660461805623),(562,7140032177226189398194074076061783),(563,1585329197751697487),(564,8634112124783807676454),(565,1558304301116940314),(566,114860719424489438734409757),(573,116010826260627),(576,1585337444088905816),(577,1585337444088905808),(578,1585337444088873040),(605,36573880323514957748928556),(609,9335178530960275210428),(617,623996742093032377856596467912),(618,1040450275608486038),(624,1914089222441812010),(631,16846184619),(633,1666390692912095282),(639,69521425946094587946270859),(644,9335178530411660304589),(648,1139543210836074669),(650,1080994218401956011),(657,576519580202524722),(679,1666400588180938805),(693,4722911475605067776056),(694,1035927977034801206),(709,596757829619396427690647609520),(710,114852675792881974466011165),(725,126456253702278),(727,9334894775043940892811),(728,28455206974),(734,999917328869826583),(735,544988887132012606),(737,213856219643910),(738,69521425946094037854437510),(739,28992077886),(741,224851335921670),(742,224853617901608),(744,1035928531555762310),(745,8486452635694632452230),(746,3547451),(747,3099395317538511470598),(748,3514641),(753,916110691831119367050493263912),(754,229255959691314),(755,1585335795895246865),(759,9298244509318241820880),(760,4722830387719816167438),(762,3547439),(764,14564352146),(769,3547447),(775,13872496542762679066649),(777,3187015),(778,1130521717258764434),(779,218258695880776),(781,224306009833544),(782,13577452223124608966736),(787,3481935),(788,3514703),(792,9335178533709792256157),(794,3514711),(796,73752592532275843088703636),(800,3514715),(804,13651712112013326565426),(807,576493741612130330),(808,9298122867041077305433),(809,8302003220902327795859),(811,122060220260487),(814,1139543212648243404),(818,1121514516997619865),(819,3416427),(826,4722929496600244346909),(827,37480832969660159670714408),(829,6899911046515666509959),(830,69521425950597084236365958),(831,3481969),(833,136905573990569),(836,5050894460773104542368099266248726),(843,68725987016766),(847,3449191),(848,12322906983028797079631),(850,563016480049315900),(851,9187577559523492823249),(854,4722875446807444832273),(856,126458200178759),(857,28186771518),(859,4722830402015615115326),(860,623996742093032377856596476104),(861,1126003273486385309),(862,7600761199081552486428),(863,1035927979517337616),(870,119310837670039),(871,1126029113016270957),(875,1117015867252736089),(883,114912791191690),(884,1360145915297792014),(885,138553498763357),(888,138548934877277),(896,1116992771535577142),(921,7896134288640320413774),(922,9298167937122211668057),(927,1711436585998180381),(934,1085494518957400233),(936,9664602161),(937,9335106446426121650314),(938,14832836817),(939,999912930287362190),(940,999917878962176071),(946,27717009470),(947,76473782561672416254722220),(948,4722911482202137542712),(950,576514084523606078),(951,563016477834625053),(952,3481959),(953,4722848424659320815654),(954,8486344547652093501574),(956,972895730972352647),(961,13614057440757258764296),(962,11142297325370740178986),(964,28723642430),(965,999912927065718923),(966,1585329197751664657),(968,118209782169742),(970,999917328870744214),(972,1139543212648366288),(973,1121528814205984944),(974,4462655056206179551408873255616652),(975,3514721),(977,3449143),(981,128657693171867),(982,563016479780880440),(983,1040449725382910154),(984,139103322218696),(985,3481903),(986,576514084792107070),(988,3449175),(990,576517380843634702),(993,1139543212648112304),(994,1121530462063755417),(995,213310893555784),(996,2048225),(997,16980361403),(998,9335178533709792370861),(1000,9799065678),(1001,1491007),(1002,76473192009125537338515594),(1003,12550627462),(1005,1414163272303042586),(1014,1504261104783188038),(1019,4722848418612812308542),(1020,1053965465020031072),(1022,9150670557827942449320),(1023,1843224),(1024,132505715417264),(1029,3449203),(1031,132502963200105),(1033,102265051635847),(1034,101716705247376),(1035,563003285238792254),(1039,1085497268072161446),(1040,1126002723596443802),(1041,9187491980683735875734),(1042,1135037413930541228),(1043,139103993340111),(1044,3947837442596651810822),(1047,3416435),(1050,11142315339769518014478),(1051,8191291231259122057351),(1052,1666400589724663858),(1053,1396148323836420118),(1054,132505379938511),(1055,136351858401432),(1056,1612345298024710199),(1058,1121523862846480534),(1059,1139543212648317098),(1060,136355885293748),(1061,103916131229846),(1062,3481963),(1065,544988887400448062),(1070,15033663581),(1073,1139547609419407541),(1074,14020088508102268911676),(1076,1121528813870252208),(1077,8892375597952793968813),(1078,136349642858551),(1079,1130531065322496166),(1080,85770296074299),(1081,9335178537559492362413),(1083,69521425950599287017750671),(1084,69521425950599287017750662),(1085,12483125291),(1086,1040449725517127830),(1087,1126029662772084842),(1089,1666456662535790647),(1090,13577366650333239574576),(1091,999913480378343563),(1092,8486340044052466122886),(1093,1008923428546789520),(1096,1040455772025569414),(1097,1121528813467541680),(1098,123709622509772),(1100,121510196502728),(1101,1085491219147604103),(1102,1135044010866049236),(1103,126455716831366),(1104,27918336062),(1105,9224425981983864340618),(1106,576493191252230170),(1107,38690090731581227435180057),(1109,999913480378728583),(1110,1126028563864576147),(1111,118211392782471),(1112,69521425955105635693084872),(1113,69521425946094587946287304),(1114,69520909405732027682111622),(1115,1121520017039089872),(1117,91282533493058972573630478),(1119,13208413754460270772294),(1120,824256049930616982),(1121,75264524642109967430238414),(1122,1121523315976634537),(1123,76171514199766513923932342),(1124,1121523315976364201),(1125,8560329705974331457736),(1126,1040455772629557383),(1128,1121530463808970968),(1132,9224435015574619799756),(1134,4612194984014522073136),(1135,1040450275608510671),(1136,1121528814205984976),(1137,100953275899619970961244239),(1138,101167352135815),(1139,827014676889547567651753648142),(1142,8634076139976448901318),(1143,76171219020329538498928782),(1144,76473782561672416254984396),(1145,1126003273486450845),(1146,12282159242),(1148,118209782145162),(1149,1035929081647349937),(1151,8892344075504718643412),(1152,9335178535360469491900),(1154,576493741612023834),(1155,9224218816401273946282),(1157,549710667369743574252695142414),(1158,123160135016604),(1159,569519521350406864456052703371),(1162,4722722307926835838990),(1163,12618009843415447429145),(1166,76473782548158868056817868),(1169,75264524642109967228846280),(1170,999917878961684563),(1171,126457998663827),(1175,123709823844560),(1178,9224435015574619922637),(1179,2048215),(1180,118761685926041),(1181,139103053611165),(1183,999917878962192582),(1184,1085494518957547718),(1185,203424885801010),(1186,15772401851),(1187,1121530463808970936),(1189,132506990485703),(1193,75564763627951440673325202),(1194,9224214310052061986962),(1195,76473450479736795956920521),(1196,9335137990867584409801),(1199,122060220801225),(1202,576514084792041534),(1204,837770147146154130),(1205,127006076756103),(1206,9187519002281500024982),(1207,9150233632238566301712),(1210,136903762043084),(1211,1121523315976560841),(1213,1135044010866090200),(1215,1135044011470029001),(1216,8892389116998885998797),(1218,1139547610493149365),(1222,576524530555174974),(1223,626472924513770026206316077244),(1224,968376736503939206),(1225,842273746773524627),(1226,968376736504135827),(1229,130304208887976),(1230,1139539913106366621),(1231,16980467934),(1233,1121528812863414441),(1235,9335174030111171870889),(1236,1139547611365474472),(1239,1139543210835968173),(1240,118761685926086),(1241,130307229155533),(1246,13825605647),(1247,136351656902713),(1248,1044962122311327951),(1250,1612347497450889286),(1252,1121515068766748853),(1253,9335174029561080512725),(1254,76473745650164371560169672),(1255,9335174030110903435477),(1256,1121528814004134022),(1258,1139547611365736648),(1259,1842002487586930694),(1260,1139544862318485724),(1261,999917878961627271),(1263,1040449725517127863),(1265,100066833784975),(1266,576511334804840477),(1268,8191327264458147291283),(1269,9298244509318241714379),(1270,9187564043225576104141),(1271,8670969628123868012742),(1272,1085495067505270953),(1274,128654740119690),(1275,8523368657784717525126),(1278,114363102445710),(1279,114363102445713),(1281,1139543212782157992),(1282,130306356682952),(1284,100949475365900790123339790),(1285,188022394642454),(1286,188022394642502),(1287,134704335896755),(1291,842273747645841542),(1293,134705007132872),(1297,968376736571383955),(1298,8892375600151817486536),(1299,1121528813870399686),(1300,1121520016837714127),(1302,9187582063123053093072),(1304,1135044010865787060),(1305,837770698043064486),(1306,116008611299462),(1307,968387729405624455),(1308,129205167079563),(1309,1139540462862303419),(1310,9187564045425740357849),(1312,69521425950597086450991251),(1314,1896072624640639014),(1316,75564763632450092297044119),(1317,98416425255046),(1319,1396148323836420134),(1320,1630427866859126826),(1321,1040455773166624934),(1322,8523413693780991590534),(1323,1666395639640449079),(1327,127008760782983),(1329,963870386017198219),(1330,9224457533572421099693),(1331,101167352037514),(1332,1035951071812124711),(1333,1121528813870399654),(1334,8486470650642897723526),(1335,1585346242061148257),(1338,1053969871657156776),(1340,1049465171377447046),(1341,1035947225669755014),(1342,1121528814205796553),(1343,1126029114627170474),(1344,188030850367510),(1346,111225898279992691517685777),(1349,9731579997),(1352,9335169523759611076788),(1355,1080990366620844071),(1356,999901931882307726),(1357,118761685925912),(1360,1630362445917470779),(1362,9335151509361906786461),(1364,1117015863091470423),(1367,1080981022584717456),(1369,16443400338),(1372,27717009467),(1373,9335174030110903509197),(1374,8560298174177856389209),(1375,1008925627905581208),(1376,1121528814205788361),(1377,136903627759817),(1379,1612347497450889254),(1381,37783101309046415067316241),(1382,576514083986563101),(1383,4722848424659589251114),(1384,576494840385454118),(1385,4722875442959758254142),(1387,71032878404550149320851595),(1388,999899732926161038),(1389,12618581870388051640342),(1390,23287824446),(1391,1630361895557521450),(1392,1843228),(1394,10469777501),(1395,9298280541963484332243),(1396,9187564045425672847533),(1397,576519580135342106),(1398,4949432886693967323635782427803794),(1401,111225787599529898527817745),(1406,8523238036351483216022),(1408,128105185681579),(1410,1612347497450889271),(1411,9187564043226314096808),(1412,1008919573410086987),(1413,1187864),(1415,1085497266461581488),(1417,1187868),(1418,16107307057),(1421,1842038771873669164),(1425,14314948153214964662301),(1428,9335174032310597722319),(1429,1139543212648169648),(1430,1085495068646301872),(1431,1126029113016328365),(1434,1139548160517415093),(1439,936862535235256395),(1440,2048207),(1443,127558852329543),(1444,138544975380542),(1448,1121528813870096557),(1449,15704121419),(1450,231453103939606),(1454,1121528812259319953),(1456,8560329705972183736487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e46289a7092d 0x11a00ac9cf0115 0x73c0b040018002 0x3c2aa870d107a) (w 0x26a2023c8d1139e 0x15ec2ba850f041e 0x133450140518a62 0x15fc5a0405780a2)) (q (w 0x144266816080bf 0x20609385ae80c7 0x16a412d83b71271 0x1e4415b85530af2) (w 0x221c1ab890f0622 0x132c004847900f6 0x18c2888051099a 0x642d1408b80ae))) (q (q (w 0x249c4f482428033 0xb400c85b31466 0x1c1200cc535113e 0x22641ab80671176) (w 0x90c2d480d307c2 0x1334265857104b6 0x16c43d9853503c2 0x512016c5b30002)) (q (w 0x24fc1f0834f015e 0x1c243de86f2811b 0x384046409b9176 0xadc19d835914f2) (w 0xb42bc85530b22 0x19c26581cd0b66 0x1f4c2d887b30136 0x211c028808b0032)))) (q (q (q (w 0x18c0e18511092a 0x402b853503c2 0xadc19688b4805b 0xb42d185a70aa6) (w 0x16c43d9809b00ce 0x1f4c0f084cb0002 0x211c028808b0032 0x18c0e18511092a)) (q (w 0x6412880570a6a 0x14d40e180510116 0x6602b80630a22 0xa1c2d387ab1155) (w 0x14103857f01fa 0xcb423c88aa805b 0x168c2d38553056e 0x5ac4e286fc8117))) (q (q (w 0xae4389808d8946 0x19c04585b306b2 0x16c434f87b30136 0x43e9802d0d66) (w 0x78402884cb096a 0x14d40e18495108e 0x15c03185110032 0x144412188fa805b)) (q (w 0x15c42d1408b8ef2 0x144404585b311ca 0x17c104408b8a6a 0x64002802d0116) (w 0x66028805700c6 0x10ca016c479042d 0x221c3c54057873e 0xf2431c83a50012))))) (q (q (q (q (w 0x16d42c9821711da 0x143415b852d0436 0x15542bc85030996 0x18e23c80510032) (w 0x1c4c15c869f0119 0x7ac03c83590d66 0x18c59a85350afa 0x12d400082430ef2)) (q (w 0x93c154815f099a 0x642aa85790432 0x11c23c805f00a2 0x11e4b287108033) (w 0x140c26140518002 0x584151885c80bf 0xd7410c82a900a2 0x10e402340518afe))) (q (q (w 0x15e43418051131e 0xe0c1ae80011652 0x11e5a0857f0552 0x93c4d180f902c1) (w 0xe0c1c3857904aa 0x2ca402386a706fe 0xcac46c40198032 0x7142d3404789e2)) (q (w 0x146287884714ca 0x18e29f880b0d65 0x19e200cc0190e19 0x12a2045c5290eca) (w 0xb1a046c8cb05da 0x18d41ea409b873e 0x27e4738342813b 0xe7c052c5e51141)))) (q (q (q (w 0x2d631385b0815f 0x120205dc17d0b61 0xa6c14b40bf887e 0x15d410e857a8183) (w 0x31e42685b08187 0x120a064c47301b5 0x43b240d386ea 0x2b7c29d843681e3)) (q (w 0x15543b340f7860a 0x92c3b440f982be 0x2ee18280ba81f7 0x1c4a07ec39f084d) (w 0x2d435040ff917e 0x4362a38674820b 0xba088c2930d49 0x624047801b0202))) (q (q (w 0x15ec17f84b106b2 0x11c420c84c70596 0xbe49284328037 0x254a047c0c709c9) (w 0x1ff2063ca39035e 0x2292080c15b0a1e 0x16e43c4411583f2 0x48e32e80188233)) (q (w 0x4a659581910f31 0x23ca095c29f0d75 0x2914359412d853e 0x18e2488062825f) (w 0x1c8c39084f30e39 0x4d63fc87368267 0x272a09cc2bf0091 0x1e2209dc34b1452)))))) (q (q (q (q (q (w 0x2a0209ec0010016 0x1acc31a880b0c92 0x2c387839f027a 0x8cc06281f10002) (w 0x2acc2bc414381d2 0x402c41558bf2 0x1c6c27e871480b3 0xd120b8c0010a42)) (q (w 0x624139417786d6 0x200420d842082fb 0x251c1e68869077e 0x63e27785b48303) (w 0xd620c8c3d914f5 0x8f20c9c35b0656 0x13cc38741a18286 0x202c0d3c7150e26))) (q (q (w 0x1c5403187128353 0xfc424040638002 0x6860d08238835f 0x6820d8c07d0289) (w 0x26020b9c17304a6 0x15fc09541b9856a 0x6e1be801a8257 0x4b20dec57d1201)) (q (w 0x14536412d8afe 0x73623c878a838b 0x34a0e9c2ad0f09 0x16ec05f40d38b82) (w 0x6c623c81b0817f 0xca20eac0050ee9 0x1c3ea41d78b82 0x4362db810c83d3)))) (q (q (q (w 0x24720f6c00b08d1 0x401841ef8afa 0x7f600585c68063 0x18a063c007018d) (w 0x11d42c540638016 0x64601481908407 0x7b2028c57d00a1 0xab42f841ed8002)) (q (w 0x83e2e08ad28417 0x17a071c0e31481 0x1604063405f8afa 0x84e21f8450818f) (w 0x8563ab8a0506ad 0x4ba10bc0b51411 0x1942097c737026a 0xf2c2428483087e))) (q (q (w 0x14d45808530826b 0x11e53f8505008e 0x8760bc81870851 0x7ba10fc1871181) (w 0x10fc3944047808e 0x8de18f830c8467 0x7e04a8153003d 0x28f400d8a1b0919)) (q (w 0x11c41c181b9010a 0x1d54512401b8982 0xd9c3864085877a 0xbf408341538e2e) (w 0x14c42c985ee8373 0x9260fc876e8487 0x3f2128c0010079 0xeaa07ec00115ba))))) (q (q (q (q (w 0x11cc3e542598156 0x1b0458a8af284d7 0x110435e426f8e2e 0x1d62138c7b50eda) (w 0xc9c26f427388ee 0x1e0c2944277863e 0x1bf213cc2e905d6 0xfc43b6427d8ada)) (q (w 0x74e0d281d28503 0x151c4328663097d 0x1c6c14585cd07ea 0x14f42bf827f03e6) (w 0xe5c45680b10a86 0x61417282b907ce 0x135c2488b050ee6 0x82c3de81bb02d6))) (q (q (w 0x1a8c23b814500ce 0x1a7c450882f0eca 0x1bd400580010d66 0x21e41a784f88377) (w 0x160414480b107ce 0x51432b81bb0e2a 0x6ee24a871308ee 0x6ec00481cd0cf9)) (q (w 0x6ee23b81450cae 0x1e2415c8629068d 0x1c5418286150507 0x1c06387d112aa) (w 0x514033800b0002 0x21a438c428588ee 0x119c3da87170802 0x1c443698ae50c8e)))) (q (q (q (w 0x52404980910eca 0x1c3403f8151029a 0xa1e0a2800b0002 0x125c05885810511) (w 0x241438a5510fa 0x51432b81bb050a 0x63c52a41bb88ee 0x12c1058713050e)) (q (w 0x1bd432b81bb0336 0x11dc0a280670002 0x16040d6817c831f 0x40c17d883e82fb) (w 0x6d4143810393ee 0x26542d5817d092e 0x195c02580091446 0x5f623b8145031e))) (q (q (w 0x2d4438882130e2d 0x1c3403f871902a2 0x2c2e881030d4a 0xfd4145800701d2) (w 0x8642bf81610e36 0x8140c4827f0512 0x8c24b87151446 0xa0c1f341038f22)) (q (w 0xc141fa890b0bf2 0x1c5423b800b0002 0x5d42d7871a831f 0x1f440e6867d031e) (w 0x3a401181030012 0x40e3c8806708ee 0x3a423b818f0401 0x40c4c987d100ce))))))) (q (q (q (q (q (q (w 0x3ac0be80e90f22 0x4a40f540eb81d2 0xdbc48a41039656 0x1620bec00b0002) (w 0xc140be418f88e6 0x24d40f7417d8e2a 0x175a0ddc57d0a06 0xe6c56f80410586)) (q (w 0xd1c13b82e30746 0x3bc3fb849108d6 0x16c44268627060a 0x2c1a020c7890c82) (w 0x3be535879b030e 0x61e1c283831629 0x1e62100c4b71609 0x11c402c421380be))) (q (q (w 0x1c5c58a88848433 0xa1607281b08507 0xa44b442878212 0x10dc180835b0056) (w 0x2c3c48641073e 0x1f4414382190002 0x2512143c009067a 0xa4e38782870432)) (q (w 0x23c42d082b50429 0x1c4438d889b0afe 0x10e457284470602 0x47c01e84370dca) (w 0x2c3e882850212 0xcf410c839f0002 0x12441cf898d0a8a 0x4f432088cd0e26)))) (q (q (q (w 0x24000800b092e 0xa4c38a870f050e 0x8560018005007b 0xb4a10cc63507a1) (w 0x85610a800311f2 0x7f2010c021106d 0x1e3438b41fd8002 0x152143c7110d82)) (q (w 0x221c188805d04ca 0x9c51b405580ea 0x9e5298a5513c6 0x15ea02ec193056d) (w 0x172149c4cd13e2 0x5ec0d0405d85a2 0xd8c30d4297879a 0xfec3da876d0876))) (q (q (w 0xa7e3c4879f06be 0x40e081851110e5 0x8ea02fc7c300bd 0x155c1e442a184aa) (w 0x73c260808c854b 0x17e02f8b2a854f 0x21a4260834d0951 0xaae1bb89ee8553)) (q (w 0x13044348b2d0119 0x3ae3eb80ea855b 0xe7c38d83f50fed 0x1c340c785b50afe) (w 0x438a800b0e1e 0x3f40a4816e831f 0xa540b181df137a 0x17d438784970006))))) (q (q (q (q (w 0x69400580010b8e 0x2c5437442af8e2a 0x63c15787048567 0x7dc1ce8542831f) (w 0x19c433985c30c2e 0x61428e85010cee 0xb9401f8013037e 0x17d456381df15a2)) (q (w 0x20bc2d887710b8e 0x124404783231142 0xfe0f08b2c8027 0x29205ac0b50fd9) (w 0x7e4352864f085a 0x30c55441bf8a8e 0x10f43e341df87d2 0x66c48341f78876))) (q (q (w 0x8862398220855f 0xaee36c80cb15b5 0xaf623b88770289 0x2cfa160c47707c1) (w 0x283c1f042c78572 0xb361c183568597 0x2d8425542cf88e6 0xa340fa826885a7)) (q (w 0xb5623b899e84d3 0xb661f4840b1501 0x1e22110c44f0441 0x404542db8002) (w 0x3fe07f87168117 0x1212172c57d14e9 0x424042e78002 0xbb6000856685d7)))) (q (q (q (w 0x149a177c0010ad1 0x424142f18002 0xbf6000852885ef 0x8aa17fc0010f69) (w 0x4453422b8002 0xc2600085c6860f 0x2282185c0010d65 0x42d8430d8002)) (q (w 0xc4600087f6861f 0x1ada18ac00108d9 0x455c43178002 0xc76000876c8637) (w 0x1dca18fc00113c9 0x44c643278002 0xcae0008a848653 0x148a196c00112c9))) (q (q (w 0x4566432f8002 0xcce0008ace8663 0x1ef219bc00115a1 0x40e0433b8002) (w 0xd0600089048383 0x118a1a3c00108c9 0x432743498002 0xd3600086ac8697)) (q (w 0x15aa19cc0010671 0x42c6434f8002 0x34600080d086a3 0x452105c0010415) (w 0x404741158002 0x2ee00080ba811f 0x6ba082c0010209 0x409a41af8002)))))) (q (q (q (q (q (w 0x4be000812e826b 0x85a052c0010149 0x413842178002 0xd4e0008aea84e3) (w 0x9e207dc00101f5 0x402042798002 0x2be00080ae8083 0xa0214fc001053d)) (q (w 0x400942818002 0x2d600080b48027 0x772000c001037d 0x53401941bf8ea2) (w 0x28c00281070316 0xb2a019c2310152 0x1f1433280dd0822 0x6e206ec5b304aa))) (q (q (w 0x15ec10480330146 0xf92019c25510c6 0x1e8c185410788ee 0x6e6220873c8317) (w 0xcb2118cae508d5 0x5c16d42cb887e 0xbba00bc00b088e 0x62c11742ef8a8e)) (q (w 0xd7e18a86e48317 0xd86187849109c1 0xd9600587210e46 0x66c27d800b0175) (w 0x13ec0cd84eb06ca 0x16cc05b88b08177 0x13ac05d8714816f 0x13ac0e481b28177)))) (q (q (q (w 0xd9e275871486cb 0xdb619c814b1611 0x7e09b80b9003e 0xdf62d9840d0919) (w 0xdfe2d986cd0289 0xdfc49c81ff02ad 0xdf412f8aec83ff 0x7c2ac83a903fe)) (q (w 0x138c16d879f0afe 0xdc4cd830f109a 0x12ac14a84c50a5a 0x13ec463821d1122) (w 0xd9c05d84970336 0x11402780070006 0x209413d82750096 0x144c28b8335056a))) (q (q (w 0x72427583650afe 0x93406b8afc803f 0x125c00f874d1336 0xd942bf85130176) (w 0x51201bc1c909d6 0x125c2d98295046a 0x15fc2ac82231322 0xa5c366884483ff)) (q (w 0x1d342608a27049e 0xdc05e81fe8447 0x9ec13a804b009e 0x266c1118007056a) (w 0x144c28b801f0e9a 0xc1b281c90afe 0xde27584970176 0x213404a836d09c5))))) (q (q (q (q (w 0x1e7c19b830f03c2 0x15fc0058163027a 0x2e410d80350472 0x266c1118037026e) (w 0xac419a801f0e9a 0x9ec41285170a26 0x12c1b2857f04ea 0x13ec001804f008a)) (q (w 0x13ac24b81c90336 0x13ac0da83670176 0xde40ec401f8392 0x72427585b30a2e) (w 0x15fc0d94035803e 0xd60e484eb006a 0xcd42bf8265036d 0x7c01a85150a26))) (q (q (w 0x7e2d984eb0392 0x1bca01ac0d70541 0xde3858709160a 0x11637a81f900c5) (w 0x1c4c38a8b050de9 0x2560fc8352809f 0x26fa05cc20f0dfd 0x1ee418540bb829e)) (q (w 0x28b42d440bd9416 0x6ce2878a7c826f 0x2920dbc57f0f99 0x90c2d441c983f2) (w 0xa8c17c82f510e6 0x57c424850f154a 0x57c14e8a9083b3 0x106c09b88fe83ff)))) (q (q (q (w 0x11cc22985a90aa6 0x1cda111c2a30a1e 0x17d4383873903a6 0x7841728309063a) (w 0x15bc09b886b06ba 0x2c0ad822507d2 0x143c0db85a90aa6 0x16cc4af80b6826f)) (q (w 0x1c2c08287088473 0x8e438780af03f2 0x2c1a082c35d067a 0x295c01b423982b6) (w 0x202c05b84b50e1e 0xc2c53e85310d3e 0x6419e8239020a 0x15142a98497026e))) (q (q (w 0x6dc2d48631133a 0xa8c287800b044a 0x6cc49d40378446 0x11dc49f4105806e) (w 0x2d435082b90e1e 0xcb431387390e6e 0x10e424a81bb061e 0x2d600c833d08aa)) (q (w 0x2cbc0bc80030dcd 0x24ec2c88497103e 0x2d43cd88d10472 0x6419e810506ba) (w 0x2c287815b044a 0xaea05ac0370446 0x1c3c18582ff0f72 0x2d41f48975082e)))))))) (q (q (q (q (q (q (q (w 0x88c01b843908ae 0x15f40ec40378016 0x2d601b82a310e6 0x125c49d894b1281) (w 0xdc15188730afa 0x24e443641058a1e 0x3140fc800b0456 0x1c1209bc3e10e0a)) (q (w 0x2c0ff839f0392 0x4142d480370a8a 0x1c3a0bcc50f0546 0x16cc0ff8179026e) (w 0x15741dc80b510e6 0x4142d4803702be 0x1c4a05ac50f0546 0x17d438a870503a6))) (q (q (w 0x2d408081e10612 0x7fc439857d0016 0xde01b82a30a1e 0xcb414081b90ddd) (w 0x1c140898094816b 0x4062bf80370dca 0x1c52082c2b9020d 0x48a080c57d0202)) (q (w 0x14602881ef067a 0x4de38a82af15bd 0x4dc00c87550a61 0x28ec248804f096a) (w 0x1443828715053a 0x404287815f044a 0x2134185869f092a 0x1c12028c00b061e)))) (q (q (q (w 0x1c4a09bc50f03fe 0x112028c13700a2 0xa2c42385a30a8a 0x44c08a834b0336) (w 0x1254080850f044a 0x11601b86e500a2 0x21cc2a289430471 0x1f6a028c50f0b46)) (q (w 0x7e4028828b02de 0x1140808037044a 0xc2c40583090baa 0xe3448640518016) (w 0x2d4424b82130b4e 0x143c11c84c111c2 0x7fc02887048227 0x143c11280450226))) (q (q (w 0xbda01bc101006e 0x26f40be40458f3e 0x143458740518e1a 0x127425887128203) (w 0x18a425a81bf02ee 0xc2416d808b0bea 0xdac28c8b150016 0x8c01280670d82)) (q (w 0x1b3a011c7d100ee 0x19e40c782f10b02 0x1c3c10b80f10e26 0xdac19e800b01d6) (w 0x1374437887e8227 0xbc41a1816309f6 0x18a425a81bf03b6 0xb6c04585f50cf2))))) (q (q (q (q (w 0x2c54005830901e2 0x1cc360836b0a32 0x8c004804d0096 0x1c4a045c0670fa2) (w 0x44c37a808b0676 0x13402586c1162a 0x1f44011800900e6 0x282011c0670a32)) (q (w 0x1a5c37c404d88f2 0x2e437c408b8e06 0x32c05e40a18dee 0x1eb411380a48173) (w 0x1b841cf80bd0a8e 0x22a089c6d10dc6 0x1b4a045c1130172 0x2c07840b98192))) (q (q (w 0xbac089c64701e3 0x116022868e822b 0xc7209bc7330e3d 0xc8438741798016) (w 0x2820c7c47708e6 0x28637c86d107e6 0x1b4c1cf89170e21 0x4f431a80a10367)) (q (w 0x1c3c064847308f2 0x20a050c7d308ee 0x77c55e83d50312 0x2f431a813707e6) (w 0x32c387839f027a 0x2e426087d30e1e 0x11dc064847308f2 0x2f2041c6f50142)))) (q (q (q (w 0x2e437a80cb0dae 0x11dc38787d30106 0x11cc02c80c908e6 0x16d2041c7cb00b3) (w 0x27416d40a180b2 0x248c461897e813b 0x326438871a8173 0xd8202bc44700ad)) (q (w 0xdec1aa413789fa 0xf6c12c407580ea 0x6e639a874e836f 0x72638882810e31) (w 0x962064c0c90e09 0x39c51a41d981d2 0x26fc055815483bf 0x556062822d0482))) (q (q (w 0x1bd40aa816b0e25 0x764005830b0f46 0x55424b8a5482ab 0x179a0aac0e703b2) (w 0x5520ecc88508ba 0x2ac1d581df0626 0x2ac06c82588157 0x6dc09f835a8157)) (q (w 0x762055c4790156 0x2c045415586ea 0x170c1468b228117 0x7e4087810b065e) (w 0x43e0b28169012a 0x57c127867b0341 0x237c05584d482cb 0x6de4f6897502d3)))))) (q (q (q (q (q (w 0x5a20ecc94b04c1 0xaac44a41df8816 0x11c4110848c83df 0x5940b9816083ff) (w 0x5ce1f98a8082cb 0x135c0058199011d 0x3f607e870e811f 0xbfa03bc0770289)) (q (w 0x52410842138802 0x37c08d8007000a 0x1c403785c28423 0x1c60dd832480df) (w 0xd1a0ddc57f048d 0xfcc1734217828e 0x1c4023422186d2 0x1c6005822a808f))) (q (q (w 0x942111c00b0619 0x2c0ee42278016 0x76e00581da83bb 0x8ba115c00b0459) (w 0x2c40b422d8016 0x90600587ac845f 0xc1a121c00b0d2d 0x2c18542478016)) (q (w 0x946005830e849b 0xc5a12cc00b0621 0x2c344425f8016 0x996005832684c3) (w 0xcb213ac00b0651 0x2c565427b8016 0xa7600585be852f 0x2372151c00b10a5)))) (q (q (q (w 0x2c19942ab8016 0xac60058336855f 0xd32008c00b0021 0x2c1a742bb8016) (w 0x83e005820e85b7 0x462172c00b1691 0x2c09741198016 0x29600580a4825f)) (q (w 0x3ea138c00b04e1 0x2c02040fb8016 0x2be00580ae8083 0x214fc00b053d) (w 0x2c00940018016 0x6fe00581be8027 0x2d2140c00b0501 0x2c0e440b58016))) (q (q (w 0x4de00581368393 0x272088c00b0221 0x2c05e409d8016 0xb2e00582ca817b) (w 0x20d2173c00b06c1 0x2c0c542eb8016 0x3f600580fc8317 0x8aa005c00b0425)) (q (w 0x1bfc54b81fd0c06 0x8ae23788228427 0x4ea017c5b3005d 0x8740bf413b8706) (w 0x11e2be804682ff 0x1bd2081c57d0205 0x9ea10ec7050696 0x29a4097427b86ba))))) (q (q (q (q (w 0xbc62fa81fc825f 0x1c409e85390431 0x1c612580cb01f6 0x1c5207dc47915b1) (w 0x4c173421990f6 0xbd61f583028497 0x7f217cc4fb05cd 0xfa408a42ff8c06)) (q (w 0x3de07b826c8607 0x195a136c2ff149d 0x29a40c542ff88ee 0x9b60b5826c8317) (w 0x11dc12085bd1075 0xc2611485e2860f 0x5a2176c54705d9 0x1e5415b430b87d2))) (q (q (w 0x14d458a430d88ee 0x44438d430f83c2 0x44638286e50e32 0x56210ec16f0439) (w 0xfa4082406f80de 0x1c340a9820f068a 0x41609e86290e22 0x28320acc20d1195)) (q (w 0x4f431a84790d62 0x63c23b841f00b2 0x1bdc12f86fa80b3 0x251c04c83cc831f) (w 0x26c30981f68133 0x5e431a8a0d05c6 0x2d5204dc13d022a 0x63e0c7824d0196)))) (q (q (q (w 0x16623980db00b1 0xc2c38740db933e 0x58c03382ea83ef 0x83602c84b306b2) (w 0xfc4171c1690e1d 0xb440f7430b87d2 0xc20f7c05902d2 0x15f4284403180b2)) (q (w 0xfe41fe81c08623 0x1a8c21f82cb0486 0x1ac38641c181e2 0xc4e1f4824280d7) (w 0x23bc02c84d30599 0xf32166c0590706 0xa9c4618869102a 0x16d2046c4c1011a))) (q (q (w 0x70c02f42a780b2 0x17e2038847032a 0x1720cac40f12fd 0x17602c8169080a) (w 0x5dc0b184b5168d 0x20a20eec1dd0656 0x7da0f9c1fb03e6 0x4f43cf8115035e)) (q (w 0x7ee27d85a883ef 0x7ea009c0131081 0x10bc05284e30a8a 0x88c3338439085a) (w 0x7062a381c0814b 0xc1a0fdc3f1041d 0x1c3c24986551636 0x2bc29f8291072e))))))) (q (q (q (q (q (q (w 0x12642a380011072 0x202c0fe860303f2 0x4c5504001849a 0x42c03782ea8027) (w 0x254087828d051e 0x7f42fa81f9065e 0x1c9c11981ae80df 0x176561805c8217)) (q (w 0x8ce27e844906a1 0x2c1417381e1101d 0xd6a146c1a503a6 0x1641ab42eb80b2) (w 0x51602c8144860f 0x22ca18bc0591161 0x1643e5431d80b2 0xc9e02c89568643))) (q (q (w 0x2562194c05909fd 0x1644a2432b80b2 0xcce02c8a98865b 0x2b5a19ac05911dd) (w 0x1642e2433780b2 0x34602c80d08687 0x276a1a2c0590cf9 0x164071434780b2)) (q (w 0x64e02c819281c7 0x8202ac05900a9 0x1644b6402180b2 0x84602c8210869b) (w 0x1c202cc05900ed 0x1ec19b407187ee 0x674148826680ef 0x175440582450612)))) (q (q (q (w 0x7f412682410c06 0x27542bc424583f2 0xfcc1714267898e 0x2c2c360429187d2) (w 0xb942f3840105c7 0x1c5c07886470e36 0xc2638c80db0e22 0x146438d84d70381)) (q (w 0x1c6406d87110612 0x1c4c05d826c8613 0x2ee1848705044a 0x2732136c1470da5) (w 0x1b02184cac312ea 0xcde2f386e50292 0x1c4438b871b062a 0x3c4351864701b6))) (q (q (w 0x4f432081fd0baa 0x54c165434f8e0a 0xd7a1a8c7110e36 0x1c141a783578296) (w 0x1c6c38b81190c82 0x175407886a301b6 0x9b4372411983fa 0x293c116831501ea)) (q (w 0x17c0b5871b05ca 0x1c14389871103f2 0x180c07886a30232 0x4f432081fd0baa) (w 0xc4409140f5892a 0x5bc1a54123867a 0x3260a580c90e0a 0x46407a84950246))))) (q (q (q (q (w 0xfa417240bb8176 0x9b61ab871a8247 0x1a8c2ea8641008e 0x1c1407881fd027a) (w 0x125407a80bb0232 0x1c441f8809a808f 0x3d624c80bb8e32 0x1c4438b81fb0e19)) (q (w 0x91c3ff41198e32 0x92438d41fb8e1e 0x36408242478dca 0xc2c20089bd0da6) (w 0x1c5c3888149050e 0xfc410780ba8493 0x1c5c38887190623 0xcc40fb81528697))) (q (q (w 0x1c3c12486e515ca 0x1c4418d86470696 0x1c1402384990e32 0x6000871a82a7) (w 0x91a124c14b02a5 0x924382871905aa 0x1c140fc871903f6 0x151c122415382a6)) (q (w 0xa2c10e42478e36 0xc9c4ec81bd1276 0x150c29f83970a8a 0x202c382805f091e) (w 0xfa454d41bd849a 0x20e4122860f072e 0x8940de871b0a8e 0x7e4023849909ae)))) (q (q (q (w 0x202c382831b0d32 0xc940b0421d849a 0x10e412380370252 0x7241f881af06ba) (w 0xc6c323821d0e1e 0x1c140a9849909ae 0xde38880470e32 0x135c11281bd0001)) (q (w 0x7ec38281f9008e 0x1c140fc871902a6 0xe1c4ff4001806e 0xe0c0a88102806f) (w 0x105c133857a8207 0x54e44187048253 0xcda0d7c7b1125d 0x175438d871708c2))) (q (q (w 0x7e407881fd0c8e 0x6f606d87110e0a 0x30a0fdc0db0e35 0xa4c1e6816104ae) (w 0xb2c121835d07d2 0x8940fd84c10e22 0x30e0de8001008e 0x1c6c0a9843f0089)) (q (w 0x8e4022c70f0e22 0xd3c0e781b706ba 0x36c0238001044a 0x104402241538186) (w 0x22742af894704b6 0xd7411c81e71116 0x6f426081cf15d2 0x11c000822502a6)))))) (q (q (q (q (q (w 0x30c0ad815f01b6 0x406d80c88003 0x74c28e8aa08003 0x1c5c38a8199009e) (w 0x17d438282250e26 0x199c126869f03fa 0x1c3a022c0010446 0x5bc07e40478176)) (q (w 0x3262c180a08187 0xb8a07ec0450002 0x29408a80d30522 0x1c5438b80f10c8e) (w 0x1c34052846682a7 0x191c022871102a6 0x2540d2871701e2 0x438a832f0516))) (q (q (w 0x254032870503f2 0x11638280010e2a 0x1c5c36083750505 0x11602280fc82a7) (w 0xa3438980a503ed 0x7f42fa81a50e32 0xa2c04a824d0d3e 0x1c1402281f9065e)) (q (w 0x97204ac0010e2a 0x8a404a870d00de 0x7e438c81fd0c06 0x1be00087150e0a) (w 0xb6c38984b50955 0x293c200816302d6 0x125c03789bf0da6 0x180c38c8705044a)))) (q (q (q (w 0x1be388800103fa 0x293c0a5810f0dc9 0x53c4df81fd0c06 0x894382871500de) (w 0xb5c25f406f8002 0x4a44ba8180812b 0xb4c286800f0312 0x130425580ef160e)) (q (w 0x4a052c497001f 0x1c4c0cc81a502d6 0x88c333869f0e2a 0x16140008013849a) (w 0x411280a50e0a 0x2a82022c06f008a 0x664009832f0b0e 0x88c333871500c6))) (q (q (w 0x4e000870503f2 0x4c00080450191 0x1b02009c6f50003 0x6ba022c71502aa) (w 0x18e2058ac30276 0x6544ba89c9056d 0x137c27d81d880df 0xe0c16789fd0602)) (q (w 0x3262c182a6814b 0x39402c81491025 0x1744056888881df 0x3ea07ec0e90f22) (w 0xe7c0048301014e 0x3f438780770686 0x186c1cd854080ef 0x59c2e5854b03ea))))) (q (q (q (q (w 0xdc41b981a3033a 0x187404b816d03b6 0x1f440df8b150d82 0x85403b806700f2) (w 0x1c1438b87130e32 0x19e409e8641067a 0x202c0fe85f501e2 0xb1a053c013049a)) (q (w 0xd7430e410f86ba 0xc0415c815106aa 0x6640d282af01fe 0x1c5c38a87130e32) (w 0x3c433c80a70e0a 0x344388824d0d3e 0x8640ed40d18026 0x3440338079162a))) (q (q (w 0x29e0fe85f5014e 0x29c068c2150025 0x4240f88352814f 0x3a43c880ff8ba2) (w 0x3fe07f81448253 0x55603380790565 0x29c382810304d9 0x4f432080310e22)) (q (w 0x7f42ea80f10d46 0x66405241038026 0x29638a82230cce 0x1e437482f9061d) (w 0x1c5410c80a500ce 0x7f41c185f50206 0x1c1438980310e22 0x2960688013014e)))) (q (q (q (w 0x1ebc106830114a1 0x832053c1a505a2 0x34624b8a0d0572 0x29418580db05c9) (w 0x29a081c7190e22 0x1c3c2fa866706ba 0x26c0fe822302f2 0x126419e87050e2a)) (q (w 0x1c6408180a50616 0x43457041038e22 0x1c3c382871b073e 0x294081882703de) (w 0xac40a88b14821b 0x11641e981630432 0x43408180a5092e 0xfa4068415b8026))) (q (q (w 0x29c387858303fe 0x88c31a85f50cce 0xe0c38a813d03fa 0x56c38280a50f92) (w 0x29638c810d0206 0x73c5a88b290b51 0xc1a053c1610a1e 0x2b0418e40d193d6)) (q (w 0xb9c15784fb0602 0x1c6c03c8a6e8207 0x36c10a871700ee 0x4f438886410f3e) (w 0x5cc36940778026 0x3fc38780c501ae 0x1c5438881550252 0x17d409e8635042a))))))))) (q (q (q (q (q (q (q (q (w 0x1c1403b801303fa 0x1f40738a3680ef 0x8cc5898152821b 0x1c1438b87150e36) (w 0x48e09181688253 0xb941f985e705c5 0x1c6c091870f02a7 0x1c5c09e879f01b6)) (q (w 0xd2091c0770e22 0xfcc43186d30412 0x174387809b07d2 0x126419e87110fa2) (w 0xd605280770026 0x3c433c86a30251 0xd609180350e22 0x1c3c04dcae5044d))) (q (q (w 0x3ec02e81090236 0xbc40aa405d814a 0x1c44382871500ba 0xd4009812300ee) (w 0x125c17d847a806b 0xc4c160405d93be 0xd40db80e90ba6 0x1de0528013042a)) (q (w 0x45c1f783eb046d 0x89c12182cb045e 0x1dc387839f087e 0x135c19e87050e36) (w 0x7aa03bc71101b6 0x4040ab8061043e 0xc3403c80a3015a 0x3f444485d10ba6)))) (q (q (q (w 0x85407480dd080a 0x29419e8019054e 0x2afc12a8a6680c3 0xb40268329113e) (w 0x854030817906ba 0x6419583e900ee 0xd40528013067a 0x261404280a6805b)) (q (w 0x125c01684c11192 0xd419e80190656 0x6603b80a50026 0x1c4400c80770191) (w 0x1c6c32083148033 0x209c351813d0baa 0x52c18d81fd0dca 0xd600c802d8e0a))) (q (q (w 0x1a404e82e10731 0xb7c38780c502da 0x3fc15886e90572 0x2c54360835501fa) (w 0x17d40a8813b02aa 0x7f418083230e36 0x854047813705ce 0x1bd438a82190e26)) (q (w 0x29400087050e2e 0x40a01ac019006a 0x160c38a821900c6 0xe0c0528713005a) (w 0xb600c8035054e 0xd606d83150e35 0x441ae818305f9 0xc0458a83070562))))) (q (q (q (q (w 0x1b41348151051e 0x126400080650682 0x1c540aa82190cf2 0x4f432085d5006a) (w 0x52c37280f10d46 0x1c3c38b81fd0bea 0x29400c802d03be 0x5440f540118e0a)) (q (w 0x424b86f51192 0xe0c434801b03ca 0x44052802d0032 0x119c54589bc8003) (w 0x4c074870d020a 0x46000813d0f3e 0xa8411e803306a1 0xfcc369825501ae))) (q (q (w 0x1c34107811907d2 0x4438780130002 0x544008c7110e2e 0x6fc24e81768033) (w 0x6e36089bd0576 0x741a2802b12d1 0xae00080e901c6 0x1c5c386801b0e25)) (q (w 0x1ecc31380190002 0x26f40ee401984a2 0x440a88b150d82 0x4f4314870d0032) (w 0x412887b30cfe 0x26c38840118e2e 0x268c50180148033 0x13044c28abb082a)))) (q (q (q (w 0x191c19c8710802b 0xda4140401b8002 0xb63a487230d92 0xc2019c0310e21) (w 0x6a01ac01301de 0x1254008805f042e 0x3c4009802b0e1e 0xd4000813d0f3e)) (q (w 0x4028401b8e22 0xac38880350036 0x1bc4088401b8026 0x36c5a940358e22) (w 0x2b9401a86e5063e 0xd600087050e1a 0x238a026c7110292 0x1c3c1f4811d01d2))) (q (q (w 0x72414e86270012 0xd41b482510422 0x438687190d82 0x13400d801312d6) (w 0x1c5200dc14b0e22 0x1c6c06d821901ee 0x1c34372816f0e7e 0x190400d80010e0a)) (q (w 0x4f435185d5109a 0x1c6407881fd04a2 0x1b4c11086c08037 0xd6000870d0e22) (w 0x13636a81390db5 0x2d4444582f30f39 0x21140218161039e 0x13041a68175028a)))))) (q (q (q (q (q (w 0x244448969023a 0x844008814901d2 0x191c01a40438002 0x52401ac70f01e2) (w 0x6c0a581470086 0xac01a40438026 0x10c4b58149028e 0x1c6a01ac14b0026)) (q (w 0x1b940b7804380ae 0x30c38240578e0a 0x1c3a030c0db0002 0x4402f802b00ae) (w 0xae09e8641092a 0x944426821901e5 0x4c01a802b0002 0x2b94181802e8003))) (q (q (w 0x1904382871102de 0x4c05080e9027a 0x15a015c0350002 0x4f4320870f00c2) (w 0x8ac2058ae6805f 0xbc074802b002a 0xd400080130022 0x4614c80018036)) (q (w 0x2009c5810001 0x49c0004015835a 0xae08f80008037 0x2017c1250001) (w 0xa2400040358afe 0x17e13f800080af 0x2030c2050001 0xa6c00040638356)))) (q (q (q (w 0x1a6190800080cb 0x2036c8ad0001 0xcb400040778fae 0x23e3a98000810b) (w 0x204dc9930001 0x208400040a38666 0x29e0e28000814b 0x2056ca230001)) (q (w 0x228c00040c383aa 0x20e04180008193 0x206ec1210001 0x20400040e383d2) (w 0x30606080008103 0x2077c12b0001 0x255400040c7818e 0x3de096800081e7))) (q (q (w 0x207ec26b0001 0x8c00040eb81d6 0x3fe50b80008047 0x2080c1650001) (w 0x6ec00041039492 0x1c0c380853c8003 0xb4397410584fa 0x1d240e0874a805b)) (q (w 0x45e36b81148223 0x97c24f856304e9 0x9442488771073e 0x1cac39b82bf0e72) (w 0x46e1f9818e8233 0x13208ec17d0e19 0x31406a804d8236 0x1b9400b871a823f))))) (q (q (q (q (w 0x9ca00bc7150e1a 0x80438a412187d2 0x48e38987190dea 0x12e411682c503e5) (w 0x13c0b5813704ca 0x496389871b0e2a 0x82c0c2819f0129 0x1ecc0ed40958676)) (q (w 0x4c49b412784a2 0x4ae12582648253 0x9a096c1b91415 0x9e52989c1031a) (w 0x2940ba801502c1 0x4c11d823f00ae 0x4600880f8802b 0x28c202bc38700b5))) (q (q (w 0x6844e8817b02ba 0x1cf405f874e80b7 0x1c64176871a814b 0x1cc5318144817f) (w 0x4de00480f9829a 0x4e603f8a4b0289 0x6d209dc06906a1 0x324079820702be)) (q (w 0x4e609c80c882ab 0x1c5a0adc3490e71 0x3940a280238046 0x4f43cf8a6e82bb) (w 0x1b4c148811482bf 0x57c0a4814d0de2 0x1a438b871b0e22 0x66442041658276)))) (q (q (q (w 0x1d415c87130dea 0xc2406c82b502ae 0x93434f813b039a 0x2b94069407582ca) (w 0x4dc36087170e22 0x81c3cf80f700ea 0x3cc0088053027a 0x4601a80db0012)) (q (w 0x7b4055812105c9 0x240b581cd018e 0x1d638887130dea 0x3de00881650276) (w 0x31c07c8b150089 0x1c5c38d87110012 0x175a008c01101ee 0x9e41d8800d0076))) (q (q (w 0x34c3c68089010e 0x29a435f81d706ea 0x17643cf85f5037e 0x4f40fe80f1024e) (w 0x5140338079162a 0x3638b809701c2 0x23c0f881a90499 0x49201dc00701b6)) (q (w 0x57c0a680850166 0x1c5c38d87110dea 0x93434f81fd0c06 0x4ec006870f0076) (w 0x6ca006c01102ca 0x4637a813d0c6a 0x4c17581930631 0x354008870e8077))))))) (q (q (q (q (q (q (w 0x4ec00681b1115e 0x4600c870e801b 0xac084813b021a 0x36006801980ee) (w 0x3fc053801500b9 0x85407481cd0012 0x4ec01a8b40802b 0x1c6c0a98710808b)) (q (w 0x4f43cf870f0e2e 0x3409d8045002a 0x4ec006821500ee 0x53403f80a2801b) (w 0x29540914045800e 0x1a7c042805d892e 0x1c5c09d800d049a 0x1b4c0a68286810f))) (q (q (w 0xfc409e80710f3e 0x1bd438c80870e1e 0x2f2043c00d0e22 0x354044c70f1552) (w 0x21c0d888af018a 0x6600c800d0276 0x1c6438784990621 0x3ac38b80330e22)) (q (w 0x572006c019001a 0x3600c800d000a 0xbc00482150275 0x3600c800d0036) (w 0x13c0b584b504c1 0x6637a87130332 0xa7a007c00f118d 0x1b4c11682c313ae)))) (q (q (q (w 0x1c4c0cc816b1082 0x7f412686030d3e 0x36438886f50e1a 0x125c0078345018a) (w 0x340048039018e 0x125c04680508037 0x6c00480c701f2 0x454097401b801a)) (q (w 0x14dc05b84b507d2 0x1b404781950dd6 0xaf41d280b1010a 0x2440a4809310d2) (w 0x1c070814500fe 0x10fc17a8430805f 0x3341b1825f073e 0x1b4436a86db0dc6))) (q (q (w 0x18d408d804d026a 0xce09e879f0c82 0x1b4436d83490db9 0x1be4065818a8073) (w 0x202c09980390236 0x1cda01cc70f049a 0xcc38f86f902b6 0x3c01c81f1011e)) (q (w 0xbc3878085092e 0x6c0038097008a 0x31c004401b801a 0x1c6400586d2805f) (w 0x1e7c19c81490dd6 0x96438a400b827a 0xfa449c83970e1a 0x2c0a386eb022a))))) (q (q (q (q (w 0xbc00d8937006a 0xda44b740338e22 0x51c05a82710e1a 0x12c07c814501da) (w 0x1c3c00d80f30012 0x5fc14a40398066 0xe4388404d806a 0x8bc1a487448073)) (q (w 0xe7c0888305020a 0x202c09e879f0216 0xd40268711049a 0x125c019870f0072) (w 0x6c0068519005e 0x1c44034800a805f 0x2e017801b008a 0x7200dc20b0e25))) (q (q (w 0xbe00280e7038e 0xce38786d70115 0x1c3c019814d042d 0x47c02c80508067) (w 0x34007813d0c6a 0x214017870f092e 0x44c01940398016 0x55401a802f0072)) (q (w 0x2c0028003010a 0x85c19c400b8e22 0xe607483448067 0x66c397812b0e59) (w 0x58c0628103017a 0x2bc138872a808b 0x1cc02581f101de 0x151402281450282)))) (q (q (q (w 0x94c1f481a10aee 0xd42c284cd1346 0x1cf2022c0830102 0x20638f80738232) (w 0x2401c80450062 0x26ba018c08301c6 0x608080010386 0xda436384f30d89)) (q (w 0x9344058133005a 0x27c1ae800100e6 0x934314880b0266 0x19c012801d027a) (w 0x164064814503e2 0x20c018800301ca 0x17a000c03501c6 0x3ac00540319096))) (q (q (w 0x14d413d87108073 0x1940e581d10dd6 0x23d40b0806300be 0x7c40d340458286) (w 0x93440580450ba2 0x2e402d824f04a6 0x2c0428001092e 0x1c3a022c039001a)) (q (w 0x4f43cf87110066 0x1bac08b871080c7 0x1140318149029a 0x2c04280010072) (w 0x2e408e4039801a 0x1bac0204045892e 0xb40a3871d0e5a 0x4f43cf83390066)))))) (q (q (q (q (q (w 0x740228a5f0102 0x1640a28067004a 0x401c800501ca 0x340058085092e) (w 0x1bc10d82a48003 0x2d740cb805702c2 0x15422d82b70d72 0x6441ed80e10012)) (q (w 0xe1c01b81450592 0x29540a48079029a 0x1a403a400b892e 0x384042849714aa) (w 0xba404a402d8002 0x13c38d82e50a9e 0x1bd438987150332 0x934405869f0e22))) (q (q (w 0x125c52a85610067 0x12ea01bc14500ce 0x153c13b83f903c6 0x1b041fa82a30676) (w 0x664027871b05ca 0x1bd438c87130e2a 0x934405869f0e22 0xdc01cc2230cce)) (q (w 0x2c016814500ce 0x428c8a5500d2 0x2e0428497001a 0x27f41ae82f70e21) (w 0xcd40a382df0dd6 0x3b409f813d0f3e 0xcd416f803a805b 0x7ac0e5805e806f)))) (q (q (q (w 0xdc0338032808b 0xb400380a90192 0x125c28c8561001e 0x214006800b00d2) (w 0xcf405d40378002 0x2c3878001006e 0x13c24c802c809f 0x214006800b00d2)) (q (w 0x904052402d8002 0xb406786d7137e 0x18d40628037025a 0x2c387813d0f3e) (w 0x3c019402d80d2 0x125c00685190ac2 0xb40a2806700d2 0x27d429a400f810a))) (q (q (w 0xcf407a401f803e 0x19c03c800f0072 0x1c3c034802d028a 0x2e04280010016) (w 0x554007c0290075 0xc002807d0362 0x2e00080850016 0x130411a80991461)) (q (w 0x55a014ca6b12ee 0xe1c02f816100ca 0xca4029824f04a6 0xa419a834300b6) (w 0x1ec03480890286 0x31407480d711ea 0x40428497001a 0x30406e40298016))))) (q (q (q (q (w 0xa84154815713ea 0x2407580470e9a 0x3fc03c85d10932 0x125c01481cd028a) (w 0x2c19e800d010a 0x400582850002 0x42409480108003 0x1c52005c0010056)) (q (w 0x1904388870d0462 0xac084800b027a 0x1dc000400b8002 0x42005c00b021a) (w 0x2c000802b0212 0x2e02580f28003 0x24da006c2ff0289 0x2c0aa4011806a))) (q (q (w 0xa60a880008017 0x1c62016c07f0289 0x13b418e403380e2 0x2c540f0830f1126) (w 0x2abc45b4037830e 0xe6205897b113a 0x19e438b806b02e1 0x401c84b501e2)) (q (w 0x1a7c06280188073 0xc5c1268107072e 0x5fc535897f05ba 0x125c000840b0072) (w 0xe60088029010a 0x1c54386826f0e35 0x1c6c17787188077 0x1042558712808f)))) (q (q (q (w 0x1c540238447096a 0x1c34372871b137a 0x19e434c803b02fe 0xa401c89bf01e2) (w 0x52c0088085092e 0x13401140118002 0x514033800b023a 0x21424b801101da)) (q (w 0x3840a8802c8017 0x13401d4011800e 0xa409c803500a2 0x1c00880f10cf2) (w 0x21424b80010016 0x1c5414b87168017 0x2c54386871b0d82 0x4405c80508023))) (q (q (w 0x5440084029892e 0x12d40ac80508023 0x1c3c38c83f7017e 0x3c434c84970da6) (w 0x1a40148011005b 0x21400580eb02a2 0x5ac0f6400b8002 0x26c415c86f50e26)) (q (w 0x125c01380010816 0x4600580ab010a 0x26fc166805d0425 0x1ec06280690022) (w 0x934004869f039a 0x2c0428497004e 0x73400440118002 0x46005801101da)))))))) (q (q (q (q (q (w 0xa4c00f80450a69 0x1b41bb89b307be 0x2b0c32983a50162 0x7e003840b0456) (w 0x12d438b803f0675 0x11c37a805d0e26 0x1a7c034801f137e 0x19c078824d0d32)) (q (w 0x125c0708027028a 0x40058151010a 0x224400c40118022 0xe7c16c809d0572) (w 0x4f431a84970166 0x4387824d0d3e 0x1b4a00cc011010a 0x6400fc6f50066))) (q (q (w 0x80a008c0110e1e 0xddc19f883f102a 0x2432980c3015a 0x125c0748015039a) (w 0x10c200ac00102a2 0x314320809d021e 0x4f41cf84470556 0x1c543728717039a)) (q (w 0xf438d870f0046 0x13041944019962a 0xf43e8833501a2 0x1d340f54027867a) (w 0x9a019c2ad03ca 0x9e0a880190706 0xcc38b82f1037d 0x26c033813102c6)))) (q (q (q (w 0x9c03080fb01be 0x52c0a8849700d2 0xe0c4fe40278002 0x52c02480190572) (w 0x240e6807b018a 0x1c3c034813d0c6a 0x2c0a88011002a 0xc2004c0850002)) (q (w 0x5d441f8263036a 0x37c04d823b0262 0x24003806101f6 0x2c0088015004e) (w 0x102c1a34007810a 0x2e01780068013 0x54437a89bd0035 0x3cc0cd80010142))) (q (q (w 0x4600380050026 0xe7c1ea849d0e25 0x18d433c8a9705fa 0xe0c09e80f10562) (w 0xdc062802106ba 0x3cc0cd80110362 0x54400280130142 0x4005870f000e)) (q (w 0x1f400781b08023 0x440aa80350052 0x1c0a880050006 0x1c3a001c00b0002) (w 0xe001800b003e 0x2407e80850051 0x3940a281b102a2 0x18d41b78a0c8013))))) (q (q (w 0x1c6409e80a107ee 0x74369870d0e1e 0x940d880050026 0xc00480e5028a) (w 0x32005c001000e 0xb4011400d81ca 0x24005800d01fa 0xc07281b1028a)) (q (w 0x4003800502a2 0x1b92000c001029e 0x1a400b40038086 0x40158109010a) (w 0x434001870e800b 0x42403b813d0c82 0x1a400280010056 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h79 h80 h87 h95 h96 h97 h109 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521448 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1262,Z2242,Z3578⟩,⟨Z353,(R Z1495 u95 95),(R Z2458 u16 16),Z3830⟩,⟨(R u80 Z608 80),Z1852,(R Z2779 u50 50),Z4048⟩,⟨Z970,Z2044,(R u127 Z3165 127),Z970⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1334 82),Z2271,Z3680⟩,⟨(R u65 Z437 65),Z1545,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z650,(R u34 Z1910 34),(R Z2880 u55 55),Z4108⟩,⟨Z1032,(R u45 Z2077 45),(R Z3224 u128 128),Z1032⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R u45 Z2333 45),Z3739⟩,⟨(R Z510 u66 66),Z1764,Z2678,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u80 (R u79 Z757 79) 80),(R Z1979 u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4153⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),(R u63 Z3272 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z293,(R Z1445 u96 96),Z2382,Z3799⟩,⟨(R u79 Z551 79),Z1799,(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2015,Z3071,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R Z2219 u123 123),Z3458,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1286 u81 81) u121 121),Z2254,Z3593⟩,⟨(R Z378 u16 16),(R Z1499 u95 95),(R u80 Z2476 80),Z3835⟩,⟨Z618,Z1868,Z2787,Z4059⟩,⟨(R u82 Z998 82),Z2051,(R Z3198 u61 61),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1363 u59 59),Z2275,Z3686⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R Z669 u109 109),(R u34 Z1922 34),(R Z2884 u55 55),Z4113⟩,⟨Z1043,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3229 u128 128),Z1043⟩⟩,⟨⟨(R u65 Z231 65),Z1403,Z2345,Z3759⟩,⟨Z521,Z1777,Z2682,Z3913⟩,⟨(R u80 (R u79 Z805 79) 80),Z1985,(R u57 Z2968 57),Z4160⟩,⟨(R u82 Z1109 82),Z2166,Z3325,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z303 23),(R Z1470 u61 61),(R u63 (R u45 Z2394 45) 63),Z3805⟩,⟨(R u79 Z557 79),(R u34 Z1813 34),Z2734,Z3950⟩,⟨(R u23 Z934 23),Z2020,(R Z3093 u59 59),(R u23 Z934 23)⟩,⟨Z1227,Z2223,Z3505,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1316 82),Z2259,Z3613⟩,⟨(R u80 Z387 80),Z1509,(R u57 Z2499 57),Z3841⟩,⟨(R u45 Z627 45),Z1882,Z2795,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),Z2057,Z3209,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1369,(R (R u45 Z2297 45) u61 61),Z3719⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨(R Z693 u16 16),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128),Z4120⟩,⟨(R (R Z1070 u81 81) u87 87),(R u34 Z2128 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1428,Z2370,Z3764⟩,⟨Z541,Z1789,(R Z2696 u114 114),Z3923⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z2005 u119 119),(R Z2991 u50 50),(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1120 82),(R Z2193 u59 59),Z3333,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1479,(R u127 Z2416 127),Z3810⟩,⟨Z569,(R u98 Z1828 98),(R Z2747 u119 119),Z3960⟩,⟨(R Z941 u17 17),Z2027,Z3112,(R Z941 u17 17)⟩,⟨Z1235,Z2229,Z3540,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),Z2266,Z3639⟩,⟨(R u1 Z417 1),Z1533,Z2594,Z3858⟩,⟨(R Z639 u15 15),(R (R Z1903 u97 97) u109 109),Z2859,(R (R Z4077 u32 32) u96 96)⟩,⟨Z1021,(R u45 Z2065 45),Z3220,Z1021⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),Z2329,Z3733⟩,⟨Z497,Z1746,Z2654,Z3886⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1948 98),(R u57 Z2922 57),Z4136⟩,⟨Z1076,(R u98 Z2151 98),(R u63 Z3266 63),Z1076⟩⟩,⟨⟨Z261,Z1440,(R Z2377 u109 109),Z3786⟩,⟨(R u79 Z545 79),(R Z1793 u97 97),Z2706,Z3931⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2009 u119 119),(R (R Z3012 u114 114) u121 121),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R u23 Z1152 23) u55 55),Z2205,Z3397,(R (R u23 Z1152 23) u55 55)⟩⟩,⟨⟨(R u79 Z335 79),Z1490,(R u127 (R u79 Z2428 79) 127),Z3826⟩,⟨Z594,(R u98 Z1839 98),(R Z2752 u119 119),Z4041⟩,⟨(R (R Z964 u81 81) u87 87),Z2040,(R (R Z3120 u123 123) u128 128),(R (R Z964 u81 81) u87 87)⟩,⟨(R u57 Z1248 57),Z2235,Z3572,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1264,Z2250,Z3579⟩,⟨Z357,(R Z1496 u95 95),(R Z2459 u16 16),Z3831⟩,⟨(R u80 Z610 80),(R u45 Z1854 45),Z2781,Z4049⟩,⟨(R u18 Z974 18),Z2045,(R (R Z3175 u109 109) u121 121),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1337,Z2272,Z3682⟩,⟨(R u65 Z440 65),Z1546,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z652,(R u34 Z1911 34),(R Z2881 u55 55),Z4109⟩,⟨(R u23 Z1037 23),(R u57 (R u45 Z2083 45) 57),(R Z3225 u128 128),(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z221 65),Z1397,(R u45 Z2336 45),Z3741⟩,⟨(R Z511 u66 66),Z1765,Z2679,Z3906⟩,⟨(R u79 Z765 79),(R Z1982 u55 55),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4154⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3317,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z294 u66 66),(R Z1446 u96 96),(R u63 (R u45 Z2385 45) 63),Z3800⟩,⟨Z554,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨Z917,Z2016,Z3085,Z917⟩,⟨(R u23 Z1185 23),(R Z2220 u123 123),Z3488,(R u23 Z1185 23)⟩⟩⟩,⟨⟨⟨Z88,Z1288,Z2255,Z3594⟩,⟨(R u80 Z381 80),Z1500,(R u80 Z2479 80),Z3837⟩,⟨Z624,(R u45 Z1872 45),Z2788,Z4060⟩,⟨(R u82 Z999 82),Z2053,(R Z3200 u61 61),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1364 u59 59),(R u45 Z2277 45),Z3688⟩,⟨(R u65 Z447 65),(R u63 (R u23 Z1568 23) 63),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨Z671,(R u98 Z1932 98),Z2897,Z4115⟩,⟨Z1057,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3235 63),Z1057⟩⟩,⟨⟨(R u65 Z232 65),Z1404,Z2367,Z3760⟩,⟨Z522,Z1778,Z2690,Z3914⟩,⟨(R u80 (R u79 Z807 79) 80),Z1988,(R u57 Z2969 57),Z4161⟩,⟨(R u82 Z1113 82),Z2170,Z3327,(R u82 Z1113 82)⟩⟩,⟨⟨Z307,(R Z1471 u61 61),(R u63 (R u45 Z2396 45) 63),Z3806⟩,⟨Z558,(R u34 Z1814 34),Z2735,Z3952⟩,⟨(R u23 Z935 23),Z2021,(R Z3094 u59 59),(R u23 Z935 23)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2224,Z3536,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),Z2261,Z3620⟩,⟨(R u80 Z388 80),Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848⟩,⟨(R u45 Z628 45),Z1894,(R Z2801 u114 114),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u82 Z1010 82),Z2059,Z3211,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1370,(R (R u45 Z2299 45) u61 61),Z3721⟩,⟨Z455,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨(R Z694 u16 16),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z4122⟩,⟨(R (R Z1071 u81 81) u87 87),(R u34 Z2134 34),(R u127 Z3255 127),(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1429,Z2371,Z3765⟩,⟨Z542,Z1790,(R Z2697 u114 114),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u80 Z814 80),Z2006,Z3003,(R u80 Z814 80)⟩,⟨(R u23 Z1141 23),(R Z2195 u59 59),Z3335,(R u23 Z1141 23)⟩⟩,⟨⟨(R u79 Z328 79),Z1480,(R u127 (R u79 Z2418 79) 127),Z3813⟩,⟨Z574,(R u98 Z1829 98),(R Z2748 u119 119),Z4034⟩,⟨Z951,Z2030,Z3117,Z951⟩,⟨(R u57 Z1239 57),Z2230,Z3542,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),Z2267,Z3641⟩,⟨(R u1 Z420 1),Z1534,Z2597,Z3859⟩,⟨(R u79 Z645 79),(R (R Z1904 u97 97) u109 109),Z2870,(R (R Z4078 u32 32) u96 96)⟩,⟨Z1023,(R u57 (R u45 Z2070 45) 57),Z3221,Z1023⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1390 u95 95) u123 123),(R u45 Z2330 45),Z3735⟩,⟨(R Z506 u66 66),Z1751,Z2655,Z3895⟩,⟨(R u80 (R u79 Z752 79) 80),Z1955,(R u57 Z2932 57),Z4137⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),(R u63 Z3267 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z276,(R Z1441 u96 96),(R Z2378 u109 109),Z3787⟩,⟨Z546,(R Z1794 u97 97),Z2707,Z3934⟩,⟨(R u82 Z906 82),(R Z2010 u119 119),(R (R Z3013 u114 114) u121 121),(R u82 Z906 82)⟩,⟨(R (R u23 Z1153 23) u55 55),Z2211,Z3399,(R (R u23 Z1153 23) u55 55)⟩⟩,⟨⟨(R u79 Z341 79),Z1491,Z2435,Z3827⟩,⟨(R u80 Z597 80),(R u98 Z1840 98),Z2753,Z4044⟩,⟨(R (R Z966 u81 81) u87 87),Z2041,(R (R Z3122 u123 123) u128 128),(R (R Z966 u81 81) u87 87)⟩,⟨(R u57 Z1251 57),Z2236,Z3574,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1273,Z2252,Z3589⟩,⟨(R Z375 u16 16),(R Z1497 u95 95),(R Z2460 u16 16),Z3832⟩,⟨Z611,(R u45 Z1866 45),Z2782,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u18 Z983 18),Z2046,Z3177,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,Z2273,Z3683⟩,⟨(R u65 Z441 65),(R Z1547 u96 96),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u79 Z656 79),(R u34 Z1916 34),(R Z2882 u55 55),Z4110⟩,⟨(R u23 Z1038 23),Z2094,(R Z3226 u128 128),(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z226 65),Z1398,(R u45 Z2338 45),Z3756⟩,⟨Z512,Z1766,Z2680,Z3907⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1983 u55 55),Z2965,Z4157⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3318,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1447,(R u63 Z2388 63),Z3801⟩,⟨(R u79 Z555 79),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u23 Z922 23),Z2018,Z3088,(R u23 Z922 23)⟩,⟨(R u23 Z1192 23),(R Z2221 u123 123),Z3496,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1290 18),Z2256,Z3595⟩,⟨Z382,Z1506,(R Z2482 u128 128),Z3839⟩,⟨(R u45 Z625 45),(R Z1875 u33 33),Z2793,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),Z2054,(R Z3201 u61 61),(R u82 Z1000 82)⟩⟩,⟨⟨Z139,(R Z1366 u59 59),(R u45 Z2283 45),Z3716⟩,⟨(R u65 Z449 65),(R u63 (R u23 Z1571 23) 63),(R Z2643 u119 119),Z3880⟩,⟨Z678,(R u98 Z1936 98),Z2898,Z4118⟩,⟨Z1058,Z2117,(R u63 Z3236 63),Z1058⟩⟩,⟨⟨(R u65 Z233 65),Z1423,Z2368,Z3762⟩,⟨Z532,Z1779,Z2691,Z3916⟩,⟨(R u80 (R u79 Z808 79) 80),Z1991,(R u57 Z2971 57),Z4163⟩,⟨(R u82 Z1114 82),Z2172,Z3328,(R u82 Z1114 82)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1473 u61 61),(R u63 Z2399 63),Z3808⟩,⟨Z562,(R u98 Z1826 98),Z2736,Z3956⟩,⟨(R u23 Z936 23),Z2025,(R Z3096 u59 59),(R u23 Z936 23)⟩,⟨(R (R Z1232 u87 87) u96 96),Z2227,Z3538,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1322 82),Z2262,Z3632⟩,⟨Z402,Z1519,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3849⟩,⟨(R u45 Z637 45),(R (R Z1899 u97 97) u109 109),(R Z2802 u114 114),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u82 Z1011 82),Z2060,Z3212,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1375,(R (R u45 Z2300 45) u61 61),Z3722⟩,⟨Z460,(R u98 Z1739 98),Z2647,Z3884⟩,⟨(R Z695 u16 16),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z4123⟩,⟨(R (R Z1072 u81 81) u87 87),(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z244,Z1430,Z2374,Z3774⟩,⟨(R u79 Z543 79),Z1791,(R Z2699 u114 114),Z3928⟩,⟨(R u80 Z816 80),(R Z2007 u119 119),Z3004,(R u80 Z816 80)⟩,⟨(R u23 Z1146 23),(R Z2196 u59 59),Z3339,(R u23 Z1146 23)⟩⟩,⟨⟨Z330,Z1482,(R u127 Z2425 127),Z3816⟩,⟨Z575,(R u98 Z1836 98),(R Z2749 u119 119),(R (R Z4035 u32 32) u96 96)⟩,⟨Z952,Z2031,(R (R Z3118 u123 123) u128 128),Z952⟩,⟨(R u57 Z1242 57),Z2232,Z3543,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1329 82),Z2268,Z3642⟩,⟨(R u1 Z423 1),Z1535,Z2604,Z3860⟩,⟨(R u79 Z646 79),Z1905,Z2872,Z4103⟩,⟨(R u23 Z1025 23),(R u57 Z2074 57),Z3222,(R u23 Z1025 23)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),(R u45 Z2331 45),Z3737⟩,⟨(R Z507 u66 66),Z1752,Z2656,Z3896⟩,⟨(R u80 (R u79 Z754 79) 80),Z1958,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4139⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),(R u63 Z3269 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z277,(R Z1442 u96 96),(R Z2379 u109 109),Z3789⟩,⟨Z548,(R Z1795 u97 97),Z2710,Z3935⟩,⟨(R u82 Z907 82),Z2011,(R (R Z3015 u114 114) u121 121),(R u82 Z907 82)⟩,⟨(R (R u23 Z1154 23) u55 55),(R Z2217 u123 123),Z3439,(R (R u23 Z1154 23) u55 55)⟩⟩,⟨⟨(R u79 Z344 79),Z1492,Z2456,Z3828⟩,⟨(R u80 Z598 80),(R u98 Z1841 98),Z2755,Z4045⟩,⟨(R Z967 u81 81),Z2042,(R u127 Z3152 127),(R Z967 u81 81)⟩,⟨(R u57 Z1254 57),Z2240,Z3575,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1285 u81 81) u121 121),Z2253,Z3591⟩,⟨(R Z377 u16 16),Z1498,(R u80 Z2474 80),Z3833⟩,⟨Z615,(R u45 Z1867 45),Z2783,Z4056⟩,⟨(R u82 Z997 82),Z2047,Z3195,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1344,Z2274,Z3684⟩,⟨(R u65 Z443 65),(R Z1552 u96 96),Z2630,Z3875⟩,⟨(R u79 Z658 79),(R u34 Z1917 34),(R Z2883 u55 55),Z4112⟩,⟨(R u23 Z1039 23),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3227 u128 128),(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1402,(R u45 Z2339 45),Z3758⟩,⟨Z516,(R Z1769 u33 33),Z2681,Z3912⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1984 u55 55),(R u57 Z2966 57),Z4158⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3321,(R u82 Z1108 82)⟩⟩,⟨⟨Z300,(R Z1469 u61 61),(R u63 Z2390 63),Z3803⟩,⟨(R u79 Z556 79),(R u34 Z1803 34),Z2731,Z3949⟩,⟨(R u23 Z924 23),Z2019,(R Z3092 u59 59),(R u23 Z924 23)⟩,⟨Z1224,(R Z2222 u123 123),Z3498,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),Z2257,Z3596⟩,⟨(R u80 Z384 80),Z1508,Z2488,Z3840⟩,⟨Z626,Z1881,Z2794,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u82 Z1007 82),Z2056,Z3208,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1367 u59 59),(R u45 Z2285 45),Z3718⟩,⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2644 u123 123),Z3881⟩,⟨Z680,(R u98 Z1937 98),Z2904,Z4119⟩,⟨Z1069,(R u34 Z2125 34),(R u63 Z3246 63),Z1069⟩⟩,⟨⟨(R u65 Z237 65),Z1424,Z2369,Z3763⟩,⟨(R u79 Z539 79),Z1780,Z2692,Z3917⟩,⟨(R u80 (R u79 Z810 79) 80),Z1997,(R u57 Z2972 57),Z4167⟩,⟨(R u82 Z1115 82),(R Z2191 u59 59),Z3331,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z316 23),Z1478,(R u127 Z2414 127),Z3809⟩,⟨Z565,(R u98 Z1827 98),Z2744,Z3959⟩,⟨Z937,Z2026,Z3111,Z937⟩,⟨(R (R Z1233 u87 87) u96 96),Z2228,Z3539,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),Z2265,Z3635⟩,⟨Z406,Z1532,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3854⟩,⟨(R u45 Z638 45),(R (R Z1900 u97 97) u109 109),(R Z2804 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u82 Z1012 82),Z2064,Z3213,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1381,(R (R u45 Z2302 45) u61 61),Z3724⟩,⟨Z471,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2652,Z3885⟩,⟨Z722,(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128),Z4135⟩,⟨(R Z1074 u81 81),(R u98 Z2148 98),(R u63 Z3265 63),(R Z1074 u81 81)⟩⟩,⟨⟨Z249,Z1436,Z2375,Z3784⟩,⟨(R u79 Z544 79),Z1792,Z2700,Z3929⟩,⟨(R (R u80 Z829 80) u96 96),(R Z2008 u119 119),Z3007,(R (R u80 Z829 80) u96 96)⟩,⟨(R (R u23 Z1151 23) u55 55),Z2203,Z3341,(R (R u23 Z1151 23) u55 55)⟩⟩,⟨⟨(R u79 Z331 79),Z1483,(R u127 (R u79 Z2427 79) 127),Z3817⟩,⟨(R Z588 u16 16),(R u98 Z1837 98),(R Z2750 u119 119),Z4038⟩,⟨Z963,Z2039,(R (R Z3119 u123 123) u128 128),Z963⟩,⟨(R u57 Z1245 57),Z2233,Z3560,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1332 82),Z2269,Z3661⟩,⟨(R u65 Z434 65),Z1536,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u79 Z647 79),(R u34 Z1906 34),Z2873,Z4105⟩,⟨(R u23 Z1027 23),(R u57 (R u45 Z2076 45) 57),Z3223,(R u23 Z1027 23)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R u45 Z2332 45),Z3738⟩,⟨(R Z509 u66 66),Z1763,(R Z2673 u50 50),Z3901⟩,⟨(R u80 (R u79 Z755 79) 80),Z1959,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4140⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),(R u63 Z3270 63),(R u18 Z1089 18)⟩⟩,⟨⟨Z283,(R Z1443 u96 96),(R Z2380 u109 109),Z3791⟩,⟨(R u79 Z550 79),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3936⟩,⟨(R u82 Z910 82),Z2013,(R (R Z3016 u114 114) u121 121),(R u82 Z910 82)⟩,⟨(R (R u23 Z1155 23) u55 55),Z2218,Z3445,(R (R u23 Z1155 23) u55 55)⟩⟩,⟨⟨(R Z349 u87 87),(R Z1494 u95 95),(R Z2457 u16 16),Z3829⟩,⟨(R u80 Z603 80),Z1850,(R Z2776 u50 50),Z4046⟩,⟨(R (R Z969 u81 81) u87 87),Z2043,(R u127 Z3154 127),(R (R Z969 u81 81) u87 87)⟩,⟨(R Z1256 u17 17),Z2241,Z3577,(R Z1256 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

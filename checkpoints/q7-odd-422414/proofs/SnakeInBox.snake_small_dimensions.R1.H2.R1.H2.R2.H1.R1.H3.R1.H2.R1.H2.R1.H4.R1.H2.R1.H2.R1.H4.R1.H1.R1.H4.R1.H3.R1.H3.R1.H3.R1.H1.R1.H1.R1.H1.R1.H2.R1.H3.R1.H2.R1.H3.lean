import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2514689 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816351084699) (lf 8855486620552901755048) (lf 196624)) (node (lf 5570224147) (lf 58829174317131) (lf 8389566549) (lf 1335397)) (node (lf 811043) (lf 6107586579) (lf 3457297) (lf 14362124374)) (node (lf 7315234859) (lf 16913244372) (lf 3490139) (lf 7315234859))) (node (node (lf 11208351879) (lf 1432179320012849198) (lf 1126029664987136170) (lf 16643981328)) (node (lf 14228553877) (lf 7315497035) (lf 16712114409) (lf 15369355310)) (node (lf 1026919682631073954) (lf 14564368533) (lf 3522863) (lf 15705350250)) (node (lf 96218677297294) (lf 1585337443887579216) (lf 3506535) (lf 96218677297294))) (node (node (lf 13624254603) (lf 56630151028807) (lf 132507057873069) (lf 16107044888)) (node (lf 963870385950048390) (lf 12322848423588720590862) (lf 1139548161054703836) (lf 136351656640566)) (node (lf 8486322021408760414342) (lf 999917878962176150) (lf 3350935) (lf 138555109113976)) (node (lf 837768498751226002) (lf 2007269) (lf 3457393) (lf 837768498751226002))) (node (node (lf 43433863553039) (lf 1035945575462789254) (lf 132507057856721) (lf 16107044892)) (node (lf 102264984453258) (lf 62127843434513) (lf 1056881) (lf 1876035)) (node (lf 96218878664843) (lf 119311374647496) (lf 3490127) (lf 96218878664843)) (node (lf 12282388631) (lf 66528037642343) (lf 3449251) (lf 12282388631)))) (node (node (node (lf 1138823) (lf 102816283967642) (lf 59930565173291) (lf 11677319184)) (node (lf 12013707411) (lf 58829174300683) (lf 68727329169461) (lf 16107044899)) (node (lf 1859747) (lf 14228807826) (lf 3244315) (lf 131955757547606)) (node (lf 1433647) (lf 778327) (lf 3440993) (lf 1433647))) (node (node (lf 13356032135) (lf 811075) (lf 1941613) (lf 1335320)) (node (lf 30238247673863) (lf 14027432139) (lf 16980599019) (lf 136351119769646)) (node (lf 30239724199943) (lf 48934106587207) (lf 3424567) (lf 16644874360)) (node (lf 1466419) (lf 7181492323) (lf 3309929) (lf 1466419))) (node (node (lf 11476885643) (lf 56630687883271) (lf 132507057627309) (lf 1335324)) (node (lf 1261056275853262856) (lf 114912858267791) (lf 139104597410012) (lf 117660227125306)) (node (lf 1384615) (lf 1777753) (lf 3260741) (lf 1384615)) (node (lf 1482931) (lf 1612345848116297798) (lf 3391859) (lf 1482931))) (node (node (lf 113811198697611) (lf 7047028807) (lf 16175136976) (lf 11678277678)) (node (lf 10478164998020038606868) (lf 132505178595533) (lf 3227907) (lf 16643981379)) (node (lf 102816082649227) (lf 12765570287955625000986) (lf 3391829) (lf 102816082649227)) (node (lf 1499305) (lf 66528037642313) (lf 3219847) (lf 1499305)))) (node (node (node (lf 1335435) (lf 1126002723126591642) (lf 1630362445917274154) (lf 13825064976)) (node (lf 12013756563) (lf 113813212455051) (lf 1135043461982748852) (lf 16912769148)) (node (lf 1417379) (lf 5704933397) (lf 3309861) (lf 1876058)) (node (lf 11142112670088899674126) (lf 6376054863) (lf 3539297) (lf 11142112670088899674126))) (node (node (lf 1138699) (lf 1745097) (lf 68726792478765) (lf 548888)) (node (lf 47832446984199) (lf 15906513101) (lf 2072701) (lf 113261912113206)) (node (lf 100617059377319) (lf 12617996333166656897046) (lf 3359035) (lf 131956831289446)) (node (lf 3691405331) (lf 1876069) (lf 3441003) (lf 3691405331))) (node (node (lf 24740957921293) (lf 118211393167559) (lf 9298226494919463764140) (lf 548892)) (node (lf 50029725442067) (lf 999913480378728590) (lf 210015311609918) (lf 126456320278586)) (node (lf 32438747504683) (lf 5973401625) (lf 3342663) (lf 32438747504683)) (node (lf 1499191) (lf 128108608643239) (lf 3539315) (lf 1499191))) (node (node (lf 13892968591) (lf 14027399367) (lf 203417436569682) (lf 12483584058)) (node (lf 1826971) (lf 131955422773448) (lf 3350935) (lf 13825253454)) (node (lf 6862972516324592599178) (lf 6241869909) (lf 3424599) (lf 6862972516324592599178)) (node (lf 2039977) (lf 108807751488355205353373736) (lf 3441021) (lf 2039977)))) (node (node (node (lf 4764852231) (lf 68723570745373) (lf 130307900137643) (lf 1875984)) (node (lf 15944596496403) (lf 128656552321162) (lf 13872528070710125199448) (lf 113261375242286)) (node (lf 1876137) (lf 14832804051) (lf 3309867) (lf 16643981402)) (node (lf 96218677297294) (lf 6241853521) (lf 3359079) (lf 96218677297294))) (node (node (lf 2885902347) (lf 1876181) (lf 68726792233005) (lf 827416)) (node (lf 12282159239) (lf 44535523139655) (lf 14020102025498287898684) (lf 15369420854)) (node (lf 127005338427527) (lf 119311441748119) (lf 3506491) (lf 136355146301546)) (node (lf 102816485367955) (lf 958565) (lf 3309933) (lf 102816485367955))) (node (node (lf 25839664226315) (lf 127007486173319) (lf 13577380161132188991568) (lf 827420)) (node (lf 50031738707979) (lf 5436465229) (lf 8658067569) (lf 138550948364346)) (node (lf 58827026554891) (lf 8120901657) (lf 3359055) (lf 58827026554891)) (node (lf 1396146124410372118) (lf 1044962122311188646) (lf 3252619) (lf 1396146124410372118))) (node (node (lf 10035389090457605750792) (lf 15638077641) (lf 2007157) (lf 14362001443)) (node (lf 122056126677134) (lf 6107603027) (lf 3514795) (lf 131955220676686)) (node (lf 8633913991695749628042) (lf 68725718605853) (lf 3359067) (lf 8633913991695749628042)) (node (lf 11584834534455804051498) (lf 136904835915977) (lf 3441023) (lf 11584834534455804051498))))) (node (node (node (node (lf 286727) (lf 138001260109995) (lf 9150634525732254580904) (lf 229392)) (node (lf 3422773267) (lf 58829979623499) (lf 8389566517) (lf 15436374118)) (node (lf 1368227) (lf 102157552558725185994768402) (lf 3522833) (lf 15369683030)) (node (lf 7315365933) (lf 16913244364) (lf 3318163) (lf 7315365933))) (node (node (lf 13355835527) (lf 581699) (lf 1062978719843958954) (lf 16912449552)) (node (lf 1237015) (lf 7315529805) (lf 16712114393) (lf 126455514972206)) (node (lf 1368103) (lf 16443482325) (lf 3309875) (lf 16107044965)) (node (lf 26941189333009) (lf 1585337443887546448) (lf 3539303) (lf 26941189333009))) (node (node (lf 10403045515) (lf 56630687948871) (lf 139104127639725) (lf 16643981336)) (node (lf 48929945346057) (lf 12322848423038629232654) (lf 139105000128748) (lf 138550679928886)) (node (lf 3288670247) (lf 972895731106496662) (lf 3547567) (lf 3288670247)) (node (lf 1482805) (lf 1892455) (lf 3482023) (lf 1482805))) (node (node (lf 9961448974183116652550) (lf 1646665) (lf 132506990739664) (lf 16643981340)) (node (lf 33537051025429) (lf 5436448785) (lf 3162371) (lf 15435874371)) (node (lf 129204361732267) (lf 136354006204616) (lf 3162451) (lf 129204361732267)) (node (lf 12282290327) (lf 62129454243913) (lf 3473785) (lf 12282290327)))) (node (node (node (lf 1204359) (lf 137451504287914) (lf 58830516477995) (lf 12214255632)) (node (lf 10403111059) (lf 58829979607051) (lf 112434676557187076642734132) (lf 16107462768)) (node (lf 335907) (lf 14363025554) (lf 3522845) (lf 136353804124246)) (node (lf 26941189349391) (lf 778319) (lf 3473761) (lf 26941189349391))) (node (node (lf 13745036271623) (lf 827469) (lf 68727060930667) (lf 11677319192)) (node (lf 47830433718279) (lf 14832738507) (lf 16980598971) (lf 138550143057966)) (node (lf 56628540203047) (lf 48934106488855) (lf 3473719) (lf 16912449637)) (node (lf 3691421747) (lf 106993846205060452603936802) (lf 3342697) (lf 3691421747))) (node (node (lf 13624369291) (lf 98530627489893313900199942) (lf 9298240007368016167116) (lf 11677319196)) (node (lf 1261056275853246472) (lf 122609573945487) (lf 1056863) (lf 12482986042)) (node (lf 15637749927) (lf 5973401685) (lf 3293509) (lf 15637749927)) (node (lf 16443154611) (lf 1612345848116297766) (lf 3424627) (lf 16443154611))) (node (node (lf 11745222791) (lf 4899528713) (lf 132506990739664) (lf 12214255651)) (node (lf 10478164998020038557708) (lf 132505178595529) (lf 3260675) (lf 16912449603)) (node (lf 129205167055019) (lf 12765570287955624935450) (lf 3424597) (lf 129205167055019)) (node (lf 2039991) (lf 66528037642281) (lf 3375485) (lf 2039991)))) (node (node (node (lf 1335443) (lf 33539064504349) (lf 1630361895557480490) (lf 14362001424)) (node (lf 14161240211) (lf 129206509461643) (lf 1117027413064843444) (lf 100067235512366)) (node (lf 1482915) (lf 6241853525) (lf 3326245) (lf 15435874394)) (node (lf 11142112670088899641358) (lf 14967038159) (lf 3162467) (lf 11142112670088899641358))) (node (node (lf 1812062219) (lf 1876169) (lf 59930564993069) (lf 13825064984)) (node (lf 12282159251) (lf 15906611405) (lf 68727329366077) (lf 117659958689846)) (node (lf 127005338443943) (lf 12617996333166656798742) (lf 3391803) (lf 136354877866086)) (node (lf 92484965266054652776169490) (lf 827491) (lf 3457387) (lf 92484965266054652776169490))) (node (node (lf 42333143965709) (lf 127008023060679) (lf 1974385) (lf 13825064988)) (node (lf 50029725442059) (lf 999913480378695822) (lf 2056415) (lf 128655343566906)) (node (lf 58827026571307) (lf 66526426882073) (lf 3162443) (lf 58827026571307)) (node (lf 34638307680279) (lf 128108608413863) (lf 3277173) (lf 34638307680279))) (node (node (lf 927837190347636870) (lf 14564270279) (lf 203417436569650) (lf 1335363)) (node (lf 1237135) (lf 131955422757064) (lf 3416479) (lf 15369617486)) (node (lf 8633913991695816810658) (lf 6241869901) (lf 3490135) (lf 8633913991695816810658)) (node (lf 136351657132200) (lf 136905372803303) (lf 3359103) (lf 136351657132200)))) (node (node (node (lf 2617434119) (lf 4228341815) (lf 138004481728683) (lf 15435874320)) (node (lf 29139004497941) (lf 1679437) (lf 1693423836756607080) (lf 117659421818926)) (node (lf 1482925) (lf 16443416787) (lf 3408175) (lf 16912449626)) (node (lf 11745444006) (lf 12987084340327049003088) (lf 3408231) (lf 11745444006))) (node (node (lf 5033385995) (lf 125358554317000) (lf 110016382146554406048989228) (lf 1875992)) (node (lf 14429642887) (lf 44535523106831) (lf 139105067245805) (lf 126456051843126)) (node (lf 127005875298439) (lf 119311441649815) (lf 3522875) (lf 138554169589866)) (node (lf 102816619585683) (lf 1876195) (lf 3285391) (lf 102816619585683))) (node (node (lf 43431850270731) (lf 127008023044231) (lf 13577380161132188991536) (lf 1875996)) (node (lf 10404224881745549475850) (lf 5436465225) (lf 1056893) (lf 13825065027)) (node (lf 58827831861259) (lf 103972048106303450790821912) (lf 3408207) (lf 58827831861259)) (node (lf 1396149973036613654) (lf 127558852591782) (lf 3375481) (lf 1396149973036613654))) (node (node (lf 10035389090457605734408) (lf 15638143177) (lf 8389599349) (lf 14362632278)) (node (lf 319523) (lf 50033483997203) (lf 3547567) (lf 136353267253326)) (node (lf 1417261) (lf 6241755165) (lf 3391835) (lf 1417261)) (node (lf 11584834534455804051482) (lf 136904835915945) (lf 3473791) (lf 11584834534455804051482))))) (node (node (node (node (lf 548871) (lf 138001260109979) (lf 9150666052578913616040) (lf 286736)) (node (lf 5570256915) (lf 58829979639883) (lf 68727597867093) (lf 15704342563)) (node (lf 1400995) (lf 118211795902611) (lf 3490073) (lf 126458199326806)) (node (lf 15906218155) (lf 1826911) (lf 3375457) (lf 15906218155))) (node (node (lf 11208417415) (lf 614467) (lf 1126029664986939562) (lf 229400)) (node (lf 30238247673875) (lf 7315628109) (lf 16712016089) (lf 128654538260526)) (node (lf 30239724216359) (lf 9003002018649834406036) (lf 3359031) (lf 16108003440)) (node (lf 62125695688721) (lf 1585337443753328720) (lf 3178857) (lf 62125695688721))) (node (node (lf 11476787339) (lf 47834057990151) (lf 139104396091597) (lf 16912449560)) (node (lf 10330573011789929414664) (lf 114912858300615) (lf 139105000128732) (lf 12482797626)) (node (lf 7046766631) (lf 999917878962077846) (lf 3178821) (lf 7046766631)) (node (lf 7852171315) (lf 57731273482311) (lf 3506545) (lf 7852171315))) (node (node (lf 11745222795) (lf 5436416071) (lf 16175169768) (lf 16912449564)) (node (lf 51131384569883) (lf 7583965257) (lf 3187075) (lf 15704342595)) (node (lf 102815948431499) (lf 50033349713947) (lf 3277139) (lf 102815948431499)) (node (lf 100617260679318) (lf 62129454243881) (lf 3506553) (lf 100617260679318)))) (node (node (node (lf 1335431) (lf 137451504287898) (lf 1630362445917470794) (lf 12482723856)) (node (lf 12013723795) (lf 99740291179273090748661770) (lf 139104933028053) (lf 16643981347)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3178789) (lf 138552827412566)) (node (lf 11142112670088899674150) (lf 6376087639) (lf 3490145) (lf 11142112670088899674150))) (node (node (lf 22541666230281) (lf 11953940565911115726914) (lf 62129722712141) (lf 12214255640)) (node (lf 47832447000599) (lf 15906480331) (lf 16846250171) (lf 102266795671606)) (node (lf 56628540137479) (lf 47834326425623) (lf 3506487) (lf 16913309820)) (node (lf 3959857203) (lf 126459139874978) (lf 3359083) (lf 3959857203))) (node (node (lf 13624500363) (lf 98531217785703672605851654) (lf 9298240007368016167084) (lf 12214255644)) (node (lf 1269787) (lf 113813078204559) (lf 1056831) (lf 12483076154)) (node (lf 1908905) (lf 5973401673) (lf 3342661) (lf 1908905)) (node (lf 1482901) (lf 1612345848116068390) (lf 3473779) (lf 1482901))) (node (node (lf 13892706439) (lf 5973352521) (lf 7852548179) (lf 12215148598)) (node (lf 1269911) (lf 114912791199944) (lf 3293443) (lf 117661569302606)) (node (lf 129204361715851) (lf 12765570287405265141786) (lf 3359063) (lf 129204361715851)) (node (lf 16711606441) (lf 62129453998121) (lf 3391869) (lf 16711606441)))) (node (node (node (lf 89070240874630) (lf 68723570860061) (lf 138004616012003) (lf 737296)) (node (lf 14161436819) (lf 113263389532298) (lf 1135041811574325428) (lf 102266258800686)) (node (lf 1417385) (lf 102762974726248130400632852) (lf 3211559) (lf 15704342618)) (node (lf 11142112669538808283150) (lf 1827031) (lf 3309923) (lf 11142112669538808283150))) (node (node (lf 2885804043) (lf 1745101) (lf 68727060930637) (lf 14362001432)) (node (lf 14429642899) (lf 14832738445) (lf 14020102025498824900700) (lf 12214550582)) (node (lf 100617059360903) (lf 12617996332616565440534) (lf 3440955) (lf 138553901154406)) (node (lf 102816619602099) (lf 860261) (lf 3506539) (lf 102816619602099))) (node (node (lf 13691363466) (lf 127008023109831) (lf 62129722695729) (lf 14362001436)) (node (lf 50031738724379) (lf 999912930287337614) (lf 2048222) (lf 131953878499386)) (node (lf 32438747488267) (lf 5973385241) (lf 3391821) (lf 32438747488267)) (node (lf 1396149973036711974) (lf 127558852821190) (lf 3309941) (lf 1396149973036711974))) (node (node (lf 44533509398543) (lf 15638012103) (lf 203417436438578) (lf 13825064995)) (node (lf 1826967) (lf 1728595) (lf 3449251) (lf 126457662455886)) (node (lf 8633859947400709554314) (lf 8389369947) (lf 3539287) (lf 8633859947400709554314)) (node (lf 1531963) (lf 132506789404873) (lf 3383707) (lf 1531963)))) (node (node (node (lf 4764917767) (lf 4228341807) (lf 138004481532075) (lf 15704342544)) (node (lf 46731190542357) (lf 5436448843) (lf 1693423836756607064) (lf 11677679662)) (node (lf 1876141) (lf 14832836821) (lf 3440943) (lf 15436914790)) (node (lf 11745443982) (lf 1585318752055656528) (lf 3424615) (lf 11745443982))) (node (node (lf 9597722763) (lf 1630279) (lf 110016824881924623227781164) (lf 15435874328)) (node (lf 14429905047) (lf 12322848423588720623686) (lf 139105067180253) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 118211661586583) (lf 3162431) (lf 136355548954736)) (node (lf 837769598330101922) (lf 1908965) (lf 3375473) (lf 837769598330101922))) (node (node (lf 25839664226311) (lf 963883583378350214) (lf 13577380161132188794928) (lf 15435874332)) (node (lf 12550627475) (lf 7583965263) (lf 8658034801) (lf 14362001475)) (node (lf 90067113590792198824411146) (lf 136903762043093) (lf 3440975) (lf 90067113590792198824411146)) (node (lf 11437260579116744491030) (lf 127008761233574) (lf 3408249) (lf 11437260579116744491030))) (node (node (lf 1204243) (lf 1663051) (lf 8121131093) (lf 737315)) (node (lf 352291) (lf 6107619411) (lf 3383707) (lf 138552290541646)) (node (lf 3288703019) (lf 8389369885) (lf 3440987) (lf 3288703019)) (node (lf 11584834534455803985946) (lf 136905372803273) (lf 3506559) (lf 11584834534455803985946))))) (node (node (node (node (lf 9518817198302440800262) (lf 138001260044443) (lf 1925227) (lf 1335312)) (node (lf 5570453523) (lf 50033081278475) (lf 68727597867061) (lf 15704809578)) (node (lf 1466531) (lf 14363033811) (lf 3522841) (lf 128657222615126)) (node (lf 129753983303820) (lf 778331) (lf 3408225) (lf 129753983303820))) (node (node (lf 13355901063) (lf 680003) (lf 1126029114627145898) (lf 286744)) (node (lf 47830433718291) (lf 100344827939109294114947084) (lf 136905574121688) (lf 131953073193006)) (node (lf 56628540153895) (lf 1761367) (lf 3408183) (lf 16643981413)) (node (lf 62125695639569) (lf 1859683) (lf 3211625) (lf 62125695639569))) (node (node (lf 13624270987) (lf 56630151012359) (lf 139104396091565) (lf 286748)) (node (lf 1261056275853262868) (lf 114912858300559) (lf 139105000063196) (lf 113262180548666)) (node (lf 7046832169) (lf 999917328870719638) (lf 3195205) (lf 7046832169)) (node (lf 7852236853) (lf 57731273252903) (lf 3359091) (lf 7852236853))) (node (node (lf 13892706443) (lf 5973286983) (lf 16175169744) (lf 11677319203)) (node (lf 51131384569869) (lf 7583965201) (lf 3195139) (lf 16107044931)) (node (lf 129205167038635) (lf 12765570287955625001034) (lf 3293523) (lf 129205167038635)) (node (lf 1499317) (lf 66527500754985) (lf 3187075) (lf 1499317)))) (node (node (node (lf 1204363) (lf 137451504222362) (lf 1630362445917470762) (lf 548880)) (node (lf 14161207443) (lf 129206509478091) (lf 139104933028021) (lf 16644333688)) (node (lf 1384611) (lf 7852433491) (lf 3195173) (lf 827482)) (node (lf 11142049619144025096206) (lf 6376087631) (lf 3514795) (lf 11142049619144025096206))) (node (node (lf 40133852274697) (lf 1679561) (lf 68726792478797) (lf 12482723864)) (node (lf 47832446984211) (lf 14832771277) (lf 138555311341754) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 12617996333166656897094) (lf 3522871) (lf 128658296356966)) (node (lf 3959873587) (lf 128658163130530) (lf 3391851) (lf 3959873587))) (node (node (lf 15944059559947) (lf 98531217821732469624815622) (lf 8855504637150434525356) (lf 12482723868)) (node (lf 32437539397651) (lf 999913480378728646) (lf 778303) (lf 15369453626)) (node (lf 1400875) (lf 8120901719) (lf 3162439) (lf 1400875)) (node (lf 2007221) (lf 1612345298024710182) (lf 3506547) (lf 2007221))) (node (node (lf 113811198697607) (lf 7047028745) (lf 7852417075) (lf 12482723875)) (node (lf 1269903) (lf 131955422773452) (lf 3326211) (lf 13825163342)) (node (lf 129205167022219) (lf 1810525) (lf 3408215) (lf 129205167022219)) (node (lf 2039989) (lf 108807751456828358694338600) (lf 3416479) (lf 2039989)))) (node (node (node (lf 1543626759) (lf 68723570810909) (lf 138004616011947) (lf 827408)) (node (lf 7748434236364146507923) (lf 1053955576194228362) (lf 2039929) (lf 11677491246)) (node (lf 1482921) (lf 14564368595) (lf 3162411) (lf 16107044954)) (node (lf 96218744414351) (lf 1827023) (lf 3342691) (lf 96218744414351))) (node (node (lf 5033287691) (lf 1876173) (lf 68727060930605) (lf 737304)) (node (lf 118209782145171) (lf 1695823) (lf 14020102025498824769596) (lf 12214640694)) (node (lf 127005875364007) (lf 119311441748167) (lf 3473723) (lf 131957099724906)) (node (lf 100617462112403) (lf 893029) (lf 3539307) (lf 100617462112403))) (node (node (lf 1171471) (lf 118211393151111) (lf 62129454063665) (lf 737308)) (node (lf 50031738707987) (lf 1712209) (lf 8658067577) (lf 136351925076026)) (node (lf 58827831894059) (lf 5973286937) (lf 3457357) (lf 58827831894059)) (node (lf 1396149973036711958) (lf 127558852821158) (lf 3342709) (lf 1396149973036711958))) (node (node (lf 26939175837705) (lf 14564335817) (lf 203416228479026) (lf 13825761358)) (node (lf 1826959) (lf 50033618231379) (lf 3482023) (lf 128656685744206)) (node (lf 8633913990596238000266) (lf 6241869853) (lf 3211609) (lf 8633913990596238000266)) (node (lf 32439015923739) (lf 132506789404841) (lf 3408255) (lf 32439015923739)))) (node (node (node (lf 10134610055) (lf 4228309039) (lf 1126029664987136202) (lf 16107044880)) (node (lf 12080816274) (lf 6241755211) (lf 1693423836756508760) (lf 11677769774)) (node (lf 1876149) (lf 16443449557) (lf 3457327) (lf 15704342629)) (node (lf 11745411214) (lf 1585337443887579224) (lf 3457383) (lf 11745411214))) (node (node (lf 10403029131) (lf 47834058006599) (lf 139104396091627) (lf 15704342552)) (node (lf 118209782145159) (lf 12322848423588720623630) (lf 139104664527069) (lf 131953610063926)) (node (lf 8486285992611741450374) (lf 999917878962176198) (lf 3277119) (lf 138554572243056)) (node (lf 819754100241744018) (lf 1941733) (lf 3408241) (lf 819754100241744018))) (node (node (lf 43431850270727) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 15704342556)) (node (lf 12550627467) (lf 5436465169) (lf 1056889) (lf 737347)) (node (lf 102816082665643) (lf 136903762043081) (lf 3457359) (lf 102816082665643)) (node (lf 12282388647) (lf 1908841) (lf 3424633) (lf 12282388647))) (node (node (lf 1812127763) (lf 50033081294923) (lf 8121131061) (lf 1335386)) (node (lf 417827) (lf 50033618214931) (lf 3211535) (lf 14362034262)) (node (lf 4094009387) (lf 14832795852) (lf 3473755) (lf 4094009387)) (node (lf 11584834533905444192282) (lf 136905372803241) (lf 3539327) (lf 11584834533905444192282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb743a1c38b0579 0x3ec08083ca8e8b 0x1d2613b823a8e8f 0xb423a5c2d705a1) (w 0xcfa3a6c2d504e2 0x17d42cc474f847a 0x1d4e2f0851c8ea3 0xd6431e47558b3a)) (q (w 0x19023acc3e10eaf 0x1cca3adc73d06b2 0x17842ef47578eae 0x1d7e13b83628ebb) (w 0x177c3b0c5e10b11 0x12743b2c3a30ec7 0x1da61f084988ecf 0x1dae27e85f309a1))) (q (q (w 0x16123b6c5f50bb5 0x17d42f9476f8bea 0x1dce26885850ee3 0x17d429847758746) (w 0x186a3bbc5850a63 0x167a3bcc73105ce 0x1df61e7877b89ee 0x126a3b8c7710bb5)) (q (w 0x1db4292477f8bb6 0x1e060a584048edb 0xb4c3c1c2a90e91 0x1e1e2fa85bc8f0b) (w 0x5ac0d047898be6 0x1e36095818c8f17 0x1e3e38b83770cc1 0x17fa3c8c5fd09a1)))) (q (q (q (w 0xb523c9c4d109f6 0xb9c1d14795847a 0xe1c1c486fe8f2f 0x1e163c282d48f33) (w 0x18d23cdc1570321 0x1e7e1a7879d86b2 0x1e8637f82550e25 0x100a3d1c0bd01f1)) (q (w 0xb3a3d2c27507a6 0x1e9e26982e90522 0x1ea623482b108c9 0x1eae13882770689) (w 0x8ea2ccc7870b31 0x1eb6138825f05d2 0x1ebe0ce80470849 0x11923d8c1850985))) (q (q (w 0xc5c3c147b387e6 0x1ed609b83d68f07 0x1ede2f685ef0b0d 0x1ee634980710d61) (w 0x1a4c33680650029 0x1ef62c7858c8f77 0x15822afc5c30abd 0x13d429445618b1e)) (q (w 0x15e62fa85788f7f 0x13e429c47c18b0a 0x14ce2f785328f87 0x523e1c7c30b01) (w 0x15e42f5467f8cfe 0x1f1e34880148f8b 0x1532338c6710029 0x1f26289822d09e2))))) (q (q (q (q (w 0x13423e5c255059d 0x1e4c29745f98bf2 0x1a7403886ee8f27 0x19fc03386ee8f9b) (w 0x1f4627b851e8f9f 0x1c6a3e9c3870e21 0x17d429247d5870e 0x13e627c852c8faf)) (q (w 0x13061df83c10981 0x15b23ecc5e10ae1 0x1f6e2ed856d8bea 0x17ea336c66d0029) (w 0x147e268851f0b86 0x13ec29047dd8326 0x1f7e0d781dc8a43 0x17b23f0c56d0b09))) (q (q (w 0x1c40ce47e38bde 0x1c0c33d81208fcb 0x1f9e2a2822c8cf7 0x1fa61df83c10985) (w 0x1a4639686910241 0x13c608684f10a25 0x13ce27985c908e9 0x1352289c0430341)) (q (w 0xe1c33f47eb8956 0x1fbe255820e8fdb 0x1fc603380650d31 0x1fce081810703c9) (w 0x1fd606f80dd0cfd 0x3e23fbc16b0335 0x1fee06f87f980ca 0x1ff6038839701f1)))) (q (q (q (w 0xe923ffc5330a4d 0x6bc0fd48018f6e 0x20161c483a09007 0x1614403c5f50ab1) (w 0x15ea405c2c11013 0x203e2b7880d8bde 0x137c360481186d2 0x1d4e3a985289027)) (q (w 0x1c4a40ac1370341 0x5a40d0481785fa 0x206e1f083cc9033 0x134c0b48513041d) (w 0x19a633480148a27 0x523f9c7f30029 0x137c39946778cee 0x207e0b4819c903b))) (q (q (w 0x1eb4234406980d2 0x4fe081813e9043 0x119c23282790805 0x2096098819e9047) (w 0x1cf22fec58f0bf9 0x11a2413c4e109be 0x1702414c27704f6 0x8d417945c189ee)) (q (w 0x11ec24e482b8462 0x177e27a85df105b 0x176c2d6c5f50b59 0x20c612c82d2905f) (w 0x20ce08a811b03e5 0xa622e5c5e10b95 0x17d42e348358552 0x17d621484648b8f)))))) (q (q (q (q (q (w 0x11a423282b108a1 0x12da41bc119029a 0x2c070483988f6 0x1ad409587129077) (w 0x20fe2e385bc907b 0x1724420c5ef0a4d 0x21163b183a49087 0x127a3e7c3870f9d)) (q (w 0xe1c37748478bb6 0xefc22848498716 0x212e3bb83a488a3 0x1e52426c1c90419) (w 0x179c271479584fa 0x434003850d109f 0x214e0a9815910a3 0x1b2a42ac47d0939))) (q (q (w 0xd6424e4857870e 0xb1e163846890b3 0x172242dc3870e29 0x11ec39a485d8bde) (w 0x11cc42181dc90bf 0x11ec3ea4843899e 0x1394271800690c3 0x1396138826089c7)) (q (w 0x16fa431c5330b35 0x1db424f45bf8fc6 0x139627282d08edb 0x17bc28d486585aa) (w 0x21a60d781d690cf 0x21ae36b81570d51 0x7fa436c2eb0475 0x652437c4cf035e)))) (q (q (q (w 0x13ec29d48718256 0xdf410a84b689f7 0x211442c453b8996 0x4ac1e7484586b2) (w 0x4241dd83ac90e7 0x14c629885ea875b 0x14aa43ac37d0969 0x9e4176487789ee)) (q (w 0x127a43cc46508ce 0x21f61d2887b8ec6 0x21fe17381a508bd 0x1082440c3e1093d) (w 0x1e1c2ac4883887e 0x1e1e0b5819c8ab3 0x11da442c1af08ed 0x133c438483f907e))) (q (q (w 0x221e18f849290e3 0x16ca2e4c8670b91 0x14de29b88898b86 0x75443bc8770b3d) (w 0x223626783cf1117 0x55c1e7886310dd 0x16ba431c3a90256 0x2246293888f8bde)) (q (w 0x16ba449c4fb03f1 0xe1c38945af90ce 0xadc03687ce90cf 0x37442b47cf9092) (w 0x225e19184c6912b 0x21f22b1c5e70ac5 0x154a43ec2e707c2 0x11ec37e45538bce))))) (q (q (q (q (w 0x1b403886689133 0x22761ef849e9137 0x132c440489f88d2 0x228621584b89103) (w 0x228e036802501f1 0x25c0e683210141 0x22961c280f88643 0xd04453c27304bd)) (q (w 0x2c18448a9868e 0x22b6215845c9157 0xf3a2cec5e10b39 0x52409f48af8eaa) (w 0x22ce12a82d49163 0x22d60128029068d 0xd0445bc31d0475 0xb4245cc2af0f56))) (q (q (w 0xa416a48bb80e2 0x17262e48476917b 0x116a3c1c7830689 0x22fe0c683cb0812) (w 0xd1a460c04b0531 0x1d4c0c648c384ae 0xe1426a475383b6 0x15ee420857a918b)) (q (w 0x8ea420c1a903c9 0x73c24a48c78632 0xd4c24e48c9894e 0x76a466c47b1197) (w 0x23461e688cf90ee 0x234e1ef8479094d 0x16f42f5845b096a 0x167c45f48d58996)))) (q (q (q (w 0x13d427b85bd0a3a 0x1494294852b09fa 0x133c26583e103b6 0xc6418444f58256) (w 0x129c0a6840089ef 0x117c2cc83cc89fb 0x222420845258996 0x167e03882d48a53)) (q (w 0x5245fc8b103c9 0x213c2a246298c52 0xac2a2c22d000e 0x32404e8099005e) (w 0x43c00a484f818e 0x129c1e088c8821f 0x236618b830891af 0x23761a388db868a))) (q (q (w 0x1f2408648df8046 0x1c5427a87188f93 0x13d634e87130e2e 0x238637f80d50ca9) (w 0xe061c082350705 0x129a1c1c58f0b89 0x1dc424e48e3829a 0x239623d877189a2)) (q (w 0x17da473c773073d 0x13441b388e9901a 0xe1c26d837511d7 0x23be01680c891db) (w 0x6bc1b4857b03ad 0x15122bdc21b05fa 0xc92478c27f050e 0xe6a479c33d0676))))))) (q (q (q (q (q (q (w 0x23d616e82bf1012 0x11a247bc42b0819 0x1f841d148f987e6 0xbdc2a248fb8666) (w 0xf7c23442f785fe 0x16cc2e1857e85ff 0x4822d9c41306ce 0x4e4099801502c2)) (q (w 0x1194224823a91fb 0x1d9424f48ff9052 0x24061f0876586b2 0x240e1c98255068d) (w 0xe7a482c37506d5 0x1632483c3690f82 0xb9422c43838706 0x202415e42e587c6))) (q (q (w 0x13e42b9458d8746 0x1d841cf44f983ae 0xb7422c45718ae2 0x24261ac839e8ec3) (w 0x17f626885fd0ae5 0x192a485c5f709a1 0xdd4473490d86ee 0x17b42f785f6921f)) (q (w 0x17de25a85ed89a2 0xb522a6c54d0459 0x1184253491180ce 0x245605688fa9227) (w 0x17ce2f9876f0735 0x166622c85990791 0x17fa2b9c58f0ae5 0x13440ff876f89f6)))) (q (q (q (w 0x7ec29884b8922f 0x150c2974531842a 0x13440eb85ff0a5f 0xcfc01383409233) (w 0x247610a81fa9237 0x247e22c83830735 0x248648d825f067d 0xda4491c7c10741)) (q (w 0x1e263c484d0924b 0xcc2493c3e10791 0xf5a494c5890fb2 0x12d2495c3fb0292) (w 0x9722dfc4590b7e 0x24b61ea83d70052 0xf7212cc25907b9 0x129a3c0c3d50f02))) (q (q (w 0x1f841cd492f87e6 0x152c11649318666 0xf3c0a283f08a97 0x17cc26849338792) (w 0xafc40483a08be7 0x202e40583a2926b 0x13422c0c58f0b01 0x86c34a476f8ede)) (q (w 0x107c0268294926f 0x1dbc0fd49398842 0x244614989108edf 0x23a626888e906d1) (w 0xcfa49dc2430579 0xfcc231493d84aa 0x250611e82c0927f 0x4f20e0c1070381))))) (q (q (q (q (w 0xf04249413d8206 0x12561e084948927 0x6fa1d7c109075d 0x4140b841bf820e) (w 0x5ce082817282e3 0x5d20bbc10502ed 0x40c0a04175820a 0x1e961de87a48283)) (q (w 0x6f2248c3c10921 0x4140bc41bd820e 0x113e1df844e82f3 0x1012200c3bd0801) (w 0xefc2254405877a 0x11361df844c8897 0x22ea201c3bd0805 0xe4c3e548bb872e))) (q (q (w 0x226e033889a8f97 0x167a443c3c1110d 0x13743b4459f872e 0x93e111824e8ed3) (w 0xfba146c2250519 0xed41f843ef876a 0x122e1dc848a87e3 0x10f20d9c0ff0365)) (q (w 0xedc21d443d876e 0xc0e11383028877 0x4ba0aec0fd02b9 0x88c126412f81f6) (w 0x92e111824a849b 0x230a1d5c1010755 0xe5c45148c38726 0x216626f88589147)))) (q (q (q (w 0x1e5a482c3871209 0xe5407c479789c2 0x23d627088f49287 0x211247ec10511f9) (w 0x3f4429484589be 0x23ee1c488fa90a7 0x1632478c22511e1 0xe1c487458d8716)) (q (w 0xbde11382f6921f 0x247a498c3891261 0xe1c483491f89c2 0x240626f8900920f) (w 0x21f248ac3511229 0x13b4003487d89c2 0x13be277800689db 0x1a273c4e7000d))) (q (q (w 0x13ac00344e989d2 0x13ae286810c800f 0x432286c50f0219 0x14fc110410d8a22) (w 0x88629e82208a1f 0x8b2288c5470459 0x155c153422d8a92 0xa9e2aa82a68a7b)) (q (w 0xc5229fc5690629 0x17fc26843158ad6 0x13462fd84d08a8f 0x14fa153c5ef054d) (w 0x178418a453f8bde 0x14062e18500862b 0x141229ec5c30a79 0x150c28145058b1e)))))) (q (q (q (q (q (w 0x141e2a185068a07 0x164a285c5430a15 0x179c2a745438bce 0x145e2f385168a93) (w 0x139a110c5e70441 0x17a428644e78bd2 0x14462f485108a1b 0x1a274c5d909d1)) (q (w 0x16ec11640078b76 0x153e2c18566845b 0x152a276c58309d9 0x1504277454b8b06) (w 0x40e081801489df 0x52089c1130029 0x41400a41098212 0x41e0838014820b))) (q (q (w 0x52088c1110029 0x1a0400a45418ce6 0x155e34180148aab 0x522b3c68b0029) (w 0x1a3c00a45698c92 0x160e34380148ad7 0x48200ac6070029 0x44090400d801a)) (q (w 0x4e00981208023 0x4861d982290755 0x1e921d5c3bb075d 0xe2c47a43af8296) (w 0x164e26d890e8b1f 0xb3a2bdc38d0af5 0xa1449d45bb847a 0x1766406855a8b87)))) (q (q (q (w 0x178610d81eb0d25 0x41a2f3c0d51239 0x119a2f4c011001a 0x1240ba45ef8566) (w 0x2c04788be8bf7 0x181e049820c8bff 0xcc2324c4ed0a45 0xa62339c49d0fb6)) (q (w 0x11e16982cf008e 0x23dc340c88909a1 0x165a341c6a50d4e 0x1140ba468789de) (w 0x4c00686688d17 0x91c160468f8022 0xc0447847a580be 0x23d62ec83668fb7))) (q (q (w 0xda2487c23d0579 0x2b433947c58f8a 0x82c06e81be8ce7 0x7c4347491d841e) (w 0x12da49dc6a103de 0x1f1610a80d50f8a 0xda22f0c5e10d29 0x251625b85e708de)) (q (w 0x242c2f58533101a 0x251e06a82150ed6 0xcc24a4c46f096d 0x84081494b815a) (w 0x253e23c8470929b 0x16e22d4c54b0b51 0x10ee21d85b98a96 0x1a1c09041838306))))) (q (q (q (q (w 0x1f161bc87c48d0f 0x1f224a8c47b0d55 0x11624a9c437086a 0xfcc49647898f12) (w 0x255e17a834092ab 0x25124acc44108c9 0x17fa4a2c37901aa 0x172c2be45ff812a)) (q (w 0x23ae14288ea8afb 0xe6a347c6a10d1d 0x1ef419783670572 0x242c3c887d9101a) (w 0x6412742b98bf2 0xb7415f8745049f 0x25761ca84d492b7 0xae22f9c2dd0be5))) (q (q (w 0x13bc2a842b985fa 0x256c18080330032 0xd9c1b58745057e 0xe9c23b455185ba) (w 0x257e21584b492b7 0x258611e82f5067d 0xd1419f808f0611 0x1aa41ac862a92c7)) (q (w 0x12b426a496591ce 0x25a6486896492cf 0x1192129c25307a9 0xaf24b5c46704f2) (w 0x13ba127c2bf049e 0xb0415e8037002e 0xde1568296802f 0x11cc23880870605)))) (q (q (q (w 0xa5e4b4869c810f 0xa7e152829f0819 0xe7a152c4f10b55 0x25b625b89698f6e) (w 0xf5a4afc47b12bd 0xe7a4b7c3dd04ea 0x8f41ea49299252 0x25ce121832e92e3)) (q (w 0x83a303c0950c0d 0x9c44b1497582ce 0x2ec1a249778462 0x25ee3b983a092f3) (w 0x12e24bec5a907dd 0x8541d087b78f6e 0xa409e497f86fa 0x7024c0c3d707aa))) (q (q (w 0x4ec4c1c1e50392 0x15c4a049858172 0x118a4a0c0f9068a 0xd7411d498785da) (w 0xfe4129498986be 0xf54139892c84a7 0xc74157874887f3 0x8c41fe88c88e93)) (q (w 0x25f60a3897c9317 0x263611882791191 0x145e275851702b9 0x263e2fc85cb08e1) (w 0x1a9c4c8c2dd0741 0xcfc11e87449327 0x7921b2c2f506ca 0x5c19a49958376)))))))) (q (q (q (q (q (q (q (w 0x23c4353824505ba 0x11dc23c8083125e 0x199c1e1812108e2 0x152c2ca854d05fa) (w 0x5e34b869f04fe 0x6c25383df0799 0x1fc25a88f108f2 0x90c20f83350852)) (q (w 0xda400b86a3075a 0x16042ce85cb04fa 0x23b42f585610ae6 0xd2c3b587910bf2) (w 0x1a7c17e82b9069a 0xdd420382970cce 0x1162041c69d0d56 0x162c2e084b511a6))) (q (q (w 0x1a6a469c5870fc6 0x20e26a8083072a 0x192a4cbc92b0d1d 0x1aac1ba8947928e) (w 0x20c25686950d3a 0xd341a580168107 0x243415c836906ce 0x15842b985810b96)) (q (w 0xa5c17e87910bf2 0x135200bc4070d3a 0xe5404182b98952 0x119200bc0170d36) (w 0x1a724ccc43f07fe 0xaa4233499b921a 0x12a421f841f1272 0x1dac2c2899b1326)))) (q (q (q (w 0xadc0418017075a 0x20e02b80f8802f 0x264e20081170929 0x267631580ad0d25) (w 0xb74215846d0b7d 0x23ac14286a70d06 0x16fe352869d06ea 0x90401c842f0a89)) (q (w 0xf24209840d048e 0x16fc1f986a30752 0x16042ce888f120a 0x17e448582f90602) (w 0x1a5c34f88eb0f22 0x1a9414282970cce 0xe61ef869d06ea 0x10a421589870d4d))) (q (q (w 0x8c411a8479096a 0x1dac2f588c9094e 0x1a9414b82b70d42 0x1aac01c869d06ea) (w 0x99c2a84039802e 0x243447585f305fa 0xf0c1f986a70e8a 0xa1414b86670d2e)) (q (w 0x1a943c885810ac2 0xcfa123c69d002e 0x243447582f5072a 0xf2411e82430d36) (w 0x167412386a30752 0x1a7400b86a50bf2 0xe541b2424787be 0x265a1b2c36b06ce))))) (q (q (q (q (w 0x9a44be4551888e 0xb743a2845d08b2 0x1a7c21485510d4e 0x15461e184970d2e) (w 0x118c1ea82d7121d 0xa6c2a883650d4e 0xbe434d82530476 0x16f42b0858105fa)) (q (w 0x1a843b5879111d6 0x5c35282850756 0x123c246899b0d3a 0xe414b8247094e) (w 0x1a54255821084a7 0x11e423981a903ee 0x104c066814f094e 0x16042e5888f06d6))) (q (q (w 0xea43c885f91216 0x91c4cd82530d46 0x1a9414282970072 0x12d200bc69d002e) (w 0xbe43ed403988da 0x91e1a4859283ef 0x94e1cf87c106d5 0x25ca14bc2d708d1)) (q (w 0x24341cf436585fa 0x1a741a4876b0b0a 0xd244734017802e 0x15462fe836488db) (w 0x247a2dfc2d708cd 0x130a2fec2dd0856 0x9f42dd4683888e 0x1f6e10a89448b77)))) (q (q (q (w 0x15e419785bb06cd 0x9541ea45bb8ada 0x24161d483c891d7 0x1f2c486c23d0d46) (w 0x8f448247cb859e 0x24f4486833e920b 0x9f4476890d85ea 0x251c34a490f8f96)) (q (w 0x1a9426a891f895a 0xf7c00b8699121e 0x243e35585f90b3a 0x1354215891f0d49) (w 0x12d421484630d4e 0x129c23c876b0bd6 0x13f2487c6ab121e 0x24341b3491f891a))) (q (q (w 0x13c23e5c7cb04fa 0x7b42a6868f02f6 0x6bc353869307c6 0x12ec34a8463035a) (w 0x199c34b869f0956 0xa6c26a848f07be 0x11cc11d814505f2 0x8f412883cf08e2)) (q (w 0x123435189630752 0xf7c25388eb08f2 0xae435283ab0f96 0x243c00b86990d42) (w 0x172c2ce87910b02 0x8c448f41458bf2 0x51416b897a835b 0x154c146414588da)))))) (q (q (q (q (q (w 0x714245428d8fce 0x8ea236c47108ee 0xd4431544bb891a 0x110c261455391ce) (w 0x5142a9869a8f97 0x154e1a8894a828b 0x1a72486c2e70741 0x2341064145828a)) (q (w 0x247e1c1845c921f 0x251624181ab08e5 0xcc4197801d0499 0x8c41288962849b) (w 0x252e02282d0928f 0x25923b1c763073d 0x8c41bf4145828a 0xf9c09383ca92cb))) (q (q (w 0xf9e23781d6824f 0xf222ddc2fd0b75 0x8409e4973847a 0x22de15588b692fb) (w 0xb3a4c3c29305a1 0xba4436428f851e 0x267e1288046932f 0x5c34c83970289)) (q (w 0x11641c183a2802f 0x26861a783a2828b 0x24f24d1c3750d39 0x9541c98345011e) (w 0x24c0458902934b 0x5e4cd8016934f 0x1e061ea827b0f01 0x3124cdc39705a5)))) (q (q (q (w 0xab416749a98056 0x26b611a844e9357 0x1e5c4d7c38308bd 0xbf419849b185ce) (w 0x26d617e832e9367 0x26de23d82fd0ce5 0xbf41b3880f0669 0x26e6223893a901f)) (q (w 0x137c35489bb88ce 0x136c35584e10d4e 0x131422284ba937b 0xff635083fd098e) (w 0x26e425dc4a508c9 0x132415782ec937f 0x11944dc82790942 0xc8c11d49c19372))) (q (q (w 0x11841fe82af0986 0x119213cc6a104f2 0x26f213cc2791372 0x1a9c26f86a91382) (w 0xff626d86ab09c2 0x16d24dec7c10739 0xff400b49c18ac2 0x7f627d81fc87fb)) (q (w 0x1aac26f89bf0d51 0x26fe27086a709b6 0xf224dcc9b90991 0x28c11e81d710ee) (w 0x15ea45cc8b9067e 0x22e434d857b815a 0x354349862b035e 0x1a541ef81eb0752))))) (q (q (q (q (w 0x12a425584a70d4a 0x192c13c836f0d42 0x24bc35189b90632 0xba4175823b091a) (w 0x1a9c35589bf1376 0x137c27084db0d52 0xff434e80170d42 0x22e61f983d487fb)) (q (w 0x5a2eac4ed0ba9 0x136c00b49b989c2 0x9e44dd49bf8d56 0x134c4dc86a7137e) (w 0x137c354427987fa 0xe7a00bc01704f2 0x101213cc37d0f6e 0xff6252827b029a))) (q (q (w 0x1ede173891f0f2d 0x247248fc37d12d9 0x7bc4b6c4ad02ce 0x26e60f585e11276) (w 0x264054828909d9 0x9a406580c90b1a 0xa9a144c4cd04de 0xa242a6828100a6)) (q (w 0x1a8c172854c8513 0x1a844c488eb0536 0xa9e26686970d3e 0x9ac0ec83c707dd) (w 0x154c06488fb08de 0x1a64153869b015a 0x1a7c1d584810512 0x141c24b86670d2e)))) (q (q (q (w 0x16142b685910a5e 0x161c3f184b508b2 0x10ac22e81a706fa 0x162c2e084cd0d4a) (w 0x5c17383490f2e 0x85c278810d0b56 0x10ac22e84b9034e 0x17043f189b90d4a)) (q (w 0x1e5c1be858b0b0e 0x1a7c304864b05ce 0x5ec1a484cd0cce 0x7ac349862b1276) (w 0xff435586a7002e 0xe7c2ef858884d7 0x1334325837d0513 0x9ac3548349002e))) (q (q (w 0x12144a9426b8d56 0x133441642a7890e 0x127a172c5890eba 0x5a1e3c4cd07d6) (w 0x3541b443fd85ca 0x10ac4b686a4890b 0x7ac0f7893b0bc2 0x182417383a111a6)) (q (w 0xe7a2d5c017099a 0x1aac00b84cd07fa 0x9ac35385ab0d52 0xff635589a30d56) (w 0xd6435489a30b55 0x1aac353862b07fa 0x23c081426b84d6 0xbf448343fd804a))))))) (q (q (q (q (q (q (w 0x1b041ac862c8b57 0x8460b582108bbf 0x1e12416c2150971 0x230c12b8345062e) (w 0xfa41f5895291a7 0x268e1ac88e692db 0x1ae400980110cd9 0x26ee23d84709373)) (q (w 0x241a4dfc2df0c15 0x344dc49c386ee 0x27161d383d49373 0x12b44e3c16b041d) (w 0xf461e8819e9393 0x20464da82fd1021 0x13524e5c1770335 0x16fa4e6c467082e))) (q (q (w 0x1ef425a83a50852 0x16fe2ee85e50fc6 0x1afa2eec07105a5 0x1f041b349cf88ca) (w 0x37433649d1873e 0xab414a49d381be 0xafa14ac4270842 0x1ae44dc49d59012)) (q (w 0x275e0a581409373 0x82a4ecc1330335 0x1ee24edc20f0122 0x15b44d949bf937e) (w 0x22824eec39d0b0a 0x13f2400c2e71002 0x103a464c8c91326 0xff41a249938852)))) (q (q (q (w 0x21dc1e743fd867e 0x277e08a882290ef 0x11a44f0c7a905d9 0x95c46d88c293c7) (w 0x279e046810693cb 0x6740a0811502ed 0x67402489e9833e 0x167c41a82d293d7)) (q (w 0x8d40f58362906b 0x11940c2801293db 0x27c63c182d293df 0x27ce12b88c30b3e) (w 0x6824fac35910f9 0x27ca4fbc1050206 0xa624f9c0710176 0x94420e89e913da))) (q (q (w 0xd04462819d13d3 0x19fc4d38093068e 0x1c407c87f50096 0x1c441c486ff13e6) (w 0x27e61c28849070e 0x100c0f389ef05e5 0x79409889ed1312 0x24c1a0819d04a2)) (q (w 0x95433f80f90122 0x27cc4fc88bb0b3e 0x1c441c486ff070a 0xbce4248071070e) (w 0x1f54437837d1095 0xbcc35a89eb0952 0x334265819d029e 0x167c12a87f50d96))))) (q (q (q (q (w 0x195c4fc88bb05ae 0x19fc04983410692 0x1c407c871113e6 0xe241c386ff1092) (w 0xbce1c284d5070a 0x3e417980490339 0xbce1c2884900e2 0x1340a082550b3d)) (q (w 0x1c40cf819d0292 0x21be026819c9097 0x6bc1d4887703b9 0x1c542cf823d0f42) (w 0x1b2c091816d009a 0x133c034819f033a 0x2f435a80a300e2 0x27cc17980b50cfe))) (q (q (w 0xe1c38883890dfe 0x19fa0eec3851092 0x4f2179c0bb016a 0x21de1ea83dd0296) (w 0x1c624f5c1af03a9 0xc5c1a249ed87c2 0x1d4a4f7c2571186 0x9541ee4753899e)) (q (w 0x27ee12a887693f3 0x10a43ea837d0a61 0x1c5421384230952 0x133c26581af10c6) (w 0x14c60ee83870d3a 0x1ad44fec8b11305 0x1e8412a83ad0a62 0xc9c1c282d5047a)))) (q (q (q (w 0x195c0258049019a 0x1fb406f83870d96 0x1852298c1dd01da 0xe1415c49ff834a) (w 0x1efc0ea4a018e2a 0x6bc0fd85351407 0x133c50087d5042a 0xe1c34e812b019a)) (q (w 0x195c35a886303ba 0xd1c11e83870d3a 0x2440498867117e 0x77429889a7112a) (w 0x7ee1c280ed019a 0xe9645683830749 0x131426182b306fd 0x230c4f788aa8a63))) (q (q (w 0x7ee1c280ed03f6 0x214a431c1af08e9 0x133c0c6819300ba 0x22960fd88a4912b) (w 0x22ae19d835d0f09 0x1c5414983ad0845 0x170446a88ad0852 0x22ac0a7852b0fae)) (q (w 0xbcc1c2875303b6 0x1854173865706fa 0x132c26780a313fe 0xdf44fa8719070e) (w 0x18dc09586570c2a 0x7743e9869d0e36 0xe1407c83870786 0xe1c35a475383f6)))))) (q (q (q (q (q (w 0x7ec3d1875311ab 0x1e8c46a4753870a 0x13d24fac38503f6 0x114c0ee838713fe) (w 0xc2227ac4070786 0x2252500c339035a 0x168c0d581b10a42 0x14941e7884307ca)) (q (w 0xcfc27e823d08f2 0xf0c2298385128e 0x114c50083a90256 0x1b7c38780a30786) (w 0x1d2c3e980b5070e 0x14961c2875313ea 0x14923a5c3870c29 0x6b44a3823b0522))) (q (q (w 0x114c1c284f51156 0x6943a987d30786 0x13d64fa80a30e96 0xe1427a82b910b5) (w 0xe1c31b44f58ea6 0x1d4e1c3869c8a4b 0x2ec3f681dd09ea 0x7ec1c280f9016a)) (q (w 0xef4475871c89eb 0xa4c1d548438776 0x2ec43b80b50fda 0x77412a81fb0f46) (w 0xe1427a88671166 0x1d4e0ee8752912b 0xb4c44a87831205 0x210c43382551166)))) (q (q (q (w 0x240a27ac38509ea 0x1e0e12a88b313e2 0x1c6244ac3870e2d 0x1e9c43648ab870e) (w 0xa4416847a785a6 0x95412887ad0476 0xecc42842918f4e 0x14bc3ef47a78452)) (q (w 0x219c09583cd0b46 0x2354267823d04aa 0x1d4c1c281fb0f46 0x1eb61ef88a50146) (w 0xc643efc4c9095d 0xcfc14984610636 0x7d43d682d505a6 0x2d43f684d50522))) (q (q (w 0x13d444a88a50176 0xf2a3d6c3850fa6 0x219c09583a9119e 0x12b442d83ab13f6) (w 0x133c1ef87ad10ae 0x7ec3d188d503ba 0x2ec26a80a30ea6 0x195a3d6c385114a)) (q (w 0x216c4b388570a76 0x1c6424687d50752 0x176c1e7838710b2 0x149c3eb877b0fc6) (w 0x8f409581db0a56 0xc6c49e833f10ce 0x28c3a984cf08f2 0x2d43f684d50522))))) (q (q (q (q (w 0x14943e984f5112a 0x1e8c46a88a50176 0x218229dc1fb070a 0x9f420948618952) (w 0x215c11e815705aa 0x1f541d484ab079e 0xeac475847b10ce 0x21b642d8753070a)) (q (w 0x22242ed885910c2 0x76c29587d70ef6 0x235426a80a3099e 0x22ac0fd83850f46) (w 0x14943d6853b094e 0x1e841ed453b914a 0x14ec091812b10ce 0x7ec3d188d5064e))) (q (q (w 0xe1c3d68753070a 0x127c1ef886c8a77 0x1dec44485db093a 0x4ac0ed852b0fae) (w 0x28c3a984cf0996 0xa441ae88ab0692 0x1e8c46a87d309aa 0x1fb416a829303f6)) (q (w 0x14ec19d80bb016a 0x13d444a8385114a 0x219c1d589fa8523 0xcec16a82930522) (w 0x7ec3d181dd0a76 0x2ec05a87ed070a 0x9d41a241fb914a 0x7ec424427b84f6)))) (q (q (q (w 0xd0401188a683f7 0x844c14291868e 0x11fc3e4433b93fa 0xf7229dc47d09eb) (w 0x7ea3d0c0210046 0xd8c1a047ad8f9e 0x22fc04a81eb0f9f 0x1b407981dd070a)) (q (w 0x1fb63d681fb1092 0x21b609588af10e1 0x8f443687ed11a9 0x8ec15582af059e) (w 0x7ec424838500ae 0x229643387530fa6 0x2294182831d0681 0xe140fd80f30f5a))) (q (q (w 0x8bc3d5899e914b 0x3cc42488a5114f 0x1d4c0ab838503f6 0x20bc44048a590b6) (w 0x11a42148895081e 0x219c0f484030992 0x262444388ab0692 0xb24453885b0fa6)) (q (w 0x22fc04a8341036e 0x1eb40ee884900da 0x8f443688d5070a 0x3cc02b875310ce) (w 0x8d43f6482f83f6 0x8f443688d5105e 0x229c433875300ae 0xe140fd80f31092))))))))) (q (q (q (q (q (q (q (q (w 0x21c40d785c8905f 0xbd404a88bf11aa 0x2294257882f068e 0x3cc02b81dd070a) (w 0x1eb40fd884900da 0x55c0fa8867118a 0x219c1d4885b0ea6 0x8f444645c990b6)) (q (w 0x25446a83470256 0x3cc1c281a90376 0x822417c1fb0ea6 0x15c11e886d029e) (w 0x1d4c41781fb01de 0x21c64d5846690db 0xe140d2889505d2 0x2a40ed48818ea6))) (q (q (w 0x1f9c2a485250496 0xee4240822304d2 0x167423883cf0796 0x146c28e885d0f7e) (w 0x8ec14d88810326 0xd1c1a282f5062e 0x22fc46a812b10da 0x12ac3ea83a9105e)) (q (w 0x216c45385c910ae 0x1f4c3a9874b10ce 0x15c19381dd099e 0x1b415b838501e6) (w 0x23143d681fb1092 0x2254414823a8497 0x1d4c3e981a51102 0xd1c18b88490e96)))) (q (q (q (w 0xe140fd80f3068a 0x64c501851c8a4b 0x235409581af0a4a 0x133c1a38095117e) (w 0xe14079805703ba 0x21243a987ad00da 0x12b442b886703f6 0x1fb44f588d48b93)) (q (w 0x12b442b84cf0fa7 0x92c2e4884904a2 0x218424e47d5918a 0xd243ea835d1156) (w 0x92c3df875d0996 0xc143e947d5918a 0x133c1c287d50682 0x215c3d681fb01e6))) (q (q (w 0x1efc4248251095a 0x1f4e462824b0b92 0xd2424f83e11129 0xc94455840308d2) (w 0x2540f581e90922 0x22fc0db87ed0112 0xe0409588d50113 0x132c28e875d0fa6)) (q (w 0x1eb403680f303ba 0x94425488670ea6 0x231412585c90592 0x2220dbc84903f6) (w 0x1b407981dd0996 0xb2412888670f5a 0xe0442481fb0b92 0x226462824b0952))))) (q (q (q (q (w 0xf32192c52f03a9 0x225423483df1116 0x4ac0d78193034a 0x1d2c3a98057099e) (w 0x53c21147ad83f6 0xf8422d81910852 0x17042348895034a 0x7a42f188ab0806)) (q (w 0x1eb446a808903d6 0x1d4c02b84cf0996 0x215c1d688670e96 0xb24128823d095a) (w 0x231412585c9059a 0x2260db81fb1092 0x22540d7883f08bd 0xb5c174885711aa))) (q (q (w 0xa3c25681e50a4a 0x9ec11d83ab012a 0xc5c1d3810907be 0xf6c421834505ea) (w 0xf0c12a890307ba 0x3cc26588c50112 0x21240368067070a 0x954292408983f6)) (q (w 0x259c42b41919092 0xe9c1d58477035e 0x9540ee81d110ee 0x2124036890305ea) (w 0x146c42e838501e6 0x22409181910326 0x7ec02b84cf0ea6 0x127443088a6836f)))) (q (q (q (w 0x7ac26a88ab06c6 0x14743ae81b711aa 0xc5c1a481910326 0x133c2658903134a) (w 0x224081812300ae 0xe14079806d00ce 0x22c40fd88490ea6 0x2124036808903ba)) (q (w 0x3c060408983f6 0x9d416941918012 0xf5a0dbc2eb08d2 0x16fc24e41dd87e6) (w 0xbfa0fdc47b06b2 0x2243cc424b85ae 0x94603688308113 0x6ca147c1bf0415))) (q (q (w 0xea423b8471038a 0xbae0c38010859b 0xe160d0820103c9 0x13e027805110a1) (w 0x146068809901d1 0xb02074c3a908e5 0xb7430843db8486 0x132e170845e8847)) (q (w 0x51627082dd0289 0x108228dc37d073d 0x136422c451d8882 0x172627087608a4b) (w 0xdaa2f1c8930a8d 0x133c26683771246 0x57427685188e97 0x146625584c682bb)))))) (q (q (q (q (q (w 0x1b3c008800d0ce1 0x44006867e8ea7 0x19b410d86708ec3 0x1b2c10d86b48f33) (w 0x1f4e10f89368f5b 0x3408281030335 0x1ef42e747d58022 0x66c021894c8fdb)) (q (w 0x4c3a9482f833a 0x20fe0df820c9063 0x20ba424c1bf0411 0x4c3ea485793b6) (w 0x215e42b820e8fab 0x131c26183230925 0x11a4158845090b7 0xb7c3a5486188ca))) (q (q (w 0x11ec3e24867850a 0x58403581048f8b 0x219a436c19b033e 0x1d8c24e488181aa) (w 0xb7c14289349117 0x972446c4cf099a 0x5240cd489392de 0x152c0d3810c912b)) (q (w 0x225e44b84928a97 0x1cec452c3771119 0x22ae38d86650dfa 0x202a457c44713bd) (w 0x57c107480b85be 0x97c11883089163 0x182a467c345118b 0x72410548d5911a)))) (q (q (q (w 0x24d610384d49247 0x1be244bc8970921 0x199249bc2df05ce 0x1b2a4a6c37506ee) (w 0x1b1c306864f10ce 0x33406f899f8da6 0x33406e899e9357 0x19c443387f4933f)) (q (w 0x542c186770ad2 0x267e06689ab133e 0x1b5430682e50f2d 0x9ac10e86d70db2) (w 0x7ac23284d50952 0x5e445f818507a6 0xd241a384cf02e2 0x2440f280930682))) (q (q (w 0x26ae1ca80bd0fe6 0xd8c4f4882b1175 0x97c0a481eb1046 0x9cc05e81e5026e) (w 0xe5426a8185023a 0x1f5411c836293d3 0x26ac4f481eb03ce 0x24c1a3834104e6)) (q (w 0x2440f2814901de 0x26ae1ca80bd0fe6 0x108c1d149e9833a 0x108e26784cd0f2e) (w 0x9ac43384a90d49 0x1a7432586990c12 0x6943db49f1899e 0x1b544fac4cf099a))))) (q (q (q (q (w 0x28064f8821d0c1a 0x1540c384690852 0x8e411a801305da 0x7ac0f384d506c6) (w 0x27a445f89a707a6 0x2440f28149019a 0xd1c1a082730692 0x2f41ca87f30126)) (q (w 0x4dc03949a79356 0x3bc4d349ab8522 0x270e26689c2934f 0x22fa467c8d9119d) (w 0x8d4176882f04aa 0xbc24f4c049001e 0x4fa4f0c8b313c2 0xd141d789e1033a))) (q (q (w 0xc5c1b1413f8f56 0x4fe3d5813f13c3 0x194c501c3e10289 0x2816331865d0cc2) (w 0x1bbc38b8a030e25 0x133c50289c30e32 0x236600788d89407 0x1b2c36b83591385)) (q (w 0x27c410e862f0c9e 0x22fc45984d508d2 0x2f41a283af019a 0xb7437d49f1872a) (w 0x16141e683a107c2 0xda42bf85790ef6 0x1892503c4cf099a 0x281a504c66306b2)))) (q (q (q (w 0xd6431b4a0786ee 0x22ec4624a0b8e32 0x23641a289f1026e 0x12400782f5027e) (w 0x7ac0ef81490096 0xe5405e89a70086 0x4dc45d88a8827f 0x1352462c0bd072a)) (q (w 0x22fc45984691402 0x440c38429118a 0xebc1b1823913d2 0xd041a3834904e6) (w 0x77c0f581e7027e 0x12c02480cd0292 0x2f44d38043007e 0x219c352403f872a))) (q (q (w 0x3c01f89828087 0x240201fc0bd134e 0x1104369413f85c2 0xddc36a888d1046) (w 0x4c0f586d7027e 0x18bc3678057099e 0x1b44327860d0d8e 0x2540f281490d96)) (q (w 0x1943f980710522 0xe5401f87a3017a 0x269e13d840291b3 0x202a46cc1e711b1) (w 0x8f4405c4cf099a 0x27a61a083470692 0x15c09b81e5012a 0x183403886c7017a))))))) (q (q (q (q (q (q (w 0x1fcc46c83950f46 0x2f401f87a300ca 0x27b41e648d9872a 0x28243ab875b06ee) (w 0x16141d081eb08d2 0x25042ae88070b3a 0x133c26682df1016 0xd1411e87a300ae)) (q (w 0xd0404a81e50246 0x1be22aec0bd072a 0x11a449b86fb1202 0x157431986f503d6) (w 0x354503455d899e 0x7ac23486030c3e 0x9ec2ae86150c36 0x48c09b825f12ee))) (q (q (w 0xbd404a823d03ca 0x1fcc0388341068a 0xe5405e87a300ca 0x25de06a89c28abb) (w 0x1f7a4f6c2f50c2a 0x6140b1831f063a 0x9cc0cd836309aa 0x4c4f683471356)) (q (w 0x7ac0f381e90c06 0x1943f980710c32 0xd241ca80bd0f46 0xc7e01f88d90aba) (w 0xc740c281630fbd 0xd8c009819b09aa 0x1bcc0f581e9110e 0xd1c11e82731016)))) (q (q (q (w 0x4dc0f281c9012a 0x4fc31b431d8692 0x1c643e687170e26 0x10a45018a0501aa) (w 0x11a402a8013030e 0x8bc11984cf03ce 0xd241b189a70ebe 0x7940a4830505ea)) (q (w 0xe543d18291012a 0x7940cb81eb017a 0x15c18e8291012a 0x1940388189017a) (w 0x157418f83950f46 0xfc3d180650fe6 0x4fe46c8395017a 0x192c315835912ed))) (q (q (w 0xc7610e86a90d3a 0x1b5c18fc3591015 0x157631786c70c1a 0x1fc23afc0950381) (w 0x1aa43158609063e 0x954039855d043a 0xd1411e875f117e 0x15c05e83950682)) (q (w 0x240c17a831c8ebf 0xa0442a84f48fbf 0x9a435386a5078e 0x127c24e84470886) (w 0x201c3ae86ab057e 0x10a42c2858912fe 0xb7c40581870746 0x1cc34c803d008a))))) (q (q (q (q (w 0x1a7c02b84cf099a 0x192c35486670d2e 0x13d60bd821d0c12 0x1a9c46cc2e71201) (w 0xd1c16484690d4f 0x22fc4d386a3012a 0x182427a889b0fbe 0x87434786a90c56)) (q (w 0x7ac05e8395099e 0xd1a27ac1e903ce 0x1fcc23480950592 0x1f7e05e839500ce) (w 0x1f7c039800f0675 0x269c36888d90daa 0x2f41ca84cf117e 0x157219dc6d70c1a))) (q (q (w 0x1f7e1a38903047a 0xa9c36c837f0991 0x1d7424e83c708f2 0x1e5c4fa85890852) (w 0x8bc13188290daa 0xcec3ef831706c6 0x18bc34a860d0dae 0x13d436286cd0cde)) (q (w 0x79c0f4875f0692 0x1e8c02b813f03d6 0xe5426784cd007e 0x2c4c2403f817a) (w 0xff418b88fe827f 0x241ca8029116a 0x236436a89830d9e 0x269c0f387530c1a)))) (q (q (q (w 0x2c05e8395099e 0x4fc36886d70c5e 0x1a9c35142a7807e 0xcee354862b0c12) (w 0x2f401f800b1305 0xbd418e82a6878f 0xe541e38135116a 0xfe0f5803f03d2)) (q (w 0xa9e03580650f31 0x3e40cc804901c1 0xc7601f82a7072a 0xf1e3a9821b1371) (w 0x5843cc80bb0639 0x7c415383c70332 0x1ac218ec03f03de 0x183227ac6bd11aa))) (q (q (w 0x86c36386d3111a 0xddc32746a789ea 0x86c1bb864c8ea7 0x1c43d686a70ea6) (w 0xfc0b1819f00ae 0x26e410d86ce8ebf 0x1d7c0cd47998026 0x7bc0f8831d0f32)) (q (w 0xddc492431d807e 0x27a417a87ad01aa 0x133c266864d137e 0x1ee402b80b5072a) (w 0x674305875f8436 0x6723efc21b0312 0x1f7e01f87df054e 0x41401280e101f1)))))) (q (q (q (q (q (w 0x220435840e1872a 0x5043d687831137 0x182c070800b016a 0x65c0b186bd0c9a) (w 0x1ae44dc87df02c2 0x7bc0f883950436 0x267a3efc31d007e 0x67407c878302c6)) (q (w 0x2c05a87990282 0x38246ac6cf072a 0x23541e3819d02c2 0xfc18e81f103de) (w 0x74c23b40e18fbe 0x9fc1ea884f074e 0xd242528337050e 0x201c2e38941057e))) (q (q (w 0xe842c885850a0e 0x27a417a87ad06ee 0x3bc0a086c705be 0x15c035807101e6) (w 0x1334327860d01c2 0xc740f88395099e 0x18bc33786cd0d8a 0x38601f87df0d5a)) (q (w 0x1f4c2f0821d0d59 0xafa070c03f01c2 0x10fc2324161900e 0x67402b89e883a7) (w 0x1f7e035819c863b 0x1afa18ec3950639 0x1eea46ac6bb11b2 0x182c3ef819d0ebe)))) (q (q (q (w 0xfc10d821d0d26 0x10a44b689ce8ebf 0x133410a84870972 0x86c33586b70d5e) (w 0x212c44d47bb87be 0x12a40bb86bd0012 0x127418787bb0d86 0x16243f1875d093e)) (q (w 0xddc4e1839f0b0e 0x133426a87ad01aa 0xd643268833072a 0x1b0410e86930c16) (w 0xfc10d862d01c2 0x5023afc75f099e 0x6740cd806b0292 0xf7c0e986d88f77))) (q (q (w 0x1d7442c849f08f6 0x5dc16f83a30b12 0x133403880650d8e 0x1f7e1ac87d3099e) (w 0x208c004841702ed 0x67a44dc1490282 0x236436a889b0fbe 0x1b3c41984cf0da2)) (q (w 0x1ab43e986d70c5e 0x8f420d83dc8fbf 0x1940cb855d02ee 0x211244dc05700e2) (w 0xddc23d86c705be 0x10743d686d91166 0x10cc3d349258952 0x26401584130822))))) (q (q (q (q (w 0x31c47780c90502 0x161428385ad109e 0x28c16f83a30b22 0x12442580f90d8e) (w 0x249436981770062 0x4e40f981c30c9e 0x1f7c44d819f0292 0x20cc26784cd029e)) (q (w 0x1f4c33786cd0d8a 0x1b5c1ac803f0d5a 0x13543af862f01c2 0x2a44274031872a) (w 0xa1c13f88f10503 0x21543a983670c9e 0x141c2bc875d04c6 0x16142c483630f5a))) (q (q (w 0xe8c17a83050b22 0x8f416f831d068a 0x1574363807d016a 0x67402b8071054e) (w 0xe5426784cd0062 0x1f4c33786cd0d8a 0x1b5c1ac803f0d5a 0xc63af862f01c2)) (q (w 0xafa01fc2850579 0xc430640e1850a 0x19400a40318ebe 0x207c00a42bd80d6) (w 0xc7615e80310176 0x10ce45a802911b5 0x5449a83950342 0xe5418e80f901be)))) (q (q (q (w 0x257215ec031057a 0x4d41c2431d840e 0x202416143858fe6 0xd241bc8285073e) (w 0x188c30e8615047a 0x12ac25683470682 0x1334104820f012a 0xc841a0455d899e)) (q (w 0xf7411e82c28643 0xea42bf861b0abe 0xc8417a85b306ce 0x18541d58379050a) (w 0x135425582030c46 0x18740a78603099e 0x180c2ae819702d6 0x3e402b80710c22))) (q (q (w 0xe5415e80dd016a 0x1ac07c42bd8062 0x103a2aec3950176 0x16b438b857f8bea) (w 0x18dc38c858511b2 0x133c266888d0742 0x80c19045b385be 0x41405a839512ba)) (q (w 0x1d7e01881690aba 0x1ce431f88d90e6d 0x11ec39e47d38e5e 0x1f7e20784710856) (w 0x1974425c3791119 0x1f7c1d487130dea 0xe8c2c285ad0b8e 0x133c26688ab126e)))))))) (q (q (q (q (q (q (q (w 0xd8c41487d30fbf 0x1bea414c4cf0692 0x10ac2d985990eb2 0x28243ad83a906fa) (w 0x22ac49b87df0eae 0xd1411e88210fa6 0x4640a683d71052 0xe5426784cd03e6)) (q (w 0x196a2ccc0310956 0x4c37987111096 0x4a2d9c8ab03e2 0x16640f885b30e42) (w 0x166601884ab016a 0x1ad4361837d09e9 0xd6414444f58c9a 0x223431986fb0513))) (q (q (w 0x16ce26784cd06ea 0xdf416f847b1089 0x1f3431b87190eb3 0x1f4e02b85b30cae) (w 0x197c39c87590c7d 0x7bc45587d30dee 0xaf40c484ab0b32 0xc40b5815f029e)) (q (w 0x13540cb807100ae 0x2d407c819703ca 0xc1404a82f5072a 0x1574082875f0756) (w 0x1576018816b02d2 0x15722ccc13503c9 0x3218ec031063a 0x1ac22aec1ef03e2)))) (q (q (q (w 0x193435a86bd10ce 0xa5625682948eb3 0x6623afc0650339 0x2f43f9806b026a) (w 0x1bbc4e186528fa7 0x8240e488488fbf 0x1f4c0ce80ef1053 0x1d7e018831d0ebe)) (q (w 0xd041a489e90fbd 0x13ac05484e28fa7 0x69c10b81d90fbf 0xe94400852f0516) (w 0x24dc37c85910e96 0xddc3d4817b073e 0x194c37b89890026 0x19d437986f10c66))) (q (q (w 0x13343e9822713d2 0x22ac0d4807d099e 0x12b403884ab09ea 0x48c15e80f900ae) (w 0xd1c1e983410692 0x66c1ca80b5012a 0x276c3dd89d903e6 0x37410481bb0392)) (q (w 0x7663af8031063a 0x69c10b87df109d 0x16441d288010a0e 0x5ec1cf89370df2) (w 0xddc069829b0f52 0x194c37b89890026 0x1bcc36d86f10c66 0x1f426784cd0cea))))) (q (q (q (q (w 0x1c425584f51156 0xaf407c8057095a 0xd1c1e983410692 0x66c1ca80b5012a) (w 0x276c3dd89d903e6 0x37410481bb0392 0x7643af8031063a 0xaf407c805713d2)) (q (w 0x2d406e8209012a 0x1d7c018831d072a 0x7644f487cc83b3 0xaf40c48209012a) (w 0x37407c8057063a 0x1d7c05a83950062 0x37c21987f283b3 0xaf63f684748517))) (q (q (w 0x7ac4dc821f1275 0x259a18ec1f103de 0x18427a4433872a 0x82404a884889eb) (w 0x1afc21589f48ceb 0x87c30586bd0d86 0x12ac3d486f184d6 0x262421983090c0e)) (q (w 0x133c1a48317094a 0xc7408e81eb0062 0x119c27e443383b2 0x27ec24a89470592) (w 0x3e41d584ab00e6 0x2d41828607068a 0x3e2303c3950016 0x2ec1a2875f8046)))) (q (q (q (w 0x6140b28607020a 0x4741ca867502ce 0x182c27a86b08c0f 0x10c32544f5843e) (w 0x10e304869d0d32 0x61427b851909ea 0x33418e81eb02ce 0x87c3ac860a89ef)) (q (w 0x12b414740438086 0x44412b84f70086 0x3b406f80dd068a 0xe542198607019a) (w 0xc740f781eb0062 0x1cc07c428f83b2 0x2ec3af443393ce 0x21240b2810489ef))) (q (q (w 0xe541a380b50176 0x7ac0f7831d051e 0xc82303c03103b2 0x13da190c395016a) (w 0xc8408244f7872a 0x1bc233ac1650406 0xd241ae84a511fe 0x19d442480b50682)) (q (w 0x12ac256860709ee 0xc41ca84cf12ba 0xc7408e81ef03d6 0x10a303c28f03b2) (w 0x37408888c312ce 0x181c06680ed01be 0x7ac0188395051e 0x1f3a021c1d9063a)))))) (q (q (q (q (q (w 0x8bc11a828f8612 0x1bbc2d986f68c0f 0x16fa33ac8ab13d2 0x18841ba849f08f6) (w 0x133433a86230c2a 0xf5c1ef83410692 0x16fe1d580570522 0x19d626788f50585)) (q (w 0x187431f831f0e71 0x1bf233ac675050a 0x19d430886f70b66 0xc7c38c4675929a) (w 0x19d437786370c2a 0xc2418b8345047a 0x181c22585bf05ea 0x77c25584ad030e))) (q (q (w 0x83c02b803d00ce 0x37c0b287a30412 0xe5441980bd0fe6 0x20fa18bc0430062) (w 0x87c35a431f909a 0x79c00845bf8d3a 0x19fc38885bf03d2 0x8e4147467583b2)) (q (w 0x79c3f980110466 0xa3e1ca80bd03d2 0x236447988210d7d 0x18b436086bb05aa) (w 0x133c10f84f50c16 0x218413543818702 0x5340a483d70702 0x27c0f984910232)))) (q (q (q (w 0x7ec135409f899e 0x133431586ab0d52 0x100c1c041fb899e 0x47c0e781cd13f6) (w 0x13d43a6809f022e 0x13407c83ab03f6 0x7641ca804502de 0x19d44a68043051e)) (q (w 0x20a401880df062e 0x10c18b828f01be 0x87c336409f8062 0xa3c04f816f8cd2) (w 0x27e0ec8043062e 0x37c04f84ab063d 0xc418b828f02de 0x1b0204fc04303b2))) (q (q (w 0x87c305862d11aa 0x5d40a681d30676 0x25441981f31206 0x2134107820d0376) (w 0x5be00784cf0956 0x1b04361837d0511 0x133410f862d0c9a 0xdf40fd4289899e)) (q (w 0xd8a0fdc64b0d56 0xc844d28305114e 0xe540dd8967117e 0x7ea147c0b501ba) (w 0x1cc0b7828f0512 0x3c06e80b501f2 0x7640188395013e 0x7640fd409f8086))))) (q (q (q (q (w 0xdf438d416f8086 0x16ca0fdc94d0cae 0x18843a0828980c2 0x22aa147c7190e72) (w 0x188a182c06108f6 0xc16182831788f6 0xc8626784cd1115 0x18fc32282890c01)) (q (w 0xc1419083590c6e 0xc82144c1fb051e 0x1bf4147c35908f6 0x7ec14486330df6) (w 0xc4021816f12ce 0x2c1ca89e5072a 0x2572021c09f0176 0xc4021809f8956))) (q (q (w 0x133c26689b68087 0x87c34d416f86a6 0x23418f42898d66 0x2344244305841a) (w 0x15c44d9433b8412 0x18ac248c3510703 0x18b22b8c4cf099a 0x7ec2b8821f0922)) (q (w 0x3b418284ab0b7e 0xa2426784cd0146 0x148c16643058086 0x2ac43b84ed0d76) (w 0x3e419882c900da 0x3442b685c70b76 0x270c2c280cd01a6 0xd4427a82fd073e)))) (q (q (q (w 0x1a4c32686bd0756 0x1334357866b0c5a 0xb360fd85bf099e 0x87c31580ad0ae1) (w 0x12b42df81fb059a 0xb360fa84d30956 0xa2405685710b7d 0x124610f862b0086)) (q (w 0x124427ac3770b7d 0x1aea248c21f0c96 0x15b44da823d10ee 0xd44266839f0b0a) (w 0x1b02291c4cf0c5a 0x1af424f8975063a 0xe9c29183a9078a 0x2c17e89b508ee))) (q (q (w 0x1d742c285c70ada 0x193427a839f0b12 0x12443168351099a 0xb3410681a9099e) (w 0x16fc18280430512 0xa2418282cd063e 0xbf44e142cd8086 0x133c2668928860b)) (q (w 0x182410f860a863b 0x135410381a0863f 0xace159844e874f 0x109a14ac16b0529) (w 0xeac1ec43c582d6 0x8cc1de892c884f 0x131227ac3bb0923 0x148e26182b38566))))))) (q (q (q (q (q (w 0x1e842b8c139033d 0x7c012819e8b67 0xc8c157837e8c13 0x19a60b1851c8647) (w 0xbbe177822f05e1 0x5da178c23505d9 0x225433ac19f008a 0x131a378c149022a)) (q (w 0x672191c4c30646 0x17ec426475980ae 0x1f3e21f84c28ebf 0x97a3e9c28506d5) (w 0x1f7e18489630016 0x1e2626c842b0f11 0xf5a3f6c157081d 0xd4c33943fb87f6))) (q (q (w 0xbc01687c88ce7 0x136c26f8740805f 0xea43be84d08f93 0x1b041a9862c8efb) (w 0x2401483fc9003 0xd4401886b29043 0x86c316821b03ea 0xd3c1a886428063)) (q (w 0x20a43ce870a9053 0x1cea414c1eb0f3b 0xd44376483f850a 0x9d449048458c66) (w 0xd4431f4275867e 0xc40ec88289097 0x20a6022819a8063 0x1aa242ac2c904bd)))) (q (q (q (w 0xc431583590bc2 0x1eba018c21d03ea 0x20a40cf45e182da 0x20a60a5819e8f5f) (w 0x1d3244ac0b513ed 0x201244dc22f0532 0x9f416b836b0f82 0xe5c038859f05a6)) (q (w 0xffc4304805871a 0x440098582914f 0x7c40f787210aba 0x22ae032881e8abb) (w 0x22d607c84d31099 0x5a407c84d3041d 0x90c47d48d581be 0xccc121881691b7))) (q (q (w 0x12443ea48f38662 0x5ac0a083ab0266 0x83410788b503be 0x134c1cb80f11162) (w 0x37408144918292 0x23540ec849101f2 0xef41b084a683b3 0xd8611983c10472)) (q (w 0x124635f82dd0d61 0x1e8a46ac4ad12e9 0xe4c45947a3872a 0x9461cb82509167) (w 0x22b247ac3931279 0x4c2f448ad89b2 0x23fe1c989ee8bd3 0x228241cc4d71071))))) (q (q (q (q (w 0xe344d948a189b2 0x22be08e88ae924b 0x1662494c1630339 0x1e641e340bf817e) (w 0x16661c785c2878f 0x262a1b2c38f06c9 0xe4c4a345c38466 0x9ae044826a8f33)) (q (w 0x51249ac39313e5 0x4043d341458716 0x237626988dc8f4f 0x245249ec4e11321) (w 0x8e40d649158712 0xa36112828c835b 0x1e0a2a8c38f0aa1 0x3f40ae47838726))) (q (q (w 0x229e08a88a682bb 0x17ca472c4d711c9 0xe2c2fe45f389c2 0x251e1db89528bfb) (w 0x20d23dbc4e10f6d 0x13641d2494d872e 0x25061ca8940874b 0x26d22a9c3890aa5)) (q (w 0xd7c3cc4953871a 0x24f61c5893c8f33 0x277a4afc4dd12bd 0xe2c2f9496d823a) (w 0x17ce26d897e8717 0x2532408c38d1021 0xe4c469497580e2 0xe361c6880e91a7)))) (q (q (q (w 0xb02227c185089d 0xe2412182df00c2 0x6cc01d8648901f 0xd9c03f80ab038a) (w 0x249423b847106d2 0x1fe26783a905fa 0x1eb20d9c6cf1061 0x35418241c5924a)) (q (w 0xb02418c6b50c93 0x25de267805f048a 0x25fe1bb80d50b55 0xbb2324c0310c91) (w 0xc441849858562 0x86c02186b30c9a 0x20c61d483ca8437 0x3e441dc0091075))) (q (q (w 0xa41e989d69317 0xdf43de839e87a7 0x111c24f86ab0bca 0x7ac0f3868f0d52) (w 0x87426784cd03d2 0x9e24c8c21b0062 0x192a13cc4cf099a 0x119c23483df1322)) (q (w 0x272a4c8c2d7043a 0x4c6412813100ca 0x4c44d2c1e70fa9 0x188a4d5c447087e) (w 0x194a4d9c6fd05be 0x9e24dac60305be 0x26cc4da89b7842a 0x9bf8062)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(11,95663820357678),(23,16617053857904990317674203731435069449),(24,5973205051),(27,1067481768373346442),(28,114852675792881974936043603),(31,100949253964441708053258310),(33,1761343),(35,8634076139976448901318),(39,16616688715103144019930474951534026758),(40,85837127803408787347546131),(52,113812004266123),(63,2268352339660362682511913623595129562200166366323748913177),(65,122056126677007),(67,111838108835818465202454612),(68,95),(79,16980304059),(95,968374537145409671),(112,100949253964441708053258254),(116,1666395640982986802),(129,91819019944070),(130,94018043199622),(131,98416089710726),(132,124804368777350),(134,14905419600110310195234),(135,92918531571846),(136,95117554827398),(137,99515601338502),(144,194620672491619),(147,13208413748962376736809),(151,10847144907794660253702),(152,8633913996643820470441),(158,819750800968704134),(159,127006076756103),(160,1035927981128999046),(162,508966138500808783),(174,163425616307353245215308726278),(176,15237433987234829778958),(183,37783396384898398495891481),(184,837765199746654346),(185,1053944579064430763),(186,1053937981860438154),(187,1053944578930204810),(188,1053944579064422538),(193,2271899778577775247328590166507581),(200,117659959222411),(214,9335174029561080512725),(217,837768498281513018),(219,1085489569880154254),(222,102266796671155),(223,100067639189650),(224,102266662445202),(226,103370020585549730922618902),(233,139104396075240),(236,56523739179593322934091839),(238,1121528813870399654),(251,247615513981987629636415406086),(253,2064477),(254,15975159623998677270554),(264,9224430485583491883162),(269,12214329403),(272,1751934893556154414),(278,14794739153262386675778),(291,119305400967230),(293,16174096465),(294,6937391252185562137352696987500616),(295,6775131975356348764950071230414920),(296,127007553347719),(297,38689094629935190389637146),(300,1040455772629418119),(309,138554572652590),(314,70428415494743934782554318),(316,4612172455569883889693),(317,1049460773398061206),(320,3122240455364105195389047207106953556619509767),(324,963870387493060671),(325,549710364105419662492156739730),(326,262473514573395310948597170186),(327,563016480049324057),(328,69521425950599287017750671),(330,8670987641421523443850),(331,16175136849),(335,1630361895557636173),(338,13318999609771288756258),(339,6863008546769201127487),(345,76473782561672416456425644),(348,16980467934),(350,194071587602482),(355,1085495067438309519),(358,842273197554614335),(370,1589839396059414591),(373,71335035883302135553687691),(375,16107839694),(376,117112015798472),(377,118207634554970),(379,2028466291749516060052333485178886),(383,16174940265),(385,12470404365078758055954),(386,3357703786015330902042),(394,127243722573444371188432916),(395,138546586230800),(398,3394597274164025352214),(399,100067235586064),(400,544999332760977471),(401,139105000063185),(402,1950092727203282982),(413,6899902037667010003095),(432,16711983318),(434,12618036867212637823055),(448,38689094629935190389743638),(449,3023201),(450,463044889506038158310771900554),(453,508957341333971006),(454,3394610784962370650134),(466,37783101309053563637989424),(467,8191196638075767971982),(469,1917155),(470,1884387),(471,136355079839911),(482,9224430507025579335855),(483,6863008549519725232191),(488,1049465722005479566),(489,128106460790951),(493,100949106390486919353589774),(499,11437508292490218102806),(503,13282196222757367775272),(504,13282196226605859799080),(508,8560329705974532849870),(509,1121523315976249510),(510,8191327264457341853834),(512,1080992019110232232),(513,1117020816129196200),(514,1117024664621220008),(529,1585380326116098111),(531,1053969871657287846),(537,67102983853410288678289542),(541,2271899778577775247328590166507564),(542,13429788193594314162220),(549,1135039063399416012),(550,1135039063399415980),(551,1080994218401956011),(552,1135037413930401964),(566,112443752373287389384835154),(578,104575551798932480008347677),(581,13724936103172250435636),(584,1080977172481056822),(585,136355885252788),(586,138554908508340),(605,136905372827865),(608,139105000005852),(613,111225898279992691517685777),(616,233105055793214),(625,14351864145614343323654),(626,569519521350402358107377352838),(627,14499438098204019736582),(628,14647012050793696149510),(629,14315123789751604543522),(630,14942159955973048975366),(631,15089733908562725388294),(632,15089887040847405711394),(633,229255959691314),(634,127008962691278),(635,118210855911559),(636,1544768760739938326),(637,3547451),(638,75264635363109006095352008),(640,3481873),(641,3547409),(642,3514649),(643,3547417),(645,3547421),(646,14499591230488700059682),(647,1801474489457229870),(648,14499591248083033849922),(649,1004405532986228875),(651,2028384577127457100133599765872650),(652,139104060407995),(653,12987084357369613451293),(654,9224457533572756381866),(655,166584602312766),(656,3547439),(657,9335178535360402374828),(658,13577366650333306880080),(660,1914089222441615402),(663,3547447),(664,139105000128724),(665,3416379),(667,2974011),(669,2454461270236994620042337027686434),(670,128452353245149422426865676),(671,126034796753829742013726740),(672,80273610948675),(673,3187043),(674,2028448957264014187361744988487686),(675,237503102304318),(676,3187015),(677,153824246902122092289668271055942927532049),(678,15052993570294320398402),(679,3318099),(680,38689426666823268199686206),(681,1540278906819895321),(682,80273610948709),(683,1035908187906162790),(684,3023183),(686,136904902541418),(687,3481935),(688,3514703),(689,3187027),(691,1080944184179867760),(692,80273610948636),(693,1116972981198831736),(694,3383639),(696,127005338222727),(697,3514711),(700,3383643),(701,27808651550403493022089241),(702,3039579),(703,13356528204426441932842),(704,3514715),(705,1053922586415644778),(710,4722762843622621134918),(711,4169378540207890579470),(713,68725584363582),(716,100949254004974105169363023),(718,3449191),(719,113813011087535),(724,13318999627365622546498),(725,4722780864069048655898),(726,3383659),(727,2973999),(729,127008761045127),(732,13466573579955298959426),(733,8377184874557362589328451446702167),(735,100067235807295),(736,3481969),(737,1135044011470029001),(739,3383667),(740,1657386792527921231),(741,3449203),(746,13761568335255637671942),(748,2842959),(750,999913480378695855),(751,136351656386614),(752,1126029664986718347),(753,38689094494810157191938090),(755,94905288935628472513347613),(756,1026919683100868776),(758,209465555796030),(759,132505983910093),(761,4612172458869559615517),(762,16175136877),(763,38690238436163497690366014),(764,230906032537662),(765,1053937981860438171),(766,37783101309060160976257103),(767,1035943925054292115),(771,9150584977888472383634),(772,11745288327),(788,80273610948632),(804,409875399074865181),(820,9224457533572756398253),(822,819735405792378934),(824,837749804301860922),(825,316949224343168704206558650393),(826,8633913992245572624550),(827,927821796849270862),(829,963869287847886934),(831,80273610948698),(832,199569951146046),(833,1139548161054744749),(835,262474119589653374185372729350),(837,1053937981860438159),(839,810743601982406702),(840,1135006073687965820),(851,579418204928276623191064436750),(888,128655344132265),(929,1504246261309063238),(930,1504264403250921542),(931,196819561537571),(932,125359158403281),(933,3357667750071486357530),(934,999912930287362190),(935,999917878962176071),(936,3383655),(937,102260823253050),(938,2941231),(939,136354877718617),(940,11745443855),(941,136355548889177),(942,3449209),(943,75566497644413467288240299),(944,8412526040113757700186),(945,1697927434571841624),(946,4722911475605470576665),(947,4722911482202540408912),(948,13872496542763753201752),(949,227057741840446),(950,1400689860977426520),(951,38689094494810157191938074),(952,4722911482202540408894),(953,194072393007166),(954,576512435256164414),(955,2892091),(956,131956831207505),(957,3481959),(958,38689574294822350798438438),(959,1855553423341944936),(960,74962256293719262833090758),(961,8523422700980246069390),(962,68916963049800271264268430),(963,129205167054990),(964,37783101309060161110409278),(965,1058448728514674830),(966,91277699689437103546294314),(967,16107044957),(968,235304079048766),(969,170982648823870),(970,999912926259798087),(971,1585329197550338065),(972,136903627759817),(973,91277847263391892245962766),(974,16644751449),(975,14362288217),(976,127008760782983),(977,118209782169742),(978,100949106390483070995275783),(979,29922832695026112912244742),(980,16175136973),(981,999917328803635350),(982,102266795933759),(983,11745411211),(984,1139548161054187691),(985,136905372827879),(986,1044962122311065775),(987,4169450601101067157521),(988,819733752497750062),(989,126456052441258),(990,3514721),(991,3449143),(992,2892123),(993,2842939),(994,316950433453455761771852161053),(995,1134987379708313724),(996,16913465473),(997,1139548161054695597),(998,78621121822766),(999,1139548161054744811),(1000,3481903),(1001,104576031423286146071388186),(1002,1026919682832433320),(1003,3383607),(1004,3449175),(1005,63145348290971402350453408706802966557),(1006,38689094494803559316766734),(1007,569519521424225368697598492872),(1008,2892119),(1009,3416445),(1010,13892968618),(1011,14315123807345938333762),(1012,16980590821),(1013,16980361403),(1014,13355929156955920621615),(1015,139100771664026),(1016,78624410157102),(1017,824241204979908742),(1018,102814740168794),(1019,129205167055014),(1020,999895334879674507),(1021,999901933358727307),(1022,113811198787734),(1023,2580791),(1024,1116992769119412278),(1025,11584834534455804092442),(1026,512567024549155295086674370586),(1027,3383631),(1028,2892111),(1029,3246982779830578323470),(1030,3416411),(1031,12322888959833657434129),(1032,3394610785512998879258),(1033,136351656714294),(1034,1040432130981970062),(1035,126450683011155),(1036,842269348726947979),(1037,13208413754460270542886),(1038,136354877939814),(1039,102816082411659),(1040,999917878961823879),(1041,9150670557827942875304),(1042,100617059377294),(1043,16644964481),(1044,128104850071694),(1045,16107872465),(1046,114852675792881974466011165),(1047,96218677207186),(1048,1612347497450889254),(1049,16644489389),(1050,70730351734178520023285898),(1051,1135039612953395369),(1052,1711436585998450748),(1053,12483518599),(1054,1035927975893524519),(1055,9298212923638247186507),(1056,100616455241779),(1057,125908511481958),(1058,117661569327182),(1059,1855553423341846616),(1060,6899902037667010003090),(1061,128649974718551),(1062,137451504312474),(1063,381132868086438622483239765877504878977034),(1064,2028404384168011861222355525255174),(1065,2170465435547780508135207559380998),(1066,8486443636193032790150),(1067,137451504263338),(1068,206716307144729),(1069,1139548161323139252),(1070,3416435),(1071,1135033558055690342),(1072,1135039612953886892),(1073,1666395639304904759),(1074,69521425946094037854437510),(1075,32342123337931752686698513),(1076,1396149973305188374),(1077,9150422825756194070571),(1078,96218878623890),(1079,111612175433867),(1080,8892330557008382632134),(1081,13208332681418425950255),(1082,14020102025498824900637),(1083,8523413684433464967302),(1084,132506990526668),(1085,1589841045326987352),(1086,4464621029226627923985),(1087,13577380161131920089105),(1088,32342123337931754699989009),(1089,9335178533710799323306),(1090,1666385743700254775),(1091,136355885293748),(1092,3481963),(1093,4722911482202540441688),(1094,32342160285471894008897550),(1095,3416427),(1096,2974007),(1097,69823804974949734867583110),(1098,7932888164652555518086),(1099,1126036262728073396),(1100,1135020363916157006),(1101,8634076139426289926282),(1102,1693481561586868312),(1103,13873037025297579319384),(1104,14020088508102268911676),(1105,113810661916807),(1106,32342123337931752686624782),(1107,1135044011470176425),(1108,69521425950599287017750662),(1109,12550791307),(1110,13577366650333239574576),(1111,1139547061341700269),(1112,1126002722925289626),(1113,1040449725315760270),(1114,842272646456590478),(1115,1026942225639629000),(1116,1121528813870399686),(1117,114363102478511),(1118,8191286724911789359239),(1119,8486326530506415587462),(1120,128656552321179),(1121,968389382498336903),(1122,532377693172998648643257163910),(1123,1026942225236984008),(1124,623997044287575777868986876104),(1125,13872528070710125060121),(1126,13872528072909483859993),(1127,569519521387313862849040892038),(1128,31435871654545605177688086),(1129,8412683685340961161351),(1130,129205167038618),(1131,1135044010866049236),(1132,4464621029226761625617),(1133,38689426653311919091998742),(1134,1130521717258764434),(1135,8191322725120096723079),(1136,117653516017691),(1137,136905573990569),(1138,563016480183746622),(1139,576512435524665406),(1140,38689094629935189986885658),(1141,1044962122311327951),(1142,562999986703908926),(1143,10330573020586223779857),(1144,2028466290842674116885172300431366),(1145,103371643502711450154688534),(1146,1040450275608510671),(1147,13356005721448725102666),(1148,136905372786896),(1149,4722762847470978908182),(1150,69823878608786598065922194),(1151,968391031765778567),(1152,4464621029226762076185),(1153,1040449725517127830),(1154,1612398075187101799),(1155,4722780864069048614938),(1156,12987084355170590228505),(1157,228707009282110),(1158,12987084350772543717393),(1159,1126002721515823251),(1160,1058467972115906699),(1161,9187577559523492823249),(1162,4722758340022389628953),(1163,38689094494809606832078874),(1164,4722789855323169898518),(1165,999917878962176135),(1166,1126002723395109034),(1167,38690238436155800706056221),(1168,69521425955105635693084872),(1169,137451504312490),(1170,1540281106246066198),(1171,13208413754460270772294),(1172,129204361732238),(1173,136904701657257),(1174,8560329705974331457736),(1175,1121530463808970968),(1176,38689020824942297481789462),(1177,7302553858654636807934968194465862),(1178,1026938926433427591),(1179,131955220422673),(1180,9224435015574619799756),(1181,136900876009518),(1182,193521630543951),(1183,1121528814205984976),(1184,827009236169686802115452338255),(1185,118207835979918),(1186,1666400588180938805),(1187,2535581007851665260734022372622370),(1188,114852675792873177769017395),(1189,8191291231262544846987),(1190,8634008580482332213386),(1191,203426093613138),(1192,1135002771730112558),(1193,1540281106246066246),(1194,75264524642109967228846280),(1195,999917878961684563),(1196,132506923630765),(1197,203424885522482),(1198,2048215),(1199,14020088512500718198876),(1200,999917878961135687),(1201,999917878962192582),(1202,14832730313),(1203,15772401851),(1204,1715941833081323608),(1205,16175169737),(1206,1117025214578606253),(1207,127008761258150),(1208,127558852821063),(1209,1612398074985767010),(1210,1053956125547159690),(1211,100948516031621766676881415),(1212,999917878962077831),(1213,576512435524599870),(1214,819750800968704143),(1215,4722776358820086505501),(1216,8560329705972183711912),(1217,837770147146154130),(1218,130306155331784),(1219,8670969628123867496587),(1220,1121521666105204940),(1221,999901381925126279),(1222,9298280534815652061385),(1223,4722888954308798857278),(1224,1085463173144240187),(1225,1630433364417462314),(1226,842273746773524627),(1227,1085492868750647503),(1228,1139547611097555113),(1229,114363102445710),(1230,819750795531894807),(1231,8634004053240452735034),(1232,12987084355170590187600),(1233,4722911470107778072601),(1234,1026921332099874984),(1235,74961998034795331998515350),(1236,84628054112583101765001223),(1237,76473450488747291800166575),(1238,1080994218402029740),(1239,13023977838920633810992),(1240,38689795660254836148273169),(1241,138552290541649),(1242,13825089564),(1243,4612172455569883881501),(1244,819754099772031030),(1245,1666400589724794962),(1246,1562800753918804048),(1247,9298086814051916570683),(1248,2974031),(1249,3357703783266551832602),(1250,127558852591715),(1251,1126029112009679002),(1252,129205167055002),(1254,1085496717712425131),(1256,38689094629935190389702730),(1257,842273196279382070),(1258,13023824698389683585038),(1259,1049465169229701254),(1261,137451504222355),(1262,28413151371729298604556310),(1264,136354006196424),(1265,132506722091208),(1267,98416425255046),(1269,1396149973305188390),(1274,4169450597800854544401),(1275,788210208669253766),(1276,1040455773166624934),(1277,69823804979453883109982342),(1278,69520097640890996886749318),(1279,62128447168559),(1284,16643727388),(1285,16643735641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514689,get4 s2514689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1344e5c18502ed 0x1c445d819d0832 0x26444d589bf139f 0x11a423383bd0852) (w 0x264616b821b03ea 0x272a4dbc031136d 0x26924dfc19b0f5e 0x8bc22849d983d2)) (q (w 0xb5c4e6819a93bf 0x15c091819e939b 0x16142b6836493cb 0x27a626784cd0736) (w 0x186c32e88810e25 0xbb423448818e5e 0x27b61198237077a 0x4740c281eb1045))) (q (q (w 0x67c09b8825033a 0x1a74324864a93df 0x1c324f8c21d0d36 0x1aaa4f9c6550be6) (w 0x17ce21484470be6 0x28060f481e70d1d 0x1624232875d1139 0x280435483a30be6)) (q (w 0xc426784cd03d6 0x87432589910436 0xef41df8464843b 0x8744f789d90be7) (w 0x79c10d49ef8436 0x28160b183aa9407 0x97409b819b07ba 0x278a4b6c96b12da)))) (q (q (q (w 0x90c39a49e38806 0x90c3294a078dfa 0xcbc50389b70cba 0x13341d185850ada) (w 0x25c17a8031099e 0x278c11881030142 0x27cc4df813703be 0x25b421489ab0882)) (q (w 0x3bc079804303d6 0x7d42678a030faa 0x1c42f989910436 0x7a44f7806500d6) (w 0x100a10ec21d0436 0x133448f496d93be 0x7ac10d491f899e 0x20be024882e9323))) (q (q (w 0x10124d5c41b0755 0x2762202c3d712de 0x7a420283bb140a 0x66c10d8991043a) (w 0x1ef4018842292df 0x13341f0849f0bca 0x220437a44238062 0x16143cb44238846)) (q (w 0xb8412182c1100e 0x1bec399870b0c42 0x264401884cf0846 0x202a211c04300ae) (w 0x1be438487310486 0x1c402184230c3e 0x25bc10e803102c6 0x108e0cd819f00ae))))) (q (q (q (q (w 0x1c7439488d90c31 0x108c4ec863b0e4a 0x264410e821b099e 0x1924389442392de) (w 0x220626688da8c33 0x236e39a83e10e81 0xe7c4b7c3770c29 0x8f41e685a10f7a)) (q (w 0x180c1f083970bba 0xb7417386210c22 0xc426784cd0ef2 0x4dc0918991043a) (w 0x26de16b821b0846 0x10c38486490e2d 0x26de10e89b70cc2 0x1d2c402827d09c9))) (q (q (w 0x10c384871706ee 0xe5c03887fd019a 0x1c22272c0b3099a 0xbd413e88c513d2) (w 0x3544e183770e96 0x4dc39881350062 0xbbc37c87170436 0x4dc09a84e505df)) (q (w 0x874330821b0846 0x1e8c13044e5936e 0x13402482d50e9a 0xbbc1cb819d0e9b) (w 0x1984272856700ca 0x108c09b8135043a 0x1d32177c9b70436 0xb9438c44e5872e)))) (q (q (q (w 0xe8c3a5874d8e36 0x195a462c4cf099a 0x23142c286550b76 0x107426381fb0746) (w 0x8bc118889b06fe 0x13341628261139e 0x264401881f5099e 0x219413e80cd136e)) (q (w 0x40c05980f90086 0xe5c038819d09ca 0x86c2118135026e 0x19544028656858b) (w 0x131c0fd88c5099a 0x20ac20c841d06fe 0xb142ee89750552 0x334021886504fa))) (q (q (w 0x139408180b301f2 0xc41cb8071033a 0x4dc09a8991043a 0x4d64db821b0846) (w 0x15b4197881b102d 0x13341d185850ea2 0x1924377421d899e 0xc410e86190486)) (q (w 0x1bec1b28718843b 0x16142b6821d0e66 0x4dc17781350746 0x264421181230436) (w 0x26dc26784cd0062 0x1c14480870a843b 0x133c021821d0c6a 0x86c21181371322)))))) (q (q (q (q (q (w 0x195210ec2ef136e 0x1d4440d82430086 0x197432983a30b0a 0xbbc09a821d0cc6) (w 0xc426784cd136e 0x108c09b81231322 0x1dc07540318436 0xc44f840778196)) (q (w 0x17c03c40318086 0x86e25784d4826b 0x27da10ec37704a5 0x2492129c0b30172) (w 0x27da162c5850ada 0x4c2b542ef8026 0x1ca41b2c00d0022 0x108e44983dc883b))) (q (q (w 0x1c32272c42b0f6d 0xa1420945bb88f6 0x186616f88808bbb 0x87626784cd0439) (w 0xc82324c16b10ad 0x1d8c24f475186b2 0x201618d83408ec7 0x133c26682df0ec9)) (q (w 0x219621f85188ecb 0x11c242dc4ab10b5 0x225c341447185fa 0xdf41904893888e) (w 0x11ec39648c586b2 0x11ec3e3472d8e52 0x3400880130ad6 0x1540c349018e5a)))) (q (q (q (w 0x4224dbc44b1323 0xeec00680110026 0x277e0da85e88213 0x12524f1c0130205) (w 0x11ec39f431b8636 0x198c1bc8718892b 0x5fe0bf851693d3 0x192228bc3e10935)) (q (w 0x13344864649895a 0x12ac261490d899e 0x1086256842093df 0x138a4f8c89713dd) (w 0x133448443018602 0xacc4f74909899e 0x27ce491891c8567 0x124a159c4ab0565))) (q (q (w 0xacc25589f1135a 0xd641738766935b 0x2182267c4cf099a 0x17b441c496d92da) (w 0x12ac10645ed89ae 0x4400986289073 0x280e31d800d0c76 0x4c008800d0b05)) (q (w 0x340824a058e42 0x3433b4a078026 0x283637980130022 0x18414289d50739) (w 0x5c018869493ab 0x220e2548882941f 0x2602508c4ab0415 0xddc4ea4a1387e6))))) (q (q (q (q (w 0x193c365860d0d8e 0x1c4a4eac0890da6 0x87c3564a158752 0x22440ea4a178062) (w 0x7fa448c12b0fda 0x24ec0ab87ed0a6e 0x19fc2b480d50faa 0x28441e381b3035e)) (q (w 0x10a41f985570752 0x281408281eb1372 0x44009800d087e 0x7c422383bf0bd2) (w 0x66c347453783de 0x4400681050206 0x7bc1df84470026 0xea4448493b83e2))) (q (q (w 0x6ca448c1af043e 0x26042ab88911422 0x41429b893b0312 0x17a4009800d140a) (w 0x111c4dc81090022 0x7bc1df8429087e 0x16a229bc1f103d6 0x51c1f882a1061e)) (q (w 0x104c23b847304d2 0x22440c683cb079e 0x1dec3e883a902ae 0x149c42e852b1112) (w 0x87c09581af03aa 0x634441855c831b 0x155c50881b30b53 0x41c08285550a82)))) (q (q (q (w 0x7ac4dc849708a6 0x15060f781f10212 0x114c0fa81710b51 0x4240f589b9092e) (w 0x5c60c481ef03e2 0x1c740b889ef0d9d 0x341e083b10dc2 0x14dc0f881ef0a82)) (q (w 0x6340e9855c82e3 0x1b8438e89ef0366 0x441e083b1077a 0x14dc24b845302e2) (w 0x7bc0f881eb1372 0x12a40c68a0482e3 0x1c744f781b30986 0x4c1e083b10dc2))) (q (q (w 0x14dc24b845302e2 0x7ac0f881ef1372 0x4240f581891426 0x1f520b8c1ef03e2) (w 0x7bc0b8868f0be6 0x1c4176417183e2 0xec60058141033e 0x150608881410f5d)) (q (w 0x150448d857b0e09 0x19741bf80d50632 0x18f438986bb06de 0x48c0a7819a8aab) (w 0x1dec29983cb03fe 0x1576018852b0a4e 0x15740ea812310d9 0xc438388e10752))))))) (q (q (q (q (q (q (w 0x1ef41ce455d835e 0x2b4434852d06a2 0x157601880890aba 0x3541a889bd06d1) (w 0x1ad432686b305fa 0x11da2aec0890aba 0xea406a83690afa 0x189431a82fd035e)) (q (w 0x157431b862d0c7e 0x8ec18c891b0112 0x25ac08e85550a82 0xdbc16b846507be) (w 0x27722a0c467055e 0x246a2aac0ad06a2 0x1ebc338455d918e 0x1554364855d0282))) (q (q (w 0x150431786ad0d96 0x283c1b782af0762 0x27bc26484d30952 0xfcc25282d70d06) (w 0x11944b584670942 0x47404481f103d6 0xdfa1d8c53702e2 0x128423582af091a)) (q (w 0x150629b89ef08d7 0x130a0bcc1791321 0x1552235c53708d6 0x1c040c6455d8112) (w 0x1c1c36487050dba 0x18bc31c818c8af7 0x15f6318863f0c7a 0x1b7c387818d0e25)))) (q (q (q (w 0x15f42ae87150d96 0x4ac468457b8af6 0xd5c2dc843c8afb 0xdac1ce840f0506) (w 0x166c2c087bd111e 0xea406a83c90b42 0x1abc35b864d0c5a 0x15f435686bd0d6a)) (q (w 0x7fa141ca170112 0x6bc06a81d70ffe 0x1b4435d87130cba 0x8f4141ca170506) (w 0x55c1a0833f0146 0x1b4435d872f0af6 0x1ab40ab86bc887b 0x285c141857d0af7))) (q (q (w 0x230406080f88507 0xd02060c2d5067e 0x8f413082830146 0x2400780670182) (w 0x6240bd82ed02f2 0xc6418682d706de 0xc6421e82af06fe 0xb5c157837f061a)) (q (w 0x119c1ef83f3094a 0x134c254846512d6 0x12c41b7854108d6 0x5ec0f5849708a6) (w 0x3061d8853702e2 0x30426484a108c9 0x137c4bd40c18a6e 0x1b040c6873282e3))))) (q (q (q (q (w 0xd940f389810507 0x1b5c37487390e4e 0x1a02186c3ab08a6 0x22444887ed1026) (w 0x137c4d143198752 0xec6044862f06cb 0x2243ab881d11cd 0xc641b2863e887b)) (q (w 0x285c04483b1087a 0x283c18683ab1302 0xc41b243b18112 0xec40f38a030366) (w 0xc360448a0f061a 0xd962b483770cfd 0xec60088013001a 0xddc32f83190cb9))) (q (q (w 0x1ad218cca170ea6 0x1c5436587131122 0xec40f389810632 0xc660448a0f0756) (w 0x18b21d8c4df0ee9 0x10f631f862f1122 0x1b02186c3190619 0x1ba439c8727031a)) (q (w 0x1d5c21e83590dae 0x1ce439382828633 0xc641d886d70dd2 0x7a40a48a1707ae) (w 0xeac2298a0f061a 0xddc33142838112 0x75429687bd073a 0x1b5c3608031035e)))) (q (q (q (w 0xc44f5430d8e32 0xec601887748633 0x10c36487530aa9 0x18bc35686cb0eea) (w 0xc3426f80890762 0x1e4c18c430d8112 0x18bc31680310763 0x1bea21ec4df06b2)) (q (w 0xf54475823d007e 0x11ac410814088d7 0x1b0418c852b0abe 0x10f438c86d70e72) (w 0xeac18683490f3a 0x2082186c1230112 0xc344df443d89a6 0x134c14189d90de2))) (q (q (w 0x1ac2141c429077e 0xa0a070c6bd01c2 0x1194223846905ae 0xa0e25584a90182) (w 0x44009800d0aad 0xb7c4ea430d8e3a 0x1342235c60d0d8e 0x1dba29bc03109b2)) (q (w 0xbf443145418062 0xf041de84a68aab 0x11401e82ea8afb 0x90c142872e85d7) (w 0x66a2cdc2c1057e 0x1aca2d0c20b03be 0x16ec24d45a9835e 0x96609c82588b73)))))) (q (q (q (q (q (w 0x5c233fc2850dfd 0x2224207468186ee 0x1a3e1ba83a08d07 0x1952370c7a10845) (w 0x4cc1fd476f86fa 0x1ecc0c2886087f7 0x7f60fe85468f27 0xc622fac3df0be9)) (q (w 0x3343fe47ed8a5e 0x48c0cd47ff8146 0x1364173868e9043 0xb9c1be897a8d1f) (w 0x1502431c4d90112 0x273c233486d91c2 0xb5c16f87090dda 0x136c1be897b10c6))) (q (q (w 0xc404486130caa 0xfdc0e948918d92 0x231e01089d69183 0x1212468c0310ed5) (w 0xc3c245491b86ee 0x208641083189277 0x200a4c8c0d9122d 0x6bc2a048038062)) (q (w 0xe7c3f685909347 0x26e63ce88e68fdb 0x1954340c6810dfd 0x184c17380890e16) (w 0xdbc0188170937b 0x1c2430982e70112 0x5340e986f082e3 0xf7c3b68318939f)))) (q (q (q (w 0x12a44df82830246 0x1e7426284c90e12 0x1b2401881cf137a 0x1a023b6c70b09be) (w 0x7cc4e7870905ce 0x2243b686130caa 0x1c3435986c90062 0x145a340c70b1122)) (q (w 0x48c3f6451789ba 0x1b240e98465137e 0x1d7424f83df02e2 0x137c3ce839f0b12) (w 0x1c3435986c90112 0x1a041b7870b1122 0x74e04487b682e3 0x25ea340c2e712f5))) (q (q (w 0x1ea3b6c03106ee 0xdec07382130a96 0x30c280835706aa 0x13443ba897b10da) (w 0x19e438086dd1232 0xb9c32a84e10062 0x5ec0d780c10e12 0x7bc309867b0c6a)) (q (w 0x5c4359808903e2 0x1ee36488910e1a 0xf2c1e7826907e1 0x39e09281d48187) (w 0x10ea0b8c375096d 0xb8c25c81f902a2 0x17ac299835706aa 0x242c43188e712f6))))) (q (q (q (q (w 0x1c0436e84070ed6 0xdf426d80890062 0xc40ab85e28797 0x19541e586348a03) (w 0x136c28087070c26 0x19521e5c1af0112 0x1acc36483cb042a 0xf2e386807b0d36)) (q (w 0x484239893b08ed 0x13ac27885430bae 0x13b40aa89908a87 0x11dc23e80810606) (w 0xc4485885d08e6 0xc40ea454b8a9e 0x151c29781af0256 0x11fc239454f8062))) (q (q (w 0x16562ca810d0242 0x165427680cf0ca9 0x5540a883190252 0x200c28081f901ce) (w 0x14cc42e852f035e 0x1b742a7890b0a8e 0x1b2401886790e02 0x22403d869b0d66)) (q (w 0x21b2067c70b09be 0x1acc36481af09c2 0x33c06087090112 0x238448b40cf8796) (w 0x1c2c26f83b081cf 0x13841d8454f8062 0x4ac2a780c10e12 0x1a6c35986c90062)))) (q (q (q (w 0xec604483cb00f6 0x1b2435980890a9d 0xc40d780e68a9f 0x11fc27845d789be) (w 0x20409084750b2e 0x242c42e85950a96 0x165427689190062 0x175c0ab815502a2)) (q (w 0x153c0948125035e 0x1c2c26f890b10ba 0xc433c87010dba 0x1ec34d86b30d92) (w 0x151a23fc3b10112 0xc962708031064a 0x39e01885a901cd 0x165c277808110d1))) (q (q (w 0x71c23984750242 0x55c0aa81510a86 0xc94094812501ce 0x151c42e852f0b52) (w 0x19e438086dd1216 0x12c435986c90062 0xec424b80cf0112 0x1c24270807b0d36)) (q (w 0x1ee1e5847f0182 0xd6a067c43f08cd 0x130a073c5110aee 0xddc37f4121839e) (w 0x5561cb84d482a3 0x1d02192c5930d69 0x164c38c435b93d2 0xee01d828c8763)))))))) (q (q (q (q (q (q (q (w 0xe841a782df0df5 0x61410743cb873e 0x150e037857088ff 0x6822a5c2e70e7d) (w 0xd3c310454f80de 0x26821e5c3cb073e 0x26822b8c663136a 0x15c41be87411366)) (q (w 0xb7430f43cb8796 0x24322b8c9370c22 0x1bba2bbc37d05ca 0xe8c1ba859585be) (w 0x445034597873e 0xf041df89ee8b53 0x178e09587dc8baf 0x19e6007817513b5))) (q (q (w 0x11fa3dbc2dd0ee9 0x1f764f8847f89a6 0xda3f6c4d30236 0x17a201bc04d0832) (w 0x134c2eb820d0fba 0x1f761bf84c08833 0xe0e49e83830b91 0x200e16e89af1279)) (q (w 0x218e39f83750e2d 0x21b631183750c29 0x12621a1c25f0685 0x60a24cc3b9076a) (w 0x60e25a84b70546 0xea151c86b0e71 0x147c0ca403b853a 0x12de27384fe853b)))) (q (q (q (w 0x36e274850901b5 0x7dc1b444e9810a 0x203c39944ff86d6 0x3400985688a13) (w 0x4c2b3451f8022 0x11da2b3c011001a 0x227a435c1af05fa 0x11e43e5489185ae)) (q (w 0x1cec1ba8714913f 0x24de095883091c3 0x134c106493b87be 0x1cdc06087389323) (w 0x203c30e49a18e76 0x46c29149af8e5e 0x138426d873e937b 0x1b540ab873693ab))) (q (q (w 0x18744af862093b3 0x2776173877493b7 0x159a3b0c0130ec1 0xd6437d45678e4a) (w 0x1c443b049e98c66 0x27ae1ac86d68ec3 0xb7c31083590c01 0x27be1cf83a113d2)) (q (w 0x224a20cc0f10831 0x15c41d149f189a6 0xe540f5879d13e2 0x130428f49f1872e) (w 0xd441cf836f06ee 0x27c450187610cf6 0x79c1ca84d30ee6 0x11ac44f83208983))))) (q (q (q (q (w 0x134c36586d70ea6 0x7ac3ce84190062 0x284220cc397072a 0x175c4ef846b8b52) (w 0x79c01884190366 0x13060f484c08833 0x106626081e90831 0x130650683930cf5)) (q (w 0x1dce32283590e81 0x1bf244fc9eb0c5d 0x26ca4efc65306fa 0x27ae1d1839f06ea) (w 0x27c64f783750ee5 0x281e32283510e19 0x1d6a4f5c9f113d5 0xe7c1d089e905ba))) (q (q (w 0x28660fd89b893e3 0xe9639e83a50e71 0x26e250dc3510c79 0x26e60fd839503d6) (w 0x287634888e50839 0x24242c4875d1199 0x1b2436586d706ea 0x7ac01886d90c5e)) (q (w 0xc8250fc9b9072a 0x1a4420e83751202 0x254c3854a218ec2 0xf7c11e849f0e32) (w 0x119441183ab07ba 0x83423f88d503be 0x4741ca84d301e2 0x194c18286ee88ff)))) (q (q (q (w 0x236437a4a238dda 0x18cc37d86110df2 0x1884284870a944b 0x16ec030859a8a13) (w 0x28942848321062e 0x77c1d584050e9a 0x15c4078820d11aa 0x201c2b6875d08fe)) (q (w 0x7ec1cf85850b12 0xe5c26981e71442 0x26e41ca81eb0f3a 0x106620c81e9143e) (w 0x238438b81a509c9 0x11fe258837510da 0x165a272c11b1125 0x27ac436871b1416))) (q (q (w 0x11fc2a5459793de 0x11fe1d1839f10da 0x28222a5c7810689 0x227c3b98a0b0fb6) (w 0x10741ac8a1c8b37 0x1e742c986fe8f03 0x210c2a548938e1a 0x55c39d454b84aa)) (q (w 0xf0c2a548d58db2 0x260c01489fc8a97 0x152c44945ff8bfe 0x1da22a5c9670756) (w 0x18843bc861f062e 0x161416f81608ed3 0x224e12a834482c3 0x26e62f4800d117d)))))) (q (q (q (q (q (w 0x278e008800d13c5 0xd8a423c76b108d 0x9ce1a0834704e6 0x18321b1c3e1108d) (w 0x1b5c36886d511b2 0x1e1612a878491b3 0x12a422188970f95 0x1d4e3a986ca93fb)) (q (w 0x124e44388050925 0x201608a83f710c1 0x1cf41ad86810c41 0x21fe1f0887e8d03) (w 0x17da443c1a51361 0x196c28f4a1f8856 0x1da417388628a3f 0x1dac2ed88e70eea))) (q (q (w 0x26cc1be89b48cb7 0x289e47387751443 0x27bc3b9837d1411 0x289e3b58585144e) (w 0x28a632083510e11 0x28ae30182e70cc1 0x1b22425c84b0e0d 0x1cfa516c62f06a2)) (q (w 0x19524eec62313ba 0x18da517c62506a2 0x21fc3004a3186a2 0x1d5c3ad85c106b2) (w 0x1a0632d84d10d02 0x21fe31188870e7d 0x239c3ba837d1455 0x1cfc46d887e910f)))) (q (q (q (w 0x221e44389dc90ff 0x1e0a46cc8d90c5d 0x22441ad49dd80ce 0x1dac47387750bb6) (w 0x231623d88c49123 0x18bc36c86d70c9e 0x1f6c38c4a338062 0x28d636b87410cc6)) (q (w 0x28de519879d1121 0x21ec51a4a3983d6 0x16142bc85870fc6 0x7ec1d0859109f6) (w 0x13ec2bc87e30b36 0xe842c885850b0e 0x119c23282d707be 0x17cc51980130882))) (q (q (w 0x110443c401383f6 0x40c303801113ba 0x2f425780131306 0x106426a85f31472) (w 0x4fc0f481eb03ce 0x40e3ce88868027 0x9542bc85850b2d 0xd041a282f5090a)) (q (w 0xd24504889f1416 0x40c05e81fb110e 0x7ac51984190026 0x7ac5198a188027) (w 0x166e20c821a8207 0x208c2cd84411371 0x62408180bd0be6 0x7ac00981e903ce))))) (q (q (q (q (w 0x7ac51980130d02 0x188403086fa8027 0xf7c4b883328207 0x15b4190849f0b76) (w 0xe7c2c4875d0b0a 0x1c2c1c087188b37 0x5942d4459b8b36 0x77c07c820900e6)) (q (w 0x1a060fa8423133e 0x280c20e89010ea1 0x15ac14787c692e3 0x85c48f428f8c52) (w 0x34c276810d0906 0x1c640d180ab060a 0x198c374868d0e4e 0x127c3a086210c86))) (q (q (w 0x15c232818f07be 0x3e4091814f030a 0x6ec06e89950412 0x2ae0bd80a300fa) (w 0x37c241c06701f1 0x15ae1d58681051e 0x1e840f2820501f1 0x16ec3a846818276)) (q (w 0x15ac05586350e16 0x17cc05189710d02 0x1d743b581e70b36 0x16442c285890a42) (w 0x7a40f5879d073e 0x7ec0c489670756 0x2ae009841909aa 0xd241a28255144d)))) (q (q (q (w 0x2ac05e804311ce 0x2ae20c81eb03f6 0x7fa2cdc4a90f95 0xc40fc41ff8062) (w 0x143e018850e83f3 0x179a110c0310441 0xc43cd45e78062 0xe461c883da8d03)) (q (w 0x246a01fc38f007d 0x30427243db870e 0x1d4608d89fc8d1b 0x1a3a3cdc4db10e9) (w 0xe4c3c2468f870e 0x1f2e2f988228f0b 0x5fa119c2331319 0xedc21d417f81fa))) (q (q (w 0x178e10f85e28877 0x1d9a411c031122d 0x13844d8476789be 0x7f601881fc90eb) (w 0x1f6a1c0c3870701 0x136c47343878062 0xe261c483ca8fb7 0x21a203fc03100fd)) (q (w 0x136c0b843cb8062 0x1f4e1c787d282e3 0x200a119c2770465 0xe3c27f480389c2) (w 0x13fe20c84d4871f 0x1f2c0fd818512e1 0x79c0f082091122 0x1e7405580ed03d2))))))) (q (q (q (q (q (q (w 0x1bea0f0c01303d6 0xb7c15f45098a12 0xe4616f839090d3 0xbc2075c09b01d5) (w 0x203c38942f18462 0x26bc030880f911a 0x142419085bb062e 0x26ba446c1fb1446)) (q (w 0x16ec18b8899101e 0xa3a284c5090642 0x6ec284806d00ce 0x1e7407c820900ae) (w 0xa6445e81e48a13 0x374102888d051e 0x142406680ef01be 0x1f2c4b88449030a))) (q (q (w 0x161440381e903ce 0x12b40fd88e7073e 0x2ac3ce81e109fe 0x78620c801303d6) (w 0x10c4d3829712f5 0x78405e81fb03d2 0x2ae20c81eb0156 0x240428f842b0f35)) (q (w 0x78650285670d22 0xa3e31082e70749 0x1cba14bc2e70ed1 0xa5c456845f07c2) (w 0x1fc39b428f851e 0xa5e34487090e62 0x18821d2c82b008d 0x170414781a505ca)))) (q (q (q (w 0x21fc2c4875d0b16 0xa3c14b8640851f 0x15e42b6879d110e 0x1b72147c5850b8e) (w 0x188a14bc22312a6 0x232a172c1a513b6 0x190439e8709092a 0x15c0a7818e8893)) (q (w 0x37417280f90412 0x77c09d856b0892 0xa3c202812303c6 0x1f8c3ae811d052e) (w 0x1d344b885210ada 0x16442c285870b12 0xeac0fd847f110e 0x7ac3ce84ff095a))) (q (q (w 0x7440c481e903ce 0x4ee05580130832 0x18ea0c7c0bd0515 0x11417581870f02) (w 0x112c27b87f3007a 0x1e8c05e860711ba 0x1cc2a588be807b 0x624005800f0376)) (q (w 0x1e8c26a803d064e 0x10c0f381e9017a 0x1e04501403d83d6 0x181c0f28201136e) (w 0xf406f80dd031e 0x10c0f381e9017a 0x4c20c896703d6 0x13fa009c13b0156))))) (q (q (q (q (w 0x180a01ec0130956 0x16a2055c61506ee 0xb9c4b7413b830a 0x239c3ba878f1456) (w 0x8062f4846a831f 0x19ec28f897f0365 0xc40c7428b8ec2 0x15e42e3807e851f)) (q (w 0x1d4c48485850ada 0x19bc36b862f0d96 0x1b4c36486c50da2 0xae203fc79d0062) (w 0x14ea172c0130832 0x5ec21683e907d6 0x6944fa8875099e 0x1b5c306862f0366))) (q (q (w 0x1b54362866f0d9a 0xfa60c780310da6 0xa0c3a983df0ec5 0x6ce36b81b309ca) (w 0xa2c1f5c44708cd 0x6cc018877505ae 0xb940f481e707d2 0x7ac3ce803d0026)) (q (w 0x2544818432807b 0x2460e0800f0122 0x6ce01e8043031d 0xddc1ed87c113e1) (w 0xbd42ff82551416 0x282444f83450682 0x1fac05e81b30692 0x62420c8013007a)))) (q (q (q (w 0x7060f489a68367 0x6cc0e0828309a9 0x1064009803d017a 0xd144f083468517) (w 0x79c04881e5075e 0x1354141813f04f6 0x6240d987eb0516 0xf405e80130832)) (q (w 0x48c1eb403d83d6 0x4fe06a86648123 0x6ce42388e511b5 0x287450183530cf5) (w 0x1c4a145c1e7083a 0x41a172c65d01aa 0x3bc03582090376 0x57c1f4c19d00ca))) (q (q (w 0xa2e4b8828a8833 0xa2c20c807f0cb5 0x9ac0f481d103ce 0x1fe3ce81fb007a) (w 0xc5c24a887d10bd 0x11ec46d428b8642 0x16243b3875d093e 0x21b4431879705ce)) (q (w 0x4dc202428b8516 0x7a41d5807f062f 0x1b2203fc03d04d6 0xa2c32d4321869e) (w 0xc41d8428b8f3a 0x192414586d70e82 0x1fc01e826b0f3a 0xec620d819a8517)))))) (q (q (q (q (q (w 0xa2c09b84d5080a 0x7a401e826b00fe 0x1f540c283e880ff 0x7a40f387cb0be6) (w 0x192c462801684d7 0x9ac145c6ab0c56 0xf403f826b0d52 0x1ed21f4c07f146e)) (q (w 0x16243ae828b113a 0x57c3ea428b873e 0x4dc0f3819b0837 0xa2a216c7290d52) (w 0x259c1d5842d03f6 0xfa401e879d03d2 0xf7416484228517 0x6144d587a108ce))) (q (q (w 0x66c0cf85f30faa 0xa2c507813703ce 0xf40f483e909aa 0x25b43e5407f80fe) (w 0xfa63b186d68517 0x1fc01e8043002d 0x1cc40d2861a885b 0x7a420c81e0834b)) (q (w 0x10c3b585eb03ce 0xc320f0c42d00fe 0x159c480849b07c2 0x7864b381e08833) (w 0xb9c43644338436 0x17b41bc87168893 0x2362225c2150cc2 0x1f14389445f83c2)))) (q (q (q (w 0xbd411e881b0cba 0x48c0f18341068a 0xf450781630336 0x1dec1a485db0832) (w 0xc429b81b30ed6 0x79c219807f08be 0x112a20cc1e103d2 0x106436a86610062)) (q (w 0x1dcc0d9441983c2 0x106439f86d90062 0x13ec51a41b383c2 0x20343b585eb0a8e) (w 0x78436b80311216 0x7a418b41b38366 0x10ce01e8a0e8833 0xec41d541e183c2))) (q (q (w 0x78409b84d5062e 0x255a0d9c1b303d2 0x9ac21641e18692 0x105c4e5426b8366) (w 0x1ff4038819d0092 0x11a43d487ab05da 0x1f2c26a80bd0382 0x1fc0d9842d03d2)) (q (w 0x58c10d407f84d6 0x7a40f387d502be 0x17cc03f81370336 0x1fac03fc1b3085a) (w 0x7a445789a48367 0x86e0d984328383 0x63a135c03111b1 0x9ae0d9826b0f3a))))) (q (q (q (q (w 0x107218bc6750335 0x1b5a1d8c67b069e 0x1d4c1f443218642 0xc436b86d107c2) (w 0x1b520c7c18f0366 0x63e0d9818f051e 0x2f41a289050c7d 0x16741ac834907c2)) (q (w 0x18bc3ab80310bf2 0x9ac15c818f06b2 0x8b2147c1b300fe 0x11b44bd85d306f6) (w 0xbd4173835506ae 0xd0431086630c86 0x1c9c3748349017a 0xea4018890b10ba))) (q (q (w 0xa3c39987390dae 0x9ac15c81b30962 0x1f4a0d9c18f00fe 0x3541bb893d0f82) (w 0x63c0d9875a84d7 0x86c2f981c0831f 0x10620c7c07f031e 0x63c15c821b0756)) (q (w 0xbc413941b380fe 0x97405b81e5012a 0xfac01181110592 0x1f541ee87af033e) (w 0xfd410d813703ce 0xa0c0f483ab077a 0x63c15c81b309aa 0x25a40b8407f80fe)))) (q (q (q (w 0xb7401f417186ea 0x6ce1bb8380831f 0x70606f80dd0ad1 0x252a10dc0650f45) (w 0x233c454425d809a 0xa3e05187f884e7 0x94a1bdc871008d 0x72c262425381e6)) (q (w 0xfd62ca861487d3 0x23fc00583091185 0x106600588de8613 0x261a216c07113ed) (w 0x4140443380ce 0xa0604d80c68003 0x31c064809b005d 0x112e12b8978805f))) (q (q (w 0x284a22fc3f307f1 0x6ac428446b914e 0x2ec036894288ff 0x1396044876a892b) (w 0x1cec37e87d30e35 0x4fe09f871a89ff 0xb7c03081610741 0x4ac14e41618112)) (q (w 0xabc2f7429d8112 0x2c0468342855f 0x13f62be84fc8687 0x1c5a284c0610029) (w 0x239a28fc6ef05ba 0x260229bc0891416 0x14ee1dd8119077a 0x1bea2a5c22f12c9))))))))) (q (q (q (q (q (q (q (q (w 0x137c20e456b89be 0xa8e26f82a28bdb 0x239a2f7c4df0e31 0x4ac30545ff8112) (w 0x17c27446078c36 0xafc1b387d30066 0xe842c288070af2 0xce044828505be)) (q (w 0x1cda274c4db0df9 0xb0c160828505ba 0x4ac35f465b8112 0x22451246758e62) (w 0x1cce41985228d13 0x222a39ec08911d1 0x2dc08247418112 0xcba05bc1e5017e))) (q (q (w 0x2241d140bf8112 0xe7e044839e865f 0xdaa1d1c0890f2d 0x2241b4436b8112) (w 0xd9e044836686d3 0xe721d0c0890741 0x2241cd439d8112 0xcce04483328737)) (q (w 0xcc219ac0890669 0x2241b643318112 0xafe04482be86db 0xb0a160c0890581) (w 0x22447242c38112 0x1d8e04489188ec3 0x151a3b4c0890ee1 0x2242fc45478112)))) (q (q (q (w 0x1dae044890a8bf3 0x13423b8c0890f21 0x22412744d18112 0x19ce0448672849f) (w 0xe1a3c0c0891045 0x2243d243878112 0x1e5e04489408f23 0x5a3d1c08911a1)) (q (w 0x22412640178112 0x1dd60448774849b 0x1e22242c0890909 0x2243be47898112) (w 0x1e96044898e8efb 0x25ea3b3c0890ecd 0x22407047a98112 0x17de04485f681c3))) (q (q (w 0x15023d5c089141d 0x22428045418112 0x1db6044876c8a03 0x178a3dac0890fb5) (w 0x2240fe45e38112 0x1f1604489ee83fb 0x268a3e5c08913d5 0x22401e47db8112)) (q (w 0x4e0448012807b 0x287a1b1c08906c5 0x22447947f38112 0x206e0448868901f) (w 0x165a28dc0890a35 0x22442345978112 0x1fe044807e9047 0x1eda0b8c08902e1))))) (q (q (q (q (w 0x2244e847b78112 0x20ae2c087708113 0x15c030819d002d 0x133427c8330908f) (w 0x197410a86d089f3 0x674010814090a3 0x1f0e3e1848490bf 0x218e0f881ef0fa9)) (q (w 0x21a60cd88c70339 0x21b625581ef1239 0x21b40f7815f0cf5 0x106a438c70d03e2) (w 0x7c443681ef0fd2 0x7e00f84188837 0xd0220cc4ab1239 0x10021a1c3430726))) (q (q (w 0x11043d9427b84f6 0x21d61c988928803 0x1e02417c00f105d 0xd44182487d82ae) (w 0x17662ec82be90ff 0xd9a108c4ad0421 0xcca443c56f101a 0x13341a8851b0fc2)) (q (w 0xe84404881a9117 0x2246266888d85be 0x3e2449c13903b1 0x3dc26a489d874e) (w 0xa441a48bd895a 0x25a45fc967074e 0x23744ae48c38142 0x231e17e873c918b)))) (q (q (q (w 0x232e23283a91325 0xbba467c2fd06d9 0x24a4006c011001a 0x217e42f819a85df) (w 0xb0a468c5810fa5 0x13e246cc3dd047a 0xbf419a44f9835e 0x9d613a84a691b7)) (q (w 0xeaa3efc7df060d 0xb3a46fc92b1332 0x12ac0aa42cf872e 0x239e21f832291cb) (w 0x107e20f82a91271 0x9c6496827107a9 0x1daa126c2fd0499 0x40420944f389e6))) (q (q (w 0xeb414a48e981fa 0x23ce2af84d0852b 0xe7a294c52909a1 0xa1440d48ff86ea) (w 0x1be03788be920b 0x134245fc3f708d1 0xddc3d4490b9112 0xe841bb8654922f)) (q (w 0x161248cc2e709c2 0x138448c891b89ca 0x246614486ff0c26 0xe8248fc095037d) (w 0x61442d492985ce 0x1df249cc4ab13e6 0xddc1b54941847a 0x153e09c854e9287)))))) (q (q (q (q (q (w 0x19540a889290c25 0xfe20a8c7710f7a 0x57c25387bb0fca 0x1c2c0f881ef0cf6) (w 0x1e6c4af83df08f2 0x161c2e087e308b2 0x10ac1be89290b16 0x1ec48c82e709c2)) (q (w 0x1ccc23c84ce88b3 0x1c3443884ab0e16 0xeac383845308b2 0x246430986350caa) (w 0x546270815100f6 0x54222cc0f109a9 0x54603d89190c92 0x72c4d681f10b51))) (q (q (w 0x148a267c15f0a46 0xf62291c11b091e 0x4cc0cf84690592 0x220a1ecc67b07ee) (w 0x48442d479b82d6 0x152c17648718956 0xf7c23c8469098a 0x1e7c3b282df0ece)) (q (w 0x111437686350c26 0x220e255849710e2 0x1344444867f0821 0x1e6c38386ed1106) (w 0x10a42558857029e 0x12ac0aa849710e2 0x137c03d81510e12 0x19fc060870a8cff)))) (q (q (q (w 0x218233fc1510e12 0xb240ce479b8236 0xf541ec88f902be 0x1e6c1ecc70b07e6) (w 0x1c2c1f9892f07f2 0x170c1ec89548f37 0x1e6c38584a3039e 0x544384867f00f6)) (q (w 0x5ac491867a87b3 0xfec1ec84ad0cd2 0x1ec0a887090e16 0x5ac42b807a87b3) (w 0x1f2a1fdc07b095a 0x126c2f287bd00e2 0x67438684d7092e 0xf5416482708cd3))) (q (q (w 0x67433483df08d2 0x9c637f81510e12 0x1c44ba83af033d 0x19a6272877e875f) (w 0x179427287bd1211 0x126c31a83790bb6 0x1dfe26b86ff0caa 0x1dfa3cdc893033d)) (q (w 0x9c40af886107be 0x1ec1ec85bb07f6 0x19fc38681510e12 0xa2e41b828a84e3) (w 0xf6624b816b02be 0x67408a88bd10c1 0xf641fdc85f10d2 0x19fc0a8870900f6))))) (q (q (q (q (w 0x57c43143d984e2 0x1c2c1fd87030eff 0x544384807b07b2 0xeaa138c2710cfe) (w 0x1ec13883d98c92 0xfee16b877484e3 0x1ea233fc0c10f39 0x19fc38682d70ede)) (q (w 0xa240a887750e12 0x1c2a33fc2d704e2 0x53433d81ef0b72 0x1d7c0f945b987be) (w 0x30423489f3029a 0x1c22381c4ab0d1a 0x1d7e33f815108d2 0x9c414485bb0cd1))) (q (q (w 0x1d7c1f9870b07be 0x1c0a2ddc1510e12 0x1ec23385bb087e 0x19fc13881510e12) (w 0x24dc2ce85f880f7 0x11042dc443f8e0e 0x13942ed80cf08ce 0xf7c03d8705087e)) (q (w 0x1c24359867f0ebe 0x9c434d828902a2 0x30426f870a80f7 0x54438484db0e1a) (w 0xa14294407b80f6 0x8342fd820a82a3 0x9c643d851a8417 0x1e2c108802513cd)))) (q (q (q (w 0x14a606086c2887f 0xcba2dcc43f1069 0x1ea2162c351058a 0x250a2ddc4db06fa) (w 0x20241cd45fb81aa 0x11ec2fb45998b32 0x85c10c84ea8bef 0x169c1d489328cd3)) (q (w 0x1a6e4ab83688cff 0x221a381c1eb00fd 0x197a3afc95305fa 0x104a3b7c73b06f2) (w 0x21bc45948099216 0x6bc3c0483580ca 0x134c0af85a08f03 0x18bc05682c48b43))) (q (q (w 0x6443fe48578d96 0x1034372486f8092 0x243a438c2250452 0xd44300408b8116) (w 0x220e12188da90f7 0x1c5228ec4ad0a39 0x11d417e80e981d2 0x249440786ee910f)) (q (w 0x1aa44a88740917b 0xe543ce81fb007a 0x16862d081eb0f92 0x16840f580f10fd9) (w 0x175c0f485e88b43 0x4a3a0c5a1036a 0x5ac21040138f92 0x171c23983a90e42))))))) (q (q (q (q (q (q (w 0x1c74500849d0bb6 0xefc1eb803d06b2 0x10744808a03077a 0x77c0f485e90212) (w 0x16840da81a90f92 0xf20dac1eb0e82 0x107450081df89be 0x2642210c1e903ce)) (q (w 0x4820dac1b501e2 0x134c261889709a6 0x16861c087168243 0x4840f483bf1349) (w 0x61407b819c8e83 0x25fa090c1210e82 0x1c641ca870b0f3a 0x6d436b86630f92))) (q (q (w 0xe5419047418242 0xe543644321836a 0x1b24466862e8d93 0xc841cf85890eba) (w 0x1d043e486d906ea 0xc860da87ab0242 0xe543cf81fb0bfd 0xc409087410f92)) (q (w 0xc860da87ab0642 0x1f2436580310a6d 0x2112364c1b50242 0x1b223a0ca2905ba) (w 0x624190812103f6 0x4c3d5412183d6 0xbb2009c1b50242 0x25ac23384c7055e)))) (q (q (q (w 0x134c1cb8013088e 0x7a40ef841c8027 0x6d409087ab0026 0x209c01e401383d6) (w 0x6d409087ab0026 0x13a2009c1e703d6 0xb02090c56b0182 0x1e840cf41df85c2)) (q (w 0x222a170c1370846 0xbcc3fe4321815a 0x95c0ce87f502d2 0x245403d441d80e2) (w 0xc43658637083a 0x167c11e81d1099a 0xcca20ec8bb05ae 0x1ea364c351015a))) (q (q (w 0x15b436487ed8086 0x13343a983a10b0a 0x8f431788bb05ae 0x1b26018859f03a2) (w 0x161417e856d0669 0x23ec51783770742 0x207c4fb80b500f6 0x1c426680a3004e)) (q (w 0x67a445c1d1047a 0x1fec06e89f70052 0xe5c038888b01f2 0x107445d82d70b3e) (w 0x167e3bf819c883b 0x27da20ec41d0d91 0x16e2364c0711156 0xe5c3648009004e))))) (q (q (q (q (w 0x1c6a2dcc0ed00e2 0xe3432b86370642 0x12ac4ba81fb047a 0x3c21f80a30116) (w 0x2d403d807101da 0xe3613e85b903a2 0x1fec06e806f13ed 0x1c41cb838d01f2)) (q (w 0x19c441d88a280df 0x1b2a1c6c0310526 0x16e601880cd0e96 0xe34338802912e9) (w 0x674026819f0062 0xf4c234438d80e2 0xb5c17382d30daa 0x133401888568d93))) (q (q (w 0x16e43fe80b500f6 0xe34306864f0d92 0x107413e806f033e 0x744018839700e2) (w 0x744255841a80df 0x1ec2ae86ee871b 0x1b1c1c689df0086 0x7442b886330062)) (q (w 0x3b4449878a871b 0x106e25689c701de 0x1bf220ec0310d8e 0x1be432987330aee) (w 0x74437d876708f2 0x12ac44c457793d2 0x1a2420e85770b73 0xe3437d89e90ece)))) (q (q (q (w 0x184401886c70ae2 0x21841ef8270871b 0x242220ec4cd0dfa 0x73c3de84c506de) (w 0x53424f8a0d0bca 0x1b1c25584cd07be 0x11e429845778062 0x11a416b82f10ece)) (q (w 0x20cc20e84ab0aee 0x18cc32986fb13d2 0xe3401886c703a2 0x2b41c086ee883b) (w 0x277c021807b108a 0x18cc266841d0182 0x1b1c324838d03a2 0x872037c03100de))) (q (q (w 0x1a741a883210f2a 0x10c06680ef00f6 0x192c3158397059a 0x87c0e880310d2a) (w 0x87610f86990d56 0x18ac1a880430511 0xc447286948513 0x87c0378699043a)) (q (w 0x334182864a80df 0xc162668702843b 0x1bc3498699072e 0xe36266803c8643) (w 0x1bc01882cd0d59 0x1aca166c321071a 0x193435c88d310fe 0x274c07780ed0d6a)))))) (q (q (q (q (q (w 0x1ac431682cd019a 0xc4190838d0d5a 0x1ffc48342cd80de 0x13341a882fd0702) (w 0x2d440f866c8643 0x1ec49a89d30ffa 0x6243dc86b90642 0x1ad425586c306ea)) (q (w 0x1ac41cb82cd09aa 0x18b403780310d5a 0xe5c182806f80de 0x1b1c06e8384860b) (w 0xc14166806f0062 0x22c445a8a0c8643 0xc8407c84d3104a 0xc14363806f059a))) (q (q (w 0x65c10443218062 0xc1401886c7059a 0x1b1c06e81bb03ca 0x19dc0378031060a) (w 0xb34182832100d6 0x1fec0ec85128377 0x6240dd80090fe2 0xc418286c7059a)) (q (w 0xc440c86c68377 0x2e405986770fe2 0xb340c4806f0376 0x1bc0dd81e3060a) (w 0xb5415482d280df 0x2e611e88108167 0x6ee0f588270e05 0x76638181eb0f91)))) (q (q (q (w 0x18820f1c7c900fd 0x30421042a989be 0x2e2166c1bb03b2 0x22cc16a870b0f3a) (w 0x10402681868173 0x1c6406a83770172 0xbac26f86d70cc6 0x22bc1f582e902f2)) (q (w 0x46c08a811d088e 0xae4060807f059a 0xf2020c1bb03b2 0x1bc00b80410242) (w 0x484381403d8376 0xb241ee40418376 0xfac09b83ab033e 0x1f543e488af0ea2))) (q (q (w 0x79c0f581e900fe 0x6ec01e80410be6 0x6d43f5403d8026 0xf40da81d9007a) (w 0x10608d8418807b 0x3e205cc34f073d 0xefc09d417980da 0x6d61b7839e8277)) (q (w 0x1f3a0ddc4ab0989 0x12b41e241d98952 0xb360b3851c83d3 0x146a175c97700dd) (w 0xe5c241430589b6 0xe1610f878c8643 0x23fa1c6c4e11251 0xe5c0bc43c589b6))))) (q (q (q (q (w 0xfae433806e82f3 0x1ba20cc8a500dd 0x1d94037441d9016 0x5c626d81708843) (w 0x2332098c1150261 0x2244037448389ae 0x146e440806e8a27 0x1fca04ac0950685)) (q (w 0x137c138434389b2 0x13662be88c884e3 0x133a000c0030001 0xe5c219400382d6) (w 0xa2614480168867 0xa721b1c4dd06c5 0x23404a429d843e 0x25626b85f6811b))) (q (q (w 0x239a267c4e10f6d 0x46c49c44d78952 0x6002800089bb 0x6d2001c4ab0005) (w 0x265c23440058b0a 0x147623c81ba836b 0x954004878507f9 0x9564fd89f90f42)) (q (w 0xff620885af0329 0x13243d782530925 0x22bc223813705c2 0xadc157887884a7) (w 0x12f403f8827007a 0x198a170c4d303c6 0x124e2ad880d0bf6 0xa1426f881b0c41)))) (q (q (q (w 0xadc24981030a63 0x1f52081c28509be 0x4c417081e704a6 0x268436b8103002e) (w 0xeac1de84df0e32 0x136c41384a90506 0x78c3f584cd09c2 0xf415b84d300fe)) (q (w 0xdaa009c01309aa 0x175c100403d8bb2 0x4c64d583dc80ff 0x1982009c1eb0025) (w 0x16ec51741e389c2 0x17fa0f3c775140e 0x205a0f5c7751442 0x806279885d110e))) (q (q (w 0xd4450383750c6d 0x94e193832f0742 0x4f2170c3e90bd1 0x20fc38d413d900a) (w 0x275409084db07d3 0x156e00c84e28927 0xf322bbc9c1057d 0x8f43af45d9847a)) (q (w 0x17a616882d304fa 0x1b522fbc01300f5 0xbf4339461185ba 0xf6030803c8ce7) (w 0x1492344c285057d 0xa6c11645258856 0xc2e047830a8d2b 0x1a6630e81510c29)))))))) (q (q (q (q (q (q (q (w 0x1312205c40b10d5 0xf3a359c4d3039e 0xfd2096c249025a 0x17fc3ba89b506ee) (w 0xd6447c86208493 0x18043d485ff05ae 0x5f40c5815c87eb 0x22b400c80d301a2)) (q (w 0x170401f87d30822 0x162c40385790b5a 0x15c4215893d0b0a 0xdf415b860f0c3e) (w 0x144433f415d850a 0xaec1aa83590ef6 0x17fc26882d905b6 0x114c1fa861b0f52))) (q (q (w 0x7d430b860f02ba 0x5f6300837d09b6 0x184c16183950e9d 0x1dc41a483510ac2) (w 0xbd4306817d0bfe 0xdf426d83670bf6 0x136c4158601050a 0x574403868882fb)) (q (w 0x15c449e826b0b0a 0x5761be82b70c3e 0xfc00c84b700c5 0x3442c28807057e) (w 0xa143a583a101a6 0xd9c01c840c80c7 0x161c2bc85ad0fc6 0x184a01cc2850b0a)))) (q (q (q (w 0xe41cf83510086 0x18c16b84670852 0x182c0be821f0c02 0x136c302860f0026) (w 0xcc201cc15d06fa 0x18e2b687d707ce 0x5763d982b111f1 0x5f636983a90da1)) (q (w 0x1dd20c5c1570709 0xf7c4b942bb85be 0x1c3c2388700857f 0x1daa16cc3b90766) (w 0x15cc19842018402 0x137c26d89a085b7 0xf5c0a684048663 0xee617e84f88767))) (q (q (w 0xf9e05d883513f5 0xfd64f1810903b9 0x27ec4be802511a5 0x1fe4088402593f2) (w 0x101607787a112fa 0x9c4c1820303c9 0x26ac09884230016 0x1534244810c8263)) (q (w 0x1eaa086c3e307ca 0x120429f41e5942e 0x34447883e5813a 0xbac11f82f71386) (w 0x19ac35b858706a2 0xa1c13f864d0c5a 0x87c03082c102c2 0x7ec1d08585100e))))) (q (q (q (q (w 0x1bc18f82df099a 0xf920b0c0130962 0x7dc06888f106aa 0xb7c3c88241071e) (w 0x5844ae807a83ef 0x87c03080e1095a 0xe842c28807056e 0x7ec037831f05be)) (q (w 0x4c0f284b1099a 0x13c217853c82c3 0x127424388ef109e 0xa6c427404f899a) (w 0xd2402786a91312 0xbd407c833f0146 0x34c0688057047a 0x1a2401f8367019a))) (q (q (w 0x259c35282850fa6 0x1644283858b0f22 0x7942c28579100e 0x199c34b869f0d42) (w 0x58431583950c96 0xb7c1d085890eba 0x13340fd806f063e 0x21da120c4b10026)) (q (w 0x8f407c80bb0756 0x1a2401f80cd00ae 0x15e440386a50fa6 0xb7c1d083950b0a) (w 0x13340fd806f063e 0x1ec12086a30962 0xe544b381610026 0x157400981e500f6)))) (q (q (q (w 0xb7c0b086930c56 0x1bc25881fb063e 0x2b418e41618026 0xbf4317824186a2) (w 0x4c01882eb8d5a 0xbde0b0841b06ea 0x1aec31e88170481 0x1fb41ba801305ee)) (q (w 0x2ec4c542f78026 0x5b4338431d872a 0xc4153831d033a 0x24c454416d8026) (w 0xe5403782b701f2 0x18ba049c0b50016 0x201c2bc82c103ee 0x22341d085850b0e))) (q (q (w 0x1b343378375099a 0x193c03782df0062 0x5b404980570c1a 0xbdc1e181610062) (w 0x28b405689308127 0xb7c26680310c5e 0x90c01886ad06ea 0x1bc17b809300f6)) (q (w 0x24e018860d0026 0x24c3c380650529 0x1bc15b82f70786 0x10c0c8409382c2) (w 0x7de2ac84ca82db 0xe20b7c16f0c5d 0x1b442cc864f05be 0xf7c2fe86d507e6)))))) (q (q (q (q (q (w 0x24c369806f099a 0x28b41ba801300f6 0x1a9a14ac0430062 0xadc23281850eb2) (w 0x23da153c01300de 0x161436885ad138a 0x24c41cd8599047a 0xa5415386d505ba)) (q (w 0xf1c0568375145a 0x10c0f7807b0c5e 0x1ab40b084cd03e2 0x24c36982850026) (w 0x1ab214ac06f0062 0x1b5c021807b02de 0x5be14a80130062 0x16c052809d0a89))) (q (q (w 0xfb403c80c90196 0x16e1da8001005a 0x5fa03cc0431095 0x21406d8147042e) (w 0x117425c8019006a 0xd9c47488710822 0x1f8c01f86890fa6 0x201c2bc85ad0b82)) (q (w 0xc42c2858b0b0e 0x24c0b08189099a 0xadc229857103f6 0x1bc14283b50962) (w 0x36e49e80358856 0x7ec049806f00f2 0x10ac1c1417f8962 0xa56258806f03f6)))) (q (q (q (w 0x1e60bf809300f2 0x18fc1d080350529 0x15c40fd8093099a 0x12c403782b708a6) (w 0x138c05489a8806b 0x7ec06d806e8153 0x34c2ad40db8962 0x16342c78089010a)) (q (w 0x21603784cd0e96 0x9a432d805f0601 0xed4229830f0a9a 0x34407180a88113) (w 0x9fc14380891386 0x51c27584f1010a 0x74c25a8219042e 0x114c2b884cd04f2))) (q (q (w 0xd403c806f056e 0x1b9434286bd076a 0x161440385910a0e 0x197c48685870fc6) (w 0x7ec04980db0c3a 0x4d2042c4b10026 0x9bc1f7402b8056 0x5c4065810d090e)) (q (w 0x169c27586690136 0x139c27184ed09de 0x9bc4a34089876a 0xda410b80c505f6) (w 0x3440288099014a 0x1a1435e803500f2 0x164428585070dca 0x197c48685850af2))))) (q (q (q (q (w 0x7ec04980db0c3a 0x26604284b10026 0x1bc14380d30e95 0x1e404c80888153) (w 0x10dc28386e50d0a 0x21422a802b086a 0x7ec48685910a06 0x197c05480350c3a)) (q (w 0x114c2b8809301b6 0x16c258806f056e 0x141c042843508aa 0x187448685910a06) (w 0x1af434286e50cbe 0x15c40fd809301b6 0x4c03782b708a6 0xae01a80790962))) (q (q (w 0x13ac334809b00ed 0x442780a509c6 0x10d40d385070a16 0x2a44018591086e) (w 0x197c30e890d028a 0x1af434286e50e3e 0xd403c802b052a 0x1bc15b84530ae2)) (q (w 0x12c400981fb0126 0x213c05687ec8003 0xae009871f0c3a 0x1e9c41481c30019) (w 0x10442ee88610862 0x17cc0ce814f02be 0x5bc04981610962 0x1ea01ac06f050a)))) (q (q (q (w 0x28c05680f9072a 0x10c4275828100b7 0xd4391866904f2 0x6406680d109c6) (w 0xfc34487d300ae 0x24c03780a90056 0x141c00084b103f6 0x16b42bc88070b22)) (q (w 0x1de00983c50b0a 0x24c03780390c39 0x6402880348073 0x384334803f00ae) (w 0x88435b86bf0d7a 0x142c40385ad00ee 0xadc1e285910b0a 0x7ec04981610312))) (q (q (w 0xb7c05480010962 0xd6009806f0072 0x14600983510fd9 0x138c275866901d5) (w 0x14f406880190872 0x14c3a5858d0a26 0x2a401a822b04fe 0xe842c8850b0b16)) (q (w 0xe416f8051099a 0xd625881fb00de 0x3f408085dd0d09 0x88c01f86e480a7) (w 0x16b4029803500ef 0xb7c1d08585100e 0x24c03784cd0072 0x197a01ac4b103f6))))))) (q (q (q (w 0x191c32886030066 0x143c02d80c88067 0x6406680d1000e 0xfc34487d300ae) (w 0x167a003c10b00de 0x9fc39c851300ae 0x1af4390802b0842 0xb40858189000e)) (q (w 0x141c01880330152 0x16142bc88070b22 0x7ec03782df0742 0x201c03b8013099a) (w 0xb7c1d080510b0a 0xc40198039006a 0x24c0b0806f099a 0x66258816f03f6))) (q (w 0x190c021879f04e1 0x189420c80570b3e 0x6431d863f0c02 0x660b7809302c2) (w 0x7cc23c82771225 0x46c08a84b505da 0x11a443084290562 0xae00984b108ca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,68727060783167),(1,76473413554704207276531883),(2,226514227429464),(3,142352918340652479970592525546378556224551754340175363535515238408),(6,8412526041763293757582),(8,1026919682631073931),(9,183),(10,80273610948624),(11,11677450286),(12,68726456803391),(15,122060220260487),(18,571997215260460429914624344232),(21,940907276271641965199019188316),(23,3122240455364267479428002121139292534730833937),(24,516155),(25,70726883228319875164749852),(27,130305953980587),(28,562999985428471824),(29,262473514573408822846990909467),(30,227808473242741080244338507793),(31,12322906976431257542726),(32,1139513522277163178),(33,1761343),(35,8634076139976448901318),(39,787471249359660990315289224793952498998744094305150548066316122747700291190210566),(40,5973205017),(41,1630431714076123171),(45,6715308475241908609047),(49,124825907809688310449102870),(52,113812004266123),(55,639039),(61,14362787926),(63,1139513522142937256),(65,122056126677007),(67,111838108835818465202454612),(69,137451504066707),(70,8486475169636828995731),(72,127558852821031),(73,129201005617215),(74,563016481123303486),(79,16980304059),(84,409871550783922187),(85,761872),(89,999912930488664206),(91,64986515114354248252702858),(92,1585337445699518551),(95,1540279456911474758),(96,16980582641),(97,891425031574052344718489354278),(103,139104396075216),(115,2434136767347830231678982132613144),(116,13651644520636460253234),(129,74958160558013219105890351),(130,94018043199622),(131,98416089710726),(132,124806650757288),(135,92918531571846),(136,95117554827398),(137,99515601338502),(144,132504976629838),(147,13208413748962376736809),(150,13208332681419566800903),(151,10847144907794660253702),(152,75868618540463616762929318),(157,130304208887976),(158,623994626214580098034163835014),(159,138546787082267),(160,1035927981128999046),(168,38689611206323248063561770),(170,2048207),(174,136905372786893),(176,95665900970047),(182,100065692704831),(183,102262970736703),(185,1053944579064430763),(186,1053937981860438154),(187,1053944578930204810),(188,113809789468807),(190,1053968769124950074),(193,4237315833064222388369022851401518292576829506),(197,91277847448039477437923375),(198,2434166483349566530422012729810991),(199,12322934006825852985414),(200,117659959222411),(210,1080990361251618863),(214,9335174029561080512725),(217,4722776358820086259734),(218,1085495068847669455),(219,1085489569880154254),(221,139104597278907),(222,102266796671155),(223,100067639189650),(224,102814740168732),(226,103370020585549730922618902),(236,139104597450987),(238,1121528813870399654),(239,12322933991431280402446),(240,999917324843294803),(241,16107184156),(242,102266796621887),(243,1135024762432127038),(244,1058470170803527855),(245,1135020364385681470),(251,101252260268172000826359825),(252,1414163272303001642),(253,2064477),(254,576493741612023834),(255,1414162721943142426),(256,70730646526254242930868274),(261,9224425981983864504492),(264,1058448728716075162),(269,968374536943911051),(270,52593992053775169502044206),(278,14794739153262386675778),(281,138555176919241),(288,3394592767814343778329),(291,119305400967230),(292,113258288316478),(293,16174096465),(294,846849518089044367295929499720),(295,827042477460455760500823244872),(296,127007553347719),(297,1585405615890161744),(298,4685801187413950132322926469759150),(300,1040455772629491847),(302,999913480378474635),(309,4169446095851568455709),(313,69521425950597084236365958),(314,616567892525618061064776859854),(317,72544146395566073649102998),(321,139105067213032),(324,100067235799086),(325,9298276038364058402988),(326,262473514573395310948597170186),(327,999895334879584279),(328,69521425950599287017750671),(331,1540348726412509251),(334,4722830383870988599310),(335,1630361895557636173),(337,9150639005139001679915),(338,13318999609771288756258),(340,16644055056),(343,16175046861),(345,9335151511563211858092),(348,16980467934),(349,576509136117153809),(350,194071587602482),(351,1612416773058781282),(352,1504246261309030414),(353,1504245711217672206),(354,4722776358269860651030),(355,1085495067438309519),(358,1085496717980688557),(359,114363102478534),(364,24832032869),(365,1932092624492707862),(368,76473782489603823409397928),(370,126450682781723),(373,56221765641304286236762170),(375,8670996634326321660046),(376,14295900366),(377,118207634554970),(383,16174940265),(385,12470404365078758055954),(386,193522435817501),(388,118211392749703),(389,14363025559),(390,1035926881885814886),(394,127243722573444371188432916),(395,1053944579131539622),(396,170428262178854),(397,138554908500148),(398,118209983398023),(399,100067235586064),(400,113809789468811),(401,139105000063185),(402,819723857564254262),(407,193522637144144),(408,128651518410858),(409,1540279456911376406),(410,1540278906820018198),(413,6899902037667010003095),(417,4612208498113751253054),(429,138555109081181),(432,16711983318),(433,544997684231733310),(434,80273610948701),(435,1558296054712647754),(436,1558296054712647706),(437,1558296054712582170),(438,1558295504352788506),(445,8892384607900559597766),(448,4722780864069048655894),(450,11142297321521979711530),(451,940939013525417482114432458781),(452,12987642871350889021527),(453,508957341333971006),(454,193521630543889),(456,12322888959833657188366),(462,193520221225040),(463,193522637176920),(464,193522637176912),(465,193521630511121),(466,72544183253020475710341318),(467,8191196638075767971982),(469,1917155),(470,1884387),(471,9150639030979739902090),(472,9150548929847785488473),(473,1117024664487215270),(476,38991215386357805946953750),(482,193522435842136),(483,6863008549519725232191),(485,170428262178838),(488,1049465722005479566),(489,128106460790951),(492,15235244207),(493,1558295504352665629),(499,69823804979453883109793931),(500,1135035757279961163),(501,3948013093976497405969),(504,13282196226605859799080),(506,75264524642111064458494120),(508,8560329705974532849870),(509,114907555758142),(510,267427389981714202635886968846),(512,1121528814138876077),(513,1117020816129196200),(514,38386042752560261058444694687237423247),(517,916107971194555370574140858411),(524,3948013093976497332238),(525,1058472918575865919),(526,396355254343573518),(527,9224435015574619824334),(529,8523413693231168536710),(531,1053969871657287846),(534,932341339932147846),(537,129206576603275),(541,277331515939597768003812868140),(542,1130522268155568263),(543,71031291772857638706069642),(548,138546049163345),(549,999917878962151559),(550,1135039063399415980),(551,1080994218401956011),(552,1135037413930401964),(556,2048155),(559,75264524642109967430238414),(565,623997044324487282064853745838),(566,112443752373287389384835154),(575,16616688722534109170631126697411428358),(577,1693422187488927769),(578,12765561280206010277917),(581,13724936103172250435636),(584,1080977172481056822),(585,1135035762783297611),(586,118211392782471),(588,1693423836756484184),(605,136905372827865),(608,8228058599376661692494),(615,62128313196606),(616,28455206974),(619,139104396075217),(620,76171514195260714266558664),(622,1139547057717428397),(625,14351864145614343323654),(626,27717009470),(627,14499438098204019736582),(628,138552290582606),(633,576524529481269298),(634,127008962691278),(635,118210855911559),(637,3547451),(638,9187577558973267247304),(639,104581381609634144050708506),(640,4722848401019082522671),(642,3514649),(643,3547417),(644,5387070839944347246607),(646,14499591230488700059682),(651,1693419988130340967),(652,139104060407995),(653,3800425643785501270038),(654,139102986395765),(655,131955220496465),(656,3547439),(657,9335178538109181444277),(658,13577366650333239771216),(660,1121528810581229622),(663,3547447),(664,100954456103905277936001038),(665,3416379),(667,1116963082506813502),(669,127008962429102),(672,576493741612089370),(673,127007485976711),(675,28992077886),(676,3187015),(677,1810633),(679,1040445325121503367),(680,38689426666823268199686206),(681,1540278906819895321),(682,13651113082135461191735),(683,1035908187906162790),(686,3394610784962773180441),(687,3481935),(688,3514703),(689,3187027),(691,1080962878159519856),(692,80273610948636),(693,136353267327054),(694,3383639),(696,16107814993),(697,3514711),(699,1634850650502807566),(700,3383643),(701,8633913996085943459883),(702,16711983320),(703,13356528204426441932842),(704,3514715),(705,1053922586415644778),(713,68725584363582),(714,113255738122257),(715,1585405623944200320),(717,139104597401773),(718,3449191),(719,1121521664091611278),(720,72540272047814361834250262),(724,1026919682631098536),(725,4722780864069048655898),(726,3383659),(727,2973999),(729,127008761045127),(732,9261193369337891561550),(733,68724845953053),(735,100067235807295),(736,3481969),(737,1135044011470029001),(739,3383667),(740,1657386792527921231),(741,3449203),(746,13761568335255637671942),(747,16980418747),(748,1612398074985766950),(750,13355924648408021327914),(751,136351656386614),(752,1126029664986718347),(753,4722830383871055749134),(755,11585118278274758623261),(756,549708249222920411018779361367),(758,1116991675178483841),(759,16644055130),(761,1974501),(762,16174129257),(763,1753174),(764,28186771518),(765,1558295503815794717),(767,70374918914110),(771,1035927973007777808),(772,11745288327),(776,1080966170586767418),(780,31133086873890276648337425),(788,80273610948632),(804,15772115119),(822,819735405792378934),(824,837749804301860922),(825,38690090862201561695051801),(826,8855473083357954695207),(827,927821796849270862),(828,9224425981983596052627),(829,963869287847886934),(832,11142315338119512449038),(833,1914089222441812010),(835,262474119589653374185372729350),(837,1053937981860438159),(838,139105000104109),(839,1585335795895197713),(840,1135006073687965820),(842,14795212040019890470978),(844,70726883300370870991929360),(845,856721610538433558381347954714),(857,139103187992757),(880,8523413693231168536719),(888,128655344132265),(918,138555109974133),(926,4722780864068645797914),(928,1080981572138246225),(929,1504246261309063238),(930,1504264403250921542),(931,196819561537571),(932,125359158403281),(934,13024536359490523168831),(937,12483010618),(938,2941231),(939,136354877718617),(940,11745443855),(941,136355548889177),(942,3449209),(944,68727597629502),(945,576494840855281686),(948,576527280542253118),(949,27918336062),(950,576510785451679773),(951,1135035756072116315),(952,28723642430),(953,138555109113945),(954,70374650413118),(955,2892091),(956,131956831207505),(957,3481959),(958,4722848424659320815654),(959,1121521664091611307),(960,576493191587774490),(961,8523422700980246069390),(963,129205167054990),(964,4612194984016132833342),(967,16107044957),(969,76171514199766513991082155),(971,100953275899619970961244239),(972,136903627759817),(973,8523238031401466052671),(974,16644751449),(977,27717009467),(978,576524530555174974),(980,70374918848574),(981,12483674158),(982,102266795933759),(984,1139548161054187691),(985,136905372827879),(986,68725651472446),(989,126456052441258),(990,3514721),(991,3449143),(992,2892123),(993,11621863147636018077725),(994,1585403422101733468),(995,1134987379708313724),(996,16913465473),(997,12987642871350889021531),(998,78621121822766),(1000,3481903),(1001,12765628834750780792858),(1002,1026919682832433320),(1003,3383607),(1004,3449175),(1005,576493741612130330),(1006,1139548160047874252),(1007,69521425955103986492752072),(1008,2892119),(1009,3416445),(1010,13892968618),(1011,14315123807345938333762),(1012,16980590821),(1013,16980361403),(1015,139100771664026),(1018,102814740168794),(1019,129205167055014),(1020,999895334879674507),(1021,999901933358727307),(1022,113811198787734),(1024,1116992769119412278),(1026,1135039612953878697),(1027,3383631),(1028,4722848421910810181674),(1030,3416411),(1031,12618608822715979259926),(1033,136351656714294),(1034,1040432130981970062),(1037,1504245711217238030),(1038,136354877939814),(1040,1396212103161274423),(1041,576527279736946750),(1043,16644964481),(1046,114852675792881974466011165),(1047,11745321099),(1048,1612347497450889254),(1049,16644489389),(1051,1135039612953395369),(1052,139100771729562),(1054,1035927975893524519),(1056,100616455241779),(1057,125908511481958),(1058,117661569327182),(1059,765655371523170319),(1060,6899902037667010003090),(1061,128657222615129),(1062,137451504312474),(1064,1035930177266040893),(1065,2170465435547780508135207559380998),(1066,8486443636193032790150),(1067,6862765304006381617207),(1068,206716307144729),(1069,1139547061005803700),(1070,3416435),(1071,1035927981598785704),(1072,1135039612953886892),(1073,136904499912876),(1074,1139543212648267963),(1076,1049465169229766826),(1078,1139547607473242282),(1079,7896138808737857364107),(1080,199027308986435),(1081,13208332681418425950255),(1082,1040450275608486038),(1085,5973401616),(1086,4722848400468722704410),(1089,12618036867212570648598),(1090,1666385743700254775),(1092,3481963),(1095,3416427),(1097,69822365953250156289835071),(1098,7932888164652555518086),(1101,8634076139426289926282),(1102,8191196638075767931022),(1103,136351924822074),(1104,14020088508102268911676),(1107,1135044011470176425),(1109,12550791307),(1112,1126002722925289626),(1113,1040449725315760270),(1115,1026942225639629000),(1116,1121528813870399686),(1117,114363102478511),(1118,12618608887587232473110),(1119,132506654998697),(1120,1139543212648358057),(1121,64080816882832104068661395),(1122,118210788769938),(1123,4722780864068981342234),(1125,13356528204426441973802),(1127,1558295504688332826),(1128,15827788350986566361114),(1130,9298212957725321977899),(1131,1135044010866049236),(1132,100953829351488370453856270),(1134,1130521717258764434),(1135,1139547611097522345),(1136,138554169442397),(1137,136905573990569),(1138,16980238523),(1141,1044962122311327951),(1142,562999986703908926),(1144,2028466290842674116885172300431366),(1145,22482518078),(1146,1040450275608510671),(1147,13356005721448725102666),(1148,136905372786896),(1149,4722762847470978908182),(1150,69823878608786598065922194),(1152,9298276004824792498293),(1153,1040449725517127830),(1154,12322906976431189925902),(1155,4722780864069048614938),(1160,1058467972115906699),(1163,576510785451704349),(1165,23690477630),(1166,1126002723395109034),(1167,116010692018355),(1168,69521425955105635693084872),(1170,1540281106246066198),(1171,13208413754460270772294),(1173,136904701657257),(1174,8560329705974331457736),(1176,38689020824942297481789462),(1179,13208350699117684908079),(1181,13208918154320001032239),(1182,193521630543951),(1183,1121528814205984976),(1184,7342380660919489773606),(1186,1666400588180938805),(1188,114852675792873177769017395),(1190,8634008580482332213386),(1191,203426093613138),(1193,1540281106246066246),(1194,75264524642109967228846280),(1196,132506923630765),(1197,203424885522482),(1198,2048215),(1199,14020088512500718198876),(1200,999917878961135687),(1201,999917878962192582),(1203,15772401851),(1205,16175169737),(1210,1053956125547159690),(1216,8560329705972183711912),(1218,130306155331784),(1220,1121521666105204940),(1227,1085492868750647503),(1229,114363102445710),(1230,819750795531894807),(1238,76473708756678421217968300),(1241,138552290541649),(1245,1666400589724794962),(1246,9335178535360402374837),(1247,1067481767030939814),(1252,129205167055002),(1254,8892389111497972039761),(1255,1139543209359564969),(1258,16913399937),(1259,1049465169229701254),(1260,8855491099955487432747),(1265,1026919682631073959),(1266,11744370703),(1268,136353266999374),(1270,16175112398),(1273,137451504320682),(1276,1040455773166624934),(1277,69823804979453883109982342),(1279,62128447168559),(1281,98967590600728),(1283,138552827412569),(1284,16643727388),(1285,16643735641),(1288,139100771729578),(1289,75264524642109965081100456),(1290,126451018653786),(1293,126450683027543),(1300,131955757547609),(1301,16106790940),(1302,117660227149882),(1303,14362026012),(1304,6040526935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c1f8802d000d 0x9a4273805b0b4e 0x15c02f80cd01a2 0x10641f5803f00a2) (w 0x1cdc35f8641050a 0x40b081890dce 0x162c0548019076a 0x15e440385910a0e)) (q (w 0x16b402985890eba 0xe416f83a10b0a 0x12c40fd80310066 0x1bc0498013099a) (w 0xe842c387e30056 0xc4019803905be 0x24c03782b7099a 0x641ef84b103f6))) (q (q (w 0x22e416482ec8003 0x217c0ce83ab0466 0xac4419811502be 0x4c232846910c2) (w 0x12c448d87ca800f 0x1f2445583af0002 0x217a00cc4b1000e 0x6445383f30efe)) (q (w 0x12c400385f30026 0x21bc1f383208033 0x1f941d783d1105e 0xc44063402b80e2) (w 0x1b418e402d805e 0xce1b785fe805f 0xb4a01ac3f30f25 0x33a01cc19f07a6)))) (q (q (q (w 0xe4234404f89ae 0xfcc16483d48073 0x275c163405191f2 0x1fdc3c381e90042) (w 0x14e0fb81de8043 0x16e32280010c6d 0x17e018862f0956 0x1de009883310c1)) (q (w 0xfa03cc9410689 0xdcc3f3408591e6 0x304320408986e2 0x24e26f84e10c86) (w 0x213204cc4db0c8a 0x67a04dc4ab01e2 0x26c3ea814901ee 0x26e2eb84ab09aa))) (q (q (w 0x4c04d815f0081 0x2a627086be8137 0x1ef404983510739 0x4c05481d70a5a) (w 0x3140568098818b 0x31600984cd0152 0x16fc1d082fd0579 0x15c44c080c50402)) (q (w 0x45441c81a902aa 0x11e41d5868d00f6 0x46c42d84a106de 0x59c3d881850a32) (w 0x12ac04d80130082 0x1fa020c4ab08b2 0x31602081ef03e2 0x5a063c4e10e2d))))) (q (q (q (q (w 0x4c34e8289043a 0x1c5c3c7855c8193 0x2b435f40cb8d7e 0x87c35d40cf8c82) (w 0x267428d40d18d46 0xc7c20e82df00c2 0x4c03780d10486 0x344049877481a3)) (q (w 0x4c03d80c50f3a 0x55431940db8136 0x12ac30080db05be 0xb7c0aa86b081b7) (w 0x182c3ba80130956 0x34406d80ad1026 0x26c03d80c50f3a 0x14bc0ed40db8026))) (q (q (w 0x4ac12183330aea 0x38e1b7851c81c3 0x15ac37d839f093a 0x1f5c3de85db11ca) (w 0x4ac07081db0a5a 0x3143ce80d1002e 0x36c04d801300f6 0x239415d86f481c3)) (q (w 0x344070881d0c36 0x4c03d80c50f3a 0xb7c47d40d18136 0x239435840e18486) (w 0x204c35d860b01c2 0x1ec3ce80db01a2 0xaca068c013018a 0x12ac10589ad0396)))) (q (q (q (w 0x204c1bb85fe81b7 0x200403786b50c9a 0x386009807b018a 0x23c404e847d0629) (w 0x91411f80a7065a 0x1ec35a8377058a 0xcbc2c486b70cd6 0x161440382c10d82)) (q (w 0x1614403881b065e 0x193440982df065e 0x18b4062807b1002 0x26c009869300c2) (w 0x137c197409d81c2 0x4c04e860a814f 0x38611e8426813b 0x75c29685730666))) (q (q (w 0x12ac460820b0352 0xce01982e081d7 0x137c33980e30701 0x6ea071c6630cae) (w 0x1da423c8063000a 0x412002c1b30e32 0x1fbc41c80670372 0xe5c12880cd0bd2)) (q (w 0xb7c406856b06d2 0x24942ae856f05ae 0x188438c837705fa 0x12031c0e309be) (w 0x38c03181b30b7e 0x6cc31b40058026 0x1ec00280930c4a 0x27406880130136)))))) (q (q (q (q (q (w 0x23ea002c0c50f3a 0x52407584cd01c2 0x22fc1fb88c105ae 0x26c03d800500fe) (w 0x34404e80130082 0x22fa002c0c50f3a 0x82a031c09307f6 0xce2eb84ab0066)) (q (w 0x83406685ab0c6d 0x21940ec836f0396 0x87c031807f0066 0x14056862b0126) (w 0x26c255807b0f3a 0x34400980c50082 0xd4c38c4005813a 0xcd417e80338c6e))) (q (q (w 0x2ac1cf40638666 0xe7c3c780938746 0x87c3b840e18f7a 0x326255820d0192) (w 0x33e067878f0b41 0x1a1a071c5bf0a6d 0x2bc313862501a6 0x154c48384770162)) (q (w 0x38c17e8925052e 0x1c62069c79d00f6 0x11d417e863710b2 0x34c1b781bb08f2) (w 0xf0c04985850ada 0x10406d840701a2 0x3842e785e50136 0x1e7441380cf013a)))) (q (q (q (w 0x4c03d8005018a 0x1ec07080c90352 0x1e7404e80130136 0x10600280c5104e) (w 0xa8c06084e113b1 0x1384198409d8f56 0x12ac291891c818b 0x27426d88d48193)) (q (w 0x6ac429409d8312 0x75c09281290362 0x1a42068c4cd03b6 0x32441340d389b6) (w 0x53c064c01313aa 0x136c39a40db813a 0x30426d86ea81c3 0x3ae26d872a81c7))) (q (q (w 0x30407580d10189 0xeac23540d181b6 0x42e26d86228203 0x4c40984db0a51) (w 0x49604f8040821b 0x3e2094c09d0f92 0x27ca09ac3950522 0x6d20a2c013040a)) (q (w 0xd0409a835d094a 0x17cc0f7891f0676 0xe541d5846b028a 0x2740a781890026) (w 0x4d606d81290182 0x68c27185a50185 0x1dec02b8193025a 0x14ac03e80f90fa2))))) (q (q (q (q (w 0x7bc0ea81bf0676 0x125c00984cd09a6 0x83c09581450352 0x51423580e10752) (w 0x114c0ac80fd0756 0x6240a780c5021a 0x30408580e3013a 0x4d403d80db0252)) (q (w 0x14bc068407d8026 0x38c38d89250aea 0x281c0868099015a 0x36c09480c1064e) (w 0x124c01e40c389b6 0x1f1c18484e91366 0x33406e80ed01be 0x30c03d810b0412))) (q (q (w 0x53c38d81fb0026 0x4a406084db013a 0x24da01ec07d01b6 0x1b0a03ec3850eaa) (w 0x19e204ec01309b6 0x6f426e81bf0956 0x62406081c90026 0x3461ca83408187)) (q (w 0x1fc04587b10946 0x247c255804110da 0x209c0f881bd037e 0x22e0e480130186) (w 0x754295877b1275 0x232c0d484cd0256 0x4ac0ea852b1112 0x275404e84cd01c2)))) (q (q (q (w 0x22c01e81a9018a 0x27540c480130202 0x1b5a045c08b0f92 0x136c36c40c389be) (w 0x3b60f787c881b7 0x16405280ff08fd 0x76c0ea805980ba 0x168c290852f032a)) (q (w 0x26403e89370346 0x4ac0bd810b01c6 0xfcc1ff80e101a6 0x31401e84cd07be) (w 0x3b404e80eb0f92 0x1f62bf80c480bb 0x76c0ea81a300b1 0x14842978385032a))) (q (q (w 0x38c04c807d0b6e 0x5ec09583a90216 0x7c423580d301c2 0x62400984cd0756) (w 0x27407580c5007a 0x16602e80ed0f92 0x82a02ec4db0cc9 0x2b41dc407d8956)) (q (w 0x1ec40980990f3a 0x1c9c0c640a58026 0x27ec40e84df0dd2 0x3142298189005e) (w 0x30440981f50242 0x3b61d5801300b2 0x30407680a50bdd 0x20cc10540ed80b2))))))) (q (q (q (q (q (q (w 0x4c07680c30956 0x164060808b0312 0x12ac346820a8117 0x3fe0a6846481db) (w 0xaa2080c32308cd 0x15dc208406180c2 0x6542d7840e821b 0x4a6266812b0752)) (q (w 0x30408682850bdd 0x4a440e88bf05ae 0xf407f842900c2 0x30440980c50116) (w 0x207207fc01300b2 0x204c062803d0252 0x43602c80c10026 0x16d4091856111b1))) (q (q (w 0x1334142841107fa 0x22c01e83ab0bde 0x43402c80c1018a 0x130c0e785ec821b) (w 0x17ba094c0c10d1a 0x4a425580c30206 0x18408684290182 0x16406080c501fe)) (q (w 0x53414140598116 0x22e27086d480c3 0x159a07fc0d5018d 0x1384398410389c2) (w 0x4a627086f8821b 0x129434d84e10f1d 0x28c095810d1302 0x16043df83cb0632)))) (q (q (q (w 0x3fc0ff85390a6a 0x6bc1ca80c703c6 0xf40c480130756 0x7fa096c05903e2) (w 0xf2c293853301fe 0x78c09ac0ad035e 0x22c096807b028b 0xf40098099024a)) (q (w 0x16400980a900b2 0x1644ea8059104e 0x1660f78102807b 0x1c6a096c4db0e35) (w 0x7bc06941498aba 0x53606080d383e2 0x4b40acc2fd0aa5 0x36c18c852d0ae6))) (q (q (w 0x4ac04c83ad059a 0x27422087b301c2 0x4b6060814d007a 0x23c01789110221) (w 0xf41c98345067e 0x134c1788962805f 0x1ec017803d083e 0x1dec1e6823d025a)) (q (w 0xb3406d83190a56 0x38409584a5075a 0x25643d9846707be 0x30404e814d0882) (w 0x2752017c03d0026 0x4b6017803d0572 0x4b202cc1f100b1 0x12140f1412d872a))))) (q (q (q (q (w 0xbf42aa85cf0b02 0x11e4263836f018e 0x12a4054859b0886 0x22c009807b007a) (w 0xbc4ea812d0082 0x30a017c02f00b2 0xe54052c041014a 0x1f2401e85ef0572)) (q (w 0xac178402f805e 0x73c26482af0476 0x119c2f9804f0026 0x184232896b0806) (w 0xbc00b88270202 0x40403081f3099a 0x292015c8270026 0xac25e85ef12ba))) (q (q (w 0x53c4238530807b 0x222414282a90822 0x11c29581210abe 0x17bc09183d30632) (w 0xa0c06189bf08c2 0xf426286b30376 0x13c06280131026 0x17b40e784450852)) (q (w 0xbc00b802b088e 0x273a015c827099a 0x5c413802b024a 0x322015c4cd005e) (w 0x1334017801702be 0x3bc3cb8128807b 0x2b4091807b0332 0x157c1e583190146)))) (q (q (q (w 0x2a42e885cd0a5e 0x5c3f280990026 0x442023c4cd005e 0x19407780f3012e) (w 0xbd408685b3033a 0x11c23984750752 0x11e424684a30142 0x5c3f285710236)) (q (w 0x2a40d784cd005e 0x2082023c0130182 0x4c05485d10a5e 0x304266802f002e) (w 0xcdc46140618056 0x3cc07b840506ba 0x6741fc83d501de 0x46c252819b10be))) (q (q (w 0xac00981f10fca 0x196266802f002e 0x160409a840b119d 0xd14296807b018e) (w 0xf4c07980f70632 0x3fc0cd819d0246 0x2640f180c50152 0x4c25380c100c2)) (q (w 0xac266802f002e 0xeac0de804700ca 0x30408d808b018a 0xe72023c02b0026) (w 0x14e445d87bd0ae2 0x1d242a581ff116e 0x128c26480ff06de 0x53c08e81e30692)))))) (q (q (q (q (q (w 0x5c0f8813b035e 0x2a408d84cd005e 0x186009802b0182 0xf2c05183770d35) (w 0x14e429a85810f7e 0xe5407f81ff018e 0x2640f1814500f6 0xac06080a9035e)) (q (w 0x11c0a780610026 0x16401580c10116 0x40a023c02b0182 0x11c2558523007a) (w 0xf601580c103e2 0xbc00b88630055 0xf425487e9099a 0x131c15580548057))) (q (q (w 0x110c0c385e1084a 0xf4254802b02c6 0xae266802f002e 0xac4ea403d8f92) (w 0x15611982ec808f 0xf4015815d11f2 0x4c02387e50f76 0x166266802f002e)) (q (w 0x11dc19482a10059 0x1d1c1e48413081e 0x1dec444850510ba 0x75c295852d0a4e) (w 0x3ac071814f015a 0x5ec085805d0132 0x36c0d7846507be 0x3841d4809d02be)))) (q (q (q (w 0x7c40f7813b0f66 0xac0698163018a 0x164266802f002e 0x11da016c03d008e) (w 0x1dec42e83c912c2 0x11941ef852b0a4e 0x2740af80db035e 0x4ec3d980e10752)) (q (w 0x58c06281f103de 0x1334017801701a6 0xb403d839500b2 0xac01e80470026) (w 0x67c011885480bb 0x7540518123068a 0x1ec1ca805d0796 0x27400981af005a))) (q (q (w 0x36c3d9896b08ce 0x4ec01580d302be 0x11c02c81f103de 0xf4266802f002e) (w 0xf40c284ba8047 0xac069802300b2 0x2522011c047007a 0x13942a0873d0bd6)) (q (w 0x5bc36c402b8046 0xbe01887ad005b 0x25543d984410755 0x11e1d586e0807b) (w 0x19da02cc0230ee1 0x8c197405d8a12 0x196011839e80c3 0x126a045c023093d))))) (q (q (q (q (w 0x8c25a40998046 0x296011845a813b 0x17fa054c0230741 0x8c3b140c38046) (w 0x31e0118930818b 0x151a064c02309c9 0x8c2fc40d38046 0x386011876a81b7)) (q (w 0xe1a071c02309a1 0x8c2a840eb8046 0x40601187a281ff 0x1df2081c0230ee9) (w 0x8c3d2410b8046 0x48601187a8821b 0x1db2094c0230a01 0x8c24c412d8046))) (q (q (w 0x51601185e2826b 0x7f20a6c0230305 0x8c1c041618046 0x5be011838882cf) (w 0x1f6a0b8c0230f89 0x8c2cb417f8046 0x63601188228307 0xa720ccc0231059)) (q (w 0x8c29b41a38046 0x6ae011873c834f 0x1e020d9c023118d 0x8c42b41b58046) (w 0x6ee01182c48373 0x5420dec0231011 0x8c05c41518046 0x70e01182528173)))) (q (q (q (w 0x7aa0e7c02303cd 0x8c27941d38046 0x77e011869883b3 0x21f20f1c0230491) (w 0x8c3b441e78046 0x7ae01182ba83d3 0x14a0fac023122d 0x8c03c40538046)) (q (w 0x216011808480f3 0x33a049c0230125 0xe541a240238046 0x7de0388782819f) (w 0x6d20fec7bf01b5 0xa446e4201829e 0x2c1ca84d5113a 0x20da102c06b0176))) (q (q (w 0x1924003420b822a 0x218c0af8868800f 0x85e2f9801307e6 0xebc064858502e1) (w 0x10c003821703f6 0xe543f588ab0c92 0x1fa40018838800f 0xe00384ab0fde)) (q (w 0x86635a80010d85 0x1c43fe80691129 0xdd4090421d840a 0x8ae0fd81208443) (w 0x1c00185710086 0x1c54000873a8007 0xe10e8002800f 0x41bc88d100b1)))))))) (q (q (q (q (q (q (q (w 0x4c082891c843b 0x8743e381130956 0x160c3fa81c1019a 0x37c21686770c92) (w 0xe00180dd040a 0xc62102c7c30bcd 0x1343f241fd83fa 0x8ce03888b3085a)) (q (w 0x8ee45981510d61 0x45c11d8141033d 0x45e35e80090852 0x45c03d83770365) (w 0x1ad4326803101aa 0x4dc09841178d5a 0x38c1d486828263 0x1bc37a86f70477))) (q (q (w 0x54450a840e847f 0x17da122c0e31112 0x16c43ec88830086 0x1243fc85dd0146) (w 0x5cc36586d102fa 0x105c0a784d302ee 0x220a124c031030a 0x1cd438685b10fb2)) (q (w 0x94e14280010822 0xd241ef88d70065 0x1f642ce880f0792 0x90c1d4840f0b62) (w 0x91412986ff0e26 0x282019c2350852 0x1ac0828097039a 0x28c07c868b008a)))) (q (q (q (w 0x8d402183070066 0x12ac103820308a2 0x10a426982450492 0x8fc0c28417029e) (w 0xce214814f082e 0x164c1a487df1241 0x1dbc04a409789a6 0x1c54255873b000e)) (q (w 0x1cec0038096812b 0x8d411780330e2a 0x105c0c284ab08a2 0x1c1c42580fe812f) (w 0x12ac0038715012e 0x1cbc214814f047e 0x220a04bc4170066 0x134c2fb8715051e))) (q (q (w 0x6140bb804902e6 0x1b4c01880590ae6 0x35432f40a1882e 0x1c5410d86bd036a) (w 0x5cc36980490142 0xcc397809702ee 0x105c0a78429047e 0x1ddc0544033830a)) (q (w 0x3541bb82df03fe 0xc438a865f03be 0x1b4c00986bd035e 0x1bdc0a784290956) (w 0x25439c4097882e 0x5a400983ab08d6 0x10a404b84af089a 0x25620b8033030a))))) (q (q (q (q (w 0x25e09b80b70261 0x2742f8875d0131 0x1ce41ef847b0ede 0x113439d803510c2) (w 0x1c5404a81770956 0x105c01981850852 0x5440b687f8812b 0x45a04ec6c70d96)) (q (w 0x11401b814f03fa 0xc420b818502e6 0x134c09188fd013a 0x2540a78429077e) (w 0xcc0098049001e 0x26fc20b818502e6 0xde20b818502e6 0x164022c7bd0305))) (q (q (w 0x11ac09e84230086 0x5a400480330756 0x105c01b84ab089a 0x434e4009830a) (w 0x2201bc6ab002e 0x11ec1f440098026 0x12625580990b72 0x12437d81510e31)) (q (w 0x38c3ae88890822 0x2540a7842901b6 0xcc43083df006a 0x240bb84ab089a) (w 0x120a024c185082e 0x162438d87190eba 0x1e740b780ad02ce 0x86403d805f03f6)))) (q (q (q (w 0xd404b80490086 0x5d42558203089a 0x105c019800902ee 0xb43654009830a) (w 0x1c40ba402d8062 0xba4156825d05a2 0x61420b84d308a2 0x118414140338012)) (q (w 0xcc255817704ba 0x240c2841709a6 0x12ac12e81768067 0xcc227844d0562) (w 0x134c20b81850012 0x12a425583168013 0x1ad40d780c48067 0x12625586cb0062))) (q (q (w 0x12202fc0a30026 0xca419584771082 0xd2411e83450bee 0x1c4c1d48363124e) (w 0x1c541d584d30766 0x2174071877b0e2e 0xc4254871901c2 0x12602f84ab0d96)) (q (w 0x1ad202fc3e11061 0x48c18c80958026 0xc4069852f0092 0x20a024c4ab0d96) (w 0x20e06680a309a6 0x79c04189ff0d01 0x25e01880d30a42 0x7e428682130cad)))))) (q (q (q (q (q (w 0x4bc0bd814f0a2a 0x19f40a180330336 0x34c27d81af0e1e 0xc400b81230786) (w 0x1852019c4ab0d96 0x134c07c87cd00a6 0x8f405180cd0106 0x175424540538e2e)) (q (w 0x11dc18781c70102 0x5fc204815b08e6 0xcc0528053036a 0xf5c1ee83df012e) (w 0xc640eb81230036 0x19f436f83ab0962 0x12424b87170e2a 0x1704069852f035e))) (q (q (w 0x12a4070885d01c6 0xce25586cb0062 0x9ec1e4832d0bed 0x14e05184d307be) (w 0x8f419683470bed 0x20e05182f509a6 0xc0c4c486950ac9 0x2b431b40978bee)) (q (w 0x20c1e483e3012e 0x5c3788053094e 0xc640eb883d0102 0x3a423b8479061e) (w 0x217401987130752 0x38c070852f0ef6 0x1c440e881af01a6 0x1c5c38a870f0dbe)))) (q (q (q (w 0x12ac36580310952 0x1ab2019c0950092 0x12636986d1126e 0x14e264836f0185) (w 0x1b1a040c7530185 0x79a041c6d5099e 0x3540d94095835e 0x2763ec80da812f)) (q (w 0x157c07140a1924a 0x2de3a98120814b 0x7ca08bc2fd03b1 0x45408d81d10182) (w 0x4540af885e825f 0x4c61ef8524822b 0x8aa09ec3250d85 0x4820a1c3970ae2))) (q (q (w 0x4ec0ce815183ca 0x7c426284c306de 0x5420adc0410026 0x4241d5818702c6) (w 0x12fc1bf892d056a 0xeaa0a8c36f0a96 0x6744c081090886 0x7c40a884c70276)) (q (w 0x123402080130942 0x7bc060857102b6 0xe5407b839709a6 0x1e741cb81e28213) (w 0x1d4c1754151872a 0x4240a880310f5a 0xe54009807b0082 0xe5c01781e28213))))) (q (q (q (q (w 0x3dc3cd41518026 0xe5c0a881e301ea 0x15c409040f58212 0x674017813b0f66) (w 0x7c40f7800d1162 0x3d41a4879d0afa 0xe54009839709a6 0x4240fd80f101ee)) (q (w 0xfd42e1803c801b 0x87c10c402f83e2 0x119413b8984807b 0x50c1f988f9005e) (w 0x14ec1cb839503de 0x4240068037007a 0x1e740f1402f8026 0x3401b803d005e))) (q (q (w 0xe5400983970212 0x1c6c3b08718801b 0x190a017c0ad0142 0x4f2050c6450ec2) (w 0x25a017c0a1005e 0x189431b862f06ee 0x2bc05888f0812f 0x2be2e580da8143)) (q (w 0x29a058c16b0755 0x1f0405440a78fc2 0x1ac09c81a081e3 0x3de40680e081eb) (w 0x192084ca2d0105 0x343f5413d8f7a 0x54600684d48287 0x233c2c182850ced)))) (q (q (q (w 0x3dc06680dd0fea 0x8f404e806281ef 0x18e15b806f12ea 0x2762a780b104b1) (w 0x218a058c1910ff5 0x2c403d806306c2 0x37407c843f0146 0x4c058809d085a)) (q (w 0x3e2031c071001a 0x276006889301ee 0x167c2ae83510e99 0x73c27a821900b6) (w 0x1ec2b881c303f6 0x1c6207bc0630026 0x7ec2f2808b02ce 0x1e7443083df008a))) (q (q (w 0x27405180f7006a 0x67c3c3819d0272 0x34058814300c6 0x822045c01300f6) (w 0x65c4f180ef0392 0xf6427a84230266 0x18e031808b00d6 0x1ae4aa845f0b85)) (q (w 0x22e0a18063006d 0x183403782df00c1 0x1f8c070409d8062 0x438840b19142) (w 0x3de110871081df 0x145a077c0ef0d21 0xdd438841338e5a 0x1f642a9863a8273))))))) (q (q (q (q (q (q (w 0xa0c01980db05fa 0x1ae41de867b0fd2 0x4c08e807f078e 0x63a0adc119023e) (w 0x210c1ea86f3047a 0x58e1de83bb0e3a 0x15f411e89270e51 0x14a0b3c23912c6)) (q (w 0x59c1a483bf0782 0x38c2af81630752 0x167401984a90e42 0x47403f83c701b6) (w 0x1c9408c811f0026 0x56c26983bd0506 0x14e11b82390fba 0x1c4403fc2470af9))) (q (q (w 0x14c3488013078e 0x56e08f811d0232 0xc340ad81330e51 0xeec18c812307ae) (w 0x176c02986b9077a 0x34c29786cf0202 0x47c009811d078e 0xb5c07b41338232)) (q (w 0xf1c099872508c6 0x1a4400983bf077a 0x47c08e811900a6 0xd0c03f890081ef) (w 0x41ba85f30e4a 0x3dc25687110e42 0x47408c80530d22 0x257c3904001823e)))) (q (q (q (w 0x1ca41d8839312ce 0x24f41a486f30afa 0x46402986910186 0x17ac2c2811f023a) (w 0x14c34883750192 0x1c4408f811d0232 0x14c077407f8e4a 0x1fc08f811d0232)) (q (w 0x1a4409c838a80ff 0x47c08e83c70e4a 0x1fc009811900a6 0x1352077c57d0692) (w 0xd8419380ef0982 0x408e8119023e 0xc64048871c81df 0x34c2ed852f0a2e))) (q (q (w 0x3bc394872d0202 0x1c9403f86cf078e 0x47408c83bb023e 0x14c00986b9077a) (w 0x552029c2b713da 0x602986f30002 0xce419e839312c5 0xcf418540538616)) (q (w 0x24605e830a80ff 0x1ad432683770719 0x12ba05ec6bf0c16 0x3be06081ef1092) (w 0x282207bc367034d 0x3dc0818a0b06ee 0x135416982d701de 0xadc03780590b02))))) (q (q (q (q (w 0x19c025804d074a 0xbd402982350532 0x9f40488397011e 0x1f1a025c30b067a) (w 0xa4c17988ed0572 0x1bc18580bb0096 0xe5c04782f5056e 0x3cc16a404b84fa)) (q (w 0x12e1cb804b00fe 0x160c026c12b0215 0xba029c66d0aae 0x4008402f807a) (w 0x1fe00089968023 0xbba047c0010b51 0x443140918002 0x3de000825481df))) (q (q (w 0x7da012c0010049 0xd40a040018002 0x40600980c1114e 0x46611382291375) (w 0x176c04c83df00ed 0x1bac23d81190b8e 0x101c24b800d0fd6 0x284c00c86de8133)) (q (w 0x101c40281d10756 0x26437480c10dd6 0x1eac0ab81bc8133 0x1b140188229044a) (w 0xb0c16586da8233 0x674214805708ce 0x1584447814f10e2 0x88c02c80e1037a)))) (q (q (q (w 0xc42038229044a 0x47604c86c50232 0x1ba41a780a7017d 0x67c01c810105ae) (w 0x89c11180710fca 0x12c43a40a783a2 0x2d4119404b91ea 0x150c05386dd0002)) (q (w 0x53c3ac82c28003 0x29e02c81bd0ac2 0x46408e80010db6 0x88c04c86c50062) (w 0x62038229044a 0x8a41128223014d 0x29e20080ee8133 0x2bc11382291109))) (q (q (w 0x54208cc031017f 0x1b9408c86c5095a 0x21a423440018002 0x74405f86c502d6) (w 0x2fc362411d8002 0x1b6c0528742823f 0xeb411282230042 0x74408e811f05ae)) (q (w 0x1dec07140218002 0x8434b812b079e 0x437182290446 0xf3c4f282c28043) (w 0x36c071859d0abe 0x29611482250446 0x18c405683510c31 0x1a5c00186dd0c1e)))))) (q (q (q (q (q (w 0xc4037821f0d8a 0x8600086e30042 0x18c4328837d0481 0xc04d86dd0dd6) (w 0x1b8c052811d844e 0xc404c40a58002 0x8437280a50d8a 0xf242fa840c8133)) (q (w 0x36c071859d1112 0x894111809900de 0x1b8c01086e50452 0x87c02640998002) (w 0x8437280990d2e 0x611180010dc6 0x88c071855f0e89 0x4373821f044a))) (q (q (w 0x23dc4b386e48043 0x8a411280e31112 0x1bac00086e7043e 0x13634b839711ca) (w 0x1a5c02680210db5 0x1a5c10f80be8043 0x1b12010c0210d8a 0x474010404d8232)) (q (w 0x16404cc0310d8a 0x3341b686de814b 0x2fe11382250422 0x222447b8a110dd5) (w 0x1b940de80e3029e 0x1b9c1148225017e 0x2942c080990002 0x2bc23b40018042)))) (q (q (q (w 0x89c11480010352 0x1aba000c04d0132 0x1f1a000c0010026 0x1cfa010c0bb016a) (w 0x1842c980c30892 0x21ea026c0c90b0a 0x1340e18a2905ce 0x147a026c0c90b0a)) (q (w 0x266061810306ee 0x18bc03d80ad0389 0xc4060889f0d5a 0x1f8404e40a58086) (w 0xc4060889f014a 0xa2a04ec02d0026 0x1924001883300c6 0x11a40ae805480c7))) (q (q (w 0x18c0778217022a 0x1bc15b809d0136 0xf401b40558026 0xf60098055006f) (w 0x1540f2809f0009 0x6e2002c03d0026 0x1403782b70ae2 0xc402086ad00f6)) (q (w 0xb4018c0430026 0x1c09883d4805b 0x171411e841b0756 0x52428d80c70e26) (w 0xd440dd80cb027a 0x86402d81fb015a 0xc40168571006e 0x1bc15b804300f6))))) (q (q (q (q (w 0x1c12002c0050026 0xb7c43d40079436 0xb600281cf03a6 0x34a018c00500b1) (w 0x140644037800a 0x10e1a88060807b 0x21202ac0050205 0x141cc808904ce)) (q (w 0x14062405b8002 0x1be00285ba80c7 0x812042c00501c1 0x14061409d85fa) (w 0x29600281b2813f 0x8a057c78f00c9 0x8e3848a290026 0x240c4fd82f512b5))) (q (q (w 0x2fc33a8318817f 0x14bc0d7800b002e 0x1afc070885d01a6 0x8040ce40bf800a) (w 0x2fc3fe8071019a 0x8e01180130d7e 0x161405fca29015d 0x8c05a80c38192)) (q (w 0xe540f04023800a 0x1c5c05f80af07b6 0x28a404c40bf8cc2 0x160405f4099800a) (w 0x1406480590b0a 0x8c3308099016a 0x3c00580728047 0x2d406e839501f2)))) (q (q (q (w 0x16601186d50006 0x1cc433a80790e6d 0x2bc1a4887512ce 0x744064858500b2) (w 0xc00b80b5072a 0x8e00280230daa 0x30c01180130d7d 0x140c94023800a)) (q (w 0x1e6002819480b3 0x75204cc00503b5 0x442940bf800a 0x31600288ec8187) (w 0x36a063c0050b25 0x1407140c9800a 0x34e000822c8197 0x3fa06dc0010fcd))) (q (q (w 0x1400b40e1800a 0x38e0028788802f 0x432077c0050215 0x1409040ff800a) (w 0x42e000843a8207 0x532086c0050f69 0x140c641158002 0x47600281a68233)) (q (w 0x39a08fc0050355 0x140e740e78002 0x4c600281d28243 0x7a2099c00503c5) (w 0x140f54139800a 0x52600281f4827b 0x222015c0050055 0x1402940018002))))))))) (q (q (q (q (q (q (q (q (w 0x226002810880a7 0x20a040c0050101 0x141104083800a 0x2c600280b08213) (w 0x8ea04bc005012d 0x1405b414d800a 0x136002804c816f 0x1a6a002c005022d)) (q (w 0xe4c07b411789a6 0x54616b810281ef 0x187430380ef0c35 0x1b0c10a816082ab) (w 0x56e2bd864d0d5a 0x18c018846f05b5 0x2fa031c0ad0272 0x11ec09c40bf8246))) (q (q (w 0x231209cc6d70db2 0x96c462415d847a 0x5260a4871482c3 0x1fac39d80190e29) (w 0xd4028819c8033 0x1541258118806b 0x27c1bb865e80a3 0x6425741198e2a)) (q (w 0x1ce41ca80c109aa 0xb740a4865e8033 0xd6400c87370dee 0x6608c884b0c7e) (w 0x4c21e81f10281 0x1354038819f0283 0xe5439c80190096 0x4641a4884b06b2)))) (q (q (q (w 0xeac07b40198c7e 0x64009804b06ba 0x1fac18c86d281ef 0x1af4397812b072a) (w 0x6400b80370a5e 0x26208cc01301ee 0xec06241638146 0x58c1a082f5023e)) (q (w 0x4241a4835506ae 0x46439d88e1018e 0x1c7c38a80370a5e 0x4ac1ca82b70c7e) (w 0x6400b80f70e5e 0x238200cc0130d7a 0x187417387370182 0x644258055013e))) (q (q (w 0x52416f861c8033 0x6600c86f70cbe 0xd6438a8377013d 0x18fc32f80190e72) (w 0xee1ca85f68033 0x114c1ca83970e81 0x40c1bb8624818f 0x28a2063c0c70c6e)) (q (w 0x281c26980c70d1a 0x6bc00240c7872a 0x1631b83950c6a 0x18b400280411459) (w 0x280c1ca879d03da 0x1e7423c848f018e 0x220a002c395140e 0x23c412183cd0036))))) (q (q (q (q (w 0xe5c0068633000e 0xd2c313863901ae 0xe5431a80a5069a 0x130c09d820e8037) (w 0xd9c00d8a2d109a 0x3342b985810b3a 0x134c05280310192 0x129c1ef88e3140e)) (q (w 0xbf41a4879d000a 0x6e1ca86350c6e 0x6a063c4d30989 0x281c00280c706de) (w 0x2844414005872a 0xe5c0068633000e 0xd341a586270c72 0x4c31683950c6a))) (q (q (w 0x1406280310ae6 0x18dc1ca863505fa 0x6e0af8016800b 0x1600283510075) (w 0x1ac435a80e10d75 0x2864e480168077 0x14070800d0c79 0xe5c31983950c6a)) (q (w 0x152400040c78c6e 0x15cc4a98265049a 0x6018809f00aa 0x32405687d91179) (w 0xe5c006803b8076 0xe54009807b000a 0x3ec03c4005818e 0x4d4393400d81fa)))) (q (q (q (w 0x2b600282b880f3 0x1722063c961007d 0x1b1a06bc3b5076e 0x6b44b140e18c22) (w 0x3ee1af85c281ef 0x248427e82f5129d 0xf1428f40fd800a 0xd4235411980c2)) (q (w 0xd606080130756 0xd040d6831b09f9 0x4d6002823103de 0x4ee002814109a9) (w 0x273209ac1630269 0xd2444f80a90276 0x2a600283c506ea 0x68a09dc8510e69))) (q (q (w 0x1d60ab818b00ea 0x181c33a868f0e69 0xbfc02441418256 0x1b6434786d48093) (w 0x20a0a4c6cb0c1a 0x4ac04c415f913e 0x59e01b852f0da2 0x7e002801f0639)) (q (w 0x11b20b4c00504e9 0x129c17a83df01c6 0x21a071c49702d2 0x38c23c80ff018e) (w 0x36c06985630ba6 0xc4c14f80fd04c6 0x20c070893d0692 0x158436686d502fa)))))) (q (q (q (q (q (w 0x3242e580310f7a 0x141938085111e 0x2162a4824e8107 0x1ad2040c89f0101) (w 0x4e2043c6c30212 0x24c05740c7913e 0x17dc1a880968127 0x1dcc2f3811c812f)) (q (w 0x188c2f38614815f 0x1cfc2f3871681a7 0x5240d780d305ce 0x40c3de84fb1456) (w 0x36e0fd8031006e 0x3861a4804b0ead 0xd44503809d0c6d 0x36a04ec1fb145e))) (q (q (w 0xdf40cc40e3815a 0x9f445d801681fb 0x3542fd82d7012a 0x2045058a09025a) (w 0x183207fc0310b02 0x47636a8753071a 0x1c4c32e87790259 0x13f423c84730752)) (q (w 0x3242e587990096 0x3fc08e81af012e 0xc43de80930692 0x112a025c0e30032) (w 0x9ac5054097800a 0x57c50489e90eb6 0x15c407180550032 0x4b4377411d8096)))) (q (q (q (w 0x12c2b886c70ca6 0x20e04180888273 0x28bc01f823d01ed 0xfe00283490cae) (w 0x11dc23c82f502d1 0x10c1d480e90bee 0xfc13586370e26 0x1ef42b08083035e)) (q (w 0xd2406485cb0062 0x15c405b403f80aa 0x10c1ab80848107 0x195c312828500b6) (w 0x40c01887bd0ac2 0xcc26a404380aa 0xf0c041804304d6 0x16f400c80d7007e))) (q (q (w 0x12c2b880e3007a 0x1e3c0028139023a 0x36c02585710206 0x2ba01fc04f0067) (w 0x6bc3b98a0906fa 0x192021c03709f6 0x12e01887bd03f6 0x10e01f80c70086)) (q (w 0xf7c067812b0bb1 0x2a425380b5002e 0x1b2c21984790ce2 0xdf416b8115012e) (w 0x1b44037835706aa 0x1b64317864f145a 0x1ef420384530d9a 0x167401e85eb0062))))) (q (q (q (q (w 0x45a027c3490192 0x16e38d813f0042 0x20e31280eb0c6d 0xbd406c828d0189) (w 0xb8c05a8341022e 0x196430186570ad2 0x6040854085800a 0x85407e82e303f2)) (q (w 0x20c1aa808501a6 0xb5c136843300b6 0x135404b81fb0206 0x160415b840708a6) (w 0x17ac01b84fb0062 0x16e0028349007a 0x6bc02d809d0bed 0xfc019804b009e))) (q (q (w 0x1c40cf404b8086 0x19140ac871a809f 0x5c1e5816680b7 0x7bc05180f30122) (w 0x4c42978349019e 0x7c12f81f1006e 0xfc019804301f6 0xb4422401f8096)) (q (w 0x7c2fb802d8262 0x24fa00fc03f0096 0x26040fd841502a2 0xfcc05381f109aa) (w 0x4c00f803f0086 0x20200fc0050066 0xe201fc0330182 0xe6002801300e2)))) (q (q (q (w 0x5c04a807505c9 0x18405582d70072 0x148401f80ff00ca 0x6401880370f7a) (w 0x10e00f80330182 0x15403a80510c41 0x5a025c0370a42 0xb5c02480518072)) (q (w 0x4c36c864f00de 0x100a024c0c90b3a 0x1c403b820b036e 0x12cc3b94061800a) (w 0xea4025814d08e6 0x4a40ab80c90b96 0x5c094813b035e 0x12e02481af00c2))) (q (q (w 0xa4090835d019d 0x40416b807f0c12 0x13e02787e50072 0x55c49b85f50299) (w 0x5c094813b00c3 0x1240d7804b009e 0x3242ce80330032 0x4f2021c01f0086)) (q (w 0x12630686c7113e 0x4bc18b81230631 0x30402480370a5e 0x12e021801f0066) (w 0x4a403080e50cb9 0x640258017012a 0x1ef40b880c90b3a 0x30402481af0062))))))) (q (q (q (q (q (q (w 0x126021801f0066 0x180c504813d0ca5 0x13e00282d48097 0x3e2030c00505a1) (w 0x144904075800a 0x1fe002896680ef 0x226a040c005074d 0x141bd4083800a)) (q (w 0x2260028272810b 0x2ca048c00504b9 0xb7c0374005800a 0x1b64306864f0d8e) (w 0x11dc17a8076812f 0x197451783a901f6 0x26cc08140778692 0x6d40fc821501ca))) (q (q (w 0x2760d7803709f6 0x5c009820b10bd 0x1da053c14f02ae 0x172c09881af013a) (w 0x25c0c180a70192 0x10c02480310f7a 0x10e00f80190066 0x195a024c0e10f39)) (q (w 0x4a42fb80e50002 0xe400b89fb012a 0x27c02a82d704a2 0x4c15b804900f2) (w 0x7c1d583c30032 0xfc0d7803d0bb6 0x601980430182 0x5c41bb8a0b0265)))) (q (q (q (w 0x1ef4000803f8096 0x601980c10062 0xeac0d780bf03b9 0x39403186248097) (w 0x27ec04a81290bee 0xe41d581af002e 0x1541ad82d704a2 0x4c02480c7013e)) (q (w 0x10c00083c30032 0xcc01a8033003e 0xc201ac01f0086 0x14bc0254039808a) (w 0xd401c8037012e 0x7c02180330002 0x7e0c480728003 0x5a019c18902e9))) (q (q (w 0x1c400b4035826e 0x1164ba80168087 0x5a024c18913f5 0x1ff400b404b8102) (w 0x18e40a801680ab 0x11aa038c1891425 0x253400b40738312 0x960c4802480ef)) (q (w 0x3b2034c069002d 0x62403e40798312 0x20607a801680fb 0x5a001c003002d) (w 0x35401540178136 0x2b4361821506ee 0x193435686bd0d6a 0x1b02015c0010026))))) (q (q (q (q (w 0xb9c1ac86bf0182 0xddc009812d013e 0x18b4305864d0d6a 0x25600980010d5a) (w 0x56c16b80510d7d 0xac203806f0162 0x254361837d042a 0x1ab432686b501aa)) (q (w 0x1f4a028c0130002 0x1ad406a837701e2 0xac02886b105be 0x4356864d0c16) (w 0xa941f840018026 0x14646f80708057 0x1be03b808304c1 0x18cc30083910c79))) (q (q (w 0x18dc441863c80ef 0x12b400040838c66 0x25e06f8000812b 0x204dc0dd0001) (w 0x824000409d8956 0x6e00d8000814f 0x2054c1650001 0x49400040ab8fea)) (q (w 0x1fe03f8000815b 0x2025c04b0001 0x212400040af8676 0x2ce50880008163) (w 0x205bc1c10001 0x50c00040bf841a 0x31e10780008183 0x2067c8390001)))) (q (q (q (w 0x104000406980d2 0x1e603c80008083 0x203ec07d0001 0x22c00040038006) (w 0x5e00b80008117 0x21a000c0a10001 0xbe407340878922 0xa64062829b05fa)) (q (w 0xafc4cd40a184fa 0x152062c3a908d2 0x1bc01480270096 0x1fc0218069008a) (w 0x161401f40298006 0xddc3e9403f807a 0x2ac10e86768097 0x26c04b80cd016e))) (q (q (w 0x1bb40258654816f 0x1ba025c7070dfe 0x1540008045004e 0x116001804300d2) (w 0x1da01dc3510075 0xc42b0807500ae 0xc03d80450076 0x1a4051808280d3)) (q (w 0x11401d80310ae6 0x18da022c00300f6 0xec00b81fb014a 0xa402280cd00f6) (w 0x6fa00bc0130006 0x2bc02a40298392 0x6c0408110808b 0x15604d8097002e)))))) (q (q (q (q (q (w 0x11403d80c10059 0x22c08d801b00aa 0x11a022c0170006 0x15403180010086) (w 0xd4001808b0036 0x20f2000c017008a 0x54c01540038282 0x5e0a281a3028e)) (q (w 0x27403e81cb1379 0x2544ae401b8236 0x11cc0d880c28057 0x68c00b847b024e) (w 0x9a406485cb128a 0x1dec49b812b01de 0x7404c40178196 0x3bc06487bf002e))) (q (q (w 0x9200bc4530256 0x764fc88eb0296 0x31c0df811b0065 0x4241794025817e) (w 0x400f80750042 0x70c3a081188043 0x1ef42b9808700b6 0x1414c403380f6)) (q (w 0xd604a8005809e 0x10e000805100e5 0x18cc30082df0385 0x2ec27b88c4808b) (w 0x1e7401740478016 0x574029402f80f6 0x260048466809f 0x5e401280270069)))) (q (q (q (w 0x582005c00b00da 0x28c2012c0bb0136 0x1604032804b014a 0x33a013c0310f7a) (w 0x6e009801b037e 0x2a40f881ef011d 0x4c08d80b0806b 0x12c0f780108097)) (q (w 0x7c401ac0350023 0x6c2b880210072 0xfa010c07f0002 0xeac00980210086) (w 0x7ec081402180fe 0x403f801b0ae2 0x401480788037 0x241417940298026))) (q (q (w 0xd433b805d002a 0x158400c81f10112 0x4010807f0062 0x1ef400d80290306) (w 0x1d200ac07f0062 0x5400780b5003e 0x104019400f8002 0xba00ac0130062)) (q (w 0xeac009800100d6 0xec022401b8082 0x161402080150036 0x4c007807b007a) (w 0x1ea007c04700fe 0x4c0078041005a 0x2dc03f8018801f 0x44c08880b30d22))))) (q (q (q (q (w 0x25c0838105021e 0x257200ac00f0136 0x47c2ca401b813a 0x34411e82f502aa) (w 0x4340818349118a 0x1fc00d81fb09fe 0x9405d80310b02 0x26c06680130002)) (q (w 0x9a00ac015001e 0x5402081fb00fe 0x1362007c00f019a 0x1ef40498349026a) (w 0x1e6401b852f0062 0xc43de80bd0006 0x17c31040158026 0x24c070875b071a))) (q (q (w 0x7ec05e8003002a 0x3242ce80310f7a 0x12405680130032 0x1fc00980010756) (w 0x58a00ac00f092a 0x14bc02785570256 0x12541d58049006e 0x4604880108037)) (q (w 0xb5c008801b0cd9 0x4c24a80010206 0x1fc05681fb03e2 0x19c0294011801e) (w 0xb5c04280c5047a 0x167404f810301c2 0x441d580490192 0x2b400c81fb002a)))) (q (q (q (w 0x1fc24a80130002 0x115c49b4011801e 0xc02c81a50206 0xc43de8023017a) (w 0x3242ce80370a42 0x24053400383f6 0x263cc895d011a 0xea411e88730bbd)) (q (w 0xb5c00480e1010a 0x167404f81030692 0xc00980190192 0x2d40fd807500ae) (w 0x6402480ad0022 0x424a807f0756 0xb3a001c00f0026 0x40c11e827d05ae))) (q (q (w 0x2ac1b2805306d6 0x160404d8097019a 0x261d5801d0062 0x2403682570009) (w 0x400180970056 0xc82001c00f0026 0x18a2002c0130322 0x1040fd809f06a2)) (q (w 0xc002801300f6 0x5c0114009801e 0x1c316838d0752 0x27c503835110f6) (w 0x3401e85850082 0x1ec00c80370a42 0x1c402640078026 0xd443ce86371256)))))))) (q (q (q (w 0x1040fd807b013e 0xc03f80010756 0x28431b400d8026 0x281c1a8834d00c2) (w 0x27c05c82d700ae 0x161402081c3000e 0x3242e582d9007a 0x340fd801300f6)) (q (w 0x403f80410012 0x2c0078003000a 0x4c000807f000a 0xc12000c003001e) (w 0x1c6c32b863706a2 0x7ec01e80a50b0a 0x10403d8001019a 0x130006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h57 h59 h61 h79 h80 h92 h95 h96 h97 h109 h119 h123 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1649 80) 92) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514689 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1490,Z2696,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u1 Z421 1),Z1855,(R u57 Z2971 57),Z4003⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 Z2083 57),Z3395,Z4116⟩,⟨(R u18 Z1083 18),(R (R (R Z2378 u78 78) u109 109) u112 112),Z3739,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1574 u15 15) u32 32),(R Z2748 u119 119),(R Z3916 u72 72)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u34 Z1911 34),(R u92 Z3112 92),Z4027⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3543,Z4144⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 (R Z2459 u16 16) 48),Z3791,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1752,Z2783,(R Z3936 u76 76)⟩,⟨(R Z562 u76 76),(R Z1983 u55 55),(R Z3224 u128 128),Z4048⟩,⟨Z967,(R Z2219 u123 123),Z3613,Z4167⟩,⟨(R Z1286 u121 121),(R u98 (R u82 Z2587 82) 98),Z3829,(R Z1286 u121 121)⟩⟩,⟨⟨Z310,(R Z1796 u97 97),Z2897,(R Z3957 u78 78)⟩,⟨(R (R Z669 u78 78) u109 109),Z2021,(R u63 (R u48 Z3272 48) 63),Z4088⟩,⟨Z1052,(R (R Z2271 u76 76) u112 112),Z3686,Z1052⟩,⟨(R u92 Z1370 92),Z2652,Z3861,(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1494 u94 94) u95 95),Z2707,(R Z3900 u72 72)⟩,⟨(R u65 Z440 65),Z1868,Z2984,Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3445,Z4120⟩,⟨Z1129,(R u63 (R u48 Z2388 48) 63),Z3760,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1669 1) 34),Z2753,(R Z3921 u76 76)⟩,⟨Z520,(R u98 Z1932 98),(R u127 Z3152 127),Z4032⟩,⟨Z934,Z2172,Z3575,Z4150⟩,⟨Z1235,(R u57 Z2499 57),Z3799,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1766,Z2795,(R Z3942 u78 78)⟩,⟨(R (R Z590 u16 16) u28 28),Z1991,(R (R Z3229 u94 94) u128 128),Z4054⟩,⟨(R u92 (R u82 Z998 82) 92),Z2223,Z3637,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2615 u55 55) u59 59),Z3835,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨Z342,(R u34 Z1802 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3982⟩,⟨(R Z694 u16 16),Z2040,Z3321,Z4099⟩,⟨Z1063,(R Z2299 u61 61),Z3708,Z1063⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2664,Z3868,(R u96 (R u92 Z1425 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1499 u95 95),(R (R Z2724 u55 55) u61 61),(R Z3906 u72 72)⟩,⟨(R u65 Z449 65),Z1882,(R Z3013 u121 121),Z4016⟩,⟨(R u82 Z902 82),(R u34 Z2126 34),Z3495,(R Z4126 u109 109)⟩,⟨(R Z1153 u55 55),(R u63 Z2399 63),Z3764,(R Z1153 u55 55)⟩⟩,⟨⟨Z194,(R u98 Z1736 98),Z2762,(R Z3926 u76 76)⟩,⟨Z532,(R u98 Z1943 98),Z3177,Z4038⟩,⟨Z948,(R Z2193 u59 59),Z3589,Z4154⟩,⟨(R u57 Z1251 57),Z2541,Z3805,(R u57 Z1251 57)⟩⟩,⟨⟨Z261,Z1777,Z2804,(R Z3947 u78 78)⟩,⟨Z625,(R Z2008 u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4059⟩,⟨Z1025,(R u48 Z2230 48),Z3651,Z1025⟩,⟨Z1341,Z2624,Z3841,Z1341⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3986⟩,⟨(R u80 (R u79 Z754 79) 80),(R (R Z2062 u72 72) u112 112),Z3328,Z4106⟩,⟨Z1070,(R u48 Z2330 48),Z3719,Z1070⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2673,Z3876,(R u96 (R u92 Z1438 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1520,Z2736,(R Z3911 u72 72)⟩,⟨Z460,(R (R Z1903 u97 97) u109 109),(R Z3092 u59 59),Z4022⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3524,(R Z4131 u109 109)⟩,⟨(R (R Z1176 u88 88) u95 95),(R u48 Z2446 48),Z3784,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1742 98),Z2773,(R Z3932 u76 76)⟩,⟨(R u79 Z555 79),Z1959,(R Z3201 u61 61),Z4043⟩,⟨Z962,Z2200,Z3595,Z4160⟩,⟨Z1267,(R u34 (R u18 Z2561 18) 34),Z3816,Z1267⟩⟩,⟨⟨Z303,Z1791,(R Z2880 u55 55),(R Z3953 u78 78)⟩,⟨Z638,(R u48 Z2013 48),(R u63 Z3266 63),Z4064⟩,⟨Z1039,(R u48 Z2242 48),Z3680,Z1039⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2643 u119 119),Z3854,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1837 98),Z2965,Z3995⟩,⟨(R (R u79 Z776 79) u95 95),(R u57 Z2070 57),Z3337,Z4110⟩,⟨Z1075,Z2339,Z3733,Z1075⟩,⟨(R Z1469 u61 61),Z2681,Z3883,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1491,Z2697,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u1 Z423 1),Z1860,(R u57 Z2972 57),Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),Z2086,Z3399,Z4117⟩,⟨(R u18 Z1094 18),(R (R (R Z2379 u78 78) u109 109) u112 112),Z3756,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),(R Z3917 u72 72)⟩,⟨Z512,(R u34 Z1917 34),(R u92 Z3113 92),Z4028⟩,⟨Z917,(R u98 Z2160 98),Z3560,Z4145⟩,⟨Z1188,(R u48 (R Z2460 u16 16) 48),Z3792,Z1188⟩⟩,⟨⟨(R u65 Z231 65),Z1763,Z2788,(R Z3938 u76 76)⟩,⟨Z574,(R Z1984 u55 55),(R (R Z3225 u94 94) u128 128),Z4049⟩,⟨(R u18 Z971 18),(R Z2220 u123 123),Z3620,(R u18 Z971 18)⟩,⟨Z1288,Z2594,Z3830,Z1288⟩⟩,⟨⟨(R Z321 u15 15),Z1799,(R (R Z2906 u119 119) u128 128),(R Z3959 u78 78)⟩,⟨Z677,(R u48 Z2026 48),Z3317,Z4091⟩,⟨Z1053,(R (R Z2275 u76 76) u112 112),Z3697,Z1053⟩,⟨(R u92 Z1375 92),Z2653,Z3862,(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1495 u94 94) u95 95),Z2719,(R Z3901 u72 72)⟩,⟨(R u65 Z443 65),Z1872,Z2991,Z4010⟩,⟨(R u18 Z885 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3458,Z4122⟩,⟨Z1132,(R u63 (R u48 Z2390 48) 63),Z3761,Z1132⟩⟩,⟨⟨Z146,(R u34 Z1724 34),Z2755,(R Z3922 u76 76)⟩,⟨Z521,(R u98 Z1936 98),(R u127 Z3154 127),Z4033⟩,⟨Z935,Z2179,Z3577,Z4151⟩,⟨(R u57 Z1239 57),Z2511,Z3800,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z238 65),Z1768,Z2800,(R Z3943 u78 78)⟩,⟨(R (R Z591 u16 16) u28 28),Z1993,(R u63 Z3235 63),(R Z4055 u109 109)⟩,⟨(R u82 Z1000 82),(R u48 Z2224 48),Z3639,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3837,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1803 34),(R (R Z2911 u88 88) u128 128),Z3983⟩,⟨(R Z697 u16 16),Z2043,Z3323,Z4101⟩,⟨Z1064,(R Z2300 u61 61),Z3710,Z1064⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2665,Z3873,(R u96 (R u92 Z1427 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1506,(R (R Z2726 u55 55) u61 61),(R Z3907 u72 72)⟩,⟨(R u65 Z450 65),Z1894,(R Z3015 u121 121),Z4017⟩,⟨(R u82 Z903 82),(R u34 Z2128 34),Z3496,(R Z4127 u109 109)⟩,⟨(R Z1154 u55 55),(R u127 Z2425 127),Z3765,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1737 98),Z2763,(R Z3928 u76 76)⟩,⟨(R u79 Z550 79),(R u98 Z1948 98),Z3195,Z4039⟩,⟨Z950,(R Z2195 u59 59),Z3591,Z4156⟩,⟨Z1256,(R u34 (R u18 Z2551 18) 34),Z3806,Z1256⟩⟩,⟨⟨Z262,Z1780,Z2859,(R Z3949 u78 78)⟩,⟨Z627,(R Z2009 u119 119),(R u127 Z3255 127),Z4060⟩,⟨Z1027,Z2233,Z3661,Z1027⟩,⟨Z1353,Z2630,Z3847,Z1353⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1827 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3991⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2063 u72 72) u112 112),Z3331,Z4107⟩,⟨Z1071,(R u48 Z2331 48),Z3722,Z1071⟩,⟨(R u92 (R Z1444 u76 76) 92),Z2678,Z3880,(R u92 (R Z1444 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z1566 63),Z2744,(R Z3912 u72 72)⟩,⟨Z471,Z1905,(R (R Z3093 u28 28) u59 59),Z4023⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3538,(R Z4132 u109 109)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u48 Z2456 48),Z3786,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,(R Z3933 u76 76)⟩,⟨(R u79 Z556 79),Z1965,Z3208,Z4044⟩,⟨Z963,Z2205,Z3596,Z4161⟩,⟨Z1273,(R u98 (R u82 Z2577 82) 98),Z3823,Z1273⟩⟩,⟨⟨Z304,Z1792,(R Z2881 u55 55),(R Z3954 u78 78)⟩,⟨(R Z639 u15 15),(R u48 Z2016 48),(R u63 (R u48 Z3267 48) 63),Z4079⟩,⟨Z1043,Z2247,Z3682,Z1043⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2645 u119 119) u123 123),Z3858,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1839 98),(R u57 Z2966 57),Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),Z2071,Z3339,Z4112⟩,⟨Z1076,(R u48 Z2344 48),Z3735,Z1076⟩,⟨(R Z1470 u61 61),Z2682,Z3884,(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1492,Z2699,(R Z3898 u72 72)⟩,⟨(R u1 Z424 1),Z1866,Z2977,Z4007⟩,⟨(R u82 (R u65 Z862 65) 82),Z2094,Z3437,Z4118⟩,⟨(R u82 Z1109 82),Z2382,Z3758,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1666 1) 34),(R Z2750 u119 119),(R (R Z3918 u76 76) u78 78)⟩,⟨Z515,(R u34 Z1922 34),(R u92 Z3117 92),Z4029⟩,⟨Z922,Z2166,Z3572,Z4146⟩,⟨Z1192,(R u48 (R Z2461 u16 16) 48),Z3793,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1764,Z2793,(R Z3939 u76 76)⟩,⟨(R Z587 u16 16),Z1985,(R (R Z3226 u94 94) u128 128),Z4051⟩,⟨(R u18 Z974 18),(R Z2221 u123 123),Z3632,(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),Z2597,Z3831,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1800 34),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3960 u78 78)⟩,⟨Z681,(R u48 Z2028 48),Z3318,Z4093⟩,⟨Z1057,Z2294,Z3703,Z1057⟩,⟨(R (R Z1393 u95 95) u123 123),Z2654,Z3863,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1496 u94 94) u95 95),(R (R Z2721 u55 55) u61 61),(R Z3902 u72 72)⟩,⟨(R u65 Z446 65),Z1875,Z3003,Z4013⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3488,Z4123⟩,⟨(R Z1151 u55 55),(R u63 Z2394 63),Z3762,(R Z1151 u55 55)⟩⟩,⟨⟨Z158,(R u34 (R Z1729 u2 2) 34),Z2756,(R Z3923 u76 76)⟩,⟨Z522,(R u98 Z1937 98),(R u127 Z3165 127),Z4034⟩,⟨Z937,Z2185,Z3578,Z4152⟩,⟨(R u57 Z1242 57),(R (R Z2538 u97 97) u121 121),Z3801,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z239 65),Z1769,Z2801,(R Z3944 u78 78)⟩,⟨Z618,Z1997,(R u63 Z3236 63),Z4057⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u48 Z2228 48),Z3641,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 (R u82 Z1328 82) 92),(R (R Z2619 u55 55) u59 59),Z3839,(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1810 34),(R u57 Z2920 57),Z3984⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2059 u72 72) u112 112),Z3325,Z4103⟩,⟨Z1065,(R Z2302 u61 61),Z3716,Z1065⟩,⟨(R u92 Z1429 92),Z2666,Z3874,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1510,Z2731,(R (R Z3908 u72 72) u109 109)⟩,⟨(R u65 Z452 65),(R (R Z1900 u97 97) u109 109),(R Z3016 u121 121),Z4018⟩,⟨(R u82 Z906 82),Z2140,Z3500,(R Z4128 u109 109)⟩,⟨(R Z1155 u55 55),(R u127 (R u79 Z2427 79) 127),Z3773,(R Z1155 u55 55)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1739 98),Z2767,(R Z3929 u76 76)⟩,⟨(R u79 Z551 79),(R u98 Z1949 98),(R Z3198 u61 61),(R Z4040 u109 109)⟩,⟨Z960,(R Z2196 u59 59),Z3593,Z4157⟩,⟨Z1262,(R u34 (R u18 Z2557 18) 34),Z3808,Z1262⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1789,Z2872,(R Z3950 u78 78)⟩,⟨Z628,(R Z2010 u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4061⟩,⟨Z1037,(R u48 Z2236 48),Z3672,Z1037⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2641 u119 119) u123 123),Z3848,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z363,(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3993⟩,⟨(R u80 (R u79 Z757 79) 80),Z2064,Z3333,Z4108⟩,⟨Z1072,(R u48 Z2332 48),Z3724,Z1072⟩,⟨Z1447,Z2679,Z3881,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z1568 63),Z2746,(R Z3913 u72 72)⟩,⟨Z472,(R u34 Z1906 34),(R (R Z3094 u28 28) u59 59),(R Z4024 u109 109)⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3539,Z4142⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u48 (R Z2457 u16 16) 48),Z3787,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1746,Z2779,(R Z3934 u76 76)⟩,⟨(R u79 Z557 79),(R Z1979 u55 55),Z3211,Z4045⟩,⟨Z964,Z2211,Z3606,Z4163⟩,⟨(R Z1283 u121 121),(R u98 (R u82 Z2583 82) 98),Z3826,(R Z1283 u121 121)⟩⟩,⟨⟨Z306,(R Z1794 u97 97),(R Z2883 u55 55),(R Z3955 u78 78)⟩,⟨(R u79 Z656 79),(R u48 Z2019 48),(R u63 Z3269 63),Z4081⟩,⟨Z1044,Z2252,Z3683,Z1044⟩,⟨(R Z1367 u59 59),(R (R Z2646 u119 119) u123 123),Z3859,(R Z1367 u59 59)⟩⟩,⟨⟨Z406,Z1852,(R u57 Z2968 57),(R Z3997 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u57 Z2076 57),Z3341,Z4113⟩,⟨(R u18 Z1077 18),(R u48 Z2345 48),Z3737,(R u18 Z1077 18)⟩,⟨(R Z1471 u61 61),Z2690,Z3885,(R Z1471 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1493,Z2700,(R Z3899 u72 72)⟩,⟨(R u1 Z426 1),Z1867,Z2978,Z4008⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3439,Z4119⟩,⟨(R (R Z1126 u88 88) u94 94),(R u63 (R u48 Z2385 48) 63),Z3759,(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1668 1) 34),(R Z2752 u119 119),(R Z3920 u76 76)⟩,⟨Z516,Z1929,(R (R Z3118 u123 123) u128 128),Z4030⟩,⟨Z926,Z2170,Z3574,Z4149⟩,⟨Z1201,Z2488,Z3794,Z1201⟩⟩,⟨⟨(R u65 Z233 65),Z1765,Z2794,(R Z3941 u78 78)⟩,⟨(R (R Z588 u16 16) u28 28),Z1988,(R (R Z3227 u94 94) u128 128),Z4053⟩,⟨(R u18 Z983 18),(R Z2222 u123 123),Z3633,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z2604,Z3833,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1801 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3981⟩,⟨Z691,(R u48 Z2031 48),Z3319,Z4095⟩,⟨Z1058,(R Z2297 u61 61),Z3704,Z1058⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2656,Z3866,(R u96 (R u92 Z1421 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1497 u94 94) u95 95),(R (R Z2722 u55 55) u61 61),(R Z3904 u72 72)⟩,⟨(R u65 Z447 65),Z1881,Z3004,Z4014⟩,⟨(R u82 Z901 82),(R u34 Z2125 34),Z3489,(R Z4125 u109 109)⟩,⟨(R Z1152 u55 55),(R u63 Z2396 63),Z3763,(R Z1152 u55 55)⟩⟩,⟨⟨Z159,(R u98 Z1735 98),Z2761,(R Z3924 u76 76)⟩,⟨Z528,(R u98 Z1942 98),(R (R Z3175 u109 109) u121 121),Z4036⟩,⟨Z940,(R Z2191 u59 59),Z3579,Z4153⟩,⟨(R u57 Z1248 57),(R (R Z2539 u97 97) u121 121),Z3803,(R u57 Z1248 57)⟩⟩,⟨⟨Z249,Z1770,Z2802,(R Z3945 u78 78)⟩,⟨Z624,(R Z2005 u119 119),(R u63 Z3246 63),Z4058⟩,⟨Z1023,(R u48 Z2229 48),Z3642,Z1023⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R Z2620 u55 55) u59 59),Z3840,(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z345,(R u34 Z1815 34),(R u57 Z2922 57),Z3985⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2061 u72 72) u112 112),Z3327,(R Z4104 u109 109)⟩,⟨Z1069,Z2329,Z3718,Z1069⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2671,Z3875,(R u96 (R u92 Z1433 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1519,Z2735,(R Z3910 u72 72)⟩,⟨Z455,(R Z1901 u97 97),Z3071,Z4020⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3517,(R Z4129 u109 109)⟩,⟨Z1167,(R u127 (R u79 Z2428 79) 127),Z3774,Z1167⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1740 98),Z2768,(R (R Z3930 u76 76) u109 109)⟩,⟨Z554,Z1958,(R Z3200 u61 61),Z4042⟩,⟨Z961,Z2198,Z3594,Z4158⟩,⟨Z1264,(R u34 (R u18 Z2560 18) 34),Z3809,Z1264⟩⟩,⟨⟨Z300,Z1790,Z2878,(R (R Z3951 u78 78) u109 109)⟩,⟨Z637,Z2011,(R u63 Z3265 63),Z4063⟩,⟨Z1038,(R u48 Z2241 48),Z3675,Z1038⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2642 u119 119) u123 123),Z3849,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z365,(R u98 Z1836 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3994⟩,⟨(R u80 (R u79 Z759 79) 80),Z2065,Z3335,Z4109⟩,⟨Z1074,(R u48 Z2333 48),Z3726,Z1074⟩,⟨Z1464,Z2680,Z3882,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z1571 63),(R Z2747 u119 119),(R Z3914 u72 72)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u34 Z1910 34),(R (R Z3096 u28 28) u59 59),Z4026⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3540,Z4143⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u48 (R Z2458 u16 16) 48),Z3789,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),Z1751,Z2781,(R Z3935 u76 76)⟩,⟨Z558,(R Z1982 u55 55),Z3220,Z4046⟩,⟨Z966,(R Z2217 u123 123),Z3610,Z4164⟩,⟨(R Z1285 u121 121),(R u98 (R u82 Z2586 82) 98),Z3827,(R Z1285 u121 121)⟩⟩,⟨⟨Z307,(R Z1795 u97 97),(R Z2884 u55 55),(R Z3956 u78 78)⟩,⟨(R u79 Z658 79),(R u48 Z2020 48),(R u63 (R u48 Z3270 48) 63),(R Z4083 u109 109)⟩,⟨Z1051,Z2257,Z3684,Z1051⟩,⟨(R u92 Z1369 92),Z2647,Z3860,(R u92 Z1369 92)⟩⟩,⟨⟨(R u1 Z417 1),Z1854,(R u57 Z2969 57),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z3384,(R Z4114 u109 109)⟩,⟨(R u18 Z1081 18),(R (R (R Z2377 u78 78) u109 109) u112 112),Z3738,(R u18 Z1081 18)⟩,⟨(R Z1473 u61 61),Z2691,Z3886,(R Z1473 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

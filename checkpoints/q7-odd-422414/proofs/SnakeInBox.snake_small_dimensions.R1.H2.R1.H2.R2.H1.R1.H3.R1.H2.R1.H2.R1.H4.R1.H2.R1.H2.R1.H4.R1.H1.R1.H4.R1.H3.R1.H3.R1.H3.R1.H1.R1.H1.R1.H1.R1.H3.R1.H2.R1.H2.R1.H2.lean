import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 90119) (lf 58827831861259) (lf 123709622395033) (lf 3162443)) (node (lf 87420906365063) (lf 1107986125593821334) (lf 2007269) (lf 3539327)) (node (lf 100615985488019) (lf 14564335817) (lf 1974385) (lf 14362632278)) (node (lf 10671538318) (lf 123709085524113) (lf 3350935) (lf 16107044965))) (node (node (lf 10134560903) (lf 1360121175480778766) (lf 53332555767837) (lf 3473761)) (node (lf 9731956873) (lf 12550840477) (lf 9076870067985174806694) (lf 85772107743256)) (node (lf 84122707067016) (lf 15772246155) (lf 203416228479026) (lf 11677769774)) (node (lf 811043) (lf 14564368595) (lf 3440925) (lf 811043))) (node (node (lf 900812294652559497) (lf 3691421747) (lf 139103322218701) (lf 3457387)) (node (lf 14161207443) (lf 811075) (lf 1630361895557480490) (lf 10940022812)) (node (lf 102815008792731) (lf 14832738445) (lf 16443580633) (lf 12482797626)) (node (lf 30239724199943) (lf 52232641372183) (lf 3359023) (lf 30239724199943))) (node (node (lf 13624500363) (lf 7852171315) (lf 123709823844560) (lf 3309941)) (node (lf 47830836387863) (lf 13490512007) (lf 132507057873101) (lf 117658348077086)) (node (lf 10537361557) (lf 53331750395921) (lf 1056863) (lf 123159664394326)) (node (lf 3825541159) (lf 1777753) (lf 3359035) (lf 3825541159)))) (node (node (node (lf 1204359) (lf 129205167055019) (lf 14832787659) (lf 3342667)) (node (lf 96217938911371) (lf 32439015923739) (lf 1612345848116297766) (lf 9663963152)) (node (lf 118208171532423) (lf 14564270217) (lf 1657395039200706664) (lf 15436374118)) (node (lf 53328528793629) (lf 5839151123) (lf 3514795) (lf 131956831289446))) (node (node (lf 11208351879) (lf 96218744414351) (lf 12839492372788570325020) (lf 3309923)) (node (lf 1812127763) (lf 2072757) (lf 13282160193960214593576) (lf 100065759117336)) (node (lf 118757524684936) (lf 7315497035) (lf 13724936101521842143284) (lf 131953073193006)) (node (lf 1859747) (lf 14832836821) (lf 3440927) (lf 1859747))) (node (node (lf 2885804043) (lf 3691405331) (lf 6510338135) (lf 3408241)) (node (lf 46731190509587) (lf 1876169) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 12550643867) (lf 14027415695) (lf 16510681304) (lf 15369453626)) (node (lf 88859811084653856798556166) (lf 12617996332616565440534) (lf 3506479) (lf 88859811084653856798556166))) (node (node (lf 112709673787531) (lf 1482901) (lf 1859683) (lf 3219847)) (node (lf 30238650327047) (lf 127008023044231) (lf 1135037413930598604) (lf 126454441230366)) (node (lf 18144022454295) (lf 15101206733) (lf 2023663) (lf 128657222615126)) (node (lf 1384615) (lf 123709622509781) (lf 3522875) (lf 1384615)))) (node (node (node (lf 1335443) (lf 1053944579064422562) (lf 14765670602) (lf 3359063)) (node (lf 10671480967) (lf 11584834533905444192282) (lf 131407277777063) (lf 102264245534736)) (node (lf 7895918115861830975622) (lf 1486229663507824650) (lf 16175177961) (lf 16107462768)) (node (lf 18143888220177) (lf 14430134419) (lf 3490065) (lf 138554572243056))) (node (node (lf 13356032135) (lf 1433745) (lf 15101304989) (lf 3424615)) (node (lf 5570453523) (lf 4228341807) (lf 16175145161) (lf 123155503644696)) (node (lf 17044376608779) (lf 7315496973) (lf 1135041811574325428) (lf 117659958689846)) (node (lf 1482921) (lf 14832803989) (lf 3178789) (lf 1482921))) (node (node (lf 5033517067) (lf 100617462112403) (lf 53332555800657) (lf 3539313)) (node (lf 86321931657363) (lf 125358554317000) (lf 62129722712141) (lf 128653330300956)) (node (lf 10671579275) (lf 16040681615) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 127005875364007) (lf 135804116164807) (lf 3408183) (lf 127005875364007))) (node (node (lf 17043571204103) (lf 11437260579666835947558) (lf 128658163130530) (lf 3473789)) (node (lf 100615582834835) (lf 5973286983) (lf 1974511) (lf 11677319203)) (node (lf 86441664369572614550798358) (lf 16174948553) (lf 8657969249) (lf 15369764960)) (node (lf 15637749897) (lf 123709622509721) (lf 3195205) (lf 15637749897)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 120960373571738) (lf 3244381)) (node (lf 1187857) (lf 102816283967642) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 7896026205551422750854) (lf 13758980235) (lf 6644457523) (lf 102266258800686)) (node (lf 1335331) (lf 7852433491) (lf 3326229) (lf 1335331))) (node (node (lf 92919001325703) (lf 16174620817) (lf 14832738461) (lf 3309929)) (node (lf 12013707411) (lf 4228243487) (lf 1925227) (lf 131951596797976)) (node (lf 32437673615371) (lf 14832771277) (lf 16577781975) (lf 126456051843126)) (node (lf 1368103) (lf 48934106488855) (lf 3326245) (lf 1368103))) (node (node (lf 11476787339) (lf 819754100241744018) (lf 106390194929471084095471648) (lf 3473779)) (node (lf 954862087519248530) (lf 12027664485213765386246) (lf 68727060930637) (lf 95668115193886)) (node (lf 6862900449933387776138) (lf 130855843971214) (lf 139104664527069) (lf 15435874371)) (node (lf 8486322024707362447522) (lf 1108004270019068102) (lf 3178809) (lf 8486322024707362447522))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 958565) (lf 3408255)) (node (lf 118208171548823) (lf 14027399367) (lf 16040943791) (lf 12482723875)) (node (lf 87421577519247) (lf 16174948497) (lf 3227907) (lf 138553498501216)) (node (lf 58827831877675) (lf 15101272277) (lf 3342661) (lf 58827831877675))))) (node (node (node (node (lf 548875) (lf 90067113590792198824411146) (lf 15101272217) (lf 3195211)) (node (lf 9731956871) (lf 31339772715033) (lf 1892455) (lf 83572547584016)) (node (lf 118208171532435) (lf 15638077641) (lf 70926084186217) (lf 15033172003)) (node (lf 87421510402190) (lf 8855446076609772716176) (lf 3416479) (lf 16108003440))) (node (node (lf 11208302727) (lf 11142112669538808283150) (lf 68725987057741) (lf 3490145)) (node (lf 114908697059465) (lf 16980074677) (lf 1908841) (lf 86871619387416)) (node (lf 972861642219094152) (lf 1679437) (lf 2007157) (lf 15369355310)) (node (lf 1368227) (lf 14832804051) (lf 3522845) (lf 1368227))) (node (node (lf 1138699) (lf 3959857203) (lf 123709890863261) (lf 3539307)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 1071986469458690250) (lf 95667980976156)) (node (lf 10671595675) (lf 8707854109071898132620) (lf 135256306680024) (lf 117660227125306)) (node (lf 56628540203047) (lf 12617996333166656897094) (lf 3408175) (lf 56628540203047))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 15101296856) (lf 3252619)) (node (lf 47832447000599) (lf 15503909063) (lf 139104127639757) (lf 123155906297886)) (node (lf 14832345237) (lf 62128917192777) (lf 1056831) (lf 14362124374)) (node (lf 7046766631) (lf 53332287348821) (lf 3391803) (lf 7046766631)))) (node (node (node (lf 1335431) (lf 129204361715851) (lf 14832787611) (lf 3162451)) (node (lf 10671480971) (lf 1414164371814629418) (lf 1612345848116068390) (lf 10939924496)) (node (lf 118209782210711) (lf 15638012041) (lf 1657395039200706640) (lf 15704342563)) (node (lf 18144022437905) (lf 12470386349580669698066) (lf 3547567) (lf 138553901154406))) (node (node (lf 13355835527) (lf 131403384971431) (lf 15101305045) (lf 3342691)) (node (lf 3422740499) (lf 2072733) (lf 16175145191) (lf 102264782405656)) (node (lf 118757524668552) (lf 6241787981) (lf 16980549845) (lf 138550143057966)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 3473695) (lf 10773348927599370633250))) (node (node (lf 5033287691) (lf 3959840787) (lf 6510338079) (lf 3457393)) (node (lf 46731190542357) (lf 1745101) (lf 1071985919098699946) (lf 123155772080156)) (node (lf 102815008776339) (lf 16040730823) (lf 16376463576) (lf 126456320278586)) (node (lf 100617059377319) (lf 119311441748167) (lf 3522863) (lf 100617059377319))) (node (node (lf 112159850864778) (lf 2007221) (lf 7181492323) (lf 3375485)) (node (lf 47830836371463) (lf 1035945575462789254) (lf 1135039063399366860) (lf 128653464518686)) (node (lf 18144022421519) (lf 16174948557) (lf 2015470) (lf 131955757547606)) (node (lf 15637749927) (lf 14564384981) (lf 3350935) (lf 15637749927)))) (node (node (node (lf 89070240874630) (lf 1053937981793255562) (lf 120960373571738) (lf 3408215)) (node (lf 11745222791) (lf 12550824107) (lf 128108608413863) (lf 117657408552976)) (node (lf 7896026205551489900690) (lf 1679563) (lf 16175177937) (lf 16912449571)) (node (lf 53328528777241) (lf 117661972979858) (lf 3522833) (lf 53328528777241))) (node (node (lf 7305658333200028598407) (lf 1974447) (lf 16980353237) (lf 3457383)) (node (lf 82814444134824463330082835) (lf 4228341791) (lf 16175145129) (lf 15369175064)) (node (lf 32437673631771) (lf 14027432139) (lf 2023655) (lf 123157516910646)) (node (lf 1876137) (lf 1761367) (lf 3195173) (lf 1876137))) (node (node (lf 9597722763) (lf 102816485367955) (lf 53332555800609) (lf 3359091)) (node (lf 99516339658901) (lf 1630279) (lf 62129722712109) (lf 131951865233436)) (node (lf 12550660251) (lf 130855844004038) (lf 1711438235534524524) (lf 14362001475)) (node (lf 127005338427527) (lf 118211661586583) (lf 3424567) (lf 127005338427527))) (node (node (lf 25839664226311) (lf 11437260579666835947542) (lf 827491) (lf 3506557)) (node (lf 118207768879251) (lf 7047028807) (lf 16175194287) (lf 11678277678)) (node (lf 86441664369572614550798350) (lf 14027399313) (lf 3162371) (lf 126458870415456)) (node (lf 1400875) (lf 14564384969) (lf 3227973) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 14094516378) (lf 3318163)) (node (lf 10035389081661512728588) (lf 1532085) (lf 9076870068535266394278) (lf 128652524994576)) (node (lf 1253401) (lf 1925323) (lf 203417436569682) (lf 11677491246)) (node (lf 319523) (lf 6241853525) (lf 3244315) (lf 319523))) (node (node (lf 110511187370119) (lf 1974417) (lf 16980353181) (lf 3359083)) (node (lf 14161191059) (lf 581699) (lf 1630362445917470794) (lf 138548666662936)) (node (lf 10404224881745549475850) (lf 15906513101) (lf 16577781943) (lf 128655075131446)) (node (lf 30239724216359) (lf 52232641470535) (lf 3309863) (lf 30239724216359))) (node (node (lf 13624270987) (lf 837768498751226002) (lf 106390194929471083827036192) (lf 3506547)) (node (lf 1237015) (lf 12027736542807803314182) (lf 68727060930605) (lf 100066161770526)) (node (lf 1286173) (lf 130855441318030) (lf 16980549853) (lf 15704342595)) (node (lf 8486285992611741450374) (lf 1108004270019068054) (lf 3211577) (lf 8486285992611741450374))) (node (node (lf 9961448974183116652550) (lf 135252212596902) (lf 1876195) (lf 3441023)) (node (lf 100615582834823) (lf 14564270279) (lf 1958119) (lf 12483584058)) (node (lf 87421510402190) (lf 132506252353741) (lf 3260675) (lf 15436914790)) (node (lf 32438747488267) (lf 123709622493337) (lf 3162439) (lf 32438747488267))))) (node (node (node (node (lf 9518817198302440800262) (lf 90068884478223274941366282) (lf 14564270233) (lf 3244363)) (node (lf 10671497359) (lf 1405154423310975000) (lf 57731273482279) (lf 85771570872336)) (node (lf 118209782145171) (lf 14027399305) (lf 62129722695761) (lf 15033720928)) (node (lf 18144022470681) (lf 1728595) (lf 3449251) (lf 16913309820))) (node (node (lf 13355786375) (lf 11745452175) (lf 53332555702301) (lf 3514795)) (node (lf 936828446616682632) (lf 16980074653) (lf 62129454243913) (lf 10939990040)) (node (lf 118757524684948) (lf 5436448843) (lf 8389566549) (lf 126455514972206)) (node (lf 1400995) (lf 16443416787) (lf 3359007) (lf 1400995))) (node (node (lf 5033271307) (lf 3557187603) (lf 139103053652125) (lf 3285391)) (node (lf 14161240211) (lf 1679561) (lf 1071986469458690218) (lf 100066027552796)) (node (lf 10537361555) (lf 14027415751) (lf 16510779624) (lf 123157785346106)) (node (lf 56628003266567) (lf 12617996333166656897046) (lf 3440943) (lf 56628003266567))) (node (node (lf 1155085) (lf 1482931) (lf 15101296848) (lf 3449251)) (node (lf 30238650327059) (lf 14430036103) (lf 139104396091597) (lf 10604027934)) (node (lf 990878240020267148) (lf 53331750363153) (lf 778303) (lf 15369683030)) (node (lf 7046897705) (lf 53332287348809) (lf 3440955) (lf 7046897705)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 14832722075) (lf 3277139)) (node (lf 11745222795) (lf 1414164371814629402) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 118209782145159) (lf 8560262142083443769480) (lf 1657395039200673872) (lf 15704809578)) (node (lf 53328528793625) (lf 14430150867) (lf 3383707) (lf 131957099724906))) (node (node (lf 11208417415) (lf 1071952929991475342) (lf 15101305037) (lf 3359079)) (node (lf 3422773267) (lf 138550948823196) (lf 15638257865) (lf 10201096216)) (node (lf 1269787) (lf 7315529805) (lf 16980549813) (lf 102266795671606)) (node (lf 1384611) (lf 14564368533) (lf 3490079) (lf 1384611))) (node (node (lf 2885902347) (lf 92484965266054652776169490) (lf 6376054815) (lf 3482023)) (node (lf 46732801187861) (lf 1876173) (lf 1941613) (lf 15369207836)) (node (lf 10671579283) (lf 16040730767) (lf 2072701) (lf 128655343566906)) (node (lf 127005875314855) (lf 119311441748119) (lf 3277107) (lf 127005875314855))) (node (node (lf 112160656171146) (lf 1499191) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 47832447049751) (lf 1646665) (lf 16175194347) (lf 131951999451166)) (node (lf 17044242358287) (lf 14027432081) (lf 8658067569) (lf 138552827412566)) (node (lf 1384585) (lf 123709622509769) (lf 3547567) (lf 1384585)))) (node (node (node (lf 1105927) (lf 1053944578863022218) (lf 14765670554) (lf 3424599)) (node (lf 11745353871) (lf 12550824091) (lf 135805190037703) (lf 123154966773776)) (node (lf 7896026202252887867526) (lf 15772262603) (lf 16175145169) (lf 16912769148)) (node (lf 53328528777233) (lf 1744981) (lf 3490067) (lf 53328528777233))) (node (node (lf 84122371432583) (lf 1384593) (lf 14832803997) (lf 3539303)) (node (lf 10134659219) (lf 4228309039) (lf 15638012073) (lf 126454038577176)) (node (lf 32437539397651) (lf 14832738507) (lf 2023639) (lf 12214640694)) (node (lf 1876149) (lf 48934106587207) (lf 3227941) (lf 1876149))) (node (node (lf 10403029131) (lf 102816619585683) (lf 106390194929471084095537232) (lf 3391859)) (node (lf 117108525703317) (lf 56630687899719) (lf 68726792478797) (lf 10603487262)) (node (lf 12550627475) (lf 114362766901390) (lf 1711438235534524508) (lf 15033172035)) (node (lf 127005875298439) (lf 135804116164759) (lf 3473719) (lf 127005875298439))) (node (node (lf 25840603766799) (lf 11437260579666835849238) (lf 860261) (lf 3359103)) (node (lf 87421443301511) (lf 7047094345) (lf 16040943847) (lf 12214255651)) (node (lf 86441664369572614550765582) (lf 16175079633) (lf 3187075) (lf 128657893703776)) (node (lf 32438747504683) (lf 119311441666201) (lf 3260741) (lf 32438747504683)))) (node (node (node (lf 4765048839) (lf 1360121175480811558) (lf 1810525) (lf 3375457)) (node (lf 10035389081661512728584) (lf 1532061) (lf 8781695141208057757862) (lf 131951059927056)) (node (lf 31338296188951) (lf 1663115) (lf 203417436569650) (lf 117659421818926)) (node (lf 352291) (lf 7852466261) (lf 3277083) (lf 352291))) (node (node (lf 900812294115631238) (lf 131953073651856) (lf 139103322218709) (lf 3391851)) (node (lf 10403111059) (lf 614467) (lf 1630362445917470762) (lf 86871887822876)) (node (lf 87421711769747) (lf 14027432077) (lf 16577650871) (lf 131953610063926)) (node (lf 56628003282983) (lf 52232641470487) (lf 3162411) (lf 56628003282983))) (node (node (lf 11476885643) (lf 1482805) (lf 106390194929469984315408416) (lf 3539315)) (node (lf 17044108140563) (lf 14430052551) (lf 68726792233005) (lf 102265185058846)) (node (lf 85837127537679366701088780) (lf 1712209) (lf 16980484317) (lf 16107044931)) (node (lf 8486322021408760414342) (lf 1108004270018969750) (lf 3277113) (lf 8486322021408760414342))) (node (node (lf 87420906365067) (lf 135252212596886) (lf 1908965) (lf 3473791)) (node (lf 118207768879239) (lf 15638012103) (lf 16040911023) (lf 1335363)) (node (lf 10671571094) (lf 123709085556881) (lf 3293443) (lf 15704342629)) (node (lf 58827831894059) (lf 14564368537) (lf 3211591) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 8265118743802991411352) (lf 3260747)) (node (lf 11745239183) (lf 1531963) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 100615985488007) (lf 15638143177) (lf 13577380161132188991568) (lf 1876131)) (node (lf 18144022470673) (lf 5839167571) (lf 3482023) (lf 128658296356966))) (node (node (lf 10134610055) (lf 16040452239) (lf 68725987057693) (lf 3539297)) (node (lf 1204243) (lf 1482909) (lf 62129454243881) (lf 95667712540696)) (node (lf 972861642219094152) (lf 6241755211) (lf 8389566517) (lf 128654538260526)) (node (lf 1466531) (lf 14295916693) (lf 3408159) (lf 1466531))) (node (node (lf 1812062219) (lf 3959873587) (lf 9298167940976408625308) (lf 3375473)) (node (lf 14161436819) (lf 1745097) (lf 1071986469458493610) (lf 102265050841116)) (node (lf 10537361547) (lf 16040730827) (lf 16510779608) (lf 12483076154)) (node (lf 56628540137479) (lf 12617996333166656798742) (lf 3457327) (lf 56628540137479))) (node (node (lf 24740957921293) (lf 16443154611) (lf 15101264080) (lf 3187075)) (node (lf 47830836371475) (lf 15503777927) (lf 1080994218402152652) (lf 15369224222)) (node (lf 1302559) (lf 62128917192721) (lf 210015311609918) (lf 126458199326806)) (node (lf 7046766601) (lf 53332287348761) (lf 3473723) (lf 7046766601)))) (node (node (node (lf 1335435) (lf 837765199679471754) (lf 14161633435) (lf 3342675)) (node (lf 96217938911367) (lf 1414164371814563866) (lf 128108608643271) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 1663051) (lf 132507057856721) (lf 16107044899)) (node (lf 53328528793617) (lf 14295916691) (lf 3244303) (lf 138554169589866))) (node (node (lf 13355901063) (lf 1433769) (lf 16980386013) (lf 3408231)) (node (lf 5570256915) (lf 4228341815) (lf 15638257833) (lf 117657945423896)) (node (lf 17044376608787) (lf 7315628109) (lf 16443416757) (lf 12214362166)) (node (lf 1482915) (lf 16443482325) (lf 3522847) (lf 1482915))) (node (node (lf 5033385995) (lf 102816619602099) (lf 1843297) (lf 3506545)) (node (lf 10182981059645284720658) (lf 1876181) (lf 68727060930667) (lf 126454307012636)) (node (lf 102815008776331) (lf 16040681671) (lf 68727329366109) (lf 131953878499386)) (node (lf 100617059360903) (lf 119311441649815) (lf 3359031) (lf 100617059360903))) (node (node (lf 1171471) (lf 30239992635415) (lf 126459139874978) (lf 3416479)) (node (lf 87421443301523) (lf 5436416071) (lf 16175194343) (lf 138549069316126)) (node (lf 86440483642843358226989070) (lf 15101206729) (lf 8658067553) (lf 15033213024)) (node (lf 1908905) (lf 15101272279) (lf 3178821) (lf 1908905)))) (node (node (node (lf 1543626759) (lf 7315234859) (lf 14765605018) (lf 3490135)) (node (lf 6420178585566483398790) (lf 12550758555) (lf 135805189808295) (lf 15369109520)) (node (lf 7896026205551489900678) (lf 15772262603) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 53328528744465) (lf 6241820755) (lf 3178773) (lf 53328528744465))) (node (node (lf 110510650499207) (lf 1974441) (lf 16980353229) (lf 3211625)) (node (lf 10403094675) (lf 4228309023) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 32437673615379) (lf 15906480331) (lf 2023607) (lf 15369420854)) (node (lf 125356406538402) (lf 48934106587159) (lf 3309861) (lf 125356406538402))) (node (node (lf 10403045515) (lf 837769598330101922) (lf 106390194929471084095537184) (lf 3424627)) (node (lf 954862087250813074) (lf 56630687883271) (lf 68726792478765) (lf 10940039198)) (node (lf 12550627467) (lf 130855844003982) (lf 1711438235534458972) (lf 827459)) (node (lf 6715398561535624495238) (lf 135804116066455) (lf 3522871) (lf 6715398561535624495238))) (node (node (lf 25840603750411) (lf 11437260579116744491030) (lf 893029) (lf 3383707)) (node (lf 100615985504407) (lf 7047159881) (lf 1958123) (lf 12215148598)) (node (lf 86441664369572064459407374) (lf 15101206673) (lf 3195139) (lf 131956428636256)) (node (lf 58827026571307) (lf 14564384921) (lf 3293509) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 1360121175480811534) (lf 68725987057749) (lf 3408225)) (node (lf 114908697059469) (lf 2072763) (lf 9076870068535266164902) (lf 138548129792016)) (node (lf 119307280507029) (lf 15772246155) (lf 203417436438578) (lf 123156980039726)) (node (lf 417827) (lf 7852499029) (lf 3391773) (lf 417827))) (node (node (lf 900812294652502150) (lf 1466419) (lf 123709890928797) (lf 3441003)) (node (lf 12013723795) (lf 680003) (lf 1630362445917274154) (lf 10469269532)) (node (lf 87421711769739) (lf 15906611405) (lf 16577798361) (lf 138550679928886)) (node (lf 56628540153895) (lf 47834326425623) (lf 3326251) (lf 56628540153895))) (node (node (lf 13624369291) (lf 3825639475) (lf 123709890961617) (lf 3277173)) (node (lf 30238650343447) (lf 15503794375) (lf 139104396091627) (lf 10603749406)) (node (lf 10478164982626875768844) (lf 62128917192781) (lf 139104597410012) (lf 16912449603)) (node (lf 1384489) (lf 1108003719927611542) (lf 3326265) (lf 1384489))) (node (node (lf 9731956875) (lf 135252212498582) (lf 1941733) (lf 3506559)) (node (lf 118209782161559) (lf 13490512009) (lf 1958063) (lf 14362001443)) (node (lf 10671571086) (lf 132506252353737) (lf 3326211) (lf 15705350250)) (node (lf 58827026554891) (lf 15101272265) (lf 3342663) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a3c9c30105a1 0x87a3cac35b05f2 0x19dc316479780ea 0x169633b85a48f33) (w 0x1e6e31886650b89 0x21c3cec36d06ad 0x1e8633b85c08f3f 0x1e8e2c686750acd)) (q (w 0x159c30e86770ce9 0x17823d3c45b0f4b 0xd9c34347a98cee 0x161c31947ab8dda) (w 0x10423d7c48d0f5b 0x9c1ac47b18636 0x1ed619987928f67 0x19dc32347b786b2))) (q (q (w 0xb4233ac6750f73 0xca3ddc36d06e6 0x16ba3dec349060a 0x18942c847bf8b16) (w 0x1f060e1821c8b23 0x159a3e1c7a10c8d 0x162c34047c58cfe 0x16aa2d7c5af0ace)) (q (w 0xd6a2d5c5c70c9a 0xb4c1ac47c785a6 0x1f2e07a81808f93 0x1f361b3819708b5) (w 0x87a3dbc7b706b5 0x1b6436e87cf83fa 0xbe418083dc8fa3 0x18b63dc862c8fa7)))) (q (q (q (w 0x1ee617c836b05a1 0xadc0c680df02e9 0x1f5e26f85168fab 0x118c23283a10f69) (w 0x1f6e20b84150fb3 0x187a3eec3f70a91 0x5f23efc66d0cde 0x3e40c047e181f2)) (q (w 0x1b643f0871c8fc7 0x1f9e04a817e8fcb 0x1c5a3f4c7010025 0x22400947eb812a) (w 0x19aa3f6c7170dee 0x189431147ef8b1a 0x1204201854a8fe3 0x16142e947f388fa))) (q (q (w 0x1fd615786dc8ba7 0x1fde0a281470025 0x1fda3fcc66f0bc5 0x4a3fbc1490df6) (w 0x1c1400947fb8e2a 0x1ffe37d80128ffb 0x17e2400c13d027e 0x200e2dc82c30b02)) (q (w 0x10f4402c36f05a1 0x201e23184670882 0x2012404c2e306a5 0xe440094805885a) (w 0x19ee33d85669017 0x10f6220843d05a1 0x110621b8313082d 0x1ff2406c5870b8d))))) (q (q (q (q (w 0x22c009480f8116 0x204640784490e02 0x5fc0be80ef01f2 0x205604a871e9027) (w 0x1c72405c80b0835 0x205640a8449012a 0x4a40bc36905a1 0xdbc40cc2d10e0e)) (q (w 0x20760a880129037 0x19dc2e7481f829a 0x208629e827c8b9f 0x208e23f84810abd) (w 0x10bc23284110f6a 0x18563328614904b 0x19dc30848278b52 0x20a637b80128c23))) (q (q (w 0x159c2e3864d0cf9 0x482415c2210b8f 0x162c2e5482d81ee 0xb42417c2210b97) (w 0x91c13b4831886e 0x20d6337866c9067 0x151a41bc5890b59 0xabc419483987ee)) (q (w 0x176c33485b29077 0x2540c145db8356 0x20fe11781b6907b 0x10ac16848418536) (w 0x1bdc42087169087 0x1c72422c72d0e6e 0x1d0c3b287011082 0x211e045817e9083)))) (q (q (q (w 0x16b411085890b91 0x1d9438081b68b13 0x21262f782c28b5b 0x1c563c28715036d) (w 0x16060d585810b71 0x16e62c186550a3d 0xc7420b46138c26 0x213606084149097)) (q (w 0x52c427c0ef02f9 0x113422486e290a3 0x1d14224874290a7 0x68c0d3828090ab) (w 0x216627f856a90af 0xa3442dc7f90ba1 0x1f7c22e485d84ee 0x2186123885c90bf))) (q (q (w 0x5f2431c2470519 0x219e0808865829a 0x1d9a434c2dd06b1 0x5ba435c76b0956) (w 0x7bc0db416f8b12 0x16262a3854904d6 0x21b60d181a704f5 0x100c29b87f30b12)) (q (w 0xec40b180d88b13 0x11343b2416384d2 0x99413d47f38dce 0x58e05a816290df) (w 0x21c6095812908c6 0x21ce36c82b30e31 0x21cc15c82b10db9 0x744437883e90e7)))))) (q (q (q (q (q (w 0x58406c483f90da 0x5f41d68269016e 0x21b607b882d10e2 0x4a438c31d0821) (w 0x215c00948758de6 0x112c37048578a7a 0x1ba243bc8530ec2 0x1baa43cc7730896)) (q (w 0x11ac3ba487b88d6 0x21fe43d844b10fb 0x2206373844b0ee1 0x220e382844b0dad) (w 0xae411085ab02e9 0x76e0d181da8b57 0x1d2c37481330d9d 0x19fe312867e910b))) (q (q (w 0x15122d7c5af02e9 0x192a443c47d0902 0xcec275464b8b0e 0xb2c1c1488988fe) (w 0x19dc31d488b858e 0x3d4077881c911b 0xd62447c18102fe 0x7f4147489185ce)) (q (w 0x22563e185089127 0x194a44bc6650cad 0xb9401946778cee 0x226604880128067) (w 0x226e25d888d0cd5 0x227632a866f0ba1 0xd6a329c7ef0ca5 0x54c0bf47ef85ca)))) (q (q (q (w 0x4240818012913f 0x106c0c1831d1143 0x22961ae83589147 0x2072453c47f09d1) (w 0x6040bf80bd0212 0x21960818864903b 0x22a604580910026 0x228e0c183d51145)) (q (w 0x18cc29083bb0919 0x17542c185870caa 0x84c14c43bb8ba2 0x18ce0a9808b0bab) (w 0x15ca455c70510a6 0x142d888ad8cce 0x7dc0ff88af8356 0x1b7404286909163))) (q (q (w 0x203e048880e9167 0x195245ac53510ed 0x40c0be48b78cde 0x91c45587449173) (w 0x14cc3b948ab847e 0x1d0c04a86329177 0x18ce22488770e02 0x1d9a45ec0db02f9)) (q (w 0x230629a88bf8a66 0x14f437b88a90db5 0x23160fe82229187 0x1cca463c5370e61) (w 0x4040be48c98a6e 0x147444e82769197 0x22ac3b0489d8aca 0x1ccc43b88150432))))) (q (q (q (q (w 0x18bc24648ab8a6e 0x227432a83c10b06 0x19bc31748cd8a3a 0xf04290848d0caa) (w 0xeec13b43bd877a 0x1ccc0e183bb877a 0x159423585371156 0x21dc40a87610eea)) (q (w 0xf21dec5351176 0x91c31943c18612 0x1fa406d80bf113a 0x21dc224808b0122) (w 0x70c3f4814d02fa 0x21dc40a80910116 0xef422488c108d6 0x22a437546338a6a))) (q (q (w 0x145a44ec70d0ed2 0xd4c3b5831309d2 0xf8422e835d06ce 0x122416984a30a96) (w 0x161430e8631091a 0x15a42e085c50b1a 0x14d43b288c10ac2 0x159411044e98892)) (q (w 0x14d443b881500de 0x170618784ba8b0b 0x10742a7863d082e 0x16142e184e90b06) (w 0x148c40986af032e 0x53404286930eda 0x112404580910fd2 0x70c29a8877077a)))) (q (q (q (w 0x230443b881508d6 0x112c44e86330a6a 0x1fa2274c3bd0892 0x1cc4048808b10ce) (w 0x112c27488c310ee 0x121dec3bd0892 0xbaa274c5750ae6 0xd5c29d857385f2)) (q (w 0x3418e811506b6 0x4a2bac569000e 0x5fa2c2c1070202 0x85411646338286) (w 0xef40bf88769027 0x1c740e1886090cf 0x36c0168215045a 0x4b438085650ad2))) (q (q (w 0x5440a687e902a6 0x215446388c10302 0xef443b886702a6 0x15d62ba818290c3) (w 0xc424b853703b9 0xc3c25f81f3045a 0x142c1ae835706b2 0x16342c1863b0c92)) (q (w 0x133c2ab866b0cda 0x15a411782330eee 0x18ee3ba87050ac2 0x21360a6884d0305) (w 0x204a2bac1510ae9 0x54c0c08569005a 0x107442687fd02fe 0x1c1444785750c76))))))) (q (q (q (q (q (q (w 0x11243bc88770892 0x9da31dc3bd10c2 0x203410e485b90b6 0x219e14581c30bce) (w 0x7f429982470ee6 0x227c3a284490aca 0x1c7c3ba85370e66 0x11241de88770c76)) (q (w 0x5343fe43bd90c2 0xd6c2b983568c77 0x218623584c08ae7 0x178c44ec66f0b85) (w 0x3dc2ba85849153 0x230e1d184468aeb 0x8b2463c24704e5 0x233e2b481a3034a))) (q (q (w 0x204e46785691025 0x1020ecc1a303b1 0x1060ec8033060a 0x1052468c00b1039) (w 0x18420d48d382a6 0x235e189835a91ab 0xb421dec5350779 0xd4c27588d986e2)) (q (w 0x105c1e8838d067e 0xa4246dc5690836 0x88a46ec565048e 0x162c2f448df8386) (w 0x130c26685568b17 0x1db4364846f084e 0xd6c17282e70eca 0x4c22485610ad2)))) (q (q (q (w 0x22d41de814d0286 0x6941de805d0636 0x17a62f0858d0cd6 0xc6c3b2846f0985) (w 0x133446084831146 0x15842b484270aae 0x228c36448e18892 0x2384451876c91c7)) (q (w 0x11241de863311c6 0x19ac0d285e9116a 0x202a2f4c5e10b1a 0x22fa405c31b0122) (w 0x159440a82230386 0x170c0f988b50892 0x17a403785e30b06 0x16440545e98a6a))) (q (q (w 0x202e45a81a5077a 0x228e1ea88d50025 0x202c0c181090206 0xe4a405c1a5116a) (w 0xe8c0be88d58182 0xc6c470c41b082e 0x17a446e812d1016 0x17a60f988b5077a)) (q (w 0x2382405c0c102f9 0xef43a1831b02a6 0x22e4470c8b50892 0x22d2471c8b50bd2) (w 0x42445148e582fa 0x17a447088e311ca 0x1fba451c8b5034a 0x534009831b0122))))) (q (q (q (q (w 0xef42b488a300ba 0x6942f488e1116a 0x228e06d81828bd3 0x83c00980950fdd) (w 0x236c0a9805d029a 0x1cdc237831b0986 0x6942b4853d0a72 0x238e11988888fdf)) (q (w 0x174107809506ae 0x11bc26188e1050e 0x1d940d287310a76 0x22d43f7831b0ad2) (w 0x23961de85e90892 0x34080883d041d 0x106c20b83a30726 0x1cc418d828711ca))) (q (q (w 0xef42f487ef11c2 0x17a60d288b50892 0x22fa3f7c1c30919 0xc6c265846f0906) (w 0xef42b487650e02 0x11ba2f4c5e90892 0x19aa45fc1a908f6 0x14d42f448e18f52)) (q (w 0x239604881808bd3 0x132a473c2990e89 0x23a62b4805d00be 0xd6a471c8e3041d) (w 0x238c26148eb8636 0xb9c23785690996 0x15a418d835b06ae 0x17a43b88705077a)))) (q (q (q (w 0x5340a887fd0122 0x238e45a85e902a6 0x15a418d88db0985 0x238c46dc539117e) (w 0x23b62f483bd0ee2 0x23be02c805b0995 0x2044405c80b0835 0x23b443b80910636)) (q (w 0x2352476c8e3077a 0x236c43b48d587aa 0x238c2f48771077a 0x105c1d188d491b7) (w 0x23b446d81830836 0xef61de831b11c6 0x23562b083670a19 0x157a46dc4df0989))) (q (q (w 0x178c46e48e38a46 0x1a8c22586b091db 0x23ce185854a91e3 0x23d629b85350e61) (w 0x1b6a47bc8c90892 0x4a47cc7330896 0x54c0a6820f011e 0x207402c88a102fa)) (q (w 0x15a445f84cb034a 0x91c29048fb8a72 0x23fe299846e91fb 0x20c2237c1a908dd) (w 0x240620888318866 0x87a481c81f0835 0x15942b0871f112a 0x5541c8841a912b)))))) (q (q (q (q (q (w 0x237e2b288de920b 0x138c208843305a1 0xd6c26183d105ba 0x21dc440853908de) (w 0x11be18d83bd0ad2 0xbc3f484490ff9 0x5341ad890787ae 0x11bc0bf818102a2)) (q (w 0x202a237c31b0ad2 0x23ec4088909829a 0x22d4237831b0122 0x220e441801288df) (w 0x238a32ac89d0ca9 0x1b6247dc51b099a 0x1052485c71f0896 0xc7420d490d82aa))) (q (q (w 0x104416e8830921f 0x1dd422586ea9223 0x193632686409227 0x237426089158bce) (w 0x157a48bc74503fa 0xb40ee491984d6 0x246e2b4822d03d2 0x204c48ec05d0459)) (q (w 0x70c38f891f8ad2 0x1bec40e49218372 0x248e337863c903b 0x160c317846b0919) (w 0x7f42b282910bc6 0x247c3b3871d0386 0x215401882e7048e 0x4b40a881530fd2)))) (q (q (q (w 0xb4c45a884d082e 0x15a41ad846f0ed2 0x245425e49258a6a 0x249e0fe8915851e) (w 0x133448f846b0e3a 0x14ec2af80310ece 0x1cc41d287e910aa 0xe4c096815102a6)) (q (w 0x10444268417124a 0x15943b487651062 0xbe445a846f077a 0x15a429a835b06ae) (w 0x1c7c2358926924b 0xb9c266891f0ee6 0x4c42a855f0062 0x4b40a88153074a))) (q (q (w 0x104442684170726 0x1c143b887751062 0xd5c17c89250892 0xef42b2856906b6) (w 0x1c1629a88b508de 0x213448381811169 0x241e382831d116a 0xef42af851309cd)) (q (w 0x11bc3b887050626 0x144e2b4890706b2 0x245a483c3a50725 0x233248bc77308d6) (w 0x1dcc123892108d6 0x241c20a85331192 0xa7c42a85130a46 0x14d445a83bd109a))))) (q (q (q (q (w 0x144e23784490eea 0x144c464c40d02fd 0xef2289c8b50e0a 0x218446048cd853e) (w 0x17462e885830c7a 0x1c7448d84831181 0xc3c2e881f303fa 0x233442a846f0ed2)) (q (w 0x22d438287010aea 0x22d22e8c5350a26 0x70c460486182fe 0x178c14748339066) (w 0x174441949078b06 0x4c01688130e3a 0x15d43988861029a 0xc7445a856501b6))) (q (q (w 0x144c380846f0e0a 0x60429a88cd10aa 0x199431f4513916a 0x15d628d84c10cae) (w 0x23522e8c58b0515 0x1f0c10f46578c96 0x16140be470591aa 0x24448480128b0b)) (q (w 0x22d4289808b0e02 0x20ce44e863c8f87 0x21862b284c1043e 0xef40fe829f0e85) (w 0x144c2378769102a 0x11ac3b443bd916a 0x1cc244ec8c108de 0x160c2e188df0b0a)))) (q (q (q (w 0xef444e84c10c7a 0x1bc46087c3061e 0x53440a846f0ed2 0x22c38080910026) (w 0x22621dec8b50a26 0xa622c2c6f70116 0x160c476463d82a6 0x14d41de46f78b86)) (q (w 0x182e333860a877b 0x70c455846b0775 0x144c1d988150aca 0xef42248775116a) (w 0x199c30043bb88de 0xb0c18885ef08df 0x22ec1dd88f68a27 0x20121ddc3bd0892))) (q (q (w 0x118c23383bd8856 0x24404a88748c03 0x5f402b814d0e03 0xc6c20d47c38302) (w 0x1bec44c888e900b 0x205604887ca8df7 0x175614c81a50ba9 0xf72447c4cf0aad)) (q (w 0x142a44cc3ed05ba 0x1994318489d899e 0x13ec171835a8c63 0x202627d88088ccb) (w 0x1042455c42d05a1 0x10ac20848b5885a 0x23361d482d09177 0x23b619c87d307b6)))))))) (q (q (q (q (q (q (q (w 0x23de014803106a9 0x1052484c2dd06a5 0xd3c2b54921866a 0x249e1a3856a924b) (w 0xfb61f483ed05a1 0xf7a494c4f10ad5 0xffc168492b85ca 0x24be17d82d0925b)) (q (w 0x22fa498c23f0501 0xb42499c4c909ea 0x121425e49358746 0x170c3208509043a) (w 0x16342c185870c8e 0xa3c2f085e30bce 0x7f42b28561099e 0x161e21588aa890b))) (q (q (w 0xa622c6c5651229 0x23ec25d45e1847e 0x22ae29185428c83 0x7bc2a448fb8946) (w 0x82e105822c922b 0x155a49bc31b06a5 0xd5244dc5611136 0x24e640f8179005e)) (q (w 0x1c8a481c02f1205 0x1e143bf8749090a 0xb44242c7830ef6 0xdd427d84ff09ee) (w 0x5e449c835b06de 0x240c20d812d02a6 0x1e16208842f085a 0x5e4216881b06a9)))) (q (q (q (w 0x205a40dc41b0822 0xbec40d481786de 0x1194233842d1032 0x3c0088707102e) (w 0x1e1645d87850016 0x6bc208842f0559 0x2440a18153103e 0x1e163c2818102fa)) (q (w 0x206e1bb808506a9 0x22ee27f809506b5 0xf62352c6a50025 0x240e2b484670696) (w 0x29249cc1b10479 0xfe03e8235007e 0xb0c00288ad0bdd 0x6b60d680128bdf))) (q (q (w 0x102c456c3ef08c5 0xdfe1bf82d09277 0xb4249ec5690a91 0x10b449e847d0606) (w 0x5f41e6846708c6 0x5fa49dc38d1276 0x16c450493f80fa 0x207c20d817d02fe)) (q (w 0x10b448183ed0e0e 0xfa440c47079276 0xccc02f814d0602 0x104420a846508c6) (w 0x1632383c93b0e0e 0xfbc1ee458d83fa 0x1c1c08481810056 0xce423147078ad2))))) (q (q (q (q (w 0x128c2a2481988ce 0x602481c489103f 0x25060bf893b817a 0x3044a1c3510835) (w 0x25160a6817d02fe 0x87a4a3c8030355 0x160e2f185830b86 0x25260fe85e3851e)) (q (w 0x119c4a5c3030a91 0x11941808462929b 0x25461d5855e929f 0xe4a4a9c3a10821) (w 0xd343c284670742 0x1c1e4a2870706a2 0x2516206840b0f09 0xe8440b88230909))) (q (q (w 0x119423183470f0a 0x13fc27884f7128a 0x5fc0a9812d09f6 0xd9c22d43478e0e) (w 0x1c1e0458180890b 0x105a3c2c6250c9d 0x24da4a2c437062e 0x1d4347495589ee)) (q (w 0x248420d49578e2e 0x113407081709243 0x946128827c92b3 0x115a4adc37d08c9) (w 0xbe424f495d8f4a 0xfbc1ed495f8606 0x1304144852092c3 0x259626784ba92c7)))) (q (q (q (w 0xb424b3c5330a89 0x24b24b4c40107f6 0xdec1bf492d87f2 0xacc099817086ff) (w 0x1a0c0c386a092d7 0xe1c120894692db 0x25c617183de92df 0x25ce27f81e90459)) (q (w 0x25d602f805706ad 0x188a4bbc4e30985 0xd8c28346238f0a 0xe744014785894a) (w 0x7a40ed48038356 0x25ee0c686a692f3 0xf1c2b3867f0c2d 0x25f633c85668cff))) (q (q (w 0x19e24bfc42712b9 0x159c336c66d0cde 0x17e62fc82c28cf3 0x1c5a4c0c0350241) (w 0x18b42434983856e 0x189430b49858a0e 0x159c33685568c2f 0x3b415b867e8cdb)) (q (w 0x261e2c586808cff 0x175a4c4c5670522 0x9cc34085d78bda 0xbc1ed498b8ace) (w 0xac1a9498d87b2 0x9c1ad498f86ae 0x263a4c8c92b05ca 0x175c13b499386ea)))))) (q (q (q (q (q (w 0xd4c4c782ea932b 0x26661f78546932f 0x9ec13e802d03b5 0x267631884869337) (w 0x11824cfc0ed02e1 0x159a4d0c33f0676 0xa7c43946758cea 0x269625785489347)) (q (w 0x150a2f9c5f30585 0x25ec36c49a78956 0x4c45080f312f7 0xc5c45a46f38de6) (w 0x22d60f584b69143 0x17dc16149a984fe 0x26ae0c484568bef 0x121c24681e30951))) (q (q (w 0x26be11d868c935b 0x55c20d49b1831e 0x261e4c385669367 0x1c62139c0ed04e5) (w 0x261c14649b5855e 0x260e4c186d8930f 0x26de23283a908cd 0xf624dcc42b0f61)) (q (w 0x113c2f449bb85c6 0x96e0d3825a8bd3 0x14c20ebc1a303ad 0x6a423845318902) (w 0x9660d3825888e3 0x842107c1a5041d 0x69410a4211834a 0x84e0d28212842b)))) (q (q (q (w 0x95a0eec1a303b9 0x11fc2734257834e 0x12de23e84b689cf 0x1c02275c47f09d5) (w 0x6a447f47018116 0x269e29989a691ff 0x8124b8c53912e1 0xaf41884205833a)) (q (w 0x11d623a84a88623 0x932254c4790a51 0xafc1c5424d833e 0x80e0ce82028717) (w 0xb6a0e4c19b0391 0xaec16c42db8576 0x11b60d0846c85b3 0x21da294c44b0fa9))) (q (q (w 0x161447c47d59022 0x1e7e27f879e8b0b 0x1ef2105c0890415 0x15c43e647bd85c2) (w 0x2046467891a8f9b 0x2692242c5710909 0xadc4cf48cf8a66 0x1f4643987d09237)) (q (w 0x22c242ec2af10b9 0xafc4b748b1833a 0x15f62be800492df 0x122bfc57f0009) (w 0x15e400245778aee 0x162bd80048af3 0x6aa059c5950165 0x16cc0d5457b8b62))))) (q (q (q (q (w 0x16c62da81aa8b2b 0xb0a0d5c5b70355 0x17d416145b38be2 0x16d634085668587) (w 0x167a2b3c67d0acd 0x1894059459f8cde 0x164e2f685928167 0x17ea2d1c5ed0b45)) (q (w 0x199c2de45b78cce 0x17b633486028b7b 0x16522bbc6690aed 0x19a42d945958cd2) (w 0x15e633185788b67 0x17ca2d8c6630b61 0x191430345f18cc6 0x1632280048be7))) (q (q (w 0x15f2161c6450585 0x186c2fb457d8c36 0x16662f585988beb 0x177a2dfc5eb0b7d) (w 0x17ac2bf45df8bd6 0x68e0d180128aff 0x4a0d7c1af0025 0x66400941a98352)) (q (w 0x6960d280128333 0x4a0d3c1a70025 0x1b5c00945eb8dfa 0x17ee38480128bef) (w 0x4a301c7110025 0x1c3400946078d82 0x4e34580128c37 0x6da005c00b036d)))) (q (q (q (w 0x440db400f801e 0x11cc160846c8023 0x11b623d8470836f 0x264a105c4f90415) (w 0x113448d447189e2 0x189629d883e88e7 0x19fa322c2b11125 0x67c4b74663889a)) (q (w 0x3c00581a68ccf 0x19be27883568cd3 0x175233ec0c104f9 0xd5233fc00d018a) (w 0x19d4285468185a6 0x1a2e18989968ceb 0x15aa360c12d02fd 0x13bc2b546d789f6))) (q (q (w 0x1c260b986d88dfb 0x159a386c8a70a2d 0x1c9c39489650c9a 0x3ac073857e8e23) (w 0x5fc0298164907f 0x9a406b4053827e 0x229e0be8165016a 0x84a48dc44312b5)) (q (w 0x25be0bf829900b2 0x3c008800b10e9 0x1ca4267866c9327 0x133c33a466d8e4e) (w 0x269602b8096933f 0x10524dec0510621 0xf1409689bf870a 0x270e1ba84649383))))))) (q (q (q (q (q (q (w 0x27163e2883702e1 0x15524e3c4f50ad5 0x14d44cc46798cf2 0x210e39188429333) (w 0x21d24e4c4f70ad5 0x130a4e5c1070202 0xd1445f89cd89d6 0xf124e7c3d91376)) (q (w 0x148c28d49d181c6 0x275629d856a93a7 0x16c43a49d789de 0x210e421846293b3) (w 0x6024eac4f513a9 0x2f443a40818102 0xd6a4edc3db131a 0x21d24eec31b09ee))) (q (q (w 0x104420a80bd00be 0x277e1c683db131a 0x103c4ba898f10e9 0x278e0c5895893c3) (w 0x251a4f2c1070301 0x22f226cc4db09b2 0x53443a48bd825a 0xfe4421494782a2)) (q (w 0x157a421c72305a2 0x105a4f3c52b09ce 0x14ac2af49e9825a 0x273618d89cc93d7) (w 0x264a33ec0c70cf9 0x7c409449938e46 0x25461d4895093db 0x145a4f7c1b70a39)))) (q (q (q (w 0x26ba4f8c2fd05f2 0x8d44c949af832a 0x65434689f38552 0x17c430c842893eb) (w 0x146c058838a8853 0xc5c26146198a3a 0x51c43a49f789c2 0x27e620884170722)) (q (w 0x25ea3ebc4ed0fad 0x1bce379810901fa 0x12ea4bdc39110e9 0x5f2193c32f064e) (w 0xbf424d432f82a6 0x109c4d549fb8942 0x5240a986c30db2 0x14e417483dc9357))) (q (q (w 0x27f6132825885d3 0xc1c3eb49ff8532 0x3141c947d78602 0xc5c4508a01882e) (w 0x118a450c2cb085a 0x30c13e4a0392d2 0x281e1bf8464940b 0xe4c33fc0c70cfd)) (q (w 0x4a40b1812a9413 0x282e1c2851e82c7 0x4a409580b501b1 0x2836299856a816b) (w 0x271a507c1430d85 0x10d416849c78a66 0xcfc2754a118872 0x13b42b54a138986))))) (q (q (q (q (w 0x1e963d28458942b 0x1a9c03e81970d19 0x5f43f2817f0de6 0x1bf23f2c71d0db2) (w 0x50c0be4a178a66 0x146c2a784ba9433 0x105420b8385061e 0x286e21386c30286)) (q (w 0x155a50ec3cb0825 0x1f7e21384590fbe 0x75a50fc99f0e51 0xc3c3204a218062) (w 0x190620a8417070a 0x288624d8a210931 0xb42511c3850821 0x83a512c3f307d6))) (q (q (w 0x28a62658a2780ba 0xb42256c4ad0931 0x1522515c40507fa 0x1512516c4ab0a66) (w 0xce43c94a2f8a46 0x12c42a447938752 0x138627085169463 0x1042519c5310a8d)) (q (w 0x128c2a44a019402 0x25ee4bd83d8946b 0xe4451bc1450829 0xc664fc831910ea) (w 0x121a51cc9d71441 0x14b42a24a3b946a 0x25de18b8976947b 0x251427182970991)))) (q (q (q (w 0x16f41014a3f862e 0x10bc23142038af6 0x19ec44b851a8b7b 0x28043da84649483) (w 0x24b421683f91487 0x291e251848a948b 0x9ac2984a498a86 0xb1c16588429497)) (q (w 0x12dc0d885309087 0x13861bf84e0949b 0x293e19f83370821 0x5fa528c33905a1) (w 0xb2c5004a53810a 0x1f9252ac9cd1426 0x6340c986d9141e 0xfdc353895d0fcb))) (q (q (w 0x19b2507c3e10766 0x1cac4e4856b09e2 0x13ec17184988cdb 0x1a340a18a5294af) (w 0x64c0cb86d90d86 0x1442894a59831a 0x154425e852500a3 0xff434582d08a27)) (q (w 0x1154353835d080a 0x1e8c4ae861d14b2 0x265a52dc3e10e46 0x1ec252ec35305f6) (w 0x14d452d4a5f8742 0x1c7c33685690a66 0x1bc38087088cdb 0x29861898a0094b7)))))) (q (q (q (q (q (w 0x10141fe883105a2 0xf8452c895c94c7 0x1c8c5078a630d4e 0x1c22336c66d0e3e) (w 0xe1420d812d128e 0x263c169806f0786 0x121a384c35306ae 0x2024169872508d6)) (q (w 0x14bc2a34a0f86a6 0xb943d983dc8a5f 0x298e29585468f67 0x2996041807f10e9) (w 0x76a533c8bf0985 0x12a2534c4b30956 0x12a628d852104c2 0x146c535c5230a8d))) (q (q (w 0xebc1d287b094db 0x27461f389d094df 0x29824f3c9e705a1 0xb4c4bd4a718596) (w 0x11ac5078487063a 0x25ee3938a350f66 0x1c5c02182490afd 0x3fc37985ff0a42)) (q (w 0xf641ee82d9070a 0x122416982f1003a 0x1c74378871b090e 0x11543f286a7146a) (w 0x133c28942f188b2 0x19ac38d87210e22 0x1c9c4be89230f46 0x1bcc4ae45138e52)))) (q (q (q (w 0x16cc1aa839d063a 0xe442fe851b14ca 0xf641ee82d9070a 0x121c24482d3003a) (w 0x18c438e871b0e42 0xf621cec67b112e 0xc3c28d83851222 0x14142a184bb0a46)) (q (w 0x144c395839d0946 0xd7c1b183670d1a 0xd744bd84f10e52 0x18c444b892305e2) (w 0x1e8c33d897d0c3a 0x1c744e4872708d6 0x27ac16842f18e46 0x29ac2a8439d9062))) (q (q (w 0x1c9c3d1866b099e 0xee42d745138e52 0x11622a8c18912ba 0x1a34379c367032a) (w 0x1b0c2a886d9010a 0x28041aa843b00de 0xb4c3d1861d0766 0x1c5c0df86668aa3)) (q (w 0x146c28e823f04f6 0x134426985470a46 0x6e42a8830f0976 0x128c243848905aa) (w 0x225c318846b0e42 0x15244be89230cf6 0x1ca4289872b14c6 0x2724393856b09e2))))) (q (q (q (q (w 0x28ea289c72505e2 0x11545368551876a 0x18c444b851306ba 0x11ac3d1867b0c3a) (w 0x1c9417889c90e4e 0xbc6336871f0dae 0x20243d989d906b1 0x251c36c451385c6)) (q (w 0xe141db841b02ea 0x25ee18d8a548fcb 0x296a4ecc5230a95 0x14c42a549eb825a) (w 0x83c2ae84470542 0xb1c17e80591402 0x265c1a98357058a 0xa8618d84cb0986))) (q (q (w 0x1576394835d0ce9 0x1572507c6230a15 0x23fc18d84c3099a 0x105a51dc5690e46) (w 0x29bc2a54a559422 0x28ec1b8850f05a2 0xc6c26182a10676 0x23fc29a85330ad2)) (q (w 0xa8633682f10e46 0x1c243f289d30a95 0x1efc33d88970c2a 0xd5c037898f0b6a) (w 0x29640b186a68a1f 0xbf417f8a010a1e 0x1c744cb8353058e 0xed432f84a88a1f)))) (q (q (q (w 0x14141f184870586 0x2d23f2c45908ae 0xaac154899303da 0xbb43f28a590d4e) (w 0x1334268839d058e 0xc4c38884bb0e56 0x1c84391850f061e 0x18c4235871d0e36)) (q (w 0x25f4491867b112e 0x1c9c39287a30c3a 0x15642a540b58e52 0x12c44f88a010e1a) (w 0x265c1a982c5058e 0x149c120851c8a1f 0x1cac26a85f50356 0xe740df82d5072a))) (q (q (w 0x12c4244848705a2 0x133410b85170946 0xc3c18984bb0982 0x1c8439180b50a1e) (w 0x11ac38e86f10e36 0x248c33d88970c62 0x2d6393872512fa 0x1b0c1cac1950d19)) (q (w 0x1044418843b06e6 0x17d433084a9070a 0x157426784d10e56 0x11ac38d87210e46) (w 0xf9422c867b112e 0x18741ae845507c6 0x1c7429987250f46 0x1b62287c7290a6a))))))))) (q (q (q (q (q (q (q (q (w 0x6540c786c30c66 0x13341ce83730d1a 0xd2438884bb0e56 0x1c8c287830f0626) (w 0x11644be892308d6 0x1c943d1861d06ba 0x1c021cec7270a66 0x1b643e1863301de)) (q (w 0x1a34361850f831e 0x1a9c1ce8379135e 0xd7422a845907ce 0xa843d1861d016a) (w 0x14dc29a87170e3a 0x19b417885690a66 0x3041ee40b58e3e 0xa864dd82e30a26))) (q (q (w 0xc7c265805906ad 0xea452f42f189ee 0x105c1c889ea873b 0x2782289c31b0f62) (w 0x1ec420b8559818a 0x1f1a2aec31b09ee 0x4b406283c314b6 0x13dc3d88417070a)) (q (w 0x4144b8466d8636 0xb4443a81d7071a 0xc1c189831d0052 0x1c8c150880906b2) (w 0x1f1e0f582e309f6 0x17f23f2c3450821 0xaa44c949af8b66 0x2786076817493a7)))) (q (q (q (w 0xb6a4f5c30f06ad 0xcd446649f18036 0x4b40aa8a5a9477 0x30e061841494bf) (w 0x145a3cec3150f39 0xc541a94a73866e 0x23661b588d8862b 0xb441b884b10e19)) (q (w 0xdc448444b189e2 0x29d605684e89213 0x137c3eb895105a1 0xd6c02f817e89bf) (w 0x2546539870c8faf 0x12c2126c5cd0499 0x17d433045cd86d6 0x141c311845a94e7))) (q (q (w 0x128425187c706ba 0x1423e3c2e314ae 0x248c32584bd0f0a 0x11ac4be85670e22) (w 0x1ca4267871b0e42 0x27c42d740518e4e 0x1c4633d8615078e 0x4e425f804b02e5)) (q (w 0x20fc388404b8402 0xd8c2fc88490b6e 0x1c46211841f08a2 0x1c323c2c4ab14ad) (w 0xb4c18984870946 0xf241fc35906ae 0x1efc28940a18142 0x116c172862706b6))))) (q (q (q (q (w 0x157418d835d13f2 0x109c361841d09ee 0x1f1a289c71f016a 0x133c39284fb0a72) (w 0x144c393846d00a2 0x1c7c05a8423083e 0x22fc51445138e52 0xd6c01382e90f8f)) (q (w 0x105c4fc814905ca 0xb42174c4f70636 0x1284181802d0632 0x295c4ef82a107ba) (w 0x1c9427d853905c6 0xf84174846d00a2 0x107c20e87230a26 0x1cac21386c30846))) (q (q (w 0xd6a150c71f016a 0x222c43a8a6505ce 0x280445f80c5028e 0x1ec418d897b082e) (w 0x26fa18cc4f70aba 0xb6c38c83c31356 0x2124000804b0b6e 0x1c8422d83630e22)) (q (w 0x107c20e86f10e36 0x133c38f80b50846 0x185c41b87a30c3a 0x64be89230f8a) (w 0x133c00084510ce9 0x1c7418c872700a2 0x107c20e87290542 0x2d421386c30846)))) (q (q (q (w 0x19b2000c72b0e3e 0x189c30e87bf0c22 0x15741ae871f08b6 0x132a025c0b5083a) (w 0x269c45f82db841e 0x5240a38a6f073a 0xdac1b8841705a2 0x1074391855d0636)) (q (w 0x1c7c05a84270d86 0x14e43c243c389e2 0xc4c1c684b08a27 0x5cc0968417082a) (w 0x16de278883f00de 0x20dc318845b06ba 0x1e8c3e2867b0c3a 0x1c8c289872508d6))) (q (q (w 0x1c9c38f80b5083a 0x277c2e6466d8e3a 0x18c439185350b6e 0x11ac3e2867b106e) (w 0x19b41f085130e4a 0x1c9c05a841d0e3a 0x16de50b80008a27 0x121c27482f51091)) (q (w 0x5cc07583bf0092 0xe1420a812d138a 0x153c28e851b0162 0x1c2418784c10976) (w 0x22dc318845b06ba 0x187441b86171246 0x1e8c3e2897d0cf6 0x1c842db872508d6)))))) (q (q (q (q (q (w 0x107c20e86f10e36 0x13c438f80b50846 0xf0c23685130e4e 0x28e2058c0010e56) (w 0x16de46785330956 0x16bc4e2804714e9 0xed41dc82d70a42 0x19ec45b8631135a)) (q (w 0x16dc392846b12fa 0xf9442485f50c72 0x11b428980b107c2 0x140427883c30e4e) (w 0x1bc438d87210002 0x1c7c05a8423083e 0xd9c33a40018e56 0x2c63938729099e))) (q (q (w 0xb44380837110d1 0xa841c6839109e2 0x105c18984150e46 0x1b0c00086d90286) (w 0x2d4395841d084e 0x228c1e242a18e3e 0x1f143468617010a 0x1c7450b81430162)) (q (w 0xc6c20a83850542 0x1b6420e8143082e 0x2d421386c30002 0x286a058c71f0e56) (w 0x11ac4be8923116e 0x50c20b831b0e4e 0x2d420e84270d86 0x285c50f42a18e3e)))) (q (q (q (w 0xa8439280b108a2 0x50c20b831b0e4e 0x1b0c20e80010db2 0x1c7c05a872b084e) (w 0xf7406089ba8003 0x25c2058c2e30a72 0x12b21dcc0c5017a 0x1b621e1c4fb05be)) (q (w 0x4b452d8173029a 0x14cc36b445180de 0x141428b8728895b 0x133416984870946) (w 0x114425d835d06b2 0x20dc491863108b6 0x1f144be867b0c3a 0xc3c393846b0f46))) (q (q (w 0x1c7c20884150f62 0x12b439280b5083a 0x19041ae85588a27 0x187449188b708b6) (w 0x1c9c23587a312fa 0x15fc10087188ab3 0x7430c8389053e 0x157c24384890a46)) (q (w 0x130425d84cd0a0a 0x17e4424830f0c16 0x1c841c283970822 0xc9c20e86f10e36) (w 0x29cc25445b788d6 0xd8c2db851b073e 0x22dc318845b064e 0x25f433d861d1246))))) (q (q (q (q (w 0x1c9c394846b0f46 0x1c6c39084f709e2 0x42a680b50e3e 0x297a2dbc4ad0e4a) (w 0x189c107835b0f7e 0x1c7422d88e907a2 0x12c1ae84170996 0x107438f855d0636)) (q (w 0x144c25688bf016a 0x144c2ac85b70ad6 0x2d420e871f0b6e 0x12e25687250002) (w 0x132c4748297041d 0x107418d856b082e 0xf4605a84ad117e 0xb42289c87113b5))) (q (q (w 0x14dc38b45598676 0x147430c86670b6f 0x2124291860b0a36 0x133417b81e30abe) (w 0x12ec243848d042e 0xd6418782d30982 0x11ac38d872106ae 0x18c44be88b71246)) (q (w 0x1c720f1c7250cf6 0x1ef44f342178a6a 0xc4c0dc850101ea 0x104424689ad128e) (w 0x11cc1c283b50db2 0x18e433087170952 0xf9c2fa86a70a6e 0x15ac0f1821707ca)))) (q (q (q (w 0xc9c320812d08a2 0x20dc49188b70c62 0x11ac3e2897d0cf6 0x1c8439183d10e4e) (w 0x153420e871f0e36 0xe6c25687250002 0x29b20f1c0b50096 0x12a210bc513070a)) (q (w 0xf942fa86610aa2 0x153438d87210e3a 0x85c392846b07c2 0x22dc31883270c82) (w 0x11ac4be867b1246 0x78c2b484f70e4e 0x1c9402583e10736 0x2d420e871f095a))) (q (q (w 0x26a42a240018002 0x1432025c547079a 0x78e1b384850c46 0x85e18c839d05d1) (w 0xba652c850f0d4d 0x14415089b10db1 0x10742ae8a0d0e4a 0x2d43958423083e)) (q (w 0x142150c71f0002 0x28341688725042e 0xa841bc836d06e6 0x107439182e90d1a) (w 0x1b0c211841f0002 0x1c7c05a872b084e 0x13c40288724842f 0x107c10b84f709f6))))))) (q (q (q (q (q (q (w 0x1c7c05a872b0846 0x2d609e817a80a3 0x1a320bdc9f300a1 0x27d4361817b05d2) (w 0x602880010e3e 0x4028c42d1259 0x210c40b84650e46 0x29820bdc7230002)) (q (w 0x5ec2334217885a 0x1c8c0008843102e 0xfbc2168a008003 0x8fc13d417b925a) (w 0xba621784648543 0x274a18cc4b313a5 0x14b42a54327846e 0xc6618c82371326))) (q (q (w 0xed62af87930a85 0x10f21e8c29b0e31 0x1146233846507fe 0x15aa287c58b051d) (w 0xc9c39445138a6a 0x42b7872b0ae2 0xfe42168a06864f 0x15b43948551925a)) (q (w 0xba4395455d8e46 0x4193871f0aba 0xfe41998a0085d3 0x10bc174892d07de) (w 0xc9c38f855d0e56 0x2982174c0010e46 0x24b41f783f9085e 0x17361b4892c8abb)))) (q (q (q (w 0x15bc39483190e55 0x119c38f43198ae2 0xc6617480010632 0x1ca41bf842b08c5) (w 0x1cac2b7856d0e3e 0xc6417480010e46 0xc66193871e8003 0xc6417485bd0001)) (q (w 0x157c2a085168003 0xebc52542e989ca 0x5440bf43198a8e 0x21d403ec07d064f) (w 0x9ec13e81d50202 0x1c6443982af0e2e 0x264c11e829b04ca 0x14fc18381ef096e))) (q (q (w 0xeac29844e58002 0x15aa305c5450beb 0x283c24246198a6e 0xabc2db462386ce) (w 0xa6c13587190a8a 0x9fc080825a8cc3 0xabc38b853704f6 0x1b0a333c71910e6)) (q (w 0x129426c466d832a 0x271c29385250e4a 0x20d4393850d0aaa 0x188430f84cf0c96) (w 0x109c0ca84570c46 0x1a3414e83670d86 0x77c0f482350cce 0x1bc438d87211326))))) (q (q (q (q (w 0xf8439587290ac6 0x139438f80010cc2 0x188e042818089cb 0xf42330c1ef0a95) (w 0x7bc38b8993055e 0xf462a3854b0a6e 0x187c41a85550a46 0xe9c20946758ac6)) (q (w 0x21d4029805b01ae 0x5f446580f7004e 0xabc31981430e2e 0xa74153871910e6) (w 0x1b6620e84270d86 0xa7433646758cea 0x1a341b3866708b2 0x9ac4c981e9046a))) (q (q (w 0x19d4000856307a2 0xf4639480010db2 0x1caa333c5370a91 0xf46272871f07a2) (w 0x139601680c10345 0x1b12336c13d1051 0x82414c4675832a 0x109c0a186c48db3)) (q (w 0x19b609f866c8de3 0x15fa106c20d0531 0xb42384c1370272 0x106a388c443087e) (w 0x99414c472182a6 0x4400788288e4b 0x132a393c00b0e6e 0x2341ad472b917e)))) (q (q (q (w 0x25cc0ee822c8f0b 0xc6018822c83bb 0x10423dec2150459 0x24b2062c417018a) (w 0x5fa270c3f909c2 0x2541ac48698282 0xbec01782ea9117 0x204c01688289147)) (q (w 0x1f0c3f58153029a 0x1cdc39348138e2e 0x23a61bb84648e4f 0xd5c1ac8335125d) (w 0xf9c47a43358ad2 0x251e1538726925f 0xf5e01783d70229 0xc6c39682b11025))) (q (q (w 0xf5c1ad805f02a6 0x5fc05e86f112ba 0x17a42b785690302 0x1ac0b245e98a9a) (w 0x1bc616f82d080d7 0x8b2409c0571105 0x24a437649718372 0x26a61898a24934f)) (q (w 0x1c124d5c88110ee 0xcec26386ed03e6 0xb4423684a306d6 0x128424f86871216) (w 0x20c049838d0fa6 0x220c4c880270052 0xb8c1ad806f00ae 0x159427d83b91012)))))) (q (q (q (q (q (w 0x112c43b88810776 0x130c3e985588773 0x15aa24fc4f7126e 0x24c447c47058776) (w 0xfdc0f680409263 0xb941ee803304fe 0xd3427d88770776 0xa7c298404189fe)) (q (w 0xeec0ec81b10a8a 0x9f21a6c4fb09fe 0x7f436e834d052a 0x1040dc88b5043a) (w 0x244c1c685650b96 0x21dc27d892b09ee 0x13fc48588810776 0x238c377404189e2))) (q (q (w 0x194432e889d0a36 0xcec20b8041069b 0x15841ae879306da 0xe1417283dd1102) (w 0x21fc48984f10dda 0x21dc1dd892b09ee 0x10616284fb10f2 0x1af21a6c5610699)) (q (w 0x26c0a488e3832a 0xd342e585930fa2 0x1961b3834300ca 0x24c204dc28111f1) (w 0x19dc11085210386 0x159432886470b96 0x19422042818776 0x142c37784cd1062)))) (q (q (q (w 0x1a1c1b38281113a 0xd5447b806f0106 0x22042b082c50082 0x1bb41c282e50dc6) (w 0x244c27f890b09e2 0xeec49584f710fe 0x289427d887910ee 0xeec17283dd1102)) (q (w 0xd32020c70510ee 0x1f92032c5650a1e 0x273a1a6c3df11da 0x22722c9c3d90696) (w 0x244c44786710c96 0xea441886ef0b26 0xd742b08411083a 0x21dc168838d0dda))) (q (q (w 0xf622c9c3bb1102 0x164c1a286719356 0x2204168838d0776 0xdb41b9837910ee) (w 0x164e05e8882868b 0xebc2a347e58826 0xb441dd841111db 0xea420849319102)) (q (w 0x24c644082d11262 0xb94495802706a9 0x1b7443f858c935b 0x12e625c812d02aa) (w 0x238632288e1111d 0x12e444181570dba 0x4b443c8561099e 0x13dc45f8a128973))))) (q (q (q (q (w 0x107420d84b91226 0x24c43cf890b0822 0x202444089010dde 0x21dc1a289ad0dda) (w 0x164c20d49318776 0xb741ef835500fe 0x21dc1dd89ad1262 0x13342c64931868a)) (q (w 0x55c1a186dd0b1b 0x26724d8c12d0816 0x12f449e863f0946 0x11040f986ef099e) (w 0x21fc03489b100c6 0x13dc168890b1226 0xb4c16e83cb09fe 0x220403f835506ae))) (q (q (w 0x1bb41a2880910f2 0x1a643b8931071a 0x2676172808306a9 0x244a4a4c5651291) (w 0x55436e89490f8e 0x21c485841b025a 0x24c4278835700de 0x21dc1a288090722)) (q (w 0x1fc33780688f8f 0x21dc4ce87c71106 0x20c1ac4069868a 0xeec494466f85ca) (w 0x24c641884148f8f 0xf624cec1b90441 0x21dc1dd89bf944a 0x22040348313139f)))) (q (q (q (w 0x414086888293b7 0xb744ed49df90ee 0x22dc32049db90ee 0x289418646419246) (w 0x277c47c49f18946 0x12240dc81c30066 0x21fc320862f13e2 0x13ec27f88791216)) (q (w 0x220c041866f006e 0x276c1c8840f0812 0xd1443b888105ba 0xc6c489831d0626) (w 0xeec338403780d2 0xfac1ed467190ee 0x19c41728883017a 0xb44418838d082a))) (q (q (w 0x21dc44083bb006e 0xde034831d0626 0x276e05e8a2507b5 0x249603483bb1249) (w 0x12224fac391137d 0x25940e1863f0c62 0x21fc16888f913e2 0xf741c689df0042)) (q (w 0x13fc4858a2507b2 0xeec4fa88830cde 0xc3c1a288771102 0xc6c489831d0626) (w 0x1bbc3e386ed00d2 0x2c201bc925006e 0x19bc4418925944a 0x19be43b888109f6)))))))) (q (q (q (q (q (q (q (w 0xc74337803710f1 0xde1a280690626 0x21dc1dd89910fc9 0xd1644089ce80d3) (w 0xd6c3c980570825 0x2692337c31d06a6 0x106c3c98355135a 0x1f961ec84ff0822)) (q (w 0xd4c337879300d1 0xf7c1a283130fca 0x21dc44083bb07b2 0x217c4474069806e) (w 0x107425c434586ce 0x104420d86ed1216 0x120c38284f109fe 0x1a417289130dde))) (q (q (w 0x133c44d44b990ee 0x21fc49486ef0dda 0x12e41878913083a 0x276c20a485f8776) (w 0x220418983bb10be 0xb9425c831d1106 0x151a034c87700d2 0x252a25cc549149a)) (q (w 0x10242fc2d1144a 0x109c1a2489b804e 0x220c0cb81470d7a 0xf341fb804111e2) (w 0xce420b84b907c2 0x158442f82c50626 0x1a1c37188810776 0xe341c886ef006e)))) (q (q (q (w 0x26721a2c6ed10ee 0x227432882810b96 0x1bc25c890b079a 0xc4c1a9835509fe) (w 0xeec2b28561058a 0x21dc1c683850906 0x6f40fb858090bf 0xd4c2ff84ff1216)) (q (w 0x74187852705b2 0x12244b284bd0a36 0x191c3cc888d0cee 0x214c2b089850a0e) (w 0x1a1c1b386e50daa 0x261626786e3006e 0x841a9831d1105 0x261425189f1127a))) (q (q (w 0xb4451282ed07ba 0x22041dd834510be 0xd9c1c683910906 0x1bbc37180370d0e) (w 0x21fc3e386ed1226 0xd16034838510ee 0xd1416e83cb0971 0xeec034838d0f8e)) (q (w 0xbc2034c48310ee 0xb7444182d10676 0x130c43b888105ca 0xb421a2c31b09ee) (w 0x24dc19d88891212 0xe3445f84c3068a 0x13dc43b88810722 0x1e4c1ec485f8636))))) (q (q (q (q (w 0x24de3d884f7126e 0x2f4441805d0e55 0x106c27b8991069a 0x220443b83bb0636) (w 0xb445278a66869b 0x220c05e83db0752 0x24dc16e834d12ea 0x217c3d889910836)) (q (w 0xeec03484f70636 0x1a624188771102 0x220a1a6c911126d 0x127c1ad802700b2) (w 0xe3445f84cb068a 0x13dc18d834d0722 0xd1643b88810776 0x134c13081e71005))) (q (q (w 0x27422e88d509a2 0x191c25e851b0a42 0x248c45b85910fe2 0x1f442e185c90f42) (w 0x1b9436f86d50ac2 0x27636e81fd06ce 0x32409a824b0165 0xc4430285790be2)) (q (w 0x148c28d85750cb6 0x158428584d1076a 0xd9c37286df0daa 0x16c430240c983fa) (w 0x1344269831104c2 0x130428d8521037a 0x223433b821d097a 0x159432886470b96)))) (q (q (q (w 0x32406d87d2826b 0x1cc1aa81350606 0x1b740fe809d00de 0x65417686e50daa) (w 0x128c512854880e7 0x3262f08520813b 0x191c09a867703e6 0x1b9436a809d11aa)) (q (w 0x133409a850a83cf 0x1b7403981fd026b 0x10dc21d86bd03ce 0x158420e840b1062) (w 0xd9c1c286e50daa 0x79e266850a80e7 0x1b740fe813500c9 0x1cc20b812d02ae))) (q (q (w 0x1b9436a85610086 0x1222039c367070a 0x152425188d50c5a 0x4341e688f90386) (w 0x242c03988830082 0x1c1427884ff0dda 0x1a1c37188810776 0x21fc1c88913006e)) (q (w 0x120c034834510ee 0xcec03286ec8083 0xe144d8835d0f72 0x1b740fe8055025a) (w 0x21fc489841702ae 0xb944418483068a 0xb4403488310722 0x21dc1c6804105ba)))))) (q (q (q (q (q (w 0x216448540419102 0x2162020c3bb0082 0xa7c36e40658776 0x148c2ba81fd00e7) (w 0xd9c28584cd0abe 0x190432489a70ac2 0x103c20480651216 0xe1443f8041061e)) (q (w 0xdc34386e30776 0x120c03483451226 0xb942c983da8083 0x104420a86711356) (w 0x4d643b83bb10e2 0xc4c33882dd13cd 0xd1443b88810822 0x92e020848300d2))) (q (q (w 0x11744f886570c41 0x6541f087930612 0x10ec16e86bd07b2 0x92c20e8831086e) (w 0x15843e386ed06ce 0x1b8c43b88810776 0x10403480370d0e 0xc1c2368a56806f)) (q (w 0x26ec49b81351062 0x1ba417188810776 0x105a020c877006e 0x26ac40483b90f26) (w 0x1ba437188771102 0x191c0f34069806e 0x88423687a1098e 0x6e409ac6ed14ae)))) (q (q (q (w 0x257c48483031216 0x220c1688059011a 0x226c1ae806f0882 0x1584404835b0772) (w 0x1b8c44083bb0aca 0xdc37482e309f6 0x21dc020838d0722 0xb4427289fa83cf)) (q (w 0xc6c189831d08da 0xe3403483dd03ce 0x13ec44083bb0082 0x21dc01b86e905c6) (w 0xf6427283dc8083 0x11b42508a2500d3 0xb8c27d88810776 0xc6c43b80370dd2))) (q (q (w 0x104a0f3c31d0626 0xa43c988830722 0x202444083bb00d2 0x13ec43b82e306b6) (w 0xdc37481e70772 0xe44441424b8dc6 0x128423689371136 0xd6c44083bb0496)) (q (w 0xdc37484fb05c6 0x111a125c87703ce 0x105c1c6833f1422 0x12842368937098e) (w 0x10444083bb12be 0x16437183b91012 0xb8c0f3835b0496 0xdc37484fb10ee))))) (q (q (q (q (w 0x242418181348083 0xd7420b833905a2 0xb8c1ad806f1012 0xeec2b2856109f6) (w 0x16437183b91102 0xd6c125808d1216 0x13ec43b82e303ce 0x1040dc80370dd2)) (q (w 0xe3433789ba8083 0x13ec171824b0082 0x22041dd80370dd2 0xea420a403790ee) (w 0x55c0aa88828083 0x4b420e88e10e8a 0x240420d84110ef2 0xf7c49582dd069e))) (q (q (w 0x21dc44083bb0ac2 0xdc22584f10eee 0x13dc48984ff1216 0x1e4c4c641358e0a) (w 0x2f40ab8883135a 0x21dc44083bb081a 0xd3c4df41e7826a 0x22041dd89210836)) (q (w 0x220a125c70510ee 0xd544d6834d80fe 0xeec1e787930fca 0x2f438288771102) (w 0xd3e125840d026a 0xb7441888e10ef1 0x79c3a2834f07b2 0x22041dd8561083a)))) (q (q (q (w 0x112c278877710ee 0x244c27f890b006e 0x92c096870509ee 0xc4c512898c83cf) (w 0x79c43884111106 0xeec09a824b017a 0x142209ac8771102 0x23dc0378281103e)) (q (w 0x157c266833b06aa 0xf2c1c283bb0ac2 0x13fc485840f079a 0x21e409a84f710fe) (w 0x21dc4408a2509f6 0x37412280b283cf 0x17c42d885790196 0xc440a486050d96))) (q (q (w 0x7f40ff81f70e8a 0x1dbc3aa84bb097a 0xdc22583850e06 0x244c27f890b025a) (w 0x21e409a84f710fe 0x1964326865b09f6 0xa7c44987448167 0x4b401b844b0aca)) (q (w 0x13dc48984ff1216 0x148c28d865d0b16 0x13dc43f838503ce 0x32e27d8879026a) (w 0x3762b0864b0a11 0xeec0dc81c30135 0x13fc48584fb10f2 0x1e6432385088137))))))) (q (q (q (q (w 0x148411f809b0912 0xe142b080dd0cb2 0x21e409a84f710fe 0x20cc10e41e789f6) (w 0x17e42c081f7097a 0x8fc13085250136 0x129405985210a36 0x1de426781e7094e)) (q (w 0xfdc19188f10196 0x22042b28015144a 0xe14381876f0eaa 0x242c1e680370896) (w 0x13dc43f891309fe 0x13ec43c8877026a 0x32e48385c28167 0xdb434a80750bc5))) (q (q (w 0x1d1418081fd05a2 0x220c02b815706aa 0x13dc48589130166 0x112c440856509fe) (w 0xf2c1c68391006e 0x4d4207812d10ee 0x26a420b40b38e0a 0x2ce43b88810166)) (q (w 0x112c05987c70eed 0xeec4a540b3806e 0xd54013881283cf 0xb741ee81e703ef) (w 0x21dc09a83910776 0xe441e981f683cf 0x1d120fbc877026a 0x1540ab83430b1a)))) (q (q (q (w 0x7dc1ee82e51106 0x4b448583910776 0x244c43f81e705a2 0x105c27d887909ee) (w 0xe34059870509fe 0x112c4408877026a 0x70c0b741f7806e 0x277c36588f9030e)) (q (w 0x25243a281570292 0xf7434a80db00ea 0xb440fb834b06da 0x242c489812d03ce) (w 0x13fc27b841710f2 0xeec2b2870509f6 0xe3401b844b1102 0x5be0598877026a))) (q (q (w 0x79e0b783bb124d 0x248c32089650ef1 0x21fc0e184890c5e 0x128c3bb88791216) (w 0xc3427884fb09fe 0x8447c81e70f66 0x220c16e83dd13be 0xc74207891305a2)) (w 0x5bc187831b0626 0xe4444083bb0166 0x112c43b8135071a 0xb3806e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(2,14794586003383372562438),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,657604719695413264),(24,8781546491630270398599),(25,7932847631706153353351),(27,123155906289694),(31,515043508500448168123758108806),(32,119311307522202),(37,4990076949781517895955758167163063),(40,125359426871513),(41,990879339733221515),(50,15033819231),(52,9076770979995400331402),(53,66498447057536491931697290),(57,139098824589342),(62,10671497355),(64,87421241925767),(77,72241582665046720225468455),(78,1108010867088785513),(80,900812294048522374),(88,127008090284179),(89,123160067555423),(90,716158662482223246),(97,120960373383315),(98,14765605011),(100,13651432881144210407506),(101,1364624775913488410),(110,1914091971288039519),(154,123159396466783),(177,121510531637384),(189,1026944424662958282),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,99515601338502),(219,194620672491619),(228,10847144907794660253702),(235,819750800968704134),(236,1035927981531660455),(237,1035923583082487942),(238,71939572589095693147291782),(241,316946806048821131826755272721),(257,2028384577127457100133599765872650),(258,10994736874783114616842),(261,1058442130840871051),(262,1058448728715903115),(263,102266259726474),(264,128655344124075),(265,128654538793098),(266,128655344099466),(267,123709421158605),(294,14757656497436332810258),(296,1107986125795016851),(299,102266796671155),(300,100067639189650),(301,102266662445202),(313,93694961032856553415655455),(336,135252212498483),(353,14794739153262386675778),(364,1468220762355195910),(365,71939757254709658328088714),(372,76473450493246495461605581),(376,129207784571019),(392,181424519471114),(394,1071985917890764998),(396,138554975690968),(403,10671472779),(407,12550660246),(410,74659582071915791982919822),(418,9335110973668336058463),(419,131406740316255),(422,67705675727151795788628063),(447,1085492869623087313),(453,1522263958689046546),(458,6420115509326666539037),(462,15772360917),(474,76473634987717627421163729),(477,16577724511),(478,125359426871505),(480,977373487780929670),(481,135255434215625),(488,9298240000217162956846),(491,9113587888804125139090),(502,1026944424662982860),(532,307039356319737415769300418588),(542,1139536065151606984),(544,16980222106),(552,139103523578064),(566,1917155),(567,3187019),(568,132506252296327),(569,10551929453568162258970),(570,1621357445551554600),(578,106389641527148872540094481),(596,13726043990878331764818),(598,231),(600,9298244509317973311692),(603,1080992019110232232),(604,76171403514796272009248968),(620,20771479616325677961960456857401491490),(623,9335137998015148269772),(624,72846562340433964606169305),(626,116009685147786),(627,131957302051020),(628,14351864145614343323654),(629,138554573168844),(647,1950092727471652890),(649,1949911),(660,10551974489564368805902),(663,135254427476149),(664,138554908508340),(680,132506453811417),(684,1067478470241165512),(686,139103523578073),(691,233105055793214),(697,8781686124661343109254),(699,14499438098204019736582),(700,14647012050793696149510),(701,14315123789751604543522),(702,14942159955973048975366),(703,15089733908562725388294),(704,15089887040847405711394),(705,1418667970636627982),(706,8264961080428006727734),(707,125359426871496),(708,15100993689),(709,3547451),(714,14499591230488700059682),(716,3350805),(719,3416349),(721,3547421),(722,3383583),(725,28411490926041094410125326),(726,117659825143894),(727,38689094494794762149871630),(728,14647165183078376472610),(729,14499591248083033849922),(730,237503102304318),(731,135801363415086),(732,229255959691314),(734,16980386008),(735,3350827),(736,1630414672786972770),(739,166584602312766),(741,3547439),(742,125359426838737),(743,3383607),(744,1950092727471718442),(745,3449143),(746,8633918497494601515146),(747,3547447),(749,11548112178695171801122),(751,3350841),(756,41043606162118019093256804931603972128),(757,80273610948675),(758,3219787),(759,2028448957264014187361744988487686),(761,3285323),(762,138554908549300),(763,711649014735487006),(764,15052993570294320398402),(765,1035908187906162790),(768,15302664408),(769,1080944184179867760),(771,702641815480746012),(773,1135042361598615732),(776,3383639),(777,188574029463602),(778,3449175),(779,3514711),(780,1949879),(781,1053922586415644778),(785,10671538321),(786,127008895328431),(792,3449191),(793,10671595662),(797,8264857502584044306528),(798,102816283967647),(802,1414189110826229786),(805,3481969),(806,3481963),(809,3121523),(810,3039535),(816,16376332457),(817,4722762847470307696671),(818,127008023068814),(819,15571026103),(820,1026919683100835986),(822,6715331001493094449206),(823,8781677119111893139595),(826,6715317457702084681745),(828,4722929496601049923646),(829,230906032537662),(830,135254091686035),(831,1053958323832209555),(832,114362766442567),(837,8781686124661746278600),(850,684627416971264024),(864,10671472667),(875,2015463),(876,1058448728716075162),(888,1040456872476901575),(889,871548477452536443168008413201),(891,11179154783071872827418),(893,6862904951883143659578),(894,16510755047),(896,87420973473838),(898,15973744735),(899,10671538315),(900,123615100291544634567647238),(902,76171219038350535755956428),(904,1026944424931295389),(906,138550546071676),(912,115462278439071),(914,102816485294234),(915,100067639099446),(962,1071967775277572235),(969,125359158403281),(970,130855441342606),(971,11142112669538808225809),(973,2941231),(974,1071985917688946830),(975,112713499271313),(977,227057741840446),(978,38689205319407381120532512),(979,38689205319405182097276960),(980,3383611),(981,8855148803293056737310),(982,3481959),(983,1914086473058533414),(984,15772385490),(985,9076870059738099482759),(986,1026940026280878283),(987,8781677119112027357326),(989,125358554357905),(990,71939720181062681064751242),(991,3547423),(992,11142297325370740170794),(993,10671538222),(994,235304079048766),(996,130855843512391),(997,87421443227783),(998,106389641527148872540037137),(999,11142315339769518088206),(1001,1108003719860527254),(1002,8265105195616082903135),(1003,1071965573636800651),(1004,1026944424864276683),(1005,125359426863258),(1006,135255501234329),(1007,316950432973853928303418933277),(1008,118208171557017),(1009,118208171548814),(1011,11745353882),(1012,963850593868234838),(1013,819742552952848430),(1014,55011991514685236757053486),(1015,13208332681418425950255),(1016,3514721),(1017,125908443971679),(1018,837756396337815582),(1019,86322065752122),(1020,3416379),(1021,1134987379708313724),(1022,1008886590141939808),(1023,837749804301860922),(1024,6862904954082770862138),(1026,15772303514),(1027,139103523578072),(1028,127008023118026),(1029,111061345976467),(1030,3481903),(1031,1008893737504464992),(1032,74659655683228608790454414),(1034,10671562887),(1035,125359426797777),(1036,15101264077),(1037,1013420980121624721),(1038,968376185137512506),(1040,118209782366358),(1041,16980418780),(1042,1139534415347220690),(1043,2810143),(1044,819735405792378934),(1045,4722789855322632929294),(1046,824246153252077704),(1047,1950092726666313742),(1048,139103523545288),(1050,3416445),(1051,3514655),(1052,135256306540697),(1053,1396148323769171990),(1054,96217939001494),(1055,7261726632733660179348830185906274),(1056,117653516009518),(1057,123709353738286),(1058,100059450884142),(1059,10671571083),(1060,14315123807345938333762),(1061,14765211787),(1062,120956950569102),(1063,87421510426771),(1064,102815008759955),(1065,123155906289751),(1066,1008923976758190138),(1067,7932924192900087103622),(1068,2015407),(1069,11621728019853840007190),(1070,2176963526167573512214),(1071,76170997641387355254538335),(1072,32342381664412427180392462),(1073,1414164371814670362),(1074,14429708435),(1075,31132127517084459173535786),(1076,102815008792718),(1077,1049456368438526038),(1078,1013410532143865992),(1079,135252212621478),(1081,102266259619903),(1082,783706608773414958),(1083,123159664902239),(1084,1035951070201561183),(1085,1053929181136314398),(1086,1053965465020031072),(1087,8634085119680932765791),(1088,125909115060319),(1089,8264852994036614611039),(1090,8486340030308973068315),(1091,2015461),(1092,138554573168849),(1093,1071971073812455583),(1095,14020102025498623565916),(1096,1071983718866993287),(1098,4543690588507784856560188812247054),(1099,3449203),(1100,1108009217821319318),(1102,13577380167729594327120),(1103,12550660238),(1104,129207717511373),(1105,1035947225669755031),(1106,130855172423761),(1107,66498742214450520209424524),(1108,2580783),(1109,135255501242485),(1110,15101296855),(1111,2028404384168011861222355525255174),(1112,2170465435547780508135207559380998),(1113,837748149664858128),(1114,8855486620552901755047),(1115,3416435),(1116,118208171557011),(1117,111063963394207),(1118,10670530583),(1119,1884387),(1120,16576725078),(1121,9298167940976341516444),(1122,91277847263391892178780174),(1123,11437260581316170539030),(1124,121509659271310),(1125,100615985512595),(1126,1026942225639637192),(1127,15503917225),(1128,118208171458695),(1129,120960373448863),(1131,130855642644622),(1132,132506453704913),(1133,9335137999664885547178),(1134,11584983152693482962970),(1135,91277699838055891182370830),(1136,316950433158366403935867363354),(1137,5829873742162616893457),(1138,10671538311),(1139,8264943079224374984762),(1140,15101296785),(1141,130857655910542),(1142,135254763045077),(1143,1071985919098216587),(1145,134154915750025),(1146,16576593974),(1147,114362766647431),(1148,1008906382693097526),(1149,135254426689641),(1150,1666385743700254775),(1151,16577757411),(1152,1139536064144818376),(1153,13208976776431703703590),(1154,118211057508499),(1157,1008901984646586414),(1158,120960373448851),(1159,14094123147),(1161,1053965468711075935),(1162,16510550185),(1163,38219848599113586242198315562701283354),(1164,139104060407989),(1165,123708816728209),(1166,8781438400290404548747),(1167,74659803275195596707946638),(1168,14094540954),(1169,3416427),(1170,1040456872678228115),(1172,2015473),(1174,125359426838732),(1175,1112442440247590937),(1176,1139536064144801946),(1177,1076490069085864106),(1178,1026942225236984008),(1180,131953543463056),(1181,87421577486478),(1182,16040919256),(1183,87421510361227),(1184,10671513742),(1185,131405733642383),(1186,139103993176218),(1187,100066833702966),(1189,135254427443401),(1190,135255031480521),(1191,15101296841),(1192,76171219038350535755956427),(1193,120960843423946),(1194,15772287174),(1195,6715398548333900587023),(1196,86441406115155582617075737),(1197,123709823754385),(1198,38689205319407381657403424),(1199,9076870067984033980582),(1200,1108009217821393046),(1201,916185040805901156987932467227),(1202,13356005721448725102666),(1203,16376463591),(1204,1026944424662892697),(1205,86441664356061815668711446),(1206,5756068777307792465944),(1207,8633918497494601556122),(1208,1071952929991278631),(1209,96218677321870),(1211,1139541563380875469),(1212,126455515504774),(1213,9298240007917839073494),(1214,228707009282110),(1215,316950432568012044583183843357),(1216,689133216293068935),(1217,819750800296763438),(1219,4722789855323438333978),(1220,38689094494809606832078874),(1221,38689094494807957900247062),(1222,1108004270019068039),(1223,130855844003975),(1225,98967724818478),(1226,15975159621249294188566),(1227,8781686124661746254024),(1228,16376406231),(1229,9076834012796655354024),(1231,38690238422652149052342334),(1232,130307229155533),(1233,139099899150399),(1239,12064621030353373036610),(1241,115462278439051),(1242,837765192430837806),(1243,15101239504),(1244,129207717503186),(1245,1108012516423426258),(1246,181424519471147),(1248,103371274567829975963230230),(1249,16175079644),(1250,38689094494794762149904406),(1251,1925351),(1252,2015467),(1253,6752292044734167334958),(1254,9298240007917839073484),(1256,103366736668787293322403865),(1257,139099899232302),(1258,15772475575),(1259,16175128759),(1260,15571026037),(1262,15772205198),(1263,8264965590625241088095),(1264,708130115438011183268981104654),(1265,86441406115155032525709329),(1266,100615985414279),(1267,76473413581748347780825288),(1268,14765604891),(1269,130855843512395),(1270,1049457471775776918),(1271,13652184952591946137650),(1273,139099899043886),(1275,1085498367852429517),(1278,12215279762),(1279,842273197286178962),(1280,120960642089162),(1281,1026944424864219289),(1282,1107986124050186387),(1283,1085492869623152852),(1284,8634040113378721489070),(1285,203423812059186),(1286,1949927),(1288,125359158263965),(1289,76171182144862937690120394),(1290,16510755051),(1291,1974503),(1292,10671595670),(1294,8117544791762399715482),(1296,609138438975003871658447847592),(1297,14765604947),(1298,125358889951436),(1299,102266259726491),(1301,125358889861273),(1302,16175128792),(1303,16510681205),(1304,135256105222345),(1305,1135042360524832948),(1306,16510550121),(1307,120960373203091),(1309,1026942225639629000),(1310,139104731594933),(1311,1139539913509281979),(1312,4722888954308798857278),(1313,8412728728488557330644),(1314,125359426838742),(1315,1612416766616059942),(1316,108207937752590639482585126),(1317,16913440980),(1319,15906521293),(1320,1026942225304133832),(1321,10671571089),(1322,1026931779137937562),(1323,1108013067185963223),(1326,8781686126311416398026),(1328,120960642089165),(1329,139104731463893),(1332,1085495614979235974),(1333,16510550133),(1335,16443597013),(1336,14765703373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c0fe89ff0e89 0xe4401b844b09fe 0x4d4059840b10ee 0x20bc31a416f83e6) (w 0x23448581c3091a 0xd5c44182d300de 0xe442b2898f06a6 0x2cc204880910f2)) (q (w 0x150a0f3c877026a 0x122429184a3144a 0x171445b86310a36 0xd5403788df0b86) (w 0xeec220883105ba 0x70c20583851102 0x21e40f384ff1216 0x4d405984091012))) (q (q (w 0x1bc34041f790ee 0x172c3188223091a 0x133c25e86430c7e 0x15940b781f70ef2) (w 0x112c278877704da 0x13fc48581c3006e 0x1024404887903ce 0x5be43b81350166)) (q (w 0x79c0b784f70ee9 0x217a0b7c0370896 0xeec04e41e7868a 0x220409a840b0882) (w 0x239a04ec8770166 0x14840f981fd047e 0x18bc2e588b70446 0xe142b284890c6a)))) (q (q (q (w 0x21fc48980b30816 0x4d401b844b03ce 0x1f3c3a241f790f2 0x26c4ef80590532) (w 0x172c45b8521047e 0xe142b286350c5e 0x21fc48980b30816 0x1bc43c813503ce)) (q (w 0x13fc48580370896 0x7f414f87448137 0x112c09a81e71226 0x20c1a641ff806e) (w 0x91643b81350722 0x13c02280cd02b9 0xc442d985810b3e 0x218419484d30b86))) (q (q (w 0x1a5444a8187043e 0x17fc2f681ff048a 0x26c24382d90bfa 0x2740fb81bd038a) (w 0x13fc03787771216 0x1b2c1a9835509e2 0x20c421d82ed05ba 0x1d5442988810aca)) (q (w 0x244c20e87030ede 0x79c43f816f11f2 0x202443c80370896 0x21dc09a80b30812) (w 0x19640648744808b 0x225406e81f303fa 0x244c059840b070a 0xdc22581e710fe))))) (q (q (q (q (w 0x1bc4858879026a 0x6c4298804a8137 0xfcc13f88f703b6 0x26c2518549079a) (w 0x23e41c688810776 0x140443c887f02de 0x244c0228779099e 0x2cc204880903ce)) (q (w 0xdc225813510ee 0x12c27887768097 0xdc22583bb0ad6 0xf2c27884b8806f) (w 0xdc1aa835705ba 0x1024404838d0776 0x11443b81350166 0x152201bc3bb10b2))) (q (q (w 0xb4418187930776 0xe3405980370672 0xde43b8881026a 0x1ff2020c04105a1) (w 0x227c01b40458212 0x2fc0d3404b8e8a 0x105c1d18a508137 0x2ce17c809d8836)) (q (w 0x326116805d0f79 0x15aa020c9210081 0x68c11640cd89e6 0x22c3eb40dd834a) (w 0x12840f581d6826b 0x91c138415d8932 0x32e065821c82df 0x18ea0ebc1fd0ee9)))) (q (q (q (w 0x203c0bf41e782a2 0x27920fbc0371196 0xdc0fb81e70122 0x75e0eb874483ef) (w 0xa2a0ffc4fb1121 0x87a122c21f1152 0x202a10fc5650dee 0x22c04887fd03ce)) (q (w 0x79a125c31b006e 0x5fc0c0835b005e 0xdc27b831b0496 0x91c42d88dc8497) (w 0x13ec3b981c304e3 0x7dc399856506b6 0x1c7c02581fd025a 0x36c125877500ca))) (q (q (w 0x6040bf81e7005e 0x13ec48b404b806e 0x7dc39980650e3e 0x54c096824b0eea) (w 0xdc0bf804b061e 0x1c12025c3bb0ad6 0x79c0be80c11286 0x12c04580910ffa)) (q (w 0x6b411e404b806e 0x9c045808509e2 0x19420d80c102fa 0x7de1a8803702fa) (w 0x186c2c281fd043d 0x13dc3ff87d510ae 0x5340bc87010122 0x7dc096815302a2)))))) (q (q (q (q (q (w 0x7de382806f006e 0x1a9210fc2470ffd 0x1282125c6af0206 0x60401b428185c6) (w 0x70c06542f983ee 0x21543b4876703fa 0x4b40a984f709f6 0xeec2b2817f0ad6)) (q (w 0x19438e81f7006e 0xd5a065c04b0892 0x1cc2059c35b0166 0xc9c3f481070196) (w 0x7dc0258449006e 0x7f4138404b85f2 0x4b40a981c30ffe 0x13ec0bf861b0bf6))) (q (q (w 0x21d4414856b09ee 0x42c06d8565064e 0xeec17c804b0212 0x25040fb8065006e) (w 0x57201bc03703ee 0xc6c265404b85c6 0x32e1c2852080cb 0xb620fbc25b04f9)) (q (w 0x872138c2bb135e 0x295c3bd42f98b96 0x1eda193c47b08fa 0xf721a1c3a10796) (w 0x292a1a2c30705fa 0xac250434b8ab6 0x128c284434d8052 0xd462b28244869f)))) (q (q (q (w 0xee60a680c10305 0xeee08381010fd1 0x102e20b83a30725 0x3408a44479366) (w 0x102c20d444b800e 0x2408381f68817 0xa2c0dc82a083ef 0xa862e5858b043a)) (q (w 0x9fc13d81070135 0x127e0e1877288bb 0xdc438682fd06b1 0x41c4bc42fd89e2) (w 0x205a1b8c27d04f6 0x118c23384f3887e 0x161651d84648aeb 0x118c2c6c5cd08c9))) (q (q (w 0x96a2c9c0370b23 0xbec175459f84ca 0x172609f817e8b67 0x178626283370995) (w 0x178e15c82b50db5 0x16aa24fc49f0e65 0x3b41e245ed81da 0x1bb409986d28be3)) (q (w 0x109c22b462d8e9e 0x178427584c48c5f 0x17462e885b489d7 0x19a231ac22f0015) (w 0x2c3ff463b845e 0x1ffa31fc749001e 0x2243f68641855e 0x8640be817f01ea))))) (q (q (q (q (w 0x3d404781808c87 0x190632088288c93 0x190c324865182a2 0x195e3fa86da8c87) (w 0x190c32cc14d109d 0x19c615a89b48cb7 0x19de15b82b30e59 0x260a36ac0110c7d)) (q (w 0x19dc32b45e38bc6 0x2c00785f68cef 0x1b9637380110dce 0x1bde044808f035d) (w 0x1d140a7814b0ff9 0x1cae0a887fe8e0b 0x544085814d10ad 0x1e6627e856a8edf))) (q (q (w 0x5f23d0c0c704b5 0x9fa3b7c10b0ede 0x6023dcc10b0a7a 0x1dbc08587b90052) (w 0x23c04486408edf 0x18fc15787268f73 0x1c9c15787488c7f 0xb40c047c78022)) (q (w 0x40c08486508fa3 0x19463b7818102fe 0x194404788650fd9 0xabc3b782b10e2e) (w 0x1f5648f817e8ca3 0x424320805d1021 0x1f5e0c0817f0206 0x22e23dcc8650f71)))) (q (q (q (w 0x1ee440e47e5827a 0x19443b7872d0ce2 0x1ee608588568ca3 0x1fb643a82b51051) (w 0x178a3fac46b0e71 0x1644ff480382a6 0xc6c4b747ed8fda 0x1fb406080bf0836)) (q (w 0x178c0be817f004e 0xa6c37245e39006 0x200e2f1822f0fdb 0xa1c40182b71089) (w 0x482401c5e30432 0x69c14c480b83da 0x8960448225101f 0x892409c14b02fd))) (q (q (w 0x54c0bf85e3011e 0x200c2f180951026 0xdf41c082d0844b 0x151c18388b486fb) (w 0x22d42a445e38a8a 0x178c29883ab058e 0x1fc04185f69007 0x207644b85209027)) (q (w 0x207e11b82a90dc9 0x19e2417c2370dc9 0x52420a46798a46 0x21160fe84bc9067) (w 0x159a429c31b06ad 0x284a3d7c46b0f5e 0x18d411982a9081a 0x2f406e802d0faa))))))) (q (q (q (q (q (q (w 0x15a40c0817f0896 0x1cdc29988bf0a6a 0x25433b48558a6e 0x1ccc2318855050e) (w 0x14dc3548677125e 0xac414383e10b6e 0x23b416845b7855e 0x1cdc40c8463129a)) (q (w 0xf9c328873090ab 0x19dc1f088550e66 0xabc35482af050e 0xc0c33346518b6e) (w 0x440d1845c90ab 0x9ac31a86e5001e 0xacc1f088870a8e 0x215e11786510b6e))) (q (q (w 0x15aa3d0c2670f41 0x1e84410485b89f2 0x194c2a947a187b6 0x1dd41f386b68aa7) (w 0x9ec05f825a8ca7 0x2154168485f84fe 0xf84421881908ce 0x42c3d048558e46)) (q (w 0x1c7c1f3871d0a8e 0x215c43986a710aa 0xa1c1f085b70ca2 0x7b44c945b78562) (w 0x3dc092812904d2 0xf2328c3e10e2e 0x9a4135812b11e6 0x362353c3e10e4e)))) (q (q (q (w 0xf405b8161058e 0x494094817d04d2 0x8c432486a701ee 0xac41f08651045e) (w 0xf2328c5b7055e 0x58c1178231060a 0x1a9e324846708c6 0x3ec01e830b0ccd)) (q (w 0x1b9413481250256 0x16dc1f0822f0462 0x194443982b30cae 0xa9c37240fb850e) (w 0xbf616282fc8567 0x1c9a2dbc41d0829 0x8d43934651846e 0x1e8621887da8caf))) (q (q (w 0x215623283e9102d 0x8f242bc3ed08cd 0x20a2430c37f06fa 0x23fa438c0ef01ea) (w 0xd1c01b487588f6 0xd2e1d7834a868f 0x28f243bc4ed13ed 0x14cc1e148798a6e)) (q (w 0xeee08583ba8787 0x21c2409c0851025 0x13dc18a487181ee 0x21fe2b6889c862b) (w 0x223a334c0110cd1 0x11342f848818ada 0x220e29b85468be3 0xa02446c0f50101))))) (q (q (q (q (w 0x1f1c31f428189f6 0xf4601b83d08c7f 0x1382226c44d13c1 0x13fc0ee44e189da) (w 0x1f1e2b688e083bb 0x12a19ac3a90669 0x221c2f1404b89f6 0xfe003803e8753)) (q (w 0x13622f1c2c50d15 0x13dc4bd447788ee 0x1a2e3eb867689b3 0xa820bdc3f902f5) (w 0x13c441f42a18562 0x44c00481168faf 0x45e29c89ba8227 0x2742140c5390501))) (q (q (w 0xadc22644498892 0x223e27b89cc889b 0x12a19ac7930669 0x15bc3ef404b8a72) (w 0x1a2e29c868a8fbf 0x1ee2bc858f00f5 0x19da2c7c7490da9 0xa1c15782b10fd6)) (q (w 0x152c450892c8dab 0x204402e821504d6 0x143431f84a30a66 0x191c39b8563045e) (w 0x19dc345818102fe 0xabc15887170daa 0x1c5c119873d050e 0x1512345c2af0562)))) (q (q (q (w 0x18fc25186d584d6 0x8cc39e822f0a1a 0xac438b85630d16 0x1a2e1438647055e) (w 0x8bc34789470ce9 0x1a2c399845b0462 0x3ec2b285630c3a 0x19d615782b10e2e)) (q (w 0xac438b865b0ced 0x151232dc287055e 0x9ac154873f0bd2 0x65c117863f0cee) (w 0x8c434780fb0d52 0xabc14382b10e2e 0x1884325850d0946 0x1cf432d86a90f9a))) (q (q (w 0x158c11882330d1e 0xac438b80fb0aca 0x19dc39987eb055e 0x17a615782b1050e) (w 0xb445d831b0f79 0xf1c08a844b05a6 0x13fc07d85650766 0x250415782b10e2e)) (q (w 0xa1c33b818101b6 0x17417181dc8cb7 0x1cc40848641026a 0x6040bf89410cb6) (w 0xac438b87eb09fe 0x19dc33a8611055e 0x3bc3214641850e 0x100401e82690242)))))) (q (q (q (q (q (w 0x18fc32086a70c92 0xac438b8231045e 0xa1c33b85e9055e 0x190623584888bd3) (w 0x1192321c31b0165 0xd9c3998467066a 0x8cc347873d0ad6 0xd7439b84ff0462)) (q (w 0x17a415782b10e2e 0xac414386770fd6 0xe1420942af855e 0x9460808250866b) (w 0x17a612d800903b5 0x24013859f04f1 0x19d609e88ca8cb7 0x74629b81d10751))) (q (q (w 0x9ec345c0bf0b3d 0x94400846a784fe 0x40450288ca84a3 0x204604485c88f9b) (w 0x5f2448c14d1079 0x73442f489381ee 0x130c030820e912b 0x7344e9489b898a)) (q (w 0xa1c1e8887910be 0x128c157853b0562 0xf4244ec44f0a02 0xd9c34688a993e6) (w 0x22a245ac44f0a02 0x7a442f48a9889e 0x14ec4e982a91173 0x23561588287055e)))) (q (q (q (w 0x23544218a4b12cd 0x227438f88dd8562 0xaba44ec4a30562 0x227439488df93ae) (w 0x15401f489d8562 0xfe46e893f060e 0x15614388d50559 0xac42b188b50a19)) (q (w 0x22a41ca489d913a 0x227432787f108b6 0x15942b18729116a 0x1c7c37e82b101f6) (w 0xac4157853b0d86 0x237c01f823c872b 0x272c07b886108ce 0xe54421826504fa))) (q (q (w 0xa1c43980550362 0xabc29d82b10e46 0xfc15583d0807f 0x7bc46e40558562) (w 0x15401f82a71326 0xa9c4c940558562 0xac401f8055046e 0x99429b8370807f)) (q (w 0xabc11b8993007e 0x156158828710e6 0x76a1cac26506e1 0x21e442f81e903ee) (w 0x192c28684a30a6e 0x1b0c0ca84850c42 0x27cc34683670556 0x15942b1871f07a2))))) (q (q (q (q (w 0xa1c43982af01f6 0xac402a8729007e 0x1ed41f78a0080ab 0x10bc07dc46508c6) (w 0x11721e8c72303ef 0x35c0f4843100a6 0xe543e68993055a 0x210c1e885370b12)) (q (w 0xa1c43982af00aa 0x37201fc2b1007e 0x17da02ac101020e 0xaba06bc093011a) (w 0xfc27f856b0a6e 0x1514133827c807f 0xc6c10a42af8a6e 0x372030c22d00c2))) (q (q (w 0x8bc31a800f0022 0xac60808a04842b 0x264a1cac60b0ccd 0x21ca1e8c82f0572) (w 0x2082305c2330536 0x8dc1e840ff81fe 0x6a21e8c60b0466 0x11ec005800f0022)) (q (w 0x18d612786688c17 0x12e2327c3a50a61 0x4bc2bf468d875e 0x52420b46c38262) (w 0x19de11286768dfb 0x1bce2b285630de5 0x1c7e14d82350dc9 0x19da391c1950d0e)))) (q (q (q (w 0xa7436e47298a6e 0x93c31d4821807e 0x131a421c2790c77 0x28bc2aa48619266) (w 0x187c41a85630e52 0x1c7c0f786870de6 0x208435e829b0dca 0x1bb4371803f0dba)) (q (w 0x2f414c472987a2 0xa7435e482184fa 0x2276248856a90f3 0x22a62a283d10752) (w 0x17da45ac9c70dd5 0x89436e48d580ae 0xbec46648dd807e 0x9fa46fc3db07be))) (q (q (w 0x1ca470c029004e 0x100c0884073807e 0x109c43c411187de 0xfc36e86e30e52) (w 0x9ac03985f48e53 0x21e646e85370a8a 0x14dc0ea83d10751 0x93c0f786e491cf)) (q (w 0x14dc2a088e704f6 0x21e401f86dd11ba 0x9fc088872891cf 0x1cc37788dd0a6e) (w 0x14dc454407391ce 0x21e4039854111ba 0x23740f7866680e7 0xfc36e87ed00e6)))))))) (q (q (q (q (q (q (q (w 0x200c0e686e480e7 0x1b7437383d10536 0x44646e8537007e 0x14dc03982551041) (w 0x1ce46e803f0dba 0x4420e6c02711a9 0x9ec039822b1346 0x1cc14988dd0ad2)) (q (w 0x16da039c03f0dba 0x1cc30c4111870a 0x12cc1ca407391ba 0xa7439186bc8457) (w 0xf4618d89968527 0x16de03986790a95 0x18662b7807312b9 0x18641f081ef0b6d))) (q (q (w 0xa6c37282930ade 0x1bbc3718427006e 0xa4e14e86bd053e 0x12bc4b385f50a91) (w 0x7b40b145b78a66 0x149c23b45f588c6 0x11de2b685550aae 0x15aa2a9c5530a39)) (q (w 0x4241254619868e 0x44352424b8766 0x1acc00586b3001e 0x3c005861a8cf3) (w 0x692391c77f0022 0x1c62394c0110016 0x28823f6c001007e 0x195410e48218956)))) (q (q (q (w 0x128c51746558a3a 0x1eb444b84890a3a 0x179c2f2846b0386 0x7f4410828b0bf6) (w 0x91c136803f0432 0x21e4119899290f3 0x163c27888db0e46 0x2c30581a5053e)) (q (w 0xaa44438011001e 0x21e413d872690f3 0x19a4008800b0346 0x21e61548887001e) (w 0x123413b83bf0a41 0x17943d685d3112e 0x7f40e1828b0bce 0x1c8c23582331326))) (q (q (w 0x182c0d285fb11b6 0x163c1238569007e 0x17b22f2c2a9053e 0x20542f6c81f00ea) (w 0x1dc420381c3032a 0x117c34b89d3006e 0x152c28b823b0466 0x11fc411877b0d9a)) (q (w 0xb2424082cf08fa 0x14cc2b482ab0016 0x14dc39385350b5a 0x482305c2a910f2) (w 0xf420381350232 0x152c28b823b08be 0x11fc41182eb01b2 0xb2424082cf08fa))))) (q (q (q (q (w 0x15a415585e5001e 0x1c9c29a85ad0a66 0x182c15488790a6e 0x65432c85ec81b3) (w 0xdc3b884070386 0x8cc22f869713a6 0x1b342a585170476 0x11f423f88230ef6)) (q (w 0x441648481059e 0x14cc2d6872701b2 0x21e42b485350a6e 0x1cb206cc2a90556) (w 0x36209ac03f056a 0x37c35740d9846e 0x7f439d42cf81da 0x2c3fe42eb8e5a))) (q (q (w 0x4a2f2c00f0022 0x1a0a2f6c607032a 0x5ba305c1950326 0x384398416f807e) (w 0x1a5240fc2cf0d52 0x4a43cc18b031a 0x1dc42f248a9801e 0x4400585fa8bcb)) (q (w 0x16d246ac77b001e 0x13bc24d42f985f2 0xfc2b6856691b7 0x239e076827491bb) (w 0x5f2476c03f130d 0x98c0d548f1804e 0x1ca479c47903c2 0x28c01e48f78572)))) (q (q (q (w 0x11f42a140a3860a 0x70c3c348f98902 0x23fe11087cf0e76 0x132451f84f9144d) (w 0x13dc42944c98986 0x241e03a86e090a7 0x24260bf813f0fd1 0x242e211841f0bf1)) (q (w 0x146a09ec13d109d 0x20c0ff484f870a 0x244603789ea83ff 0x312489c64d0979) (w 0x4fc49f49178636 0x24ae18d898e924f 0x24be03f831d06ad 0x11c2499c13909d1))) (q (q (w 0x12ac4b344718636 0x133c48988dc926f 0x143e28785b4927f 0xdf24a1c37708cd) (w 0x2d24a4c463087e 0x19643f440b581de 0x1b22044c08f0112 0x1d9409681330f42)) (q (w 0x178e1b485e28f43 0x136c2fc85bf0409 0xa2c1cd842305ee 0x1e9443f850d0a16) (w 0x4e4325858b0f4e 0x23b446e85b506ce 0x1d8c3a980370ec2 0x85a102c56d007e)))))) (q (q (q (q (q (w 0x24b430042178596 0x1dac3498205042e 0x8643b282330462 0x1d0c39886e1048e) (w 0xbde15385ac840b 0x61c1cdc2a70d91 0x8bc11886930b5a 0x5fa102c6e1040a)) (q (w 0x82a044c12d0112 0x3bc42e87e90372 0x20540c0812d01b6 0x1e92077c0950fce) (w 0xdc3b08367084e 0x36c42e420b8ada 0x25448f81810372 0x23b430c87e701de))) (q (q (w 0x2262b687430112 0x11da077c20b0735 0xb44141852505da 0x10b4215898b0aaa) (w 0x5f43ed80db083a 0x23b43d1812d0cd6 0xfc37f87650ea6 0x1f52105c2470ada)) (q (w 0x4541eb802d11d6 0x186404a81811282 0x1abc077820b068e 0x1a4c102803f0112) (w 0x1dac11785ad0462 0x1d0c39882470466 0x3be32c86f68113 0x1fa442e805d12e1)))) (q (q (q (w 0x6044a0812d01b6 0x3be32480ef02fe 0x1abc0c882f70d91 0x1b04476420b8d26) (w 0x82c0778347044e 0x1dac2d6856d048e 0x1cc4119822f0462 0x22604482050e86)) (q (w 0xf02077c36912d1 0x9a409281210046 0x82e01f87a2840b 0x282a113c81708c1) (w 0xfe423142838a46 0xfc431439b940e 0x11941fd837c88ef 0x91c47644db88c6))) (q (q (w 0x1b0646483568b7f 0x156c2d684b50a95 0x1d9421e83ff0552 0xaa411785ac887b) (w 0x2ca044c0890eda 0xc6c16d815111de 0x123417984748def 0x10ac1bf44758912)) (q (w 0x6dc293851c8fab 0x15fc2be862b0356 0x231c0e081bb0152 0x2a6123803f02de) (w 0x1f6e111816d04ed 0x1bc321c4f70c85 0x24ca42ec12d0eca 0xfc2e84863826e))))) (q (q (q (q (w 0x237601f882a9193 0x15f431588f313dd 0x70c0e080a90e12 0x11dc09b885d11ba) (w 0x225c2da858b0bae 0x7d40fd803f0cf6 0x91c46481fd0ed2 0x1d8c37f86e10ade)) (q (w 0x1cc401b87610ea6 0x1d0c3b680890e3a 0x1bfe02885928153 0x24b44a1485d9286) (w 0x1d434984f70f3a 0x160a3cec76500de 0x10c41cd4583807e 0x23763b281330d92))) (q (q (w 0xbf44a1858506ad 0x1e741ba869309e2 0xa442c1806f00ea 0xfc3b2876b11ba) (w 0xbf639882470dc2 0x2174349807506a1 0x1d9417e856d1192 0x1cc412386e10eda)) (q (w 0x1b843d088ec85fb 0xdfa1a8c731048e 0x49423184670762 0x5dc06d881f0806) (w 0x1fe4146437f8eca 0x1dac46e837f0b4e 0x1db401f83510ada 0x1da4398879d048e)))) (q (q (q (w 0x1c7437082fd03fa 0x128c284886a86a3 0x148c2f385430c96 0x22fc2a9848308ee) (w 0x132c266846910ea 0x2284430892d0f42 0xd442b0831b09ee 0xbf40f981fd0ed2)) (q (w 0x1d9437080a9048e 0x22438e87310e86 0x21ac4b340a98eda 0x1d9c2aa88810a46) (w 0xfc0fe85d085fb 0x70c4ca85b486a3 0x5f44e380db0ece 0xd443b4803f025a))) (q (q (w 0xdc3b0856f048e 0x1d842b7803711da 0x1c743988743048e 0xdfe054876d0112) (w 0xec60bf806f0441 0x154e0fe803f0439 0x1daa2b0c92d08cd 0x24b41ae837b10fe)) (q (w 0xbf420e846308ca 0x179c3d4864b0cd6 0x110c49642fd8eca 0x219a1bdc46508ce) (w 0x4b41d84583807e 0xec60e1803f11da 0x174c23b88bd04ed 0x16162e185c50ff2))))))) (q (q (q (q (q (q (w 0xec601f85c70761 0x118c23387d51111 0x1d9426285e1125a 0x91c01f85848ba3) (w 0x7cc1a385d08b0b 0x154c3b485830762 0x1d9437b43478386 0xd1c2b6876b09da)) (q (w 0x22fc2c285530ed2 0x91c3b684830386 0xdfc3a1871d0e62 0x1da21a3c0890152) (w 0x16142a983b1938e 0xd1c1d887668aa7 0x7f417e828a8763 0x91c3b6803f0762))) (q (q (w 0x1c741bf83470e62 0x152217ec7430112 0x13bc24d846d09c2 0xbf42b6876b10d6) (w 0x1d9c46085530372 0x1cc43b68765068e 0x2a41bf87430e3a 0x60c37040a98112)) (q (w 0x1bc09680db02da 0xd1e15485ac85fb 0x88613b82fd0441 0x172c2eb824708ee) (w 0x70c4be85b50ff2 0x1dac2b88731007e 0x12bc4b342fd81b2 0x8844764347868e)))) (q (q (q (w 0x15c42da85d70b96 0xd1a110c247007e 0xd1e234851d0a46 0x131424d84cd069d) (w 0x7cc11081b9068e 0x191c3b4828b09ea 0x1e8c1a887f9116e 0x1d9c460824712fa)) (q (w 0x1cc43a1803f05fa 0x15c4044871d006e 0x1d8405480d90ed6 0x1e403b857c8113) (w 0xbf640f86e08443 0x114421e85cd08c5 0x22604480a90eca 0x132c477805d0165))) (q (q (w 0xd1e0fe828a8153 0x99e1d482671005 0x13021a7c41d12b9 0xdfe235897d1246) (w 0x12fa1d4c5371429 0x24b423143b19222 0x6c41028278887b 0x8d417b420584ca)) (q (w 0x12ac119899a897f 0x166c09d44e18a6e 0xafc1e444f58af2 0x2344b945538576) (w 0x1616049822c8af3 0x1cf22cdc0750d09 0xf22e8c7390956 0x15b43bb430b8616))))) (q (q (q (q (w 0x207c07186a28bc3 0x3c39446f78766 0x1d960e1882a8e53 0x17e23cec1a304f5) (w 0x266a212c4250842 0x4445447a18c6a 0x69c3ce47a98016 0x171e2e38222834f)) (q (w 0x181a3eac79302c9 0x20ae007800b0022 0x21761fe80d50249 0x3c00580110c05) (w 0x176e2ed828490cf 0x1066187841d0831 0x1902435c1890d8d 0x3643c648a98386))) (q (q (w 0x63c34248bd8f1e 0x15bc3c848c98312 0x7f43c648dd8ae2 0x238c34348eb8e9e) (w 0x21fc37748c99192 0x89409a87ec90ff 0x238e0c386ca826b 0x1a82477c1ef0729)) (q (w 0x1af2488c18d0312 0x247e48886a30326 0x1a4a433c78310cd 0x1ea2499c6af032e) (w 0x65c34249418d2e 0x1a42305c60b0d42 0xf9c3b6494d80ea 0x6c4477496f8d76)))) (q (q (q (w 0x63c0cb86a291df 0x1a1c0c6868292e3 0x221c334497192e2 0x271430a89c092e7) (w 0xb6a070c0e10cf6 0x382178c2f10636 0x3860c6834f031a 0x24dc255826b0729)) (q (w 0xf9c070434f8a6e 0x14ec36b40e191ee 0x25d60d882ac926f 0x12661ec85410931) (w 0x15ac24886d50729 0x150613d82191336 0x1f1e21381330f8d 0x1fec301861b0c0e))) (q (q (w 0x1a2c2a047fb8ffe 0x1a2e0a384128a83 0x167a157c2af0729 0x167e10c8a690012) (w 0xabc2cf889d04cd 0xabe443827d04fe 0x1e3a2cfc1fd05f1 0xaba44ec75103fa)) (q (w 0x2252157c5370a82 0xaba2a0c1b10a76 0x6cc4014895846e 0x6c442f8541112a) (w 0x1e82157c537055e 0xabc4eb87a1910e 0x12441ca48958432 0x18d413d856b0536)))))) (q (q (q (q (q (w 0x28ca4bdc2af110e 0xe5425b82c7060e 0x864127c99b049e 0xabe157889512f6) (w 0xaba115c1b10455 0xf72157c53711de 0xaa412d430785c6 0x96c33e80c2912b)) (q (w 0xaba061c27d0552 0x13ec3db467d81b2 0x2412d497b85c6 0x217c0f581db1336) (w 0x7ae33385470a5a 0x9c2296c3e10a6e 0x121c36481c50842 0x1a4c28284bf0912))) (q (q (w 0x18c41b3835f108a 0x257423583631246 0x1da44be867b0f4e 0x1d8c3b3876b0e86) (w 0x105c18e81a28ccf 0x271444a812d04f6 0x30c06d810d020a 0x2724333895d083a)) (q (w 0x1e9c1ae82f08187 0x30c2b4853d0cce 0x14b410c88bf031a 0x38447b89370432) (w 0xabc14f867d055e 0x1bac0fe82a08187 0x23dc29b85b51392 0xa4a070c0c30dba)))) (q (q (q (w 0x8ac3d04105889e 0x30c08280e0821b 0x38615387228187 0x19a400580110f39) (w 0x8ae1538105801e 0xa8634b82a70f51 0x163c39181b90b3d 0x19e2157c2a710be)) (q (w 0x1adc3e386a1054e 0xbc635586bb0d72 0x1fea296c8870455 0x124c07883930cde) (w 0x9f407f83fd0922 0x9940ea88830a8a 0x221c156886f04d6 0x27544eb82f10a5a))) (q (q (w 0x3c629d85410186 0xe5429b81ef0a59 0x217a07fc537054e 0xbc629b88871006) (w 0x8641d4852d9272 0x9944cd43a981e2 0xea411a822b055a 0x3c410c8537110e)) (q (w 0x266c2f4885e8457 0x266c29ec2650753 0xabc0d888b88b3f 0x167a115c22b11ee) (w 0x8ac078821912ea 0x150415980f18a6e 0x19ac44088b48457 0x23dc1a786ed0f46))))) (q (q (q (q (w 0x8ac35e84270dde 0x12da115c0f10dde 0x115c464823b046a 0x220c2a283e1080a) (w 0x109c2aa85230a6e 0x187433580ff0d7a 0x1a8c377822b0f46 0x3c606188f701e2)) (q (w 0x272435b40ff8556 0x9f411f829103fa 0x27142da80db0b16 0x4cc48888f70a6e) (w 0x1aac35180ff0d42 0x20c453040c38186 0xff41fb84051456 0x30c49b888703d6))) (q (q (w 0x30e29b821901e2 0x14dc08688ef049d 0x3c649b80c30432 0x20aa07fc1a50995) (w 0x230c20d410d8d9a 0x284c50041eb882e 0x30a115c2cb062e 0x14f2061c0f1053e)) (q (w 0x30c10c8371046e 0x1daa078c53713ae 0x1da2127c6b907ce 0xf9c3a142918ca6) (w 0xf9c36442af8d56 0x150417842b38d42 0x3c410c82a7047a 0x8644ea852c85e3)))) (q (q (q (w 0x24e41ca434f81e2 0x1434251853706e3 0xd9c37986210c96 0x1a44363874f084e) (w 0xe5610c803f0ea2 0xff634281e30da5 0x25fc34f81e30f21 0xf9c34943fd87fa)) (q (w 0x1fc422c83670d06 0xacc21385550ce6 0xe9424c896f049e 0x217c29884910926) (w 0xf842a385231272 0x8641b884a307fa 0xe541a7846d0c16 0x14b429d80f105e2))) (q (q (w 0x69a078c21901e2 0x75422e42b391c2 0x41c04041d5834e 0xbc403e81a685e3) (w 0x14dc06180f10f9a 0x60402b82b281e3 0x69e33a80f702fa 0x96c13c802912f1)) (q (w 0x19d40d3853b054e 0xab20d3c0f70302 0x69e07b81a7040a 0x9f43ff823f11d9) (w 0x60402b812d0f9a 0x69c446853702fa 0x30c10c80f101ee 0x28e00f80a281e3))))))))) (q (q (q (q (q (q (q (q (w 0x73206bc09501ad 0x3e412540f782f2 0x7360cd88f2834f 0xa32102c26d0ded) (w 0xfc147424b807e 0x9e601f828a84b7 0x1f72145c03f0f9d 0x13fc2c2428d8a6a)) (q (w 0xace014865a851f 0xf421a7c1b10b6d 0x12cc270437189ee 0x80e0ce8202872b) (w 0x1d921e8c5331041 0xfc4c443fd856a 0x117601f88fe880b 0x143a0f1c57103c5))) (q (q (w 0x221c1334491807e 0xae615c87da84cf 0x3da24cc8530fad 0x159409a40f7817a) (w 0x138627f888a826b 0x231a287c2b711cd 0xadc139452d807e 0xd1e01f834684e7)) (q (w 0xf4229dc3011295 0x15b44cf43d189de 0x14f629b88ee89df 0x8aa264c4e30991) (w 0x16c223422b90ee 0x41c08081a48a83 0x75600781d48acb 0x9c2a08565101d)))) (q (q (q (w 0x54c0bf817d1196 0x3c22a0c0c301e2 0x30c2a0810b065e 0x1aaa085c29f01e3) (w 0x752197c691032e 0x217c0f483a904a2 0x42c29b88870552 0x30e07880c30432)) (q (w 0x6aa078c4cf0ee9 0x249c3fe410b89a6 0x9460c5868483ab 0x1b4a1d4c96d0d45) (w 0x17922a0c6ed030a 0x25a42334565854e 0x10ac216837d0b0b 0x614128459f89b6))) (q (q (w 0x14f408242518752 0x41629b88870536 0x99413583950a89 0x154c3a943958a6e) (w 0x936002824c8a7b 0x232434a88e30dc5 0x15062a086b88aa7 0x9c22dbc43108c5)) (q (w 0x1b2a138c489003a 0x17fc16c45e9830a 0x1af40c886868ca7 0x9e2128c2510752) (w 0x6e43de43a983e6 0x199e0c784848cb7 0x105a337c1a509d5 0x1a02339c31d02a2))))) (q (q (q (q (w 0x51c52a467d86ba 0xb7422082d08d03 0x52c0a086068883 0xc6c27b82da8297) (w 0x1a1627f835a8d07 0x482343c43b0829 0xd6a1e0c1250782 0x23641a9469789e2)) (q (w 0x17c02b85728de7 0x1d0e18984128def 0x1d8e2788379125d 0x24b23b2c601006d) (w 0xb9c45f479d8626 0xc6c27b89dd05b6 0x25406e42db800e 0x1fcc49640dd89fe))) (q (q (w 0x1d9210bc037042e 0x111a10bc2170fe6 0xe4a223c00d02ae 0xdc20d84170856) (w 0x1e861f780368ecb 0x28023d4c53b05a1 0x145a19bc2cb066e 0xa0228bc47d08fe)) (q (w 0xb8c05880690352 0x1f1e45680368163 0x1ea6216842b0f51 0x111a3e7c38d102d) (w 0x1fcc2c94447863a 0x81417e45938f8e 0xdc3d08466840b 0x117c47c83bc85fb)))) (q (q (q (w 0xbf42c98535006e 0x10241aa4217842e 0x164e346854685fb 0x85a040c1090101) (w 0x1b0410b468d8c32 0x1e862c384648d83 0x292337c1a90cdd 0x10341aa47d780da)) (q (w 0x191439647db82fe 0x145c25846458e76 0x106c33f87648963 0x236a3b2c21702a6) (w 0xf461e884ab03d2 0x21404a81b30479 0x15a436084b10b0e 0x85c217842d0d1a))) (q (q (w 0x119c1ff8465136e 0x14cc30c468d806e 0xfbc1ff868d06e2 0xdc610b803708ce) (w 0x266230cc463006d 0x1ea41b843af875e 0x14d401b83ef11f2 0x1a3601b83ef0c32)) (q (w 0x10c430081b50559 0x180601b837108be 0x18ca360c6ff006d 0x6d450082ad0692) (w 0x180423183f90d82 0xdc3468371042e 0xd2404a87648c03 0x54c346837102fe)))))) (q (q (q (q (q (w 0x279a1a4c601042e 0xdc41b4837506de 0xd2401b842f1046 0x228449686188693) (w 0xb9c4ee46018f8e 0x19cc062866f0122 0x223c23d88bf0b0e 0xd2427b82170636)) (q (w 0xdc1b7837506d2 0x208c300421786e2 0xdc10b8349085e 0xf7210bc7a3006f) (w 0x1b8a015c02b004e 0xd264b886b110f2 0x171a1b8c1090135 0x15922e3c0370386))) (q (q (w 0x3c43bb4601846e 0x18661c0846681e3 0x11ec0d9847d1441 0x1a640e1868e8ce7) (w 0x3c607887788d1b 0x1b063c481c30e79 0x178646e85e10ef1 0x5d20b8c03702e1)) (q (w 0xdc22d4175806e 0x115e01b845688b7 0x5da0b9c03702e5 0xdc22c4177806e) (w 0x115601b845488b3 0xf221e3c037078d 0xdc1e243c9806e 0x16be01b85ae878b)))) (q (q (q (w 0x25722d5c0370b55 0xdc24246ff806e 0x1d9601b896a890b 0x16d23d1c0371315) (w 0xdc33d45b5806e 0x1ea601b897c8cf7 0x159a3e2c0370f89 0xdc2024567806e)) (q (w 0x1f1e01b89c4880b 0x82a3eec0370fbd 0xdc000420b806e 0x1e9e01b87a68003) (w 0x29023d7c0370f5d 0xdc3d247df806e 0x1fb601b87ec8f4b 0x23b20f1c03703c5))) (q (q (w 0xdc49f47f3806e 0xd4601b83508ff7 0xdfa277c03709dd 0xdc17c437f806e) (w 0xff601b83fc85f3 0x16fa248c0370921 0xdc06145bf806e 0x18be01b862e8187)) (q (w 0x14f2401c03712fd 0xdc333453d806e 0x199e18c8462806f 0x1b6a407c617078d) (w 0xf22102c81f040a 0x14542a54821904e 0x15441cd84670696 0x15461ba85168737))))) (q (q (q (q (w 0x1a4a415c4f10736 0x15b438a485f920e 0x1d40ba487790ce 0x220e189880890f3) (w 0x205a015c02b0161 0xa7c08243af875e 0x225609981729117 0x2be1cb80af0bdd)) (q (w 0x16d22f7c12d02ed 0x8320bbc1770f7e 0xcec430420d829e 0x22d60fe84048677) (w 0xc0618082fb12a9 0x1e5e0b388f70f2d 0x9f40e782550345 0x13f450641a384fe))) (q (q (w 0x209e41383c4839f 0x158c0e182470ca9 0x208e21788228cab 0x1cb245cc07502e5) (w 0x117622e874b07fa 0x143628682170c8d 0xf22461c2d5090d 0x16e43d443c98c2e)) (q (w 0x8364fe820c8b73 0x1aba463c3810b0d 0x6143b085898b12 0x232636480890312) (w 0x23d43e6807d0fd1 0x9b446486e105e2 0xbc614d8089097e 0xbc617882350b59)))) (q (q (q (w 0x63c37080b51211 0x24cc34981950d92 0x22205ac2f10ec2 0x1fa402b8893053a) (w 0x63c370813d016a 0x24cc34981950d92 0x20b205ac2f10ec2 0x50400f808902c2)) (q (w 0x2d407a817d0302 0x24cc0c786c90dc2 0xbc43498761032a 0x16dc0b0c403016b) (w 0x54c04444bf816a 0x6040be801f10da 0x1b240c386e101ea 0x2d41788693097e))) (q (q (w 0x5044788868897f 0xeec15981808283 0x1b2437081410112 0x12fc35781910316) (w 0x5061788693000e 0x1fa4159c08b0b91 0x1abc0c886c90cea 0x2d4178869310da)) (q (w 0x17d21ddc1ed0282 0x1b840c586af02c2 0x2d417886930776 0x1b240c8858882c3) (w 0xbc4349816105ee 0x53c42340b5816a 0x1b8435788510fd2 0xa7436481870322))))))) (q (q (q (q (q (q (w 0xbc434980b50112 0x27c3ea40b58282 0x50614d85ac813f 0x5020b0c64d0acd) (w 0x227c04442f1846a 0xbc442f42f780de 0xbde38e808905ee 0x15b41ddc29f0ed9)) (q (w 0x1cc404482f707fa 0xbc411e42f78e3a 0x14042a68089069e 0x2241dd82f70ece) (w 0xd6418986f085e3 0x96217bc7bb06ae 0xd9c22c4259818e 0x12fe20086188777))) (q (q (w 0xcd20e9c1d3051d 0x864420428f883a 0xbc6044828705e2 0x1dac04482370281) (w 0x2141ac408985e2 0xbc62c384628283 0xcd601f82250e59 0x12400b81f9115d)) (q (w 0x20dc3e3817304b6 0xfc3d487f90f8a 0xf8c1f285f88093 0x162606c873e84b7) (w 0x16b62b784270f49 0x23422dbc80f0f89 0x1f6c232408f811e 0x60423388a30b93)))) (q (q (q (w 0xf3c2e4467589f6 0x172623381810cea 0xd5c1ac82fb1475 0x19d6235878885f7) (w 0x119a1a2c3451279 0xa6c433469387fe 0x1e0c42146af8396 0x68a357c00d0d5e)) (q (w 0x219a0d1c6af0a6e 0x72e0e581d104d6 0x14dc0d1809b04f6 0xb431d827a83a3) (w 0x68c3c181d10012 0x81c2bc41a38a6e 0x9ec3c186350346 0x13020d1c1cb0a6e))) (q (q (w 0x26542da416182c2 0x74612384048397 0xaf416084bb0eb5 0x9ee15b8072840f) (w 0x1e52054c31b0151 0xc1a15bc31b09ee 0xc2446643078a72 0x16aa31ac121024a)) (q (w 0x2084226463b80ea 0x184c1e246af81da 0x1dcc0c686b48c27 0x21f43b946c98dd2) (w 0x1bfc08883c48dc3 0x10f2088c67b0c2a 0x201a21ec7111236 0xccc19d455d8aba))))) (q (q (q (q (w 0x93e12787768677 0x298a101c4d30405 0xd2431d46f187f2 0x5da31dc1670d2a) (w 0x23920bbc16704f6 0x53413dc7ff005e 0xfc20d872102a2 0x54413d471d9176)) (q (w 0x89401f87490166 0x13fc136871d0772 0xf1a13dc0951176 0x1ca1dcc3e701c6) (w 0x9b4112427b84f6 0x1c8601687fe8e3b 0xfc3f3818100be 0x25427f8061012a))) (q (q (w 0x25449d87e680c3 0x25442680608e63 0xc7439087bc80c3 0x20f427f803f0636) (w 0x1842068731012a 0x186039827b0e3a 0x9b401f82250e31 0x1c62030c061056a)) (q (w 0x1c6213dc03f053e 0x1c5c13d803f020a 0xa543ff410580c2 0xac401f88e100ae) (w 0x14dc13e81810a6e 0x24e4249881a84f7 0x21bc1ca86d503b6 0x4fc02f82ad0362)))) (q (q (q (w 0x1c1444587ff0aba 0xfc158827b020e 0x1ffa02fc537110e 0x41c080888b108e) (w 0x17c0be805f007e 0xcd202fc5630186 0x41402f806180c2 0x189437b405f80e6)) (q (w 0x14dc443810700aa 0x2540bf81810ede 0x17c03084ff00e6 0x222c42c887280ab) (w 0x17e02a81670a6e 0x19da030c3cf0b65 0x15602a816700be 0x25e202fc53710b1))) (q (q (w 0x1b8a039c02d09f6 0x1cc2b540c38b56 0x14dc35340738a6e 0x24dc133407380e6) (w 0x1cc29b827d04fe 0x8d415489728203 0x4140f4823c820b 0x14dc13f827d0202)) (q (w 0x14dc494805f00e6 0x10dc538405f9116 0xb94189868480e7 0x14d441c40938126) (w 0xeac1f78a428203 0x13c4379410588c6 0x223403e861a820f 0x53c0a5413f8cb2)))))) (q (q (q (q (q (w 0x53e1b786928297 0x1e120edc56f0c5d 0xad43e041e989fe 0x9ee2b883ba84cf) (w 0xcda13ec03f1129 0x14e4015427f867e 0xa5618b84c88057 0x2a2115c9770455)) (q (w 0x15bc40140a989ee 0xcde29983d08563 0x832057c2bf015d 0x13c4258420d801a) (w 0xd161f98344867f 0x2c2030c02f00c1 0xad42e340b18a72 0x1c4bd806886df))) (q (q (w 0x12c140834d05c6 0x1e542ac835680d3 0xe563d38744869b 0xeae02b805b0139) (w 0xeee48f85e90d61 0x1a021e7c2a70aa5 0x3b437443d1863a 0x138c51243f38e72)) (q (w 0xe8402e8a0110c2 0xc861908411082e 0xc5c271820f10c1 0x1522107c4370642) (w 0x17c04443179456 0x124e1c283c48643 0x7e07a801f0301 0x2522258c4bf0f41)))) (q (q (q (w 0xfb648d885707da 0x12de1818515096d 0x892264c1fd0921 0x16c05844e380be) (w 0x14e43d9880906b2 0x9c613884868163 0xc96192832d0975 0x14560f281e10911)) (q (w 0x15663a6846b0e95 0x99a2b5c7f50e75 0xc0416845ab83fa 0x1c442324301873a) (w 0x7c60f8830a873b 0x18ca185c31f03d1 0x256218fc14311e2 0xec18645c790c6))) (q (q (w 0x13dc495403b85c2 0x19627b806485c3 0x2f606080bd1009 0xbc22f4c56f1179) (w 0x1bc35742f1897e 0x3bc23144bf85a6 0x65c00940ef88ca 0x69e0818109034e)) (q (w 0x119a312c8d705a1 0x2544bd462f87de 0x13ec0344681864e 0xc9c3124069864e) (w 0xa9c008432785c6 0x19c633883348c4b 0x218a349c1f10a95 0xfc0ba817100e2))))) (q (q (q (q (w 0x82427c84ea82e3 0x118c4ad892c8d4f 0x17d620185f48de7 0xec237bc0a90d05) (w 0xec62b385af0c9a 0xf7217dc2fb08cd 0x15b43f947058ad2 0x18bc1d784628e33)) (q (w 0xd421d7c3ef0d66 0x8d433c462f848e 0x22c3524679854e 0xd2418f88650c66) (w 0x219435246798cf2 0x247c305807d0102 0x1cca33cc6b10cf2 0x126a352c73d0ae2))) (q (q (w 0x38c39e449b8a66 0x4cc4a647218d72 0x16bc2cd87c70b5e 0x23ac2b881d68b37) (w 0x17a20ebc7ed01b2 0x20ac3ba45e98ae2 0x15723b0c78d0bd2 0x1dd42b6878f0efe)) (q (w 0x22723b0c7610bd2 0x8640eb87450ade 0x15720ebc76103fa 0xa7c3b081fd0e92) (w 0x21dc0d985868ecf 0xa6c3b383ff1056 0x21dc0d9858c8edb 0x1d9c3b6829b1386)))) (q (q (q (w 0x152c25b84668b1b 0x23e42c344b78696 0xd2c330476d8a6a 0xc64330c533096e) (w 0x1a7c2b6869c8633 0x1cfc2b6873c8d3f 0xc64231476f80be 0x1d3a18cc7670b1a)) (q (w 0x1d2444e856d0736 0x1d840fe87670632 0x17942b787148633 0x8dc2c6c29b0737) (w 0xa7c2f0476181b2 0x75e18c81d70ec2 0xc66377856d0dd9 0x1e2a3b3c46b08e9))) (q (q (w 0x1dd23c2c7730ade 0x1e6c45445e98bd2 0x15bc39f479b84ce 0x2223d0c05f0e66) (w 0x14842468535077e 0x11ac3cd84a30a8a 0x18c42e188b700be 0x99c2e285d304ee)) (q (w 0xd621dfc1c30ac6 0x1f0603787b389e2 0xeba3e6c56d0d75 0x17c12b47d581be) (w 0x1e2c2b6878884af 0x95e13282568adb 0x9963a2856f0ea1 0x160a1cdc2370735)))))))) (q (q (q (q (q (q (q (w 0x9943d081d7048e 0xe6a132c2370b1a 0x1e1429984ab0daa 0xd5a132c82b04ca) (w 0x9922b7c4f106ea 0x15c43a2426581b2 0x61435545838e9e 0x70c36b856c8dab)) (q (w 0x15b613285690ede 0x11942b488870b0d 0x9942f0846707fe 0x1c8407187cc8daf) (w 0xf12390c76f00be 0xfe43c987b51446 0x199a3a8c5e107c2 0x1d4404446678ad2))) (q (q (w 0x17c443866707de 0x24d23a8c5e10ad2 0x1f4c231881911f2 0x1c8404483ef12c2) (w 0x185436b875101b6 0x158c2b682230b8a 0x17842b481d700be 0x100c333422384ca)) (q (w 0x88e13285e10446 0x15b643385710bc9 0x160c122c2470489 0x75c02f85630d4a) (w 0x199e111829f04ca 0x6cc2a2855b0209 0x4162b486670446 0x4142c782450e4d)))) (q (q (q (w 0xa7c0eb805f0ac6 0x5ea082c2230552 0x1bc40fb42458f3a 0x11f433382230ad2) (w 0x157418c4105820a 0x1d42ae869e83ef 0x17342e441f783ee 0x99411a891503ee)) (q (w 0x6cc082806f0ad2 0x1bcc028854683ef 0x21dc443823d04d6 0x8f41be84508447) (w 0x7dc11188870de2 0x7de2b482650432 0x1e6c49185030979 0x1dcc13385c30dc2))) (q (q (w 0x17a40eb857109f6 0x9940fb805f0d4a 0x195414f874e8447 0xb4c1aa83b50a46) (w 0x12f4246830f099a 0x128c49186310982 0x8743cd85c30b8a 0x13ec360878908d6)) (q (w 0x1a942f082230f06 0x41403781f70bd2 0x75c02f85630ad2 0x148c1df410584ca) (w 0x7de123846b0caa 0x88e3b985710f11 0x17c39b855d0d49 0x14cc339426784ca))))) (q (q (q (q (w 0x1dfc3a481f70ef6 0x4140eb821900be 0xc662ae8267053e 0x12bc24d81b90439) (w 0x87608281d70ac6 0x75c10e81f70445 0x179c40685e904ca 0x160c2b6824704f2)) (q (w 0x9940eb846d0632 0x75e133829f0552 0x118c2a5843f0a61 0x12b44cb41f783de) (w 0x4141f7845f1476 0x99411e81b30bc2 0x4160eb80990432 0x178408286611229))) (q (q (w 0x26410c8265047a 0x205c2b0410583ae 0x41416282c7043b 0x99411e85e10366) (w 0x16440eb80990432 0x86404c823d0366 0x41613281d70bc2 0x88e0da81b310ed)) (q (w 0x178411180510de5 0x75c13281050d3e 0x99e29984b680a3 0x21dc13580510a8e) (w 0x41434f82230de6 0x8d413281d70bc2 0x9940eb81050d3e 0x88c217855e80a3)))) (q (q (q (w 0x1574082c48108fe 0x10b4215821c83af 0x41641581050b22 0xb4210eca1500a1) (w 0xe6a132c52f1462 0xc6608280d904d6 0x226a115c4ed0455 0x13b410c82370b1a)) (q (w 0x36418c854510ea 0xc021bec051020a 0x21d4115837d08fe 0x1442a585450a6a) (w 0x14fc10e422b8632 0x144444d421d8456 0x14427682190ec2 0x8742a388750456))) (q (q (w 0x251210ec319020a 0x6cc37b422b852a 0x14410c82a90ada 0x41410e85e1053e) (w 0x14602889c7117e 0x15b2082c7d5059d 0x4119822f03ae 0x75e154856300a2)) (q (w 0x9ac2a3826708c5 0x17841118877048a 0x1440008233045e 0x772028c1d70ac6) (w 0x10644b241d780de 0x1443e2421d9102 0x916028850c8447 0x99e18e8a110d15)))))) (q (q (q (q (q (w 0x744123821b0395 0x15220e5c051056a 0x14422d4295948e 0xc660288456859f) (w 0x141a1bec0510a15 0x1442ab439b80a2 0xefe0288508876b 0x115220cc05108b1)) (q (w 0x1442aa442b80a2 0x114602885ae887f 0x1e8a22ac0510dfd 0x144331445780a2) (w 0x85e028821688b3 0x19ea22dc0510b69 0x1443d4449b80a2 0x12de0288566895f))) (q (q (w 0x1f1a202c0510809 0x144105450380a2 0x141e02887a68417 0x1f7a284c0510f5d) (w 0x1443d2450b80a2 0x144602887f28a1b 0xdfa1a8c05106a1 0x14417c437f80a2)) (q (w 0xff602883fc85f3 0x16fa248c0510921 0x1441b7453180a2 0x1176028845c86df) (w 0x1220e8c05103a1 0x1440b0404980a2 0x446028811082c3 0x16da0bbc05102ed)))) (q (q (q (w 0x1441ca453f80a2 0x155602885b8872b 0x13222abc0511169 0x1441d844c980a2) (w 0x156e028862e8763 0x126a028c0510b35 0x54c3f3455d8ba6 0x158e3dc88288abf)) (q (w 0x7422aec55d04ed 0x11ac4894567825a 0x14243a5456d896e 0x1eac1be45718e9a) (w 0x22922c1c6ed0dc6 0x22a4396458d80de 0x7522c8c74d0e96 0x62437541d58102))) (q (q (w 0x91c2ab459b8da2 0x16be21787328aaf 0xac22dac2b10e7d 0xa7c2da45b78326) (w 0xfbc35487330326 0xcd436283e107ee 0x15ac1c284a88b6b 0x197c4048411041e)) (q (w 0x1a3c16183130f3e 0x36439e848506c6 0x1cfc20e842106ba 0x1154283861d112e) (w 0x1cd4105849b0b6e 0x1cb419a83e10e5e 0xfbc39981930b6a 0x1cdc51283230d8a))))) (q (q (q (q (w 0x83c1fb86a8841f 0x139c48c8656841f 0x12143478a710602 0xf8420e87370a02) (w 0x254c5004421841e 0x108406c873c8953 0x108410b861c8843 0x1f44144421866a)) (q (w 0x1a3c273c88d0cb2 0x65436d86a90b6b 0x10842dcc1890326 0x16e422a44218d8a) (w 0x108419a86c507c2 0x12a439b87d88843 0x83c2108733085e 0x12a41fc88248953))) (q (q (w 0x29121fcc4210e66 0x1b6a107c20f0e6e 0x1aa40c481950b6a 0x83c39985b70562) (w 0xfe439f86c507c2 0x4b43a1420f866a 0xe1421e868f13c6 0x88c41b8617078a)) (q (w 0x22440f84430d52 0xfbc49683ff0806 0x83c1f087370cee 0x2ec1c944218db6) (w 0xcf40a1841302ca 0xfec388839d0666 0x1cdc1f8840112d2 0x229a0b2c20f0842)))) (q (q (q (w 0x1aa199c2d1067a 0xfa41d6844b013e 0x5fc0be83330596 0x50c218894f08ca) (w 0x1084107873702ca 0x59630a849a813f 0x195a199c29d041d 0xaac362433d854e)) (q (w 0xfa61548656873b 0xfa434781950b5d 0xfe423143fb873a 0xaac36281950e66) (w 0xfa61fd83e90d1e 0x1cca1fcc09f1031 0x1b141fc83fb8b72 0x64c379873287f3))) (q (q (w 0x1b1439b84e70d52 0x1aa450187328803 0x10043478191032a 0x10061fc86c50e6e) (w 0x1aa439984db0d1d 0x1b6c0c28189030e 0x100636287370802 0x15821fdc3fb0d89)) (q (w 0x100439b83f9118e 0x28c3e543f987f6 0x119c0b18305007a 0x10041fd85f50806) (w 0xfe434781910d52 0x1e4c178403d8d8a 0x1aa40c3868f0e6e 0x1cdc20084b1030a))))))) (q (q (q (q (q (q (w 0x61435481870d1e 0xf436d86c507f6 0x482051c33d007b 0x14e02981ed10e2) (w 0x63c399809f08c5 0xf44a380530db6 0x1942029c0a30d1e 0x21c20f6c03d054e)) (q (w 0x1b6c09186330116 0x1ccc1c1818f060a 0x1e4c0f68339007a 0x1cdc279868f0e6e) (w 0x48e02980a3007a 0x20a20f6c4430b09 0xbc640a866d108e 0x1ccc0c786db027a))) (q (q (w 0x1cdc029812303da 0x14e01e80a30d1e 0x14c06a873701f5 0x1cdc40b81ed007a) (w 0x35601e805301aa 0x1ccc0c782f10db5 0x1a3c02980d101aa 0x1c9a029c03d0146)) (q (w 0x27c01e83e903ee 0x65c32b868e8147 0x14c35480a30e66 0x14c153803c80a7) (w 0x10c442a8462807b 0xdec2e6857480a7 0x3562a7850c8147 0xff207dc1330a61)))) (q (q (q (w 0x13741da412380ea 0x7de01a812a83db 0xbc63fe818f0025 0x5da19cc22f0dc9) (w 0xcbc3a2433d8396 0x1160818044865f 0x1792081c91f0dc5 0x21943fe437b8552)) (q (w 0x43203ec08100fa 0x1a421f4c941032a 0xdea1fcc6c7032a 0x3ec3a2437b845e) (w 0x6dc0e6851c81f7 0x9e41a881f5036f 0x70c0e0857d0c52 0x115c13b8139026e))) (q (q (w 0x162c2eb8247067a 0xfee24d889708b6 0x5a61fd81690a61 0x1ce21fdc82702e9) (w 0xbac27d84cf0ada 0x1006170898f0e76 0x1cdc1e880c51051 0x1c5c162840107a3)) (q (w 0x83c21c86fd0e7e 0x263c1e844018626 0xb1421c831306d6 0x28921b5c4f1041e) (w 0x213c41943d18e6e 0xdfc25d82eb0a9e 0x248c1e88a5d061e 0x126c257841d112e))))) (q (q (q (q (w 0xf439c856b08aa 0x27c399820f07c2 0xdac180873b09e2 0xcdc39e43d18e6e) (w 0xd74283441388da 0xc0420983d10843 0x1cdc01e873d06d6 0x86404f873307c2)) (q (w 0xf8401e842086d7 0x20a21e8c09f0e66 0x1a3c1e881ff146e 0xe84133850706ce) (w 0x1074107873705a2 0xf8404f873308aa 0xc420ffc055007a 0x15ac2b684bb0402))) (q (q (w 0x20cc39681ff0e72 0x133c10782d10742 0x107439b83010e76 0x212423784af1246) (w 0x1154195841f06c6 0x1541f0803d0a0e 0x1cbc39a809f0e66 0x15b44de84ba83ff)) (q (w 0x1cec02a87390ad6 0x212439e846f099e 0xb1c17683c3067e 0x1cec2a6872f0e6a) (w 0x171c424426788da 0x25416a82d70db6 0x17442b58499090e 0x1cb438684a30956)))) (q (q (q (w 0xdac41984f10e2e 0xb440ff83a10e7a 0x1bd439a830104ce 0x10741e8820f0e5e) (w 0x126c31885070656 0x88c41b84af1246 0x28ac3548a250112 0x115420f854d0e6e)) (q (w 0xf41f0809f0e66 0x279a133c58903ff 0x99c180846d0786 0x7fc39f8737083a) (w 0xf8404f873308aa 0x1cdc1804267807a 0xe1c1cf850a85ab 0xb542b58429067f))) (q (q (w 0x56c397873506c6 0x141c22a832b041e 0x27c39983e1007a 0x7fc39b8a250112) (w 0xbd446142d584ce 0x137c2b5833f0852 0x99c39c82d50e7a 0x289404481ff0e7e)) (q (w 0x56c39b872f0e6a 0x141c22a832b041e 0x27c39983e1007a 0x7fe19a849b0c62) (w 0x99e0ff80730e7d 0x1cec2b5846b00d1 0x8ac23481ff0596 0xe7c1cb851b08d2)))))) (q (q (w 0x56c39787350852 0x14d40ff820f0646 0x1ccc22a873f04ce 0x225c01e83e1013e) (w 0x13c417440698936 0xd7403483630e7a 0x1ccc01e83e10a0e 0x83c39f8445013e)) (w 0x1cfc152867103fe 0x69841e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(2,14794586003383372562438),(5,125356406538375),(7,125356406538379),(8,125356406538387),(9,657604719695413264),(15,87421443186823),(21,1040450275607961738),(24,8781546491630270398599),(25,7932847631706153353351),(27,12987016787981636984849),(29,8560262142083443400839),(30,12214255649),(31,516155),(32,1026940026146586778),(34,8265109706363072757856),(36,145657469730894100293893100078064612884498),(37,8523413693779313803398),(40,460560848034067975046206578710),(41,125359426822301),(42,63),(47,183),(48,126458401448087),(50,15772434602),(52,977381186375483446),(53,66498447057536491931697290),(57,16980295885),(61,163421989087055435124835434502),(62,1008924524702474336),(64,118208171483271),(68,14362787926),(71,118209245339783),(73,118211258736775),(77,98416425255046),(78,1026935627563204762),(79,123709622239286),(80,900812294048522374),(81,15302664349),(84,129207918936203),(87,2028471242300489109506482273075206),(88,8781690629361355063494),(89,1071982069196996750),(90,14362001441),(94,15771820179),(97,554644893711711693234797461518),(98,14765605011),(100,71939720181062681064857742),(101,203423811911730),(102,16510754991),(106,37783248892016100811194400),(107,96217066496030),(108,2072817),(110,788217355763269766),(112,128654136025194),(119,125359426863257),(120,9298240005718076661856),(123,85222285762590),(125,8264979067332819410973),(127,71939757254709655643439238),(128,16376324249),(129,8264852999535111446558),(130,1013393482733314071),(131,1085492868750590150),(133,1000289707918863523600560095266),(134,98967322066972),(136,46547223119878123004624918),(137,963870386419859607),(139,127008090284242),(145,463901001343295505),(154,12215238719),(158,87421711753363),(159,1053929734247948394),(160,1071971073812324497),(165,842260551895662620),(167,1843401),(174,609138438938087850119729102982),(176,481939041164967978),(177,121510531637384),(178,2809918),(180,163426825712837747556930035743),(183,1396148323836420134),(184,7890565457472423925014783756255249),(185,10551816850933027127310),(186,10551816850933027094542),(187,247715023680618510),(189,125359426838730),(204,80273610948643),(209,1080966727188471920),(210,94018043199622),(211,64985629549024475609833505),(212,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,99515601338502),(219,8195009662498192237714924686901287),(228,10847144907794660253702),(229,2176963524517500731407),(230,1819518574713471015),(231,1892527),(232,32439284351002),(233,127005338452103),(234,67707778714529591104512096),(235,8486322025257252208655),(236,1035927981531660455),(237,12987070831177165439005),(238,8486322025257252274310),(241,4169432588351824986129),(243,1008893738108371040),(244,111063963394187),(245,9298167931629888307354),(246,1711436584052170797),(248,128102769434758),(251,972861642084851847),(255,119310703312950),(257,18777556488058128429460754557214982154),(258,963870386419859479),(259,199027308986435),(261,3383355),(262,1058448728984379531),(263,119309226704950),(264,128655344124075),(265,128654538793098),(266,1071982067720773774),(267,3383358),(270,940943845391890266891332968546),(271,6862846396840844648499),(272,122406174417886809864421391),(273,3506238),(274,12550848575),(275,1026944424864317652),(290,62129386946622),(293,172627285393434),(294,1338782651207984607975840436797446),(295,8855446079355061403737),(296,711654513233231905),(299,1523891),(300,116010692018355),(301,123314123386405015691821122),(306,9076883577134118437045),(312,7261360160768999016161786257309768),(313,11437373169657520209951),(316,172627285393450),(317,12987016787981905428497),(318,10551803340134145040398),(319,15906554061),(320,127008761372838),(321,203426094538802),(325,1360145915297783822),(326,15571017881),(327,111061009932371),(328,8634085150470546735193),(329,123157852962846),(330,13208976761038540685350),(336,92369514004496),(343,7896044216647773003834),(344,4612122915973915475997),(345,10671595659),(347,15772229774),(348,6288294709540321106910483858055195),(353,14794739153262386675778),(359,1585320401054597152),(364,1468220762355195910),(365,1058448178691555463),(368,15772287111),(373,8633913996085943459883),(376,67705232996282978609143839),(379,8781690635958222987406),(380,34088014921766),(381,8781677123510677930126),(382,995411530085875854),(384,129207918862540),(387,127008090284182),(389,129205905252491),(392,181424519471114),(394,129206576586950),(395,1108013066984456345),(396,1585320401323098144),(399,10671595655),(400,1753174),(402,1630361895557537869),(403,609138438938038318221617119334),(407,8264979098125117898785),(409,119309562462262),(410,12214329398),(411,1085494518957392046),(412,98967791845406),(413,129206643695786),(414,2176963524517836308502),(417,8781677119112228790414),(418,1108016914402713750),(419,1414189110826254383),(420,1008893188151312417),(421,2007261),(422,8781717657555987677326),(423,16913326249),(424,58827831918639),(437,65590940891947993238257711),(439,463901001343385614),(440,968372336846889098),(445,139103254732896),(446,202317723697232),(447,481941789944037418),(453,1522263958689046546),(458,67706708483575405571686432),(461,1657386792527921232),(462,139100435169308),(468,172634801659954),(469,1026935627428520075),(471,123709487775768),(472,4827728501370385291166834191753238),(474,208915598770268),(476,12618009843414642122777),(477,8264852999535111446559),(478,125359426871505),(479,202317723697256),(480,6198795141982702403718),(481,15503999177),(482,1540279456911474710),(483,1540279456911376406),(484,1932092074401251350),(487,1008905832937685025),(491,9113587888804125139090),(500,6641584557044408262689),(502,1026944424528289937),(505,8486322015906839584791),(508,6862891436133170233377),(509,217903744076348815426325757966),(510,56628540203022),(512,5111704548968977406655748821729334),(514,32438948806682),(517,117661301424274),(524,1585320401323032608),(530,123314123386407213708361757),(533,1585320401323098192),(543,208915598835804),(544,9335079440223802286234),(547,14362828939),(548,12618009843415447429145),(550,10551929453568162258958),(552,279240771163570190),(554,436899747295903776),(555,279253966913945622),(556,396364600662482975),(557,3539006),(558,91282533493061179851268110),(566,1917155),(568,132506923573383),(569,10551929453568162258970),(570,108816532138533191453835302),(571,172627285434394),(578,12987016787981636993041),(584,3959767066),(585,1540347076943732758),(589,3440702),(591,8486511180284925698087),(598,231),(599,3407934),(603,3473470),(604,76171403514796272009248968),(607,60149335686491133622616095),(612,58827831894042),(620,1135039063265132758),(624,114362498277535),(625,1531967),(626,116009685147786),(628,14351864145614343323654),(629,9298240007917839073450),(631,563012083009585214),(634,163425615864559321056148537350),(641,279240771163602966),(643,436897547735777312),(644,481941789675601958),(645,63778251751486),(646,436899746759032864),(647,11437373169657520111647),(648,3959832602),(649,1949911),(650,1612345298024603689),(651,132507124932816),(660,10551974489564368805902),(662,1396148323836420118),(663,135254427476149),(664,3959873562),(669,16510492873),(670,188030850195478),(671,396364600662540310),(672,8855148809893817745441),(680,132507124932833),(681,1008893188419747873),(682,63777177845810),(683,481917599413035034),(684,1053968769124950074),(685,58827831959599),(686,279253416822489110),(687,12550791327),(689,7932816104309470052406),(690,123156577886304),(691,85216111026218),(693,1053968768856514614),(694,486447590540820522),(695,132506252296334),(696,70730646787437730873163814),(697,8781686124661343109254),(699,14499438098204019736582),(700,96218677321867),(701,14315123789751604543522),(702,14942159955973048975366),(703,15089733908562725388294),(704,15089887040847405711394),(705,111230030850594452271890462),(707,125359426871496),(709,3547451),(710,130855171923983),(711,102266662355002),(712,886435798775119776134115835951),(713,76171403514796272344826056),(714,14499591230488700059682),(716,3350805),(717,8633787881006215995425),(719,125359426314385),(721,3547421),(722,3383583),(725,11142315362309506523183),(726,4612122911575868964893),(728,14647165183078376472610),(729,1035947225669755014),(731,4612122915973915451417),(734,16980386008),(736,1630414672786972770),(741,3547439),(742,125359426838737),(743,3383607),(744,1049438776252481590),(745,3449143),(746,8633918497494601515146),(747,3547447),(749,30225248653401504820248600),(751,3350841),(753,1071983170252619981),(754,123157383282784),(757,80273610948675),(758,47153494062834282639663137),(759,10552235702191046967310),(760,12617969311018801094687),(761,3285323),(763,711649014735487006),(764,15052993570294320398402),(765,1035908187906162790),(768,132506184818784),(769,1080944184179867760),(771,702641815480746012),(773,702645114417979425),(776,3383639),(777,4280040989702083723286),(778,3449175),(779,3514711),(780,123709555286161),(781,1053922586415644778),(785,10671538321),(786,125355601141907),(790,8855274911783164182555),(792,3449191),(793,10671595662),(794,8412710705289659334804),(797,554643082094090383697098563606),(798,102816283967647),(799,837769598330011711),(800,1612347497450889254),(801,129207918346382),(802,94909310753744476157894682),(804,96217938993287),(805,3481969),(806,3481963),(807,138554908500148),(808,132503366434870),(809,1837515931799576582),(812,10671562899),(813,71939720181062679454105639),(818,127008023068814),(820,125356406628520),(822,6715331001493094449206),(823,76171182144862932320731270),(824,102266796621887),(826,1080990361923182691),(828,1008924524231794712),(830,111060204527687),(831,1053958323832209555),(832,609136322801345158555016355942),(833,1058470169729679498),(834,111063963394190),(835,139102315061402),(837,990907380299702411),(838,8486322008206566809616),(841,1098997065998999686),(843,132504708759694),(851,9298240006267967332527),(855,26297162157928485549760526),(864,8855473083357954695207),(865,123615100178952994481725446),(868,8486511167094544711713),(874,6862873374451365568541),(876,1058448728716075162),(882,98967322083358),(891,1058471271925760174),(893,6862904951883143659578),(896,87420973473838),(898,1076479072627376278),(899,10671538315),(900,123615100291544634567647238),(906,138550546071676),(908,563012079788113946),(910,12549873719),(911,102814941585438),(913,128654941421674),(914,102816485294234),(916,125356406562984),(917,6862904952982655254586),(920,11745353875),(945,16174424203),(946,10551803340134145040406),(947,108816532138535390812635174),(950,1013431426690506952),(969,125359158403281),(970,130855441342606),(971,1360112928807968785),(972,16510673071),(975,112713499271313),(981,8855148803293056737310),(982,3481959),(984,15772385490),(985,132505111412878),(987,8781677119112027357326),(989,125358554357905),(990,71939720181062681064751242),(991,3547423),(992,132505111412751),(993,10671538222),(996,130855843512391),(999,1026944424528732369),(1000,91819892392071),(1003,62871669594184056575180936),(1006,4612172460518826835997),(1008,118208171557017),(1009,118208171548814),(1010,118208171581587),(1011,11745353882),(1013,819742552952848430),(1015,13208332681418425950255),(1016,3514721),(1019,86322065752122),(1020,3416379),(1021,4612194984015730008106),(1023,837749804301860922),(1024,6862904954082770862138),(1026,15772303514),(1028,127008023118026),(1029,92919001432212),(1032,96217939026059),(1033,80274080784414),(1034,10671562887),(1035,125359426797777),(1038,231453774987314),(1041,16980418785),(1044,819735405792378934),(1045,1974497),(1047,132503232036894),(1048,139103523545288),(1049,120960373448861),(1050,3416445),(1051,3514655),(1053,1396148323769171990),(1054,96217939001494),(1055,7261726632733660179348830185906274),(1058,13355929156955920621615),(1060,14315123807345938333762),(1061,14765211787),(1065,15772287118),(1068,2015407),(1069,16510705839),(1070,117108525703318),(1073,117570471193471488694116358),(1074,14429708435),(1075,131953476305008),(1077,6862891410292029530143),(1080,716156463526002742),(1084,86440483710397902728904721),(1085,1053929181136314398),(1087,111230473275189904399794206),(1088,1711436585461702748),(1089,127008023118029),(1090,8486340030308973068315),(1091,2015461),(1092,138554573168849),(1095,1135039063265132748),(1096,96217938968723),(1099,3449203),(1100,1108009217821319318),(1104,129207717511373),(1108,13208350699117684908079),(1109,135255501242485),(1110,15101296855),(1112,2170465435547780508135207559380998),(1113,837748149664858128),(1115,3416435),(1116,86440483710397902728937489),(1117,111063963394207),(1119,1884387),(1120,16576725078),(1122,91277847263391892178780174),(1127,15503917225),(1129,120960373448863),(1130,126455918166118),(1131,130855642644622),(1132,132506453704913),(1135,74357350617011035043365014),(1138,10671538311),(1140,15101296785),(1149,135254426689641),(1150,1666385743700254775),(1152,1139536064144818376),(1153,13208976776431703703590),(1154,118211057508499),(1157,123315045737123898500644930),(1158,120960373448851),(1159,14094123147),(1162,16510550185),(1163,15772385427),(1166,8781438400290404548747),(1168,14094540954),(1169,3416427),(1170,1040456872678228115),(1174,125359426838732),(1176,1139536064144801946),(1179,1892535),(1184,98967321968656),(1185,15101264017),(1187,100066833702966),(1192,76171219038350535755956427),(1194,15772287174),(1195,6715398548333900587023),(1197,123709823754385),(1199,9076870067984033980582),(1201,916185040805901156987932467227),(1202,13356005721448725102666),(1203,16376463591),(1211,1139541563380875469),(1216,689133216293068935),(1222,1108004270019068039),(1223,130855844003975),(1227,8781686124661746254024),(1232,130307229155533),(1244,129207717503186),(1251,1925351),(1252,2015467),(1260,15571026037),(1262,15772205198),(1268,14765604891),(1270,1049457471775776918),(1279,842273197286178962),(1284,8634040113378721489070),(1286,1949927),(1288,125359158263965),(1289,76171182144862937690120394),(1291,1974503),(1292,10671595670),(1294,8117544791762399715482),(1298,125358889951436),(1301,125358889861273),(1302,16175128792),(1306,16510550121),(1315,1612416766616059942),(1316,108207937752590639482585126),(1319,15906521293),(1321,10671571089),(1322,1026931779137937562),(1333,16510550133),(1335,16443597013),(1336,14765703373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a42a6840103fd 0xf8401e850706ba 0x1c5c1b5809f0e66 0xa74338406980d2) (w 0x20a2034c20f00d2 0x1c220a2c145028e 0xf1c0b985f901d6 0xb4c037841f06ca)) (q (w 0xd4c1ab873f0d1e 0x13fc18980730f3e 0xc8c39786f50e6a 0xccc39686db00d2) (w 0x126c30a845503fe 0x141c1ae8223106e 0xf8419a803d0112 0x512039c09f0e66))) (q (q (w 0x1a40ff820f0126 0x28741a9409380e6 0xd7404984ff0626 0xf8403984390a0e) (w 0x27c399820f007a 0x1ce19a806903fe 0x158a047c069011e 0x83c04788110fca)) (q (w 0x60a047c06900e6 0x19243f588710cda 0x83c04784071022 0x7fc16582c5013e) (w 0x1a603480730432 0x482039c8970935 0xf2411140398072 0x402f8134811f)))) (q (q (q (w 0x3ae0a6872a8127 0x152a09ac5690aa1 0x18fa0a2c48108fa 0x56e0d981b509c6) (w 0xc3c208845f132d 0x1dfc267846b0976 0x4d444783850f06 0x12bc30a8923078a)) (q (w 0x38c41187150936 0x5141f084030d66 0x2354044873702b6 0x6d429985350a6e) (w 0xb340d982c908f6 0x1f9c00041358ad2 0x7cc262877f06a2 0x4b409982790dce))) (q (q (w 0x11ec22d85310b16 0x11fc15586cd0ad2 0x1d2402f8737048e 0x133c2b6415b853e) (w 0xb3423d888e8307 0xf840a241ff82b6 0x51609a87710a0e 0x11ac4b2830f132d)) (q (w 0xb243c181ff0efe 0x248c46a87150ad2 0x6cc0da815b095e 0xd7428b81ff86ba) (w 0x15a42998535028a 0x8ec0ff842a828b 0x1dc436683e9084e 0x14cc0a28715026a))))) (q (q (q (q (w 0x56c10b861d0a6a 0x152c1f081b3036a 0x1e0a09ac48108fa 0x41c28233043a) (w 0x1dfc23585ab0a42 0x9e409681f3098a 0xa743a482470a62 0x15a423f847b026a)) (q (w 0x1cdc29988d50e2a 0x116c2c585cb0a6e 0x20d4491849b112e 0x6cc0da815b095e) (w 0x144a09ac88700aa 0x4b4298414589fe 0x36c2f780f682b7 0x17c41440f780de))) (q (q (w 0x22c013806f06de 0xa0420541b38e02 0x186c0fe81b311aa 0x6a414c858f0dee) (w 0x26c0d281af035a 0x254045870109ca 0x4d420480c1004e 0x5960b283c48117)) (q (w 0x1fe03f87bb06a9 0x11820d9c07508a1 0x4d403f41b585fa 0x1544f4850280ff) (w 0x1a64454869a83ff 0x84095420f8d1e 0xe4c1d381131456 0x464017802711ae)))) (q (q (q (w 0x4ae09a805f0182 0x1a6a10ec21313fd 0x151a115c6eb10f2 0xf840b24267874a) (w 0x7bc01d416583ee 0x1b416880d30016 0x1eec1aa80a50626 0xbc00383a7023e)) (q (w 0x59409a80270042 0x2241c280db00aa 0x17c06081190226 0xf8448a823c8077) (w 0xe141118617078a 0x13fc27885690112 0x36c095803b00aa 0x127c31d403b80be))) (q (q (w 0x29617885f680db 0x44e36e818d0d55 0x1efc32581750b05 0x30c20c86270c42) (w 0x6e4444843b0aa6 0x131c4af841d099a 0xeac45f8001082e 0x2a4185805700b2)) (q (w 0x1bc18d84f700aa 0x4d44aa835d13ba 0x6940d484ca8187 0x9c08387bb0186) (w 0xe344ee831b12aa 0xf5406080db09ee 0x30e09a803b07a6 0x11ac29089ff043d)))))) (q (q (q (q (q (w 0x186c0d288290bf6 0x3041c2802701ee 0x17ec091801281ef 0x143208cc5f71052) (w 0x403681ff083a 0x28d4122406d80aa 0xd2403686ed023f 0x1eec000811901fa)) (q (w 0x3dc1aa868506ba 0x88c24d8837112e 0x36c02a84e50502 0xf541e6805f0182) (w 0xe3408380c308da 0x1b609a803b07a6 0x1b8c37687ab023d 0x128c455850a823f))) (q (q (w 0x48c34d820f08d6 0x6ca095c49b0c62 0x59634c8773031e 0xf40bac95708a1) (w 0x12c08f81650256 0x1c03f81e90002 0x36c02a810700da 0xf541e6805f070a)) (q (w 0xec236838d07a6 0x5d2036c1350186 0x59407e812b0692 0xe1406d80010232) (w 0x41e1ea83cd0182 0x11c13080ad0499 0x140c285852112c6 0x1cec2b5801508a2)))) (q (q (q (w 0x1bd43978829007a 0x12bc491849b112e 0x1540a28106802b 0x1b418e84e50502) (w 0xec02f80c308da 0x11ac4b18556820f 0x46630d85fb0ffe 0x16441238a6b0a3d)) (q (w 0x464010830d0946 0xd6427f821d0002 0x18c444b892301ee 0x126c2578015106e) (w 0x15408387bb0446 0xf34060838501b6 0x103c18783d307aa 0xa041c6831305a2))) (q (q (w 0x11b4036831d09ca 0x4d401d805f0186 0x7cc4ff86dc802b 0x248c29084c1048e) (w 0x126c257887b112e 0x5436d86eb0dd2 0x103c18e84e50502 0x154236806d061e)) (q (w 0xec02f80c1070a 0x257c19340158186 0x120c1ea84e50056 0x13ec1e983cd0162) (w 0x126c123881c8057 0x186c2fd87ff08d6 0x1a442ad869a80db 0x61c02986068163))))) (q (q (q (q (w 0x21c06b801308a2 0x36c02a806f004e 0x4d400a803b0182 0x14c3e7835880a7) (w 0x5401d83d309fe 0x205c0da4053826a 0x25a061c135071a 0x14c06180271286)) (q (w 0x5401d83d3079a 0x119c1d1881680a7 0x1c087813501de 0x54060805f00a6) (w 0x190a00ac03b079a 0x99c1c9403b826a 0x244207817e80a7 0x5402f80c1022a))) (q (q (w 0x20a42ea806c8187 0x103c015837101ba 0xe1402a838d063a 0x54084805f0182) (w 0x1ffa015c31b0186 0x5fc31e806f0516 0x69402a80dd0002 0x186c22d85cb081e)) (q (w 0x3d418e831b0136 0x15400a802b0182 0x1dcc2d587448057 0x172c399806d8eea) (w 0x52061c45b0a1a 0x5420b808b02fe 0x155c30d408b8056 0x4b4060882901d6)))) (q (q (q (w 0x54445d80550002 0x5e401589dd02a6 0x35e02f80150116 0x185c1e283e100a5) (w 0x35c08480890446 0x36c02a835b0ad2 0xac02f80c1070a 0x56045801502f2)) (q (w 0xb4c1e9808f0111 0xe1406d8055002a 0x70c284401580be 0xae41485fb0c36) (w 0x5418e81470835 0x18e108806280a7 0xa32045c13507d9 0x4d416840d78966))) (q (q (w 0x41e09a883081ef 0x1eda087c135102d 0x4d44964115826a 0x4609a80108233) (w 0x2a007c135001d 0x4d4512400b826a 0x4ae09a8792823f 0x28aa0b2c1351421)) (q (w 0x4d40bd4175826a 0x5ee09a85cc82f3 0x2ca04ec1350139 0x4d433440b3826a) (w 0x10609a80408367 0x24c20dac1351201 0x4d41a141f7826a 0x83e09a83bc83ff))))))) (q (q (q (q (q (q (w 0x852108c13511b1 0x4d446f4215826a 0x87e09a8728843b 0x1102122c13514a9) (w 0x4d42c3424d826a 0x99e09a863484c3 0x2a2140c1350f75 0x4d41a640a9826a)) (q (w 0xa9609a83168517 0xbea162c13505ed 0x4d411342c9826a 0xb3609a8624844f) (w 0x1bda077c13501dd 0x4d418042d1826a 0xba609a859e85ab 0x2492132c13504c9))) (q (q (w 0x4d405142f1826a 0xfc11287448147 0x152c0308180826b 0x25413584e112ce) (w 0xefc2f2835d0946 0x85c323822f09de 0x8cc3bb80f1026a 0x17c3ba837b0ef2)) (q (w 0x3c6117856480c3 0x1b2c2f2829b01f5 0x17c39980f1045e 0xce2030c0610dc6) (w 0xa4c36e40f1854e 0x45627d811481f7 0x14f209ac3cb0b65 0xc1a0c0c75301da)))) (q (q (q (w 0x47c08bc117002a 0xafc16088fc844b 0xbd601f829380e6 0x1d0217bc9c70eb5) (w 0x1eb425b42fb8526 0x8cc38d81c3091a 0x285c3ac82c10576 0xad4119871a85fb)) (q (w 0xaec3f742fd85fa 0xbdc3ac43018582 0x18c4326830112ca 0xb0415e849b096e) (w 0x1d7c17e875d056a 0xa4a17bc71b053e 0xbdc3a0871b056a 0x81c10181608527))) (q (q (w 0x14f429a89c90eb6 0x1484253824104de 0x225c3268487091a 0x126c25b86150c62) (w 0xb0415e82bb050e 0x86415f80030eae 0x15417e875d0526 0xe3ac805505f6)) (q (w 0x1d02101c2f50e81 0x88c01fc03f0e3a 0x74c0ab85ea840f 0x3a104c2090db2) (w 0x17ac3af85790546 0x7cc32681d312ca 0x8243ad8161096e 0xbf43ae82c1057a))))) (q (q (q (q (w 0x74e1498003007e 0x8fc039c0730a41 0xfc15f82c103a6 0x36c448403f8406) (w 0xa4c0c0853d0dbe 0x1b7a0c0c2070c2e 0x1ab4340806f0a52 0xfdc1f588d70eaa)) (q (w 0x45c17182f107de 0x120c01f81810a72 0x20dc149800309fa 0x17c3974003840e) (w 0x4ac40440038006 0x17cc2ce403f822e 0xca4027813b0622 0x562095c56d02c2))) (q (q (w 0x1f5a09dc417018a 0x47c2a441598612 0x74e29a821c8303 0xb4c17184590111) (w 0x81e0e389028407 0x88a104c42f1159 0xa4e41b821d80aa 0x85a151c05508b5)) (q (w 0xf9c16742b580aa 0xaf602a85068577 0x1d3a15fc05f0e79 0x17c39e815502b6) (w 0x1ddc174869c8583 0x1bb42a08189030e 0x68c2ea42f18da6 0x63421887768347)))) (q (q (q (w 0x115a17ac6ed05e2 0x1542d642f780aa 0x7340e3857c85f7 0xc076827304ee) (w 0x99c35c42fd80aa 0x1b0431b876684cf 0x149c1a785950f12 0x77c1da843f09ae)) (q (w 0x19ac3c0870f10ce 0x1e343c88001042e 0x201402a84b70f5a 0x8bc43342178582) (w 0x243420e829f042e 0x31c12b825304aa 0x94e14e82f0842f 0x1cf41b7806f0075))) (q (q (w 0x43c489c90a6e 0xa640f986d9138e 0x95602a82c1042e 0x2cc03782530899) (w 0x30441e84ff0dda 0xc3c482841b0ed6 0x11ac1118161106e 0x175439e81cf0f12)) (q (w 0x3412a878d0346 0xb0410b829903e6 0xf0c07b41a380aa 0x25a10bc313071e) (w 0xb7c4aa837302fa 0x956160800d0012 0x1974263858b0751 0x11a407b852104fe)))))) (q (q (q (q (q (w 0x1d3c006868304aa 0x2cc1c780c1070a 0x95616084fb0812 0x1d3c12383510f19) (w 0x95212bc0550002 0x245c18d8805007e 0x1d3c12382c104ae 0xbd421c826684ab)) (q (w 0x1bb40bb84510c5a 0x12743c4425780aa 0x63c077877684cf 0xf84113824e85eb) (w 0x1dac35c818b07f6 0x1024059422780aa 0x6e41818266849f 0x148413b835908d6))) (q (q (w 0x23c45b85d305a6 0xe1407684af0936 0x1bb427f83910ed6 0x11b43c680c1107a) (w 0x99e02a82c10076 0x24dc3c4846b00e5 0x1e341c282670e7a 0xc4c07b82c10076)) (q (w 0x1e22039c055071e 0xa640f9837f0786 0x17c39e82470e9e 0xc3c18980f700e6) (w 0x11b43c680c7071e 0x154160806f0076 0x13fc037824f082e 0x1cc20b40f78582)))) (q (q (q (w 0x1ce16084ff049e 0x7cc1bf82170f11 0x1d3c20b8299061e 0x13fc12780c7048e) (w 0xb0401d846d0f1a 0x1ce15f805500e6 0x11440bb81870255 0xa643c681f308d6)) (q (w 0xb0405382870db2 0x89a053c0550f12 0xe1412b845105ea 0x1a7407b80bb071e) (w 0x1cf40768073010e 0xb0441e86ed00be 0x1541c8876b0182 0xb4c29984a08177))) (q (q (w 0x11b411482530d5e 0x2ec36c80a70532 0x1a7402f873d01da 0x1bb407b8073010e) (w 0xe1416084ff107a 0xe443b580c70182 0x25c01d867e80e7 0x1cc160800d0012)) (q (w 0x29e06082c102fa 0xec4aa84bf0dd9 0x1cf4504862305e2 0x1dac1c2805f053a) (w 0xe3c06082c10502 0x29e05380730722 0x343418255117d 0x148205dc0a700e6))))) (q (q (q (q (w 0x1cf412382550cea 0x1e3425788b700be 0x29c3a78073070a 0x2ec15f407380aa) (w 0xd443a7407380e6 0x402f873d048e 0xb0403988050f1a 0x1572000c0550e9e)) (q (w 0x25406d87bd0372 0x1cc402800d107a 0x91c00084ff0582 0x12ba039c0550e9e) (w 0x8bc16640a780aa 0x10c407740bb8002 0x7cc0eb827c8183 0x1541118405106e))) (q (q (w 0x1d3c123826d039e 0x2ec178862d0da6 0x400480730dda 0x1152000c1a3057e) (w 0x1540b9407380aa 0x31e02a82748177 0x1142077c05504ed 0xc45840f780aa)) (q (w 0x5ce02a849a8257 0x120d1c055096d 0xc2be40058006 0x85e001857e83af) (w 0x2122111c0030585 0xc27442278006 0x93e00185768453 0x1c22129c0550a05)))) (q (q (q (w 0x15428442558006 0x99e02a850a84af 0x1b0a136c0550a19 0xc48542758006) (w 0xafe02a84ee84ef 0x218a110c0030441 0x1541bf42c18006 0xbd602a82f88587)) (q (w 0x13d217cc0030849 0x15415843018006 0x12600180488563 0x58212dc00304b5) (w 0x154088416180aa 0xc0e02a853e8223 0xe5203dc00300f5 0x1542aa430780aa))) (q (q (w 0xc2e02a88b88613 0xec20b8c00302e1 0x154028430d80aa 0xae02a802a80a3) (w 0x16da0c1c0550305 0x154047431380aa 0x30e02a80c2811f 0x231218bc0550ad9)) (q (w 0x1542b8432380aa 0xcce02a855c864f 0x5a2115c0550455 0x352001c00300aa) (w 0x17c4a3405580aa 0x5a602f865081ab 0x40e08181670775 0xafa19ac5690689)))))))) (q (q (q (q (q (q (q (w 0x226413042bf86ba 0x17c02e81dc8673 0x234003831d0cca 0x23418e84ff0166) (w 0x125c48e80b2867f 0x23419f857303d2 0x216427f831d000e 0x1ccc13d868e811b)) (q (w 0x9342c941e98e7a 0xd741aa82dd026a 0x23404980070186 0x3420583a30ad2) (w 0x107420d84fb0076 0xc7405984f1082e 0xf2c1aa40c380be 0x15a419a84b9013a))) (q (q (w 0x5420b83a309e2 0x2cc27d800d0816 0x30c14f831d0836 0x1bac3d5887e8187) (w 0x1dca126c18f0dda 0x191c12686e30246 0x10ec14e82b50162 0x24c061803d0aa6)) (q (w 0x13c420b803b011a 0x1c1c02f80b309f6 0x2c618e841b002a 0x5405883390815) (w 0x2cc20d84170ad2 0x18a058c31d001a 0x59408381eb0682 0xec046831d1096)))) (q (q (q (w 0xc74130841680c7 0xd5409a85928187 0x2743328569020e 0x18c22380b3082e) (w 0xc74003890f0186 0x102a031c0b10ec6 0x18c163807f05ba 0x18e058831d001a)) (q (w 0x27fc15185cb08b9 0x105c01f88bf0152 0x234049805f001a 0xc74031805900de) (w 0x3618e800d0816 0x1bba01fc8bf0151 0x16637186bd05f6 0x1a6c34682570d31))) (q (q (w 0x87441b80590616 0xd74108838d036a 0x1e541ab857305a6 0x13c434b856f0aa6) (w 0x17c18e80070ec6 0x54402b8147025a 0x234049803f001a 0x1a6c2ab8690800f)) (q (w 0x20dc05d830b12ae 0xc42031c093043a 0x21140b0860909a2 0x1cf4175872d042e) (w 0x39c37a856b0e76 0x1fe053892301da 0xa8c2c5812d0c89 0xfc02f800d02ae))))) (q (q (q (q (w 0x95a04ec08d0126 0x70c10b84a50ca6 0x1d3c3a586f90b22 0x14c43a640b18aae) (w 0x1fc04e80e50162 0x20dc31880bb002e 0x10c10e817304a6 0x1c0468093025a)) (q (w 0x17c0068157007e 0x2762ab86dc80ff 0x1d12061c6db0dd6 0x62434886ab05d2) (w 0x5dc3638075030a 0xf404480ed067a 0x24c09680c300fe 0x51c0a8805f011a))) (q (q (w 0x48e0068157007e 0x70c058824901dd 0x5dc3a5874d00f2 0x18c415185d7067a) (w 0x5ac22e40b182e6 0x172c09183b30162 0x30c03f803d0546 0x17c021803f000e)) (q (w 0x55c096808d0126 0x1d12003c00d02a2 0x1b1c348818906ee 0xfe0bb81cb00ea) (w 0xc743b1856f0aa5 0x340a88057028e 0x55c096803e80ff 0x24c0a384fb06ae)))) (q (q (q (w 0x22401e80ed011a 0x15c18e80070cca 0x6d201fc05f001a 0x2a437784690196) (w 0x5cc3758719112e 0xfc36e8557048e 0x24c01e807f05e2 0x55c0a3812d011a)) (q (w 0x1c27d879502a2 0x17c0068057063a 0x1fe45b80a6807f 0x26e437787dd0dc5) (w 0x1fc2908385036a 0x131c23484cd0516 0x155c12386eb0152 0x174096808d0126))) (q (q (w 0x13ec1ab835d0f2a 0x1c02f86db007e 0x51c35e8057063a 0x340ab81510dba) (w 0xbac248872c80ff 0x3b412940b18126 0x55c096808d0162 0x1994044807f007e)) (q (w 0x3402b831d000e 0x29bc2a1403f80be 0x1254247828b05aa 0xfc05484c70676) (w 0x1c27d835b06ae 0xc74006805d00ae 0x1c48b80fe800f 0x3606280070352)))))) (q (q (q (q (q (w 0xfe32087ad0345 0x176231820f08cd 0x6c177832b015d 0x11cc15d8073008e) (w 0xad430e818d0a52 0x185c07183c5106e 0x134125407f843a 0x65c35a408d84f2)) (q (w 0xc6c00640a98d32 0x1f4406e400d85c2 0x32e2eb82a28187 0x239207fc86b0db9) (w 0xc52009c013034e 0x1284112846d06da 0x6e40e186c905c6 0x3ba091c3490a6a))) (q (q (w 0x476123816f023a 0x48c0e184fb0d91 0x4d611880928247 0x47615185d70239) (w 0x1c7c08981350246 0x113c02f803d0692 0x56c0bf4123831a 0xacc0094147810a)) (q (w 0x1b1a009c60b0fca 0x51c0bf814b1002 0x48c00980850102 0x64c0cb805f007a) (w 0x17c001803c8027 0x113c00986788007 0x48e1d786b08027 0x4720a3c7e503a9)))) (q (q (q (w 0x24c02f803d093e 0x18041a7823c823b 0x51c0918745023a 0x5f402288110556) (w 0x11614e80130286 0x1b2c0c8807d0d29 0x1160098123008a 0x147411484790af5)) (q (w 0x67412381f503f6 0x14d448a82a080fb 0x14ec3b6411d87de 0x51e23184670a6a) (w 0x11602283ef008a 0x4720a5c3ef1285 0x94400981230316 0x94407880450296))) (q (q (w 0xd22078c0450296 0x3c602280f10462 0x8d4045829b0bc9 0x1b8c3818002823b) (w 0x1d140788093008a 0x4c045811d0026 0x4c0a581028027 0x10c41284013808a)) (q (w 0x22e02280130692 0x22b2078c24f0bf9 0x11400983490116 0x1161f881468027) (w 0x14c0d6408b8026 0x3f44c0410381fa 0x51e1fb8124823b 0x51a0a5c0d301e6))))) (q (q (q (q (w 0x4740a581af00a6 0xc2c740d381a6 0x2c008800f0332 0x4c14e80d30dca) (w 0xe1188093046a 0x43437281890bc9 0x22c001823501a7 0xc13581008007)) (q (w 0x22c1e780038026 0x3f401c800a821b 0x3cc02980a48073 0x22c00185530026) (w 0x3f440583c081fb 0x43400180130072 0x2c00780a48073 0x152408189ec8017))) (q (q (w 0x7c2007c3f70a6a 0x9609483dd004a 0x344086800f0015 0xc2a980130072) (w 0xff42fd40038116 0x24c02f81a90096 0x2dc4058010801f 0x1bc40a800e8073)) (q (w 0xe43f087e300ae 0x17c01e87e101f2 0x3e00980030552 0x28642f6820903cd) (w 0x3e400786490072 0xaa43f087e300ae 0x1ffa007c0130006 0x20414f80390a62)))) (q (q (q (w 0x17c01e82a9001e 0x4b43f1805701f2 0x3e00980030fc2 0x4841fa801f0141) (w 0x3e43f18269024a 0x7e00981b10006 0x1f840a981430559 0x4c001800f003e)) (q (w 0x3e41a80a68007 0x4e1ee81ff07bd 0xa9c00fc2350e45 0x16c249868a8073) (w 0xc7c50c861b01b6 0xd9c215841d0c66 0xa9c39182370f1a 0x8743f88617016a))) (q (q (w 0x65c35b813d0006 0xe434d818f0dd6 0x7bc4ec843e8097 0x12c1f0845301c2) (w 0x29c41a82ab0f1e 0x64c09f86b68097 0x1b442cd81950d36 0x1c30d404b8096)) (q (w 0x1c8a02bc8150cb2 0x16e2a3891504d6 0x148c3c78427087d 0x1b4414f82b50cd6) (w 0x1b42045c101053a 0x3cc3b2861b00a6 0xe141ed898d01b6 0x22c3a682470612))))))) (q (q (q (q (q (q (w 0x404291821d106e 0x1cec025853507ee 0x14e02b86eb00be 0x1da4076804b04a5) (w 0x1cec02b86eb00a6 0xaac368408b80be 0x15c375808b0266 0x7b411140a18e9a)) (q (w 0x29614285db0bba 0x29405bc263087d 0x14941f18612814b 0xf9403940d1870e) (w 0x38602987690096 0x38405281e10665 0x1e3c068811b001e 0x3b43a682470142))) (q (q (w 0x15c37580530ed2 0x1c2c3be805f0e76 0x3b43a6824705ee 0x15c375805f0e76) (w 0x1a6a007c0530ed2 0x5c403c80a5826a 0xf9412d822704aa 0x3b4025877d0e16)) (q (w 0x17c39d80530ed2 0x2ba070c0570dd6 0x2be16782ef0036 0x1cec02580e108e5) (w 0x1da402b86eb00be 0x91c068829300a6 0x17c39d80ed0e9a 0x14c3b480570dd6)))) (q (q (q (w 0x2843c7800f0846 0x17c405783c681a3 0x4e410e86170fe2 0x12c068829308e6) (w 0x1bac029876901da 0x1d343be870b00ae 0x3c211805f0e76 0xb3a057c0a10f1e)) (q (w 0x9dc12d83c705de 0x14cc02d40d18846 0x71c1e3878707c2 0x14c3b480ed003a) (w 0x15c375805f0e76 0x7412a8476803b 0x185430e80ef01a2 0x16a42d287f90ba6))) (q (q (w 0x3c057844d0b4e 0x1d3412380a10f1e 0x3b4025877d0e16 0x17c39d80530ed2) (w 0x1a6a007c0570dd6 0xd7c1b0878d0476 0x143c2e985a0803b 0x1a6c03381c702be)) (q (w 0x8d414285810f0e 0xa6c39181df119e 0x1df43858241019e 0x166408d805f0e76) (w 0x16e14e86d10bbe 0x173c226801901dd 0xa12033c0ed0b4a 0x9cc07781e1016e))))) (q (q (q (q (w 0x1c405240a181da 0x174c05040a580f2 0x19ac052844d0b52 0x4bc13a805b00ce) (w 0xf841f1829d0da2 0x17c39d804b0e16 0x1da402b86eb0236 0x14c007829f0f1e)) (q (w 0x85a02dc5df0116 0xf1c02383890036 0x1efc308844d0be2 0x3b418c86270c3a) (w 0x1cec025870b00b6 0x1da402b86eb00be 0x1ca023c08b00a6 0xcc41da405b8096))) (q (q (w 0x28412080cf02be 0x29411485970bb2 0x168c2eb8835089a 0x1064313861f0f7e) (w 0x16c1f1825b003a 0xa743688131025e 0x12c3be870b008e 0x1bac08d805f0e76)) (q (w 0xa7c3c7876900ae 0x760458053001e 0x74213829d0da1 0x3e007829f0f1e) (w 0x3c22781450521 0x1bc32d80ee803b 0x11e15180f70bae 0xb4c1ae84e10dd5)))) (q (q (q (w 0x12c18182bd008e 0x14e3a6824709fe 0x14c03f81530dd5 0x1df438583030222) (w 0x38c003801d0096 0x17c39d800f0d6e 0x116200ec1450ed2 0xb4c14a405380fe)) (q (w 0x15e29a801507b2 0xf741c882e50c35 0x117202dc00707b6 0x3644a884ab11a6) (w 0x1bc34d83670f1a 0xe141a983590282 0x1bac1dc844905a6 0x185c2e5835d083a))) (q (q (w 0xa8c15e807300a6 0x12c3be870b043a 0x7404986b70e76 0x144c148805f0ed2) (w 0x16a029c44f001e 0x15e1f0829100ae 0x121434d82a9003d 0x70c0b9863100ae)) (q (w 0x15a43c3801d0126 0x12c227873b001e 0xad430e84f10f1a 0x7e02f805309f6) (w 0x1e3c18980390da1 0x15c242869b003e 0xad40b9861d0c62 0x3c35b804b089e)))))) (q (q (q (q (q (w 0x70c278878d0ad2 0x24c02984fb0f0e 0x3e02f873b003a 0x6e00c801b04ad) (w 0x76026804f02c1 0xaf2007c00f0ee9 0x75c2dd401f86ba 0x3b441d40398392)) (q (w 0x2e008800a8097 0x4616f837306a5 0x136129812d0221 0x14e0fc84d70979) (w 0x15e19284d10735 0x105a02dc21106b1 0x73c04940679426 0x1c2c3fd871280ff))) (q (q (w 0xe2045c19d0342 0x24a01cc1e10336 0xa0c1ed40a180c2 0x1ac412383f70202) (w 0xe407740a58e8a 0xe6123852d026e 0x80c07b858d0579 0x29400f8882815f)) (q (w 0x45c1f083ef023e 0x36c07680df0642 0x7e0b988970a66 0x1d14052c55b0125) (w 0x1fa05bc00f00c2 0x28c13088e900a2 0x4b401d846d0786 0x7c07b806f04a6)))) (q (q (q (w 0x2be27d80ae819f 0x1a44162852f0b1d 0x73c04980750ab6 0x2dc05783e1119e) (w 0x4b401d80cf001e 0x7c07b825300de 0x7e27d805f0a66 0x1a3c39f852b0589)) (q (w 0xde27d80370562 0x2be36281330161 0x2c602f81cf0e5a 0x11a4058885b05a1) (w 0x1bc01b83b704ce 0x148c06a86c504fa 0x1742a385d10e66 0x82c30e84830a92))) (q (q (w 0xc8410e88370e5a 0x1a44678533022e 0x1b1201bc05f003e 0x233c01b876501aa) (w 0x1cb4034821d106e 0xcda00fc05f003e 0x14cc02f846d019a 0x201403e8566806f)) (q (w 0x6ec1c2838904c6 0x12c290851d0382 0x5cc17b85d3112e 0x17203ec0ed048e) (w 0x2c600188a105aa 0x3a041c08305b5 0x2de02f803d0ab6 0x2dc168846900f9))))) (q (q (q (q (w 0x7c01e8003016a 0xb3203ec09300be 0x80c3ff83e1119e 0x17c00f803d05ce) (w 0x217408a8128816f 0x57401680230052 0x2dc29984fb0942 0x1fda011c00700be)) (q (w 0xc6c00882450106 0x63c348802308da 0x1f43a2811301fe 0x4627d801f02ce) (w 0x174130817b08c9 0x44014c14f0047 0x8c41e7800a8023 0xb60b3800b845e))) (q (q (w 0x11b2008c011003e 0xf0c011407d8162 0x4600f801100fa 0x7e47483770591) (w 0x3043634023810e 0x1a440c581870d56 0x75c31581b680fb 0x9e409b825503ea)) (q (w 0x91c2988347011a 0xa8c2c58173112e 0x1a42041c1c10336 0x2c60c7808d8476) (w 0x91c076808305ed 0x2d40b985d30096 0x20e02f803d0006 0x163a05bc2330125)))) (q (q (q (w 0x1cfa060c2a7046a 0x1cec39e82eb0ff6 0xd52066c55b0ad6 0x1bc14087d705fe) (w 0x9f42198107086e 0x1a3c15586c50276 0x15ac2608797061e 0x172c10e883703fa)) (q (w 0x33405389230546 0x1c0b3805f0022 0x70c15586ce819f 0x91c2ab82b90266) (w 0x5cc2e981fd019e 0x4406682a30b96 0x12a066c00f00be 0x2d401e80830386))) (q (q (w 0x334041c05f0006 0x33604981730ba6 0xc3c290828f1101 0x15ac0c189650512) (w 0x1cf4007812d0e72 0x5cc44b82b50cd6 0x1cfc00880a71246 0xc40ee40cf80be)) (q (w 0x7cc18784ff0d0a 0x3c2b5818312ca 0x17c39e8739019a 0x1bc00880a71246) (w 0x20dc39f80cf0176 0xe72018c05f043a 0x1ea067c05f0266 0x129c02b825b03c6))))))))) (q (q (q (q (q (q (q (q (w 0x85c12582430af6 0x124410081f90452 0x162c15a864701ce 0x5c05389230546) (w 0x94c10e88370176 0xb4c382822c802f 0x129c01f84870372 0x144405582430092)) (q (w 0x5c190849103e6 0x1ce410c856b00d2 0x17c37a87350022 0x1bc06d81730c62) (w 0x94c10e88370176 0x1840078031019e 0x5e02f873d019a 0x8c41fb80250519))) (q (q (w 0xc8400886b51182 0x14741cc838a804b 0x9423580318a42 0x3a406f82550c1e) (w 0x5cc44b80db01da 0x960458247026e 0x73426981f9062d 0x75c01c846b0a3a)) (q (w 0x3dc29680ef0032 0x174c10c808b004a 0x4dc09c8173112e 0x81c0024025848e) (w 0xc841c585350c1a 0x147417e85230732 0x1e4423580530a42 0x91c01287890e1e)))) (q (q (q (w 0x5cc44b86310ba6 0x4e400880a71246 0x5c066800f026e 0x2212012c0170a62) (w 0xe600881670556 0xcb428282fd04e1 0x130425d826d03f2 0x1afc176830f083a)) (q (w 0x1a1c0fb841b082a 0x14741c284790732 0x174c123846b0a42 0x248c0b988970c62) (w 0x4cc09b8139014e 0xaac316403f825a 0x14c40b38039007e 0x1840078017004a))) (q (q (w 0xc3c1614017819a 0x5c01680cc804b 0xe62898320802f 0x5c27c831b00cd) (w 0xfe00888bf025a 0x12600b84f90071 0x8542ec825d0509 0x640f083e70582)) (q (w 0x9cc026806f0336 0x124076844d0096 0x87441b84f9048e 0xe7400b81730ba6) (w 0x6601f813300be 0x91c27c83a909d5 0x22fc155805f0e66 0xa8c2c581330d96))))) (q (q (q (q (w 0x6600b80110032 0xfe01c83b309b1 0x5c00888bf09f2 0xadc1c188528093) (w 0x1bc02489770462 0x22fc10e88370176 0x6400b84f90022 0x12645f82d08033)) (q (w 0x660088019002e 0x7a2025c16d07f9 0xa842a9404d883a 0x63c0b3822f0462) (w 0x24c065808280af 0x15e00c805700c3 0x20c049837b09b1 0xc0b985d3117e))) (q (q (w 0x64008801700ae 0xd4200cc233002f 0x8ec4ab40578486 0x19e049805f0646) (w 0x4e412a86090621 0x1ce418b83290dea 0x1a6008805f03fa 0x714034823b00c5)) (q (w 0xa8c0b085cb00ce 0x1ce404981fd0ad6 0x6402f8011014a 0x640248017001e) (w 0x8cc03040198022 0xb6200bc0170032 0x1d2c193864105e6 0x9bc01840198e9a)))) (q (q (q (w 0x93c30685fd0032 0x3b407480e5000a 0x225c318872d0df2 0x1d342ac801d02e6) (w 0x9ec17982f8800b 0x85c18083270c82 0x1ef412481b900f6 0x1be43a38007008e)) (q (w 0x5cc31882b50c3a 0x1bc2ac801d0432 0x1d2c3a680f70036 0x1d14396800509fe) (w 0x5c3a7801100be 0xb4c29a8012800b 0x75c0854013864e 0x7cc021825d062e))) (q (q (w 0x6fc11687bd042a 0x1d1c27f80130372 0x1d3c3a6874b0df2 0x94c07280e901b6) (w 0x1bc39684730642 0x87441b80050176 0x16008805f002e 0x3a407280f105b1)) (q (w 0x904095401381da 0x3dc07780790492 0x1aaa00cc1730ba6 0x3b406f8321051a) (w 0x128c25382f50032 0x18c43a687470b22 0x17c39681c302e6 0x1404980110e96)))))) (q (q (q (q (q (w 0x4aa002c0170e9e 0x92412082f505ae 0x16440778327094e 0x1cb43a587470386) (w 0x5cc31885d30e9a 0x63c0768691026a 0x1d3c0028003016a 0x5c3a2805f0e5a)) (q (w 0x7403140058022 0x1d3437c823b0026 0xc9c17982190ab2 0x16443a5872d0386) (w 0x4402f81730c62 0x1405b8017000a 0x2dc03a808c8033 0x1400b801901ee))) (q (q (w 0x5c3a280050162 0x6610c82d0800b 0x6e00888bf000a 0x17c39680ed0071) (w 0x6c04984f9002e 0xec002401b800a 0x94c07b806f025a 0x30434840058036)) (q (w 0x1d1400280ff031e 0xc82002c01702ce 0x140768105008a 0x6e02f872d002f) (w 0x130c2de89a1111d 0xc6c0bc84f70636 0x7600888bf000a 0x1864018c233012d)))) (q (q (q (w 0x34216826105aa 0xdd4003847110a6 0x59c002801d09da 0x760b18250801b) (w 0xeb4129812d00d5 0x1c011801706d2 0x10c42328463021e 0x8e02f872d000a)) (q (w 0x6ac1ad84d30b81 0x1564193851505a6 0x8c4348807103ae 0x1ef40dc80c704be) (w 0x3dc056813100de 0x1c00b804704a6 0x5cc31882a30bae 0x1be43a380a71246))) (q (q (w 0x17c39680110e96 0x8c363800d0e9a 0x91c02340238e9e 0x27c003800d002e) (w 0x8c002805f00ba 0x1742f181188047 0x1401180038006 0x28c00240238022)) (q (w 0x144037801e8073 0x27a00fc00501ee 0x1402e801f002e 0x8c049803900be) (w 0x175c041807c803f 0x7a011c0050546 0xe00880050006 0x23a4216815904c1))))) (q (q (q (q (w 0x14403783771286 0xe4003800501ee 0x6c00b80ae8023 0x17c00680390022) (w 0x3600184ff0126 0x1421888e90045 0x3400184ff0126 0x1b1c17486d48023)) (q (w 0x34008808300fa 0xa8c2eb84ff0126 0x144158003000a 0x1b74459817e8007) (w 0x11a416840058006 0xec1c280870a42 0x5cc44b8247100a 0x360968099000a))) (q (q (w 0x26400282310149 0x4b452980030dd6 0x10741364005801a 0x2554409835d122e) (w 0x9fc152400d93ba 0x7cc1dc84c70d46 0x123c24a81d10642 0x11a43f786e905c6)) (q (w 0x87430b809305a2 0xc6c27b81730c62 0x8c416980030dba 0x1400186e3001a) (w 0xde4017866e801b 0x214c15b89dd036a 0x188c0428015017a 0x13dc003831b001a)))) (q (q (q (w 0x14001809c801b 0x341188093001e 0x107453887d68023 0xabc183807306ba) (w 0x3ac07a80810042 0x155c04280070e8a 0x188c1188093001e 0x4452980850c66)) (q (w 0xc2002c00d000a 0x9b41ae87ab05c2 0x1c01d8417083a 0x1eaa006c31b0006) (w 0x107416a826d145a 0x14841c287b1149e 0x132c2638469117e 0x225c12381d103e6))) (q (q (w 0xc6c27b86dd02e6 0x36001800d025a 0x107413682330f55 0x225c2908385082a) (w 0x2834374401182e6 0x24c27f801110f6 0xd1c00186dd048e 0x91c09682a30b16)) (q (w 0xc37180030dba 0xc371800d001e 0xc36e8531000a 0xf5c07a80dc801b) (w 0x24c3e187311176 0x53405e817c8023 0x2441eb89dc802b 0x540d4881511ca))))))) (q (q (q (q (q (q (w 0x2724008821905a2 0x46003805f0636 0x25439880c30191 0x1d3a00bc4ff0fce) (w 0xaec242835d0f66 0x4243558321055e 0x20544728091005e 0xc8200dc69101d6)) (q (w 0x196443282af0222 0x5fc06d80910ffe 0x8743f8801b02fa 0x91c1a3401b800e) (w 0x7c00d8744803f 0x24c00782a30b16 0x340038011002e 0x7f417a4005800a))) (q (q (w 0x314529804c801b 0xaea00dc05f029a 0x1aa41aa832106ba 0x2394048802f0212) (w 0x1ccc00d8829102a 0x1c02f80030db6 0xc3c2b581608037 0x3c10e87f10036)) (q (w 0x1c00b809305d6 0x17c00186db0022 0x13c264401b895a 0x16c426a86050622) (w 0x15c18b80530982 0x248c37a87350ad6 0x1cfc02f8739014e 0xbac39c81bd01b2)))) (q (q (q (w 0x1c00b8093001a 0xc36d80110e5a 0x3c00d803700be 0x1400186db0022) (w 0x70c006400580be 0x1e641a880928037 0x76a010c2470a66 0x8640ec402387c2)) (q (w 0xc610c8212805f 0x19fa01bc4ff0125 0x85404940398432 0x10e10c85d48077) (w 0x24a022c6a70125 0x5c04940478abe 0xb60168092802f 0x62005c00b0125))) (q (q (w 0x66002800b117e 0x64375855b0015 0x6600180050dba 0x12609e82b30ffd) (w 0x5a008c0110031 0x4400c8017800e 0x13e32c86fa809b 0x1b1c40a81930d55)) (q (w 0x14600f874501d6 0x640428a530c66 0x3c02682a30b16 0xcba029c0050022) (w 0x122027c007009e 0x12619783f9102a 0x1b3c09e82b30bf5 0x1a340548195102a))))) (q (q (q (q (w 0x1b4024800d0036 0x17c15185cb00a6 0x3c0268019000a 0x2c002400d8022) (w 0x464e3800c8017 0x2e00880170015 0x3c36e80210019 0x13a001c0110006)) (q (w 0x3c0018a53003e 0x2c00882a30b16 0xc0a1800d800a 0xc028800c802f) (w 0x44151858b001e 0xe00b80050016 0x17c001803d0009 0x23ec18440038052))) (q (q (w 0xf6c16983850916 0x175c07780db07ba 0x14d40b986310546 0x2e0e180ee800b) (w 0xd5c1698a4712a1 0x36278821100b6 0x461ae8025131d 0xa00bc2870005)) (q (w 0x22fc0228019853e 0xa74001401b8006 0x4b403780b2803f 0xc3c39f8473089a) (w 0x8604482c30306 0x133c17d835d0619 0x843c583f30d9e 0x3ec15187bf003e)))) (q (q (q (w 0x22400d80a1001e 0xc01b8513053e 0x4417d4021802e 0x43c487910c06) (w 0x3c00f80210da6 0x3ec00d80a1005a 0xc01b829f000e 0x1c9401d400f802e)) (q (w 0x11cc226812d00de 0x4d40f440118006 0x4439f86c5084e 0xa7c00781f3003e) (w 0x187401b85130112 0xb415187bf056a 0xc07d801b0142 0xa6c001400f802e))) (q (q (w 0x5e0ab80028023 0xa00dc1550005 0x54c00140218292 0xb614c8002804b) (w 0xa01bc2970005 0x243400140398072 0x11641980028077 0xa021c0430005)) (q (w 0x27fc0014049841a 0xe0238002809b 0x3e05b805f001d 0x11e39c81830e7d) (w 0x3a027c46b107d 0x1a4c09340038006 0x1cec023873c801f 0xe0148002808f)))))) (q (q (q (q (q (w 0x98418283810039 0x76051846708c6 0x464130895b04a1 0x7600e83ff0806) (w 0xa600d80170bf5 0xfa001c07f0005 0xfe00c88bf09ee 0xc01f80070061)) (q (w 0x151c25a80408063 0x96401d834b0a8a 0x13401685690366 0xfe00c88bf09d6) (w 0x1cfc3c582050015 0xec490888103a6 0x5d400740018002 0x4102822a8017))) (q (q (w 0xd2c0e9800b04a2 0x20dc01d8921083a 0x174c15a866b043a 0x8d4004800302e6) (w 0xe411f80b9017e 0x7c026802d0366 0xc018803f0032 0x3dc02580ba8003)) (q (w 0x1ad406b80888013 0x87441b80088017 0x3e1bc87c88013 0x8fc0168237043d) (w 0x144c04480ed01de 0xb60b985d30386 0x3b4044811f0009 0x5cc2e981c301de)))) (q (q (q (w 0x79428740058006 0x122423a82f305b2 0x2922018c1c30fde 0xf6c1ee864f05a6) (w 0x3b40448535023e 0xe600181c301b6 0x128c04485350301 0x68c3d6848b011e)) (q (w 0xc276802c8077 0x113406f800a805b 0x2e10e883701ee 0xfe03a82390d31) (w 0xc01688d50016 0xff4374400b8002 0x4005882e805b 0x1a6c007803a8017))) (q (q (w 0x17fc018846b0a32 0x92411082170c72 0xb2c01c8005033e 0x1eb428084f1001a) (w 0x70c0b985d30346 0x1d403b807900de 0x1600180090006 0xfdc1ed864f0a8d)) (q (w 0x37c04488c10d6a 0x20dc07b844d01b6 0x2352004c005043a 0xc0028009007e) (w 0x10541c282668013 0x16425d843500aa 0xd741ba830f0dc6 0x13c4006804f0d2e))))) (q (q (q (q (w 0x1bac0d1864d0f5a 0x1bc374887b0dde 0x70c3f782d307fa 0x1eb400486e910f6) (w 0x64001800b0346 0x2600081690002 0x1d411d82371281 0x2e001803d07fa)) (q (w 0x4005823711a9 0x44000882f0012 0x401b80648003 0xbc0194009917e) (w 0xa4005c035046a 0x36c18586990d6a 0x2ec037825301be 0x87441b84730112))) (q (q (w 0x992007c12d0006 0xb2c0028535023e 0x70c0d187ad001a 0x2c35c40058006) (w 0x4a006c6030d3a 0x1a244548257094a 0x1a82014c1c30d36 0xf7435d81230046)) (q (w 0x4a005c2e50016 0xac45482f30332 0x4e0d187ad0c36 0xa400985350015) (w 0x8400d8017001a 0xc2c0d187ad0fe2 0x1bc12980df01b6 0x11cc04480bb00ee)))) (q (q (q (w 0x14096821d106e 0x11cc04480bb00de 0x3c096821d106e 0x1600180010012) (w 0x1034207804500b1 0x1f0434b835d06ea 0x95c16983fd00de 0xb2005c1c30dd6)) (q (w 0xd52006c003000a 0xc3c006806f057e 0x400586ed12ca 0x1bbc43d81a30c9a) (w 0x24375825705a6 0xc00286e90386 0x19f424640058032 0x259410d837d061e))) (q (q (w 0x191c39e8047099e 0x248c0b98631056a 0x1cec39c856b014e 0x20fa005c73f00de) (w 0x6400584f106f2 0xc2c05d868f00de 0x142b586db0e72 0xa8c0b987bf0c62)) (q (w 0xc0008009025a 0x34a000c05f095a 0x154c11a8011003e 0x7c000801d003e) (w 0x1240d2804c8003 0x26c02140058002 0x12001c003000e 0x5fc013805f002a)))))))) (w 0x9c001800102fa 0x94000817d02fe 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h92 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1043,Z2267,Z3661⟩,⟨Z331,(R Z1393 u95 95),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨Z550,(R u98 Z1836 98),Z2859,Z3996⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2055,Z3328,Z4145⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1154 u24 24) u55 55),Z2342,Z3761⟩,⟨(R u88 Z385 88),(R u94 Z1532 94),Z2646,Z3918⟩,⟨(R (R Z612 u80 80) u92 92),(R u109 Z1898 109),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2145 98),Z3454,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u57 Z1239 57),Z2369,Z3806⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨Z647,(R u98 Z1949 98),(R u124 Z3111 124),Z4051⟩,⟨Z934,Z2188,Z3536,Z934⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R (R Z2482 u111 111) u128 128),Z3848⟩,⟨Z519,(R u103 Z1779 103),Z2782,Z3970⟩,⟨(R u94 Z703 94),Z2026,(R u63 Z3235 63),Z4115⟩,⟨(R u18 Z972 18),Z2223,Z3589,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1064,(R u109 Z2307 109),Z3670⟩,⟨Z340,Z1464,(R (R Z2616 u55 55) u59 59),Z3898⟩,⟨Z556,(R u98 Z1840 98),(R (R Z2881 u24 24) u55 55),Z4006⟩,⟨Z781,(R u57 Z2080 57),Z3337,Z4154⟩⟩,⟨⟨(R u65 Z126 65),Z1167,(R Z2354 u45 45),Z3773⟩,⟨(R u1 Z417 1),(R u96 (R u94 Z1539 94) 96),(R Z2673 u60 60),Z3923⟩,⟨(R (R Z616 u80 80) u92 92),(R u34 Z1911 34),(R Z2991 u60 60),Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3463,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u57 Z1251 57),(R u63 Z2388 63),Z3827⟩,⟨Z466,(R u98 Z1737 98),(R Z2751 u125 125),Z3950⟩,⟨(R u109 Z654 109),(R u103 Z1988 103),(R (R u124 (R Z3122 u92 92) 124) u128 128),Z4058⟩,⟨Z940,(R Z2196 u59 59),Z3542,Z940⟩⟩,⟨⟨Z277,(R u94 (R u82 Z1331 82) 94),Z2488,Z3868⟩,⟨Z529,Z1792,(R Z2804 u86 86),Z3975⟩,⟨Z725,(R u103 Z2039 103),(R u127 Z3257 127),Z4119⟩,⟨(R u88 (R u82 Z997 82) 88),Z2250,Z3596,(R u88 (R u82 Z997 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1071 u86 86),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3716⟩,⟨(R u103 Z344 103),(R Z1473 u61 61),Z2627,Z3902⟩,⟨Z560,(R (R Z1874 u39 39) u45 45),(R u88 Z2898 88),Z4010⟩,⟨Z788,(R u109 Z2103 109),Z3397,Z4164⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u88 Z1216 88) 96),(R u109 Z2359 109),Z3787⟩,⟨(R u1 Z426 1),(R u63 Z1568 63),(R u124 Z2690 124),Z3931⟩,⟨Z620,(R u34 Z1924 34),(R Z3016 u121 121),Z4039⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3488,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1264,Z2446,Z3832⟩,⟨Z486,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3956⟩,⟨(R u109 Z659 109),(R u103 Z2000 103),(R Z3198 u61 61),Z4064⟩,⟨Z961,Z2210,Z3574,Z961⟩⟩,⟨⟨Z305,(R Z1363 u59 59),(R (R Z2539 u97 97) u121 121),Z3877⟩,⟨Z541,(R u34 Z1801 34),(R u127 (R u103 Z2840 103) 127),Z3981⟩,⟨Z747,(R u103 Z2043 103),(R u63 Z3272 63),Z4134⟩,⟨(R u82 Z1012 82),Z2256,Z3633,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,(R (R u109 Z2327 109) u125 125),Z3745⟩,⟨Z353,(R (R Z1499 u95 95) u125 125),Z2641,Z3912⟩,⟨Z564,(R u109 Z1887 109),(R u57 Z2932 57),Z4018⟩,⟨Z830,(R u34 Z2125 34),Z3420,Z830⟩⟩,⟨⟨Z175,(R u88 Z1227 88),(R u109 Z2364 109),Z3799⟩,⟨(R u65 Z440 65),(R u63 Z1573 63),Z2700,Z3936⟩,⟨Z632,(R u98 Z1942 98),(R u127 Z3061 127),Z4044⟩,⟨Z917,Z2179,Z3496,Z917⟩⟩,⟨⟨(R u65 Z232 65),(R Z1285 u121 121),Z2459,Z3839⟩,⟨(R Z510 u66 66),(R Z1768 u39 39),Z2767,Z3963⟩,⟨Z665,(R (R u103 Z2009 103) u111 111),Z3220,Z4091⟩,⟨Z965,(R Z2217 u111 111),Z3581,Z965⟩⟩,⟨⟨Z317,(R (R Z1388 u92 92) u95 95),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z545,(R u98 Z1826 98),(R u127 Z2847 127),Z3985⟩,⟨Z761,(R u103 Z2047 103),Z3321,Z4140⟩,⟨Z1032,(R u124 Z2261 124),Z3641,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1044,(R u124 Z2268 124),Z3663⟩,⟨(R u103 Z333 103),Z1402,Z2594,Z3895⟩,⟨Z551,(R u98 Z1837 98),Z2870,Z3999⟩,⟨(R (R Z776 u95 95) u111 111),Z2063,Z3331,Z4146⟩⟩,⟨⟨(R u65 Z117 65),(R Z1155 u55 55),Z2343,Z3762⟩,⟨Z386,(R u94 Z1533 94),Z2647,Z3919⟩,⟨(R Z613 u80 80),Z1905,Z2965,Z4027⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3458,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z194,(R u57 Z1242 57),Z2370,Z3809⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R Z2747 u125 125),Z3943⟩,⟨(R u109 Z648 109),Z1955,(R (R u124 Z3118 124) u128 128),Z4054⟩,⟨Z935,(R Z2191 u59 59),Z3538,Z935⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3854⟩,⟨Z522,(R u103 Z1789 103),Z2787,Z3972⟩,⟨(R u94 Z716 94),Z2028,(R u63 Z3236 63),Z4116⟩,⟨(R u18 Z974 18),Z2224,Z3591,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1065,(R u109 Z2309 109),Z3697⟩,⟨(R u103 Z341 103),(R (R Z1469 u30 30) u61 61),(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨Z557,(R u98 Z1841 98),(R (R Z2883 u24 24) u55 55),Z4007⟩,⟨Z782,(R Z2086 u45 45),Z3339,Z4157⟩⟩,⟨⟨(R u65 Z127 65),Z1168,(R u109 Z2356 109),Z3774⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1542 94) 96),(R u124 Z2678 124),Z3924⟩,⟨(R (R Z617 u80 80) u92 92),(R u34 Z1916 34),(R u124 Z3003 124),Z4033⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3464,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u57 Z1254 57),(R u63 Z2392 63),Z3829⟩,⟨Z472,(R u98 Z1739 98),(R Z2752 u125 125),Z3952⟩,⟨Z656,(R u103 Z1990 103),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4059⟩,⟨Z948,Z2198,Z3543,Z948⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u94 (R u82 Z1332 82) 94),(R u57 Z2499 57),Z3873⟩,⟨Z530,(R Z1796 u97 97),(R Z2805 u86 86),Z3976⟩,⟨Z729,(R u103 Z2040 103),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4120⟩,⟨(R u82 Z1000 82),(R u124 Z2252 124),Z3613,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1072 u86 86),(R (R u109 Z2324 109) u111 111),Z3718⟩,⟨(R u103 Z345 103),(R u94 Z1478 94),Z2630,Z3907⟩,⟨Z561,(R u109 (R u103 Z1880 103) 109),(R u88 Z2901 88),Z4015⟩,⟨Z790,(R (R Z2114 u97 97) u121 121),Z3399,Z790⟩⟩,⟨⟨Z139,(R u96 (R u88 Z1217 88) 96),(R u109 Z2361 109),Z3789⟩,⟨Z429,(R u63 Z1569 63),(R u124 Z2691 124),Z3933⟩,⟨Z621,(R u98 Z1932 98),(R u127 (R u124 Z3049 124) 127),Z4041⟩,⟨(R u82 Z909 82),Z2170,Z3489,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1267,Z2448,Z3833⟩,⟨Z497,Z1746,Z2757,Z3957⟩,⟨(R u109 Z660 109),(R (R u103 Z2005 103) u111 111),(R (R Z3199 u30 30) u61 61),Z4081⟩,⟨Z962,Z2211,Z3575,Z962⟩⟩,⟨⟨Z306,(R Z1364 u59 59),(R u34 (R u18 Z2551 18) 34),Z3878⟩,⟨Z542,(R u34 Z1802 34),(R u127 Z2841 127),Z3982⟩,⟨Z748,(R u103 Z2044 103),Z3317,Z4135⟩,⟨Z1023,(R u124 Z2257 124),Z3635,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756⟩,⟨(R Z377 u24 24),(R u96 (R u94 Z1527 94) 96),Z2642,Z3913⟩,⟨Z565,(R u109 (R u103 Z1892 103) 109),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2128 34),Z3445,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z176,(R u96 (R u88 Z1228 88) 96),(R u109 Z2365 109),Z3801⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3939⟩,⟨(R Z643 u45 45),(R u98 Z1943 98),(R u127 Z3062 127),Z4045⟩,⟨Z922,Z2181,Z3505,Z922⟩⟩,⟨⟨(R u65 Z233 65),(R Z1286 u121 121),Z2460,Z3840⟩,⟨Z512,(R Z1769 u39 39),Z2768,Z3964⟩,⟨Z671,(R (R u103 Z2010 103) u111 111),(R u94 Z3222 94),Z4093⟩,⟨Z966,(R Z2219 u111 111),Z3582,Z966⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1389 u92 92) u95 95),(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨Z546,(R u98 Z1827 98),(R u127 (R u103 Z2849 103) 127),Z3986⟩,⟨(R (R Z772 u80 80) u111 111),Z2051,Z3323,Z4142⟩,⟨Z1037,Z2262,Z3642,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1046,(R u124 Z2269 124),Z3665⟩,⟨(R u103 Z335 103),(R (R Z1420 u32 32) u60 60),Z2598,Z3896⟩,⟨Z554,(R u98 Z1838 98),Z2871,Z4000⟩,⟨Z778,Z2064,Z3333,Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R u88 Z1158 88),Z2344,Z3763⟩,⟨(R Z401 u80 80),(R u94 Z1536 94),Z2653,Z3921⟩,⟨(R (R Z614 u80 80) u92 92),(R u34 Z1906 34),(R u57 Z2971 57),Z4028⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3460,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u57 Z1245 57),Z2375,Z3823⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),(R Z2748 u125 125),Z3944⟩,⟨(R u109 Z651 109),(R u103 Z1985 103),(R (R u124 (R Z3119 u92 92) 124) u128 128),Z4056⟩,⟨Z936,(R Z2193 u59 59),Z3539,Z936⟩⟩,⟨⟨Z247,(R u94 (R u82 Z1319 82) 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3861⟩,⟨Z524,(R u103 Z1790 103),Z2793,Z3973⟩,⟨(R Z719 u80 80),Z2029,(R u63 Z3246 63),Z4117⟩,⟨(R u18 Z985 18),Z2228,Z3593,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,(R u109 Z2311 109),Z3703⟩,⟨(R u103 Z342 103),(R (R Z1470 u30 30) u61 61),(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨Z558,Z1850,(R (R Z2884 u24 24) u55 55),Z4008⟩,⟨Z784,(R u109 Z2091 109),Z3341,Z4158⟩⟩,⟨⟨(R u65 Z128 65),(R Z1181 u95 95),(R u109 Z2357 109),Z3784⟩,⟨(R u1 Z423 1),(R u94 (R Z1551 u86 86) 94),(R u124 Z2681 124),Z3926⟩,⟨Z618,(R u34 Z1917 34),(R u124 Z3004 124),Z4034⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3465,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1256,(R u63 Z2401 63),Z3830⟩,⟨Z478,(R u98 Z1740 98),Z2753,Z3954⟩,⟨(R u109 Z657 109),(R u103 Z1994 103),Z3177,Z4060⟩,⟨Z952,Z2200,Z3559,Z952⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1341,Z2511,Z3874⟩,⟨Z531,Z1799,(R u127 Z2834 127),Z3977⟩,⟨Z735,(R u103 Z2041 103),(R u63 Z3266 63),Z4123⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2254,Z3620,(R u88 (R u82 Z1008 82) 88)⟩⟩⟩,⟨⟨⟨Z88,(R Z1074 u86 86),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3719⟩,⟨(R u103 Z346 103),(R u94 Z1479 94),Z2634,Z3909⟩,⟨Z562,(R u103 Z1881 103),(R u88 Z2904 88),Z4016⟩,⟨Z792,Z2117,Z3408,Z792⟩⟩,⟨⟨Z172,(R u96 (R u88 Z1225 88) 96),(R u109 Z2362 109),Z3792⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),(R u124 Z2693 124),Z3934⟩,⟨Z624,(R u98 Z1936 98),(R u127 (R u124 Z3050 124) 127),Z4042⟩,⟨(R u82 Z914 82),Z2172,Z3491,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,Z2456,Z3835⟩,⟨Z498,Z1754,Z2761,Z3961⟩,⟨(R u109 Z663 109),(R (R u103 Z2006 103) u111 111),(R (R Z3200 u30 30) u61 61),Z4085⟩,⟨Z963,Z2212,Z3577,Z963⟩⟩,⟨⟨Z308,(R Z1366 u59 59),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z543,(R u34 Z1811 34),(R u127 Z2843 127),Z3983⟩,⟨Z749,(R u103 Z2045 103),Z3318,Z4136⟩,⟨Z1025,Z2258,Z3637,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1151 u24 24) u55 55),Z2329,Z3758⟩,⟨(R Z378 u24 24),(R u96 (R u94 Z1529 94) 96),Z2643,Z3914⟩,⟨Z571,(R u109 (R u103 Z1893 103) 109),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4023⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2131 34),Z3446,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u88 (R Z1231 u86 86) 88),Z2367,Z3803⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3940⟩,⟨Z645,(R u98 Z1944 98),(R u127 Z3063 127),Z4046⟩,⟨Z924,Z2183,Z3517,Z924⟩⟩,⟨⟨(R u65 Z237 65),Z1288,Z2461,Z3841⟩,⟨Z513,(R u103 Z1777 103),Z2773,Z3965⟩,⟨Z693,Z2011,(R u94 Z3223 94),Z4095⟩,⟨Z967,(R Z2221 u111 111),Z3585,Z967⟩⟩,⟨⟨Z328,(R (R Z1390 u92 92) u95 95),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z547,(R u98 Z1828 98),(R u127 Z2850 127),Z3991⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2052,Z3325,Z4143⟩,⟨Z1038,(R u124 Z2265 124),Z3644,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,Z2271,Z3666⟩,⟨(R u103 Z336 103),Z1447,(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨Z555,(R u98 Z1839 98),(R Z2880 u55 55),Z4004⟩,⟨Z779,(R u57 Z2067 57),Z3335,Z4153⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1165 88),Z2345,Z3764⟩,⟨Z406,(R u96 (R u94 Z1538 94) 96),Z2654,Z3922⟩,⟨(R Z615 u92 92),(R u34 Z1910 34),(R u57 Z2972 57),Z4029⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2152 98),Z3462,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u57 Z1248 57),Z2381,Z3826⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R Z2750 u125 125),Z3945⟩,⟨(R u109 Z653 109),(R u103 Z1987 103),(R (R u124 (R Z3120 u92 92) 124) u128 128),Z4057⟩,⟨Z937,(R Z2195 u59 59),Z3540,Z937⟩⟩,⟨⟨Z261,(R u82 Z1323 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3866⟩,⟨Z525,(R u103 Z1791 103),(R Z2802 u86 86),Z3974⟩,⟨Z724,Z2031,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4118⟩,⟨(R u18 Z986 18),Z2230,Z3594,(R u18 Z986 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1070 u86 86),(R u109 Z2320 109),Z3706⟩,⟨Z343,(R (R Z1471 u30 30) u61 61),Z2623,Z3901⟩,⟨Z559,Z1852,Z2897,Z4009⟩,⟨Z786,(R u109 Z2097 109),Z3385,Z4161⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u88 Z1213 88) 96),(R u109 Z2358 109),Z3786⟩,⟨(R u1 Z424 1),(R u63 Z1566 63),(R u124 Z2682 124),Z3929⟩,⟨Z619,(R u34 Z1922 34),(R u124 Z3007 124),Z4036⟩,⟨(R u82 Z903 82),(R u98 Z2160 98),Z3467,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1262,Z2435,Z3831⟩,⟨(R Z483 u2 2),(R u98 Z1742 98),Z2755,Z3955⟩,⟨Z658,(R u103 Z1996 103),Z3194,Z4061⟩,⟨Z960,Z2205,Z3572,Z960⟩⟩,⟨⟨Z300,Z1355,(R (R Z2538 u97 97) u121 121),Z3875⟩,⟨Z539,(R u34 Z1800 34),(R u127 Z2837 127),Z3980⟩,⟨Z745,(R u103 Z2042 103),(R u63 Z3267 63),Z4133⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u124 Z2255 124),Z3632,(R u88 (R u82 Z1009 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1083 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3722⟩,⟨Z347,(R u94 Z1481 94),Z2640,Z3911⟩,⟨Z563,(R u109 Z1886 109),(R Z2906 u128 128),Z4017⟩,⟨Z795,(R u34 Z2122 34),Z3412,Z795⟩⟩,⟨⟨Z174,(R u96 (R u88 Z1226 88) 96),(R u109 Z2363 109),Z3794⟩,⟨(R u65 Z437 65),(R u63 Z1572 63),Z2696,Z3935⟩,⟨Z630,(R u98 Z1937 98),(R u127 (R u124 Z3051 124) 127),Z4043⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2174,Z3495,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1283 u121 121),Z2458,Z3837⟩,⟨(R Z509 u66 66),Z1766,Z2762,Z3962⟩,⟨(R u109 Z664 109),(R (R u103 Z2008 103) u111 111),(R (R Z3201 u30 30) u61 61),Z4087⟩,⟨Z964,Z2216,Z3579,Z964⟩⟩,⟨⟨Z314,(R Z1367 u59 59),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z544,(R u34 Z1813 34),(R u127 (R u103 Z2846 103) 127),Z3984⟩,⟨Z750,(R u103 Z2046 103),Z3319,Z4137⟩,⟨Z1027,(R u124 Z2259 124),Z3639,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1153 u24 24) u55 55),Z2341,Z3759⟩,⟨Z383,(R u96 (R u94 Z1530 94) 96),Z2645,Z3917⟩,⟨Z595,(R u103 Z1894 103),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4025⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3452,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1235,Z2368,Z3805⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨Z646,(R u98 Z1948 98),(R u124 Z3105 124),Z4049⟩,⟨Z926,Z2185,Z3525,Z926⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),Z2472,Z3847⟩,⟨Z518,(R u103 Z1778 103),Z2781,Z3967⟩,⟨(R Z697 u30 30),Z2025,(R (R Z3224 u125 125) u128 128),Z4101⟩,⟨Z970,(R Z2222 u111 111),Z3587,Z970⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1392 u92 92) u95 95),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z548,(R u98 Z1829 98),(R u127 (R u103 Z2852 103) 127),Z3995⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2054,Z3327,Z4144⟩,⟨Z1039,(R u124 Z2266 124),Z3651,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

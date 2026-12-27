import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2521488 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12886237248) (lf 548871) (lf 548871)) (lf 7046897705) (lf 15906480331) (lf 8389599349)) (node (node (lf 9731956873) (lf 15033172035) (lf 9731956873) (lf 9731956873)) (lf 3691405331) (lf 14832804051) (lf 3326211)) (node (lf 118209782145159) (lf 136902151184565) (lf 138003542139091) (lf 3211591)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 827491) (lf 102264245534736))) (node (node (node (lf 10134560903) (lf 100067235512366) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 13960265870) (lf 16712130743)) (node (node (lf 12013707411) (lf 14630600794) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 119311441649815) (lf 3490077)) (node (lf 972878684850667668) (lf 103916399648939) (lf 53332555816989) (lf 3539291)) (node (lf 53328528793625) (lf 1876173) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 900812294652502150) (lf 117659958689846) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 16174948497) (lf 1121531563521802424)) (node (node (lf 99516339658901) (lf 16913309820) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 66526426882073) (lf 3309867)) (node (lf 87421711769747) (lf 35738222026781) (lf 121510733455517) (lf 3309933)) (node (lf 417827) (lf 5973286983) (lf 1941613) (lf 10469531676))) (node (node (node (lf 17043571204103) (lf 12483117114) (lf 17043571204103) (lf 17043571204103)) (lf 16174817455) (lf 118211795902611) (lf 139105067180221)) (node (lf 47832446984199) (lf 66524279136297) (lf 136903762026649) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 1843297) (lf 3539321)) (node (lf 1876149) (lf 8560262142083443769480) (lf 201218144944174) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 14027432077) (lf 68727597867061)) (node (node (lf 14026940557) (lf 16643981379) (lf 14026940557) (lf 14026940557)) (lf 102816485367955) (lf 16443449557) (lf 3514795)) (node (lf 7896026202252887867526) (lf 136902151184537) (lf 138003407855819) (lf 3162451)) (node (lf 87421577519247) (lf 12953551032) (lf 1876195) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 53331750395921) (lf 2039929)) (node (node (lf 14161207443) (lf 15369764960) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 972895731106496662) (lf 3440927)) (node (lf 1269787) (lf 138001394393259) (lf 68725987057749) (lf 3408225)) (node (lf 18143888220177) (lf 1468213065706651654) (lf 16175145129) (lf 123155503644696))) (node (node (node (lf 5033287691) (lf 15369420854) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 132506252353737) (lf 16980598971)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 135802102669463) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 120407060603027) (lf 33539064438813) (lf 139103322218709) (lf 3391859)) (node (lf 1466531) (lf 5436416009) (lf 110016382146554406048989228) (lf 15369207836))) (node (node (node (lf 9961448974183116652550) (lf 12885450816) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 16174653585) (lf 981902380739747986) (lf 1139548161054703804)) (node (lf 87421443301511) (lf 66524816023577) (lf 136903761928345) (lf 3408193)) (node (lf 121506572230805) (lf 106115557138589) (lf 1585320401323098144) (lf 3391869)) (node (lf 10846892702916925472774) (lf 12175328511995280900106) (lf 7584161873) (lf 15369224222)))) (node (node (node (node (lf 2617319431) (lf 868387) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 8707854109071898132620) (lf 136905641074869)) (node (node (lf 1812111379) (lf 14362124374) (lf 1812111379) (lf 1812111379)) (lf 837768498751226002) (lf 16443416725) (lf 3178773)) (node (lf 48932092911641) (lf 9150418326558640242840) (lf 990912328639266970) (lf 3424599)) (node (lf 10671538318) (lf 811075) (lf 16577798343) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 15369355310) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 15101206733) (lf 1693419988130136120)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 1777753) (lf 3195173)) (node (lf 50031738724379) (lf 846779546229620890) (lf 68725987057693) (lf 3539297)) (node (lf 53328528777233) (lf 14430052551) (lf 136905372803241) (lf 136349643374616))) (node (node (node (lf 15944059559947) (lf 138550679928886) (lf 15944059559947) (lf 15944059559947)) (lf 96218677297294) (lf 8855446076609772716176) (lf 68727329235005)) (node (lf 47830836387863) (lf 1107986675685277846) (lf 123709622509769) (lf 3522871)) (node (lf 120409073901723) (lf 68723839311917) (lf 139103322218653) (lf 3178869)) (node (lf 1384611) (lf 15638012103) (lf 139104127393965) (lf 138548935098396))) (node (node (node (lf 10671497359) (lf 12885729344) (lf 10671497359) (lf 10671497359)) (lf 16174817425) (lf 1744981) (lf 2056439)) (node (lf 118207768879239) (lf 101717107974297) (lf 9150593986187843141784) (lf 3547567)) (node (lf 121508719730837) (lf 139101174472861) (lf 123709823844560) (lf 3539325)) (node (lf 100617059360903) (lf 5436448843) (lf 16175145169) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 13624729743) (lf 1117027413064843444)) (node (node (lf 5570256915) (lf 136353804124246) (lf 5570256915) (lf 5570256915)) (lf 4094107701) (lf 1540279456911474710) (lf 3490073)) (node (lf 101715094462601) (lf 1414163272303001642) (lf 1810525) (lf 3359067)) (node (lf 35736342749213) (lf 1679561) (lf 135255501324454) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 138550143057966) (lf 92919001391241) (lf 92919001391241)) (lf 1941677) (lf 16174948553) (lf 136905641107641)) (node (node (lf 99516071190675) (lf 16108003440) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796951) (lf 66526963769431) (lf 3162407)) (node (lf 50031738740763) (lf 1126002723126591642) (lf 123709890977997) (lf 3342691)) (node (lf 53330676293657) (lf 1630343) (lf 7315742763) (lf 95667980976156))) (node (node (node (lf 112161729937549) (lf 119859250413626) (lf 112161729937549) (lf 112161729937549)) (lf 12953444521) (lf 6107619411) (lf 1711436585126035516)) (node (lf 47832446984211) (lf 66524279136309) (lf 119311441666201) (lf 3359035)) (node (lf 981886983952621714) (lf 106115557187757) (lf 8265136760400524181660) (lf 3408249)) (node (lf 1482921) (lf 14027399305) (lf 1135037413527748780) (lf 100066161770526))) (node (node (node (lf 11745222791) (lf 136352327729216) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 7852499029) (lf 3195139)) (node (lf 118209782145171) (lf 136902151184567) (lf 1558296054712647706) (lf 3260741)) (node (lf 990895282651873420) (lf 9298023808194401697964) (lf 123709823844560) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 5436448781) (lf 203417436569650) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766601) (lf 13758980237) (lf 8121131093)) (node (node (lf 114908697059465) (lf 1876035) (lf 114908697059465) (lf 114908697059465)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3350935)) (node (lf 6715326495144419672198) (lf 136901614280857) (lf 121510733439131) (lf 3342663)) (node (lf 1288047087694594062) (lf 175926223011872) (lf 860261) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 102266258800686) (lf 11208302727) (lf 11208302727)) (lf 95669055742114) (lf 13557612686) (lf 2023639)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 118211661586583) (lf 3522845)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 51133398294557) (lf 3244381)) (node (lf 35736342749201) (lf 1876181) (lf 13282160193960214593576) (lf 10201096216))) (node (node (node (lf 1006739467) (lf 119858981978166) (lf 1006739467) (lf 1006739467)) (lf 3154468903) (lf 132506252353741) (lf 1121531562716496056)) (node (node (lf 117108525703317) (lf 16107044970) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957927) (lf 66526963769429) (lf 3326251)) (node (lf 102815008792731) (lf 68723839311931) (lf 139103053766861) (lf 3285391)) (node (lf 811043) (lf 7047028807) (lf 68726792478797) (lf 117658213859356))) (node (node (node (lf 25840603766799) (lf 131953878499386) (lf 25840603766799) (lf 25840603766799)) (lf 16174669969) (lf 120410819158163) (lf 139104664527069)) (node (lf 87421443301523) (lf 66524279136281) (lf 136904298930377) (lf 3244349)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 53332555800657) (lf 3187075)) (node (lf 1026919682631073954) (lf 1663051) (lf 1974385) (lf 119857371365406)))) (node (node (node (node (lf 10872832134) (lf 15033720928) (lf 10872832134) (lf 10872832134)) (lf 1515689) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816619585683) (lf 14564368533) (lf 3547567)) (node (lf 7896026205551489900678) (lf 136901614182553) (lf 120410684874907) (lf 3342675)) (node (lf 87421510402190) (lf 581699) (lf 1908965) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 119858445107246) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 62128917192777) (lf 66528305946681)) (node (node (lf 12013756563) (lf 15033253984) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 1108004270019068054) (lf 3490079)) (node (lf 32437673631771) (lf 138001394393243) (lf 53332555767837) (lf 3440993)) (node (lf 35736342732825) (lf 14430052551) (lf 16712016073) (lf 15369175064))) (node (node (node (lf 2885902347) (lf 12214681654) (lf 2885902347) (lf 2885902347)) (lf 11745452175) (lf 123709085524113) (lf 16846119099)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 123709622509781) (lf 3408183)) (node (lf 120409073885339) (lf 68723570860077) (lf 123709890928797) (lf 3424627)) (node (lf 1859747) (lf 7047028745) (lf 139104396091597) (lf 10469851164))) (node (node (node (lf 87420906365063) (lf 117660629778496) (lf 87420906365063) (lf 87420906365063)) (lf 12953395345) (lf 117661972979858) (lf 1139548161054572732)) (node (lf 100615985504407) (lf 94298575369917379513745432) (lf 9150593986187843240136) (lf 3440961)) (node (lf 121506572230797) (lf 139101174472885) (lf 1585320401323032608) (lf 3416479)) (node (lf 100617059377319) (lf 14698520779) (lf 132507057856721) (lf 10604068894)))) (node (node (node (node (lf 1543626759) (lf 1335402) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 14027415751) (lf 139104664330421)) (node (node (lf 3422724115) (lf 15369683030) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 1761367) (lf 3277077)) (node (lf 84628054252200188107210772) (lf 9150449853405299277976) (lf 1126020867820241050) (lf 3490135)) (node (lf 87421510402190) (lf 598083) (lf 15637995687) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 11677810734) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 16174948557) (lf 1693419987324829752)) (node (node (lf 10182981059645284720658) (lf 868453) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3227941)) (node (lf 32437673615379) (lf 1126003273486450858) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 53330676293661) (lf 118210990497927) (lf 9150666052578913616040) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 12953444525) (lf 1728595) (lf 1711436585663037532)) (node (lf 47832447000599) (lf 1107986675685179542) (lf 136904298930391) (lf 3211577)) (node (lf 120409073868947) (lf 68723839311901) (lf 139103053717661) (lf 3342709)) (node (lf 1417379) (lf 13490512009) (lf 1135039063399366860) (lf 10603487262))) (node (node (node (lf 11745239183) (lf 15369502784) (lf 11745239183) (lf 11745239183)) (lf 864786797510852752) (lf 5973385299) (lf 2048246)) (node (lf 118209782161559) (lf 136901614297269) (lf 9150593986187708924056) (lf 3178821)) (node (lf 846763051944411276) (lf 139100905971869) (lf 15101296856) (lf 3383707)) (node (lf 12282355879) (lf 6241755211) (lf 132506990739664) (lf 11677319203)))) (node (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 13960298694) (lf 1135041811574325428)) (node (node (lf 5570453523) (lf 138552827412566) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 1540279456911376406) (lf 3522841)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 53332555817045) (lf 3391835)) (node (lf 53328528793629) (lf 1745097) (lf 127558517047462) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 14027399313) (lf 136904835801273)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828646) (lf 53332287348761) (lf 3211559)) (node (lf 50031738707987) (lf 1548349) (lf 139103322218715) (lf 3178857)) (node (lf 53330676293649) (lf 14430036103) (lf 7181459531) (lf 100066027552796))) (node (node (node (lf 112161730035853) (lf 123157785346106) (lf 112161730035853) (lf 112161730035853)) (lf 11745435793) (lf 5839151123) (lf 139105067245805)) (node (lf 30238650327047) (lf 35737953558569) (lf 136903762043033) (lf 3391803)) (node (lf 1286173) (lf 106115557187741) (lf 9298167940976811344028) (lf 3424633)) (node (lf 1876137) (lf 15638143177) (lf 925803) (lf 102265185058846))) (node (node (node (lf 11745353871) (lf 138551351017536) (lf 11745353871) (lf 11745353871)) (lf 3691421747) (lf 6241820693) (lf 3227907)) (node (lf 100615985488007) (lf 136901614297257) (lf 1558296054712582170) (lf 3293509)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 1859683) (lf 10939924496)) (node (lf 1384489) (lf 7315628109) (lf 203417436438578) (lf 12482723875))))) (node (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 1384615) (lf 14832771277) (lf 8389566549)) (node (node (lf 14026940559) (lf 868419) (lf 14026940559) (lf 14026940559)) (lf 102816619602099) (lf 14295916693) (lf 3416479)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 138003542139083) (lf 3293515)) (node (lf 1288047087694561294) (lf 175926222979104) (lf 893029) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (lf 102266125508770) (lf 1712209) (lf 2023607)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 135804116164759) (lf 3359007)) (node (lf 972878684850667656) (lf 138001394393267) (lf 51133398229021) (lf 3318163)) (node (lf 53328528793617) (lf 125358554317000) (lf 16712081641) (lf 117657945423896))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (lf 3154468879) (lf 123709085556881) (lf 1121530463204868280)) (node (node (lf 117110136316053) (lf 16643981418) (lf 117110136316053) (lf 117110136316053)) (lf 101717107957911) (lf 66526963769417) (lf 3162419)) (node (lf 120407194837147) (lf 33539064504349) (lf 121510733389981) (lf 3309935)) (node (lf 1368227) (lf 5973352521) (lf 68726792478765) (lf 119857237147676))) (node (node (node (lf 25840603750411) (lf 136351925076026) (lf 25840603750411) (lf 25840603750411)) (lf 12953428113) (lf 120410953375891) (lf 139104664395965)) (node (lf 100615582834835) (lf 66524816023605) (lf 123709622395033) (lf 3350935)) (node (lf 86322065875085) (lf 139100906021037) (lf 53332555800609) (lf 3219847)) (node (lf 1368103) (lf 58829979623499) (lf 7584194665) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 1876003) (lf 1105927) (lf 1105927)) (lf 1384585) (lf 14832738445) (lf 139104933028053)) (node (node (lf 1204243) (lf 119861129461846) (lf 1204243) (lf 1204243)) (lf 837769598330101922) (lf 16443482325) (lf 3383707)) (node (lf 7896026205551422750854) (lf 7084382990303170461848) (lf 138003407790235) (lf 3359063)) (node (lf 10671571094) (lf 614467) (lf 1941733) (lf 9664544784))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 53331750363153) (lf 1693419988130267224)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 12685058197) (lf 1108004270018969750) (lf 3522847)) (node (lf 50029859676187) (lf 138001260109979) (lf 68725987057741) (lf 3490145)) (node (lf 53328528777241) (lf 1646791) (lf 16712016041) (lf 10201415704))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 11745419407) (lf 132505178546321) (lf 138555311210682)) (node (node (lf 17044108140563) (lf 138555109113976) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 136903762043093) (lf 3424567)) (node (lf 102815008776339) (lf 68723570860061) (lf 139103322218701) (lf 3506547)) (node (lf 368681) (lf 14027399367) (lf 139104396091565) (lf 131951865233436))) (node (node (node (lf 9731956871) (lf 119859653066816) (lf 9731956871) (lf 9731956871)) (lf 16174817449) (lf 119860996235410) (lf 1139548160517701820)) (node (lf 118208171548823) (lf 94300641436780481642561560) (lf 8265118743802991411352) (lf 3506497)) (node (lf 121508719730843) (lf 106115557073053) (lf 1585320401054597152) (lf 3441021)) (node (lf 11745435815) (lf 14631403723) (lf 16175177961) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 14027415695) (lf 1135043461982748884)) (node (node (lf 1812127763) (lf 14362165334) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 1540279456911474758) (lf 3326229)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 1126020867820175514) (lf 3539287)) (node (lf 18144022470681) (lf 630857) (lf 16577519783) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 131953073193006) (lf 92919001325703) (lf 92919001325703)) (lf 1548461) (lf 14027432081) (lf 136905775554745)) (node (node (lf 10182981059645553156114) (lf 1876074) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1499191) (lf 48934106603545) (lf 3309861)) (node (lf 32437673615371) (lf 1126003273486450842) (lf 105181121531399715324264476) (lf 3260771)) (node (lf 35736342700049) (lf 1761479) (lf 7315742819) (lf 86871887822876))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 11745468561) (lf 5839167571) (lf 1711436585663037500)) (node (lf 30238650327059) (lf 1107986125593821334) (lf 123709622509721) (lf 3277113)) (node (lf 981871590655615122) (lf 95509714830349899516968988) (lf 139103053652125) (lf 3252619)) (node (lf 1482915) (lf 14564335817) (lf 1135039063399366828) (lf 10940039198))) (node (node (node (lf 96217938911367) (lf 12885770304) (lf 96217938911367) (lf 96217938911367)) (lf 1080959579624636560) (lf 6241820755) (lf 3162371)) (node (lf 100615985488019) (lf 106115288719529) (lf 1794139) (lf 3195205)) (node (lf 990878240020267148) (lf 139100905906333) (lf 15101296848) (lf 83572547584016)) (node (lf 11745419399) (lf 7315497035) (lf 7852417075) (lf 11678277678)))) (node (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 114362766901390) (lf 2040055)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (lf 7852204085) (lf 1540278906820018198) (lf 3244315)) (node (lf 828746454143238280) (lf 1414163272302936090) (lf 53332555817037) (lf 3440987)) (node (lf 18144022437905) (lf 1876169) (lf 135255501095078) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 16175079633) (lf 1121531563521933528)) (node (node (lf 99516339626131) (lf 16644874360) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501828630) (lf 66526426882121) (lf 3309863)) (node (lf 50031738707979) (lf 35738222026805) (lf 123709890977949) (lf 3211625)) (node (lf 319523) (lf 1646665) (lf 7181459499) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 16174669993) (lf 102157552558725185994768402) (lf 139105067245789)) (node (lf 47830836371463) (lf 35737953558553) (lf 136904298930389) (lf 3440955)) (node (lf 51129237069845) (lf 139101174472891) (lf 9298167940976811278492) (lf 3449251)) (node (lf 1482925) (lf 14564270217) (lf 925743) (lf 105563719991326))) (node (node (node (lf 783713206245908614) (lf 14362001475) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959857203) (lf 7852433429) (lf 3260675)) (node (lf 118208171532423) (lf 136901614297241) (lf 1558295504352788506) (lf 3342661)) (node (lf 990895282651824268) (lf 1581121) (lf 13060772240729089523746) (lf 95667175669776)) (node (lf 3825541159) (lf 14027432139) (lf 203416228479026) (lf 12483584058))))) (node (node (node (node (node (lf 1335431) (lf 14630469667) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 15906513101) (lf 68727597867093)) (node (node (lf 9731940489) (lf 16107044931) (lf 9731940489) (lf 9731940489)) (lf 100617462112403) (lf 14832836821) (lf 3449251)) (node (lf 7896026205551489900690) (lf 136902151184553) (lf 121510733373595) (lf 3342667)) (node (lf 1288046537603203086) (lf 12953559225) (lf 958565) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 62128917192781) (lf 16577650871)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 1108004270019068102) (lf 3408159)) (node (lf 972878684850651272) (lf 103916399583387) (lf 68725718605853) (lf 3375457)) (node (lf 53330676293663) (lf 1630279) (lf 16175145161) (lf 119856968712216))) (node (node (node (lf 2885804043) (lf 12214640694) (lf 2885804043) (lf 2885804043)) (lf 3154436111) (lf 132505178579089) (lf 16980599003)) (node (node (lf 954862087250813074) (lf 16912449642) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107859607) (lf 66526963769369) (lf 3277107)) (node (lf 102814874558611) (lf 68723570860085) (lf 139103053766813) (lf 3359091)) (node (lf 1400995) (lf 7047094345) (lf 68726792233005) (lf 123155772080156))) (node (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 16174817453) (lf 119861130461395) (lf 1139548161054703836)) (node (lf 118207768879251) (lf 66524816023593) (lf 136904298930329) (lf 3375425)) (node (lf 103914386186389) (lf 139100906021021) (lf 1585320401323098192) (lf 3375485)) (node (lf 30239724199943) (lf 58829979607051) (lf 7584194641) (lf 10604027934)))) (node (node (node (node (lf 1006706695) (lf 1876131) (lf 1006706695) (lf 1006706695)) (lf 1908905) (lf 15906480269) (lf 139104933028021)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 819754100241744018) (lf 14832803989) (lf 3244303)) (node (lf 1253401) (lf 9150449853405433594024) (lf 1126020867820241098) (lf 3408215)) (node (lf 10671571086) (lf 680003) (lf 2007269) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 11677769774) (lf 13355901063) (lf 13355901063)) (lf 1417387) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 1108003719927611542) (lf 3178789)) (node (lf 32437539397643) (lf 138001260044443) (lf 53332555702301) (lf 3514795)) (node (lf 35736342732817) (lf 13490512007) (lf 136905372803273) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 132506252353681) (lf 2072701)) (node (lf 30238650343447) (lf 1107986675685277862) (lf 119311441764505) (lf 3506487)) (node (lf 120407194820755) (lf 68723839311925) (lf 123709890863261) (lf 3539315)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 132507057627309) (lf 136349911810076))) (node (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 16174620817) (lf 119861130453138) (lf 1139544861982818492)) (node (lf 100615582834823) (lf 106115288719541) (lf 9150562459341049888920) (lf 3522881)) (node (lf 121506572181645) (lf 139101174472877) (lf 123709890961617) (lf 3506557)) (node (lf 12282306727) (lf 1679437) (lf 16175177937) (lf 136350046027806)))) (node (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 14027382927) (lf 1135043461982748852)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 12617969311018801217558) (lf 3375385)) (node (lf 101715094462613) (lf 33539064487963) (lf 1126020317460381850) (lf 3293529)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 135255501324486) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 136351119769646) (lf 110511187370119) (lf 110511187370119)) (lf 1417357) (lf 15101206729) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796967) (lf 53332287348809) (lf 3326245)) (node (lf 50029859659787) (lf 1126003273486385306) (lf 123709890978005) (lf 3309923)) (node (lf 53328528744465) (lf 14430036103) (lf 7315742795) (lf 10940022812))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 16174669997) (lf 6107603027) (lf 1711436585662906428)) (node (lf 47830836371475) (lf 1515577) (lf 136903762043081) (lf 3326265)) (node (lf 981886983818403986) (lf 106115557187765) (lf 9298167940976811344076) (lf 3375481)) (node (lf 1417385) (lf 15638077641) (lf 1080994217999302828) (lf 95668115193886))) (node (node (node (lf 10671480967) (lf 131954281152576) (lf 10671480967) (lf 10671480967)) (lf 1080969475229286544) (lf 7852433491) (lf 3187075)) (node (lf 118208171532435) (lf 106115288719513) (lf 1558296054712647754) (lf 3227973)) (node (lf 990895282651873428) (lf 7084401006900703232156) (lf 15101264080) (lf 85771570872336)) (node (lf 12282290311) (lf 6241787981) (lf 203417436569682) (lf 12214255651)))) (node (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 13960298638) (lf 16712130775)) (node (node (lf 10403094675) (lf 15369715802) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 119311441748119) (lf 3391773)) (node (lf 972861642219094152) (lf 1414162721943142426) (lf 68725987057755) (lf 3490139)) (node (lf 35736342749209) (lf 1745101) (lf 135255098441894) (lf 102264782405656))) (node (node (node (lf 900812294115631238) (lf 12214362166) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 15101206673) (lf 1121531563521933496)) (node (node (lf 117108525670547) (lf 16912449637) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501730326) (lf 48934106505241) (lf 3244331)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 139103053766869) (lf 3309929)) (node (lf 352291) (lf 5436416071) (lf 7181262891) (lf 105563585773596))) (node (node (node (lf 17043571204107) (lf 15369453626) (lf 17043571204107) (lf 17043571204107)) (lf 12953444497) (lf 120410953392339) (lf 139105067180253)) (node (lf 47832447049751) (lf 66524816023607) (lf 123709622493337) (lf 3506491)) (node (lf 51131384569877) (lf 103916399665309) (lf 9298154428528259072156) (lf 3506553)) (node (lf 1876141) (lf 15638012041) (lf 876591) (lf 10603749406))) (node (node (node (lf 114908697059469) (lf 14630469699) (lf 114908697059469) (lf 114908697059469)) (lf 3959873587) (lf 14564368595) (lf 3293443)) (node (lf 118209782210711) (lf 106115288703129) (lf 121510733439179) (lf 3162439)) (node (lf 1302559) (lf 175926223011896) (lf 15302680738) (lf 100065222246416)) (node (lf 7046766631) (lf 14832738507) (lf 2007157) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107a467c3d50749 0x1a92468c423079a 0x234e37386a58ee6 0x1dcc37348d58302) (w 0x2366469838291af 0x232445684c70f5d 0x237609c818091b7 0x237e0398435083d)) (q (w 0xe14377c68b0ddd 0xe1434486ec91c3 0x1d743ad48e38d56 0x18bc473c6eb11cb) (w 0x4e442d48e9870a 0x23b626c83a491d7 0x1d6c477c75d0e55 0x18c4479c56d11e3))) (q (q (w 0x23de0d3856c91eb 0x1d5a47cc6a50e4d 0x1dcc36c48fb8ee6 0x23ee47d86c88db3) (w 0x16ca47ec2d705a1 0x9c21048ff8412 0x240e1fe88ce9203 0x10ec1d249058842)) (q (w 0x1a2c3564435886a 0x1ab606f88dc8877 0xd043e64907834e 0x242e1d384209213) (w 0x15b2486c0e90321 0x60a487c42f036e 0x241421149118272 0x69c0d18788920b)))) (q (q (q (w 0x24561da87849227 0xaea362c7630d89 0xd0c1bf491785be 0xf341ea84ac9233) (w 0x68406781849237 0x247e36c86e6923b 0x21b4437853b10f5 0x248e23f89029243)) (q (w 0x145428985730aea 0x1c8c3aa86f6924b 0x7cc2cc4927872e 0x20f431085a51253) (w 0x24ae43c8877104a 0x24b61c188d30309 0x15da497c2ff03c5 0x1dac394493189ca))) (q (q (w 0x10f42bb49338ed2 0xd9c3248334926b 0x24e63118672926f 0x64249dc0ed0319) (w 0x1ec0c7493d81da 0x2506402800a927f 0x1cb24a1c07b1041 0x2516376872d8e5e)) (q (w 0x139c32249478ad6 0x162c2c788bd0612 0x252622485768c8b 0x15aa366c6870d99) (w 0x1dac374494b91f2 0x253e1c1894d8ed2 0x1c624a8c1490015 0x254e39387198ee6))))) (q (q (q (q (w 0x1b6a4aac6890dbd 0x255e35386db8ed6 0x21624aac9550e3d 0x2a4a8c7fd12a2) (w 0x52c0a388099012 0x1c643b3495192a2 0x251e4a3838292b3 0x2a4adc81f0015)) (q (w 0x202c00548019002 0x1ff63fe800a92bb 0x8d41bd495f8282 0x258e21b83a492c3) (w 0x15cc2bb854d0a92 0x259e1da841a92cb 0x15d24b1c53912c5 0x25a61d2854d0862))) (q (q (w 0x25ae4b284e509be 0x25b62a685490749 0x25be1b782390cd9 0x1452497c305125d) (w 0x25c6323854307d6 0xe0a476c4cf11d9 0x1ec4154973928a 0x25de21883a492eb)) (q (w 0xe94407c80f0015 0x25ee3b986c892f3 0x1b9a4bec8e70c61 0x260615f897f92f6) (w 0x1b3a4c1c62705a1 0x1aac15f89858d12 0x16342c78666930f 0x262e3ae87109313)))) (q (q (q (w 0x263e24d898d8d52 0x1d5c4c8c7730e19 0x265636686a89327 0x2a4cbc0a50219) (w 0x3ac08e47f98ff2 0xb7c44c499985ee 0xb524cdc86b1082 0x150c1d2499d83e6)) (q (w 0x268613f82c0933f 0x211442084b9109d 0x26964c887269347 0x1aaa4d3c76b0ed1) (w 0x235c38646898d12 0x21bc16f88ae8d57 0x1d94358470d908a 0x214246bc1cf0da6))) (q (q (w 0x24ba4d4c84912d6 0xd641ae88c1103e 0x26b612981e29357 0x2016449880503c5) (w 0xcca4d7c6f3072d 0x19a24d8c1c70392 0x24bc4d9c58d0b1e 0x78a497c6491362)) (q (w 0x24bc40fc8c1103e 0x168a4d8c2ff060a 0x1a0c35b49b58bba 0x1d242fd4683839e) (w 0x19ca35bc70f0d0a 0x2a428949b78c92 0x26ee071818c9373 0x9644d649bd829a)))))) (q (q (q (q (q (w 0x7140e482d4935b 0x27062e585f2937f 0x64a4e1c14d0015 0x1b6c36549c580f6) (w 0x272616089c78636 0x19ca4e5c27f0635 0x53c0c649cd8c8e 0x1c6a4e8c0f5139f)) (q (w 0x275638789d38ed6 0xeac21049d789f2 0x276e22c84f893b3 0x20b24eec5a5112d) (w 0x202e40588a9135a 0x190c157820f03c5 0x15d24d6c2350c82 0x1ec218841f07fe))) (q (q (w 0x7140e482ce93bf 0x139c3108645135a 0x26b617b83890c52 0xab424781710191) (w 0x278603e842082e3 0x15d420d83ff0749 0x27964c7818493c7 0x278a4f3c7d71052)) (q (w 0x2740b849e98862 0x49c092857302e3 0x27c0b380c893d7 0x27ac0c6848b055a) (w 0xbdc1c480eb1332 0x1fb42ed87ea93d7 0x27be0f9825093db 0x27c61a183410fa1)))) (q (q (q (w 0x27ce325845910d9 0x6124fac5df10c1 0x1fd400548e391c6 0x189c4df800a93ef) (w 0x123c0b480c8937f 0xa8c06449f9813e 0x1f1c096889c93f7 0x15541ba817a93fb)) (q (w 0x133c23084aa93ff 0x162c2c7863e9403 0x230c2ef88349407 0x17742ed8832940b) (w 0x20da502ca05140f 0x22aa504c8290972 0x28364168a0b8bbe 0x1f1c45885271139))) (q (q (w 0x10e42d383e0941f 0xe6c1cf84509423 0x285630086309427 0x1082343c6870eb6) (w 0x86c18e475b8772 0x1d5c50a4a17869a 0x286620985f2942b 0x1b743a5c75d0e95)) (q (w 0x286e1fe83ec8ebb 0xc3a3a3c7730e8d 0x195a3b9c1d703ba 0x1a143b48a1d8c02) (w 0x287e1c086e90d0b 0x195c510c94d0701 0x28964a686569447 0x1d24513c76b0d95))))) (q (q (q (q (w 0xf8610983e09453 0x18ca515c2a706f5 0x3dc0054a2d8eae 0x10942104a2f81fa) (w 0x28ce2c685d89463 0x28d614f82a70669 0xc6a51bc9a70eb1 0x28ee1c08a39923e)) (q (w 0x8c41114a3d84fe 0x1dc4e183350672 0x1d8c33a49c38ce2 0x73c00186af147f) (w 0x290e2d0862e9483 0x18c2522c6030c61 0x18043f74a47898e 0x1d263b587489493))) (q (q (w 0x4724e1c28b1385 0xf7401f4a4b8102 0x18743118898949b 0x29463738382949f) (w 0x294e46282df10e9 0xa524ca490fe1 0x63a33ac6770cea 0x1b2415e4677828a)) (q (w 0xbc2104a558d1a 0x53c4dc819294af 0x18042fd49b98ce2 0xc6252dc27f14b3) (w 0x53c4ae4a5d84fe 0x298647d863294bf 0x8bc1124a63857e 0x286650c859a94cb)))) (q (q (q (w 0xaf2532ca6504a1 0x1a343648a6784fe 0xe04364c6e70d1b 0x71c1284a698686) (w 0x1ec2532ca65038a 0xc72535c2dd05be 0x86c41b4a6d923e 0xb7c412421b90ca)) (q (w 0x10e41d24a6f9042 0x1a2e34586e094e3 0x1d9a370c2e3148d 0x1dc0c84a478db2) (w 0x29d616f838494e7 0x29de0f2821704a1 0x22ba53cc2df0fb9 0x267a53dc8450c42))) (q (q (w 0x122430c453f8a7e 0x29f64bf82bc933f 0x29fe47680e70951 0x1464540c5ff0cd5) (w 0x2a160a985129507 0x2a1e33682af0ccd 0x1082544c48308d5 0x17bc2eb4a8b8872)) (q (w 0x2a3e2d385f2951b 0x19b2548c5c10be5 0x1d8c3844a93891a 0x14dc4b147098de6) (w 0x2a562b9857712c7 0x27da54bc43d0ae1 0x53c54cc07700f6 0x25d60c8818d12ea))))))) (q (q (q (q (q (q (w 0x19aa54dc0771219 0xb8c43c4a9d86ba 0xeac26583a4953f 0x12b2550c4af0956) (w 0x19ba551c4d10756 0xed42114aa58556 0x2aa629c83a4954f 0x12ba555c34d0f7d)) (q (w 0xe92556c02d0062 0x1ec20f4aaf890e 0x2ace0ee82769563 0xe92491c9230959) (w 0x13441d24ab58912 0x8d41bb4ab78996 0x2aee1db84ae9573 0xe9255ec4e30749))) (q (q (w 0x289c38d4abf879e 0x2b060eb8312944f 0x18f432182ab0c35 0x2b1629b8aa89587) (w 0x1c3a563c64b0ce5 0x13043184ac98ed6 0x2b36240846c9597 0x25da567c20f0c85)) (q (w 0x1ec2114977886e 0x2b4e21e841a95a3 0x1bca3ccc7990015 0x1bce1cb8003147e) (w 0x28fe25584810ae5 0xc420e8c1d10015 0xe9256ac3890416 0x10142b944498892)))) (q (q (q (w 0xe7c2778ad78aee 0x2940c84ad98732 0xe2256ec18f15b7 0xf542b94adf846a) (w 0x12243334ae18aea 0x2b9623f846a95c7 0x2b9e44681310f85 0x1572574c9730ad1)) (q (w 0x15b22adc55b073e 0x14ec335455d885e 0x12bc1e784aa95d7 0x2bbe47c856895db) (w 0x2bc628b83ff0a25 0xb42579c0d10301 0x1dac3534af5850e 0x13e451382bc95ef))) (q (q (w 0x1672513c45904fe 0x12aa57cc3d7079a 0x26540c24afb89a6 0xd4c1c04afd857a) (w 0x25f64be838095ff 0x1022ecc40b0bb1 0x15b2012c02507a6 0x1c6a580c49b134a)) (q (w 0x187431f471b95ee 0x139426f83a495ef 0x2c1617483849607 0x112255ec4dd1579) (w 0x8e42ec44438886 0xabc19944498be6 0x23e42b645d9854a 0x602584c183160f))))) (q (q (q (q (w 0x12ec4c74b0b8256 0x1e52586caf301a2 0x12ba587c775032e 0x147c27d4b11876a) (w 0x2c5610282509627 0x2c5e210802913c1 0x2c6627c89530ad1 0x1c7c2fb872f0e99)) (q (w 0x2c76108803e9637 0xfa434086e50e0d 0x26143894b1f8006 0xaf2590c2bd130b) (w 0x2c960c08b23932a 0x1c4638888ef0ad1 0x23be24c898d0309 0x602583cb070301))) (q (q (w 0x16624c7c0df131e 0xe22593c1ef0b52 0x6843cd4b2986e2 0x2cb61ad83889657) (w 0x126a37ec6fd072d 0x4723b4c7691592 0x253432c4ac98066 0x2cbe02e8184929b)) (q (w 0x1b42389c72f0e25 0x109420d46d18de2 0xac20d4b31874e 0xd0c4124b33883e) (w 0x2cde1a6831a966b 0xb0259cc02f0845 0x1c43eb4b3b8da2 0x37c0c04b3d8efa)))) (q (q (q (w 0x2094138877c967f 0x2d0e0d381a51683 0x1cac5a2c98b0931 0x2d2605482d0968f) (w 0x16b42cc82070c85 0x2d360f785989697 0x1bdc1cb4b4f8b5a 0x2d461dc859e8def)) (q (w 0x23fe2cb88ff0b3d 0x1f5a5a9c5a50c79 0x28bc0738b2b9656 0x13ea3fac7f50016) (w 0x26942b34a2f8272 0x3cc27949a58936 0xe5a5aac4a7095e 0x23c431646fb8df6))) (q (q (w 0x2d66537838096af 0x2cf60d381bb1679 0x2092384c709072d 0x1cbc38f4b5b8706) (w 0x2d7606f82bc8e3f 0xe025accb591049 0x199c41c4b5f91ce 0x2d8e06f882096c3)) (q (w 0x2d962ba84870aed 0x18b25b3c35b0669 0xed42534b698b42 0x2db62d285f296d7) (w 0x27ea5b7c2f90c81 0x72414849fb8142 0x7e60e281f88523 0x186230ac58f0c29)))))) (q (q (q (q (q (w 0x163c30d46198b1e 0x15fe0e5857e8c37 0x892147c1c9051d 0x71c1114225838e) (w 0x185e2c786168447 0x175a146c1c90519 0x162c2d945d78b1a 0x174e2c685d28b67)) (q (w 0x267a2eac58d0ba9 0x18745a9499f8b1e 0x2c463118b1096a7 0x168a10fc1bf043d) (w 0xe341f445a38b06 0x182e2c3860a87d3 0x17220e0c1c10505 0xe3c22e42838b0a))) (q (q (w 0x7a60de81e888bb 0x15f21d4c38b0751 0x160c4da457d8386 0x17260738a008b0b) (w 0x28424dac05713fd 0x163454649ff875a 0x28463238aea9403 0x26c2546c621169d)) (q (w 0x18745a549ab9356 0x2bae1c68b1e9363 0x270a4f4c39913d1 0x19fc00149c38012) (w 0x1a0634080028cff 0xa33cc6790005 0x19f4001467b8cf6 0x19f635781ce8007)))) (q (q (q (w 0x73a357c6b1039d 0x1ad40e746b18d66 0x1ace37a8396839f 0x17821cbc6f9072d) (w 0x1dac34f45e18e8a 0x1a6639786988d3f 0x1a6a350c72f0d41 0x1bc4351469b8de2)) (q (w 0x1ad63b187328d47 0x1ae2378c7630dfd 0x1d9433c46b98ec6 0x1abe3b286ae8cf3) (w 0x19ea359c7650d65 0x1d54358467b8eaa 0x1bd63aa86f68d63 0xa37bc7430e69))) (q (q (w 0x1d0c1cb40038e86 0x1be63928704872f 0x19fa37fc7250e2d 0x1c9437d467f8e4a) (w 0x1a5637286948df7 0x1b5a361c6e50d85 0x1b9434046d78dca 0x7160e2800a8d03)) (q (w 0x2a0eac1d50015 0x71c00541cb8396 0x7260e4800a838f 0x2a0e9c1d30015) (w 0x205c00546e58faa 0x1c5e3db800a8e0b 0x2a392c81b0015 0x1dec005472f9026))))) (q (q (q (q (w 0x1e00381e28017 0x15f2004c00903c5 0x15fa0f1c5810722 0x101c500457d8b12) (w 0x1cce1ae892e8aff 0x27a239ac1a11619 0x1ec4e147438742 0x1d561d3841a8e8b)) (q (w 0x28ca3b1c6db0635 0x4c459b47658472 0x1dee00381c88ed7 0xe023dbc5190ae9) (w 0x8c411147d58682 0x2b4118c339066a 0x205e38d81829027 0x206e31889930931))) (q (q (w 0x2cfa3b1c7630d4d 0x60c3eb492f825a 0x27a61f6841a9387 0x175a3b2c7650be5) (w 0x2c363358a01847a 0x72a1a8c3510d05 0xe0a58fc0fb01ea 0x2a4234494d929a)) (q (w 0x27415680c6966f 0x2d2e0c6817502f2 0x2d3e2a784450ae9 0x18ca5b8c3e312cd) (w 0x16845b9c38511ce 0x1c4fb4b758be6 0xbfc1338b778012 0x2de64188389060a)))) (q (q (q (w 0x11225bdc12909f9 0x17044a64b7d8b4a 0x2d124a6c5a50be6 0x19b25a2c6a90982) (w 0x4044fb4b7f86ba 0x2bcc3cd4b8181f2 0xfac20f4b838fae 0x2e1e4ac84f8970b)) (q (w 0x2e2627c89d50931 0x2e2e22c84c101a2 0x19ca40dc0d31035 0xc1c5bb4b8d8c3a) (w 0x13e25c7c8310602 0x2e1c32b4b918e36 0x24d25c3c34d0262 0x281441883a5090e))) (q (q (w 0x1dac2fa84f89727 0x1aac1c24b958cae 0x2e5e54c818e8d57 0x195a5ccc27f1649) (w 0x18042938353129e 0x2e6e0c087d6929f 0x2d125cec1af129d 0x34c24c4b4581a2)) (q (w 0x206e171881a973f 0x28925d0c6250ce5 0x642512caff0a4e 0x1744854ba380d6) (w 0x2e9659989f69217 0x2e9e15e85f50c61 0x2c125d4c19d15e5 0x10f42ba4bab8dce)))))))) (q (q (q (q (q (q (q (w 0x2e4e5c98a05175b 0x2dda5c3c527170d 0x9ac11a8baf86d2 0x2eba5d8c8310712) (w 0x20c41c4826704da 0xe2411a8274975f 0x2ed60a789f69767 0x1834586cb0d0ccd)) (q (w 0x149c0988b94976f 0x4b429384f8972b 0x17fc3008b609773 0x2eee157861896c3) (w 0x13da5dec74b0e39 0xbdc1c44b1b9636 0x31a5e0c35b177f 0x2f0e0be8179013e))) (q (q (w 0xe2411a820d04e9 0x12ba5e2c9eb05ee 0x16842f94bc78056 0x199c5dd866c9793) (w 0x2dde4188b769777 0x2dda5e5c1b315d1 0x7942cc4bcd846a 0x8042d14bcf8b42)) (q (w 0x2f4e07684aa97a3 0x2f562a985550749 0x2eec571c48715c5 0x2f660dc879a97af) (w 0x11b25edc14113ed 0x2f7625684a70152 0x165a5efcb791049 0xec43118be18b4e)))) (q (q (q (w 0x194c2d08a9097c7 0x6dc5a04be58c5a 0x78c2fc4be78372 0x2fae2be859697d3) (w 0xc145f6c2ff16ed 0xf441e685f297df 0x2fce1c4882497e3 0x2d060d981b11681)) (q (w 0x2f463168bd10c61 0xae41c48b350381 0xa5614a833b05ae 0x2cd6359873d17a1) (w 0x63403580a913ed 0x2dda5fac18f0a26 0xe245fbc36b04d6 0x6c4412877d12de))) (q (q (w 0x5244fb4bf98366 0x1bd4391853297f7 0x1bd631282d08a67 0x17ec13c82b91042) (w 0x1172391c2d70196 0x26e2fc85f70136 0x2fe44128bef0f35 0x2caa5fcc1b3035a)) (q (w 0x1fd63fa80fd01e2 0x15a2391c7230931 0x15a2499c6571266 0x26a4a2c381128a) (w 0x27ec091409b8e12 0x27ee35e81e88e13 0x2cae2cf83d10b31 0x2f2a5a3cb470ad1))))) (q (q (q (q (w 0x10942f94bcb8682 0x188c1dd84ac97fb 0xcdc150828e97ff 0x252c0c04c018672) (w 0x3c407389f69297 0x1454056846a9807 0x301e05582d0980b 0x1d92604c4430ae9)) (q (w 0x34424d4c0b87b6 0x204e0578812981b 0xe240928171024d 0x3024265857282e3) (w 0x188c1d88bdc981f 0x169c3b24c118736 0x114c2fd4c138732 0x269c4728be4982b))) (q (q (w 0x49c04e80c897cb 0x5143dc409d824a 0x15142a083a4982f 0xb5c2ff8af69833) (w 0x1bbc4d383810cae 0x10942b587310e52 0x1afc10f494d929a 0x16944a646bf8d62)) (q (w 0x1f5c3fa818c929b 0x5145fa4c1b9052 0x165c01881f897eb 0xa7c1484c1d8b32) (w 0x7dc60fc2d505a6 0x25bc4124c2181f6 0xe925fccbf90366 0x165a26bc4d7099a)))) (q (q (q (w 0x4045ff4c238b56 0x13a427083a4984b 0xb44152861a984f 0x1e6c41082fd15ee) (w 0x187406580d101be 0x2d4c2468ac29853 0x233a561c5a50c3a 0x143a467c487080a)) (q (w 0xc243214c05980a 0x30b61a183809857 0xd0c1c14c2f904a 0x183c179863e9863) (w 0x30d61b0866a9867 0x2ac1474c378c1e 0x2c0261cc333066e 0xb5261dc1a101a2))) (q (q (w 0xabc30d4c3d8516 0x2f665ec8824987f 0x31061cd839f1725 0x310e1b9837516ed) (w 0x2e6e06580ff1735 0x19ba622c2f316ed 0x26c460e4c479886 0x312e1a1894c9893)) (q (w 0x602626c3d51825 0x10042874c4f819e 0x10141d24c518816 0x194c2128a9098a7) (w 0x147c39387670ace 0x2e3c1818bd89523 0x17343344bd996ee 0x1d561f1875498ab)))))) (q (q (q (q (q (w 0x63a5cac34d1729 0x31663eb8c5780e2 0x13da62dc1290272 0x264438c84950eaa) (w 0x31762d28a048eab 0x6b43eb8c171835 0xed42cb4c178342 0x1df40a28c569837)) (q (w 0x6b40db87d70f72 0x30fc1c44c5f8342 0x2cf441283090c7e 0x13841d283eb083e) (w 0x20c462f879b09d2 0x81c2e78bd898c3 0x109431f85f30eca 0x2a442b485670bfe))) (q (q (w 0x12544c589910e56 0x1f5a5ecc83908b2 0x14441cf8bb51852 0x17cc22487650802) (w 0x13845c14c639062 0x14441d28129176a 0x318c46784330826 0x264424a849b08a6)) (q (w 0x15a439887270876 0xe9c62684b11062 0x20ac6308b838772 0x12c42cc83a717b2) (w 0x15f42cb8c1b1052 0x6dc3cd4c65940a 0x11041d2877d09c2 0x20ac5c18c650866)))) (q (q (q (w 0x306c1d3882917b2 0x281462685970b32 0x20b44188c5d0afa 0x28125c1c61d0962) (w 0x10cc50249c19382 0x20c426b8c5d1382 0x172c61349c19706 0x28145f385f30f36)) (q (w 0x20c43aa87270ad2 0x2faa5eccc5d0962 0x1c9c4c88495074e 0x31745ec84250ace) (w 0x20b44e0882908b2 0x270a4e0cb830962 0x30125ecc05d1532 0x27344154c6587d6))) (q (q (w 0x270630e8b831382 0x2bac38183950751 0x6c02680950d02 0x126424a84f709f2) (w 0x4a45da89c2872b 0x17424a84530a2e 0x106c20f8b33074e 0xedc48084ac8e07)) (q (w 0x15f462e8c1a9203 0x2e0e03689f69387 0x319e2108b3d1049 0x1e6c41285f11855) (w 0x1252615c1b70376 0x209425d81b90e22 0xe9c17e82f90f36 0x317432185971892))))) (q (q (q (q (w 0x270c41484590afa 0x2e7a634c9c1105a 0x8e46224b9f8976 0x31742f986431892) (w 0x3122622c9b1140a 0xe92635c64305fa 0xe7c6324bb7976e 0x2094625882298db)) (q (w 0x19cc17c8c2b0c96 0x11043218c490efa 0x20e45028c5d188a 0x2704416857d139a) (w 0x27da4e0cc691056 0x29c19a4c2b9202 0x31260948bd8988b 0x2702634c0e31531))) (q (q (w 0x6c1d449c18c3a 0x12b2637c499092a 0x2dac1da8c2b0152 0x18b42f286529857) (w 0x11641ca4c718c02 0x1fd63fa84ac872b 0x1caa548cb691521 0x15a45b4c72917ca)) (q (w 0x2a463ab8a9097cb 0x1cac4d388e518e1 0x1e6a639c5670e52 0x12c426384ad1806) (w 0x23f647e86329807 0x2bc27b871d11ca 0xe7c5c08b5508a6 0xa41f689f703f2)))) (q (q (q (w 0x10845b884b107b6 0x270441b8c2b12ce 0xed42cf82090b42 0x2dc6415857d1836) (w 0x27041da85f111fd 0x15f460d8b7107ae 0x3e45884b719062 0xe944fb81f908be)) (q (w 0x10841ed83eb0052 0xed44188c2b12ce 0x191c5714b818412 0x18045b5883918eb) (w 0x23941d2862d08be 0x23fc39585eb0866 0x2e0421283d70ace 0x167c2d08c0316e2))) (q (q (w 0x20b441883b51836 0x2dc62be89c1106e 0x2de409883710f71 0x2f9c324879b1046) (w 0x16ec2fb86011072 0x274c3a484f709f2 0x2cf424a88250e1e 0x116420d841f074e)) (q (w 0x180c1f786b298ef 0x1684380862d07da 0xefc00d85970752 0x262c24a8499074e) (w 0x1d5c1f184f70e3a 0x19ca63cc4590eaa 0x15a42b38c7918ee 0x209c41787550e4e))))))) (q (q (q (q (q (q (w 0x20ac50284591066 0x9e447e81f898ef 0x17f410485a10052 0x16ec2cf85970846) (w 0x13dc1d380cb07c6 0x1d1c47284950932 0x1c9c39589910e32 0x116463b84250ace)) (q (w 0x2cd247ec8331056 0x16841e3876507de 0x239424a862d08aa 0x195c3b3876d1322) (w 0x1e6c4128b790676 0x15a42b38c5f167a 0x191c41c860116d2 0x19cc2f18827105e))) (q (q (w 0x106c20f83a7140a 0x31de2be882911fa 0x195c19d834317bd 0x1d6462f89a70f36) (w 0x16845b4862d0ad2 0x208c41c87650c02 0x2c25efc64b0c8e 0x2f7c33940bb8176)) (q (w 0x23f463b83eb140a 0x26925efc57d1052 0xe9c362845b052a 0x165c33e85f70bf2) (w 0x8042e285b5068e 0x194c32b86310b42 0x208c41c86010c5a 0x1fcc417864b0c8e)))) (q (q (q (w 0x2d8429f8838852b 0x16842f5862d0c02 0xa5433945c59062 0x1cac3a389a711ca) (w 0x10942b387270e52 0x20a450488fd17be 0x270441b882d16e2 0x15a214ac8330afa)) (q (w 0x23b43fa46c591e2 0x1e6c418841b07d6 0x2dda3fac493182e 0x9945fb48f186d6) (w 0xdbc47848fd8712 0x2d861cd855891e3 0xa525b8c60116d1 0x28dc3164bdf8c46))) (q (q (w 0x31cc2f385e90ca6 0x17d415e45e78c02 0x34c1718b9f17ef 0x1c9c4c887310da2) (w 0x31ce06f8184982f 0x23f263bc4590ea9 0xf0c4d248fd97de 0x17e459a88210572)) (q (w 0x16d42e184710c4a 0x194c3168631074a 0x239421284330872 0x1cac5b48747134e) (w 0x20bc41887270e52 0x170e30085e3104e 0x17cc5bc859118cd 0x194c32b85c10676))))) (q (q (q (q (w 0x1d942248c6c934b 0x1db4472862d0b42 0x20c462f879b134a 0x269641c86010ce2) (w 0x20ac22c87551521 0x15a42b38425134a 0x20cc41c86010b86 0x2de22b3c829140a)) (q (w 0x1e6c2e1c26d11e2 0x239431886e114de 0x23c631288210e56 0xae44d783c30c65) (w 0xf941f385fd0cea 0x13dc00d80d90b76 0x6e22c84950932 0x36631285c314dd))) (q (q (w 0xae61c285c31049 0xae21f2c5bd0bf9 0x38c5cb40d981b2 0x1ee44ba81450573) (w 0x20ac5a18b410fae 0x305c3cd801b01b2 0x189441088f10c06 0x264438c874711ca)) (q (w 0x1cc4393872b0dde 0x20cc3f98827105e 0x2a6c5ed401b940a 0x2cf43dc87d7031e) (w 0x170c41281b3034e 0x6c2b48be70f36 0xa5441b8a050ace 0x27045ef8a091052)))) (q (q (q (w 0xa40fc401b905a 0xa5617c838881b3 0x2aba2b3c3090711 0x10042f945c387fe) (w 0x10cc2d289670fe7 0x269648887d692eb 0x1d924e0c43314e1 0x29c61d284390b5e)) (q (w 0x259a548c8e10e61 0xe7c2754b4187da 0xbdc6174b698732 0xeac4f44b9785ae) (w 0xe241508bcc97b7 0xa7c1338b76979b 0x1fcc3b24bcd979a 0xcec1ae8b588fe7))) (q (q (w 0x1ee41b88b7896b3 0x1e6c0dd81b1104a 0x1c641ca4bdf97ce 0xe562b487271322) (w 0x70240bc81709f1 0x9945f64be78d8e 0x2fbe2d5863c97db 0x2cba60bc2790bf9)) (q (w 0x12e42b64b2f8876 0x319e2d28c1a985f 0x12bc63cc4190a21 0x270e33889c298f7) (w 0x23ce316842511e5 0x306c2cf85a11702 0x270c41b8601076a 0x20e428f882b0afa)))))) (q (q (q (q (q (w 0x31f6338882d0036 0x300e41b83b51805 0x19c44148c7d1386 0x2e143b249c3905a) (w 0x2c044f3842500ba 0x138463549e78926 0x279c0688c290f36 0x5fc62e8597074e)) (q (w 0xe9c51844e18afa 0x126c2b6805d170b 0x10ec4c8872d030a 0x30a63b087570ebe) (w 0x18b42d083c313cd 0x209c4178c29166a 0xde24f3c5e302fe 0x5dc5e6828700a6))) (q (q (w 0x2e0c05b80b102ea 0x106c58b85090a1a 0x192c338859f0842 0x164c5cb82d29707) (w 0x1cb42b684251706 0x18b43b0875f0dde 0x1ee428c85a10b52 0x192c41186710a62)) (q (w 0x6c41c851f1056 0x2fca5c1c837105a 0x16d432a833b0686 0xb5c16882790bf2) (w 0x1d1c4d388e50c62 0x180439387290e56 0x20401f4b978196 0xbc40608123179b)))) (q (q (q (w 0xfac2e7841f16ee 0x10943b285f316d2 0xee40f78b970ada 0x2e0c2cb8599075a) (w 0x37c06888210f36 0x20dc30089e70196 0x1ee4296852909c2 0x208c338817f0a62)) (q (w 0x15f450288330c96 0x20b400d851f1056 0x13864e184931072 0x1e6c5c1cc5d18d5) (w 0x13842588a090976 0x19c42be89c30926 0x180447944e1905a 0x167c2d088371702))) (q (q (w 0x188c1da8c1b18ce 0x20b400d851f1056 0x300a479c8291072 0x23cc4e1c62318ce) (w 0x2cd2479c82d1052 0x1d5c2b6862d078e 0x2fec2894b978e4e 0x1c8c1dc8bf388a6)) (q (w 0x18b431885a10b2e 0x4a4231851297f7 0xa41d2818313ee 0x10842cf85a700ba) (w 0x1252601c8310b2e 0x300c1d383b917e6 0x15b4212870307d6 0x14645fd875f0e5a))))) (q (q (q (q (w 0x147c41585310f72 0x2e5c3a389910d4a 0x14a429685e30c02 0x20bc413882d0036) (w 0x18945b189e68e07 0x2e3441b86010e06 0x147c415852d0a52 0x15f4479882d0036)) (q (w 0x1c0e2708a051072 0x18742d28ba11839 0x1c0c2588a091362 0x28142be88f30926) (w 0x31ea270c82d09c2 0x63c54c80f708ca 0x318a381c671028a 0x32c2298193082e))) (q (q (w 0xe9c2d2849b092a 0x2e3c5d748f38772 0x17cc2e7820504e6 0x1cac2b684250eca) (w 0x165c2cc88f31316 0x28142be86710b4a 0x1c0c414814518ae 0x14c43dc84e10fae)) (q (w 0x6c28f882b0a32 0x64a2e7c82d1072 0x114c06585110832 0x1c8c2cb849b11e7) (w 0x2cd431885a10786 0x1c8e413882f0c5a 0x7e44f3c0f50319 0x10842d480291532)))) (q (q (q (w 0x19c40a285970b3e 0x23cc24a4b358afa 0x109459a83a70936 0x1c8c3af872d0ada) (w 0x18045cb89910e8e 0x209c41785cf106e 0x28142f1857d0ce2 0x1f5c3818829028a)) (q (w 0x146429887b909c2 0x147c294852d1056 0x173e41688390036 0x12ec3cd82b90319) (w 0x146438188290b9e 0x20ac27087d7028a 0x20e429887b90a3e 0x276215cc82d0036))) (q (q (w 0x11941d28a990872 0x144c4188a0508be 0x51415c851507d6 0x14c43dc84e10fae) (w 0x20e428f882b0a32 0x6322e7c82d0036 0x264424c87038196 0x2e3441b8601172e)) (q (w 0x28142f18827105e 0x144c22985cf1052 0x20ac28c81450572 0x14c43dc84e10fae) (w 0x6c28f85290a5a 0x2822270c82d1072 0xae42e784e1171a 0x7dc5a842b9905a))))))))) (q (q (q (q (q (q (q (q (w 0x173e1dc859c89c3 0x1c8e038805d1349 0x2c44479c47f08d9 0x10844fb8027134b) (w 0x27661da86231856 0x188c25680a916d5 0x28c5aa4b35876a 0xa41cf817b03f2)) (q (w 0x10845a089d90806 0x165c2cf820912ce 0x2d561da86230afa 0x19bc241848916d5) (w 0x2d5421985eb074a 0x319c5f182091886 0x28142be859f0b2e 0x1ee415c85191062))) (q (q (w 0x20b400d882b0a42 0x2d5641483b50c46 0x2d8e05680a51621 0x10ec5ec8a1b0845) (w 0x2764212856d0e62 0xed45aa812916c6 0x19024ecc829105a 0x82401681f9058e)) (q (w 0x2f74256848311fe 0x30442cf85971386 0x20c431183b516d6 0x20a44ec857d0962) (w 0xf6c47f49c3905a 0x2d5c2b649d98b2e 0x26bc3788c6e96ab 0xcec1b88b5a96af)))) (q (q (q (w 0x2ebe389874c96b7 0x8e45bb8c3303f1 0x15b421285f3040a 0xee424a898b0e56) (w 0x16942cb8599074e 0x2dec0bd4bf38c3a 0x18645cb82b10e32 0x100c621866f0bfe)) (q (w 0x16a41cf85cb07c6 0x20bc2cb89e90836 0x178c2be882b104e 0x1c8c20f4b7b906e) (w 0x1c8e62d84fd07c6 0x17cc33785a91885 0x16405f817a97f7 0x24443eb8a990282))) (q (q (w 0xfb420f4c0380ba 0x172c33083a51806 0x17fc3918bfb0b9a 0x264421d89d3172e) (w 0xeb424a87150e1e 0x19244118b7b074e 0x209c41788310ce2 0x178c29087b90a32)) (q (w 0x146c5028bf3106e 0x11642be801b0a3a 0x20b415c89c31056 0xe7c2e58bba8e47) (w 0x17fc5ad866a96f7 0x1c544c886ef172e 0x2dec4f483a7092a 0x1464413882f0e46))))) (q (q (q (q (w 0x20dc2f185210f72 0x147428d8a0517e6 0x20ac22c857d0036 0x1c8e41682b91386) (w 0x165c0f785eb188d 0x2ca453786250b3e 0x18cc31682d70bfe 0x12545ab83a70786)) (q (w 0x1c9c395899111ca 0x209c41784250ada 0x28143918bf3106e 0x146c28e82b90a32) (w 0x20b400d85210f72 0x15f441589c308b2 0x16b418586428e47 0x15f45c14a6f8c3a))) (q (q (w 0x282425d879b0c3a 0x270c24987230962 0x2e6c0fc4723905a 0x144c5888aad0252) (w 0x312421149c38c46 0x11941d283eb12e2 0x191c41889c308be 0xb44fb49c3876a)) (q (w 0x15b42588b35095a 0xf5c4e186a50e4e 0x167c5c08209084a 0x188c1da857d1836) (w 0x1c8c00d8519105a 0xeb461149c38572 0x1c8c4e682b8955b 0x60c0a787d696af)))) (q (q (q (w 0x2d6e02e812917b2 0xcec5ac831b1045 0x2e5c2ff85f50cd6 0x1c9c2b685db07ee) (w 0x1a9c35286db0dce 0x20cc4168827105e 0x4a44e1882908aa 0x6c28c84530a26)) (q (w 0x189415c87230c8e 0x2e065ab861d106e 0x281419d8a8111e1 0x15b4398868b0636) (w 0x208c210827f084a 0x1f5c5da81510772 0x20845c08b3f16b6 0x2d5c30e8625106e))) (q (q (w 0x4a44e18829105a 0x6c28c84530a26 0x2e0615c87230c8e 0x32c06f818d0fad) (w 0x1a944c88b5b0932 0x2e6e10281f89707 0x118c1d285a70b36 0x31cc3eb8a9900ee)) (q (w 0x1744188b5b0a26 0x208420d83eb0842 0x9fc1f2831896b7 0x208419d8b591046) (w 0x17fc39d8bd087cb 0xefc1d4866b0de2 0x126424a83e501c2 0x1aa436d87491316)))))) (q (q (q (q (q (w 0x1d5c2b68b5b0d4e 0x178c5c186e70e4e 0x189441b8821140a 0x20b42108b570c3a) (w 0x1c8c323801b0a32 0x15f44e188290572 0xf92378cb811066 0x2e5c2ff866b1742)) (q (w 0x20dc5bd83a508e2 0x28142ed83f717e6 0x1a2c3a4872b0ada 0x1c3c4c589910dde) (w 0xe9c1d684950e2a 0x209c41788310de2 0x191c00d8519105a 0x270c41482b90e46))) (q (q (w 0x1bc65c088330afa 0x189447883e51501 0x10e441b85c50b2e 0x125450283a717e6) (w 0x1a2c4c8874711ca 0x1cc4393872b0dde 0x20b437884250ada 0x1c8c323801b0a32)) (q (w 0x15f44e188290572 0x27321f2cb811066 0xf9450485c58c3a 0x1c8c15c882d1386) (w 0xf9620383a48573 0x19ac33384071401 0x1c8e1cf85d68de3 0x31aa417c3af0841)))) (q (q (q (w 0x19c462f879b18c2 0x1fd2478c5a50afa 0x316402c47f5876a 0x5d40bb823b1686) (w 0x14441f583a50186 0x270e62f879b1062 0x28060a4850d1749 0xcec2fb85b50ca9)) (q (w 0x1c3c5bc8749134e 0xe9c59e8495104a 0x114c284841b083e 0x1fd44148a011386) (w 0x304c47888370c02 0x14c43dc85650a32 0x317c3cd86711066 0x20e428f882b0572))) (q (q (w 0x1596502882d0036 0x6344e180a91531 0x6943eb8145031e 0x159422084390efa) (w 0x1ee415c8519140a 0x20e428f882b0a62 0x2dda2b2c82d0036 0x2de41b4826d06da)) (q (w 0x1df45fa87d68feb 0x1fd441281bb034e 0x14c43dc8519140a 0x20ac15c8c5f0f36) (w 0x20b400d88390a3e 0x31a40c645658aca 0x6943eb81450cee 0x12623facc5f0f36))))) (q (q (q (q (w 0x2fb43cd483388b2 0x1f5c5d881a10416 0x62a478c071104a 0x2cf447849c38282) (w 0x23f64b788fc91e3 0x5f2500c4590929 0x310c5bb866f0562 0x172c201826904de)) (q (w 0x1104478841f07da 0x20ac29087b9140a 0xae400d85190aca 0x28145ef877d105a) (w 0x23c62b2882d0572 0x1f5c0d388fd1049 0x317c3cd864717ea 0x23c43238bf90f72))) (q (q (w 0x6c28c82b90aca 0x1fd43be48fd905a 0x191c5fc87b911fa 0x6c28c882d11e2) (w 0x13da00dc5650572 0x61435389d308b2 0xae641487d701a2 0x31dc3ab876718e1)) (q (w 0x20c400d8c4112ee 0x67c4128271106a 0x1c41f187d70572 0x20ac210841b00ba) (w 0xf3c41b879b1052 0x2c0c55b85190a7a 0x15d42588b93157a 0x31044bb8577169e)))) (q (q (q (w 0x159600d88391062 0x23ba3fac60112f9 0x1d8241ac0d108b2 0x23f631888f191c2) (w 0x25dc2ba4a098c02 0x20c400d8c411503 0x180422c881a967b 0x2a640a089e71042)) (q (w 0x20ac28c82b91687 0x1e6c41b84b11072 0x2af455b88291606 0xf8c210805d0a7a) (w 0x2e4c2bb83cf0836 0x31044bb8b3d0a9e 0x1f5a15cc8310036 0x108415c819d1686))) (q (q (w 0xf3c41b879b1052 0x12c455e8b03156e 0x20c462089770aee 0x2e4c2b2877d1072) (w 0x2cf429e882b0a9e 0x275424e42b98036 0x1df622c856589ee 0x281241bc46d0951)) (q (w 0x2a644de8ad916fa 0x2e545dc88230fae 0x1c54387868b13a6 0x11643aa8a010ece) (w 0xe9c20f83b51052 0x12c42af874307fe 0x31044bb85770aea 0x20ac29388310036))))))) (q (q (q (q (q (q (w 0xae615c87b91072 0x31044bb8c0b1725 0x14e42ba47559062 0x31044bb8a050eaa) (w 0x1d5615c88310036 0x14e45c98c131409 0x25dc15c87550ae2 0xae6418801b1882)) (q (w 0x25a23aac3cf13d1 0x6c15c88311882 0x20ae1cc87549047 0x6c62089771046) (w 0xeb44f448239062 0x208c2b8896d0a9a 0xae44188c4112ee 0x14ec2ba48238036))) (q (q (w 0x25dc15c88231073 0x6e00d88311882 0xe9215cc60f0c81 0x138c4b64823891a) (w 0x2bf2418c5770aea 0x102c2f94969819e 0x34c5134a99874a 0x2d0e58b859e967b)) (q (w 0x2af25abc5a50b2d 0xc1c3214b598862 0x2de629d8a9696b7 0x30fa5c0c6370be5) (w 0x2e0e3208389091a 0x2e4e2b486850e51 0x18fc5cac4890c35 0x2e963108672972f)))) (q (q (q (w 0x24ce29881b11265 0x5f25d8c0eb0321 0x1c40c84bb58236 0x15a4343872a97b3) (w 0x2f7e09884f88d0f 0x7125f6c6210c85 0x1fe25f9c02d0152 0x13542564bf58282)) (q (w 0xd4c2988ae897f3 0x2fee22c8b1895d3 0x2142601c2e9109d 0xd3432c4c2386a6) (w 0x12b423f89049853 0x213a55dcabb076e 0xba44a24c2b8c02 0x4d43404c41898e))) (q (q (w 0xa7432b46818266 0x310e1a78381053b 0x311e1a18a6d1861 0x31262a7854b0749) (w 0x6443ec4c598ae2 0xa8419c4c5b91ee 0x6cc4b94c5d866e 0x1eec41d8c5b0682)) (q (w 0x1fe40a48153014a 0x187431181f51346 0x1084212884504a2 0xcdc22c895092e7) (w 0x9e43dd883b0bf6 0xacc1a98c310c02 0x48c571848910a2 0x31619d8671018a))))) (q (q (q (q (w 0x316e42480090ff1 0x306441d8bcb0f75 0x25cc28983370a32 0x126422984591086) (w 0xe9401f80c50196 0xcec21984390f3a 0xe141c182d705d2 0x1c9c37789910e8e)) (q (w 0x10942f7856d0e62 0x188c42086711092 0x20f4131877f0376 0x95c62d884504c2) (w 0x1eea062c251040a 0x153c2a689739846 0x308e30085f69797 0x24142be824d0b35))) (q (q (w 0x212442585df1042 0x317e1e783db0736 0x318642685db1095 0x318e014824d1735) (w 0x31a6210857d0b36 0x15f42108c630b3d 0x18cc16b811c98d7 0x2940c186a911ca)) (q (w 0x11fc4f485130252 0x13c45b484870916 0x31ac338862309d6 0x1742588845034a) (w 0x1dfc3fc89430fb2 0xfc2d2884f0b42 0x176c4268c690b52 0x108403c807318be)))) (q (q (q (w 0x16a642585df1042 0x317c4248b6513c5 0x147c5f245a98b52 0x148458c4be58c02) (w 0x2f965f2885098d3 0x1d9a635c00718b5 0x1742104c7198ee 0x31f6631842098f7)) (q (w 0x31fe3ce8b031089 0x320622c8aeb09f9 0x472641c5dd1041 0x321601f8c5b054e) (w 0x12640f681f50196 0x21042be84590b36 0x2fac30e862309e2 0x2b8c33585eb0b9a))) (q (q (w 0x122c2ef8821119e 0x317c21983a50912 0x15b439389911092 0x12c4220877f034a) (w 0x16a4212843d108a 0x321e42585db109a 0x19c42be85f10b2d 0x212c2ed884d190e)) (q (w 0x18043164c878b52 0x165c2d085a5109e 0x212c2ed884d0afa 0x16fe2df831e9913) (w 0x23946438c8910a1 0x694212856d0e56 0x10f442284410efe 0x212c2d485db109a)))))) (q (q (q (q (q (w 0x16d42fb4c8b8962 0x210430084590ca6 0x322c30e8623109e 0x269c64388510a3e) (w 0x15b439387290e8e 0x211421284b1034a 0x2134220877f087a 0x321e42585a90bb6)) (q (w 0x321c3ec83ed15a1 0x10cc2ef882109ea 0x16a442585db109a 0x3f407b87f8990f) (w 0x64a645c623095e 0x1fe2646c14f01c6 0x2faa486cc8d121a 0x13c45f5c5a50c3a))) (q (q (w 0x177c4a18c8b121a 0x10cc1d2847f087a 0x317c2d485db109a 0x212c64388431092) (w 0x21442f58c7489e3 0x23942be8c890b2e 0x1f640d2856d0e56 0x12c4220877f09e2)) (q (w 0x210c212843d108a 0x317c21983a5190e 0x16a442585db109a 0x92406244f19092) (w 0x10542f8859b03ea 0x13c4338850f0afa 0x10f42ef88210962 0x321c4218beb109e)))) (q (q (q (w 0x317c21983a508fe 0x233c42585db109a 0x11a2062c8490b52 0x2644500441588fe) (w 0x15b42d4c72709e3 0x17ae130883d0376 0x212a486c7131401 0x11644eb4beb8bbe)) (q (w 0x30343ce49d79402 0x212455b8b031082 0x303606283a70962 0x195263ac2e90c61) (w 0x2eb44264c878b72 0x2aa2644c84b0bb6 0x164c5324aa9890e 0x2aa46444c8b8eca))) (q (q (w 0x322a647cc5f1092 0x2dc42b44c8b8c8e 0x32125b8c8510a62 0x19ac2e6825d04c6) (w 0x309c4278b7115c6 0x1eec39a819b0f3a 0x53c0a489970fb2 0x12c464585130252)) (q (w 0x21342ef8821074e 0x1fe41da88410bb6 0x323c422884b0772 0x122c06284130832) (w 0xfac1d2847f0912 0x2a12571c84918be 0x11fc5718a858c96 0x317c42483eb074a))))) (q (q (q (q (w 0x2b8e06283b90ff2 0x143e28a80ad0a1d 0x107c5b8cc630b31 0xe9427584330b4a) (w 0x176c4268c5f1092 0x15f43388c8f076a 0xee43fc8ae30a1e 0x213a642c0c51096)) (q (w 0x15a461387290d0a 0x66c298834d0f3a 0x5243ec87bb0e6a 0x11fc2888129029e) (w 0x214441d8c85073e 0x2b8c28786470c96 0x21041d384b11092 0x3141dc87f9076a))) (q (q (w 0x13aa342cc8f108a 0x121c467853f16fa 0x317c4248c8f0d0a 0x212c1da85db109a) (w 0x2f2c5284685818a 0x65c0c1883d0d4a 0x1743bf8261025a 0x153c20f88df0f76)) (q (w 0x2ac43ec8b6d09d6 0x233c1d2840b07fe 0x208462f8849090e 0xed42ed884d0bbe) (w 0x1a1442180c51096 0x13c627886e689d7 0x21241cf8c0916d1 0x212c1da85db109a)))) (q (q (q (w 0x2c1239ac4eb018a 0x2c0c38a879d0dde 0x2ac43ec8849181a 0x177c410868507da) (w 0x13c41c14a519096 0xed442083a70962 0x13c63428843018a 0x19c420f857d16e1)) (q (w 0x95c2f68a330cd6 0x122434283ed09d6 0x21344248c5f074a 0x212c2ef88210bb6) (w 0x2b8c3378be495c7 0x294427888450676 0x13ac34288430962 0x212462f83a50912))) (q (q (w 0x176c4268261107a 0x13c642585df1042 0x13c40cf81a718fd 0x2ac43ec8261107a) (w 0x2084424873507da 0x212c2ed884d0bbe 0x1dfa278c84f0d0a 0x10f422088450bd6)) (q (w 0x20841d384b1084a 0x21042ed884d0bbe 0x210c062884b076a 0xa9c57145eb8d0a) (w 0x18742e5860f0c7e 0xee412e8c5b16da 0x13c42d28257018a 0x21342ef88210bd6)))))))) (q (q (q (q (q (q (q (w 0x5ea39ac84b0bb6 0x2e441d87bb028e 0x13b4625833b06a6 0x317c2b0851f129a) (w 0x1a1442187f9076a 0xee412e8c5b09d6 0xe7c4288257018a 0x2ac43ec81a3081e)) (q (w 0x2db439a87650802 0x98441e82630efe 0x20842f584f10b4a 0x212c2ed884d0bbe) (w 0x1a1606889e489d7 0x139c20f879d00ba 0x1f640d184eb108a 0x1cd43b284011562))) (q (q (w 0x984131883d0efe 0x17ac27885a516da 0x208442683b51082 0x12c442585df0bb6) (w 0x1662062c0c5074e 0xd0c3fa44eb83da 0x17ae0a1818e89e3 0x19c4243847f0a25)) (q (w 0x208603d84208e6b 0x13da4f2c47f166d 0x12524a9c56912a6 0x1fe2528c4fd13aa) (w 0x21246354ae3829a 0x2dc621f8574966f 0xda45bec2ff0711 0x97c641884c9797)))) (q (q (q (w 0x3036062857697cb 0x107c21083ff157d 0x316e5a78b02957f 0x317e30e86231345) (w 0x92635c3690711 0x2cda012c08b041a 0x5f263fc36d06d2 0x1fe2641c179013e)) (q (w 0x2ac1994c8580da 0x8ec02c4c8b866e 0x20ca647c17502ee 0x2cda648c7271322) (w 0x60a649c2ff060a 0xeb41d24c95825a 0x167a4b8c971192f 0x6c43da4c998afa))) (q (q (w 0x191c29f85129937 0x327e1a987b4993b 0x106a650c27f0bf1 0x28a415f4ca38872) (w 0x190c2ff82d70bee 0x2fcc2564ca58c7a 0x79453144a7894e 0x298e2cb859f0b42)) (q (w 0x329e05380270391 0xe12536ca6d0705 0x23cc25649819302 0x32a607e895c91e7) (w 0x314a655c0a70391 0x314e28b85150902 0x2b4450dca1b0841 0x248e4918420995b))))) (q (q (q (q (w 0xb4a4e7c0f7139d 0x10142884caf83e6 0x71c0e282509963 0x260616e89809967) (w 0x165c2cf820903f1 0xaee13f82ba83f3 0xe0a65ac1b90f4d 0x63265bc341035e)) (q (w 0x3dc3cc4cb981ee 0xed42cf4cbb8f4a 0x107c1e68c52997b 0xec41d24c538846) (w 0x143459c89408763 0x14360c78191029e 0x12ba59cc3b503f1 0x9fc2fd48f391e6))) (q (q (w 0x330650188bc997f 0x306a661c40508a1 0x2c42662c5890b16 0x248e1da8aa71246) (w 0x29061c885811481 0x167a553c665187d 0xcda61fc0290056 0x246c5ed4cc78c96)) (q (w 0x3d44a0491b8732 0x12042354bdb81f6 0x31d2665c5151993 0x332c28b4c758982) (w 0xb3c07d8caa9997 0x28dc32a4ccd85a6 0x3346074895c999f 0x10821d7c3af1515)))) (q (q (q (w 0x2a2e21c876507a2 0x25da669c5a50b31 0x335e2bb8cd58a96 0x15d266cc0770eb5) (w 0xeb44b64cdb8b86 0x337e1dc8c9899bb 0xa42670c3ff07d9 0x16bc2f94ce38542)) (q (w 0x339e06f849899cb 0x1e0a674c3530f8d 0x33ae43787dd034a 0x632676cb21173d) (w 0x4ac3e64cef8286 0x15a2678c8630fda 0x37c57e4cf38a62 0x2dfe3248b7e99eb))) (q (q (w 0x33de12c8253000d 0x33e642f80070ff9 0x33ee0a8864b0671 0x33f607480750321) (w 0x33e267fc14f1375 0xa3c1984cf98012 0x140e2818acc9a03 0x243f480070dc9)) (q (w 0x123430c4acd8fd2 0x18ba681c66d0cd2 0x244004ccf999e 0x21cc1108d05800e) (w 0x34164398d049a0f 0x752684c0751001 0x18045c34d0b80ea 0x1b163628630970f)))))) (q (q (q (q (q (w 0xc3a686c14d1001 0x81e103829f0586 0x30e2161c2a70665 0x2a4c30c4d0f86ca) (w 0xde01b811e9527 0x34461108235066d 0x185a161c29f0585 0x14843e84a939526)) (q (w 0x5344ae4d138a3e 0x6b43cd4d1590b6 0x11fc27947b98f72 0x34662be85989a2f) (w 0x5f268dc1411971 0x34762a785750812 0x2a65cc14d1971 0x64a68fc07500de))) (q (q (w 0xb52690c0fd00ea 0x306a691c62703e2 0xe92692cb350c76 0x5446634d2788c2) (w 0x1f1429888a6998f 0x19c44794d139a26 0x15cc56b855e91e7 0x63c65383349a53)) (q (w 0xcc40538d00994f 0x1c4638888329a57 0xe2239dc6b90e75 0x102c2eb4d2d86ae) (w 0x34c633586691a5f 0xcc2699c20d0239 0x96400483570512 0x16269ac24b04a6)))) (q (q (q (w 0x10360b98177081a 0x157a69bc57d0b35 0x283a2afc3990736 0x157c5704a0f9a26) (w 0x28564c88a149a27 0x3462697cd2f0cd5 0x112c1d24d198ce2 0x95c5664d39888a)) (q (w 0x14fc2ac4d3b84ba 0x12345ea840512da 0x34fe01d811e9a7b 0x304e1cd84431825) (w 0x34f63348d3d0cd9 0x192430783610cd1 0x6e454885689a83 0xb5c18087970fba))) (q (q (w 0x18f431f84b1184e 0x146430787e90c3a 0x25b427189489a87 0x17b46a187e51a8b) (w 0x1fa461b8d410816 0x82c3214c378c92 0x198c2f94d418b62 0x3504467820b0c7e)) (q (w 0x198e30e85b10fd2 0x1f5a6a3c4430ae1 0x35263f58d3b0bbe 0x18746a04c37986e) (w 0xd040988a3c9a83 0x352e3078b52947b 0x1f926a0cd41159a 0x1fa42e58abd1a86))))) (q (q (q (q (w 0x350e3f488cf0be6 0x35046a186631599 0x177c3f546638b4a 0x18fa6a6c7d71a87) (w 0x199c3378671054e 0x9fc67646678c1e 0x1f6416b845901a6 0x191c619863f0fc6)) (q (w 0x33b630787db0ce2 0x33b433582a715ed 0x2af43f087970fca 0x199c2e584d7184e) (w 0x16943318d490c1e 0x198e3f48c371a82 0x34a2226c44d0749 0x144a61bc573091a))) (q (q (w 0x16ca676c14b0c96 0x350631d821307b6 0x16626a4c51f0fc5 0x130440d4d4f8b5a) (w 0x3546039841e9037 0xdd43374d53887e 0xbe41674d5597aa 0x35661eb85b29aaf)) (q (w 0x1ea26adc2f917d9 0x22ba6aec4b90982 0x35766ae87b10976 0x357e44784c70f49) (w 0x2b5c2b983d71045 0x53c0e248238aee 0x358e22c84fc9ac3 0x357e6ae8d5f1131)))) (q (q (q (w 0x1eb26b2c9bf1281 0xa426b3c8ab0976 0x35a616982cf014e 0x35ae1b683691599) (w 0x35b61cc8b031291 0x35be13682671599 0xb3a6b8c2350cdd 0x35ce3388d69064a)) (q (w 0x11644198baf0bf9 0x2a2e1cc8a8a975f 0xcd26bac195189d 0x1b0c3834d779956) (w 0x1c1e1848b2c8d87 0x1f926bcc3d3007d 0x244e48987790376 0x35ee1368267166d))) (q (q (w 0x35f6132826b166d 0x25da492c53d1249 0x15da6bfc5750996 0x184c1d24d81956e) (w 0xd040d989469b07 0x36162688aa8928f 0x361e07180e90ff1 0x27922bfc2390afd)) (q (w 0x123455349e5893e 0x140e0568502954f 0x30ca60dc6231835 0x18745564c338c42) (w 0x2f6e07f8bda955b 0x33aa649c2f71925 0x189462f49139226 0x33ae0758d8698bf))))))) (q (q (q (q (q (q (w 0x1dea633c61d18cd 0x10e4672477b8012 0x2dbe3108b6e8873 0x348a672c0e91745) (w 0xf544154d238202 0x70e0e18a409057 0x1d0a520c6231a49 0x146104743873e)) (q (w 0x30ee25d8c3a9843 0x208a55fc487157d 0x6cc57448238b16 0x34960ef8d5495d3) (w 0x41e08380050215 0x32f2085c62316d5 0x192c4794b6b8c46 0x30863128c2091e7))) (q (q (w 0x310259cc6231671 0x1ec6564c418372 0x32f611985d6995b 0x1a633d868f00d1) (w 0x1f42347c50707d9 0x33e26aac8b10336 0x9c5e34cf990be 0x361e1a98a22978f)) (q (w 0x64250aca151401 0x5042064d89805a 0x2fea206c369017a 0x2dba6c5c5210262) (w 0x3d457a4b6f957a 0xbd41778b769b1b 0x24ce30089329b1f 0xb3237ac2a10de9)))) (q (q (q (w 0x3646002802719c6 0x338a6c9c14113cd 0x338e16982cf014e 0x107c1d383e314a1) (w 0x365e0d687be9b2b 0x36662cc8b2b0b65 0xbae35786d305d5 0x279a369cd8d0011)) (q (w 0x24ca603c0f5180e 0x7bc6b44933869a 0x366e1c386689b1b 0xeba6b9c2051ae5) (w 0x1edc63b43af80ee 0x33340f881c48f6f 0x367e50789d69b3b 0x368607a80fb1965))) (q (q (w 0x6426d1c2af0c7d 0x1e43724da580de 0x18fc15282d09b4f 0x18946574da98c42) (w 0x36ae1a68a1c995f 0x33dc6d6c0091965 0x1c926d7c25304b2 0x36c645e80070012)) (q (w 0x223a6d9c0f50325 0x36626dac89d1066 0x180444d4db78afa 0x17cc20787649b73) (w 0x36f624184aa9b77 0x195a6dfc0a502a9 0x356a4accbb912b2 0x3cc4c14dc1972e))))) (q (q (q (q (w 0x340e3248d029b87 0x31562e68a9318a9 0x230645e86011181 0x24392860112b5) (w 0x72a460c8c1000e 0x37162c480070012 0x1dea6e3c1f31b31 0x240e24dc9850a)) (q (w 0x3736241861a9b97 0x22926e7c6011195 0xcda6e8c7cf0a4e 0x18526e9cc8b02aa) (w 0x1440b146158912 0xbc169404d809a 0x3756324866880a3 0xf3c5574a939526))) (q (q (w 0x1f926ebc4ab095e 0x13044194dd98ae2 0x19246978dd49bb7 0x2a4c39186189a5f) (w 0xb4a391cd2f0c92 0x942549c029004e 0x2941684ddd83e2 0xa2c19983310ce2)) (q (w 0x378601386e49bbf 0x260a6f1c20f1b31 0x7cc167498381f2 0x190a6f3c6251bcb) (w 0x18742d68af7172a 0x8340b84b95860e 0x1ec53241718ae6 0x19c45ab4de983e6)))) (q (q (q (w 0x19241b0833496af 0x124c07e8cba9bd7 0x3d407d87989977 0x1eac00487989bdb) (w 0x19aa6f7c7ab000e 0x1c3974df18c8e 0x322a6f9c8b50012 0x1c0e34df58442)) (q (w 0x177c3974df78012 0xb3a4fbc9f71bf3 0x4ac3e24dfb850e 0x37fe2ef8df29bfb) (w 0x3072700c6490665 0x9845bb4e038b4a 0xdbc6f985df16ef 0x1aa2702c38906d6))) (q (q (w 0x4e46fe4e078e96 0x38161368e049bfb 0x37cc13085df171d 0x381418383010b9a) (w 0x381433886351b36 0x2e3e1ae8e008c6b 0x18d417c82411c05 0x381418083071b8a)) (q (w 0x3814183830116ee 0x33c3d2463584ce 0xbbc6ff4b7781be 0x38062ef88a09b37) (w 0x3826004800712b9 0x382e0d881ad0ee9 0x313a706c05902f9 0x4e43da4c4f8272)))))) (q (q (q (q (q (w 0x4b43de4e0f8262 0x1e7406888409c23 0x37fc6c74e1396ee 0x6843c44d8f85de) (w 0x22a47044e15833a 0x9841368d8e9c13 0x9b41308c1d04ce 0xe226c7c57d0ce2)) (q (w 0x9b42ef8df306d6 0x363c7024e1784ce 0x38162ef88c49b1f 0x35d270cc0df057d) (w 0x9c0c64e1b8256 0xb740cf83809c3b 0xc6c025821e9c3f 0x176c4564e218632))) (q (q (w 0x155a712c8ab1c47 0x389e0bb817300aa 0x190a65fc459197d 0x19c427386411046) (w 0xf64041803e9047 0x15cc32e8c368107 0x1f0c2a78b02986f 0x2562714c4d51126)) (q (w 0x2b024acc3530a4e 0x1dc4174ac183ba 0x384c5cc482f92ee 0x176c44b4e2b9082) (w 0x60a717c8951c5b 0x14a437d4e3180c6 0xd3e1a783509c67 0x6321a8ccfd1281)))) (q (q (q (w 0x14a437e4ca7994e 0x14b471945298a5a 0x2d460fa8b509c67 0x378e49481f31bc5) (w 0x7a271ac2890669 0xaec00c8e21039a 0x1b644bd8a6704fe 0xb8416c8682839b)) (q (w 0x38de0a18c569c43 0x26ea71cc1471281 0x85c18f49bb8282 0x32866dc8ca09c77) (w 0x63a71ec0cb05a9 0x1ae40f44e3f80de 0x390600c867d0d73 0x1f0a721cdfb1ad1))) (q (q (w 0x1e45324e458a62 0x14b43a3809a9c8f 0x1b9c26184c50a3e 0x26e1c087f51446) (w 0x19d2261c14d1281 0x169457b4e49826a 0x393627386409c97 0x1f0a6a7c1ed1a9d)) (q (w 0x95c4024e4f8256 0x9242cc4e5184ba 0x1b040e64e5393ba 0x736025867f0d7a) (w 0x354a35ec43f0aed 0x304c21e86bd19b6 0x69c0d1888f0f0a 0x316c35e46c19126))))) (q (q (q (q (w 0x15cc2a58d3898b7 0x316c3e14e558aee 0x181422e4e578f0a 0x1a042fc85fd0e16) (w 0x35406d85bd0272 0x1d1c53383190636 0xe04373897b0db2 0x266a22ec27f0686)) (q (w 0x1b0422e870b971a 0x200c43e85db112e 0x2254420886b0c9e 0x223a360c7e110ae) (w 0x69c0d181991cae 0x395e0cf87a51126 0x200c43e845d1129 0x21ac3f08e571082))) (q (q (w 0xfac126841e88bb 0x190c2cc8c270866 0x15f42ed889713ba 0x193c44988950c9a) (w 0x1e944cd82d70ce2 0x21ac42b845d05ba 0x63a22ec6c11082 0x4a44e246c18252)) (q (w 0x1b64533831b0196 0x24fa72cc27f12f6 0x10945584e5b8252 0x1cb4589856b07c6) (w 0x396c18d86df0e3e 0x732589c88d0a3e 0xc6c18c80950032 0x25ec36c8a670576)))) (q (q (q (w 0x6613f83810dce 0x2560f4873b0b45 0x32820e6c6e91231 0x1b6c3a483190b7a) (w 0x293c13f82df039a 0x193c42088950ce6 0x1f0a0e6c86b0686 0x6d40d787a51376)) (q (w 0x1bc03a87851282 0x246607189c28e77 0xb024e1c9c714cd 0x73442b49c783ca) (w 0x32861a887a4839b 0x6440c780a5036a 0x39643734e5d8e76 0x397e1a18e598702))) (q (q (w 0x1432589c3431625 0x208c4478b1300f6 0xb5c4cd82dd0f4a 0x210413f886b1cbe) (w 0x299c16e8ca08a1b 0x29418d86dd0d9a 0x6440c780cb0252 0x73413f850d0e76)) (q (w 0x2104435834308ba 0xdb440241cd90ae 0x14365818a9488bb 0x38ba36ec5db1129) (w 0x14e4632482384c2 0xda422e4a95873e 0x73641181cc88bb 0x2722589c957030d)))))))))) (w 0x387a4e4c1e50196 0x1e9470982dd14fa 0xa7d9082 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(3,1026919682631073927),(4,1026919682631073939),(5,80274013601808),(12,17613609744134317497585111758323073056),(13,1425454),(18,7674741834561635860620),(27,7969898747490334834823),(38,703177750375228977241928114187),(40,9076694401758298161287),(52,163421989087055435124835434502),(65,941344690694856838),(74,33853797089749560520400902),(77,1393961290849588103069511313695559298450915360),(78,65289816507438526236926088),(93,64383048328715367900954771),(98,14564114486),(108,819750800968704143),(131,963870386419859607),(133,14497276114),(184,8302007716804031750297),(224,11289668611578937106450),(225,29922832695026112912244742),(226,11208376454),(227,11476811910),(228,12013682822),(229,15234908294),(230,7896044233145682206806),(231,14905419600110310195234),(232,11342594182),(233,11611029638),(234,12147900550),(241,23757406307),(244,1324083581899038726),(252,9076816006644751515782),(259,1116998273120755879),(269,9150422825756194070571),(271,10994736874783114616842),(273,11678351531),(274,12483657899),(280,1126002723126624410),(321,13429734148749316948012),(326,102266796671155),(327,100067639189650),(328,102266662445202),(330,136902151209143),(334,14020088496554242416693),(348,9335174032858675609781),(349,1396148323836420134),(353,1126002723596443818),(373,2028399433919380983149711151349784),(423,123617277192009961460531234),(424,7895994680903921188950),(458,2150175606163349983634225616928800),(459,14794739153262386675778),(468,179225227747334),(471,132504641331335),(472,1026938926769209543),(496,65289669010057027776749704),(498,1067478470241165512),(500,1486246156249423882),(518,58337349292467098156687504),(522,981904030141407378),(538,125358554357905),(540,136905372827849),(541,3547423),(545,1085492869623087313),(548,9298244508218461757648),(550,8892357580805304320145),(558,7896075762190894997590),(595,1108004270018969767),(609,7896048724099583754326),(619,1121521666105204940),(624,135255098318983),(629,1108013066850001065),(632,37783396371375504717447200),(641,14832787611),(646,1026944424797110425),(647,1126020867820175507),(660,123315045737123898500644930),(665,2515266406971510306941989988876316),(671,1139536064883155144),(685,1135030266232520860),(686,12987016787981636993041),(687,1135028616763613340),(690,27808651550416138681237526),(691,136902151209113),(702,227),(703,1941713),(706,1621353595046060072),(721,1621357445551554600),(724,1589820702147141702),(729,1117024664621220008),(735,11585037204685372932122),(737,1026942225639629000),(738,16980582619),(740,1108003720128569491),(743,135255500832903),(745,138554573168844),(746,138554573168812),(747,131957301805228),(748,1126034609567867050),(752,222108865871918),(755,4612231016111217016920),(757,102815008792718),(773,13724936103172250435636),(778,138555110105305),(779,138555110105268),(780,136355885252788),(781,138554908508340),(794,139104932995265),(802,1031448022679232632),(817,9335174030106943537182),(819,9335174027362191507637),(826,14351864145614343323654),(827,120407194837134),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,14942159955973048975366),(832,123615100291544634567647238),(833,15089887040847405711394),(834,26599578080260235488075790),(835,37783396411922746716913696),(836,3514655),(837,3547451),(838,1860019085455581206),(839,121509726740635),(842,3350805),(844,3514649),(845,3547417),(847,3416349),(848,3514653),(849,3547421),(850,3383583),(853,188570606698528),(854,86441553801713007995387935),(855,14499591230488700059682),(856,14647165183078376472610),(857,14499591248083033849922),(858,3187043),(859,188574029463602),(860,1751925546499235846),(862,15101264017),(863,2150183021712667094620374800023562),(864,10671472667),(865,2711851),(866,36574286124867380446691360),(868,1445687919737495574),(870,3449143),(872,3547447),(873,609135414889351201539526746259),(875,3350841),(876,3383611),(877,3416379),(878,14362222678),(880,13872496542762679066649),(882,86871217586206),(887,3547457),(888,9335178535360402260177),(889,2028448957264014187361744988487686),(890,851281496925184150),(891,3285347),(892,3318091),(893,14942313105852063088706),(894,15052993570294320398402),(895,3318105),(897,10671570967),(898,131951194325104),(899,1121502422637977753),(900,534854176828931903333271257224),(901,9224335912740363878457),(902,9150593972441799458873),(904,29319845736440270485192726),(905,3514711),(907,85771705958428),(908,3383643),(909,2842911),(911,3514715),(913,76473708756653132450529452),(914,136349240836216),(918,3514721),(919,9798991978),(921,9334921798841869369497),(922,1112509519048122522),(925,64683988425959420795035681),(929,15101173958),(930,9113533846158822236303),(931,3383667),(932,3416435),(933,3449203),(938,981904029738696905),(941,13959807111),(942,3039547),(945,1292566082363998234),(946,1135039612819472588),(948,1715919842378825750),(949,11585118278274758623261),(953,1116998273120780461),(957,1026919683100868776),(958,3394610784962370650134),(972,83572682702872),(987,15238024029155564912727),(988,6420169582762187407393),(1002,11806208973589243494429),(1017,1135039612819472587),(1018,37783396371375504784556064),(1020,100065357119542),(1022,102264380375098),(1024,105562915258432),(1026,963869287847886934),(1028,119856566419546),(1029,1008912431483453486),(1031,15369126022),(1033,1126015917870137491),(1035,27808651527870649867649038),(1037,4464634531228745654297),(1039,1135006073687965820),(1040,114362498277535),(1041,117660697616470),(1045,14631510217),(1047,8412728724089436627079),(1048,1139547610225058000),(1049,1540281106246066198),(1050,27506309415020548453507086),(1051,65894427130827613953769618),(1052,139103322202320),(1120,9298276004824792498293),(1127,125359158403281),(1128,13557637262),(1129,2629919),(1130,1445673074652561430),(1131,11548112178695171801122),(1132,157784281153568),(1133,9150666047626010296409),(1134,10551947470165694996502),(1135,112713499271313),(1136,238048629948448),(1137,2398328948755641057294),(1138,3449209),(1139,3088705),(1140,4464634540573453647904),(1141,8264979067335235330075),(1142,1026940026482163865),(1143,26599578134303431016497166),(1144,207262304370720),(1145,9261233907786281304210),(1146,36574286124865180886564896),(1147,12986944725439260139551),(1148,2892063),(1149,3088695),(1150,4464634531777360625696),(1151,74962477695180543993905350),(1152,1108004270019051655),(1153,1026940026280878283),(1154,1026940026280788110),(1155,708131022280062442320593084447),(1156,8855139778499468304443),(1157,13959225359),(1158,1932094273827299398),(1159,12987016787981636935697),(1160,10551947470165694996494),(1161,1008911880251637793),(1162,109411071344656),(1163,11437526296992653131814),(1164,716158662683549838),(1165,1108005369530622102),(1166,10551974489564368805902),(1167,2629947),(1168,8154325639884241059904),(1169,1108010867088343182),(1170,9224398981279572533402),(1171,12876277769596593307714),(1172,1108013066850066607),(1173,68311392898444385069744174),(1174,2398346963154150539278),(1175,86441553801710807428620317),(1176,123709018415257),(1177,37783396411920545747279889),(1178,16175079640),(1179,1139513522008596634),(1180,2048215),(1181,118208171557017),(1182,118208171548814),(1183,11745353882),(1184,117657543163990),(1185,819742552952848430),(1186,29319845722916825407619104),(1187,3579082725450198769693),(1188,132506252411081),(1189,29319845686869884500394006),(1190,616566981956874076480680198176),(1191,4612231004014441136157),(1192,707150362641645626),(1193,29319845736440270149992480),(1194,2842939),(1195,2580767),(1196,37783211917454912755327005),(1197,138548264091772),(1198,123155101302880),(1199,6862904954082770862138),(1200,1135011022429913244),(1201,1026944424931451089),(1202,139103523578072),(1203,14430109898),(1204,16926990841650492131713038),(1205,139103523578009),(1206,1139536065151606984),(1207,1139548159443738797),(1208,9335079442422825541786),(1209,9297978754048064987190),(1210,136905372655821),(1211,125359426797777),(1212,954875284611547270),(1213,3383607),(1214,36574286084320138514333728),(1215,2629943),(1216,2398324448454615703574),(1217,968375087236792467),(1218,2810167),(1219,1292563883072208918),(1220,139105000005852),(1221,3449175),(1222,2810143),(1223,26599578080272879938953242),(1224,3383639),(1225,3088727),(1226,2547999),(1227,7896026205551691227270),(1228,7121267458605139001480),(1229,9150548936445525671993),(1230,1107986125593895062),(1231,136355885293748),(1232,1396148323769171990),(1233,9150593984536427307062),(1234,981904030208016530),(1235,3416445),(1236,1013409981985161270),(1237,7121285487298574753916),(1238,1121520015226888345),(1239,14315123807345938333762),(1240,136904366031017),(1241,139105000005820),(1242,9334975834338937225364),(1243,16980558011),(1244,9113682484737734762638),(1245,87421711753363),(1246,102815008759955),(1247,968374535266123910),(1248,132506453704913),(1249,18136064262251954405851158),(1250,96217939001494),(1251,1396207697397170198),(1252,50478224155869445255217178),(1253,1414163272303042586),(1254,16980558043),(1255,120410952949907),(1256,120408805466259),(1257,3416411),(1258,2842967),(1259,3394610785512998879258),(1260,74962477695180543994044614),(1261,1558296054712688666),(1262,1121524414682103894),(1263,123708816875679),(1264,7674737343057508827270),(1265,8412728724089906725062),(1266,119861331779735),(1267,100615985512595),(1268,119860727742662),(1269,8301904128513366237320),(1270,16107421726),(1271,100617059385486),(1272,1134992872366907451),(1273,9261130318940826394688),(1274,12482723887),(1275,11678138502),(1276,121508115734677),(1277,1819479540909793286),(1278,8265123215508995563547),(1279,132505648308360),(1280,1540281106246066246),(1281,136905708314808),(1282,1966254),(1283,1425521),(1284,4612231002365173891104),(1285,15033172015),(1286,15033811040),(1287,1135030266030686301),(1288,1139544861244612796),(1289,1080987070167130256),(1290,37783396384898949862441016),(1291,94905289007684416478355482),(1292,8892393620598580404390),(1293,119860392149134),(1294,1711436585998450748),(1295,37783396389389903294038048),(1296,1715907196183052320),(1297,37783211921949166198521888),(1298,309520072027714081350872203293),(1299,227808473500905415388657041430),(1300,3039543),(1301,9298010295746184970396),(1302,1855549573910167608),(1303,12765561280205473407007),(1304,13288718417),(1305,138554371571884),(1306,1126002723596443802),(1307,3121529),(1308,1445688469694595098),(1309,19647258443769736931311642),(1310,27505460738705563997962269),(1311,9076811512942943707286),(1312,1121520566459113619),(1313,1693481561117065272),(1314,1693419986251063352),(1315,3121467),(1316,1135043456143368222),(1317,6789090952341408063631),(1318,977373487780929670),(1319,16576872534),(1320,27506309415048039130251290),(1321,1116998267818156087),(1322,1860017436120989718),(1323,114359343890567),(1324,1666400589724663858),(1325,13651153631024446398519),(1326,1414163272303042602),(1327,8265127720761850642528),(1328,1400686011545747512),(1329,609134810942670958924904456214),(1330,102266326794382),(1331,1396148323836420118),(1332,37781330205429911982964758),(1333,1116976274834137143),(1334,2398346977998295793690),(1335,136903694557337),(1336,9298280541963282972876),(1337,10671538311),(1338,1441218405574565920),(1339,96216797241383),(1340,7084261359569871495198),(1341,1112512261316673590),(1342,529893348547132766998086696991),(1343,68916704763853643288092819),(1344,125359426863316),(1345,1139548157295632477),(1346,990912328639144083),(1347,1139548160517701813),(1348,134704537428114),(1349,138554639982734),(1350,136904365760681),(1351,132506990543049),(1352,194068164837408),(1353,1107986675684991111),(1354,1126023616599343309),(1355,132506252443864),(1356,72846340947973834312122568),(1357,10671562887),(1358,9335178535359059861691),(1359,9150449786876590481433),(1360,74357350635025433552846998),(1361,1108009217821319318),(1362,9335115471767989592245),(1363,16443482301),(1364,8412728729038447386824),(1365,7084252354570109820987),(1366,16711958729),(1367,1026942225639637192),(1368,114362766712991),(1369,1080969475833266320),(1370,1103507267595632840),(1371,1026944424662982860),(1372,864795044787683484),(1373,9076825023187707347079),(1374,1121521666642092236),(1375,1026942225639669902),(1376,1116998273120706712),(1377,9298280541963283046616),(1378,1026944424931451080),(1379,16510574779),(1380,6789090952341408063623),(1381,13872496542762007986201),(1382,810742502202261534),(1383,1121531561642492073),(1384,111063963394207),(1385,132506252296390),(1386,9150454358654328406168),(1387,15101264077),(1388,1117016417008984216),(1389,87421577486478),(1390,10671513742),(1391,12953518253),(1392,15101296841),(1393,6899902026121131114550),(1394,119311374639250),(1395,8043744272225300602907),(1396,563003285641371677),(1397,32039338462675541940060166),(1398,1108003719927636118),(1399,1292586425544015904),(1400,1126020317460406426),(1401,10551929440923711389721),(1402,9076626847213997441171),(1403,136905574121656),(1404,135253957615782),(1405,9187586557925178097814),(1406,16926990841650492131688462),(1407,11806479192865420607517),(1408,29319698144468883111936022),(1409,1026944424662892697),(1410,1441218405574377497),(1411,29319698112917294823981078),(1412,29319698112917294823981070),(1413,10551803340134145040406),(1414,9335178535360402260172),(1415,5756068777307792465944),(1416,14430126230),(1417,1418650926796947470),(1418,96218677321870),(1419,7674737343058112921744),(1420,29319845736440270149648410),(1421,4280086028447740739658),(1422,900821639964467334),(1423,124806851977367),(1424,1544765462205054998),(1425,1292563883072307222),(1426,16926990841650492131721238),(1427,1108018014652391593),(1428,139101174431901),(1429,135255098466470),(1430,106115422945437),(1431,1950137255880548374),(1432,13556654151),(1433,13960298631),(1434,14497276051),(1435,819754099772031030),(1436,1017931725500956806),(1437,1950088878576943126),(1438,227808473500905415388657041433),(1439,10551929453568162258970),(1440,119861197537484),(1441,74357276771478596784210064),(1442,10588976081698453446681),(1443,29319845722928921511723030),(1444,9076748444953826705555),(1445,66498742214450520209424524),(1446,1108013066850066601),(1447,123708816728209),(1448,135255098253447),(1449,136905574195416),(1450,36574286156395326617550880),(1451,1130540411842740422),(1452,1121521666642092241),(1453,9187586561773535764649),(1454,11437373169657520209951),(1455,1697892797673570336),(1456,8265136760399987286172),(1457,14429675667),(1458,15101239504),(1459,9224241334399142174874),(1460,1117015867454570701),(1461,15168364710),(1462,136905372827856),(1463,75264635309063060177035447),(1464,15101296785),(1465,4464580488581832179744),(1466,596758433233301074223644999712),(1467,963853886832238615),(1468,1139543211977171160),(1469,9335178537559492624589),(1470,106115490029721),(1471,1139540462862344379),(1472,9187582063123053093072),(1473,76171514222277364228300984),(1474,9530122311),(1475,4612231004015582208029),(1476,27808651554922487624187926),(1477,36573400654127492019470361),(1478,2048249),(1479,1139516821147631786),(1480,1292583676697788442),(1481,37783396411922746716946464),(1482,1135044008248508585),(1483,76171514222283411609288884),(1484,17833722122367609568706582),(1485,100067236438150),(1486,4612231004014441111569),(1487,12618009843415447429145),(1488,2048183),(1489,87421241925767),(1490,16779255991),(1491,931024605758134528723592339478),(1492,10551929440373620023313),(1493,1855549571292463129),(1494,16175079644),(1495,3615971714397513334806),(1496,100615985504398),(1497,8855306451275415355536),(1498,66498926812511039862808716),(1499,626473226929687871399392805064),(1500,12765709898993713274909),(1501,9335178537559157080276),(1502,3039579),(1503,106115490046105),(1504,869297544701911193),(1505,66498742345067553988214924),(1506,594279228055603321694535753872),(1507,1108003719927160967),(1508,132506990542953),(1509,106115020071065),(1510,900812294048522374),(1511,135255097679911),(1512,113652309244507547402698824),(1513,9076770979996205572249),(1514,1139536064882999453),(1515,9335178537559157080281),(1516,10671538321),(1517,100615985487958),(1518,9076779987745552105670),(1519,12765561280206010277917),(1520,1108018014652539078),(1521,132506319511753),(1522,1080970025656000566),(1523,14757656497436332810258),(1524,1666526483470696498),(1525,12214255663),(1526,1121523865061097655),(1527,1121531563521802441),(1528,132506990485703),(1529,14161338519),(1530,6715331001493094449206),(1531,11437508292489815449622),(1532,9076811512392046551190),(1533,29319845736440270485192730),(1534,132506990739537),(1535,118761685434503),(1536,9224214310052061986962),(1537,9150404751430072582169),(1538,9224362949183683592394),(1539,1107986675685122195),(1540,1085492869623152852),(1541,9298244499970782232777),(1542,123709018259510),(1543,1085492869623152855),(1544,119861264703689),(1545,1135039612551176393),(1546,203423812059186),(1547,203421664428114),(1548,1026942225773822109),(1549,15571108055),(1550,9076843043635678527656),(1551,9076635854412245549202),(1552,102266863607943),(1553,1666400589724794962),(1554,118761685704839),(1555,1121521666105114777),(1556,14020088505352482938909),(1557,1116992771535577142),(1558,11806479192865622130720),(1559,12987052816778589241376),(1560,1441220604597854240),(1561,1139547610493149365),(1562,9335178535359059812533),(1563,9261369030620590309532),(1564,9224218816401273946282),(1565,3579060207452397232153),(1566,9076640358011872919699),(1567,135255097991303),(1568,4464548965583463874585),(1569,114859759342597481028821024),(1570,9224218816399394660499),(1571,4611978784841578840090),(1572,1026944424931295389),(1573,616566981956874076480680189984),(1574,138554640113865),(1575,86441553675610017862246425),(1576,1126030213669077197),(1577,9224398977979896774798),(1578,76473782579687361432944813),(1579,10671571089),(1580,8412728726288929980573),(1581,1026944420635943057),(1582,1126002723327918234),(1583,135804719145014),(1584,16107618358),(1585,12215181455),(1587,136905372745943),(1588,29319808829438021958082586),(1589,106115221594269),(1590,1126020867820273869),(1591,12619041168280206852168),(1592,14057355783472813899863),(1593,10551929453568162258958),(1594,13872496542762008059929),(1595,15237947404190225203287),(1596,8117553796212673691791),(1597,13960265743),(1598,114362498334887),(1599,7121294492848293650486),(1600,57491260978446982670728657867993333766),(1601,990895282651816076),(1602,819735406262214710),(1603,14020088509751536091179),(1604,123709823565878),(1605,1126003273486385299),(1606,986375739837407374),(1607,8117486213078185050256),(1608,1589820702147141654),(1609,869296444452053046),(1610,10551947455322220896270),(1611,125358554316999),(1612,16510402726),(1613,5829873742162616893457),(1614,9335079442422691332250),(1615,5829873757557927419934),(1617,132504708784326),(1618,5050929127934261315144297748938774),(1619,1126003273486295194),(1620,8265109706363072823392),(1621,12013723782),(1622,119860056416415),(1623,101167352111254),(1624,8080619775119255486618),(1625,96217066487942),(1626,8043465016613079097377),(1627,1441187618846122001),(1628,118210050646163),(1629,968361341260849176),(1630,131957301805227),(1631,13651113082135461191735),(1632,135255299653752),(1633,8855446083207178027152),(1634,16510656727),(1635,986391685037899935),(1636,121510397894802),(1637,9224358442834471370898),(1638,1107986675685179551),(1639,37783396497499936803749944),(1640,8264857501485405192288),(1641,1121531563320557734),(1642,1026944424931369117),(1643,1026944424931426461),(1644,13959946375),(1645,8412728726838685819080),(1646,1139536065151606983),(1647,16510140551),(1648,14832845003),(1649,9076649366861603332262),(1650,87421443252359),(1651,12617969311018801094687),(1652,8264843975289668640829),(1653,87421443301430),(1654,990912328639144093),(1655,102815008792726),(1656,8855274911783164182555),(1657,12987070831177165439005),(1658,26296202859679909463449614),(1659,1026926829993582727),(1660,837768498281513018),(1661,986391134678106271),(1662,96217938993287),(1663,120407194804371),(1664,56826413423925238221193362),(1665,9335169523759611076788),(1666,864790096045736000),(1667,58035339234529919429312576),(1668,7084337941660231131200),(1669,815247750492995727),(1670,7084391984856363483200),(1671,76473782304935348033396906),(1672,1126002722925289626),(1673,1135030815786868892),(1674,8264857502583775559738),(1675,9150593986187641815192),(1676,16846225574),(1677,118208171581587),(1678,1013422628717961364),(1679,788217355763310608),(1680,968370137823658119),(1681,968374537145409671),(1682,9335151509361906786461),(1683,8412683687543608770707),(1684,9298172442927037055132),(1685,56826413423925238221193367),(1686,106115422945461),(1687,9335151511560124850348),(1688,9335178535360401997996),(1689,828755250437603476),(1690,68915893003515662766858383),(1691,15570878630),(1692,1026944424327389329),(1693,1085466477988134942),(1694,76473782525637020488368316),(1695,7969898747490334834833),(1696,131957033476281),(1697,10603585566),(1698,9335174030110702182621),(1699,8892357587952868196564),(1700,8043492053604476100638),(1701,1139547611097399477),(1702,11678236702),(1703,1121531562313506985),(1704,114362766712977),(1705,123708615549073),(1706,9298167905236373741599),(1707,9187586540330844307622),(1708,1117024664621293736),(1709,1121523865061171383),(1710,1117015863091470423),(1711,1117015867252736089),(1712,986380138286637190),(1713,1558295504688332826),(1714,824241204979875926),(1715,1008889886528970839),(1716,9076635854963142459558),(1717,7121294485151041167390),(1718,1085492869622997145),(1719,1085473625149259806),(1720,1139544861982818477),(1721,9261116806499120087209),(1722,10551785325185745502233),(1723,9224218816399394660486),(1724,896308694488260742),(1725,1085473625283657782),(1726,869294795721416758),(1727,1026944424864325847),(1728,1026944424528707788),(1729,9335156008563756302517),(1730,8412728729038447386839),(1731,37783211921949165929889821),(1732,91819892392071),(1733,29319808829440772549115933),(1734,9076635854963142459561),(1735,1139548710609158337),(1736,57128607994349596349423751),(1737,100615985537171),(1738,515043205641529215043431448602),(1739,7084252339176946802713),(1740,9150693078024834056358),(1741,7121276478999808507951),(1742,9076626847213594861714),(1743,5111721883150033760222099974701082),(1744,824254949747777678),(1745,9187586561771723751605),(1746,96217938968721),(1747,788216806007496734),(1748,9187523484988258820246),(1749,14020088512499308519453),(1750,68915413334124902462111878),(1751,1026926829993582734),(1752,1116991675178483832),(1753,824246153319178382),(1754,103371422700298189270614038),(1755,1117027963625603238),(1756,1135024761962668118),(1757,1135039612819472525),(1758,9076901584935491117206),(1759,981871590655615127),(1760,623997044508945694709155029172),(1761,968375087236792473),(1762,124806650757288),(1763,74962477695179441596391592),(1764,8412557571359201657000),(1765,8412526040113757872262),(1766,138554908500148),(1767,1135039055613829232),(1768,9150566931049000927325),(1769,75565907353110006476292252),(1770,1139544861982556347),(1771,74357350617011035043365014),(1772,8117540284311528013854),(1773,12618117932005862875158),(1774,824254950485901447),(1775,6936818046012461760659),(1776,711651764051501086),(1777,9150693078024834179247),(1778,1107986675685277871),(1779,101167352135855),(1780,102266863739039),(1781,1139513522210095258),(1782,824246153184993304),(1783,810742502202212376),(1784,1139544860909068476),(1785,98967590600810),(1786,9224218816400804126867),(1787,1026919682631098536),(1788,9798991919),(1789,9076626847213997572243),(1790,981870484633411611),(1791,98967590600751),(1792,14630469679),(1793,75264709154586698450321576),(1794,16643981359),(1795,3039519),(1796,1008905284121591904),(1797,684626314707345437),(1798,66498447197157976588845200),(1799,711654509138894875),(1800,6862891406993494630427),(1801,963870386016215063),(1802,1008885483583037465),(1803,1139543209829400623),(1804,11437373169657520111647),(1805,10551803352778528759833),(1806,87421510344839),(1807,11806208974138932191257),(1808,123617129618052973334986786),(1809,131956428595296),(1810,16107962464),(1811,5111721883152100232445456947511441),(1812,8302030247994227081244),(1813,4340886311298111600224528226312218),(1814,131955757506646),(1815,16107880534),(1816,10551749296938616569873),(1817,122408351372412926619615298),(1818,9224218816401206624403),(1819,102815008792721),(1820,7896048723000072126550),(1821,1414224295198343194),(1822,1107986125593821207),(1823,96217939001489),(1824,247603725590029680316829155351),(1825,9076635854963142344851),(1826,7895909093815544946774),(1827,102266326794375),(1828,963137300016918435382201303046),(1829,136905574195384),(1830,9187586568371209437337),(1831,7895909072372517560347),(1832,1085485170021490774),(1833,616568496840917864449726873686),(1834,1026944424595398801),(1835,963817603619627039),(1836,433327070949559755723623555104),(1837,11745353755),(1838,64683988425928083304095761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521488,get4 s2521488 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521488 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d2632c1e5122d 0x10c45814ca181b6 0x4c1e286f29cbf 0xfe4021847d011e) (w 0x6042b4856b0cae 0x1d9c0b181610306 0x1b6435086890e5a 0x4ac298831b0dbe)) (q (w 0xa7c4024043869a 0xdcc1ba8804811f 0xf1611b817282c7 0x48408e80231499) (w 0x15c2011c2a7055a 0x1c2c00c43f992ee 0x21ac401887d0bb6 0x16f42fc40199082))) (q (q (w 0x58c33585ff112a 0x191c00c889704ba 0xc6c18c8139111a 0xe0c37386d90e8e) (w 0x210413f886b0482 0x11dc30540198fc2 0x17f43a8891702c7 0x16f433a81e50bf2)) (q (w 0x36c2f68599008e 0x244444b831f01aa 0x22342ed813911ba 0x19c432388950afa) (w 0x200c43e866b0cde 0xcf419d827f1136 0x1d1c36c897b0d4a 0x299c0ff8e4088ef)))) (q (q (q (w 0x22644cd862f122e 0x210413f88031122 0x182e435833d067e 0x293c2cc86dd13b9) (w 0x1a86314857b03ca 0x4d418f80470305 0x70e06a80db0386 0x1a8415d82c105b6)) (q (w 0x11dc2ff85f90c16 0x25ec36c874711ca 0x9fc37386eb0d4a 0x21ac19e833f1082) (w 0x22542f68e2c88ef 0x19ac33786710c7e 0x1a840e182c08c17 0x25ec36c87470bf2))) (q (q (w 0x15720e1c27f0d4a 0x225c32187850962 0x223c12e820f04b6 0x1c2e12b8e2e8d43) (w 0x1c2c4028a4f0d41 0x17fc30781c30e4e 0x266c16f82db0c16 0x210423b838505ae)) (q (w 0xcfc19d889b0482 0x25ac0e1c86b067a 0x643f0889b1126 0x660e688571136) (w 0x1b9c23bc38310d5 0x210413f831b0db2 0x21ac3e183410256 0x663f0801910ae))))) (q (q (q (q (w 0x182e420827f10ad 0x3052350ca7d0fc1 0x191c50885130bfe 0x4a409c8749111a) (w 0x70c5338e2b0d96 0xb743f08e131136 0x1a8419d88410f4a 0x73442b801910d6)) (q (w 0xfc437940198c16 0x36c02481c388e6 0x13e42b4856b01aa 0x1cb446e8911145e) (w 0xc6c36f86890e3e 0x22341de888f0272 0x21f42a38bd50aa2 0x1f8440188931122))) (q (q (w 0x4ac51c43f18a32 0x21041f887c308ee 0x11c0e143f18fc2 0x15a42b580d501b6) (w 0x60c18f8a2f09f2 0x1b6438c872d0302 0x4e437386ed0d4a 0xc7c4aa8a2e8387)) (q (w 0x36c33a80470092 0x4e40c0818301aa 0x15a422b84c8808f 0x1a944e9872709f2) (w 0x73c37f80470d4e 0x21f416f82db0cfa 0x43c42088031122 0xe144358139077a)))) (q (q (q (w 0x22341de888f0386 0x1f0c2a38bd50aa2 0xfc419f8341067a 0x200c449889110fa) (w 0x14643f0886b1082 0x223c0e18384808f 0x2f542a8888d077a 0x224c448887d0a8e)) (q (w 0x36e16e85191006 0xd0409587631c35 0x11c3d280db0f86 0x210442b860b0032) (w 0x1f8443581cd1136 0x6643587e11cae 0x1b9c36c8e5b0635 0x21ac00c860b0706))) (q (q (w 0x38c4a0404790ae 0x396400c40db831a 0x302426e85728387 0xd4648c835087e3) (w 0x369436080cb1385 0x9fc1a887a505ba 0x11c72e878500de 0x21ac00c884110ae)) (q (w 0xd4603d8350808f 0x4a471d44578032 0x79403d89c504a2 0x9fc53382bb0196) (w 0xe14373897b0db2 0x115c42b87a505ba 0x115e420801910d6 0x34e4044848b02f9)))))) (q (q (q (q (q (w 0x223c239c5730aea 0x224c1a887a50372 0xcec22b8e5d0f0a 0x11e00c886b008e) (w 0x36c22bc1291395 0x1b6400c884119fa 0x1f0c1a083830dce 0x36e4358857008e)) (q (w 0x15cc2ba84df1a71 0x6cc3c2888f08ef 0x21ac44980db1cba 0x36e02387c30032) (w 0xb7442b83410385 0x36c3d281ab1082 0x11e02387c310d6 0x36940c780a502ad))) (q (q (w 0x11c0e6889b0a76 0x201206dc01900de 0x70e12b825d1a96 0x108462b816b0049) (w 0x225c217878500f6 0x12c46af84250386 0x1bb439685690ad6 0x223c0dc8519070a)) (q (w 0xb741a887a50aa2 0x11c42083510f4a 0x73444d886b0032 0x223457384fa804b) (w 0x29720e1c857139a 0x70c2ca8251042e 0x1ec410841f07c6 0x640e6889b1082)))) (q (q (q (w 0x11c28c8947084a 0xe0c37387190db2 0x1f0c1a0888f0366 0x664358857004a) (w 0x70e37386d91395 0x36c5738785196e 0x226c42080190a76 0x1f0c1a08047039a)) (q (w 0x664358857004a 0x1e12012c1c30705 0x330c20f404784c6 0x15fc33740db91a2) (w 0x208c00c41c38aea 0x168453082ba8033 0x1b6c4e541cd83ca 0x13762ef88948993))) (q (q (w 0x23dc2e0842516d9 0x190c2ff84b10caa 0x182e44b89dd1c96 0x64350c4dd1051) (w 0x33940a089408033 0x1f0c3d2878518ae 0x1bfe0d981b90376 0x3922385c43b1221)) (q (w 0x35465047518266 0x1d8e28f865681ab 0x153c4bb8abd0aed 0x153c55e48038a96) (w 0x1c0a411c5750aee 0x1ad40f147038252 0x251e30689c091ef 0x78c2fc81630bf9))))) (q (q (q (q (w 0x19f434186b50ea6 0x1ad657c8a8e82c7 0x15d23a9c5dd1051 0x384c3f04955889e) (w 0x284625885709387 0x2ec2517c96d0ae5 0x78a51cc7a50e76 0x38cc32a87370b6a)) (q (w 0x26c37484c5134e 0x69c1c08a230fea 0x310451c8a228137 0x6442b8343111e) (w 0x357c0dc87f4898b 0x16d644c888f0f4a 0x223c26283511c89 0x223c1a1809b0fc2))) (q (q (w 0x1a8443e889110ae 0x226c1a18db90b6a 0x32aa04dc89910ae 0x7cc65782cf01de) (w 0x1e9435080190c4a 0x226404d82d705d2 0xbcc17d88048137 0x111e223844c86a3)) (q (w 0x113613782691009 0x1bb44d3872d0c15 0x95c1c183510dd2 0x215c44d8343111e) (w 0x178c00c809b0c42 0x394c4f744c59052 0x20143698d0b0c42 0x224c12b825d06a2)))) (q (q (q (w 0x178c00c809b0c42 0x20a426287e10afa 0xd4643584dd1c5e 0x1a8403789191b39) (w 0x1f0c3d2878505fa 0x6cc0dc81bb0fc2 0x26c3108351034e 0x26e447886b0032)) (q (w 0x18cc3b08b2f14c9 0xbc416a8d5f0196 0x168412b8805053e 0x15f410581f31252) (w 0x1f8444c801905ae 0x167c1dc8caa86a3 0x7cc65782cf0afa 0x64312801906a2))) (q (q (w 0x37a400c4351912e 0x2774619435186a2 0xd4400c88971ca2 0x26e41486dd0136) (w 0xd4631282131699 0x2c9a262c0cb0245 0x124430c45b58c4a 0x137404d460b82fa)) (q (w 0x16ac2748bec8137 0x1bfc3f044e985fa 0x21ac447809b034e 0x1b4e0f58d688137) (w 0x1bfe15082a7059d 0x394449682871c79 0x1ec03c87e11282 0x176c44b8a6500ba))))))) (q (q (q (q (q (q (w 0x21ac42b889b0686 0x225400c81f30c4a 0x224629e85748e6f 0x19ca51ccb030ae1) (w 0x1cdc4144a5d8c9a 0x8bc047473789ba 0x32bc4f782d50416 0x174065862503e6)) (q (w 0x215c352891111ba 0xa94337408f8032 0xb3c6b48de30bda 0xe0c1c2833b05ae) (w 0x25b4312892903e6 0x15f431281f31656 0x64449808f0dce 0x21ac44687370136))) (q (q (w 0x23c6f487e0811f 0x191c5d0408f8032 0x1cdc00c808f0137 0x2774494408f8d42) (w 0x22542be86210bb6 0x23e3508019011e 0x11a39bcabd0ae5 0x395c3f086a11cba)) (q (w 0x208a023c86b011e 0x642414c54b0886 0x395c3f0873b17b6 0x64435808f0ea6) (w 0x2f62023c047112e 0x112c498408f81d6 0x76401182cc8e77 0xb7c1c040238542)))) (q (q (q (w 0x277616f87ba859b 0x2292530c45914b1 0x18c253ec8cd0a3e 0x2a3e3ab83810ca2) (w 0x2b9e1af8363166d 0x24b22fdc4590bf5 0x265470c4b2780ba 0x2cbe03c8250932b)) (q (w 0x2d363e585db0f99 0x4fa5d8c6e70709 0x231a09fc67b0d3a 0x25ec5d8467b8bbe) (w 0x37c60ac2bd0d3b 0xe1446981829883 0xe2c1c7849c9943 0x342e16d83849987))) (q (q (w 0x2cfa6a5c5df0035 0x29526cec0df1646 0x6a52ac6e701be 0x98c4f64d119a22) (w 0x378e06286409b4b 0x2ee26f4caef18e5 0x176c4514bb988b2 0x38b602e8c729c57)) (q (w 0x3252717c2610035 0x12e42b448f991f2 0xf7e1ef803e992b 0x3122d6c5ad0b39) (w 0xc3a6f4c4b11bd2 0x177c43a4e3b8416 0xa3a720c01b1c7b 0x147c3884e458142))))) (q (q (q (q (w 0x394e2ee87ae9c93 0x300e5358c030f39 0x2a7e5358a9f0f41 0x124c70980d30f2d) (w 0x396e4f7801a9cb3 0x397624c84591149 0x39862c7858d1ba9 0x398e30783030c81)) (q (w 0x2bbe497852115dd 0xe52700ce010035 0x1f2c44288110a42 0xb7c3bf4e658972) (w 0x7141674e678f22 0x1e4c28f87869cd3 0x35266a487f09cd7 0x39b63e6812d1145))) (q (q (w 0x14ae297852b0df9 0x9fc1608243063d 0x1aa436d86cd01be 0x1d7465f4e6f8d4e) (w 0x39c62ff875d9396 0x2512739c42516e9 0x2cfa73ac4b905be 0x23640c14e6f9cde)) (q (w 0x23641a087ca9cef 0x24441228c469cf3 0x311e1a1813911b2 0x18b2122c24514d9) (w 0x2fea2c1c5870b06 0x18c3c64bfb8a42 0x39f600d8e7b8bbe 0x210a73fc5a50c85)))) (q (q (q (w 0x3862740c88d01be 0x2cec38a4e8392fe 0x3a1674183849677 0x39944504e87834e) (w 0xd3c2944e65918a 0x1c004800a9d13 0x3a36152877a9d17 0x232a747c00502b1)) (q (w 0xdcc0bb4e918a3e 0x7247344e938182 0x86e10d88c49cd3 0x25725fec5a117f9) (w 0x6ec3bb4e95828e 0x3943724e978366 0xb7c25c86329d33 0x121c247811e9d37))) (q (q (w 0xd8c1af8acc9d3b 0x3a8646781749d3f 0x1f3a751c35f1009 0xb7c6d849dd93ba) (w 0x12e44a24ea5966e 0x1c0048716928b 0x1c00487049d4f 0x9fc22c85fc9d53)) (q (w 0x1b643b38a1c9d57 0x231c28f88a09d5b 0xde411d81749d5f 0x4ec09e867e8477) (w 0x4f646b82ec8277 0xde63a7843b030d 0x1efa46bc4550de5 0xf9c27e4eb18336)))))) (q (q (q (q (q (w 0x8bc6fb43e7826e 0x3ad61b78c549d67 0x1dda75bc12b0305 0x34c275cc19b034a) (w 0x1fc275dc1dd06d6 0xdac5be4d559aaa 0x3cc3848dc29d7b 0x3ae464d87788e13)) (q (w 0x370e0cd8b0a9937 0x215a75fc1970f8d 0xdb46ff4e4f9c9e 0x37fe1338dfe9d83) (w 0x1c12577c19b15dd 0x17744564ec38bba 0x3b1e1368a049d8b 0x2f2c760cec10711))) (q (q (w 0x3b2e1078dc09d93 0x3b363d781b910ed 0x3b3e0d381a10f41 0x3b460d381b90f2d) (w 0x3b4e00480071011 0x3b560d0819b0f29 0x3b543cb81ad0f69 0x3b5e1208a049dab)) (q (w 0x3b4a754c8b91d51 0xbcc15c4ed3913e 0x3b6e6fb8b8e9db3 0x3b763d281b70f09) (w 0x1dda76fc78b1d15 0x382e7058795036e 0x3b866f781ad1d4d 0x3b8e13282711d51)))) (q (q (q (w 0x38c63c28e310fc1 0x3b2e17a81d91d95 0x3b960d281b70f2d 0x3b943bc81a10ee9) (w 0x3b9e2ed8df29dcb 0x6dc3d3851f0f65 0x6b43e64ee99cd6 0x6b43e44eeb8f5e)) (q (w 0x31a770cee11bde 0x31e0b98179091e 0x2d0a776ccc10ef5 0x1e340318685074e) (w 0x177c2be8b438482 0x10946a182710c4a 0x1e32777c241140a 0x10842ef8a050882))) (q (q (w 0x6141d3805d00c6 0x10ec12080d11876 0x3bbc6a1856d0e62 0x30ec0d08d429877) (w 0x77475a4c3b8976 0x20cc4c688dc9d6b 0x3bc675787109ddf 0x5ea779c2671009)) (q (w 0xdb41e24ef5846e 0x3bde4ec84ac878b 0xed460d85f113c1 0x15f461d824109ba) (w 0x176c4624ef9805a 0xbe46d48dc09df7 0xa1c0fb8d649dfb 0x12b423f89c09acb))))) (q (q (q (q (w 0x2c441da8cc5162e 0xed46628ef69dff 0x27645f9810a9def 0x3c066cc83b5198a) (w 0x36360ec86251b19 0xb4c1428eff1de5 0x3be477f4ef385a2 0x177c44a8b6b04e2)) (q (w 0x30ee61d82410afa 0x3b5a77cc58b0b2d 0x12b261dc6251876 0x1c6e54f03876a) (w 0x2dac1388efe9b97 0x3c1631a8e049dff 0x1862783c3b51209 0x26da6dec99f1b7a))) (q (q (w 0x2c5c5b54f098c4a 0x1e2c5e58e8a962f 0x9d2745c1a51d72 0x393c7184f0b8472) (w 0x3c362ef87ac9c63 0x392c6e082af0529 0x1f2a787c6250b4a 0x2184462878d1266)) (q (w 0x3b24499c5df0cf6 0x30ec78682711e1e 0x3c461208a051b1a 0x2bd2100c20105d5) (w 0x16946ad42eb81ca 0x356e61d8f0c95eb 0x12ac01f845f0e11 0x18940798c2517c6)))) (q (q (q (w 0x1a9c36d8a168e13 0x1f0c44d8e4f10ae 0x381425c8e31112a 0x9c47648c9b0e12) (w 0x36342be864d1ab6 0x3c442588ba115ea 0x356a384cd431dae 0x3c32384c70905ee)) (q (w 0x2efc6ad4a1785ee 0x3a9a718c70906e2 0x3b261b58e4f84d6 0x3c163848f051dad) (w 0x399444a80f31dfd 0x9045d086470bbe 0x3c143148d5b1c62 0x281438486250afa))) (q (q (w 0xdbc7644eff8482 0x66c75c83890f92 0xbdc71887091dfe 0x3812384cd431ab6) (w 0x356c50282f71e1e 0x3cc7794e318482 0x399444a827104da 0x2e8432585df140a)) (q (w 0x18a43848241165a 0x18946ad82f71c62 0x7bc10785989c63 0x1f247534e658c4a) (w 0xbdc5968c9a9d4f 0x3ae63848d5b1c62 0xe241ab83591c9d 0x3ae40cd8bc10f92)))))))) (q (q (q (q (q (q (q (w 0x1c246ad82f71c62 0x1c241ae83889783 0x350c61d8a171782 0x285e6358ec08e13) (w 0x3bf424484a109d9 0x16947258b57189a 0x2bd62be862515ea 0x285c499cd5f1265)) (q (w 0x15845d08af504da 0x35942328290942f 0xb4416984931622 0x18943268a1701fe) (w 0x225a50bcba10e12 0x225257ac7af0976 0x285c5024bc19ace 0x2a4c7344a178482))) (q (q (w 0x39a40fb8ccc9527 0x39a407d8ba29877 0x18943848a17180e 0x3ac5498190942f) (w 0x2582549c6251b26 0x3ac54983890046 0x285c075819100e2 0x2d8c4df49618e12)) (q (w 0x24ce2b08932942f 0x2a4e6c98c211bf1 0x258417b82f91265 0x3fc50b818c9267) (w 0x285c5498932942f 0x3b8a499c7091842 0xbbc17a89330bba 0x376c769493392c2)))) (q (q (q (w 0xb54196819292c3 0xcb631281f7187e 0x20a347c3ff0d1d 0x1ec6d34083803e) (w 0x33363108d569527 0x32ea6abc1891bc1 0x3ac6f64cbb81da 0x359615a8e589ab7)) (q (w 0x248a6d3c26b1dc5 0xe7460949238c46 0x378631a8eb49827 0x36426d4c2f31b51) (w 0x7742064d918052 0x2e560ec8b94881b 0x1bd20b8c30502e1 0x77462a46f5854e))) (q (q (w 0x37b630e8e0298ab 0x10a011c2a70045 0xbe46e040438336 0x20be1cd882e9b83) (w 0x24a26abc0a51aad 0xe746b649298c4a 0x380e3108eca9adb 0x3c02718c6231ded)) (q (w 0xbe47874e4f8c46 0x201406587109cb3 0x6347058a0f1da6 0x1584195835b06ae) (w 0x9b46cd4eb58c96 0x9c475a4d9b84ce 0x39646af8d9b0712 0x1584384826d1742))))) (q (q (q (q (w 0x26fa72cc93304ce 0xcb607f8cb9065a 0xbdc0c6832b0711 0x15f41968e5901d6) (w 0x1c2638489331742 0x24ce07d80f5038d 0x1c2612087091409 0x26fe1c58a0110f9)) (q (w 0xe245d983571ae5 0x24cc0e483389ae7 0x63c0c689e7004e 0x8dc13a493382a2) (w 0x50c1ad8d93018e 0x31e17b82ef05ea 0x3b6a499c64b1265 0x4c463449e78ef6))) (q (q (w 0x2f264e08bc89cb3 0x1e7a305c60b0cdd 0x37fa75ac781036e 0x366c70b4dff85de) (w 0x1c263848d9b9dae 0x3b1270bc22f0445 0x1c245054eb98e12 0x1eb421e8b429d83)) (q (w 0x1fac31285df0afa 0x3c325a1ced70bbe 0x2d0e26e8b430982 0x301e3128c071875) (w 0x13ba61dcd731741 0x6425b2c57716ca 0x16642cb82c7082e 0x31c68985b316ca)))) (q (q (q (w 0x18942be8c3b05ea 0x3b041208bc51266 0x2f1607d8a72818f 0x29744e88c211d85) (w 0x369a063c0c70c4a 0x2040c84c3b8bba 0x30ea6b9c0eb13d6 0x31e0638c0705de)) (q (w 0x50c27c85271d4d 0x376c065818d0252 0x11643ab89910e32 0x36c476988051596) (w 0xbbc40f8def1182 0x1c0c27c4c0785ae 0x1d9c4c887191bb6 0x20142938459143a))) (q (q (w 0x207c6f78db11da6 0xcec1ad83571d4e 0xfa381cc070712 0x27ac0c8801f1ae6) (w 0x301e13680eb1ada 0x9b413389330e05 0x10f43db4703980e 0x20142608acb0eae)) (q (w 0x37bc4608db11da6 0xe2416b82ef04ce 0x3b040638c0704da 0xf3c0e2859a8f6f) (w 0x2d941ce882f07b6 0xdec6c98935087a 0x8d4603826d1b8a 0x3ec6c88190905f)))))) (q (q (q (q (q (w 0x344c21e8b649267 0x1edc603882f18d6 0x20be76080c70e06 0xe1e41783870f6d) (w 0x14423dbc53d1759 0x14dc221482f88fe 0x1edc0ea837a8887 0x27441c48933046a)) (q (w 0x9b438183871bfe 0x1e9a063cec1018e 0xe1e3f18787033a 0x1e5a381c19d0eed) (w 0x6543e847b7961e 0x6543e649338fe2 0xd5c6d849d18fda 0x240c6024b0f86b2))) (q (q (w 0x2c0c2bb49038aea 0x1ed40d48b42980b 0x31c3cb87791ad6 0x1c0a603ced704da) (w 0x2d0c381c7b7032a 0x301e6038b43818e 0x15cc604c4df1811 0x264429e896098d7)) (q (w 0x2b2c21e87570aea 0x36c46f78b4301a2 0x35bc70488051182 0x9c416b82ef04ce) (w 0x9b406387090712 0x1c4f049619dae 0x10f45b2839d079e 0x9c41338369126a)))) (q (q (q (w 0xe7460388c4873b 0x9044b08a0b04e2 0x3b5c13680c70e12 0xd5c6f940c78bbe) (w 0xbdc1c4823504da 0xe9c3b48656873b 0x10f42ba89e30a32 0x78419d867b0c02)) (q (w 0x49c26f84b10196 0x35b401180ef007e 0x28341ce837b055a 0x13741208709046a) (w 0x9c413685df0712 0x8e76b80c705ee 0x14f432b8c711da5 0x10f425885750a32))) (q (q (w 0x117440f88c1126a 0x23121cec33b1796 0x8d4506839d0046 0x177c06382f70712) (w 0x1c241208ed704da 0x240e28ccc8047 0xd5c7018eed000e 0xbe43108a030c52)) (q (w 0x372c6b440c7846a 0x280c3a18b6e85ef 0x18fc2c982f90c42 0x3ae417b82af0dfe) (w 0x31c11a86211406 0x8c17c8e03052a 0xabc2d2863e85ef 0x37021cec2f90c42))))) (q (q (q (q (w 0xa5417b839d0b4a 0x8e6cd80230c42 0x2b642bb875516c9 0x1376661887c85ef) (w 0x137e44a84c10f59 0x8c31fc2590035 0x1d5614581c88e13 0x371a3b4cefb1191)) (q (w 0x1c242be89618c4a 0x216a384c0230036 0x2f9a42bc8570972 0x258400d40038006) (w 0x8c717870893c7 0x1e2475f87e48047 0x12e444d47099936 0x27443d74ad99162))) (q (q (w 0x2d0e0ca87c693a3 0x1b4a5b7c24b083d 0x82472746d383b2 0x2f9e60d8b6b1c62) (w 0x15f45028e6512c1 0x31c6095831a980f 0x308450b4d73869a 0x34e455b8a3e942f)) (q (w 0xda461d4445888a 0x12b456b83b0947f 0x366e760801a8763 0x15f41da843d162d) (w 0x36ae2938daa962f 0x285c5d0857d0659 0x366c1388b16865b 0x8e6038023065a)))) (q (q (q (w 0x14dc29c8c130749 0x301c1308022865b 0x1ed40d487788047 0x3822381c7030f6e) (w 0x1ede4028db10972 0x232444b84b91159 0x215e42b8864942f 0x2c5e7078dfd0fc5)) (q (w 0x15724c1c28b1305 0x8846fb455d834a 0x366e6b0818e980f 0x37067678ed10fb9) (w 0x347a6e3c1b70f05 0x1e7a684cd090376 0x307a68fc8530372 0x200260fc2d5015e))) (q (q (w 0x1f740cd87bf028e 0xa2c0e34d0d9a1a 0x3a626fec337066a 0x50c38b4dff81d6) (w 0x14645a34e03829a 0x2d1e28b851508a6 0x472707cdc70f41 0x3ac43ee4e31816e)) (q (w 0x15b42f48b729c9f 0x69c3da45e99522 0x144a548ce4f0366 0xd9c6fe4b738a8e) (w 0x293408e4dfd8c92 0x1ec0c84a4d8242 0x3a660d386e49c9f 0x3ac65488d0d028e))))))) (q (q (q (q (q (q (w 0x271274cce991001 0xf8c5984eb981ea 0x1c9c27e84950ada 0x1aa435289d31316) (w 0x1c92598c9110d4e 0xb9c1c24ebf829a 0x1b4e10586d29d83 0xa4415282a10cdd)) (q (w 0x2d260578b488523 0x3b261e783d30245 0x106a516c7471459 0x14c43df4ecb9382) (w 0x12e45c94ed390f6 0x3b8e1a68b929db7 0x3bce0dd81b90ee9 0x343668681b31c05))) (q (q (w 0x2dca701c1b30e2d 0xfac2884b738c8e 0x1efc0d887829def 0x69c4394e979d2e) (w 0x11042104efd8fd2 0x116e22d88d69dff 0x391a0fbc1f719bd 0x82c60341f183e2)) (q (w 0x191c5bd48d784a2 0x337e03d8cb2980f 0x2a865518d271541 0x39a416a80eb0625) (w 0x7540e881c50392 0x162c2c685f281d7 0x276677c89d89547 0x2daa693c62501d5)))) (q (q (q (w 0xed459a84a70396 0x2adc2038bd6966b 0xd446c64bd789a6 0x288651086549df3) (w 0x270a780c3eb156d 0xffc5a049c39aca 0x6bc3ba4d6592ce 0x2e8e07e8ba29e0b)) (q (w 0x3c3e0d581b50eed 0x3662782cf050f29 0x287a788c1c503a2 0xecc2544a1f86a6) (w 0x22c11b805a9e27 0x3c560da800a80b7 0x16622cac59514c9 0x3c5e6f685a5040a))) (q (q (w 0x64a78cc3ed0845 0x3c3c782419380ee 0x3c3e54f883c9e0b 0x12b278dc2e30f59) (w 0x1dda015c02b004e 0x13e278ec1a30332 0x237438d8f1f8272 0x1ea470a87e49e43)) (q (w 0x3a2c7044e159dca 0x22ac0d388749dcb 0x3c960d3886c9e47 0x3c9e3c381bb10d9) (w 0x1f8a794c1bb0f19 0x3c8c3f54f259e4a 0x3cae3778c309e47 0x3cb63f181990f89))))) (q (q (q (q (w 0x1efc3d081950fb9 0x3cc60cf87949e5f 0x1eb265accb510d9 0x32aa799c8750372) (w 0xb8c5314f3581fa 0x387c06788d49e6f 0xe641cd85569e73 0x3ca679488aa8aaf)) (q (w 0x3bcc3d481b50f11 0x3c96792889c9de7 0x207a567c307159d 0x3cc279dc26b1796) (w 0x112c2bb4f318332 0x76c2c58c1c9e7b 0x3ccc4554f3f8b12 0x1f1c0cc87e49e67))) (q (q (w 0x602548ca9110de 0x39c08f4987930e 0xe645b04f41816e 0x3bcc707886e96c3) (w 0x3d0e12f8e149c1f 0x21da7a2c4d112d9 0x300c1c249099212 0x1c5c0d587989e8f)) (q (w 0x1e5c0d587b49e93 0x6440358f049e97 0x3d2665c8f4901fa 0x3d2a64fcc9f0fe1) (w 0x21ea797cf2f1e62 0x24ea7a5c7d10332 0x13542bb4f4d8286 0x16b60f685ac9e9f)))) (q (q (q (w 0xeee1dd81f50b3d 0x3d463da81af0ef1 0x3d4e45781a70fdd 0x3d5642281a70fb1) (w 0x1daa78ecf1d1ea1 0xc6a3b5cdab148e 0x3e40e34a479d5a 0x348e31382d51a46)) (q (w 0xb5416b82791475 0x377251dc1f3195e 0x16c45ad4dab804e 0x7642d88307172e) (w 0x270c3ec43078c6a 0xc402845b19c26 0x1a160ce868480a3 0x38424e1c98d0939))) (q (q (w 0x259a5adc18111ba 0xac59a4ddd87d6 0x4940408bb29c23 0xc2426d80ed127a) (w 0x343e3248d0e9d5b 0x37321d8c4810761 0x37365a98e7f0556 0xc327a8c6491271)) (q (w 0x81468c430d8556 0xec42554f578b4a 0x3ce07984d50ae6 0x26623a80990de5) (w 0xec623d80910de5 0x2d4a23ac4651621 0x8e45b6447b8c1a 0x44c04881808de7)))))) (q (q (q (q (q (w 0x5ac0454091819a 0x5ae044817c819b 0x3d662b989f9023d 0x11ce2a8837308e5) (w 0x21b24d6c9ad0045 0x2cbc0e44f5b9066 0xa2c05283389ebb 0x3d860ce87a09ebf)) (q (w 0x167a50dca1b0845 0x264c5654f638c4a 0x3d8a4c9cddb0c02 0x7cc7b14f658afa) (w 0x3da60188a1a9ecf 0x20027b5c43d0de5 0x61a7b6c0fd01ee 0x4ac6ce4f6f9386))) (q (q (w 0x9fc6ce4f7184fe 0x3dd64c2849a9ee7 0x1fba7bbc2a70cd5 0x97400d46638cc6) (w 0x1c6e38d84fc9ef3 0x88a6d6c0071b59 0x8bc1f68b6f96de 0x337666e89e8845f)) (q (w 0xc2e18583031bed 0x14d25f7c61d17dd 0x24ba25fc4bf124e 0x6a29ac12d0e36) (w 0x34c41e492784a2 0x8ac18e4f7b8f42 0x300c787422b845a 0xc762a68b7a845b)))) (q (q (q (w 0x6025bdcd390ae9 0x114c0948499131a 0x26362008c510a2a 0x6a628c5510ae5) (w 0x3cf45174f0f9252 0x25264a48a2e9efb 0x2442517c57d1361 0x25e27bfc1390e36)) (q (w 0x2400385cb155a 0x27043798b6d1b8a 0x11ec517858f0c1e 0x14fc6f8447b96a6) (w 0x251e2c7894692f3 0x21143d489fd1e71 0x188476c4a2f90de 0x33c0cf898096db))) (q (q (w 0xfa4361821e9be3 0x13f4114804f07e6 0x1c7c18f831b1e3e 0x17f43a7874d0d16) (w 0x67c579404f8272 0x12c454b888e843f 0x361c4be85190a62 0x21ac5be87a48d87)) (q (w 0x38d25bec1af0352 0x11a6c3c9411c72 0x26f44a04ed984e2 0x3e063f08ce51e73) (w 0x9c44358ed90332 0x11cc6058b649f07 0x316c2bb8823169e 0x11362268893089e))))) (q (q (q (q (w 0x69c227cf810f49 0x3b64226888f0372 0x1e92226c27110d6 0x11343e181ab1f06) (w 0x6a226c27110d6 0x97c3a9447384be 0x113a226c44d112e 0x21ac02381ab0332)) (q (w 0x395c3f0444f889a 0x11344358c570ea7 0x21ac0a187529817 0x11c22787c31816) (w 0x26ec4a0444d889a 0x6c43e181a50fc2 0x11344478edd0f0a 0x26640b38bbe889f))) (q (q (w 0x6440a1801f0032 0x1f8422780e9031a 0x3b740d2886b0f86 0x1e1444781bb0362) (w 0x27ac00c444f889a 0x63400f8143008e 0x1d4e22780e90322 0x641ad8bb51659)) (q (w 0x38a42ba84090046 0x113c44984e71606 0x33542b9488f82b6 0x21ac44789998aee) (w 0x224c3a987e10346 0x1d4e227844d0f0a 0x1f0c0cb8a9b0fc1 0x1d4e22687850ea6)))) (q (q (q (w 0x17ae0a18e1d0bd5 0x645dac2950045 0x21ac0ce87e10bd6 0x1e940d487c3036a) (w 0x2efe22687850ea6 0x2efc22e82f51b21 0x17ac00c8bdb0322 0x67443587c30fc2)) (q (w 0x1d4c3d281b50352 0x250217ac44d0f0a 0x1e940d487c31b26 0x113c226878513d6) (w 0x5c22f5c20d05ea 0x6743e187a5111e 0x1e142f587e1032e 0x1e922f5c44f089a))) (q (q (w 0x11743e181a9135a 0x113c22687850bd6 0x34ac0c6444f976a 0x6743e187e10286) (w 0xc043d28eb30352 0x11343c288930612 0xe24105844f0032 0x6417a8f3888bb)) (q (w 0xf140508d008bd7 0x65c3e18e390662 0x201475985eb0fc2 0x11343c2889315aa) (w 0x82c227801905ea 0x4221e2c45d0712 0x38e43f0818d081a 0x2df43d287c3033a))))))))) (q (q (q (q (q (q (q (q (w 0x1e141c483c505fe 0x113c00c82f5089a 0x1f8479c87a4878b 0x1f0c0cb81a9081b) (w 0x113c00c83c506b6 0xf1617a844d0f0a 0x113e6b68c4918d5 0x21ac0da81a30819)) (q (w 0x1e1417a83c5008e 0x147c2b442f5889a 0x10361828b2c878b 0x3a82226c3631d45) (w 0x123c064407f80fe 0x11761538da28193 0xc3631e830d0c85 0x107c21083eb192d))) (q (q (w 0x2bc14745eb886a 0x11dc39d896c8ea7 0x26b629084fa911f 0x34c24f5c1f5165d) (w 0x8ba596c1dd0c1e 0x37ac64581530bde 0xd842e586490512 0x7d44a0422f9ca2)) (q (w 0xee42f6859a8bdf 0x8be11785ef1282 0x17fc3098bc90c5d 0x224c72883611baa) (w 0xe1411786eb11ca 0x1b7444b82f505be 0x21aa117c8410032 0x1b7444b822f04c2)))) (q (q (q (w 0x8bc5c68898845f 0x1f82117c0190c92 0x9246f883310986 0x1174180829f10d6) (w 0x394418187a503ca 0x16642cb803115ee 0xc644c85a5149e 0x107a261c2ab1ca1)) (q (w 0x27042f7c7f318c6 0xc42618e7f0912 0x8bc44988410032 0x22642d28a4f0b32) (w 0x361a018c6dd112e 0xd4c36144c3889a 0x27ac261c4c30f86 0x974130886b1336))) (q (q (w 0x1b7444b82f51ca2 0x1b0e44d86290032 0xcc468c827918c9 0x27ac3178e390b42) (w 0x1bac226897b11ca 0x2e741c287c30dce 0x9843c2886b1336 0x192c446826304ba)) (q (w 0x225c42082f50d86 0x226c31480190dba 0x166c1dc84c2889b 0x239431785a11a32) (w 0x21ac4cd83850dd6 0x394412e82610492 0x1b7444b82f50032 0xc46dc844d0c52))))) (q (q (q (q (w 0x662be822f1136 0xc62f985a111d1 0x166a00cc0190d41 0x1c4210422f98fa) (w 0x130e1118332889b 0x2e4a350c6f70d8d 0x213c42289a30a62 0x32fa361c7bb10a2)) (q (w 0x37c6738a670c56 0x1d2c4c587210da2 0x106a363c4590e3a 0x12dc37e46dd87fe) (w 0x141c0c746f78966 0x141c2ef89428a0f 0x82c75945079096 0x2adc54b46fd8712))) (q (q (w 0x1ec571818e8f0b 0x12ec648856c8f4b 0x21060fa8a648f87 0xee4656489b80f6) (w 0x226e49f889b02a2 0x23a603d85950841 0x226c3d2807b0b29 0xfb428389b88b2b)) (q (w 0x165421183fd0ff2 0x226c3d2807b11d2 0x165609889ac8a0f 0x6323d2c6711249) (w 0x10b44d7489b97ea 0x138c2bb48e98852 0x250e312899c89c7 0x1c124cdc1990fa9)))) (q (q (q (w 0x8d4754499d828e 0x235a4d6c2a70416 0x1c1414288b900f2 0x26e60f98caf0516) (w 0x250a571cc3f13dd 0x82c75449b99372 0xb1c1648db696fb 0xb265be81d91372)) (q (w 0xb2417982fb1d51 0x2df646a83808593 0xcc40c4899d1b7d 0x192c46b89ad1b56) (w 0x26e416282c71172 0xb1e164822103ba 0x88416389ad0665 0xb164dc82c50592))) (q (q (w 0xb1e4dc8dab0e09 0xb1a164c8d50705 0x1c12163c9b91ebe 0x26e46d582c51bbe) (w 0x23541928de491ab 0xb1e16282c70ce2 0xb3c46ace651b91 0x15f411088b90c4a)) (q (w 0xb160f982c7058a 0x1c12163cb9717d9 0x2d12080c0f90202 0x3cb443648d788b2) (w 0x1cc55f86bc935b 0x26e621f8575087e 0x280424d8e810fc5 0x219416f8852968b)))))) (q (q (q (q (q (w 0x10fc2728cda972f 0x1cec5544b9d8d7a 0x253a23bc6bd08ee 0x1fac46287cb0332) (w 0x177c4508875118e 0x139c62d847712d6 0x26e4038801b0d7a 0x2aa65ce843f083e)) (q (w 0x1fb473689d71145 0x1c420d83a70bba 0x8c00c801b083e 0x146425884d509ce) (w 0x2aa45b882710d7a 0x26e45ce847718b6 0x4e443149b9887e 0x3b3c43749d79146))) (q (q (w 0x2ed630e8e7e9553 0xc625dfc6210045 0x2f2636d89a7190e 0x35ca063c0c70529) (w 0x9fc70d8bed92ae 0x31964c28a669817 0x32460698c878936 0x4ac5894c978982)) (q (w 0xcf40e74b139ae6 0x31160528c449b0f 0x1bf26c8c6231e05 0xd9c19b8b29146a) (w 0x26ac1c44da38286 0xb740cf89689357 0x4841ee8aae9b57 0x270c6394aaf823a)))) (q (q (q (w 0x18841634db781be 0x97412b877a858f 0x1262142c2851b73 0x67c55446b78d6e) (w 0x37043d487e51553 0xbc1658f649b7f 0x2d3c39b42cb8eaa 0x3d6c43547379892)) (q (w 0x375657a88ac9b83 0x21ba6a4cd490fc9 0x3bf44544ce999d2 0x1ee63dc882c9bcb) (w 0x3c8270dc2531409 0x33ca714c4590a3e 0x34c24d4e398972 0x24fa72bc4bb1ca3))) (q (q (w 0x31a56dc07b15b6 0x34f2063c29506ba 0x15fe468841f0afe 0x1a3c5bf84011979) (w 0x36bc15283350afe 0x19241ae82531a62 0x7cc67182948aff 0x2dfe5df802305f2)) (q (w 0xff621183fd0841 0x28125f6cbed1615 0x1bfc1c44b7f96fe 0x99c77642ef85de) (w 0x18a417c8ccd05de 0x107a177cb7f0046 0x99c6e547f38fe6 0xa5217cc2f91406))))) (q (q (q (q (w 0xbbc01182f9073a 0x8a14acbbf16fe 0x2dfc14a8bbf060e 0x15d4415896c852b) (w 0x10f455189651072 0xa54063802285df 0x31e16582d28047 0x31b214ac43d1545)) (q (w 0x77468742f98a86 0xe7665e85d7060f 0x31e31080c7059d 0x240a5bfc61d1a9d) (w 0x15cc41c848917ae 0x240e25c88c48913 0x1e0a5dfcb731521 0x3c743df87dd032e))) (q (q (w 0x3be0778dfe97af 0xeea2d6c61d0b59 0x192454e43bb8c46 0x138e21b84e2953b) (w 0xbaa554c10f1551 0x150c60342eb85e2 0x301e3248da28a87 0xbe2571c62515c5)) (q (w 0x18746e642f98c8e 0x33363118e10997b 0x11224d5c35b1355 0x14ec19644499546) (w 0x3ce31180f2865b 0x325a0dfc1bf0d7d 0xe742e946bf85c6 0x174e30e8f16873b)))) (q (q (q (w 0x2d1204cc38f0131 0xe3c22d4b458926 0x102e205898c88b7 0x263621f8071083d) (w 0x28ea59ac6231669 0x18c73b4a3b8c4a 0xc1417f8006992f 0x8f611e8a3299c7)) (q (w 0x1b12687c1450319 0x29e43ec4d3d8972 0x1f744a287e494f3 0x1bf65e586fc928b) (w 0x30fc1da8f07094d 0x107a253cb3916d6 0x1f1a1f2c8d107ca 0x39844f348d18262))) (q (q (w 0x29843f749e786ba 0x65c3e24d4f8fc6 0x347e68f885a9b47 0x2d0e76a8b430f51) (w 0x13aa11dc23b02ed 0x95400d4dcd841e 0x38467a988789bff 0x20ea73bca790fdd)) (q (w 0xb7c4644b97972e 0x38c273fc84d10ee 0x23b47a04e3181ce 0x3a8e07380b09d43) (w 0x27c43de835310cd 0x2eae5d587b293e3 0x3854767cbcb0e11 0x107c02e8f6e9dab))))))) (q (q (q (q (q (q (w 0x3b66569843d074e 0x10fc4c68cdb0d79 0x53c4004cdb9a26 0x3b760168a649a27) (w 0x344a776c5db10ed 0x63c0c881511dba 0x261424e4f0380f6 0x9e44a14f078582)) (q (w 0x2a8e551844e9e2f 0x2a6201ec03d0139 0x6204ec487119e 0x1e22023c0470046) (w 0x3a5c3e3886f035e 0x3a5e26d84aa9533 0x7e074801f0321 0x2492796c2591225))) (q (q (w 0x112c39b49258296 0x2e746a947379046 0x354e4dc8a90973b 0x15446288ae11569) (w 0x2d3c21f8d80956b 0x17cc32f84489e73 0x1ed47978afe9ea7 0x2745614f5b8fba)) (q (w 0x25b44f68ac38b4a 0xba47ad4f5f8fd2 0x3ca7adc7dd0f2e 0x1a840e040f38fd2) (w 0x17dc04b85bb03c6 0x353c5c384f909ee 0x25e3f787e308b2 0xb9404b80f30fc1)))) (q (q (q (w 0x1d9c3a38719056a 0x1f741a987ef143a 0x1bbc7ad837f0046 0xd4c5248a1d0ee2) (w 0x1fc43da80230fba 0x2b1428c8f5f0fde 0x25e3f48c4912da 0x24d2079c27f0ed5)) (q (w 0x239452486310962 0x1fbc28c8a1d0eda 0x25b43f889ed1586 0xd5c6b741c18fd2) (w 0x78e16b8e770712 0x206a350c2611a99 0x1a843ee476b88b2 0x1f6c0f181c106a6))) (q (q (w 0x27b456187ef01e6 0x2b143f180970fb2 0x31243da896d0fe2 0xbf472640978fd2) (w 0x8d462a41c18c42 0x2c0c01e896c83c7 0x15440ec81db060a 0x218201ec54d0a92)) (q (w 0x2312350c8630bb6 0x1db643a884b14ea 0x1f8633886190cd1 0x3d6e09282a9023d) (w 0x25b27afc87312d9 0x1f2a7c0c5510f92 0x6027c1c78d032e 0xdc456a4b919722))))) (q (q (q (q (w 0xb744364f858046 0x68c3c34f878f4e 0x31d43d34f8990da 0x2236446886d114a) (w 0x31d63f681990f99 0x2cd2608cab71821 0x3dda480c6231202 0xd0446c4f778556)) (q (w 0x20cc4ea8bde9f17 0x6ec3c849d588b2 0xc046964f8d915e 0x25ec5fb84989a5b) (w 0x15d44894bf79322 0x1ea40d987a09f1f 0x6ac3e34f918f2a 0x21146ce87e49f27))) (q (q (w 0x3e5e1e483b09f2b 0x3e6607380f11001 0x6a7cdcc490ae9 0x5044004f9d80f2) (w 0x159c3ce4f9f831a 0x8541ef45678046 0x1e3c0d187ec842b 0x113c7b043df90ee)) (q (w 0x113a7b0c8730f06 0x67c0d187750f16 0x1b1c78f4f619ec2 0x180465f4f1f88b2) (w 0x1ac074818a9f43 0x51470e86769f47 0x21dc2ed88749c3b 0x3e9e131801a9f4b)))) (q (q (q (w 0x11647d4c13909f9 0x7de31281f69f57 0x13827d6c0fb0325 0x7dc40044e18c4a) (w 0x11fc08f4faf8046 0x3ece25c84949f63 0x1e1c3c88a610f25 0x3e267c487e294c3)) (q (w 0x208c4018b590ae5 0x1e3c03187ec9047 0xb541098dc89f6b 0x1fba7dbc58b05a6) (w 0x5ca7dcc7b1033e 0xffc59940898112 0x87c3d74fbb880a 0x237210fc7ed13ae))) (q (q (w 0x295a7decc2d11a6 0x12147d84a57804e 0x3efe0cc87c89f63 0x15cc222809710e6) (w 0x13545eb873b0aee 0x1fa2222ca911e5e 0x3cbc6a988731f7e 0x3efe0118d5397ae)) (q (w 0x3c743e48b9d140d 0x1ed41be8a911e62 0x2ace0ec8ab29e63 0x84e2cc82131b31) (w 0x1c544c886ef151d 0x16761da859c951f 0x397e2ba8e5f0ae5 0x2a7e0c0711245)))))) (q (q (q (q (q (w 0x3dc07e8cbb036e 0x372c6e28cd29f87 0x2dac2f88c7c9b8b 0x2aea63ec3b51836) (w 0x2dac59c80d9005a 0x33141fe83a49577 0xdb40044cc5876a 0x18843924fc586d2)) (q (w 0x3f2607e81909f8f 0x1fba7e5c1e516d5 0x4a410d8fcd927e 0x60403087508437) (w 0x110c6c04fcf830a 0xb8c5914443981e 0x2d9a591c0cf1aea 0x3f225b3c64b0296))) (q (q (w 0x2b146354d7580ee 0x5bc0934c6b9ada 0x3f4e17182be9fa3 0x3f566b989571d6d) (w 0xaca728c4c11ca1 0x2afc2bb4fd78606 0x3f6e16f8e869fb3 0x30f27eec29f1285)) (q (w 0x328a7efc1f30c4a 0x9345b54ca3875a 0x2e142b64fe19246 0x1a944c587270936) (w 0x28544364b858d52 0x18a42ed892a942b 0x8c12588249257 0x21d415a892a9fc7)))) (q (q (q (w 0x29927f2c0230afa 0x8c41281f31fc6 0x3f8c11088d49fc7 0x8c412857d10e6) (w 0x130450a887a91ab 0x21e43d08deb0c96 0xbc443580a51aee 0x348c0ea86ff05e6)) (q (w 0xbc616b80231a0e 0x8940e980e51581 0xbc1a882f10046 0xe9c46a89431bce) (w 0x20940f9857d1ece 0xbc67f280230c4a 0x1e843ee84c10d09 0x3e407280f510d6))) (q (q (w 0x95c3c18d0503aa 0xe9c43c8d9904c6 0x18946e681f31ece 0x27bc02e857d15c6) (w 0x24ac011882505e2 0x8c2be8875056a 0xa7c6dc8eec85e3 0x21cc1788caf1286)) (q (w 0xbc60118875104a 0x177c1a8c24d0035 0x33142be87ad16d6 0x1a16265862309a2) (w 0x379a412c43d1201 0x1a14412486b84f2 0x1ebc2ed87ac904b 0x3042412c82511ab))))) (q (q (q (q (w 0x3c343cd492b8a9a 0x50c76e87988f37 0x38fc0378191014a 0x14744d74a158f36) (w 0x28547c8451b8a36 0x3bcc3d48ed106fa 0x2e8c68d8798942b 0xd9c3248ca68f33)) (q (w 0xeac2264ae38286 0x2352653c435074a 0x341e50a87a104e2 0x3b46130835d1a5d) (w 0x92c1ae8e610afd 0x9644f38ed10bb2 0xc1a2bfc64904c2 0x15fe011857f0442))) (q (q (w 0x15fc3248de11409 0x18d41ae8d308bb3 0x88c61c4d318c92 0x19240118d310c1e) (w 0x34c62ec857f06ba 0x21326f0c61d0b31 0x1c9a730c7af01a6 0x39ec41a4ed197ee)) (q (w 0x337629d8cdc9dbb 0x11643d384c11149 0x20b27c8c49b093a 0x18cc457482d8bba) (w 0x239439385a10ad2 0x1aa435281e50b36 0x263c59f8987074e 0x385c16149879686)))) (q (q (q (w 0x8c698838915aa 0xb0e2bf835d0c92 0x176416187330711 0x3d1460742c386ba) (w 0x25b4604435d9292 0x174a2bfcd6d1292 0x3a322ecc0230afa 0x33c41247338b1e)) (q (w 0x3026152828c95ab 0x1e7a698c53b0a25 0x10f420f4d6d819e 0x2b740ab818e9c2f) (w 0xd1413e831a95bb 0x4e41bc8eaa868b 0x9c470a437981be 0x2b5656a8b769d1b))) (q (q (w 0x1e4229ac4590a69 0x65c3d888af173a 0x1f3c45e81950336 0x148476c88ae96ef) (w 0x11646b18b9107c6 0x274c46285db1192 0x213c06f8b3f0d4e 0x2ddc5b189431132)) (q (w 0x54c3f787cf114a 0x294055814d028e 0x27ac3924ed98252 0x1fbc67e8ebe9e8b) (w 0x2c3c11681290302 0x17d42db84f69d7f 0x1c644d386570cb2 0xd7c37386e91ba2)))))))) (q (q (q (q (q (q (q (w 0xcec11a8ea50706 0x192c4528b0f10f2 0xafc75f8339118a 0x2334352897b0582) (w 0xe0c1b082a10dce 0x94411a81e51b62 0x213c58788790676 0x1ec49687ee9ba3)) (q (w 0xcec6e88ebf80ba 0x27ba6e8cb0f10f2 0x2c3c43c8dd11d7e 0x95c4644dd18676) (w 0x23141448db10bb6 0x3afe3928dd10662 0x3afc03c8f69165d 0x2cbe6e883370c96))) (q (q (w 0x2cbe5978ed91e89 0x24b419d8d191915 0x21e40d1820f00ba 0x1c9445e8ed91a6a) (w 0x1e4403d87ef00f2 0x226269acb1500e6 0xce406f80af1622 0x32c6578d19109e)) (q (w 0x1fbc105820f1a6a 0x1e43928ed900f6 0x2cba0f6c1ed162a 0xd7c44c8b7701be) (w 0x8d450d8db1076a 0x226269ac64b03da 0x2cbc06580df1fc2 0x34d403987910346)))) (q (q (q (w 0xc9443c8de7109e 0x15f40f688bd161e 0x3ee462d8790961f 0x2cbc0d18b771c22) (w 0x226412980df10f2 0x2bc1448b111b62 0x377c198884f1956 0x140f688bd161e)) (q (w 0xc3a587c17f1db2 0xa2c1448db104a6 0x34d611a8db0965f 0x2c3c5978331054e) (w 0x3b647e68ed903da 0x322c62e8d34961f 0x3d140f68ed9161e 0x3372587c24b03db))) (q (q (w 0x18541594b2f8a9a 0x34c50a8f7a8c2b 0x36c650a87a09a6b 0x21da6e8ce8b1599) (w 0x102402c421f843e 0x8d45e14ddf9786 0x10247064bc3846e 0x383615482a702fa)) (q (w 0x1dd63bc819f0ee9 0x1dd40da81a30f2d 0x1de622c89588eeb 0x3a2e09c83430635) (w 0x218a733ce670f05 0x6e46e349099212 0x1c40a08a989b8f 0x248a75fc191031a))))) (q (q (q (q (w 0xedc6564ed980f6 0x53466f8d2102a2 0xb7c50f43b7927e 0x392c2ed87ae943f) (w 0x34864c08f470f5a 0x3d1e4398f6d1db1 0x3da607b83bb19bd 0x19b433585cb1b05)) (q (w 0x12e44524d8383c2 0x2f40bd4f6d913a 0x19c41248cd29f9b 0x19c42f685989fc3) (w 0x32c4a18e809fc7 0x10cc2008b6e9d03 0x3252519c2331466 0x16a629084b90b52))) (q (q (w 0x28cc5b7c6490449 0x2dbc2ea4a338466 0x2cda119c2331466 0x33e416b82fd0576) (w 0x19c44d886411cc6 0xb5c26245d58c92 0x9fc15d803f0582 0x2e406c89a311be)) (q (w 0x1edc6cc81d505d6 0x2e625883990ce2 0x3d0a262ce2b1141 0x37c2ba83891926) (w 0x4e448881871f1e 0x12c42ea80b89363 0x357c1798cae8173 0x15c405c85b11bde)))) (q (q (q (w 0x1b344c58a010962 0x3dbc35480cb01a2 0x131422c81391362 0x1ec46f8dcd13da) (w 0x259c0238a050d42 0x198432386490ce2 0x17442be865b0cbe 0xe7c1f2805d1666)) (q (w 0x100420d83a70b1a 0xc246f140b9880e 0x11647b78e1301be 0x9dc02381390046) (w 0x37344b389ed1b32 0x1a84262807b11be 0x1742be8671140a 0x2e40f2841b074e))) (q (q (w 0x10042e8840707ca 0x191c324858d073e 0x191c26240b98cb6 0x320c0ac817887cb) (w 0x2e411c85d6880f 0xb3c0288caa8173 0x15f4338859f05a6 0x13e45588b1680a3)) (q (w 0x14645ea88cf0b86 0x94403d89ec85a7 0xc644e582170272 0x1a8413f8a0507ca) (w 0x2e433742178c92 0x31416982170676 0x191c3248a050d42 0x1a2c4e9805107ca)))))) (q (q (q (q (q (w 0xe9c50087150e1e 0x37842cf8b2b0c6e 0x11c22c84b10afa 0x19c466083e50c92) (w 0x17451840518c52 0x1446a085988173 0x3492028c57d0ce2 0x6e450a42178ba2)) (q (w 0x2cdc10b87ba85a7 0x34141698e08842f 0x17565d1895c8ba3 0x1462be8b6b00a1) (w 0x18de12f82711409 0x197e0d8865b8efe 0x35ec70d46618f76 0x196a4d8cbcb1926))) (q (q (w 0x26c43ce8a15836e 0x198633083710712 0x339444dcceb1135 0x3d543bf87bb1463) (w 0x20f40dd82d30366 0x2bca169c5610cc2 0x140c254466191ae 0x28ce2a68b6891af)) (q (w 0x1dfc6728cff0ff1 0x1dfa558c7d90f3a 0x10245a54af3911e 0x1fc6474409874a) (w 0x63c204839f0916 0x51429e8ae10aea 0x10265c0866e80ff 0xe24570c2651925)))) (q (q (q (w 0x6b44224b1786e2 0x21245ea896d0f76 0x2d2e1388be49667 0x6e40db865b1079) (w 0x1dfc0628f3c8cb7 0x21142a887bb0352 0x196e3ce8b330cb6 0x324c1c4836b1af9)) (q (w 0x26a44224b3384ca 0x193c599877f0362 0x2bcc4224b6f8cb6 0x2bce42481b3035e) (w 0x196c5798b6f1079 0x20f44d88b2896df 0x1544422865b0376 0x1fe24d8cb6f0f76))) (q (q (w 0x2f546758d3f016e 0x5a469f4b819092 0x2f545c08fa301d2 0x1ac0664b819092) (w 0x33ac0c540cd9f46 0x233c066889a8317 0x21245ea803b1702 0x3d5458b883c819b)) (q (w 0x26c43bf80cd1137 0x196c5b787bb0aa2 0x2124447889a819b 0x226e6728bf48cb7) (w 0x20f232dca310cb5 0x196c3dd8af31666 0x21140628f7c8cb7 0x1e7442487bb035a))))) (q (q (q (q (w 0x103c2eb49b18cb6 0xaac154866f02fa 0x99459482711afa 0x31462842a986e2) (w 0x20f40dc8a31908a 0x196c3ce80cd0552 0x2ad40e142a99362 0x46c7c2465b86e2)) (q (w 0x70c68e86390556 0x85a0e1c3710ae6 0x1e742b38bcb0c32 0xe64105837102b6) (w 0x70c4224217873e 0x1dfc0668217036e 0x21120e1cb290552 0x21240e1865b05a6))) (q (q (w 0x6ec51841c3819a 0xaa43bf81c3107a 0x85e64488448387 0x1dfc0e187bb0362) (w 0x2b5a066c0cd0552 0xbfc6be41c3818a 0x70c32f88448553 0x2c0c2b941c38f76)) (q (w 0x6a40d8879d108a 0x1eec4248b4b0efe 0x66c55841c38386 0x21142ad81ad0362) (w 0xb4e3dd81c3019a 0x6a43ce8ceb0321 0x159e3dd8b4b0efe 0x3a7231ccc0d05a5)))) (q (q (q (w 0x33427a8d2919d6 0x233c2b381710106 0x6a43ce88490c72 0x70c1698b4b0efe) (w 0x258c42141718f76 0x70c31c82d302e2 0x1af43bf41719092 0x1f643dd82d3032e)) (q (w 0x336a0b8c0c502e2 0x1f640d5879d08ee 0x6bc3bf80cd0332 0x5c441e81b3108a) (w 0x15e20b8c8490f76 0x35f20e1cb031fa2 0x33ac7aa883d1796 0x20f2169c171023a))) (q (q (w 0x5946be818b1eaa 0x1540e182d30182 0x70e0b888490116 0x3d52169c3691af9) (w 0xb4c41e856799d6 0x49c08e88cf02d6 0x63a0b5c1711092 0x35f441e8f551136)) (q (w 0x70c62d816b0182 0x1fe20b5c1711092 0x314093406b80d6 0x70c05b8c848387) (w 0x2cda0b5c16b02e2 0x1fe20e1c20b054e 0x47c05b81651f46 0x5960b880c519d6))))))) (q (q (q (q (q (q (w 0x20f40b28c5b1ea9 0x5c442480531926 0x70c0be416582d6 0x212439b854b0ee6) (w 0x5941be856702e2 0x70a169c16b022e 0x29439b81730ee6 0x212467587f91eaa)) (q (w 0xaa441e811702e2 0x45e013816b02ca 0x45c0458d390acd 0x2124154883d05a6) (w 0x3d5208bc16502d6 0x21240458d390322 0x45c08f80c302ca 0x38ea0b2c171018a))) (q (q (w 0x5940358f550e6e 0x3d6c0b5884906fa 0x31408b811f016e 0x2b840b5406b82e2) (w 0x204035c06b107a 0x212462d81708103 0x3d545fa818e822f 0xcc0b88c7f107a)) (q (w 0x45c040806b0072 0x5c45fa818a82cb 0x206040806b0066 0x3d5441e81190711) (w 0x1ac0b281170102 0x314570812080d7 0x45c0408f55107a 0x3046be406b80d6)))) (q (q (q (w 0x3d5441e806b02e2 0x472035c1170102 0x85a040c20d19d6 0x31fc04087d9034a) (w 0x1ac3bf81710712 0xdb411b817c8103 0x2060b880811926 0x20441e81bb042d)) (q (w 0x24c2040c06b0efe 0x6ec4228c49086e 0x1dfc0b88849107a 0x35ea08bc08100d6) (w 0x47a08cc1711796 0x6941ec87d919d6 0x464202884508a2 0x33543bf8849119e))) (q (q (w 0x20403581711092 0x153c6024117822e 0x59654d87f88233 0x21140d287d91376) (w 0x212404081170232 0x2060b8806b0efe 0x20406188491501 0x21244bb811902e2)) (q (w 0x45e0b880810186 0x21140d281650fb1 0x1dfc04080b7022e 0x2662035c17100d6) (w 0x20606281711092 0x1dfc42280c51ca9 0x5c442481b50372 0x211208bc06b0f3a))))) (q (q (q (q (w 0x45c41e8081142a 0x15ca035c06b0f3a 0x10dc6c040819afe 0x2060408c490a9e) (w 0x3224062884919ad 0x46621e8c0c822f 0x233c23d416598c2 0x77c29f85af0be6)) (q (w 0x8d4336416b8b9a 0x78c32385cd02d6 0x9a401f416b8c8e 0xc3c09081270042) (w 0x860eb82b503ba 0x1c4c3ab88331119 0x34d453386cf12f6 0x640108d1f1abe))) (q (q (w 0x1a3c7654127856a 0x8dc54c866f02e6 0x77c5f88269046a 0x5c61cd82670b9a) (w 0x5c20c5c37516c1 0x774093839b0c32 0x77c4a4826702d6 0x31540c58bba824f)) (q (w 0x1ad20c5c39b0b9a 0x19bc0b4818f01b2 0x95c11a8a991226 0x62c33880d984d2) (w 0x77415a839b0c32 0x99c0b585cd03ae 0x70e1348a9882d3 0x77430c82179a4a)))) (q (q (q (w 0x35c2154c2670b9a 0x5a4154848f0922 0x77c4a485cd024e 0x99c2e68216824f) (w 0x49c2ff81df1292 0x19c406c817082d3 0x49c2ff81690316 0x17340ef81d71292)) (q (w 0x366133816b056a 0xf5462a8f530cdd 0x1734692837507b6 0x78a093c1dd133e) (w 0x28cc1d283db1ea6 0x35c40ef88cf090e 0x17340ee80d9133e 0x7741b28d0281b3))) (q (q (w 0x3662e680d902d3 0xe920b8cf8d10f1 0x6bc005418b8a9a 0x3640ef835c842f) (w 0x2f545f88bdc8553 0x2a64093860b0aa6 0x77c0ee8269046e 0x19c462a42d38b9a)) (q (w 0xaa413382d306cb 0x3660b580d9046a 0x77c1b2835d05a5 0x26d455781768553) (w 0x9a454c80b70282 0x36454f82d703be 0x39c433742d384ce 0xebc5ea435d8b9a)))))) (q (q (q (q (w 0x1b8c09d835506ba 0x1ffc5cb86b1039e 0xb8416c887110d2 0x3c9c0d881bb15c6) (w 0x193c7338a9902e2 0xaa400c822703be 0x99c006870d02d6 0x74c67280d9056a)) (q (w 0x3641338a9f05a6 0x3a407181d2801b 0x99c06c8a9f001a 0x99c1348912801b) (w 0x99c54f857f001a 0x3611a80d903be 0x214c3de81b310b5 0x4ee6a283f081b3))) (q (q (w 0x70e00686350385 0x74c113ccfd0035 0xaa611b8c830bbe 0x18d413489131e52) (w 0x1554613847a85a7 0x6e46d882d385a6 0x18d40e1823503be 0x10e45ea4355801a)) (q (w 0x17340e181df06bb 0xaa443a4365801a 0xd546e38db106ca 0x8d40e182691226) (w 0x3bca154c00d0c6a 0x9a4154886f05a6 0x8d431a81df0386 0x77c006813b001a)))) (q (q (w 0x77c4e084088277 0x70e2e6866f0c1a 0x9a60eb82571bd9 0xd741ba81c308f5) (w 0x49c0e1c5cd03be 0xaa65f88be0824f 0x15f415481df17a9 0x70c1ba8c550ce2)) (w 0x2d38b9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(3,1026919682631073927),(4,1026919682631073939),(5,80274013601808),(6,9335169526507382431777),(12,14362787926),(13,1425454),(15,87421443186823),(16,5030634334093923640037125431394359),(17,1581239),(18,2398346977999168208922),(21,1108004270018519175),(24,596758433233301089616807788576),(27,7969898747490334834823),(30,9335065932722179743897),(33,2535548817783202240660741470543901),(35,14362820694),(38,703177750375228977241928114187),(39,262472910368757925716926251039),(40,9335183041708808675494),(45,7674764354758795968648),(52,163421989087055435124835434502),(53,12214255649),(63,68917073739274658333827224),(64,125359426822301),(65,114910240563337),(68,7711585785862536986769),(71,100615985504401),(72,708186330525489717430808944659),(74,33853797089749560520400902),(75,1013431425616298014),(76,2028471242300489109506482273075206),(77,16980336823),(78,8892375604000712237256),(92,13288218639),(93,64383048328715367900954771),(98,14564114486),(99,1121499123901980838),(100,995394484165582994),(102,139100435169313),(106,117570471175457090184601610),(108,8265006138415385100321),(109,8855446083206707806350),(117,74962477478983018371760262),(119,100615582834718),(121,4612231004014038671389),(128,1080982120351064176),(131,963870386419859607),(133,14497276114),(139,123707273224246),(140,132506252132406),(147,1139543211439923357),(157,1139543208486166561),(158,2434136759790973803798492227059736),(159,1825580289944514897476308764278790),(177,61479310120980861581227729059322331170),(178,15100985398),(180,1139547061005803693),(181,139104395944109),(184,9150593972439249518625),(197,9335079445721964511432),(201,87421510402183),(223,262473513392659557448776220682),(224,1121530462734835865),(225,1139547611097047197),(226,11208376454),(227,11476811910),(228,12013682822),(229,15234908294),(230,70426090750056705800208439),(231,14905419600110310195234),(232,11342594182),(233,11611029638),(234,12147900550),(241,1139548161323180205),(244,1324083581899038726),(246,1116995523670524024),(248,102266863739015),(251,1499271),(252,9076816006644751515782),(256,2129900615736198756450881027457048),(259,1116998273120755879),(265,9150693078024834195622),(266,128102769434758),(267,5387097861541171830813),(269,9150422796064212107291),(271,5801363423756776280258862247706711),(273,11678351531),(274,12483657899),(275,87421443170350),(277,1414190210337841178),(278,1116998272919207993),(279,1044959372324159670),(280,1126002723126624410),(281,16846266539),(285,623988277804297955955510034580),(286,138554371571901),(290,19647258443764787920977935),(308,1121528813534494893),(321,13429734148749316948012),(322,8892357567059663937711),(326,102266796671155),(327,100067639189650),(328,9335115471767855325330),(330,16175112417),(334,14020088496554242416693),(340,1108018015323832521),(348,9335174032858675609781),(349,1396148323836420134),(353,16980123835),(354,1080966727188471920),(355,9298280537012527620276),(356,2398346963154150572054),(357,102816619585687),(358,11806461178467179749408),(361,1139543211708358813),(373,1107986125795041427),(375,16980517089),(376,12281446446),(378,14362001441),(379,9150598490337226391704),(380,139102919508173),(387,1139513522277163178),(389,9187505471138766872729),(390,616568497062287809880083726488),(398,9335178537559492665549),(406,1085492869623161051),(418,1414162722144362522),(423,123617277192009961460531234),(424,11208351790),(444,29622040279825436784189454),(451,8043492068451037167649),(458,2150175606163349983634225616928800),(459,14794739153262386675778),(462,1080994216388550838),(468,179225227747334),(472,16617236399593237087901235419493253126),(475,118210050777247),(477,124259243778183),(482,12987070831177367224352),(495,8855301933380123099169),(496,65289669010057027776749704),(498,139105067204698),(499,12765628834200420605963),(500,1486246156249423882),(504,1121528813669064924),(508,1026944424864317652),(510,13758939278),(515,66498963705999737104867468),(517,5071189250687791061572881349861398),(518,869297543762387097),(522,981904030141407378),(538,125358554357905),(541,3547423),(545,8892357587952801079500),(546,74356870871029389695565857),(547,1085492868750647441),(548,1135039612819579088),(550,114362498146449),(551,1085492869622636697),(555,1414215499172503607),(557,247614305056154502556540813318),(558,1121531562716274869),(569,12953198638),(570,120410952876179),(571,1026944424796692625),(573,139104932995288),(580,76473782566169418208608475),(595,74357350639529033314255022),(607,168796671290074395025922142542957067337753),(609,9224218816401005461676),(610,16107913306),(612,1878034033922203674),(619,1121521666105204940),(622,188030850195478),(623,963853891262038105),(624,15168102535),(625,16711950537),(628,136902688039065),(629,1108013066850001065),(632,37783396371375504717447200),(641,14832787611),(643,1112489175263993910),(646,1026944424797110425),(647,1126020867820175507),(653,117269494288334069109948482),(660,123315045737123898500644930),(661,123314123386407213708361757),(665,2515266406971510306941989988876316),(666,27506272462998250329464861),(673,1139547061341610189),(683,1135030266232520905),(685,1135030266232520860),(686,12987016787981636984849),(687,1135028616763613340),(690,27808651550416138681237526),(702,227),(705,206716307021912),(706,1621353595046060072),(714,12765583798203610259485),(718,135255501234342),(721,1621357445551554600),(724,36573585121568231732281373),(726,136902486646953),(728,963870386419859479),(729,1117024664621220008),(730,132506319249577),(735,11585037204685372932122),(737,1026942225639629000),(738,16980582619),(740,1108003720128569491),(743,135255500832903),(744,67706930258886040453578785),(745,1121528813534494894),(746,8265109706362737270880),(747,131957301805228),(748,136905372475566),(752,222108865871918),(755,4612231016111217016920),(756,36574175444400737622622240),(757,1026941125791981710),(759,9298244508217119260839),(765,1666395639909113906),(778,623996741207381471445099364500),(779,138555110105268),(780,136355885252788),(781,138554908508340),(794,139104932995265),(795,1581201),(799,12953395246),(802,1031448022679232632),(816,36573363742594709521121305),(817,9335137963375833579550),(819,9335174027362191507637),(826,14351864145614343323654),(827,120407194837134),(828,14499438098204019736582),(829,16912449583),(830,14315123789751604543522),(831,14942159955973048975366),(832,123615100291544634567647238),(833,15089887040847405711394),(834,1013429227599626264),(835,37783396411922746716913696),(836,3514655),(837,3547451),(838,1860019085455581206),(842,3350805),(844,3514649),(845,3547417),(846,170978420654112),(847,3416349),(848,16107651130),(849,3547421),(850,3383583),(853,188570606698528),(854,86441553801713007995387935),(855,14499591230488700059682),(857,14499591248083033849922),(859,4280040989702083723286),(860,1751925546499235846),(862,15101264017),(863,4464503917492159569945),(864,10671472667),(865,5111781306087448420074736876699680),(866,36574286124867380446691360),(867,104878779373510317423648799),(868,1445687919737495574),(870,3449143),(872,3547447),(873,1107987775196881065),(875,3350841),(876,3383611),(877,3416379),(878,121509995192518),(880,13872496542762679066649),(882,86871217586206),(887,3547457),(888,9335178535360402260177),(889,136905372598445),(890,103916131229846),(891,123314123386405015691821122),(892,3318091),(893,14942313105852063088706),(894,8412584595705207955609),(895,1107989424464371878),(897,711654513233231905),(898,131951194325104),(899,1121502422637977753),(900,1008893188419747873),(901,15975290227836303171598),(902,9150593972441799458873),(904,29319845736440270485192726),(905,3514711),(907,85771705958428),(908,3383643),(909,1292583126337929242),(911,3514715),(913,76473708756653132450529452),(914,136349240836216),(918,3514721),(919,9798991978),(921,134702188298408),(922,1112509519048122522),(923,1121521666641600657),(925,123708548259985),(929,15101173958),(930,9113533846158822236303),(931,3383667),(932,3416435),(933,3449203),(936,117570471193471488694116358),(937,116010692018355),(938,102816619585670),(941,13959807111),(942,35062206468091818094813210),(945,14020088509750865256508),(946,1135039612819472588),(948,16644964472),(949,4464634533428104454169),(950,11807033205447031865376),(954,711652313672458273),(956,37783211917457661534396445),(957,1026919683100868776),(958,3394610784962370650134),(962,8892357587952868188364),(972,7932816110357723619352),(973,11678187544),(978,9113718516837315223706),(987,74961665921321318558793817),(988,8264925057129149480993),(993,29319808824933322819051542),(1002,11806208973589243494429),(1008,76473708788204719798976692),(1017,1135039612819472526),(1018,37783396371375504784556064),(1020,100065357119542),(1022,102264380375098),(1024,105562915258432),(1025,1121521666642124957),(1026,963869287847886934),(1028,119856566419546),(1029,1008912431483453486),(1031,15369126022),(1033,1126015917870137491),(1035,27808651527870649867649038),(1037,4464634531228745654297),(1039,1135006073687965820),(1040,114362498277535),(1041,136904500322461),(1042,123709487775768),(1044,9187564041576979865757),(1045,14631510217),(1046,123156980179040),(1047,8117553800061904306330),(1048,1139547610225058000),(1049,1540281106246066198),(1050,27506309415020548453507086),(1051,65894427130827613953769618),(1052,139103322202320),(1056,102266326597767),(1067,9150593984536695742522),(1077,101167352111155),(1095,1139536065151049873),(1096,123709756670109),(1120,9298276004824792498293),(1127,125359158403281),(1128,8264843959346414444571),(1129,2629919),(1130,16107372568),(1131,8154433776309922652310),(1132,157784281153568),(1133,9150666047626010296409),(1134,10551947470165694996502),(1135,112713499271313),(1136,238048629948448),(1137,2398328948755641057294),(1138,3449209),(1139,3088705),(1140,117269494288329120636485649),(1141,8264979067335235330075),(1142,1026940026482163865),(1143,26599578134303431016497166),(1144,207262304370720),(1145,9261233907786281304210),(1146,36574286124865180886564896),(1147,26106216547),(1148,13023811161199300812814),(1149,3088695),(1150,4464634531777360625696),(1151,74962477695180543993905350),(1152,14497276112),(1153,1116950988214444119),(1154,1026940026280788110),(1155,708131022280062442320593084447),(1156,8855301948774091194429),(1157,13959225359),(1158,1932094273827299398),(1159,12987016787981636935697),(1160,10551947470165694996494),(1161,1008911880251637793),(1162,109411071344656),(1163,11437526296992653131814),(1164,716158662683549838),(1165,1108005369530622102),(1166,10551974489564368805902),(1167,2629947),(1168,8154325639884241059904),(1169,125358755201166),(1170,9224398981279572779165),(1171,93469629595694),(1172,127558516924591),(1173,76472970819354333680427209),(1174,2398346963154150539278),(1175,86441553801710807428620317),(1176,123709018415257),(1177,9297870667660967288857),(1178,16175079640),(1179,1139513522008596634),(1180,2048215),(1181,118208171557017),(1182,118208171548814),(1183,11745353882),(1184,117657543163990),(1185,100617260753046),(1186,37222278495847171376844260680000602142),(1187,1139547611366039761),(1189,29319845686869884500394006),(1190,616566981956874076480680198176),(1191,4612231004014441136157),(1192,707150362641645626),(1193,29319845736440270149992480),(1194,132506252443793),(1195,2580767),(1196,37783211917454912755327005),(1197,138548264091772),(1198,123155101302880),(1199,6862904954082770862138),(1200,9150666048727602815144),(1201,1026944424931451089),(1202,139103523578072),(1203,14430109898),(1204,16926990841650492131713038),(1205,139103523578009),(1206,1139536065151606984),(1207,1139548159443738797),(1208,9335079442422825541786),(1209,9297978754048064987190),(1210,136905372655821),(1211,125359426797777),(1212,9335151504965135564988),(1213,3383607),(1214,36574286084320138514333728),(1215,2629943),(1216,2398324448454615703574),(1217,968376736571383955),(1218,2810167),(1219,185596278110254574559903609201335551545868420993204246),(1220,139105000005852),(1221,3449175),(1222,123708615418001),(1223,26599578080272879938953242),(1224,3383639),(1225,37783396384898398025883670),(1226,10588822942266880737311),(1227,7896026205551691227270),(1228,125359426830493),(1229,11806208973589243486237),(1230,8855279414832968810608),(1232,1396148323769171990),(1233,9150593984536427307062),(1234,981904030208016530),(1235,3416445),(1236,1013409981985161270),(1237,7121285480150742540412),(1238,8043645194137707954209),(1239,14315123807345938333762),(1241,139105000005820),(1243,16980558011),(1244,125359426314385),(1245,87421711753363),(1246,102815008759955),(1247,1540348726412509251),(1248,132506453704913),(1249,1292580927314640918),(1250,96217939001494),(1251,1396207697397170198),(1252,50478224155869445255217178),(1253,1414163272303042586),(1254,16980558043),(1255,120410952949907),(1256,8855148809893817745441),(1257,3416411),(1258,27808651554922486080708630),(1259,8855419042361449373723),(1260,9150693078024834457798),(1261,1558296054712688666),(1262,9150404801458388541468),(1263,123708816875679),(1264,7674737343057508827270),(1265,9150666048727602757678),(1266,119861331779735),(1267,9334921798841533825192),(1268,119860727742662),(1269,11745443975),(1270,16107421726),(1271,100617059385486),(1272,1135009371148263485),(1273,9261130318940826394688),(1274,12482723887),(1275,11678138502),(1276,121508115734677),(1277,1819479540909793286),(1278,8265123215508995563547),(1279,132505648308360),(1280,1540281106246066246),(1281,136905708314808),(1282,1966254),(1283,1425521),(1284,4612231002365173891104),(1285,15033172015),(1286,15033811040),(1287,1135030266030686301),(1288,123709823778905),(1289,1080987070167130256),(1291,9150666047630171045977),(1292,8892393620598580404390),(1293,14631354510),(1294,1711436585998450748),(1295,37783396389389902958297117),(1296,37783211994006760236449824),(1297,37783211921949166198521888),(1298,309520072027714081350872203293),(1299,227808473500905415388657041430),(1300,3039543),(1301,9298010295746184970396),(1302,1670901989187977272),(1303,37222805922695227471906260298668179487),(1306,1126002723596443802),(1307,3121529),(1308,8412728728487953268889),(1309,453138950417373309717425946650),(1310,27505460738705563997962269),(1311,869298642468610095),(1312,1121520566459113619),(1313,1693481561117065272),(1314,1693419986251063352),(1315,37783396389387154447810586),(1316,1135043456143368222),(1317,6789090952341408063631),(1318,55616786497414924738887814),(1319,16576872534),(1320,27506309415048039130251290),(1321,1116998267818156087),(1322,11843201539279130345503),(1323,13959880839),(1324,1666400589724663858),(1325,13651153631024446398519),(1326,138554975666362),(1327,8265127720761850642528),(1328,916151800548384049512738865168),(1329,609134810942670958924904456214),(1330,102266326794382),(1331,1396148323836420118),(1332,37781330205429911982964758),(1333,1116976274834137143),(1334,2398346977998295793690),(1335,136903694557337),(1336,9298280541963282972876),(1337,10671538311),(1338,1441218405574565920),(1339,96216797241383),(1340,7084369466306188484638),(1341,1112512261316673590),(1342,9298276025712023183453),(1343,68916704763853643288092819),(1345,1139548157295632477),(1346,990912328639144083),(1347,1139548160517701813),(1348,134704537428114),(1349,138554639982734),(1350,136904365760681),(1351,849264650346164774728439889952),(1352,1008911880251736097),(1353,96217066496030),(1354,1126023616599343309),(1355,132506252443864),(1356,1008911880117420065),(1357,10671562887),(1358,1139544860908855483),(1360,74357350635025433149751443),(1361,1085491219214344345),(1362,9335115471767989592245),(1363,16443482301),(1364,1008911871862104089),(1365,7084252354570109820987),(1366,16711958729),(1367,68916926097749931902288020),(1369,131954281717904),(1371,1026944424662982860),(1372,864795044787683484),(1373,74357350639529031300923560),(1374,1121521666642092236),(1375,1026942225639669902),(1376,1116998273120706712),(1377,9298280541963283046600),(1378,1026944424931451080),(1379,16510574779),(1380,6789090952341408063623),(1381,13872496542762007986201),(1382,810742502202261534),(1383,1121531561642565801),(1384,111063963394207),(1385,132506252296390),(1386,1013393482733314071),(1387,15101264077),(1388,9298167937122211668057),(1389,11745353875),(1390,981886984019738766),(1391,12953518253),(1393,139100771573917),(1394,119311374639250),(1395,6973711533059362496566),(1396,563003285641371677),(1397,32039338462675541940060166),(1398,1108003719927636118),(1399,29319808829440772280672285),(1400,1126020317460406426),(1402,8855401009271242760281),(1403,136905574121656),(1404,135253957615782),(1405,9187586557925178097814),(1406,16926990841650492131688462),(1407,11806479192865420607517),(1408,29319698144468883111936022),(1409,1026944424662892697),(1410,1441218405574377497),(1411,29319698112917294823981078),(1412,29319698112917294823981070),(1413,10551803340134145040406),(1414,9335178535360402260172),(1415,1116995523670302840),(1416,14430126230),(1417,37781108803954885181751310),(1418,96218677321870),(1420,29319845736440270149648410),(1421,4280086028447740739658),(1422,900821639964467334),(1423,124806851977367),(1424,1544765462205054998),(1425,36572035410387666330664985),(1426,16926990841650492131721238),(1427,5276061572044207415318),(1428,139101174431901),(1429,135255098466470),(1430,9335178538109181067445),(1431,1139536065151606992),(1432,16118735366069781337302544433209884686),(1434,14497276038),(1435,819754099772031030),(1436,1017931725500956806),(1437,1544764912113598486),(1438,227808473500905415388657041433),(1439,10551929453568162258970),(1440,119861197537484),(1441,8264852999535111446559),(1442,103371201177208931308200006),(1443,5071144679706560527158242707767318),(1444,1108001519159402643),(1446,16107405340),(1447,123708816728209),(1448,135255098253447),(1449,136905574195416),(1450,36574286156395326617550880),(1451,1130540411842740422),(1452,1121521666642092241),(1453,86445058993852977741291542),(1454,11437373169657520209951),(1455,1697892797673570336),(1457,14429675667),(1458,9150598488137800417432),(1459,986394433817034909),(1460,1117015867454570701),(1461,15168364710),(1462,1139547609419407541),(1464,15101296785),(1465,1139531116342124698),(1466,596758433233301074223644999712),(1467,9150373276264687738911),(1468,1139543211977171160),(1469,1026944424864284817),(1470,19647258430245742634549270),(1471,136904365695145),(1473,76171514222277364228300984),(1474,86745666869564125003120662),(1475,4612231004015582208029),(1476,27808651554922487624187926),(1477,36573400654127492019470361),(1478,2048249),(1479,1139516821147631786),(1480,27808651527870649867649046),(1481,37783396411922746716946464),(1482,138555176788137),(1483,9150449853955188408377),(1484,17833722122367609568706582),(1485,100067236438150),(1486,1026944421843902609),(1487,12618009843415447429145),(1488,2048183),(1489,118208171483271),(1490,16779255991),(1491,931024605758134528723592339478),(1492,10551929440373620023313),(1493,124528657263935275810693152),(1494,16175079644),(1495,3615971714397513334806),(1496,226503757856800),(1497,8855306451275415355536),(1498,136905372663992),(1499,626473226929687871399392805064),(1500,12765709898994048819229),(1501,9335178537559157080276),(1502,3039579),(1503,626465367804920604102992543777),(1504,1008923974476578905),(1505,8117522254520862875800),(1506,12282224775),(1507,1108003719927160967),(1508,126035128903319903525101618),(1509,106115020071065),(1510,900812294048522374),(1511,135255097679911),(1512,113652309244507547402698824),(1513,9076770979996205572249),(1514,1139536064882999453),(1515,864778000343892001),(1516,10671538321),(1517,100615985487958),(1519,12765561280206010277917),(1520,1108018014652539078),(1521,132506319511753),(1523,136355549823191),(1524,1666526483470696498),(1525,12214255663),(1526,37781108803955435071840278),(1527,136905573990601),(1529,14161338519),(1530,6715331001493094449206),(1531,124825907809688310046449686),(1532,9076811512392046551190),(1533,29319808829440770737152026),(1534,132506989699153),(1535,118761685434503),(1536,9224214310052061986962),(1537,1116992773347090489),(1538,1026944424058912921),(1539,9335079428127496331421),(1540,134702658142387),(1541,4611951761044053139481),(1543,1085492869623152855),(1544,8412728727388911403209),(1545,138554640179401),(1546,2398328961401299927062),(1547,203421664428114),(1548,1026942225773822109),(1549,15571108055),(1550,9076843043635678527656),(1551,9076748446053338235030),(1552,102266863607943),(1553,1666400589724794962),(1554,118761685704839),(1555,1121521666105114777),(1556,14020088505352482938909),(1557,1116992771535577142),(1558,11806479192865622130720),(1559,12987052816778589241376),(1560,1441220604597854240),(1561,1139547610493149365),(1562,9335178535359059812533),(1563,9261369030620590309532),(1564,9224218816401273946282),(1565,106114952863791),(1566,9076640358011872919699),(1567,135255097991303),(1568,26296534905579585849786399),(1569,114859759342597481028821024),(1570,1126003273486229651),(1571,37782289463144991374442527),(1572,1026944424931295389),(1573,616566981956874076480680189984),(1574,138554640113865),(1575,86441553675610017862246425),(1576,139103322177693),(1577,9224398977979896774798),(1578,9335178537559492362413),(1579,10671571089),(1580,8412728726288929980573),(1581,1026944420635943057),(1582,1126002723327918234),(1583,135804719145014),(1584,16107618358),(1585,12215181455),(1586,1544767111539646486),(1587,136905372745943),(1588,29319808829438021958082586),(1589,1085492869623144601),(1590,1126020867820273869),(1591,12619041168280206852168),(1592,11584825526706189361181),(1593,10551929453568162258958),(1594,8855148809891133005857),(1595,15237947404190225203287),(1596,8117553796212673691791),(1597,13960265743),(1598,132506319511734),(1600,57491260978446982670728657867993333766),(1601,990895282651816076),(1603,26599578080275080573018134),(1605,1126003273486385299),(1606,986375739837407374),(1607,8117486213078185050256),(1608,26599578080275080573018137),(1610,12987052816778924843040),(1611,19647258389713345988214801),(1612,16510402726),(1613,711654512695975969),(1614,9335079442422691332250),(1615,9297870667657008095262),(1616,2398328948755641090062),(1617,16174891209),(1618,5050929127934261315144297748938774),(1619,8412683688093364248721),(1620,8265109706363072823392),(1621,12013723782),(1622,119860056416415),(1623,101167352111254),(1624,8080619775119255486618),(1625,96217066487942),(1626,8043645190835213647905),(1627,1441187618846122001),(1628,118210050646163),(1629,118208171532312),(1630,1135044011470029011),(1631,13651113082135461191735),(1633,188022327369750),(1634,1108003720061845646),(1635,986391685037899935),(1636,121510397894802),(1637,9224358442834471370898),(1638,14497276047),(1639,37783396497499936803749944),(1640,8264857501485405192288),(1641,1121531563320557734),(1644,13959946375),(1645,76170739364449023159402641),(1646,9335079445721964478668),(1647,96217938935942),(1648,14832845003),(1649,8412584594056007590023),(1650,87421443252359),(1651,12617969311018801094687),(1652,8265006121920630620221),(1654,990912328639144093),(1655,102815008792726),(1656,8855274911783164182555),(1657,12987070831177165439005),(1658,26296202859679909463449614),(1659,1026926829993582727),(1660,837768498281513018),(1661,986391134678106271),(1662,96217938993287),(1663,120407194804371),(1664,56826413423925238221193362),(1666,864790096045736000),(1667,1008889889145757720),(1668,58034896418080613427060769),(1669,1441187618577784864),(1670,58035339139943329654644769),(1671,120407194837142),(1672,1126002722790916142),(1673,8080538682834816122944),(1674,8264857502583775559738),(1675,9150593986187641815192),(1676,16846225574),(1677,118208171581587),(1679,8265006138415116664865),(1680,53174069194956872113651094953457352726),(1681,7932924208295196319910),(1683,9150449852304378183814),(1685,56826413423925238221193367),(1686,136902151200949),(1687,9335151511560124850348),(1688,9335178524913632428186),(1689,828755250437603476),(1690,554655172754491303161277718551),(1691,15570878630),(1692,1026944424327389329),(1693,1085466477988134942),(1694,36574286124867380379582496),(1695,7969898747490334834833),(1696,131957033476281),(1697,10603585566),(1699,8892357587952868196564),(1700,9298167939323516395550),(1701,1425515),(1702,11678236702),(1703,916150590515489564037988368414),(1704,114362766712977),(1705,105563720744993),(1706,9298167906338033598497),(1707,85222285762590),(1708,1117024664621293736),(1709,100615985487896),(1710,1117015863091470423),(1711,1117015867252736089),(1712,986380138286637190),(1713,1558295504688332826),(1714,121510666363088),(1715,1008889886528970839),(1716,9076635854963142459558),(1717,7121294485151041167390),(1718,6862873374452841963543),(1719,1085473625149259806),(1721,11585118260681968443421),(1722,14429708423),(1723,9224218816399394660486),(1724,896308694488260742),(1728,1026944424528707788),(1729,76473782548150619974631605),(1730,8412728729038447386839),(1731,1000285777286429109445917474850),(1732,91819892392071),(1733,29319808829440772549115933),(1734,102266930913449),(1735,1139548710609158337),(1736,14497276054),(1737,100615985537171),(1738,515043205641529215043431448602),(1739,7084252339176946802713),(1740,9150693078024834056358),(1741,986380138286530694),(1742,26296202859679909463449626),(1743,5111721883150033760222099974701082),(1744,824254949747777678),(1745,8043483027159472398353),(1746,96217871818782),(1747,106114952863856),(1748,1121523862846480534),(1749,2398324455051618361358),(1750,8412526041763293757582),(1751,1026926829993582734),(1752,1008911879848075288),(1753,824246153319178382),(1754,103371422700298189270614038),(1755,26297162157928485549760526),(1756,1085492866602918063),(1757,1135039612819472525),(1758,9150693080772875026582),(1759,1008911880251703329),(1760,103371201321342811081539606),(1761,10551974491763392094230),(1762,75264709154587797827715240),(1763,864770299802165273),(1764,8412557571359201657000),(1765,1026919682631073959),(1766,135255098253481),(1767,1135039055613829232),(1768,3914950763908924189811467533164577),(1769,75565907353110006476292252),(1770,8855446079355061403737),(1771,74357350617011035043365014),(1772,8117540284311528013854),(1773,12618117932005862875158),(1774,120410953351373),(1775,4462655062553335355883543145414800),(1776,136904768766118),(1778,1031447472856350753),(1779,101167352135855),(1780,537320986753730234229943689230),(1781,1139513522210095258),(1782,9187564040474582171816),(1784,292764214899236889),(1785,98967590600810),(1786,9224218816400804126867),(1787,1026919682631098536),(1788,9798991919),(1789,9076626847213997572243),(1790,9334894775043202695302),(1791,11611021358),(1792,14631157850),(1793,5756041750216765349921),(1794,16643981359),(1795,3039519),(1796,1008905284121591904),(1797,702645114417979425),(1798,66498631651092863611281552),(1799,1008911879848984609),(1800,9150593972440189042721),(1802,1008893188151312417),(1803,132506252296334),(1804,11437373169657520111647),(1805,16107708589),(1806,120407194837127),(1807,11806208974138932191257),(1808,123617129618052973334986786),(1809,131956428595296),(1810,16107962464),(1811,5111721883152100232445456947511441),(1812,309514329630169990502728065046),(1814,10552181672741024563231),(1815,16174817326),(1816,7932928700348475007112),(1817,122408351372412926619615298),(1818,9224218816401206624403),(1819,102815008792721),(1820,106390084357094681826557981),(1822,12885426223),(1823,96217939001489),(1824,12886327360),(1825,9076635854963142344851),(1826,100067639189653),(1827,102266326794375),(1828,37782510941183411803652118),(1829,136905574195384),(1830,9187586568371209437337),(1831,11745353878),(1832,12618117929805699014681),(1833,131951596265496),(1834,1026944424595398801),(1835,12618009843414642122777),(1836,29319808829438023770046493),(1837,100616723611694),(1838,103372308143962049745707030),(1839,125359426863257),(1840,8855256894083166822423),(1842,15168102569),(1843,9150449851753615007760),(1844,1107986675685015686),(1845,9298140877039728304144),(1846,8855419025868774957083),(1847,26296313540142702453317658),(1849,596758430023418982762189094944),(1850,299610809352780439751368302624),(1851,9150449851754554531870),(1852,10589133718129631256608),(1853,79167991570447),(1854,95667175546895),(1855,9150666030035837517881),(1856,65894353177197784689008663),(1857,11843201539279130247199),(1858,26296534905579585044480031),(1859,29319661151888348744564767),(1860,20771215915288153484462613428554760226),(1861,94905288935630121780789279),(1862,8892339555958011396129),(1863,981886983952621703),(1864,9298239938639344410715),(1865,9335043392731394293913),(1866,8264983604474263158880),(1867,9187586552427283947670),(1868,7084261373318934568993),(1869,113643491624268673533354039),(1871,6973711525362110013470),(1872,68916704736806203980669064),(1873,64987511238522682488291475),(1874,74960116241692341310070841),(1875,810742502202245148),(1876,1080962878159519856),(1877,13651032017342168522807),(1878,616566683046265496742223143065),(1879,1135026959979126877),(1880,58035339135439730027274273),(1881,125356406562984),(1882,6862873421734660751393),(1883,10551803340134145040398),(1884,824254949747802259),(1885,9335178535360402038965),(1886,139101174407321),(1887,8265006123571576201249),(1888,1441218405574451232),(1889,131951194325039),(1890,131956428505135),(1891,12953436329),(1892,7416487435122425118868),(1893,1085492868750590150),(1894,8855301930079440609313),(1895,67706967156870089911959585),(1896,106692020515468872425857046),(1897,9298023790046486437952),(1898,8265010639266368323617),(1899,1966127),(1900,1026938924285812886),(1901,37783396411922746649837600),(1902,356554237623604547965805649945),(1903,810742502202146832),(1904,54408008319310178454085665),(1905,309521583406471141105158324253),(1906,4543737650481146651058823999266847),(1907,98967590600817),(1908,76170370100764090078830625),(1909,8855139800492855271457),(1910,131954281111616),(1911,27506309415035391927640086),(1912,5111706994017462670648486566035478),(1913,1008889889078911009),(1914,8117414164280441520276),(1915,990912328639291546),(1916,124257297686697),(1917,16643981425),(1918,1031429878388105249),(1919,132504439890062),(1920,8412728727938801524939),(1921,986393883255758912),(1922,702645114417717281),(1923,26297162157928486757777430),(1924,16980074679),(1925,1080994214375129232),(1926,10200932376),(1927,127558516924462),(1928,9150693078024833876102),(1929,7969961829224621981831),(1930,5387097861541171830809),(1931,100617059221555),(1932,119860459257998),(1933,684613670927802423),(1934,711654512695713825),(1935,36573400654127493898756127),(1936,27808651527885493341773846),(1937,1008911880251326497),(1938,8265123235304366096417),(1940,1008885488482263073),(1941,1950127362490720288),(1942,8264929567876005888033),(1943,864778000343957537),(1944,5829873750960857423900),(1945,1008911879848673313),(1946,118209513775255),(1947,609134810942670958924837101590),(1948,1026944424528289937),(1949,76169447853639547732762748),(1950,123709555286161),(1951,135255299637422),(1952,7969961800084342595720),(1953,8265010635967833505825),(1954,1116988926265016440),(1955,968379484746276928),(1956,64986662602727998372716577),(1957,9298023790048297885727),(1958,968376734893449369),(1959,123709488234649),(1960,16980304059),(1963,138005421367465),(1964,68010047157495888950247560),(1965,972877035583225992),(1966,806240551976616082),(1967,9335065932722649694272),(1968,72846082531392026856136735),(1969,124258102993062),(1970,13289054374),(1971,124258102993071),(1972,1017931725031071895),(1973,136905372737709),(1974,9150593986729276547159),(1975,26297162157915291007500302),(1976,26296313544650700127199261),(1977,26296313544650700127199258),(1978,1400667868462891030),(1979,1139548159443673269),(1980,16174620718),(1981,7084369463005371957271),(1982,1139536065151565969),(1983,27506087995559712257204238),(1984,1139534415615557660),(1985,702640713820807199),(1987,8043645190834743615543),(1988,8043645194136902647841),(1989,1292568831142920221),(1992,103372308143979641864503318),(1993,8264843959344669401113),(1994,4543710409148386094868209466605594),(1995,136128400686889749762659555718424179056646),(1996,968379483269816384),(1997,1026944424058880157),(1998,9597673518),(1999,7084265882966949937216),(2000,111830250545357214578073655),(2002,16107700288),(2003,16174424110),(2004,12765556771658043711519),(2005,12765556774406822780959),(2006,100615985512583),(2007,12282118208),(2008,959382729375531144),(2009,12618117935304398225478),(2010,8855148803294063091727),(2011,74357534931311790071791766),(2012,9150296712871999447073),(2013,14832738439),(2014,309512515282083774287235506198),(2015,100615918420001),(2016,1026938923211997329),(2017,7932816107058651471905),(2018,8412584596254762442899),(2019,1112489723073446008),(2020,118208171458695),(2021,15168364583),(2022,66497856869814173953056908),(2023,7890565457472423925014783756255249),(2025,11437526291493953937430),(2026,37781108803955435071840270),(2027,75264635128894884081246356),(2028,1026944424931360910),(2029,36573585103541737588310047),(2030,833266548525621398),(2031,842273747377504403),(2032,9261387053815729348779),(2033,1130536013527793830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521488 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109442d885711e9 0x2e5c3cf8031089e 0x2ff4316435590a6 0x1d3439684b90ada) (w 0x1ea21aec7470eae 0x32fc1ae8a970042 0x77c15a876b06aa 0x49c13381690276)) (q (w 0x3154338857d0552 0x77430c84910bfe 0xdd4169866f0386 0x23d2010c4930b9a) (w 0x109454b889d0972 0x8443682df0062 0x49c133816b0276 0xdd4169866f0bfe))) (q (q (w 0x42c00c40218b9a 0x120c09382b50042 0x19bc0e181dd0c32 0x862e6837505a6) (w 0x2314093c2571a95 0x6a010c1c30042 0x28f4430416984ae 0x70e45087cb10ea)) (q (w 0x4ec0b5812714a6 0x9a432482670042 0x9a2010c2b50afa 0x234444e41278afa) (w 0x9a65af862e8277 0x8415a812703c5 0x49e16f82688043 0xd2c0f1c5c70cb1)))) (q (q (q (w 0xea438086b30d5e 0xb4e0ff83c3003a 0x34ec6fd86ff1549 0x2a4c33881f31fc6) (w 0x37621aac07b0afa 0x17c45ba84b10972 0x11c2cc87dd14f2 0x1ec63e824d04c2)) (q (w 0x8433186490ce2 0x3f8a126c07b0fb2 0x244a1aec57d18c6 0x93417783659daa) (w 0x1f640108acd06ba 0x97403d807306aa 0x20ac4ff424d8afa 0x37945ea803b0a8e))) (q (q (w 0x221aacdbf1226 0xd7655782ff060a 0xd742c58d8f1365 0x16405b8173014a) (w 0x33400682711c2a 0xd54011863506e2 0x9c438443558aaa 0xd561aa83759522)) (q (w 0xebe4ae81a50015 0x3041d7826d000d 0x564138805902e6 0xdc42aa854706aa) (w 0x3432783751356 0x3a3401180cd0c6a 0x69c1318e40801b 0x98c50640599226))))) (q (q (q (q (w 0x34489805902b3 0x244c1318d4c801b 0x2f2c6b74059801a 0xdd400680591d1a) (w 0x363c1b889b2801b 0x342c588a91dfa 0x177c45a400d86ea 0x1e2c12f80598036)) (q (w 0xd5645487e9034a 0x94c1bac2591599 0x17743eb825f06ca 0x2e6a1eac00d0fda) (w 0x3d0c50344058046 0x346df88ad0813 0x1f3a21cc17f0aa2 0x120e3e287bd1e3e))) (q (q (w 0x6543cf89d50f4d 0x3cf441884b10906 0x33456a87030896 0xb0c17a8b430046) (w 0x14644b6817f1e5e 0x120e0bf8b430a76 0x123e3d581950f91 0x123c2418d391b01)) (q (w 0x1c0c5a185490a9a 0x68421c448382fe 0x6c0068e530906 0x120c2a88dbf1e86) (w 0x9843cd443982fe 0x1e32241cdb111aa 0x9846a58a0d036e 0x123e2a8848304e2)))) (q (q (q (w 0x9fc41982d71641 0x218c4518dd51652 0x243c3c344918586 0x1c4c3968db51066) (w 0x159e75a885a8a7f 0x12ec6af83011c11 0x159c53386cf0a7e 0x97c1c4820b05ae)) (q (w 0x12442ee801b04a6 0x33406982c306e2 0x120c24782f50046 0x3782247c5510a8e) (w 0x2ebc1d2857b0b56 0x8b408881e510e6 0x299c16082dd1f0e 0x36d229fc27f056a))) (q (q (w 0x2ab22bfcdc10372 0x22741d28eab0af6 0x15fc25d8d5f1152 0x1b3c36587130e92) (w 0xbd415a8d350a7e 0x13e40948c568a7f 0x22a421a844c8b5f 0x18f432e8ba48b8f)) (q (w 0xe9477985c707a2 0x357c454886f14f6 0x1ac25884bb0982 0x155417a84830a7e) (w 0x123c6df85530a8e 0x16bc77943d18aa2 0x36fc44e886f08b2 0x16ba260c70f13a6)))))) (q (q (q (q (q (w 0x13046e38cb508b2 0xf442bf870f13a6 0x14642a382f50906 0xf462a8848f1b7e) (w 0x7dc260cebf1001 0x3bca2bfcdbf0372 0x32c2bf886f17b2 0x347c29f806b07a2)) (q (w 0x154c2a385550906 0x2b8c2a8848f1b7e 0xf462a8848f1b7e 0x120e68d8ba31001) (w 0x36fc6d8886f1b8e 0x6a247c3d10aa2 0x97c5d182711d86 0x3f0c4ae453f9a36))) (q (q (w 0x16be7e481910aff 0x188c6eb8bc70afd 0x11b42aa85510b5e 0x14fc2a385531a36) (w 0x6dc3c5457f87a2 0x14fc2bf88a90f56 0x10e41ea83d10aa2 0x3dc65443d58aa2)) (q (w 0x6e44548ca681ef 0x36fc6d8848f1de6 0x154c2aa83d107aa 0x6e47c943d18aa2) (w 0xf546cb886e87ab 0xf3c22643d59b62 0x6a43c18f3d1a72 0x21cc3df87a11ebe)))) (q (q (q (w 0xf441ea85491e5e 0x16e038805a889b 0x123e3d581ab0f91 0x3df41ee8d3900b5) (w 0xf54797848f00b7 0x1134247896d1e0a 0xf441ea85490a9a 0x16e02d896c87bb)) (q (w 0x11362a6854907a2 0x34c59e811113a9 0x97c79f41118262 0x44417a80230c46) (w 0x1eac3e489e719f2 0xf4428c81e103b6 0xf741328023019a 0x227c02d444d889a))) (q (q (w 0x14ec2a483d1089a 0x6a43d3405b8a9a 0x1e02226c7870f8a 0x33417a82c30222) (w 0x25b460881a90046 0xf7428c81a90f16 0xf4429d844d0a9a 0x1f2429d892a891f)) (q (w 0x14fe2478f8107a2 0x1f3c33285ab15ed 0x15fe16b82e30712 0x1f3c25885ff17dd) (w 0x1d246ed88330bf6 0x299c36786cb0e26 0x34c3de827f0afe 0x3e0429f82f50586))))) (q (q (q (q (w 0xf7401180cd091e 0xf4429d805b089a 0x16c17788d480b7 0xb0c08887da80b7) (w 0x1ed42258d8105ea 0x1fa43cb87e30e06 0x14ec2a6805b012e 0x3341e884390a32)) (q (w 0x1ee202dc3dd0046 0x97c77581118bba 0xf741e8805b04e2 0x97c08888ac8873) (w 0x16c21c83dd04e2 0x6a43e3411187a2 0x44470587890f52 0x63202dc3d100b6))) (q (q (w 0x4ec088ccff19a2 0x4ee161885b0252 0x4460888a9b14bd 0xc7c75585bd1155) (w 0x1c8438e868b0e96 0x44444e845917be 0xb0c42d827f0276 0x33402d851905ea)) (q (w 0x202a088c7c70046 0x34ca09dc2ff1416 0xdbc1b58e0913f2 0x3b40c6813b0712) (w 0x3a9a088c05b0222 0x3b1a09dcedf0362 0xdbc1b5813b04b2 0x2a6438481110712)))) (q (q (q (w 0xf461338e1a86d7 0xdac18282ff0276 0x16c54c87090222 0xbbc01e82748223) (w 0x16c08883d10482 0xdae7738ea884eb 0x9d400d825904c2 0x9d602d8ebd07a2)) (q (w 0x341476f81af1d4d 0x62c272896487a3 0x152402d83d103b6 0x25aa0c5c2750222) (w 0x16c088818b03c2 0x62c0ef896a8317 0x1af2088c11100b6 0x3c7c17a818b89aa))) (q (q (w 0x191444f89e719f2 0xf444781e103be 0x8c066853b0a32 0x1cec7c081991ebe) (w 0x16c39d809700b6 0x11645c4403d8222 0x22b412f882c819b 0x177423942758336)) (q (w 0x9d613a87cd07a3 0x2a4413a83d10fd9 0x36088803d001a 0x2f4213acd31177d) (w 0x211c7198c2b0e7e 0xf46472884f107e 0xcd40bb82a31c89 0x1d4684895c8547))))))) (q (q (q (q (q (q (w 0x10e6150828c87bb 0x119a225c6011035 0xc5c2fe444d8902 0x16ec37787470702) (w 0xe544a987310e4e 0x12e422c8c951632 0x123e7018800862f 0x2c4ae81bb1001)) (q (w 0xd601a811c8a7f 0x314419827f1675 0xaac6e245498962 0x97412b8bb516a6) (w 0x15fe53e88ae8557 0x16be0f780c71b19 0x92419c8cab1389 0x7d432481c5029a))) (q (q (w 0x17ee1078d588b8f 0x33641dc859b0be2 0x182c56d81c68c17 0x171c2be807b04a2) (w 0x171e00d89b70c3a 0x2b6c66f81f50c15 0x2d42305c61d0afa 0x182c56d8cdf0afa)) (q (w 0x18f656d8cde8c73 0x6a322c6011485 0x53c3fe465b8c72 0x27c4555887a8cbb) (w 0x198e29389da8cbf 0x22d2041c0831eb1 0xa5445c46658bb6 0x339440742958cca)))) (q (q (q (w 0x3b841aa813b19fe 0x22a40ef81db03c2 0x163c33483710ab2 0x19c44c482950b1a) (w 0x352a09dc3a10746 0x4ac3f488b5127e 0x1cc434589cb0252 0x188c45e8805192a)) (q (w 0x21243e4813b0c3a 0x76c0f0802306e2 0xcec14a88a903be 0x14642c6858f0cd2) (w 0x4ee42f86711312 0x22f475283171009 0x78430e86250c46 0x220c40681df03b6))) (q (q (w 0x379218bc2951152 0xa546a58317127e 0x77c0f081db1a0a 0x5b42a3889f116a) (w 0x78442f813b06ee 0x16342c7866903be 0x4ee33889890a32 0x212473a86231125)) (q (w 0x6cc4c485190676 0x163c33483670f92 0xa5445486710b1a 0x76c09d89e71a0a) (w 0x187445e81df03c2 0x199445c413b8c4a 0xc5e130805882db 0x230447a8ea510e6))))) (q (q (q (q (w 0x77c0f087b70c4a 0x5b42f9842503b6 0x22a445e858d0b16 0x4ec30e8623052a) (w 0x339448c880e86ab 0x1f243d58edf010a 0x379457481b90376 0x1edc2f983171a0a)) (q (w 0x22a42c6858b02da 0x76c09d881f052a 0x188c1aa81e103be 0x280c75240858c3a) (w 0x13545e9413b85ae 0xd5629e8cec862f 0x38621b3c4b10c59 0x16644028acd03ca))) (q (q (w 0x1b9c60d863912f6 0x98c3c581bb070a 0x76c68280850b16 0xa5445481df03c2) (w 0x21415a813b0b12 0x77c0f081db1a0a 0x2144948848810b 0x21602c858b0b12)) (q (w 0x4ee16f84b90bd1 0x5b4130808502d9 0x216447805980b2 0x5b602c8c050e05) (w 0x2fcc0e58b6b1995 0x13fc28080a9004e 0x77e74c895c83b7 0x2a407781f70209)))) (q (q (q (w 0x127c61286e481df 0x1c6a077c0ef0152 0x36fa0f0c8dd0272 0x2fcc7b242958aee) (w 0x16429e8e5e86ef 0x21d473c88608743 0x69c43b43a39a96 0x1626251846e8ab3)) (q (w 0x27da2c5c0a906ee 0x1edc477805d13de 0x74c4a081d1038e 0x3ebc4ae81a703aa) (w 0x188417e8e688b1b 0x397a2c6c4530b1a 0x163402c83ad158a 0x128c01781050b16))) (q (q (w 0x2a406580ef06ee 0x13fc1f58a3881df 0x16ca082c059083a 0x34dc21b843d041e) (w 0x9c017802d0eb6 0xdde07780a9021a 0x139c08289630ae5 0x9c017810706ee)) (q (w 0x16407780a9021a 0xdde56c88cc820b 0x107632f89f110a5 0x11422c5c4410bf5) (w 0xf5c30e858b0be2 0x162e647870888a3 0xff464c84511a6d 0x9c017802d14ae)))))) (q (q (q (q (q (w 0x41407780a9021a 0x1e24735856a81df 0x2a4077846e820b 0x43616e8a6881df) (w 0x2daa1d7c3af0dc9 0x3be077857d17e6 0x2fcc6668af91989 0x114624f8901094a)) (q (w 0x15ca252c57d18f9 0x12064bb848108fe 0x2b1420a458d80b2 0x42449885770aea) (w 0x15da20ac0590152 0x163452b8415093e 0x2a46648570882b 0x2b94077841501fe))) (q (q (w 0x3bc20a80ff0152 0x127e5ed80ee882b 0x105602c84810829 0xb5c1748fc7059d) (w 0xe9c35584968903 0x127c25d84530196 0x3ebc65584810372 0x3bc07d8bf31ab6)) (q (w 0x2fcc58f8f630152 0xba4355448181de 0x3ec240895c892f 0x3ee20a80ef0152) (w 0x6a20ac1e5124d 0xfac2344481927e 0x142c0c74469873e 0x424234807707da)))) (q (q (q (w 0x11a607780fb0152 0x11a222fc45f08a1 0xe7c1f6445188a2 0x1146234845f08a2) (w 0x3a422fccdf13ed 0x114607780a908a2 0x14540ed805918a6 0x9c0fc41db88a2)) (q (w 0x231a234c0fb0846 0x212c462886114b6 0x28146a58749197a 0x11a41d3849d0e1e) (w 0x642be84530196 0x2a4235847f01f6 0x19c422880ef127e 0x76e0ed864b0c8e))) (q (q (w 0x3f42518ad11671 0x114407d80ef03b6 0x114421140fb8afa 0x3ee07d80ef0312) (w 0x2a407d802f08bd 0x2a42c440ef81de 0x333421140fb81de 0x3bc4f280fb08de)) (q (w 0x2412077c0a908a2 0x3ee02c84a1099e 0x3ce20c4c05918b1 0x18041bb41db80b2) (w 0xe521bbc62f0c66 0x228444288111d5e 0xe9602c83a488a3 0x25b222fc05912d5))))) (q (q (q (q (w 0x164476446980b2 0x127e02c8a7e88df 0x2ada250c05912ed 0x16447f44a380b2) (w 0x162602c89048a17 0x2c0a2c6c0591579 0x164004458f80b2 0x1e02c80068013)) (q (w 0x135a2d9c05914e1 0x1645db44d780b2 0x18e602c8c0e8c5f 0x306232fc059119d) (w 0x164613466580b2 0x1aae02c8b588d1f 0x248a358c05917a9 0x16462946b580b2))) (q (q (w 0x1c6e02c877a8dc7 0x33da38ec0591939 0x1644b8473b80b2 0x1dce02c8d388e97) (w 0x258a3bdc0591a8d 0x1644e0478b80b2 0x170e02c85c28f2f 0x37223cdc0591b5d)) (q (w 0x1646eb47ab80b2 0x1ee602c88028f6f 0x316a286c0590a19 0x1646fb47c980b2) (w 0xcb602c832c8faf 0x2a823f4c0591d95 0x164780480380b2 0x202e02c8ac4900b)))) (q (q (q (w 0xc2a406c0591891 0x164223430b80b2 0x203e02c8978888f 0x2dea40fc0591b59) (w 0x164603482d80b2 0x113e02c844e9063 0x3602424c059157d 0x1644dc485f80b2)) (q (w 0x1e9602c87a490e7 0x2aba441c0591d65 0x16421a488d80b2 0x223e02c8dca886b) (w 0x129a142c0590509 0x16437e44a780b2 0x122602c84888dfb 0x2492449c05919c5))) (q (q (w 0x16404e489b80b2 0x227e02c8cda813b 0x36e239bc0590e6d 0x1642f548a980b2) (w 0x22d602c8b9c8bd7 0x2b0a45cc0591fb1 0x16455d48bd80b2 0x233e02c8dc49183)) (q (w 0x3f121fcc05907f1 0x1647cd48d180b2 0x23fe02c8fc091db 0x31aa480c0591cbd) (w 0x164221490580b2 0xfc602c83f08887 0x20a223bc05908ed 0x164597482980b2)))))))) (q (q (q (q (q (q (q (w 0x248e02c8cdc9233 0x3b62492c0591809 0x16403f492b80b2 0x24c602c8e5480ff) (w 0x2662040c0590101 0x164411494180b2 0x1e1602c87849047 0xd724a4c0591d41)) (q (w 0x1646c2435d80b2 0x16602c82aa92a7 0x3f4a155c2611419 0xaac711496381a6) (w 0x98471242ab9156 0x44c7cb811492cb 0x2f2c1ba496b87ee 0x369478e437584a6))) (q (q (w 0x25c606f84dc92db 0x25de1c783911845 0x36424bcc2610bb1 0x352a085c10b01de) (w 0x135c085498984c2 0x25c24bac9751333 0x182c3a687df0e26 0x1874444887d12ee)) (q (w 0x40ff80948c17 0xc7449140018726 0x12c44408a97087a 0x386400086331d36) (w 0x1c544c886d10eae 0x171c3ef80df1986 0x222416f860b1116 0x19cc49c861d10fa)))) (q (q (q (w 0x9044c488690bc6 0x194470f87a28003 0x1f0444085f7089e 0x149c28f86ef0e92) (w 0x330c2b287150e1e 0xe441c6838b01be 0x196c3ef4095871e 0x9044c48869012a)) (q (w 0x192c43f86491116 0x28b44bb40958002 0x12c42d0888905be 0x21f40858c1b18ce) (w 0x4324888b012a 0x352c2be898910d2 0x37c72787de8003 0x1d343898cc30196))) (q (q (w 0xe3c1c8827f0bfa 0x2560008d4b10aa 0x377402e8f7f10fd 0x220421983fd034e) (w 0xe3c1c684d508de 0x36aa1c9c10b076a 0xe4c3d1805d04fe 0x442a809510fa)) (q (w 0x1f022e3c98910d2 0x2c1c094812b191e 0x121c24584250882 0x171c2c483fd0842) (w 0x42c25883b51102 0xe4c3d1819f019e 0x442a809510fa 0x2b4a243c98910d2))))) (q (q (q (q (w 0x78443f8487100a 0xe4c3d1819f019e 0x2624434838f071a 0x42c1da800110aa) (w 0x2602000c09510fa 0x16743d1839383ca 0x32c076843d1de6 0x24ac41082630be2)) (q (w 0x188c1da80010fbe 0x21a46a5809510fa 0x5da000c8851312 0x3ea204ac6650292) (w 0x26fa243c38f071a 0xe14434448b8962 0x125438a86ef04c2 0x171e1c7838b0972))) (q (q (w 0x182e44385dd104d 0x3eca328c4d30215 0x22123e0c38f0716 0x600088870bb6) (w 0x121c27e86c10fbd 0x15c227ec38f071a 0x352c44246c19232 0x3fc35a807b100b)) (q (w 0x250a491c001107e 0x20fc402807b1b42 0x2ed430549718002 0x22243d182fd195e) (w 0x1f0406584b10976 0xe2c43e84dd092a 0xe2e000883f071e 0x17f43a687131246)))) (q (q (q (w 0xe3c1c8897104f2 0xd0463844959102 0x42c32f896689bb 0x1e8e12088048c17) (w 0xb5c3a48c171bcd 0x21f41c585c70e1e 0x221c2d28b6b1112 0xe442be89290bb6)) (q (w 0x12543ef81a7071e 0x7cc440802310d2 0x441f87a3104e 0x125602e88e28717) (w 0x16221c5c38b1109 0x16261da810b0996 0x2a5a2e3c80b152d 0x146438983b50916))) (q (q (w 0x176c58d874d110e 0x222c7b3860112ee 0x26dc442857d10fe 0xe3c1c8838d158e) (w 0x20fc31288890716 0x2a5a1c6c8050002 0x24a444385a106ce 0x1464442857d0bb6)) (q (w 0x1d1c3ab87670cae 0x21a430089770686 0x20fc402838b0046 0x93427e43678002) (w 0x21fc3a6871f090e 0x15f459584690c8e 0x20fc40281f30c4a 0x2ae2243c38b0002)))))) (q (q (q (q (q (w 0x379c37f8313089e 0x17f42ff82790cde 0x25847f184870bee 0x15f45958ef908d2) (w 0x215433983671116 0x222431281f3071a 0xe2c011838f0722 0xd9e000883f100a)) (q (w 0x15f466985db110d 0x20140f98621110a 0x3c5a000c001107e 0x41b3438b8196) (w 0xd9e1af8e348003 0x2ea1c6c2c510c5 0x6743ee40bb88c2 0xe3e3ba87a10f06))) (q (q (w 0x179c5f384b90031 0x3cea1c8c57d0bc6 0xf6c60d446184ca 0x3e423a43db8216) (w 0x22c40ed879281f3 0x1fc449981a1033a 0x122e0da8384890f 0x143c2888671183d)) (q (w 0x143e2988ee289fb 0x124c7308dd5168d 0x32544564657915a 0x15ca38fc5190a76) (w 0xed44ec474d89aa 0x2f2c70d8ea88f47 0x1f24456440d881a 0x21dc3f683df034e)))) (q (q (q (w 0x42c26d8be68f83 0x3d0410881208fbf 0x21da108c0b709aa 0x2143c7480584be) (w 0x27440cd8197115a 0x6a413c7cd0fda 0x1714464483f9286 0x1fb46058b231196)) (q (w 0x2156431827f0f9a 0x1c7c54382f90bad 0x96412987271d52 0x24e444b8b3f0d4a) (w 0x191c41385c51192 0x225a413c1290fda 0x1e3c0cb8b3f08ea 0x22b436f868908ee))) (q (q (w 0x209c46580431ae6 0x1fb405288b7102a 0x1ebc431827f0f9a 0x53c0a9814910aa) (w 0x3a5a413c0010252 0xb3444b8e7f149e 0x1a243738b3f1336 0x31d426e86df0db2)) (q (w 0x1ebc41388771212 0x2b4052812910aa 0x5243e6814f0fda 0x21340a9886304fe) (w 0x23641228eb6904f 0x218c3f68129048b 0x31d40a989090f9a 0x6c0a4814f10ee))))) (q (q (q (q (w 0x22b423b878e90d3 0x2944a1882690fb 0x39bc44b48278156 0x21a40118475109a) (w 0x29409488270036 0x54c431814f0fda 0x66c0cb887c904f 0x21a63e687ed13a2)) (q (w 0x209e0a78149104e 0x1b1243ec2c50461 0x21fe46488ad11b6 0x21a40d0853d1159) (w 0x3f3c47448818fda 0xb4c31948858002 0x269c47289630936 0x181c30486d11322))) (q (q (w 0x1cc439387290e56 0x22041718c951a7a 0x37c28c88b7102a 0x18c2169c0010fda) (w 0x5ca303cb5d11f6 0x21a45f6460980aa 0xec04a88818f9a 0x32ac0508279023a)) (q (w 0x11d201dc7ed000a 0x2422443c0051956 0x230a444cb731d76 0x22343d7488b8bbe) (w 0x285c46482d3111b 0x199429e8aad115a 0x22043f642d3912e 0x2bc443182d31103)))) (q (q (q (w 0x21343f680df0a26 0x2df2169c8971742 0x9d467888771cfe 0x2dcc5968ebb1112) (w 0x1fb406f82d31196 0xa7c445801b138a 0x2e844268439051a 0x1465580a104f2)) (q (w 0x225c05788270afa 0x28ec42642d3910e 0x33c4434888101be 0x177c00d80051956) (w 0x218c46188770686 0x31e2440c7ed04f2 0x16ac444ca650cca 0x24a40f98f6712c2))) (q (q (w 0x2204445c57d1df2 0x230c2ef801b138a 0xf9446580051956 0x221c44b84f505a6) (w 0x2aca440c0af104e 0xec3d748db80e6 0x29940f282771be2 0x7640ee829f11b6)) (q (w 0x213421c828d01be 0x6c4e287ed1102 0x1465588770bbe 0x225c41388c310c6) (w 0xb4c1f288cb110e 0xa7c1c4403b89ea 0x8c21c828d05a7 0x964754403b8076))))))) (q (q (q (q (q (q (w 0x281421cc253051b 0x2232440c03b0512 0x2c54105805d1b56 0x27143f68877109a) (w 0xeac24f48879d52 0x22b443f86c5142e 0x287c3e683550cca 0x1464413864b15e2)) (q (w 0xeae16f8629150a 0x21a40d383551159 0x373c1d5487f8fda 0x2dfc46443ab9196) (w 0x221c19086690756 0x2a1405082791d52 0xe742be8289109a 0x21fc3258af10516))) (q (q (w 0x146558827138a 0x2bc01d888110ee 0xeac11a8df48757 0xeae502803b0c96) (w 0x21a40d38b6710ed 0x22b463986698fda 0x106c37184a100ba 0x2e32440c7ed0c96)) (q (w 0xe9c44048878c96 0x145c2298463093a 0x192c3898689104e 0x285a440c7ed01be) (w 0xe942588aad07f2 0x114c23184ff19ce 0x236e1f58897111b 0x1e2c4348e2d0841)))) (q (q (q (w 0x31ca474c7ed06aa 0x22b4334856b0172 0x1fb4396868911d2 0x221c50b40b98a32) (w 0xe9c1d6849b1016 0x220446d8a850172 0x15f432d87ed01be 0x1c4c42688970482)) (q (w 0xeac11886698756 0x192c41383a5091a 0x285a47dca8507d6 0x23ec55683ad11d2) (w 0x37c38986890936 0x15f444b884d0fda 0x2ab41d248e9950a 0xeac144848d0c32))) (q (q (w 0x23a41d380b9091b 0xfac4268897150a 0xfac2be888d0afa 0x225c42687ed0e26) (w 0x145c05788808173 0x213444b88270172 0x15ac45640b98c96 0x8c2440c4250942)) (q (w 0x145c37180af00f6 0x223605c864b104e 0x204e05489c51025 0x19a44e28aa71aed) (w 0x2e44098a85000a 0x8c2334c8270c96 0x204c5428669091a 0x2e444683eb0afa))))) (q (q (q (q (w 0x21f205cc8270c96 0x106453246698516 0x2814409cf6703e6 0x209c2be85170cd2) (w 0x48c1ec841a8a2f 0x195c6f482d71d92 0x1cc3c781a519ea 0x199429e86e3115a)) (q (w 0x1fb428c850109fe 0x166a32bc2b5138a 0xb0410a857b03ca 0x1d2436681230bfa) (w 0x1a9c35483a70962 0x37c6398db711de 0x69448088ac842b 0x114c00282150af7))) (q (q (w 0x1fb423288970146 0x1e3c0548827138a 0x12c41fc8dd4842b 0x225c3d7819d11de) (w 0xb5c2bd8cf487f3 0x114c3c783f9042a 0x27143f680df08c6 0x119444b80a9104e)) (q (w 0xfe603985ea842b 0xe9c39388810835 0x21a46398db70d4a 0x85428c84ff0cae) (w 0x119444b80a308a6 0xfe405489c50fda 0x1b8a10ac82708c6 0x3c1a27fc50109fe)))) (q (q (q (w 0x192c1d38a6503ca 0x34da280c5150846 0x108478383d703ca 0xe941de83ad0752) (w 0x1c0427f850107d6 0x174030805f0cf2 0x2341fc878f042a 0x37c2318453102a)) (q (w 0x2a441389c50fda 0x8560008465112e 0x142410a8ba11099 0xf5e2848ba08753) (w 0x22b42c58a170ad9 0x264421284a10e4e 0x2ab41d688db0842 0xe941eb884d0bd6))) (q (q (w 0x28c231846507d6 0x13fc05489c50fda 0xf5e413805d0afa 0x9fc280c0df0a01) (w 0x192c4a18863109a 0x17427f83d70a2a 0x119444b80af08a6 0x2a441389c50fda)) (q (w 0x250c280884c87af 0x225c05784530752 0x2a44e287ed08ca 0x31ca1d4c82709fe) (w 0x1c54250843b0b16 0x17ac1d688db0842 0x192c28a8c6d074a 0x28c231827f10c6)))))) (q (q (q (q (q (w 0x27143f68465112e 0x15f427f83d70152 0x21321d4c3a9104e 0x2a405783a91286) (w 0x2a405789428753 0x218c13f821489ff 0x21a210ac4ff109a 0x285a280c3df16ce)) (q (w 0x236c30e841b0942 0x1aa41d3898b0b3e 0x14046398db711de 0x192c19c857d049e) (w 0x13fc42680df042a 0x1fb41eb83a900e6 0x2a42298827138a 0x119444b80af08c6))) (q (q (w 0x209c49f40a9940a 0x22242cf4215940a 0x79473f861d155a 0x15f436582c114ce) (w 0xad450288270152 0xea6065886304fe 0x14441f5868f0c81 0x187455685ff0cca)) (q (w 0x230c16b8e7f1792 0x232c43b8343056a 0x29a21ebc86316e6 0x9fc2be83d70f82) (w 0x218c5b988cb10ee 0x1ebc0cf810c87af 0x1fb406583a907ae 0x2dcc4658877042a)))) (q (q (q (w 0x43643188270152 0xea6067819f14d1 0xea201dcc090075 0x2c405b87af05ba) (w 0x1fb44318877021a 0x232c15a803b042a 0x43641380a916e6 0x209c05880bd0871)) (q (w 0x43415a803b0152 0x964468403b940a 0x281416b83a98712 0x373c31843d7821a) (w 0xea221cc8c9142e 0x39c1d084390612 0xea641380a916e6 0x2f9c3328ef709ad))) (q (q (w 0xea408383db166a 0xf5c533897b0eae 0x14086803b0196 0x218c41380a90afa) (w 0xee10a82b5140a 0x2322086ccf110a9 0x191c2e285130e3e 0x2fb435288cb0e4e)) (q (w 0x1f7c44b80df167e 0x1f34431827f0afa 0x21a4678810d0f5e 0x2a410a87ed0076) (w 0xb5c5be403b904e 0x7cc06580a7059e 0x19c44348cf11476 0x209c5028eb90fda))))) (q (q (q (q (w 0x145c1f288cb0686 0x8c43b84f50152 0x222c431803b109a 0x2a4502803b109a) (w 0xeac5b3403b904e 0x15041b388770c36 0x2b6c434887f16e6 0x2a4542864b104e)) (q (w 0x964399410d8076 0xa3210ac2530756 0x209c10a833506ae 0x85601d864b04a6) (w 0x2e459a84d717cd 0x15f400283810dda 0xec3258af10cd2 0x21dc08680a9104e))) (q (q (w 0x221c73f40b9842a 0x19a419a833b0172 0x85401d88270c96 0x2bc4542857d091a) (w 0x209c054803b0c96 0x255c26e403b940a 0x1b243ea40a99b86 0x436272880c8173)) (q (w 0x238210acadb1409 0xb74245428d85ba 0xb161628a04859f 0x31ca1d4c2dd0171) (w 0x24021d5c2cd11a6 0x2972086c941021a 0x6a1ebc03b0c4e 0x275c62383db9476)))) (q (q (q (w 0xec45182150fda 0x8c43b88630686 0x10e406582c88873 0x8543f689d70686) (w 0xec011887710c6 0x51c6fe42c5858a 0x3ed465042c9800a 0xc4a21cc7ed0036)) (q (w 0x2bc143820b15f6 0x21dc16b84391286 0x8543f689d70046 0x2be31381010076) (w 0x2bc657807d0b11 0xb240808215000a 0x12fa057c2c51196 0x262c1f98499096a))) (q (q (w 0x3443548f2103c2 0x228c45b8459043e 0x43d788630fda 0x225c0ed80ae843f) (w 0x158410a803b043e 0x232c164802302b6 0xb14465845f058a 0x1ebc3e483de815f)) (q (w 0x8543f680af033e 0x32fa057c02310ee 0x16ec575421f8e92 0x61c6b1806100be) (w 0x205443189d71d56 0x18c2162c0df1146 0x5dc6e7835b1cfe 0x1d5c162814708be))))))))) (q (q (q (q (q (q (q (q (w 0x264421d89d30e92 0x116467387150e1e 0x225c46483ef0a9e 0x12c426a84e70b1e) (w 0x1fb401d88a3011a 0x2dc057884d042a 0xb164a087c90f1e 0x232c22587b91191)) (q (w 0x1ebc057884d0aa2 0x20444b8459058a 0x323a164c03b1146 0x10c42508129017e) (w 0x1c5421d85751752 0xb242b984b11066 0x228c3c78081112e 0xb1456a87af0076))) (q (q (w 0x2bc42682150fda 0x10fc4248b70817f 0x228c3f6883500ba 0x346451a42c98962) (w 0xe242028da71a82 0x4a44eb835b04be 0x8543f6803b000a 0x33428c8b7087df)) (q (w 0xb240cf887707de 0x8543f68ad50962 0x1ebc057884d017e 0x1af401d88a3058a) (w 0x76c44b40af817e 0x2e62057c0bf015e 0x178205fc86313ae 0x192458642c58b76)))) (q (q (q (w 0xde42fb88630bfe 0x17403e8241058a 0x1bec218843f0846 0x12c41d383c10ae2) (w 0x1464291852507c6 0x358c419849d1196 0x1422c866313b6 0x274c3e688a3116e)) (q (w 0x1aa44c586a70e92 0xec0578e6d0302 0xb1600082150fda 0xb2600284d31669) (w 0x39fc1bcc33b0711 0x218c05f89cb05ae 0x1b6c15a86291ea2 0x2bc73681810d4e))) (q (q (w 0x225c10a87ed0076 0xb2446443c1858a 0xb1444b83c10593 0xfbe2db88c28783) (w 0xfbc3298dcf0591 0xf04465852709f6 0x269c4e987cd1146 0x2bc73681810d4e)) (q (w 0x225c10a87ed0076 0x33444b42c5858a 0x149c35e84b109aa 0x65c3c780851196) (w 0x1f3445182c513a2 0x8543f680af1cda 0x135459a42c58076 0xb1406f889715aa))))) (q (q (q (q (w 0xb1600282150fda 0x260c2be8a4117cd 0xb26162884d07ae 0x373c3d781c11191) (w 0x2e444ac80d10bfe 0x149c164889708b2 0x39b43e688a31196 0x21dc63a803b0fda)) (q (w 0x2bc162884d0046 0x32dc1c641c1842a 0x1e3c7da801b0593 0x34437787af010a) (w 0x276c5c888170e42 0x21dc63a87cd0fda 0xf6a1c6c4590046 0x31d44318909192e))) (q (q (w 0xb14426802310ee 0x32c01d80af1cda 0x3443d780850f1e 0x3c240e082150fda) (w 0xf060e082c5109a 0x108c3c782c900f9 0x12c41d38571087e 0x358c419849d07c6)) (q (w 0x1a944e9898b0dce 0xf040c086a70d52 0x1422c838d0a32 0x1fb473687cd1146) (w 0x8c43b8c750076 0x85405782c5109a 0x15f43d140af8382 0x2bc44b862709a6)))) (q (q (q (w 0x200a164c2c5109a 0x225c31381010a9a 0x704162884d015e 0x19fa057c2c90ae6) (w 0x429941018002 0xb2600083968383 0x26ba1c6c0010df5 0x435943978002)) (q (w 0xf5e00086748783 0xe521edc0010cf1 0x434043958002 0xfce0008e3287df) (w 0x10a202c0010a51 0x406a40438002 0x10c6000875081ab 0x4fa21cc0010a55))) (q (q (w 0x41d8413f8002 0x122e00086f68763 0xa034c00100d1 0x47e740038002) (w 0x12d60008e88891b 0x25aa25fc0010a35 0xc5402340018002 0x13960bf8b4289a7)) (q (w 0x34c227dc61d19a5 0x188c2ce44ff8c8e 0x142630e88ce8a03 0x3ac228ac17f1f7d) (w 0x19c464c45179a1a 0x16630e80588a37 0x3832291c64b1135 0x7745e1452583ba)))))) (q (q (q (q (q (w 0x14ae41483f08a53 0x1f82075c02301d5 0x191c13a45338c3e 0x15060118d2684eb) (w 0x1222272c4e5145d 0xad469044898c8e 0x15464d2810a8a9b 0x2ed22bdc57d0fbd)) (q (w 0x2f5a2c4c8c505fa 0x3cba2c5c9131ec2 0x16765488bd7116a 0x16de06f89c3167d) (w 0x4822e2c2f90c5d 0x11fc2428fb1163a 0x39dc4a287ee8bc3 0x27b406f8c608bd7))) (q (q (w 0x186e32f882e8bef 0x1f2c13f8e7d1fa9 0x231c42588610fd6 0x14e40b6462f9a96) (w 0x36da29cc53d0f16 0xf5c1cb465388a6 0x195e15e8a450502 0x1ecc0d3846110f5)) (q (w 0x35540d287930342 0x2b5a32fc7f11162 0x197c24387b309aa 0x1af42308d548cbf) (w 0x22c2230c65f08de 0x21ec7a581a71262 0x1ecc23787f108c2 0x20da230c65f090e)))) (q (q (q (w 0x152c1ec83cd1e82 0x15cc492853d101a 0x65c0d287d11162 0x1ecc23784610f26) (w 0xf363f8865f090e 0x11862b9878b0aed 0x23ba243c2df174d 0x12c18d454b8196)) (q (w 0x1f243d7404b8632 0xf7c0d3819f115a 0xc6e43b87ed18ea 0x197e16e80cf017d) (w 0x1a9c0f086db0b7d 0x37c59f84590b7f 0x230c2be87df0032 0x11a334c27f056a))) (q (q (w 0x1eba33ac0cb0d6a 0x3674023865f0af6 0x197e431827f13ae 0x196206ac05f01a9) (w 0x4fa115c34b0456 0x11408a8091001e 0x3c28e83b08123 0x44c2b4856d0792)) (q (w 0x1b3c34c872d022a 0x25a415e8b25008a 0x209fc0cf0342 0x15a42b6800f026e) (w 0x1cb408a8181123a 0x33c0d086990d12 0x14742fa8b188003 0x1a4c1eb82c9026e))))) (q (q (q (q (w 0x24c23e80b50d22 0x45408983cb0022 0x195a007c2970342 0x4dc00a851d078e) (w 0x60448e85690ada 0x1a5c34d86a50e62 0x1b8431982bf001e 0x4fc000875f0d9e)) (q (w 0x626381a1019e 0x18d450985291bbd 0xdc401185250622 0x382c594805b0416) (w 0x337a007c5611c1e 0x1ec56d805b9b12 0x2d613188048127 0x97c05a85db1e65))) (q (q (w 0x24fc0a18a64816b 0x24c05a8e0b00f6 0x24e08785610372 0x15840498f431b7d) (w 0x12447484093821e 0x228c00c8af5019a 0x19dc06580fd0252 0x1c45ec8c570e0a)) (q (w 0x43c2b08271042a 0x1f2c011801b0bba 0x352c0d6802300d6 0x3ccc0d080931a9a) (w 0x15840498d4b021e 0x6dc0498d4b0f1a 0x1eb44dd872e8127 0x357205acd4b0126)))) (q (q (q (w 0x33416b84b1176a 0x50c7748567144e 0x32c00780190252 0x3f43d7818f0f4e) (w 0x1dc70e8a7314ae 0x6c2ee80b51536 0x8c03580930ac2 0x50c0168e46801f)) (q (w 0x2b6c49f819119be 0x3742007c00f00f6 0x38541338bcb04da 0x6943f640b58ac2) (w 0x96476f40fd8f1e 0x38540d28bcb04a6 0x3f42ee801b0ac2 0x6c1ba800f016a))) (q (q (w 0x385405a80fd0bba 0x1e32007c561001e 0x9846a587cb0362 0x176c3c640fd801e) (w 0x2d3209bc0fd0f1e 0x3c07e81370362 0x3f654d863c801f 0x2a6c00580e31d7d)) (q (w 0x3c0498db11226 0x33f47cf41378ac2 0x244c54d84c0827f 0x68607188008303) (w 0x4dc0dd818101d2 0x15840078db11226 0x15643f641378126 0x214c0d387da8303))))))) (q (q (q (q (q (q (w 0x1fc40d3887a834b 0x258c5e78632835b 0x1c544c886d10eae 0x15f479b83a70936) (w 0x3cda0d8c2e301a6 0x8c0d88019076a 0x168460d41b78afa 0x15f44bd87570c66)) (q (w 0x2dac23a81c4852f 0x15f41dd81b70196 0x6de01181b10032 0xc4617180cf1649) (w 0xc7a1bacfdd195d 0x32821d8c91714ee 0xb5c4f783cb80ba 0x7cc3698d691106))) (q (q (w 0x124613f831088fb 0x13064e5891f0599 0xdce1b986b11b05 0x1496436813910a5) (w 0x14a612a82531225 0x3d6a12dc25b1e59 0x1eba2acc0f10066 0x24c2b08e8d0812)) (q (w 0x15846838e0a8813 0x159c3cc800e8acf 0x1ea2204c4090126 0x346c2ea4567904a) (w 0x3dc539895c8bab 0x257207bc4091a36 0x3b1231ecba31972 0x1e244b2801b04e2)))) (q (q (q (w 0x159c07b87c70352 0x1c456e40f78812 0x19664e78df88caf 0x3dc32c81db0cad) (w 0x3cd40c646579746 0x227a32cc15119f6 0x32e40e38659171e 0x19665d18c570286)) (q (w 0xe24135829f0e35 0x99462b86590646 0x217a132c0f70cae 0x1e3c48a843d0e86) (w 0x352c04087cb0352 0x9ae12084930bba 0x18e426885c312cd 0x159a191c43d126a))) (q (q (w 0x99407b840904d6 0x42c4ef84a284cb 0x3de132801b01ee 0x3dc12f80810e05) (w 0x3b12132c40912ca 0x6c204827103b6 0x994503426b84ca 0x99413889d084cb)) (q (w 0x3852132c0f704d6 0x3dc13287030102 0x1e3c2ed8f8281ef 0x25c5a6819704cb) (w 0x13542b9803d0abe 0x15cc29c80f70102 0x62c19180f709aa 0x3c4564403d81ee))))) (q (q (q (q (w 0x1554055861484d7 0x136c2378c8302e6 0x39c7188121010e 0x30413581d50182) (w 0x6c07b8c3b05fe 0x97c00d8a3f04be 0x1fb40cd87cc810f 0x21c13885dd115a)) (q (w 0x21e12f801b007a 0x2ae07b803d1d9e 0x3ee35a80fb0215 0x3c44498035000d) (w 0x3dc07383ae806b 0x35aa135c03d010e 0x1c241b683051dca 0x102611b80348647))) (q (q (w 0x127a249c3051a65 0x2402b89491af2 0x9ac1d780ad0926 0x3dc0bb817d0812) (w 0x2ac01e80870e12 0x15c10688d080af 0xebc01e80870e12 0x1c2402b836d006a)) (q (w 0x3dc055803d010e 0x1024191811c8813 0x15c1b6803504d6 0xf4043870901ee) (w 0x3c401b40578156 0x11941d7403789b2 0x9ac08f83d30952 0x3dc33284d9006e)))) (q (q (q (w 0x15c01e80870e12 0x11b411f835c8647 0x12b425481730a66 0x155c1e9837111ae) (w 0xd761cc839b09b2 0x3dc1ae820d007d 0x2ac01e80870e12 0x15e135832300ae)) (q (w 0x1c2413380b51c11 0x22b42948a06816b 0x47418280b51c12 0x2ac07b826b00ae) (w 0x21c007803d010e 0x3a3c2ee840c80af 0x1cec13381730036 0xd41b68323046e))) (q (q (w 0xf404387090156 0x2d201ac0f700ae 0x1c1d7405784da 0xd405b8adf016b) (w 0xf404387090156 0x814280403d81ee 0x42a01ec03d041e 0xd407b803d0236)) (q (w 0x8c0e58b38806b 0x27c2498008807b 0x21c54d803c810f 0x19ba01ec93b01da) (w 0x3ab43388dbd1e16 0x75c4b7836f04ce 0x14ca043c0ed007a 0x15542a987b71e16)))))) (q (q (q (q (q (w 0x4440eb836f04ce 0x24ec043803d0a06 0x3dc01a8ebd01da 0x3dc01a893d00f6) (w 0x3dc01a893d00e2 0xe240b38a4c807b 0x136400f8bcc810f 0xe241568121023a)) (q (w 0x76401a80ed127a 0x124a00fc0f705fe 0x24ec07681d1013e 0xdec19586728157) (w 0x59c525411b9276 0x24f4055811b010e 0x24ec0768389046a 0x105c20840878c46))) (q (q (w 0x156c11c82370832 0xc5c57684af074a 0x26ec00480ad0b92 0xc1449d893d139e) (w 0x188c01e801f010e 0x2ae07b803501da 0xedc26183b511e5 0x257208dc28f02ae)) (q (w 0x291c28c85310e9a 0x54432e827f069a 0x4a407687170236 0x13e45de8a588237) (w 0x179c6d3800e823b 0x47422984ab0962 0x9fc040895d0a3e 0x343c7a688090ffa)))) (q (q (q (w 0x1c944ad81290236 0xf400f80870612 0x2ac0e9802300d6 0xd407686231276) (w 0x28dc318411b81ee 0x12ac4ae84b10ec6 0x17820b3c0ed062e 0x59c236839b00e2)) (q (w 0x59e30080ed1012 0x59c0a881451455 0x1c940e9811b0676 0xc2431180ab12b6) (w 0x24ec49e808705ae 0x7c01e80f7006a 0x7c0768a72803f 0xaa00fc0f7006a))) (q (q (w 0x1efa01ac61f09b6 0xf678287830352 0x22a043ca650035 0x2a44237805500da) (w 0xf82036c9130066 0x14c1d280070766 0x189c187400780aa 0x22c01a802b0416)) (q (w 0x7c0198559024a 0x15dc489402b81e2 0xa546ba801f0056 0xa52015cd75003e) (w 0xda01acd75003e 0xde2bc880d02de 0x49408f80c3000d 0xdc48980330ab2))))) (q (q (q (q (w 0x7c015803501e2 0x15dc54840079aea 0x1e6ba801f000e 0x1b2015c1a510b5) (w 0x1c6ba801f09aa 0xd60ed838e800f 0x14e6df80379e5e 0x1e6ba801f000e)) (q (w 0x2f5c26a880d0ae5 0x35d400f838f1226 0x3cba036c00707b2 0x1b40198dbf03b6) (w 0xda019cd75003e 0x220a036cd75003e 0x3c4a055c2510416 0x15cc29e880d08da))) (q (q (w 0x3c408f80050186 0x3de019806d09aa 0x47c07b80c90ae5 0x1b407884d51eb6) (w 0x3c8a036c033000a 0x111c18d80c98bb6 0xcc078811f0186 0x244c0038a911b7e)) (q (w 0xce6ba806d003e 0x244c01984cf0869 0x35d4003806d1b7e 0x11bc69f4007803e) (w 0xce07380b70cca 0x11940a482750799 0x7c5488dbf01ce 0x3c60d688b080db)))) (q (q (q (w 0x7c003806d03bd 0xce2a2803280db 0xcc0bb82a10475 0x77c05b84651d46) (w 0x244c5488dbf000e 0x77a019c64f003e 0x2a4403680330292 0x1d32019c007003e)) (q (w 0x7c01a80330a7a 0x11dc5eb40358066 0xcc01a801f1e5e 0x14f403f85728067) (w 0x1dcc7828fa4806b 0x2b5c2bb85370886 0x2002036c01f0ae6 0x132c4a9882d1e0a))) (q (q (w 0xd44e7800700da 0xd600f818d01da 0x6ac005818b1049 0x5146898717035e) (w 0x273c003801f006a 0x6e465d8d0e806b 0x1c00f895d1002 0x1b60198035139e)) (q (w 0x7c036848f12b9 0xcc01a89cf000e 0x7c0388a988067 0x7c1ea80ed0322) (w 0x1b6258810a806b 0x36c203fc5d50069 0x1fc00f80ed0126 0x834020407f91fe)))))))) (q (q (q (q (q (q (w 0x346c29f40418116 0xd403f801f000e 0x1fe01e8824806b 0x13543428f151001) (w 0x7c2a78d1b0af2 0xf4342408b800e 0x1fa01ec01f09aa 0xf42bb407f803e)) (q (w 0x24c045885e8127 0x24ec041893c8117 0x6d44128cbb09aa 0x200400581d503a2) (w 0x22c68d8007003e 0x2b420b84a88017 0x3b449e818d02ae 0x22c005803d00fe))) (q (q (w 0x102005c0350066 0x1c26884a30806 0x62c038898d0aee 0x2e0058035087e) (w 0x4f2019c2c50e09 0x1cc00d403583fa 0x1067dc8878807b 0x17241d283ff0c15)) (q (w 0x136469f407f8c46 0x1545b181748107 0x39c04183a500fe 0x1fe05b86230b92) (w 0x8445fc8d791e81 0x7c03f891309aa 0x39c311800b000e 0x2c00f80e7088a)))) (q (q (q (w 0x135400381df0c46 0x14c00f800b0216 0x5ca005c01f0016 0x352a029c0c106be) (w 0x7c4898f2304aa 0xe41058e3080ff 0x77c0a380530012 0x2a446df800b000e)) (q (w 0x14e03f801f1226 0xe9400482890175 0x39c05b8d3f0072 0x77c2378949028e) (w 0x244c03f805300aa 0x1c00f8dbf1522 0x43c01b40398016 0x209201bc01f0072))) (q (q (w 0x10fc01c80371e9e 0x25045eb40538072 0xdc41284d500a6 0x39da01bc039003e) (w 0x32ea01cce670346 0x20046778e371e2a 0x7c00580371972 0x62c10b4053800e)) (q (w 0x20040298f490e2e 0xdc65c8007003e 0x145c0c640538016 0xf5454c80ed0c7a) (w 0x2c01b8007003e 0x6e4241400780a6 0x3d346d88e0f0baa 0x2c01b8053000e))))) (q (q (q (q (w 0x5043974007803e 0x6cc3e58a9b18ae 0x21d47918f331e52 0x4dc31b800b8ac2) (w 0xde54d872e803f 0x846f9405395b6 0x9b4011884b1d7a 0xa0c37c874080ff)) (q (w 0x8ac02683f507d2 0x4a41a68c290b2a 0x7c4dd818d0f96 0x228407186370f1a) (w 0x1a2c38c89a719fe 0x1cc439387290d46 0x33fc4508eaf078a 0x231c00f85e3006e))) (q (q (w 0x1360298a04806f 0xde026807f006d 0x190456782af1be5 0x240c44a404d8712) (w 0x1cba029c6230c3a 0x2f4c49d8bff015a 0x8d4026407f81da 0x12e446283090712)) (q (w 0x12c4029807f112a 0x26f43974037806e 0xde01b88611536 0x129a03fc4db0215) (w 0x15f4011857b04c2 0x20e311810b099e 0x4b446287070f95 0x3abc3888b910972)))) (q (q (q (w 0x212c06f801f0586 0x116401b87eb0046 0x22e04188951142 0x148416b8b290f95) (w 0x4e47908d9d1d5e 0x1164045886104fe 0x225406f801f1142 0x1fac011884b0106)) (q (w 0x102c2eb408b806e 0x4f412982610972 0x90c0fe866d0036 0xb0419d82990452) (w 0x1b6c36689cb063e 0x2cfc6ce86a70d52 0xdf400f88b31022 0x20c44a80df021e))) (q (q (w 0x218413f80370fd6 0x22c32380231096 0x186431a85d68127 0x19ac061823f081e) (w 0x3a4c0bb81790cda 0x4a409587cb06e2 0x218401b87eb0126 0xd2049c08b0c8e)) (q (w 0xd141608c950692 0x1b6c36687271396 0x3dc435386a90d4a 0x151c3e5812b1b86) (w 0x22cc40880930a32 0x37c087837d003e 0xdc3f58083112a 0x212c430827f0116)))))) (q (q (q (q (w 0xd1c01a40938046 0x272c11582c1192a 0x1b6c4d386cd0e4e 0x367435386a90d4a) (w 0xd613f80df167e 0x1b541a581e30591 0xa72056c2ed027a 0x12dc056c0ad0532)) (q (w 0x32542b481fd0966 0x1b343938a670582 0x1a9c35486a5134e 0x12cc35b40bb84fe) (w 0x21a060c4550c0a 0x1b4416081e5048e 0x7c25b85690e62 0x212c041889501be))) (q (q (w 0x17401b87eb0046 0x54442806881c7 0x1cb4160856b048e 0x3b63b8876f0da2) (w 0x1e3412f8ded1409 0x1b3c396856b110a 0x2b40fd81fd0582 0x3b4071857d118a)) (q (w 0x4cc09a80bb18e6 0x3041be810f006a 0x218413f8093118e 0x1fac041889501be) (w 0x7c011884b006e 0x402056c8111166 0x1b440e782c1002a 0xb6450e87310696)))) (q (w 0x3b40568c9505c2 0x4cc09a80bb18e6 0x3041be810f006a 0x218413f8093118e) (w 0x1fac041889501be 0x7c011884b006e 0x56c8111166 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20106601917395090494755535584776912921),(1,143617366974359995321851920390),(3,1761313),(4,98967590600851),(5,105560230600737),(6,1139532212364083233),(7,106112536551457),(12,14362787926),(13,1425454),(15,7114334241),(16,139104395567159),(17,1581239),(18,2398346977999168208922),(21,8265006138415519318049),(24,596758433233301089616807788576),(25,1080987614620549175),(26,11419096710952451831627124574246324836324486627352),(27,869282149525438561),(28,614076294640216609290952581153),(29,131956093378672),(30,9731956782),(32,9150449838560012861473),(33,309515236545769524621889232925),(35,14362820694),(37,1414163272303001611),(38,75264709041978565958402154),(39,262472910368757925716926251039),(40,9335183041708808675494),(41,135796800364633),(43,72846045642420124388556833),(44,136905372663983),(45,788221754682261646),(52,13903901385238838151036934),(53,12214255649),(54,1761369),(63,16711868569),(64,15101255837),(65,14429986969),(66,139103321661585),(67,102265722617902),(68,7711585785862536986769),(69,981890831907373153),(71,100615985504401),(72,214036185039945389884543622185169514101459907418177551),(73,9334921798289965531233),(74,8080574727574888022163),(75,1013431425616298014),(76,2028471242300489109506482273075206),(77,16980336823),(78,1085495068377948360),(84,29318849468124207614500886),(85,833264898855452814),(86,58337533674310301247045689),(87,131956496031856),(90,554651545608169674432371097633),(92,19647221536770239666298902),(93,26217079552327044783246324607328581343403036573718),(95,4868318102952712262531781740453910),(96,4612122915425703313430),(98,14564114486),(99,1121499123901980838),(100,1008911880251383841),(102,3394610785512998518806),(106,117570065252510226595323919),(108,8265006138415385100321),(109,8855446083206707806350),(117,9150693046684256190598),(119,1728663),(120,9298167925029865488417),(121,4612231004014038671389),(124,120410953146515),(125,14429659278),(126,11745353881),(128,1823976541990764550),(130,871585958248666644077842006032),(131,963870386419859607),(133,1769687),(134,15100780697),(136,1139532212229767201),(139,123707273224246),(140,132506252132406),(142,37783396389404198421544986),(147,36574286156377732552253472),(155,9664471073),(157,36574175444400187866800160),(159,58034896418086661412536384),(172,132506184720480),(177,61479310120980861581227729059322331170),(178,15100985398),(180,16174653486),(181,139104395944109),(182,68009752117678750123032609),(184,9150593972439249518625),(192,8855301933377975492641),(196,1013428677374443677),(201,87421510402183),(208,7084265880767993790528),(216,9076343068204361768985),(219,609132695138262405110720552985),(223,262473513392659557448776220682),(224,307039356319764441765379637276),(225,539799892430658717296101875744),(226,11208376454),(227,11476811910),(228,12013682822),(229,15234908294),(230,70426090750056705800208439),(231,14905419600110310195234),(233,11611029638),(234,12147900550),(239,8265006123021551845409),(240,27506087995559712257204246),(244,1324083581899038726),(246,1116995523670524024),(248,102266863739015),(251,1499271),(252,9076816006644751515782),(256,2129900615736198756450881027457048),(259,1116998273120755879),(265,9150693078024834195622),(266,16107430035),(269,9150422796064212107291),(271,15385107025064159043639),(273,11678351531),(274,12483657899),(275,87421443170350),(277,114859537981668596111482906),(278,1116998272919207993),(279,1044959372324159670),(280,1126002723126624410),(281,16846266539),(286,138554371571901),(290,160950341171321142648986902554),(294,76473819441638765715644446),(301,1008902535141113889),(306,8855139796089506619408),(308,36574286156377732552261664),(322,1085470326815875247),(326,1950094376470577177),(327,100067639189650),(328,9335115471767855325330),(331,1400737689733103672),(337,75565981140086302119796890),(340,1108018015323832521),(341,15033966688),(348,9335174032858675609781),(349,1396148323836420134),(353,16980123835),(354,1080987615492964407),(355,9298280537012527620276),(357,102816619585687),(358,11806461178467179749408),(359,1441187618577653777),(361,106115490029747),(373,1107986125795041427),(375,16980517089),(376,12281446446),(378,14362001441),(379,9150598490337226391704),(380,139102919508173),(387,1139513522277163178),(389,1121498023584948377),(390,616568497062287809880083726488),(392,36572035410388216220696601),(398,9335178537559492665549),(406,132506252452059),(423,123617277192009961460531234),(424,11208351790),(426,1013430326775996573),(434,1008905832937685025),(435,9224214309501433757843),(437,131953476337832),(441,9335178533708450144413),(442,100617462079638),(443,931007081019835672894481694776),(444,12953518141),(451,8043492068451037167649),(453,100617058410519),(454,1824012830304206920),(455,864778000075456545),(456,74960115993966320567459932),(457,6161505284833486774294),(458,262472608174237058549099544608),(459,1747451636638908488),(462,1080994216388550838),(464,123709756252313),(465,10589295891703997366304),(466,14228750536),(468,19647221532253995453849622),(469,299607786041985620508739362830),(472,52178486814857015110190098567072727066),(477,124259243778183),(480,1769969634775760968),(482,12987070831177367224352),(485,5276061569845184159770),(488,69955653766410860790076935498554212406),(490,1008911880117485601),(491,1751918947952836614),(493,1769933346462318598),(494,67706930236360894014677025),(495,8855301933380123099169),(498,139105067204698),(499,12765628834200420605963),(503,15089702383366206349318),(504,136905372737756),(505,14942425704640249831496),(508,120410751754385),(510,13758939278),(514,15053106169082507141192),(515,66498963705999737104867468),(522,93468018196519),(526,1135012671697158205),(536,14351832620417824284678),(538,14228791441),(540,15052993577442286829597),(541,3547423),(548,1135039612819579088),(549,4612231001816558919705),(550,121510666354899),(551,132506251927705),(552,76170369893572668092506144),(555,1414215499172503607),(557,247614305056154502556540813318),(558,1121531562716274869),(559,16980385945),(560,15101288664),(564,139103322218696),(567,119311441690777),(569,12953198638),(570,120410952876179),(571,123709756219537),(573,139104932995288),(574,4989933331507922949154777537437722),(576,10671570990),(579,931024605758134528724196319254),(580,1139545411000434907),(581,15052993577442018517068),(582,963203790936997240536834424849),(584,36572183006858804033962009),(586,5276061569845184159766),(587,1544801197003898905),(592,15101231313),(594,16174997686),(602,2535548817784198423395765091368994),(607,14315123814493904920648),(608,36572404390320531703070746),(610,16107913306),(612,1878034033922203674),(617,14362001467),(619,136903762043084),(622,11584848044704326213661),(623,963853891262038105),(624,15168102535),(625,16711950537),(626,4543799551110257259754182165364767),(628,136902688039065),(629,1108013066850001065),(632,37783396371375504717447200),(637,136905372745894),(638,4462672391598191393412995985096851),(639,1139534415481421978),(643,1112489175263993910),(644,1121528810447405224),(645,9150693078024834318534),(646,123709756637337),(647,37783396411920545747304477),(650,100615783194655),(651,7084391982655930638369),(653,16845947046),(657,123709756498077),(658,8043645209524696244251),(661,136905372737693),(666,27506272462998250329464861),(668,8302030249094074728481),(671,8265006116424347861025),(672,1116993323573330054),(673,1139547061341610189),(676,65590940738811861810855958),(677,45640196709267473931952142),(678,6490975243523901606472835823566870),(680,119861197062290),(686,12987016787981636984849),(690,27808651550416138681237526),(702,227),(703,9298276029017134923869),(705,206716307021912),(706,1621353595046060072),(708,8892303521663098486890),(709,8892195421527541555231),(710,136904298930380),(711,123709622419609),(718,864787346327044129),(721,1621357445551554600),(724,36573585121568231732281373),(726,136902486646953),(727,136901547188393),(728,963870386419859479),(729,1135044011469996236),(730,132506319249577),(731,26297162157928485549760538),(735,47688224791941319975341748846529298454),(738,626473226929687867001279267016),(739,1085491219953025224),(743,135255500832903),(744,67706930258886040453578785),(745,1121528813534494894),(748,136905372475566),(756,36574175444400737622622240),(757,41210611604507597074156980532410581022),(759,9298244508217119260839),(763,1080963976730959895),(765,136355549880529),(771,299616551602849651702133833759),(772,7564011833272860573841),(779,138555110105268),(781,8080651302515938771098),(791,623978001565842294843110457376),(794,139104932995265),(799,12953395246),(802,1693481561385541688),(808,16711950551),(809,63774047033422727061168142),(813,1302574),(815,4868318102952712303064729686114335),(816,36573363742594709521121305),(817,12765709898994048802842),(818,121510733349021),(819,9335174027362191507637),(820,4868157148381702750485108203184154),(826,102264111546391),(827,120407194837134),(829,16912449583),(830,14315123789751604543522),(833,15089887040847405711394),(834,1013429227599626264),(835,37783396411922746716913696),(836,3514655),(837,3547451),(838,1860019085455581206),(839,136903761952921),(842,3350805),(844,3514649),(845,3547417),(846,170978420654112),(847,3416349),(848,16107651130),(850,3383583),(853,136904298930385),(854,86441553801713007995387935),(855,14499591230488700059682),(856,139103053611165),(858,14429634702),(860,1751925546499235846),(863,4464503917492159569945),(864,139103322177744),(865,5111781306087448420074736876699680),(866,36574286124867380446691360),(867,104878779373510317423648799),(870,3449143),(872,3547447),(875,3350841),(876,3383611),(877,3416379),(878,121509995192518),(880,13872496542762679066649),(881,1126020316923117710),(882,86871217586206),(887,3547457),(888,9335178535360402260177),(889,136905372598445),(890,103916131229846),(894,869298093652418713),(895,1107989424464371878),(897,711654513233231905),(898,131951194325104),(899,1121502422637977753),(901,15975290227836303171598),(902,9150593972441799458873),(904,29319845736440270485192726),(905,3514711),(908,3383643),(909,98968060395688),(910,1139531116342476954),(913,76473708756653132450529452),(914,136349240836216),(918,3514721),(919,9798991978),(922,1112509519048122522),(923,136904298438801),(930,9113533846158822236303),(931,3383667),(932,3416435),(933,1139531116476686490),(937,116010692018355),(938,102816619585670),(941,13959807111),(942,35062206468091818094813210),(946,1135039612819472588),(948,16644964472),(949,4464634533428104454169),(950,11807033205447031865376),(954,711652313672458273),(956,37783211917457661534396445),(957,1085491220020134100),(958,3394610784962370650134),(962,1085491220020125900),(971,16174973137),(973,106114953109646),(977,9150693078024834457815),(978,1112512817716764826),(981,842273747646120104),(988,136904298963101),(993,29319808824933322819051542),(996,123705595469969),(1002,11806208973589243494429),(1003,98967590625448),(1007,131956563697817),(1012,132505379881158),(1017,1135039612819472526),(1018,37783396371375504784556064),(1020,100065357119542),(1022,102264380375098),(1024,105562915258432),(1028,119856566419546),(1029,123709890977992),(1030,123709890822301),(1031,1139544860841803964),(1033,1017925128699699375),(1037,4464634531228745654297),(1039,810744151738220686),(1040,114362498277535),(1041,16711950493),(1045,14631510217),(1048,1139516821147476125),(1049,1540281106246066198),(1050,27506309415020548453507086),(1052,139103322202320),(1055,100617260548142),(1056,102266326597767),(1067,9150593984536695742522),(1077,101167352111155),(1081,15100747921),(1090,389299645075102643614248539636182877913105),(1091,16711901371),(1095,98967590600871),(1096,123709756670109),(1108,132503232209071),(1116,123709890887822),(1118,1135044011470069960),(1120,9076816015990600351912),(1130,16107372568),(1132,157784281153568),(1134,10551947470165694996502),(1135,112713499271313),(1136,238048629948448),(1137,2398328948755641057294),(1138,3449209),(1139,3088705),(1141,8264979067335235330075),(1142,123709018407069),(1143,26599578134303431016497166),(1144,207262304370720),(1146,36574286124865180886564896),(1147,26106216547),(1148,13023811161199300812814),(1150,4464634531777360625696),(1152,15101296793),(1154,132506252435609),(1155,708131022280062442320593084447),(1157,13959225359),(1158,1932094273827299398),(1159,12987016787981636935697),(1160,10551947470165694996494),(1161,1008911880251637793),(1163,11437526296992653131814),(1164,139103322218704),(1165,1108005369530622102),(1166,10551974489564368805902),(1168,8154325639884241059904),(1171,93469629595694),(1172,127558516924591),(1173,118209245339798),(1174,2398346963154150539278),(1175,86441553801710807428620317),(1178,16175079640),(1179,1139513522008596634),(1184,15101264029),(1187,1139547611366039761),(1189,29319845686869884500394006),(1190,616566981956874076480680198176),(1191,4612231004014441136157),(1192,707150362641645626),(1194,132506252443793),(1195,2580767),(1196,37783211917454912755327005),(1199,6862904954082770862138),(1200,9150666048727602815144),(1201,11437526309087280939033),(1202,123158255755360),(1206,6457072080305736917022),(1209,9297978754048064987190),(1210,16712081623),(1212,16712081601),(1213,3383607),(1214,36574286084320138514333728),(1215,2629943),(1218,2810167),(1219,185596278110254574559903609201335551545868420993204246),(1220,16174817387),(1221,3449175),(1223,26599578080272879938953242),(1224,3383639),(1225,37783396384898398025883670),(1226,10588822942266880737311),(1227,7896026205551691227270),(1228,16711868620),(1230,8855279414832968810608),(1232,1396148323769171990),(1233,9150593984536427307062),(1235,3416445),(1236,1013409981985161270),(1238,8043645194137707954209),(1243,16980558011),(1245,87421711753363),(1246,102815008759955),(1250,96217939001494),(1251,1396207697397170198),(1252,50478224155869445255217178),(1253,1414163272303042586),(1254,16980558043),(1257,3416411),(1259,8855419042361449373723),(1261,1558296054712688666),(1262,9150404801458388541468),(1264,7674737343057508827270),(1265,9150666048727602757678),(1268,119860727742662),(1269,11745443975),(1270,16107421726),(1273,9261130318940826394688),(1274,12482723887),(1277,1819479540909793286),(1278,8265123215508995563547),(1280,1540281106246066246),(1282,1966254),(1284,4612231002365173891104),(1285,15033172015),(1286,15033811040),(1287,1135030266030686301),(1288,123709823778905),(1291,9150666047630171045977),(1292,8892393620598580404390),(1293,14631354510),(1294,1711436585998450748),(1296,37783211994006760236449824),(1297,37783211921949166198521888),(1298,309520072027714081350872203293),(1300,3039543),(1309,453138950417373309717425946650),(1314,1693419986251063352),(1316,1135043456143368222),(1318,55616786497414924738887814),(1320,27506309415048039130251290),(1321,1116998267818156087),(1322,11843201539279130345503),(1324,1666400589724663858),(1326,138554975666362),(1328,916151800548384049512738865168),(1329,609134810942670958924904456214),(1330,102266326794382),(1331,1396148323836420118),(1332,37781330205429911982964758),(1333,1116976274834137143),(1334,2398346977998295793690),(1335,136903694557337),(1338,1441218405574565920),(1340,7084369466306188484638),(1345,1139548157295632477),(1346,990912328639144083),(1348,134704537428114),(1349,138554639982734),(1350,136904365760681),(1351,849264650346164774728439889952),(1352,1008911880251736097),(1353,96217066496030),(1354,1126023616599343309),(1355,132506252443864),(1356,1008911880117420065),(1358,1139544860908855483),(1361,1085491219214344345),(1364,1008911871862104089),(1366,16711958729),(1369,131954281717904),(1376,1116998273120706712),(1379,16510574779),(1381,13872496542762007986201),(1385,132506252296390),(1386,1013393482733314071),(1389,11745353875),(1395,6973711533059362496566),(1396,563003285641371677),(1397,32039338462675541940060166),(1399,29319808829440772280672285),(1406,16926990841650492131688462),(1407,11806479192865420607517),(1408,29319698144468883111936022),(1410,1441218405574377497),(1411,29319698112917294823981078),(1412,29319698112917294823981070),(1413,10551803340134145040406),(1415,1116995523670302840),(1416,14430126230),(1417,37781108803954885181751310),(1418,96218677321870),(1420,29319845736440270149648410),(1426,16926990841650492131721238),(1427,5276061572044207415318),(1429,135255098466470),(1432,16118735366069781337302544433209884686),(1435,819754099772031030),(1436,1017931725500956806),(1439,10551929453568162258970),(1440,119861197537484),(1442,103371201177208931308200006),(1444,1108001519159402643),(1446,16107405340),(1447,123708816728209),(1448,135255098253447),(1449,136905574195416),(1450,36574286156395326617550880),(1451,1130540411842740422),(1453,86445058993852977741291542),(1454,11437373169657520209951),(1457,14429675667),(1458,9150598488137800417432),(1460,1117015867454570701),(1461,15168364710),(1462,1139547609419407541),(1464,15101296785),(1465,1139531116342124698),(1466,596758433233301074223644999712),(1467,9150373276264687738911),(1468,1139543211977171160),(1470,19647258430245742634549270),(1471,136904365695145),(1473,76171514222277364228300984),(1474,86745666869564125003120662),(1475,4612231004015582208029),(1477,36573400654127492019470361),(1478,2048249),(1480,27808651527870649867649046),(1481,37783396411922746716946464),(1482,138555176788137),(1483,9150449853955188408377),(1484,17833722122367609568706582),(1487,12618009843415447429145),(1488,2048183),(1490,16779255991),(1493,124528657263935275810693152),(1494,16175079644),(1495,3615971714397513334806),(1496,226503757856800),(1497,8855306451275415355536),(1498,136905372663992),(1500,12765709898994048819229),(1501,9335178537559157080276),(1504,1008923974476578905),(1506,12282224775),(1508,126035128903319903525101618),(1515,864778000343892001),(1520,1108018014652539078),(1521,132506319511753),(1523,136355549823191),(1524,1666526483470696498),(1525,12214255663),(1526,37781108803955435071840278),(1530,6715331001493094449206),(1531,124825907809688310046449686),(1532,9076811512392046551190),(1533,29319808829440770737152026),(1536,9224214310052061986962),(1537,1116992773347090489),(1545,138554640179401),(1546,2398328961401299927062),(1549,15571108055),(1550,9076843043635678527656),(1552,102266863607943),(1557,1116992771535577142),(1558,11806479192865622130720),(1559,12987052816778589241376),(1560,1441220604597854240),(1561,1139547610493149365),(1562,9335178535359059812533),(1563,9261369030620590309532),(1564,9224218816401273946282),(1566,9076640358011872919699),(1567,135255097991303),(1568,26296534905579585849786399),(1569,114859759342597481028821024),(1570,1126003273486229651),(1571,37782289463144991374442527),(1573,616566981956874076480680189984),(1574,138554640113865),(1575,86441553675610017862246425),(1576,139103322177693),(1578,9335178537559492362413),(1579,10671571089),(1582,1126002723327918234),(1583,135804719145014),(1584,16107618358),(1586,1544767111539646486),(1588,29319808829438021958082586),(1591,12619041168280206852168),(1593,10551929453568162258958),(1595,15237947404190225203287),(1597,13960265743),(1598,132506319511734),(1600,57491260978446982670728657867993333766),(1603,26599578080275080573018134),(1605,1126003273486385299),(1606,986375739837407374),(1607,8117486213078185050256),(1608,26599578080275080573018137),(1610,12987052816778924843040),(1613,711654512695975969),(1615,9297870667657008095262),(1616,2398328948755641090062),(1617,16174891209),(1618,5050929127934261315144297748938774),(1621,12013723782),(1622,119860056416415),(1624,8080619775119255486618),(1625,96217066487942),(1634,1108003720061845646),(1635,986391685037899935),(1639,37783396497499936803749944),(1644,13959946375),(1647,96217938935942),(1648,14832845003),(1650,87421443252359),(1651,12617969311018801094687),(1652,8265006121920630620221),(1657,12987070831177165439005),(1658,26296202859679909463449614),(1664,56826413423925238221193362),(1666,864790096045736000),(1669,1441187618577784864),(1671,120407194837142),(1672,1126002722790916142),(1674,8264857502583775559738),(1675,9150593986187641815192),(1676,16846225574),(1677,118208171581587),(1679,8265006138415116664865),(1681,7932924208295196319910),(1685,56826413423925238221193367),(1686,136902151200949),(1687,9335151511560124850348),(1691,15570878630),(1693,1085466477988134942),(1694,36574286124867380379582496),(1697,10603585566),(1700,9298167939323516395550),(1701,1425515),(1703,916150590515489564037988368414),(1704,114362766712977),(1705,105563720744993),(1707,85222285762590),(1708,1117024664621293736),(1711,1117015867252736089),(1712,986380138286637190),(1713,1558295504688332826),(1714,121510666363088),(1715,1008889886528970839),(1716,9076635854963142459558),(1718,6862873374452841963543),(1722,14429708423),(1729,76473782548150619974631605),(1731,1000285777286429109445917474850),(1733,29319808829440772549115933),(1736,14497276054),(1737,100615985537171),(1738,515043205641529215043431448602),(1740,9150693078024834056358),(1741,986380138286530694),(1742,26296202859679909463449626),(1743,5111721883150033760222099974701082),(1745,8043483027159472398353),(1746,96217871818782),(1748,1121523862846480534),(1749,2398324455051618361358),(1753,824246153319178382),(1755,26297162157928485549760526),(1757,1135039612819472525),(1759,1008911880251703329),(1760,103371201321342811081539606),(1761,10551974491763392094230),(1766,135255098253481),(1769,75565907353110006476292252),(1770,8855446079355061403737),(1774,120410953351373),(1776,136904768766118),(1779,101167352135855),(1781,1139513522210095258),(1784,292764214899236889),(1785,98967590600810),(1788,9798991919),(1789,9076626847213997572243),(1791,11611021358),(1792,14631157850),(1794,16643981359),(1795,3039519),(1799,1008911879848984609),(1800,9150593972440189042721),(1803,132506252296334),(1804,11437373169657520111647),(1808,123617129618052973334986786),(1809,131956428595296),(1810,16107962464),(1811,5111721883152100232445456947511441),(1812,309514329630169990502728065046),(1815,16174817326),(1820,106390084357094681826557981),(1822,12885426223),(1823,96217939001489),(1825,9076635854963142344851),(1828,37782510941183411803652118),(1829,136905574195384),(1830,9187586568371209437337),(1832,12618117929805699014681),(1835,12618009843414642122777),(1836,29319808829438023770046493),(1837,100616723611694),(1838,103372308143962049745707030),(1842,15168102569),(1843,9150449851753615007760),(1844,1107986675685015686),(1849,596758430023418982762189094944),(1850,299610809352780439751368302624),(1851,9150449851754554531870),(1853,79167991570447),(1854,95667175546895),(1855,9150666030035837517881),(1856,65894353177197784689008663),(1857,11843201539279130247199),(1858,26296534905579585044480031),(1859,29319661151888348744564767),(1861,94905288935630121780789279),(1865,9335043392731394293913),(1866,8264983604474263158880),(1871,6973711525362110013470),(1876,1080962878159519856),(1879,1135026959979126877),(1880,58035339135439730027274273),(1883,10551803340134145040398),(1888,1441218405574451232),(1894,8855301930079440609313),(1896,106692020515468872425857046),(1897,9298023790046486437952),(1899,1966127),(1901,37783396411922746649837600),(1902,356554237623604547965805649945),(1910,131954281111616),(1911,27506309415035391927640086),(1912,5111706994017462670648486566035478),(1914,8117414164280441520276),(1916,124257297686697),(1917,16643981425),(1919,132504439890062),(1921,986393883255758912),(1923,26297162157928486757777430),(1924,16980074679),(1926,10200932376),(1927,127558516924462),(1928,9150693078024833876102),(1932,119860459257998),(1933,684613670927802423),(1935,36573400654127493898756127),(1937,1008911880251326497),(1938,8265123235304366096417),(1941,1950127362490720288),(1943,864778000343957537),(1944,5829873750960857423900),(1953,8265010635967833505825),(1954,1116988926265016440),(1955,968379484746276928),(1963,138005421367465),(1965,972877035583225992),(1966,806240551976616082),(1971,124258102993071),(1972,1017931725031071895),(1973,136905372737709),(1974,9150593986729276547159),(1975,26297162157915291007500302),(1976,26296313544650700127199261),(1977,26296313544650700127199258),(1978,1400667868462891030),(1979,1139548159443673269),(1980,16174620718),(1981,7084369463005371957271),(1985,702640713820807199),(1988,8043645194136902647841),(1989,1292568831142920221),(1992,103372308143979641864503318),(1994,4543710409148386094868209466605594),(1996,968379483269816384),(1998,9597673518),(2000,111830250545357214578073655),(2002,16107700288),(2003,16174424110),(2005,12765556774406822780959),(2006,100615985512583),(2011,74357534931311790071791766),(2013,14832738439),(2014,309512515282083774287235506198),(2021,15168364583),(2022,66497856869814173953056908),(2027,75264635128894884081246356),(2029,36573585103541737588310047),(2031,842273747377504403),(2032,9261387053815729348779),(2033,1130536013527793830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521488 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3412f85d31409 0x32542b588c5110a 0x2b45ae86cf0e5a 0x7c45988110176) (w 0x3042be810f06fa 0x218413f8093118e 0x1fac011884b01be 0x2b60418895006e)) (q (w 0x158c21083a7190d 0x11cc3c640bb884a 0xe5c1f7848d00ce 0x22cc40884b70916) (w 0x20c44a80df003e 0xdc3f580231096 0xefc00b809880cf 0x321c67380e38ada))) (q (q (w 0x367467a804501be 0x2d74367872d0e26 0x1b3c344806704fe 0x20445ae8cf51b3a) (w 0x9fc060801f1166 0x8c42580df10c2 0x20c44a80370fd6 0x24c46380ad0a5a)) (q (w 0x7c0338b3e808b 0xdc3f580231096 0x1e6a033c083112a 0x91c176801b0526) (w 0x1aa436682c103fa 0x12e424586d700ce 0x304087837d1166 0x212c06f886104fe)))) (q (q (q (w 0x225401b87eb0046 0x231c056852d0106 0x19e02e80450126 0x30602e801f1709) (w 0x3b61ed86bb03d1 0xb040fe8247002a 0x38c24d40f78d9e 0x3dc389872d19ce)) (q (w 0x30459f8133026a 0x225406f801f00ce 0x204401b87eb0106 0x212c430827f1166) (w 0x231c056852d0046 0x15b2033c0450126 0x1014245849b077e 0x94c02640c18a5a))) (q (q (w 0x12c425c8053118a 0x740f3849b0036 0x212c041889501be 0x13601b87eb0046) (w 0x272c1a583470d05 0x7f4060804d07de 0x1b344c587270582 0x1a9c35486a50db6)) (q (w 0x11416b806718e6 0x9fc04988c7015a 0x7c459881110c2 0x212c041889501be) (w 0x11601b87eb0046 0x231415185191929 0x7c383835b0296 0x192c04188950046))))) (q (q (q (q (w 0x582026c08b008a 0x7f4176829b0532 0x1a7c06f8d9d0582 0x2cfc35486cd0d4e) (w 0x2cc1bc816080a7 0x1b5c029828104f6 0x1a7c087837d0d2a 0x8c4258b3f0d4e)) (q (w 0x1e32029c8c50612 0x109c21488c304e2 0x19c029848a80cf 0x38e4298894b0966) (w 0x1c9c02687cb19e6 0x7c4598b3f0d4a 0x8c425889501be 0xb0c46380370fd6))) (q (q (w 0xb0201bc083008a 0x1a944bd8c73002a 0x984111404d81be 0xe4419b88c304ce) (w 0x18a425c8b930676 0x192c44a8023003e 0x11416188c70116 0x14e01b81290106)) (q (w 0x14c46288870115 0xd6c1514053808a 0x14c28c85310f96 0x192c46380370252) (w 0x22c01180450586 0x1160858bc0806f 0x14e2588561006e 0xe9c36889c70a35)))) (q (q (q (w 0x10bc4878b010e62 0x984461825f0f1a 0x19cc325886104fe 0x22540698053003e) (w 0x8c42580370f5a 0x2d8c65840678c3a 0x1cbc6ee83eb08ca 0x15f430f8b511332)) (q (w 0x24743f5406780ce 0x14c31181b68107 0xdc3d68067118a 0x1faa045c0231096) (w 0x4a40a788610922 0x2182049c513150a 0x231c54e86d114ce 0x2e7c22585ff0e2a))) (q (q (w 0x1eb406982e31036 0x2b6011884b006e 0x299424880750fd5 0x1f2a03ac12910c2) (w 0x231c3f589870a62 0x1d416181510296 0x24c094872f03ea 0x158405684530a26)) (q (w 0x225406982e3003e 0x6dc338857d0116 0x1eb40298067118a 0x1d6011884b006e) (w 0x14642b48ed11a79 0xb8c029801f00ea 0x22540698067118a 0x212c01b87ad0116)))))) (q (q (q (q (q (w 0x18d477840538046 0x34c02988a1003e 0x8c42580370f5a 0x193c2284067918a) (w 0x1d644a8053003e 0x10ac5d788f7097d 0x21843e1827f0e22 0x230c03a88c70586)) (q (w 0x228400f88b300ce 0x1eb444a80d300a6 0x19e011884b006e 0x4410186b9097d) (w 0x258c64a86330792 0x1b443938757022a 0x2c0438a89910d36 0x4617180d31ca2))) (q (q (w 0x32b43f58aef0001 0x19c1718011074e 0x90400f88b31022 0x1eb444a80531142) (w 0x46011884b006e 0x1e3421782611185 0x1ec041406784be 0x1eb4011884b00ba)) (q (w 0xed450d4075806e 0x15b4398843b00ea 0x44029801f00ce 0x4425880448023) (w 0x2812008c0370ac2 0x37ca022c0110bb2 0x44502826704da 0x19e39f858480a7)))) (q (q (q (w 0xfdc23c8203071a 0x15a437086330792 0x1c9c3ab81150ada 0x1a3426382e30d2e) (w 0x4400d801f1166 0x1eb402288c505c6 0x1d6011884b006e 0x20c44638eaf0d0d)) (q (w 0x204445080010fd6 0x212c171801f1166 0x11446284c70046 0x21843e580370f5a) (w 0x52c11183368003 0x1d443080010c96 0x14c1b481dd0022 0x35d439740018f96))) (q (q (w 0x33c44a87eb1a36 0x212c3e5800101a6 0x601b87ad0046 0x3644588891b1a2d) (w 0x32c02285610c46 0xdc3d680d3112a 0x13ca029c0231096 0x2c444e6847f189a)) (q (w 0x14c50286231b22 0x32c02280110ac2 0x8c42580d3112a 0x2252008c0370f5a) (w 0x1b445fb82bf1f96 0x15a436287310e4e 0x231400884c705c6 0x212c01b87ad008a))))) (q (q (q (q (w 0x14e2be801f0046 0x44c0ae815f1395 0x1b3c36586990db6 0xb0c430407594ce) (w 0x14c29888c700ea 0xb8c26380010022 0xdc3d68045118a 0x600f80231096)) (q (w 0x46335833b0599 0x23d439885ff0dde 0x1b9c3b640378ada 0xad4533897b00a7) (w 0x1d6000801f0c52 0x7ec12e85850035 0x22e3248c348107 0x218415d81ff0b45))) (q (q (w 0x1cfc0418df30116 0xfdc463838d0042 0x15b42ff8601078e 0x1cb43188633148a) (w 0x1bac376897b11ca 0x230c28c88b30dce 0x443a801f0bd2 0x18a415a876c8107)) (q (w 0x20e000801f0106 0x21b44538ae91139 0x94c00d408b8f8a 0x2b6110801a8127) (w 0x2ce3568e071f41 0x352a060c5ad0035 0x149433040e39ece 0x319441940f790da)))) (q (q (q (w 0x2cfc0488c72821f 0x3de07b87dc8123 0x3de07b802302c9 0x1262089c51f0729) (w 0x2394366898b090e 0x21647248866822b 0x20ec14688528237 0x3444198eef0e2a)) (q (w 0xb7434e8a66823f 0x47c436884310b2 0x79415f411f81a2 0x4f608d885a824b) (w 0x2272022c0451155 0x215c09e414191d6 0x52e0968b90827b 0x37044c581151cb9))) (q (q (w 0x12e477d414f9316 0x3be44b04157942e 0x2e420afc57d02bb 0x116409c88bb097e) (w 0x3db425c84b701be 0xd9a0b0c4d31346 0x37c4d04167828e 0x5ce01d870482df)) (q (w 0x1fbc73b85e90fd9 0x37c77741758fba 0xd0c260816482f3 0x696300875c8317) (w 0xd9412980090169 0x231a05ac25f04b2 0x298a0d4c8cb0bb6 0x265463941ab874e))))))) (q (q (q (q (q (q (w 0x6ce2c188ba835b 0x213c46683431395 0x32c51d41b590f2 0x67c22787a6836f) (w 0x6e6436817f135a 0x3ef474582d710d5 0x74646e86a70db6 0x379c6b48dfb0521)) (q (w 0x7420ebc1f30c4a 0x6de09c8343036e 0x6e60bf81b91e49 0x2d046b28055080d) (w 0x1b402341d18882 0x75c16b863283b7 0x1ef44c886b10eae 0x11c42b85a91402))) (q (q (w 0x2cac1d38fe30b42 0x3d9c5d0892916d6 0x218442d8d4b03e6 0x75e2be862510ca) (w 0x109419d81d113c1 0x5fc4888b0911b2 0x42c25883b50272 0x17477f8e7c83a3)) (q (w 0x24440e883a283c7 0x28346a5887503c6 0x74627083b51ece 0x11f20f3c1f314c9) (w 0x1747b780cb06ea 0x3d9c17883a703ce 0x7a62be86250482 0x7fe22c81391661)))) (q (q (q (w 0x78c57583a714a1 0x37428e81ff00ca 0x12e47778b1901ae 0x28346a588c51022) (w 0x11c22c81e90036 0x15f40eb813903a2 0x113c5ad406585de 0x454375838483a3)) (q (w 0x11c06f886510ae 0x1aa40e8879e83af 0x1b042588115023e 0x11c06f81d7087a) (w 0x219441d8b9718fa 0x47e2be806510a6 0x241c13f80df0b7d 0x22bc43c884f118a))) (q (q (w 0x3e520e8c4590272 0x268c25c827f05be 0x7a66ca842083af 0xe0c760833f1b0d) (w 0x1cc402f86ef0202 0x10942208c2f0efe 0x3740ff805d03d2 0x211442387f701ae)) (q (w 0x5fc0eb81791dde 0x5e2101c4590272 0x20f443782058972 0x3120e8c1d10406) (w 0x10f436084b102f2 0x47c252804703a2 0x189452e806580ca 0x311c0db801a823f))))) (q (q (q (q (w 0x4f20dbc875118e 0x25643cf87bd089e 0x11c22c876b01be 0x219c300857d18fa) (w 0x19442988651076 0x17433a413d823e 0x244446e86ad03a3 0x213c0da86df0d12)) (q (w 0xb7c6ce41b58272 0x80c0c5885104fe 0x2cc43d418b8272 0x2ce023818b107a) (w 0x62e16f8297122d 0x18b402e870b0ec1 0x21ec3d0860101f6 0x306c0f285a10316))) (q (q (w 0x15f413f849116d6 0x2cc08584b1018a 0x47c09e8139036a 0x1b744f4406580ca) (w 0x47e24a8a648167 0x2a5c20084b116e9 0x10f40598ad313d2 0x15f407188a0827b)) (q (w 0x3a0408f40e3876a 0x390c00482d7050e 0x15f42da880904ae 0x38c31281f303ee) (w 0x38e032886d1c02 0x168461888e70c59 0x1dc208fc6010be6 0x47c2e086551e56)))) (q (q (q (w 0x73208fc6010686 0x42c5b58c1b0962 0x62c62080468317 0x21b445282df0afa) (w 0x2164071884304fe 0x113c17b406580ca 0x1c0d3815901c7 0x14540bf858b0882)) (q (w 0x177c005415980ca 0x98c00d82ef10de 0x18b411582008017 0x1d9c13e868b0c62) (w 0x31dc08e87210eae 0x21bc28f84b913b6 0x1c17a84591552 0x47630088710ffe))) (q (q (w 0x15d43d085191715 0x2c43d811d089e 0x564292885310f2 0x11040dc800705ea) (w 0x145415a817f0b16 0xf8c6a8400b80ca 0x5043638d63141a 0x6e4177802b1c22)) (q (w 0x1ac0bf858b0882 0x69c00382f50016 0xd0c0d2411d80ca 0xac70880f10282) (w 0x69c00382f502fe 0x1e7c28c8f1e8283 0x50443985750082 0x1c17a819f023a)))))) (q (q (q (q (q (w 0x5fc2c584410372 0x106032800b00d6 0x106c02e83a71edd 0x1b1c6b183e3083e) (w 0x104292885310f2 0x162c22081b908b2 0x2c03580df02fe 0x2e032800705ea)) (q (w 0x106258810b10ad 0x2812032c00b0d41 0x42c023411d82be 0x6a0a0c4b10972) (w 0x4720acc5dd02be 0x39fc32f411d8016 0x57e08e800b109a 0x21945cb85e910b5))) (q (q (w 0x35446e41a58082 0x58c3a7843b1222 0x328206ac27f0cfa 0xb6c6ce8b2503a2) (w 0x9419f833d01aa 0x58206ac27f0272 0x11640bc804f11ee 0x213c13f88af008e)) (q (w 0x58677d815e809f 0x35c28e87191901 0xe54393806100be 0x268c61781ff1dde) (w 0x314217810b008e 0xb7c3868e670fee 0x17a202fc1a50272 0x1e2409d806183b6)))) (q (q (q (w 0x157442241b98efe 0x1ad402381d701be 0x1a9439688dd0196 0x328437386ed00ba) (w 0x5fc02f81b9070a 0x48202fc1a50272 0x32c21a87bb0186 0x116477781e91cb2)) (q (w 0x31407d80471346 0xb5c16f8c030e1a 0x32c5cc40c38272 0x6e608586b5018a) (w 0x75c0bc85e91089 0x1cc06181b9008e 0x69409c816100be 0x57c2ee85db0036))) (q (q (w 0x18202fc11d02fe 0x2274421813b05be 0x2c02f88a51146 0x176c06a405f823a) (w 0x213c43288191176 0x30e56a8b2480c3 0x1843c88085045a 0x6d409c827f0c9e)) (q (w 0x3182030c865109e 0x30a030c06105be 0x42c06284d504fe 0x11c7b98164810b) (w 0x19409c8061010a 0x17c08e800b02be 0x1e9a02fc00b098a 0x1864d68f890f92))))) (q (q (q (q (w 0x69c456817f0191 0x1eba032c05f0016 0x564042c3df10e6 0x1940cf800b02fe) (w 0x1f243cf40c380be 0x28a453040c98f02 0xe3c01c845f14ce 0x1ac13f800705ea)) (q (w 0x12c41d681888073 0x10fc03981e90842 0x4e42ee801b0072 0x37c0428f310192) (w 0x5fc22c80c300d6 0x6640d182f50016 0x19402f8007033e 0x17c0cf806500c2))) (q (q (w 0x18ac10f403982fe 0x5e43568d9d0d4e 0xe47d2405f808e 0x1e8c085400b8016) (w 0x18603981e68073 0x1b640c2838b0631 0x1961c086e70d4a 0x2142042c15d0035)) (q (w 0x30e25c8b931cea 0x22c4064c0df14d1 0x56606f8114823b 0x1f420afc1290a25) (w 0x3263dd89dd0192 0x14f44908bed0f7d 0x162a0b0c56109ea 0x216a0c4c17f12aa)))) (q (q (q (w 0x6a0cfc865192a 0x32c58541a39ece 0xd0c0958a3b1f16 0x2dac07c81c4834b) (w 0xb7c0c540f989c2 0x12d20dac10b018a 0x1d8421686ef1d82 0x18b45aa87f51a7a)) (q (w 0x219c721860105ae 0x7cc4e687810b42 0x1ff46a582631252 0x219442d88610082) (w 0x1384312885d0ff6 0x3bc27e41b98afa 0x1f3c0a486650a22 0x204c1d688cd034a))) (q (q (w 0x352c7b381f3139a 0x138431288c50e4a 0x15f407c80470372 0x7cc7218e6881df) (w 0xef42c241a58c4a 0x17fc39e83730c5a 0x19ac35787cb1be6 0xcec19f834118aa)) (q (w 0xe943a58be0839b 0x1f2c0e0814908e2 0x9120e8c64f09ea 0x18940e881d78256) (w 0x1f2a0edc4e10e5e 0x118c38e814903ae 0x7340ed83bd074a 0x3254617851907ee)))))))) (q (q (q (q (q (q (q (w 0x12e42da87310ec2 0x191c2be84e10e5e 0x151c74941cd8a86 0x31543e58df30292) (w 0x1bbc1c1833b0682 0x1cbc2da8647039a 0x19a0e6c57d09c2 0x30bc31683c707e6)) (q (w 0x3cac25c87310ec2 0x231c1a186011726 0x6c6a587ad039a 0xb9c17482e5034a) (w 0x11c25c84e105ae 0xdda033c57d01f2 0x24a44e685a111e2 0x7362be80f90c4a))) (q (q (w 0xf1c0e8834103ad 0x3254617863307ee 0x238425c87310ec2 0x352c39788c70a86) (w 0x19c27881cd0036 0x12e40dc84e10c4a 0x3bc2be80f9008e 0x73616b84f080cf)) (q (w 0x352c4e681a5117e 0x20720e8c6251166 0x352c4e681a5039a 0x12e40e880671022) (w 0x11c0dc84e10c4a 0x19e077857d01f2 0x17466785b900c9 0x299416b83430c02)))) (q (q (q (w 0x27340d285a11162 0x22ac506892903e6 0x11c0dc80ef00ce 0x15f4270862501f2) (w 0x19e0ae8a0480cb 0x2332032c57d00ca 0x39c38e822d14d2 0x11d42328b630196)) (q (w 0x2f8c5b583bb038a 0x169c11740e7909e 0x118c3cb83a50e96 0x3d14077c14916e6) (w 0x15f42a1816b044a 0x4044fd816e82bb 0x1b9c09a897b009a 0x5ae13f8383004a))) (q (q (w 0x206416d80250266 0x29a44668343109e 0x2a43e7815d119a 0x9fc073804701be) (w 0x231442785df1a96 0x1942be8865115e 0x35b453140e78016 0x188c08583b508de)) (q (w 0x18c419d8a8282bb 0x1cac3b082cd033e 0x11c0ac88e10dd6 0x15f4323854302ba) (w 0x37740ae419f8082 0x67c504886682bb 0x194020883b172e 0x1fe20cfc0e70016))))) (q (q (q (q (w 0x1eec11280ef13d6 0x15f419d834118aa 0x3ada0dcc5430c8e 0x73c0808dc30026) (w 0x1b9c10c821d0d4a 0x1eec095838314da 0xb9c3fc808d01de 0xb7c3fb884705ca)) (q (w 0x1e603c88408027 0x212c6a581b90026 0x1940cf870d05be 0x2c2a1857d01ce) (w 0x212c06f80748027 0x17d463741019156 0x7041e084dd0e02 0x325461783c707ee))) (q (q (w 0x2644472872d0c66 0x1bac37686030db2 0x6e41c0897d0dce 0x12e432784f5108e) (w 0x6e62be81b5008e 0x17464a80bb185d 0x37c0ac8cf50e56 0x12e40dc81c184fe)) (q (w 0x6e62be81b5008e 0x2dcc3738a890021 0x4a44bd854701de 0x3dc47ca8b5d0f8e) (w 0x6d40bf884504fe 0x6e46a540118c8e 0x150c00981010022 0x1940cf81b5008e)))) (q (q (q (w 0x462be80e70016 0x2d5439583c307a1 0x47c2128c2f1602 0x4e25c86010bc6) (w 0x2dc00980cb0241 0xd0c06180c50ff2 0x12e4428850f0f76 0xb7c4258d4b00f2)) (q (w 0x11c16b8c030e1a 0x2c032819f036a 0x4e008857d01ce 0x12e427881c110a1) (w 0x48408e88448243 0x6d402380110026 0x1942be80e7033e 0x176c0b940118016))) (q (q (w 0x1da416f81010027 0x1a84502804700f2 0x1940088c6117ce 0x352a008c00b0afa) (w 0x3c8c032c91304c6 0x388c008817f01cf 0x5fc0088f23034e 0x21d42ef82f08023)) (q (w 0x11d47cc822c8203 0x47641e88790316 0x32541a48e210871 0xefc36d87271396) (w 0x263c58386a70d4a 0x12e40958f711b86 0x150c077412181be 0x1c9c026843081df)))))) (q (q (q (q (q (w 0xd613f8569006a 0x19f401a851902ed 0x52425c833b0696 0x2dc17182d905c2) (w 0x1ffc43881210f7e 0x5c1e3845a806b 0x30bc673849b026a 0x14b43168b3f18e6)) (q (w 0x1d6435387290e1e 0x12e413f8bc91726 0x194a026c60101be 0x107c28883a700ba) (w 0xfac21985450fd2 0xd41164173873e 0x134303883d10f2 0x1efc077887b0c02))) (q (q (w 0x47402384b90242 0x9fc6a580791002 0x2c2be8101107a 0x21e442988710ffe) (w 0x194008886f10ea 0x3bb4008887502fe 0x20e2008c01110ea 0x14ec17784890de2)) (q (w 0x304c40540358c8e 0x22443e5404d8312 0x26e04d800a80cb 0x406609880b1759) (w 0x19c008800b0136 0x1bac58240678afa 0x26e432879f02b2 0x486643890b19e9)))) (q (q (q (w 0x8b456a809b04fe 0x314258858f008e 0x10f42a18b790f0a 0x19c008800b0a76) (w 0x14a0c4c6a10137 0x299c019897b0bb6 0x1da450282df00f2 0x11c0c48c6101be)) (q (w 0x19c2be809b17ce 0x1a6c04840538022 0x113c3b086a90f3e 0xd4c318815901be) (w 0x1fd43008047083a 0x21945cb886702ba 0x10f42be84f50ff6 0x202c54b80c50962))) (q (q (w 0x4400580531826 0x25fc1c0409180ce 0x26e1168ad5057a 0x3241d3812b131d) (w 0x13541f580470836 0x10f420e809b0b1e 0x314048827f0962 0x14c609880b152e)) (q (w 0x26e03380110016 0x29a44bd8bab1199 0x113c1168ad5057a 0x314048827f0136) (w 0x2c609880b152e 0x24603380530022 0x26e048806718c1 0x3bea064c0910d41))))) (q (q (q (q (w 0x6a2095ce7f05be 0x37c064812b14d2 0x2445f380470136 0x14e02980670afa) (w 0x11c1168ad50241 0x2de43c284b10b1e 0x214c13f843d0a86 0x14ec0338053107a)) (q (w 0x21d4776800b0022 0x6ac643409180a6 0xe94258822d0e6a 0x304c54b844f02e6) (w 0x52477680df0afa 0x37c0b08bed0f7e 0x1e4400811d008e 0x24443d85df0036))) (q (q (w 0x2c008857d04fe 0x20f443a887910a6 0xdfa029c06700a6 0x6a44bd83430dce) (w 0x37c09586a114ce 0x19c035800705ea 0x440298035009a 0xd40268fa50016)) (q (w 0x2e02980110016 0x460868b71071d 0xec201ac2df0795 0x47a026c97b0db2) (w 0x19e21e80539422 0x162a048c1f10035 0xe9204dc17f10e6 0x187423e40c98c1a)))) (q (q (q (w 0x47e0628058823b 0x3b2090c5db1021 0x6a076c1fd037a 0x3b4160412b92ca) (w 0x3b613f8a670266 0x11820aec40302f5 0x133466241618962 0x31820c4c61d0216)) (q (w 0x67e011884b1312 0x741fb838d13f5 0x15b42b48455077e 0x7647781b30936) (w 0x352c00e826102ad 0x158402380010bbe 0x262c393816f03fa 0x1aa435288e50d9a))) (q (q (w 0x11c06f8c7319ea 0xea0cfc19f04fe 0x176c03c8cb304c2 0x67c02e80011a96) (w 0x2de460985c6833f 0x8c42280c518c2 0x6ce78d88c48357 0x176c03c82610065)) (q (w 0x2a5428681b31a96 0x176c01941b98a36 0x12c44808a970366 0xee41d6849b1016) (w 0x5bc0f281b9074e 0x33d435486cd1316 0x6ac13f80df18e6 0x6ce0cf82ab008e))))))) (q (q (q (q (q (q (w 0x28146a5843d00c9 0x2d343d2850a80cb 0xe9c2108437087a 0x5bc36787130936) (w 0x4a40328a6503ca 0x6ac06f8b3f1616 0x19602e82ab0afa 0x126c0f283a70371)) (q (w 0x1b344c5816f14ce 0x6ac06f80650d52 0x6cc0cf82ab008e 0x1960cf82ab02c2) (w 0x58600081611155 0x19443089890d41 0x15f463e87a280cb 0x8c032810b0c46))) (q (q (w 0x5bc0fe801c80cb 0x2394366898b0e4e 0x31cc57e86a90d4a 0x157200ec27f01be) (w 0x3b403486cf0e5a 0xb02034c133026a 0x5600a80171eea 0x1aa42fa88e51595)) (q (w 0x37c63988ef15fa 0x8c630401785c6 0x228c10288c881db 0x2e140348b3e8267) (w 0x5e402e8015100e 0x5613f80df003a 0x547b684b9009d 0x3b409985db0bba)))) (q (q (q (w 0x562b08023008e 0x19400a857d17cd 0x352c00040158d42 0x211200ac01504c2) (w 0x7601180c5126a 0x117c55188730c5d 0x9fc09c83111e1a 0x218446288a1087a)) (q (w 0x352c00d8023141a 0x194502801d02fe 0x10f4071401d802a 0x1e745c389a8809f) (w 0x11c07b87bb08b2 0x2114421810b022e 0xdf4062883b109e 0x9fc02f40698046))) (q (q (w 0x1a843b4813917ce 0x5403484c50afa 0x74130817f00ca 0x11403c8012802b) (w 0x2fb2009c015140a 0x202c5a6890115aa 0x31840d4827f1046 0x4c27189cd0d42)) (q (w 0x4e00a861d0046 0xb0415c81e500a1 0xb5c12986cd1d52 0x33c62780bf0d52) (w 0x176c13f86690f5e 0x3184326813916fe 0x13142be80450d42 0x4c5028b8d0c3a))))) (q (q (q (q (w 0x167a00ec0150046 0x94c1d382b9111e 0x36742db84b105ae 0x4e430e845902f2) (w 0x3184326827f16fe 0x4c01184c50afa 0x19440238a05171a 0x25e43508015003a)) (q (w 0x1aac2ba4013802a 0x32ca00ac4611016 0x7c03985db0076 0x4c4b28079001e) (w 0x2ab400a400f940a 0x1e940d887ac802b 0x1eb200ec3a10292 0x2d347c1819508ee))) (q (q (w 0x176c3978161003a 0xbd43b480790066 0x2814011806b000e 0x15f400a8013001e) (w 0x5fc05a400f801e 0x22e200aca050026 0x1cc00ecb71087e 0x4340cb8b4c8067)) (q (w 0x1160bf83870f0e 0xa6411485bd037d 0xc7c7d5804903fa 0x274c0c38a671396) (w 0x160421d86d10d16 0x20cc5d787150e1e 0xbd406f84b10a92 0x4e4035827f000e)))) (q (q (q (w 0x146478f8b768093 0xbd402485731282 0x904011806b000e 0x1e7c08687bc80bf) (w 0x1963c0819d032e 0x194007805f0089 0x4c00a8a050066 0x1e1c4118da2808b)) (q (w 0x1c0c1848b8280bf 0x1242b989410222 0x194022861d00be 0x90400780150066) (w 0x4c011817f140a 0x352c00f8a0c801f 0x3c1308013002b 0x1261778100808b))) (q (q (w 0x1f1202fc1390199 0x229c1c38b13021a 0x146445c805d00be 0xbbc2ba84b104e2) (w 0x37c0bf843d126a 0x1ac13f800705ea 0x3c00980490046 0x9c4032405f808a)) (q (w 0x4c007804500be 0x4e00f88aa801f 0x13a000c0011155 0x299200fc52b0102) (w 0x11603d8adb00b6 0x3c000898913d9 0x1146a5800080b7 0x12e4089405b80b6)))))) (q (q (q (q (q (w 0x3e00789ec80bf 0x357a032c0790e09 0x72c788406980da 0x1ce0f5801a80db) (w 0x1f2040c1f50035 0x904111407d8482 0x3361208272817f 0x6a071c1f30035)) (q (w 0x93c00d406f80de 0x1ee03d801a81db 0x6a07bc24b0035 0x237c00d41018492) (w 0x44e58a801a8223 0x307208bc2411765 0x32b400d41338482 0x58612081f8826b))) (q (q (w 0x6a0bfc2411671 0x2a4c00d41879a76 0x6764e2801a832b 0x174a0cfc8210035) (w 0x3d0c00d41ab8482 0x6ce5bf801a8363 0x6a0dcc2410461 0x207c00d41bf9a46)) (q (w 0x72e283801a8383 0x6a0e6c9eb0035 0x379c00d41cf89d6 0x75e142801a83a3) (w 0x6a0edcda50035 0x3d7400d41e79e06 0x7ae454801a83d3 0x23020f8cdcd0035)))) (q (q (q (w 0x3f7c00d41f38482 0x7e6587801a83eb 0x6a0f6c1ed0035 0x16400d41fd849a) (w 0x7fe495801a80b3 0x6a100cb510035 0x3f8400d42039ed2 0x82e7a3801a840b)) (q (w 0x6a106ccdf0035 0x25b400d420f87ba 0x85e71f801a8423 0x6a10cc59d0035) (w 0x2ac00d413f827e 0x87612d801a8157 0x5207ec0fd0035 0x9040f140158482))) (q (q (w 0x6960d2801a83c7 0x6a022c0450035 0x1e400d406580ca 0x47e08f801a80f3) (w 0x6a05ac0b50035 0xfe400d40338066 0x186030801a843f 0x6a026c04d0035)) (q (w 0x1c17a401b823a 0x16ac0648640823b 0x3c76b80448193 0x231c07987ca801f) (w 0x7c4508861118a 0x38bc17780490bbe 0x3c4bc805b001e 0x3c01181188093))))) (q (q (q (q (w 0x672007c05b0092 0x299c02680cb0252 0x12e47398c2e8093 0x16e4dd8a98809b) (w 0x36628800d0ae5 0x3ce11381a1027d 0x1ec08cc8b90ae9 0x16042fc413f887a)) (q (w 0x2d3c79741a18b0e 0x34273858d071e 0x1b6422b819c801b 0x30b453486e70196) (w 0x257c10b42218686 0x3640dd82270f02 0x3c42d88531a3e 0x6ee3dc801081b3))) (q (q (w 0x1741d383e30845 0x1c640c2849d09ee 0x1cc4393843b1322 0x21bc714886c842f) (w 0x1ab44ab8e8a8447 0x1f7406f8222844b 0x3dec25d87108447 0x29a2113c0fd0f42)) (q (w 0xe02114c2dd01a6 0x37c5f6422b94aa 0x79e0f387dc845f 0x1fbc3f284b902e9) (w 0x8c67d3877482eb 0x58a11cc985057d 0x32432141639a16 0xaa064c61d0d1e)))) (q (q (q (w 0x11646db402b81b2 0x8ee28f8c4a81b3 0x2ed453783030a11 0x3c015423f8d1e) (w 0x9060dd8d528057 0x6ec10c4243801e 0x3c0058a488377 0x9260078fa4848b)) (q (w 0x22aa088c3e30221 0x19209dc5db0276 0x1da409d8215842a 0x64007800b13da) (w 0x92e15a857d17ce 0x43c5a686770989 0x1eb426f80d30752 0x93615a801905be))) (q (q (w 0x9342ed82c500c9 0x27b403d824b08be 0x3c005876917ce 0x92e35082490afa) (w 0x1ec4f68dab11a9 0x2ab43ef818900ba 0x1b9c0b141898afa 0x25ec19e833f0e92)) (q (w 0x9fc5ae822b0d96 0x784088878c82c7 0xbe4262845901aa 0x17dc4f686290c9e) (w 0x9fc12581890032 0x22cc15a82490d42 0x1eb206ac5db1022 0xb5c06a82dd0192))))))))) (q (q (q (q (q (q (q (q (w 0x176c459881102c6 0x62400c86290c9e 0x924350827f0496 0x1712064c9ed056a) (w 0x19a46ea40d58c8e 0x35426289d702f2 0x22b40548b4d0d62 0x2ab44f685f70192)) (q (w 0x92c0c480190afa 0xad412486a104fe 0xb74069810e8193 0x6407e87ad1782) (w 0x176c10a40d5856a 0x32433983e501aa 0x9fc12581890c3a 0x92064c2490d42))) (q (q (w 0xf945a683410262 0x187406486731046 0x9612486a10496 0x1bc107805b1c1d) (w 0x69c0068e2480b7 0x11400789ed0016 0x5aa006c249004a 0x4842ed872f011a)) (q (w 0x9fc1a1822b05b6 0x19601d8064804b 0x192037c10d0f59 0x6411284c5004a) (w 0x2c30e82010312 0x6a42be82b513da 0x3e94350827f001a 0x3f43d64025801e)))) (q (q (q (w 0x32611082dd0bb6 0xb7406480fd0f5d 0x340d480250442 0x96350800f1f4a) (w 0x22b476680fd0301 0x2a064c0130bb6 0x3c06489ed0376 0x4a44e4808681ab)) (q (w 0x35403d84810322 0x1a847d2834304fe 0x3c00680250352 0x121405b846a801b) (w 0x962a38b7302ee 0x2662006ced70019 0x21a05bc3b507fa 0x16c0c880cb024a))) (q (q (w 0x6bc3e540d5801e 0x362c00c41118f1a 0x1ec07980fb0f7e 0x647bd810e81e7) (w 0x21b4079822d0316 0x214c15a814103ce 0x3c00587dd10f2 0x26146e040f38afa)) (q (w 0x7940168d9b0582 0x64425c80cb010e 0x3cc003811d00b6 0x1f7443c885304fe) (w 0x3ce007886f0016 0x67c00c83a70d7d 0x8b43d0818b087a 0x3415a857d08be))))) (q (q (q (q (w 0x2c3ee887910a6 0x21d42ef80f3001e 0x1e410640f3801e 0x7fa087c07b191a) (w 0xe4c043411d8406 0x47400c812181a6 0xac03d80fd0f3e 0x1f6c2be80f3056a)) (q (w 0x34177800f0016 0x18cc1e38396824b 0x4bc472803707ae 0x38428c852f08f2) (w 0x39d4260897d0dd6 0x1ed41a087d50172 0x1e4372808d01de 0x1f4c73b800d0c8e))) (q (q (w 0x6d400c81410fce 0x2c3f780f30afa 0xde15a8125001e 0xe9c21285cb13d1) (w 0x1cb45a2856d009a 0xe1437386ed1322 0x647d38913006e 0x39dc3f781b50282)) (q (w 0x3c00582b50fca 0x4942be800d01e6 0x9fc4bd8048806f 0x2ec4024c07b05be) (w 0xdc09280f305be 0x3f409087b0809b 0x13403d811d0032 0xdc2be80f3056a)))) (q (q (q (w 0x21c01681c4809b 0x16c0c8818f014a 0xb60078037009a 0xb601682ef0019) (w 0xb4007800b1a85 0x22840a28024806f 0x39d41ca87ad0676 0x20c0da801901a6)) (q (w 0x204415a857d00ea 0x15a2012c8c514a6 0x1f54376872d0106 0x23140a080250f96) (w 0x177c505886114a6 0xdc01680f3001e 0x34177802d002a 0xaec16b8e4a804b))) (q (q (w 0x378428481e50c1e 0x1694010857d0366 0x34c11c8e56805b 0x1e9a01bc85b0f3e) (w 0xb464886cf121a 0x172c26b8019006e 0xc0c407809d0cce 0x392c25883cf05ae)) (q (w 0x1424307845d16a6 0x165c0e781e5074e 0xad42be8de10356 0x942d2861d0042) (w 0x9600682ef001a 0x5c2016cfa7026d 0xde06a82df1f4e 0x2f5a026c3a7033d)))))) (q (q (q (q (q (w 0x3c01b4075889e 0x15f40d54037801a 0x6428f822680f3 0x177c0f3820b10da) (w 0x21d443d87dd10de 0x3c0058025056a 0x10940268e50811b 0x23d400c879f151e)) (q (w 0x47407e86010d8a 0x216c3ed85df0082 0x21844338865172e 0x3c0058025056a) (w 0x2ea020c08d0afa 0x30bc64a87b301a6 0x12400c80fd0e4e 0x1fc408e807b05be))) (q (q (w 0x15f415a88b1119a 0x86c32285988093 0xaec4e5831903ca 0x1bac4bd86d911ca) (w 0x3c0058c2d0dce 0x1361a1827f0afa 0x188c026811d1ced 0x15f4007800b056a)) (q (w 0xfec25e8098809b 0x28742788a591442 0x6840de821b0c02 0xaec4e583190096) (w 0x25ec36c8747134e 0x29a437386e901c2 0x9fc007800b185a 0x3f4535404b8686)))) (q (q (q (w 0x13400c804b1cee 0x2c01282b50092 0x126020808d001e 0x2314529814109e1) (w 0x1242ef8a0b118e 0x94007808d0082 0xb6016886e8083 0x94007804501e1)) (q (w 0x3e9c4894049802a 0x1b2c09484c88097 0x39c01b805b031e 0xac01680490686) (w 0x3c0068041002a 0x3409f87da8057 0xb6015800f0016 0x2c01280450fe1))) (q (q (w 0x25c0334037801e 0xdc09f87ef0fba 0x304c007800b005a 0xb600680250056) (w 0xde006813f0055 0x304c0e1880b00a5 0x21840078875001a 0x10f44768025118e)) (q (w 0xb42ef88c514a6 0x940158c13001e 0x113c10c402d801a 0x3401b87dd0462) (w 0xb4015800f0016 0x2d944398110806f 0x177c43a843d11da 0x304c0168007006e))))) (q (q (q (q (w 0x34012800f0056 0xb620985108057 0x3c1c0b984530eca 0xe9c45e87bf0292) (w 0x2ab402181e5038a 0x88c27d82010b2e 0x169430e857d04fe 0x21bc43d88710ffe)) (q (w 0x25d400c87dd01be 0x2042e74037856a 0x3c01b88528083 0xde006802b004a) (w 0x1d94016c4630059 0x25443fe81730b66 0xad44ba801909ea 0x22f42d2861d0b2e))) (q (q (w 0xac012857d155a 0x16ec6524043801a 0x12c428f84590efa 0x37c021811b10b2) (w 0x2184433885b0fb6 0xad44ba8019004a 0x165c1d384fb03ca 0xac2d2861d0afa)) (q (w 0x12c402c4043801a 0x5bc36787130936 0xe9c27d81e501be 0x169430e857d0b2e) (w 0xb601687968093 0xb2026c5a50bdd 0x8ec3f186e50292 0x10c02487e50fe2)))) (q (q (q (w 0xdc02089750032 0x22f42d2861d0b2e 0x15f427d804d155a 0xad400680250056) (w 0x1ef4298894c8087 0xac006886710b6 0x1260078025083a 0x1fc43e880df0151)) (q (w 0x1a3c5da40679162 0x8bc115879505ae 0x1ed42988c4a811b 0x19c114808d0fca) (w 0x10c20e804904fe 0x15f427d804d0866 0x25d400c8025001e 0xdc15a800d0056))) (q (q (w 0x13b4209861a806f 0x43c6b0804d061a 0x15f432684fb0b2e 0x25d433982b5001e) (w 0x3de430e85a50082 0x34015807b1516 0xde01b8041804a 0x3c7d380411225)) (q (w 0xad403c8037001a 0x13ea01bc00d0056 0x10f402680418afa 0x340158025056a) (w 0x214630400d806e 0x3182012c00d0afa 0x4e400d402b801a 0x2db435089ed05e2))))))) (q (q (q (q (q (q (w 0x945d083e500a2 0x21a00dc02b01c6 0x344496403781c6 0x6a42ed83430f5a) (w 0xbf45d0864d00ca 0x1744f686a1034a 0x15f45b58047006e 0x7dc07182f10036)) (q (w 0xaa00dc0250056 0x6e00d807b006e 0x3403580611225 0x16c0434043801e) (w 0x6c03580e30086 0x15da00dc00d001e 0x105c0d280498c76 0x15f401b81a31e1e))) (q (q (w 0x6c012802b0122 0x32c24b849c8037 0x1e7409a819d074e 0x39643dd80fd17ea) (w 0x13c2012c84308b2 0x27340878851045a 0x11c42289a3004a 0x80442780c50216)) (q (w 0x47c00587d90396 0x3c00d883d1076 0x1932012c57d001a 0x385c54b86c10a0a) (w 0x72c3398025087a 0x47c00587d900f6 0x34007801b018a 0x146454b8d48804b)))) (q (q (q (w 0xd0c2788a230962 0xb5c134402b8fe2 0x1fc412281a50686 0x24431282f1139a) (w 0x942be8f0f0b42 0x3c00587db0fde 0x11a41758d5e806f 0x3f8c0fe818716ea)) (q (w 0x2dac178801b1742 0x1fbc07186251656 0x68c20b800f0016 0x9140154051804a) (w 0x69437282d700a2 0x244178801b010e 0x1fbc01280e30afa 0xdc007800b0fb6))) (q (q (w 0x94071808700f6 0x94071801b0082 0xae21e8118804b 0x105c02180970ae9) (w 0x68c5958087008a 0x2c31280e30afa 0x34012806b001e 0xdc0718040806f)) (q (w 0x34012806b0036 0x3c0058d430037 0x212c2ef801a8017 0x3b5c00d4025801a) (w 0x6c0078e3c806f 0x143c68787ca8083 0x218439788c701ea 0x6c0a089cd0bbe))))) (q (q (q (q (w 0x940058c210c4a 0x2dd2021c01b1c0a 0x17b45a485f105ae 0x3fc60d84af0aa2) (w 0x3aa022c625076a 0xe5429087cb1b26 0x15f43128045008e 0xdc0a0800b1842)) (q (w 0x228440880250082 0x381400d85df0086 0x10e00d8a0b0036 0x19ea022c9f50035) (w 0x6c4e6832d00a6 0x1140208625087a 0x1460218025006e 0xed434282e90279))) (q (q (w 0x1eb424b8a0080a7 0x27a41d385df1142 0x14c02384ef073e 0x117c36084b11056) (w 0x19cc02080510c9a 0x10c00d8037087a 0x6c70280250c4a 0x2a6404783d48083)) (q (w 0x10c6c985408087 0x202c3264043978a 0xbbc60986730aea 0x18940218037087a) (w 0x3c005804100d6 0x18844e6400b801a 0x8d44a3866e801b 0x10644785cd0de6)))) (q (q (q (w 0x2742be84fb151a 0x11ec619800d1056 0x11747e6400d8b4a 0xb43798dbb0a12) (w 0x312c29887cb0292 0x177c5058875118e 0x165c0e288bd008a 0x15f427d8a8d155a)) (q (w 0x342d2862103ee 0x2c01280370036 0x6dc4504043801e 0x3402180450bbe) (w 0x6c012800b001e 0x10e00d8d43006e 0x1694006844907e1 0x10c21e800b004a))) (q (q (w 0x11740be400d806e 0x8fc28482b100aa 0x13a45da8e4b013a 0x110413785a50de6) (w 0x36fc548891305fa 0xdc0128621001e 0x34121800d0016 0x274020400d8016)) (q (w 0x169427d8a8d1866 0x11ec4e6882b0afa 0x2c0128621006e 0x1c437980cc8083) (w 0x71445e8db3005a 0x2a345ab8aad1ac2 0x3c2be864d09f6 0x945d281f70036)))))) (q (q (q (q (q (w 0x104005800d006e 0x76a006c3150017 0x2a007cc9b0336 0xd5c005401b8512) (w 0xb61b0800a804b 0x2a01bc35f0015 0x544005404182a6 0x116195800a8087)) (q (w 0x2a023c1430015 0x5340054051865e 0x16e1ad800a80ab 0x2a030c1470015) (w 0xcdc00540658666 0x1ae19a800a80cf 0x2a03cc6490015 0xcc4005407b8672))) (q (q (w 0x21e325800a810b 0x2a046c3290015 0xd64005408f815a 0x25e145800a8123) (w 0x2a04cc3210015 0xd8c005409d864a 0x2a6193800a814b 0x2a056c9f30015)) (q (w 0x26f400540b98e8a 0x3464db800a8177 0x2a06acc8b0015 0x3468a40e1998e) (w 0x3ae695800a81cf 0x2a077cd010015 0x30f400540f19a22 0x3f63d5800a81e7)))) (q (q (q (w 0x2a087cdd30015 0x1c8c00541118e0e 0x4766f5800a8237 0x2a08fcd2f0015) (w 0x3a7c00541219d2a 0x4be758800a824b 0x2a098c1b90015 0x30e400541359e12)) (q (w 0x4e6563800a826f 0x2a09ecae70015 0x3114005413f933a 0x50e1ce800a8283) (w 0x2a063c0c70015 0x75c00541458596 0x526600800a828f 0x2a0a6c3070015))) (q (q (w 0x3edc00541518a46 0xe006800282a7 0x2a006c2c30015 0x34b4005416383ea) (w 0x5be62e800a82d7 0x2a0b8c1f90015 0x145c005417383da 0x5e61aa800a82ef)) (q (w 0x2a0bec7550015 0x24dc005416782ce 0x44e08981c08017 0x3a078c16f01e2) (w 0x1cc063415b82b6 0xd459b407385f6 0x38bc08981871a0a 0x2d448940359ef2))))) (q (q (q (q (w 0xbfc18287d68303 0x62603081d4830f 0x31a0c5c62101a1 0x23c07687d705e6) (w 0x16ec2fe419180e6 0x310c1f384f70006 0x1d1c4d380d701ba 0x1ca410b86ef0e32)) (q (w 0xe22c87310e4e 0x46a06bc17701cd 0x19c409b40998132 0x1fc457f87b481bb) (w 0x39e3f78a790fba 0xbda09bc63f0fad 0x444a0810d0ade 0x1d41c74011800e))) (q (q (w 0x5ac09b40759f4e 0x327c3ee4177811e 0x13fc2318bba8337 0x9da0cec0870a76) (w 0x47d2419f814a 0x31843b4813b0bb6 0x6862be8be70032 0xec0d085db0025)) (q (w 0x6a40ab8e488027 0x3409585f7098a 0xee2be8be70032 0x2d3428f800b0351) (w 0x22b450b8aef0e22 0x17dc2628fa50276 0xec0ba8c610ed2 0xee2be8be70032)))) (q (q (q (w 0x2d3402d86fd0361 0xec064812b02b6 0x9409b40138026 0x23c043803b80d6) (w 0xe2401287d682af 0x112c3d681870c7e 0x13142ed81a908b2 0x340ab8c610ed2)) (q (w 0x15f45f38019011e 0x49a0abc013015e 0xb7c3008a210bca 0x31847d287690352) (w 0x2a5419d8143033a 0x15f45f3808700d6 0xb344524127815e 0x50e6308fa5125e))) (q (q (w 0x56e41e892f10d9 0xd4c428892f114d 0x2d34073814302b6 0xcec0968b7c81cf) (w 0x1e4005806b169a 0x264c0378b4c8017 0x2c0d4860112b2 0x3e942ed82df08b2)) (q (w 0x1da44f685f7098a 0x640ab812718c2 0x4c057857d17ce 0xee047803a8017) (w 0x2341c481010425 0x86201dc03b0ce2 0x87c647406f82a2 0x14f40bc84630146)))))))) (q (q (q (q (q (w 0x8440cc8f308147 0x21c54a8fa50146 0x28e057857d17ce 0x28c093c0110431) (w 0x15f4009800b0076 0x10842fd859a8017 0x4e04083b91f3a 0x2e2be800b038e)) (q (w 0xee0128091111d 0x1b9c4bd8e1913d9 0xe416682df0032 0x7c46cc81e502e6) (w 0x29401b888e8073 0x2d340cc82108123 0xec7d280390122 0xcec0f88c611b32))) (q (q (w 0x1ec04286710afa 0x356469b400b8016 0xee47ce875b03b2 0xe60e3828f0102) (w 0x2c01c801b026d 0x364630403b811e 0x6c04c40a3898a 0x266047800b0072)) (q (w 0xb7c3008a1711f9 0x1da47d281a90276 0x15f45f3801918c2 0x1d3c39c8be881b3) (w 0x22cc11588e1069e 0x176c16f86011022 0x1da44f68fa50352 0x26406c80af18c2)))) (q (q (q (w 0x6400d87d703f6 0x23c13c8be70072 0x2662be803b0016 0x874037c06f024d) (w 0x23c01c801b0fae 0xe601d800b0132 0x52401dc0930011 0x131204cc63f02de)) (q (w 0x12e42fb81a91c92 0x274169828e815f 0x26601c80990016 0x18fc04c801b0075) (w 0x53c354403b8016 0x31841d58fa48133 0xcec04ec05d13da 0x19e0b9806701e2))) (q (q (w 0x21bc456813b1089 0x3e94086854c81b3 0x25ec34486e701ce 0x36406f82c10d9e) (w 0x2f9c00c89ed015e 0x2bc06c81650afa 0x81c036801b0c2e 0x21c0f88d9903ca)) (q (w 0x64033867100f2 0x9e40e6817317ce 0x15f401d80390016 0x5340b7871a8017) (w 0x1bc064403980f2 0x38bc005c00b0076 0x166c2f884208077 0x19e04083b91f3a))))) (q (q (q (q (w 0x21ec4378ed31db5 0x3267418380815f 0x17c433985910841 0x1b8c1f5823d1432) (w 0x2c2be80f70202 0x2dac0768a1a81b3 0x27f45be40e7876a 0x283c05780c305be)) (q (w 0x4b42db40af81be 0x2bc45287cf08b2 0x17ac07b8a1b074e 0x1f5c0b38a0f0d86) (w 0x6419d808f1ef2 0x1fca061c57d01ce 0x19cc07b8a1b0b22 0x1ac06c80c3087a))) (q (q (w 0x47403381c70076 0x2c2be8f790fae 0x3db4045406b811e 0x32c7ad85b08187) (w 0x2da450780c30efa 0xffc7e681190032 0x107c1f183ed0806 0x286c68c83a70be2)) (q (w 0x39c01f80f70202 0x21c119808d0552 0xec08e806b0ce2 0x23c7bc87d71f4e) (w 0x2c2be8067038e 0x1f5c03381c70036 0x15f4047800b1ef2 0x38bc03a804a80d7)))) (q (q (q (w 0x1ae005806b0097 0xe603c803900f5 0x37c4938b271a09 0x2940488125006e) (w 0x1b0a048c33b027a 0x52a057c019015e 0x1efc43680ad0a4e 0x1052061c08710f6)) (q (w 0xb7c1d580c900ba 0x1de2064c0df0186 0x214442187bb1856 0x32604380c9107a) (w 0x1fc45248a250f69 0x3663ee8e770fc6 0x24406c80c902e5 0xcec71784a50032))) (q (q (w 0xe403d8085010e 0x1ee035800b1ef2 0x21c0b781690e35 0x5bc0f540ed9ef2) (w 0x436252800a81e3 0x21141e2851f0005 0x2b452c40039346 0x1d243738a7510f6)) (w 0x37c16086cb12f6 0x15b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033966698),(1,22655773353403179218742545599444445830909475946527),(3,1761313),(4,98967590600851),(5,9150666024536669110318),(6,2072769),(7,5829873742163489333277),(8,74961702832830460617531425),(9,1117024664150925358),(10,15032770593),(11,299608089085074732766665580558),(12,14362787926),(13,12148170899),(14,15100682382),(15,132506252427421),(16,139104395567159),(17,1581239),(18,12953559221),(21,16175079566),(22,16980091061),(24,596758433233301089616807788576),(25,15100682286),(26,40046685217278859500829294434789359642),(27,12685058205),(28,1139510772692746394),(29,9150454355354182697006),(30,9731956782),(32,14698111123),(33,14698143899),(34,16845873307),(35,10671595675),(36,1121524415421087929),(37,132501754724385),(38,9298280541961940549799),(39,9150670551779823501469),(40,16845725851),(41,4888617853392195017577763021791264),(42,10671579283),(43,72846045642420124388556833),(44,136905372663854),(45,12953559197),(47,309521583738535054081213612064),(48,10537361555),(50,137451571396778),(51,132506318856238),(52,136354475475033),(53,9150404809710967668782),(54,1117027963625422982),(55,9150598476039815807009),(57,136901479964718),(58,8892344059007882084385),(60,2072827),(61,74960116232677444534255648),(62,711647915559403567),(63,16711868569),(64,11208286254),(65,36573917189986456011472951),(66,103366039781530),(67,2056411),(68,7711585785862536986769),(69,76170591758956942238367832),(70,16845873323),(71,11611234350),(72,31905305724914630961431201105463066656),(73,12953428014),(74,8080574727574888022163),(75,12282388627),(76,5821665640401868200489561599959062),(77,8892344059007546433567),(78,4868253728863441095447094246211616),(81,594277112029158223724513845262),(82,12684992669),(84,12684976283),(85,833264898251276334),(86,41875773227440914867356895548010659871),(87,2810231492345650063956868644225014806287220767),(89,121510666305734),(90,1008912430006648865),(91,16711868558),(92,1112489723945967759),(93,10671562899),(95,11544125487),(96,136902486597678),(97,5111788724054137325234258551496726),(98,14564114486),(99,136901547188390),(100,23021449869076149704201587215074492205107710787615),(102,864785697730592815),(104,2072822),(106,137451571331219),(107,8265006123571911639073),(108,41875712444606447893828860710888931358),(109,8855446083206707806350),(110,1112492474268811434),(112,120409141100703),(113,12282290222),(115,1017933376982966318),(117,6936795525814429106327),(118,8892317030264098471982),(119,6936795525814429106322),(120,9224457502782672551982),(121,1107986124788383891),(123,11476787246),(124,124259512541367),(125,14429659278),(126,100617327837352),(128,11476983854),(130,871585958248666644077842006032),(131,963870386419859607),(133,1769687),(134,9150553434545984847918),(135,9224353924939045388444),(136,136902150955161),(137,810742502336348206),(138,127243907022870158676254742),(139,8855306451275012505647),(141,9335169525958634274988),(142,139100369076378),(143,1139544862250991788),(144,1008892638596743264),(146,851272699154243614),(149,123158255108142),(151,7084261378266736893985),(152,137450900111407),(153,9076843043635678478383),(154,2072759),(156,2015451),(157,67704310519439662506237984),(159,1080950232634671216),(160,137451571175571),(162,12282388631),(163,132503433535534),(164,1125999973810520210),(166,139100436144298),(167,8539508527291192037298493272285206),(169,9076847523595134746774),(172,127243907022870158676254751),(174,66498484158208914511577236),(175,1126020867820240923),(176,9076816006644751188015),(177,100615381475374),(178,15100985398),(180,16174653486),(181,16711688373),(182,68009752117678750123032609),(184,136349039394862),(185,136350851334190),(187,136902151069742),(190,12282388614),(191,1017931725500629039),(192,1008893187613638689),(195,869296444452200601),(196,99516339675270),(197,16980582583),(200,1121496924005982254),(201,87421510402183),(202,80273945772062),(205,9298023791149957226526),(207,8855301950424164311184),(209,124258102992942),(212,16913399932),(213,1121528813534494767),(214,26296202859673312393682958),(217,136904365645870),(221,9187491964187234910241),(223,7932924208294927843374),(227,11476811910),(228,12013682822),(230,11409612846),(232,101167352135726),(233,11611029638),(234,12147900550),(239,8265006123021551845409),(241,1085476365001809935),(244,806237802928947246),(245,132503232208942),(248,135255098204206),(249,9076816015990600302639),(251,1499271),(256,135255097925678),(258,9261387053815729315886),(267,874013476387028890214644047894),(278,1116998272919207993),(288,1121520015159574561),(306,8855139796089506619408),(327,100067639189650),(355,9298280537012527620276),(359,1441187618577653777),(376,12281446446),(379,9150598490337226391704),(389,1121498023584948377),(398,9335178537559492665549),(424,11208351790),(434,1008905832937685025),(437,131953476337832),(443,931007081019835672894481694776),(458,262472608174237058549099544608),(466,14228750536),(482,12987070831177367224352),(490,1008911880117485601),(541,3547423),(548,1135039612819579088),(550,121510666354899),(551,132506251927705),(558,1121531562716274869),(592,15101231313),(610,16107913306),(623,963853891262038105),(626,4543799551110257259754182165364767),(644,1121528810447405224),(666,27506272462998250329464861),(668,8302030249094074728481),(671,8265006116424347861025),(677,45640196709267473931952142),(680,119861197062290),(690,27808651550416138681237526),(702,227),(703,9298276029017134923869),(708,8892303521663098486890),(709,8892195421527541555231),(727,136901547188393),(730,132506319249577),(744,67706930258886040453578785),(757,41210611604507597074156980532410581022),(772,7564011833272860573841),(808,16711950551),(813,1302574),(817,12765709898994048802842),(864,139103322177744),(890,103916131229846),(895,1107989424464371878),(897,711654513233231905),(898,131951194325104),(918,3514721),(919,9798991978),(923,136904298438801),(937,116010692018355),(941,13959807111),(946,1135039612819472588),(948,16644964472),(954,711652313672458273),(957,1085491220020134100),(1003,98967590625448),(1007,131956563697817),(1017,1135039612819472526),(1029,123709890977992),(1030,123709890822301),(1041,16711950493),(1050,27506309415020548453507086),(1055,100617260548142),(1081,15100747921),(1136,238048629948448),(1137,2398328948755641057294),(1138,3449209),(1148,13023811161199300812814),(1152,15101296793),(1154,132506252435609),(1161,1008911880251637793),(1164,139103322218704),(1171,93469629595694),(1174,2398346963154150539278),(1191,4612231004014441136157),(1194,132506252443793),(1196,37783211917454912755327005),(1209,9297978754048064987190),(1210,16712081623),(1212,16712081601),(1223,26599578080272879938953242),(1224,3383639),(1227,7896026205551691227270),(1245,87421711753363),(1257,3416411),(1261,1558296054712688666),(1265,9150666048727602757678),(1270,16107421726),(1285,15033172015),(1287,1135030266030686301),(1291,9150666047630171045977),(1293,14631354510),(1316,1135043456143368222),(1318,55616786497414924738887814),(1321,1116998267818156087),(1352,1008911880251736097),(1354,1126023616599343309),(1355,132506252443864),(1356,1008911880117420065),(1366,16711958729),(1369,131954281717904),(1376,1116998273120706712),(1416,14430126230),(1429,135255098466470),(1439,10551929453568162258970),(1446,16107405340),(1451,1130540411842740422),(1457,14429675667),(1461,15168364710),(1473,76171514222277364228300984),(1478,2048249),(1482,138555176788137),(1498,136905372663992),(1500,12765709898994048819229),(1504,1008923974476578905),(1523,136355549823191),(1525,12214255663),(1532,9076811512392046551190),(1533,29319808829440770737152026),(1545,138554640179401),(1546,2398328961401299927062),(1549,15571108055),(1563,9261369030620590309532),(1567,135255097991303),(1579,10671571089),(1583,135804719145014),(1584,16107618358),(1588,29319808829438021958082586),(1593,10551929453568162258958),(1597,13960265743),(1598,132506319511734),(1616,2398328948755641090062),(1617,16174891209),(1621,12013723782),(1644,13959946375),(1648,14832845003),(1650,87421443252359),(1652,8265006121920630620221),(1676,16846225574),(1694,36574286124867380379582496),(1697,10603585566),(1703,916150590515489564037988368414),(1705,105563720744993),(1707,85222285762590),(1715,1008889886528970839),(1729,76473782548150619974631605),(1743,5111721883150033760222099974701082),(1748,1121523862846480534),(1753,824246153319178382),(1759,1008911880251703329),(1784,292764214899236889),(1788,9798991919),(1791,11611021358),(1799,1008911879848984609),(1803,132506252296334),(1811,5111721883152100232445456947511441),(1815,16174817326),(1829,136905574195384),(1830,9187586568371209437337),(1837,100616723611694),(1842,15168102569),(1850,299610809352780439751368302624),(1851,9150449851754554531870),(1853,79167991570447),(1858,26296534905579585044480031),(1859,29319661151888348744564767),(1879,1135026959979126877),(1899,1966127),(1902,356554237623604547965805649945),(1914,8117414164280441520276),(1926,10200932376),(1932,119860459257998),(1943,864778000343957537),(1963,138005421367465),(1973,136905372737709),(1974,9150593986729276547159),(1979,1139548159443673269),(1980,16174620718),(1992,103372308143979641864503318),(2002,16107700288),(2003,16174424110),(2006,100615985512583),(2013,14832738439),(2027,75264635128894884081246356),(2029,36573585103541737588310047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521488 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe3fb80030031 0x212c428884302ca 0x7a40f280ad107a 0x6413c81eb0036) (w 0x23843a740ad82e6 0x1f7473b87f11a9e 0x2b600c8279015a 0x30e41e80df0185)) (q (w 0x25cc06f82df1829 0x2b2064c0c90186 0xec07680f1021a 0x2c7bc803900f6) (w 0x2e005804b00d6 0x3e940ac813b142d 0x646308b3f0d52 0x37c04c8b3e8073))) (q (q (w 0x1b0401dc4b1018a 0xe408f86130942 0x27b42be8be70032 0x2a404781290073) (w 0x15f400981c70082 0x198a035c00d0016 0x6a4262807b93a6 0x318404ccb3f0d4e)) (q (w 0x1ac056cb4d13da 0x4c0e380610082 0x15f45f380190ed2 0x2b2035c00b0252) (w 0x104030806b0236 0x2f9c00c8013038e 0x2c054808f0252 0x61c381406b8afa)))) (q (q (q (w 0x23c09580330712 0x3c4f681991f4a 0x4c0e38061169a 0x2c035857d0152) (w 0x10403381c68027 0x1ae009857d0016 0x116427c85191eed 0x274c0348f6d149a)) (q (w 0x37c35386a9029e 0x2fec4224069967e 0x1a442187bb18be 0x328c6c140698032) (w 0xc7421e83ed1232 0x116425c8c6881db 0x1fbc3f187b50fca 0x3406880ed00d2))) (q (q (w 0x3e9c02880a90252 0x265c0478f790fae 0x18403580e70032 0x15f403381c7013e) (w 0x3db2034c00b0026 0x1aa40a789d313b6 0x2a659f80df0d4e 0x214442180031079)) (q (w 0x6450780a91096 0x2cc2c884488007 0x10f433985750153 0xc0cd85ea8167) (w 0x1a471780b3141e 0x39c0e3801900c2 0x2c028812900ce 0x12c03580130afa))))) (q (q (q (q (w 0x176c38240138026 0x104033c1cd0e5e 0x44a034c0130016 0x340a6802d013a) (w 0x15f45f3801902e6 0x184033406b8676 0x6403580ac80cf 0x46a035c57d17ce)) (q (w 0x5cc006814d0072 0x4c034806700d6 0x19c056800b0252 0x2c0948be70032) (w 0xe6034857d0026 0xd2033c06100d9 0x4a402081d503a6 0x3540e44069839a))) (q (q (w 0x53401a802d00ca 0xb60e6812900f2 0x2144421807b0f75 0x1960c181ad0d4e) (w 0xc06182df02c9 0x19600c817300ca 0x19cc054803b0ae1 0x11406c80af087a)) (q (w 0xee00c81290676 0x1f945248e771a79 0xe00c8003141e 0x249c21085930fe5) (w 0xadc0628122808b 0x19465082d7045a 0x640b980c90186 0x1ed44a787dc80cb)))) (q (q (q (w 0x17403287e30fe2 0xfc0aa809f008a 0x43c0018c13087a 0x31f44cb81890076) (w 0xb47178169006a 0x7340b98fa700d2 0xe47bc800b0252 0x1cba001c57d0026)) (q (w 0x16c06e402d8bb6 0x99201ac0670312 0x27b409581970066 0x73401a8b4d001e) (w 0x3e00580030026 0x354c097806f0241 0x4c00581cd001e 0x1d4489400b8006))) (q (q (w 0xc025800a801f 0x15f473289e28007 0xddc44c400b8006 0xffc7c884ef0ef6) (w 0xfb44c888e5073e 0xe1420f86e70dd6 0x21c00780f70be2 0x50407282d71f4e)) (q (w 0x7540e881bf0196 0x54c1d3802f0dfe 0x2cac3eb80fd0b42 0x15f42da85990346) (w 0x38c1788023011e 0xc312800b01a2 0x17c42f680308027 0x15f447185991492)))))) (q (q (q (q (q (w 0x74400780cb05ae 0x1740b88fa7107e 0x8c0098e5b028e 0x2c06880e305e2) (w 0x119a001c0030c4a 0x6c15980b10c22 0xe943048ab28017 0xacc08386110222)) (q (w 0x2e05e801b0016 0x107c226815d07d9 0x2acc08380890162 0x2f400583010616) (w 0x2e04680870036 0x2d34007c12d0131 0x21c00c8c61098a 0x4e4f6861d0ce6))) (q (q (w 0x13145a6800f13d9 0x2c009400f98c2 0x71c00d811d0ce6 0x2cac04781b30fae) (w 0x2dc2be861d0202 0x2e32005c0f70006 0x1874100401380f2 0x3f5a018c57d0006)) (q (w 0xdc04a8e270c22 0x2a446df8913017a 0xc00981bb155a 0x2c0bb80338036) (w 0x6cc3eb8031038e 0x2e04780030afa 0xc00580511719 0xc60438b8c8017)))) (q (q (q (w 0x1f7c08140358006 0x16c04840398aa2 0x3bc11a836a8077 0x15f4001861d03e2) (w 0x2c4201fc1d50016 0x29404280eb0ea6 0x1161da80c10012 0xd442cf83a70145)) (q (w 0x5ec67080db00ba 0xec6ff89ed046e 0x6430e857d03e2 0x12c4068ef48097) (w 0x2401d80850142 0x642be81f1155a 0x2c001861d008a 0x2d3201dc03f006a))) (q (q (w 0x1162b484c511f2 0x1144588ce909c9 0x12c402e809313da 0x42c05b807f141e) (w 0x12e00180130ca2 0x12c007c00f0031 0x18742be81f10012 0xd401d80030026)) (q (w 0x1142724009807e 0x1fc507805d13da 0xc0098651016e 0xabc32084b1001e) (w 0xcec01b8025054e 0xfc004801b010a 0x2c00180130c3a 0xb409f4009806a))))) (q (q (q (q (w 0xe2007c00900c2 0x2b400c401b96c6 0x15f4018800f0036 0x2409480030026) (w 0x249c2be8c3e8013 0x44a007c61d0102 0x2e0a00dcdff007a 0x1c0c184890109ce)) (q (w 0x6c0c081bb1046 0x6e00180130c3a 0x22012c0b51521 0xc005800f0036) (w 0xcc0dd81de8037 0x2400d800302d6 0x15f4001800b001e 0x19cc61b8e4c805b))) (q (q (w 0x94797830309ce 0x5ac01680310312 0x2c00780090036 0x1422004c0030c3a) (w 0x19cc7ab800b82d2 0xa7c725400f8c3a 0x367c045401b854a 0x25d4026843d0032)) (q (w 0x6c04281290312 0x117471780590962 0x8141d38081001e 0x15f40438b571a32) (w 0x187400485a50ce6 0xb52004c0030026 0x644007c16303d2 0x38c06382f30156)))) (q (q (q (w 0x4e00480030c3a 0x49439b85d11259 0x21419d80a5033e 0x8c00980cb028a) (w 0x1cc02e82fd05e2 0x31c17980ab0322 0x4e004800301c6 0x27b447180cb001d)) (q (w 0x8c30e80131e5e 0x17417e82d705e2 0x31c17980ab0322 0x3e00480e30006) (w 0x4e02e8ca10329 0x4c6df87370ee9 0xb5c178802300c2 0x2ac007812905fa))) (q (q (w 0x38c00180c705e6 0x4e40aa40138012 0x3cbc6508d5702c6 0x187400781290026) (w 0xbf416b82f10046 0x31c17980ab00ba 0x2c00480e30006 0x38c03980c705e6)) (q (w 0xe32d80030012 0x109421e84410209 0x21cc74388aa8013 0xed43d68a530032) (w 0x39ec43a8df10356 0x177c1238ed703c6 0x2e006857d0006 0x5fa007ced70005))))))) (q (q (q (q (q (q (w 0x6407d8b6b0052 0x238c06780df0f5a 0x342ef887514a6 0xc005800f0356) (w 0x2fac0018d430afa 0x3f6c466400b8006 0x21e2009c87b1162 0x1ffc436886f00be)) (q (w 0x22747ed88a48037 0xf8c1d38564804b 0x85c004841f0842 0x3a12004c06300ba) (w 0x1164004857f05be 0x37c009801b004a 0x306c10481f28013 0x238a009c62316d6))) (q (q (w 0x6e2ef887514a6 0x282c43a8a531d0d 0x37c00d85df048e 0x15f40d580130032) (w 0x57c4c740258006 0xe9c54b84b108fe 0x2a54210880b074a 0x21c012843d1826)) (q (w 0x6406f801b00ba 0xc2be81ab0026 0x177c1238008804b 0x174012802b0032) (w 0x2c00781ab0036 0x15f4009801901be 0x177c00040098006 0x3c3400b88c48003)))) (q (q (q (w 0x2a5c63d84b10bbe 0x24143b2880b0b22 0x421e8c13152a 0x2c0d580870ce6) (w 0xc2be80130032 0x1f2a00bc00f0012 0x274c46388a11772 0x6e63986a70bbe)) (q (w 0x1ddc1f185350f0d 0x1740318e17003a 0x5c000801f0036 0x15f400980190012) (w 0x350c0058003001e 0x260018beb0006 0x1fca005c2fb0b5d 0x2f0441a40178882))) (q (q (w 0xbf428487ad1ed6 0x25d444a800b05e6 0x12c42a58da88017 0x16940058bb5058e) (w 0x2e4ba889508b2 0x2c02e80171cf5 0x3c2d281391142 0x62c00185df0c42)) (q (w 0x5f4098400b8012 0x14a00bc003010e 0xf140658a0b17f2 0x1d7c21d872d030a) (w 0x78c258862d0ec2 0x42c30088a10b42 0x231c07c8c1b076a 0x3442be88c510ea))))) (q (q (q (q (w 0x2c00480230c4e 0x6e00780030bbe 0x7600b80410e5d 0x1eb426f89551db9) (w 0x1f2c609844f101a 0x116402f89591416 0x231c300801d1142 0x204443a8895026a)) (q (w 0x3c00d81f7118a 0x8c001800b0bbe 0x260018d430012 0x2e138836500ad) (w 0x5600480150005 0x15d4797853d0021 0x110400a809b0482 0x4600780090b16))) (q (q (w 0xc0b68fbb00f9 0x25e402740158aea 0x15d429c8015000e 0x2c21e802b04e2) (w 0x350c004800f0022 0x77405f40078006 0x260988149051e 0xa005c0871435)) (q (w 0x1bd404240118356 0x21c6558130802b 0x10cc78c401b8006 0x5fa00ec75b0772) (w 0x2fa00fc0030afa 0x180407088c70042 0xe5469e833b1142 0x231425c80831cea)))) (q (q (q (w 0x204443a801114a6 0x642be8a0b1096 0x177c0078007003e 0x3fc0c640118006) (w 0x12c42c48d66803f 0x3abc463839500be 0x204444a88a1026a 0x4400f8a0b002e)) (q (w 0xc2ef800f000e 0xbc00580088023 0x1403b819303ee 0x1600180070022) (w 0x2600380550e5d 0x10c00480770039 0x1c00185df000a 0x26ec29f4005801e))) (q (q (w 0x9c0388a991c1e 0x35a004c18d031e 0x11c54c83d519ca 0x1600380050012) (w 0x600280010005 0x162be80130005 0x231437584df0229 0x212c0d580d3059e)) (q (w 0x3b5c43a87ad0f1a 0xc00280190bbe 0x160038c570afa 0x3b5c7b585b50199) (w 0x462b857d0006 0x2fc00a4009800e 0xb440f78ac10626 0x36cc07a80b901e6)))))) (q (q (q (w 0x140048df9012e 0x12004c0070006 0x1600380091f5a 0x2ec0c680e91bf1) (w 0x160038003000a 0xa004cc57000d 0x63c013802302fe 0x2e2be8007031a)) (q (w 0x4cc08b84170091 0xc0118b9502c2 0x25e43388001001a 0x10f476b400d8afa) (w 0x6c098800d05ee 0x240058109014e 0x63c01380230006 0x260008007031a))) (q (w 0x9c00480bb1bf1 0x1c001818d031e 0x10f466c4005800a 0x4001800f1bf2) (w 0x3800500aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h69 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521488 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3988,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z985 18),(R u98 Z1937 98),(R u57 Z2966 57)⟩,⟨⟨(R u88 Z385 88),Z4085,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u57 Z1251 57),(R u98 Z2148 98),Z3327⟩,⟨Z558,Z1433,Z2308,Z3644⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1051,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 Z3051 127)⟩,⟨⟨(R u65 Z440 65),(R Z4128 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2205,Z3456⟩,⟨(R Z614 u80 80),Z1478,Z2333,Z3741⟩,⟨Z784,(R u98 Z1740 98),Z2647,Z3925⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4039,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,(R u103 Z2047 103),(R Z3120 u128 128)⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3524⟩,⟨Z645,Z1503,Z2362,Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2753,Z3947⟩⟩,⟨⟨⟨Z305,(R Z4060 u117 117),Z305,Z305⟩,(R u88 Z1217 88),Z2094,Z3212⟩,⟨Z532,Z1403,Z2265,Z3596⟩,⟨Z694,Z1533,Z2435,Z3864⟩,⟨(R u82 Z914 82),Z1850,(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u98 Z1944 98),Z2978⟩,⟨⟨(R u88 Z395 88),Z4099,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1267,(R u98 Z2157 98),Z3337⟩,⟨Z562,Z1439,Z2319,Z3697⟩,⟨Z761,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2026,Z3071⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3463⟩,⟨Z618,Z1482,Z2341,Z3759⟩,⟨Z788,(R (R Z1769 u39 39) u51 51),(R u115 Z2680 115),Z3931⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4043,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 Z1156 88),Z2054,(R u127 Z3154 127)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1377,Z2247,Z3572⟩,⟨Z651,Z1508,Z2367,Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2776,Z3954⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4065,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u88 Z1224 88),(R Z2112 u97 97),(R Z3225 u128 128)⟩,⟨Z543,Z1413,Z2269,Z3615⟩,⟨Z704,Z1538,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨(R Z940 u51 51),(R Z1875 u39 39),(R u55 Z2865 55),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4007 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),Z1955,Z3007⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1286 u121 121),(R u98 Z2163 98),Z3412⟩,⟨Z584,Z1444,(R Z2324 u111 111),Z3719⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u115 Z2628 115),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u103 Z2039 103),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R u82 Z1334 82),Z2223,Z3489⟩,⟨Z628,(R Z1494 u95 95),Z2345,Z3764⟩,⟨Z792,(R u115 Z1780 115),Z2691,Z3938⟩⟩,⟨⟨⟨Z249,Z4049,Z249,Z249⟩,(R (R Z1181 u95 95) u119 119),Z2063,Z3196⟩,⟨Z519,(R Z1390 u95 95),Z2254,Z3579⟩,⟨Z660,Z1515,Z2371,Z3842⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2799,Z3960⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4071,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u88 Z1228 88),Z2117,(R u127 Z3253 127)⟩,⟨Z547,Z1423,Z2274,Z3620⟩,⟨Z716,Z1542,(R (R Z2482 u111 111) u128 128),Z3879⟩,⟨Z960,(R u34 Z1906 34),(R u88 Z2904 88),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u103 Z1997 103),(R Z3015 u121 121)⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1299 18),(R (R Z2193 u47 47) u59 59),Z3437⟩,⟨Z599,(R (R Z1469 u31 31) u61 61),Z2329,Z3733⟩,⟨Z780,(R u98 Z1735 98),(R (R u115 Z2642 115) u119 119),Z3921⟩⟩,⟨⟨⟨Z184,Z4033,Z184,Z184⟩,(R u88 (R u82 Z1115 82) 88),(R u103 Z2043 103),Z3113⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,Z1344,Z2229,Z3498⟩,⟨Z634,(R Z1499 u95 95),Z2357,Z3774⟩,⟨Z796,(R u115 (R u103 Z1791 103) 115),(R u55 Z2704 55),Z3943⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4055,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u88 Z1213 88),(R u57 Z2076 57),(R (R Z3201 u61 61) u64 64)⟩,⟨Z528,Z1398,Z2258,Z3589⟩,⟨(R Z670 u69 69),Z1528,Z2377,Z3859⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R Z2804 u117 117),Z3964⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4077,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1235,(R u34 Z2134 34),Z3319⟩,⟨Z554,Z1427,(R (R Z2299 u47 47) u61 61),Z3637⟩,⟨(R Z721 u80 80),Z1548,(R (R Z2487 u80 80) u128 128),Z3897⟩,⟨Z964,(R u34 Z1918 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z986 18),(R u98 Z1938 98),(R u57 Z2968 57)⟩,⟨⟨Z386,Z4088,Z386,Z386⟩,Z1256,(R u98 Z2151 98),Z3328⟩,⟨Z559,Z1436,Z2309,Z3651⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1630 u24 24) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1072 u69 69) u117 117),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),Z2211,Z3458⟩,⟨Z615,Z1479,Z2336,Z3745⟩,⟨Z785,(R u98 Z1742 98),(R Z2670 u51 51),Z3926⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1142 55),Z2051,(R Z3122 u128 128)⟩,⟨⟨Z498,(R Z4158 u117 117),Z498,Z498⟩,Z1369,Z2235,Z3525⟩,⟨Z647,Z1504,Z2363,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2761,Z3950⟩⟩,⟨⟨⟨Z308,Z4061,Z308,Z308⟩,(R u88 Z1218 88),Z2097,Z3220⟩,⟨Z539,Z1404,Z2266,Z3601⟩,⟨Z695,Z1534,Z2446,Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2859,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4000,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,(R u88 (R u82 Z1007 82) 88),(R u98 Z1948 98),Z2991⟩,⟨⟨(R Z401 u80 80),Z4101,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1273,(R u98 Z2158 98),Z3339⟩,⟨Z563,Z1440,Z2320,Z3706⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2028,Z3087⟩,⟨⟨(R u65 Z449 65),(R Z4136 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),(R Z2219 u111 111),Z3465⟩,⟨Z621,Z1483,Z2342,Z3760⟩,⟨Z789,(R u103 Z1777 103),(R u115 Z2681 115),Z3933⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4045 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1158 88),Z2055,(R u127 Z3166 127)⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1381,Z2250,Z3574⟩,⟨Z654,Z1509,Z2368,Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2793,(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z331,Z4068,Z331,Z331⟩,(R u88 Z1225 88),(R (R Z2114 u97 97) u121 121),(R Z3226 u128 128)⟩,⟨Z544,Z1415,Z2270,Z3616⟩,⟨Z706,Z1539,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z948,(R u103 Z1880 103),Z2897,(R Z3976 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4008 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u103 Z1985 103),Z3010⟩,⟨⟨(R u1 Z414 1),Z4117,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,Z2170,Z3417⟩,⟨Z588,Z1446,(R Z2325 u111 111),Z3722⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1714 34),(R u115 Z2630 115),Z3917⟩⟩,⟨⟨⟨Z172,(R Z4029 u117 117),Z172,Z172⟩,(R u82 Z1109 82),(R u103 Z2040 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4143 u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1337,Z2224,Z3491⟩,⟨Z630,(R Z1495 u95 95),Z2354,Z3765⟩,⟨Z793,Z1781,Z2699,Z3939⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R u88 Z1210 88),Z2064,(R (R Z3198 u61 61) u64 64)⟩,⟨Z522,(R Z1392 u95 95),Z2255,Z3582⟩,⟨Z663,Z1516,Z2374,Z3849⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R Z2800 u117 117),Z3961⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4072,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u88 Z1229 88),(R u34 Z2119 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z548,Z1424,Z2275,Z3632⟩,⟨(R Z718 u80 80),Z1545,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3881⟩,⟨(R u115 Z961 115),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z3016 u121 121)⟩,⟨⟨(R u1 Z426 1),Z4123,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),(R (R Z2195 u47 47) u59 59),Z3439⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),Z2330,Z3735⟩,⟨Z781,(R u98 Z1736 98),(R (R u115 Z2643 115) u119 119),Z3922⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R u82 Z1119 82),(R u103 Z2044 103),Z3117⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R (R Z1363 u31 31) u59 59),Z2230,Z3500⟩,⟨Z637,Z1500,Z2358,Z3793⟩,⟨Z797,(R u115 Z1792 115),(R u55 Z2712 55),Z3944⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4056,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u88 Z1214 88),(R u57 Z2080 57),Z3208⟩,⟨Z529,Z1399,Z2259,Z3591⟩,⟨Z671,Z1529,Z2378,Z3860⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R u63 (R u55 Z2808 55) 63),Z3965⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4078,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u57 Z1239 57),(R u34 Z2135 34),Z3321⟩,⟨Z555,Z1429,(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨Z722,Z1551,Z2488,Z3899⟩,⟨Z970,(R u34 Z1922 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 (R u82 Z997 82) 88),(R u98 Z1942 98),(R u57 Z2971 57)⟩,⟨⟨(R u88 Z389 88),(R Z4093 u117 117),(R u88 Z389 88),(R u88 Z389 88)⟩,Z1262,(R u98 Z2152 98),Z3331⟩,⟨Z560,Z1437,Z2310,Z3668⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1631 u24 24) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1074 u69 69) u117 117),Z2011,(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2212,Z3460⟩,⟨(R Z616 u80 80),Z1480,Z2338,Z3756⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u115 Z2678 115),Z3929⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4041,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1145 55),Z2052,(R Z3123 u128 128)⟩,⟨⟨Z501,(R Z4160 u117 117),Z501,Z501⟩,Z1370,Z2240,Z3553⟩,⟨Z648,Z1506,Z2364,Z3824⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2762,Z3951⟩⟩,⟨⟨⟨Z314,Z4063,Z314,Z314⟩,(R u88 Z1222 88),Z2103,Z3222⟩,⟨Z541,Z1407,Z2267,Z3613⟩,⟨Z702,Z1535,Z2448,Z3868⟩,⟨Z917,Z1860,(R u55 Z2860 55),Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u88 (R u82 Z1008 82) 88),(R u98 Z1949 98),Z3003⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,(R Z1283 u121 121),(R u98 Z2160 98),Z3341⟩,⟨Z564,Z1441,Z2322,Z3716⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2029,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1331 82),(R Z2221 u111 111),Z3467⟩,⟨Z622,Z1492,Z2343,Z3762⟩,⟨Z790,(R u115 (R u103 Z1778 103) 115),(R u115 Z2682 115),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1161 88),Z2056,(R (R Z3175 u117 117) u121 121)⟩,⟨⟨Z513,Z4167,Z513,Z513⟩,(R Z1388 u95 95),Z2252,Z3575⟩,⟨Z656,Z1510,Z2369,Z3840⟩,⟨(R u18 Z890 18),(R u98 Z1826 98),Z2794,Z3957⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4069,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u88 Z1226 88),(R (R Z2115 u97 97) u121 121),(R Z3227 u128 128)⟩,⟨Z545,Z1420,Z2271,Z3618⟩,⟨Z707,Z1540,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨(R u115 Z950 115),(R (R (R Z1903 u69 69) u97 97) u117 117),(R u88 Z2898 88),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u103 Z1988 103),(R Z3012 u121 121)⟩,⟨⟨(R u1 Z417 1),(R Z4119 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R (R Z2191 u47 47) u59 59),Z3420⟩,⟨Z590,Z1447,(R Z2326 u111 111),Z3724⟩,⟨Z778,(R u34 Z1719 34),(R u115 Z2640 115),Z3918⟩⟩,⟨⟨⟨Z175,Z4030,Z175,Z175⟩,(R u88 (R u82 Z1113 82) 88),(R u103 Z2041 103),Z3101⟩,⟨⟨(R Z484 u2 2),(R Z4144 u117 117),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1341,Z2227,Z3495⟩,⟨Z632,(R Z1496 u95 95),Z2355,Z3771⟩,⟨Z794,(R u115 (R u103 Z1789 103) 115),(R u55 Z2701 55),Z3940⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R u88 Z1211 88),(R u57 Z2067 57),(R (R Z3199 u61 61) u64 64)⟩,⟨Z524,(R Z1393 u95 95),Z2256,Z3585⟩,⟨(R Z666 u69 69),Z1526,Z2375,Z3854⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R Z2801 u117 117),Z3962⟩⟩,⟨⟨⟨Z343,(R Z4074 u117 117),Z343,Z343⟩,(R u88 Z1231 88),(R u34 Z2122 34),Z3317⟩,⟨Z550,Z1425,Z2276,Z3633⟩,⟨(R Z719 u80 80),Z1546,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3895⟩,⟨(R u115 Z962 115),(R u34 Z1911 34),(R u57 Z2922 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,(R (R u103 Z2007 103) u119 119),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨(R Z612 u80 80),(R (R Z1471 u31 31) u61 61),Z2331,Z3737⟩,⟨Z782,(R u98 Z1737 98),(R (R u115 Z2645 115) u119 119),Z3923⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,(R u82 Z1120 82),(R u103 Z2045 103),(R Z3118 u128 128)⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3505⟩,⟨Z638,Z1501,Z2359,Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u55 Z2713 55),Z3945⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,(R u88 Z1215 88),Z2086,Z3209⟩,⟨Z530,Z1400,Z2261,Z3593⟩,⟨Z678,Z1530,Z2379,Z3861⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R u63 (R u55 Z2815 55) 63),Z3966⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4081,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1242 57),(R u34 Z2137 34),Z3323⟩,⟨Z556,Z1430,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨(R Z723 u80 80),Z1606,(R Z2511 u51 51),Z3900⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R u98 Z1943 98),Z2977⟩,⟨⟨(R u88 Z391 88),Z4095,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1264,(R u98 Z2154 98),Z3333⟩,⟨Z561,Z1438,Z2311,Z3670⟩,⟨(R (R Z750 u31 31) u47 47),(R u88 Z1643 88),(R u34 (R u18 Z2561 18) 34),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2025,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),(R Z2217 u111 111),Z3462⟩,⟨(R Z617 u80 80),Z1481,Z2339,Z3758⟩,⟨Z787,Z1746,(R u115 Z2679 115),Z3930⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4042,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1148 55),Z2053,(R u127 Z3153 127)⟩,⟨⟨(R Z509 u66 66),(R Z4161 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1375,Z2242,Z3559⟩,⟨Z650,Z1507,Z2365,Z3833⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2773,Z3952⟩⟩,⟨⟨⟨Z317,Z4064,Z317,Z317⟩,(R u88 Z1223 88),(R (R Z2111 u97 97) u121 121),(R Z3224 u128 128)⟩,⟨Z542,Z1412,Z2268,Z3614⟩,⟨Z703,Z1536,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z934,Z1872,(R u55 Z2862 55),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4004,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1950 98),Z3004⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1285 u121 121),(R u98 Z2161 98),Z3385⟩,⟨Z565,Z1442,(R Z2323 u111 111),Z3718⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),(R Z2222 u111 111),Z3488⟩,⟨Z626,Z1493,Z2344,Z3763⟩,⟨Z791,(R u103 Z1779 103),Z2690,Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2057,Z3177⟩,⟨Z518,(R Z1389 u95 95),Z2253,Z3578⟩,⟨Z657,Z1513,Z2370,Z3841⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2795,Z3959⟩⟩,⟨⟨⟨Z334,Z4070,Z334,Z334⟩,(R u88 Z1227 88),(R (R Z2116 u97 97) u121 121),(R Z3229 u128 128)⟩,⟨Z546,Z1421,Z2273,Z3619⟩,⟨Z715,Z1541,Z2472,Z3878⟩,⟨(R u115 Z952 115),Z1905,(R u88 Z2901 88),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u103 Z1991 103),(R Z3013 u121 121)⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),(R Z2192 u47 47),Z3432⟩,⟨Z594,Z1453,(R Z2328 u111 111),Z3730⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2641 115) u119 119),Z3919⟩⟩,⟨⟨⟨Z176,Z4032,Z176,Z176⟩,(R u88 (R u82 Z1114 82) 88),(R u103 Z2042 103),Z3111⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1343,Z2228,Z3496⟩,⟨Z633,(R Z1497 u95 95),Z2356,Z3773⟩,⟨Z795,(R u103 Z1790 103),(R u55 Z2703 55),Z3942⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,(R u88 Z1212 88),(R u57 Z2070 57),(R (R Z3200 u61 61) u64 64)⟩,⟨Z525,Z1394,Z2257,Z3587⟩,⟨(R Z669 u69 69),Z1527,Z2376,Z3858⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R Z2802 u117 117),Z3963⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4075,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u88 Z1234 88),(R u34 Z2125 34),Z3318⟩,⟨Z551,Z1426,(R (R Z2297 u47 47) u61 61),Z3635⟩,⟨(R Z720 u80 80),Z1547,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3896⟩,⟨(R u115 Z963 115),(R u34 Z1916 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u127 Z3050 127)⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2200,Z3452⟩,⟨(R Z613 u80 80),(R (R Z1473 u31 31) u61 61),Z2332,Z3739⟩,⟨Z783,(R u98 Z1739 98),(R (R u115 Z2646 115) u119 119),Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4036,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),(R u103 Z2046 103),(R Z3119 u128 128)⟩,⟨⟨Z492,Z4151,Z492,Z492⟩,(R (R Z1366 u31 31) u59 59),Z2232,Z3521⟩,⟨Z643,Z1502,Z2361,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u55 Z2716 55),Z3946⟩⟩,⟨⟨⟨Z302,Z4058,Z302,Z302⟩,(R u88 Z1216 88),Z2091,Z3211⟩,⟨Z531,Z1401,Z2262,Z3595⟩,⟨Z690,Z1532,Z2380,Z3863⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R u63 (R u55 Z2821 55) 63),Z3967⟩⟩,⟨⟨⟨Z383,Z4083,Z383,Z383⟩,(R u57 Z1248 57),(R u98 Z2145 98),Z3325⟩,⟨Z557,Z1432,Z2307,Z3642⟩,⟨Z724,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3901⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z2965,Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

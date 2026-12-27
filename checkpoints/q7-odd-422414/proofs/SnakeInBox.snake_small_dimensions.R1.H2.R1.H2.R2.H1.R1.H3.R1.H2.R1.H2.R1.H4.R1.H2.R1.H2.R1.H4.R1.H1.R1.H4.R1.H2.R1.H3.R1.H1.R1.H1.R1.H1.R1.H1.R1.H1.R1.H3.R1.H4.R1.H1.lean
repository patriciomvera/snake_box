import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2439738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416639129) (lf 123710025179345) (lf 123155772080156)) (node (lf 10403111059) (lf 13423403142) (lf 1108019665060905138) (lf 835651)) (node (lf 85837127663781805736280084) (lf 133605361361107) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 3288703019) (lf 123709622395033) (lf 3440993) (lf 3288703019))) (node (node (lf 13355786375) (lf 103366643826858) (lf 7047274567) (lf 827422)) (node (lf 30238650343447) (lf 1663051) (lf 16712130803) (lf 133055269191766)) (node (lf 35736342749209) (lf 7852433429) (lf 3326251) (lf 35736342749209)) (node (lf 1369121227708629008) (lf 999920078253867162) (lf 3252619) (lf 1369121227708629008))) (node (node (lf 5033517067) (lf 139100906021021) (lf 129758144512202) (lf 1425510)) (node (lf 963853893275631750) (lf 14832771277) (lf 1121531563521802424) (lf 16241279078)) (node (lf 106113677893785) (lf 122610110881943) (lf 3408193) (lf 106113677893785)) (node (lf 1548467) (lf 105181121531399715324264476) (lf 83572547584016) (lf 1548467))) (node (node (lf 96216999387275) (lf 106115221553312) (lf 15906513073) (lf 12483084346)) (node (lf 32437673615371) (lf 53331750363153) (lf 2015454) (lf 32437673615371)) (node (lf 1368103) (lf 66526963769417) (lf 3342675) (lf 1368103)) (node (lf 135801968418983) (lf 139103053652125) (lf 105563317338136) (lf 135801968418983)))) (node (node (node (lf 9799024774) (lf 136901614297241) (lf 1013431976714764448) (lf 136349911810076)) (node (lf 14161240211) (lf 5436416009) (lf 68727597867123) (lf 15033172046)) (node (lf 8117414157133615890572) (lf 120410953375891) (lf 3490077) (lf 8117414157133615890572)) (node (lf 4094042157) (lf 1794139) (lf 3309923) (lf 4094042157))) (node (node (lf 13355901063) (lf 1548349) (lf 6912794663) (lf 16643981342)) (node (lf 47830836371475) (lf 129207314768011) (lf 16577880247) (lf 14630559834)) (node (lf 53330676293663) (lf 14832836821) (lf 3359031) (lf 53330676293663)) (node (lf 12953460881) (lf 1810525) (lf 3449251) (lf 12953460881))) (node (node (lf 13624270987) (lf 16980091037) (lf 1941613) (lf 117659958689846)) (node (lf 119307817394327) (lf 5436465227) (lf 68727329235005) (lf 136355146301546)) (node (lf 123708011454621) (lf 9076798002144061571222) (lf 3547567) (lf 123708011454621)) (node (lf 1515669) (lf 123709890977949) (lf 102264245534736) (lf 1515669))) (node (node (lf 44533509398543) (lf 811075) (lf 15839396016) (lf 138550948364346)) (node (lf 102814874558611) (lf 15101206729) (lf 3260675) (lf 102814874558611)) (node (lf 3825606697) (lf 136903762043093) (lf 3490135) (lf 3825606697)) (node (lf 1107986675685277846) (lf 15101321435) (lf 123155503644696) (lf 1107986675685277846)))) (node (node (node (lf 4764803079) (lf 1531963) (lf 63229100089443) (lf 12214255646)) (node (lf 46731190542357) (lf 15638012103) (lf 136905641320661) (lf 16241279054)) (node (lf 1288047087694561294) (lf 1089988771796639890) (lf 3440927) (lf 1288047087694561294)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 3342701) (lf 97318524510375))) (node (node (lf 1138699) (lf 68723570860061) (lf 13282128667113555558440) (lf 639011)) (node (lf 84022336846697872777953286) (lf 7315497035) (lf 66528305946681) (lf 136354072559706)) (node (lf 35736342732817) (lf 14832803989) (lf 3522871) (lf 35736342732817)) (node (lf 12550856883) (lf 53332555816989) (lf 3219847) (lf 12550856883))) (node (node (lf 42333143965709) (lf 1441187618913386528) (lf 139104127639757) (lf 128655075131446)) (node (lf 7969822190145161560200) (lf 5302214671) (lf 1711436585126035516) (lf 138555109113976)) (node (lf 123708011454609) (lf 53332287348821) (lf 3293509) (lf 123708011454609)) (node (lf 2007189) (lf 121510733389981) (lf 9664512016) (lf 2007189))) (node (node (lf 1543675923) (lf 1745097) (lf 1666395641519816786) (lf 123158187999296)) (node (lf 120409073885339) (lf 1728595) (lf 3449251) (lf 120409073885339)) (node (lf 1400875) (lf 123709622509721) (lf 3391835) (lf 1400875)) (node (lf 35737953558569) (lf 1843297) (lf 138548666662936) (lf 35737953558569)))) (node (node (node (lf 4765048839) (lf 1414162721943142426) (lf 827491) (lf 639006)) (node (lf 117108525703317) (lf 14027399305) (lf 16443662549) (lf 123159664394326)) (node (lf 18144022470673) (lf 7852433491) (lf 3227941) (lf 18144022470673)) (node (lf 96218677297294) (lf 121510733373595) (lf 3424627) (lf 96218677297294))) (node (node (lf 2885804043) (lf 106115557187741) (lf 7315742763) (lf 16241279011)) (node (lf 118207768879239) (lf 7315496973) (lf 1693419987324829752) (lf 136354475212896)) (node (lf 53328528744465) (lf 1540279456911474710) (lf 3506491) (lf 53328528744465)) (node (lf 102816619585683) (lf 68725987057741) (lf 3441021) (lf 102816619585683))) (node (node (lf 17043571204103) (lf 869298094524989600) (lf 876623) (lf 117660227125306)) (node (lf 50029725442067) (lf 53331750412365) (lf 139104597409980) (lf 50029725442067)) (node (lf 352291) (lf 53332287348761) (lf 3162443) (lf 352291)) (node (lf 1396146674501828646) (lf 139103322218701) (lf 85772107743256) (lf 1396146674501828646))) (node (node (lf 3422740499) (lf 56630687899719) (lf 135806129692899) (lf 136352327729216)) (node (lf 981870491076804746) (lf 102158438002440724053245970) (lf 3244303) (lf 981870491076804746)) (node (lf 129204361715851) (lf 136904298930389) (lf 3244381) (lf 129204361715851)) (node (lf 35737953443865) (lf 1585320401054597152) (lf 105563585773596) (lf 35737953443865))))) (node (node (node (node (lf 1138823) (lf 16711622839) (lf 123710025179297) (lf 10469818396)) (node (lf 12013723795) (lf 1646665) (lf 1099011914909499570) (lf 16241279043)) (node (lf 85837127663781805736280076) (lf 120410819158163) (lf 3244315) (lf 85837127663781805736280076)) (node (lf 4094009387) (lf 136904298930329) (lf 3490145) (lf 4094009387))) (node (node (lf 10134610055) (lf 103366643826842) (lf 7047274535) (lf 835614)) (node (lf 47830836387863) (lf 58829979639883) (lf 16712130775) (lf 136353804124246)) (node (lf 53328528793625) (lf 14564368595) (lf 3309873) (lf 53328528793625)) (node (lf 106114751783057) (lf 999920078253801626) (lf 3375481) (lf 106114751783057))) (node (node (lf 10403029131) (lf 12953559197) (lf 129758144512170) (lf 102266795671606)) (node (lf 1253401) (lf 15906513101) (lf 1121531562716496056) (lf 16643981414)) (node (lf 123705863938201) (lf 122609976631447) (lf 3440961) (lf 123705863938201)) (node (lf 1466517) (lf 123709890978005) (lf 85771570872336) (lf 1466517))) (node (node (lf 96216999387271) (lf 581699) (lf 15638077617) (lf 128655343566906)) (node (lf 50029859659787) (lf 15101206733) (lf 3162371) (lf 50029859659787)) (node (lf 100617059360903) (lf 66526963769369) (lf 3359063) (lf 100617059360903)) (node (lf 135801968320663) (lf 9298167940976811344076) (lf 10201186328) (lf 135801968320663)))) (node (node (node (lf 1105927) (lf 12953526425) (lf 1013431976714698912) (lf 138548935098396)) (node (lf 14161436819) (lf 7047159881) (lf 68727597867093) (lf 827470)) (node (lf 10551681742394114621454) (lf 133605092909203) (lf 3522845) (lf 10551681742394114621454)) (node (lf 7315267629) (lf 1558296054712647754) (lf 3309929) (lf 7315267629))) (node (node (lf 9740205152083120300038) (lf 35738222026797) (lf 1908841) (lf 16912449566)) (node (lf 30238650327047) (lf 119860459298954) (lf 16577650871) (lf 14630568026)) (node (lf 18143888220177) (lf 16443449557) (lf 3408183) (lf 18143888220177)) (node (lf 1466419) (lf 53332555817045) (lf 3506553) (lf 1466419))) (node (node (lf 11476885643) (lf 1581121) (lf 13429720636300764741676) (lf 119858981978166)) (node (lf 6789122479188201341064) (lf 5436465223) (lf 1711436585663037532) (lf 138554169589866)) (node (lf 106113677861009) (lf 9076798002144061472918) (lf 3178821) (lf 106113677861009)) (node (lf 2007225) (lf 139103053766869) (lf 105562780467216) (lf 2007225))) (node (node (lf 44533509398541) (lf 630857) (lf 15570960560) (lf 12885540928)) (node (lf 120407060603027) (lf 14027399313) (lf 3293443) (lf 120407060603027)) (node (lf 3288670217) (lf 119311441764505) (lf 3539287) (lf 3288670217)) (node (lf 1107986675685179542) (lf 15101321431) (lf 10201382936) (lf 1107986675685179542)))) (node (node (node (lf 1543626759) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 12482723870)) (node (lf 1243039678521843730) (lf 13490512009) (lf 16712114419) (lf 16643981390)) (node (lf 1288046537603203086) (lf 1089990970819895442) (lf 3490079) (lf 1288046537603203086)) (node (lf 96768768688294) (lf 122610379350227) (lf 3285391) (lf 96768768688294))) (node (node (lf 1006739467) (lf 68723839311901) (lf 16712016073) (lf 14362001443)) (node (lf 100615582834835) (lf 6241787981) (lf 1693419988130267224) (lf 138553095848026)) (node (lf 53328528777233) (lf 9003002018649834406036) (lf 3359035) (lf 53328528777233)) (node (lf 12282388627) (lf 68725718605853) (lf 3375485) (lf 12282388627))) (node (node (lf 112159850864778) (lf 1441187618644951072) (lf 16980484301) (lf 136351656640566)) (node (lf 1269787) (lf 5302181903) (lf 139104664527069) (lf 1269787)) (node (lf 864779649611399312) (lf 48934106603545) (lf 3342661) (lf 864779649611399312)) (node (lf 1098981675520901268) (lf 139103053766813) (lf 128652524994576) (lf 1098981675520901268))) (node (node (lf 1812111379) (lf 1745101) (lf 1666395641519816754) (lf 12885737536)) (node (lf 120409073868947) (lf 63228026200147) (lf 3514795) (lf 120409073868947)) (node (lf 10994736873683535806474) (lf 136903762043081) (lf 3440987) (lf 10994736873683535806474)) (node (lf 35737953558553) (lf 53332555800657) (lf 10469228572) (lf 35737953558553)))) (node (node (node (lf 9597689991) (lf 103916399583387) (lf 860261) (lf 14362001438)) (node (lf 14295474325) (lf 15638143177) (lf 139104933028053) (lf 14362124374)) (node (lf 35736342749213) (lf 6241853525) (lf 3309861) (lf 35736342749213)) (node (lf 1450033) (lf 122610245066907) (lf 3506547) (lf 1450033))) (node (node (lf 5033287691) (lf 139101174472891) (lf 59930565173323) (lf 12886327360)) (node (lf 118209782161559) (lf 14027432139) (lf 136905641238745) (lf 138553498501216)) (node (lf 53330676293657) (lf 1540279456911376406) (lf 3522875) (lf 53330676293657)) (node (lf 133603213631667) (lf 53332555702301) (lf 3506557) (lf 133603213631667))) (node (node (lf 43432789811215) (lf 106115490054320) (lf 843855) (lf 119859250413626)) (node (lf 50029725442059) (lf 53331750412361) (lf 139104597278908) (lf 50029725442059)) (node (lf 417827) (lf 48934106505241) (lf 3342667) (lf 417827)) (node (lf 1396146674501828630) (lf 123709890863261) (lf 10200793112) (lf 1396146674501828630))) (node (node (lf 5570224147) (lf 56630687948871) (lf 135805995344051) (lf 138551351017536)) (node (lf 1286173) (lf 102158438020455122562727954) (lf 3277077) (lf 1286173)) (node (lf 129205167022219) (lf 123709622493337) (lf 3318163) (lf 129205167022219)) (node (lf 66524816023593) (lf 123710025212121) (lf 10469621788) (lf 66524816023593))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 123710025113761) (lf 128653330300956)) (node (lf 14161207443) (lf 5436416071) (lf 1108019114164240562) (lf 14362001486)) (node (lf 8117288054694580748428) (lf 133604958691475) (lf 3375389) (lf 8117288054694580748428)) (node (lf 3020251149) (lf 136903761928345) (lf 3514795) (lf 3020251149))) (node (node (lf 11208351879) (lf 103366643761306) (lf 57731273252903) (lf 15704342558)) (node (lf 47832447000599) (lf 99740291179273090748661770) (lf 16712130743) (lf 138552827412566)) (node (lf 35736342749201) (lf 14832804051) (lf 3162419) (lf 35736342749201)) (node (lf 12953460911) (lf 990912328639266970) (lf 3408249) (lf 12953460911))) (node (node (lf 10403045515) (lf 16980123837) (lf 129758144315562) (lf 105565330604086)) (node (lf 84628054252200188107210772) (lf 14027432077) (lf 1121530463204868280) (lf 16912449638)) (node (lf 106113677893777) (lf 9076798002144061571270) (lf 3506497) (lf 106113677893777)) (node (lf 2007219) (lf 123709890977997) (lf 9663922192) (lf 2007219))) (node (node (lf 79174434898054) (lf 614467) (lf 15839592656) (lf 133053390143546)) (node (lf 50031738740763) (lf 123709085556881) (lf 3187075) (lf 50031738740763)) (node (lf 11678310534) (lf 103972048106303450790821912) (lf 3408215) (lf 11678310534)) (node (lf 828762948696850582) (lf 8265136760400524181660) (lf 117657945423896) (lf 828762948696850582)))) (node (node (node (lf 1006706695) (lf 16711688377) (lf 1013431976446263456) (lf 286750)) (node (lf 1220629) (lf 14027399367) (lf 13724918087124272316500) (lf 835662)) (node (lf 1288047087694594070) (lf 133605361344659) (lf 3359007) (lf 1288047087694594070)) (node (lf 7315365933) (lf 1558296054712647706) (lf 3244397) (lf 7315365933))) (node (node (lf 110511187370119) (lf 35738222026781) (lf 66527500755017) (lf 12214255651)) (node (lf 47830836371463) (lf 5436448843) (lf 1117028513516011702) (lf 128657491050586)) (node (lf 35736342732825) (lf 14564368533) (lf 3424567) (lf 35736342732825)) (node (lf 63225878470707) (lf 53332555817037) (lf 3539321) (lf 63225878470707))) (node (node (lf 13624369291) (lf 35738222010417) (lf 16980484331) (lf 123157516910646)) (node (lf 7969822190145161576596) (lf 5436465167) (lf 1711436585663037500) (lf 136355683172466)) (node (lf 123705863905425) (lf 9076798001593970114710) (lf 3195205) (lf 123705863905425)) (node (lf 1548437) (lf 121510733455517) (lf 9664315408) (lf 1548437))) (node (node (lf 44533509398537) (lf 11953940565911115726914) (lf 1990771) (lf 117660629778496)) (node (lf 102814874558603) (lf 15101206673) (lf 3326211) (lf 102814874558603)) (node (lf 7046832169) (lf 123709622509769) (lf 3211609) (lf 7046832169)) (node (lf 1107986125593821334) (lf 14967070935) (lf 128653061865496) (lf 1107986125593821334)))) (node (node (node (lf 4764852231) (lf 1414163272303001626) (lf 1917155) (lf 12885426206)) (node (lf 14295408787) (lf 14564335817) (lf 139104664576213) (lf 16912449614)) (node (lf 1318945) (lf 1089990970954113170) (lf 3522847) (lf 1318945)) (node (lf 96768768688270) (lf 122610379350171) (lf 3359091) (lf 96768768688270))) (node (node (lf 2885787659) (lf 68723570745373) (lf 16644907208) (lf 14630469667)) (node (lf 118207768879251) (lf 5436448781) (lf 1693419988130267192) (lf 15033221216)) (node (lf 53330676293661) (lf 1761367) (lf 3391803) (lf 53330676293661)) (node (lf 16308953267) (lf 68725987057749) (lf 3391869) (lf 16308953267))) (node (node (lf 1171471) (lf 106115557171361) (lf 138554371817676) (lf 105565599039546)) (node (lf 32437673631771) (lf 12322785372643846045710) (lf 139104127525053) (lf 32437673631771)) (node (lf 1008911880453062800) (lf 53332287348809) (lf 3162439) (lf 1008911880453062800)) (node (lf 1499191) (lf 139103322218709) (lf 136349106503696) (lf 1499191))) (node (node (lf 5570207763) (lf 14228750536) (lf 1666395641519685682) (lf 128655746220096)) (node (lf 120409073868939) (lf 63228026216531) (lf 3547567) (lf 120409073868939)) (node (lf 102816082649227) (lf 119311441666201) (lf 3490139) (lf 102816082649227)) (node (lf 66524816023607) (lf 1585320401323098144) (lf 100066027552796) (lf 66524816023607)))) (node (node (node (lf 10134560903) (lf 102816351084699) (lf 893029) (lf 14630469662)) (node (lf 1237015) (lf 14564270217) (lf 16980582645) (lf 14362132566)) (node (lf 53328528793629) (lf 7852466261) (lf 3326245) (lf 53328528793629)) (node (lf 35737416605713) (lf 122610245001371) (lf 3539315) (lf 35737416605713))) (node (node (lf 2885902347) (lf 12685107357) (lf 130307900334251) (lf 1425486)) (node (lf 118209782145171) (lf 14832738507) (lf 1121531563521933528) (lf 835685)) (node (lf 53330676293649) (lf 1540278906820018198) (lf 3350935) (lf 53330676293649)) (node (lf 133603213598867) (lf 68725987057693) (lf 3539325) (lf 133603213598867))) (node (node (lf 43432789794823) (lf 106115490054304) (lf 15906709713) (lf 123157785346106)) (node (lf 50031738724379) (lf 53331750412305) (lf 139104060407996) (lf 50031738724379)) (node (lf 811043) (lf 66526426882073) (lf 3359055) (lf 811043)) (node (lf 1396146674501730326) (lf 139103322218653) (lf 100065759117336) (lf 1396146674501730326))) (node (node (lf 5570256915) (lf 56630687883271) (lf 1108019665061036242) (lf 639043)) (node (lf 51129237069845) (lf 120410953392339) (lf 3277079) (lf 51129237069845)) (node (lf 102266259726474) (lf 136903762026649) (lf 3375457) (lf 102266259726474)) (node (lf 66524816023577) (lf 123710025212113) (lf 117658213859356) (lf 66524816023577))))) (node (node (node (node (lf 1204363) (lf 136902151184567) (lf 1013431976714764496) (lf 133051376877596)) (node (lf 12013756563) (lf 5973352521) (lf 2007157) (lf 14630469710)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3391773) (lf 8117414157133615939732)) (node (lf 7315234859) (lf 8265118743802991411352) (lf 3539297) (lf 7315234859))) (node (node (lf 11208417415) (lf 102816283967642) (lf 6913024071) (lf 16241279006)) (node (lf 30238650327059) (lf 129207314784459) (lf 16577880279) (lf 123159932829786)) (node (lf 53328528793617) (lf 16443416787) (lf 3277107) (lf 53328528793617)) (node (lf 11879702673) (lf 999919527894007962) (lf 3424633) (lf 11879702673))) (node (node (lf 11476787339) (lf 139101174472861) (lf 129207784521898) (lf 12214452278)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 2072701) (lf 133056611369066)) (node (lf 123705863938193) (lf 8191327264458147414166) (lf 3522881) (lf 123705863938193)) (node (lf 1548473) (lf 139103322218715) (lf 100065222246416) (lf 1548473))) (node (node (lf 1187857) (lf 680003) (lf 15839592624) (lf 136351925076026)) (node (lf 85232590957988797898440714) (lf 14027432081) (lf 3227907) (lf 85232590957988797898440714)) (node (lf 12215181446) (lf 123709622509781) (lf 3424599) (lf 12215181446)) (node (lf 1107986675685277862) (lf 9298154428528259072156) (lf 119856968712216) (lf 1107986675685277862)))) (node (node (node (lf 2617319431) (lf 16711622809) (lf 1013430876934635680) (lf 1425438)) (node (lf 15944596496403) (lf 14564270279) (lf 139104933028083) (lf 15704342606)) (node (lf 1288047087694594062) (lf 981902380739747986) (lf 3408159) (lf 1288047087694594062)) (node (lf 7315234829) (lf 1558296054712582170) (lf 3309933) (lf 7315234829))) (node (node (lf 109960827576454) (lf 68723839311931) (lf 66527500754985) (lf 12482723875)) (node (lf 47832447049751) (lf 6241755211) (lf 2039929) (lf 133055537627226)) (node (lf 53328528777241) (lf 16443482325) (lf 3506487) (lf 53328528777241)) (node (lf 11289920813158002606098) (lf 68725987057755) (lf 3187075) (lf 11289920813158002606098))) (node (node (lf 13624500363) (lf 1441187618913452064) (lf 15906726093) (lf 12214648886)) (node (lf 7969822186296669536392) (lf 5302214727) (lf 1711436585662906428) (lf 138554706460786)) (node (lf 123708011454617) (lf 1777753) (lf 3227973) (lf 123708011454617)) (node (lf 2007229) (lf 139103053766861) (lf 123154966773776) (lf 2007229))) (node (node (lf 1204243) (lf 1679561) (lf 64329148424243) (lf 119859653066816)) (node (lf 120407060603019) (lf 1008921229187940496) (lf 3350935) (lf 120407060603019)) (node (lf 7046897705) (lf 136904298930391) (lf 3359067) (lf 7046897705)) (node (lf 1515577) (lf 123160269373654) (lf 136349643374616) (lf 1515577)))) (node (node (node (lf 4764917767) (lf 1414163272302936090) (lf 1982691) (lf 548894)) (node (lf 10537345173) (lf 15638077641) (lf 16980549875) (lf 119861129461846)) (node (lf 18144022470681) (lf 6241820755) (lf 3178789) (lf 18144022470681)) (node (lf 96768768655502) (lf 121510733439131) (lf 3391859) (lf 96768768655502))) (node (node (lf 1812062219) (lf 12953559227) (lf 1925227) (lf 835619)) (node (lf 100615582834823) (lf 7315628109) (lf 1693419988130136120) (lf 128657893703776)) (node (lf 35736342700049) (lf 1540279456911474758) (lf 3440955) (lf 35736342700049)) (node (lf 16308986035) (lf 53332555767837) (lf 3416479) (lf 16308986035))) (node (node (lf 17043571204107) (lf 106115557105825) (lf 876647) (lf 12482887738)) (node (lf 50029859676187) (lf 1712209) (lf 139104597410012) (lf 50029859676187)) (node (lf 1008911880453030032) (lf 66526963769431) (lf 3342663) (lf 1008911880453030032)) (node (lf 31339772796951) (lf 123709890928797) (lf 138548129792016) (lf 31339772796951))) (node (node (lf 1812127763) (lf 43435608825863) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 837755303000948874) (lf 63227757748243) (lf 3260681) (lf 837755303000948874)) (node (lf 129205167055019) (lf 136903762043033) (lf 3539291) (lf 129205167055019)) (node (lf 66524279136281) (lf 1585320401323032608) (lf 102265050841116) (lf 66524279136281)))) (node (node (node (lf 11208302727) (lf 846779546229620890) (lf 958565) (lf 15033171998)) (node (lf 17044108140563) (lf 15638012041) (lf 16712114389) (lf 128657222615126)) (node (lf 18144022437905) (lf 6241820693) (lf 3244331) (lf 18144022437905)) (node (lf 35737416572945) (lf 999920078253867210) (lf 3309941) (lf 35737416572945))) (node (node (lf 5033385995) (lf 16980091067) (lf 130307900137643) (lf 14631157850)) (node (lf 118209782145159) (lf 15906480331) (lf 1121531563521933496) (lf 15704342630)) (node (lf 88521223381137) (lf 122610110882003) (lf 3375425) (lf 88521223381137)) (node (lf 1515699) (lf 105180088500219139439820828) (lf 3383707) (lf 1515699))) (node (node (lf 9961593089371192508422) (lf 106115489988768) (lf 15906709681) (lf 12483076154)) (node (lf 32437673615379) (lf 53331750395921) (lf 2023647) (lf 32437673615379)) (node (lf 1315106069726691362) (lf 66526963769429) (lf 3162451) (lf 1315106069726691362)) (node (lf 1396146124410372118) (lf 139103053717661) (lf 102264782405656) (lf 1396146124410372118))) (node (node (lf 14161191059) (lf 98531217785703672605851654) (lf 1108019665061036210) (lf 14362001475)) (node (lf 85835946946058649289785356) (lf 133605092925651) (lf 3490073) (lf 85835946946058649289785356)) (node (lf 128655344099466) (lf 136904298930377) (lf 3408225) (lf 128655344099466)) (node (lf 12953526455) (lf 123710025212065) (lf 119857237147676) (lf 12953526455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1432369c29504e9 0x1b5629f850d8b7e 0xd8c2f546d7821a 0x1b6e072810c8db3) (w 0x1ad22a3c4f50a8d 0x151236cc6c30db2 0x1b76289825309e6 0x169a36fc0d30445)) (q (w 0x1b8e2a186e18b52 0x16021bac37504e9 0x169e2d386e58b52 0xfe2373c4b707f2) (w 0x14342be46e98252 0x168a376c1110dd7 0x16fc2be46ef8b7e 0x14ce2df85328de3))) (q (q (w 0x57c2a8857b0a35 0x1bbc29446f384da 0x1bd60f781e88ddf 0x145237bc2bb0da5) (w 0x5dc0cc451589ea 0x2dc0b181ea8df3 0x1bf605786da8df7 0x7bc37fc09d03d1)) (q (w 0x1c0e072810e8e03 0x4942e747058252 0x6f400447078252 0x145c2d78524837b) (w 0x762292c15f035e 0x8a436f470983ea 0x1c2e299853e8dbf 0x4a4117824f0426)))) (q (q (q (w 0x1c3e22684648e1b 0x102420583230ded 0x1bde1f483a30742 0x9b42bc85a10a9d) (w 0x12ac27043bf877e 0x94436a81108e23 0x1c560d282608e27 0x1c5e2da85b70afd)) (q (w 0x160a38cc4330979 0x1c762a2871b8b0a 0xba4206471f87ee 0x13c6278852c8e43) (w 0x1502296c6eb07ed 0x944391c5b50b6e 0x3ac07780088e4b 0x15be2df856e8e4f))) (q (q (w 0x13cc29c47298afa 0x14d62db85348e57 0x1cac2ba472d8a1e 0x3a407680088e57) (w 0x1cc62b785b28e5f 0x1cce1ec83d504e9 0xd121b5c36b06e9 0x9421bac307094e)) (q (w 0x16fc29447358e3a 0x1ce637184b68e6f 0x7a239dc7370a7d 0x6ac10a473d8956) (w 0x1d06279852e8e7f 0x14443a1c5a90acd 0x158a3a3c33b0e8b 0x1d262d185638b7e))))) (q (q (q (q (w 0x9d23a5c4f10a21 0x158c2be474d879e 0x16d62db85b48e9f 0x1302279c4f30a25) (w 0x7d435c451386ee 0x42a3a8c64d0ce2 0x152c136410b8e8e 0x57c277851c8ea7)) (q (w 0x147625484e089df 0x13823aac48f0981 0x124c260475787d6 0x1d6e18483488eb3) (w 0x96a3aec1770889 0x14d4295475f834a 0x15762df855c8a57 0x15943b0c5b70ae1))) (q (q (w 0x1d8e3a381108acb 0x1d96311845b0c31 0x18643b3c4590c49 0x8bc116860a8ed3) (w 0x198411686028ed7 0x1b7636e81108edb 0x19ac3b7c45b0ce5 0x1a1422d869c8ee3)) (q (w 0x189c20886248ee7 0x119c14b84348823 0x354301477588d2 0x11aa3bbc6610c46) (w 0x1a9a3bcc2950536 0x1dee30086bb0766 0x14dc2ccc5a90b31 0x16562df85948b53)))) (q (q (q (w 0x16fe2678723049d 0x1df60df81c70445 0x138a2d2c5b50b49 0x428b877f8b5e) (w 0xd8c25b478182be 0x165e2db85968f07 0x11a23c2c5950b45 0x138c00047878336)) (q (w 0x1bbc25c44e389ca 0x8a412744e583ba 0x7cc0fa85ee8f13 0x1e3638582168f17) (w 0x134227ac4f50a75 0x1224267453b8892 0x1a1425186928f1f 0x1e0e0fb87828f23))) (q (q (w 0x111a3c9c5330b65 0xbba3cac04b009a 0x1e5e2338469052e 0x1e660238049088d) (w 0x6523cdc44d0885 0x113426b479d82ee 0x1e860fa86148f3f 0x105a3d1c4a1082d)) (q (w 0xf2c3a647a58952 0xdac05a83468e9b 0xdae07983a0816b 0x1e9e26e81cf09ad) (w 0x157a3d4c1ad0429 0x1eae2a5855f8b5e 0x1a522acc5af0ab1 0x8ec26d47ad8912)))))) (q (q (q (q (q (w 0x1ec60fb86788f5f 0xd341a4828f0501 0x1ed61e282748f67 0xe7a3dbc32904e9) (w 0x10d423247b9878a 0xd9c1b682748f77 0xdb61bf827486cf 0xdfe25e81cb0985)) (q (w 0x12da1e1c3c30f69 0x71c12f47b586ba 0x1dfc2a547bd84c2 0x9d22a5c26d0002) (w 0xb0420442e985d2 0x6ec113477f881a 0x1f0619584d68f7f 0x138239ac73507e9))) (q (q (w 0xcbc23e47c3894e 0x1d5625087548f8b 0x1f1e1a6828f0691 0xc8415c818f0de5) (w 0x40c26784d103f6 0x14142d9824f0202 0x1bac1fa42b98a7e 0xe823e4c10d0a0b)) (q (w 0x4323e5c3a7057a 0x6cc0f447cd8146 0x1f462db850e8f9f 0x46c11980d70571) (w 0x1f4e39682168573 0x4423eac0d50f9a 0x93a3ebc1db0e96 0x1ce412747d98466)))) (q (q (q (w 0xcec3a783f88e73 0x15c63e885708fb7 0x1f46072838f0db6 0x1f761c0837b04e9) (w 0x1f7e0cd842b08d5 0x1f860fe82530972 0xba21b6c37906d9 0x73c11042e985c6)) (q (w 0x1bac1fc47e3838a 0xb743f3c10f0fcb 0x35408647e980b6 0x28c1ac87468fd7) (w 0x4642ec47ed8f9a 0x1ca41fa47ef8b82 0x14f42ad47f1871a 0x1fce00082a509da))) (q (q (w 0x11fa3fac4510881 0x1d042b447f78376 0x1d2e3a581da8e83 0x116c31e47f9821a) (w 0x1b941fa46418c82 0x1d1408845678ace 0x1f9408646e58672 0x1d1e3a3810c8fcb)) (q (w 0x5ec3df47fb815e 0x154e2a9826c8ffb 0x1342294c6f10a51 0xb5c1fb46f18e46) (w 0x200625084e08fff 0x15a2401c7170995 0x82c13045698b0a 0x201e1408344900b))))) (q (q (q (q (w 0x20262c385470fb1 0xd22298c5490a61 0x1302014c3450052 0x8c410a480b8412) (w 0x203e39984da901b 0x160c2c285bb09a1 0x201e01488068b07 0x20461fb86eb021d)) (q (w 0x101a409c36f080d 0x9c0b24815869e 0x9d20b2c1e703d2 0x2bc0864817889e) (w 0x206e3a183389033 0x9b240ec08503d1 0x73c111454f8a9e 0x208624784d6903f))) (q (q (w 0x12023dcc2a70f71 0xe3a411c493036a 0x1544136482581ca 0x209e17384688aa3) (w 0x9b2414c36f100d 0x16142ba47ab8f56 0xe9e07a83a68aeb 0x135a415c0af03b5)) (q (w 0x20241fa482d8796 0x110402782aa9013 0x1b8c127482f8886 0x135a419c4b91063) (w 0x96a41ac49507aa 0x8e411148378452 0x20e639984d68473 0x79a41dc05b021d)))) (q (q (q (w 0x130241ec1e9004e 0xfac409483f840e 0x5ce0ac81729027 0xa92218c41b0861) (w 0x107c24642a584ca 0x6be0ad81ae891b 0xbea225c41d0895 0x99c17c42fb84ce)) (q (w 0x9fe131827e85f3 0x1d62209c15d0825 0x56c29248418942 0x1fce13287f28a4b) (w 0x2275c4eb0001 0x139c00044ed89da 0x6274800089cf 0x57a274c51702bd))) (q (q (w 0x146c0af45178a32 0x9b62a6826c82bf 0x13fa283c5b70a0d 0x161428444ff8b0a) (w 0x14062a485008a13 0x1552285c5490a15 0x16c413645198b5e 0x139e2d084e684db)) (q (w 0x153a28bc5a10a2d 0x164c27b451b8b42 0x62c9800089ef 0x1542275c57b09d5) (w 0x14f429045498af6 0x13b629e84ec8a43 0x9a620c82690825 0x1fa2209c1170fa9))))))) (q (q (q (q (q (q (w 0x48c3f64419824e 0x153606e880c8a7b 0x11a22a7c22d049d 0x114c41c4551858e) (w 0xc3c045847e8aab 0x161622987ba8af7 0x10b6216842f0de5 0x10be25b87490671)) (q (w 0x164e28886e10971 0x12122d0c3250f89 0xe3a2d7c47f064e 0xecc06e84d10e62) (w 0x51c20545b18462 0x12e2172c3db05ca 0x66c21582530dc6 0x9722dbc46908ca))) (q (q (w 0xbc424047c58416 0x1bd60d586f48fab 0x1fa6288835d1035 0xe323f6c1ef106d) (w 0x159419c480d8e62 0xbd41ae80a3071a 0x10be052842e8acb 0x8c406e880d099d)) (q (w 0x11c421d84ca901b 0x133a21dc5b50716 0x12241d982330e4a 0x1fa605187e88e4b) (w 0x1bfa40dc0250011 0x7dc21746ff8356 0x28c08f86e4885f 0x1134417483786ba)))) (q (q (q (w 0x112c2a4858e9073 0x9ec02d810a9087 0x76c23784b68217 0x1b8429f87e0908b) (w 0x2032423c5110a1a 0x71c26d480d8766 0x126e24d84d69093 0x133c0f784870981)) (q (w 0x35c1d9838c9097 0x213e16387ba909b 0x1eea428c1ab0445 0xaf42204853889e) (w 0x215e09a873490ab 0x1e9a17cc7ab05f1 0x5bc21847ab889a 0xf7c1f0827490b3))) (q (q (w 0x217612484d890b7 0x93a3e0c3290f81 0x214189485f8276 0x112a430c34b068a) (w 0x6a412f458d8b1a 0xa44146846490c7 0x11a414b84668523 0xcec03d82fa90cb)) (q (w 0x216425b4867866e 0xa9c22048598966 0xfb42704869889e 0x21b60d4826090d7) (w 0x129c435486f828a 0x21ce38b83f490e3 0x11e42214875899e 0x21e6116885690ef))))) (q (q (q (q (w 0x89243dc2bd105d 0xd1243ec2270382 0xa6c38742918522 0x11341488345852a) (w 0x21fe07682248523 0xae2440c2e90815 0x114c3d342b98766 0xf441e682748f4f)) (q (w 0x145c28f8172879b 0x147e103825a87a3 0x220e0f681bf03d5 0xcf2442c34f0981) (w 0x9d217bc2f70152 0x9d2443c37306d2 0x1b4a1bec38506fa 0xdfa369c3290582))) (q (q (w 0x113c23248898866 0x2236117824e9117 0x942447c0eb0741 0xa9c3fa4891845e) (w 0x48c05187da8feb 0x2256251886a9127 0x130214bc29706fd 0x137c24f88978406)) (q (w 0x226e0d882229133 0x1cd244ec2e90e1d 0xba4445489f845e 0x128424988969117) (w 0x20863a68820912f 0x1382450c0a10219 0x6dc24048a3867e 0x11f2453c493114b)))) (q (q (q (w 0x6ec0b2457b8af6 0x10cc24984bc9153 0x155c135827e9157 0xfc03b84ed0fe6) (w 0xcdc1c5838d002e 0xc9c13a403f8672 0x1d4c2ac82a480ef 0x1d3424d827484d7)) (q (w 0x155e24384c48937 0xfd201fc2f5007d 0x9c41f245598b4e 0x22b611d82208b4f) (w 0x972457c0af0221 0x1f0413a48b1840e 0x9723e0c44d068a 0x15bc01f48b3839e))) (q (q (w 0xfe1fa857d0ac6 0x223a45ac35707f1 0xbd419c430d861a 0x22de17a8336911f) (w 0x85a45cc4890e71 0x2843e848bb8e56 0x22f605087d68fa3 0x136245fc49709b5)) (q (w 0x12ec26b48c1892e 0x1302461c45308ca 0x160c1fa48b39166 0x231e25284e0918b) (w 0x21d2464c3bd10e9 0x132a465c3bd0266 0x3741c648cd90e6 0x9c0428008919f)))))) (q (q (q (q (q (w 0x227e1d7889e91a3 0x2022469c1750449 0xef439a4809877a 0x7f432948d58466) (w 0x23660bb822691af 0x236e1d7871f1121 0x224246ec23109a1 0x38427646f18de2)) (q (w 0x1e3444848df81be 0xf5c13a48e1845e 0xec443c48e387b6 0x239e08d825091cb) (w 0x23a6327845b0c8d 0xfe4051805b0dd9 0x23ae22d864e8ddb 0x191a476c24304bd))) (q (q (w 0x1f740a948ef80b6 0xcac191847c91e3 0xfe1d7803e91e7 0x23b247ac0e50831) (w 0x69c0ca48ed834a 0x23e60bb822491ef 0x66247dc323061d 0x1d3c37448fd82ce)) (q (w 0x23fe01d87f28e9f 0x24061d18089073d 0x65a3b1c0a30ec5 0x45412f4903834e) (w 0xfd4394838a920b 0x241e0db82208e53 0x111c22182bf0555 0x1f1612187c49213)))) (q (q (q (w 0x9d2485c24304b9 0x124c23f490d8536 0x21c110490f836e 0x14c0824087844a) (w 0x244606b810e820b 0xe82489c1330be5 0x1e1423849158e9a 0x245e15d82ee8f0b)) (q (w 0x223c6c78d04a1 0xc243d940838106 0x246e0ba887c9233 0x2476116813104a1) (w 0x136c26c82c707c9 0x11d60d68474923f 0xe8a490c1ad03b1 0xc461d38311064a))) (q (q (w 0x205a1d3c5a50999 0x23c08045a58ef2 0x243425f408f81b2 0x6fc2604817837e) (w 0x110c15f84469247 0x24960bb8640857f 0x172a493c0af0671 0x24a63388615024e)) (q (w 0x195c30c80d50bf5 0x24b61de83f49257 0xcfc2bd8869102d 0x11fc23e88f309c2) (w 0x2bc3eb433f8942 0x11fc19f8922902f 0xd5c3f8433f8942 0x64c022881a91e7))))) (q (q (q (q (w 0x894043881b832a 0xe9e1d384b4844b 0x119c23582c308a9 0x2036244880c8587) (w 0x19b22acc559096d 0x882491c67304f6 0xbd4479492f838e 0x24c6192830e91e7)) (q (w 0x182a497c1bf125d 0x179a499c3af0762 0x7b249ac6b106c6 0x1fc20f6c4ab02c6) (w 0xef43594937875e 0x1a42499c9330bfe 0x122435747ad8f5a 0x10243bf83e69273))) (q (q (w 0x24ee13d864687cf 0x14ea2b3c567111d 0x5dc484453b8b6a 0x24fe0bb8446927b) (w 0x1dea3eac4870fa9 0x5dc20a477b9266 0x129c1cb89309283 0x65a498c47f0906)) (q (w 0x79c0418023004e 0xf92041c4df03d6 0x216c16087330e9a 0x9cc1774943865e) (w 0x1f8c0258222928b 0x96a4a3c1c5039e 0x250c26e49498476 0x8fc26c494389b2)))) (q (q (q (w 0x11343b4494b893a 0x18924a5c94b129b 0xba4203494f88ae 0x253e3cf894e92a3) (w 0x13140e3894d09b1 0xd6417c494d893a 0x6b415a8091050e 0x40c08083f707ea)) (q (w 0x1c6c10a88cf011e 0x1514299856f0a0e 0x374127853f0a82 0x216c30e85f3045a) (w 0x4ec26d83a90e9a 0x176c308880f0c3e 0x83410782030c2a 0x188430b81ef038e))) (q (q (w 0x1362047c433093a 0x8a420882f9889a 0x13d42cc821508ee 0x37446785770ae6) (w 0x216c30e85f305ea 0x253c31383a90e9a 0x184430d8627035a 0x130425284a30942)) (q (w 0x188c4a68433011e 0x23e4a58613093a 0x253a208c55506d9 0x23922aac6230976) (w 0x136412286150f0e 0x18742f9827508a6 0x1d3442d86d30652 0x12ec208861f0aaa)))))))) (q (q (q (q (q (q (q (w 0xd3c4a586130866 0x1c3c3b44411811e 0x23e208808f0da6 0x23c24e879f0ed1) (w 0x10460d2860e811f 0x9d2229c2a3071d 0xfac41442eb85d6 0x218400282808977)) (q (w 0xd7421745558626 0x194c1ae85dc885f 0xd5c1ae85e88c1f 0x17bc1ac86b88c2f) (w 0xd8c2f246178c2e 0x185e30b86a30d32 0x18862f183590d09 0xba023c0470325))) (q (q (w 0x11c0cb46998532 0x9bc3ee8720808f 0x12fc19585a48da7 0x2282195c4c30586) (w 0x14842ad45a5822e 0x171409e861e8ab7 0x5dc3f147078e0e 0x1e1e1e486f68e1f)) (q (w 0xba407c3670819 0x25c068401d803a 0xa6c14f80d09053 0x9cc1c34861886a) (w 0xfb41ba48a184de 0x1c1e383892886eb 0x208a3e2c1410f89 0x12544164823894a)))) (q (q (q (w 0x20fe252883e905b 0x22a20f6c0bf03d9 0x128c25d48a98952 0x224e1ac88928977) (w 0x2352132c26504d5 0x106c216426b826a 0x1ee61f487b8885b 0x17a46ac4a1121d)) (q (w 0x96a02fc4e709f2 0x47430544f98396 0x58c44148e58d76 0xc00280f69107) (w 0x243e1d483a081ef 0x24a60ff824504b5 0x252e34a82dd0bad 0x25362e182dd0bf5))) (q (q (w 0x253e21f804f02fd 0x5fe0c9804702fd 0x11524a9c1ff04b5 0xaec155445584de) (w 0x1a5413d86c492ab 0xd2e140834a92af 0x7924acc3f90c3d 0x1924adc0230382)) (q (w 0x115421a495d8f32 0x115620184e0886b 0x110c220804f02f9 0x24604886f282fb) (w 0x892379c1cf097d 0x1cc4267495f82ee 0x1140324731909a 0x25860408222808b))))) (q (q (q (q (w 0x21aa4b1c0bb0e79 0xecc2b2486b8956 0x5dc221496581ae 0x25a6244865292cf) (w 0x19224b5c0a3111d 0x1154260460f8c1e 0x129c183802888ab 0x25b625484808053)) (q (w 0x87a4b7c1b1044d 0x7a210fc23d0362 0xa3c3db49718362 0x223a1a6c349069a) (w 0x3b410f497386ba 0x87e21a82c281db 0x243a161c0bd0e79 0x1f54267443585e2))) (q (q (w 0x1c5c3c7473d871a 0x3cc40d471787ea 0x25d613d86188fab 0x7dc1ae80a509c9) (w 0x25de0d681da89cb 0x1e3a3fbc81f0fed 0xfb434347238e46 0x25e606a85fe903f)) (q (w 0x19024bdc10f0e06 0x25fe122897d8ebe 0xa8e34482a30d4d 0x25e2353c4590d19) (w 0x115c330497981ca 0x25fe106897e9303 0x64a4c1c23b09b1 0x17924c2c16102e2)))) (q (q (q (w 0x14a2f2c0af0142 0x10e08481070086 0x14e06e80e50be5 0x1962083c0d70bed) (w 0x261e2ef86130146 0x17942ee80a30c91 0x47c09185ce8bcb 0x976122825c8c93)) (q (w 0xc1c3e5834d0741 0xa541ba434d87da 0x3542d2428d851a 0x7cc090824e86eb) (w 0x251c4b080088f97 0x79c0f48027039e 0x251e0e284df0396 0x112a23ac2f508e9))) (q (q (w 0x14860b985210b22 0x133c1fa84871109 0x17ac09086228b23 0x25860d1825e910b) (w 0x1cc611983b30e61 0x1a124b6c1bb12d9 0x112a34fc69f08b2 0xed42a4444b8b1e)) (q (w 0x217e0fe885e8b1f 0x26261dc83b50aa5 0x163a4c5c2a9088d 0x5e40ca458f8772) (w 0x17f24c7c799131b 0x3842714991877a 0x26561c184c09327 0xcfa28bc5170b19)))))) (q (q (q (q (q (w 0xa9c222433f8926 0x1d8439e458d889e 0x52437b473d8b6a 0x6943de46f78792) (w 0x44a4ccc14f132f 0x267610b899b8e5a 0x124c4cfc20d0981 0x268e0f981da9343)) (q (w 0x152a4d2c0ab09c5 0xc840388013050e 0xfdc26782b50066 0x404087810d07ea) (w 0x13cc38d85b30206 0x85429c85330a12 0xce11880d5077a 0x1c60e081bf0ebd))) (q (q (w 0xad614f829908d5 0x59a190c8650e99 0x92445f4509804a 0x269e1d888ce917f) (w 0x10224d4c9850425 0x1e7a1bcc88106f2 0x14cc3d449ab890e 0x1ffc23449ad8a7e)) (q (w 0x264e06f89928fff 0x1c824d2c0a71349 0xf6c1b6472186da 0x11a21edc40b081a) (w 0x179430d49af889a 0x120c04489309363 0xebc072873c8907 0xd92498c0e50e7e)))) (q (q (q (w 0xbaa136c26d0ada 0x1bfc10a42e785ce 0x14fc28685330db6 0x1362175c0e504a2) (w 0x20a1b2c1cb038e 0x105c3cd4083808e 0x1bfe434849a8adb 0x79a4d9c0b30011)) (q (w 0x1c0a4dac1c1038e 0xcac23349b78e5a 0x81c0d281648657 0x12243054165894a) (w 0x116434949b98c0e 0x7d412746c98d92 0x1b1c22c86909377 0x26f602d88ae8d8f))) (q (q (w 0x168c12784c9096d 0x19ac22c8674896f 0x164e21585928993 0x21fa041c1630105) (w 0x137c37d487f82ea 0xd5c16e86928df7 0x39a4dfc3f507ee 0x1642073c4e70a06)) (q (w 0x15f428785b509be 0x65c32044e78a1a 0x140e0cd805502c2 0x133a2c8c19f04a5) (w 0x1f5432049c1875e 0x271611985fa9387 0x21f24e3c08911f5 0xb341fc49c982ee))))) (q (q (q (q (w 0x27361ab83f49397 0x26fc1fa83570ba9 0x18244a688b4937f 0x1b444a588b4939f) (w 0x26fe4df89cf077a 0x17723e4c0d70f91 0x17822eec78b11ae 0x176a3c5c78b0f62)) (q (w 0x1ec619a85e5014a 0x130241ec4df1079 0x235e26f849d041e 0x273e26f820103d1) (w 0x26ba3e4c3b10f91 0xaa422249d185ae 0xeec1db855293a7 0x107c20d84b28777))) (q (q (w 0x27560da84168837 0x3e6001800501f1 0x1d624ebc1bb139d 0x113c4134759841e) (w 0x276611e85fa904f 0x276e32381f50d25 0x277636583af0d59 0x144a0dfc1bf08fd)) (q (w 0xbc41d2451389be 0x1fcc13c82f693bf 0xe441d583ad04ca 0x17e2132c2f5071a) (w 0x49c2e142f7823a 0x73c23f43ab823a 0x18aa1d6c4df0382 0x52c436447f91ca)))) (q (q (q (w 0xeac48985c48fe7 0x21b608e87ea8757 0x180229dc53b08d1 0x48c2f048e58232) (w 0x4ec2ed49138252 0x4742ec413b8252 0x4bc2f949e18246 0x1a4a097c9e10bb6)) (q (w 0x199a4f0c5e306c6 0xd8c2e049e386c6 0xfdc4f082dd0baa 0xd8c36849e587ea) (w 0x278c2ef49e78be2 0x207e40f868493c7 0xfc430b83ed1269 0xfb44c886a4926b))) (q (q (w 0x1f324c8c3f10ef6 0x18224f4c5e31256 0xef434a49eb877a 0xebc4a549ed8bf6) (w 0x1b424f7c3f907ea 0x4e42ed49eb93d6 0x48c2e04139824e 0x17aa09cc1390b8a)) (q (w 0x141436d49f186b2 0x141632b8687075e 0x5f24f9c14510c5 0x1d1436d417d889a) (w 0xfc36049f5911e 0x1aac36286370d02 0x1a544f08504807f 0x19a407286b28a0b))))))) (q (q (q (q (q (q (w 0x27e616083e293ef 0x27ee2fb80d70cb5 0x332059c0b30f9d 0x70e05d89630386) (w 0x17fe3f586db0bfd 0x1a7424483571195 0x1b1436086030ba2 0x252c1de894c8f9f)) (q (w 0xa61f680289197 0x256a3d8c1d50f61 0x6c43fb495b804a 0xd36253834c8fef) (w 0x145a421c41d1085 0x4740194517883a 0x229e25088a68067 0xa5a3fbc4a90fed))) (q (q (w 0x4743e44297852a 0x202609a88088f93 0x232e1fc88cb07e9 0x19fa4a2c2711289) (w 0x98e1318683116e 0x85212ec1ff04b9 0x165c21d49fd89ea 0x25d4311443b8ec2)) (q (w 0x25d605187ea8b2f 0x176a4ffc11f0b85 0x45c4ff47ef8fde 0xdec44049ff8fde) (w 0x7040b2437b8812 0x22060dc800882cb 0x196632c83570cb9 0x1904500c1ff0ebd)))) (q (q (q (w 0x1b2c22b86c49407 0x281611b8a028d97 0x237210fc21f0ee9 0x195c2fd89ed0b6a) (w 0x1f3c465845b0afe 0x1ad422d86889197 0x282622d8694940f 0x1f3e50387cf1196)) (q (w 0x1ae436889eb1189 0x14540888764918b 0xef44dc48cb8b7a 0x17aa4f5c4d1099a) (w 0xb34165845b0ec6 0x145438d89e907f2 0x1dcc4f585bd0b76 0x112408a8a070eca))) (q (q (w 0x3544ab853c9417 0x182c31585f10cd2 0x231450586bb0d4a 0x8a408a87750892) (w 0x280c502861704ae 0x11c4ad80649417 0x280c1218a0a941b 0x8a43e788c49417)) (q (w 0x26ca3e7c7750892 0x65c02381e512b6 0xad615a802e918b 0xad406781e309c1) (w 0x1f3c1a788c502c6 0x52c0a08071039a 0x95c50286411416 0x78e08a8a0304aa))))) (q (q (q (q (w 0x65a12bc2371401 0xecc4dc42b5941a 0x261a3e7c4d1099a 0x16f4465851512f6) (w 0x13343e78938918b 0x232e22d85d08f9f 0x27a43b9493980b6 0x16f446285151272)) (q (w 0x1b123e7c7650f9e 0x1f3e3e788c59412 0x13441d489010011 0x24e43bb810e9203) (w 0x1dcc3b289e908b6 0x1f3c48085bd0a2a 0x255c02d87628f9f 0x18ac2eb85f10d2a))) (q (q (w 0x104c33349018d4a 0x1a8c30485ef0c52 0x17c41ae890092af 0x10fc4ab87cf0d4a) (w 0x1124320817102f2 0x1f3c4ae81948f9f 0x1dd410f82b502c6 0x280c1148255082e)) (q (w 0x54432081a504ae 0x4540f18149029e 0x173c472861e83c7 0x1a6406842558756) (w 0x265c32040d1881a 0x78e28e81e304af 0x17ac30189750c45 0x1a9215ac69d0cc2)))) (q (q (q (w 0x198a34cc6bb06ae 0x115c30247cf9302 0x115c35648e58c06 0x4444ac46ad8d56) (w 0x16b42d585150e36 0x78e38881e28b57 0x201a480c3af0d55 0x1ee618387b906ce)) (q (w 0x8c44abc0d50429 0x242e0ff890a92b3 0x17124adc20504c1 0x27fc3f785f30256) (w 0xeec02b84ec8257 0x25764f486188fdf 0x180a32cc6590ccd 0x24a24bdc6230fd6))) (q (q (w 0x26ce3208981834a 0x64411041e383c6 0x26324ffc1b103ce 0x2f43ad498d80c2) (w 0x244c09d86148eb7 0x1ff420a87f68277 0xebc43989c08fef 0xd5c38887728ffb)) (q (w 0x2206440822290e7 0xd2217bc2f70c29 0xd3c1ab87730956 0x244e04080088693) (w 0x12024e0c1791315 0x6e411342ff85fe 0x4a42f94a0182ee 0x186209ac2f7026a)))))) (q (q (q (q (q (w 0x188a17bc66b0252 0x2202501c6730252 0xf4c3044a0b8482 0x283e0948628941b) (w 0xd2a13dc27b0d21 0xc4e18982710646 0x1a7a1a5c17b12dd 0x23941d880d711e6)) (q (w 0xd2e3fb834b0d8e 0xb3c34784570d19 0x158c2b788b70716 0xe2e17a83f50afa) (w 0xebc365824110fd 0x1b1c34f83570716 0x3b23fbc7f70c82 0x1d941a587f702f6))) (q (q (w 0x5ee22d868681db 0x3b6076834b8d56 0x3b2030c06111ed 0x64410f40ed8e22) (w 0x1fde5008008843f 0x22dc23884270d7d 0x15fc2b185950876 0x122417a83f50afa)) (q (w 0x1a7c36586c7075e 0x11c61ab869e8877 0x1834000443b8876 0x8a442f80b109fa) (w 0x35c06c80171102 0x1fc413188b701b6 0x159c17a85470ac6 0x1b1c47285870afa)))) (q (q (q (w 0x5e0ea83f50d3e 0x132400b83b111c9 0x78c32080ed0fee 0x3b43fb843b1416) (w 0x19043fb84710c82 0x5e28e871101da 0x1fdc35640b18c7e 0x5e00b80ed0162)) (q (w 0x223c19d827b0d81 0x36618987b28163 0x36e22b845b0d1d 0x36e06d86a70d7d) (w 0x992076c1fb0b21 0x195c348863101ca 0x23d42e8426388b6 0x2b41318661007e))) (q (q (w 0x1b8420d80b10eca 0x15f42c085630ade 0xc43b9835713de 0x24e40884031886e) (w 0x1d942c385050a2a 0x116c4f0403f93de 0x27405d803f0db2 0x18401884ab01b2)) (q (w 0x190406d81790f36 0x1c00b83f1082e 0xfe2c282748063 0x2c636c84570bd9) (w 0x1ff2018c51d0061 0x1b1424480d9845e 0x99621084b284c7 0x16042b186e1116e))))) (q (q (q (q (w 0x12241d783f50afa 0xd5c33086650cd2 0x1eb406c866a84f7 0xd5c06cc45b0d2a) (w 0x5c0f1877304f6 0xc4c13186728627 0x78c3b9827b06ae 0xac447f4263802e)) (q (w 0x2b4381882509a2 0x14542b785b50db6 0x161c2be857f0c4e 0x116c1d7822f07ea) (w 0x19dc36086390d9e 0x24037827b04c6 0x1dcc06d843706ae 0x98e0f180170062))) (q (q (w 0xc4e330845b0cad 0x113422087a70555 0x15bc41286268837 0xfd4394857d05ea) (w 0xa84189841b0752 0x36c131844d0882 0xc400b877306ae 0xd2c28e8711082e)) (q (w 0xc64698880802f 0xc42131c1e30991 0x10ee50087f70552 0x5c131886b0c76) (w 0x13c4b7426383c6 0x792027c0070622 0x22e411381ef043e 0x2436381b9010a)))) (q (q (q (w 0xc411482630742 0x122436341b9802e 0x8a40dc83a910ea 0x190402786cb0062) (w 0x10ec320404f802e 0x13e3888017009e 0x1d6a0dcc17512dd 0x6e4004421f8956)) (q (w 0x5c320869f043e 0x13e0278357069e 0x19043fb81771315 0x13e00b8417009e) (w 0x66c0dcc4d50641 0x98e11483a90e6a 0x13c320823f0061 0x11241d488cc8063))) (q (q (w 0x19aa027c4410746 0x99419b431188b6 0x14fc2a185630dc2 0x173409f80cc84cb) (w 0x22440cd819d0ef2 0xa0c4c484ef04ca 0xc0c03f877304ea 0x178c0048309010a)) (q (w 0x1a2c33e89ed0c62 0x216203fc2f108b6 0x16242c582690f0a 0xc0c13a82830b1e) (w 0x1fc34086bd0012 0x8bc38b848905e2 0x7ec0fe890f0626 0x8bc38b88b903de))))))))) (q (q (q (q (q (q (q (q (w 0x122402782a90626 0x1a42027c869086e 0x13c03fc6c108b6 0x23143b880db082e) (w 0x216045881c809f 0x78c00b8031009d 0xa4c067404f90e6 0x1eac06d408b851e)) (q (w 0x1da2132c04f027f 0x74c046810101aa 0x2194269817f03c2 0x93c0cd81ef0e9a) (w 0x2394131822d10f2 0xf4c27084c90f9e 0xfd42c3850b0a8e 0x8b410b408d8752))) (q (q (w 0x19ac49585fb0203 0x1db43bb821682ff 0xc4c0bf845b0ce6 0x13d4046879b02e2) (w 0xea41e983f50b0e 0x12ac3b9835704ca 0xc4027864109c2 0x5e00b81e3082e)) (q (w 0x5a018c9230cd5 0xe2c36340178a3a 0x1dcc1a586cb075e 0x22027c8730e22) (w 0x17e2046c0f301ea 0x23920bfc67b077a 0x66c36584c904d6 0x12c07786411036)))) (q (q (q (w 0x1dac46441e1800e 0x1f3c26488e50912 0x2407586c70d96 0x70a0f0c08d03c2) (w 0x1842df815503de 0x1904244822f077a 0x1f3c26488e50162 0x12c07786c70d96)) (q (w 0xd5c3b9836307e2 0x87c004834f03c6 0x7841a783570ee6 0x5c0f1804f011a) (w 0x13e17a89368097 0x8a41c789eb0d65 0x110c04382a10892 0x16d43208177088e))) (q (q (w 0xfd42be857f0ade 0x34c00480e91266 0x2442043c4170f2a 0x5dc0ca850d00aa) (w 0x186c320819b0572 0x19fc34d85fd0e4a 0x1cbc33686a10c66 0x1a641ab83610d2e)) (q (w 0xfc40f18711010e 0x22043c0170096 0x5c3ca808701e6 0x5a043c04b082e) (w 0x23602584170f2a 0x13e33b804f0cf5 0x85c0fd81810a49 0x151c27a824f042a))))) (q (q (q (q (w 0xfd438b841f0b0e 0x227c11783af0ffa 0x2c406c86c48163 0x1bc069827b009e) (w 0x240ea834b0ee6 0x5c0f18087011a 0x13c25587b2809f 0x23400480890102)) (q (w 0x224004404f802e 0x23402789130692 0x8c438b404f802e 0x19ec2fc817f0103) (w 0x2322046c6550cee 0x116c2fd40b18466 0x2c4074c60301b3 0x14940c082168163))) (q (q (w 0x161c0fd803309ea 0x1a0c31c86270cca 0x8cc496826b1012 0x2c420f89b90912) (w 0x1bc075808d118a 0x105c3ca80d30012 0x1dcc10f800880df 0x1e54037834f06ae)) (q (w 0x7540258087009e 0x12e20b801703c6 0x106a027c1570085 0x11343ca844110f6) (w 0x12c20b801701b6 0x11041cc87aa80df 0x12c03780db089a 0x5e28e8017082e)))) (q (q (q (w 0x12e3b281290ee1 0x78c00b83111405 0x1bc094876480df 0x8bc4984017802e) (w 0x116c349406f8a6a 0x93c37a8214810f 0x1b0a046c5450a72 0x4842f14087810e)) (q (w 0x3ae24a82fe8163 0x2f625580bd1231 0xdaa077c4f5042d 0x256432b41558612) (w 0x1ea20bfc6190bf6 0x7bc4bb41c38b52 0x87e492844283c3 0x25da131c7b11361))) (q (q (w 0xd742f142658dde 0xa0e3c5864484f7 0xa3e092811b0b85 0x15c4149c0e50719) (w 0x25144fc42b98db6 0xc260d2864085ff 0x17a415187d10c3d 0x187a151c64d0d6e)) (q (w 0x4e609c85e90c92 0x19d217bc2f70d11 0x19ba188c6b70252 0x4f42e643218252) (w 0x187209ec6890cd6 0xc4431243218642 0x178408b86148693 0x4842ec436b8bf2)))))) (q (q (q (q (q (w 0xe3625387568717 0x1f2c20dc0a10dad 0x11c639f873c8877 0xfdc0cd853b0afd) (w 0x18642e282dd11b6 0x1202264c22f0c3e 0xc9419784f50e7e 0xb1c26883e30b7a)) (q (w 0x11c2269c3a90892 0x224429f85410a66 0x39426984690336 0x8bc1d482ff0992) (w 0xb74296883a85ff 0x1326160855088e3 0x1bc269857f0ffd 0x69c07283a9045e))) (q (q (w 0x1aaa037c12905fe 0x1bc1a542ff88b6 0x1d9450386410ee2 0xa4a037c38d094e) (w 0x171a269c0e51176 0x213a26ac24313e6 0x6a43de44fd8582 0x142e03884808a0b)) (q (w 0x13241f18325065e 0x1bc2538641034a 0x1da2037c8c5071a 0x3bc2de45258526) (w 0x14b629a893081df 0x129c4cf453b8a1e 0xe2e08d838a8aa3 0x19ac30c81250b99)))) (q (q (q (w 0x180408d861e8acf 0x1ada09ac1350ce2 0x21922c2c68908b2 0xfac5034591889a) (w 0x169a2fec7c30b53 0x27f42c3426f84de 0x3ac1fb82290356 0x1eec1f282d71286)) (q (w 0x129c1d4844d09fa 0x1bc02983f104de 0x125c42e45a78696 0x36c2fe85a7089a) (w 0x69c2c845a780de 0xf841ef82750c82 0x1f0c1f58707026a 0xf7e03780db0b4e))) (q (q (w 0x123c3aa8415037d 0x6fe03783df094e 0x6fc3aa844d06c9 0x3aa0dfc06f07be) (w 0x69426483e500e2 0x6fc32083eb094e 0x250a264c7c300de 0x15bc29245a7848a)) (q (w 0x2794240857d05e2 0x50424b80710546 0x69412f8115028a 0x1f0c1f584a70752) (w 0x1bc0df84c9048e 0x2302151c6ad0c82 0x132412382a3089a 0x1ba151c1bf00de))))) (q (q (q (q (w 0xa8e15181bf1366 0x6fc151848f0aa1 0x9bc27e41bf80de 0xfec19483e504df) (w 0x94a151c7c3037e 0xc243bc43fb8bba 0xa8c03783df10b6 0x228c24042a3837e)) (q (w 0x247c24784a70382 0x1bc247836f0652 0xdcc42d81bf0546 0x1be03781bf0546) (w 0xe2c2ed812d0be5 0x271434a41bf86d6 0xdae09486128547 0x27641c5c1b70445))) (q (q (w 0x13261b8840c87bf 0x892037c06f0625 0x13f6127819b0452 0xb1e16382bd0eb9) (w 0xf8c192832f1149 0x36c253838d058e 0xca440342c780de 0xb1c32043e3864a)) (q (w 0x1496092883a858f 0xbe22a8c325114d 0xf9419780eb0382 0x3ae16384a704de) (w 0x4c62f981310b89 0x36a137c4fd04a5 0x1ae2075c38d01d6 0x5dc483432f941e)))) (q (q (q (w 0x1bc06d86410482 0x1d7a075c2c701d6 0x8fc48f42418416 0x1f0c1f5848f0aa2) (w 0x1be16380eb00de 0x123c25388870e31 0x3ac037885b07c2 0xa3c098406f858e)) (q (w 0x201c1f1855481d7 0x1eb4349413180de 0x8543c9878e851f 0xb441648810858f) (w 0x43c16683f68593 0x15dc2b785150afa 0x4c2164c2c9071e 0x65432041318786))) (q (q (w 0x98c308438d80aa 0x124c2bd42638bca 0x128445543e18942 0xcf63a2833c87c7) (w 0xf64399836d07c5 0x191c40b861887c7 0x8c433043e58d0a 0x12844d044fd8c06)) (q (w 0x142628481948aa3 0x59c0238065032d 0xb8c22e882e808f 0x155639588ce82cf) (w 0x100e26f84030981 0x1152284c5090325 0x1b6c0834455839e 0x8344a44107821a))))))) (q (q (q (q (q (q (w 0x17f602d81108bcb 0x183638186d51119 0x35448e86d5021d 0x240d982c28c67) (w 0x130421980768587 0x35408740778986 0x2f61f680bc8c73 0x18ee00180070181)) (q (w 0x1f618b807d0a95 0xc7e18f80730a95 0x27c06280730219 0x27e0c084ee80e7) (w 0x152e1ae88470f99 0x1ed231fc2f112d9 0x19b64b984890e92 0x18fa33ac17711f9))) (q (q (w 0x12243da463f890e 0x44e19e81128cef 0x119c234841702cd 0xbd41c8416787d2) (w 0x70e0e184748cff 0xaaa2b8c5710721 0x129440542bd857a 0x1a3e28486408d07)) (q (w 0x190234bc7450671 0xa6c25f469b834e 0x1e00381048d3f 0x4160c68187042d) (w 0x19020c6c5dd0505 0x10cc23542838df2 0x1a8622686fe8bbb 0x1a9e09d81210ce1)))) (q (q (q (w 0xcca363c45f0d1d 0xc0e0e680090606 0x19c432e854f0c01 0x17fc083865a8d97) (w 0x1b5e2268942820f 0xaee22082bb105d 0x113420b83650ea9 0x10cc26246d981b6)) (q (w 0x1e7c15e86a106ca 0x5e424e844d0882 0x36c31e86d90f36 0x1a8649784c08c7b) (w 0x9ba21dc1210875 0x13415e426f82ee 0x178c4eb8646857b 0x1b6604e80a3015e))) (q (q (w 0xce2377c9db0cd5 0x5ca37ac35d0146 0x10415782a50ab6 0x85414983910306) (w 0x166c27a85750432 0x5ce07284770b3a 0x1f320c1c1ad0c8d 0x93c36f82a58242)) (q (w 0xe4609085470a2a 0x12022adc11b0bf5 0x166e26f81cf0382 0x8dc26f89ff04b5) (w 0x1bfe0a4890a8dbf 0x1c462ec80a30bf9 0x892060c0850181 0x1c960bb81a5046e))))) (q (q (q (q (w 0xdea394c26f0c81 0xfd2395c6d311c6 0x71c379473f875e 0x2241cd830e8de7) (w 0xeb411184850b5e 0x5dc3cd4485836e 0x1cae0a1872a8e8b 0xc941cb8089061d)) (q (w 0xe5e4a08220861f 0x249c4bb84b108e9 0x1d0c2bb8531015e 0x11d617a85730b32) (w 0xd561a883550aa5 0x12c629f85a30fc1 0x5ac00681890f01 0x444063825300e6))) (q (q (w 0x15ce226875c8313 0x9440ce819f09d1 0xb7c170875289d3 0xdbc25181308aef) (w 0x153a2ccc3eb1026 0x62412747498236 0x1d3617a87e88313 0x19023adc0d70c09)) (q (w 0x1cb44ac476b91b2 0x1e160d683750f03 0x1b7a015c16b0055 0x1d044bb416b83fe) (w 0x1d0605286df8676 0x10544c1843d1159 0x266a23cc47908f6 0x18f23c5c95901aa)))) (q (q (q (w 0x1cec44647938f82 0xb4c19d473b92ee 0xb601680ce8f5b 0x1b760f980a10db9) (w 0x1eda3d8c7a30885 0x32e06580cd053a 0x17aa024c04912a9 0xa7631186b50246)) (q (w 0x4ec2f486a70c3d 0x1a9e1ac85c08277 0x1ba0b5c16b0c81 0xe4c2bd47b390e2) (w 0xe4e26f85a108fa 0x24d44ba86eb1259 0x4741f686a30bde 0x256a23ec6b10c52))) (q (q (w 0x17540d1847d0296 0xef406a811d08e2 0x1bb223ec6930c52 0x17542f7893505ba) (w 0x242c08a81450282 0x1a4c351847d0c12 0x50635883ed0c52 0x18a407284710d25)) (q (w 0x242c08a81450baa 0x5ac3338141075e 0x1a4a23ec9810da2 0x1b441d786290592) (w 0x5ac333860901ba 0x37408e862881bb 0x1b440a0847d0c12 0x3764c0816b0cce)))))) (q (q (q (q (q (w 0x81413081a30755 0x454485812f022a 0x1c44b1412f8c82 0x1534303414183fe) (w 0x1cf2102c1ab036a 0x4342f986270462 0x13d410281e9013a 0x161c2bf82f50a2a)) (q (w 0x1dcc1ab83f50fe2 0x81602981ff09be 0x1b3c23ec1b5139d 0x1fc43e482f5013a) (w 0x1a64315860b0d4a 0x1f140a08053040a 0xb22029c98101ba 0x1c40f4420581ca))) (q (q (w 0x137c36d809d0af7 0xfd42c3851503fe 0xb244f045a18eca 0x16841b185db01ca) (w 0x1904097805301ba 0x39420c869480a7 0x5144f3862b0bae 0xebc3bd890b0f8a)) (q (w 0x19044c0838900a6 0x516121875e80a7 0x41a1b1c64103fe 0x137c0da81e9013a) (w 0x145a2d0c1ff02d6 0x195c0b782b108a6 0x156425984cb046a 0x168433284890e2e)))) (q (q (q (w 0xd8c2fb80d7071e 0x161c28a862f0712 0x15fc2da857d0ade 0xebc1fa85810dc2) (w 0x37409780530cd2 0x184c0b586411302 0x1962097c16b00a6 0x14c09789e30282)) (q (w 0x11a2029c16b0c82 0x137c2bd412f85ae 0xd5c496414183fe 0x1434273857d01ba) (w 0x180c4bd869d077a 0x281c0b586610d8a 0x8d6495810c82df 0x14342be892d0bf5))) (q (q (w 0xd5c22d8619046a 0x37408a87731412 0x90c0b78a0702d6 0x694494825b0452) (w 0x7fc08a8141013a 0x1a544f684e6846b 0x1dcc22d861913d2 0x5bc11a883f0192)) (q (w 0x50404e8a0702d6 0x90c1148929022a 0x7fc0d2825b039e 0x1abc49a87168193) (w 0x20fc06e80530d66 0xd0405d89910b36 0x32419a83ed0686 0x96c1148243039e))))) (q (q (q (q (w 0x7fc50381a51252 0x7fc38a81150282 0x141409c40538c82 0x68c13040c9822a) (w 0x29419d40dd82a2 0x130a0b5c3590283 0x12940f1416f86da 0xd0e270823589be)) (q (w 0x19021b1c7810fd5 0x1cf434844538346 0x178c4f485650a1e 0x53c11483b30d26) (w 0x1a542fd81150806 0x1ef44a981c1039e 0x137c0ff89290dfe 0x1a1c07283eb0d0a))) (q (q (w 0xd0c30c865707d2 0x1eaa201c34300a6 0x976029825d07fe 0xffe50283090805) (w 0x1902201c73d0a81 0x2c430c450582c6 0x86e10d87d48163 0x172a2b2c05303c5)) (q (w 0x3ac2fc86150232 0x15ee139888a8233 0xe4a0aac3ed02a9 0x45c4ba43938f66) (w 0x2ce10080b2822f 0x2f21e7c3cf0f4d 0x137c24240bd800a 0x168609086dc890b)))) (q (q (q (w 0xf42238c12708e1 0xfac40743d182b2 0x17e608d86328bef 0x1f2181c1cf0605) (w 0xfac3dc407d84ce 0x5e25780168c0f 0x181a098c3eb0261 0xdc4574607894e)) (q (w 0x11e4240460b81ce 0x88c3d78483061e 0xd5c2ac42238476 0x11e63d08610861f) (w 0x9fa241c71d1399 0x524204427f884a 0x15941f481e2884b 0x158c167833a8c4f))) (q (q (w 0x7a42d985b1013a 0x8dc0e084d10c26 0xffc0ff89530452 0x104423484490766) (w 0x189c30e825d0c56 0x101426f81490be6 0x18a41f5861b06ba 0x1d9c2b2814f0bb6)) (q (w 0x1d7a12ec1e307fe 0x79c31d88d10b36 0x53c0ff81b503d2 0x1594320823507d6) (w 0x259436041ff83c6 0x180c35586c30bd6 0x189c0ff87730d8a 0xfac12e8149029e)))))))) (q (q (q (q (q (q (q (w 0x15940f183ff08b6 0xd0a0f1c2571366 0x594130405380a6 0x11540f182071162) (w 0x1294184851f00a6 0x1d6a029c1e3040e 0x59635682c908b2 0xc4a0f1c0d70591)) (q (w 0x1c40db8a03040a 0x7fe320845b0eca 0x34c07288d90625 0x81e0d28804840b) (w 0xb2408a8a03053a 0x1b141d781ff040a 0xfb435586b50f3e 0x116c3b287b307d6))) (q (q (w 0x73c43141ff8c82 0x11c408a8a030ba2 0x116c35a87650592 0x9763d987aa846b) (w 0xebc11a81c50409 0x1aac35a825d0d8a 0x116c3b283eb07da 0x78a0ffc1ff0c82)) (q (w 0x91430283110762 0x116424b84db0492 0x198c11e838a83c7 0xb240b280d301ca) (w 0x3220b2c4590d5a 0x4541888207840e 0x16140f189dd02ca 0x116432081ff0d5a)))) (q (q (q (w 0x1d943d983eb07da 0x45410382f682cb 0x34c06b83de83c7 0x2244296854083ff) (w 0x100c1284207845e 0x178c1d68240846b 0x6542348375087a 0x91602981a50c8e)) (q (w 0x7bc0eb81e90c8d 0xb5c122866b049e 0x1b6c1fb8055013a 0x1504287857f0e06) (w 0xcc11881ab0a5a 0xec4318868b0cfa 0x1eac34a41d7823a 0x75e34381d7048b))) (q (q (w 0x5c409e89b7042d 0x11141738229048e 0x1e7c226849509ba 0x14ec382413d81ca) (w 0x24141fb425d845e 0x1434296857d0452 0x1c0a188c3af0a1e 0x694188834383c6)) (q (w 0x4f434a825d0cd6 0x1a2434382d70092 0xd0c343404980aa 0xbc4243850a827b) (w 0x1d842da82930996 0x11a4224813d0a1e 0xebc12e866b034a 0x12412286890d0e))))) (q (q (q (q (w 0x13e4240404980aa 0x8bc0d582f10cd6 0x14b410c82930452 0x15f42bf84f50ade) (w 0x4f61d780e50b0e 0xd3c3e2855113c1 0x8bc07784d0848b 0x11a422482450cd6)) (q (w 0x4f41fb873f05ae 0xebc072819502e2 0x694103866a81df 0x78c34a80ef0336) (w 0x75c2fd80490f56 0x1d943d984a70cae 0x59434483ed0d0e 0x8d2024c0db07d6))) (q (q (w 0xc2c335881b0336 0x12041d78229046e 0x7fc34a88d90442 0x1eac0f181b70fc6) (w 0x1a1c3b287b3094e 0xfb41f581650d12 0x12606d804902ee 0x1902077c0cf0bc5)) (q (w 0x28432540498092 0x39432b413d8bce 0x19e20b2c6190d0e 0x11e431441d7865e) (w 0x7fe0fa888c83c7 0x19ac2f1822f0875 0x81e32381650cae 0x8d6234843d0a11)))) (q (q (q (w 0x173a122c3af0d29 0x1a1a12ec6490bfa 0x1f1412a4245848a 0x8bc378430b8272) (w 0x2cc37d80088623 0x188a197c4df0402 0x1d621a1c64f015e 0x24ec1a143758942)) (q (w 0x165c19c8337124e 0x6041e84337866e 0xeb610a8213007a 0xf7e2ed81fd0c51) (w 0xd3c1ab80290ee5 0xefe15b83be8053 0xb9617282ed0bed 0x3ba1ffc2f5085d))) (q (q (w 0x43c0838939013a 0x152c128853f0a1a 0xc4c3b280eb12f2 0x3be22d85e281d7) (w 0x8a411f81cd01d5 0x1dc41b2849709b2 0x1dcc0cd81a7034a 0x1bc4d7829f010e)) (q (w 0x1ccc3e0889d07c6 0x113441c841705d2 0xf541ee80db0c82 0x27ea075c3c707b2) (w 0x116c311410792f2 0xd96075813e853f 0x19aa1e3c44d01b5 0x36a1eac5fb045a)))))) (q (q (q (q (q (w 0xd7425843d98ada 0x25dc3f687a887bb 0x1444278850f0a6a 0x100e07587aa87c7) (w 0xd9a208c34f0e7d 0x2c433543678af6 0x10be0e588488163 0x1d0c19d82cb0dd1)) (q (w 0x10f6286857d0a22 0x111608a840b0e0d 0xc7a22ac3cf0f81 0x5e42c6431f8512) (w 0x11e602487c288e3 0x125622688551071 0xe7a24bc237120d 0xc1c17789170582))) (q (q (w 0xa942f5428d851a 0x180a152c6230d3a 0x1ad2160c6c50466 0x136634e86c3116a) (w 0x1ac42f7896b0c51 0x1b6a27cc6a30d9a 0x1f32285c88d0daa 0x147e2f8862b13ee)) (q (w 0x188c3b688e70c05 0x13261f584c88a77 0x15ac2b18547096d 0x159638e888c896f) (w 0x1ad22b6c0a10db5 0x7f433645b193e2 0x90611b82408bdf 0x44408680591325)))) (q (q (q (w 0xb960a382e48bef 0x2842d281f70e95 0x8e607882388b4b 0xfa436983c306f5) (w 0xf1439083c28c37 0x1be21e1c3e906f2 0x772011c0270046 0x1f8c25f402783ee)) (q (w 0xf1626f8177125e 0xd402884390a41 0x16d408184d1030a 0x66c12885410a0e) (w 0x50201ac171032a 0x506169805186ba 0x169a0c2c1b90f3d 0x6e622689af0b22))) (q (q (w 0x7a221cc5910dad 0x85a104c209094a 0xb2c3f244a5845e 0x18760b180168b4f) (w 0x8a421cc439135d 0xed42bb83f88c4f 0x8bc2a287350e36 0x16c30646339122)) (q (w 0x10415885208c77 0x15bc188838f030e 0x20da020c8910a7e 0x182c086452185e2) (w 0x3be07785ea8c17 0x1926117884b1119 0x13d432cc9a91241 0x1fa331c1ad0a62))))) (q (q (q (q (w 0x72c111452d8a5a 0x89410e825b08f2 0x87611d838b0476 0x1a4a111c8ef0b8d) (w 0x872112c5d500b6 0xe541f7421d834a 0x13841b2877d085e 0x69412d85e5095a)) (q (w 0x190410e823b00a6 0xf5c17483da843b 0x22c010802e8477 0x3ba010c347019e) (w 0xf8c086402f8142 0xd1e0a7837a8117 0x1fa1bdc87709ad 0x200403f438b8b5e))) (q (q (w 0xf6e3ca88f887af 0xcca1f1c23712bd 0x25443e87e30112 0x10be2ad866a812b) (w 0x10bc26bc45b0c05 0x156e3b887650236 0x14542b187ad115d 0x16be05785870afa)) (q (w 0x13440cd84490ee9 0x8cc29f85b304a2 0xd410b86568bcb 0xec318805f0db2) (w 0x2b4054826705a2 0x434426838f00aa 0x1434299856f1222 0x35c11986410bca)))) (q (q (q (w 0xd602487730766 0x22a20bdc3e902f5 0x99e3df81770efa 0x156c01a817b0d55) (w 0x3a43b283e90ee2 0x5ee0bc832e806b 0x143c3ec87010219 0xecc0da873d0a82)) (q (w 0x3a41a5823309be 0x1d941f487710ab6 0x17961c1837485a3 0x193c06b843b0bd6) (w 0x116c30186ab0582 0xfa41b28771006a 0x19961b288c50eca 0x35c21d85e50bc5))) (q (q (w 0x1a1c2fd8647006a 0x1dc433282a30d2a 0xd63b283e906ca 0xfa40698267020d) (w 0x35e01a876501b6 0xd41b282d11189 0x1344aa403581ae 0x35e26f837e809b)) (q (w 0x17ea0b3c16701b5 0x178c32386570f0a 0x1902133c6190d2a 0xd418a8005008e) (w 0xba423180430666 0x80c25e82ed05c6 0x8340e581c9038e 0xff41f583e909be))))))) (q (q (q (q (q (q (w 0x59a002c4050802 0x117426082e90922 0x137c20084c308c6 0xb140214005800a) (w 0x11e0e481c70212 0x25c14c801d0199 0x4842e0401d9052 0x4942ed40cd8b8a)) (q (w 0x44a066c0cd026e 0x2240034109859e 0x10c0e78333062a 0xfa4003c2730136) (w 0xba4202840107fa 0x42433f411387d6 0x170c23a80af00b6 0xbd4072880d0bea))) (q (q (w 0x2bc0d6878a8213 0x4243298609044a 0x1dcc002807f0226 0xd2084c76507d6) (w 0x17aa089c405132e 0x14841994137803a 0xff404d8499026e 0xfac3b984050802)) (q (w 0x190408982e908b6 0x26e3b2805b0212 0x59e20283fd008d 0x59c043809b0ba1) (w 0x116c32081090226 0x74103409b800a 0xfa432081670e2a 0x4263b284050802)))) (q (q (q (w 0x26c08481130c81 0x8a404c80428213 0xffc0e185fb0bc6 0x1fc14782f5101a) (w 0x26c34986470212 0x10141fe836501ca 0x9cc1f58773000a 0xfa41a5876505d2)) (q (w 0x180a04cc365118a 0xfa4043880d000e 0x14202840107fa 0xbd422d831305d2) (w 0x26e1f5877300fe 0x18ec0f781fd026d 0x21c2e88771024a 0x1014200809b006a))) (q (q (w 0x2640298765000a 0x116c355845b0626 0x1c2fd409b87d2 0xff403f82f5101a) (w 0xfac3b984050802 0x26c34380050d26 0x16174831307d2 0x120441e80c103d1)) (q (w 0x12640da8047003a 0xfac26f8005006a 0xba4202840107fa 0x2314189809900a6) (w 0x1343ae400586ca 0x25443e881b08c2 0x5dc20083fd07d2 0x190406d800505d2))))) (q (q (q (q (w 0x1bd431f87b4800b 0x6ec1c8856b0b5a 0x14c3b8400780fe 0x3941178214803b) (w 0x161768004808f 0x5dc18980e50949 0x116c35f864102e2 0x3c4155404d88b2)) (q (w 0xb0449f83db057e 0x7140db82f9082e 0x5dc114822111f2 0x9441e28444812b) (w 0x66c0d3846108be 0xd0c0ef40998496 0x28043b981ab0c9e 0x2410d815511b2))) (q (q (w 0x943cc81610556 0x2644af879d0326 0x134424483a9010e 0xafc4628449099a) (w 0x105c1ec8967127e 0x16ec297854500fe 0x116435f809502ee 0x1422012c45b0c82)) (q (w 0x116c35f81770f7e 0x142204cc64108b2 0x206c044870f12da 0x116c35f81770132) (w 0x96012864108b2 0x69c12881250ba1 0x190404a80250336 0x151422c845b0d7e)))) (q (q (q (w 0xf4c20b8494804b 0x8a422687ab1182 0x4944488251118a 0x66c0d3853b0ba2) (w 0x116422d86bf0c82 0x10e446240898626 0xeb204ac229045e 0x105a04cc169035a)) (q (w 0x13404289091046 0x143c04385350406 0x1dcc15288c50a96 0x19cc1f5800506ca) (w 0x1afc0d9820500a6 0x2cc2f586ab08b2 0x13622d864109be 0xea41d7813f1189))) (q (q (w 0x8140268a070592 0x116435f86ab0366 0x116c32081630012 0xb4c16687da809b) (w 0xd6404dc43d0222 0xcbc2f540b38146 0xfa43b98a070166 0x14c339804d017a)) (q (w 0x116c32081630012 0x2f64638086809b 0x19040b1804d002e 0x6c42a38088809b) (w 0x80426c81e50b0e 0x2dc0d385d105ba 0x190446386c3002e 0x1dcc50380b30bd6)))))) (q (q (q (q (q (w 0x151c274408988b6 0x106426c89930b0e 0xc4c2e8809505ba 0x64c0cb817700c6) (w 0x5c1ab800b0112 0x1a0431b88c70d86 0x281c32087730d7a 0x2e22c845b0d7e)) (q (w 0x2cc2f5804d065e 0x190422d8773140e 0x1e644ea81e6809b 0x5e4005819909be) (w 0x1afc320804d0402 0x281c05985eb08b2 0x1362005c45b0ee6 0x10f42be834f1082))) (q (q (w 0x11f404e81110a1a 0x24e41f789c1082e 0x1dcc05985eb0402 0x5e403085d105ba) (w 0x13432084590d7e 0x2f2026ca0708b6 0x1904005804d0c3a 0x9142ac400b940e)) (q (w 0x14ac10c404d851e 0xa3c4f685588113 0x2f6183807e812b 0x1fa060c4a900fd) (w 0x128403f4109894e 0x4de0da807e8227 0x1fa0aac1b700fd 0x120403f41638926)))) (q (q (q (w 0x5a60de807e82cf 0x1fa0ccc47b00fd 0xc0403f41b5891e 0x6ee182807e836f) (w 0x105a0dec46d0959 0x147403f41c988da 0x7a6411807e83cf 0x1fa102c83500fd)) (q (w 0x225c03f4207905a 0xa66186807e8497 0x1fa151c8d500fd 0x208403f42a5914e) (w 0xafe438807e8557 0x1fa160c34d00fd 0x181c03f42c58eaa 0x1be037807e85a3))) (q (q (w 0x1fa147c46d051d 0x154403f430187c2 0xc1e242807e860b 0x1fa186c59b00fd) (w 0x22fc03f43158726 0xcfe19f807e8667 0x1fa024c04900fd 0x11e403f40298052)) (q (w 0xd3624b807e8687 0x1fa1bfc46d09f1 0xdec03f428d851a 0xdd61ba807e86f7) (w 0x1fa1c8c47d00fd 0x11b40264035806a 0x1fe2368094809b 0x19da04ac5550a99))))) (q (q (q (q (w 0x53c01743938dc2 0x181408e8624875b 0xf663a687cc823b 0x13321edc4490999) (w 0xefe244878f077e 0x32a1f0c20b0fe5 0xdd2065c2730662 0x69c2ee42738706)) (q (w 0x15042da84cc8707 0xffe06989de87fb 0x10062d684b90d91 0x19ac202c8310969) (w 0x101220bc6ef0d26 0x69421c440583ea 0x111650186b48833 0xaac0da83450e31))) (q (q (w 0x1a4a089c44d0226 0x4cc1fb407f80fe 0x4ce35d85d71296 0x1a220dac1ad0cb1) (w 0x1a9c2e743458c42 0x11b629483f888bb 0x26ea23ac2dd07f1 0x2fc44144798906)) (q (w 0x1b6c0728570817f 0x11f63a7833888f7 0x59a013c0a5004d 0xc7c0634481890e) (w 0x189a159c2b3018a 0x7d412989bb0336 0x216c4d58404863f 0x10e42c8842b0452)))) (q (q (q (w 0x1a02233c44d08ce 0x1922241c67d08b6 0x8b44ab44118822 0x1aec10e8670890b) (w 0x12461738468891f 0x93a249c04907dd 0x174224bc10d0daa 0x9d224cc68d0a4a)) (q (w 0x5c428444a1893e 0x14c06a8231133a 0xc4a252c0a1034a 0x180c02d84a507c6) (w 0x1d9432785d10bd6 0x25fc029845b118a 0xe2c18043e3834a 0xfa400282350356))) (q (q (w 0x138405083630eae 0x195c2f186470bf6 0x1c9413388c50eca 0x14c4bf81a507c6) (w 0x5240a78151022a 0xe2e3e9810c8603 0x10cc47d81bb04e9 0x71c379830d0982)) (q (w 0x18520ddc4df02c6 0x3342f085cb023e 0x1dbc22d8884819b 0xebc401873e823f) (w 0x1260248306861b 0x1eaa096c12d0a9d 0x16c434e4307892a 0x188c019860287c7)))))))))) (q (q (q (q (q (w 0x1ad436286bd0c6e 0xfa450344958906 0x1ddc1ab87e6894b 0x1dcc02d845b0d86) (w 0x116c3b285d107da 0x129e25283e904aa 0x129c254c2dd1195 0x1fbc4e644a7894a)) (q (w 0x234279871b0c72 0x191c029866b07aa 0x27405780ad0152 0x1a2c1f6877309be) (w 0x17ec32b86190c62 0x4fa256c4831256 0x15f44df89cd0752 0xb84256810d0a1a))) (q (q (w 0x24ac30c83e904aa 0x129425386930b9a 0x23209fc3ed0ee6 0x191c029866b07aa) (w 0x1f9438d809d015e 0x1a4c1ab813f07f2 0x129c30c86571256 0x9541f6877309be)) (q (w 0x19aa09fc4a507d2 0x82402981ab090a 0x21b440c809d0c8e 0x27b2253c51509ea) (w 0xfe41fb834f0c7a 0x1a0c0c1848c895b 0x8c42678033090e 0x18f42a481330b3e)))) (q (q (q (w 0x12bc1a7835107e6 0xb8416f86310d16 0xdf2099c4830b9a 0x1a541d4863d1186) (w 0xb5c099892d07ea 0x161c2de85fb095a 0x195c2fd892b094e 0x9541f687730c32)) (q (w 0x4ce09f84a507d2 0x116c46283bd0c05 0xd3c25483f88307 0x12941f4825511ae) (w 0x4cc0c18133027e 0x12a41fb4183894a 0x12941f482550306 0x6ac24241838266))) (q (q (w 0x88c02982090b96 0x21b431c8819013a 0x17242e285c301aa 0x88e22d87768413) (w 0x82409987651076 0x60c2c3851509ea 0xfa412a84a5027e 0x17ca099c3ed0ee6)) (q (w 0x18e44c3413f8e22 0xad20c1c05b0bfa 0xfb43b9895d08b6 0x8261f4813304aa) (w 0xb7415ac35907f1 0xd4630f86190bb6 0x1dcc22d82b50d69 0x67c04880fe87e7))))) (q (w 0x8b448e806b033a 0x143429f850f0a0e 0xb74503406b8906 0x246286857d07e6) (w 0xfe407fc45b07c5 0x15f404885e905ba 0x95409982090a1a 0x48c3e907da))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,15101321425),(3,3793263718511453111298992850067481),(5,67707741929084948352073759),(11,999899731583770721),(14,1499200),(16,4503229787095153383938776502534288),(17,1058448728514551943),(18,1927643450153902111),(19,11437526309087280939033),(20,8080281956762583310425),(21,9740205157030922625030),(22,65289410679054060817121415),(23,83566574952471),(24,117660629655616),(25,2535548817783202240660741470543901),(26,1013432524591038578),(31,1139547059395363016),(32,20771337597365770280435595472101703706),(33,66498447197151379519078544),(34,85221816000646),(35,94905288935630121780789279),(36,124259780747378),(37,12885696545),(38,41875712444584986988392238206501191712),(39,4543804506497560939118584090755216),(40,12618117929805699014681),(41,1581239),(47,193138594659002634868287946758),(48,96218677125259),(53,26216800767147113635274133836625650061983447457809),(55,121510666362994),(56,12953477295),(57,708186330525489717430808944659),(59,9187586552977107288248),(62,2028471242300489109506482273075206),(63,5111781285532056648456095901614112),(64,2535600816706162261670368614023197),(65,8228076619823022727303),(66,1108001519159402643),(67,2031736),(68,1400651923061030938),(69,3914940843157395123115444261830678),(70,8681480432176133911903036615426074),(71,16980582430),(72,67405694955175163535679505),(74,37782326473739374294351901),(76,6368961373795883989433495803322417),(77,240186967199484584104573526038),(79,15089887039198071160866),(88,105563317452833),(89,29319661214943689786515481),(90,67103316034431699526033555),(94,120410953375858),(95,1108003718115483783),(96,16577388658),(100,123158255566881),(101,8154420248466060157078),(102,105563317993505),(104,4564091871487851935899350251733126),(107,136904768741592),(108,10469826588),(109,234),(110,1013416031379906705),(115,1825580289944514897476308764278790),(116,1277980),(117,16980386013),(118,11806461178465904492561),(119,1245208),(123,102265051635847),(124,119857237680263),(127,1008923974476439631),(128,11584848044703789326362),(130,1414190210337841178),(131,981886983817388059),(132,16577650802),(133,2089306092920087586909012038434833),(137,1139547610694770802),(139,10551929455767118389273),(140,105563586428961),(142,1053928081825996833),(143,105563317461025),(149,85772108693537),(150,11806208973589243469849),(151,15839133777),(152,9076811515691789902024),(153,8228234247457905778832),(154,123158188490785),(155,12282388594),(156,123155504037921),(157,123158188458017),(158,8043600154838469697559),(159,708148856186404542788254531601),(160,103367622080973234130591759),(162,106115221545117),(170,12550824050),(175,1819509227992186914),(177,16712114290),(178,119859250315291),(179,1108019662846050418),(180,842271545871089778),(181,12618009843414642122777),(183,9187586561774139834552),(185,2332739577330310856690096788619295),(189,8670974117977452273817),(190,1139539913509126318),(191,11585393033590585540658),(193,5801299041201850662087199849422865),(194,9335151508813426172080),(196,239478555724302879372056982676053456799775627191435274),(198,1116998272919207993),(204,135804921208946),(215,1378164161762451474),(218,6369444191570174390306302847287351),(219,120410819158130),(220,139103993077936),(221,75263860500769920788177010),(222,1117028511636701299),(223,105563586494497),(225,287236849089221411937397956634),(228,1859699),(235,1117015865776078881),(240,11437814554856864014358),(241,1116998272918429726),(243,14899667058),(244,136903292018802),(246,968374537145409671),(255,96718677800160054364004384),(258,1139540463198052466),(259,1139540462795399282),(260,10552542033287773913232),(269,8080525187430506422427),(270,139102583791803),(271,129758144512187),(273,102265051013147),(274,1116971880478400527),(282,8670992146120326906031),(284,986394433817034909),(285,9187491980684138119325),(288,106115422871705),(290,1135026959375114318),(293,136903694671986),(298,123155772473377),(299,1581216),(302,708169407630230618701450911766),(305,117659959230487),(306,13909362977973501091862),(307,76169189644257962249576526),(308,194620672491619),(309,4612122915974116933661),(310,2434136767347830231678982132613144),(311,96722736381154319414001696),(313,136904298406002),(317,684613669787197518),(319,98531328466168114862940166),(321,129205166981262),(326,67708037239194490745520242),(327,1135043453391888462),(328,76473634947177533052436681),(329,12765561280206010277919),(331,136905708150985),(332,8191345281052122964082),(334,123155503693857),(335,647198),(337,136904365793394),(338,136903292051570),(341,9335174027361318928498),(345,209530010150096005081521412084636491548285924710367238),(346,12986944724889504055321),(348,27808651527885493341773846),(349,1062978719844090065),(350,121510666264731),(351,14698602610),(352,986406526230118514),(353,968375087236464774),(354,1139547609419415666),(355,309521584070553912365539541018),(356,29319845736435318991872026),(360,8670983144970600906866),(370,1013431976378736785),(371,14228791441),(372,15101231313),(373,40877493286866794838342464823359701023),(379,123158187851809),(380,139104597401788),(381,12470512453668838203410),(383,14630469711),(384,75264709127564551668490401),(385,66499000725603519577538694),(386,136903694753906),(387,139103993348314),(388,1581233),(389,123158255501345),(390,37783211994024354503131168),(391,36574286124867380379582496),(392,37782916774043986778521632),(393,1523770),(394,1099002568859426930),(399,96723400680084068257685536),(400,981890278393331745),(405,9298280544712330248368),(407,1004403333962866826),(409,139102986150002),(411,1540331134025130066),(414,1292580927314640918),(415,136904970092658),(417,1761394),(418,1008923974476439630),(419,1013431976714576025),(420,1053965470992777249),(421,1785946),(422,106115422830706),(424,106393736952027363517120529),(426,123314123386405015691821122),(433,37781108803955435071840278),(434,2072801),(435,1058473470882160855),(437,837722861367410721),(438,136904298930380),(442,136903694426226),(444,1121520017173348512),(445,76473671845176427259707506),(446,136903761952921),(447,846825948315760485068392259672),(449,1121510669914857617),(453,18136064199188913963876374),(454,11812552719),(456,1004403332486447218),(457,127244054745456930695086105),(459,1022420482056929455),(467,37783396497499936803749944),(469,85771571437601),(470,8301904116411758010391),(477,123314123386407213708361757),(479,4237311749011185027091816076414821594164592668),(481,136904298946720),(482,9187537022178104402095),(483,2072813),(486,121510733349021),(487,16980336845),(488,3911160127781303812106),(490,864776895597092923),(491,16711925874),(492,299616249482075199291347124249),(493,1711498158918238268),(494,124527033810824856198184985),(495,1116976274834137118),(496,12953264273),(498,64684246315537051739750414),(499,623989790068521253647527706780),(509,96723215973969593341706272),(510,1445724207648178236),(511,990912328101421083),(512,15939103901042480971832),(513,16980467937),(514,36574286156377732552253472),(520,4237620758467613838740568924691081802153418784),(521,26296350451642499535708185),(523,614076294640027436117242904608),(524,1139539911294550191),(525,11843057410895304146969),(530,8302034753247350628509),(534,299613227610234533880162254882),(535,864776895596863519),(536,1621353597059530792),(538,999919524135018579),(540,139103993036976),(541,2398346975798534291481),(542,710606902247952746125117874198),(546,123158188048417),(549,1819514179955556396),(553,12953460881),(554,139103993290969),(558,8264825971336050040848),(563,626468690764265824175046189088),(566,1400672816332406816),(568,1058466322714058891),(570,12986944725439192760337),(572,299610809352780439751368302624),(573,27506087995559712257204246),(574,240186967199498103152007438358),(575,1135030261869674529),(576,1108000969000394866),(577,67),(583,8265105218154795892800),(584,129756600598673),(585,123160269373554),(586,9298167905234897559602),(587,19647258430245742634549270),(588,10552186184587660222490),(589,9335174027361318961352),(592,136905641001160),(600,124527033810825405953998873),(603,849264650346164774728439889952),(605,1121520016703504584),(612,1013428127618302105),(617,27808651527886044909617183),(618,869294794177167376),(619,10469629980),(625,14351864145614343323654),(626,4464580488031405129753),(627,5821668117791996939387748397580320),(628,960738188240665845361017094161),(629,14942159955973048975366),(630,15089733908562725388294),(631,1842027226129039394),(632,3449143),(633,3514655),(634,3547451),(635,3285257),(638,837755300987322429),(639,3514649),(640,3547417),(641,3288653839),(642,12282290311),(643,3416349),(644,100067370721450),(645,309512515282083774287235506198),(646,3383583),(649,9187577549626411516057),(650,3547423),(651,4021867631413578498082),(652,3187015),(653,14647165200672710262850),(655,708177872841491408119566884896),(662,8458373909005213131386417303740447),(664,3547447),(665,3383611),(666,3416379),(670,3579060201952221806617),(675,3547457),(681,15052993570294320398402),(683,1121523865061097589),(684,36574286124867380446691360),(685,12886179873),(686,3383631),(687,3187027),(689,3383639),(690,13023964301730452537376),(691,105562780581921),(692,3514711),(694,86441553675610017862246425),(695,3383643),(697,1139539911898521775),(698,3514715),(699,117269494288329120636485649),(701,129208187363533),(705,1589839395187032124),(706,15705309280),(710,129207314784426),(711,122408351372412926619615298),(712,139103993143472),(713,1292661194280861752),(714,3383667),(715,5839052830),(716,1121520016703488200),(720,2398324453952106733582),(722,36572035410387666330664985),(723,240186966904300631986192728086),(724,14967038048),(725,113949523036384571416559630),(727,106690950599804599530684447),(730,3416445),(731,71334297747781722267123744),(735,37783211921949166198521888),(759,309521584070549423609721593878),(763,7890565457472423925014783756255249),(764,19647221500728248306376718),(767,86446239585456102966550550),(773,26125345419253054536899987026500122338348176130054),(774,309512515282083774287235506190),(775,9150548930945954291766),(779,1117015867252736089),(781,123709756276889),(782,8191178623677325320289),(784,963853889651286094),(793,528139004677211781937263213393462801203217),(796,10551803340134145040398),(800,174),(817,1072109273214080734491128037431),(822,309521584070549423609117614102),(826,8670811987841110884486),(827,113643639274792352479641625),(831,12765664862997775466522),(839,12215255210),(843,1292581477406097430),(845,1450129),(847,9187586568370672705720),(848,9187586568370605482154),(854,15705260122),(867,130307765747882),(869,792349332072929274772731658272),(873,1013431975439237273),(874,2629919),(877,10551947470165694996502),(879,284752808613717738307371589654),(880,3449209),(881,3088705),(882,26599578134303431016497166),(883,36574286124865180886564896),(885,2892063),(887,1116998272918601785),(889,136905708339389),(890,12618117929806504124441),(891,1013430325634900122),(893,8228076619822955438215),(894,86441553801713007995387935),(898,86441775180659589822799886),(899,123158188392481),(900,11437526296992653131814),(901,2629947),(902,309514328670813196232205615135),(903,134705946517679),(905,19647258394216945615552526),(907,309521584070576447957808676896),(909,3514721),(911,1445708812874547232),(913,11843372711803125203004),(914,129205569806511),(915,120407060603014),(916,11806974655895244832800),(917,123709957578905),(918,2580767),(919,102814874558598),(920,37783211917454912755327005),(922,29319845722916825407553568),(923,3383607),(924,36574286084320138514333728),(925,309519768837001462063827255318),(927,12987070831177367224352),(928,284752808613717738307371589657),(929,3449175),(930,1139539913509134511),(931,26599578080260235488083990),(932,11806208973589243486237),(936,9150593972441799458873),(937,14315123807345938333762),(943,106115490054319),(944,3416411),(945,26599578080260235488075790),(946,30),(948,1916958),(949,129205167079578),(952,1572928),(953,1753174),(954,16644931760),(955,102265051201563),(956,14564270256),(958,12550873242),(959,1013431976446238880),(961,13872496542762679066649),(963,1013430323420307610),(964,1441255788969918496),(966,19647258443765338347929626),(967,14020088512500852293692),(968,135797739798606),(969,1139547610694647886),(970,129207784136843),(971,1062972671053398160),(973,139103993348266),(977,16712130787),(978,16577749175),(980,11585073225236054728730),(981,16980467932),(982,12617969311018599497743),(984,1121532112740901034),(986,13872496542762007986201),(989,136355281240264),(990,12953452704),(994,12953297049),(995,9076798001593970139286),(997,11806208974138932191257),(998,10551929440923711389721),(1003,16926990841650492131688462),(1006,123709622419609),(1007,13959503921),(1009,16443203754),(1010,29319698112917294823981078),(1011,29319698112917294823981070),(1013,10551803340134145040406),(1017,106115221364881),(1018,1139539913509396685),(1020,16926990841650492131721238),(1021,26599578080272879938953242),(1027,9076798002144061571272),(1028,4612122915974116999197),(1034,1013431976714698841),(1036,10551929453568162258970),(1037,792729753094414482),(1039,122601586999374),(1042,12765561280205473407007),(1043,129206375022737),(1045,11437373169657520209951),(1049,36573843362462369485094944),(1057,32947139672586426409041964),(1058,7626953570371634206016490371997718),(1059,86748101947868244244430873),(1062,12765709898993713274909),(1064,103366643630131),(1065,1117021914164469960),(1067,29319845722916825407553565),(1071,11806461196059701379097),(1072,9150634500438923354260),(1075,846853145309220565352855535686),(1076,129207784661197),(1079,106115221397649),(1086,12550750362),(1087,846779546028187787),(1091,136903762043084),(1092,136905708208329),(1094,11806479192865622130720),(1095,12618090910408166268950),(1096,11806479192865622065184),(1097,3579060207452397232153),(1098,16711901399),(1100,1121518917259010231),(1101,103366643867802),(1102,1139539913912099028),(1104,1008925627905581208),(1111,10551929453568162258958),(1113,9187586552975899164832),(1114,12987052816778589241376),(1116,309521584070535900715876286496),(1118,16926990841650492131713038),(1122,2064508),(1123,16711925943),(1132,1058448728716075162),(1134,14020088505352482938909),(1135,123615100291544634567647238),(1136,37781330205425513064038426),(1140,1490998),(1141,12214460470),(1142,106114617442461),(1144,68010084159090768928276624),(1147,96218677125262),(1149,981904030141407378),(1152,981853445089402973),(1153,96218408689806),(1156,1058470171877130378),(1158,128107668996300),(1162,9335052420824927109274),(1165,102816082509963),(1168,11437499272096421175334),(1170,15772115115),(1171,12617969311018801094687),(1173,102265051004955),(1174,12987070831177165439005),(1175,12550873258),(1178,9150589446846235230297),(1180,79170139054095),(1182,8670987648018593210506),(1183,1058470170803527855),(1187,134705141211319),(1190,702640713217220636),(1191,130305752514731),(1192,1013431976714764500),(1198,86445058993886516537311264),(1200,869298093920878737),(1201,968375087236792473),(1204,9150404784419448447030),(1208,1107988325019869334),(1211,11437499272096421175318),(1212,981870484633411611),(1214,12953551032),(1215,16980582593),(1218,96768767647783),(1220,123315045737123898500644930),(1222,1058442681200550027),(1223,1058470169058599051),(1226,9187586568371209437337),(1227,12953444512),(1228,123708011569305),(1233,11437274089915626496022),(1234,117570471175457090184601610),(1235,12765583798204147130397),(1238,11843327642267988451354),(1239,139103993200816),(1242,135252615291046),(1245,11806461178467179749408),(1246,86441406191729420733243409),(1247,871585959133831136440144814112),(1248,1058470171944280203),(1249,986391134543888539),(1251,981904030141407387),(1252,129205167055002),(1253,12986944725439192760335),(1254,12987052816778924843040),(1256,139103992938577),(1257,1062978719373934731),(1260,103916398821404),(1261,1116992768381034553),(1264,1116976276981882958),(1266,106394622395774242019573792),(1270,1134992874514653262),(1274,284753715345052498618726211606),(1275,9298140900131283918875),(1281,105559962165281),(1283,1835104),(1286,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2439738,get4 s2439738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2439738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54035897f0cd5 0xad449682df05c2 0x1a2c31886571256 0x24434486210bc6) (w 0xfa412a83ed0ee6 0x824286857d0266 0x253415a85d88123 0x14342be80910c02)) (q (w 0x9541f687730412 0x1b2a048c13307d2 0x1ed20cec67103fa 0x7dc0d581ad0902) (w 0x674029864d0b4a 0x1b942d5853f05e2 0x1ae402d80d50a1a 0x1a2432e860104ba))) (q (q (w 0x24430b84df056a 0x95409983510146 0x16e1f6877307d2 0x3540cec2cb0e8d) (w 0x28c344865d0c02 0x6413f419f8ee6 0x1eac01381f70802 0x13c428c80530c8e)) (q (w 0x14543a387530cd6 0xea41db806b0a22 0x195c495895d0d26 0xb7c170868b0c62) (w 0xb744f289bf129a 0xd44051805b033e 0x24430b82550ee6 0x120c1f683e90266)))) (q (q (q (w 0x1ae1de808080b7 0x257409f81830ec9 0x9543b985870a2a 0x2061f683e90266) (w 0x16c2f484750bc5 0xfb404886170102 0x16e09983e904aa 0x28c3f2819d0ee5)) (q (w 0x17242e285c301aa 0x173c2e6845d0b82 0xfa412a813300b6 0x27a02dc3ed0ee6) (w 0x1d24209825103f2 0x1af433983bb045a 0x1b14241897f0c6e 0xfd429f82db08b6))) (q (q (w 0x1dcc286857d125a 0x23c315408187da 0x20422d8660811f 0x14342be892d011e) (w 0x184c11187cc8103 0x215c30a40918ee6 0x1124097819b0352 0x8c42bf85b511ba)) (q (w 0x45c04783bd125a 0xfb43b980810122 0x17aa040c4d700b6 0x1782040c08108b6) (w 0xe3402981710202 0x1fac31c869b04c6 0x177c2ec85db01aa 0xa7a047c05b07da))))) (q (q (q (q (w 0xfe42c38515022e 0x40611187e4813f 0x13d404783ed0121 0x2041fc85870a2a) (w 0x17cc05181008123 0x1dcc0478091013e 0x161c27a851507da 0x246a040c08107f2)) (q (w 0x1904047c93d0f2a 0x280a048c1c901b6 0x394164829d0f8a 0x23141d784950c46) (w 0x24433081ad060e 0x1aac0e4864f01b6 0x34c4e4409f87e2 0x112a08bc8190203))) (q (q (w 0xac401d818f09d6 0x40c268807b0026 0x16d4086884d071e 0x1504286856f0a0e) (w 0x1ee24183b30a7e 0x15da081c1a30f79 0x2732097c4830bee 0x5a43b5413f8dd6)) (q (w 0x284090873a82d3 0x72c25e418383e6 0x6764e48640831f 0xb920cfc1170c81) (w 0x120c00041cb87d6 0x82624184ea8003 0x146a111c48309d9 0x120c3a942318906)))) (q (q (q (w 0x976241855284ab 0x237a13fc48309c5 0x120c216429d8906 0xac62418842853f) (w 0x262216fc4830b1d 0x120c01942e18906 0xb9624189a48067 0x622073c48301cd)) (q (w 0x120c13641898906 0xd46241835484db 0x17a1aac4830aed 0x120c319405f8906) (w 0xe3e241860a871b 0xaca1dbc483077d 0x14c26a42b38906 0x8ee11d83788777))) (q (q (w 0x1052059c1230165 0xfb41464235846a 0x2bc19e8818851b 0x17c43e2867a867b) (w 0x18ac091812908fe 0x7dc15943798d76 0xefe13f8254877b 0xde21f1c0630c81)) (q (w 0x21447d437987d6 0x21612581e90406 0x21120bac1750c81 0x18c48143f383ea) (w 0x1ddc22d892a80c7 0xaee23082ba8803 0x1dc418984010f19 0x84c01e8214885b)))))) (q (q (q (q (q (w 0x112e4d68250807b 0x1c6c19c843507e9 0x10d629f85450ac6 0x1cc19d8011071d) (w 0x13fc2798569018e 0xe3e050882b0a5e 0x31c039800d01cd 0x1b4015400d806e)) (q (w 0x7dc2f1402b8512 0xfa420540378d26 0x1ce08a87bc80db 0xfc4064c0c90275) (w 0xdac32a40c38186 0xa2622d8a0281cf 0x9b20bcc17913a5 0xfd417982ad050e))) (q (q (w 0x15b4412829307ee 0x14e427985750e36 0x191c0b881ad0432 0x9b634580e50a12) (w 0xb2413680830585 0x263c49e831301ca 0xcd406d81c90c82 0x1d941f583ed0926)) (q (w 0x9b61f6834b095e 0x1c3423784d30695 0x5c4189822f0b7e 0x834484893d0ee2) (w 0xc1c32088c5131e 0x9b40f780db0392 0xfb41f584930eca 0xa1e05087f884db)))) (q (q (q (w 0x914462845b1201 0xb0e06d87ab0527 0x9b613683a907da 0x94c0f9897111d1) (w 0xfd42f185870a8e 0x137c1a7834106ee 0x130438780da8683 0x19ac0cd84df0682)) (q (w 0x178a1a0c26d034a 0x83c12986470836 0x19ac1a081ef0406 0x9b40cd8765034a) (w 0xd063b282c90c82 0x21f4320817701b5 0x23821a0c34101a6 0x694164866b0082))) (q (q (w 0xc1c32080e5118a 0x36c0e48313086e 0xfac1f684930682 0x106136819b0eca) (w 0xb0a136c3ed0695 0xfb413680410752 0xa1a020c3eb140e 0x8bc391426d83ee)) (q (w 0xc1c14988c51122 0x124c0e480870ee2 0x16a402083eb07da 0xa1e0cd81a501b6) (w 0x1902136c1ad04d9 0xf1c3ba4287850e 0x178c4f081fd009a 0x136029866b0d26))))) (q (q (q (q (w 0x5ee0ca817b01b5 0x8bc34a843901b5 0x1c14279808d0452 0x13405d817b00aa) (w 0x124c26f881f0cd6 0x1042d482870c82 0xcd41f683eb0eca 0xa4c164404d80a6)) (q (w 0x116c0e486ab060e 0x124c02680db011b 0xfb41f587650b52 0x2ee17f8164809b) (w 0x1d94108804d01ca 0xb34236404d87da 0x24d40fb88bd03b6 0x192c358813d0bce))) (q (q (w 0xd7c1dc825482f7 0x22e42df82e506c2 0x27dc244822f0e76 0x1f1433781f508ce) (w 0x1ac432581ad02f6 0x38435686a90c6a 0x844072897902ca 0x1ea438589ba82f7)) (q (w 0x1c244c2821883b7 0x27a12ac52f0a72 0xfac249804d08b6 0x248204fc5a907da) (w 0x6540b081710112 0x13cc0878055032e 0x1a4c377866b04aa 0xefa044c647035a)))) (q (q (q (w 0xab401d82f306c2 0x20944d383f507ee 0x13cc2ba871b021e 0x5840ec403b8762) (w 0x5c412d819303de 0x14e43d482190452 0x17ea0ecc1ad0a5e 0x29c0ec803b0f8a)) (q (w 0x178c044808b0156 0x18c4349864704da 0x5ec04f881f0d16 0xcd41438641009a) (w 0x1d941f583ed0926 0x23a01dc5a90082 0xfac24980db0392 0x19041f6803b0626))) (q (q (w 0x10619789da8077 0x13633780e50ca9 0x2260d187c50755 0xbda04fc11504be) (w 0xfac320809f0512 0x1ca04fc03b0b52 0x1c1a044c6410112 0xfac2d480890d36)) (q (w 0x78c33140a78076 0x1e3c16385bd01ca 0x23a40eb83af035a 0x258c289837901ce) (w 0x7040e78249047a 0x4d419082290c82 0x124c2d4809f0112 0x29c1f5803b07da))))))) (q (q (q (q (q (q (w 0x95a044c09f038e 0x224064409f822a 0x258201dc3eb0076 0x37408a8089838e) (w 0x4ac08a88ec814f 0x40c09c40a7814e 0x29e3208115014e 0xe001820b01a1)) (q (w 0xec14080b50011 0x82c05c80208157 0x1b4c3bf80030156 0x10341748331064a) (w 0x45405383710812 0x22406e40038076 0xe08a80030c82 0x1902010c1870a2d))) (q (q (w 0x114c0394089836a 0x332001c0030616 0x1ce09d81bf0396 0xec066872b0231) (w 0x1112053c00305da 0x29c055c2f708b6 0xc03940a78006 0x29c08a84c880e7)) (q (w 0xe00180ab00e6 0x21f2030c0610c81 0xfc41a4407382ea 0x96205ac243014f) (w 0x29c05a81150352 0x1892053c0a70416 0x29e05385ed0246 0x29c2e981270c49)))) (q (q (q (w 0xa141fc40a7823a 0xee417083510676 0x2e638d82b4816b 0xb343b140cd85ae) (w 0x3462d782b50596 0x17ec1c780f110a1 0x7cc39d88090cae 0x1a2409183890c62)) (q (w 0xec34280a307d2 0x21fc020872881bb 0x16f432b854713b2 0x103c1d484cb0622) (w 0xd9434a857b0fba 0x19ac23284490336 0x11ac0d281a70ace 0x1062fd8143000a))) (q (q (w 0x1042f180a30bdd 0x11ac0d2866b0e62 0xbd430c8695000a 0xec34283e90d0e) (w 0x19041b2828f0d26 0x63c0b7404181b6 0x36c2bd804106da 0x6b40ef404189be)) (q (w 0x40e1d4831081cf 0x55c32b805b0086 0xe0c0d283c50cd6 0x30c18686870c82) (w 0x10434486950bc6 0x66c06b834f0de6 0x137c14b84650892 0x80c4a384c08083))))) (q (q (q (q (w 0x1df4260404389be 0x137c15281630736 0x46601d87728187 0xf0208ec03b07dd) (w 0x15e40fc888d025a 0x14fc12e823109de 0x1b6c15c850d055e 0xd12091c0a308f6)) (q (w 0x21a07fc03b01fe 0xec3b9812786ba 0x6041c5412b81de 0x48c072812d85d6) (w 0x1af41898637045e 0x137c22d86c50ce6 0x28c029836507e2 0x8bc09681228273))) (q (q (w 0x18c434a86570cd6 0xbd409c81650d16 0xfa41b283f109be 0x80c1a580a300a6) (w 0xd3c021412387d2 0x4ac07f87650246 0x10e08c835306b6 0x19fa091c0e50625)) (q (w 0xcf428782cf0ec2 0x1aac17a81230f9a 0x5ca091c45b0c9e 0x6b4346833d084e) (w 0x1a1c32b864705ea 0x36c21b812302ca 0x1c3c350412387d2 0x1904096c4df02ee)))) (q (q (q (w 0x464021812301b6 0xd3c07f812b0eca 0x834459404381de 0x49c3b281210ee2) (w 0x45401d877309be 0x10e077834f0086 0x10ec2d0893902c9 0x23a4117819b034e)) (q (w 0xcfc3b88313046a 0x1904182824b025a 0xd7404388c501b6 0x1d941b28005069e) (w 0x3bc01d83e90ee6 0x1902021c04301fe 0x62207fc7cd0202 0x3842a385150a02))) (q (q (w 0x40615a87e50b0e 0x1902091c22f1171 0x2cc31441278e8a 0x16da095c6790d26) (w 0x16a09cc1fd078e 0x136c1e583d305ce 0x121c2a3885f0452 0xb5c15a86e70b0e)) (q (w 0x195a0abc1fd0272 0x22e411786130166 0x55e0fe8157118a 0x8a426d83951135) (w 0x161c243854710be 0x4e416b82b50dce 0x14c095815703fa 0xac27b84fa8273)))))) (q (q (q (q (q (w 0xcec03a80930022 0x94c06280c70672 0x151c2808563076a 0x16b42d185590dce) (w 0x231433b84891012 0x14c09581fd0272 0xae05187648023 0x10c08c811d0022)) (q (w 0xf72008c01d140e 0x25dc080873705ae 0x19bc02683d880eb 0x18a40688692809b) (w 0x169c29e40938ca6 0x8dc2fa864301aa 0x1844320875f0486 0x7bc0fb818d0c8e))) (q (q (w 0x443b9809304c6 0x195a06ac0430076 0x1a2c318864700ea 0x98c3b980430166) (w 0x34432b40758076 0xb741dd41398c86 0x25a403586e70bea 0x19440d281b9118a)) (q (w 0x191c32284590c82 0xad415983f480d7 0x38427f871b002a 0x1a2c318852f0fae) (w 0x1d044bb81ad04da 0x1d409c806b01a2 0x443b9809304c6 0x1ae06a80430076)))) (q (q (q (w 0xc7c2db80cd0a89 0x33606d8075889a 0x231445c822901b9 0x24c0598647019a) (w 0xec0088773023a 0x1942066c0d50086 0x191422c86410e4a 0x6ac1c740dd8c8e)) (q (w 0x87403f80fb0472 0x37406886310cd6 0x10c0358211019a 0xe2401d80110ee6) (w 0x14ba035c0d5023a 0x1d044bb82cb0172 0x23141c9854280ff 0x185203ac07504de))) (q (q (w 0x1fc30980750e4a 0x184430c87690c82 0x10c04980d500d6 0x4401d82630ee6) (w 0x6b416987d680d7 0x9bc24740758e82 0x1434370853f0cee 0x1d432e81170a22)) (q (w 0x161434481f70c82 0x1ac30f86b90c9a 0x10c008877304c6 0x1cfa008c0c90076) (w 0x44249406b8aca 0x1e0fe800680eb 0xc3a03fc12b0d45 0x158417d83170632))))) (q (q (q (q (w 0x1bd419d80150446 0x4442b180e101be 0xb5c42383dd0f9a 0x1a2c31886570202) (w 0x46405180b3000e 0x743b2807f03fa 0x10c01d80750712 0x4ec50380530022)) (q (w 0x10a4272401180a6 0x3c1de401d8842 0x15f406381dd07ea 0x158c07085010a62) (w 0x5ac3fd88930ad6 0x9bc36a8116801f 0x13c4013407f8c82 0x45c0c9851102c2))) (q (q (w 0x1a3205cc177034a 0x3f41fa40c7803a 0x14042be80c5001a 0x3c2b585630a2a) (w 0x7dc0b587fb0ec6 0xe243458631018e 0x23a4049876501a2 0x443b9807504c6)) (q (w 0x32450380430076 0x1b6c07f8666801b 0x18a42b580a30a2a 0x1852008c6b106fe) (w 0x7f43b8404d809a 0x223c33b86b280eb 0x196a049c56b0b5a 0x93c28f822f0cda)))) (q (q (q (w 0x9bc3b8404d809a 0x151c28a804d0c82 0x441b280750126 0x10c00683e90232) (w 0x184a026c0530076 0x8bc320854704de 0xf7c33b88b90b5a 0x134051862b0c2a)) (q (w 0xec00888e900a6 0x3408c836507d2 0x1eb40b240118086 0x1c3e681110ac6) (w 0x1dc43b288470962 0x1402188e900a6 0x44043802b07d2 0x592003c00d0232))) (q (q (w 0x4442b181170282 0x211c25886410f9a 0x29400280430eca 0x164c2ff401187d2) (w 0x694189814908d6 0x1d9432080b9132e 0x21c0fb80110ee2 0x10c08c8007014a)) (q (w 0x1e006800507d2 0x45412b811f0161 0x1e07780db000e 0x10f42d789cb0221) (w 0x1d0c1f98338801b 0x2432008c6e109e2 0x80c45084bf036e 0x137c125816303d2)))))))) (q (q (q (q (q (q (q (w 0xae1f480070076 0x13601d84df0109 0xe6c1c3877d0d3d 0x58c06182a50646) (w 0xfa4003803b09be 0x2d413e829c80eb 0x139c3a1857d0676 0x1c02185110a1a)) (q (w 0xc4c4fa834a810b 0xec3b980a30086 0x622026c007009a 0x14040f987cd01c6) (w 0x18bc32f85470a2a 0x27d42b586430caa 0x622049c0a3111e 0x38427f84f30a7e))) (q (q (w 0x25dc3fc852f0e6e 0x192c32d81f3035a 0x24c31a86a90cde 0x268c47440938146) (w 0xce417881670356 0x10c26f84f10e86 0x93a05ac00702c6 0x2d40f9822f0a86)) (q (w 0x23a43b888c50626 0x24c051811d06ca 0x10c01d8773009a 0x4b2048c091009b) (w 0xa8c20a88d9138e 0x190401d8155054a 0x136003804d0122 0x6cc00481a70105)))) (q (q (q (w 0x127c10181d3009e 0x1c44c832d0652 0x224c13e805e809f 0x11a43cb82d700ce) (w 0x10fc02789b50322 0x38406f83a50222 0xe2c2fd80d3010a 0x28c26f81710826)) (q (w 0x270434686310d16 0x1e4c462822f0c82 0x2cc06d81c910d2 0xec3b983e9140e) (w 0xca4101804d0ee2 0x13e00388990646 0x148c0c081f90341 0x139c16f838b092e))) (q (q (w 0x1c4c0338279010a 0x15403287630222 0x110c22f8083032a 0x10c2198275009e) (w 0x1a34318868b0146 0x231411786411382 0x36c0e488690f26 0x1dcc1f48a070166)) (q (w 0x80c02687710076 0x1041c3404f800e 0x12fc24381d1093e 0x80c02780d70656) (w 0x724434879309be 0x281c05980db000e 0x1dc401d877307d2 0xc4c0c18647009a))))) (q (q (q (q (w 0x7244348793118a 0x281c05980db000e 0x1dc401d877307d2 0xe7449f4041809a) (w 0x1904020804f9392 0x10602681c901b6 0x191c05a85430f95 0x231411780a30056)) (q (w 0xfa450380b30226 0x36c003803b0ee6 0xac03a86568057 0x1dcc50387710166) (w 0xec02683e90082 0x4843b8402b8eca 0x99a015c02b0eca 0x5dc3af82430102))) (q (q (w 0x19040d28509041a 0x47406d8a0712fe 0xac02980070086 0x22840dd897c8083) (w 0x1c01d8305041a 0x59a021c0410056 0x1c43bc8387036e 0x19040d2830502c6)) (q (w 0xec26f80410086 0x265a020c02b000e 0x137c06d86410602 0x27c020802b000e) (w 0x262003c0ef0056 0x1064bb802b849a 0x94c45a806900bd 0x160400a80df01c2)))) (q (q (q (w 0x4436f87f90a86 0x18c434986ef07ca 0x6b43b980af001a 0x1f941ff847c8023) (w 0x13d40208890802b 0x1a020c5470a62 0x1364e08043865e 0x13e0e4804f0625)) (q (w 0x21c1ab801111d1 0x464027804d0ee2 0x19040e4803b07de 0x2bc0734011940e) (w 0x130421984a0809b 0x193c4de85d0809f 0xdf402784c280bf 0x13e00384df041e))) (q (q (w 0xec1f7801110d2 0x27d2008c7650392 0x4406d4065815e 0x115c22240118096) (w 0x460088a068097 0x24f40d8879511b1 0x263c021406787d2 0x263c1974069834e)) (q (w 0x8bc10082eb0336 0x1c26f80670626 0x1dc41b288c50392 0x19e00880db0c82) (w 0x1c611781db11d1 0x265424381c311d1 0x8bc0388087041e 0x19c047831301ca)))))) (q (q (q (q (q (w 0x36c46287710c82 0xfa400384df0392 0xd2c08c801106ca 0x1742033c01107d2) (w 0x1a42b3407180d2 0x1904092807108b6 0x19c0e480db0ee2 0x13c40f0899480cf)) (q (w 0x121c2448537010e 0x39411781c30f52 0x1dc4320808f0626 0x137c0e480db118a) (w 0x441b283e9000e 0x46403388e9015e 0x1d9400883e90696 0x19e1f080068023))) (q (q (w 0x1a034c7c5000d 0xf8409940719332 0x9040088069000e 0x1c408e8011000e) (w 0x472008c6410022 0x1bf2033c06700b6 0x6403e4075827e 0x249c0ee83f9050a)) (q (w 0x38439b871b0676 0x14fc2a284b70772 0x8bc0ff8479092e 0x69c248401983ea) (w 0x55411e839680fb 0x1f2024c0110092 0xf4c1994081840e 0x11340d387748107)))) (q (q (q (w 0x47400386410266 0x21608e80110106 0x10e0d3898d0085 0x47400386410266) (w 0x2462c189cc811f 0x541788697025d 0x2441d483b5074a 0x1a2c31885cd06ae)) (q (w 0xc4c0058087045e 0x1dc401d8773023a 0x281c46287070eca 0x27415481790892) (w 0xe4419786fb0e4e 0x21400386410402 0x10c047811d0022 0x20c02d40858c82))) (q (q (w 0x23a2041c11d0022 0x1134040408f815e 0x20c08e86410022 0x1a4c1ab80188103) (w 0x6634586310cae 0x1dcc04383570135 0xec3b980190076 0x23c4748771118a)) (q (w 0x204042803b0ee6 0x6650380ab0eca 0xe141be84510555 0x2060088007058a) (w 0x92c197847106f9 0x47400386410022 0x83c04040838032 0x9fa040c11d000e))))) (q (q (q (q (w 0x66c389838d00b2 0xe2c23480df01c2 0x18c42e6817105ae 0x163400a822f0d16) (w 0xc4c474800d089e 0xdf41e682a70ee2 0x2314003834f070a 0x20c04780190102)) (q (w 0x47402d803b0ee6 0x1c0088374801b 0x13a006c019001a 0x3432081a7104e) (w 0x281c3b280ab0032 0xe6c0b3400d81b6 0x137c0aa870f10fa 0x19040bb811d0022))) (q (q (w 0x660128770802b 0x3606d80150019 0x1904034824100ce 0x103a006c00d000e) (w 0x1f74224819b0206 0x21842bd846508d6 0xc4c4628201012e 0xd40a180050ee2)) (q (w 0x440068365000e 0x142c05d401581b6 0x231411781f5092e 0x2bc3b88313010e) (w 0xfa400a88e90eca 0xec3b9800d06ca 0x541398006802b 0x190200ac00d0022)))) (q (q (q (w 0x54012c00d00e2 0xee0248640802b 0x340088025006a 0x144294015802a) (w 0x1c00683810fba 0x49402185d08093 0x116c320877101b6 0x10c320404f802a)) (q (w 0x54027856701b6 0xc5424383a68087 0x11a411a842b0892 0x13e20781a708d6) (w 0x7d4024822f0ba2 0x36c18988c5024a 0x1422d86410ee2 0x23a41b28015022a))) (q (q (w 0x3400880870086 0x1904024804e80b3 0x1bbc2b3822f01b6 0x16433586570d2a) (w 0x5408a8005010e 0x44021800d06ca 0x34008800704e6 0x4400680350076)) (q (w 0x79c002c0250eca 0x191c0ff8694800f 0x3633586570d26 0x57a008c00509c1) (w 0x82427480ed0456 0x1b8c259401584fe 0x11940cd842b1122 0x12ca012c48908d2))))))) (q (q (q (q (q (q (w 0x151c37088910fbe 0x112426685bd0b72 0x96244822f004a 0x2c417b872b085d) (w 0xee41fb4035800a 0xc9c48a403b85b2 0x10e42c88275030a 0x162a021c005079e)) (q (w 0x1eaa024c43105be 0x175411285f9141a 0x253438f831e809f 0x13741d483d30bea) (w 0x1662268229045a 0x12202dc3d30f55 0x16fc202836102da 0xb52024c4891172))) (q (q (w 0xb7c02e82db04ee 0x11dc13485890412 0xe841d182f10542 0x17600284370752) (w 0xc740c382db0561 0x1cd4267831107ee 0x1c6c109803b00ba 0x14cc2ae85950b6a)) (q (w 0x151406980e101be 0x2244225853f0a82 0xee11781ad086e 0x36a02ec2c10ee5) (w 0x10a033c1c9060e 0xf543c680f70336 0x21c0058401002e 0x12ac3cd8171140e)))) (q (q (q (w 0x16c00281c909c2 0x36c033831311d2 0xe6407b830280cf 0x10c21c879705ce) (w 0x10e22a844d135e 0x13c50380590859 0x754021819b034e 0x5f40bc80670fea)) (q (w 0x5c42268441060e 0x16c18981c90f36 0x10e06d81c9060e 0x1400b84ab017d) (w 0x13c475800c809f 0x7d41ab85470ee6 0x1e3c2df87170b7a 0x8bc04384890c82))) (q (q (w 0xb202dc313118a 0x941778097052a 0x7bc0fe85e3016e 0x2c1ab89ed1172) (w 0x187402780630ee6 0x8bc3208a07002e 0xb60028313118a 0x193c01d81f50091)) (q (w 0x8bc22d86bd0c6e 0x108c39b87088093 0x191c20b853f035a 0xb4024800d0d1a) (w 0x8bc02d829310d2 0x23140438a070912 0x36c02181c90626 0x180c39585ea805b))))) (q (q (q (q (w 0x100c0164043800a 0x13e3ee80ce8093 0x12606d80491189 0x3ba02dc3fd049d) (w 0x3941db406783fa 0x54c15880fb020a 0x101c25a82ed0516 0x102429985b50dc2)) (q (w 0xea418d841d056e 0xd3c29f85410a86 0x48c44685bf00b6 0x122421b83f100ce) (w 0x92033c005045e 0x82034c005102a 0x133c15b842d02b2 0x22442a085b5099a))) (q (q (w 0x860fd822f0912 0xe40c0868b07a1 0x100408782171272 0x16f4038c51509ea) (w 0x112420684cd029a 0x10dc0128469069e 0x66c0fd822f0912 0x5742394025800a)) (q (w 0xadc0c5851702b6 0x16742de84cd099e 0x8401282ed00e2 0x19c1178489086e) (w 0x7ec01680490626 0x143954021810e 0x56c14f8498804b 0x85425a82ed020a)))) (q (q (q (w 0x14cc37080690802 0x150c1d482b70a1a 0x16fc02d831b0a7e 0x940108123111a) (w 0x1224189822f00ce 0x36c024802d010e 0x18740f540218ee2 0x178a016c0050182)) (q (w 0x7bc0fe802d016e 0x274057805c805b 0x17609b81ec8093 0x1eea00ac0570029) (w 0x15e002844d0522 0x15a033c07d0c81 0x8144a84057851a 0x1eaa034c00501d6))) (q (q (w 0x1bba037c0db00de 0xbe2038c1f511d6 0x161c24385470f12 0x16dc16b88b50dce) (w 0x1bc3b9835700e2 0x1be06d8a07089a 0x151c31680150b8d 0x107c05780a9015a)) (q (w 0x1b9c3f287e70b0e 0xd5c2db82d7116a 0x84003806e802b 0x227414d803e80df) (w 0x1134102806905d2 0x8403780db007f 0x15a034c8c5010e 0x10d202bc109017a)))))) (q (q (q (q (q (w 0xd5c00a806f81a6 0x93c02b8773011e 0x81c503807d00b2 0x1c4226803f0c82) (w 0xc4c04380db000e 0x2314002802100d2 0x1402e8016802b 0x14b42a0800c80af)) (q (w 0x1904117810900ae 0x39416480870042 0x131c14983130696 0xb400b400d802a) (w 0x11e41ab864700d6 0xa4c164800d0ee6 0x1904043822f0042 0xd2c0728015098e))) (q (q (w 0x362006c0050626 0x10ec0178043004a 0x1ec0008527035e 0x85c0ad80790072) (w 0x14fc0098533008e 0x1c4446860d0a16 0x3940068a0703ce 0x36c04384370696)) (q (w 0xc4c00a822f0042 0x157c1aa4001800a 0x158c38d8867116a 0x108429f85450916) (w 0x1734419888d0e72 0x2c346868b005a 0xa4031805d0ee6 0xe2411780170c3a)))) (q (q (q (w 0x125a005c005140e 0x1dcc047835700de 0x2c038888d057e 0x4043822f140e) (w 0x140108313002a 0x1bd42f1400b8c82 0x51c1d0893905e2 0x10043c380250792)) (q (w 0x23c24b811101a6 0x14fc3b9850d0ac6 0x79c038888d057e 0xc4c00a822f010e) (w 0x1400580210002 0x1f1c16840018ee2 0x2e0028109017a 0x360008129140d))) (q (q (w 0x46c01a845b0085 0x6000800d0242 0x1dc2006c8f70c81 0x1446340018002) (w 0xbf41b488068027 0xdcc4444015800a 0x11343fa8796802f 0xa600283d68043)) (q (w 0x1a4a016c14f0c35 0x9943c1403584f6 0x1acc01cc48903ee 0x41a02bc6b10bce) (w 0x10940bf40598f8a 0xb3c1d485350d2a 0x11ec15c834f0a1e 0x2bc03286fd067a))))) (q (q (q (q (w 0x140d680e505ea 0x18e1d9809480bb 0x4f2032c0a70d6d 0x34c029804900b2) (w 0x10043e280ee8093 0x512034c0a100b3 0xe4043806b841a 0x10040108059118a)) (q (w 0x1be0e48069034a 0x15a03cc2470831 0x41c3e2807900d6 0x21a02bc0e500d2) (w 0x1e410688c50072 0x1bc200805910de 0xe606d806900ae 0x1a2c318801d001d))) (q (q (w 0xd640fb80d10d1a 0x4243b98059010e 0xe4270804907ae 0x2312007c00501ca) (w 0x843cb828f07b6 0x760e488691272 0x69400e87f301dd 0x7644a875f0452)) (q (w 0x52c1fb80331299 0x178c12288c50f8a 0x234183868b0c62 0x7bc130801d0392) (w 0x14cc27885b31242 0x5c40b082190a6e 0x43c02a8195032e 0x284279871b0ee6)))) (q (q (q (w 0x6b404581d9015e 0x7600781a501b6 0x11a41cf894f0a11 0xcdc16b83a905e2) (w 0x21c1ab88b5139a 0xf5c00281a500a6 0x1427081090ee6 0x22d44e882928043)) (q (w 0x841a5808700ea 0x14342be85110e86 0x138408487731032 0x36c007801d07ae) (w 0xe2a007c005034a 0x14c474401d82e2 0x27c5038641001e 0x2c3b9400f8626))) (q (q (w 0x3c029809d011e 0x14c01788e88017 0x1bdc2004021805a 0x23a2019c00f01a6) (w 0x19040d280330116 0x3c02983130042 0x206c114801c8043 0xf2437b829904be)) (q (w 0x14200ec0050292 0xdc01a84b90842 0xd6043868d0bc6 0x13f401389850715) (w 0x190401a845b0bd6 0x14443a184f10dc2 0x42a013c087021a 0x171c32786470c1e))))))))) (q (q (q (q (q (q (w 0x743de8151004e 0xf5c3b9803f118a 0xcc32081a5057e 0xb4010800b0626) (w 0x2e002800f00a6 0xdc41f3820b0195 0xbc1d6872b068e 0x22a00ec005013a)) (q (w 0xdc4083840d0576 0x74189814f0e56 0x3c00581c9060e 0x3941364021800a) (w 0x52411d834b010e 0xd8c301402d800a 0xb4133845b118a 0x3c00e802101de))) (q (q (w 0x2c0e4830700a6 0xd2a00ec313035a 0x743b9800f00ba 0xc4c00581c9060e) (w 0x9a00ec05311d2 0x2bc3de814f0292 0x42401f8773118a 0x3940d284e107ae)) (q (w 0x3c189834b0c82 0x23a4002801d0016 0x1d9406d809f00a6 0x1a4c12289cc8017) (w 0x760028406801f 0x8ea010c00512a1 0x24f43204005800a 0xb63928640804f)))) (q (q (q (w 0x1902019c5730c81 0x8c32040358436 0xde33a86408047 0x1d9201cc0030ee5) (w 0x178a000c00b0002 0x155a012c5fb004a 0x61c22184cd0d8e 0x1bf43968046807f)) (q (w 0x14fc2d984108093 0x14e29c85330e36 0x156114849d05f1 0x15e3cd81710426) (w 0x221c444801504e9 0x22543b940158946 0x9c4279806700be 0x15c24d845b0a72))) (q (q (w 0x166434844d0f26 0x84c0b8803f07a1 0x224201ec437007a 0x14fc457804d0a06) (w 0x14dc29984f309e2 0x16f401e403f8a72 0x1a2c2f1804106fa 0x724434843703aa)) (q (w 0x7c40f7822f035a 0xac01d403d8e76 0x56401e845b0d7a 0x8bc21b803f0426) (w 0x1dcc057873b0306 0x1644628869002a 0x1d940ea81c9035a 0x2c1898a070ee2))))) (q (q (q (q (w 0x5600580ab0002 0x14a015c00b0ee1 0x124023808d0f22 0xd2c14988c501ca) (w 0x6b40158a070eca 0xc1c00084af0626 0x2c05581c9002a 0x66c02a82508017)) (q (w 0x126c29985910a7e 0x56434844d00ae 0xee0f980a50e75 0x2e000800b0051) (w 0x22200ac015060d 0x118c29f87370a66 0xc9c0f784bd049e 0x12ec01082e300ee))) (q (q (w 0xdbc00b81310b32 0x116c01240178946 0x2bc1b140218086 0x1dcc01d80210eca) (w 0x54462822f002e 0x40158313035a 0x401481c90016 0x18c00280e8802b)) (q (w 0x23141a581ad05ea 0xe40e483070626 0x2c00a81150786 0x36c00080290002) (w 0x6000801311d2 0x2002c1bd0021 0x554000400b90fa 0x5611f80008027)))) (q (q (q (w 0x200bc23d0001 0x3d40004021924a 0xae0798000804b 0x201cc0f10001) (w 0x89c000403b8442 0xfe3f18000807b 0x2020c0730001 0xa0c0004027804e)) (q (w 0x11e49780008087 0x2024c1b10001 0x1cbc000404d9386 0x1563b5800080a7) (w 0x2016c02d0001 0x49c0004057843e 0xce019800080b3 0x201ac0350001))) (q (q (w 0x5a4000405d869a 0x8e011800080bf 0x201bc0370001 0x67c0004063833a) (w 0x1a603f800080cf 0x36a000c0190001 0x122402d40198042 0x21c462877100e2)) (q (w 0x23143b880e90466 0x18c01c804d0612 0x72402b80590892 0x206430a405b8032) (w 0x151c28a82510c8a 0x1d44034867080d7 0x161c4df864d0c3e 0x5415f877300d6)))))) (q (q (q (q (q (w 0xd40cd83090d36 0xf411480d30072 0x6402d80130076 0xe4031401581b6) (w 0x12a01ac02d026a 0x45401a806504ae 0x1b540334015802a 0xcec018859704a2)) (q (w 0xd3c474837d04c6 0xfc023856b098a 0x843b9822900d6 0x1dc413580e88063) (w 0x13141a788c5140e 0xc4023803b038a 0xe4026819b0612 0x164363806301a6))) (q (q (w 0x842c687b1006a 0x5400887a3112a 0x12402a401581b6 0x8c28281e48063) (w 0xac02480470012 0xc60108031004a 0x9a00ac01501b6 0x10401340358f2a)) (q (w 0x34c0314027806a 0xaf402a403d821a 0xcc0e4819906f6 0x84008879b089a) (w 0x9e0e480268067 0xfe01083090d1d 0x13cc2be8001001d 0xd0c3b980670a1a)))) (q (q (q (w 0xfc4748033004e 0xa450380150eca 0x17a000c015004e 0x18400683e300a6) (w 0xb400081350e0e 0x36c00a8021004e 0x1c00a80268003 0x2a000c0db0002)) (q (w 0x9c06d40078032 0x6f41b3801c8017 0xe6400886c708c2 0x42238057009a) (w 0x6400380db0392 0xfec3b8400d8016 0xbc01e850d0a7e 0x56010868e801f))) (q (q (w 0x118400e88f100d9 0xe422380570732 0x13434d83090b1a 0x7c02140198042) (w 0x125c322401b8036 0x176a007c18d001e 0x1844314859700a2 0x13c2b58263001e)) (q (w 0x734114801b00d6 0x664004803b0046 0x66c1848019008e 0x94015804d0b1a) (w 0x1dcc010800701a6 0x3400080110212 0x3e402280368013 0x5401d869b002e))))) (q (q (w 0x4400480350332 0x36c00680070042 0xe402e855a8013 0x24001800500c6) (w 0x172001c0270042 0x4c01d40058042 0xc002855b002e 0xe06d80090042)) (q (w 0x4003801901b5 0xc014800b0392 0x443d280348003 0x36c00080630062) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h90 h95 h97 h103 h115 h119 h120 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2439738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1423 90),Z2466,Z3952⟩,⟨(R u65 Z443 65),(R (R (R Z1795 u97 97) u103 103) u115 115),(R Z2961 u125 125),(R Z4091 u115 115)⟩,⟨Z694,Z2096,Z3439,Z694⟩,⟨(R u18 Z1077 18),Z2267,Z3760,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1495 u95 95) u125 125),(R u55 Z2600 55),(R Z3973 u79 79)⟩,⟨Z518,Z1852,(R u127 Z3045 127),Z4121⟩,⟨Z783,(R u34 Z2137 34),Z3525,Z783⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z2325 u125 125),Z3854,(R (R Z1205 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z1536,(R (R Z2747 u119 119) u125 125),(R (R Z4028 u23 23) u115 115)⟩,⟨(R Z560 u79 79),(R u98 Z1942 98),(R Z3120 u128 128),(R Z4155 u115 115)⟩,⟨Z815,Z2203,Z3615,Z815⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2355,Z3895,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z329,(R (R Z1657 u95 95) u128 128),(R u120 Z2901 120),(R Z4059 u115 115)⟩,⟨Z632,Z2029,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z632⟩,⟨Z917,Z2240,Z3706,Z917⟩,⟨Z1382,Z2375,Z3925,Z1382⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1430,(R Z2484 u128 128),Z3959⟩,⟨(R u65 Z450 65),(R u34 Z1812 34),Z2966,(R Z4105 u103 103)⟩,⟨Z723,Z2103,Z3456,Z723⟩,⟨(R u18 Z1087 18),Z2276,Z3773,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R u55 Z2613 55),(R Z3979 u79 79)⟩,⟨Z525,Z1898,(R u127 Z3057 127),Z4125⟩,⟨Z787,(R u98 Z2154 98),Z3572,Z787⟩,⟨(R u120 Z1228 120),Z2329,Z3861,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1545 90),Z2753,Z4039⟩,⟨Z598,(R u55 Z1961 55),Z3196,Z4160⟩,⟨Z819,Z2219,Z3620,Z819⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2359,Z3902,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z363,(R u34 (R u1 Z1669 1) 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4064⟩,⟨Z650,(R u120 Z2054 120),Z3323,Z650⟩,⟨(R u18 Z981 18),Z2252,Z3722,(R u18 Z981 18)⟩,⟨(R Z1390 u95 95),(R u127 Z2411 127),Z3931,(R Z1390 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1447,Z2499,(R Z3964 u79 79)⟩,⟨Z472,(R u98 Z1828 98),Z2994,(R Z4111 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R Z2114 u97 97),Z3463,(R (R Z749 u31 31) u47 47)⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3817,Z1156⟩⟩,⟨⟨Z194,Z1510,(R Z2670 u56 56),(R Z3993 u103 103)⟩,⟨Z533,(R u34 Z1911 34),Z3087,Z4131⟩,⟨Z791,(R u98 Z2161 98),Z3579,Z791⟩,⟨(R u90 Z1262 90),Z2333,Z3868,(R u90 Z1262 90)⟩⟩,⟨⟨Z262,(R (R Z1630 u31 31) u64 64),Z2787,Z4045⟩,⟨Z617,(R u55 Z1974 55),(R (R Z3201 u61 61) u64 64),Z4167⟩,⟨Z823,Z2224,Z3639,Z823⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2364,(R Z3912 u115 115),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z4070⟩,⟨Z654,Z2064,Z3333,Z654⟩,⟨Z1023,Z2256,Z3735,Z1023⟩,⟨Z1399,Z2435,Z3939,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R (R Z3969 u79 79) u103 103)⟩,⟨Z498,(R u98 Z1838 98),(R u90 Z3001 90),Z4115⟩,⟨Z779,(R u34 Z2125 34),Z3491,Z779⟩,⟨(R (R Z1181 u95 95) u119 119),Z2311,Z3837,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),Z1529,(R u55 Z2704 55),Z4011⟩,⟨Z547,(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64),Z4139⟩,⟨Z795,(R (R Z2193 u47 47) u59 59),Z3595,Z795⟩,⟨Z1273,Z2343,Z3876,Z1273⟩⟩,⟨⟨Z305,(R Z1653 u95 95),(R u63 (R u55 Z2820 55) 63),Z4054⟩,⟨Z625,Z2013,(R (R Z3225 u125 125) u128 128),Z625⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3661,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2369,Z3918,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),Z1754,Z2940,Z4077⟩,⟨(R Z666 u79 79),Z2088,Z3385,(R Z666 u79 79)⟩,⟨Z1065,Z2261,Z3745,Z1065⟩,⟨Z1411,(R (R Z2460 u47 47) u64 64),Z3946,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1424 90),Z2468,(R Z3955 u115 115)⟩,⟨(R u65 Z446 65),Z1799,(R Z2963 u125 125),Z4097⟩,⟨Z695,Z2097,Z3445,Z695⟩,⟨(R u18 Z1081 18),Z2268,Z3762,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),(R u55 Z2601 55),(R (R Z3975 u79 79) u115 115)⟩,⟨Z519,Z1866,(R u127 Z3050 127),Z4122⟩,⟨Z784,(R u98 Z2145 98),Z3550,Z784⟩,⟨Z1216,(R Z2326 u125 125),Z3858,Z1216⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1538 90),(R (R Z2748 u119 119) u125 125),Z4034⟩,⟨Z565,(R u98 Z1943 98),(R Z3122 u128 128),(R Z4156 u115 115)⟩,⟨Z816,Z2209,Z3616,Z816⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2356,Z3896,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1663 1) 34),(R u120 Z2904 120),Z4060⟩,⟨Z633,(R u120 Z2051 120),Z3317,Z633⟩,⟨Z960,Z2242,Z3716,Z960⟩,⟨Z1387,Z2376,(R Z3928 u103 103),Z1387⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1432 90),(R Z2485 u128 128),Z3960⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),Z2977,(R Z4106 u103 103)⟩,⟨(R Z746 u47 47),Z2106,Z3458,(R Z746 u47 47)⟩,⟨(R u18 Z1089 18),(R (R Z2297 u47 47) u61 61),Z3799,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1502,Z2647,(R Z3980 u79 79)⟩,⟨Z529,(R (R Z1900 u97 97) u103 103),(R u127 Z3063 127),(R Z4127 u115 115)⟩,⟨Z788,(R u98 Z2157 98),Z3574,Z788⟩,⟨Z1235,Z2330,Z3863,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1606,(R Z2776 u56 56),Z4040⟩,⟨Z612,(R u55 Z1964 55),(R (R Z3198 u61 61) u64 64),Z4161⟩,⟨Z820,Z2221,Z3632,Z820⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2361,Z3903,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z369,(R u34 Z1719 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4067 u103 103)⟩,⟨Z651,(R u120 Z2056 120),Z3325,Z651⟩,⟨(R u18 Z982 18),Z2253,Z3724,(R u18 Z982 18)⟩,⟨(R Z1392 u95 95),(R u127 Z2414 127),(R Z3934 u115 115),(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1469 u31 31) u61 61),Z2511,(R Z3965 u79 79)⟩,⟨(R (R Z484 u2 2) u26 26),(R u98 Z1829 98),(R u90 Z2995 90),(R Z4112 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2115 u97 97),Z3465,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2303,Z3823,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z195 1),Z1516,(R u120 Z2690 120),Z3995⟩,⟨Z541,(R u34 Z1916 34),(R (R Z3092 u59 59) u64 64),Z4132⟩,⟨Z792,Z2166,Z3589,Z792⟩,⟨(R u90 Z1264 90),Z2339,Z3873,(R u90 Z1264 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1631 u31 31) u64 64),(R u120 Z2793 120),Z4048⟩,⟨Z618,(R u55 Z1977 55),Z3220,Z618⟩,⟨(R Z824 u79 79),Z2227,Z3641,(R Z824 u79 79)⟩,⟨(R u90 Z1337 90),Z2365,Z3913,(R u90 Z1337 90)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R Z4073 u115 115)⟩,⟨Z663,Z2070,Z3337,Z663⟩,⟨(R Z1046 u23 23),Z2257,Z3737,(R Z1046 u23 23)⟩,⟨Z1400,Z2446,(R Z3940 u79 79),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1481,(R u34 (R u18 Z2557 18) 34),(R Z3970 u79 79)⟩,⟨(R u90 Z504 90),(R u98 Z1839 98),Z3003,Z4116⟩,⟨Z780,(R u34 Z2128 34),Z3495,Z780⟩,⟨Z1182,Z2315,Z3840,Z1182⟩⟩,⟨⟨(R u1 Z207 1),Z1530,Z2706,(R Z4019 u23 23)⟩,⟨Z548,(R u98 Z1932 98),Z3111,Z4140⟩,⟨Z796,(R (R Z2195 u47 47) u59 59),Z3596,Z796⟩,⟨Z1274,Z2344,Z3878,Z1274⟩⟩,⟨⟨Z309,(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2823 55) 63),Z4055⟩,⟨Z627,Z2016,(R (R Z3226 u125 125) u128 128),Z627⟩,⟨(R u18 (R u1 Z838 1) 18),Z2232,Z3670,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2370,(R Z3919 u79 79),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1763,Z2953,Z4078⟩,⟨Z671,Z2089,Z3417,Z671⟩,⟨Z1069,Z2262,Z3756,Z1069⟩,⟨Z1412,Z2462,(R Z3949 u103 103),Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,Z2470,Z3956⟩,⟨(R u65 Z447 65),(R u34 Z1800 34),(R Z2964 u125 125),(R Z4103 u103 103)⟩,⟨Z719,Z2100,Z3451,Z719⟩,⟨(R u18 Z1082 18),Z2269,Z3763,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),Z2604,(R Z3976 u79 79)⟩,⟨Z522,Z1875,(R u127 Z3051 127),Z4123⟩,⟨Z785,(R u98 Z2148 98),Z3553,Z785⟩,⟨(R u120 Z1217 120),(R Z2327 u125 125),Z3859,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1539 90),(R (R Z2750 u119 119) u125 125),Z4035⟩,⟨Z588,(R u98 Z1944 98),(R Z3123 u128 128),(R Z4157 u115 115)⟩,⟨Z817,Z2217,Z3618,Z817⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2357,(R Z3897 u79 79),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 (R u1 Z1666 1) 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4062⟩,⟨Z634,Z2052,Z3318,Z634⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z2247,Z3718,(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R Z1388 u95 95),Z2377,Z3929,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u90 Z1433 90),(R Z2486 u128 128),(R Z3961 u79 79)⟩,⟨Z459,(R u98 Z1826 98),(R Z2989 u26 26),(R (R Z4108 u103 103) u115 115)⟩,⟨(R (R Z747 u31 31) u47 47),Z2109,Z3460,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R Z2299 u47 47) u61 61),Z3813,(R u18 Z1094 18)⟩⟩,⟨⟨Z176,Z1503,Z2655,Z3983⟩,⟨Z530,(R u34 Z1906 34),(R Z3068 u115 115),Z4128⟩,⟨Z789,(R u98 Z2158 98),Z3575,Z789⟩,⟨Z1248,Z2331,Z3864,Z1248⟩⟩,⟨⟨(R u65 Z238 65),Z1617,(R u120 Z2781 120),Z4041⟩,⟨Z614,(R u55 Z1968 55),(R (R Z3199 u61 61) u64 64),Z4165⟩,⟨Z821,Z2222,Z3633,Z821⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2362,(R Z3906 u103 103),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z372,(R u34 (R Z1729 u2 2) 34),Z2912,Z4068⟩,⟨Z652,(R u120 Z2057 120),Z3327,Z652⟩,⟨(R u18 Z983 18),Z2254,Z3726,(R u18 Z983 18)⟩,⟨(R Z1393 u95 95),(R u127 Z2420 127),Z3935,(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1470 u31 31) u61 61),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R Z3966 u79 79)⟩,⟨(R u90 Z495 90),(R u98 Z1836 98),Z2997,(R Z4113 u103 103)⟩,⟨Z777,(R Z2116 u97 97),Z3467,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),Z2306,Z3833,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z200 1),Z1520,(R (R (R Z2697 u84 84) u114 114) u115 115),Z3997⟩,⟨Z542,(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64),(R Z4135 u115 115)⟩,⟨Z793,Z2170,Z3591,Z793⟩,⟨(R u90 Z1265 90),Z2341,Z3874,(R u90 Z1265 90)⟩⟩,⟨⟨Z300,Z1644,(R (R Z2804 u86 86) u114 114),Z4050⟩,⟨Z621,(R Z1980 u47 47),Z3223,Z621⟩,⟨(R Z827 u79 79),Z2228,Z3642,(R Z827 u79 79)⟩,⟨Z1341,Z2367,Z3916,Z1341⟩⟩,⟨⟨(R u1 Z415 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z4074⟩,⟨Z664,Z2076,Z3339,Z664⟩,⟨Z1063,Z2258,Z3739,Z1063⟩,⟨Z1401,(R (R Z2458 u47 47) u64 64),Z3944,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1490,(R u34 (R u18 Z2560 18) 34),(R Z3971 u79 79)⟩,⟨Z512,(R u98 Z1840 98),(R u90 Z3004 90),(R Z4118 u115 115)⟩,⟨Z781,(R u34 Z2131 34),Z3496,Z781⟩,⟨Z1196,Z2317,Z3841,Z1196⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1532 90),Z2733,(R (R Z4022 u23 23) u103 103)⟩,⟨Z554,(R u98 Z1936 98),(R Z3118 u128 128),(R Z4141 u115 115)⟩,⟨Z797,(R (R Z2196 u47 47) u59 59),Z3613,Z797⟩,⟨Z1280,Z2345,Z3879,Z1280⟩⟩,⟨⟨Z318,(R (R Z1655 u95 95) u128 128),(R u120 Z2897 120),Z4056⟩,⟨Z628,Z2020,(R (R Z3227 u125 125) u128 128),Z628⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3680,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2371,Z3923,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),Z1766,(R Z2959 u125 125),(R Z4079 u103 103)⟩,⟨Z678,Z2091,Z3427,Z678⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3758,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1413,Z2463,Z3950,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1427,(R Z2482 u128 128),Z3958⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),Z2965,(R Z4104 u103 103)⟩,⟨Z720,Z2102,Z3452,Z720⟩,⟨(R u18 Z1083 18),Z2271,Z3764,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1499 u95 95) u125 125),(R u55 Z2606 55),(R Z3978 u79 79)⟩,⟨Z524,Z1886,(R u127 Z3056 127),Z4124⟩,⟨Z786,(R u98 Z2151 98),Z3559,Z786⟩,⟨(R u120 Z1218 120),(R Z2328 u125 125),Z3860,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1542,(R (R Z2752 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨Z590,(R u98 Z1948 98),Z3177,Z4159⟩,⟨Z818,Z2218,Z3619,Z818⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2358,Z3901,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4063⟩,⟨Z643,(R u120 Z2053 120),Z3321,Z643⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2250,Z3719,(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨(R Z1389 u95 95),Z2380,Z3930,(R Z1389 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1436 90),(R Z2487 u128 128),(R (R Z3963 u23 23) u79 79)⟩,⟨Z460,(R u98 Z1827 98),Z2992,(R Z4109 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z2112 u97 97),Z3462,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1095 18),(R (R Z2300 u47 47) u61 61),Z3816,(R u18 Z1095 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1504,Z2656,Z3985⟩,⟨Z531,(R u34 Z1910 34),Z3071,Z4130⟩,⟨Z790,(R u98 Z2160 98),Z3578,Z790⟩,⟨(R Z1259 u26 26),Z2332,Z3866,(R Z1259 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1629 u31 31) u64 64),(R u120 Z2782 120),(R Z4044 u115 115)⟩,⟨Z615,(R u55 Z1970 55),(R (R Z3200 u61 61) u64 64),Z4166⟩,⟨Z822,Z2223,Z3635,Z822⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2363,Z3909,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z406,(R u98 Z1735 98),Z2922,Z4069⟩,⟨Z653,(R Z2059 u103 103),Z3328,Z653⟩,⟨(R u18 Z985 18),Z2255,Z3733,(R u18 Z985 18)⟩,⟨Z1394,(R (R Z2430 u79 79) u103 103),Z3938,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1471 u31 31) u61 61),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R Z3967 u79 79)⟩,⟨(R u90 Z497 90),(R u98 Z1837 98),(R u90 Z2998 90),Z4114⟩,⟨Z778,(R u34 Z2122 34),Z3488,Z778⟩,⟨(R (R Z1180 u95 95) u119 119),Z2309,Z3835,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1527 90),Z2700,(R Z4005 u115 115)⟩,⟨Z546,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64),Z4136⟩,⟨Z794,(R (R Z2191 u47 47) u59 59),Z3593,Z794⟩,⟨(R u90 Z1268 90),Z2342,Z3875,(R u90 Z1268 90)⟩⟩,⟨⟨Z302,Z1646,(R u63 (R u55 Z2817 55) 63),(R Z4053 u103 103)⟩,⟨Z622,Z2011,(R (R Z3224 u125 125) u128 128),Z622⟩,⟨(R Z828 u79 79),Z2229,Z3651,(R Z828 u79 79)⟩,⟨Z1344,Z2368,Z3917,Z1344⟩⟩,⟨⟨(R u1 Z417 1),Z1753,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨(R Z665 u79 79),Z2080,Z3355,(R Z665 u79 79)⟩,⟨Z1064,Z2259,Z3741,Z1064⟩,⟨Z1404,(R (R Z2459 u47 47) u64 64),Z3945,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3972 u79 79)⟩,⟨Z513,(R u98 Z1841 98),(R u90 Z3007 90),Z4119⟩,⟨Z782,(R u34 Z2135 34),Z3521,Z782⟩,⟨Z1199,(R Z2323 u125 125),Z3848,Z1199⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1533 90),Z2736,(R Z4024 u23 23)⟩,⟨Z558,(R u98 Z1937 98),(R Z3119 u128 128),(R Z4153 u115 115)⟩,⟨Z814,Z2197,Z3614,Z814⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2351,Z3881,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1656 u95 95) u128 128),(R u120 Z2898 120),Z4057⟩,⟨Z630,Z2026,(R u127 Z3258 127),Z630⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2235,Z3697,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2374,Z3924,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),Z1769,(R Z2960 u125 125),Z4081⟩,⟨Z692,Z2093,Z3437,Z692⟩,⟨(R (R Z1074 u81 81) u86 86),Z2266,Z3759,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1421 90),Z2465,Z3951,(R u90 Z1421 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

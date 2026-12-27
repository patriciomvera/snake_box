import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2071452 : Store4 := (node (node (node (node (node (lf 90119) (lf 138551351550138) (lf 139104597410012) (lf 16241279062)) (node (lf 14161436819) (lf 15906513101) (lf 3424585) (lf 14161436819)) (node (lf 1318945) (lf 68725718605853) (lf 3383707) (lf 1318945)) (node (lf 11215908654132547092496) (lf 68727060930605) (lf 15435874339) (lf 11215908654132547092496))) (node (node (lf 11208351879) (lf 106115288670369) (lf 1056833) (lf 16241279077)) (node (lf 10268893319) (lf 5436465169) (lf 3440987) (lf 10268893319)) (node (lf 106113677893777) (lf 1053968771944571042) (lf 126453501706256) (lf 106113677893777)) (node (lf 31339772796951) (lf 62129722695729) (lf 15369420854) (lf 31339772796951))) (node (node (lf 11476770955) (lf 1630279) (lf 3522841) (lf 11476770955)) (node (lf 7969822190145161560200) (lf 7852433491) (lf 3424615) (lf 7969822190145161560200)) (node (lf 15503646887) (lf 13208364209366475784230) (lf 136349643374616) (lf 15503646887)) (node (lf 66524279119897) (lf 1666395090623021106) (lf 131953878499386) (lf 66524279119897))) (node (node (lf 26939175854093) (lf 14564270217) (lf 3522871) (lf 26939175854093)) (node (lf 33537051025429) (lf 66526426882073) (lf 3424627) (lf 33537051025429)) (node (lf 1053944578863022218) (lf 1117020816129425608) (lf 138548935098396) (lf 1053944578863022218)) (node (lf 102816351084699) (lf 139104933028083) (lf 16107044931) (lf 102816351084699)))) (node (node (node (lf 1138823) (lf 4362592311) (lf 1056879) (lf 1876058)) (node (lf 46731190542357) (lf 43435743043599) (lf 3408207) (lf 46731190542357)) (node (lf 2214830097) (lf 105181121517887267174711324) (lf 3506559) (lf 2214830097)) (node (lf 1466419) (lf 1135037413930598604) (lf 16107044899) (lf 1466419))) (node (node (lf 7305658333200028598407) (lf 106115489988768) (lf 3227907) (lf 128658296356966)) (node (lf 819738705199775878) (lf 7583965201) (lf 3244381) (lf 819738705199775878)) (node (lf 417827) (lf 860261) (lf 85772107743256) (lf 417827)) (node (lf 11437260579116744491030) (lf 111225898279995991998988336) (lf 133053121708086) (lf 11437260579116744491030))) (node (node (lf 13624369291) (lf 56630687948871) (lf 3178789) (lf 13624369291)) (node (lf 50029725442059) (lf 14564368533) (lf 3359083) (lf 50029725442059)) (node (lf 3825541159) (lf 127008761233574) (lf 100066027552796) (lf 3825541159)) (node (lf 106115288719513) (lf 1099011914909499570) (lf 12885606464) (lf 106115288719513))) (node (node (lf 1204243) (lf 43435877294091) (lf 3277119) (lf 1204243)) (node (lf 85837127663781805736230924) (lf 136354006204616) (lf 3252619) (lf 85837127663781805736230924)) (node (lf 7315267629) (lf 13355938164705535475754) (lf 12483584058) (lf 7315267629)) (node (lf 102816283967642) (lf 66528306077753) (lf 15435874382) (lf 102816283967642)))) (node (node (node (lf 1335435) (lf 35738222010401) (lf 8658067577) (lf 16643981402)) (node (lf 30238247673875) (lf 12322920481182758518798) (lf 3359063) (lf 30238247673875)) (node (lf 4362346513) (lf 1585337443753328672) (lf 10939924496) (lf 4362346513)) (node (lf 133603213631667) (lf 7584211023) (lf 16912769148) (lf 133603213631667))) (node (node (lf 84122371432583) (lf 680003) (lf 3350935) (lf 138553901154406)) (node (lf 84628054252200188107210772) (lf 63227757764691) (lf 3440993) (lf 84628054252200188107210772)) (node (lf 1466531) (lf 1908965) (lf 105563317338136) (lf 1466531)) (node (lf 101167352135846) (lf 132506990543024) (lf 12482797626) (lf 101167352135846))) (node (node (lf 1171471) (lf 15436677319) (lf 3211559) (lf 1171471)) (node (lf 10537361555) (lf 1540279456911474710) (lf 3285391) (lf 10537361555)) (node (lf 7046897705) (lf 62129454243881) (lf 10469687324) (lf 7046897705)) (node (lf 136351858475160) (lf 66528306159701) (lf 126456722931776) (lf 136351858475160))) (node (node (lf 5570256915) (lf 13691871370) (lf 3506497) (lf 5570256915)) (node (lf 1319067) (lf 1558296054712647706) (lf 3187075) (lf 1319067)) (node (lf 11879637135) (lf 129758144512170) (lf 639011) (lf 11879637135)) (node (lf 68723839311925) (lf 136905574121688) (lf 16643981390) (lf 68723839311925)))) (node (node (node (lf 1543626759) (lf 96718788228420168508112928) (lf 8658034801) (lf 15704342629)) (node (lf 47832447000599) (lf 62127843434573) (lf 3490135) (lf 47832447000599)) (node (lf 10805780625) (lf 1859683) (lf 9664315408) (lf 10805780625)) (node (lf 1089971177395601554) (lf 1974385) (lf 12214452278) (lf 1089971177395601554))) (node (node (lf 2885804043) (lf 1679561) (lf 3547567) (lf 2885804043)) (node (lf 101715631349897) (lf 50033618214931) (lf 3539297) (lf 101715631349897)) (node (lf 1867938) (lf 61029808365639) (lf 15369175064) (lf 1867938)) (node (lf 1515577) (lf 64329148424243) (lf 12483076154) (lf 1515577))) (node (node (lf 9731956871) (lf 99135754527527676485877768) (lf 3162419) (lf 9731956871)) (node (lf 12550627475) (lf 5973401685) (lf 3482023) (lf 12550627475)) (node (lf 12550758539) (lf 108807456308923179341512744) (lf 128653330300956) (lf 12550758539)) (node (lf 11584834534455804051482) (lf 68727597867061) (lf 136352327729216) (lf 11584834534455804051482))) (node (node (lf 12013723795) (lf 7315529805) (lf 3195205) (lf 12013723795)) (node (lf 10403111055) (lf 6241869909) (lf 3416479) (lf 10403111055)) (node (lf 11812520078) (lf 68727060930667) (lf 737315) (lf 11812520078)) (node (lf 106115557187741) (lf 14020102025498824900700) (lf 1876054) (lf 106115557187741))))) (node (node (node (node (lf 286727) (lf 138551150198940) (lf 139104597409980) (lf 16643981398)) (node (lf 7748434236364146507923) (lf 61028331806795) (lf 3440973) (lf 7748434236364146507923)) (node (lf 18143888220177) (lf 6241820701) (lf 3408255) (lf 18143888220177)) (node (lf 12953460881) (lf 68726792233005) (lf 15436374118) (lf 12953460881))) (node (node (lf 13355835527) (lf 869298094524989600) (lf 3162371) (lf 16242221170)) (node (lf 12282175639) (lf 62127843434513) (lf 3473755) (lf 12282175639)) (node (lf 1335331) (lf 1089997568963535010) (lf 128652524994576) (lf 1335331)) (node (lf 34638307581975) (lf 62129454063665) (lf 126456051843126) (lf 34638307581975))) (node (node (lf 10403045515) (lf 47834058006599) (lf 3244315) (lf 10403045515)) (node (lf 1269787) (lf 14564368595) (lf 3457383) (lf 1269787)) (node (lf 15503515783) (lf 127558852821190) (lf 138548666662936) (lf 15503515783)) (node (lf 66524816023577) (lf 134156727894226) (lf 133053390143546) (lf 66524816023577))) (node (node (lf 82209907429036952849072136) (lf 1663051) (lf 3211577) (lf 82209907429036952849072136)) (node (lf 85835946946058649289785356) (lf 8120901705) (lf 3506547) (lf 85835946946058649289785356)) (node (lf 4094009387) (lf 1117024664621449416) (lf 12214255651) (lf 4094009387)) (node (lf 103366643826858) (lf 1135043461982863588) (lf 704590) (lf 103366643826858)))) (node (node (node (lf 1204359) (lf 4228341815) (lf 1056831) (lf 15435874394)) (node (lf 86321931657363) (lf 61028197556239) (lf 3440975) (lf 86321931657363)) (node (lf 4362346525) (lf 121510263619740) (lf 3539327) (lf 4362346525)) (node (lf 63225878470707) (lf 1135039063399366860) (lf 16107462768) (lf 63225878470707))) (node (node (lf 13745036271623) (lf 106115221553312) (lf 3260675) (lf 131956831289446)) (node (lf 1253401) (lf 114912656949392) (lf 3318163) (lf 1253401)) (node (lf 811043) (lf 893029) (lf 10939990040) (lf 811043)) (node (lf 101717107957927) (lf 111225898279995991730552880) (lf 136351656640566) (lf 101717107957927))) (node (node (lf 13624500363) (lf 47834057990151) (lf 3195173) (lf 13624500363)) (node (lf 50031738724379) (lf 16443482325) (lf 3457387) (lf 50031738724379)) (node (lf 7046766631) (lf 1908841) (lf 105563585773596) (lf 7046766631)) (node (lf 136902151184567) (lf 133605831098546) (lf 12885639232) (lf 136902151184567))) (node (node (lf 1812127763) (lf 58829979639883) (lf 3350935) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 119311240331416) (lf 3375481) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 13355938164705535279146) (lf 12885426211) (lf 7315365933)) (node (lf 1548349) (lf 13872528070710125199448) (lf 15704342606) (lf 1548349)))) (node (node (node (lf 1335443) (lf 96718788228421268288241696) (lf 8658067569) (lf 16912449626)) (node (lf 47830433718291) (lf 12322920480632667160590) (lf 3408215) (lf 47830433718291)) (node (lf 10805813401) (lf 1585337443753263136) (lf 100065222246416) (lf 10805813401)) (node (lf 133602945163411) (lf 7449960551) (lf 102266795671606) (lf 133602945163411))) (node (node (lf 109960827576454) (lf 811075) (lf 3449251) (lf 131957099724906)) (node (lf 84628054252200188107210760) (lf 63228026200147) (lf 3473761) (lf 84628054252200188107210760)) (node (lf 1859747) (lf 1941733) (lf 10201186328) (lf 1859747)) (node (lf 101167352135830) (lf 132506722107568) (lf 12482887738) (lf 101167352135830))) (node (node (lf 43431850270731) (lf 13423403142) (lf 3309863) (lf 43431850270731)) (node (lf 10537361547) (lf 1540279456911376406) (lf 3375473) (lf 10537361547)) (node (lf 7046766601) (lf 66528037642313) (lf 10469720092) (lf 7046766601)) (node (lf 136352328261784) (lf 66528306159669) (lf 128655746220096) (lf 136352328261784))) (node (node (lf 10134659219) (lf 5436448843) (lf 3522881) (lf 10134659219)) (node (lf 10805764239) (lf 1558296054712582170) (lf 3219847) (lf 10805764239)) (node (lf 11476983951) (lf 129758144315562) (lf 1335374) (lf 11476983951)) (node (lf 68723839311901) (lf 136905574121656) (lf 16912449614) (lf 68723839311901)))) (node (node (node (lf 4764852231) (lf 106115557171377) (lf 1056889) (lf 15705350250)) (node (lf 47832446984211) (lf 5436465225) (lf 3539287) (lf 47832446984211)) (node (lf 12953329817) (lf 63229100089443) (lf 9664380944) (lf 12953329817)) (node (lf 1089973376418857106) (lf 62129856913489) (lf 12214517814) (lf 1089973376418857106))) (node (node (lf 5033287691) (lf 1876169) (lf 3383707) (lf 5033287691)) (node (lf 6789122479188201341064) (lf 63227757748243) (lf 3342691) (lf 6789122479188201341064)) (node (lf 1368103) (lf 13208364209916567371846) (lf 126454038577176) (lf 1368103)) (node (lf 31339772813337) (lf 1666395641519816786) (lf 15369453626) (lf 31339772813337))) (node (node (lf 1187983) (lf 15638012103) (lf 3277107) (lf 1187983)) (node (lf 12550627467) (lf 5973401673) (lf 3506545) (lf 12550627467)) (node (lf 15772115115) (lf 108807751456828358694338600) (lf 131951865233436) (lf 15772115115)) (node (lf 11584834533905444192282) (lf 68727329169461) (lf 138551351017536) (lf 11584834533905444192282))) (node (node (lf 14161207443) (lf 7315496973) (lf 3227973) (lf 14161207443)) (node (lf 1269911) (lf 6241869901) (lf 3441021) (lf 1269911)) (node (lf 11409866894) (lf 68726792478765) (lf 1335386) (lf 11409866894)) (node (lf 139101174472891) (lf 14020102025498824900668) (lf 15435874390) (lf 139101174472891))))) (node (node (node (node (lf 548871) (lf 138551351550108) (lf 139104597278908) (lf 16912449622)) (node (lf 15944596496403) (lf 61028331806791) (lf 3457357) (lf 15944596496403)) (node (lf 35736342732825) (lf 6241755165) (lf 3441023) (lf 35736342732825)) (node (lf 16174817457) (lf 110016824868412175078228012) (lf 15704342563) (lf 16174817457))) (node (node (lf 11208417415) (lf 106115490054320) (lf 3187075) (lf 16644874360)) (node (lf 12282159251) (lf 7583965257) (lf 3490139) (lf 12282159251)) (node (lf 319523) (lf 1089999767986790562) (lf 131951059927056) (lf 319523)) (node (lf 11437260579666835947558) (lf 111225898279995991999184976) (lf 128655075131446) (lf 11437260579666835947558))) (node (node (lf 11476787339) (lf 56630151028807) (lf 3326235) (lf 11476787339)) (node (lf 32437539397651) (lf 14832804051) (lf 3506535) (lf 32437539397651)) (node (lf 127005875298439) (lf 127558852821158) (lf 10469269532) (lf 127005875298439)) (node (lf 66524279021593) (lf 134156727894194) (lf 136351925076026) (lf 66524279021593))) (node (node (lf 7674638256168252850316) (lf 50033081294923) (lf 3391803) (lf 7674638256168252850316)) (node (lf 85837127537679366701088780) (lf 5973286937) (lf 3309941) (lf 85837127537679366701088780)) (node (lf 7315234859) (lf 59930565173323) (lf 12215148598) (lf 7315234859)) (node (lf 103366643826842) (lf 1117027414004498644) (lf 737358) (lf 103366643826842)))) (node (node (node (lf 1335431) (lf 1432179870104240182) (lf 909375) (lf 15704342618)) (node (lf 116558702747794) (lf 12322920481182758551622) (lf 3457359) (lf 116558702747794)) (node (lf 2214797329) (lf 6241853521) (lf 83572547584016) (lf 2214797329)) (node (lf 92484965266054652776169490) (lf 7584211051) (lf 16241680498) (lf 92484965266054652776169490))) (node (node (lf 22541666230281) (lf 581699) (lf 3293443) (lf 133056342933606)) (node (lf 31338296188951) (lf 1728595) (lf 3375457) (lf 31338296188951)) (node (lf 1368227) (lf 958565) (lf 100065759117336) (lf 1368227)) (node (lf 101717107859607) (lf 132506990739664) (lf 138550679928886) (lf 101717107859607))) (node (node (lf 24740957888523) (lf 56630151012359) (lf 3309861) (lf 24740957888523)) (node (lf 50031738707979) (lf 48934106488855) (lf 3506539) (lf 50031738707979)) (node (lf 3825606697) (lf 66528037642343) (lf 10469531676) (lf 3825606697)) (node (lf 136901614297241) (lf 2007157) (lf 12885729344) (lf 136901614297241))) (node (node (lf 3422740499) (lf 50033081278475) (lf 3375425) (lf 3422740499)) (node (lf 10805797015) (lf 51133398212635) (lf 3424633) (lf 10805797015)) (node (lf 11879669927) (lf 13355938164155175485482) (lf 12886237248) (lf 11879669927)) (node (lf 35738222026781) (lf 13872528070710125068344) (lf 16107044942) (lf 35738222026781)))) (node (node (node (lf 89070240874630) (lf 96718788228421268288176160) (lf 1056893) (lf 15435874405)) (node (lf 30238247673863) (lf 1712209) (lf 3424599) (lf 30238247673863)) (node (lf 10805813393) (lf 1585337443484827680) (lf 102264245534736) (lf 10805813393)) (node (lf 133603213598867) (lf 7449960527) (lf 105565330604086) (lf 133603213598867))) (node (node (lf 1138699) (lf 827469) (lf 3482023) (lf 136355683172466)) (node (lf 84628054252200188107194376) (lf 50033483997203) (lf 3490145) (lf 84628054252200188107194376)) (node (lf 335907) (lf 2007269) (lf 10201251864) (lf 335907)) (node (lf 101167352037526) (lf 1990771) (lf 12482953274) (lf 101167352037526))) (node (node (lf 43431850270727) (lf 7047028807) (lf 3162411) (lf 43431850270727)) (node (lf 12550643867) (lf 1540278906820018198) (lf 3441009) (lf 12550643867)) (node (lf 1400875) (lf 66528037642281) (lf 15369207836) (lf 1400875)) (node (lf 1531963) (lf 68727329415221) (lf 131954281152576) (lf 1531963))) (node (node (lf 12013707411) (lf 6241755211) (lf 3547567) (lf 12013707411)) (node (lf 1319063) (lf 1558295504352788506) (lf 3375485) (lf 1319063)) (node (lf 11812552870) (lf 129207784521898) (lf 704547) (lf 11812552870)) (node (lf 68723570810909) (lf 136905573990584) (lf 737366) (lf 68723570810909)))) (node (node (node (lf 11208302727) (lf 106115557171361) (lf 8658034753) (lf 16107044965)) (node (lf 47832446984199) (lf 62127843434569) (lf 3359067) (lf 47832446984199)) (node (lf 12953329809) (lf 106994141370980030466244642) (lf 9664413712) (lf 12953329809)) (node (lf 7852171315) (lf 62129856913457) (lf 12214550582) (lf 7852171315))) (node (node (lf 2885902347) (lf 1876173) (lf 3326223) (lf 2885902347)) (node (lf 7969822190145161576596) (lf 63228026183699) (lf 3359079) (lf 7969822190145161576596)) (node (lf 10846928731713944436742) (lf 13208364209916567371814) (lf 128653061865496) (lf 10846928731713944436742)) (node (lf 31339772715033) (lf 1666395641519816754) (lf 126456320278586) (lf 31339772715033))) (node (node (lf 1171595) (lf 15638077641) (lf 3424567) (lf 1171595)) (node (lf 837755303000948874) (lf 8120901719) (lf 3359091) (lf 837755303000948874)) (node (lf 15771984011) (lf 136905372803303) (lf 133051376877596) (lf 15771984011)) (node (lf 103916399648939) (lf 112434528969722038816768052) (lf 704579) (lf 103916399648939))) (node (node (lf 12013756563) (lf 100344827939109294114947084) (lf 3293509) (lf 12013756563)) (node (lf 1269903) (lf 8389369947) (lf 3506557) (lf 1269903)) (node (lf 1450033) (lf 59930564993069) (lf 1335397) (lf 1450033)) (node (lf 139100906021021) (lf 14020102025498824769596) (lf 15704342614) (lf 139100906021021))))) (node (node (node (node (lf 9518817198302440800262) (lf 4362592315) (lf 139104060407996) (lf 827482)) (node (lf 29139004497941) (lf 61028197556295) (lf 3359055) (lf 29139004497941)) (node (lf 2214830105) (lf 8389369885) (lf 3473791) (lf 2214830105)) (node (lf 16174686353) (lf 139104396091627) (lf 15704809578) (lf 16174686353))) (node (node (lf 13356032135) (lf 106115490054304) (lf 3195139) (lf 16913309820)) (node (lf 12282159239) (lf 5436416017) (lf 3539291) (lf 12282159239)) (node (lf 352291) (lf 827491) (lf 133050571571216) (lf 352291)) (node (lf 11437260579666835947542) (lf 111225898279995991999184944) (lf 131953610063926) (lf 11437260579666835947542))) (node (node (lf 11476885643) (lf 56630687899719) (lf 3522845) (lf 11476885643)) (node (lf 50029725442067) (lf 16443416787) (lf 3211625) (lf 50029725442067)) (node (lf 1035927981061849222) (lf 127558852591782) (lf 10940022812) (lf 1035927981061849222)) (node (lf 94298575369917379513745432) (lf 134156727763122) (lf 12885540928) (lf 94298575369917379513745432))) (node (node (lf 7674638256168252850312) (lf 58829174317131) (lf 3522875) (lf 7674638256168252850312)) (node (lf 85837127663781805736280084) (lf 8120901657) (lf 3342709) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 13355938164705535475786) (lf 12482723875) (lf 4094042157)) (node (lf 103366643761306) (lf 2039929) (lf 1876046) (lf 103366643761306)))) (node (node (node (lf 1204363) (lf 1581121) (lf 210015311740990) (lf 16107044954)) (node (lf 1237015) (lf 12322920481182758551566) (lf 3490127) (lf 1237015)) (node (lf 4362346521) (lf 1585337443753328720) (lf 85771570872336) (lf 4362346521)) (node (lf 102816619585683) (lf 7584211047) (lf 16644333688) (lf 102816619585683))) (node (node (lf 40133852274697) (lf 614467) (lf 3326211) (lf 136354877866086)) (node (lf 84628054144109948558278664) (lf 50033618231379) (lf 3408225) (lf 84628054144109948558278664)) (node (lf 1400995) (lf 1876195) (lf 102264782405656) (lf 1400995)) (node (lf 100617327796375) (lf 132506990739632) (lf 105565599039546) (lf 100617327796375))) (node (node (lf 42333143965709) (lf 56630687883271) (lf 3326245) (lf 42333143965709)) (node (lf 10404224881745549475850) (lf 1540279456911474758) (lf 3342701) (lf 10404224881745549475850)) (node (lf 7046832169) (lf 62129454243913) (lf 10469621788) (lf 7046832169)) (node (lf 136902151184537) (lf 68727597867123) (lf 15369502784) (lf 136902151184537))) (node (node (lf 3422773267) (lf 58829174300683) (lf 3440961) (lf 3422773267)) (node (lf 10805797007) (lf 1558296054712647754) (lf 3449251) (lf 10805797007)) (node (lf 11879669903) (lf 129758144512202) (lf 1335363) (lf 11879669903)) (node (lf 68723839311931) (lf 13872528070709319761976) (lf 16241279054) (lf 68723839311931)))) (node (node (node (lf 1105927) (lf 96718788228421268019740704) (lf 8658067521) (lf 15436914790)) (node (lf 47830433718279) (lf 5436465229) (lf 3473751) (lf 47830433718279)) (node (lf 12953329821) (lf 12987084339227268874272) (lf 105562780467216) (lf 12953329821)) (node (lf 837769598262853778) (lf 7449927759) (lf 12214362166) (lf 837769598262853778))) (node (node (lf 1812062219) (lf 11953940565911115726914) (lf 3514795) (lf 138555109113976)) (node (lf 101715631349909) (lf 63228026216531) (lf 3514795) (lf 101715631349909)) (node (lf 10773348927599370633250) (lf 1892455) (lf 10201284632) (lf 10773348927599370633250)) (node (lf 100617260679318) (lf 64329148555347) (lf 12482986042) (lf 100617260679318))) (node (node (lf 1215980696489771014) (lf 7047028745) (lf 3211569) (lf 1215980696489771014)) (node (lf 102814874558611) (lf 1777753) (lf 3457393) (lf 102814874558611)) (node (lf 10994520700901422022666) (lf 62129453998121) (lf 126454307012636) (lf 10994520700901422022666)) (node (lf 33539064487963) (lf 68727597867093) (lf 133053792796736) (lf 33539064487963))) (node (node (lf 10403111059) (lf 6241787981) (lf 3178821) (lf 10403111059)) (node (lf 1319055) (lf 1810525) (lf 3391869) (lf 1319055)) (node (lf 11812552846) (lf 1941613) (lf 1335382) (lf 11812552846)) (node (lf 68723570745373) (lf 2072701) (lf 827478) (lf 68723570745373)))) (node (node (node (lf 10134610055) (lf 106115557105825) (lf 1056881) (lf 16108003440)) (node (lf 10268893331) (lf 7583965263) (lf 3391835) (lf 10268893331)) (node (lf 106113677893785) (lf 133606435250403) (lf 15369109520) (lf 106113677893785)) (node (lf 7852204085) (lf 62129856716849) (lf 12214640694) (lf 7852204085))) (node (node (lf 5033385995) (lf 1876181) (lf 3522833) (lf 5033385995)) (node (lf 7969822190145161576584) (lf 14228807826) (lf 3408231) (lf 7969822190145161576584)) (node (lf 12282290311) (lf 13208364209916567142438) (lf 131951596797976) (lf 12282290311)) (node (lf 66524279136281) (lf 1666395641519685682) (lf 128655343566906) (lf 66524279136281))) (node (node (lf 1171591) (lf 15638143177) (lf 3506487) (lf 1171591)) (node (lf 1286173) (lf 5973401625) (lf 3391859) (lf 1286173)) (node (lf 129205167022219) (lf 1080992019110461640) (lf 136349911810076) (lf 129205167022219)) (node (lf 103916399583387) (lf 112434676557187076642734132) (lf 15704342595) (lf 103916399583387))) (node (node (lf 14161240211) (lf 15906480331) (lf 3342661) (lf 14161240211)) (node (lf 87971266216078) (lf 6241869853) (lf 3359103) (lf 87971266216078)) (node (lf 35737416572945) (lf 68727060930637) (lf 1876131) (lf 35737416572945)) (node (lf 139101174472861) (lf 14020102025498287898684) (lf 16107044950) (lf 139101174472861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa321c2c32b0709 0x17a231cc29f0722 0xcea31dc38f0722 0xcf231ec22d0466) (w 0x12f231fc1250256 0x10e423946418a02 0x190e27784ec88e7 0x13bc26a446f88de)) (q (w 0x13bc258464589da 0xc54324c4ed0c8f 0x19361a683ea8c97 0x193e21d84ff081d) (w 0x13fa328c5010959 0x103c25686538a02 0x113232bc3150cab 0x8dc09b847d0956))) (q (q (w 0x130e21a84c28cb3 0x194c275465b8682 0x134a32ec40f0ca7 0x56c0bd465f8a02) (w 0x198e284840e8cc3 0x199620784390a15 0x199e154810d0629 0x19a610382090b25)) (q (w 0x19ae1c683930c55 0x14d417f81130aa1 0xc4c16e82e70bea 0x52336c101062a) (w 0x1162337c131032a 0x5041a2445989e2 0x13dc27c84ae8ce3 0x19d60fe81e48ce7)))) (q (q (q (w 0x5233bc5770029 0x19ee2b2867980ba 0x13d233cc5910cf1 0x12dc25a467d8876) (w 0x1232238c4710cff 0x12dc247468189b2 0x1176219845c891f 0x12b4341c5010939)) (q (w 0x119627c84648d0b 0x522bdc57b0029 0x15b400a46878b22 0x1a262b480148adb) (w 0x103a345c203044d 0x199423045058a0a 0x15fe2bf801488c3 0x100221bc43708bd))) (q (q (w 0x1252332c333066a 0x1404248468d89de 0x1a462b280148d1f 0x6da349c68d0915) (w 0xb742d546958282 0x1a3c25646978b36 0x1a6e27c84f68d33 0x15962d085650271)) (q (w 0x15de2fc85770271 0x164631385910271 0x15a62b485bb0271 0x78a34ec477046d) (w 0x100a34fc12f0262 0x4e4350c333066a 0x10c4227469f8d3e 0xcd41e24431826e))))) (q (q (q (q (w 0x7ec113444f865e 0x36c06c857a8d47 0x171c10485988d4b 0xdce0ad83728d4f) (w 0x121a354c1850449 0x1ab625686ab8a02 0x13e424f46af8522 0x125a358c493093f)) (q (w 0xb4c19f86b38986 0x122e277848a8d6b 0x5ea1a3c141068d 0xadc30546b78282) (w 0xd3419f46b98c5a 0x178c1cb85fa8d77 0x15ce2b980148d7b 0x1afe19783350785))) (q (q (w 0xec41d7825d06c1 0xe4c1c7863284bb 0x142625b85088763 0x1b06198833507e5) (w 0xba611d823f05d1 0x135a361c18f0365 0x14042644435886a 0x191632283ee89af)) (q (w 0x1322270c4ef09c1 0x140426e44c98cbe 0x1b1e1bb83ae8d8b 0xdaa26ec67d09b9) (w 0x13ea264c3a90992 0x10ce27683fd0866 0x108a1c4c3330711 0x1c22484ed89e2)))) (q (q (q (w 0xf441f644fb826e 0x137e27c84de8cfb 0xca164c2c90119 0xce05d80bd04c2) (w 0x9862128423000d 0x5ea211c3cf077d 0x4bc0bd442582c2 0x89a212c425025a)) (q (w 0x10e423346c9822e 0x4cc19783228873 0x11c02483748647 0x119e32f84868093) (w 0x10161e681eb0809 0x132a243c6450755 0x62c0ec464589b2 0x197e1bb840683b3))) (q (q (w 0x17ca203c2cb080d 0xde41d446cb879e 0x1b3e27784c08d9b 0x5ea368c2e107d9) (w 0x19141b546d382ba 0x14ae29580148dab 0x10ee21d84f507fd 0x8dc00384ed08ed)) (q (w 0x214017802b08ef 0x40c05880b30112 0x13d60c881b689db 0xc8236bc19103d1) (w 0xaa418a4321865e 0x1b6e25b84da8db3 0xf2a165c2cb0785 0x194c1f646dd8322)))))) (q (q (q (q (q (w 0x1b7e1e78653881e 0x140a370c6550621 0x1b8e20782ef093e 0x11da372c41505fa) (w 0x1272373c26504da 0x166a21dc2ef0876 0xc3a24ec59d056e 0xe4414f828f0d5a)) (q (w 0x47e08f82268dd3 0x1bae15c82af08ed 0xbbc26584d90945 0x1bb613584cb86da) (w 0xd34173864b07dd 0xbc434283108c97 0xeec25b84e28ddf 0x1b6c25a46f1894a))) (q (q (w 0x1bce0c883c48db7 0x3fa230c461034d 0x1ab414646f58232 0x10dc24c46f7862a) (w 0x141c2074437834e 0x123624684d90a0f 0x125624a86470621 0xc52323c29f0749)) (q (w 0x12ac229429b8536 0x1c0a5813d085a 0x12620a5c3410676 0x103a229c40f0a12) (w 0xbf437045098a06 0x13dc27c85028df3 0x13e61fc84f7881e 0xb4a23fc47f046d)))) (q (q (q (w 0x131424883410346 0x12d425684b70a02 0x13fc328830e8347 0x126625b84988923) (w 0x103c0ed84390a15 0x10e608786e083b7 0x8a227fc1cd07e9 0x13f41ff4501822e)) (q (w 0xc4a25ac4b5096e 0x1a3416844fd8d0a 0x11ec11b45038962 0xd14013825288f7) (w 0x1a6418740278686 0x11f411b434385a6 0x142e32483ea88fb 0xc4a207c491081d))) (q (q (w 0xc52248c28f0d5a 0x12dc25246af8d5e 0xdbc0258270894b 0x122c260404b86e2) (w 0x12de32884bc8917 0x79225ec6550625 0xa32260c0d503f2 0x92431c46518492)) (q (w 0x6cc01281b08c73 0xc8609983208cab 0xf920cdc1310335 0x4cc19243e5866a) (w 0x6660988198864b 0x51a0b0c12f02c1 0xcd41f14147825a 0x65e098819687c7))))) (q (q (q (q (w 0xe2a1b1c33106c5 0xcc41b0438b8666 0x193620c864c86c3 0xd6a1acc32906b1) (w 0xcb41ef435b8652 0xf7619683dc87bf 0x4f20c6c1290319 0x49c0ab413d824a)) (q (w 0xc76095831c82af 0x1b4a37dc1c90ac9 0x107c33346d380ba 0x1b6620f86d88ccf) (w 0x4e2374c41f0dd1 0x8bc37346fd825e 0x8c611886ea8dcf 0x1a325c41b0c95))) (q (q (w 0x10bc003442d885a 0x109e2138006885f 0x1a214c429000d 0x112409b40078856) (w 0x112622581368857 0x83209bc44d026d 0x11e411b420d88d2 0x9662408258846f)) (q (w 0x9f2225c48504f9 0x13bc12c427d8906 0x112e26c844a84b3 0x110221fc475087d) (w 0x11d4223444188ea 0x11362788454888f 0x1122213c4f3084d 0x13cc11b444989e6)))) (q (q (q (w 0x10a62748428846f 0x1a22ac4e908f5 0x12ac216400789a2 0x11a6255847c885b) (w 0x111221ec46b0879 0x11ac217444588d6 0x4b60968014885f 0x52099c1330029)) (q (w 0x4bc00a41238246 0x4c60988014825f 0x52235c56f0029 0x160c00a44758afa) (w 0x11ee2c6801488f3 0x5223ec58b0029 0x163c00a44818a8e 0x12162c380148907))) (q (q (w 0x4e200ac5110029 0x4409c400d801a 0x4e00981388023 0x4e619382330639) (w 0x1a7a18ec32f0649 0x106c336432583f6 0x134620a86f88957 0x1942040c081057d)) (q (w 0x122226cc39304d6 0x340984489893e 0x7b410944e98022 0x13be13586e283db) (w 0xb2a278c6930525 0xb1c1e542c5858a 0x1ac417a42c7878a 0x13ce06a81e48597))))))) (q (q (q (q (q (q (w 0x144605380a50265 0x11be10b846f07dd 0x6ca2a3c00b01b9 0xa422b7c193014a) (w 0x9361cb8055049a 0xbba2bec2bd0dcd 0x1a6c25f44898912 0xde4135843a897f)) (q (w 0xbbc25284c48b07 0xe4c13582490676 0x161e04c82d0898b 0xfb22c5c0210259) (w 0xe1c02544338866 0x112426383588b1b 0xe041bf865886b3 0x8ac0be83aa8b1f))) (q (q (w 0x13ac1f781b907d2 0xfa627583eb09a6 0x47a328c6f105dd 0xe54277411f8392) (w 0xe4414f840e89df 0xb4c00c8292881f 0x9d4146466d8496 0x64217427584ee)) (q (w 0xee148828d0076 0xc22090c1210451 0x1b2213bc4550952 0x19cc188430983fe) (w 0x84c238831088ab 0xd2412d834488e3 0x12a60fd81e684b7 0x7a2281c5030621)))) (q (q (q (w 0x1f40d946738332 0x1a7e12482ce8d27 0x2fc06080730119 0x194c202821280e7) (w 0x3060e58224811b 0x29c0a2819b036d 0x6e416b83f4828b 0x10ac2268156880b)) (q (w 0x11360c781b682af 0xbca159c2b30af9 0x3fa2bec3110d0a 0x1a7a364c08f0186) (w 0xe5c22986e3856e 0x1bae33f84cc88a7 0x2061e180810789 0xeec1e0819d07bd))) (q (q (w 0xf7e16f8586878b 0x161e15481090625 0x85a378c6db0751 0xc421cec3ef073a) (w 0x1bc13046498c92 0x1be605181b280df 0xfba0cac19503d1 0x116c0c6465d8cba)) (q (w 0xe9436d831488b7 0x1be01b806e8dff 0x2ba285c50b0629 0xe8c10b47018056) (w 0x190c236831507de 0x198c282864f0cfe 0x1c0e15b82d08747 0xb52382c2b7059d))))) (q (q (q (q (w 0x1362383c2ef0d62 0xc42384c26b0912 0x1b6225ac307096a 0x66a36cc2a90de2) (w 0x1bc60d881b5014a 0x10ce20583cf0865 0xf5e1ec83d70b1d 0x102c1aa81c507dd)) (q (w 0xa941a983aa86ab 0xbc2152c40d0816 0x1ec096470b8196 0x50c190407b804a) (w 0x1522190c15b02f2 0xbf417f85ad03fa 0x1c3e0ac81e68e1b 0x1b32388c15b03d1))) (q (q (w 0x57c0f446cd871a 0xb9c0e1847082bf 0x84c0cf83fc88e3 0x4434841f183e2) (w 0x1c560c281748e27 0x5da38bc2ff0ddd 0xb0c15f4719830e 0x5740a3817a8587)) (q (w 0x102417e830e8e37 0x1c760c381788813 0xbba1f5c64307d5 0x1b8a342c3110d0a) (w 0x1b8a278c24909e2 0x1a42165c2b70596 0x9c2348c0db01b2 0x9c61ba837104fe)))) (q (q (q (w 0x43418a82590961 0x35c075402f805e 0x1f40f140d783fa 0x1ac417740eb83ce) (w 0x1c7e09d817a84b3 0xf2a390c0790261 0x5643394197832e 0x1c8e0a081b48ce7)) (q (w 0x1c96097812d02f5 0xc5a393c10f0a6d 0x189218bc6cd0db6 0xb5c1f847298d82) (w 0xefe26f83be8e57 0x13ee119832709f5 0x8601080230691 0x8e05380a50ced))) (q (q (w 0x6d40d880a70e41 0x27c050857a8e5b 0x31c04280e68e5f 0xdc413f837481cf) (w 0x107c14f86fe84ff 0xa7c14746ff8722 0x191e20f86468e63 0x102c17f84fd05e5)) (q (w 0x44006847a89fb 0x4bc0ba47338c46 0x340968011001a 0x3434447358022) (w 0x5da39bc5bb0022 0x5da39cc15900ba 0x28411480ff03be 0x1cd239dc11b00be)))))) (q (q (q (q (q (w 0x1cec39c857f8afe 0xb7413586e88e77 0x182417f861b0c3e 0x12c1d785770bce) (w 0x3fc0fc80510aaa 0x46c04f80d90452 0x8f419883330c4a 0x1cee39d8013065e)) (q (w 0x162a39ec2dd0ddd 0x10e0bb81750086 0x1cea2c5c2b70ddd 0x82c2b441cf839e) (w 0x15920e7c1cf0df6 0x1cee0e486fb8416 0x36407f816f01d5 0x8fc04040eb813e))) (q (q (w 0x66439fc32f066a 0x3ac0ccc1e509d2 0x4bc09881e28e83 0x9ac27e474381b6) (w 0x179c30d82a90212 0x187c30485550096 0xcbc11e83330a3e 0x30c06a8743001a)) (q (w 0x60c0c280eb0e82 0x15a410d82210392 0x1cd2075c1cf0e76 0x119c14741cf8026) (w 0x119e151826b0d9a 0x34366c0130ad9 0x1b3239ac5cf02b2 0x173e2e7800d0022)))) (q (q (q (w 0x119e206840b08cd 0x173a366c05f0ad9 0xa041c4473b81d6 0x13f2140c3af0766) (w 0x1b321d9c26b0542 0x17c09746cd80ba 0x1d0e06583b28e83 0xeca324c64907d9)) (q (w 0x36c2b647458212 0xa84248474781b2 0x82c3a385ae8e93 0x1d1e0a085950286) (w 0x102c150826b0921 0x96c1294491881a 0x174412485c884a7 0x1d3612485c68e97))) (q (q (w 0xf2c2eb474f8b92 0x102c15b873c8ea3 0x196e32d84a28e7b 0x1d4e02884910d4d) (w 0x4a1f2c40707c9 0x81c0c784078b76 0x10023aac1b70e76 0x8fc19982050616)) (q (w 0x4c0898335047a 0x7a40f2817301fe 0x16d416e869e8eaf 0xab425584ad0d1e) (w 0x81c2de85c50542 0x46405b85150106 0x1cec10385b301fe 0xa8408886ae8107))))) (q (q (q (q (w 0x102c2da82dd0492 0x16c28a8207081a 0x16f42d9808300a2 0x6ac0a087570b8a) (w 0x1cec10380eb0eaa 0x6ac0bd4083839a 0xd1412840b783d2 0xa4197823b0662)) (q (w 0x564392813f001a 0xa607f80b9016e 0x9241a5834708f1 0x190c14883ef0482) (w 0xc5425684b10d56 0x19dc150811105ba 0x120c00a840d0816 0x17c02e805b0ae6))) (q (q (w 0x6e439b802900a2 0x20c0e6873b040e 0x20e10485648053 0xa601480b98e76) (w 0x28404f85a10e25 0x1cec10480290146 0x9461f283e28053 0xd1e15082a90bd9)) (q (w 0xf8e17e82ff0ac1 0x1cf21f2c0d9080d 0x182431182ff0216 0x3427a86250aaa) (w 0x6da203c0a3027e 0x101c0988561825a 0x1cdc06d80d50aee 0x30c39d820707ca)))) (q (q (q (w 0x2e405181cd0052 0xf9620587168053 0x103420582a10d5d 0x434154864a880f) (w 0x1abe10385ce8b8b 0x19a42d7820b0b29 0x1c5e37d87368e27 0x16942cc84910a25)) (q (w 0x159410585ba8e6f 0x254276473d8026 0x1d5e135828c8eab 0x523acc26b051d) (w 0x1d6e02f805b00ba 0x9ac18886eb06d9 0x1bae206840b05fe 0x1d7635586e7051d))) (q (q (w 0x1d7e2e982090b49 0x16742d683070e6d 0xecc2aa47618a92 0x176c17e84908767) (w 0x82433d47638b96 0x167233dc05f0d9a 0x122414947658412 0xc1c3094489881a)) (q (w 0x17ba1f1c3e30aa6 0x102c32446cb8d96 0x68e0d183108ecf 0x168a24ac4950e05) (w 0xb8421947698636 0x102c2814433837e 0x2fc16480ba8a07 0xb2629c800c8177)))))))) (q (q (q (q (q (q (q (w 0x173c0c2861f0019 0x9b413282308ed7 0xbcc17882a50463 0x12cc0618683086a) (w 0x28418780ff095a 0x17242b585cd053e 0x102c2e585c70a62 0x7403942a5802e)) (q (w 0x340bd823f05d2 0x3ac07f822703be 0xb24039c05f0142 0x5f402f876b054a) (w 0xb0c165875081d7 0x174439d80bf04d6 0x171c29885c90ba6 0x7840ef82290b96))) (q (q (w 0x940a180ff0186 0x5e40ad8321003a 0xa9602f800b02ee 0x3ac2a080730bb1) (w 0x1b0400640eb854a 0xa9401482c8854b 0x8241f180eb054b 0x150416e853481d7)) (q (w 0x5ea039c2a500e6 0x1cec05f801d0e6a 0xb5c03985310142 0x1ce104805f01d6) (w 0x14a429987450a79 0x60c014850d0a6e 0x77c2e78229044e 0x74205fc0c302b6)))) (q (q (q (w 0x7ec11382a50052 0x14c439d80ba81d7 0x2fc0bd801d01d6 0x1cc02f800b01f6) (w 0x284164401d8412 0x159402f801d01fe 0x7a403a8032803b 0x7a439f84e880e7)) (q (w 0x2ee06d81590ce6 0x27c07f40bf8e4a 0x2fe05f80eb81b2 0x1740b7813103d1) (w 0x19e20e8c22b01f7 0x9c424284670d46 0x5f40c2816f08fa 0x15cc0e886a50456))) (q (q (w 0x2e433d875b0266 0x1ca0e8c05d00a2 0xacc1e0407382de 0x90c12585d70312) (w 0xa440ca81e90632 0x1b140ad8271051e 0x1244256875f0d56 0x42415082ff0626)) (q (w 0x17242e585c70a2e 0x8ac2a5856b0b9a 0x74406c809f00e6 0x2fc028805d00b6) (w 0x1ce206840b0172 0x14aa05fc1090921 0xa9602e81d18026 0x82403980bb0a55))))) (q (q (q (q (w 0x14e4009801d0aca 0x742b2820900e6 0x79403c8198803b 0x17c152407381fe) (w 0x14c406a81f900e6 0x7429685390412 0x27c04580328333 0x17c00e81990172)) (q (w 0x7e4111403380b6 0x17c019867b01f6 0x66405c801d01aa 0x2ec05087248067) (w 0xcc06a80eb01fe 0x96200ec01d0332 0x20c2e74033856e 0x8a40b781e68107))) (q (q (w 0x20c0fc80730117 0x56c13840b981aa 0xbfc05f84850177 0x12042b981330af6) (w 0x14402f805d0eb6 0xa8418b40fb8172 0x179c18382dd020e 0x1ca428f861f0c36)) (q (w 0x1644006815b0aaa 0x60c0c2821b0aee 0x940bc817b02fa 0x3fc03981fb0152) (w 0x74055840b01f6 0x8242d140738172 0xc643a840fb8ba2 0x140c37582ad056e)))) (q (q (q (w 0x17242e585c705be 0xc641e585a88333 0x140c37582ad093a 0x166c2ce859905be) (w 0x152a0ccc1990412 0x32111c5490412 0x2a42e782090b42 0x2ac039867b01fe)) (q (w 0xd0407d4073803a 0x5ec18c831f0276 0x1d7c121815b06ea 0xbcc131826b0dce) (w 0x12b42d486830c82 0xc4424e82b9055e 0x166416f82ff0dde 0x167c2b1840d0816))) (q (q (w 0x167400b8595020a 0x30c00e86910b36 0xbfc135857c8153 0x102c2e3810705be) (w 0x172c2e480c3003a 0x68a12cc0a90412 0xc6408382df05fe 0x50c07d82710e9e)) (q (w 0x9643af815b0cc2 0x8242e485cb0ada 0x102c33d82230152 0x36c05c801d081a) (w 0x1afc39940a980e6 0x56c1ba40fb801a 0x98c07d8133090a 0xadc256868305e6)))))) (q (q (q (q (q (w 0xb7c3778311055a 0x120207dc0c3020e 0x19da0d1c555001a 0x186a12cc5f9001a) (w 0xa96006832f04e2 0xa9207dc2ff01f5 0x3ec352860d02b6 0x102c06d81a304b2)) (q (w 0x3ee03980b9003a 0x102c13582a30991 0xecc2f341a3881a 0x147c30481030a3e) (w 0x740c1800d0aaa 0x2a403980c30172 0x77c11440b981f6 0x2a403980b90086))) (q (q (w 0x2a407e87248153 0x9a039c07301b6 0xcbc054c23b0662 0x2c00981470173) (w 0x167410485ca81f7 0x41c0cc82ff0207 0x3ec0bc41998ebe 0xde40d141df80e6)) (q (w 0x187c30d86090bce 0x6142c880130a3e 0x7ec0ef817d0306 0x7a40ad815503ca) (w 0x1cc06c80ff00f2 0x68c0cc82228347 0x56c0aa808f003a 0x36407f807903d2)))) (q (q (q (w 0x8242d6419980e6 0x82428b41a38bb6 0x130404141df8a26 0x36407f80790332) (w 0x1c3439b407980e6 0x4343b182090b3a 0x1d920ccc75f03be 0x96608687630ea6)) (q (w 0x7940f4815b0331 0x14403980d9003a 0xfdc03c805b0d4e 0x1a9c02882588333) (w 0x66433a81a284b3 0x88a0ccc07301b2 0x1d7c08180bf05fe 0x1cc06c81e902b6))) (q (q (w 0x16c0ef86a700a2 0x2fe0cc822300f2 0x98c1ff837706e5 0x1a6c0f3828f03d6) (w 0x12b4257815b0d56 0xbf412c83130ebe 0x144206840b0346 0x43435382a10206)) (q (w 0x4a0ccc05b03be 0x3c0ad8271065e 0xbfc06b82228347 0x68c3af875305ee) (w 0x1d4081810d0332 0x36400e81df017e 0x2fe03c805b00e6 0x7ec254816f0451))))) (q (q (q (q (w 0x22e06c808a81af 0x4a081c6090025 0x434248816f8bce 0x90c125875c8333) (w 0xc4420382af095a 0x26416f82a10a06 0x17f42f585850c32 0x102c08687610332)) (q (w 0x4a0ccc069081a 0x7408181990a3e 0x7e406b805b00a2 0x1cc06c815b0116) (w 0x35c1f18079017e 0x1e404581f901b2 0x5d2081c0bf00e6 0x3ee039810301f6))) (q (q (w 0x4c39484330c45 0x86c2bb85650b22 0x40c0ca83e301f6 0x35c04581eb03f2) (w 0x1e403980d9003a 0x43436c401d817e 0x940bc407385ce 0x6d40d88721003e)) (q (w 0xfd412f835e803f 0xa7c189402587e6 0x22e1a683a680f3 0x10aa05fc26b05e5) (w 0x106c31b40d788b2 0xadc38340fb882a 0x2f601480bc8207 0x14b410582df0b35)))) (q (q (q (w 0x5c411541958416 0x4c096872c8333 0x1b040d1c00d0022 0xb7439442598396) (w 0xb7416f854084bf 0x180c1738534854b 0x65412c82a5854a 0x14c416f85c8832b)) (q (w 0xfea0cac207032a 0x12fc19e42b389ba 0xb2616f853c8587 0x13a2022c04502e9) (w 0x6cc03a857704be 0x46c16b80a3017a 0x81c2e785650052 0x5e203ac1950416))) (q (q (w 0x4c2424045808a 0x2f630d800d0022 0x1c3a0cac0a50d85 0x5b40f342cb81b6) (w 0x2a40e742e9844a 0x73a190c147062f 0x87c190835f865e 0x3640ca80ff05d2)) (q (w 0x87c39c42e9825a 0xb2e06d82cb01fe 0x56c0a3831d062d 0x7940f381ab0cde) (w 0x364096414781e2 0x88410e8146862f 0x3fa0a3c2cb05d2 0x51e1658147062e))))))) (q (q (q (q (q (q (w 0x3fc10ec0db062d 0x4b40ca80828443 0x1acc1a042cb828e 0x186c12486e30636) (w 0x6441b886170e66 0x18242f3825f0282 0x15dc041832f0666 0x3c0ac81e909d2)) (q (w 0x4ec20680f10596 0xbd2110c221028e 0x1034135831b0cb6 0xcc417583f084bf) (w 0xb2e11d8335047e 0x74c05b816d039e 0x87411080290106 0xe4432340b7828e))) (q (q (w 0x88600984e8828f 0x1cc2174c73d0e2d 0x4ac27d42eb8722 0x1e620f8078862f) (w 0x920a2c00b0289 0x4243a140258d82 0xdce20886de8643 0x163a1d3c41f081d)) (q (w 0x106c23843b38656 0xfce20f86d887e3 0x7c21fac39709e1 0xcac1eb41f1882e) (w 0xbe153802e8657 0x1ca153c41b0a15 0x108421c40738836 0xfa620c83e887af)))) (q (q (q (w 0x1bb2007c00f0ce5 0x43c1f84407872a 0xbe172802e87e3 0xa42172c2b707c9) (w 0x103e20680550496 0x1962118c23105e5 0x38c181830502d6 0x316062808501ca)) (q (w 0x1d420580cb0b15 0x39618d833c81c7 0x12d20b5c0090a8d 0xa842a742f38816) (w 0x8e41c443038a1e 0xd0425d81388473 0x1a3c320803b0dc6 0xc3c1a184ad0d56))) (q (q (w 0xfd2182c40d0816 0xccc025438984d6 0x104619783f5847a 0x8c606582ff0461) (w 0xebe1988333075d 0x9243184433839e 0x3cc0da44398be6 0x8e611c836081e7)) (q (w 0x72c11581170405 0x1bec0ea83e10402 0x960a080248403 0x8ac01280f302f1) (w 0x10cc10086af0396 0x1fc1e540258df6 0x2940c981b681e7 0x9406085ce8403))))) (q (q (q (q (w 0x66a012c2070df6 0x75407a81b30026 0xf9c39480250df6 0x1abc37d81cb0456) (w 0x30617f80e2804b 0x4c2071c3470a49 0x5e40bb813f008e 0x152a0cdc07d0d9a)) (q (w 0x15b432580d1020e 0x11c14f85d10a62 0x1d1c09f81b90052 0x6dc0d981770b8e) (w 0x17540cd85d901fa 0x81c37d80250866 0x15b4023804281fb 0x1bec07e80a7014a))) (q (q (w 0x103435a4043840e 0x5042e8834d0e9a 0x172436681790276 0x1bec03a808f014a) (w 0x10cc10385d50bb2 0x12dc19f40fd804a 0xa7c1a68249062a 0x40409d81410ba2)) (q (w 0x102c07f81790b92 0x176437d8075081a 0x171c01284330baa 0x10e103804301fa) (w 0x92419f848b0521 0x4ec0a085d1069a 0x3f637d8207081a 0x7c0cdc02903a5)))) (q (q (q (w 0x176437d85c901fa 0xa8c02e8051004a 0x171c021805b0a2e 0x7e21982070baa) (w 0x10e1a2825b06c5 0x3f6012843306be 0x1d0212dc0a5025d 0x1140ba81790402)) (q (w 0x171428f40458df6 0x187c30b862500b6 0x6e401481cf0a72 0x5e407e80250866) (w 0x1bec0ea80450de2 0x3f602f8130808b 0x1740bb804701fd 0x179c0e740478afe))) (q (q (w 0x190419f85770492 0x5d6206834d07d2 0x1140a08617039d 0x18940e741778df6) (w 0x9403a817702ea 0x5d600f80450276 0x10cc0ba861f039d 0x5de30f801282eb)) (q (w 0x11c0bb829f02dd 0x11411581ad027e 0x10cc00f81750df6 0xa7c1548518808f) (w 0x38c023801f023a 0x11c00f811d0866 0x17fc124830481c7 0x4ec03a832105fe)))))) (q (q (q (q (q (w 0x50431585e10b12 0xae42ff416f8df6 0x183c06583e502de 0x149408080750bda) (w 0x45c02284330ab6 0x38c023801f023a 0x5d620686ba82df 0x190434782cf0d72)) (q (w 0x5de2058315095a 0x18b40bcc0c10c15 0x17bc06085e483ab 0x1d40bb81d50492) (w 0x18d4371861082ef 0x1a3c0bb862f0be2 0x5040b78315095a 0x94022813b0df6))) (q (q (w 0x11c080840b00ea 0xc641e5417781c6 0x9241678341055a 0x1d4206862f0be2) (w 0x32c11883e48547 0x17a4290840f0c16 0xca41a683530b02 0x64c0dc82a307de)) (q (w 0x1aac08e81770ade 0x12b432086830d1e 0x5bc18a84b10c86 0x4ec37d8141003e) (w 0x102c03a8025008a 0x32e07180470202 0xc6c14782690709 0x10c43008053099e)))) (q (q (q (w 0x5a4195856f062e 0xeac1d281b90382 0x192c122824d067a 0xd54326834d02ea) (w 0x17ec2f186030a36 0x15d42ee85f70a6a 0x190421a86430196 0x12b425984b10d56)) (q (w 0x10342058069062a 0x50409d802500ea 0x46c08086fb008a 0x38c023801f023a) (w 0x9ec06240cb82de 0xd41e8842d08fe 0x93419686770c02 0x6040e385e3048a))) (q (q (w 0x10c4224845708c6 0x5a40a6819f026e 0x18fc1d583a507de 0x10d432181750c7a) (w 0xcb422386ab0c82 0x12e425684b30962 0x10342058315054e 0x4ec105820700ea)) (q (w 0x5de1a686fb027e 0x1bec02281410bf5 0x6040bb86028303 0x11c0808045004a) (w 0x5de065816f01c6 0x30631a80c10c21 0xd4216809305a1 0x17bc2b98137076e))))) (q (q (q (q (w 0x5a40a6819f0a66 0x18fc124824f065a 0xeac1d283ef0c7a 0xd340ba864d067a) (w 0x1904347840d0816 0x190c2598435095a 0x102c18a81d50962 0x50409f813b00ea)) (q (w 0x940bb80c10df6 0x38c022811b0202 0x32c023801f02de 0x100416280808183) (w 0x5341bb832b0be6 0x91c12483cd0632 0xcf41d583a507de 0x5d4326863d0c7e))) (q (q (w 0x5de206840b069a 0x182c17f82310e15 0xba0c9c5810c2a 0x103c0c983530486) (w 0x5dc29d85e90a42 0x1a0c32084350c86 0x12b425984b10d56 0x4ec03a840b062a)) (q (w 0x3040b780e30202 0x7c023811b023a 0xbe37d80450282 0xbc31280110905) (w 0x1bec022813f004a 0xd94147402f8196 0x12ec062813900c2 0x9140b48431062e)))) (q (q (q (w 0x9340ba833d0756 0x111c3558641086a 0x12b425981c50382 0xc5437f864b0972) (w 0x17dc29a85e30a36 0x102c01a85750bba 0x46c09d8075081a 0x180c1a683b501c6)) (q (w 0x40400f811d0182 0x6040128045008e 0xbc33b816f005e 0x1bec022813f0196) (w 0x5d41248550805f 0x153c18a84ad0c82 0x5bc017855f0aae 0x1d4205811701c6))) (q (q (w 0x50409d801f004a 0x11c08086fb008a 0x9602a8062803f 0xbe396813f0259) (w 0x171a022c2ff0af9 0x60c28c4047840e 0x7c154829f008e 0x186009802e808f)) (q (w 0xe2a060c3eb09a9 0x18d2062c37104fe 0x1c92065c62d069a 0x38e00680110026) (w 0x103420580c10755 0x11c00f817d00ea 0x4400984788183 0x102c243416f801a))))))))) (q (q (q (q (q (q (q (q (w 0x7c0be8075081a 0x185c0b74177808e 0x44009848282df 0x72c0c0c625001a) (w 0x136c33f86668327 0x7061298348833f 0x1bec10381930b9d 0x71605286928327)) (q (w 0x1820e3c62500c1 0x64c37d81c70d82 0x64c360801080c3 0x1894008419380c2) (w 0x155a030c0610326 0xd3406585fb02f2 0x12ac25984350756 0x7c0be840d0816))) (q (q (w 0x40403083e7008e 0xbf420085908197 0x136c33f830f05ee 0x185c1a683ab0c12) (w 0x1d4206840b0e46 0x184023817d0df6 0x7c0088333066a 0xd34013861682f3)) (q (w 0xcc40bc81b902ee 0x184008832f0476 0xd14197822082f3 0xd340b78141036e) (w 0x1bec0dc81770696 0x45c065419380c2 0x5c42b781c501fe 0x64c39181b5005e)))) (q (q (q (w 0x32e0bc801f0df6 0x134c320874f02e9 0x174409d834d0756 0x10342058723036a) (w 0x7c0be86fb040e 0x66c03080cb008e 0x32e03083e70196 0xc641db83c90bdd)) (q (w 0x4ec2068249067a 0xab432086fb035e 0x134c34782d305a2 0xf3403a80cb011e) (w 0x14ea060c0610182 0x3040bac5210cce 0x50435781830146 0x136c33f86fb003e))) (q (q (w 0x5d2060c0750196 0x136c33f80c1069a 0x60c051806100ea 0x32c00f81410d5e) (w 0x185c07140c18df6 0x102c06083ab069a 0x184023817d081a 0x1bec00f814102e2)) (q (w 0xd340cf83aa8183 0x30428d85350bf6 0x1d4206840b0282 0x28c030804702fa) (w 0x1abc0c186fb0196 0x9242f740c1803e 0x9242f341718c5a 0x8842bb861705a6))))) (q (q (q (q (w 0x1a3c065808f00ea 0x7c0be83ab09a6 0x6c4205840d008e 0x1bec03081770372) (w 0xcbc00840478182 0xe640238043005e 0x6e406580a507ce 0x30437d806102ee)) (q (w 0x11e430b8010808f 0x1bec06580a5014e 0x11e0308047069a 0x10c19780110265) (w 0x29405380c1008e 0xe6403083e70196 0x3423e40478df6 0x4400981850c3e))) (q (q (w 0xdb2030c1850c3e 0x1842e7407584d6 0x7e023801f040e 0x11f2022c40b0089) (w 0xadc1dd40478026 0xb9c183876680c3 0xc6c16183fa8183 0x32e206840b06f2)) (q (w 0x189431183cf0c4d 0x1a1c1e7873282eb 0x3400880130906 0x56c1b8417782ea) (w 0x44009813282f3 0x10a0c9c32f001a 0x58c0ab419b8282 0x16a41e785aa82af)))) (q (q (q (w 0x67e205858682c7 0x32a0e2c2bd04c1 0x1312065c3cf069a 0x8e414041c7856e) (w 0x81e0a081b083ab 0xef20d3c18b034d 0x29c295420b8566 0x440e84231814a)) (q (w 0x74629c800d0a72 0x4c008800d0ae5 0xc6c0e342398bce 0x4b40978714838f) (w 0x9160098011001a 0x16f42db83890b69 0x100a126c5bf0b86 0x614219424f83f6))) (q (q (w 0x9a620d84bc84a7 0x9ee20d82e70dc1 0x42608481070a19 0x1d5a140c41b0cad) (w 0x4400a42a3872a 0xace0098732802b 0xaf600f84130a0d 0xf1a114c1830451)) (q (w 0x65401742c38322 0xc1602d8718858b 0xc5e12483970521 0xa6a190c0a101fd) (w 0x35c0c6429b85c6 0x636322836881af 0xbca171c0290df1 0x5cc05b432b820e)))))) (q (q (q (q (q (w 0xcfe1a586c682e7 0x27e04f80d101fd 0xafe1e582c7057d 0x762090c1830241) (w 0x14407f41d9803e 0x4e609c8340858f 0xf021a5c34b0e55 0xec431443558636)) (q (w 0x442b0435f8cd6 0xd861108013001a 0xff21b1c20503c9 0xe342f6436585fa) (w 0xd742d34369872a 0xa7c292435d8b46 0x185a1a3c3470a32 0xcc42f38027072e))) (q (q (w 0x1792013c32f0476 0xa8428e43858542 0xace31182b28713 0xdc60c986fd06e1) (w 0x8f411f830b0cc9 0x1e436d81468617 0xdc61c38370828f 0x5600680130029)) (q (w 0xe1e2148443019d 0x444287438b80e2 0xc641a0438d8216 0xeae1248340874b) (w 0x1bf4008819304e1 0x3400984808763 0x3402343b78022 0x42c2a740478022)))) (q (q (q (w 0xe9609d83a48217 0xafa1e3c2530c65 0xf260c982210026 0x1bf21e5c4110761) (w 0x15ea1e8c27107ea 0xf860098011001a 0x17c2023c61f008d 0xf821f4c53305ce)) (q (w 0x147c00a43e18c12 0x14a4086850e802b 0x41c1db41098212 0xb7c29d43b783a2) (w 0x744083855487d7 0x1ca411043b7876e 0xfee14f865687eb 0x13e2200c34d0cb9))) (q (q (w 0xb7c2ff440f86f2 0xb242fe44298a7e 0x14bc16f85b48593 0x14a416f85508867) (w 0x8c605182308887 0x83222bc1fd0ad1 0x44c04f420d803e 0x22e20c808a813f)) (q (w 0x55a12ec3af04b9 0x41c0604157824e 0x76e00f81da8183 0x69a1e1c31f0785) (w 0x106c14d41a7803e 0x22e1c7808a8537 0x3a21b2c41506c9 0x29c12d40e9810e))))) (q (q (q (q (w 0x1454086852e84b7 0x1c0c124860a8833 0xde4045445985a6 0x4c09681c08117) (w 0x4c2231c00d0022 0xe5c2f64131831e 0x116a233c63b0c56 0x22c0b7445b800e)) (q (w 0x7560ea825c8117 0x100212ec3970be5 0x22c05e4401871e 0x82a045c22b02fa) (w 0x182a105c3cf0636 0xe542f4422b85fa 0x97612e863088e3 0x120e2bb82dd0301))) (q (q (w 0x121e0d8816d03c5 0x43c297448b8442 0xe3c23c44918b5e 0x11541b2447d88fa) (w 0x63c097436585fa 0x120222ac1e703ca 0x7a2254c0d901aa 0xe72255c15b031e)) (q (w 0x12e425884730c86 0xe7c1cd846e873b 0xe6e1d1839d062a 0xf0218bc6ad062d) (w 0xd52094c1290256 0x5c41694355856e 0x70c36841718e06 0x193c236808c873b)))) (q (q (q (w 0xe7e3878454811b 0xe8e2de83970b65 0x18a222ac74b0b8d 0xe5c2f5446f88e2) (w 0x1472237c46f0726 0x1f40794385870a 0x3ce37e817a80fb 0x1d52238c15903d1)) (q (w 0x1740bd40018002 0x12d604380b08963 0xda61b483910c65 0x12de2e381110a31) (w 0x12f628e81110b95 0x12fe29b81050aa5 0x1742260c7270b95 0x183a262c5c7072e))) (q (q (w 0x171a264c5e5053e 0x1541c5410b8216 0xa3c17780bf006e 0xc4c25686ab0d06) (w 0xa3e13583950542 0x18ca0f2c22103c9 0xa4c148826b053e 0xe2e36585f08523)) (q (w 0x172a0afc0db02bd 0x1dc0f444cf8e06 0x134e0c781b3031e 0x6cc09f818f0259) (w 0x53c0ab41b5836a 0x1a64169415783ea 0xeec0ce80d685a7 0x1d2206bc01f0782))))))) (q (q (q (q (q (q (w 0x2da26ac40d0816 0x3dc00e41438286 0x137609f80b689b7 0xbd2274c4210b9d) (w 0xadc17844f1856e 0x13ee15b82d489f3 0x1422285c49905a9 0x122c11243bf877e)) (q (w 0x49c095836c8917 0x4860fc812086db 0xc602c803100cd 0xc4202cc6d50a0d) (w 0x3dc071406785fa 0x14660a1817a8a27 0x1621acc14f06b1 0xffa02cc39504d6))) (q (q (w 0x742c944f789ee 0xb6c23f4521803e 0x123426c452585b2 0xa7414c847e89b3) (w 0xa761c883fa8533 0x10aa1c8c1ef09ed 0x3ca1fdc1f503ee 0x8435b44f780be)) (q (w 0xce01987048043 0x11320edc18b03b5 0xd9c2ef4529814a 0x13ca117c22f0466) (w 0xd542f1423383fa 0x17942f785eb0bd2 0x13ee12484fa89e7 0x12c2267c4cf0b91)))) (q (q (q (w 0x1a8411044b182b2 0x120c15341fb83f6 0x66c1548617069a 0xcbc3128175002a) (w 0x6442458183008e 0x894113810103f6 0x82a0bac225030a 0x31430b80bd06f2)) (q (w 0xacc0c983f50336 0x11c0c482210b22 0x7ac0ee82530322 0x3160fd80fb02ea) (w 0xef418d81790c35 0x185c1f684eb0d8a 0xcc4199834505ce 0x64c0c0817703a2))) (q (q (w 0x6ac0e482210566 0x62407d80c50372 0xfd2062c1fb0322 0x31606283e70396) (w 0xd7c30f80cb081d 0x12ac0b681d5017a 0x5dc09d807709a6 0xcbc37982b30c4e)) (q (w 0x1de30b8625066a 0x4b40ac80db03d1 0x7e42aa830700ee 0x19540d981b103d6) (w 0xcd4199824f0c4e 0x1de312841b040e 0x68c03b84870449 0xeba03bc259018a))))) (q (q (q (q (w 0x4842aa40cb830a 0x171420080150182 0x19c430b80cb0c3e 0x106c17381770c4e) (w 0x189429c86f3049e 0xcbc19a83310666 0x1dc0e481b904b2 0x1bf410d81e28183)) (q (w 0x31403b80c1039e 0x30620d864880ef 0x1a8420183c904a1 0x73c10d81a2818b) (w 0x3140ff830b0243 0x74423e8072818b 0x4b40218047002a 0x5f40c281830392))) (q (q (w 0x73c0d180110326 0xddc199800d0026 0x1a2a021c181018a 0x8a2039c1010392) (w 0x40403981090406 0xb9c1d3823880e7 0x484208808a818b 0x3140e8811f0392)) (q (w 0x7c21a810105fa 0xe3c2c88569057a 0x64c023819b02de 0x8e2039c07304a6) (w 0x5bc1c78269053e 0x9c1d880bc8117 0x8e43708027872a 0x31600f81d105ce)))) (q (q (q (w 0x32c30f86710115 0x3140e481a30662 0x16440c9801f05fa 0x60403980fb0ad2) (w 0xc42021c0770086 0x10c1f0407385a6 0x50c330404384b2 0x198203bc0ef01da)) (q (w 0x113c37e408b89ba 0x12a2062c1910dae 0x105403340cb81b6 0x3b6244823880cf) (w 0x8e207dc41506c9 0x7c0f6410989aa 0x4862098582823f 0xd62096c3690521))) (q (q (w 0x7c1c8416d8652 0x5de12f823882eb 0xe6a0bec39509b1 0xc00041818842) (w 0xe20e808c8003 0x5d203ac39500e9 0x107c14e408d882e 0x6002800082eb)) (q (w 0x194a002c6fd04fd 0x6c1304183837e 0x16002858c8337 0x17942f983e909a1) (w 0x179417e85f28347 0x17c41cb862e8363 0xf040c486948393 0x72e1da83190646)))))) (q (q (q (q (q (w 0xb442d180990a75 0x5a421541d58d3e 0x84c0a683ff03e2 0x9c11c414d842a) (w 0x18441ce8536804f 0x5a627485f50b96 0x195c18182ff0709 0x88417141dd8dc2)) (q (w 0x147c18882df0a1a 0xb0c29341e38a36 0xff415682b7079a 0x12bc341869b05de) (w 0xe340f141eb895a 0x145428d81eb01be 0x145c0f981df003e 0x78e135830109d2))) (q (q (w 0x7ae139827906cd 0x5260a881490679 0x169203ec31f00f9 0x19bc38841518ed2) (w 0x188403085f683db 0x18619683270c0e 0x674036c06d08b5 0x7ee24c82d083f3)) (q (w 0x1b7415f807f0189 0x29c240407f8322 0x16841e44203814a 0x173c10485a9040f) (w 0x70437e80208417 0x8633883310282 0x82e10582158326 0x56c07b80f50a31)))) (q (q (q (w 0x85426d871281ef 0xd7434b80328437 0x90424e81210aee 0x86c0a18349068a) (w 0x88c0f98301066e 0x9ac10583b5063a 0x1c4c00e80f70b4a 0x8e410a85cf0412)) (q (w 0x854389801d01ea 0xbf414785a48287 0x40408a81df01ee 0x1c4c00e85630b2e) (w 0x82411c840b003e 0x77e0a180df0b9e 0x1982105c31d0041 0x1c4425586d301fa))) (q (q (w 0x113c008825a81fb 0x82c27a81910dae 0x3f60a080d501fa 0x856099805f0849) (w 0x1542e0871d0a29 0x92c14682930532 0x2fc0678387088a 0xae4266848f094a)) (q (w 0x5542038075055e 0x85401a805d0d6e 0x9ac10080210632 0x8e420685bf0416) (w 0x16c42dc85670282 0x82067c577003e 0x25c16a420b863e 0xbc413683870496))))) (q (q (q (q (w 0x138c24c84a505de 0x144409981cb00d2 0x170c0108145056e 0x1cb4014852f0416) (w 0x16c42bb80cf0da6 0x7c0a080fd0ace 0xe1a010c0df0472 0x1bbc049809704da)) (q (w 0x33e15b84950d0a 0xbf40ef80210285 0x1a2409f84f68043 0x7c2dd80d301a2) (w 0x1a2409f80f281a3 0x4ec09c40d38b76 0x190421782010976 0x12b413680970b86))) (q (q (w 0xc4c37b8343019e 0xbf414782a10866 0x3fc08081150a2a 0x1a404f80a50a5e) (w 0x102c2bb824901a6 0x159c06f8239081a 0x1a6068801f0b62 0xa8408883170625)) (q (w 0x15dc11c840b05fa 0x1a4028805b0a2a 0x19a400f80210b7a 0x19041d240698b9e) (w 0x98c369815d06ea 0xc4437b85bf095a 0x145421982a1051e 0x37c08081150226)))) (q (q (q (w 0x15dc12485b10ace 0x1244219807281a7 0x34c07f808f0146 0x1742bb824905fa) (w 0x16f433480d100d2 0x8e4206840b003e 0x2da034c0210b9e 0x240f4817b035e)) (q (w 0x354039c15900ba 0x11ec16f80ce81a3 0x11ac03f82fd021e 0x144411880230246) (w 0x102c00f80a5014e 0x10f402b40cf8472 0xa8401c80190a4a 0x3b401984cb052e))) (q (q (w 0x9ac18d87090206 0x10342358475090a 0x15e15b82390492 0xa407982cb03a5) (w 0x2c09f805f005e 0x34e0b981e88017 0x15a076c18f089a 0x3b433b847b05fa)) (q (w 0x31419180bb0016 0x842e780d1019e 0x15e03480d501be 0x33c00580ed08f1) (w 0x34406a80df0b9e 0x20c02b802100d2 0x5240bf821880af 0x13840f180e701ae)))))))) (q (q (q (q (q (q (q (w 0xc1423984470986 0x59425384a30942 0xbbc21d804702aa 0x103420581210996) (w 0x4140f983010412 0x8e4135831b0b9e 0x6dc09f821c80d3 0x11ec15b80688107)) (q (w 0x11d405d807f090a 0x144401182310246 0x29c052802108f2 0x36c102839e8047) (w 0x8c1014069814e 0x8e02b83f700d2 0x9ac27184a505dd 0x11ec2428355056e))) (q (q (w 0x6240c784790cee 0xc8c05d836300d3 0x20a052c239018a 0x4cc27a80bb00d2) (w 0x8e405280d9043a 0x8c1fb80570042 0x1ca005c00b0602 0x110c019406981b6)) (q (w 0x9ac0da83e30052 0xc8c2ae80bb0ab2 0x15441248069018a 0xce11c855707ee) (w 0xf0401c83d500d9 0xa4c03a82d50776 0x1a04322868d09c2 0xc6c17a84a30942)))) (q (q (q (w 0x15742ac82b704d6 0x4fc02f84f50116 0xcc06180cb002e 0x15142a685510492) (w 0x8c034800b0aae 0x82411c840d003e 0x2e02b80210b9e 0x8e2e78209040d)) (q (w 0x71c1e6834b02c5 0x12742bb86510d0a 0x16a401085a30816 0x8e413585cf0412) (w 0xc8c05d85a502a2 0x82401080230b52 0xc0400e81010b9e 0x8602b800b0446))) (q (q (w 0x1740ac80b702f5 0x7407a80210012 0xf6c09b400b8016 0x861a7835108fe) (w 0x2e00f800b0ad1 0x15a2011c01f0ad1 0xf341fc837702f2 0x12bc156869b0786)) (q (w 0xb7c04c83110a06 0xc7c205801f020e 0xc7c00981968067 0x5ac07f40578822) (w 0x3fa036c05f0142 0x12406e40738332 0x1ea024c31f00fa 0x15c02480730022))))) (q (q (q (q (w 0xa408d806d0382 0xc7c021801f0a5e 0x3dc00e40498822 0x164c019804880af) (w 0x2c021801f00ae 0x140a019c0df05fa 0x12608382df0132 0x14bc014811b0d15)) (q (w 0x164c2e182b70092 0x2c02183f7003e 0x73a024c0df05fa 0x1dc0f3406d843e) (w 0x740ad841100da 0x2c02180330092 0x155a019c57702de 0x10c00e811700ae))) (q (q (w 0xce019800b0046 0x2ec19180ef03d9 0x1044071805d00be 0xcc19b8023003a) (w 0xba2019c00b0086 0x15e00580498086 0x14c048808908ed 0xd5c03180b3016a)) (q (w 0x61948001005a 0xe40388157070d 0xdac1d483ff0036 0x2fc177836d045e) (w 0x10d434d82a30eb2 0x12bc355868309ae 0x102c00f84ad0966 0x45c1f18033081a)))) (q (q (q (w 0x7408e8399068e 0x2c1fb804300ae 0xde411c826b0652 0xb24031c07900a7) (w 0x46c08080330472 0x15c00e811707c6 0x1ce00583f70086 0xf8c0808379028d)) (q (w 0x15c00e8239022e 0x1de00583f70086 0x7408d80330592 0x1cc005804300ae) (w 0xc4c029807680e7 0x404019840b0a7a 0xd1c08b83e30236 0x15c00e811d0732))) (q (q (w 0x14e00583f70086 0x1e613080950e01 0xf8c08080630471 0x10c02b801d022e) (w 0x66a031c00b07ee 0x1ba434280710192 0x103420584fd0dee 0x1540e240718472)) (q (w 0x9541a9812d07ba 0xca41cc82c108fe 0x38403c405589ce 0x9b402a83e5018e) (w 0x10ac218807104ca 0xfe40fb81f5029e 0x103420582f307e6 0x8e41cc83470202)))))) (q (q (q (q (q (w 0x1694194805300e6 0x12e422085df0b0a 0x12bc34d84ad0d56 0x4742918559033e) (w 0x45c1f1803300c6 0xfdc0218057003a 0xac01240558016 0xf6412b835a804b)) (q (w 0x21c07d80b50042 0x131c21583fb0376 0x109c130842d085e 0x95c1d940218652) (w 0xbc40fa80af056a 0x31c07380850122 0x169402980730202 0x111c22085df0b0a))) (q (q (w 0x67c25686830972 0x18c08e85230ab2 0x7408b83e30066 0x2c1fb804300ae) (w 0x32427e402b80aa 0x82038c23904da 0x16142d280730056 0xdfc1c084410bbe)) (q (w 0x10fc02a83a1004a 0x148c1f1819f0972 0x18c2ac807100a6 0xe641a38033022e) (w 0x4041fb8239023a 0x2c0218057003a 0x840de80008043 0x110402a837f0742)))) (q (q (q (w 0x148c0cf84b9087e 0x16942c285df0ab2 0xf8c080803300c6 0x4741cc8347022e) (w 0x10c02b801d0472 0x14c039800b07ee 0x403b80bc8003 0x1b435440018066)) (q (w 0x15da010c61b0372 0x8427680258132 0x47430c85230c66 0x2a010c043003a) (w 0x6ec25a402b84a6 0xcac1bd842b004a 0x984015861d07f6 0x1d6405f801b018e))) (q (q (w 0x103403880210546 0x45c1f180330472 0x12e4220800107ee 0x19c25686830d56) (w 0x10c02b801d0202 0x47400a40218016 0x2c0218057003a 0x8401585a680a7)) (q (w 0x8e402982a10002 0x15da010c00b0086 0xfec074402b85be 0x6c1c182610856) (w 0x1bdc084844b018e 0x8d4132804f09fa 0x12cc038840d0042 0x102c18984b9088e))))) (q (q (q (q (w 0x14c150802b0202 0x7408b83e30472 0xfdc00580570086 0x4ac03a85848043) (w 0xa8c2ef404f824e 0x13c0108055845a 0xc4c25686ab09ae 0x8e420580530542)) (q (w 0x45c1f181010066 0xfdc0218057003a 0xa3c2ac40218016 0x13e2a2854d0a1e) (w 0x83401281bd0165 0x2fc00d80c7000e 0x8e420682a30eb2 0xb410783c7026a))) (q (q (w 0x7c08e804f00e2 0x1a0c35584b90882 0x8e41508313095a 0x404205811707c6) (w 0x1aac02a8043003a 0xa84189802b095a 0x7c02780530042 0x40401982390816)) (q (w 0x7408b83e3023a 0x2c1fb804300ae 0x91429f40078002 0x7408d80070a72) (w 0x4005804300ae 0x1e0e681b28003 0xa005c2ed05d5 0xa8a00dc1c305c2)))) (q (q (q (w 0x197a010c395091a 0xbec34e402583fa 0xcd4110402d85f2 0x94c20f80468067) (w 0x16c071404789d2 0x14e0238662809f 0x1562c086150dcd 0x15e1c581b10181)) (q (w 0x85a031c3b50639 0x11c18a4067808e 0x1ce023831080e3 0xfba03bc04707d9) (w 0x11c1874079808e 0x1f60c882b280f7 0xc8a048c0470425 0x11c33e4095876a))) (q (q (w 0x29602386e08143 0x1182057c0470ded 0x11c32740b5808e 0x2fe0238504816f) (w 0x141a060c0470a11 0x11c27740c5808e 0x20604082b2818f 0x195a064c04708a5)) (q (w 0xed400740cb808e 0x33e1da824c801f 0x5c2068c3c90565 0x11c34240d7876a) (w 0x37e02381da81bb 0x162070c047023d 0x11c0be4059808e 0x39e1da84f281c7))))))) (q (q (q (q (q (q (w 0x772074c047077d 0x11c0c140ed808e 0x3d6023814c81df 0xaca030c3b500c1) (w 0x11c010407f80fe 0x11e1da80568043 0x1c6a02bc2090b9d 0x632004c00900ba)) (q (w 0x1c1202ec0c50636 0xbdc05240f78d32 0x3f608781d081f7 0x168428940ff8b9e) (w 0x1a3405f41038a42 0x67422d41078e06 0x41c0c585b68213 0x6142804111816a))) (q (q (w 0x6e421b411583fe 0x10a4184818b0e06 0x45e19285c10c1e 0x19fc38186670a39) (w 0x69c22f82df0932 0x8a411381b90832 0x7fc080840d022e 0x10c2b28099064a)) (q (w 0x8a420c41178aee 0xc2208dc101003e 0xb7c088411d8372 0x45408b811b023a) (w 0x7fc19285650132 0x4462bb81d10086 0x3fa08ac10f099d 0x16ca088c3b70222)))) (q (q (q (w 0x45e0c4818b0466 0x8440aa871f0349 0x2fc22e81d901be 0x46e0c580c108ca) (w 0xdca08ec19308c5 0x41c3098611037e 0xa1403d411f8132 0x1a0c34684ad0e0a)) (q (w 0x3dc204407b8942 0x1ec1778283050e 0x78435b407b856e 0x1ec26840f78d2a) (w 0x36c007412185fa 0x18c0548462801f 0x1b2406f40638796 0xc1409d81550352))) (q (q (w 0x117402d818b0e3a 0x16c37a40a9817e 0x43c07d801a824f 0x2e408e40fb8be2) (w 0x121413585728173 0x30c06c86a509e2 0x12c071861a823b 0xccc11e832f0bce)) (q (w 0x115c201404b8c12 0x182400086270616 0x600f8333066a 0xeb41d781870555) (w 0xccc198823d0476 0x8fc19a8080825b 0xa7c0254081865e 0x4031816f0bce))))) (q (q (q (q (w 0x2042fc812d0c3e 0x12e28580528003 0x42009c0010025 0x400640118002) (w 0x2060008220801b 0x342096c00106e1 0x407940d18002 0x4ce00081e481e7)) (q (w 0x1209ac00106c1 0x403640058002 0x6000804e80db 0x4c006801108d5) (w 0x4603481b4801b 0x1012003c033000d 0x3a405a8107079a 0x1dc1e9816c8027))) (q (q (w 0xa94052403380f2 0x1de15283d6809f 0x13e17b80fd009d 0x16ac152811f0aed) (w 0x150402785d90086 0xdcc0d08422809f 0x14dc2a182b7020e 0xdcc2ed4079823e)) (q (w 0x74408a8077015a 0x13c03c85650086 0x4442bb849909be 0xa9405280530182) (w 0x414070404f85ee 0x32c17f84c880ef 0x3243154079814a 0x2b62f6860f00c6)))) (q (q (q (w 0x7403680f10265 0x8a00ec0430092 0xb1401140118022 0x6bc01184710093) (w 0x36c01740118022 0x4601181950022 0x8c00884b10091 0x13ec358811c8023)) (q (w 0x1444352866100fe 0x23c05381ad01f2 0x8c06d80110472 0xe40498108805f) (w 0xb541aa83bb0032 0x1a34270829300ea 0x128c25086810c8a 0x47415b826b0636))) (q (q (w 0x1a94091852b090a 0x36c02b840d003e 0x92400e802301b2 0x7e200cc00d0472) (w 0xd5414983bb0072 0x7c135831b00ea 0x92400e8057081a 0x7e00682b70472)) (q (w 0xe600880290591 0x1a0432284e1003d 0x13c409284a30942 0x8e4124826b02ee) (w 0x414172401f856e 0x7c29e85590072 0x5c06a80c30b9e 0xcdc04a80bb0032)))))) (q (w 0xa4011801d01b6 0xbfc2ac401f8022 0x127c17a82f104d6 0xadc00f84fb0926) (w 0x25405d80d50186 0x8e401180db066e 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,145),(1,5131994359915222907970864323952672),(2,139104396075234),(3,1121531009671831702),(4,129208052793483),(5,100949475320866992872972302),(6,67),(7,102816552149107),(8,12349530175),(9,41374554118284241401512440060113731606),(10,1179664),(12,579402789869481779519912861759),(13,5131994359915222903467264696385561),(14,1581119),(15,55314075256002722807865407),(16,3948013103325702045758),(17,1523775),(18,1139531664554434669),(19,111),(20,12416393279),(21,729113),(22,14315123812294747291714),(23,6752206471939979141183),(24,7674638256168789745799),(25,511804786755282129721090455014657052999714),(29,67963555881682433734205539306254295058),(33,1581239),(34,27506309356490795795062810),(35,623996737665277793736596062240),(37,4058675554468357455894),(39,9150580439648188612670),(41,28723494974),(42,4665206776114060220146751226658822),(43,12885418039),(44,3984978655114472964138),(46,34760676084064395414978602),(48,24831221861),(49,1892467),(51,11806208975238511067168),(52,102816619257919),(55,117570471157442691406618630),(56,193519952724000),(57,193520221224992),(59,11806208973589243469849),(60,8854932599722268164125),(61,309519770534250554876477759567),(62,102816619585650),(63,124257364795506),(64,179),(65,842273747578871958),(69,8670811988389188976703),(70,4612181473766201106491),(72,11806208975238779568160),(74,15436898419),(79,86321931640974),(80,13872496542212319518776),(82,495446542451720224),(84,596735461318411633478584459319),(86,8854955130916289830974),(87,33248707026690681051070496),(90,4058562950183015301142),(91,27716862014),(92,231),(93,129207784398986),(94,1917034),(95,28186624062),(96,27918188606),(98,28455059518),(99,3948017612972844769342),(100,34760417753075723381891134),(101,495444342891593760),(103,579425458482892567591250247694),(104,114),(105,56523849860059964751527999),(107,103371643597288691664085014),(110,3394610785512663367712),(111,4243246565351491977242),(113,32342566113845914806902846),(114,108203104102101054196080678),(115,13651644583309428244530),(117,842261101517365390),(118,5756032729822767071264),(119,36574286183411974834413593),(121,1360014),(122,528181378281776867204016186344669364633632),(123,8523238035799848173710),(125,5132063681232065224090332623781913),(127,12886147105),(129,12214329398),(131,34760676007492755315474454),(133,105563585888289),(139,9334759629665683824691),(141,2880386923175431233051237208563738),(143,5111781273140382489432462289461273),(144,309519769796362775329958772768),(147,84672664223889),(148,203417369329699),(150,16980517099),(151,94018043199622),(152,842273747645841542),(154,1499286),(158,1324087979945549830),(165,487302628405056768855263910076631046242310),(175,129205167079563),(176,128655344099466),(180,13873068541700488462426),(183,1884262),(186,508955141706596384),(192,36574175403855696391241760),(209,76171476905389819678933024),(216,16912195662),(228,136354877866095),(232,1245208),(234,846820506821127387566534443087),(245,13355938164155175542861),(248,940931148534558564588705980448),(253,1932092624492707862),(277,126452226637917),(283,14499591248083033849922),(284,78),(297,1974465),(302,138553901154415),(304,14351864145614343323654),(312,129207784259722),(314,12322920488329584156742),(315,2515266406971510306941989988876316),(317,4464607512378418135065),(318,126941195970631135958482956),(320,4464607510180603084832),(333,1585333594590093344),(338,16644243545),(355,87971266215951),(386,16174629009),(400,720660613043437703),(402,16980123835),(415,132502963200105),(419,16107307089),(431,131957100691567),(441,37783396492997435614281784),(452,79170877661263),(465,126456320352314),(467,508957341333971006),(469,108202919603130170765598758),(482,921139219441970303187357958226),(485,235),(488,15772434570),(495,1540278906819895321),(496,90),(501,1035911484024758359),(504,4464526432741718720537),(531,14499438098204019736582),(540,1135033558256771143),(544,3547417),(548,14499591230488700059682),(554,126456722677824),(556,103371643597287042329468950),(557,1338782651207984607975840436797446),(563,16108011631),(564,14942313105852063088706),(567,15705358447),(569,3547457),(572,1035908187906162790),(575,15052993570294320398402),(577,2031705),(583,3514703),(588,3514711),(590,100063276326966),(591,3416411),(594,3514715),(603,105562780581921),(606,105562780680225),(607,702645110793838625),(608,105563317551137),(609,3481959),(610,126456723005504),(612,16106864721),(616,4612181464420083810336),(623,3416435),(632,12765664862997775466522),(636,12765664863547799822362),(639,1121530462130856089),(648,124806851911818),(660,102816619479187),(690,1490998),(699,86),(743,1572928),(796,12322934004626561294410),(800,3383655),(802,3481963),(822,846851936235817990384456908807),(827,80273610948694),(832,3481935),(833,3383643),(838,3449175),(839,3383639),(845,3416445),(847,12618036865563303231567),(862,15435948118),(866,3383667),(871,3449191),(882,4612181464419681255486),(883,2028466290842674116885172300431366),(897,12618090910408166268950),(898,12618090910408166268998),(910,132502292406414),(914,80273879416966),(919,84122774093914),(940,100949364703452945466384398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2071452,get4 s2071452 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2071452 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9d40f5837d04f9 0x8dc224804d04de 0x95c09e8451084e 0x54c0438089010a) (w 0x2cc05883410676 0x110434084c30c8a 0x116424d84970d1a 0xcdc00e8057081a)) (q (w 0x3418d82390492 0xa416f85368073 0x19040a540498022 0x1c405784ad04de) (w 0x7402b8239081a 0x183418d8579002e 0x1c7428e404d801a 0x13411c82a10992))) (q (q (w 0xe4049813f00be 0x14dc25f860d0092 0x7c2bc86070aa6 0x25405d8019002e) (w 0x4401481b90b9e 0x7401180d501b6 0x5e11c8249066e 0xbc00b807d0105)) (q (w 0x41402240178046 0x14ec305855704d6 0x17c04580f70c52 0xa42e78239014e) (w 0x8c06a80c30022 0x18c23c4019803a 0x7e01180d901b6 0x17c00c80f707d5)))) (q (q (q (w 0xa4011801f014e 0x20a00bc0170022 0x5c03e807f0a22 0x3ca00bc02301b6) (w 0x19dc00cc05f027e 0x8c06d80d9002e 0x64294812e802f 0x4c200fc02302b2)) (q (w 0x8c00f81e900d2 0x34a00fc019002e 0x7c0d681ab0032 0x40c00b80230022) (w 0xb2008c01d00ae 0xbd43ac801300de 0x168c30a85810c5e 0x127c340824b059a))) (q (q (w 0x304062802101c6 0x31c1358395061a 0x3415b82db05ba 0xf2c31440138022) (w 0xc34146401780c6 0x4a4373401985de 0x137c34080610032 0x31404d809d093e)) (q (w 0x9241cb804b0182 0xadc16c82db002e 0x442bb80630026 0x5c1e585a4802f) (w 0x3442bb80630026 0x7600780ba802f 0x5e1f080170471 0x49409583ab0b01))))) (q (q (q (q (w 0x861f585fa803f 0x162011c01100a5 0x33401e80cf004a 0x18c42ab8261006e) (w 0x160437282ff005a 0xadc06382f70c2a 0x123c33684a509e2 0x182c382824304d6)) (q (w 0x17ec31480530932 0x62012c00d0022 0xadc0358025059a 0x14c25284f1091e) (w 0x18a430585fb04d6 0xb1c3ac40198022 0x8418680a30226 0x155c00c84590026))) (q (q (w 0x129427880c305fe 0x14c063848f0932 0x182c13585fb056e 0x4e00886290bd2) (w 0x44c04f83210e49 0x30c17f85570012 0xf7c27882ef0a76 0x14c0098499094a)) (q (w 0x182c2fd82b70b46 0x241e840198022 0x14404a801908de 0xb6c16c80548043) (w 0x12c167809d0136 0x14c00c84990512 0x17ec15b80510b46 0x8200cc0110c16)))) (q (q (q (w 0x1ea00cc0190516 0x97417e85fb002e 0x2542378467000a 0x94c2e840218c16) (w 0x741bb85bd011a 0xadc372826306de 0x18c430582fd0bf6 0x960088095000a)) (q (w 0x242014c01100cd 0x44052402f8022 0xe60088372806f 0x2d201ec01109a1) (w 0x4405b40458022 0x12e00883a68093 0x302026c011017d 0x4406240518022))) (q (q (w 0x156006827680a7 0x11fa02bc00d08d1 0x341304059801a 0xee006803a80bf) (w 0xfc2033c0110191 0x440f840698022 0x1b600880ca80d7 0x5d2037c0110501)) (q (w 0x440c040718022 0xe008800280eb 0x3b203ec01101c5 0x44077407f8022) (w 0x21600881a28107 0x116a043c01101e9 0x4400d4089801a 0x36006802c8037)))))) (q (q (q (q (q (w 0x41a016c0110241 0x4408d408b8022 0x176008805c811b 0x3ea048c0110151) (w 0x4408f409b8022 0x13e008804e813b 0x1e204fc01104f5 0x4405640798022)) (q (w 0x1761c9805c8023 0x14e07284c300a5 0x11401183b903f5 0x1160df80990106) (w 0x56000810d0029 0x8aa03dc2fd00f5 0x20e0d8825d072e 0x152001c2f70005))) (q (q (w 0xa6c01c80a1052e 0xa940e1809f00de 0x13ac25680ab0c22 0x74201cc6070092) (w 0x59c019402b8056 0x70c03a8029005e 0x19c12184550c5e 0x1dc01c40298e0a)) (q (w 0x18442db85cb0386 0x11b401184990052 0x18c00f804909d6 0xbe2bb804d0d9e) (w 0xbc021849d03a9 0xac03184590132 0xbe2bb80230932 0x171c019c09b0109)))) (q (q (q (w 0xbc2bb802b0086 0x17c402285988073 0x15dc015802f0072 0x1c140878454805f) (w 0xe601584c100c6 0x26402287030c21 0xbc01c80430aca 0x8c24c802b0aee)) (q (w 0x70c0018604805f 0x17d42e4803d006e 0x11642f240038c06 0x1560158703008b) (w 0x8c24c801f0051 0x1b3c02484eb08da 0x1c1422a8033009a 0xc03180230932))) (q (q (w 0x184a014c02b0086 0x172c1e7804f0036 0xc01481690c22 0x124275802b0086) (w 0x167403385a28007 0x26402a401b8b32 0xc2bb80630036 0xe01184990056)) (q (w 0x10c192809d0ac9 0xbc00185770072 0xe01580230932 0xa600180630391) (w 0x20c12e81ef00d1 0x119c1d184c5000a 0xc031809508de 0x57a017c0290086))))) (q (q (q (q (w 0x25423780bb0102 0xbe001802f00c6 0x6fc02383970041 0x11bc233801b000a) (w 0xac0148063012a 0x5401785770006 0x18c29d400381a2 0x14cc29a802b00ce)) (q (w 0xc0e840158a6e 0x8604580448007 0xb4008812d0871 0x1c14033801300e2) (w 0xac1f080230932 0xf442f540298aee 0x139401a83c50636 0xbec006805700be))) (q (q (w 0x24c04b824705f2 0x22c3828037007a 0x15c42f285e9056e 0x137c03085770052) (w 0xac01180510932 0x18c04a800307ce 0xe5c03d860a8007 0x2240eb8086801b)) (q (w 0xce401f83c100be 0x13e41ef8093012e 0xadc381870501ba 0x342b885e50bd2) (w 0x1b1434d806b00c2 0x12bc239868f0d06 0x97403984b9095a 0x131423380050106)))) (q (q (q (w 0xac00186bd08de 0x3fc0688063012a 0x26434680208007 0x2e4068801b009a) (w 0xac00180430aee 0xe0688015004e 0x8e2002c0a30269 0x1c27f400d80ce)) (q (w 0x15dc00682d70906 0x4c1f080030146 0x18c1e5846f000f 0x160028002801b) (w 0x6c200ac0670711 0x54010c0e7022e 0xdc02884df00fe 0x1040b0401580da))) (q (q (w 0x16c182818700ca 0x1b414a80150232 0xc00980170036 0x342bb83cb00c6) (w 0xa61e5806308de 0x61c01880eb025d 0xa5408c805b060a 0x4c00d806d002a)) (q (w 0x15dc1e58017001e 0x18c014800d0006 0x361e5806308de 0x18c006835f000d) (w 0x842a740078796 0x4403c803700e2 0x14426f80170036 0xf2c031800d06be))))))) (q (q (q (q (w 0x12f2003c0070aee 0x16da006c4b700ce 0x3404885b300ce 0x15942bb8101004a) (w 0x25400e8017000e 0x37a007c00500c6 0x182c00c804b0016 0x8c24785e90b7a)) (q (w 0x23406181268017 0x171c2d9808f002b 0x15942bb806701ae 0x18c0118499000e) (w 0xc02d8005002e 0x1cbc00a85b68033 0x3402d80190b96 0x55400780110016))) (q (q (w 0x5c004801d04e2 0x15dc03180950006 0x9c00380050aca 0x17419f80528013) (w 0x61c38e81550276 0x162005c05b060a 0xac4133803b069e 0x18e414f833b0576)) (q (w 0x7c124869f08b2 0x1b3c0118499091e 0x49a007c31b009a 0x6404580d5011e) (w 0x44007810b0bca 0x4c030800d0016 0xc02884df002e 0x2f4002857700c6)))) (q (w 0x2423780070012 0x1f405e400380c6 0x8e40b783e10796 0x18c1298001068e) (w 0x6880030aee 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h86 h87 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2071452 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1548 u86 86) u90 90),(R (R Z3224 u125 125) u128 128),(R Z4121 u107 107)⟩,⟨(R u65 Z452 65),(R u98 Z1943 98),Z3654,(R u65 Z452 65)⟩,⟨Z777,Z2339,Z3881,Z777⟩,⟨(R Z1203 u23 23),Z2768,Z4005,(R Z1203 u23 23)⟩⟩,⟨⟨(R u65 Z126 65),Z1649,(R u63 (R u48 Z3274 48) 63),Z4147⟩,⟨(R u79 Z543 79),(R u48 Z2020 48),Z3737,(R u79 Z543 79)⟩,⟨Z817,(R Z2537 u97 97),Z3912,Z817⟩,⟨Z1344,Z2872,Z4043,Z1344⟩⟩,⟨⟨(R u65 Z226 65),Z1746,Z3439,(R u65 Z226 65)⟩,⟨Z617,(R u34 Z2125 34),Z3787,Z617⟩,⟨(R u87 Z961 87),(R Z2620 u59 59),Z3938,(R u87 Z961 87)⟩,⟨Z1410,(R (R Z2938 u59 59) u61 61),Z4061,Z1410⟩⟩,⟨⟨Z356,(R u98 Z1840 98),Z3579,Z356⟩,⟨Z677,Z2233,Z3837,Z677⟩,⟨(R Z1074 u86 86),(R Z2697 u84 84),Z3960,(R Z1074 u86 86)⟩,⟨Z1490,Z2992,Z4095,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 Z1560 63),(R u63 Z3234 63),(R Z4126 u109 109)⟩,⟨Z472,Z1971,Z3682,Z472⟩,⟨(R u48 Z792 48),Z2354,Z3885,(R u48 Z792 48)⟩,⟨Z1235,(R Z2804 u86 86),Z4009,Z1235⟩⟩,⟨⟨Z139,(R (R Z1656 u95 95) u128 128),Z3321,Z4153⟩,⟨(R Z562 u107 107),(R u48 Z2031 48),Z3745,(R Z562 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2557 18) 34),Z3918,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1367 u59 59),Z2883,Z4047,(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),Z1763,Z3488,(R u65 Z238 65)⟩,⟨Z627,(R u98 Z2158 98),Z3801,Z627⟩,⟨(R u18 Z972 18),(R (R Z2646 u119 119) u123 123),Z3944,(R u18 Z972 18)⟩,⟨Z1426,(R Z2962 u123 123),(R Z4068 u107 107),Z1426⟩⟩,⟨⟨Z406,Z1856,Z3610,Z406⟩,⟨Z697,(R (R Z2270 u107 107) u112 112),Z3854,Z697⟩,⟨(R u18 Z1089 18),(R Z2722 u61 61),Z3986,(R u18 Z1089 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3086,(R Z4108 u103 103),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1618,(R u63 Z3265 63),(R Z4131 u109 109)⟩,⟨Z515,(R Z1983 u47 47),Z3716,Z515⟩,⟨(R u48 Z797 48),(R u48 (R Z2458 u47 47) 48),Z3899,(R u48 Z797 48)⟩,⟨Z1274,(R u63 Z2814 63),Z4016,Z1274⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1668 1) 34),Z3328,Z4157⟩,⟨Z588,Z2067,Z3760,Z588⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2583 82) 98),Z3925,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2909 u119 119) u128 128),Z4051,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R (R (R Z1793 u97 97) u103 103) u107 107),Z3500,Z300⟩,⟨(R u79 Z645 79),(R (R Z2193 u47 47) u59 59),Z3823,(R u79 Z645 79)⟩,⟨(R u18 Z985 18),Z2654,(R Z3950 u107 107),(R u18 Z985 18)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2968,Z4073,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3618,(R u1 Z424 1)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2299 u47 47) u61 61),Z3866,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u87 Z1161 87),(R (R Z2748 u119 119) u125 125),(R Z3993 u103 103),(R u87 Z1161 87)⟩,⟨Z1513,(R (R Z3118 u123 123) u128 128),(R Z4112 u103 103),Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1632,(R u63 Z3269 63),Z4143⟩,⟨Z522,Z2014,Z3722,Z522⟩,⟨(R u79 Z808 79),Z2488,(R Z3906 u103 103),(R u79 Z808 79)⟩,⟨(R Z1285 u90 90),Z2859,(R Z4038 u103 103),(R Z1285 u90 90)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1735 98),Z3339,(R u1 Z206 1)⟩,⟨Z608,Z2077,Z3764,Z608⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2606,Z3933,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1394,Z2922,Z4057,Z1394⟩⟩,⟨⟨(R u87 Z332 87),Z1824,Z3553,(R u87 Z332 87)⟩,⟨(R u79 Z656 79),(R u48 Z2224 48),Z3830,(R u79 Z656 79)⟩,⟨(R u87 Z1063 87),Z2670,Z3956,(R u87 Z1063 87)⟩,⟨(R Z1470 u61 61),Z2978,Z4077,(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1917 34),Z3633,(R u65 Z446 65)⟩,⟨(R u79 Z761 79),(R u48 Z2330 48),Z3875,(R u79 Z761 79)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2755,(R Z3997 u109 109),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1529,(R Z3198 u61 61),(R Z4117 u107 107),Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1551 u86 86) u90 90),(R (R Z3225 u125 125) u128 128),(R Z4122 u107 107)⟩,⟨Z455,Z1961,Z3674,Z455⟩,⟨Z788,(R u48 Z2342 48),Z3882,Z788⟩,⟨(R u87 Z1216 87),Z2773,Z4006,(R u87 Z1216 87)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1653 u95 95),Z3317,Z4148⟩,⟨(R u79 Z544 79),Z2021,Z3738,(R u79 Z544 79)⟩,⟨Z830,(R Z2538 u97 97),Z3913,Z830⟩,⟨Z1358,Z2878,Z4044,Z1358⟩⟩,⟨⟨(R u65 Z231 65),Z1751,Z3445,(R u65 Z231 65)⟩,⟨Z618,(R u98 Z2145 98),Z3789,Z618⟩,⟨(R u87 Z962 87),(R (R Z2641 u119 119) u123 123),Z3939,(R u87 Z962 87)⟩,⟨Z1413,(R (R Z2959 u123 123) u125 125),Z4062,Z1413⟩⟩,⟨⟨Z378,Z1852,Z3582,Z378⟩,⟨Z692,(R u48 Z2240 48),Z3840,Z692⟩,⟨(R u18 Z1081 18),(R Z2699 u84 84),Z3983,(R u18 Z1081 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3013 u90 90),(R (R Z4103 u103 103) u107 107),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z1566 63),(R u63 Z3236 63),(R Z4127 u109 109)⟩,⟨Z486,Z1974,Z3683,Z486⟩,⟨(R u48 Z793 48),(R (R Z2377 u109 109) u112 112),Z3886,(R u48 Z793 48)⟩,⟨Z1248,(R Z2805 u86 86),Z4010,Z1248⟩⟩,⟨⟨Z146,(R (R Z1657 u95 95) u128 128),Z3323,Z4154⟩,⟨Z565,(R (R Z2059 u103 103) u112 112),Z3756,Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2560 18) 34),Z3921,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1369,Z2884,Z4048,Z1369⟩⟩,⟨⟨(R u65 Z239 65),Z1764,Z3489,(R u65 Z239 65)⟩,⟨Z628,(R u98 Z2160 98),Z3806,Z628⟩,⟨(R u18 Z974 18),Z2647,Z3946,(R u18 Z974 18)⟩,⟨Z1427,(R (R Z2964 u123 123) u125 125),(R Z4069 u109 109),Z1427⟩⟩,⟨⟨(R u1 Z417 1),Z1866,Z3613,(R u1 Z417 1)⟩,⟨Z720,(R (R Z2271 u107 107) u112 112),Z3858,Z720⟩,⟨(R u18 Z1094 18),(R Z2724 u61 61),Z3987,(R u18 Z1094 18)⟩,⟨Z1500,(R Z3092 u59 59),(R Z4109 u103 103),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1629,(R u63 Z3266 63),(R Z4132 u109 109)⟩,⟨Z516,(R Z1984 u47 47),Z3718,Z516⟩,⟨(R u79 Z804 79),(R u48 (R Z2459 u47 47) 48),Z3901,(R u79 Z804 79)⟩,⟨Z1277,(R u63 Z2817 63),Z4034,Z1277⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u34 (R u1 Z1669 1) 34),Z3333,Z4158⟩,⟨Z590,Z2070,Z3761,Z590⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2586 82) 98),(R Z3928 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R Z4053 u103 103),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z304,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3505,Z304⟩,⟨(R u79 Z646 79),(R (R Z2195 u47 47) u59 59),Z3826,(R u79 Z646 79)⟩,⟨(R u18 Z986 18),Z2664,(R Z3951 u109 109),(R u18 Z986 18)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2969,Z4074,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1906 34),Z3619,(R u65 Z434 65)⟩,⟨(R u79 Z755 79),(R (R Z2300 u47 47) u61 61),Z3868,(R u79 Z755 79)⟩,⟨(R u87 Z1167 87),(R (R Z2750 u119 119) u125 125),(R Z3994 u103 103),(R u87 Z1167 87)⟩,⟨Z1516,(R (R Z3119 u123 123) u128 128),(R Z4113 u103 103),Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1643,(R u63 (R u48 Z3270 48) 63),Z4144⟩,⟨Z528,(R u48 Z2016 48),Z3724,Z528⟩,⟨(R u79 Z809 79),Z2499,(R Z3907 u107 107),(R u79 Z809 79)⟩,⟨(R Z1286 u90 90),Z2865,(R Z4039 u107 107),(R Z1286 u90 90)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1737 98),Z3341,(R u1 Z207 1)⟩,⟨Z612,Z2080,Z3774,Z612⟩,⟨Z917,(R Z2615 u59 59),Z3934,Z917⟩,⟨Z1397,(R (R Z2933 u59 59) u61 61),Z4058,Z1397⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u98 Z1828 98),Z3559,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u79 Z658 79),(R u48 Z2228 48),Z3831,(R u79 Z658 79)⟩,⟨(R u87 Z1064 87),Z2671,Z3957,(R u87 Z1064 87)⟩,⟨(R Z1473 u61 61),Z2984,Z4078,(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1924 34),Z3635,(R u65 Z447 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u48 Z2331 48),Z3876,(R u111 (R u79 Z763 79) 111)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2762,(R Z3998 u109 109),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1530,(R Z3199 u61 61),(R Z4118 u107 107),Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1552 u86 86) u90 90),(R (R Z3226 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨Z460,Z1964,Z3675,Z460⟩,⟨Z789,(R u48 Z2344 48),Z3883,Z789⟩,⟨(R u87 Z1217 87),Z2778,Z4007,(R u87 Z1217 87)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1654 u95 95) u128 128),Z3318,Z4150⟩,⟨(R u79 Z550 79),(R u48 Z2028 48),Z3739,(R u79 Z550 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2539 u97 97),Z3914,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1363 u59 59),Z2880,Z4045,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1752,Z3449,(R u65 Z232 65)⟩,⟨Z624,(R u98 Z2148 98),Z3791,Z624⟩,⟨Z963,(R (R Z2642 u119 119) u123 123),Z3941,Z963⟩,⟨Z1414,(R (R Z2960 u123 123) u125 125),Z4063,Z1414⟩⟩,⟨⟨Z403,Z1854,Z3591,Z403⟩,⟨Z693,(R u48 Z2241 48),Z3848,Z693⟩,⟨(R u18 Z1083 18),Z2706,Z3984,(R u18 Z1083 18)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3015 u90 90),(R (R Z4104 u103 103) u109 109),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1574 u15 15) u23 23),(R u63 Z3245 63),(R Z4128 u109 109)⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1979 u47 47),Z3684,(R (R Z510 u66 66) u90 90)⟩,⟨(R u48 Z795 48),(R u48 Z2446 48),Z3895,(R u48 Z795 48)⟩,⟨Z1256,(R u63 Z2808 63),Z4012,Z1256⟩⟩,⟨⟨Z158,(R u34 (R u1 Z1663 1) 34),Z3325,Z4155⟩,⟨Z571,Z2064,Z3758,Z571⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u18 Z2561 18) 34),Z3923,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1375,(R (R Z2906 u119 119) u128 128),Z4049,Z1375⟩⟩,⟨⟨Z255,Z1765,Z3495,Z255⟩,⟨Z638,Z2179,Z3808,Z638⟩,⟨(R u18 Z981 18),Z2652,Z3947,(R u18 Z981 18)⟩,⟨Z1430,Z2965,Z4071,Z1430⟩⟩,⟨⟨(R u1 Z420 1),Z1867,Z3614,(R u1 Z420 1)⟩,⟨(R u79 Z751 79),Z2285,Z3860,(R u79 Z751 79)⟩,⟨(R u87 Z1156 87),(R Z2726 u61 61),Z3988,(R u87 Z1156 87)⟩,⟨Z1503,(R Z3094 u59 59),(R Z4110 u103 103),Z1503⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1630,(R u63 (R u48 Z3267 48) 63),Z4141⟩,⟨Z520,Z2011,Z3719,Z520⟩,⟨(R u79 Z805 79),(R u48 (R Z2460 u47 47) 48),Z3902,(R u79 Z805 79)⟩,⟨Z1280,(R u63 Z2820 63),Z4035,Z1280⟩⟩,⟨⟨Z194,(R u34 Z1724 34),Z3335,Z4165⟩,⟨Z591,Z2071,Z3762,Z591⟩,⟨(R u18 Z885 18),(R u98 (R u82 Z2587 82) 98),(R Z3929 u107 107),(R u18 Z885 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2912,(R Z4054 u107 107),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z307,(R u34 Z1802 34),Z3517,Z307⟩,⟨(R u79 Z647 79),(R (R Z2196 u47 47) u59 59),Z3828,(R u79 Z647 79)⟩,⟨Z1023,Z2665,Z3954,Z1023⟩,⟨Z1447,Z2972,Z4075,Z1447⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1910 34),Z3620,(R u65 Z440 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2302 u47 47) u61 61),Z3873,(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z3995 u107 107),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1519,(R (R Z3120 u123 123) u128 128),(R (R Z4114 u107 107) u109 109),Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1644,(R u63 Z3271 63),Z4145⟩,⟨Z532,Z2017,Z3733,Z532⟩,⟨(R u79 Z811 79),Z2513,(R Z3908 u109 109),(R u79 Z811 79)⟩,⟨(R u18 Z1297 18),Z2866,(R Z4040 u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1740 98),Z3390,(R u1 Z211 1)⟩,⟨Z614,Z2083,Z3784,Z614⟩,⟨(R Z938 u23 23),(R Z2616 u59 59),Z3935,(R Z938 u23 23)⟩,⟨Z1402,(R (R Z2934 u59 59) u61 61),Z4059,Z1402⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z1837 98),Z3575,(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z669 u109 109),(R u48 Z2229 48),Z3833,(R Z669 u109 109)⟩,⟨(R u87 Z1065 87),Z2678,Z3958,(R u87 Z1065 87)⟩,⟨Z1478,Z2989,(R Z4081 u107 107),Z1478⟩⟩,⟨⟨(R u65 Z449 65),Z1929,Z3639,(R u65 Z449 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u48 Z2332 48),Z3878,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1182,Z2763,Z4003,Z1182⟩,⟨Z1536,(R Z3200 u61 61),(R Z4119 u107 107),Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 Z1557 63),(R (R Z3227 u125 125) u128 128),(R Z4125 u109 109)⟩,⟨Z471,Z1970,Z3680,Z471⟩,⟨(R u48 Z790 48),(R u48 Z2345 48),Z3884,(R u48 Z790 48)⟩,⟨(R u87 Z1218 87),Z2781,Z4008,(R u87 Z1218 87)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1655 u95 95) u128 128),Z3319,Z4152⟩,⟨(R u79 Z555 79),(R u48 Z2029 48),Z3741,(R u79 Z555 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u18 Z2551 18) 34),Z3915,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1364 u59 59),Z2881,Z4046,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),Z1754,Z3458,(R u65 Z237 65)⟩,⟨Z625,(R u98 Z2151 98),Z3794,Z625⟩,⟨(R Z967 u84 84),(R (R Z2645 u119 119) u123 123),Z3942,(R Z967 u84 84)⟩,⟨Z1415,(R (R Z2961 u123 123) u125 125),(R Z4067 u103 103),Z1415⟩⟩,⟨⟨Z404,Z1855,Z3596,Z404⟩,⟨Z694,(R u48 Z2242 48),Z3849,Z694⟩,⟨(R u18 Z1087 18),(R Z2721 u61 61),Z3985,(R u18 Z1087 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3071,(R Z4107 u103 103),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1606,(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),(R Z4129 u109 109)⟩,⟨Z512,(R Z1982 u47 47),Z3686,Z512⟩,⟨(R u48 Z796 48),(R u48 (R Z2456 u47 47) 48),Z3896,(R u48 Z796 48)⟩,⟨Z1273,(R u63 Z2811 63),Z4014,Z1273⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1666 1) 34),Z3327,Z4156⟩,⟨Z587,Z2065,Z3759,Z587⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2577 82) 98),Z3924,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1381,(R (R Z2907 u119 119) u128 128),Z4050,Z1381⟩⟩,⟨⟨Z262,Z1766,Z3496,Z262⟩,⟨(R Z639 u15 15),(R (R Z2191 u47 47) u59 59),Z3817,(R Z639 u15 15)⟩,⟨(R u18 Z983 18),Z2653,(R Z3949 u103 103),(R u18 Z983 18)⟩,⟨Z1439,Z2966,Z4072,Z1439⟩⟩,⟨⟨(R u1 Z423 1),Z1868,Z3616,(R u1 Z423 1)⟩,⟨(R u79 Z752 79),(R (R Z2297 u47 47) u61 61),Z3861,(R u79 Z752 79)⟩,⟨(R u87 Z1158 87),(R (R Z2747 u119 119) u125 125),Z3991,(R u87 Z1158 87)⟩,⟨Z1504,(R Z3096 u59 59),(R Z4111 u103 103),Z1504⟩⟩⟩,⟨⟨⟨Z88,Z1631,(R u63 Z3268 63),Z4142⟩,⟨Z521,(R u48 Z2013 48),Z3721,Z521⟩,⟨(R u79 Z806 79),(R u48 Z2461 48),Z3903,(R u79 Z806 79)⟩,⟨(R Z1282 u90 90),(R u63 Z2823 63),Z4036,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R Z1729 u2 2) 34),Z3337,Z4167⟩,⟨Z603,Z2076,Z3763,Z603⟩,⟨(R u18 (R Z900 u2 2) 18),Z2594,(R Z3930 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2920,(R Z4055 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u34 Z1815 34),Z3546,(R (R Z321 u15 15) u23 23)⟩,⟨Z650,Z2223,Z3829,Z650⟩,⟨(R Z1044 u23 23),Z2666,Z3955,(R Z1044 u23 23)⟩,⟨Z1453,Z2977,Z4076,Z1453⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1916 34),Z3632,(R u65 Z443 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2329,Z3874,(R u111 (R u79 Z759 79) 111)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2753,(R Z3996 u107 107),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1520,Z3177,(R Z4116 u107 107),Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1646,(R u63 (R u48 Z3272 48) 63),Z4146⟩,⟨(R u79 Z539 79),(R u48 Z2019 48),Z3735,(R u79 Z539 79)⟩,⟨Z815,Z2525,Z3911,Z815⟩,⟨(R u18 Z1303 18),Z2869,Z4042,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1742 98),Z3399,(R u1 Z212 1)⟩,⟨Z616,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3786,Z616⟩,⟨(R u87 Z960 87),(R Z2619 u59 59),Z3936,(R u87 Z960 87)⟩,⟨Z1404,(R (R Z2935 u59 59) u61 61),Z4060,Z1404⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u98 Z1839 98),Z3578,(R u87 (R u79 Z343 79) 87)⟩,⟨Z671,(R u48 Z2230 48),Z3835,Z671⟩,⟨Z1069,(R Z2696 u84 84),Z3959,Z1069⟩,⟨Z1481,Z2991,Z4093,Z1481⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1937 98),Z3641,(R u65 Z450 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 Z2333 48),Z3880,(R (R u79 Z771 79) u95 95)⟩,⟨Z1199,Z2767,Z4004,Z1199⟩,⟨Z1542,(R Z3201 u61 61),(R Z4120 u107 107),Z1542⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

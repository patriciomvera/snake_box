import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1070438 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638143177) (lf 3506547) (lf 9518817198302440800262)) (node (lf 47832447049751) (lf 136904298930391) (lf 2031856) (lf 47832447049751)) (node (lf 12416524455) (lf 136904835915977) (lf 12416524455) (lf 12416524455)) (node (lf 1396146674501730326) (lf 136905574121688) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 92918464454791) (lf 14832738445) (lf 119857237147676) (lf 92918464454791)) (node (lf 50031738740763) (lf 122610245066955) (lf 50031738740763) (lf 50031738740763)) (node (lf 1417261) (lf 1071985919098699946) (lf 1417261) (lf 1417261)) (node (lf 136901614297257) (lf 3293443) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 918820095555379338) (lf 15101206673) (lf 16107552814) (lf 918820095555379338)) (node (lf 157232243359766) (lf 1843423) (lf 157232243359766) (lf 157232243359766)) (node (lf 1071953480082833550) (lf 16040943847) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 139100906021037) (lf 3457327) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013707411) (lf 14832836821) (lf 1835109) (lf 12013707411)) (node (lf 1417385) (lf 958565) (lf 1417385) (lf 1417385)) (node (lf 102816619602099) (lf 134706483716275) (lf 102816619602099) (lf 102816619602099)) (node (lf 125358554317000) (lf 3440987) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 1204363) (lf 58829979607051) (lf 3187075) (lf 1204363)) (node (lf 119307280507029) (lf 136903762026649) (lf 119307280507029) (lf 119307280507029)) (node (lf 15637815465) (lf 136904835670185) (lf 15637815465) (lf 15637815465)) (node (lf 100617327796375) (lf 1121530463204868280) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 900812294652502150) (lf 14966988943) (lf 12214255646) (lf 900812294652502150)) (node (lf 981870491076804746) (lf 1810525) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685025453) (lf 132507057873101) (lf 12685025453) (lf 12685025453)) (node (lf 833265998702641304) (lf 3482023) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 25840603750411) (lf 123709085524113) (lf 15033876534) (lf 25840603750411)) (node (lf 123705863938201) (lf 1013431976714764496) (lf 123705863938201) (lf 123705863938201)) (node (lf 132503030849705) (lf 132507057856721) (lf 132503030849705) (lf 132503030849705)) (node (lf 851282596235411612) (lf 3473723) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 12013756563) (lf 1761367) (lf 1966304) (lf 12013756563)) (node (lf 1876141) (lf 2007269) (lf 1876141) (lf 1876141)) (node (lf 6863008549520194945170) (lf 133605831098546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 127008023060679) (lf 3318163) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 2617434119) (lf 1053962173263995018) (lf 16107307024) (lf 2617434119)) (node (lf 7969822186296669536392) (lf 8265118743802991411352) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 58827026571307) (lf 1630362445917470794) (lf 58827026571307) (lf 58827026571307)) (node (lf 100617260679318) (lf 139104597410012) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403045515) (lf 1071978771065159822) (lf 2031646) (lf 10403045515)) (node (lf 10478164998020038606868) (lf 139103322218709) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8707709976289488486540) (lf 139104396091565) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103916399648923) (lf 3359007) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11745239183) (lf 133605092925651) (lf 16644522042) (lf 11745239183)) (node (lf 123156108116112) (lf 63229100089443) (lf 123156108116112) (lf 123156108116112)) (node (lf 797232803100295312) (lf 1085498367919587504) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 499761) (lf 3375425) (lf 499761) (lf 499761))) (node (node (lf 86321931657363) (lf 1540278906820018198) (lf 15436914790) (lf 86321931657363)) (node (lf 30239724216359) (lf 1071984270166999238) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058227) (lf 136905641320629) (lf 12685058227) (lf 12685058227)) (node (lf 1035945575462789254) (lf 3342697) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 13355835527) (lf 15906480331) (lf 15033630744) (lf 13355835527)) (node (lf 32437673631771) (lf 1558296054712582170) (lf 32437673631771) (lf 32437673631771)) (node (lf 8633913991695816810658) (lf 131407546245291) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 3825639449) (lf 1139544861982818492) (lf 3825639449) (lf 3825639449))) (node (node (lf 13624369291) (lf 16174948557) (lf 1966243) (lf 13624369291)) (node (lf 121508719763613) (lf 139103053652125) (lf 121508719763613) (lf 121508719763613)) (node (lf 97318524510351) (lf 16175194347) (lf 97318524510351) (lf 97318524510351)) (node (lf 1548349) (lf 3522847) (lf 1548349) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 1089990970819895442) (lf 16107880534) (lf 6493974569610265067656)) (node (lf 1466531) (lf 1089997568963535010) (lf 1466531) (lf 1466531)) (node (lf 1466419) (lf 1666395641519816786) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 3424599) (lf 1745097) (lf 1745097))) (node (node (lf 1237015) (lf 1777753) (lf 16108011622) (lf 1237015)) (node (lf 127005875314855) (lf 1621353596925313064) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443220149) (lf 136905641074869) (lf 16443220149) (lf 16443220149)) (node (lf 15638012103) (lf 3482023) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1138823) (lf 14564270217) (lf 3539315) (lf 1138823)) (node (lf 100615582834835) (lf 123709622509721) (lf 2064624) (lf 100615582834835)) (node (lf 11342766217) (lf 136904835915945) (lf 11342766217) (lf 11342766217)) (node (lf 1396146124410372118) (lf 136905574121656) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 92919001391241) (lf 15906480269) (lf 15033663516) (lf 92919001391241)) (node (lf 102814874558611) (lf 999920078253867210) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879686315) (lf 1941613) (lf 11879686315) (lf 11879686315)) (node (lf 136901614297241) (lf 3326211) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 918828892453707914) (lf 16174948497) (lf 16644423726) (lf 918828892453707914)) (node (lf 157232243359758) (lf 1827035) (lf 157232243359758) (lf 157232243359758)) (node (lf 1450033) (lf 1958123) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 3522863) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 10403111059) (lf 16443449557) (lf 1876192) (lf 10403111059)) (node (lf 1482921) (lf 1876195) (lf 1482921) (lf 1482921)) (node (lf 133603213615283) (lf 134156727894226) (lf 133603213615283) (lf 133603213615283)) (node (lf 1630279) (lf 3473755) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335435) (lf 14698520779) (lf 3416479) (lf 1335435)) (node (lf 101715631349911) (lf 136904298930377) (lf 101715631349911) (lf 101715631349911)) (node (lf 15637881001) (lf 8855486620552901755048) (lf 15637881001) (lf 15637881001)) (node (lf 101167352135846) (lf 139104664527069) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 9597722763) (lf 1071978771065159878) (lf 14362001438) (lf 9597722763)) (node (lf 981886983818403986) (lf 139103322218715) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15906250925) (lf 139104127639757) (lf 15906250925) (lf 15906250925)) (node (lf 1414163272303001626) (lf 3514795) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 25840603750407) (lf 132505178546321) (lf 16107618358) (lf 25840603750407)) (node (lf 123705863938193) (lf 1013431976714764448) (lf 123705863938193) (lf 123705863938193)) (node (lf 132503030849681) (lf 132507057660081) (lf 132503030849681) (lf 132503030849681)) (node (lf 1135011022429913244) (lf 3506491) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 14161240211) (lf 1540279456911474758) (lf 16242180210) (lf 14161240211)) (node (lf 1876149) (lf 1892455) (lf 1876149) (lf 1876149)) (node (lf 8929043885775664726162) (lf 2007157) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15503909063) (lf 3514795) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 11208302727) (lf 1679437) (lf 10200793112) (lf 11208302727)) (node (lf 7969822190145161576584) (lf 9150562459341049888920) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 32438747488267) (lf 1630362445917274154) (lf 32438747488267) (lf 32438747488267)) (node (lf 1515577) (lf 139104597409980) (lf 1515577) (lf 1515577))) (node (node (lf 11476787339) (lf 1071978771065127054) (lf 1835043) (lf 11476787339)) (node (lf 103914654638235) (lf 139103322218701) (lf 103914654638235) (lf 103914654638235)) (node (lf 1360113478899417102) (lf 132507057627309) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643826858) (lf 3408159) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11745222795) (lf 133605361361107) (lf 1835075) (lf 11745222795)) (node (lf 811043) (lf 106993846205060452603936802) (lf 811043) (lf 811043)) (node (lf 1080961229026328720) (lf 1085498367919390896) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 175925887434800) (lf 3522881) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 99516339658901) (lf 118211661586583) (lf 1966181) (lf 99516339658901)) (node (lf 30239724199943) (lf 1071984270166999206) (lf 30239724199943) (lf 30239724199943)) (node (lf 12148170901) (lf 139104664576213) (lf 12148170901) (lf 12148170901)) (node (lf 1646665) (lf 3441003) (lf 1646665) (lf 1646665)))) (node (node (node (lf 11208417415) (lf 14832771277) (lf 16107372568) (lf 11208417415)) (node (lf 50029859676187) (lf 122610379350227) (lf 50029859676187) (lf 50029859676187)) (node (lf 8633859947400709554314) (lf 1071986469458690218) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 3825541145) (lf 1958111) (lf 3825541145) (lf 3825541145))) (node (node (lf 13624500363) (lf 15101206729) (lf 2031779) (lf 13624500363)) (node (lf 8117288054694580748428) (lf 8265136760400524181660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97318524477583) (lf 16175194343) (lf 97318524477583) (lf 97318524477583)) (node (lf 4094124085) (lf 3178789) (lf 4094124085) (lf 4094124085))) (node (node (lf 7674638247921714299016) (lf 7852433491) (lf 15034171482) (lf 7674638247921714299016)) (node (lf 1859747) (lf 1089999767986790562) (lf 1859747) (lf 1859747)) (node (lf 32439284441139) (lf 1666395641519816754) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745101) (lf 3473751) (lf 1745101) (lf 1745101))) (node (node (lf 30238650343447) (lf 123709622509781) (lf 16108044394) (lf 30238650343447)) (node (lf 8486285992611741450374) (lf 136905372803303) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1499191) (lf 9298262528114529304756) (lf 1499191) (lf 1499191)) (node (lf 13490512009) (lf 3391859) (lf 13490512009) (lf 13490512009))))) (node (node (node (node (lf 1204359) (lf 15638012041) (lf 3342709) (lf 1204359)) (node (lf 100615582834823) (lf 136903762043081) (lf 16644980850) (lf 100615582834823)) (node (lf 15637749927) (lf 136905372803273) (lf 15637749927) (lf 15637749927)) (node (lf 101717107957911) (lf 136905573990584) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 110511187435657) (lf 14966989003) (lf 16107405340) (lf 110511187435657)) (node (lf 120409073868947) (lf 999920078253867162) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992683) (lf 1639370194458083372) (lf 12684992683) (lf 12684992683)) (node (lf 136901614280857) (lf 3350935) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1171471) (lf 132506252353741) (lf 16912859182) (lf 1171471)) (node (lf 157232243326990) (lf 1827031) (lf 157232243326990) (lf 157232243326990)) (node (lf 3288719377) (lf 1958119) (lf 3288719377) (lf 3288719377)) (node (lf 139100905971869) (lf 3424567) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 12013723795) (lf 14564368533) (lf 15436873830) (lf 12013723795)) (node (lf 1876137) (lf 1908965) (lf 1876137) (lf 1876137)) (node (lf 102816619585683) (lf 134156727894194) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430052551) (lf 3490139) (lf 14430052551) (lf 14430052551)))) (node (node (node (lf 1335443) (lf 15772262603) (lf 3383707) (lf 1335443)) (node (lf 6789122479188201341064) (lf 136904298930329) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1400875) (lf 9150634525732254580904) (lf 1400875) (lf 1400875)) (node (lf 101167352135830) (lf 139104664395965) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10403029131) (lf 999913480043151502) (lf 1835038) (lf 10403029131)) (node (lf 981886983818403978) (lf 139103053766869) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15906349229) (lf 139104127639725) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272302936090) (lf 3547567) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 9731956875) (lf 1728595) (lf 15033909306) (lf 9731956875)) (node (lf 123705863905425) (lf 1013431976714698912) (lf 123705863905425) (lf 123705863905425)) (node (lf 132503030833297) (lf 132506789224625) (lf 132503030833297) (lf 132503030833297)) (node (lf 1135011022429847708) (lf 3522875) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 14161436819) (lf 1540279456911474710) (lf 2031840) (lf 14161436819)) (node (lf 1026919682631073954) (lf 1612345848116297798) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 8929061900174174208146) (lf 1675403389523623988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430036103) (lf 3162467) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 10134610055) (lf 14027432139) (lf 100065759117336) (lf 10134610055)) (node (lf 7969822190145161560200) (lf 1558296054712647754) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 58827831894059) (lf 1630361895557480490) (lf 58827831894059) (lf 58827831894059)) (node (lf 3825655861) (lf 139104597278908) (lf 3825655861) (lf 3825655861))) (node (node (lf 13624270987) (lf 1071978770662473870) (lf 1835171) (lf 13624270987)) (node (lf 121506840682651) (lf 139103322218653) (lf 121506840682651) (lf 121506840682651)) (node (lf 1360113478899384334) (lf 139104127393965) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103366643826842) (lf 3440927) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 97317584773263) (lf 981902380739747986) (lf 1966147) (lf 97317584773263)) (node (lf 1368227) (lf 133606435250403) (lf 1368227) (lf 1368227)) (node (lf 1080961229026295952) (lf 1085498367650955440) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 811075) (lf 3547567) (lf 811075) (lf 811075))) (node (node (lf 117108525703317) (lf 999917878962176198) (lf 1966309) (lf 117108525703317)) (node (lf 56628540203047) (lf 1071984270166769830) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443154611) (lf 139104933028053) (lf 16443154611) (lf 16443154611)) (node (lf 14027399367) (lf 3457387) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355901063) (lf 15906513101) (lf 16644243480) (lf 13355901063)) (node (lf 50029725442067) (lf 121510733439179) (lf 50029725442067) (lf 50029725442067)) (node (lf 8633913990596238000266) (lf 1071986469458493610) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136901614297269) (lf 1949918) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 7453250302387237781643) (lf 16174948553) (lf 15033810990) (lf 7453250302387237781643)) (node (lf 8117414157133615939724) (lf 9298154428528259072156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8781442908838841073806) (lf 1974511) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 4094124061) (lf 3309861) (lf 4094124061) (lf 4094124061))) (node (node (lf 1204243) (lf 14564368595) (lf 16107913306) (lf 1204243)) (node (lf 10773348927599370633250) (lf 827491) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 32439284424723) (lf 1666395641519685682) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876173) (lf 3490135) (lf 1876173) (lf 1876173))) (node (node (lf 47830836387863) (lf 136903762043093) (lf 16644915306) (lf 47830836387863)) (node (lf 7046766631) (lf 132506789404873) (lf 7046766631) (lf 7046766631)) (node (lf 31339772796951) (lf 136905641238745) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564335817) (lf 3424627) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1335431) (lf 1663051) (lf 3449251) (lf 1335431)) (node (lf 31337759301653) (lf 136904298930389) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416589993) (lf 136905372803241) (lf 12416589993) (lf 12416589993)) (node (lf 101717107859607) (lf 136904768684216) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 900812294115631238) (lf 14966988999) (lf 16644276252) (lf 900812294115631238)) (node (lf 837755303000948874) (lf 999920078253801626) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15906218155) (lf 139104396091627) (lf 15906218155) (lf 15906218155)) (node (lf 136901614182553) (lf 3449251) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 25840603766799) (lf 132505178579089) (lf 117659958689846) (lf 25840603766799)) (node (lf 88521223381137) (lf 123709622460577) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849709) (lf 1958063) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100905906333) (lf 3391803) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 14161207443) (lf 16443482325) (lf 15705309290) (lf 14161207443)) (node (lf 1482925) (lf 1941733) (lf 1482925) (lf 1482925)) (node (lf 133603213631667) (lf 134156727763122) (lf 133603213631667) (lf 133603213631667)) (node (lf 15503794375) (lf 3539291) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 89070240874630) (lf 14698504331) (lf 15033565200) (lf 89070240874630)) (node (lf 7969822190145161576596) (lf 136903761928345) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 32438747504683) (lf 9150666052578913616040) (lf 32438747504683) (lf 32438747504683)) (node (lf 101167352037526) (lf 139104127525053) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624254603) (lf 1071971074081079438) (lf 1966110) (lf 13624254603)) (node (lf 981886983751221386) (lf 139103053766861) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15906218125) (lf 139104396091597) (lf 15906218125) (lf 15906218125)) (node (lf 103916399648939) (lf 3522845) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 9731956871) (lf 63228026216531) (lf 16107651130) (lf 9731956871)) (node (lf 88521156264080) (lf 1013431976446263456) (lf 88521156264080) (lf 88521156264080)) (node (lf 132503030800529) (lf 1085498367919587536) (lf 132503030800529) (lf 132503030800529)) (node (lf 499769) (lf 3350935) (lf 499769) (lf 499769))) (node (node (lf 1220629) (lf 1540279456911376406) (lf 2064608) (lf 1220629)) (node (lf 1368103) (lf 1612345298024710182) (lf 1368103) (lf 1368103)) (node (lf 12416622771) (lf 139104933028083) (lf 12416622771) (lf 12416622771)) (node (lf 15503777927) (lf 3457383) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 11208351879) (lf 14832738507) (lf 117657945423896) (lf 11208351879)) (node (lf 1269787) (lf 1558296054712647706) (lf 1269787) (lf 1269787)) (node (lf 102815948431499) (lf 131407546245323) (lf 102815948431499) (lf 102815948431499)) (node (lf 3825655849) (lf 139104060407996) (lf 3825655849) (lf 3825655849))) (node (node (lf 11476885643) (lf 15101206733) (lf 1966115) (lf 11476885643)) (node (lf 103914386186381) (lf 139103053717661) (lf 103914386186381) (lf 103914386186381)) (node (lf 97318524510375) (lf 8855504637150434525356) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366643761306) (lf 3473695) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 97317584773257) (lf 1089988771796639890) (lf 15034138710) (lf 97317584773257)) (node (lf 1400995) (lf 1053968771944571042) (lf 1400995) (lf 1400995)) (node (lf 1080961228892078224) (lf 1085497268139327664) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1679561) (lf 3408215) (lf 1679561) (lf 1679561))) (node (node (lf 954862087519248530) (lf 999917878962077846) (lf 2031845) (lf 954862087519248530)) (node (lf 100616656707719) (lf 1071983720075411622) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685090997) (lf 139104933028021) (lf 12685090997) (lf 12685090997)) (node (lf 14564270279) (lf 3342701) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 13356032135) (lf 15906611405) (lf 102265050841116) (lf 13356032135)) (node (lf 50031738724379) (lf 121510733439131) (lf 50031738724379) (lf 50031738724379)) (node (lf 8633913991695749628042) (lf 1062978719843958954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101717107875993) (lf 3162371) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 112710479093899) (lf 16175079633) (lf 15369355310) (lf 112710479093899)) (node (lf 8117414157133615890572) (lf 15101321435) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1071953480082866318) (lf 16175194287) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 139100906021045) (lf 3326245) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10403094675) (lf 16443416787) (lf 16644784218) (lf 10403094675)) (node (lf 1384611) (lf 893029) (lf 1384611) (lf 1384611)) (node (lf 63225878470707) (lf 1666395090623021106) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876181) (lf 3391835) (lf 1876181) (lf 1876181))) (node (node (lf 47832447000599) (lf 123709622509769) (lf 16242311282) (lf 47832447000599)) (node (lf 11879653543) (lf 132506789404841) (lf 11879653543) (lf 11879653543)) (node (lf 1396146674501828630) (lf 136905641107641) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638077641) (lf 3473779) (lf 15638077641) (lf 15638077641))))))
set_option maxRecDepth 65536 in
private def p1070438 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2243c1fd03c1 0xec2244c23503ea 0x28406043b1881a 0xf4e1d683d2881b) (w 0xc3a1f7c3a907dd 0x54119448b820a 0x8cc10a8486802b 0xee61d683b8842b)) (q (w 0x12361e083f9076d 0x30a247c0830319 0x85411a44918142 0x124e0b78168842b) (w 0x125609281270725 0xe0224bc327069d 0x3242164499860a 0xe9e1d383c48937))) (q (q (w 0xf1a1d5c3ab0795 0xeac1f243c58816 0xf1e21a800e8757 0xacc158823b03c1) (w 0x8aa165c2cb059e 0xac40f043cb83d6 0x82c15344358566 0xea41e0449d855e)) (q (w 0x2b400480aa8753 0x2ae11b81e08013 0x2b617382e90721 0xed41e0c40707b1) (w 0xed2137c26f07b3 0xeb41e1449f874e 0xabe15781e08787 0xe4a250c1a30319)))) (q (q (q (w 0xefa251c2e705d2 0xe121d2c0dd074a 0xdc0d943bf86de 0xdbc1b244a5836a) (w 0x12a6160839c894f 0xe02255c40b07bd 0x2401e44ad86de 0xf60b980768013)) (q (w 0x1de211809b08b5 0x5ce09a848d0189 0xe0a07dc0d501f5 0x632257c2e505d2) (w 0xd520b2c08302ca 0xc72258c1fd0402 0x8ca259c125025a 0x101c1fe41ef83de))) (q (q (w 0xeec204839e896b 0xfea1cfc0dd0002 0x7d40f843fb8816 0x78211ac2350462) (w 0xeb41e644b7847a 0x36c17182d8875b 0xabe15682ae85b3 0xa7c0db43cd8546)) (q (w 0x29605282a4853f 0xf2425cc3f907e9 0xe5c0bc83908793 0x12f60af81aa8977) (w 0x45418983c90359 0xf261b583928627 0xfca1a5c34b066d 0xd6418883fd080e))))) (q (q (q (q (w 0x101e17e834e87fb 0x104225fc23f0591 0x13062208411828a 0x7821e5c3450795) (w 0x7c11644c384c2 0x4241864017802e 0x78200fc34f06a6 0xe72262c27b04fe)) (q (w 0xa2c0f044c7867a 0x55407081528993 0x5560b781a882a7 0xe041c2810b0615) (w 0x2ae11d80aa8997 0x56e0ad815d073d 0xe4206fc0df001d 0xc241c0415d84c6))) (q (q (w 0xb5e17182d6873f 0x42e1c0810b0709 0xeca266c07d0181 0x127c062440b8816) (w 0xbec1aa44cf82fe 0xf7e20583de89a3 0xa660508299081a 0xf8a205c2870991)) (q (w 0xc5414a83f507f2 0xe40188230852b 0x5fe24f817e87c7 0xfd613683d90189) (w 0x3021fcc2c10879 0x67c0c7426f84de 0xd0c1ce40f781ee 0x13261a48380893f)))) (q (q (q (w 0x8aa1eec3eb07b9 0x8fc00cc2310032 0x135613c838689a7 0x135e115801903e1) (w 0xe6c16281f1045d 0x63400d80fa89b3 0x20406040fb8316 0x13761a184d689b7)) (q (w 0xbda1a0c3410739 0xe02245c2f10916 0xdbc1c844df85f6 0x2ac10684d689c3) (w 0xbe2271c1e10686 0x3f617682ef01fa 0xe42176c3eb07c9 0xb0425f42f98562))) (q (q (w 0xfae0f5827487cb 0x62a25fc2fb069d 0x12a2272c18d0036 0x18401e44e78686) (w 0x18606d82d6807b 0xdea0b6c0d902d9 0x36c16d42d785d2 0x5ae06c816a85b7)) (q (w 0x47208cc0d70231 0x35c08d411d81ae 0x5a606c81688237 0xcda08fc0d7023d) (w 0xb94185433785ce 0xc3e172830e8617 0x1272186c2e50619 0x364249437b8586)))))) (q (q (q (q (q (w 0xf2e16283ca8927 0xc92170c2e106d9 0x34c169432585be 0xb4e173834a81a7) (w 0x3da1a5c2c109a5 0xb0416540f7810a 0xdb61d080008597 0x372000c3a30001)) (q (w 0xef406e43a18776 0xe8e1ea83ae81bb 0xdb21d7c40907d9 0xf3c000436d87d2) (w 0x35606a800e8003 0x3a06dc0db001d 0x36400740d781ae 0xeee21c800e81b3))) (q (q (w 0x3b2007c43b001d 0x2c0764007800e 0x3600680ec8017 0x34e16e81d501a5) (w 0xb4a076c2e305b5 0xcf41a541d5843a 0x2c00380d885a7 0x954036836481b3)) (q (w 0xb7604d84da85b7 0xda21a5c32f003d 0xe7212fc36504be 0xd410843bd8676) (w 0xcda1e7c2330456 0xbe41eac395025a 0xfa6252811a85f3 0x13321f6c0330235)))) (q (q (q (w 0x7c411944098136 0x84421cc0350006 0x600083f08877 0xf561ba83d50721) (w 0xade15b82b903c1 0x5721f8c3a507ed 0x19c12c415d84c2 0xd3a12cc27704ea)) (q (w 0xd420fac1f903ea 0x125a1fbc35303fe 0x7e417943398672 0x80419c449785ee) (w 0x1ac12b433983fa 0x7a412c449d854e 0x59c0c541e983b2 0x13a618281e089a7))) (q (q (w 0x9f6142827d03c1 0xa16147828903c1 0x121e130821b090d 0xe0a24ec49d0545) (w 0xe52275c377033a 0x5aa276c377037e 0x13be0d981b700d2 0xe5a16bc17905ad)) (q (w 0xe52278c32d038e 0x58c1b3412d825a 0x70c15d416386e2 0xdc61b784e10726) (w 0x1382279c3310725 0xabc27ac1e1065e 0xb6c1b1425384a6 0xd140f582f085b7))))) (q (q (q (q (w 0x8ac0fb84d689ef 0x13ee10c839089f3 0x560f6801504ed 0x7b60ec83750995) (w 0xd4a265c37503c1 0xf540f044fd829a 0xce019823087ab 0x31227fc1d90575)) (q (w 0x85c26140c58102 0x14060fc822a8987 0x137225bc239096d 0x78226ec1d7041a) (w 0xc9c19c850382ba 0xe0c08383548a0b 0x1426040840c8a0f 0xbc617882010915))) (q (q (w 0x9aa285c24f04d9 0x93c1fa426b849e 0xeac0d643f580fa 0x7dc19c83ce8757) (w 0xe2c1c0433983ae 0x143e182834f0a1b 0xe02288c3770709 0x10d2289c391090e)) (q (w 0x145616782cd0516 0xcbc1a7837d0721 0x8dc220833d06fb 0x10fc145840b086a) (w 0x145e2218445087a 0x143a19cc33d0671 0x10fc21a8441067a 0x10f422285170592)))) (q (q (q (w 0x8fc220443f8886 0xf9221ec43d087e 0xfe421e443f8556 0x10f604f829687f3) (w 0x110600d806701a9 0xd8a221c10d0265 0x4fa222c26304ba 0x97412a413f828e)) (q (w 0x145e0b883948a1f 0x1ae153806b0545 0x2f605e805f017d 0x2fe0db80690365) (w 0x30a28cc12906a5 0xabc152451b8136 0x11a4121840e8a3b 0xd140f7451f828a))) (q (q (w 0x14860f582f683df 0x11da291c21f0575 0xfec1ae4525895e 0xb9427b847086bb) (w 0x7e413b42e385c6 0x5dc0d444718402 0xb5a293c3850216 0xd9c23542d7871a)) (q (w 0xcd619a83968a53 0x7c2295c1e70869 0x7dc0f8452d83f2 0x14be182834e83e3) (w 0x6bc0b44531867a 0xe4c10b8171063e 0xc7a299c32b0722 0xe441c9829d035e))))))) (q (q (q (q (q (q (w 0xa7e1c7829e853b 0xc7e190839b054d 0xa8618b82a10739 0xa7c1ca81b1063d) (w 0xe7414d83948363 0xa840d88319035e 0xb6c1c18493053a 0x14cc0f0827d0402)) (q (w 0xdbc1b2836300da 0xa0c0d441af888a 0x5a414e82db06e2 0x3ac07282e70a4a) (w 0x1b42998445035e 0x5a61b7836506c6 0x36419681c10725 0xe04249816f05ca))) (q (q (w 0x1b40b483850216 0x1b61b7836506c6 0x5a618d82190641 0x13ba0d7c08104d9) (w 0x4b41c841b18382 0xa0e08581a8825b 0xcda14dc36f0725 0x76415e421f843e)) (q (w 0x87c1ca429d83ae 0xabc15d421f8726 0x99c15b821b086a 0xa8619d8406853f) (w 0xa7e1c9829f072d 0xd4c1ab833b0619 0xddc0df8392857b 0xc5e19e8354861b)))) (q (q (q (w 0x78218cc375096d 0xe4057431f8496 0x8b41cd822e8073 0x72c07381cc845b) (w 0x7360ff830e8397 0x63c0c5806502d9 0xac419b8398845f 0x4140a0432183b6)) (q (w 0x84424443578212 0x7e41c3437183ae 0x9e41c3846c880f 0xde61bc81e0888b) (w 0xa140d280730129 0x4ae09581d480e7 0x12fa0eac26705ad 0xb141f542678676))) (q (q (w 0x36600680d885af 0x14821f5c23d0a61 0xb1400a4489868a 0x7f60fe8338802b) (w 0x1ca0f6c1df03d9 0xb04271407381d6 0x124e19f839c8673 0x29a19bc127066d)) (q (w 0xd42053c003000a 0x8d225fc2e505ce 0x125c18742358076 0x34007430f85e6) (w 0x11de23b80070016 0x11ac22d850b08ad 0xafe15f82a6892f 0x16a021c2230085))))) (q (q (q (q (w 0xcc41cb44e380a2 0x142e020813089df 0x1402290c16101b1 0x13e2185c30b03fe) (w 0x12a2163c2c1058e 0x6c0c64501868e 0xe1200dc16709a6 0x12a2269c37504c2)) (q (w 0x6fc0da4531868a 0x3400380d68a67 0x26604c84208a6b 0x262210c36f0705) (w 0x47c28540998142 0x20403d8416823f 0x3400383c680f7 0x26c20f44178016))) (q (q (w 0x105403e8446883f 0x1234248407b80f6 0x118c20b44158266 0x10560238414882f) (w 0x602223c243062d 0xddc23644918102 0x135424b450b88de 0xe0229bc2fb09ab)) (q (w 0xd9a174c2e905ca 0x11c061453982ce 0x45420a40c38142 0x7be02781ee822b) (w 0x1102047c085011d 0x83c1184441841e 0xbec1c1404d809a 0x836106831c8a77)))) (q (q (q (w 0x97c12a43298652 0xfdc157425586d2 0xda605582c884bf 0xe1a12dc25b05c1) (w 0x69c1978307050a 0xfde1b7839485c3 0x56a29ec301070d 0x43c08980f301e2)) (q (w 0xd6c12d835e81e7 0xe941d7840501a6 0xb5403640d38742 0x12c024836c80db) (w 0x12e03d842a8093 0x4ca089c23f06a9 0xccc274415b891a 0xc7a12dc35306aa))) (q (q (w 0xada12dc25b048e 0xefc21083f70402 0xc7e1f8832485ab 0xd5217fc2ff088d) (w 0xe1a125c2fd0496 0xbf60d18301051e 0xefa192c33d08b1 0x12a422b433384f2)) (q (w 0x5c40bb818a86b7 0x7f60fe843a86db 0x312192c32506b5 0x5fc26d415b82b6) (w 0x11c0ad417f8102 0xc241c3415b828a 0x11921d0c1e106b7 0xd8417943a584ce)))))) (q (q (q (q (q (w 0xeca179c2fb0a76 0xd7628d824f06ba 0x2e605c80b50369 0xa420eac1d50709) (w 0xe141c182610402 0xd86148838684c3 0x90c183814f06a9 0x1ec03f8412875f)) (q (w 0x2c29a426984d2 0x13b41fb816a87e3 0x28e0e180a3016a 0x2d61bb81a50709) (w 0x5ac01e80650121 0x69c08583bf06ea 0xb6a011c0b50046 0x8c06c406586de))) (q (q (w 0x148c14d4023816a 0xba4011440587ee 0xa14195820c8047 0x108416d830300c2) (w 0xb0c162839b06de 0xd72106c4af0512 0x11ac02e80dd0092 0xefc0b5812106d6)) (q (w 0x56405a8023070a 0x108c229843308c2 0xa140d383a08047 0xdd408d83f10656) (w 0x13b41cb8395024e 0x2e40d984a50946 0xcc41a940498386 0x56c20740b9829a)))) (q (q (q (w 0x28c0db810d0892 0x11bc0e1849b018e 0x78419783968147 0xe1c1ba8305056e) (w 0x12dc1be40dd870a 0xa3c1448285056e 0x28c0d1846901ba 0xe6c23781c30946)) (q (w 0x2e605c85208147 0x3d424b82f308c9 0x8c0c1827901de 0x65c0ca83a70782) (w 0xb740bf83b50326 0x5641cd84490102 0x2e4011c0770846 0x10b42348243075e))) (q (q (w 0xb1405180d108c6 0xb0c22d839b08de 0xdd402b825a8147 0x2d41c28091082e) (w 0x125a02bc4630736 0x15c13c8289080a 0x1294054806300be 0xebc16182c5036a)) (q (w 0x6fc20b40578736 0xcc41d2405f8382 0x694248841701ea 0xe9c1e080570326) (w 0x10b404082dd076a 0xebc02f82430846 0x128422440578736 0x1294054805700c6))))) (q (q (q (q (w 0x11a41d7805f036a 0x116c051804901a2 0xfe4161839b08de 0x6ca024c2c508ae) (w 0x12423640578886 0x18e1f481b28093 0xe6c183814f06a1 0x2e60e084ee8147)) (q (w 0x62a051c2e10145 0x346003800b01aa 0x486212809b08b9 0x118c1708331082d) (w 0xd4c12382ba824f 0x13cc198814d06ea 0x5360e0839b0172 0xc74232822504cd))) (q (q (w 0x119c08680f5064e 0x11c08a841502e6 0x103c2348081028a 0x11bc22d844d0892) (w 0x12419283f90736 0x6ba0adc42d0586 0x124412681930666 0x564079836f06ce)) (q (w 0x12f40d581ad08d6 0xed41e283a70782 0x113428481bd0766 0x1124211845b00ee) (w 0x11bc230843308a6 0x5ae161832507f2 0x1240ad80c7085a 0x12bc16a40c788da)))) (q (q (q (w 0x426084815082b7 0x3bc1df80b5045d 0xea41948135050a 0x4541db810d08ce) (w 0xe6c02380c3082a 0x13f420b40c38346 0xe4a077c39b024e 0xa1407d832f02e2)) (q (w 0x3bc1bb80b50a76 0x5460d180a30486 0x54420781450185 0x11bc1fc82c308b6) (w 0x68c2928049089a 0x10b4063846908da 0x6ec069846a8093 0x3cc23281ab00da))) (q (q (w 0x118422480f501e2 0x43c23384530866 0xb14024406d88de 0x95425280da8093) (w 0x14e200dc1670036 0x31e1b783bf0a1e 0x34e1df82890809 0x24c04682650079)) (q (w 0x2c2908532807b 0x63c009803c81b7 0x2ba01ec08509ca 0xe12002c003000a) (w 0x1cc142802506f2 0x9415c8394804b 0x960d28377038a 0xa140f08305070d)))))))) (q (q (q (q (q (q (q (w 0x216183838680e7 0x76403a80270129 0x9e257828500e6 0x9a04ac03109b1) (w 0x68c2578285010a 0x2bc01c809481e3 0x123a002c2c3000a 0x1d4047403980d2)) (q (w 0x12bc1428073004e 0x9e07880f70346 0xe6c1a98109069d 0xc2406c80fa80d3) (w 0x1ce0d184af05fa 0x81407d81890125 0xe141ba81e105fa 0x68c2578285070e))) (q (q (w 0x71c15c833480eb 0x56c03a822e811f 0x39c07081c7011e 0x1cc26540758346) (w 0xa1405a8387070a 0x8ba039c1a3095e 0x24e1c383bf020a 0x8bc005800701a9)) (q (w 0x25625783bf0126 0x1082057c0d901a1 0x6340c7816d020a 0x37c01f80bb0112) (w 0x12bc04a80af01ee 0x23201fc2b90346 0x20c006818f0206 0x68c257803f00e2)))) (q (q (q (w 0x28c12180ee807f 0x15a012c463004a 0x133c1db81590752 0x18a02bc081018a) (w 0x8c031c30d064e 0x90c01280ef029a 0x15c023840f0146 0x11bc0e881cf08d2)) (q (w 0x118c1fc80490892 0x11b4161845b0372 0x8e41be407188ae 0xe6c06e80270572) (w 0x49c1e440278346 0x12940ac816106ba 0x9c211803d078e 0x11a40a8840f008e))) (q (q (w 0x59400d846b08de 0xfe402480710346 0xb0c22d81b908c6 0x119200dc45708da) (w 0x3d41e0815b0a6e 0x15c0b983b50326 0x103c0a28047018a 0x115c04081c3004a)) (q (w 0xbec21084d4807b 0x5cc0c980f508ca 0x2040a2804703a6 0x18c077405788ae) (w 0x90c0a6802300be 0xf4402b840f0146 0xb741da83b10782 0x11bc234803d0846))))) (q (q (q (q (w 0x118c1fc804908b6 0x115c224801b08da 0x70c013401b8586 0x1cc11c80688047) (w 0xaa427680b9024e 0x146c1d984ab052e 0x11c011842300ee 0x11ac0a8824f081e)) (q (w 0x116c23780c708d2 0x115c23183f90092 0x6c23681a302ca 0x53c17f401b8586) (w 0x105403681348047 0x103c0a28047022a 0xb0c22d80a1004a 0xea4234846d08de))) (q (q (w 0xecc1db83c507f6 0x2841fc804909b6 0x6c22682c308b6 0x12012c4570892) (w 0x105c01f80bd01f2 0x142c10e8223045e 0x75c15c8395072e 0x68c03a82d500e6)) (q (w 0x124237846d08c6 0x34a002c0250036 0x3cc0c0846d0326 0x12f40d581ad08d6) (w 0xed423783c5074e 0xfe404082dd0766 0x115c229843308c2 0x6f4161845b0142)))) (q (q (q (w 0x14211801b089a 0x5140618468800b 0xb0c22d844d08c6 0x103c0a88468804f) (w 0x11b423183f9004e 0x14224846f007b 0x5ac23640058036 0x103a012c01b004a)) (q (w 0x3fc081802700b2 0xc401b820d045e 0xfc05b8039078e 0x67c07b80730126) (w 0xfe40e381c5082e 0x6c024846f08da 0x72a013c025000a 0x140128027007a))) (q (q (w 0x212002c2c50036 0x341dd401b834e 0x10b2003c00b000e 0xcbc1334005800a) (w 0x5c40bc83648017 0x139404180d4801b 0x1a012c18d0316 0x11c1fa400788ea)) (q (w 0x61c13982f6804f 0xb8c17882768063 0x11041e5403783d6 0x122c0e682d703d2) (w 0x7ac17184f705e2 0xda01cc30f05d6 0x7ac13b403785d6 0x7ac1a28214807b)))))) (q (q (q (q (q (w 0x10e0978042807f 0x92a024c17b04d1 0xcf41d740578676 0xfe162803e80b3) (w 0xc7a031c2b105f1 0xb1401b406985be 0xe61628038806f 0x8c2031c37300c5)) (q (w 0x41401c406d8272 0xd1427b8489006e 0x25c28e8098806f 0x6dc0e080da8073) (w 0x1c408b80da80e3 0xce01d803280e3 0x7a01dc34b03c1 0x8ac0eb81dd0432))) (q (q (w 0xe3c12f401f879e 0x1d60ba851680e7 0x13619e82430099 0x6441bf84fb002d) (w 0x82c2054017831a 0x9ec13f803a80ef 0xee19e823f0502 0x20617282e7069d)) (q (w 0x20e10783e3054d 0xd1401b80310709 0x124025403185ae 0x1260f28434806f) (w 0x32404583bf0539 0x42c0aa83648097 0x11d40f04085870a 0xf7c05082968113)))) (q (q (q (w 0x334167408d881a 0x75c27f40938492 0xd940c28084812b 0x11c403085150096) (w 0xefc21a830103fe 0x12e1b7838105d2 0x5ca042c37d0815 0x135a023c04701ea)) (q (w 0x1f4137409984ce 0x28e05684f48143 0xde03d80370851 0x1ee1b784990145) (w 0xa5a051c33d0951 0xb22057c3b30956 0x103420f40b783aa 0x91400540b98182))) (q (q (w 0x2ee19f813e8017 0x146205ec33b09a1 0xdd426f40c18662 0xf6162803c8187) (w 0xe12014c2030051 0x5e40bb84bb090e 0xc1c18c8512818b 0x4ec09b8008818f)) (q (w 0x5c40bb836d004a 0x93412785288013 0x6ac0be826c804b 0xf4c1d683c103a6) (w 0x9421e83e707c2 0x98400280090892 0xaa40dc814308ae 0x108c22d809f02e2))))) (q (q (q (q (w 0xb140bb838504f2 0x134c26181e10442 0x113420b8177070a 0x17c06082af056e) (w 0xd4c23183930722 0xd3c183852f08de 0x2623684690736 0x100c1dc84090859)) (q (w 0xb1422b824f06b2 0xabc20c82d108b6 0xe5c002842308ce 0x4a40a3808f02d2) (w 0x78416c846b0246 0xddc1ba836f082e 0x1194183800906d6 0xd4c133834f0a5e))) (q (q (w 0x118c237846d0736 0x147c08a400988d2 0x103c05d846707f2 0x90c114842d0966) (w 0x1254226839b044a 0x314085841700be 0x25415d829f06ea 0x116c234846f08da)) (q (w 0x2423184870436 0x17c18c839080bf 0x11a41f5829f038e 0x24231846f08da) (w 0xdd4002836080bf 0xd442898149020e 0x31402f8417060e 0x11b41cd83eb053e)))) (q (q (q (w 0x24234846308de 0x142c0628392800b 0x24231846f08da 0x11a423180c680bf) (w 0x11a42318318811f 0x256236846f0012 0x4a403982c50009 0x105c04a83930722)) (q (w 0x11a4004805f011e 0x11bc236839b08c6 0x119428f8046800b 0x103c0a082f507f2) (w 0x111c1148227085a 0x4040d0844900fe 0x115c20c8177082e 0x121c13e8285072a))) (q (q (w 0x11b41cd84c90706 0x4ac197833105ce 0x141a4846f064e 0xb9c236831908d2) (w 0x26237800508d2 0x11e1cd83070a0d 0xa1400d80b5082d 0xfe422280268037)) (q (w 0x103c0a4810708d6 0x11c02c835506de 0x115c20c839b060e 0xb0c22d842d058a) (w 0x2e41ec8496804f 0xe54276800d038a 0x14ec130827900c2 0x115c03e845b070a))))))) (q (q (q (q (q (q (w 0x2bc266400d8832 0x2342268533012e 0x5bc1ca80250552 0x105c285800d02ee) (w 0x10b422d807d004e 0x106416282c308ae 0xcbc19380090036 0x11bc23684690662)) (q (w 0x16160800505ce 0x2623780a30905 0xe72006c005098d 0xbc021401b800a) (w 0x138a012c23100b6 0x142c20b40278296 0xfac18283310702 0xd41dd40478012))) (q (q (w 0x19c00a82330456 0x56002827504ee 0x541a1804b04b1 0xba405582c90556) (w 0x2423480050902 0x11a405582c90092 0x24006848105d2 0x39c1904015800a)) (q (w 0xc401ac1a90a4e 0xb5c128810b01da 0xb2c1ba83850116 0x7b401e81df08d2) (w 0x1424f84810012 0x5600a8005098e 0xa04018c00d08d1 0x3a420b4015802a)))) (q (q (q (w 0x105a01ec0eb01ca 0x2418683930382 0x5426384808093 0x139c00f4015800a) (w 0x1421a81f50542 0xaac19e823f0102 0x24236848107ca 0x1e4048841c803f)) (q (w 0x9c40c9806f010e 0xe8c1e081d30162 0x10f41f383e107a6 0xaa421381bd013e) (w 0x7ec0f1845f056a 0xf3c0fc81130286 0xf9421a82b30556 0x8fc04080050012))) (q (q (w 0xc94240833d08da 0x93c16d84848097 0x117c15883250096 0xaac1e781e700c2) (w 0x241f284350566 0x11b411f8081000a 0x2a2025c481067a 0x140db80bf07c6)) (q (w 0x120419e846d047e 0xad400a804b08a2 0x7c193838f0716 0x11b400483e50556) (w 0x4e41b8404b8902 0x44c02580330236 0xcc419383cf03f2 0xaac1598435003e))))) (q (q (q (q (w 0x8fc1f2833d0102 0x24002846d0902 0x844036811a803f 0x54a025c1230066) (w 0x22202dc347067a 0xacc025823f0476 0x17e00480050562 0xd3425b83750701)) (q (w 0xcbc10b809880cf 0xf4033804b03ae 0x24002805f08d2 0x11a4249811a8097) (w 0x48c00282c90066 0x8fc01e806680bf 0xdd404440678012 0x4e41ab81070712))) (q (q (w 0x54c0ab823b046e 0x12c02f806708d2 0x54004812300b6 0x4941f8404b803e) (w 0xe641c281770216 0x77c1ba82b1066e 0x11a411d82370112 0xeac21e405b8012)) (q (w 0x108c12781bd013e 0x12414d844d08d6 0x4340708331024a 0x17e154800906ea) (w 0x47400180530469 0xc1c02440538232 0xc11a404986a2 0x122036c11b07da)))) (q (q (q (w 0xadc02f80530992 0x5422b823d000a 0x12dc061837508b6 0x12c19e84bf047e) (w 0x12600f805b0012 0x17e19881250731 0x12402f849300d9 0x12fc25b83750186)) (q (w 0x24002805b067a 0x126025801f002a 0xcbc182821109ad 0x2f41a983170066) (w 0xe0400f405b867a 0x1164127845c80bf 0x9c4008800080db 0xfbc1ee82ef01fa))) (q (q (w 0xa541ff84010412 0x11ec23c82d106b2 0x10dc22a847308ba 0xdac036800188b2) (w 0x174256847f00be 0x135c29680d703e6 0xf3c10881e30032 0xacc154810d0066)) (q (w 0x12402d84690592 0x1400a801f0096 0x5dc1f840118012 0x5dc0034019870a) (w 0xe7c24a821f070a 0x8b40f180008067 0x4cc14b8045013a 0x100c20083c305da)))))) (q (q (q (q (q (w 0x81c019836b06b2 0x11e40f982d1052a 0x22422e847b084a 0xad4154810d00da) (w 0x1416482b30562 0xd1c1fc800908d2 0x4032847e8003 0x441a383f90822)) (q (w 0x11a416482b100c2 0x7c025804900b6 0x60048005002a 0xd14174852b079d) (w 0x11a416482b30002 0x14025804900b6 0x600f80150012 0x62008c46909ce))) (q (q (w 0x6624a83930216 0x12dc0f0826709b9 0xdd400c403387d6 0x5400f80050066) (w 0x40048011064e 0x12fc03380808033 0x41a180110032 0x8fc01e4001803e)) (q (w 0xc5a008c33d0102 0x105a00cc307020e 0xce00480c102ee 0xf61f583050a19) (w 0xe5c25d80c1082d 0x14b411640498012 0x14c4001802b005e 0xe1c1c58131023e)))) (q (q (q (w 0xad41598385016e 0x102001c3bf0592 0xe141c58131005a 0x54c00181c1036e) (w 0xad41598001002a 0x3423480050592 0x10d2001c009003e 0xc1a383cf080e)) (q (w 0x1423482c90566 0x2400f80e9001a 0x10d429e82d88007 0xc1a1832d0636) (w 0x11a4164800101d2 0x7c1df8005001a 0xd6c21a40038012 0x7c001800701ca))) (q (q (w 0x1423482c90012 0x2400f8511001a 0xae0d280ce8007 0xb3c00f81a7019d) (w 0xb240048003056a 0xbe002800d08d2 0x7c017802b000d 0x2400182b5059e)) (q (w 0x1400684690592 0xbe0d180ce8057 0x6f40ac81b3089d 0x12d40e9835f0372) (w 0x12e1f383e107a6 0x25c22781c1036d 0xb440258297087a 0x130416d847f00da))))) (q (q (q (q (w 0xac415480150a02 0x11a415a842508ba 0x14004849f08f6 0xc0423c849f00c2) (w 0x64c000801f0702 0xacc044802b0006 0x11a400282c90562 0xb7202dc00d0012)) (q (w 0x112c2178121015e 0x10f202ec42508ba 0x1c4168844f0096 0x10423d8479005a) (w 0x1304098849f0a62 0x1b402e850102a6 0xdbc1c5838d08fe 0x116422e842500b6))) (q (q (w 0x64c01580e101d2 0xaa415982b50006 0x5400480050592 0x342348001003e) (w 0xdd401783848007 0x77c00482cb003e 0xc11d82370112 0xe12015c00d08d2)) (q (w 0x141a0810b006a 0xb6004837508d2 0x5fc23f815f089d 0x64c03180070362) (w 0x42c1c2849f016a 0xdd4234844b000a 0x10bc06781210012 0xb2c00f80010056)))) (q (q (q (w 0x8dc04481df0012 0x116423480030476 0xb2000c00d002a 0x240f684690192) (w 0x1c27883d48057 0x42c1c2802b033a 0xac400f83750002 0x2240ef80090596)) (q (w 0x11a4001823b046e 0xf940034001801a 0xe140968177082e 0xdd415683950216) (w 0xf415740038012 0x641c3400785d2 0x82c0f08305008e 0x12dc003807b093a))) (q (q (w 0xba40048005087e 0xaac1b440078006 0xba4001800708d2 0x7c0008009000a) (w 0xa2c2344001802a 0x1426380038902 0x6401940078002 0x102a00cc46d067a)) (q (w 0x120423482ab015a 0x24000820b001a 0xfdc05980ce803f 0x2b4055849d059a) (w 0xa341558287057e 0x54002848108d2 0xae00f80090002 0x1ac12e825304ad))))))))) (q (q (q (q (q (q (w 0x5400282af079a 0x7c00480070002 0x3a008c02b0022 0xaac169808300d6) (w 0xcf4008846d047e 0x24002801f0056 0x7e00283bc8023 0xae23482370111)) (q (w 0x3d40ac80170895 0xfbc1fd82ef06be 0x9ac00e83db07ae 0x11e413c81e303e2) (w 0x10ba00bc459049e 0x5c116804507ea 0xfe4032847f05a2 0x11e41a3806108f6))) (q (q (w 0x106c29884f90672 0x774159845908ba 0xa1c146802b0112 0x14006848108d2) (w 0x413c80150012 0x1a200bc011000e 0xc540cd81990222 0xffc1e984b903a6)) (q (w 0xb441fe83590806 0x106c23c847b049e 0x6e422c843708ba 0x85c1c8839706d6) (w 0x22423f82130432 0x1044143828d00ca 0xfe4240846900c2 0x241a3833d0686)))) (q (q (q (w 0x440038001002a 0x600d8017040e 0x14c4000801f08d1 0xdec22e40018002) (w 0x1e00480970136 0x117427083f508fd 0x8541058219008a 0x116405081e30456)) (q (w 0x1094217841b000e 0xa04143840b0016 0x32c16482790012 0xd1400082cd019a) (w 0x15401f400b800a 0x76c19782bd0526 0x140a008c02303ae 0x15410a40178542))) (q (q (w 0x78402b81f70037 0x9c1fc401d868a 0xa8c02182070626 0x107200fc323009a) (w 0x7c1e781e30142 0x6fc19284510072 0x98c12e83950372 0xcc423b801d03b2)) (q (w 0x1314282847d002e 0x10c401180290022 0xd140f7800b0902 0xb2413c8009015a) (w 0x1416680cd0196 0x38c014400b8002 0x11440e480a7003e 0xcc400080cd0196))))) (q (q (q (q (w 0xe540dc847d02ba 0x84428e809704c6 0xb3401d82c70872 0x2b40ed85050016) (w 0x24164825d03b2 0x460028481067a 0x13c010814f0049 0x2940df800f08ee)) (q (w 0xe5419882110022 0x9740ae84390a0a 0x32c0ec81db04c6 0x2b401d82c70002) (w 0xb24240833d0012 0x3e0058005059a 0xa4c0fb801b0961 0x120419e803b001e))) (q (q (w 0x3341648009015a 0x2c0008005059a 0x4619e8084801f 0x1174032824f08fd) (w 0xa8a00bc4590012 0x9b4126801700ee 0x133403083b50782 0x116426e800700fa)) (q (w 0x224212842f0836 0xa0414582870022 0x32c066800b001e 0x1416482cd04f2) (w 0x1e00480ad0002 0x4c028814b0279 0xc4c00f83f90052 0xc8c19e82a5012e)))) (q (q (q (w 0x80427580368017 0x93412e826d0522 0x2c0fe400f84f2 0xc441f983c1001e) (w 0x115c27c8053040e 0x2b4002828504fa 0x13b4226832f0646 0x11ac16881c50372)) (q (w 0x119c03a8061094e 0x6429d8465064e 0xcc420b850b072a 0x164004833d0092) (w 0x1c236800108d2 0x142c1ca8019070a 0x1640248331082e 0x1c2368469067a))) (q (q (w 0x11a2003c0090002 0x2e00082430482 0xefc0b185390505 0x934036847f06de) (w 0x13341d984ab052e 0x1204154800908b2 0x182007c41b08ba 0x42c180830b0686)) (q (w 0x11fc1b784ad06c6 0xa64126806d040e 0x3c03e844f011a 0x10bc04d801508b2) (w 0x117400180930836 0x342408089084a 0xaac15882b3056a 0x1400382a90062)))))) (w 0x580010012 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1070438 : (runProg 5 (evenMask 217) (s1070438,get4 s1070438 0) p1070438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h31 h32 h55 h59 h61 h64 h79 h95 h96 h97 h103 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1070438 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1839 98),Z3840,(R (R u1 Z18 1) u2 2)⟩,⟨Z531,Z2255,(R (R Z4163 u56 56) u60 60),Z531⟩,⟨(R u82 Z998 82),Z2681,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z173,(R u98 Z1949 98),Z3951,Z173⟩,⟨Z634,Z2313,Z634,Z634⟩,⟨Z1076,(R Z2752 u125 125),Z1076,Z1076⟩,⟨Z1429,Z3325,Z1429,Z1429⟩⟩,⟨⟨(R Z295 u66 66),(R u103 Z2046 103),(R Z4030 u56 56),(R Z295 u66 66)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u127 (R u103 Z2416 103) 127),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1180 u95 95),(R u127 Z2843 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1535,Z3540,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2154 98),(R Z4133 u48 48),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2561 18) 34),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1262,Z2947,Z1262,Z1262⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3737,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1872,Z3866,(R u65 Z28 65)⟩,⟨Z595,Z2265,Z595,Z595⟩,⟨(R u82 Z1009 82),Z2693,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1381,(R Z3123 u128 128),Z1381,Z1381⟩⟩,⟨⟨(R Z191 u66 66),(R u103 Z1993 103),(R Z3964 u79 79),(R Z191 u66 66)⟩,⟨(R Z666 u79 79),Z2329,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1113 82),Z2782,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1441 u96 96),Z3335,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z314,Z2055,(R Z4041 u48 48),Z314⟩,⟨Z816,(R Z2482 u128 128),Z816,Z816⟩,⟨Z1215,Z2897,Z1215,Z1215⟩,⟨(R Z1547 u96 96),Z3594,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2170,(R (R Z4137 u48 48) u56 56),(R u65 Z449 65)⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1282,(R (R Z2964 u123 123) u125 125),Z1282,Z1282⟩,⟨Z1780,Z3756,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1903 u97 97),(R Z3914 u56 56),(R u1 Z102 1)⟩,⟨Z615,Z2271,Z615,Z615⟩,⟨Z1027,(R (R Z2721 u55 55) u61 61),Z1027,Z1027⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u103 Z2008 103),(R (R Z3979 u60 60) u79 79),(R u65 Z231 65)⟩,⟨(R Z694 u16 16),Z2367,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1126,Z2794,Z1126,Z1126⟩,⟨Z1479,Z3460,Z1479,Z1479⟩⟩,⟨⟨(R u103 Z336 103),Z2093,(R Z4063 u60 60),(R u103 Z336 103)⟩,⟨(R (R Z827 u79 79) u96 96),Z2499,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1229 u96 96),(R Z2907 u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z3614,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩⟩,⟨⟨Z486,(R (R Z2196 u47 47) u59 59),Z4142,Z486⟩,⟨Z922,(R Z2641 u123 123),Z922,Z922⟩,⟨(R u82 Z1319 82),Z2995,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z1796 u97 97),Z3800,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1937 98),(R Z3931 u48 48),(R u65 Z127 65)⟩,⟨Z621,(R (R Z2300 u47 47) u61 61),Z621,Z621⟩,⟨Z1071,Z2730,Z1071,Z1071⟩,⟨(R u32 Z1406 32),(R Z3229 u128 128),(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u103 Z2040 103),(R Z4010 u56 56),(R u65 Z238 65)⟩,⟨Z713,Z2375,Z713,Z713⟩,⟨Z1158,(R u127 Z2834 127),Z1158,Z1158⟩,⟨Z1500,Z3467,Z1500,Z1500⟩⟩,⟨⟨Z400,(R Z2115 u97 97),(R Z4120 u56 56),Z400⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2538 u97 97),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R (R Z2933 u59 59) u61 61),Z1235,Z1235⟩,⟨(R u98 Z1736 98),Z3719,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z512,Z2223,(R Z4154 u56 56),Z512⟩,⟨Z952,(R (R Z2673 u56 56) u60 60),Z952,Z952⟩,⟨(R u82 Z1332 82),Z3007,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1828 98),Z3830,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1840 98),Z3841,(R u65 Z24 65)⟩,⟨Z541,Z2256,(R (R Z4164 u56 56) u62 62),Z541⟩,⟨(R u82 Z999 82),Z2682,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z184,(R u98 Z1950 98),(R Z3952 u48 48),Z184⟩,⟨Z650,(R Z2323 u125 125),Z650,Z650⟩,⟨(R u82 Z1103 82),Z2753,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1430,Z3327,Z1430,Z1430⟩⟩,⟨⟨(R Z298 u66 66),(R u103 Z2047 103),(R Z4032 u60 60),(R Z298 u66 66)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u127 (R u103 Z2422 103) 127),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1182,(R u127 (R u103 Z2846 103) 127),Z1182,Z1182⟩,⟨Z1536,Z3543,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2157 98),(R Z4134 u48 48),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1268,(R (R Z2959 u123 123) u125 125),Z1268,Z1268⟩,⟨Z1746,Z3738,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u103 Z1880 103),Z3875,(R u65 Z29 65)⟩,⟨Z597,Z2266,Z597,Z597⟩,⟨(R u82 Z1011 82),Z2696,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3220,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R u103 Z2005 103),(R Z3970 u79 79),(R u65 Z221 65)⟩,⟨(R Z667 u79 79),Z2358,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u82 Z1115 82),Z2787,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3337,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z317,Z2056,(R Z4046 u56 56),Z317⟩,⟨Z818,(R Z2484 u128 128),Z818,Z818⟩,⟨Z1218,Z2901,Z1218,Z1218⟩,⟨(R Z1549 u96 96),Z3595,(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2191 u47 47) u59 59),(R Z4138 u48 48),(R u65 Z450 65)⟩,⟨(R u82 Z914 82),Z2594,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1285,Z2965,Z1285,Z1285⟩,⟨(R u103 Z1789 103),Z3763,(R u103 Z1789 103),(R u103 Z1789 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1905,(R Z3919 u79 79),(R u65 Z117 65)⟩,⟨Z616,Z2273,Z616,Z616⟩,⟨Z1037,(R (R Z2724 u55 55) u61 61),Z1037,Z1037⟩,⟨Z1394,(R (R Z3225 u125 125) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R u103 Z2009 103),(R Z3999 u48 48),(R u65 Z232 65)⟩,⟨Z700,Z2369,Z700,Z700⟩,⟨(R (R Z1153 u31 31) u55 55),Z2795,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3462,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u103 Z342 103),Z2096,(R Z4085 u48 48),(R u103 Z342 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2511,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1232 u96 96),(R Z2909 u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z3619,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩,⟨⟨Z497,Z2211,(R Z4145 u56 56),Z497⟩,⟨Z934,(R Z2642 u123 123),Z934,Z934⟩,⟨(R u82 Z1322 82),Z2997,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1799,Z3805,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1942 98),(R Z3936 u56 56),(R u65 Z128 65)⟩,⟨Z622,Z2303,Z622,Z622⟩,⟨Z1072,(R Z2748 u125 125),Z1072,Z1072⟩,⟨(R u32 Z1411 32),(R u127 Z3260 127),(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u103 Z2042 103),(R Z4014 u60 60),(R u65 Z239 65)⟩,⟨Z719,Z2377,Z719,Z719⟩,⟨Z1161,(R u127 Z2837 127),Z1161,Z1161⟩,⟨(R u32 Z1501 32),Z3488,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z402,(R u34 Z2125 34),(R Z4124 u48 48),Z402⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2539 u97 97),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,(R (R Z2934 u59 59) u61 61),Z1236,Z1236⟩,⟨(R u98 Z1739 98),Z3721,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z518,Z2250,(R Z4158 u56 56),Z518⟩,⟨Z966,Z2678,Z966,Z966⟩,⟨Z1341,Z3016,Z1341,Z1341⟩,⟨(R u98 Z1829 98),Z3835,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1841 98),Z3849,(R u65 Z25 65)⟩,⟨Z546,Z2257,(R Z4165 u60 60),Z546⟩,⟨(R u82 Z1000 82),Z2690,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1370,(R (R Z3120 u123 123) u128 128),Z1370,Z1370⟩⟩,⟨⟨Z185,(R u103 Z1986 103),(R Z3957 u56 56),Z185⟩,⟨Z663,(R Z2325 u125 125),Z663,Z663⟩,⟨(R u82 Z1107 82),(R (R Z2779 u56 56) u62 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1436,Z3328,Z1436,Z1436⟩⟩,⟨⟨Z300,Z2051,(R Z4033 u62 62),Z300⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u127 (R u103 Z2425 103) 127),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u32 Z1190 32),(R u127 (R u103 Z2849 103) 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1545,Z3575,Z1545,Z1545⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2158 98),(R Z4135 u48 48),(R u65 Z446 65)⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1273,(R (R Z2960 u123 123) u125 125),Z1273,Z1273⟩,⟨(R u103 Z1777 103),Z3739,(R u103 Z1777 103),(R u103 Z1777 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u103 Z1881 103),Z3881,(R u65 Z31 65)⟩,⟨Z612,Z2268,Z612,Z612⟩,⟨Z1023,Z2697,Z1023,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),Z3222,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R u103 Z2006 103),(R (R Z3972 u48 48) u79 79),(R u65 Z225 65)⟩,⟨(R Z668 u79 79),Z2361,(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u82 Z1120 82),Z2788,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3339,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u103 Z330 103),Z2064,(R Z4056 u48 48),(R u103 Z330 103)⟩,⟨Z821,(R Z2485 u128 128),Z821,Z821⟩,⟨Z1224,Z2904,Z1224,Z1224⟩,⟨(R Z1550 u96 96),Z3596,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2193 u47 47) u59 59),(R (R Z4139 u48 48) u60 60),(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2615 u55 55) u59 59),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1286,(R (R Z2991 u60 60) u62 62),Z1286,Z1286⟩,⟨(R u103 Z1790 103),Z3765,(R u103 Z1790 103),(R u103 Z1790 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1932 98),Z3923,(R u65 Z125 65)⟩,⟨Z617,(R (R Z2297 u47 47) u61 61),Z617,Z617⟩,⟨Z1038,(R (R Z2726 u55 55) u61 61),Z1038,Z1038⟩,⟨(R u32 Z1395 32),(R (R Z3226 u125 125) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u103 Z2010 103),(R Z4000 u48 48),(R u65 Z233 65)⟩,⟨Z701,Z2371,Z701,Z701⟩,⟨(R (R Z1154 u31 31) u55 55),Z2799,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3463,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z387,(R Z2112 u97 97),(R Z4095 u56 56),Z387⟩,⟨(R u82 (R u65 Z859 65) 82),Z2525,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1233 u96 96),(R Z2910 u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3620,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z498,(R Z2217 u123 123),(R Z4146 u56 56),Z498⟩,⟨Z935,(R Z2645 u123 123),Z935,Z935⟩,⟨(R u82 Z1323 82),Z3003,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1826 98),Z3806,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1943 98),(R Z3938 u60 60),(R u65 Z129 65)⟩,⟨Z625,Z2307,Z625,Z625⟩,⟨Z1074,(R Z2750 u125 125),Z1074,Z1074⟩,⟨Z1424,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1424,Z1424⟩⟩,⟨⟨Z244,(R u103 Z2043 103),(R Z4025 u48 48),Z244⟩,⟨Z721,Z2380,Z721,Z721⟩,⟨Z1178,(R u127 (R u103 Z2840 103) 127),Z1178,Z1178⟩,⟨(R u32 Z1503 32),Z3495,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z406,(R u98 Z2145 98),(R Z4129 u56 56),Z406⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u18 Z2551 18) 34),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1247,(R (R Z2935 u59 59) u61 61),Z1247,Z1247⟩,⟨(R u98 Z1740 98),Z3722,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z519,Z2252,(R Z4160 u60 60),Z519⟩,⟨(R u18 Z974 18),Z2679,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1344,Z3111,Z1344,Z1344⟩,⟨(R u98 Z1836 98),Z3837,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1852,Z3861,(R u65 Z26 65)⟩,⟨Z568,Z2261,Z568,Z568⟩,⟨(R u82 Z1007 82),Z2691,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1375,(R (R Z3122 u123 123) u128 128),Z1375,Z1375⟩⟩,⟨⟨(R Z190 u66 66),(R u103 Z1989 103),(R Z3959 u60 60),(R Z190 u66 66)⟩,⟨(R Z665 u79 79),(R Z2326 u125 125),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R u82 Z1109 82),Z2781,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1440,Z3333,Z1440,Z1440⟩⟩,⟨⟨Z308,Z2053,Z4039,Z308⟩,⟨Z814,Z2479,Z814,Z814⟩,⟨Z1212,(R u127 (R u103 Z2852 103) 127),Z1212,Z1212⟩,⟨Z1546,Z3591,Z1546,Z1546⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2160 98),(R Z4136 u48 48),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1274,(R (R Z2961 u123 123) u125 125),Z1274,Z1274⟩,⟨(R u103 Z1778 103),Z3741,(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u103 Z1893 103),(R Z3909 u48 48),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z614,Z2269,Z614,Z614⟩,⟨Z1025,Z2699,Z1025,Z1025⟩,⟨(R (R Z1392 u95 95) u123 123),Z3223,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R u103 Z2007 103),(R (R Z3977 u56 56) u79 79),(R u65 Z227 65)⟩,⟨(R Z670 u79 79),Z2363,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u82 Z1121 82),Z2793,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1478,Z3458,Z1478,Z1478⟩⟩,⟨⟨(R u103 Z333 103),Z2076,(R Z4061 u56 56),(R u103 Z333 103)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2486 u128 128),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1227,(R Z2906 u128 128),Z1227,Z1227⟩,⟨(R u64 (R u32 Z1619 32) 64),Z3613,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩⟩,⟨⟨Z459,(R (R Z2195 u47 47) u59 59),(R (R Z4140 u48 48) u62 62),Z459⟩,⟨Z917,(R (R Z2620 u55 55) u59 59),Z917,Z917⟩,⟨(R u82 Z1316 82),Z2992,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u103 Z1791 103),Z3789,(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1936 98),Z3929,(R u65 Z126 65)⟩,⟨Z618,(R (R Z2299 u47 47) u61 61),Z618,Z618⟩,⟨Z1057,Z2729,Z1057,Z1057⟩,⟨(R u32 Z1399 32),(R (R Z3227 u125 125) u128 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u103 Z2039 103),(R Z4009 u56 56),(R u65 Z237 65)⟩,⟨Z705,Z2374,Z705,Z705⟩,⟨Z1156,Z2802,Z1156,Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),Z3464,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z396,(R Z2114 u97 97),(R Z4115 u48 48),Z396⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2537 u97 97),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1234 u96 96),(R Z2911 u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u98 Z1735 98),Z3718,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z510 u66 66),(R Z2221 u123 123),(R Z4150 u60 60),(R Z510 u66 66)⟩,⟨Z951,(R Z2646 u123 123),Z951,Z951⟩,⟨(R u82 Z1325 82),Z3004,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),Z3817,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1948 98),Z3945,(R u65 Z130 65)⟩,⟨Z628,Z2309,Z628,Z628⟩,⟨Z1075,(R Z2751 u125 125),Z1075,Z1075⟩,⟨Z1428,Z3317,Z1428,Z1428⟩⟩,⟨⟨Z282,(R u103 Z2045 103),Z4027,Z282⟩,⟨Z723,(R u127 Z2411 127),Z723,Z723⟩,⟨(R Z1179 u95 95),(R u127 Z2841 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1533,Z3496,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2151 98),(R Z4131 u60 60),(R u65 Z437 65)⟩,⟨(R u82 Z901 82),(R u34 (R u18 Z2560 18) 34),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1248,(R (R Z2938 u59 59) u61 61),Z1248,Z1248⟩,⟨(R u98 Z1742 98),Z3735,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z522,Z2254,(R Z4162 u56 56),Z522⟩,⟨(R u82 Z997 82),Z2680,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3113,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3839,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1070438 ok1070438)

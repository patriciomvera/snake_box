import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126456320278586) (lf 155655) (lf 155655)) (lf 11879686285) (lf 62128917192777) (lf 1099011914909499570)) (node (lf 1812111379) (lf 1089973376486105234) (lf 118211661586583) (lf 3522841)) (node (lf 1269787) (lf 4094124061) (lf 6510321749) (lf 3490127)) (node (lf 123158188531864) (lf 15638012103) (lf 62129454243913) (lf 3506557))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 63228026216531) (lf 66528306077785)) (node (lf 7748434236364146507923) (lf 170427993604118) (lf 66526963769429) (lf 3309863)) (node (lf 120409073885339) (lf 864795044384964764) (lf 995415378645057692) (lf 3539291)) (node (lf 100617059377319) (lf 113813212455051) (lf 1080992019110232232) (lf 1753174))) (node (node (node (lf 9597722763) (lf 133055940280416) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 1089990970819895442) (lf 1711438234393477180)) (node (lf 3691192343) (lf 16711688373) (lf 136904298930389) (lf 3408183)) (node (lf 6936696433977169445004) (lf 1630279) (lf 106390194929471084095471648) (lf 3457383)) (node (lf 1384615) (lf 13758980237) (lf 7584194605) (lf 131951596797976))) (node (node (lf 112161730035853) (lf 63225610018867) (lf 16443449557) (lf 3260675)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 121510733439179) (lf 3506497)) (node (lf 2214830105) (lf 127007486173319) (lf 57731273482279) (lf 3424627)) (node (lf 102266259734699) (lf 12322848423038629232654) (lf 132506990739664) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 123709085573321) (lf 7852679253)) (node (lf 5570224147) (lf 4094074901) (lf 972895731106496662) (lf 3408159)) (node (lf 3959644179) (lf 4094009373) (lf 6241755165) (lf 3277139)) (node (lf 1482921) (lf 14027399305) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 96768768688294) (lf 12470404365078758055954) (lf 1693423836756508760)) (node (lf 99516071190675) (lf 12282290327) (lf 53332287234073) (lf 3359023)) (node (lf 981870491076804746) (lf 1441222253865304096) (lf 6376087639) (lf 3408225)) (node (lf 127005875364007) (lf 119860459298954) (lf 7315480619) (lf 1966192))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 6241820755) (lf 1056881)) (node (lf 5838659603) (lf 16711688345) (lf 136904298930329) (lf 3522871)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 123709622460577) (lf 3309929)) (node (lf 1384585) (lf 15906611405) (lf 15906472108) (lf 102265050841116))) (node (node (lf 3154239495) (lf 63225610002451) (lf 16443416725) (lf 3350935)) (node (lf 1253401) (lf 12685107379) (lf 14832853147) (lf 3195205)) (node (lf 6509830169) (lf 1035945575462789254) (lf 1612345298024710182) (lf 3375481)) (node (lf 1417261) (lf 114363102478534) (lf 132506722107568) (lf 117659958689846)))) (node (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 26941189349391) (lf 132506252353737) (lf 13724918087124272185396)) (node (lf 10403094675) (lf 1548469) (lf 53332287348821) (lf 3522847)) (node (lf 6107389979) (lf 103916399665309) (lf 123709890977949) (lf 3424599)) (node (lf 30239724216359) (lf 50033081294923) (lf 136905372803303) (lf 3539327))) (node (node (node (lf 109962438189190) (lf 136353804124246) (lf 109962438189190) (lf 109962438189190)) (lf 96218677297294) (lf 133605092925651) (lf 1990843)) (node (lf 117108525703317) (lf 12282405017) (lf 136903762043093) (lf 3178801)) (node (lf 1286173) (lf 12953559201) (lf 778327) (lf 3514795)) (node (lf 1035923583082487942) (lf 7315497035) (lf 199018852991018) (lf 100065759117336))) (node (node (lf 13624369291) (lf 132504104607917) (lf 7852499029) (lf 8658034785)) (node (lf 100615582834835) (lf 1116992775226982552) (lf 1794139) (lf 3473723)) (node (lf 2214780943) (lf 12027736546106405347334) (lf 123709555343520) (lf 3457387)) (node (lf 3959791659) (lf 1695823) (lf 62129454063665) (lf 119857237147676))) (node (node (lf 113811198697611) (lf 11289920815357093109778) (lf 48934106488855) (lf 3547567)) (node (lf 10805780631) (lf 846779546229620890) (lf 1810525) (lf 3342661)) (node (lf 53330676293657) (lf 7047028807) (lf 127008828350631) (lf 3506553)) (node (lf 4094042157) (lf 113813011087502) (lf 1666395641519816786) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 117661569302606) (lf 2617434119) (lf 2617434119)) (lf 1360113478899417102) (lf 1728595) (lf 136355885498548)) (node (lf 14161207443) (lf 1499191) (lf 53332287348761) (lf 3309861)) (node (lf 102814874558611) (lf 864795044787683500) (lf 123709890863261) (lf 3359067)) (node (lf 56628540203047) (lf 5302214667) (lf 136904835915945) (lf 1490998))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 35737416622121) (lf 133605092909203) (lf 7852630077)) (node (lf 954862087519273109) (lf 16711688375) (lf 123709622509721) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 53332555800609) (lf 3342691)) (node (lf 7046766631) (lf 7315628109) (lf 7584194605) (lf 117657945423896))) (node (node (lf 112711552966797) (lf 1080969475564880040) (lf 14832804051) (lf 8657838145)) (node (lf 118209782161559) (lf 33539064487979) (lf 12765570287955625001034) (lf 3375425)) (node (lf 1288081172622163982) (lf 113812943986823) (lf 194621209362531) (lf 3482023)) (node (lf 10994520702001000833034) (lf 43435743043599) (lf 13577380161131920359472) (lf 133051376877596))) (node (node (lf 113261375774858) (lf 102816619585683) (lf 12617996332616565440534) (lf 3178773)) (node (lf 14563877013) (lf 35738222026781) (lf 53332555816989) (lf 3342667)) (node (lf 123708011454617) (lf 7047159881) (lf 127558852591782) (lf 3375485)) (node (lf 12684992683) (lf 53331750412361) (lf 16443662547) (lf 113262180548666))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 15906250925) (lf 12396644407632502292552) (lf 2007157)) (node (lf 3422724115) (lf 1482805) (lf 118761685926086) (lf 3244315)) (node (lf 3959660571) (lf 4362575925) (lf 6510321741) (lf 3539279)) (node (lf 368681) (lf 13490512009) (lf 62129454243881) (lf 3539325))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 50033618214931) (lf 13872528070710125199448)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 53332287332377) (lf 3326247)) (node (lf 120409073868947) (lf 1581121) (lf 6510338139) (lf 3244381)) (node (lf 127005338443943) (lf 120410282221707) (lf 1117020816129196200) (lf 1785946))) (node (node (node (lf 10403029131) (lf 136354475212896) (lf 10403029131) (lf 10403029131)) (lf 11216124826914795126824) (lf 1089990970954113170) (lf 1056863)) (node (lf 5838675991) (lf 16711590041) (lf 123709622493337) (lf 3424567)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 106390194929471083827036192) (lf 3539303)) (node (lf 15637749927) (lf 14832771277) (lf 132507057627309) (lf 133051108442136))) (node (node (lf 1171471) (lf 63225878454323) (lf 14564368533) (lf 3285391)) (node (lf 963870386017198226) (lf 1414163272303001626) (lf 14832853203) (lf 3522881)) (node (lf 4362346525) (lf 127008023044231) (lf 1612345848116297798) (lf 3309941)) (node (lf 95669055742090) (lf 114912858300615) (lf 132506990739632) (lf 102266795671606)))) (node (node (node (node (lf 9799024774) (lf 117660629778496) (lf 9799024774) (lf 9799024774)) (lf 8707709976289488486540) (lf 132505178595529) (lf 7852679221)) (node (lf 3422773267) (lf 7852236853) (lf 118761685827734) (lf 3440927)) (node (lf 6107127827) (lf 106115557187765) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 1482925) (lf 15638143177) (lf 66528037642281) (lf 3441023))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 12470512451469814947858) (lf 16712016089)) (node (lf 99516339626131) (lf 100617327796375) (lf 66526963769369) (lf 3457327)) (node (lf 981886983818403986) (lf 11806492703664571285536) (lf 6376087631) (lf 3440993)) (node (lf 127005338427527) (lf 1679437) (lf 6644391979) (lf 1982578))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 106114751783081) (lf 7852433491) (lf 1056865)) (node (lf 3691175943) (lf 16711491737) (lf 9150593986187843240136) (lf 3359035)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 123709823844560) (lf 3342697)) (node (lf 1908905) (lf 14832738445) (lf 1974385) (lf 105563585773596))) (node (node (lf 5301723143) (lf 63225878437907) (lf 9003002018649834406036) (lf 3449251)) (node (lf 10330573015638421454868) (lf 12685107371) (lf 14698569931) (lf 3227973)) (node (lf 6510092321) (lf 1646665) (lf 128108608643271) (lf 3424633)) (node (lf 3288703019) (lf 936862535504150670) (lf 1990771) (lf 119858981978166)))) (node (node (node (node (lf 1543626759) (lf 131954281152576) (lf 1543626759) (lf 1543626759)) (lf 26941189316623) (lf 1008921229322191048) (lf 136905641320661)) (node (lf 12013707411) (lf 1482901) (lf 66526426882133) (lf 3178789)) (node (lf 50031738707987) (lf 103916399599773) (lf 121510733455517) (lf 3473751)) (node (lf 56628003282983) (lf 6107537483) (lf 132506789404873) (lf 1245208))) (node (node (node (lf 1138699) (lf 123159932829786) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 118211795902611) (lf 1794235)) (node (lf 117110136348821) (lf 16711606453) (lf 119311441764505) (lf 3211569)) (node (lf 33537319477275) (lf 12953460897) (lf 778319) (lf 3539297)) (node (lf 1035927981128999046) (lf 6241787981) (lf 199018181902378) (lf 102264782405656))) (node (node (lf 13624500363) (lf 132504104607913) (lf 6241820693) (lf 8658034753)) (node (lf 118207768879251) (lf 1116998272919339160) (lf 51133398278171) (lf 3506491)) (node (lf 1812127759) (lf 12027736550504451858438) (lf 1013430876934635680) (lf 3285391)) (node (lf 3959808043) (lf 44535523139599) (lf 13577380161132188991568) (lf 123155772080156))) (node (node (lf 113811198697607) (lf 102816619602099) (lf 12617996333166656897094) (lf 3383707)) (node (lf 14563877015) (lf 1548349) (lf 53332555817045) (lf 3162439)) (node (lf 106113677893785) (lf 5973352521) (lf 127558852821190) (lf 3539321)) (node (lf 7315267629) (lf 1712209) (lf 1666395641519816754) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 119860592590926) (lf 4764917767) (lf 4764917767)) (lf 1360113478899384334) (lf 50033618231379) (lf 134706416484532)) (node (lf 12013756563) (lf 30239992635415) (lf 66526426882121) (lf 3326245)) (node (lf 120407060603027) (lf 864795044787683484) (lf 1008927827197329612) (lf 3391835)) (node (lf 56628003266567) (lf 6107521035) (lf 136905372803273) (lf 1523770))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 62125695688745) (lf 1089990970954121427) (lf 1711438234930479196)) (node (lf 1237015) (lf 16711606441) (lf 136903762043081) (lf 3326259)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 53332287299617) (lf 3359079)) (node (lf 3288670217) (lf 14027432139) (lf 893005) (lf 119856968712216))) (node (node (lf 94568470126730) (lf 1080969475564863656) (lf 16443416787) (lf 3162371)) (node (lf 118209782145171) (lf 33539064487963) (lf 12765570287955625000986) (lf 3408193)) (node (lf 1288081172622131214) (lf 127008023060679) (lf 1884387) (lf 3539313)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 132507057856721) (lf 136349911810076))) (node (node (lf 113261375774854) (lf 133602945163411) (lf 119311441748167) (lf 3277077)) (node (lf 10805780617) (lf 4362575931) (lf 6241869909) (lf 3359055)) (node (lf 105563922071704) (lf 7047028745) (lf 127008761233574) (lf 3391869)) (node (lf 11611234445) (lf 62127843434569) (lf 16309313747) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 123709085573325) (lf 8121131123)) (node (lf 1812127763) (lf 4094074931) (lf 972895731106496662) (lf 3490077)) (node (lf 6107144219) (lf 4362575917) (lf 6510321693) (lf 3244369)) (node (lf 160532187676712) (lf 14564335817) (lf 66527500755017) (lf 3359103))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 63227757748243) (lf 1693423836756607080)) (node (lf 10182981059645553156114) (lf 12282388647) (lf 66526426865689) (lf 3162411)) (node (lf 120409073868939) (lf 35738221944865) (lf 6510338127) (lf 3318163)) (node (lf 127005875314855) (lf 120410416439435) (lf 1117024664621220008) (lf 1835104))) (node (node (node (lf 11476770955) (lf 131956831289446) (lf 11476770955) (lf 11476770955)) (lf 11216124835161333661736) (lf 1744981) (lf 25636634718)) (node (lf 47832447000599) (lf 12953395353) (lf 136904298930377) (lf 3473719)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 123709890961617) (lf 3178857)) (node (lf 1450153) (lf 15906513101) (lf 16108069068) (lf 136349643374616))) (node (node (lf 3154239499) (lf 32439284424723) (lf 16443482325) (lf 3293443)) (node (lf 963870386017198214) (lf 1414163272302936090) (lf 121510733439131) (lf 3547567)) (node (lf 6509830173) (lf 963883583378350214) (lf 1612345848116297766) (lf 3342709)) (node (lf 102266125508746) (lf 114912858267791) (lf 1085497268139327664) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 119859653066816) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 132506252353743) (lf 8121131093)) (node (lf 5570256915) (lf 11363716799950764785684) (lf 118211594469526) (lf 3473695)) (node (lf 3959644171) (lf 106115557187757) (lf 123709890978005) (lf 3359063)) (node (lf 12081004712) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 131955757547606) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688270) (lf 12470512453668838203410) (lf 136905574121688)) (node (lf 117108525670547) (lf 100617260679318) (lf 66526426767385) (lf 3506479)) (node (lf 981886983818403978) (lf 1441222253865205792) (lf 778331) (lf 3473761)) (node (lf 127005875298439) (lf 5436448843) (lf 199018853187658) (lf 2031736))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 6241853525) (lf 1056833)) (node (lf 5838659591) (lf 864791196094234776) (lf 9150562459341049888920) (lf 3391803)) (node (lf 2214813719) (lf 56630687883271) (lf 123709823844512) (lf 3359083)) (node (lf 1400875) (lf 15906480269) (lf 62129722695729) (lf 113260167282716))) (node (node (lf 5301985295) (lf 11289668611578937106450) (lf 1761367) (lf 3482023)) (node (lf 10330573015638421454856) (lf 12550824107) (lf 14698569883) (lf 3260741)) (node (lf 35736342732825) (lf 5436416071) (lf 128108608643239) (lf 3449251)) (node (lf 4094009387) (lf 114363102478478) (lf 64329148555315) (lf 123157516910646)))) (node (node (node (node (lf 2617368583) (lf 133053792796736) (lf 2617368583) (lf 2617368583)) (lf 25841409253391) (lf 1080978823360118984) (lf 136905641320629)) (node (lf 10403111059) (lf 2007221) (lf 53332287348809) (lf 3195173)) (node (lf 50031738707979) (lf 106115557138589) (lf 121510733389981) (lf 3490135)) (node (lf 56628540153895) (lf 6107553867) (lf 132506789404841) (lf 1277980))) (node (node (node (lf 1006739467) (lf 126458467762266) (lf 1006739467) (lf 1006739467)) (lf 35737416622125) (lf 133605361377491) (lf 16242131130)) (node (lf 954862087250813074) (lf 12953510057) (lf 123709622509769) (lf 3162419)) (node (lf 51129505521691) (lf 106115489988768) (lf 1843297) (lf 3162467)) (node (lf 1035927981531652230) (lf 7315529805) (lf 1941613) (lf 105563317338136))) (node (node (lf 7453250302387237781643) (lf 1080961229026328744) (lf 7852433429) (lf 8657969249)) (node (lf 100615582834823) (lf 1116998272785121432) (lf 51133398212635) (lf 3522875)) (node (lf 1288047087359016974) (lf 118211393167559) (lf 1859683) (lf 3375473)) (node (lf 3154468875) (lf 44535523106831) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 95667109314694) (lf 133602945179827) (lf 12617996333166656897046) (lf 3162383)) (node (lf 10805780629) (lf 35738222026805) (lf 53332555817037) (lf 3211591)) (node (lf 123705863938201) (lf 7047094345) (lf 127558852821158) (lf 3187075)) (node (lf 7315365933) (lf 53331750412365) (lf 1666395641519685682) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 123159127523406) (lf 4765048839) (lf 4765048839)) (lf 1360112928808026126) (lf 63227757764691) (lf 136355885252788)) (node (lf 14161240211) (lf 170427993702438) (lf 48934106505241) (lf 3162407)) (node (lf 102814874558603) (lf 864795044787617948) (lf 1008927827197329564) (lf 3473755)) (node (lf 10847144907794660253702) (lf 12175256455500821782538) (lf 136905372803241) (lf 1572928))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 981902380739747986) (lf 1711438234930479164)) (node (lf 1677910035) (lf 16711606425) (lf 119311441666201) (lf 3375413)) (node (lf 88521223397517) (lf 1745101) (lf 106390194929471084095537232) (lf 3408231)) (node (lf 7046832169) (lf 14832738507) (lf 892973) (lf 123155503644696))) (node (node (lf 112160656171146) (lf 1466419) (lf 14295916693) (lf 3187075)) (node (lf 118209782145159) (lf 33539064422427) (lf 12765570287955624935450) (lf 3440961)) (node (lf 1288081172219478030) (lf 127008023109831) (lf 1982691) (lf 3359091)) (node (lf 96218878664843) (lf 12322848423588720623630) (lf 132507057856689) (lf 100067235512366))) (node (node (lf 1204243) (lf 837769598330101906) (lf 119311441748119) (lf 3375385)) (node (lf 14563942553) (lf 4094124085) (lf 6241869901) (lf 3408207)) (node (lf 123156108116120) (lf 14027399367) (lf 1908841) (lf 3416479)) (node (lf 15906218155) (lf 62128917192783) (lf 16309313715) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 132505178595533) (lf 66528306159701)) (node (lf 3422740499) (lf 7852171315) (lf 118761685926038) (lf 3359007)) (node (lf 50031738724379) (lf 4362575901) (lf 6241820701) (lf 3162451)) (node (lf 1417385) (lf 15638077641) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 63228026183699) (lf 1693423836756607064)) (node (lf 86321931657363) (lf 12282388631) (lf 66526963769417) (lf 3309867)) (node (lf 837755303000948874) (lf 1441222253865304112) (lf 794719) (lf 3375457)) (node (lf 100617059360903) (lf 113263389532298) (lf 7315677259) (lf 1884262))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 106114751783085) (lf 5973385299) (lf 1056889)) (node (lf 3691175955) (lf 16711688361) (lf 123709622395033) (lf 3506487)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 123709890896033) (lf 3211625)) (node (lf 15637815465) (lf 14027432077) (lf 16108069036) (lf 100066027552796))) (node (node (lf 5301723147) (lf 63225878470707) (lf 14832803989) (lf 3326211)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 14832853195) (lf 3178821)) (node (lf 4362346521) (lf 1035941177416278150) (lf 1612345848116068390) (lf 3252619)) (node (lf 102266259726474) (lf 113813078204559) (lf 132506990543024) (lf 113261912113206)))) (node (node (node (node (lf 1006706695) (lf 123158187999296) (lf 1006706695) (lf 1006706695)) (lf 26941189349415) (lf 132506252353741) (lf 8121131061)) (node (lf 5570453523) (lf 1482931) (lf 1777753) (lf 3490079)) (node (lf 6107127819) (lf 106115557187741) (lf 123709890977997) (lf 3408215)) (node (lf 1368103) (lf 1663051) (lf 13282196226605859799080) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 133055269191766) (lf 110512261243017) (lf 110512261243017)) (lf 96768768655502) (lf 120410953392339) (lf 1990875)) (node (lf 99516339658901) (lf 12953510069) (lf 123709622509781) (lf 3522863)) (node (lf 981886983751221386) (lf 12953559217) (lf 6376054863) (lf 3490145)) (node (lf 819750800968704134) (lf 6241755211) (lf 199018853187626) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 132504104607919) (lf 7852466261) (lf 8658034801)) (node (lf 5838921751) (lf 1116998272919437464) (lf 9150593986187708924056) (lf 3440955)) (node (lf 2214813711) (lf 12027664488512367419398) (lf 123709823778976) (lf 3391851)) (node (lf 3154485291) (lf 8707854109071898132620) (lf 62129722499121) (lf 117658213859356))) (node (node (lf 9961593105863866925062) (lf 11289920813158069854226) (lf 48934106587207) (lf 3514795)) (node (lf 10268893333) (lf 12550758555) (lf 990912328639266970) (lf 3293509)) (node (lf 53330676293661) (lf 5973286983) (lf 128108608413863) (lf 3473785)) (node (lf 7315234859) (lf 114363102445710) (lf 64329148424243) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 136352327729216) (lf 4764852231) (lf 4764852231)) (lf 1360113478899417126) (lf 1080987069898653896) (lf 136905641074869)) (node (lf 12013723795) (lf 12685058197) (lf 66526963769431) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 106115557073053) (lf 123709890928797) (lf 3539287)) (node (lf 30239724199943) (lf 50033081278475) (lf 136904835915977) (lf 1425454))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 62125695688749) (lf 120410953375891) (lf 7852630109)) (node (lf 954862087519248530) (lf 12953510041) (lf 136904298930391) (lf 3277107)) (node (lf 51131384569883) (lf 178126521466952) (lf 53332555800657) (lf 3309923)) (node (lf 3288670247) (lf 5436448781) (lf 925805) (lf 113259898847256))) (node (node (lf 95118293049483) (lf 1080969475564880044) (lf 14564368595) (lf 8657969217)) (node (lf 118207768879239) (lf 1531963) (lf 50033349713947) (lf 3350935)) (node (lf 1288081172622163990) (lf 127007486189767) (lf 7718363235) (lf 3457393)) (node (lf 3959775243) (lf 52232104534087) (lf 13577380161132188794928) (lf 131951865233436))) (node (node (lf 113259295359110) (lf 102816485367955) (lf 12617996333166656798742) (lf 3244303)) (node (lf 10268876937) (lf 35738222026797) (lf 6510321755) (lf 3342663)) (node (lf 123708011454621) (lf 5436416009) (lf 1044962122311188646) (lf 3219847)) (node (lf 11879686315) (lf 62127843434573) (lf 1666395090623021106) (lf 105565599039546)))) (node (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 63228026200147) (lf 2039929)) (node (lf 14161436819) (lf 170427993702422) (lf 66526426882073) (lf 3211559)) (node (lf 120407060603019) (lf 851282596235411612) (lf 1008927827197264028) (lf 3490139)) (node (lf 10847144912192706764806) (lf 120410416455883) (lf 1117024664621465768) (lf 1687630))) (node (node (node (lf 5033385995) (lf 131956428636256) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 1089988771796639890) (lf 1711438234930348092)) (node (lf 1677910023) (lf 12953493657) (lf 136903762043033) (lf 3359031)) (node (lf 121508719730837) (lf 14228750536) (lf 106390194929471084095537184) (lf 3424615)) (node (lf 11879653543) (lf 15906480331) (lf 7584194637) (lf 126454038577176))) (node (node (lf 112161729912970) (lf 32439284441139) (lf 14832836821) (lf 3227907)) (node (lf 819738705199775878) (lf 32439015923739) (lf 12765570287405265141786) (lf 3473729)) (node (lf 1318945) (lf 118211393151111) (lf 1892455) (lf 3391859)) (node (lf 102816082649227) (lf 12322848423588720590862) (lf 132506789224625) (lf 113261375242286))) (node (node (lf 1543675923) (lf 1089971177462849682) (lf 119311441649815) (lf 3490073)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 6241869853) (lf 3457359)) (node (lf 123158188531868) (lf 14564270279) (lf 66528037642343) (lf 3441021)) (node (lf 12685025453) (lf 62128917192781) (lf 16309182643) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21463cb823d0f39 0xfb2429c385067d 0x2a42ac3f106fa 0x1e1c39d485781ae) (w 0x1a1e3c3868690b3 0x15fc421485b8db2 0x12ac3df485d907a 0x1b62430c57f10bf)) (q (w 0x12ac3e048638f0e 0x55a432c84d107e 0x19c437148678222 0x21a625587928dc7) (w 0x217e424885f1079 0x1a3c196866f0dc1 0x21b63b6876a90d7 0x21a43d6486f8dba))) (q (q (w 0x21ce08887fe90e3 0x1dca43ac385099d 0x21de34886270ce2 0x1aa243cc4bd067d) (w 0x1db439546a98f0e 0x149c2a1487b8ed6 0x21fe2bf862290fb 0x220641a81111001)) (q (w 0x1c9a441c0210015 0x1e1432248858d0e 0x22263b488878ce6 0x189a445c7870ed1) (w 0x1e123b5c66b0ed6 0x1914446c7270f0e 0x1da2448c543111f 0x21fc2b1889390b2)))) (q (q (q (w 0x1e1c36548958afe 0x225e33687408d97 0x1dbe3b788998ad2 0x1892445c88b0d7d) (w 0xe1c2d2489b9112 0x227e0e185a4913b 0x2a450c02107dd 0xeec42948a3809a)) (q (w 0x1d52453c3ef114b 0x22ae3c288a98f0e 0xcfa456c3390751 0x19c434848af8742) (w 0x22c60cc82168d23 0x189a459c23d0659 0x1e3c32248899112 0x22de347866f116b))) (q (q (w 0x22e635587590d19 0x56245dc34107dd 0x229c1f848bd8222 0x22fe0e98218914f) (w 0xcb2460c16b0f49 0xd743d348c38db2 0xd7441a48c58f42 0x1dd435a48c7904e)) (q (w 0x61413786930d6b 0xe042b785a284df 0x232e17d83269193 0x18f230ec2950c39) (w 0x2336323860f05fa 0x233e2f483c50bc5 0x234611d858b0ba9 0x234e1be83850915))))) (q (q (q (q (w 0x174c39dc8a90e75 0x191c2db857f0ace 0xd9c203833e9153 0x22e40ac48d586fa) (w 0x5a4060815a91af 0x9f6147827c91b3 0x203a46dc6cb0db1 0x229246ec17302ea)) (q (w 0x1d9c37548a588ae 0x142c19b87230dd7 0x1c8e0d485748a17 0x1ca246fc2bf0319) (w 0x1542470c77b0efa 0x19cc3bc48e3881a 0x2396398872e8ce7 0x1d6437f48e78dc2))) (q (q (w 0x23a620885508dff 0x1b0a380c7310e01 0x22142a0466b8cd6 0x1dec3be86da8d87) (w 0x2a476c32b11d7 0x23c608d88ef823e 0x23ce08c811d0015 0x1c9c38cc7870e31)) (q (w 0x23de33786d291eb 0x1a24366c77d0d99 0x23de47b871e91f3 0x23ee47988f10ff9) (w 0x1bc247ec7190ef1 0x1a6c19b88ff8cd2 0x240e204833e9203 0x240a482c35d07d1)))) (q (q (q (w 0x1e2c32249038a1e 0x241e16288de8f17 0x8a243cc4b310f1 0x120a484c24f0352) (w 0x19b4355490b886a 0x4b4004812a921b 0x4b6202833e8257 0x243e29985311031)) (q (w 0x189a35fc7870d7d 0x1afc36c491190de 0x21de43b81549227 0x1a3c150866f0d8d) (w 0x1c463b68710922b 0x246623b89178d16 0x1a2a386c7870e19 0x1d643c6491b8cd6))) (q (q (w 0x86c48ec6450d56 0x1abe33886ae923f 0xab2490c2470669 0x125c3fa49238352) (w 0x1dea492c7ed0fd2 0x19bc34749278efa 0x19bc39785409253 0x24ae18689068e5f)) (q (w 0x1ab2496c2470319 0x19be347821b0cde 0x1a5c13886630d6d 0x1a3e37383368cc7) (w 0x1a6a497c2c50319 0x24b2334c1850cd2 0x239c195469b8496 0x24c60ef800a925b)))))) (q (q (q (q (q (w 0x1bea499c437090d 0x1df438d46fb8f0e 0x136c387c70f126b 0x24e648d8154926f) (w 0x24ee3268647102d 0x1f8249ec35d07dd 0x1924323884d049e 0x192c3238842927f)) (q (w 0x250e12883349283 0xa5c233813f016d 0x19b4346815a827f 0x13403a42978d56) (w 0xcfa355c3ef07d2 0x25162a783e9077a 0x4ac02a4947880a 0x1f7a4a4c3bd0a1e))) (q (q (w 0x14b441347df8a66 0x6a4118494b8a62 0xfb41b48053129b 0x20d24a7c07107de) (w 0x1e124a8c8470842 0x1e16322832b10c6 0x108440a4863860e 0x18cc3188953901a)) (q (w 0x179c0fe822892ab 0x20ea4abc40d0492 0x15fc2b349598a5a 0x2576299882492b7) (w 0x20ca435c86b02b5 0x8b24afc7d3020a 0x17a24b0c07103be 0x10cc24348d591aa)))) (q (q (q (w 0x178c1c385a292c7 0x40c3ea49658bce 0x1cc43c749679002 0x22de45b815a8f1f) (w 0x25a61c2838b0bd1 0xfc41c283bb082d 0x19b43ab496b87de 0x1f4c27f883292db)) (q (w 0x102c2c9838c92df 0xcec19e841692e3 0x1d363c3874c92e7 0xd841f749758ed2) (w 0x25e60e982e492ef 0x624167497b8602 0x62c16842cf85a6 0x1db43b042d3830e))) (q (q (w 0xfc41dd83a88ec3 0x1e1c3ae497d87de 0x178c1e285c88f0f 0x26060e5897f8bd2) (w 0xf144c1c5a30bd1 0x25942e489858672 0x26262178484930f 0x262e31f88eb0651)) (q (w 0x1b024c6c42f067d 0x1d724c7c75f0efa 0x149c3d246738ce6 0xc7e148831e8ebb) (w 0xfba4c8c7690c51 0x7dc0c6499387e6 0x265e36c8328932b 0xca44ccc8db05c5))))) (q (q (q (q (w 0x26760e2818c9337 0x1a4c4cfc7750cb5 0x7544d0c1850006 0x181c31349a3839e) (w 0x269625586268c0f 0x1da23afc77d0ebd 0x8cc2f349a78f0e 0x26ae0e9821c9353)) (q (w 0x1cc4d6c0710015 0x197432d8002935f 0x19761be83688cb7 0x7923b5c76b0efd) (w 0x18142fa49b183f2 0xa8444586289367 0xfc432e83ec9117 0x8bc0fb81e48cbb))) (q (q (w 0xc440c649b58462 0x236e46d82e4936f 0x2a4dcc40b067d 0x19c436a49bb812a) (w 0x1b56302863e8ce3 0x15a24dec3010fa1 0x1b2c3bc49bf8332 0x1b1633686c49383)) (q (w 0x8c2336c66d0dbd 0x19b43ab46df839a 0x30449c829e8cdb 0x21e406984848eaf) (w 0x1d463ac87509387 0x7fc11646d18da2 0x6fc116475983f2 0x1b163628740938b)))) (q (q (q (w 0x16c23a0c26705c5 0x1df43a749c783a6 0xb9436885ae8e9f 0x272633882e08da3) (w 0x17a24e5c5b50bc1 0x1dd438349cd8466 0x240a4e7c6e70e0f 0x15342a889038a1a)) (q (w 0x274e206854a93a3 0x1ea24eac23d0f51 0x16dc32049d790a2 0xd54257833e93b3) (w 0xd9a4edc48d090e 0x123424389dd86fe 0x27862db85d693bf 0xfc239fc76d0e7d))) (q (q (w 0xd5419f476d86ba 0x2796287833e93c7 0x12324f3c3010f95 0xcfa4f4c0270056) (w 0xd541f449eb88be 0x27be0c5825a93db 0x168a452c8a50915 0x27c62f085e7038e)) (q (w 0x12bc4f9c4b5067d 0x27de1af848c93eb 0xcfa4fcc40d0bcd 0x269c31349fb898a) (w 0x26a62da89a893fb 0xcfa4ffc25d0559 0xa5430d4a0188b2 0x14344f24a038c5a))))))) (q (q (q (q (q (q (w 0x281e24f8626940b 0x95e12c818704ad 0xa8212cc5571021 0x1682362c5670d8a) (w 0x16c2504c62d0396 0x15842ea4a0b8ea2 0x4b6204812c8ac3 0x6c2506c40d07d1)) (q (w 0x283e15681b18382 0x284620484051401 0xcd2509c52b0f45 0x284c3cf4a158522) (w 0xc4cf86e69427 0x9944d046e7866e 0xc5c0a0499f84be 0x104419f4a1780ae))) (q (q (w 0x286e0e986d09433 0x28762a883c30a99 0x287e19c833d099a 0x1532480c9010309) (w 0x1f3a510c54f070a 0xd92511c827020e 0x24b429f4a2586fe 0x147419e851e925b)) (q (w 0x147e02883f08a3b 0x289e02480230015 0x18b2514c9990655 0x198c0c24a2b8396) (w 0x28b606e800a8cc7 0x30c0ab4a2f81b6 0xabc34d4a318a62 0x28d63be86889467)))) (q (q (q (w 0x14fa51bc6051111 0x24d43c4488f911e 0x28ee32284d91473 0x28f6291864b09ee) (w 0xe461c883970dcd 0xe5e1c3837d0af1 0x40c51888f905c9 0x290625b8486947f)) (q (w 0x290e14f891b02b5 0x291632683070651 0x244632989110651 0x1722523c4150a95) (w 0xb7c2fb4a498792 0x16dc2d64a4b8b66 0x293e2c885e8949b 0x1c6a30ac6151339))) (q (q (w 0x1374433871b946a 0x1bac382499d8222 0x1b9a201c403066e 0xcfa375c4230836) (w 0x17a2263c4c70986 0xcb431482330afa 0x27ee26089fa8e0b 0x137250cc40f1431)) (q (w 0x292251ac395020a 0x29462f485e10406 0x55a442c8850a85 0xd742464a538206) (w 0x27164e2823094ab 0x295e1f780230d55 0x2966028804907d9 0x296e26d88f50a7d))))) (q (q (q (q (w 0x174a0e4c1c90061 0xa7a52ec5810802 0xb1c0c64a5f9236 0x2216442815694c3) (w 0x2466067891902ad 0x298e0d285950ae9 0x14fa532c3f90a85 0x1e3c38a4a678956)) (q (w 0x29a623b878f8c8a 0x223a535c7890c89 0x13dc4474a6d8a0a 0x1dec3be878894df) (w 0x18ec3bec6450ef7 0x1bc637883368f13 0x18f2538c2b50319 0x176c3164a738ef2))) (q (q (w 0x174c39d856294eb 0x1c56398871494ef 0x1dee322877b0c81 0x1e42534c0cf14d1) (w 0x19141738a798ce2 0x1ccc3718a4494f7 0x1b2637286c894fb 0x29fe322829f0f22)) (q (w 0xc043bd4a81818a 0x120c01484868ef7 0xfb401283e89507 0x2a1e01083f0950b) (w 0xa8a544c40d1509 0xd9c2414a8b8d92 0x123c2414a8d9506 0xfa45428368951f)))) (q (q (q (w 0x2a4e25b8a089523 0x55a54ac4b70a95 0xf142a54a97819e 0x22ac3224a998792) (w 0x2a6e2bf85629157 0x2a762cc81c10ae9 0x6320d2c1a50ae9 0xac1b24a9f8586)) (q (w 0x15ea550c5730aea 0x227c2bd4aa386c2 0x1644316489f8ae6 0x2a9e08882e6954b) (w 0x1372554c3410911 0x3642674aab8222 0xcda556c483091a 0x14b432246ef8dde))) (q (q (w 0xcdc47f86a2955f 0x1d8e3b1861091ff 0x158c2b481b90b1d 0x2ace25b8a8c9563) (w 0xcda20dc41b0721 0x1cc438f49cf939e 0x29e653c86448e3f 0x52255ac0cf053d)) (q (w 0xcf420a4ab780be 0x2aee2578a8c9573 0xb8a53eca7d0a7d 0x9440c64a7994f2) (w 0x2abc4468540957b 0x28e426d488d89ee 0x117c2a84a398c8a 0x25c0054aaf8a9e)))))) (q (q (q (q (q (w 0x2b061ae8482957f 0x291a561c5910bc1 0x24fc49d4a4788b2 0x275e19189d6927f) (w 0x236243fc64f10fd 0xd5c4b848d98a4e 0x269632889a492e3 0x2342433c52d10cd)) (q (w 0x193c44a48d18c9e 0x252628c8948912b 0x29ba496c6591259 0x149c4424ac58a46) (w 0x296e2918a5a910b 0x218a4a3c339128d 0x149c44648638c9a 0x2b1e32988c2911b))) (q (q (w 0xa332c6650005 0x197c00146678cce 0xe33080028cbf 0x612330c6930309) (w 0x1a5c0c246938d2a 0x61634c81848d2b 0xcda146c6bd0519 0x1bb419b46978dd2)) (q (w 0x1a663c88644866f 0x19fa322c78d0c89 0x1cc4342467f8e62 0x1a0637286808d0b) (w 0x1bca35ec7750e69 0x1dd433a46e58eea 0x1a763ba869c8ceb 0x1a4a352c7750d49)))) (q (q (q (w 0x1ddc34b46938eee 0x197e3b3865e8d2f 0x1a52001c7530005 0x1d4c19b46958ea6) (w 0x19963928664866f 0x1a8a374c7250ddd 0x1b5c35d46a38dae 0x199e36b86668d77)) (q (w 0x232a36bc1c31191 0x14c454b46ed8c9a 0x1bce296899c8ddf 0x253a392c3cb1291) (w 0x58451f4731800a 0x1d4e3258ac48e6b 0x22323b3c53114d1 0xef42a547758c96))) (q (q (w 0x11e40a983e08eef 0x24d438886ff09be 0x1e36535878b0c8a 0x1bf23c8c1f90319) (w 0x61c4c1488d926a 0x27c4464c5c90406 0x25263b486249197 0xca24a7c0230559)) (q (w 0xf242f342f985f2 0x24024cec3331307 0x283a51fc5850b0e 0x1b62534c0070132) (w 0x22ac2eb4a97910e 0x2b2616e85b0958b 0x1ae2565c2530319 0x94456546b98cca))))) (q (q (q (q (w 0x2b361cf8a909597 0xea2567c1050ddd 0xfbc1f48ad1809a 0x17a410185c895a7) (w 0xc143344ad58bc2 0x190447e84dc95af 0x2b6618084ff020e 0x29aa56dc6131549)) (q (w 0x13fc51a4add926a 0x1564333873895bf 0x2b8e54b832c95c3 0x15f4196886f0c51) (w 0x21be2f385e10466 0x2b12572c59114a1 0x10e42464ac58b6e 0x2ba61b1848c95cf))) (q (q (w 0x55a575c4c115b5 0xcd2576c8b51252 0x18fa577c23305e6 0xb045304af18ef2) (w 0x2bce54b832894c3 0x8cc32085b50bcd 0x17c42d3863a95eb 0xf8257bc92709b2)) (q (w 0xda41f74af98dfe 0x2bee1d4804d000a 0x13fc18388ed0c7d 0xd0c1c848ed8c0a) (w 0x199c3a54afd8692 0x21fc4ba8a4c95ff 0x22ea4bac6050aae 0x90a45dc47700c6)))) (q (q (q (w 0x632121c6930d66 0x16fc4804315862a 0x9742f945c18b82 0x2c0617d89108d67) (w 0x2c0e128830d0669 0xd42582c8ab0ba5 0x2a82583c6670dee 0x10642434b098b22)) (q (w 0xcb433685d89617 0x2c361a385628cdb 0x2c3e08284ff09b5 0x2d2534c09f14d1) (w 0x1232048c1470122 0x273c2154b11804a 0x28ee1ca8a3a939f 0x14f2589c01706a5))) (q (q (w 0xf0c2094b1591ca 0x2c6633386f6962f 0x18ea58dc1710651 0x10642414b1d8b6e) (w 0x110258fc4d90682 0x2c8624584830132 0x1782591c5930ae5 0xf6a592c38106fa)) (q (w 0xf6a589c3dd1626 0x199a593c3b3075e 0xf7c1ed803b0026 0x2cae04c800a9653) (w 0x17cc2f8808f0851 0x2ba606e8ae8965b 0x16b2597c3410915 0x120a1d7c3b9075e)))))))) (q (q (q (q (q (q (q (w 0x181458e4b3186b6 0x15ec1c085749667 0x2cde1b1848a966b 0x2a361c6c302ad) (w 0x2cee06b8b3981a6 0x2b5259eca190a9d 0x9043764b3f8716 0x2d0e17d87849683)) (q (w 0xc9a5a2c34708e5 0x183c30685c10482 0x174a5a3c6410c7e 0x2d2e1fb8b498b7e) (w 0x2d3659e84af0a99 0x2d3e19d837d1641 0x2d4619d835b1641 0x2d4e19c859315a9))) (q (q (w 0x17d25aac0bb1615 0xcfa5abc25d0832 0x22d228ac5150a26 0x2d661fe872f8e5e) (w 0xc042a088e10c81 0xac0d748e18a0a 0xa025adc5750ae6 0xcfa140c2ad051e)) (q (w 0x12c419f4b5d8b36 0x165c2b94b5f8976 0x15cc1bf8aa08b2f 0x2d8e2328a0296c3) (w 0x214a5b2c591154a 0x280a429c45f0786 0x6325b3c33b0b36 0xbec19442cb8596)))) (q (q (q (w 0x2dae17d832a96d3 0x2ac2350c6650d41 0x125424886e90e92 0xcec1c38a0296db) (w 0x173e2e7864096df 0x7625b8c6670df1 0x17c25b9c6610d4a 0x155c5bac78b0ec2)) (q (w 0x2de613c82ac96ef 0x2a5bdc57d0acd 0x62430d4b7d8092 0x9e40054b7f8b42) (w 0x2e0e17d892c9703 0x6325c2c2730319 0x23d426e4b878566 0x1e3c2108b4491eb))) (q (q (w 0x2d161f985e68f1f 0xc525c4c0c102ad 0xd742b94315862e 0xfa41bf8a909717) (w 0x2e3e2ab8562971b 0x22861af88a10915 0x11d4239801b06a1 0xcec1aa8b2086a3)) (q (w 0x2e4e02583ec9723 0x14fa5cac0db14a9 0x1bd41a7487b90f6 0x1a5e2b28697003a) (w 0x1bd611f82410cd1 0x6562c381950ac9 0x2a5cbc0cf02b5 0xfb25ccc123024a))))) (q (q (q (q (w 0xd042b14b9b871e 0x2e7e01181ae973b 0x27aa3b1c6e90ec5 0x15f42bc4ba1877a) (w 0xa2c22787629747 0x10e406d8486889f 0x1904227863a8ec7 0x2e961df85e0889f)) (q (w 0x2e9e2038591120a 0x26e25d4c47b07d1 0x166c56a49b9880e 0x27b25d5c33f0816) (w 0x2b441f749ed8816 0x132a568c35d120a 0x26e2265c339067a 0xd545694bad8862))) (q (q (w 0x23261df88c8975f 0x2b525d8c2070669 0x23244f84bb3974a 0x2b4c1c08ad49193) (w 0x2ed620583390c5e 0x9b25dbc3bd1401 0x19dc03746b78d6e 0x2eee0668bb98cbe)) (q (w 0x2ef624683e709dd 0x15e25dfc1ad1545 0x11025e0c1ad06c2 0x2645604bc388ae) (w 0x29525e2c35d0916 0x227a5e3c09d012a 0x6325e4c5730716 0xd5c2cb4bcb852a)))) (q (q (q (w 0x2f360df81ae8b2f 0x150c31485d10659 0x221c472886d0db2 0x17a2e8c8b50f16) (w 0x8160a18145040a 0x11ca5e7c42108e9 0x15fc2ec4bd18842 0x2446302891097a7)) (q (w 0x2f5626c870f08f1 0x2b4a47bc8f705c9 0x1aec3784bd786fe 0x1bca5ecc26d0d77) (w 0x3045214bdb8182 0x2f7e33882e497bb 0x2f8619f83c90bc1 0x27ea5f1c5910ae5))) (q (q (w 0xc2c0c64be5880a 0x2fa6230861a97cf 0x2fae307860d0b81 0x29825f6c10709b5) (w 0x9c5954bef861a 0x2fc61af848a9657 0x122a5c1c4f71705 0x141453e4bf38972)) (q (w 0xc1c282892c94fb 0x2fd61808640925b 0x2fde2458457114d 0xfb25fcc9f706be) (w 0xc4c4db4bfb80e2 0x4240868666936f 0x2ffe181832897fb 0x300611a82390cc1)))))) (q (q (q (q (q (w 0x300e17d88db16d5 0x3016085810f0cc9 0x301e28c8517067d 0xbd41944c098a96) (w 0x8d411c81849817 0x8c1118bcc981b 0x44447a853c979b 0x303e124822c91eb)) (q (w 0x10f2608c07107e1 0x6cc1184c1388ae 0x108449b4c15938a 0xac118493797a2) (w 0x279622f89e4982f 0x133260cc1a30ae9 0x4640a24c1b9442 0x307e32c88b4983b))) (q (q (w 0x159a60ec0ab1839 0x6ca449c6291126 0x68c1144c218386 0x2f9e1868be69847) (w 0x562612c10712f5 0x2df2613c1050a5a 0xc0450d4b7d812a 0x25ec4e089d89437)) (q (w 0x2cfc46449c18602 0x214c02484ee9853 0x30ae1d283e907e2 0x28225b1cb630c59) (w 0xfa25bfca0316fe 0x26ec2434c2d8816 0x120c595848a9377 0x15f40c7888a985f)))) (q (q (q (w 0x2592445c5730af6 0x17c2618c1870492 0x122a4d3c87f134e 0x61c0f24c339786) (w 0x13c4da8c150366 0x7f40c64c35982a 0x229645283ee986f 0x13ba61cc43713bd)) (q (w 0x70c0d74c3b874e 0x123261ec5730af6 0x115c2454bf797ee 0x1ffa61fc35f13ee) (w 0x16ca620c63303a6 0xe2c2bc4c438aaa 0x311e1ae857a988b 0x30f2624c35b067d))) (q (q (w 0x6c41404c4b86ba 0x3136619848c8363 0x64e0cd81931341 0x2dfa627c5570be1) (w 0xf0c20b4c5186aa 0x31563af85f498a7 0xa7262bc6af042d 0x229452a4c5984ce)) (q (w 0x229a452c35d0eda 0xe7262dc45708f6 0xe042454b7196e2 0xcc41664c5d8716) (w 0x15262fca2b0522 0x2772104c1fd0412 0x27762468487004a 0x31860d880230501))))) (q (q (q (q (w 0x79a597c48f165d 0x942bd41e78096 0x18143124c638046 0xce44698bae98cb) (w 0x31a617d879a98cf 0xfba635c1991079 0x31b62058ad50702 0x2592637c5910ae9)) (q (w 0xbf41704c718b6a 0x145c0964c7384be 0x311263ac54d0aa2 0x63c4ff4c4586ae) (w 0x31de1de83a893ff 0x18f263cc38106d1 0xdfc1b44c7b8b6e 0x31fe2ab85f298fb))) (q (q (w 0x1e7a640c59b0bc1 0x12dc4874c8380da 0xd1c1ef4c858eba 0x322648e821c990f) (w 0x1fb2645c06d116d 0x23043ce4c6b98d6 0x1f32646c54f1183 0x1f5a647c7f90206)) (q (w 0x1f4a648c8030206 0x290a649c7ff0206 0xff41ee4c95819e 0x27264e48698992f) (w 0x1b44044c9985f6 0x76433286a69937 0x26c64d882288d4f 0x289e1168a270451)))) (q (q (q (w 0x3276178863104fd 0x139627284590881 0x121264fc249144d 0x21ec3134ca1886e) (w 0x329659a83649947 0x8a2653c3830061 0x15ea654c1c50382 0x116421e4cab8682)) (q (w 0x32be01680fe995b 0x632658c1db0f2d 0x12ac3d74cb3855e 0x12ac3dd4cb58fb6) (w 0x31742d14cb79076 0x32ee50c85e89973 0x63265ec3e50919 0x330619a8cbf862e))) (q (q (w 0x330e3ff84f90f91 0x331633487390ab1 0xf72663c39507b5 0xf1c0a54cc9872a) (w 0x1c72665c5190a9e 0x2be626c834115f2 0x2e2a666c1a70559 0x632667cbc50c56)) (q (w 0xad46594cd18582 0x13dc28287d099a7 0x335e302882299ab 0x313266cc6050f55) (w 0x28742904c4d8c62 0x7144ca4cdb8a9a 0xbc404b8c9c932b 0x337e2ab87ee99bb))))))) (q (q (q (q (q (q (w 0xbc2670c2ef0461 0x92c0c6830b04ee 0x32a2671c221048e 0xf2c02f4ce585d6) (w 0xce419d852099cf 0x25be66a896e99d3 0x1532675cce91441 0x37a676c4f1091e)) (q (w 0x8ba677c4871506 0x15d2678cc630356 0x8ba679c6310aba 0x63267ac021004e) (w 0x33e61268cf78492 0x150267dc33d0825 0x12c0f24cfd87fa 0x7040c38ca9045e))) (q (q (w 0x15fc2ea4cff838a 0xcec50c8b529a03 0x34162c885e29a07 0x1372683ca190a95) (w 0x119466d4d09872a 0x1c1b34d0b8a9a 0x2c12686c4411642 0x2e0a582c6490b6e)) (q (w 0x16925c1c5350eba 0x343e31581cb0716 0x15d2688c1d30b5d 0x1c21e4d138b32) (w 0x1440974d1586ca 0xc6c0c5831c9a2f 0xda41de8ad28637 0x1934407431d9522)))) (q (q (q (w 0x22643224d198c96 0x10845ea48998aae 0x201c24f87b297ab 0x1fd424f87b09a37) (w 0x347e0158c2e9a3b 0x1ef2690c20712c9 0x210a691c497093e 0x349669187c50932)) (q (w 0x349e41484ab0f71 0x20c255cc33b1571 0x2a692cd251a4e 0x19cc31e4d2981b6) (w 0x143c1d184ee8ce7 0x120c1c08a8c9a57 0x34be02582289a5b 0x8ba698c3f30a95))) (q (q (w 0x131c4744d2f9a5e 0x10346414d338672 0x71c0e1822e9a6b 0x31b619c8c6c9a6f) (w 0x34e619c83a910a9 0x2e2269dc59d12fd 0xff43f34b8982c2 0x40c3e34d3d8fe2)) (q (w 0x153c257812c9a7f 0x350e4fa85509a83 0x199a6a2c06d0fcd 0x17a6a3c6f100ca) (w 0x35260a2814b0086 0x349a272c09d09c9 0x19345b54d239a46 0x2aae2968aaa96d7))))) (q (q (q (q (w 0x30724f0c64913c1 0x102c6404c1d8622 0x1b5632386d49a4f 0x2f3a4ecc64913b1) (w 0x3746664bcf8a52 0x28d62958a34999b 0x2b7a587c52d161d 0xe145a74adf8a56)) (q (w 0x22f629688bc969f 0x2ffa6a5c4bb16a1 0x14c45cb4d4d8c8e 0x307e2938c1e972f) (w 0x2c6a67ec65519f9 0xcf44a34b1b8cb2 0x1e3e295878e928f 0x24b24e0c6491381))) (q (q (w 0x61c69d492d82de 0x28de3238a369a77 0x23b2566c3391599 0x19344c548ed8c8e) (w 0x2ffe3268bfe9317 0x226a3c6c5330f19 0x194c4374d4f8c8e 0x1c16329870490df)) (q (w 0x1e603c800500f5 0x1ee071800701c9 0x2d2a071c65514b9 0x14a45e840e58c92) (w 0x2d2e25d8b9094bb 0x31325e8c525192d 0x149467e4c4d8c66 0x2cce3278b32992f)))) (q (q (q (w 0x28ea601c64d1805 0x192c4704a3b8a56 0x24de294893691c3 0x32625a1c64d1685) (w 0x14a45ea4c998c9a 0x2c460108b108a53 0x49e0028007024d 0x30825eac5570ac9)) (q (w 0x79267ec02b0ade 0x35461148d2f03fa 0x2b626a9cc7907d1 0xd1c2b34d55872a) (w 0x35662be897e9aaf 0x356e19a831719a5 0x122a6aec3e50af5 0x6844b24d5f86ce))) (q (q (w 0x14c32e4d618352 0x359611687969ac7 0x16926b3c04f144d 0x15426b4c575166a) (w 0x35ae50f854f13d6 0x291a6b6c57f0f4d 0x1baa523c33b067a 0x16042e04d6f868a)) (q (w 0x15fc42745c18b06 0x28cc4084d71908e 0x3296652857a9ae7 0x21044198bcf1051) (w 0x35de1ca84de9aeb 0x20ba6bcc6010f55 0xe542d94d7b8c0a 0x21ee43d86289afb)))))) (q (q (q (q (q (w 0x5f26bfc0950251 0x139c4e94d81881a 0x14644fa4d8387d2 0x361e1868cd29b0b) (w 0x17162e2805d0415 0x186a6c4c6050f59 0x18144254d8b88b6 0x1f6c27f883a9b1b)) (q (w 0x364627f87a29b1f 0x1fd26c9c1ed16e5 0x30c5e74d958c0a 0x347668e87e89b2f) (w 0x2c326ccc46516fd 0x15245c64b0d8aae 0x36762bf86249b37 0x367e188827305e1))) (q (q (w 0x3686187811905e1 0x2df26d1c6f50de1 0xdfc4f54b7d8042 0x34a24f5c487091a) (w 0x1df436a4d29999a 0x48c5134da58c8e 0x2bc64438af09b4f 0x17ca6d4c267053d)) (q (w 0x116c54146738ce6 0xf8230dcbe90c36 0x2a5f4c8b50e02 0x13841f44bc5978a) (w 0x6643f34dab8906 0x74c3cd4dad903e 0x36c60cc87a69b5f 0x40c3e84db38f32)))) (q (q (q (w 0x36de0ac88bd1b6b 0x16445ad466f8cde 0x36ee2ab88349b73 0x36f640e83951065) (w 0x1bca6dac1111b69 0x28045414dbf872a 0x33c06087b89403 0x1b160cc86c48f73)) (q (w 0x223a6e0c6510e5d 0x1ffc3d986510956 0xa4c0c64dc38eba 0x371e32888909b8b) (w 0x8b268fc0051a3d 0x3726002802303ca 0x4446e5c1050f91 0x1ecc06187fa9b9b))) (q (q (w 0x1ec406187e89b9f 0x3043df47b18f72 0x33243f347b98332 0x33260b487a48fd3) (w 0x22f26e8c66b18b1 0x315c34c4dd39252 0xdf41c2890a98af 0x375632486449217)) (q (w 0x35d26ebc0cf0541 0x21444094d758e2a 0x194c426485193aa 0x16dc6884dd98cae) (w 0x377628c84c69bb7 0x121a165c2c30595 0x23dc26e4ddf812e 0x378628086e891ef))))) (q (q (q (q (w 0x2d2256bc30315ad 0x140c51f4b4987fe 0x173e2e7872e9bc7 0x379628185010de1) (w 0x3782532c4a714c9 0x1cdc2ac4de18a06 0x18143078cc49bcf 0x2a8e0d58aa29bd3)) (q (w 0x85c10c8015033d 0x37ae00c819c842f 0x37b62ba8d371ad1 0x37be31286390ba9) (w 0x2e6a6f8c0bb02ad 0x1d442d74b9b80c6 0x37d6038822c9be7 0xd4e33386f706a5))) (q (q (w 0x2caa6fbc1a7045d 0x43432d4b2b874a 0x344e0d18d129bf3 0xcaa6fdc0bb116d) (w 0x25fa4d4c6411352 0x1a626fecd0503fa 0x5ac5794bdf97be 0x14345d54dff8a4e)) (q (w 0x19042d484dc9c03 0x380e50a818c8b53 0x8ba702c317125d 0x10145664e0780c6) (w 0x382e2068a4e9c13 0x89a706c2bf0d35 0x32c32d4e0f831e 0x384e20284c69c23)))) (q (q (q (w 0x1fc00983730dcd 0x18fc1db803508aa 0x5640ab853f0a82 0x23943bc813b0272) (w 0x1b4c36586851252 0xc04081850505c6 0x1b0a01ac64b0a4e 0x192c293811109ee)) (q (w 0x4e6100814080ff 0x308209dc3ff1b45 0x4b42a543b78046 0x38562cd8cba8d0b) (w 0x385e59e84c10a99 0x38663ae8d251111 0xfb270dc4630295 0x3672629c85518a6))) (q (q (w 0xdc42c74e1d8c9e 0xcfa70fc5650ad2 0x38862f389690792 0x388e084826514f5) (w 0x389610e81530545 0x38940cb81911341 0x29ec170810d05fe 0x1b243578c731c46)) (q (w 0x2682639c6990ce2 0x37e2711c0c70196 0x31c7084df98212 0x389e253853c9c23) (w 0x2722714c4f70c7d 0x27ec47449c983a6 0x4b44fd85509c57 0x27ea716c5170a32))))))))) (q (q (q (q (q (q (q (q (w 0x38be2a785510a32 0x38c603480650cc9 0x612710c45f1c41 0x10342f44e339c62) (w 0x38de0358bfc9c6b 0x2aaa71ccde11819 0x170c5ae4e3b872a 0x17da5aec5e70bd2)) (q (w 0x7941144e3d8aae 0x3440054e3f9a5e 0x390e0e581a49c83 0x155c535874f0b65) (w 0x391e3a58e1e9c8b 0x8f45a146698cd2 0x392e03688bc9c93 0x16c24e3c395138d))) (q (q (w 0x27ec2a64b9b9736 0x393e30287d89c9b 0x9c2728c4211365 0x13dc41d46b98d72) (w 0x197c34181169ca7 0x56c45c821c822f 0x22e63328c0c8d07 0x1e5a72ac073045d)) (q (w 0x22c35c4e57845e 0x396606787988d73 0x1e5a72dc4f70f45 0x297c3774e5d8452) (w 0x1140a44a5f819e 0x19c03581169cbf 0x81c0ff8d049cc3 0x399603982309cc7)))) (q (q (q (w 0x399e08086ef0f31 0x1eb2734cacf0f29 0x322c3cf4e6b892e 0x1e7c1fe87a89cdb) (w 0x39c634d87969cdf 0x1e5a739c5990af1 0x192441f49319262 0x2bc627b8af09ceb)) (q (w 0x1e5a73bc46d0f61 0x8f43c24e79929a 0x22ae45585d89cf7 0x351a48fc199123d) (w 0x109c22383ad00d2 0x1a4426d84dd184e 0x1a64447893506e6 0x41427c8a6b0e5e))) (q (q (w 0x351e14386b889f3 0x2bb438a84d308e9 0x1cba269c8b5111e 0xc1c3eb4e7d9cde) (w 0x3a06250868e9cff 0x2bb2741c3071b49 0x3a1e3d18e858222 0x1f32744ce5b0a7d)) (q (w 0x2f7a745c81b020e 0x84445e4e8d83a6 0x22d45a18bdf1252 0x1faa747c11105f6) (w 0x1b9a748c827019e 0x24a46134e938216 0x3a5e1d684dc9d2b 0x13d4535872f126a))))) (q (q (q (q (w 0x1400381289d33 0x1f3c27c882e8253 0x1c0974e9b904e 0x4443cd412f800a) (w 0x144c05881429d3b 0x194c11e8ae28a27 0x3a3e3268e8e9d3f 0x29e273dc6571cf5)) (q (w 0xe543e64ea184ce 0x3a9664187969d47 0x389a06ac0d51c81 0x6646ab4e2787f2) (w 0x196424b86289aaf 0x117c23380fe9c83 0x3aa62db88209d4f 0x11be663846f1475))) (q (q (w 0x3aae24a83f91121 0x3ab62f1820712fd 0x163a655c18f1955 0x1074373458f95fe) (w 0x11d46b78476883b 0x1bc42c2862895ff 0x324447866709e6 0x1a40328aff02a2)) (q (w 0x1c444438769092e 0x53c74b4aff8f16 0x2bfc27a888f0a7a 0x221c5358727126a) (w 0x5943e54aff892e 0x2a9e0e98aa69adf 0x137a74bc2070bc5 0x2f52757c10f0736)))) (q (q (q (w 0x36744034eb18332 0x1e52759c8011006 0x309441d4eb582ca 0x25ea75bc8070fb6) (w 0x201c3ed8eb98206 0x3af653687949d77 0xcd275fc1d31005 0x1b43fc492b9256)) (q (w 0x3b0e0b28a529d83 0x381269fcd3f0fc5 0x40c3ca4e05857e 0x235e46b82189d8b) (w 0x1e6a763cc8f15d9 0x2ec5764ec59d8a 0x5ac0b487b49d93 0x126406184d29d97))) (q (q (w 0x3b360b4879289a7 0x3b3e0b481650f5d 0x1a443cd8e4b0f45 0x12ac4034ed18e66) (w 0x21c6438853e9da7 0x223a76aca310f25 0x1eca76bc53512de 0x14143eb4ed39da6)) (q (w 0x3b6e6c085e69db3 0x190276ec4dd0f45 0x35ec31f4edf9d52 0x119c05a4ee19062) (w 0x39b2233c141028e 0x1c4445d4e6d8186 0xfcc061878b116e 0x22ee0b488911cda)))))) (q (q (q (q (q (w 0x3b1a736c6310f55 0x126445d4ec79916 0x15fc43686289177 0x11842434ee38f16) (w 0x55c0368c8e9dcb 0xff44484ee782b6 0x36c615800a9dd3 0x2ba452a835d1582)) (q (w 0x3b4c03f8cb69857 0x3bb61c786f29dd7 0x522777ce5b10e1 0x299c75b4ef18a36) (w 0x1a2434386cd0e4e 0x4e2533c53512de 0x1e7a09cc3170666 0x5a40748eef1da2))) (q (q (w 0x273a768c62f0572 0x14fc04784a30952 0x24d43938aa709b6 0x1a2434383ad0d9a) (w 0x5a443386f300fe 0x1e6a251c11109ee 0x1ccc33887a3154e 0x1eb2379ce890953)) (q (w 0x5a43798e898956 0x3b4c7618cb48de7 0x3b0e4b78a67111e 0x1e6a379c25d0de5) (w 0x18c1f887a31dda 0x14d44b78a6702b6 0x219c3d14a6782d2 0x3bce2ff8a549ddb)))) (q (q (q (w 0x1fea77acbc90915 0x522251c8270946 0xc5c02b88850202 0x299c231845f07e6) (w 0x123c62284cf0d56 0x17ec005818d1582 0x14d4106835d188e 0xae4157816901d2)) (q (w 0x128c06d80dd0552 0x17ac3178ed10176 0x11845564c459176 0x1aac5d686010906) (w 0x3bac44244618a6a 0x9444b282090202 0xf941f1818d0016 0x187419e8ad507e6))) (q (q (w 0x168c23084810c02 0xabc0b480e9176a 0x156c06d80dd0176 0x3bc2104c2b9054e) (w 0x146a230cd170776 0x1240a488858786 0x2c02b846107e2 0x25cc0c680b5062e)) (q (w 0x14d410686ab14ce 0x14d4761446181d2 0x522533c16901d2 0x2c52c831700ae) (w 0x11a42328973031a 0x118424086010c3a 0x17ac05d84a30a6a 0x31142ad820914ce))))) (q (q (q (q (w 0xa9c25180dd01b6 0x17ac45d820d0176 0x3b4415c82af0c5e 0x2eb452b82ac80af) (w 0x82652a8ef306ba 0x27dc1af8bad14ad 0x150a230c2ad141e 0xcf456a83f30952)) (q (w 0x17fc243848f099e 0x82465c846104ba 0x3a429a820d176a 0x1e8402b8ed102d2) (w 0x82645d862f0572 0x319c230c5fb113d 0x295a251ca5506ba 0xd7c61f8d1f10ea))) (q (q (w 0x1e8a254c2ad141e 0x1bcc25448758222 0x3b4431780e90a6a 0x1e8410484a3041a) (w 0x3b4431788bb00ae 0x3a743d140578572 0x15a104c15701d3 0xcf42674057856a)) (q (w 0x15e31880568953 0x3a243d58a370f59 0x13ba02bc0570572 0x115c4dc46f3823e) (w 0x29541ae8a570916 0x201c01a87da9177 0x2ab651b884a94cf 0x22225d6c35d1de9)))) (q (q (q (w 0x322c4104bb599b2 0x2d445958904988b 0x2f2444f889d1582 0x2cae6b4835d1716) (w 0x6c25e4c7531075 0x319e53482810056 0x311a68bc4870916 0x335c44448bb9176)) (q (w 0x2ab44264e899916 0x1ea466c887e955b 0x221c3b487ad0f4e 0x3b0e1ae848a90ff) (w 0x2642768c55d188d 0x3bae2be8991910e 0x25fa661ccc30ff9 0x61c1298ef18b2a))) (q (q (w 0x179c1df8ad29de7 0x311a77ac35d120a 0x10d46154a5794ae 0xa423f8a249857) (w 0x1f2408287fc944b 0x3be624b87a09def 0x502455c57f1155 0x340277dc045009e)) (q (w 0x31fa77ec7a90b6e 0x31ea77fc84b1b1a 0x31ee42288470c0a 0x15e02b82b70f25) (w 0x1f42746c3011d19 0x1e22780ca5310ce 0x276441b4f038b6e 0x1ecc24c87fa9e0b))))))) (q (q (q (q (q (q (w 0x1e4c24c87a09e0f 0x3c2e2fe8c629e13 0x271e3e889c70f99 0x3a5e1288e970669) (w 0x3c3e2be8f0d831a 0x21424a1c3171285 0xa6473b4851841a 0x321e2978c869cef)) (q (w 0x3aba663c52b198d 0x195c4594eaf8a5a 0x2d263248b489167 0x3402532c52514c9) (w 0x19447134d018c9e 0x291e22b8a469c4f 0x385264ac5311929 0x14c448c4e158676))) (q (q (w 0x149e29386c29233 0xd2361c6591bfd 0x192c578403582ca 0x29f63258a7c95e3) (w 0x2fa2645c5331915 0x14bc2374be98a56 0x14be32b8b4688df 0x299227cc52309f1)) (q (w 0x14947134a658ca2 0x2d1e3258e288a4b 0x2dba295c52b1a11 0x194c5714b6f870a) (w 0x2b163248ac48ca7 0x29f2291c52315e1 0x59427c416f82de 0x29f619d8cfa89f3)))) (q (q (q (w 0x2112571cb0319a5 0x30ca578c84d1dfe 0x32e2588cb11004a 0x1d7c57b4c33856a) (w 0x15c3d24af7926a 0x1ef446e87d299f7 0x18f246ec0c30206 0x34262db8b33026e)) (q (w 0x2ed46ffc49f0f25 0x1e6a5dac7ad0f42 0x37fc3d64e278c62 0x38a6081879a9bff) (w 0x57c45b88dd02b1 0x3b5246ec8b51252 0x22d43ca89291c52 0x294e0618a529c53))) (q (q (w 0x34c277fc3010e69 0x18cc3d14d3189e2 0x24a43ca8ed5020a 0xadc0bb815f116a) (w 0x5dc0af8e2919f6 0x38a63d08cfb056e 0xbcc34486cd12f1 0x287c20a8d6a92f3)) (q (w 0x36946768a369dab 0x3c46119833505e6 0x2af2789cd1b0ff5 0x13ba78ac335055e) (w 0x143450c4f1788ae 0x368613c8da09e33 0x386e28b8e1b0a99 0x210c420896f1b49))))) (q (q (q (q (w 0x3c7626385509e37 0x3c7e3c981610f29 0x130e2a684c31679 0xae45dac2b71769) (w 0x2f3c1a388349e43 0xeb447f4f2388ee 0x74c4f085b1042e 0x2f5c6b542178b6e)) (q (w 0x183410b48ff8aa2 0x22242c5857f0b12 0x1d3c44387551322 0x2f5e322890d14d6) (w 0x123c2a883f31589 0x15846ed4f2597ae 0x315c79288490b6e 0x1d3c443875503a6))) (q (q (w 0x127c771456194d6 0x3c9e2db8d009e4b 0x376c46888cd1989 0x1de43aa88cd8b6e) (w 0x157c535874f110e 0x1ea414c85610f5a 0x35b44c845618f36 0x32cc0f4856091a3)) (q (w 0x18c43d282330bd6 0x3c8415a8e29066a 0x287c47f4cc580ae 0xad478a8cc491ff) (w 0x27244014cc59c52 0x3c561978cc49adb 0x3ca66628d870f35 0x15844218d2317ad)))) (q (q (q (w 0x7a42f580570532 0x361c79482b51966 0x38a466282b71e42 0x3afc64882e48ac3) (w 0xbcc65983170ac2 0x3ca453586cd056a 0x23322b0ccc51b0e 0x1d543d087931e4a)) (q (w 0x29ac3a788870ef2 0x3c962848bf49923 0x17ac11b8c910f59 0x9ba648cf21056e) (w 0x183c0458991037a 0x281c17281e9093e 0x3afc6b6818d0f82 0x1584648884d105a))) (q (q (w 0x221c53587690d9a 0xbcc2f582991e52 0x361c15b82b5142a 0x3c846628e291e2a) (w 0x348c42e89908ac3 0x61428486e89923 0x348e7138f208dd3 0x158415a8d211965)) (q (w 0x1f4a197ccc5065e 0x6344198943184a 0x288c2378e8a984b 0x1bfc0e98bdf0f46) (w 0x123c2a684f10c8a 0x3a5c75b857d1322 0xfcc206818d1286 0x18bc6128d031ad6)))))) (q (q (q (q (q (w 0x15c53586cd065e 0x38a415a863105e6 0xabc6918f210ac2 0x1e5a197ccc5056e) (w 0xadc0be446f8496 0x269e2ab89a68ac3 0x1ffa511c1a91ad1 0x1ada612c7fb092e)) (q (w 0x28dc6b846b78006 0x127c3df4cc59322 0xc0463d4d239056 0x1f0452987d698f7) (w 0x368451382f09adb 0x81c4c34d87854a 0x1b5c2f44e2792ca 0x1dc1d48d81141a))) (q (q (w 0x18cc2e182f10092 0x8b46b081a7054a 0xabc0c681db0452 0x93c0bc8177056a) (w 0x28342738d069c53 0x232c36b833b12d2 0x1eba74bcd810bd2 0x3ade68d849f0602)) (q (w 0x3adc3e783010ff5 0x3c5675a87a49d6f 0x2ab26adca331ab5 0x15745114cc5998a) (w 0x1e5c1278e029e43 0x34944684e03856a 0x7a46f1888e9e53 0x63441f860f0c1a)))) (q (q (q (w 0x26444448f29108a 0x378e3d68d2502be 0x34c65828d3113b1 0x3b8c2bf848f1d6e) (w 0x1efc52987d49d6f 0x200a794c82b1002 0x1f6a6b6c82d1ada 0x20c43e2880714a6)) (q (w 0x3ca46b68eb714a7 0x221c45a87791252 0xadc15a8de302ee 0x2ed40af8631055e) (w 0x1ffc53687c89adb 0x1d4c317883694db 0x37ec1564de3907e 0x18c15a8a230bfa))) (q (q (w 0xccc6b681a9045e 0x2ed4197879702be 0x6340f481849adb 0x162c2c4888f1bc2) (w 0x38643148c910c1e 0x221c3b482af056a 0x18bc41d4dfb9a4a 0x2ed46fd88430ea6)) (q (w 0x34945da8de31a4a 0x324664888429bc7 0xad47718d731981 0x1eb46928323055e) (w 0xcbc3cb8c911d9e 0x32463d48de31ada 0x6345fa81e90dd1 0x183440087d517d6))))) (q (q (q (q (w 0x3b8c2c585890c1e 0xabc15a86290c4e 0x18c444387790ed2 0x18bc6c746e9976a) (w 0x201c3ed85b717ea 0x1ba475b8d2297d7 0x18c4443877917d6 0x1e5c6ad8c91176a)) (q (w 0x3c92374cd6d065e 0x18340f48a3f0b76 0x281c0c686290c1e 0x1da43eb82af056a) (w 0x200c42288870ef2 0x1f0424f8bb50c62 0x1ba6374882d109a 0x1ba2490c3171241))) (q (q (w 0x35b419787971ab6 0xcd469789b08dd3 0x1ba24d8ca330352 0x1e5c6b689b1056e) (w 0x1ba65da832f0c62 0x1fee3fd8dcf08e9 0x180c30084191b6e 0x24a43c587111112)) (q (w 0x36dc7894beb916a 0x22d44948a5317d6 0x2ec4031855b02be 0x7f46a8822d054a) (w 0xabc15a818d12ca 0x70c71f4a53849e 0x20a25f5c97f130e 0xfcc3fd889111ba)))) (q (q (q (w 0x15f430085e90832 0x57c70c89910c06 0x1fee3c587111a4a 0xa943fd8bc91085) (w 0x250c0af81771a4a 0x35442ad832314a6 0x30c40fe822d00c6 0x1e5c317824f17d6)) (q (w 0x2ed4374832f0c62 0x33d478582ac8ff7 0x237612781a9045e 0x21ee403887b0ffd) (w 0x294e3b9869102b5 0x18a4421807f1075 0x524278887b14a6 0x349405680bb012a))) (q (q (w 0x255c76d89b9055a 0x2374005807704f6 0x7e40fd833502be 0x794031857d07e6) (w 0x34bc11785e30bce 0x93c0d48d510452 0x1fec31786310f2e 0xadc5da86e9065e)) (q (w 0x14445a7833e80ff 0x28742a8854d0a2e 0x181442e889a815b 0x1e9c66c8d9c83f7) (w 0x1eb444387690f52 0x1ba60b087d2865f 0x210441f81fb1085 0xcbe318832e83f7)))))))) (q (q (q (q (q (q (q (w 0xd044f0873b0ad1 0x1cee1f683f107e6 0x19ce30285570ce5 0x1fee4008c7b0fa9) (w 0x393a056c1770159 0x15440bb8d310602 0x174c25583f303f6 0x18142db87c3100a)) (q (w 0x331424787790eaa 0x15fc44387690c4a 0x1fea0fdc32f056e 0x221c3bc885f015a) (w 0x14243c44841891e 0x2b451f87d70b76 0x219431284a504c6 0x36343e08af11006))) (q (q (w 0x7a442081fb1096 0x1da43af848f031a 0x1fc4438a6b198a 0xad415b82af065e) (w 0x1d5479340ad8f5a 0x60c10b41e9910e 0x2f5c46684ad094a 0x1d3c0f488010f7e)) (q (w 0x29ac35787550ef2 0x1a6c3cb8699110e 0x2b42f5832f0532 0x60e11982b7055e) (w 0x7a630685070c75 0x1f4a0fdc32f0f35 0x21a43d24217996a 0x12961808794865f)))) (q (q (q (w 0x123c1978d3102ee 0x276465f896e865f 0xcbc19a855105e6 0x1de424783f30c5e) (w 0x7ec4438ee3160a 0xad415b82af015a 0x1ea43d3857f0306 0x60e5338842815b)) (q (w 0x1542056c0ad0f59 0x7ee25a8ceb1216 0x332a197c1770f49 0x2464fa85190122) (w 0x311c5d681c31655 0x34243ca44ad9716 0x1de40ac87ab19b2 0x320c34c88870d22))) (q (q (w 0x1574256815f0a0f 0x1ea403f80ad0f2e 0x142415a8a228a13 0x3c6a284c0ad0aba) (w 0x18363e987ff0602 0x40c4e0862f12dd 0x271a420c7d30ffe 0x40c17148698b6e)) (q (w 0x1184560487b8602 0x37435585490812 0x1186317835d0946 0x36dc34486cd1d71) (w 0x36dc344874f10d2 0x18bc3cd84611906 0x1e5c02b815f1082 0x1fc05685090c62))))) (q (q (q (q (w 0x3b144bd44618f52 0x1b343a785b7138e 0x28bc15648698d12 0xccc5118d2f0bfa) (w 0x142423081a9056a 0x141a230c0ad00fe 0x234c20a45079e3e 0x123c05d8a1d0aa2)) (q (w 0x141c41f8aad188a 0x1e5c02b82b71e3e 0x2b4230855d095a 0x210441f450780fe) (w 0x15e415484a28a13 0x1e6a251c35d1856 0x35a2420cee710d2 0x210405d82ad0bfa))) (q (q (w 0x25e46db48418f52 0x8cc3cd8ec5066a 0x1e6c0c7866e90d3 0x320c78f88691082) (w 0x7ec2d284a30c5e 0x15c15b82b50a12 0x1fc28386310f2e 0xc7a0fdc461015a)) (q (w 0xcd411482eb03f2 0x11840fd81a91466 0x33ec3cb41fb815a 0x2a251c17708c3) (w 0x1e9470d844115d2 0x36842338121023a 0xadc12a820103ee 0x15c19a82b5055e)))) (q (q (q (w 0x18c418784a30f2e 0x141e0fd80ad00fe 0x1e5c02b832f03f5 0x1e6c48e88be8a13) (w 0x3c443d545a59906 0x1e5c02b87a50b4a 0x142403f855d095a 0xcfa283c0ad0a0e)) (q (w 0x17ec66589f51662 0xaa406d8d69016a 0x122c50e8c488b4b 0x80470d85a50122) (w 0x1e9418a833504aa 0x15c15a82b7055e 0x141c3cb80ad00fe 0x3c82048c1fb0a12))) (q (q (w 0x7ee04880ad056a 0x26c41998d2f145d 0x7ec2fe8631055a 0x2440d482b51446) (w 0x2463d680ad00fe 0x168a056c48f1615 0x261c31985c3175e 0x7ee6c08edb0bd2)) (q (w 0x283c12acd1f0559 0x121c20c85f504ba 0x1eac3028a37091e 0x7ec64188b70176) (w 0x5e40af82b50666 0x15843cb8a6b0ebe 0x2b8c251809100fe 0x34d42f441fb8122)))))) (q (q (q (q (q (w 0x2ec68b44a382b6 0x1894247857d0946 0x221c3b48605146e 0x128e3cb88b51252) (w 0x141e3ec8eb91009 0x1a6433883330946 0x57c23081770f2e 0x14260fd807f0122)) (q (w 0x128a2d2c9431965 0x141c78f82af157a 0x19c415b82b50f2e 0x1fc67d80910d32) (w 0x334a0fdc1fb0f2e 0x14240fd80911286 0x22ec40e41fb8f5a 0x2bb438f80bb146a))) (q (q (w 0x257c4b787d3116a 0x320a251c55d1066 0x14260318d35127a 0x17f63e684ff1035) (w 0xfcc2da83df0f12 0x15cc2f485e30682 0xccc312857d1716 0x1da438087ab0c0a)) (q (w 0x2832337c887116a 0x19ba420c38f06ba 0x18cc0af84a30a12 0x2440fd80570aba) (w 0x1e5c02b832f00fe 0x18346208bde8947 0x1f4c18081030ffe 0x18363cb80570ffe)))) (q (q (q (w 0x121c337c42f1975 0x2224312848f0afa 0x181445b80bb0666 0x221c3b4850902be) (w 0x1a6433886350a0e 0x1a24366850690d3 0x1f64402810302b2 0xd742068a568a0f)) (q (w 0x1fc434860c9137 0x128c3cb809103f6 0x128e3cb8057065e 0x2b7c26e88411049) (w 0x4146138689126a 0x1f6c319883b1b1e 0x1a243668eba9083 0x2104403810302b2))) (q (q (w 0x210c0bb87db0a12 0x57c25187e100ae 0x128e04881fb00fe 0x18141578f0f0c49) (w 0x3c7c28388870ed2 0x2b8c15b82b50a12 0x7ec2518ae30c1a 0xad42d2809100fe)) (q (w 0x1e5c3d680910946 0x41c317883283f7 0x1f4c18081d317be 0x128e3cb80570ffe) (w 0x34d4283c3330bd1 0x2ec65c879b1b6e 0x1fc45a89290412 0x18bc04882b502be))))) (q (q (q (q (w 0x7ec31887970946 0x128e3cb8057065e 0x36dc0a9897b0f29 0x24a433882090f36) (w 0x3c7c306c8b50d32 0x18c43178797056e 0x128c15a85a503f6 0x40cf44a38122)) (q (w 0x6dc349826f0d3e 0xb9410e81f1050a 0x1a7e0e988bf154e 0x36d434f897b0fa1) (w 0x1a2434686cd121a 0x142434fc79b1b6e 0x157c2f5829908c2 0x15c197815f0f2e))) (q (q (w 0x3c7c34f40578f2e 0xa6423082b70a12 0x18bc3cb855f0bd6 0x3bcc31780570b4a) (w 0x1fc0fd84a30c62 0x361c11440578122 0xabc4b28561186e 0x93c19882b51c52)) (q (w 0x380a0fdc09100ae 0x83404881fb1606 0x19bc4ef41fb80ae 0x69c1548e971866) (w 0x18d45f58d510b86 0x5e412782b512ca 0x24402b8561056f 0x32f2197c1fb00fe)))) (q (q (q (w 0x234c19f8413085e 0x8b41548c330bd2 0x30c40fe85c31aa2 0x5dc127863517d6) (w 0x15c03f81fb065e 0x2ec470141fb8122 0x83415a896503f6 0x7ee0488057049e)) (q (w 0xcfc2188ee50c01 0xa9465c85e911a6 0x30c42e18d510552 0x18c42ad8beb056a) (w 0x15c127807f03f6 0x318c03b41fb8122 0x2e52197c55d188e 0x237400580770872))) (q (q (w 0x6a41178d2f065e 0x24402b824f03f6 0x33243de405780fe 0x24658c834e80ff) (w 0x21344168497107d 0xcbe612880683f7 0xd042fb89ff0ad1 0x1186243848b0832)) (q (w 0x1182251c18f1369 0x68469745618aae 0x19be2bf8c648b4b 0x217c43287690f86) (w 0x1a7e66288870956 0x2c6a3f0c0db1265 0x204c40187c105f6 0x9e406d8a0e905b))))))) (q (q (q (q (q (q (w 0x1a7e29a869e9083 0x3b8c41a48698c62 0x1b64416862f09ee 0x15c7658887111e) (w 0x1bd234fc8690d3e 0x1bc429c8b431a9a 0x1b643bc8b490a5e 0x375417d888712da)) (q (w 0x3b4c43288610f6a 0x1a7c25584a1094e 0x1a7e29a805710d2 0x283a416c5351181) (w 0x181406c848716ae 0x125c24788151016 0x2044337881490c3 0x211c6d18d008cdf))) (q (q (w 0x188430285b71692 0x353a434c4a70942 0x379459948bb9ae2 0x21a445d832d0dea) (w 0x1d5436c84a71a9a 0x1582434c8870ef2 0x21a4337456181b2 0x21a6443876900ae)) (q (w 0x221c3b4816b0cdd 0x2dda337c05710d2 0x7ec06c84870832 0x19bc4228d8d1096) (w 0x1a7c29a887f091e 0x2b1a434c6310cdf 0x201243fc23d110e 0x181445dc32905f6)))) (q (q (q (w 0xab404f8280919b 0x234646887a891bb 0x1a3c0cd81130cb5 0x1c7c5a4895b09b6) (w 0x13dc45a896d112e 0x20342bf8dd50066 0x44e40887f70016 0x8f429d88ab0f4d)) (q (w 0x12843cb811310fe 0xd0420c8763094e 0x36424384350916 0x234424784970f42) (w 0x15c34f88690cde 0x20241f98bfa8227 0x28f451d8b05071e 0x2044406857f09ee))) (q (q (w 0x1bc437a832c8a77 0x21fe6a6857f1692 0x20d417d84f713b1 0x5ac43f490b9002) (w 0x1b643aa87791216 0x14ec25384a1110e 0x10643b181130016 0x1e8406c8487086a)) (q (w 0x19bc468848f092e 0x44e02b869f10d2 0x188432085a70ac5 0x1e2c29187790e7e) (w 0xbec27b8a3d110e 0x204c4228803106e 0x106421a83410226 0x1e8406c84870916))))) (q (q (q (q (w 0x19bc468848f092e 0x44e02b869f10d2 0x1ebc3dd84f90f85 0x20d427c88468a47) (w 0x3a1441a44f98faa 0x1d8c005453b9002 0x188624784970f42 0x123c24b84870f41)) (q (w 0x1a7e06c87928cdf 0x32da33ac6750d1d 0x2ec06c8ed310ce 0x19d633a806e90d3) (w 0x202243fc16b1add 0x5ac40848d182d6 0x20346bb88089217 0x20b602b882c923b))) (q (q (w 0x1bc433b8eab00dd 0x4c06486670cbe 0x44e08987ac9267 0x2d0c17d84f70b9d) (w 0x136a2e7c8870ef2 0x22d438f888f015a 0xa4c07c82d4815b 0x1d8c15680a10342)) (q (w 0x24f606d827b0872 0x255e57680bb0159 0x208a446c88d198d 0x115c6af4979868e) (w 0x1b9a4d8c4410676 0x297406680c9068a 0xed45ec49c7979e 0x2bdc3c485f3084e)))) (q (q (q (w 0x29ac7708d7b0606 0x221c3bc878b0ec2 0x3be43a943b5905e 0x16140478bd893ff) (w 0x181431185f30be2 0x1d3c1d78d4d0a02 0x223c36c87690ec2 0x221c2ab878b14d6)) (q (w 0x125c41a82d70532 0x27fc4068839104e 0x1f621d7c0570c62 0x12ac08285230ac2) (w 0x33544478957091e 0x1e2c27c873f0ec2 0x101c03044f98f2e 0x148e0298b9280c3))) (q (q (w 0x1cfc2ab869f08c1 0x12ac247878b0ec2 0xebc3a987ab0f4e 0x20542b087b4875f) (w 0x21843da45619022 0x18c41d7469f8956 0x25bc74143af8f46 0x155c1da48618fa2)) (q (w 0x125c25084a71056 0x14d44b7888f0e5e 0x294e420800a9467 0x13dc2ab83b50e5d) (w 0x38f21dac82b105e 0xed44054a578842 0x1d4c24b84a1094e 0x204444c8814876b)))))) (q (q (q (q (q (w 0xcb411988d494cf 0x211a54bca67152e 0x25e65e7847712f2 0x1d4a556caff1179) (w 0x3a143fb4ac7892e 0x1e2c43680bb0e0a 0x371c1f988870db2 0x44c02b81b115c7)) (q (w 0x21a40d84af78012 0x22d449489ff15ee 0x1baa57bc3af0012 0x11dc23a834d06da) (w 0x277a1a6cbcf108e 0x24cc45e49b19362 0x24a44e388051267 0x13d427988b50e2a))) (q (q (w 0x271e1068033111e 0xd344e389331001 0x24a438a84f309ea 0xcc45a888f1b8e) (w 0xd363d08497041a 0xd04119832d14cd 0x148c0c783ef045a 0x2b8c4d8828100e2)) (q (w 0xd340048dc707e6 0x28fa499c8870db2 0xfcc1418dc109ea 0x8b40ee8523031a) (w 0x1b0c196823303e2 0x1b643c5873f0ace 0x1b0e03884a1110e 0x22f474c80130ce9)))) (q (q (q (w 0x1b0c400853b0222 0xd041e8818f0342 0x122c2b089b10502 0x12ac25084a710d2) (w 0x1cfc3b08933091e 0x2445a878b1252 0xebc1a6820d0066 0x4e57b80570226)) (q (w 0xd36507825d154d 0x283a29dc1110159 0x27fc434866f0bfe 0xebc45a89290026) (w 0x2fec3fc40138ea6 0x106451e8a3b071e 0xcbc06c83f3090e 0x1d4c6e1872f091e))) (q (q (w 0x14ea33ac53509ee 0x13dc45a892910d2 0x19d456387a10ea6 0x1692009c3af0026) (w 0xfcc382453b849a 0x1da439386d90a86 0x44c02b87f7110e 0xcbc43484608b4b)) (q (w 0x24a429a85a5091e 0x1e2c3b0873f116a 0x118640288010aae 0x22d43d089291559) (w 0x19d61d784610f2e 0xd4408a839909bd 0xdb434786e50cb6 0x1f45e78a5d0036))))) (q (q (q (q (w 0x19d4005884712a2 0x22d438f87150f42 0x13cc2a1801308c2 0x221c393853f09ea) (w 0x36c1a64115875e 0x1a6433881150016 0xebc3cb801308c2 0x122c633866e822b)) (q (w 0x123c24b87a110d2 0xebc45a8929022a 0x4c3108752822b 0xefc4f84115822a) (w 0xd3656983e90672 0xdb43478eaf0cb5 0x10845e78a5d0036 0x13d400587ab00fa))) (q (q (w 0x224438a871f09e6 0x1e8424b88b5111e 0x18c25144618026 0xd341a088bd1132) (w 0xe54525891c8a87 0x150c4ef88090832 0x24a406d80570aae 0x1e2c3b088b50e3e)) (q (w 0xea22a1ca6b0e9e 0xfb436b8621974a 0xd3445e8063136a 0x32e44e6832c8ceb) (w 0x19d44ef88dd0342 0x150c40a467581b6 0x24a41f986751022 0x221c45a88910db2)))) (q (q (q (w 0x44c02b800b0b4a 0xebc009811508c2 0x63c36b8a968a87 0x122c21988dd0682) (w 0x36c2a1848f0cde 0xebc02b84610016 0x2a1d7c1130026 0x4541d789ff127a)) (q (w 0x8a2009c0570026 0x1e8a08ac24d0342 0x129c71c40138026 0x28dc5a18d4d1b4a) (w 0xebe44386d905f6 0x118644386d916d1 0x20ba2a1cb771021 0x4a2d2c475146e))) (q (q (w 0x272c2d746758c66 0x155c0e983f30afa 0x1d3c34f88910c46 0x1e2c53587690ec2) (w 0x1fdc40a88870c0a 0x1f0a34fc7971022 0x2ec74443af875e 0x2dac6a68e388d87)) (q (w 0x313c40249339002 0x233431f82fb1002 0x11862308804927b 0x24f42308c4f1265) (w 0x1de436c84a7119a 0x11863c58761110e 0x169424083e90d85 0x106453481b10176)))))))))) (q (q (q (q (q (q (w 0x22d438a879709de 0x22441f9888f09e2 0x16947758bb28b4b 0x4c089889107e6) (w 0xebc76945a58cea 0x1e843f081b101b2 0x169424784970956 0x44c02b87970d3e)) (q (w 0x13ba1d7c6750026 0x188c20c857d1766 0x1da427883f316ea 0x221c44788910aae) (w 0x150a2d2c6051022 0x1ed406c866f0832 0x169424b84ab0f42 0x22ea2a1c8150c0a))) (q (q (w 0x169644386d9146e 0x19741f6842f1371 0x16942a1469f80e2 0x15c08980130cea) (w 0x8cc5a1879a8b4b 0x1b0e0268053045a 0xbec33780d91da5 0x1e8449e863f0832)) (q (w 0x18f231fc8cd092e 0x207c58982fb0b4e 0x1a3c37285571002 0x1c04443877916ea) (w 0x8cc63845a7916a 0x201417d8b430c7a 0x13bc20c869f0b4e 0x18fc27885370a06)))) (q (q (q (w 0x129c25088cd0d86 0x221c3bc86d90a76 0x1f84005878b0ec2 0x169424b87a1091e) (w 0x4c33a83af0a86 0x6c21d7c0570226 0x18bc1d7454394d2 0x26e41f440138026)) (q (w 0x3a6c7648486875f 0x1e5c447848f092e 0x1696080811d19aa 0x169e00581191dad) (w 0x202c4138a33105d 0x294c2d3849711e6 0xb5c00980570532 0x19d643088388c7f))) (q (q (w 0x169422184f9101a 0x15c31f8009023a 0x1e8227cc0130a6a 0x169624b866f10d2) (w 0x18fe3a98a371071 0x16943d088690a85 0x22d4494863f092e 0xe4c51f44f989f2)) (q (w 0xa0c3118309083e 0x181436a8a5b09ba 0x2054406818d0f96 0x249c39387191022) (w 0x14fc395886d0e52 0x14fc4728c1f19aa 0x47429d8c9f19aa 0x40402b8009009e))))) (q (q (q (q (w 0xc2608984f90026 0x203441c88fb10c1 0xed616b8535076a 0xc2600983090b4d) (w 0x125c40588630f9d 0x85c47687b48b4b 0x121c06c87bb0f86 0x47451382330b4a)) (q (w 0x14d402b8009009e 0x12ac24784f90026 0x26ec1da42178612 0x4c02b8299042e) (w 0x203210bc309091e 0x255c33a430992ae 0x33541848cd50a6a 0x274221800b023a))) (q (q (w 0x4c0808057042e 0x14143e542178c6a 0xed608f8ebc8613 0x223c36c8b690611) (w 0x46c29a888714da 0xed65cc83b50016 0x11843fb8e8d0f95 0x289c119832c88c3)) (q (w 0x106423087970ac2 0x1b6439f87610cde 0x404443878b1d92 0x125c3d084ab091e) (w 0x1f8408f8057009e 0x2c24784970f42 0x123c24b87a10fc2 0x15c10b8b99076a)))) (q (q (q (w 0x12432e42178026 0x18c410b43b580a2 0x1e8424b8a6e88c3 0x1d4c3d144f98f46) (w 0x21a427b80ac8ac3 0x4c08086990d22 0x158423087a309f2 0x1e4a009c2170c5e)) (q (w 0x20b400940ad82e2 0x10720b8c7ad0027 0x14c43d04217884a 0xc6e18d85c4883b) (w 0x1d72212c6431451 0xe7c4fd446193a2 0x7160e2825a89f3 0x14c628881770a9d))) (q (q (w 0x15861cf8c6107d5 0x15822d2c9f50eb9 0x18bc00385a5080a 0x3741af848b0eba) (w 0x1cc4da4561883a 0x15842d3c1a70b4b 0x14cc40f4561800a 0x18fe299879e8b8b)) (q (w 0x14cc41045618ac2 0x158631985608cdf 0x10d433ac55d0af5 0x15840d68ae906c6) (w 0xbec2124561883a 0x1a7e29687a2884b 0x1a7a361c52d1069 0x11044fb45618ac2)))))) (q (q (q (w 0x2c4240ac007187e 0x343c2bc482d800e 0x20be2b0800a8af3 0xfa2430c62f0d3d) (w 0x1d74257847f025a 0x21a602683ee90c7 0x188c1a08419151d 0x1e1c4368a9b189e)) (q (w 0x190c3bc877f10b2 0x2ccc3bfc57f0aae 0x233629988229177 0x2a32476c419189d) (w 0x24ce5bf88fb885e 0x269a49ec18f1a5d 0x123c25b895d0c0a 0x181445d49a78eba))) (q (q (w 0x26ee25a8b909177 0x20e2476c8ed0905 0x63c449452d8a5a 0x124005809b055a) (w 0xfa41a0847b09de 0x27d41cf83ed10c6 0x123c2b0875d0c86 0x1d74257812d0afe)) (w 0x1127 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(9,614087779472288341232139903070),(26,53330273779741),(43,1116998822741934174),(48,8892272009661121790093),(60,13825851535),(61,117659959230615),(63,123155503644705),(72,25994783138088232987738118),(86,83569393803297),(106,100615582834826),(113,13577312604388663763017),(114,1657386792259280973),(116,14631256091),(137,614090803521052000414520320094),(138,1085468127255675049),(139,27202970889757340920266758),(147,102265051635847),(148,119857237680263),(149,119859250954395),(150,123709286916303),(151,119859250946183),(156,7121240444704224657556),(157,279803768429039432424491483185),(159,121508719665298),(183,436900846807556125),(184,74961887142613322904117342),(193,74961665795207331362258976),(194,222104838832168),(201,31131758528153741401669642),(202,13208413748962376736809),(210,1044962122311065769),(216,599232499111764944048062873734),(226,131954281685164),(228,13422895238),(243,102266259726479),(244,14020102023299264585757),(253,9150666047630171045977),(258,66498447071048940483936394),(260,10552519497141520171030),(267,34759827421229969580310534),(289,4132304886632685076520),(298,7969961814379671502983),(299,131954281685166),(300,1035933475129811008),(311,34456378341592113233592338),(318,102266796662930),(320,8929061901822569136274),(326,15200639567282351521812),(331,1364642366287429646),(347,2765621837996635622350496730359478959494930588),(357,16711516313),(359,136352328237208),(361,136351657074840),(380,11806492703664504045597),(388,864776896872423488),(394,106115557032093),(397,4868283442447731659925773073219722),(398,569519219266552935536223912070),(399,103916332482716),(407,9150593984536695742522),(411,220457719136328),(422,74962293182698311858643142),(424,6937391252185562137352696987500616),(425,30830781564451929039388678),(456,27506161805062804009533446),(459,127007620407462),(471,1085484072322023622),(474,8486466158036507517062),(475,1049465169229701263),(513,3542153209056389070920),(525,225331384349031170059056332806),(526,1753183),(530,28714386558316894168023066),(551,7707632598309672750977353947643976),(560,986407079542784095),(563,465519862336850895076083253388),(567,106114751733806),(593,837765747488931879),(594,10469482555),(596,9150593986187239162008),(598,74962330121229603585056975),(609,1085491220019675289),(611,123709622419609),(613,1117015867454570701),(617,38689205319406831834234905),(626,133055739748507),(636,9187491979034602627275),(643,1085495067505336481),(644,8892371098751413379087),(645,29017651170518961222123548),(649,66196547657538609962229900),(650,121510733349021),(654,123160135155868),(655,932353984919879819),(657,114363102224523),(658,12987052816778924777545),(659,38689205310393581574504470),(660,34760011924705551143452694),(661,1558296054712623130),(662,133055537627231),(663,940931148387079202435282509884),(664,1013430326641827997),(669,1085468127255666827),(673,599232500034115663481835536518),(688,12282028127),(700,1080990918726172838),(711,297139463225581012236298698758),(715,1121523315976560841),(722,7637789812264853913735),(723,7637789816663504404615),(724,7708172342583914874185374192984090),(736,4169455110749015408692),(738,126457662455903),(743,316946805790553202345128714272),(744,316949224232501754411876884512),(766,981897978934173774),(771,13872528070710057959509),(774,65893320060424626897281056),(778,1121531013698560172),(781,1103514964042612871),(782,16645005524),(784,8892375598502281568394),(799,1687647),(802,28455207006),(809,544987236320804896),(813,213856219643910),(814,8486466158039661658246),(815,218254266155014),(816,213308745809960),(817,34456525915544702910005266),(818,222652312666118),(819,224851335921670),(820,7261399777570449922909246547361830),(821,3449143),(822,38689795660247138023374880),(823,131955220676703),(824,3547451),(825,38690090857707308990300210),(826,133056410730662),(831,3514649),(832,3547417),(833,28411490944058791521599502),(834,1013430876934668495),(835,3383583),(839,213310893555784),(840,3547423),(841,216057524879400),(842,220455571390504),(843,59485062437019035034756677438475403335),(844,28992077918),(845,106114953126063),(846,3186983),(847,1785951),(848,162179173138438),(849,3350823),(850,3186987),(851,17531121683048928624328710),(852,3383599),(853,936862535235518598),(855,3547439),(857,1666430276203339874),(858,3186995),(859,17531416866987303042629638),(860,34456525915544701768908806),(861,168780672630856),(862,3187043),(863,3383607),(865,126458467762271),(866,3837386676579804241942),(868,3547447),(869,3383611),(870,3416379),(872,3984938105674054058010),(874,1711434386572542012),(875,136355079839911),(879,96218408665131),(881,3547457),(882,3187015),(883,3099395317538511470598),(884,1008892084880678937),(885,27506272503542194532073478),(886,175926223003696),(887,1288077325875019802),(888,224306009833544),(889,8117553796212875042955),(890,1842034374364004401),(893,3383631),(895,3481935),(896,3514703),(898,931027632500442595834974445600),(899,3187027),(902,3383639),(903,2842967),(904,3449175),(906,3514711),(908,3383643),(909,2842911),(911,3514715),(913,1044962122311065775),(914,68010231737543660301041803),(919,4722803383716721328160),(920,64685206127272410331078795),(922,3210003717241516040217),(925,512568232257422252904391508006),(927,3449191),(928,11585073225236054728730),(934,3383659),(935,3416427),(936,3481963),(937,53332421574688),(939,2029367045683350282254),(940,103915594293390),(942,1835103),(943,3416435),(944,3449203),(945,1094493471136735379),(947,576509136654090295),(949,1715941834893459544),(950,1040449725315760270),(951,1697913690944749606),(954,53332421509152),(955,1013428677374484683),(957,4722852923312622231581),(958,25569525854),(959,943375294162898602415262326879),(962,4722789856972772868128),(963,3383667),(964,576524531226361948),(965,28186771550),(966,38688983926947801589170246),(967,38689869442725882091987023),(968,103915929821352),(984,117659959230487),(988,8486186851289478258711),(1007,113261375381550),(1008,986407080079843475),(1012,827006212637382408263510179854),(1021,7707914884910684402059964729729126),(1034,8929206034605582499975),(1046,8929206034601757237383),(1047,100615112966239),(1056,69521167570066619963170950),(1064,131954280636463),(1065,14832836817),(1066,113813011112078),(1067,968358042658816138),(1068,3383655),(1069,2629919),(1070,9150621011627119288416),(1071,9150621011629736509529),(1072,1990751),(1073,8006855315722840760415),(1074,9150666047626010296409),(1075,1288079525166710806),(1076,936862535571259531),(1077,38689094508314357192114190),(1078,3449209),(1079,72846488431799447537066016),(1080,871584746666110533030445285408),(1081,1008908577555570715),(1082,14630215707),(1083,316949224343141652368466296846),(1084,119311441690777),(1085,172627285393437),(1086,12987084341976047943712),(1087,105563586043937),(1088,1035947773545725979),(1089,83022926962826),(1090,1008927827197329617),(1091,27717009502),(1092,576527280542302296),(1093,571996609764141094019411664918),(1094,1562799103845982278),(1095,4722803383716721393696),(1096,4722803383716452892704),(1097,36558212269119350671113136005702279263),(1098,36574286196931022469922886),(1099,3481959),(1100,4722884453457950457894),(1101,72846304045480686862852270),(1102,1117024664621293736),(1103,9150666051479267770566),(1104,972895730972352647),(1105,111610229284998),(1106,1040449725315334286),(1107,977397681265098894),(1108,4464621029225822470182),(1109,38690090848697360352673840),(1110,119860392173706),(1111,954876934080757899),(1112,11142297321521979711530),(1113,1441214007527989280),(1114,28723642462),(1115,576512431497592846),(1116,19646963250823611354791942),(1117,64984227434328242319515740),(1118,1288079525166710798),(1119,1360119526280519694),(1120,15033958433),(1121,1855553419583291424),(1122,113812808974422),(1123,8043712770668483002454),(1124,9150670554527931392200),(1125,9150670554527931400392),(1126,133054732320863),(1127,132506722082992),(1128,927847082864787489),(1129,118211527385238),(1130,72846340956976084891861126),(1131,28411527860067136100843534),(1132,1288082823433101326),(1133,1445688469694529562),(1134,8929174493463661822102),(1135,106114416181401),(1136,32644576221327636767703069),(1137,1085491219751624864),(1138,3514721),(1139,2892097),(1140,1085491219751575712),(1141,3121473),(1142,111833608276175820507996263),(1143,986374640459989126),(1144,120407060603014),(1145,102814874558598),(1146,2596388618048186549767876729454651),(1147,232760536037143348928926007322),(1148,2580767),(1149,69521315274641193637101768),(1150,3121499),(1151,614086269606646240061766762648),(1152,3099395317540793450536),(1153,1013431426891784399),(1154,1040449725382910154),(1155,12953419929),(1156,8892371081157080899754),(1157,1035933474257379361),(1158,3481903),(1159,14362984543),(1160,4464630028177733287968),(1161,2629943),(1162,157783609884694),(1163,2810143),(1164,3247018808627060539418),(1165,2547999),(1166,856720401243575448699555807258),(1167,38689426680315922522431502),(1168,869290946961080477),(1169,1040432131183337622),(1170,9150593984536427307062),(1171,3416445),(1172,3514655),(1173,869297544232173721),(1174,3579091737047499931677),(1175,106114953085081),(1176,842267148361449518),(1177,5050919226832315725174653702488264),(1178,3416411),(1179,34760011924706101771681818),(1180,1400637078043279374),(1181,16644571265),(1182,96768768434215),(1183,136351321169966),(1184,16644833409),(1185,1085473624679514269),(1186,68009899709672679297040544),(1187,1013423729370775712),(1188,1855553423341944936),(1189,14631485535),(1190,1040432130981970062),(1191,824256598411174023),(1192,8929260079443331440723),(1193,8929206021953145167936),(1194,864793938631483456),(1195,532352906098032925588481900570),(1196,136354072559711),(1197,13208413754460270542886),(1198,136353267253343),(1199,1008926173768187931),(1200,932347939015483531),(1201,972895731307430035),(1202,9150670557827942449320),(1203,1035930179346415643),(1204,132505715417264),(1205,8855446081008020537486),(1206,3481969),(1207,123159933321309),(1208,8892371093803075444872),(1209,131956429463761),(1210,4464630041924179001418),(1211,1040445877024571527),(1212,6937183316948720518830955654995990),(1213,1414162721741709338),(1214,981898531508961418),(1215,132506721845420),(1216,132502963716265),(1217,1085489020191482032),(1218,74962293214230106118422696),(1219,9150670554525783654568),(1220,8080646800016091431062),(1221,522468138672422944),(1222,986406530055766216),(1223,3039543),(1224,576527279736995928),(1225,113812742193233),(1226,12081045675),(1227,1855553419583389728),(1228,1445688469694595098),(1229,38688024574646132423262234),(1230,8892326053408620945569),(1231,17833685210871661313736710),(1232,1918659564040838266886),(1233,1918673076490464280582),(1234,1693419988130209817),(1235,537330964413235860079163203666),(1236,7708108003858232458303296078577696),(1237,1360119526213337102),(1238,932341339932188806),(1239,113811198722191),(1240,599232500292500697545736077446),(1241,1666398390298755122),(1242,837765749099577482),(1243,103916399558813),(1244,132505379938511),(1245,8929237561452778873033),(1246,981870486714032187),(1247,13208332681418425950255),(1248,4169378524262824124442),(1249,7933045819780329840787),(1250,96218677321870),(1252,4722789854223926706223),(1255,34457559077345613054541842),(1256,1013430327178813600),(1257,1085491220020134095),(1258,131945757810735),(1259,131953072807985),(1260,208914793332796),(1261,8302003222551797006486),(1262,8486470663288824971407),(1263,8486470663288824971398),(1264,202317723467824),(1265,968390482010407111),(1266,1013431426891849928),(1267,864776894657568827),(1268,118211594215559),(1269,995413729243398294),(1270,1085485721589465289),(1271,1080969475833340072),(1272,9150670557827942711496),(1273,1013429227600117964),(1274,123709622509772),(1275,968389382498336903),(1276,1085497267669557424),(1277,136904298930380),(1278,1670905838619754584),(1280,8154433776310325674119),(1281,1121529363693240532),(1282,123709890977992),(1283,13872528070710125060121),(1284,9187577558973267247304),(1285,233653469265962),(1286,1085491219147604166),(1287,8486326530506415587462),(1288,1013431426354913487),(1289,14631419999),(1290,106115020226720),(1291,58337054090517623562469515),(1292,132506252378321),(1293,3984938105123492831258),(1294,123709555318944),(1295,9150598488137598763160),(1296,123709823721632),(1297,74962256293718160435437736),(1298,119310837670039),(1299,792729753094414482),(1301,136905573990569),(1302,968374535333232778),(1303,118209782145162),(1304,1288077324331466777),(1306,1558296054712623133),(1307,66528171769944),(1308,4722789871818260496410),(1309,576511335945879631),(1310,53332421525578),(1311,36573880323514957748928556),(1312,1121520016703504534),(1313,3468235611326839439374),(1314,175926222782493),(1315,1080987619922960590),(1316,15906611372),(1318,199019188731978),(1319,1121528813870252208),(1320,132506722214096),(1322,1040449725517127830),(1323,13651108585133172252722),(1324,114363102093451),(1325,316941969902793790644325449754),(1326,12618090910408166268998),(1327,391843407506702362),(1328,16711688364),(1329,1085494518957400233),(1330,12987052816778052313120),(1333,27918336094),(1336,106115154477228),(1337,1855553423006335036),(1338,9187577559523492823249),(1339,316946806196426614562297086022),(1340,4722789854223926706202),(1341,4722789853673566847002),(1342,123159598211278),(1343,576512433041326102),(1344,4722789869067065245721),(1345,118761685926023),(1346,114363102478471),(1347,932356186828890247),(1348,1085491219147604103),(1349,1950088878576943126),(1350,8486475169637500305608),(1352,8486466158589753508040),(1353,75264635363109005894017224),(1354,1121520017039089872),(1356,130307229155533),(1357,13208413754460270772294),(1358,136904701657257),(1359,136900741759129),(1360,8560329705974331457736),(1361,1040455772629491847),(1362,1121530463808970968),(1364,972895731106103367),(1365,1558296054712582203),(1367,123709354016928),(1368,891425031574052344718489616454),(1369,75264118786712700272099528),(1370,170430141227058),(1371,544755279439118144216222564490),(1372,131955691233486),(1373,69521536631065378811396296),(1374,1085473625149415592),(1375,98416425255046),(1376,1040450275608510671),(1377,1121528814205984976),(1378,62128715857968),(1380,13355929138811495735323),(1381,132504104632497),(1382,8486488679886492393677),(1383,10551947485560401297437),(1384,8523377664984039940300),(1385,981899081869263046),(1386,132506722107596),(1387,224854490456104),(1388,38689611147776452572176413),(1389,9187573055923462799573),(1390,23287824478),(1391,190221619159069),(1392,4206317070394803175430),(1394,1121528813870358736),(1395,1094492920239800467),(1397,9187573055923462873301),(1398,576512431497625622),(1399,106113609998385),(1400,111834788989416825252872242),(1401,576512433712496672),(1402,114856845130852397012713521),(1404,492728548786953075409384194062),(1405,569518312424587249826945130696),(1406,27506272508047443628711954),(1408,4464634531777360650272),(1409,1085473625619144864),(1410,62129387061328),(1411,30830486416546749686562822),(1412,75264524642109967228846280),(1414,13208386727914704134223),(1415,190221619183645),(1417,6775131975356348764950071230414920),(1418,129662016957052695708631120),(1419,1008927826593300680),(1422,1711438234930520156),(1423,856719797112265680849350508615),(1424,8929206035155875692742),(1425,1085494518957547718),(1426,132506990485703),(1427,12322848430735546228806),(1428,1012735900909727103666564030482),(1430,916177787583101432530488442964),(1431,118207567044679),(1433,1711434386572714076),(1434,127008761258150),(1435,1040450275608019079),(1436,968358042658750598),(1437,118207768879242),(1438,1085491220020101280),(1439,1085486821168218313),(1440,1441214007528087593),(1441,423374103060545568),(1442,132506990280785),(1443,1711431636585504828),(1445,9187568539678377894089),(1446,1085491220020125856),(1447,1089990971021205705),(1448,8929264583050610270409),(1449,132506654998729),(1450,118761684885527),(1452,38689795628729639025369120),(1453,8560329705972183711912),(1454,9187564032779745624237),(1455,136903762043084),(1456,8560329705974532849870),(1457,1121529363693281496),(1458,9187568552323835470040),(1459,1121529364297220297),(1460,1441222253865295904),(1461,1441187618846277664),(1462,59485386977857125768675234441385836614),(1463,136905439715529),(1464,27203708975719459695181830),(1465,17531343052985563827470346),(1466,4722888963654916227154),(1468,842273746773524627),(1469,1612416766616059942),(1470,10403111055),(1471,75264561576132710451806408),(1472,842273747645841542),(1473,29319808829428677921341472),(1474,842273747646120104),(1475,136901479989416),(1476,10551960978765352484889),(1477,1044962122311327951),(1478,8486479672687237652682),(1479,1612351895497400390),(1483,1288077325875019790),(1484,120409073868934),(1485,13356379571894910009359),(1486,1612398074985767010),(1487,819750800968704143),(1488,121510599155912),(1489,127006881923177),(1491,9187564043225576104141),(1492,8006855317922267128010),(1493,1121528812595175628),(1497,132506722107595),(1499,121510196502728),(1500,2877899250978160459782),(1501,26297014475871911690756106),(1502,544759813907237043329574289551),(1503,1040455772629557383),(1504,1044962121035997319),(1505,1089990971155439762),(1506,8523368657784717525126),(1507,1040449725315375251),(1509,16443080872),(1510,100067437764751),(1511,12618090910408166268950),(1512,12322934001327489499150),(1513,111225898316026437949849648),(1514,1612351895497400358),(1517,27808651491856697866321945),(1518,3468235611326839463950),(1519,4722789854223926640666),(1520,8892375600151817486536),(1521,1121528813870399686),(1522,1121520016837714127),(1523,106115557187752),(1524,4722776353871411855374),(1525,74962293182680717524852908),(1526,104575551798932480008347677),(1527,136902151217339),(1528,972895730904776839),(1529,1013428126947156118),(1530,14020102016151365050397),(1531,968387732626915470),(1532,968387729405624455),(1534,224854087524358),(1535,175926222954528),(1536,1747432393037717551),(1537,2398342468351354470426),(1538,222657211752454),(1539,123709890822301),(1540,1013428677374443677),(1541,11806492703664504217632),(1542,1819489987075645487),(1543,1085463729074946190),(1544,932356186829086859),(1545,981904030141407378),(1546,8486322025257252274310),(1547,896312544523829383),(1548,1044962122311000233),(1549,614086269680446730454357508248),(1550,8117409665079062012051),(1551,28723388481),(1552,1049465169229701254),(1553,1040428282691272873),(1555,1288079523354746894),(1556,74962293182697762102804683),(1558,1085481323207401670),(1559,972895730300936330),(1562,69520097636387947350704262),(1563,130304208887976),(1564,69521315270132641979064454),(1565,66499000698578074529382538),(1566,8523413684433464967302),(1569,199026838945834),(1571,1040455773166624934),(1573,69823804979453883109982342),(1574,968382784086392978),(1576,5050919226832315711663304863244487),(1577,8855446083207043825806),(1578,1878064824006098994),(1579,4722789847626051567654),(1580,1396179110363324454),(1581,977399330801049742),(1582,128107534688406),(1583,75264635255000071962632344),(1584,599232499111764944048062873743),(1585,127008760782983),(1588,12482781245),(1589,8486511180284925698087),(1590,132505044328590),(1591,1121528813870399654),(1593,38689094481296608926752810),(1594,1013428677307007133),(1595,121510666264714),(1596,1049465171377447046),(1598,1035947225669755014),(1599,1666395641519857714),(1600,1121528814205796553),(1601,13824811023),(1602,136903761969247),(1603,12322888959833724805134),(1604,4722789847075960176654),(1605,576504186167099414),(1606,990906280117010465),(1607,927843788289327131),(1609,1008908581582143515),(1610,391843407506702350),(1611,12987016787981905813536),(1612,423374103060561962),(1613,927847080649941007),(1614,56826413423925238221193362),(1616,8080646800015084404883),(1617,316949224343182218854402818080),(1618,8523413693231168536710),(1619,109412682375302),(1620,11745444009),(1621,127008760193063),(1622,995415378779332754),(1623,65289410570967669760229511),(1624,102815948431406),(1629,1085495068646342832),(1633,8265123232005697019962),(1634,614091408353108355086780448856),(1635,1504252308690165830),(1637,8301958174457740894356),(1638,968374537145409671),(1639,9187519004480523329683),(1640,136902151078056),(1642,119857237205085),(1643,1089984367642452046),(1644,16241336437),(1645,8302016736649549185180),(1646,56826413423925238221193367),(1647,1035927977571672118),(1648,842269348727054478),(1649,58337570675922776699854991),(1650,103916399616169),(1651,121507578749066),(1652,121510666248348),(1653,1013429776415981724),(1654,123705796304985),(1655,7969961829223346929810),(1656,1040455770549117063),(1657,127558852501670),(1658,96768768532615),(1659,1085466478122492072),(1660,132503232192687),(1662,128106460790951),(1663,12483682473),(1665,132506655137993),(1666,1121528814205984944),(1667,1085491220020134100),(1669,9039918025895102906524),(1670,4908912642396202648349303235002568),(1671,16108036313),(1672,1630362445313171503),(1673,1121523315976298665),(1674,65894353330339971014918343),(1676,15033958529),(1677,9150422813659485626426),(1678,9150548930945954291766),(1679,118761685573767),(1680,74962293182682366792278184),(1681,8486466127797655748697),(1683,1121528814205788361),(1684,7932924208295196156042),(1685,8302021236950171861131),(1686,8597218685024632193230),(1687,96768768655499),(1689,1085491218744606873),(1690,1085491219280551951),(1691,128104850071694),(1692,981898531710288010),(1693,136905372336297),(1694,8855364996965891448886),(1695,837769596718465051),(1696,8302025744398761451680),(1697,1013428127618662560),(1698,927841582420713487),(1699,35365286342613526883942406),(1700,66498447197157976790245524),(1701,9187568546825404866761),(1702,1441218405574549536),(1703,66528238960734),(1704,1067455378080784550),(1705,70428415458710739180142726),(1706,38689611147776452907720733),(1707,108202698242195238399959087),(1708,132502963716201),(1710,8523413690482456576143),(1712,74962293209700666021634215),(1713,69521130766643865874161798),(1714,96768432914478),(1715,792729752087707787),(1716,9150666051479267508390),(1717,74961702814824861019668632),(1722,1062225701984066208323351543830),(1724,1099002567986659442),(1726,1630356947285434410),(1727,981870491076845706),(1729,72846082653021656684552390),(1730,1013431426757615773),(1732,16643956851),(1733,134706416476340),(1734,1090003059340124272),(1736,14630494237),(1737,18438258805648117498970122),(1738,1116992770998689846),(1739,12618090910408166268953),(1740,616568195199875894981376540872),(1741,69521536640073127620591777),(1743,6899906541816393212058),(1746,544998783139414076),(1747,8080516174183870578843),(1748,1396179110363324438),(1749,66801232180508277658476742),(1750,8486430115490425069607),(1751,12482633771),(1752,126447528566823),(1753,126456051392551),(1754,119857236893723),(1755,86446239585475346231984142),(1756,75264524642109965081100456),(1757,1035947768780972122),(1758,1008926177123631179),(1759,3394610780563317194774),(1762,11544101013),(1763,4464548966684519170080),(1764,6862981525173181931655),(1765,837755298705260571),(1766,102265051111451),(1767,963872585039691799),(1768,1896078669001449510),(1769,1932094271880691726),(1771,170430141227046),(1772,136355549028417),(1773,1630365194092240943),(1774,1013431426757140633),(1775,972895731106341011),(1776,222657614946376),(1778,224306882388040),(1779,222109000056931),(1780,4464639043075850993704),(1781,10847144907794660253719),(1782,74962256293718159898493070),(1783,931042135440921993162158219312),(1784,1288112512864354330),(1785,233653469462570),(1786,932341891634380939),(1787,824255500577259655),(1788,213858971246598),(1790,9187564043776405405867),(1791,136349643120727),(1792,75264524615085621021106380),(1794,106115556941977),(1795,96768768655375),(1796,8486515704233438339277),(1797,9187564043226247192752),(1798,106114751783065),(1799,792729753094307879),(1800,213858702778378),(1801,1013429227197423769),(1802,1121528813467541680),(1803,1121528813467697312),(1806,1693419988130340967),(1807,891425031574052344718489354278),(1808,1085489020795486384),(1809,2029376059480614297610),(1810,767614100285683728870908674075),(1811,9150670554526656102568),(1813,9187564039926302974112),(1814,9187491980133442781341),(1815,1121520016233332893),(1816,222654258888719),(1817,1918673077040220094479),(1818,1085495068646301872),(1819,1842015682263474191),(1821,1558296054712623163),(1823,837766299459616934),(1824,13872496536165609562177),(1825,127008761110697),(1826,4722884453457950490666),(1827,1010267275345448851108805279782),(1828,4169387534761419202592),(1829,10551947481162623344672),(1830,1121520017038999712),(1832,13651135613328006242354),(1833,1117012562409168989),(1834,932341891634348167),(1835,96768164479022),(1836,12214525975),(1837,14630527069),(1838,96768433111086),(1839,66497856824778177679360139),(1840,27203745788116975902408719),(1841,1121528813870096557),(1842,932341341542989959),(1843,1288129559388676128),(1844,10552240221737351307296),(1845,136345952133207),(1846,1532018),(1847,131955220553809),(1848,106114953125934),(1849,1121523314097201318),(1850,131956428775520),(1851,83568722632727),(1852,1040432130646196270),(1853,4169387534761486311456),(1854,72543149811950203743993888),(1855,1080949679992610877),(1856,14315218390085811142728),(1858,4722789871266356789270),(1859,8043356928570674118678),(1861,8043708243427744768027),(1863,3468397749161574129696),(1864,981902378725490711),(1865,27506161791550352840015878),(1866,1932094270068727822),(1870,12482994203),(1871,4464621024277013323808),(1872,38689869402176441069002778),(1873,927827291252809756),(1874,13825851407),(1875,8154420235271450837128),(1876,131955220652110),(1878,132506721951920),(1879,190221619183627),(1880,13208386727914703872047),(1881,931005871798895159291025457210),(1882,10469777441),(1887,1080966172666880043),(1888,927843781712404495),(1889,1040450275608486038),(1890,12483526683),(1891,510087516992149416944947429398),(1893,105563317608481),(1894,10201341985),(1895,85772108308513),(1896,1089998117846769830),(1898,614090803336724210853124243608),(1900,1080949679992873053),(1901,72846488427326089379152024),(1902,12766128735408997613594),(1903,114856808228357050339016764),(1905,4722911480553876996184),(1908,38689795628729638756933664),(1910,1288149344155074582),(1911,871584749101188854193794564128),(1912,1085494515601866921),(1913,132506654875817),(1914,72846304009446391815987376),(1915,981886983817609243),(1917,6936745975222539288715),(1918,13577884572537664102448),(1919,391845605993062425),(1920,86446239585475346231984150),(1921,576524531561906268),(1922,14020606479782770327612),(1923,7896044216647773003834),(1924,117657945514073),(1926,8892375584756506886304),(1930,15033663521),(1931,8117553800061904306330),(1932,1085491220087267537),(1934,1013424279059169433),(1935,10470228001),(1937,6937153602757642903437406078885910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55452680bf16e1 0x1d0c39e86910e9e 0x63c368856903ae 0x26c3ed82ad0602) (w 0x124005807d0236 0xd0423d84ef0202 0xfb443183e900c6 0x153c1d5839f02be)) (q (w 0x16dc09689f50aae 0x224c42787c5100e 0xf4431984d10ac2 0x27943ae84af0972) (w 0x189a03ec75d096a 0x26c156818f0ede 0x11ec5de80490016 0xfb41f488630682))) (q (q (w 0x1d7432189f5073e 0x2794096848f0ac2 0x21346c6884b0aae 0x1d7425a84af00fa) (w 0x46c3b587fa80fb 0x11ec5de80490016 0xe7c1f683e910c6 0x15843ae864313ea)) (q (w 0x211c302848f0c66 0x21244f2812d10c2 0x1d7425784b500fa 0x1e5a03ec41d10c2) (w 0x20143ec867112f6 0x63c2ab875b0462 0x16dc4548a770ba6 0x15a6319857f0c86)))) (q (q (q (w 0x190c2b188591291 0x1e1c3848b2c8e7b 0x98c3bc81d10d2a 0x190c339863d0da2) (w 0x1e1c14646738aae 0x1c1c13180a3165a 0x16f42dd868f1202 0x1cf42c385850ce6)) (q (w 0x212c40183010aae 0x15a43eb87c11b1a 0x404417811f009e 0xd041f183e509de) (w 0x10bc243848301b2 0x18cc2688861088a 0xfcc20e87e108da 0x4b403e875d0a96))) (q (q (w 0x28e03e875d0a96 0x143427189e30905 0x1eb2146c75d0a1e 0x107403e828d0146) (w 0xc043e6407d8f4e 0xe3c27787f911e2 0x22544ba841907ae 0x18142ab848f134e)) (q (w 0xd043c388ec8147 0xfcc2e98a770eaa 0x13c431e80a30a96 0x181445d85b70efe) (w 0x23344ae857f0aae 0x107403e85c50cde 0x21842b0875d0c86 0x23bc0bd407d8c66))))) (q (q (q (q (w 0x3641f182b909de 0x4b421784870906 0x12dc54a87e108c2 0x1f42b0875d083a) (w 0x27ec6a98a028147 0x120a146c75d025a 0x139c14684b718a2 0x28c287850d09c6)) (q (w 0x1f443085610eba 0x152c2718d2c8147 0x24cc19d8b6f1406 0x1f4051890f190a) (w 0x275a03ec8610eba 0x1a7a051c233045a 0x2dbc20a407d80fa 0x27ec6148d9a851b))) (q (q (w 0x252c3ae840d159a 0x153c59f89e487af 0x1d742068acd11c6 0xf5c6c144619296) (w 0x2b3456a846118f2 0x1d7420685611296 0xf2446543d780fa 0x11861a6835513e2)) (q (w 0x283c156822317d5 0x2ef4024800b0136 0x218c4f8847b0b86 0x23242878a0d07da) (w 0x158425b84b51196 0xf5c03e875d081a 0x27b419f409b8c66 0x274c287850d09ce)))) (q (q (q (w 0xf5c03e875d0136 0x139e13a8a708137 0x139c31a82b51709 0xad44c344e7941e) (w 0x218c2e184e7049e 0x103425a89f1077e 0x1f43ae89f5096e 0xad61eb85610136)) (q (w 0x2964273c14902f5 0x9d40058319016a 0x153c2b0863104f6 0x27f463f42758eba) (w 0x9d4296860504f7 0x261a13ac64304ba 0x283c15681a10446 0xfb443182b504ea))) (q (q (w 0x170c1e483bf079a 0x12d44fa895913e2 0x123c25b84b9095e 0xf5c03e875d081a) (w 0x9d604d85610d86 0xad615c80d902f5 0x302415e82b902f5 0x10342308a510b36)) (q (w 0x274c471809b07ae 0x26e3ae807d04ea 0x36c61c4275921e 0x25ec47c81548633) (w 0xf5e3e687f9191e 0x152230cc830a66 0xa045f5821f0446 0xe8c695847d0362)))))) (q (q (q (q (q (w 0x26c0af84608503 0xbec29987f88747 0x1f7a230c8cd1222 0x11843ce82b70746) (w 0x13b408f89df0176 0x123c4ae807d0502 0x158418c800b13ea 0x284c317875d02be)) (q (w 0xf3431982750136 0x12d44fa89f10b86 0x1f454a854b0a9e 0x26c13a8a130eba) (w 0x138c6968a508503 0x284c140850f13ea 0x9d404d875d00fa 0x1fe427f8bf48503))) (q (q (w 0x23ea15bc81b0f9a 0x26c5098a1913ea 0xa04207841104ea 0x13ba03ec75d00fa) (w 0x2b9a04dc3a514b2 0x9d62ae800b145e 0x227c62381a91135 0x2f1425b84b504ea)) (q (w 0x24141ae83ef009a 0x107403e85610eba 0x3aa415b42758c7e 0x1f3443d87f88503) (w 0x1d74206863e856f 0x10bc096431984ea 0x12b425b8ac10747 0xc6413a875d0aba)))) (q (q (q (w 0x107434f863f00fa 0x11862188ac08633 0x101403e812d13ea 0xc643ae82750c7e) (w 0x25461d407d883a 0xe7c4fa42758012 0x1f741278bea8633 0x2c043e3879d1436)) (q (w 0x2c3f785570236 0x1814080863300fa 0x9ec3ab87be89c7 0x190c30284e304ce) (w 0x9ee080806302be 0x1f1406089391b51 0x57c03e827b0fea 0x28fa13dc10100c6))) (q (q (w 0xb940f4862903a2 0xc04366892710da 0x97c3ec86890d16 0x3043ab811b02aa) (w 0x1f0c3f9884f0016 0x1f4321827b108e 0x46e080806302be 0x1ecc30280c110ed)) (q (w 0x46c3f18805100e 0x57c319807d0c86 0x26c277810100c6 0xfb43ae8a890a9e) (w 0x170c1d5847b0c7e 0xfa44f888cb0b6a 0x123c31f8319120a 0x1d7425a84b9096e))))) (q (q (q (q (w 0x1f416985c68237 0x4f4169805a82ab 0xc6427789f5079e 0x12e425b854f00fa) (w 0x12e40aa809b0eba 0x1d7425b863f0236 0x16c2758ba880b7 0x1d7202dc41d0c7e)) (q (w 0x10743ae84af025a 0x1e6202dc63f00b6 0x1eac03e842504ce 0x6642ab873a8137) (w 0x1f8c40288011006 0x5e43ce88510136 0x25461a8cef0f2e 0xf941f184ef0202))) (q (q (w 0x2a0c56084870906 0x18cc03e812d085e 0x57c31f854b13a6 0x10743ae805b0a9a) (w 0x1f6119822880b7 0x37a02dc05b0d3d 0x18bc02d409b81e2 0x46e05d8a5480b7)) (q (w 0x36aa02dc05b0d3d 0x27cc31f833f06aa 0x1d7402d850f0a1a 0x18fc481875c827b) (w 0x16e20e813d00b6 0x4f648283bd15a1 0x282202dc05b0d3d 0x28142a541559b32)))) (q (q (q (w 0x9ee24f87b683d3 0x152a0b6c16d0f29 0xc1c4ec431989c2 0x18b4301898a8757) (w 0xf8e2c88b60879f 0xeae3e483ab1005 0x15d420ec1bf1a75 0x2aca212cdb90b22)) (q (w 0x138625b8adb0862 0x2a9454e86170599 0x1164232860089c7 0x14b60ef8c1489db) (w 0x120a299c3a907e1 0xb4c18f456186fa 0xa4c05b431f866a 0x24fc19640b781fe))) (q (q (w 0x74c17d88f68ad3 0x1e7c3d1879b072a 0x16c119822d0f2e 0x5b60b687928b0f) (w 0x200c73f8ebf17bd 0x8cc1168797047a 0x221a2e2c05b1bb2 0x2234295460380b6)) (q (w 0x1fc231fc7fd0ff2 0x120a321c7c71382 0xe1c1be862d0bf2 0x15a40e688da8cdf) (w 0xef42f380550466 0x151c0af8a990796 0x26642b443cb85f6 0x13b4697825d0466))))))) (q (q (q (q (q (q (w 0x1164241856b0dae 0x34dc2d183cb0a42 0x29440af8ce9041a 0x14aa1e5c2fb0a8e) (w 0x2024323810715ba 0x205c3fb880d0f96 0x80412d456980b6 0x1a5632683288ce7)) (q (w 0x1b0e365869f8db2 0x136c78246d185ca 0x16c49389350e77 0x1d0e67e8c2e8e7b) (w 0x14842bd8a9913e1 0x33a424184590bf6 0x36d40e988d68bf7 0x1e5c0af8c830eaf))) (q (q (w 0x179c3cd823300b6 0x15ac27685211532 0x33a40148abf06ce 0x151c52887430bf6) (w 0x2cdc005475b8c62 0x11642908a9913e2 0x1d7667484870872 0x26d23b5cd510bcd)) (q (w 0x1d74014875b00ee 0x29443a186310bf6 0x16c3ab45fb8a8e 0x1d5c5a18c9a8eaf) (w 0x193448f475780b6 0x3b043f188010fee 0x5ea3abc05b0eae 0x1d5c3cb8249153e)))) (q (q (q (w 0x2a642f382330666 0x1384572859d0a42 0x33a43188a510bf6 0x18722fdc54702be) (w 0x121c55f860109da 0x2c1b384390ae2 0x33a44da8c2f1a3e 0x191c30647578c62)) (q (w 0x57c3ab87970f5a 0x2b72306c05b0c62 0x1f244018adf0c92 0x1d5e02d87fd0ff2) (w 0x37646db8687132d 0x16c318875705f6 0x94010848a8eaf 0x1836306875b80ee))) (q (q (w 0x36d44ea81d31805 0xf3c3a189b50f2e 0x35523a1c2fb02be 0x203440485b70c92) (w 0x1d7602d88130f96 0xc043e6852b0fa1 0x1a24366893505ca 0x1dbe02d8db51e02)) (q (w 0x121c11680bb039a 0x347c00584390666 0x1dfe0af8631136a 0x8743b7829b05cd) (w 0x1a34366890d03a6 0x320c3218db70d12 0x57c6da877f0f2e 0x18c43a1875d00b6))))) (q (q (q (q (w 0x1d0e17d86948c87 0x36dc3bfc6870db2 0x1d6c321478780b6 0x13c42fd860d0f36) (w 0x7342c345fb8c62 0x1b3436c82e516d6 0x1e5a2c3c6890d0e 0x161c6db8c830796)) (q (w 0x36d4318812b09e2 0x4ae02d815f05f6 0xf2e0e687250a41 0x179c0fb824f03c1) (w 0x11642908a990e4a 0x242a3817919de 0x183409585688c1b 0x26a2095c63109e2))) (q (q (w 0x1a2434389270db2 0x16c17d864d1b6e 0x93c67e8d2e8c1b 0x5e406f80790916) (w 0x15a203cc009000a 0x4ac03180790c1a 0x29440af863109e2 0x26c24540798a8e)) (q (w 0x2b7204dcae506ce 0x1f244038adf0c8e 0x26c03c87fd0ff2 0x14318854719d2) (w 0x1e602d85fb0012 0x106439e86db0651 0x161c78080bb090e 0x16c6ec82fb1b6a)))) (q (q (q (w 0x26f204dc63102be 0x16c49a873d09b6 0x1c7c3bc873a8257 0x16c17286d30d96) (w 0x1c940e684a50c1b 0x33bc20c84590a42 0x13c404d856902f2 0x26e6da80090c62)) (q (w 0x5e4095841919dd 0x1d5c6db85690d12 0x13c46da809b00c6 0x16c004815f0c62) (w 0x33f436f860c8137 0x2ec243848b0832 0x161c6418f010f2e 0x129602d82fb1b6a))) (q (q (w 0x106422c83cb0c19 0x1e1c25283ce8797 0x18c40af84f105f6 0x34bc75243cf8136) (w 0x33f434483331b6e 0x17e4245812b0c5a 0x5e467780df0832 0x36d4004800502be)) (q (w 0x18c1e7412b80b6 0x13c4095875d0f0e 0x1e43cd809b02be 0xab203cc6310bf6) (w 0x121c24585ff0dae 0x2c2ff82548137 0x4ae3b18a2d090e 0x5ea1e7c1d30f2d)))))) (q (q (q (q (q (w 0xf3c29d85a31212 0x2ec06c876f039a 0x12960af812b0136 0x2b941b382b50915) (w 0x129415ac547000a 0x4ac2a38ce914a2 0x2132252c4f100f2 0x121a29dc6470c92)) (q (w 0x1dfc78080bb0796 0x13c417d878700c6 0xf2e02d8db50c62 0xae402d853b00ad) (w 0x4ac1e5875d0b0f 0x4ae03c84a502be 0x26e02d8df10135 0x2c2ff80dd04a9))) (q (q (w 0x26c57282b5151a 0x1d8c2a3815f14a2 0xeac2c387f68137 0x1c6434887790136) (w 0x1f240828a350e42 0x1e409587fd0ff2 0x1e6674863109e2 0x13b204dc1d30edd)) (q (w 0x2afc03b89b50ae2 0x15c4697412b8c62 0x15a413e824f09da 0x3c0434386d90e86) (w 0x26c3cb812b0012 0x2a3450e8a0109e2 0x138431884870176 0x336c22c848319d2)))) (q (q (q (w 0x1e52095c05b00f2 0xafc786425582c6 0x9f416284ed0ad6 0x3c7c06982550ad2) (w 0x2a3431884f10256 0x138422c8483090e 0x4ae03c8cdb19d2 0xa0415ac6491041)) (q (w 0xa0602d853b0efa 0x154450e812b0829 0x18fa095c07919d2 0xeae3fe87c9020a) (w 0x2dac4068cc71011 0x1bfc36c8233049e 0x1a1c0e681a90452 0x3c043b787970d1a))) (q (q (w 0x18c41f983ab0136 0x36420a8f1f00b6 0xd0405d83ab0256 0x11645468483090e) (w 0x154450e8cdb07e6 0x18c42788ce900f2 0x26e02d8e8680f3 0x4ae02d811109b5)) (q (w 0x166c05d893b0135 0x5dc5288c0718ba 0x28642a8815f0a8e 0xbec4ec409b8a2e) (w 0x1c643bc87a90f3a 0x2ec24384190256 0x5dc3cf87a31b7e 0x1e404d84f102be))))) (q (q (q (q (w 0x1e8c56e812a8757 0x19bc241853b0832 0x154402d841506fa 0x26c28c84f10756) (w 0x1e6318879b00f2 0x1bb204dca7d1109 0xbec36c877915ea 0x2c7c66343ab910e)) (q (w 0x16c1ca86fb0e32 0x16c1d5880e8797 0x16c08889568757 0x13c43d183ab094b) (w 0x1e468c815f0757 0x1ef46de8bda8ad3 0x16c45a456b8fda 0x15ac43888e50ae3))) (q (q (w 0x146a2b5c7a300b6 0x2b946968459133a 0x15aa2c3ca5100f2 0x5cc2c3894100ae) (w 0x1474278815f0ad2 0x15a602d80790136 0x230468c809b0755 0x25042b543ab80f2)) (q (w 0x15ae56582bf0582 0x2b2a03fcecd00fd 0x15aa2c3c07f057e 0x179c2c38acb055e) (w 0x15a41d589431492 0x1e404d851d09e2 0xabe468881c8137 0x20221d5c16b1019)))) (q (q (q (w 0x2074410881b0b9e 0x27622b4c05b1a32 0x36f417d8aab11fa 0x15ae407883f1066) (w 0x16c2528b59106d 0x12962b58d190ad2 0x16c1ca8add1555 0x15ac25282af0756)) (q (w 0x1e468c809b09e2 0x1e943258e7c894b 0x27622e7c4f100b6 0x1de42eb85f995de) (w 0xf2c2fdc5b70eaa 0x192c0af87a907fa 0x173c3cf87a50f46 0x1e404d84a509e2))) (q (q (w 0x16a203cc6310f36 0x1b6436d8719124e 0x301c74586d116d2 0x202425a82fb0c9a) (w 0x16c278881d1036 0xf2e02d8b428137 0x1b8c1198b6b0f39 0x1e8c088852b0e42)) (q (w 0x129627885451c42 0x1c8411986e316d5 0x36f41e18aab1c42 0x129428d8833101e) (w 0x1e404d845f09e2 0x2fd44758b68894b 0x301c49d85b70fa2 0xf2a2e7c837101a)))))))) (q (q (q (q (q (q (q (w 0x23dc03181cd0b8a 0x1d7408882fb0f0e 0x13c4603805b072a 0x12dc25a84f10b9e) (w 0x12942b580790c62 0x26e03c84f10136 0x1f421e5c05b15b9 0x5843da44a582c6)) (q (w 0x301c78f456b8f96 0x23042e2c4b9096a 0x23da04dc0790136 0xe5402d81070602) (w 0x17fe29d83ca8b9f 0x20dc3e885b70ef5 0x235a29dc05b0a76 0x1e5c2848db5079e))) (q (q (w 0x8cc129824f0b46 0x12d45288e21180e 0x26c03c8545096e 0x14ea1e7c7a500b6) (w 0xa046da85ff0a56 0x13c425b84b5180e 0x18c41e782818f4a 0x161c71043cf80f2)) (q (w 0x117c2e2851b0786 0x26c1e782810a13 0xcb204dc0790c62 0xbec78242818dc6) (w 0x2c543c043cf901a 0x16c41b83cf07fa 0x20241578b82879f 0x203229dc5351036)))) (q (q (q (w 0x1b8c38c8b6b1c76 0x16c29f87330e4e 0x14ec32585351182 0x13c4710848f0466) (w 0x117c29a851b0786 0x15a229dc09b00f2 0x16c4474569855e 0x204c1fe88f48b0f)) (q (w 0x161c02d839502d6 0x192c29d8569079e 0x14d403c848f09e2 0x192c29f43cf8136) (w 0x320c45f86ad11ca 0x3884119824f0f2e 0xf0c24784f10a12 0x117c04d85350a36))) (q (q (w 0x142602d83cf00f2 0x14aa28dce3b106d 0x1d3438c83951592 0x146c2db89d90f46) (w 0x1ca449387270e32 0x16c278848f0a7e 0x249c2fc89e08a37 0x14f4396872912da)) (q (w 0x16c0af87a907fa 0x1e7c24784f10a36 0x26c1e785090c96 0x1e6318879b00f2) (w 0x63404dc2490f2d 0x2b605687a4879f 0x3222284c05b15e5 0x20ca28dc05b0332))))) (q (q (q (q (w 0xf0c4c143ab8756 0x14ee32587a48a6b 0x15a64ec88fd0a55 0x1f1a2e2c1771c5d) (w 0x33343cb45f98182 0x18362db883e8bff 0x18fe40d83fd106d 0x190e15f8921125d)) (q (w 0xe54526466f82e6 0x203c0b187d28d97 0x34c07f46d190fe 0x2b43ce46d7814e) (w 0x1b6e11e8326815b 0x1e1236fc1d31885 0x17e43d746fb80b6 0x1c8618387da8bf3))) (q (q (w 0x2aea0b6c16d0ad5 0x5843db456b88b2 0x309c2fc41618f9a 0x1ca615e817a8e4b) (w 0x2032396c64d0f39 0x2c3c3e6473b8c9a 0x16c26c83950e7b 0x1d5e32487a88e9b)) (q (w 0x3bc23adcddf19dd 0x1064554475d830e 0x1dbe25089ce8ec7 0x121c245841915f1) (w 0x68c739477b80b6 0xd8c0d5857a8efb 0x1e0606087928eff 0x1e1622c845f1519)))) (q (q (q (w 0x28223c3c64b1ce9 0x16c3c547c388ca 0x1f2606386668f17 0x210a3ecc2550f39) (w 0x16c51c47dd82d6 0x2a343c28d0c8fbf 0x335c412478580f2 0x301c6c28b508fe7)) (q (w 0x8cc0318e0e8ff7 0x1b24196815b0542 0x201602d86e30d22 0xab2417c05b1945) (w 0x9744cd48479a52 0x55a425c1a9055a 0x16c0ad415780b6 0x11ce02d847282b7))) (q (q (w 0x56229fc05b0a7d 0x16c0ae415980b6 0x137602d84dc82bb 0x136226dc05b09b5) (w 0x16c2a044d980b6 0x14f602d853c8a83 0x11e223bc05b08ed 0x16c23a447980b6)) (q (w 0x137e02d84de88eb 0xf7a1eec05b07b9 0x16c1ed43df80b6 0xf8602d83e087b7) (w 0x22da14bc05b052d 0x16c435485980b6 0x218e02d8a4290c3 0x29fa435c05b146d)))))) (q (q (q (q (q (w 0x16c540487180b6 0x21ee02d888890ef 0x1a6243fc05b1a9d 0x16c535469980b6) (w 0x191602d8644910b 0x2ca2443c05b1625 0x16c53d488980b6 0x223e02d8aec911b)) (q (w 0x2c9a449c05b15b1 0x16c470489580b6 0xd4602d83509137 0x3262448c05b1121) (w 0x16c49648a980b6 0x22de02d8bec916b 0x226245dc05b1609 0x16c5ba489980b6))) (q (q (w 0x1cbe02d872e919b 0x1fa2468c05b1711 0x16c3c447e980b6 0x235e02d8db68f13) (w 0x29e246dc05b1b49 0x16c32948e180b6 0x23ae02d8dc68ca7 0x27222d4c05b0b51)) (q (w 0x16c56248ed80b6 0x23d602d8e4891df 0x391247bc05b18e5 0x16c62b48f980b6) (w 0x240602d891e91fb 0x2f7a0b7c05b02dd 0x16c747490980b6 0x134e02d84d2921f)))) (q (q (q (w 0x2f7248fc05b1d3d 0x16c73d492d80b6 0x24ce02d8ea0925f 0x3b8a49cc05b1db9) (w 0x16c662493b80b6 0x250602d8f02927f 0x3c8a341c05b0d05 0x16c780494980b6)) (q (w 0x82602d82089297 0x26424abc05b1ddd 0x16c763495980b6 0x15e02d805692bb) (w 0x2472009c05b0025 0x16c4bc491d80b6 0x44e02d811292db 0x17424bac05b1dd1))) (q (q (w 0x16c45545d180b6 0x25e602d8e849157 0x15c202dc05b02e1 0xf2c56f41719d2a) (w 0x2a441df8afa92f7 0x1e124c1c40d0bce 0x1c5423b498b940a 0x265e326880a9323)) (q (w 0x12dc20684f91719 0x2666348815a89f3 0x1ed24cdc64d0fc9 0x1934408499d8c9a) (w 0x2cf42a48506934f 0x93c3cb45078c56 0x26f61608f0c9353 0x2d72283c5070e59))))) (q (q (q (q (w 0x185431649c184a2 0x3854640859b0406 0x271e32688088c2b 0x2672283c5071a0d) (w 0x33c061899b057a 0x1f9c49a8ade9393 0x297c34487c70fd6 0x13042a549cb82ae)) (q (w 0x13fc6df49cd8a0e 0x11e41a387d5106a 0x1c4412e86010832 0x252c6da868b1396) (w 0x1e7c4e7c79b0ab6 0x1ec431786310f42 0xae42a6815f02ee 0x274c2708aeb0592))) (q (q (w 0x141c26086130676 0x1c5c3488e6893bf 0x3d4235841908f2 0x1ae207ac15f02f6) (w 0x55c55a806700d6 0x1a44364815b10ce 0x11ac20c84790e2e 0x5d416682830526)) (q (w 0x57c1a3899b01ea 0x266e433879a81eb 0x108c24e80150721 0x11dc2b38c8707b6) (w 0x1c4439f86ff08f2 0x26744cd868b0d1a 0x272407a82bd0c62 0x18b42be8a2b088a)))) (q (q (q (w 0x15340af83470c26 0x2bac4d383f30982 0x27344ef8997138e 0x130419d89d309c2) (w 0x1cea07ac7ab0a0e 0x1eac4ef80f50c5e 0x34d40c78e5681eb 0x225c643856700c6)) (q (w 0x11161a383f30dfe 0xc74548800518ed 0x138648b8478893b 0x141e40c8c950fcd) (w 0x159e4158c950fdd 0x1cee3ea83011001 0x185248bc1771285 0x1faa30ac7ab0822))) (q (q (w 0x1b143f187c7020e 0x272c2838567068e 0x1dc11587971906 0x9f400380090366) (w 0x1e843d8849d04ba 0x30dc29082b909da 0x62c12885e70a6a 0x15f4572855b0c62)) (q (w 0x273c647422b94a2 0x97478f87b11396 0x11643d0855b0c02 0x336c16482b9154a) (w 0x18c407a872d1a16 0x1d6c30044ed8f56 0x2b9430984590ab6 0x5dc2a3822b0a42))))))) (q (q (q (q (q (q (w 0xb2430a82c702be 0x1cb412885350572 0x13b2115c0f50f56 0x8ac471894300f2) (w 0x6343d580f50e5a 0x281439682c1058e 0x2942115c61501ea 0x3d411585450c56)) (q (w 0x8ae14b88be81eb 0x1a346d686ff07b9 0x11e214bc15b0d06 0x111622283470e26) (w 0x13b640081d30e69 0x3932283c0230365 0x10442078333140a 0x1ec4641822a8823))) (q (q (w 0x28142a7815f0f36 0x7a2115c4b7098a 0x18cc11584c596ce 0x17ac20882330592) (w 0x13e4262422b81ea 0x3d42f584110456 0x321c4cc87028457 0x1f5439d84ec8823)) (q (w 0x1ec41eb84110f7e 0xfcc64188fb0f42 0x274c2a5815f02ee 0xf5e502854d1a0e) (w 0xf5c260862b1975 0x18cc212822b1c2a 0x3d42f5855d0592 0x274a115c2b90f2e)))) (q (q (q (w 0x385470584f9140a 0x34bc03b822e87af 0x3bfc3fc44118366 0x1f52262c7cd0f6e) (w 0x1efc39d88010e6a 0x1ec43d084c5088a 0x15f410581cd085e 0x116c3168a7518be)) (q (w 0xe9c02e84ef0832 0xae42088005024e 0x5dc19e82c1031a 0x28142a68d070a96) (w 0x385416482c70c66 0x49e115824f07ae 0x93c6a8862b0bc5 0x372450c89c0874f))) (q (q (w 0x130415c83a70366 0x93c1638633024e 0x9d467741278456 0x32ec4fd842f090e) (w 0x6a44678aa1140a 0xf5c09385910aea 0x1574115824f1c2a 0x49e07a85eb0592)) (q (w 0x2a84115c00919dd 0x8b42ae81ab00ee 0xb2461b845b0452 0x32ec4fd82c1154a) (w 0x341470585e9078a 0x9d670a8591058e 0x29841d3c1db0c69 0x9d40d98023045a))))) (q (q (q (q (w 0xe9c66842759a76 0x9d669d82750452 0xe9e344893509b5 0xede11483b70459) (w 0x49c07a85eb04e9 0x240218c9c87af 0x62c186820b00ba 0x49c2f3840f0c6a)) (q (w 0x17607a85eb122e 0x24d449c83dd0bf9 0x82e34686ff0d12 0x206440d84210e79) (w 0x20d46438826881f 0x82c2078395088b 0x1a2434689350dfe 0x1eec49687ea8417))) (q (q (w 0xbc41ee839504ba 0x24d437f8101081e 0x56c344868d0416 0x280c22d8ab30f62) (w 0x152469a863514ea 0x17ac1f9840d0bb6 0x57c164812701ea 0x209c6ab87ea8417)) (q (w 0x2b7c3e744c5906a 0x152a276c74d0842 0x103c26284ed09e2 0x1a2434589350e7e) (w 0x2c82262c7b102b6 0x320c2628a950ad6 0xea2262c5eb06ce 0xfbc1f683690456)))) (q (q (q (w 0x1d40248cdc8457 0x1164115831d13b6 0x13144e98bab0c6a 0x1e5c09380f50bd6) (w 0x327431a422b8592 0x18ac11580070252 0x57c10585e90afa 0x1742e18207066a)) (q (w 0x61c48b855d1b72 0x49c07a85eb0316 0x1761eb87971c2a 0x372a105c69102b1) (w 0x1f52262c15710ce 0x11b42078347161e 0xf7c6d644ed8842 0x151648686ff043a))) (q (q (w 0x159e12782b907ad 0xccc2ae82750849 0x15ae09387a284eb 0x3b6c29a8c370455) (w 0x15f416083330662 0x22842b389d316c6 0x5e40bb815f081a 0x9d425b8b67058e)) (q (w 0x8ae09380f50bd6 0x1a0c14b83951b59 0x15143468724852f 0xa5c05d848b0682) (w 0x320c530805d039a 0xccc1f983d70f2e 0x15ac1158785152a 0x5e40bb815f04ea)))))) (q (q (q (q (q (w 0x3d42f58b67024e 0x20d2115c2b9096e 0x1bfc2a28c8709da 0x1a243468dad126a) (w 0x209a13ac15b0d06 0x2d143d88275052e 0x30dc6828edb1906 0x9d607a815f039a)) (q (w 0xccc13a805d0319 0x5dc3cb82c70582 0x5e411582b9024e 0x17412783d680bb) (w 0xe7c482405d8572 0x8ae010882c824f 0x9d655282951b15 0xb3214bc5110ff5))) (q (q (w 0x107467942cd852a 0x38842a843338b22 0x107606d896287af 0x1d542a083b90bad) (w 0x2fc2276c3ff0e4e 0x1b41ef453581ba 0xfd427a85408a8b 0x1400480e08acf)) (q (w 0x112404686e68ad7 0x114c04086e68bfb 0x10de21b8a5488a7 0x80e5618203149d) (w 0x2f4075808102ad 0x2f60e5818c8103 0x125c2b888e50a79 0x1a4434c453d8ca2)))) (q (q (q (w 0x1de4297460182ba 0xbec34c86030dc6 0x249c442452f8c9a 0x18560048d668c27) (w 0x2232341c6c91bad 0x19ac6eb468d83a6 0x253c50746c58d16 0x1c4e73289ac8e07)) (q (w 0x152392c013102d 0x15ea030c3ed00c2 0x2e405047358352 0x181450340b98876) (w 0x1cf621087de8e77 0x297a3a6c71b11a1 0x1c5452e475b84ce 0x1fee21084de8f0b))) (q (q (w 0x137a416c24d0f2d 0x225c5c7471b8e36 0x140388d62919f 0x2b3a468c1e103ca) (w 0x1e5a47dc1050e36 0x8c43cb4917944e 0xefc31585e09273 0x253e38f852a8bc3)) (q (w 0x7d60fa81ef05c9 0x1e5a4b1c7230f2d 0x343421d499799f2 0x44438d88bc9333) (w 0x230e30188c2917b 0x266e2ab82670fdd 0x22fc40089010fc5 0x269e21084da933b))))) (q (q (q (q (w 0x11e24d6cdb50f35 0xbe43e949c18842 0x1f4e396880f0ffe 0x271e397895f111d) (w 0x13164a584c50ff9 0x15ca299c0050a65 0x11d24a5caa106fa 0x11e24e4c49f0186)) (q (w 0x8f446149cb8e2a 0x273e1ca83dc939b 0x3a4a4edcc551109 0x13f427d84df1d5e) (w 0x28ec1a48343126a 0x10841ca878d110a 0x277e036815c8687 0x137c0ae83d908f1))) (q (q (w 0x278e505864487b3 0x27966998c070985 0x14fa4f9c2bf1939 0xb3431649fd89ee) (w 0x27fe3a88644859b 0x16dc324860314e5 0x8b428382289403 0x281e04f827e8a0f)) (q (w 0x3992504c2850cc5 0x6244f74a0b8356 0x17a41f2857693df 0x1c4c1184577845e) (w 0x27960ba89e48e27 0xfba509c7010ae1 0x2c0c5304a1b979a 0x278e1ca89e2944f)))) (q (q (q (w 0x137a48ec9531239 0x28a62108953872a 0x1902516c7eb0fce 0xef41f446138c26) (w 0x28d66d7821c9467 0x20421cec3ad0739 0x39943cb43ad9536 0x124424a86f0946f)) (q (w 0x1b643b487049473 0xfec1fb86f0947f 0xfee4ca833487ef 0x1cba521c9f513a5) (w 0x153a282c64b0a0a 0x26442b84a4b9c42 0x2682529c3471323 0x6ec00781f10512))) (q (q (w 0x3b4196808101d6 0xbec30941bb82b6 0x184e30287888513 0xfb41f7837f1741) (w 0x2a5425b898a86ff 0xbe60b182f89317 0xca252fcc631299 0x96c69741bb8376)) (q (w 0x29a60ff825a94cf 0x2032535c72d1109 0x27fc2d944a5894a 0x297474884768b67) (w 0x20dc088880293ff 0x29be765880e94db 0x1e5a538ca8b0d31 0x99c4464a738a0e))))))))) (q (q (q (q (q (q (q (q (w 0x29de1268c2294eb 0x29e66d4891316d1 0x10b220bc385082d 0x10b623b8479088e) (w 0xa2431e84510c21 0xa26301877905f6 0x384417182f50cc1 0x19c44cf887102a6)) (q (w 0x1146191872d0d32 0x1846191872d1185 0x6dc14e82d90651 0xf8216cc3230e5a) (w 0x13845cb432980da 0x39bc3d244e1819e 0x45467b822894f7 0xff44774a7d84e6))) (q (q (w 0x207c52b881894ff 0x20f2411c81b1046 0x8f44f04a818aae 0x2a3e3338a389507) (w 0x20e24e0c3471381 0x1cb42b8483998fe 0x17d42108838952f 0x20e64a4881a8beb)) (q (w 0x1a6254ec45b0881 0x1944417420b8416 0x2a7e6e98570905f 0x11da03ec07d0f2d) (w 0x141da4aa7818a 0x13c4a683b49553 0x2ab60d48796876b 0xfba55dc47f18f9)))) (q (q (q (w 0x55a1ddc3f10776 0x2b0e2b889291d8a 0xfb2562c6470f59 0x37fc3d04ac79766) (w 0xae456280569593 0xcfc4b48d0680af 0x2b3624b853e8573 0x1e5a2cec59d0bd1)) (q (w 0x8f475f4ad9834e 0x17602e872c95b7 0x1cb2420c0071081 0x192c4fe4add94c2) (w 0x4e328801293fb 0x1cea2e7c4ff0b9d 0x1954276473b8c8e 0x1c96396872489db))) (q (q (w 0x29e2571c09f090d 0x1241da464d8c9a 0x1aae00286aa876b 0x3b7a269c16909a5) (w 0x19244a042b5856a 0x195e32b866c9283 0x27fa336c64f1155 0x19642e848ab88da)) (q (w 0x17ee32485fa8ba3 0x3bf232cc64f1bdd 0x191c49f46518ca2 0xc8c396832a927f) (w 0x6962cc81a493ff 0x4a53cc0291575 0x193c49d40138c3e 0x25e04b8ae28c9f))))) (q (q (q (q (w 0xed2309c6470c25 0x19544ba43b5800a 0x15e61ae85788c8f 0x351a32ac61f127d) (w 0x39ac3d2493b802a 0x20be24b882e927f 0x24124bac2331c0d 0x5cc1fd4abb90a6)) (q (w 0x5dc2a643fb857e 0x1f6c56f883a95c7 0x2b9e2e185e695cb 0xcd2222c9cf0889) (w 0x1e5a574c2470eb2 0x16dc44d41a18342 0x2bae44887a49137 0x276c3af85f512a1))) (q (q (w 0x254649482088beb 0x13dc3dd4aed952e 0x126643e85410932 0x1ba676786e90f79) (w 0x2bbe3dd80c10fd5 0x1d72579c1731241 0x308a0d7c1af037e 0x1fe20dfcc19038e)) (q (w 0x254a0e3c81b0222 0x3bdc0ac49538222 0x2403b48d791ae 0x18344f14af5800e) (w 0x1e1e3c38833103a 0x196a57bc93512a5 0x1f7440b4af9802e 0x2bee43c86d68fbb)))) (q (q (q (w 0x206a57fc0d30141 0xd1c2394b0189ee 0x2c2e15f807e960b 0x1fba588c6e50e89) (w 0x214c5f04b13819e 0xff44044b1588be 0x117c3e14b199026 0x1676126859c88bf)) (q (w 0x37923e1c9d70df5 0x2c6e29f887d07f2 0xd544dc886913d9 0x2c7e1dc850a90d3) (w 0x18d20f4c4f903d1 0x2c545b24b2780f2 0x237c78f4b298b22 0x2cb61ef879e9657))) (q (q (w 0x204c4088bd3102d 0xf2c2954b318e5a 0xd1c2ab8a9a967f 0x2d2614980fe9687) (w 0x55a5a8c1630659 0xf2c48e43a7874e 0x396444743cb8e5a 0x28fe24f8a3e923b)) (q (w 0x36a25abc1d31211 0x1e625acc68b0cd6 0x284c2224b6180ae 0x2da669b879696cb) (w 0x1f1a1a4c3490859 0x20d25b8cc27172e 0x2dd641d88271686 0x24141f7804d1789)))))) (q (q (q (q (q (w 0x1a5c2b148a19142 0x2dde0b387928d2f 0x161a5c1c07b0141 0x192c4bd4b8999aa) (w 0x17ac5b34b918f4a 0x192451387a896cf 0x25ee4bd8649958a 0x1e4c082874d15bd)) (q (w 0x1e645c8897b02f2 0x1644562474d80ae 0x17a42da83b71126 0x18c4e783f30bce) (w 0x1c7412786ff045a 0x15a429587970f52 0xc0408381cd03a6 0x15c3a6879b0b9e))) (q (q (w 0x2cfa2b4c4ff072a 0x15a439684ff020e 0x59c26487928ad3 0x1d360af8c8c8e3b) (w 0x224e68283c5149d 0x25ee21884b3090d 0x289e30186d90dd9 0x224256fc5571001)) (q (w 0xddc2294b91892e 0x2e5611087969727 0x1e5a5d2c70107c1 0x27943c94ba980e6) (w 0x2eb63ce8bab82ce 0x1e725d7cd61045d 0x15c0564bb180ae 0x2e762be8b9c815b)))) (q (q (q (w 0x1f525dac45701fd 0x15745df4bbd860e 0xe2c47146318c62 0x15325e2c59f0b46) (w 0x1f645e2862b1c5a 0x72c02b815f1182 0xd641c38ad29793 0x274a1c3c5a10672)) (q (w 0xe1c206859b093a 0x18c40e586330c56 0x168c4568a88893b 0x18cc002849d0b3e) (w 0x30b224ec1cb0c62 0x1419c83590752 0x168611988c286b3 0x2a142f385c30751))) (q (q (w 0x12643d045c3800a 0xfcc2b888e50f4a 0x6342d085c3115b 0xd642d182bd0566) (w 0x18cc5d880570e5a 0x12743188bc90396 0x18c40e58633070e 0x1e8c72887ac86b3)) (q (w 0x127602b88c0870f 0x1eb43d3857f0cb1 0x38b45f2854c8b87 0x57c544ce2f0cb3) (w 0xc9c3d487d90b86 0x1b8c3aa8769093a 0x214434c86031186 0x18c45d880570e5a))))) (q (q (q (q (w 0x8bc0ed81c48b87 0x1e5c03981a71cca 0x22122e1c0570b86 0x22446ba45f58bea) (w 0xfcc57546318ae2 0x1cb42e1840d093a 0x170c206893f00ae 0xaf4456493f8f42)) (q (w 0x1cb4206849d127e 0x22b62e1863300ae 0x1445686211509 0xd662e183590c66) (w 0x170e15681cb1709 0x1f12310c9d71185 0x20c4427883b1b2e 0x69c1ac85a4909f))) (q (q (w 0xef454245a5800a 0x1cb431048ad8786 0x37e4518462180ae 0x8e411a8c0b0cc2) (w 0x1b8c49786fb0f82 0x16445e0493f8d32 0x216403281ba9463 0x1ecc3ff8f071b9e)) (q (w 0x2ec43a186990dc6 0x2a5c494867f057a 0x1a6437185a50f2e 0x6ee1ac80570e5a) (w 0x15725e4ca310f51 0x2cda5e9cbbf0c5e 0x6b40028a2f0af2 0x2f045188d0e8af3)))) (q (q (q (w 0x2f042be8656945f 0x2ec411e82bd015a 0x28c42bc85a50f2e 0x2cdc1f98976966f) (w 0x56c0e98dce92ef 0x1aa44bb80630432 0x8f445986d90d0e 0x16943cb8bb106b2)) (q (w 0x28c42bc82bd015a 0x22b456942199792 0x195c5e446a98a96 0xc6c28b854d02be) (w 0x1cc0f3825713ae 0x4b420283a907e2 0xacc0c686a907e6 0xd8402b8a2f0432))) (q (q (w 0x2ec45e0857d0b32 0x2f4c2bc8359000a 0x216c43341e79462 0x142d342198e86) (w 0x8cc70a898284af 0x3417d8b6b127e 0x1a643718a971252 0x1e840f380570e5a)) (q (w 0x95c3cb82bd1762 0x95c6e78aec84af 0x5b212bc2bd00ae 0x15c12b815f1512) (w 0x12dc29a4257857a 0x275a12bc2570637 0x230a1b0c2331bee 0x15c5d8872d0e9a))))))) (q (q (q (q (q (q (w 0x15340af88c28af3 0x101402b872d13f6 0x95419545999206 0x16642bc851118d2) (w 0x95c5d886990dc6 0xc6c1ac80570e5a 0xd8403989d68657 0x3802195cbb10656)) (q (w 0xcac27c89d31c12 0x79c18d835904ae 0xaf405681ba83cf 0x17845af41bb83ce) (w 0x6ee0dd8535150a 0x6ec2038b5f0a69 0x2bac78487a484af 0xfcc12b82bd015a))) (q (q (w 0x79c02b872d0376 0x6ec10686208377 0xc6e06e8bf884af 0x169429a835f12d5) (w 0x6ee0dd81e700e6 0x2ec40dd82570f2d 0x6ec15e80ac8377 0x11745da40ad83ce)) (q (w 0x79e06e89f68377 0x95e00280710a59 0x69c0ed82490451 0xcae02b87d8834f) (w 0x37b21b0ccf50f2d 0x35a2296cc630356 0x18f22bcc5750396 0x136a2ccc3270b9a)))) (q (q (q (w 0x384c2a645a58e1e 0x38c46f345a78a9e 0x17360e988bf1162 0x1af4718851b0ab1) (w 0x8dc11d8661030a 0x17360e98ddb0b9a 0x2e2c62385df1435 0x9c5fc45e186ba)) (q (w 0x18866238c4b173e 0x1e2354c3bb067d 0x214c230413d827a 0x4f603c813d1372) (w 0x2a32230c4b70aa1 0x30443345618ac2 0x1aa61ae86a88d7b 0x1e52387cac10862))) (q (q (w 0xb322b4c7a30ad2 0x8944be474d944a 0x2f2461cc4706ba 0x1e8205eca151606) (w 0x18c05d80cf114a 0x25de59f881c927f 0xa2637a87650511 0x241a3b2c1d11bd1)) (q (w 0x281426149439286 0x38ac50244c39a66 0x2e6a4c1ce170a1e 0x275e32288590ea2) (w 0x153a4fbca4b11c5 0x22426f43d787ae 0x15c438f810b111e 0x68c12685769437))))) (q (q (q (q (w 0x87c4bf45778b2a 0x14161fe8504944b 0x169a517c49f154d 0xdfc2a84a3182f2) (w 0x108c06483d886ff 0x292e44a8a3887b3 0x25f2544c28f1245 0x37f254bc3f100a6)) (q (w 0x5c5dc4aa78b22 0x2bb60d48b7895d7 0x15ca59bc3bf10f1 0x2cfe527859107ca) (w 0x285418f8ce505a1 0x252a5b5c057066a 0x252e2c88a4f1c6a 0x223c28482db10e1))) (q (q (w 0x3c7216dc3230e5a 0x4cc36a4b9b82f2 0x88c3cb4133826a 0x88e3028a00826b) (w 0x15c12782d312fd 0x2f0619d8868976b 0x331a450c35d1141 0x6a46974a139426)) (q (w 0x2f4e2ab86ca9793 0x23f2146c3c30519 0x1a3a192c909064a 0x23da1e1c4f309ea) (w 0x9942e644f383a6 0x1abc3a8826704be 0x173634c864509e6 0x1ef2317c62f0f55)))) (q (q (q (w 0x127c41d48f78c96 0x11dc23c84210f76 0x2f5e0028ca488ef 0x38ba2a2c5450f3d) (w 0x1cb228bc5171432 0x9844d146498c92 0x19246d74bd984d2 0x2f6e02e8ac48c93)) (q (w 0x19263ab86490a76 0x1cb402b864b0fd9 0xb846e886ce8c97 0x632170c19904ce) (w 0xb141648a151a42 0x157c29d872d02f2 0xb4416989808d9f 0x1f9a169c72d00ae))) (q (q (w 0x1f1c3f585cf13f2 0x63418a8983040e 0xb4c07a82c705c2 0xbcc29d864900ae) (w 0x1e6c148872d0662 0x2b143968bef0d9e 0x157421287a6840f 0x1cb402b80f50bd6)) (q (w 0x3d6106853b040e 0x2b12103c40d13ed 0x2f6c19a40f581ea 0x3d607a853b0e5a) (w 0xfb2169c0c10f65 0xb0439642e1881a 0x3d41288253031a 0x55a07acac50e5a)))))) (q (q (q (q (q (w 0x102c1a6433196b2 0x1d5a205c5a30702 0x8dc4cf40f581ea 0x192621088fa8b47) (w 0x2f619a80bd1d59 0x2984367ce630a0d 0x56a47dc335058e 0xb2447b80c1122a)) (q (w 0x8a40c78ac502be 0x1e5c127822d00c6 0x192e325872d01ea 0xcd416386cf15b9) (w 0x93c56280570c96 0x192e07a87970e5a 0x93c325805d11f5 0x1cb407a879700ae))) (q (q (w 0x2982325c757158a 0x192c562833503f2 0x3d43cb872d049e 0x3d402e853a81eb) (w 0x233202ecac50eae 0x1d442d68a3b0c6e 0x3d602e83950c8a 0x2ac0a08ce71839)) (q (w 0x7e60c581190622 0x7e43ec892b1e3d 0x88c40941f982be 0x1742c489588a77) (w 0x600083488c97 0x82e02e806d0415 0x1ba21a4c59d0f2d 0x1b3e0af8a6f1242)))) (q (q (q (w 0x257236dc05d0db5 0x174645472d80ba 0x1741a188368eaf 0x216602e885891ef) (w 0x10443cb48fb80c6 0x108430288cc8823 0xbec171491580ba 0x16fc3c442e38222)) (q (w 0xf622dfc05d09fa 0xeb440943d98216 0x24ae57e83dc875b 0x1bca44dc1651135) (w 0x29c2379c3a50a2a 0x17453a8267042a 0x10d621a87aa842b 0xcb22aec5eb0ab9))) (q (q (w 0x174193432d80ba 0x9fe2f5827e864f 0x21f2220c5eb0881 0x17429f487d80ba) (w 0x189e02e86268a7f 0x188a314c05d0c51 0x174312462380ba 0x10c621887aa8c4b)) (q (w 0x10fa21dc5eb0875 0x17ac221443f8bd6 0x10e621c87aa8887 0x174a2ebc05d0bad) (w 0x17431d45d380ba 0x190602e86408c77 0x18f22eac05d0ba9 0x1742a0463d80ba))))) (q (q (q (q (w 0x18d62f586348a83 0x176230cc5eb0c31 0x17443045d980ba 0x181e02e860690c3) (w 0x161a4aec5eb1405 0x174438458780ba 0x21de02e887690e3 0x1d9a4fbc05d14b5)) (q (w 0x17ac590476780ba 0x1e3602e878c93f3 0x21ea301c05d0c05 0x17434c487b80ba) (w 0x1e2e02e878a8d33 0x15c2442c05d1109 0x174322457180ba 0x280e02e8a3a8c8b))) (q (q (w 0x223a446c05d1119 0x174227488f80ba 0x28ee2f58b6e889f 0x352a52dc5eb169d) (w 0x1743c74a6f8bd6 0x29c62f58b4a8f1f 0x22420d8c5eb0361 0x17ac5bf489180ba)) (q (w 0x2b762f58c60958b 0x2d8a445c05d1115 0x17ac2724afd8bd6 0x226602e889889cb) (w 0x3362466c05d1199 0x1743974b218bd6 0x149e02e85268e5f 0x186a5a5c5eb1b19)))) (q (q (q (w 0x1743c4461b8bd6 0x238602e88e08f13 0x16a25a7c05d17d1 0x17447645a980ba) (w 0x1bee02e86fa91db 0x23f247cc05d11f1 0x17448048fd80ba 0x242602e89089203)) (q (w 0x3aca269c05d09a5 0x1744994b5980ba 0x19562f586549267 0x255a256c5eb0959) (w 0x17ac578495780ba 0x256602e895895e3 0x26ea5b1c05d17e9 0x17ac4b649bb8bd6))) (q (q (w 0x44e02e811292db 0x25e22a1c5eb0a85 0x17ac115497980ba 0x23762f588dc8457) (w 0x26c240ac5eb1029 0x17402d49b18bd6 0x212e02e884a80b7 0x146a03cc0790f55)) (q (w 0x174402451b80ba 0x1f7e02e87de900b 0x1fca0aac5eb02a9 0x17ac13a47f38bd6) (w 0x159e02e856684eb 0x1cf2140c05d0501 0x1744ce473d80ba 0x26662f58998933b)))))))) (q (q (q (q (q (q (q (w 0x271a05cc5eb0171 0x17ac6c549c780ba 0xbe602e82f896df 0x294a53ac05d14e9) (w 0x1741a14a5380ba 0x5c602e81708687 0x278a2d9c05d0b65 0x17456649e380ba)) (q (w 0x180602e8600959b 0x12624c8c05d1321 0x17ac411449980ba 0x2dfe2f58bc29047) (w 0x3b424edc05d13b5 0x17ac54e4bc38bd6 0x2d9602e8b64953b 0x24725c4c05d1711))) (q (q (w 0x17ac1e5491d80ba 0x2d4602e8b508797 0x14223e1c05d0f85 0x174346450980ba) (w 0x2c7602e8b1c8d1b 0x2c6a54fc05d153d 0x4f43d54b1b80ba 0x168602e85a0827b)) (q (w 0x2d5a594c5eb1651 0x1744bb4b5780ba 0x273602e89cc92ef 0x17d2513c05d144d) (w 0x213a2fac5eb00ba 0x1742cc484f8bd6 0x1c3e38787aa8b33 0x281a3d5c97b0f55)))) (q (q (q (w 0x174144497b8bd6 0x1742f586308513 0x275e02e89d68c63 0xa5a503c05d1435) (w 0x1745c842978bd6 0x284e02e8a129437 0xc92146c5eb0519 0x174279432580ba)) (q (w 0x173602e85cc89e7 0x2b0a2f5c5eb0ce9 0x291c220405d80ba 0x291e2ab8d7c8ceb) (w 0x2b0e408880d1012 0x260205ec24f0179 0x180c3bc4981830e 0x13fc4a785709723))) (q (q (w 0x2f6e6ac8624929f 0x13fc18085a905c9 0x13c72f4107820e 0x16a65af8aa485cb) (w 0x2f7632285571be5 0x36ec2d74bdf903e 0x2f86322875113c6 0x2f9641984971075)) (q (w 0x2fa60e685b517c1 0x93c6978c2112fd 0x18f25f5c00500ae 0x204445482fb0bda) (w 0x16bc2ab8adf17d6 0x180c32287790ea2 0x18cc0f281e10b8e 0x7f40e685b517d2))))) (q (q (q (q (w 0x17b62da81cd17be 0x288a454c9991519 0x8bc61b85dd0566 0x15740d487231c86) (w 0x12e0fe81e10096 0x5224ccc6af0d31 0x87c5534be98156 0x28942ba4bed98de)) (q (w 0x2fbe302887e944b 0x31646ca86250fe9 0x1a643c586c910da 0x2fc45f7880697e3) (w 0x15f42ee8d2f031e 0x171c0258bed144a 0x7f40f085ed0aba 0x1fe44f187fc8097))) (q (q (w 0x2ce059814897df 0x99c5f8c0cf0545 0x2fee25c854a97eb 0x1e7430987210c81) (w 0x1c864b786030ef2 0x2fee3908bfb059d 0x152c24789590f59 0x2bc0af89571b7a)) (q (w 0x18cc5fd81470292 0x1d442d8857111ca 0x2b944124bfb8c8a 0x36f42a5848f12b2) (w 0xa4c0af82e512ae 0x16c45fd8335057e 0x191438f88e50ea2 0x16542ee8c370ae2)))) (q (q (q (w 0x6bc2ba8ca50afa 0x15740e685b5084a 0x11402780050bda 0x29240ef82eb0c66) (w 0x12c2e385c9078a 0x15c0bd459583fa 0x171c2ca8a49167a 0xac40fe85c9067a)) (q (w 0x15742ca8a63186e 0xac60fe85c70bda 0x15c31985b50e41 0x298c61b82b30562) (w 0x12c0fe85c70b2a 0x522158c55d0bda 0x298c61b82b10526 0xbac52485c70b2a))) (q (q (w 0x7f402780450096 0x2cf2022c5ed0aba 0x1892025c54b01fa 0x278c41d42b18c0a) (w 0x1e2c43682b1104a 0x2fb431981cd0b6a 0x15740f18a250afa 0x1140f285c70bda)) (q (w 0x173c3e5404583fa 0x278c3e645959012 0x1a522eec4ff0b9f 0x19043c186e30fb2) (w 0x2fbc2ca8c690bba 0xa44524829305ca 0x7940f08cff186e 0x114736862f03fa)))))) (q (q (q (q (q (w 0x13622cac5b5039a 0x173a2f6c8b71d46 0x17b438c877916c6 0x34bc2b68d790832) (w 0x93c15f8bb50bba 0x16d45f7859517d6 0x187431785c7039a 0xb9414785c9067a)) (q (w 0xa440f28a490526 0x7f40f08cff186e 0x24222b6c0451cda 0x1ff43e883011b6a) (w 0xa4414982e50ada 0x7840e68cff186e 0x18bc0fe81e51492 0x2022172c0451cda))) (q (q (w 0xc065f789e30dda 0x8cc18086030db1 0x171c1728aa714c2 0x114736862f03fa) (w 0xc022b6c5b5039a 0x1a646a886e30466 0x16d42b68beb0366 0xacc0f28005039a)) (q (w 0x39b40f0859d186e 0x171c17285c9078a 0xc06022862f03fa 0x354417d8233064d) (w 0x2fb45f581b3101a 0x1b8c3a885af0aaa 0xc043fe86990c8a 0xb942ce8c370566)))) (q (q (q (w 0x17242e38005078a 0x39b431781e503c2 0x7f40e685b5008a 0x231c4678644808b) (w 0x309c3ea41e18682 0x19143488897171e 0x30dc5f481f90d32 0xd041e68a490b3a)) (q (w 0xbac177800b00c6 0x2a141b4846d03c2 0x8844bf857d0672 0x18cc73681e307da) (w 0xebc203852303ca 0x7f42e4833d077e 0x72c20541e1808a 0x25fc0f2863303c2))) (q (q (w 0x78c1df83ed0442 0x1142e484070a46 0x248c5b841cb83fa 0x309c0ad87cf0176) (w 0x248c2a587ec83c3 0x138405d848f092e 0xb96210847914ba 0x1f3c30284ff0c75)) (q (w 0x1a2c493871105ca 0x78673681e10d12 0xb9605d89231d21 0x18ec23b804b12dd) (w 0x1a2434589270e22 0x231c30282e502b6 0x30dc5f481f903c2 0x230c5f6875d0f5a))))) (q (q (q (q (w 0xbb42ae81cb0abe 0xbbc3198e6d05d6 0xd0403182210016 0xfb454281e503c6) (w 0xefc1e68523075e 0x29242e4833d080e 0x12e02281fd0b6a 0x20020e5c8990fa9)) (q (w 0x12c2e341e19132 0xcd4428404b83fa 0x5e43c041e38466 0x7f62bf8bd483cb) (w 0x264a110c7150ae1 0x100409d42e580c6 0x204475887e48277 0xf1613388708603))) (q (q (w 0x572270c2670d19 0xce4254452380d6 0x15b60bc87b08953 0x181436a8b1f0c79) (w 0x16761108bce8b2b 0x43c0ac803b0ff5 0x161c1b683c30cb6 0x167406480cd11d6)) (q (w 0x171e2b8871f1252 0x2b8a2e4c15f0c85 0x350a2e7c1771a82 0x173c60385190812) (w 0x19642e245cf82ee 0x144403c45c582ee 0x17b652d88a88bbb 0x2c8a30ec72f0f49)))) (q (q (q (w 0x33c447463b964a 0x1b560ee8df48cb3 0x19a2376c19911f9 0x76c28346698472) (w 0x23942a04187830e 0x205c421832d0dc2 0x1b860e48ea683b7 0x1c6614f8deb0539)) (q (w 0x193a390cb0b1181 0x854300475d892e 0x1f3e52d8d428f07 0x2f3a45bc4e10f35) (w 0x20ca2d2c4210b4a 0xd42461c7d102ca 0x115c21d43518842 0x233e579818c918f))) (q (q (w 0x29ea21dc4590875 0x2a92475c3f3149e 0x93612682491796 0x15c24c9ce531085) (w 0x13fc46d49cb9396 0xc9a524c80d0f96 0x205a193c6990dc6 0xf8c5b3453b8a76)) (q (w 0x31a44f343e39612 0x2a1627f89a693cf 0x2b324eccb9113b1 0x2f72473c69511ce) (w 0x125c2e84aa78b6e 0x205606e881495cb 0x3c7a585c30f0669 0x110a58fc7d91736))))))) (q (q (q (q (q (q (w 0xeba221ce6d0c66 0x23ea457cbc1115e 0x15c05d879d16ee 0x4b42a848fb81b2) (w 0xfc2591c15f1182 0x44438d48fb91f6 0x1e8c3cd82090e37 0x1b64108832c964b)) (q (w 0x155c42c86030b66 0x1e9c1d28b251cda 0x1e7420c838f0016 0x2ddc3ce4b2580ae) (w 0x2f0c1cb870e96c7 0x15c5b18b250552 0x14d406c88fb07de 0x1c3e05d809908fa))) (q (q (w 0x15c592c6fb0f39 0x1e6c38d886696e3 0x1e8c5b882f305e2 0x8b411982310556) (w 0x2c1d2805300a2 0x1e5c04c847d0a6a 0x15c06c8b630e1e 0x2ec20c88fb071e)) (q (w 0x11f429a80991146 0x2b2423a405391f6 0x2b43d0878b0e22 0x26420c80bb01c2) (w 0x15c206ac0d500a6 0x14442d340e192a2 0x15c19588c10a6b 0x1440a1470f82be)))) (q (q (q (w 0x153424e471b808e 0x1c3c6098cad02be 0x1c3c22180e08e1f 0x35404c80530ad6) (w 0x18c1f844438176 0x1c3c05d886790b2 0x35422183a50ad6 0x272a029c0530132)) (q (w 0x1e841a080d58832 0x14e02984810176 0x8401484eb07e1 0x110e029809901ce) (w 0x1a7c4078a1b102d 0x31a43fb469f8c06 0xa4299470f93ce 0xcf402980e70042))) (q (q (w 0x110e04c8443087a 0x14ce3d28e5b0a81 0x1e8a451c099135d 0x5cc0a148fb92f2) (w 0x35c03f886692a3 0x120404c80bb0016 0x66415048678886 0x1e6434c86c9135f)) (q (w 0x1e5c62589e78f4e 0x2ec43380051822 0x10d42ae848100a6 0x279c3cb44358886) (w 0x16b40f786a690cf 0x10d6275843483df 0x17840388a971be9 0x3052275c55d1896))))) (q (q (q (q (w 0x13ac0da8071152e 0x9c5698973185e 0x12044fc833d00a6 0x13ae21a844308fa) (w 0x16b60388a970461 0x50c38d804107e1 0x136c10a8cc293cf 0x279c4d688c302ba)) (q (w 0x576104815f0f32 0x1c7c0ae80490a3d 0x16b43cb85711252 0x116422e84190176) (w 0x10d423e848113f2 0x576029844309d6 0xea4104ca870015 0x27e419e809902ba))) (q (q (w 0x110c21a847d0902 0xea404c820882bb 0x11f424089f9067a 0x279a104c4350886) (w 0x8560af8f15023a 0x25bc4e383f315a5 0x136c07889e689b7 0x37c10a888f0202)) (q (w 0x11640ae8209000a 0x2ec4fc833d08ba 0x120423e80530132 0xa820aec443086a) (w 0x57473642099b66 0x85621a80bb01c2 0x1ea426dc5cd0f35 0x37d4057869a89d7)))) (q (q (q (w 0x1c46088a970e36 0x2bc2758796815f 0x22bc21a88c11e2a 0x110c240815d0862) (w 0x57c04c800501be 0x2be02982150f32 0x8563cd812b0f45 0x2bc27885710e3e)) (q (w 0x57473684350832 0x2c010897c815f 0x110c05784350902 0xe8c1f740218132) (w 0x110c24088a312fa 0xc641f540af8042 0xea20aec42f025a 0x219a18cc3eb0eee))) (q (q (w 0xc6420283a90eda 0x2ec057888302ba 0x120423e80530132 0x1542057c0210886) (w 0x5760bc8a311422 0x110c05784810d55 0xfae078854c8633 0x11f418c812d08b2)) (q (w 0x1406f80210886 0xc6604c8053015e 0xfbc2048bb707d5 0x37c18c80711822) (w 0x120401080af000a 0x264029844308fa 0x14e21f862e8043 0x30543cb4099887a)))))) (q (q (q (w 0xc3c1fd89f2815f 0x30540ee89068633 0x8400280571582 0x12cc45343eb80e2) (w 0x5cc4a143fb88fe 0x1c41fd83ea880b 0xd5425e848287d7 0x44430043fb8de6)) (q (w 0x200408887828813 0x201a21ac7ef106a 0x99c164880312b6 0x10d43cc81990546) (w 0x15c3c5873f0cd6 0x9440248c52886b 0x241c10081410296 0x10f60b9833501de))) (q (q (w 0x9f421a855b1af1 0x381421e427d80ae 0x1407380df0b9e 0x2c44a8443580ae) (w 0xd5413e833f08ca 0x15c18c84830682 0x1441fd80bb1582 0xfac3cb80470742)) (w 0x39c010843501be 0x13ec057000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(9,1035928528602734689),(16,14161666199),(26,53330273779741),(34,15906488491),(37,1941675),(41,986405980367118482),(43,1581239),(45,1117019163707097185),(46,102265050628118),(48,4888573282713417055802934101655691),(60,995415378846400626),(61,117659959230615),(62,93469628833838),(63,15033630753),(64,10552798666438186573843),(72,25994783138088232987738118),(75,118761685672083),(76,117661972979858),(77,132503030833198),(81,1080957378587271217),(86,136903090692231),(87,8486322022506594091054),(89,66498779238556251163148428),(91,534854175943384603354314457224),(92,296761785104262134830914751935056557793395),(94,1085473625619161248),(106,116004315774998),(112,119859249938454),(113,13577312604388663763017),(114,1657386792259280973),(116,14631256091),(122,517967839324946511),(131,14021083914119762370589),(137,9150666050926625734753),(138,1085468127255675049),(139,27202970889757340920266758),(141,1040449725517127703),(147,8523382168583667310797),(148,119857237680263),(149,1558296054712647739),(150,123709286916303),(151,119859250946183),(153,14020070494798304485403),(154,97317987409966),(156,7121240444704224657556),(157,34155733450810477121011761),(158,8892371096552592826482),(159,121508719665298),(170,75264487744115471537471603),(171,157232310468630),(172,157232310468622),(173,157232310435854),(174,8302007726701180100761),(176,927827295346475041),(182,105563586494497),(183,53332220059677),(184,50029926785038),(193,74961665795207331362258976),(194,222104838832168),(195,8486344547104082747565),(201,31131758528153741401669642),(202,13208413748962376736809),(208,100616656707630),(210,1121523315976364201),(211,8892172917275381571719),(215,8892371075109162901638),(216,569508639874179046496250413171),(221,7859263322892843270280),(223,1040455770481967273),(226,131954281685164),(227,981897980947316763),(228,13422895238),(229,8486204898674880069660),(237,614085966415537242426405421088),(240,8486340006663701348390),(241,1080967275399749679),(242,1013416029835419671),(243,968389382498607239),(244,616566985831266862540575596744),(247,7342474935136872320375198801018886),(250,1414190210337841178),(252,6899897531866815741985),(253,9150666047630171045977),(254,13208413755560453529638),(257,1121528813870252205),(258,66498447071048940483936394),(259,1085491219147391136),(260,11438017253673466716182),(261,43433863675930),(266,1558365330320621650),(267,34759827421229969580310534),(268,409863304178302998),(272,343),(273,66528171925564),(277,981902925864427635),(289,4132304886632685076520),(294,9187564043225642967215),(298,10469515297),(299,8486434621845811880075),(300,1035933475129811008),(311,34456378341592113233592338),(314,9187564043225643245683),(317,7600743172038122463310),(318,594276508489063049492648050827),(319,819754100241612915),(320,238048629882912),(324,297140067983800868063471370289),(326,9187559534127987933299),(331,8523409193480435769459),(343,1008919579114192929),(344,206716307136616),(346,14020606473185700462652),(347,11585483122077887742002),(348,8892344074404670046384),(357,16711516313),(358,75264192533143952200892568),(359,136352328237208),(361,837753097467387927),(364,6491138615640113003696900110884896),(365,292766415063351318),(368,1085491219147604110),(369,1414180315135959090),(370,113812741693455),(380,175926223003677),(384,886434588447329560670866243631),(388,864776896872423488),(394,106115557032093),(396,58337570698430879232106642),(397,968387731620216967),(398,569519219266552935536223912070),(399,614076597019353569527541760152),(402,19647221496230696597069850),(403,4362567728),(404,1504245711217672239),(405,12282200097),(406,175926222913568),(407,9150593984536695742522),(408,4243016879569929191446),(409,1121528813870080169),(411,220457719136328),(417,63228026216527),(420,1121528812326428718),(422,74962293182698311858643142),(424,6937391256114866212516770131591240),(425,30830781564451929039388678),(428,963884132261617799),(432,96767157788718),(447,8302030243050049241230),(451,13651707627107141738546),(456,27506161805062804009533446),(459,127007620407462),(462,12175256457150223441930),(465,8302021239699354034383),(467,3394610782210772647958),(469,1008926176184057889),(470,886437612163876186140134916160),(471,1085484072322023622),(474,7896138809287613046923),(475,8597218666330316988586),(477,113813212414094),(481,1747449987975569480),(482,63225878470678),(485,65894058092310014569480218),(487,1085466478122434606),(491,1085491219214500000),(492,104584702257691367991533587),(493,1504246261309063238),(494,1504246261309063182),(495,1504246261309030414),(496,1504245711217672206),(497,75264524642109967228846195),(507,1837530776011939919),(513,3542153209056389070920),(514,132504104444057),(516,50031738667022),(517,74962293196215708481609896),(519,104580127140965141401460814),(520,69520835506151446360932398),(523,1080987070435565772),(525,225331384349031170059056332806),(526,972895731307700371),(530,9187564043226314096814),(534,846853145309220564801958363154),(536,118211795902578),(538,62569364518943888329818251),(539,8523382168583599734931),(540,118211661160562),(541,995415378779332723),(543,963886882650996851),(544,981901281160478835),(546,100953792421997814362005518),(551,940870701837821535947617566792),(552,160950038792278780000107315206),(553,28110329535413350150782982),(559,9187559539076595622088),(560,1121520016703488160),(563,465519862336850895076083253388),(567,106114751733806),(569,1540279456911474758),(570,1540279456911474710),(571,846825948315481241548315213846),(572,1540278906820018198),(588,106393515591103980252037152),(590,15033884705),(593,837765747488931879),(594,981890282352754721),(596,1117015867454496920),(598,74962256293718162583183475),(609,1085491219952566425),(610,10552519497145680920598),(611,123709622419609),(613,1117015867454570701),(617,53332421566489),(620,1558296054712647754),(621,102262165135407),(622,1558296054712582170),(623,1558295504352788506),(624,517946396431999002),(625,5050916748232006472816148891484312),(626,121510196109427),(627,544751652661609759083395711116),(629,131953878032431),(630,15200626076826045120544),(633,32439284416559),(636,75264524637605818181296335),(642,508960089508675613),(643,8486322025807343861928),(644,4362567712),(645,29017651170518961222123548),(649,66196547657538609962229900),(650,121510733349021),(651,9187564039927443488925),(653,463901001343385614),(654,123160135155868),(657,1288072925882269703),(658,12987052816778924777545),(659,3579082725447983906838),(660,34760011924705551143452694),(661,1558296054712623130),(662,9150666051479267565703),(663,4464621023177971605563),(664,1013430326641827997),(665,1585390228767113248),(666,8302021235297884545177),(669,9150666030031340830780),(670,544988887400505424),(671,1585320401323098144),(672,1585320401323032608),(673,569516195771272647961903939699),(674,1504315530608689199),(686,1859699),(688,8486475169637500330190),(691,12986944727088460570656),(692,119857237057595),(693,117657945956491),(694,8301998709604642725911),(696,428),(699,8892371099300633370793),(700,1117024664487215270),(707,53332488683552),(711,297139463225581012236298698758),(714,7707615265637301317279372867502108),(715,1121523315976560841),(716,114859759302076631939031100),(718,517963990832963606),(720,11878801440),(721,2292058378761886241077369967296518),(722,34760011924706101771321366),(723,1013430876330262681),(724,9187577559523090161868),(729,6577274922),(735,63779258458189),(736,4169455110749015408692),(737,8597025012095827361942),(738,1121520016166494365),(739,299616249703454173364455268384),(740,869290945887281185),(742,62126366842927),(743,1013428127551463581),(744,4464621025927824416800),(745,1657386792527921232),(746,1657386792527921200),(747,1657386792527724592),(748,1657386792259289136),(750,8302030246898272804978),(752,72846304045475188767637681),(757,127006881923187),(758,569518312498405754068289568883),(762,8486484122404553154610),(764,819740904289173527),(765,15200986399433267314768),(766,28110587807869520008265734),(767,968374537145081902),(768,1745010702),(769,413),(771,1693419988063027285),(774,131956428611680),(776,4362469408),(777,66528171884636),(778,96768768565387),(780,136355884990579),(781,1103500118286458995),(782,123151476981792),(784,69823804979453883109982376),(785,1693419988130267224),(786,206716307144808),(787,206716307144792),(788,206716307046488),(791,1794162),(792,554663031952743786333545431062),(794,14631256179),(797,1085497268072366281),(798,208914994790460),(799,8855419053355559501905),(800,208914457788476),(801,869290946088640665),(802,424),(803,508960090113040416),(804,34759975013195857113907229),(805,66528037503049),(806,4243043903368260222998),(807,66528037625944),(808,13577884568688165396528),(809,66524815949856),(810,1080990362527227992),(811,4169432579004432777248),(812,47832447057946),(813,213856219643910),(814,8486466158039661658246),(815,218254266155014),(816,213308745809960),(817,34456525915544702910005266),(818,222652312666118),(819,224851335921670),(820,487304290122605574295806762269036482232358),(821,3449143),(822,544997684231667760),(823,106114617417881),(824,3547451),(825,1080969475564830861),(826,72543851193611650849718387),(831,3514649),(832,3547417),(833,238050106335270),(834,1013430876934668495),(835,3383583),(838,32438948847642),(839,213310893555784),(840,3547423),(841,216057524879400),(842,175926223011872),(843,7261360160768925175141195976376392),(844,432),(845,106114953126063),(846,3186983),(847,74961665822190993291051040),(848,162179173138438),(849,3350823),(850,3186987),(851,17531121683048928624328710),(852,8523364152535823220878),(853,936862535235518603),(855,3547439),(857,1666430276203339874),(858,3186995),(859,17531416866987303042629638),(860,34456525915544701768908806),(861,168780672630856),(862,10551947470167238508569),(863,3383607),(865,173177443942432),(866,157785757507622),(868,3547447),(869,1630365194092503119),(870,3416379),(871,8264929570074625835041),(872,123158188490785),(874,932341891634405515),(875,65289927079803932852248712),(877,1441214007528095791),(879,1630427864644411439),(880,66801010747491558844711046),(881,3547457),(882,3187015),(883,3099395317538511470598),(884,123155772538913),(885,27506272503542194532073478),(886,463901001410535466),(887,1288077325875019802),(888,224306009833544),(889,8080619774019407945867),(890,1842034374364004401),(893,35738154827808),(895,3481935),(896,3514703),(897,8486326530506415587471),(898,931027632500442595834974445600),(899,3187027),(902,3383639),(903,105565599793213),(904,3449175),(905,932341341542989970),(906,3514711),(908,93702598165046504173453352),(910,1121520016836534305),(911,3514715),(912,15033868321),(913,1044962122311065775),(914,74961887183172657987985472),(916,1121501872613761180),(918,7600896313664087523350),(919,53332488618016),(920,64685206127272410331078795),(922,1040455772025577647),(925,1693419988063019033),(926,517964540790104090),(927,3449191),(928,11585073225236054728730),(929,175926223003680),(934,5050894457754516731096352951566487),(935,3416427),(936,3481963),(937,53332421574688),(939,43433863675926),(940,103915594293390),(941,4243142982560062373914),(942,544997684231807063),(943,3416435),(944,3449203),(945,972895727079022663),(946,36574323040877372347080744),(947,48384350666807),(949,8892267494516890919078),(950,1040449725315760270),(951,2454453841690544221455374980022290),(954,53332421509152),(957,534855082268526168386226962446),(958,1121523314097250473),(959,1040455773166362759),(960,10200997911),(962,15827824379233628250182),(963,8855446081557708406826),(964,7785513052),(965,420),(966,3357699279667998572614),(967,4243215057748501389391),(968,103915929821352),(981,968391028141899890),(984,117659959230487),(988,8486186851289478258711),(993,1080959572443103264),(996,1842002485707882502),(999,68010121102125112002609267),(1001,96722330575308749361905696),(1004,12886179873),(1006,1117015865776078881),(1007,50583642456090),(1008,986407080079843475),(1012,100952906816085069752877070),(1017,1117005965138223182),(1021,12765664862997775466522),(1026,130872677099357080977145878),(1034,8043748803868984664179),(1041,916145150349553544317935140914),(1046,132503030800430),(1047,4464634536726975143968),(1052,6937153602761000305435512970862614),(1056,8486470650642897944723),(1059,7932924208295196278922),(1061,4685689757393953241241532473016346),(1063,846825948315760485068392259672),(1064,131954280636463),(1065,14832836817),(1066,113813011112078),(1067,968358042658816138),(1068,2147663886),(1069,2629919),(1070,9150621011627119288416),(1071,9150621011629736509529),(1072,292760366205812750),(1073,247725469443735566),(1074,9150666047626010296409),(1076,8892299034010014261387),(1077,8121114712),(1078,3449209),(1079,72846488431799447537066016),(1080,3691397142),(1081,1008908577555570715),(1082,14630215707),(1083,47832447205401),(1084,119311441690777),(1085,8121122904),(1086,1585320401054597152),(1087,8121122920),(1088,1035947773545725979),(1090,416),(1091,827042477460455760500823244872),(1092,123624987840968476690931730),(1093,69823804902845404135481366),(1094,32438948806682),(1095,2147696662),(1096,53332220182560),(1097,1121528813870227632),(1098,1504253408134668358),(1099,3481959),(1100,63228831383590),(1101,508960089576005661),(1102,1117024664621293736),(1103,9150666051479267770566),(1104,1040450275608494287),(1106,1040449725315334286),(1107,977397681265098894),(1108,569518312498405754068088193139),(1109,103371201177185291808202822),(1110,121509928083591),(1112,11142297321521979711530),(1113,1441214007527989280),(1114,436897546729029661),(1115,837732756300881946),(1116,19646963250823611354791942),(1117,7584153680),(1118,3357676757270472687630),(1119,1360119526280519694),(1120,15033958433),(1122,113812808974422),(1123,981904030141407347),(1124,9150670554527931392200),(1125,9150670554527931400392),(1126,63779392733266),(1127,7121253956603356618905),(1128,8486466158038588162219),(1129,118211527385238),(1130,72846340956976084891861126),(1131,10552519497145680920590),(1132,1288082823433101326),(1133,66528171753532),(1134,7785363769252576936051),(1135,106114416181401),(1136,32989308665882),(1137,1085491219751624864),(1138,3514721),(1139,36573585126071831024336928),(1140,1085491219751575712),(1141,9187519003380407468113),(1142,32989308665903),(1143,7583957040),(1144,120407060603014),(1145,102814874558598),(1146,508942495980576800),(1147,8855419003328787046479),(1148,63228831416362),(1149,119850727112726),(1150,26391433527334),(1151,614086269606646240061766762648),(1152,463901001410535438),(1153,1013431426891784399),(1154,1040449725382910154),(1155,12953419929),(1156,32989308600346),(1157,1035933474257379361),(1158,3481903),(1159,409863304178425888),(1160,4464630028177733287968),(1161,2629943),(1162,544998783407841367),(1163,792727003308638254),(1164,3247018808627060539418),(1165,2547999),(1166,100061396860954),(1167,544997681681260576),(1168,869290946961080477),(1169,1040432131183337622),(1170,9150593984536427307062),(1171,3416445),(1172,3514655),(1173,6774550139004043850762386988482574),(1174,247725469443760142),(1175,508942496047685664),(1176,842267148361449518),(1177,517946946456313882),(1178,3416411),(1179,34760011924706101771681818),(1180,93469629595694),(1181,289712425718690018831466881034),(1182,96768768434215),(1183,1040445317067235343),(1184,7785554012),(1185,1085473623807074457),(1186,68009899709672679297040544),(1187,1013423729370775712),(1188,846820508149126327687409426454),(1189,75264524642109967967109296),(1190,1040432130981970062),(1191,50033080901658),(1193,1558295504352829499),(1194,864793938631483456),(1195,12987624840456080990240),(1196,8121024600),(1197,13208413754460270542886),(1198,1121523865061326963),(1199,1008926173768187931),(1200,932347939015483531),(1201,1044962122311065646),(1202,9150670557827942449320),(1203,1035930179346415643),(1204,132505715417264),(1205,8855446081008020537486),(1206,846820507706404471567714803734),(1207,123159933321309),(1208,8892371093803075444872),(1209,131956429463761),(1210,96218407903247),(1211,8265069139327850340378),(1212,50031738748950),(1213,950359589014364275),(1214,981898531508961418),(1215,132506721845420),(1216,16174678185),(1217,1121528813467689120),(1218,74962293214230106118422696),(1219,9150670554525783654568),(1220,8080646800016091431062),(1221,75264118786712700137881800),(1222,986406530055766216),(1223,3039543),(1224,48384350666774),(1225,1117015867520909405),(1226,12081045675),(1227,132503232192558),(1228,303),(1229,8486321992267138031667),(1230,91282385720947998554710030),(1231,17833685210871661313736710),(1232,1918659564040838266886),(1233,1918673076490464280582),(1234,1693419988130209817),(1235,12765664863547799822362),(1236,132504104607790),(1237,1360119526213337102),(1238,119859250954267),(1239,1396172513025056790),(1240,569518312461471699435135221875),(1241,1666398390298755122),(1242,837765749099577482),(1243,103916399558813),(1244,132505379938511),(1245,8302016736099458162803),(1246,9187564043773855203488),(1247,13208332681418425950255),(1248,103367400792108542871592982),(1249,7933045819780329840787),(1250,96218677321870),(1252,1540297598853333017),(1253,47834259308566),(1254,62126769430560),(1255,1504252308690165774),(1256,1013430327178813600),(1257,1085491220020134095),(1258,131945757810735),(1259,7674777839162485899286),(1260,7584055356),(1261,63779392602162),(1262,8486470663288824971407),(1263,1288072927291588630),(1264,202317723467824),(1265,59379735453738),(1266,132506251927705),(1268,118211594215559),(1269,995413729243398294),(1270,1085485721589465289),(1271,131954281717937),(1272,9150670557827942711496),(1274,123709622509772),(1275,29319845736440270149648410),(1276,8043753311868605218931),(1277,136904298930380),(1278,1585320401255989280),(1279,1441187618913386528),(1280,7785553980),(1281,50583642456143),(1282,123709890977992),(1283,50032745381907),(1284,34456636623030742931537938),(1285,1040445325121503367),(1286,1085491219147604166),(1287,8486326530506415587462),(1289,50033148420166),(1290,106115020226720),(1291,58337054090517623562469515),(1292,132506252378321),(1294,123709555318944),(1295,9150598488137598763160),(1296,123709823721632),(1297,74962256293718160435437736),(1298,72846340961487379489980587),(1299,4362559536),(1300,12765664862997775507482),(1301,136905573990569),(1302,856720401243530424248489656346),(1303,12618117929805699014681),(1304,1013430876330533017),(1305,995409880751382726),(1306,1360189345201700878),(1307,932338592495231022),(1308,1837521980254511180),(1309,136903225057395),(1310,53332421525578),(1311,1020135437826175645975857856537),(1312,1121520016703504534),(1313,8892344074404871397580),(1314,175926222782493),(1315,13355960679953819361322),(1316,65893541421349664530628668),(1317,1010260020941895359852878356550),(1318,199019188731978),(1319,1121528813870252208),(1320,132506722214096),(1321,463919145969901590),(1322,1040449725517127830),(1323,13651108585133172252722),(1324,114363102093451),(1325,981902930294153331),(1326,12618090910408166268998),(1327,8523413676186657964167),(1328,16711688364),(1329,1085494518957400233),(1330,12987052816778052313120),(1331,72542633514826559015665803),(1332,1080969476370210984),(1333,3408064),(1334,1080983769819512859),(1335,9187519000082476769395),(1336,9187460451637516640371),(1337,8486322025807008301102),(1338,517946396431958042),(1339,1085494515534741673),(1340,126458401448087),(1341,131956429406289),(1342,72844680538322124993282214),(1343,62128917176368),(1344,1035951067315855456),(1345,1657386790648553519),(1346,12765664862997775097882),(1348,1040432131384664214),(1349,1950088878576943126),(1350,8486475169637500305608),(1351,29319735037954828017942534),(1352,8486466158589753508040),(1353,75264635363109005894017224),(1354,1121520017039089872),(1355,981898531509198990),(1356,130307229155533),(1357,13208413754460270772294),(1358,1103501769634365555),(1359,50031738748942),(1360,8560329705974331457736),(1361,1040455772629491847),(1362,1121530463808970968),(1363,63229502742570),(1364,1035945575932190859),(1365,1558296054712582203),(1366,127005875298350),(1367,123709354016928),(1368,891425031574052344718489616454),(1369,75264118786712700272099528),(1370,170430141227058),(1371,544755279439118144216222564490),(1372,131955691233486),(1373,8523391176882903441610),(1374,1085473625149415592),(1375,98416425255046),(1376,1040450275608510671),(1377,896338109720951423425948680234),(1378,75264487744112722489966707),(1379,1085495067505451150),(1381,132504104632497),(1382,12987052816778924843040),(1383,10551947485560401297437),(1384,8523377664984039940300),(1385,981899081869263046),(1386,132506722107596),(1387,224854490456104),(1388,100616522227758),(1389,8855274860648692310059),(1390,569508639874179046496250486899),(1391,1035930176594927674),(1392,4206317070394803175430),(1393,1013430876934512797),(1394,4464621025927757307936),(1395,1085481873164337325),(1396,869290946961080462),(1397,2878011856362208878602),(1398,8523238035801190350995),(1399,981884784526180375),(1400,111834788980404120722473010),(1401,869290946961055897),(1402,13825630351),(1403,1878051077896134715),(1404,1751939288917991434),(1405,64987289796530653948436616),(1406,1121523865396904051),(1407,64987511238522682488291475),(1408,981897974974750798),(1409,1085473625619144864),(1410,12618036865563303231567),(1411,30830486416546749686562822),(1412,75264524642109967228846280),(1413,869297544232173725),(1414,13208386727914704134223),(1415,190221619183645),(1416,2957639),(1417,1035927976699158551),(1418,1085495068377948360),(1419,1008927826593300680),(1420,8855365002463449587776),(1421,15054128484548048707616),(1422,208914994831452),(1423,1013424279059136545),(1424,8121131123),(1425,972894081637679137),(1426,105557143191584),(1427,995415378846400698),(1428,9187564043225978699891),(1429,869289297358061601),(1430,1504315530608689166),(1431,118207567044679),(1432,911198831170329078187952701488),(1433,1711434386572714076),(1434,127008761258150),(1435,1067472423128490137),(1436,968358042658750598),(1437,118207768879242),(1438,1085491220020101280),(1439,75264524642109966758838415),(1440,1441214007528087593),(1441,108203325485551235315195983),(1442,132506990280785),(1443,1711431636585504828),(1444,7969808679346279465096),(1445,1080930438875078768),(1446,1085491220020125856),(1447,409871001766641678),(1448,175926222913565),(1449,132506654998729),(1450,118761684885527),(1451,32989308641306),(1452,113648177709826069249294394),(1453,8560329705972183711912),(1454,9187564032779745624237),(1455,136903762043084),(1456,1581110),(1457,12886147105),(1458,8486484176278274039822),(1459,1121528812863561843),(1460,128104447197230),(1461,74960522052049213142040728),(1462,59485386977857125768675234441385836614),(1463,134704335847539),(1465,17531343052985563827470346),(1466,7261716725888061932480330596040783),(1467,10201079841),(1468,842273746773524627),(1469,1612416766616059942),(1470,10403111055),(1471,981904029939548275),(1472,842273747645841542),(1473,529901812135089093925043077267),(1474,842273747646120104),(1475,136901479989416),(1476,981870487184015392),(1477,1044962122311327951),(1478,8486479672687237652682),(1481,230281330858954635311359008774),(1482,97318255845422),(1483,1288077325875019790),(1484,120409073868934),(1485,1013424279059439769),(1486,1612416773058781282),(1487,819750800968704143),(1488,121510599155912),(1489,127006881923177),(1490,1932087675817869326),(1491,9187564043225576104141),(1492,113809051148334),(1493,1085491215791038497),(1494,1085491218140602401),(1495,74962293209700666021634190),(1496,1499200),(1497,132506722107595),(1499,121510196502728),(1500,2877899250978160459782),(1501,26297014475871911690756106),(1502,1035913683047817277),(1503,1040455772629557383),(1504,1085485721589457035),(1506,74961998034796980729086112),(1507,1040449725315375251),(1508,1040432131049119883),(1510,100067437764751),(1511,12618090910408166268950),(1512,12322934001327489499150),(1513,13355960685452182904911),(1514,1612351895497400358),(1515,8523413693231168536715),(1516,34758646685478119228637190),(1517,13873037007708346065012),(1518,63229167198250),(1519,8486430078658799058986),(1520,8486484121854327513130),(1521,1121528813870399686),(1522,9150593986729276547159),(1523,106115557187752),(1524,66497856869814173953056908),(1525,8892366577556916633739),(1526,9187564043226314039467),(1528,1396163716932059174),(1529,1013428126947156118),(1530,11437499287489785290790),(1531,968387732626915470),(1532,968387729405624455),(1534,224854087524358),(1535,175926222954528),(1536,1747432393037717551),(1538,222657211752454),(1539,123709890822301),(1540,1013428677374443677),(1542,1819489987075645487),(1543,1085463729074946190),(1544,932356186829086859),(1546,8486322025257252274310),(1547,896312544523829383),(1549,614086269680446730454357508248),(1551,28723388481),(1552,1049465169229701254),(1559,972895730300936330),(1566,8523413684433464967302),(1571,1040455773166624934),(1573,69823804979453883109982342),(1574,968382784086392978),(1577,8855446083207043825806),(1580,1396179110363324454),(1581,977399330801049742),(1585,127008760782983),(1589,8486511180284925698087),(1590,132505044328590),(1591,1121528813870399654),(1594,1013428677307007133),(1595,121510666264714),(1596,1049465171377447046),(1598,1035947225669755014),(1599,1666395641519857714),(1601,13824811023),(1609,1008908581582143515),(1611,12987016787981905813536),(1613,927847080649941007),(1614,56826413423925238221193362),(1616,8080646800015084404883),(1618,8523413693231168536710),(1619,109412682375302),(1620,11745444009),(1621,127008760193063),(1623,65289410570967669760229511),(1624,102815948431406),(1629,1085495068646342832),(1635,1504252308690165830),(1637,8301958174457740894356),(1639,9187519004480523329683),(1645,8302016736649549185180),(1646,56826413423925238221193367),(1647,1035927977571672118),(1648,842269348727054478),(1649,58337570675922776699854991),(1650,103916399616169),(1653,1013429776415981724),(1654,123705796304985),(1656,1040455770549117063),(1657,127558852501670),(1662,128106460790951),(1663,12483682473),(1665,132506655137993),(1667,1085491220020134100),(1671,16108036313),(1672,1630362445313171503),(1673,1121523315976298665),(1674,65894353330339971014918343),(1677,9150422813659485626426),(1678,9150548930945954291766),(1679,118761685573767),(1681,8486466127797655748697),(1683,1121528814205788361),(1687,96768768655499),(1690,1085491219280551951),(1691,128104850071694),(1692,981898531710288010),(1694,8855364996965891448886),(1695,837769596718465051),(1697,1013428127618662560),(1698,927841582420713487),(1700,66498447197157976790245524),(1702,1441218405574549536),(1710,8523413690482456576143),(1712,74962293209700666021634215),(1714,96768432914478),(1716,9150666051479267508390),(1717,74961702814824861019668632),(1726,1630356947285434410),(1727,981870491076845706),(1732,16643956851),(1736,14630494237),(1737,18438258805648117498970122),(1738,1116992770998689846),(1743,6899906541816393212058),(1747,8080516174183870578843),(1748,1396179110363324438),(1752,126447528566823),(1753,126456051392551),(1758,1008926177123631179),(1762,11544101013),(1766,102265051111451),(1771,170430141227046),(1774,1013431426757140633),(1776,222657614946376),(1778,224306882388040),(1782,74962256293718159898493070),(1786,932341891634380939),(1788,213858971246598),(1794,106115556941977),(1798,106114751783065),(1799,792729753094307879),(1800,213858702778378),(1803,1121528813467697312),(1806,1693419988130340967),(1807,891425031574052344718489354278),(1809,2029376059480614297610),(1810,767614100285683728870908674075),(1811,9150670554526656102568),(1816,222654258888719),(1817,1918673077040220094479),(1819,1842015682263474191),(1823,837766299459616934),(1824,13872496536165609562177),(1825,127008761110697),(1827,1010267275345448851108805279782),(1829,10551947481162623344672),(1834,932341891634348167),(1835,96768164479022),(1836,12214525975),(1837,14630527069),(1838,96768433111086),(1840,27203745788116975902408719),(1841,1121528813870096557),(1843,1288129559388676128),(1846,1532018),(1848,106114953125934),(1851,83568722632727),(1852,1040432130646196270),(1856,14315218390085811142728),(1864,981902378725490711),(1870,12482994203),(1874,13825851407),(1875,8154420235271450837128),(1876,131955220652110),(1878,132506721951920),(1880,13208386727914703872047),(1882,10469777441),(1888,927843781712404495),(1889,1040450275608486038),(1898,614090803336724210853124243608),(1900,1080949679992873053),(1901,72846488427326089379152024),(1910,1288149344155074582),(1913,132506654875817),(1914,72846304009446391815987376),(1917,6936745975222539288715),(1922,14020606479782770327612),(1930,15033663521),(1931,8117553800061904306330),(1932,1085491220087267537),(1935,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc0588e050281 0xe84023827d1782 0x37c0b9843500a2 0x3cc02b800501ce) (w 0x11e02b800501be 0x1e5a058cc830c01 0x285c48340f3844e 0x15c00280df02e6)) (q (w 0x9f64cc899c844f 0x1406f80ef044d 0x2c43cb40ef80ae 0x40405d8600844f) (w 0x383411643eb81de 0x1e5c64183ea87f7 0x124027804707f6 0x15c00280df01de))) (q (q (w 0x2b9a024c857008f 0x26144b240ef84a2 0xfee0bb8a1c87d7 0x632062c0c50541) (w 0x261a21aca1519fe 0x2e4c076443d9302 0xf7a221c3b301d6 0x11ec63e447d9256)) (q (w 0x10d6490843488ff 0x22844828b370bcd 0x2b040108ec28903 0x2e9c2adcb5f0a3f) (w 0x1c6e55d851e8b5b 0x1a44196897502b5 0x18c43047778dc6 0x147c25788a68f07)))) (q (q (q (w 0x11ec68a44af86ba 0x19c087815888f7 0x219e2ae8e6c90af 0x1a521a9c03f06a5) (w 0x202a441c15710b6 0x1d8c2fb43cb8796 0x216c19647638ac6 0x14442a9485b82b2)) (q (w 0x228e4c689ea9143 0x1fb2453c5fd08e9 0x1d9c3d048af8ea6 0x10da461c34106ba) (w 0x1d0c401492b81b6 0x13dc4fb49519026 0x194a4bac80f101a 0x22924c0c84d13aa))) (q (q (w 0x2c1a4c2c7a10176 0x125401b810b002e 0x167442c888f1396 0xdbc311498d8842) (w 0x18a22b1c5850ac6 0x225437345858afe 0x2d3c26c84df006e 0x108424d84930722)) (q (w 0x215c70883c28723 0x22442c3892907f2 0xdbc50949998ae2 0x55a29bc5370786) (w 0x105a48dc29f1236 0x105e1f4848313ea 0x12b24cec4b91181 0x1e5a4e3c51f097e))))) (q (q (q (q (w 0x1b8c34a49239246 0x1d2e3a5858c93ab 0xf564c883d51121 0x11f24f3c5111461) (w 0x11f61f985710e02 0x5d463a8ddd0b4d 0x200c536833093d7 0x251e1a089468663)) (q (w 0x27ce343872713f9 0x204c0b58a118dde 0x27cc0ab4a178fe2 0x1c44c087969437) (w 0x229452a84390016 0x11e0048046950f 0x385a2b6c0570ad9 0xb1446745178a2e))) (q (q (w 0x6be0d781b4919f 0x7e20dac5cb0ca1 0x15c18f41f98012 0x147c5bf8a54863f) (w 0x2aee1ab86aa8ca3 0x1c8c69785df07d9 0x1bca391c1a900e2 0x7400c87a101aa)) (q (w 0x19946238b350f2a 0x26ac606818f0206 0x1abc0198063117e 0x12546f0401d8d32) (w 0x27fc3978891181a 0x23143d283f31182 0x741f882e107da 0x2d5c36c826304d6)))) (q (q (q (w 0x1e7417d860311da 0x1c8c3cb855f00ae 0x1e6c1d2862f0aba 0x23040ad401d8c66) (w 0x18c02b8a0d04c7 0x2942135c5711252 0x9ac1f283690702 0x6c405d802109de)) (q (w 0x11b4554865d00e2 0x18bc1d28009000a 0x9ae5d687d88363 0x2ec56e47239182) (w 0x15c4494872302b6 0x15c004806300e2 0x1f4a4ffc01d0c5e 0x223a3e9c48f10fa))) (q (q (w 0x1a541844aa99926 0x1a6437180570e5e 0x1f4c24380bb1552 0x15c434c88e50dc6) (w 0x1b4402b870f085e 0xfcc4dc842f0de6 0x27b402b82e107da 0xe9400e81b10f42)) (q (w 0x1ea200ec63313fe 0x740d8c79d125e 0x2c92184c0570e1e 0xc243cb86150466) (w 0x15c3ec80570e1e 0x1c40d887968613 0x15c387832b003a 0xfb41f988ee8363)))))) (q (q (q (q (q (w 0x1f4e02b86d190a2 0x37b40d281dd14cd 0x69602b894d0352 0x24220e2c0570389) (w 0x63c0e581e10206 0x7340ee81c51a5e 0x19cc6fa41c58682 0x6940e28055138a)) (q (w 0x157402b83a51822 0x1f0c40940558c5e 0xe9402a87970fa6 0x15c387832b003a) (w 0x197202ac3090362 0x1e920d2c3a5000a 0x10bc3428ac50226 0x23740d481a508fe))) (q (q (w 0x215437985150042 0xe9400280711822 0x6c602a801d0c5e 0x1bcc19c8355082d) (w 0x842a141c5874a 0x7163178005038a 0x15ac05d89eb04c5 0x15c40318add1252)) (q (w 0x15c00481c5034a 0x22742b941c58c5e 0x72e1ab859707d2 0x1e5a0f0c0631469) (w 0x23740c781e10da2 0x1abc0e586f30042 0x157472187a90d32 0x1e5c3178057074a)))) (q (q (q (w 0x7402a81b1038a 0x24cc3f2401d8c66 0x305202ac6fb0fee 0xe943b68005009e) (w 0x76a027c01d00e2 0x13c44298afd11b6 0x10bc37984ef0e1e 0x26e42ef8beb1182)) (q (w 0x18bc1f683f310aa 0x13c60a81dd04ae 0x141d2876d003a 0x314a0d8c23300e2) (w 0x17620e2c071074a 0x219442f85d70b82 0x1c84397887d089a 0x1a6c15f87a50506))) (q (q (w 0x1d542b888e50466 0x27844a841cb8c06 0x11fc56281cb1646 0x1d540e284ef085e) (w 0x6c434c86030dc6 0xfcc42a8c11000a 0x1db412b862f07da 0x1c41d2804f003a)) (q (w 0x10bc27741b18466 0xfb442a8a05025a 0x6ca0e2c3a500e2 0x7140d88d2f0382) (w 0xe943b68005009e 0x6ea027c01d00e2 0x226c3f641b18392 0x1520ddc7e30f8e))))) (q (q (q (q (w 0x47c08087d90e1e 0x8cc00e862f024a 0x1bbc0dd40558c2a 0x15c439789291db2) (w 0x223c3d88a310f4a 0x169c78f41bb8f42 0x1a6c0dd815f0e42 0x13a430a8055049e)) (q (w 0x74080811f024a 0xe9403883ed07e6 0x2642774055809e 0xfb4004897318a6) (w 0x13c1d28071023f 0x1ec406a41bb80aa 0x6ec5028a3109de 0x154608834110aa))) (q (q (w 0x13c3d08071074a 0x33f44bf40d5803a 0x93c69786d5038b 0xe94608801d01aa) (w 0x7160e28d2e81ab 0x1b241968dd70fc9 0x33c49241c98dc6 0x1e8438b847308f2)) (q (w 0x106422b82750392 0x15d4030818f0de6 0x71411985df144a 0x743d08c110682) (w 0xfb44dc862f0aba 0x1442a804f0cba 0x15406a82e11182 0x1b52030c071074a)))) (q (q (q (w 0x3c5a030c0610492 0x33c4e540d590a6 0x10640e5c7990393 0x1840dd8a0509de) (w 0xd0402787a100aa 0xe940388c1110aa 0xd040e5404f803a 0x106421787a107e2)) (q (w 0xe9400e850d09de 0x15409683ec80ab 0xe9408f4055874a 0x1ea431984da80c3) (w 0x13c00e87970f32 0x2ec3978aa8823f 0x694552869e8377 0x1c3c0dd88a30f42))) (q (q (w 0x2304278851508ca 0x101c1f9885500aa 0xfb44dc80d50c66 0x1eb20ddc3a5023e) (w 0x15f430187690562 0x10bc0d2857504ea 0x6bc2ae81bb09de 0xfb44dc862f01aa)) (q (w 0x741d28005023e 0x266c56f411f809e 0x1d846c485f113b6 0x316c4dc878b158a) (w 0xfb4319876d085e 0x7431783a510aa 0xac40c141bb8832 0xcbc0af817304ce))))))) (q (q (q (q (q (q (w 0x1ec423981b1124a 0x180c4e587150ed2 0x15f43d084190ae2 0x6bc06a857504ea) (w 0x6ec0308099034a 0x13c00480050042 0x15741f68633023e 0xe9442a83f10682)) (q (w 0x8602a801d0c5e 0x1bcc2788f150c39 0xfcc02a802109de 0x861d2885507da) (w 0x1e9424b822108e5 0x230403f82c90f5a 0x15620c83410f42 0x1860af80b71e3d))) (q (q (w 0x4fc52881e304f9 0x15407f863309de 0xe0c03088a100fe 0xda463c8c7d0676) (w 0x13c3cb83a507ca 0x24073815f00c6 0x156010801d000a 0xe341f9853d0f49)) (q (w 0x167c0a384f10a2a 0x241c16287ad062e 0xebc46087a10592 0x10403f8f150a26) (w 0x1541d2815f0042 0xc5407b814080c3 0x14c379402f805e 0xe1435540538012)))) (q (q (q (w 0x144c029802f00c2 0x13c460807f1e2a 0x1540af80210082 0x171422e8c1a805f) (w 0x2d8c277814315c6 0x1041d285350a22 0x156017815f0042 0x28c4481850f1735)) (q (w 0xbc02a87d91e3e 0x28144818aba805f 0x115c21f4055809e 0x154277862f0a9a) (w 0xe5a02ac3a50012 0xd5c1f482c5173e 0x1fc78a851300a6 0xe9401780551182))) (q (q (w 0x84020804f003a 0x38140a3402f82be 0x145443484ea80a7 0x3c54319851300a6) (w 0x13c3cb88c100fe 0xbc0af80210082 0x2c7a020c01d0f32 0x14e28889030a1e)) (q (w 0x14c27783a30a9d 0xe940af802f0082 0x10672c8858805f 0x36cc0f040558f42) (w 0x157462586990d5e 0x1e5c00e80050c66 0x1863178021009e 0x84020c0630081))))) (q (q (q (q (w 0x7403087a1005e 0xbe06788588043 0x18bc3cb88b70f31 0x840928101003a) (w 0x9a4151401d809e 0x181c13486e68043 0x2cbc4ad404f853e 0x1cc5fc40618c9e)) (q (w 0xe540f78d7c8133 0x2f5444b864481ab 0x189c2f7829e81cf 0x75c16c845081ef) (w 0x29d454f86d90d92 0x47e30886030d32 0x20dc08f82f70a11 0x200c53683310196))) (q (q (w 0xbfc0fa8640823f 0x2040078116827f 0x114a040c03701da 0x21f41bb800f09ea) (w 0x239407680eb0a7e 0x246c01b86c70cfe 0x3040b4892d053e 0x3c08784428287)) (q (w 0x55c46c853f10fa 0x19fc49488e501da 0x27da007c0c102d2 0x9c408784f50bde) (w 0x19ec35a865b066e 0x20c22a80a50cf2 0x3b4075837b0022 0x1ae2008c28702d2)))) (q (q (q (w 0x5427a8375009e 0x236429f887d021e 0x1a04343873302ae 0xa8414380110cfa) (w 0x1dc436389a50c52 0x5a40608143001e 0x57c4a1400f8956 0x231c050401180fe)) (q (w 0x20e278873c809f 0x1cf2052c5b713c5 0x5440a78bcf0a72 0xd1c5d2857081d7) (w 0x50e44985a881db 0x1b0c3a04147852a 0x8a40c7829c8307 0x1b1c36982e7039a))) (q (q (w 0x320c42c41a584ce 0x1ac1a583e0835f 0xdbc32d83c28363 0x13541ed83dd002e) (w 0x184a0ddc8570216 0x12842c341cb89ee 0x3a044cc41db8d1e 0x15c449488571c22)) (q (w 0xbdc0db824283bb 0x1a54329829d05ea 0x6b41b1857a83c3 0x78e3378eb4835b) (w 0x201a0f7c1690f89 0x24145e241f590d6 0x12dc58a8ba104a6 0x238c5a683d7096a)))))) (q (q (q (q (q (w 0x193c3d34221881a 0xc3c4908e3e8453 0x70618a824b0382 0x177414b866d0f4d) (w 0x332c6a18d4907e6 0x1ea416082930f5a 0x8cc125824f031a 0x57c49081c1066a)) (q (w 0x90e03f8f1f0b9e 0x1f3a131ca8b0d31 0x177460385190a22 0x1fc78f85cf02be) (w 0x16240cb835284e3 0x22c1ef83dd0c9e 0x1e7c3d4829f0542 0x1c044ac80c10c02))) (q (q (w 0x11b434c86c90ae2 0x12dc1f987ad1906 0x15342a78b4d091e 0x3c7c03f85cf04e2) (w 0x57c3c982430f2e 0x2a121c0570f32 0x1242444047808e 0xdf41c486d70cea)) (q (w 0x173c4f28c070bba 0x12e42a685110aa2 0x57c30185fa8093 0x15442a683f309e2) (w 0x90c25c87a902be 0x90c581890684e3 0x884593427582be 0x9c42a88f1904ea)))) (q (q (q (w 0x90c25c815f0a9a 0x18405d82a084e3 0x5943eb40618332 0x34c0234275907e) (w 0x34e15f8242808f 0x9c478a80470485 0x9f67028f14808f 0x241c09782011615)) (q (w 0x2bec65389c2825f 0x274162818d00b2 0x52c021812f0016 0x3c54121815f028a) (w 0x3c5470280d304e2 0x3c52021c24304e2 0x9f4121412f91e2 0x262419f429784e2))) (q (q (w 0x21e407f802d003e 0x4bc06b890700b2 0x10c14b81450296 0x9c478a824302be) (w 0x12f406b8cae805b 0xcd409c89068087 0x1454021812f04fa 0x9c478a824302be)) (q (w 0xe0c245412f805a 0xb140184139897a 0x4e602382430272 0x90c138827d0669) (w 0x1c6c114414b82be 0x8a443580788453 0x1eb40a58abd0f52 0xb2424784bd1742))))) (q (q (q (q (w 0x11c09c80ff058a 0xb4069824302be 0x29ec47740ff825e 0x193c3ef88348273) (w 0x122c247810109e2 0x123420c80d706be 0xd7c2458ba10e36 0x1eb409c804301ae)) (q (w 0x9440a082c90f52 0xc5c09782330402 0x3c54016815f120e 0xcd412180ff04e2) (w 0x57c78a8907062e 0x52a016c2710486 0x3c52021c0d31596 0xb2412140118022))) (q (q (w 0x90c06b804681ff 0x35e72d8214808f 0x1844628a7b0a89 0x1e2c38086c90e7e) (w 0x1eb423685710d32 0x1e6424583410f52 0x3e402380ff00ae 0x63457987970086)) (q (w 0x34c121802d058a 0x2304016c2711e2a 0x57c2a888c08087 0x242c41e4047805a) (w 0x11c016899c80c3 0x8c2023c02d16c6 0x1532069c22f132a 0x14440af80f98972)))) (q (q (q (w 0x3fe0168b630086 0x1f62097c02d0fb1 0x147a07fc02d01fe 0x296c6034139891e) (w 0x27d463a854d00f2 0x52e016879c8283 0x12e40af8a1d0829 0x1e42a6421591a6)) (q (w 0x1e6c10a80bb078a 0x279425c80ff02be 0x8560168b630fb2 0x1e6c6638af70df9) (w 0x122c24383410832 0x12e410a879901b2 0xb45b187a30f3e 0xb446083f301fe))) (q (q (w 0x2d8c4f587d881b3 0x10c06c802d01ff 0x1814311402d808e 0x3662cc8624808f) (w 0x287409786330281 0x57c5bb84b90aa2 0xb60a58043005a 0x1422021c1411a85)) (q (w 0x2d543ef412f85f6 0x128c1514141911e 0x1a6442c86c900c6 0x856085888e8297) (w 0x5600a80171131 0x8a601e803f0b65 0x1f4440688b51065 0x32423888888487)))))))) (q (q (q (q (q (q (q (w 0x69e0d3879684a3 0x20ea138c77d0f2d 0xf5442c427d979e 0x7be0f78842852f) (w 0x2063778081172d 0x1e5a16cc2330659 0x21b431442e78a5a 0xc260888a1a85ff)) (q (w 0xbfe2be82ff0d15 0x19ac38880f708e9 0x171c3c240f790da 0xecc4534315983e) (w 0x1c541b68017006e 0x264444788590b0e 0x167431888330ae2 0xd4437283c2802f))) (q (q (w 0x224438a8a5d06da 0x224218bc5710b0e 0x167441c433194f6 0xd466078796866f) (w 0x19c0ac803f01d9 0x22541fc8b05042e 0x33434887110dfe 0x1e2c32285871122)) (q (w 0xd4e1a38a530d32 0xd560a5818f17ad 0xe9a1abc8731065 0x3dc13e4363820a) (w 0x390c511427d8e22 0xdbe24b831486db 0x61a1bac0cf12f1 0x2c4c4c641878492)))) (q (q (q (w 0x225410b4249906a 0x325c1a3806b1396 0x180c39381fb104a 0x125424b85710e02) (w 0xdde42c888f006e 0xdee40f86471089 0x11c41288a4b192d 0x7ec1bb882507fa)) (q (w 0x15c438086030e4e 0x13b410b4251892e 0xe0e200889086ef 0x154a1c2c3430fd5) (w 0x272c247814d0106 0x15c438a815f14ba 0x123c2ce40838842 0xe5e3778a2c871b))) (q (q (w 0x2e5a144c289144d 0x4bc3cd43a38d8a 0xe9e33383f6874b 0xece10e8adb0435) (w 0x34a1eac59b180d 0x13721ebc1a91512 0xf5a1edc72f07a6 0x223c0ac80bb00c6)) (q (w 0x7721efc5711252 0x159c40387e314ca 0x7820eec57111ca 0x13dc1ed41e184ce) (w 0xf6e2b8892902b2 0x280a0eec1dd0ffd 0x201c56685250ede 0x42c2b384f713fa))))) (q (q (q (q (w 0x1e621f0c3570222 0x18c1eb85cb03c2 0x1eb43ce87970176 0x1a6410586d90d92) (w 0x4443018979153e 0x212a0f0c7230f36 0x396421543f78176 0x281c22480030e12)) (q (w 0xf5c1ca89530a56 0x2ec031806b0f2e 0x4444bc8a9f1c96 0x24d449488570f36) (w 0x1c8c0f08a6b0ae2 0xbec0c141e18f46 0xbec1fb82188307 0x303430843d78222))) (q (q (w 0x4e43d043f79c62 0xfe64f58d1a8273 0x1e5a0f0c1e10f3d 0x2b4a1ebc90f07ae) (w 0xcbc4fe44179466 0x1e0c4da442b8ffe 0x10fe3b587310466 0x1e72221c0bb1511)) (q (w 0x17921ebc79b07ae 0x15f44dc83af077e 0x18a425988790466 0x1b8c43687b3065a) (w 0x5bc399872b001e 0x21ba007c48f13fa 0x10345218a0d077e 0x201c3f1800f0ffe)))) (q (q (q (w 0x2952007c48f0fee 0x18c45e84191676 0xfbc25483a1071e 0xd7428f8ad1120a) (w 0x295405d821882df 0x8660b789b90862 0x3bd4031823310b5 0x44410c840d095e)) (q (w 0xfcc08d85268433 0x25d40b784f70832 0x44428f848f101e 0x2ecc17f86bc8237) (w 0x103425c8a0d0f26 0x8643f288170236 0xd7409e848f001e 0xf5c0f086350a3e))) (q (q (w 0x39040de8662801f 0x21b4182832d156a 0x42c30786e30d92 0x20bc399872b11ce) (w 0xcbc21584f71422 0x46e40387a10ffe 0x274c1df848f10dd 0x103420b8a0d15a6)) (q (w 0x26b43878882827b 0x28fc3868a2e82df 0xd040b789e50f66 0x33c08d840d027a) (w 0x18d43fb88070fc6 0x46e1eb87a103c2 0xf5c3d083750f31 0x3e3d1800f0236)))))) (q (q (q (q (q (w 0x3a08dc3410859 0xf7c3cb400f8e46 0x904711413d939a 0x25e417b82f50072) (w 0x23844468611153e 0x4443fa884d04ce 0x78600787a882df 0x3a9210cc24108a1)) (q (w 0x1e6c0888a9f07be 0xbd408f87f085eb 0xbdc10c411f801e 0x8663cc85090ca6) (w 0x47c54f806700d6 0x3c17a879b02de 0x3e60ba80f8823f 0x44408f81830fcd))) (q (q (w 0x47e3d182f50f36 0x5be247851f065d 0x3c3d481110279 0x174209ec7a30f36) (w 0x1eb43d28ae50272 0x246a09cc11f03c2 0x1e6425c82670f02 0x1d6c3cc41758a3e)) (q (w 0x1e6c08881750f42 0x1e8c09c813d023e 0x1c7c4a9879e823f 0xb43d084210ae2) (w 0x4e63d1811f0f36 0x2d8a0bac8c1023d 0xbde195818393d6 0x4e608f81750272)))) (q (q (q (w 0x1e846d4898f070d 0x1e6c3cc8267005a 0x1e8409c8799019e 0x1e8208fc11f005a) (w 0x25e403180cf095e 0x47c3ce4139953e 0x5d617a87a2823f 0x21c438c80cb0d41)) (q (w 0x8fc1208a071412 0x194c34a891f072a 0x1b2437188070fc6 0xbd634c869110ae) (w 0x2a7c03582190f59 0x1a64348885705ea 0x7840ba87a30f3e 0x17420bac11f0abe))) (q (q (w 0x2a1a0f0c7ed124a 0xc244b580bb00e6 0x20fc28f835d091e 0x285a039c9810f2e) (w 0x20fc03987a103f6 0x4f40ba811f001e 0x25e2039c79b0222 0x47e3fa8a9f127e)) (q (w 0x147c24785d10f49 0x1e841ba81e08433 0x5d4039811f0432 0x1e62039c79b027a) (w 0x5d43cd80730272 0x1ce3ce87a3027a 0x2d0448487651401 0x4443cf82fb0d96))))) (q (q (q (q (w 0x29ac3a786990dc6 0x1e6c3d487ad0abe 0x1ca007c7a3001e 0x3c03980ff1182) (w 0x140c2a0400f8f3a 0xf410e407387ea 0x33c326403d833e 0x3de06780f6823f)) (q (w 0x398208fc11f0f8d 0xf143cd413984d2 0x5d63878508827b 0x201a0f0c7350f2d) (w 0x86630186d90e86 0xf1217ac9cd1005 0x23041d242ff819e 0x1bc42508b1a860b))) (q (q (w 0x1c62184c07314ca 0x1a8c3128c590372 0x99c30284f30612 0x19ac5d887e50373) (w 0x180c39387690f16 0x157c3fb88171012 0xc164608305101e 0x2a0b7c16f10d5)) (q (w 0xdd65df801d1256 0xc143d6812f02dd 0x21e4169888a825f 0x49e093851f06ba) (w 0x4be3ce88c1025d 0x5be30186d905f1 0x4be097862f001d 0x672169c0cb02b5)))) (q (q (q (w 0x1c2c34e80010db6 0x8fc12086f50cc2 0x1c5430186d9064e 0x38dc44740018ae2) (w 0x32c3e4419d90b2 0xb7c151423f833a 0x4bc28881748483 0x2f243cb4175801e)) (q (w 0x2ec0ad8d350016 0x1f84683842f090e 0x152438242df8a96 0x8cc5a682df091e) (w 0x1b642ae81ad0c22 0x15c449486030ed2 0x34d45d78796835b 0x11c459642df80c6))) (q (q (w 0x176c2ef82df10b2 0x1c04247854b07e6 0x2a842be89590ae2 0x340c0ba81ad0f42) (w 0x3c097855d0432 0x1e5c3a182f482eb 0x180c36c817506da 0x3c3178bb10aba)) (q (w 0x3b0411e821a82eb 0x74c19241ad9006 0x1abc0d683b3029e 0x390c6b441ad8d32) (w 0x1e5c0d68219831e 0x26aa0d6c55d06da 0x6b464d87f70432 0xdb434c87970d5e))))))) (q (q (q (q (q (q (w 0x18bc0ba855d0e46 0x110c21f4175801e 0x298c0d480fd05aa 0x153c4e9855d06ea) (w 0x10340078d03140a 0x11a0d4c175025e 0x1da42478ad50afa 0xe7c03a82e0808f)) (q (w 0x11c3d64075803a 0x10340d480750c06 0x2efc6818a0513a6 0x3c09781750aba) (w 0x23d43cd40479762 0x15741b687970f52 0x2a0a023cbb1008e 0xcac288854f07e6))) (q (q (w 0x1d540af87230f52 0xdb43cb8bb10c06 0x4bc2ae80470e46 0x11e007862f001e) (w 0x216444781390ff1 0x1d609883c510e2 0x1e82098c70f0d29 0x1d4067878101f2)) (q (w 0x1b6409885110f32 0x4bc00784d10c06 0x1e74007862f008e 0x1ecc340808081f3) (w 0x33c4f287730d16 0x1c3c183862701ee 0x49c48886050f42 0x10342ae84d1100e)))) (q (q (q (w 0x28144e98799091e 0x4bc07c800f1a06 0x244c34a4081808e 0x246207bc781053e) (w 0xfa408f83410206 0x131c25c839f0f42 0x123c206870f01ee 0x274c3cc808104ce)) (q (w 0x3e40078d03140a 0x193207bc047025e 0x20407b89e50f02 0x206023812f0f32) (w 0x200a07bc0470f31 0x1c3c0b788070446 0xfe40fa41038f2a 0x3e425687a1025e))) (q (q (w 0xb6c04081030aba 0x12b43d080f7019e 0x18bc07c855d0102 0x4f2040c79d001e) (w 0xb407bc7a1019e 0x204023879901f3 0x1ea417d80008207 0x97c01687a10f3e)) (q (w 0x21c43358dd70f36 0x33c268855f0f16 0x1e843cc81030e46 0x11c0078081005a) (w 0x4bc04087d90306 0x25dc41940018f3a 0x11e5f08bde801f 0x562040ce0f0f2d))))) (q (q (q (q (w 0x4441ed410380ce 0x16ba08fc5710e3e 0x1efa093c1d103e6 0x36a2097c7d513ca) (w 0x12e43d041318f02 0x1ed44f287ca8273 0x5be0dd8c96827b 0x20f20bac9b907dd)) (q (w 0x374009412f825e 0x6b648e87a08353 0x5620ddc05b1085 0x232417041d19252) (w 0x50210cc40d18da 0x50627b8753091e 0x180c36c8d4d07ed 0xb7e031815885b7))) (q (q (w 0xe4217ac3a50f39 0xd1c1ec89c1019a 0x1c5438089290f1e 0xbd217cc5710e3e) (w 0x270441d43059182 0xbec2ca43259092 0x124c44089c10ffa 0x71c4a483250936)) (q (w 0x5ac0b187a1029a 0x15c438a86030ef2 0x54423e414d805a 0xf643c78083089a) (w 0x20941a3873d1382 0x24a43d088491076 0xb42b8871f0e2a 0xc9e00087a68107)))) (q (q (q (w 0x1e8419382f90f45 0xc140a68083005a 0x5363cf800105ea 0x13c40af85a716c5) (w 0x1e8c01687a10e7a 0xc1417a814d01d2 0x294c24d86ea81d3 0x3b40a8806b00ce)) (q (w 0x225401687a109be 0x1e841a3852b072a 0x126c325414d805a 0x3620a8c02d0f42) (w 0x135c23c40d98c1e 0x532076c34701da 0x1e7c2b8871f0e02 0xbd419387ad1d3a))) (q (q (w 0x126c3b3826e829b 0x14bc09f80d9068a 0x1e6c17d8b4105c6 0x1da436c87df0846) (w 0x1a6433886030ef2 0x174c31b862481b3 0x13ec327849b0806 0x5ac3d080d909fa)) (q (w 0xb430187690eaa 0x5343d4857f07a2 0x3a43d68e9d0e46 0x193a06cc2f5064e) (w 0x394297850b089a 0x15fc301875502a2 0x36606c87a281cb 0x3a6301876916b1)))))) (q (q (q (q (q (w 0x5ac07480e50f51 0xbd40b1872309a2 0x1eb4302800101b2 0x38744104001864e) (w 0x1da430283270002 0x1eb417a87230c06 0x1f640c180d90c5e 0xeb2000c2f5060a)) (q (w 0x43ce40d984b2 0x39603582d28003 0x121a074c04b0bcd 0x224c0a18b5f16de) (w 0x50e2be80e6827f 0x4c20a6c4bb16cd 0x1e2c33581318972 0x2b8c0f284c482a3))) (q (q (w 0x1164290416b8a9a 0x121c2a68a1d0086 0x10a137c0bb03ca 0x9bc262817707f6) (w 0x123c0a881f48087 0x5462b889290086 0x7d63d080cf01c1 0x54602b879902a2)) (q (w 0x5ac25c878101c1 0x54403c85711252 0x1e602b879903ea 0x2fcc2a6835b1409) (w 0x36a405d81e50f02 0x4c40a8c78b0cd6 0x1e6c3c5866b00f2 0x18bc02b879901ee)))) (q (q (q (w 0x12dc021407980f2 0x1e42b8892903ea 0x41c3e6404396c2 0x41e317804281ef) (w 0x1e425b81510f35 0x2fd2021c1070086 0x1e2c335826706aa 0x1e6c2ae87a1019e)) (q (w 0x1e8406781af0f2e 0x15c3cc81070086 0x21f44fe863e8087 0x254c06b883280f3) (w 0x15c438f84870832 0x1d4c3de40d78176 0x41e24784bf15de 0x206c40e84f70255))) (q (q (w 0x41c24380d70832 0x1c7c47d80bb0182 0x10c02b879b0ae2 0x8542b38a8e81af) (w 0x24a43fe829701ca 0xd5c0e380370e4e 0x223c301857111f6 0x35c3d080cf10b2)) (q (w 0x1c9c18440d78086 0x20cc40d8603033a 0x35c02189791076 0x223c39383e0820f) (w 0x41c3fe87f90c06 0x40a083c0d70086 0x20ec184823f17fa 0x24a43018727023e))))) (q (q (q (q (w 0x40e06587a50ae2 0x206c40e81c70281 0x41c06b80430206 0x1ff40ee87f8823f) (w 0x10c02b8107023e 0xa5c40d410781ae 0x47e4bc883317ca 0xcbc3ff82970ff1)) (q (w 0x41c3d080cf023e 0x41e5b0804301ae 0x207208fc2c90f6d 0x1e8c08881030282) (w 0x10c1e280cf0f42 0x76a081c0d7020e 0x77410a865b0786 0x29942b380e510ae))) (q (q (w 0x201c3ff87fd0ff2 0x1c9c49480d70206 0x10c02b86030ae2 0x10c3d240d796c2) (w 0x1c9c0dc87ac8207 0x1e2c33586030ed2 0x173412241078abe 0x26ac45f819103e2)) (q (w 0x82c6fc86b111da 0x41c3cd412b80da 0x123c19841038206 0x26cc2028419090e) (w 0x99c40e8825056e 0x19c43c587610ff2 0x3043d087b70d32 0x40c02180bb019e)))) (q (q (q (w 0x40c3fc826710e2 0x1ef2081c0d70c5e 0x19bc3c941078592 0xb2401a87ae8263) (w 0x4ac3cb40358262 0x1abc1918267006a 0x15c449480e50d32 0x10c06081070f36)) (q (w 0x36a43cd40358206 0x1e2c33580350087 0x36a4060811e806b 0x1e2c33580350ff2) (w 0x183468840358206 0xd431741038ffe 0x271a01acb6101ae 0x17dc5778555080a))) (q (q (w 0x106402b8267153e 0x2ec452806314aa 0x235c3cd878b0ec2 0x229403185711252) (w 0xd406787a10176 0x2c01185ea81af 0x229406b801d086e 0x2ec06787a106ba)) (q (w 0xfcc4484023806a 0x12bc24783ef06ae 0x224206bc51f06ba 0x41e461885905ca) (w 0x47e28f84b10d51 0x1e2c33580230085 0x10e0bc89d08047 0x18bc011c02316c1))))))))) (q (q (q (q (q (q (q (q (w 0xd424b81068257 0x6765b08151819e 0x230c0c78ba312b1 0x27ac3dd849f018a) (w 0x1e2c447866b135a 0x25e441d819d1066 0x1e84067812b006a 0x5443d0419d96c2)) (q (w 0x5460ce880716c2 0x21dc43d893b0189 0x37344f587b31a36 0x2164447866b006e) (w 0x1ff40a887ff0f16 0x1e84067819d100e 0x4ac5b08023006a 0x318c36f8796818b))) (q (q (w 0xe3c026800b0132 0x229452a89050872 0x22443a780bb07e6 0x2d840118885020e) (w 0x314011c51f091e 0x2a7c419404d806a 0x22943c980630972 0x26628f80bb0182)) (q (w 0x2164447806301ad 0x3145b0804d0132 0x1d4a026c0350256 0xd4062851f091e) (w 0x266026812b0ffa 0x12bc2e7806311ad 0x15c449480990ffe 0xd409580c5009a)))) (q (q (q (w 0x74c57085b2809b 0x4ac0fa8b608133 0x1e9401a8023018b 0x134062851f096e) (w 0x27cc46c4023806a 0x8c3fe87ff0f66 0x12dc25f83bb00c6 0x147c1ae855b091e)) (q (w 0x2d84026812b018a 0x5e42614023806a 0x13613d8824806b 0x115c4dc8481099d) (w 0x31628f896914aa 0x10344f2817711fd 0x9bc25c878081af 0x4ae0bb8434820f))) (q (q (w 0x249c49a86cd01ed 0xb417f87a081ef 0x5463cd80570f32 0x1b3c0c6419d8046) (w 0x6e61648f1e835f 0xb2416382c1035d 0x153c5108414835f 0x7760ce862e83b7)) (q (w 0x28e20f8c5cd14d9 0x40c68888c30762 0x1cdc1c7855907e2 0x99471886670132) (w 0x22143a7855f0d1a 0x1804032806900c6 0x267c55a4103819e 0x26ac11d8237032e))))) (q (q (q (q (w 0x53c0868a6d117e 0x1a64357878b0cd6 0x15c3cc802d0f42 0x1e843cc810303eb) (w 0x6743cb81dd005a 0x1ba2081c02300ae 0x1e940b4813103c6 0x40e08181318046)) (q (w 0x33c0ee81f5044d 0xb43d080570f32 0x4c43cb81030046 0x1c2408d83f08207) (w 0x99404c8003071e 0x1a34031806900ca 0x15c438a80cf0c02 0x230c51c87a48237))) (q (q (w 0x199c1c7839307e2 0x1a403282650132 0x1804346811b00c6 0x77443a80cf0abe) (w 0x15c3cc802d0f42 0x2660118797033a 0x1ce41228559024d 0x65c6fc8bfd0d62)) (q (w 0x53c45f89ab036e 0x22143a786990d5e 0x157c19180990162 0x1e8402b8799019e) (w 0x172c0ce8023005a 0x1e6c09887970206 0x1e5c27587988133 0x277c0b040b180ae)))) (q (q (q (w 0x57c0e04103935a 0x18c57488de8237 0xb1432189ad0c02 0x67431780cf02be) (w 0x8c3cc802d0f42 0xa4c77d412780ae 0x63c0c689b50462 0x4443008dd700c6)) (q (w 0x2484125811b0f46 0x18bc067815f0256 0x2643c5866b033a 0x8c3cc802d0f42) (w 0x2c40938f1f00ae 0x230c4a2411b8046 0x238c5578b53091e 0x15c3cc815f081a))) (q (q (w 0x3de07b881a8257 0x33c4f289ad13be 0x1e5c2b88929110a 0x4ac31787990f42) (w 0x67404c811b00ae 0x1e8a098c023005a 0x33c6b58d350812 0x57c28b802d0f42)) (q (w 0x18bc09881031a06 0x1e5c09585711252 0xb43d08799019e 0x15c08d819d0046) (w 0x49c5b540998132 0x10d419a8ead0b22 0x8c0af8099049e 0x3892011c79b0236)))))) (q (q (q (q (q (w 0x2d8413384e11b62 0x1abc3c5866b03a6 0x168a04cc0230d32 0x26431741038476) (w 0x173442240998f2e 0x1e643c5866b135e 0x40c47e411b80ae 0x50441b410383a6)) (q (w 0x194081883f024f 0x5643d080cb0536 0x7c4377888f0d1a 0x1e5c5b085711252) (w 0x33c08d40998132 0x26401687a10f32 0x26601180570f2e 0x40e1f88c171829))) (q (q (w 0x1efc0b98e0d0869 0x10a2095c02312ce 0x4c62fb85f30896 0x2ff4385812b0aae) (w 0x1d8406780cb0182 0x99c08481110f16 0x18bc3c5866b1b52 0x16c2095cb610132)) (q (w 0x1cbc64b82dd073a 0x1c9c37c8de51e0a 0x22143a786030ef2 0x32c77641618b6e) (w 0x16dc071816117fa 0x434095888114da 0x180c3aa87a50222 0x8c5b085711252)))) (q (q (q (w 0x4ae1648848821b 0x4ac302858b0c49 0x21143df82fd0cc2 0xc38481310aae) (w 0x29d40f681d70cb6 0x1344317893304ce 0x1e2c3b086030ed2 0x4ae0a088348007)) (q (w 0x19dc6f28c9700dd 0x16c2037c65f0cce 0x38c037803b0072 0x180c3aa87270b6e) (w 0x24a40ac88850e9e 0x31c3d2820d0ae2 0x4ac093888f0196 0x31c06580c10006))) (q (q (w 0x434377888f0f42 0x15c449480990f4a 0x6ba001c02316c2 0x17243ed406f8646) (w 0x1e843ae806f03de 0x1f02086c165005a 0x4340af82750c86 0xc3d287a702d2)) (q (w 0xe0a001c0230132 0x90428d4099894e 0x63c150410d8332 0x49e3c5866b045e) (w 0x586016875d0f41 0x155c4b384050f7d 0x3045fe870b0262 0x99c01180cf0196))))) (q (q (q (q (w 0xa8a084c1090222 0x1d84084814b127a 0x99c127878b0cd6 0x73444641098006) (w 0x24a40ac8063045a 0x93c1338109034a 0x42602b87990006 0x4240b2c62f0f45)) (q (w 0x18ac4b241098222 0x178c6108d371a3e 0x18c116822f0096 0x24a406781590f42) (w 0x93c02b8571111e 0x1e6400181090046 0x99c279410980ae 0x5a4088816482d3))) (q (q (w 0x2dec46a41658f2e 0x2fe411987ab0682 0x18c47e879317ee 0x1e7c05d80c10f42) (w 0x1bbc0ac829b0f4e 0x594346820b111e 0x1cfc2b8892903a6 0x1e5c0b480230f16)) (q (w 0xc02b81090f32 0x33fc3c885068213 0x15c1278335142a 0x1e9a0b2c15f0046) (w 0x1e5c3c5866b135e 0x33c011800302ca 0x15c3cc802d0f42 0x242001c79b0212)))) (q (q (q (w 0x24606780cb018e 0x2164151806917b1 0x2f42084c78b0cd6 0xfe0338159007e) (w 0x1224675835f0dc1 0x12e44e88cdb02ba 0x7943d089eb1462 0xc05d80cf0f02)) (q (w 0x1e8425c804280cf 0x10e00180cf0f02 0x328405b415d8f32 0x2ae420a838906fa) (w 0x12e40248551143a 0x33c3c081e50f42 0x161205bc0bb0006 0x208440f8825009a))) (q (q (w 0x1f7c20d8aaa82cb 0xf641b584f10a46 0x59476a81db0222 0x33c0af8a1f0f46) (w 0x1c54494802d0f42 0x180c3b485710e3e 0x223c080820482cb 0xf14317416988c6)) (q (w 0x99c31740b7816e 0x1e6400e80670296 0x1e6a0a5c79b00ae 0x15c3cc814b016e) (w 0x1e6c17f862e816f 0x2dc01687a10f32 0x5a426640b780ae 0x173c0218a21143e))))))) (q (q (q (q (q (q (w 0x14444f385c518ea 0x15c001879902ee 0x57402e4043803a 0x2c2021c04300ae) (w 0xe2c52840b1816e 0x27444c1854f1ad6 0x2de20680350442 0x10342988f1f0085)) (q (w 0x10e00180b1006a 0x1e04317815100e9 0xd402b84d10f32 0x1d602180030162) (w 0x5620a5c24f063d 0x1cb464187811a7e 0xd44c1814b0f2e 0x10c2b889290162))) (q (q (w 0x10e03a800300ae 0x10c02e81e516c1 0x1d478f80750006 0xd600180b1006a) (w 0x2004401864f100d 0x2a5c0028c148087 0x1e5a02ec05712fa 0x1804031805d0412)) (q (w 0xd0402187a30222 0x1e8434c87670d92 0x31d42e78781091e 0x1e640bb85c513d6) (w 0x8c01a800300ae 0x1e0406781388087 0x1e64033888e80bb 0xd402189ad00ae)))) (q (q (q (w 0xe3c468810280cf 0x13c43cb84dd15d2 0x3c7c3cd8a310236 0x15c4031871f0f46) (w 0x1e843cc80cf0c02 0x26b4033815f005a 0xd400180570086 0x1243d040438046)) (q (w 0x15c3cc8781019e 0xd4070800302ee 0x320c08688808093 0x1a643648797044e) (w 0x19bc530816480cf 0x33c3cd80671242 0x5dc024802d0f42 0xd400180570f32))) (q (q (w 0x223a024c0430046 0x19e3cc800303ca 0x22143cd856901ed 0x10e01a80430092) (w 0x5dc28b85cf01ad 0x220407681c68093 0x1d601687a1029e 0x320c3cb824f024d)) (q (w 0x1d4058c60100c6 0x15c438a80e10f46 0x1e644f287810092 0xd400180570046) (w 0xf9c5c640758086 0x238c2a7841706fe 0x1212070c40d0442 0x116475386e1003e))))) (q (q (q (q (w 0x24a40b588e919b6 0x2ec02e87810f42 0x15c447891d0ae2 0xd40218075135a) (w 0x7e02b87990006 0x1e843cc80cf0161 0x8c070801f005a 0x26b4021800300ae)) (q (w 0x19a001c03500ea 0xd403a89ad00ae 0x26f2001c00302be 0x31fa00fc2c70b22) (w 0x8e40f88250c0a 0xd629b86e5110d 0x382021c4191519 0x27ac3ca405d816e))) (q (q (w 0x1d60d5879680cf 0x1e5a058c1df0f2d 0x1c43cb40b7844a 0x3860d1879680e3) (w 0x1e5a076c21f0f2d 0x25843cb40f7848e 0x43639887968207 0x2d6a088c7590f2d)) (q (w 0x834507411b841a 0x4e61068c3c824f 0x1e5a0a5c20d1895 0x32a43cb415199c2) (w 0x596671879682bb 0x1e5a0b4cce50f2d 0x369c3cb416b9ac2 0x6764908796832f)))) (q (q (q (w 0x1e5a0d1c20d1081 0x4543cb41a59822 0x6ae1068424822b 0x1e5a0d7c8050f2d) (w 0x1dfc3cb41b79a26 0x71e42387968383 0x1c0a0e9c3b70f2d 0x297c3cb41d7841a)) (q (w 0x77653b879683b7 0x1e5a0efca0b0f2d 0x29f43cb41e3876a 0x7be389879683cb) (w 0x18820dfc1bf0f2d 0x15dc3cb41f1841a 0x816678879683eb 0x1e5a104c2570f2d))) (q (q (w 0x2bb43cb420d9caa 0x8864678796843f 0x1e5a112cded0f2d 0x2a8c3cb4227849a) (w 0x61e0c38796845b 0x1e5a117cbed0f2d 0x1ddc3cb40bd817a 0x7160e287968463)) (q (w 0x1e5a069c0d30f2d 0xb43d0406f80de 0x6760ce8906846f 0x1e72000c0030001) (w 0x8cc72b423b8006 0x9065d587d8847f 0x2302122c37f0a9d 0x28ec0aa42478006)))))) (q (q (q (q (q (w 0x12dc230854d0497 0x2a4c22d8ac4849b 0x304118424f9482 0x9961c783f084af) (w 0x99e0bd83d50599 0x203c4068497062d 0xc17a426f902e 0x364a07cc0f904eb)) (q (w 0x155c422427b8606 0x20245e9880c852f 0x153215bc8111026 0x91c13a42d388be) (w 0x21c426487b0848f 0xa24278825f0a9a 0x1e7417d85b70c82 0x249c000861f0f52))) (q (q (w 0x3e414c800314d6 0xb40af82470f36 0x1b6416c40f984ea 0x73c11a88b084bf) (w 0x184418186688513 0x1cfc30186d90d2a 0x2d72144c2890f16 0x3a453942dd8136)) (q (w 0x2dec5d942e38692 0x26e40ba83ed0682 0x3e4001824082eb 0x3e612382750476) (w 0x4fa11dcad70e95 0x12dc0a384e301e2 0x3c62c8894b1976 0x293c5d98bcd07d9)))) (q (q (q (w 0x89c07841478b22 0x2ca41f18e17096e 0x47a078cd030aba 0x2b1208fc55b0672) (w 0x90625b8a71083a 0x91e4be8d3906d1 0x5345af841d067d 0xbd61a88b8685cb)) (q (w 0x1e9217dc0ff1181 0x2d9c0f4405b80b6 0x2a420f4c40d09f2 0x23e42da838f1a4e) (w 0x1fcc43f42fd97ba 0x191444b857f1686 0x206c026896c85ff 0xc946918948809b))) (q (q (w 0xc1623b804d068e 0x12dc230828d0a99 0xc15e8b62851b 0x3e413a87990002) (w 0x25241a38d228003 0x1efa001c04d08ee 0x1363db87bb1382 0x3e62b88715066d)) (q (w 0x213ac2d70001 0x2a9c42442d78c66 0x18345ee4309909a 0x8cc0da4317907a) (w 0x6d60fe818f1cba 0x2139c2730001 0xc2c000427784ee 0xc4618880008617))))) (q (q (q (q (w 0x2092c1250001 0x48400041238246 0x47608e80008243 0x2177c2ef0001) (w 0x464000430f861e 0xbc617880008233 0x762136c27504d9 0x39b400041d984ea)) (q (w 0xbae1758000863f 0x2191ccb10001 0xc3400040b18162 0xbb61768000861b) (w 0x213cc2790001 0xc4c00042e985d2 0x40e08180008627 0x2192c9550001))) (q (q (w 0x2f9c00043279606 0xcc613a86a6865f 0x219bcb790001 0x3134000415182a2) (w 0xd5666e80008673 0x21abcc9d0001 0x594000435b99e6 0x5a60b4800082cb)) (q (w 0x21b4cb850001 0x9d45b9436b9b3e 0x65e0cb800086db 0x208bc275022d) (w 0x23cc00043759732 0xdfe4db800086fb 0x20d1c1a30001 0x79400043338666)))) (q (q (q (w 0xe0e2e1800083cb 0x1ada104c2090001 0xd64000438984ea 0x69e0d3800086b3) (w 0x210fc21f0001 0x24c400041f983f2 0xc6618c80008717 0x20c3c1870001)) (q (w 0x2e0400040bd817a 0x643380008723 0x9ea06ac27501a9 0x1bec58c427584ea) (w 0x16e40f581ed0bae 0x17da13dc6030eaa 0x31c043808919be 0x9ee13d8330873b))) (q (q (w 0x2e5c15180630101 0x2063648691019e 0xc6a037c06f1181 0xb7a1cfc3591752) (w 0x1e721d0c6990d22 0xe840798233065a 0x17c2079c6030db2 0x261a1d2ccdf1b2a)) (q (w 0x155c42443ad9352 0x23021d8c605075f 0xe7c02d43b3817a 0xed6015897c80b7) (w 0x27a2106cba9041a 0x395c0158c2f16fe 0x1fba1dbc0070456 0x2cca1ddc1fd053a)))))))) (q (q (q (q (q (q (w 0x1de418487a91cb6 0xc5e0e683170c06 0x72e41a85b70395 0xc5a1dfcaa70fdd) (w 0x6d40e5431785ae 0x97417982f0836b 0x20dc5a58af1168e 0x1d843d687a5036a)) (q (w 0x1de432288970f16 0xb5c18b86030eaa 0x1dd43f541cb863e 0xbbc0e543179a7a) (w 0x225c0da87a88397 0x1eb430186450eaa 0x6d616b81cb063e 0x211441b8a471041))) (q (q (w 0x206c5ba88368397 0x1e921eac421078b 0x1fec74841b5836a 0x1e842b8888f0e3e) (w 0x10841bb883687af 0x8341a082331396 0x1254123897d001a 0x2e5c00b8063006e)) (q (w 0x1a643488603019e 0xec0648bba802f 0x1e841eb815702b2 0x191a01bc6990d22) (w 0x1a6434883fd02de 0x15c438086030e4e 0x27640f6833082af 0x216406584f7154e)))) (q (q (q (w 0x2ee20b7c10f0216 0x42c1e8816f002a 0x1e9c3cc87a3021e 0xcc63a28ab082df) (w 0xcc21bbce110122 0x544be865b0682 0xdcc1bb885900c6 0x1fc414b87750ea6)) (q (w 0x42c087816f108a 0x225c10483d10c3e 0x1e8c0a087a30c8a 0x9b41c986ba82df) (w 0x17c424a8491050e 0x337c4578a57149a 0x108400b810b0fe2 0x5bc3d080370492))) (q (q (w 0x1d4410483d10f46 0xb5c3c587610c8a 0x35200bc31f036a 0x1a940ec4037940e) (w 0x140407181eb0d1e 0xfc55385b714fe 0x20dc41a8073192e 0x1c9c34c86911036)) (q (w 0x15c438086030eaa 0x7667548bde82df 0x7ae0ec83fd0395 0xdb4124c5830d2d) (w 0x155c0f6828b0c12 0x207c75482b50f12 0x180c3bc815707fe 0x13dc3ba8645112e))))) (q (q (q (q (w 0x39406a41ed821e 0x43c0f682971042 0x1a4423681410216 0xa1e32287510d32) (w 0x136423c83d315d5 0x33c5cb810b021e 0xa1c3d083970842 0x1dd427b837303d6)) (q (w 0x1c7c3a8807902de 0xc5c34887270e2a 0x1a6430185710c8a 0xffc754844e80f3) (w 0x1dd427b837307fa 0x187c3d487a313fa 0x1e430187790e4e 0x1bc0da82d7002e))) (q (q (w 0x10f200bc7a5036a 0x15f415840799352 0x1e74329823312fe 0x1eb40c386030ed2) (w 0x25fa03cc18700f2 0x5a085c18703a6 0x25f203cc31f00f2 0xb8a087c34100c6)) (q (w 0x1e8c3ba83f30b42 0x1e453082d70f3a 0x1e63d28017030e 0x5c03c815f0765) (w 0x3d421380d4802f 0x202412c885701ca 0x19143a886990d22 0x39620f8a0280f3)))) (q (q (q (w 0x1d8a02dc05b002d 0x6a42ff848f04ba 0x2dd432385570afe 0x225c40d883b106a) (w 0x1ea43c587610c8a 0x2dfc24640f58226 0xc520d4c1a90916 0x6d6404881904a2)) (q (w 0x291c01f8a0704f5 0xd040d481b5072a 0x1a4402b85571536 0x225c2b887010d32) (w 0x1c3d486450ea2 0xd20d4c113001a 0xe5464b83fd092e 0x2640d4881f06f6))) (q (q (w 0x1ea42b887010e4e 0xfc01b40358c06 0xd441283af072a 0x15c438086990d22) (w 0x343d486450ea2 0x1f7201ac0f50226 0x8dc03082af1686 0x225c02b87a9006a)) (q (w 0xdbc40c40358c8a 0xf0c07240379012 0x281c333865b0de2 0xe542b3885714ca) (w 0x1a6434887a3006e 0xda201bc6030e4e 0x142ff83b7105a 0x3401b8099834e)))))) (q (q (q (q (q (w 0x2a006c0570026 0x230400640378232 0x15c16b80350f5a 0x2d3a006c05b002e) (w 0x215c06a806b0696 0x207417c8237140e 0x20cc4218a811b7a 0x1a443a8800d107a)) (q (w 0xb5c02d86990c8a 0x1824124400d863e 0xe4c200879d04ea 0x2a9c4ec8b1d0736) (w 0x1de427b8a4d0eea 0x19143a888970c06 0x40417840358aae 0x1f7c02dc1cd05e6))) (q (q (w 0x13dc55389d904ba 0xf4401a8a570842 0x1ea43d1878b0ec2 0x4ec308403580ae) (w 0x1dd458e8bff0c12 0x1e8c01a881109ee 0x1a6430186e30ef2 0xb7201ac7a900ae)) (q (w 0xb940c6833d080e 0xbd2035c2bb0566 0x2c1c580710576 0x2e1a035c0ad00d6) (w 0xfba072c2bb0646 0x3d62ab8ac7173a 0x1262035c06b0069 0x1eea089c3f3057a)))) (q (q (q (w 0x18c42c80c3057a 0x1c9c413811301ea 0x30e32288970c06 0x63c09a81431d59) (w 0x2ec08082ad05e2 0x1a64348885902b2 0x1c41c8811380c6 0xfcc17e80f5039a)) (q (w 0xd405680c30eea 0x1e9c0358645112e 0xb5c00b800d093a 0x38c0f640358f4a) (w 0x11b475481d90282 0x155c36586030eaa 0x1ae0b786450ea2 0x1ac40f81570255))) (q (q (w 0x16c4d3406b82de 0x2c040ec825d056a 0x2be202dc8191046 0x325c4e78537140e) (w 0x191c1ca8a1310ae 0x1c7c3b0805b07fa 0x1a4439387790e02 0x15c43c5806b02de)) (q (w 0xb5c3d486990c06 0xaa4069405b806a 0x394153836b0226 0x41424787cd0916) (w 0x207c0a087530202 0x1e8c04c814d06ce 0x155c0d880d480d7 0x123c02140c3872a))))) (q (q (w 0x1ac1ca8753147a 0xd4a021c14d0f46 0x155c039834716da 0x1c9c40d8835104e) (w 0x1ae32288970c06 0x206426982bd0f6d 0x30c1a1882a80e7 0x1cc42b8395140e)) (w 0x1c043a8804300d6 0x1a642b886450d22 0xb5c02d85cb0c3e 0x3601a8017001a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,227),(1,465547488681207165792101196847952131973142),(6,8486511143451353268256),(7,8265123242996786757658),(8,132506185113633),(9,1035928528602734689),(10,63228830932999),(11,126458871070766),(14,14698537099),(15,1121528813870129312),(16,11437499269896189689875),(17,111834788935354930308956210),(22,1761313),(23,47832447057934),(26,1035951073490001966),(27,86322065784966),(30,50184320121860138040179832348880232454),(31,100955857984391787460165643),(32,100065155407904),(34,15906488491),(35,8486484171882576576554),(36,8892344073304822784157),(37,1941675),(38,6937153602761000472082443011293206),(39,4422102624257213091369524367876211),(41,1013431426891767841),(42,117659958247438),(43,1581239),(46,8892366595151250333856),(48,1035951072483262497),(51,123708950913052),(55,136904230420513),(56,113809051181102),(58,127004801294382),(60,4665464298168752276683033971900448),(61,117659959230615),(62,93469628833838),(63,15033630753),(64,1072109273029487190215083016224),(65,5030607102133806601611902011580442),(72,2878016373708214689802),(75,118761685672083),(76,72845824380572079399788590),(77,132503030833198),(81,1080957378587271217),(82,62128514523178),(86,136903090692231),(87,8486322022506594091054),(88,11476754478),(89,66498779238556251163148428),(91,94019452526638),(92,296761785104262134830914751935056557793395),(94,132504104468526),(97,7343059255228565080563310408122378),(98,614091105789585084339478462614),(105,98967187734574),(107,614091105568197133307443945629),(108,886437612163876186141275766848),(112,127004935774254),(114,136901479981102),(115,63228898762790),(116,132505111232683),(117,103367400765086945106993167),(118,97318256042030),(119,1085481873164476589),(120,5050916748231969534280459654946862),(121,7084315427503673180186),(123,106114751766574),(124,69521278336062065973321750),(127,123708951232545),(129,113811265773614),(131,8302016736098517442583),(132,284742833499844784083408519190),(133,8892366571509669773358),(134,64685206127272410330783790),(135,981898527481847823),(136,103915459821614),(138,1085468126920122414),(139,3320540048901900681222),(140,10537361555),(141,8560329705972183662639),(142,10537361547),(143,1121523315238363278),(144,14698127515),(145,14698111123),(146,14698111115),(147,8486326530504804843567),(148,119857237680263),(150,123709286916303),(151,8892366527523834789912),(152,916177787546131378791088799762),(153,14020070494798304485403),(154,97317987409966),(156,8523413684433464639535),(158,8892344059001573703704),(159,616566985868115293249096302707),(163,75264524642100071154237607),(165,69823804979453883109654575),(168,91269868142638),(170,75264487744115471537471603),(171,4169401059855294529563),(172,157232310468622),(173,157232310435854),(174,11409891374),(176,544997684231807009),(178,7121240434258193014830),(180,12684959790),(181,74962293209700666021568558),(182,105563586494497),(184,50029926785038),(186,108207753141029769126404134),(193,1013423728498024481),(194,222104838832168),(195,1085493966248714286),(201,31131758528153741401669642),(202,13208413748962376736809),(203,986385086827159598),(206,869282699550072878),(208,100616656707630),(209,1035946124077326383),(210,932356186828791854),(213,9187564043226314096687),(214,117659958247450),(215,130872492159032884845608982),(219,1121523315976249390),(220,136902150946849),(221,9150621011631817146488),(223,1040455770146414638),(224,1040455773166034990),(226,72845123255674644926128174),(227,7932924208294592069678),(228,47834259308599),(229,896341132478276368660024918058),(232,235847391854606),(233,8597218666330316947502),(235,8486326530504804917295),(236,8855473096552295809066),(237,8523413676186322133038),(238,1085494515199189038),(239,1040445324785672238),(240,1040455772025577518),(241,7896138809286270738478),(242,8892154900677513232430),(243,968389382498607239),(244,75264524637605818181214323),(247,932338592495321134),(248,69823804979453883109933103),(250,8892371099300633321518),(252,99517614678049),(253,9150666047630171045977),(254,13208413755560453529638),(257,1121528813870252205),(258,1040455770548789294),(259,1085491219147391136),(260,1035941725963640878),(261,43433863675930),(262,8043712758026515570734),(266,50029926727699),(267,34759827421229969580310534),(268,9150670554529072275598),(271,1040432129304059950),(272,869293694666350638),(273,66528171925564),(274,74962256293718159294316590),(275,9187564043225642967086),(276,6576889867),(277,981902925864427635),(278,1040455772629164078),(279,9187564043226314006574),(280,15975628001107830374422),(283,704545),(285,33853797224871844670578728),(287,91268994965550),(288,41377089716630811137409795305193496691),(289,67707889543612267550670896),(290,1013424279260496014),(291,69521278372141444151459974),(293,75264487744115471537545331),(294,75264487744117670493290611),(295,5050914272049659553664894428692595),(298,10469515297),(299,130872344585080295169196057),(300,1035933475129811008),(303,226511274123296),(305,30239925518358),(306,113812742193227),(307,41377109986659805396516229043109240984),(309,132506252214305),(310,1378131176279400466),(311,41210611668883499845170837058562293792),(312,1121523314097201198),(313,12282405043),(315,12148170899),(316,12282388627),(318,1042420474522404676952757035030),(319,819754100241612915),(320,238048629882912),(324,50180791007362714658204451136965230624),(326,75264487721594174194319475),(331,1080990362124550243),(343,1008919579114192929),(344,206716307136616),(347,896341132478276368665192325184),(348,8892344074404670046384),(357,16711516313),(358,75264192533143952200892568),(359,136352328237208),(361,616566683599811957234349965472),(363,219),(364,175933739245600),(365,4464404825654161457167),(367,157239759601690),(368,1085491219147604110),(369,75264524637596469849096238),(371,9150666051479267237934),(372,1548467),(373,1548459),(374,1466539),(375,1400987),(376,103366039781530),(378,75264524425906395701952558),(379,1013423728498237473),(381,13893107745),(383,74961001419664161581621335),(384,886434588447329560670866243631),(386,56829527426905171605481103130450649110),(388,9150666050922397720618),(389,12953559221),(390,12953559213),(391,12953559197),(392,12685058205),(393,12684992669),(396,7121262953906067153042),(397,968387731620216967),(398,569519219266552935536223912070),(399,114),(401,11611234350),(402,105558955417664),(403,132504104575136),(404,1504245711217672239),(405,12282200097),(406,175926222913568),(407,12953559208),(409,136905372786857),(411,100616455241875),(412,118210788769938),(417,63228026216527),(420,1121528812326428718),(422,74962293182698311858643142),(424,1085462629361762350),(426,6936795525814429106327),(427,6936795525814429106322),(428,117661637206151),(429,15571148966),(432,96767157788718),(433,3394610782210772672534),(436,100617327837352),(439,36574249231378683204739104),(442,14698111110),(443,59485386977857125768589656700469043210),(446,10537361542),(447,12684951709),(449,1049439330035351702),(450,8043600134497303650358),(451,13651707627107141738546),(452,1992482575180009390086),(453,94018043166766),(454,977344347165614102),(456,100617327558790),(459,7018421890460007251477009539530778),(462,13651626542522639245331),(463,113811735502894),(464,9596829722),(465,391843406701395982),(466,111834788935341736169455670),(467,34155253821952659124469766),(469,1008926176184057889),(470,74962293182684565547057198),(471,1117019159479083107),(472,1117019159277756515),(474,8043712753078981705863),(475,65894390061658394908844078),(477,7261870230451604735226345653944358),(479,8486321992268077514794),(482,7261716728910819221443503138431066),(485,65894353303307921782210586),(487,1085466478122434606),(490,59487983443237431062065177710027268179),(494,1504246261309063182),(497,75264524642109967228846195),(501,9150670554527729844392),(517,74962293196215708481609896),(519,104580127140965141401460814),(520,69520835506151446360932398),(541,995415378779332723),(544,981901281160478835),(546,100953792421997814362005518),(560,1121520016703488160),(563,465519862336850895076083253388),(567,106114751733806),(570,1540279456911474710),(571,846825948315481241548315213846),(572,1540278906820018198),(573,65894464010804413272228039),(594,981890282352754721),(598,74962256293718162583183475),(613,1117015867454570701),(623,1558295504352788506),(626,121510196109427),(627,544751652661609759083395711116),(642,508960089508675613),(644,4362567712),(653,463901001343385614),(654,123160135155868),(655,127008090284239),(660,34760011924705551143452694),(665,1585390228767113248),(669,9150666030031340830780),(671,1585320401323098144),(686,1859699),(688,8486475169637500330190),(689,113652235457531251960594505),(694,1013427576855863319),(696,428),(700,1117024664487215270),(707,53332488683552),(711,297139463225581012236298698758),(715,1121523315976560841),(718,517963990832963606),(720,11878801440),(722,34760011924706101771321366),(726,1121528813870309583),(729,6577274922),(735,63779258458189),(738,1121520016166494365),(743,1013428127551463581),(746,1657386792527921200),(752,72846304045475188767637681),(758,569518312498405754068289568883),(762,8486484122404553154610),(764,819740904289173527),(766,28110587807869520008265734),(768,1745010702),(769,413),(776,4362469408),(777,66528171884636),(780,136355884990579),(781,1103500118286458995),(782,123151476981792),(786,206716307144808),(787,206716307144792),(797,1085497268072366281),(798,208914994790460),(802,424),(804,34759975013195857113907229),(808,69823509831548701609443443),(809,66524815949856),(810,1080990362527227992),(811,4169432579004432777248),(812,47832447057946),(813,213856219643910),(818,222652312666118),(819,224851335921670),(821,3449143),(826,72543851193611650849718387),(833,238050106335270),(834,1013430876934668495),(839,213310893555784),(840,3547423),(841,216057524879400),(842,175926223011872),(844,432),(846,3186983),(855,3547439),(857,1666430276203339874),(858,3186995),(863,3383607),(868,3547447),(881,3547457),(886,463901001410535466),(887,1288077325875019802),(893,35738154827808),(896,3514703),(899,3187027),(902,3383639),(906,3514711),(909,1040453024387555530),(910,1121520016836534305),(911,3514715),(912,15033868321),(913,16174809121),(914,74961887183172657987985472),(916,1121501872613761180),(925,1693419988063019033),(926,517964540790104090),(927,3449191),(934,5050894457754516731096352951566487),(935,3416427),(936,3481963),(939,43433863675926),(943,3416435),(944,3449203),(947,48384350666807),(954,53332421509152),(957,534855082268526168386226962446),(960,10200997911),(963,8855446081557708406826),(965,420),(966,3357699279667998572614),(984,117659959230487),(988,8486186851289478258711),(1004,12886179873),(1012,100952906816085069752877070),(1017,1117005965138223182),(1034,8043748803868984664179),(1041,916145150349553544317935140914),(1046,132503030800430),(1063,846825948315760485068392259672),(1067,1288079526508888075),(1068,2147663886),(1069,292760366205845518),(1070,9150621011627119288416),(1072,292760366205812750),(1073,247725469443735566),(1077,8121114712),(1078,3449209),(1080,3691397142),(1085,8121122904),(1090,416),(1095,2147696662),(1099,3481959),(1100,63228831383590),(1103,9150666051479267770566),(1108,569518312498405754068088193139),(1109,103371201177185291808202822),(1110,121509928083591),(1113,1441214007527989280),(1116,19646963250823611354791942),(1117,7584153680),(1120,15033958433),(1125,9150670554527931400392),(1126,63779392733266),(1133,66528171753532),(1137,1085491219751624864),(1138,3514721),(1141,9187519003380407468113),(1147,8855419003328787046479),(1150,26391433527334),(1152,463901001410535438),(1157,1035933474257379361),(1158,3481903),(1162,544998783407841367),(1163,792727003308638254),(1169,1040432131183132718),(1170,9150593984536427307062),(1172,3514655),(1178,3416411),(1179,34760011924706101771681818),(1180,93469629595694),(1184,7785554012),(1187,1013423729370464327),(1191,50033080901658),(1195,12987624840456080990240),(1196,8121024600),(1197,13208413754460270542886),(1198,1121523865061326963),(1199,1008926173768187931),(1201,1044962122311065646),(1207,123159933321309),(1208,8892371093803075444872),(1211,8265069139327850340378),(1213,950359589014364275),(1214,981898531508961418),(1215,132506721845420),(1216,9150665986047520137248),(1218,1040445322906222615),(1219,9150670554525783654568),(1221,75264118786712700137881800),(1224,48384350666774),(1225,1117015867520909405),(1227,132503232192558),(1232,1918659564040838266886),(1233,1918673076490464280582),(1235,12765664863547799822362),(1236,132504104607790),(1239,1396172513025056790),(1240,569518312461471699435135221875),(1241,1666398390298755122),(1244,132505379938511),(1245,8302016736099458162803),(1247,13208332681418425950255),(1251,72544072590571531473723507),(1252,1540297598853333017),(1253,47834259308566),(1254,62126769430560),(1257,1085491220020134095),(1258,238048629981216),(1259,7674777839162485899286),(1260,7584055356),(1261,63779392602162),(1262,8486470663288824971407),(1266,132506251927705),(1269,123708950945945),(1271,131954281717937),(1272,9150670557827942711496),(1276,8043753311868605218931),(1277,136904298930380),(1283,50032745381907),(1292,132506252378321),(1300,12765664862997775507482),(1301,136905573990569),(1307,932338592495231022),(1309,136903225057395),(1312,1121520016703504534),(1314,175926222782493),(1316,65893541421349664530628668),(1320,132506722214096),(1322,1040449725517127830),(1324,114363102093451),(1325,981902930294153331),(1328,16711688364),(1329,1085494518957400233),(1332,1080969476370210984),(1333,3408064),(1335,9187519000082476769395),(1336,9187460451637516640371),(1337,8486322025807008301102),(1340,126458401448087),(1341,131956429406289),(1344,1035951067315855456),(1346,12765664862997775097882),(1352,8486466158589753508040),(1353,75264635363109005894017224),(1354,1121520017039089872),(1355,981898531509198990),(1356,130307229155533),(1358,1103501769634365555),(1363,63229502742570),(1366,127005875298350),(1369,75264118786712700272099528),(1371,544755279439118144216222564490),(1375,98416425255046),(1377,896338109720951423425948680234),(1378,75264487744112722489966707),(1379,1085495067505451150),(1383,10551947485560401297437),(1388,100616522227758),(1399,981884784526180375),(1400,111834788980404120722473010),(1402,13825630351),(1406,1121523865396904051),(1407,64987511238522682488291475),(1412,75264524642109967228846280),(1414,13208386727914704134223),(1415,190221619183645),(1416,2957639),(1419,1008927826593300680),(1424,8121131123),(1429,869289297358061601),(1432,911198831170329078187952701488),(1433,1711434386572714076),(1434,127008761258150),(1436,968358042658750598),(1438,1085491220020101280),(1439,75264524642109966758838415),(1442,132506990280785),(1444,7969808679346279465096),(1445,1080930438875078768),(1448,175926222913565),(1455,136903762043084),(1458,8486484176278274039822),(1459,1121528812863561843),(1460,128104447197230),(1466,7261716725888061932480330596040783),(1467,10201079841),(1470,10403111055),(1473,529901812135089093925043077267),(1476,981870487184015392),(1477,1044962122311327951),(1478,8486479672687237652682),(1482,97318255845422),(1483,1288077325875019790),(1492,113809051148334),(1496,1499200),(1497,132506722107595),(1499,121510196502728),(1502,1035913683047817277),(1507,1040449725315375251),(1513,13355960685452182904911),(1514,1612351895497400358),(1517,13873037007708346065012),(1518,63229167198250),(1521,1121528813870399686),(1522,9150593986729276547159),(1524,66497856869814173953056908),(1528,1396163716932059174),(1536,1747432393037717551),(1538,222657211752454),(1539,123709890822301),(1540,1013428677374443677),(1542,1819489987075645487),(1559,972895730300936330),(1571,1040455773166624934),(1577,8855446083207043825806),(1581,977399330801049742),(1585,127008760782983),(1589,8486511180284925698087),(1590,132505044328590),(1591,1121528813870399654),(1594,1013428677307007133),(1595,121510666264714),(1596,1049465171377447046),(1598,1035947225669755014),(1601,13824811023),(1618,8523413693231168536710),(1621,127008760193063),(1639,9187519004480523329683),(1647,1035927977571672118),(1653,1013429776415981724),(1654,123705796304985),(1667,1085491220020134100),(1671,16108036313),(1678,9150548930945954291766),(1690,1085491219280551951),(1692,981898531710288010),(1698,927841582420713487),(1702,1441218405574549536),(1710,8523413690482456576143),(1714,96768432914478),(1716,9150666051479267508390),(1727,981870491076845706),(1732,16643956851),(1736,14630494237),(1738,1116992770998689846),(1753,126456051392551),(1758,1008926177123631179),(1762,11544101013),(1771,170430141227046),(1778,224306882388040),(1807,891425031574052344718489354278),(1811,9150670554526656102568),(1817,1918673077040220094479),(1827,1010267275345448851108805279782),(1835,96768164479022),(1838,96768433111086),(1841,1121528813870096557),(1843,1288129559388676128),(1848,106114953125934),(1851,83568722632727),(1852,1040432130646196270),(1864,981902378725490711),(1876,131955220652110),(1878,132506721951920),(1880,13208386727914703872047),(1901,72846488427326089379152024),(1913,132506654875817),(1914,72846304009446391815987376),(1935,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c21083950f19 0x8dc03083ab055e 0x1d4442b80c28087 0x281c32289290e02) (w 0x20cc6de881d0ae2 0xd4021800d107a 0xc7c00b805705ae 0x5e34a853a801b)) (q (w 0x24a40ad817115dd 0x2edc1f640358ae2 0x10cc62d812d0d0a 0x16e55388348087) (w 0x41444781070f31 0xe92030c5cf0f2a 0x91c2108063172e 0x1d842b889290f42))) (q (q (w 0x7f43d3406b8f16 0x194a039c645112e 0x1cc06c818f047e 0x191444b8a970682) (w 0x1e02039c1cd0612 0x18c0ad817100ce 0x24a403083bf00e6 0x343d4805b0ae2)) (q (w 0x18c0b84061839a 0x16c030806a80cf 0xb5c05881cd0f52 0x1e843d8847680c3) (w 0x1ce15f8e7080d7 0x1cc184865301b1 0x8cc1a0835f00d6 0x1845d4820d152e)))) (q (q (q (w 0x15c43228715112e 0x18605881cd05ae 0x103410c8b9501d1 0x1e9a030c00d00c2) (w 0x356322875117a6 0x1ea402d806103b2 0x2da206cc2d7039a 0x26a41d6897f00ee)) (q (w 0x261c0e18e5681c7 0xb6457a80e992fe 0xe2c06c80e31586 0x1b640588323039a) (w 0x18432287510c06 0x16c41b40d985ae 0x38e147827e80b7 0x19143a880d50395))) (q (q (w 0x3560e6805b03b2 0x24a40ad80350bf1 0x5dc07480630ae2 0xd605e89a902f2) (w 0x19143a886111585 0xfcc06787e881eb 0xce42f387a11d22 0x18c012815b008a)) (q (w 0x3d411980e906c2 0x36400380d5006a 0x1842b889290e02 0x3416b81cd0646) (w 0xd60ae8a72804b 0xd4022c1650015 0x28da030c209015e 0x1845d480d5876a))))) (q (q (q (q (w 0x6cc49c40618412 0x1ec206ccd6508de 0x19d44ee818d057e 0xd40b280f708de) (w 0x364031815b0176 0xa06cc5711252 0x1cc19c87a10f62 0x24e46b280270056)) (q (w 0x1cc3d84027800e 0x18c115815b006a 0x1eb403080d9004e 0x15c438a8929004a) (w 0x3972013c2d7001a 0x1e741dd818f05b2 0xbcc178825d15e2 0x180c36c87ad002e))) (q (q (w 0x191444b86990d92 0x9c012878b0ec2 0xae4d4810a804f 0x29444e9848f10d5) (w 0x203201ac40d0816 0x1e64030c65300f2 0x42c119882d006a 0x943d680270056)) (q (w 0x9618f82d7001a 0x92013c3bf0fe1 0xd7c1f7403585de 0x2a9c3d340799752) (w 0x27454e40f58f52 0x82406a80ae8227 0x9408083a1015f 0x121a06ac2d7006a)))) (q (q (q (w 0x28c030412b8cea 0x18c3d68107056e 0x1e6444781590f42 0x94080800d072e) (w 0x15c438f8929006a 0xb5c06a86450ea2 0x6cc4f2812880c3 0x35943cc882d0f02)) (q (w 0x223c0ac80631272 0x15c44948101001a 0x9401a82d700c2 0xd673387a0804b) (w 0x245a012c025063d 0xd044be406195ea 0x10845ca80a388f2 0xbac02d8335019e))) (q (q (w 0x2f42b88715039a 0x31d41c687a281ab 0x33c30081330f2a 0x180c3bc815f046e) (w 0x3543d680af00c6 0x8243cc823702be 0x3fc006802505ae 0x35618f800d004a)) (q (w 0x11145ba814f0e79 0xc0ce840f11ee 0x154427883f30f5a 0xb5c07c848f0a9a) (w 0x57c00680bd019e 0x940168799046e 0x15c438f87150e02 0xe06a8645112e)))))) (q (q (q (q (q (w 0xbfc41a8343103d 0xb5c06a82370f52 0x94001826b0f5a 0x4843ec4003801a) (w 0xe001831e804b 0x2982039c0731e3d 0x48600180d58646 0x2bc5398ba90089)) (q (w 0xc341ab40458412 0x11406c8007031a 0x48401582c1058e 0xc7c006800305ae) (w 0x223c1648780800f 0xc00381010f32 0xae0318054800f 0x15406780630145))) (q (q (w 0x1c5402d80270842 0x9e3d082090ae2 0xe2c57f8ab702f5 0x11a430d833d08b6) (w 0x2a4c56281550c2e 0x9c25b8a71049a 0x73419182ed05d6 0xc16b80070412)) (q (w 0x2ec1274027801a 0x15442c84b714e2 0x3401380af00c6 0x1e62013c2d70006) (w 0x116c54940458102 0x12dc52d85610bda 0x2bf41c089f88103 0x2044c58a950676)))) (q (q (q (w 0xd0c0ec4081896e 0x7340d740a380b6 0x1a643cc80cf0146 0x2043d0874f056e) (w 0x29ac0068003004e 0x120a013c2d7000e 0x44c54a80af07ca 0x29c4549815505de)) (q (w 0x15c44948035096e 0xd404081ac806b 0xc00680270202 0x10c57f402785ae) (w 0x6341c582ed0152 0xa441784035972a 0x110404b818d0103 0xd459c848708b2))) (q (q (w 0x290201ac209001a 0xb8c01a84e51afe 0x118403c82671812 0x1c25b8a71152a) (w 0xd24104818705ae 0x9c001800d081a 0x2a4445683a8806b 0x10345b389d3063a)) (q (w 0x154087876680f3 0x1e6424782090f42 0xc10482d700f2 0xd601a8027001a) (w 0x74c20880b1076d 0x116c3168a2b0bbe 0x2d9c4c58ab31152 0xb0c0264097896e))))) (q (q (q (q (w 0x20b4076818d04ae 0x63416182cc809b 0x61c085882d0bbe 0x395c0c78dd68147) (w 0x28c0e68ac3009a 0x1b242b88715030e 0x13607c848f0d32 0x103c2be8b0d0f4d)) (q (w 0x1342a58c0915fa 0x191444b874f16ce 0x1c53589350f32 0x54c07c848f00c6) (w 0x25c3d08055035a 0x3400182d7004e 0x11434c4007806a 0x1e003831e804f))) (q (q (w 0x57c2a6824b0aa1 0x61c530826a806b 0x340018007006a 0x3e44a38990808b) (w 0x123c26489fb0f62 0x34001804505ae 0x1c016823702be 0x253c3e54003863e)) (q (w 0x14ea003c809101a 0x15c022c2f30a12 0x2ac050404d863e 0x68405b82d50086) (w 0x15c0e380db1376 0x2c400689eb063e 0x156001839f0716 0x2dc0ad80bb066d)))) (q (q (q (w 0xe2c02a824700c6 0x24a416b80b105da 0x156001839f0ae2 0xe443ce82d90205) (w 0x13402a82f1012f 0x1a64371839f00ae 0x3714050404d8006 0x2ec0e380430342)) (q (w 0x18c44782471a72 0xe2c02d8171020a 0x73419180b105da 0x1e5416b839f001a) (w 0x10e001831f009a 0x11602b804505e1 0x1b8c0218097063e 0xc1cf80570d32))) (q (q (w 0x13607280028087 0x120c15483e501a5 0x2a7454a86171482 0x29c45498155158a) (w 0x15618f84b70482 0x33ac05c84c105a5 0xaf40bd800b0566 0x91c031815b0176)) (q (w 0xc7c2b88929073e 0x15402682f106fe 0x10c15d82d7001a 0x40a02dc00300ae) (w 0x15c178805b14d2 0xc021804d0576 0x9e415281ee80b7 0xc021804d00b6))))))) (q (q (q (q (q (q (w 0xc02b800d05ee 0x71c05b82188087 0xe7c0588391001a 0x2e542f4405b8006) (w 0x2c402d824718f2 0x10341a68003073e 0x29e4156405b801a 0x294410c89d3026a)) (q (w 0x102c2f4809b06d2 0xb5c1a6805b022a 0x16e006840d0006 0x29c42308c090e51) (w 0x7a42068057096e 0x25e001831f001a 0x1e45c6862b1765 0xc7c00681e9081a))) (q (q (w 0x1c4636810c80f3 0x103402d809700f2 0x10e001800d0086 0x9742fb83b113b5) (w 0x1e60e680f480b7 0xe1c3d04097863e 0xab405d82308147 0x2ae56c800a8153)) (q (w 0x26c2057c25d0145 0x8cc72e8ad90556 0xb402282790c22 0xc7c3228751056e) (w 0x19c3ca404580ae 0x684119837f1aca 0x19e17980a90df6 0xc4418981690319)))) (q (q (q (w 0xbc403381630f2a 0x19143a882b70d32 0xf140578057063e 0x1e2c44b8761008a) (w 0xb5c04b831f0c8a 0x1422022c0030086 0x1c7401a406785e6 0x19c1784035801a)) (q (w 0xa9403e861080cf 0x1d4415b803500ce 0x13418f82d70c8a 0x10c0018057008a) (w 0x6840768986808b 0x2a434c40678646 0x179c2da804680fb 0x18c4118b6507e6))) (q (q (w 0x265c1c880e90132 0x19c03e825d04e6 0xc8c05882d71586 0x1d4402b826b039a) (w 0xc7c3c587610c8a 0x10c001800d008a 0x215c50380c2808f 0x2044404880d072a)) (q (w 0x1d442b887011252 0x8cc71340678c8a 0x184a03ec2f30df6 0x232c19d82b909e2) (w 0x18c4118b6507e6 0xfac6b289b10b6a 0x265c56c82ab02d6 0x974139827903ca))))) (q (q (q (q (w 0xb5c033807d05e2 0x1d8402387ad022a 0x15c13580430f16 0xc0068045063e) (w 0x1a644ea8066808f 0x9ac02182f105e6 0x3416b831f00ae 0x114023804d0006)) (q (w 0x10c15281e48087 0xc0228047009a 0x3592022c2ef0087 0x14ec37d823305be) (w 0x542023c5711252 0x2ef203ec2ad16fa 0xfcc1a08b3112b6 0x14408e8a59034a))) (q (q (w 0x15c48b82330016 0x1eb4001839f0f52 0x121c1234051831e 0x19540ac848f00c6) (w 0x1440048095013a 0x40402b804700fa 0x1d542b889290086 0xb5c32288970c06)) (q (w 0x1143d68003073e 0x78c01b832a812f 0x10c1cf8097005a 0xb646b240378006) (w 0x40404bc15900c6 0x15c449480450086 0xdc15b86990dc6 0x15c322875105ae)))) (q (q (q (w 0x2ac03e40998006 0x58c3ca8119023a 0xb5c01b82b70132 0x19143a8804300ae) (w 0xb402340378006 0x7bc1c8805103c6 0x10c0808057073e 0x225c3018755008a)) (q (w 0xc01b82790c8a 0x15c56c80f2808f 0xf144a7840e80a3 0x49408e87951362) (w 0x223c05d80510722 0x15c438f80450202 0x10c13c8645112e 0x1460018037008e))) (q (q (w 0x941ea89b30105 0x11c028802d046e 0x225c3b0803704ba 0x15c00686450f16) (w 0xc7c02181010006 0x359416c8066804b 0x15c0ac80630432 0x1a6437185711252)) (q (w 0x10c08082d7063e 0x11402b802504d6 0x91a012c00d0006 0xb5c02a81e305be) (w 0x10c080800d073e 0xc2b88929004a 0xb5c04b82b6806f 0x24a43718751006e)))))) (q (q (q (q (q (w 0x15c2b886990c8a 0xc02280430202 0xb5c01a83ca806f 0x3401b802d01fe) (w 0x10c080800300ae 0xbd201ac31f004a 0x15c4494815900c6 0x9ac02682bb0202)) (q (w 0x340218025006a 0x1aa001c00300ae 0xd04070818d057e 0x12b41918a97044a) (w 0x2dc2bc400d8aba 0x15c42ae8715001a 0x249421081c8801b 0x1c543d088ab17ca))) (q (q (w 0x2dc2bd40258ae2 0x12b40128341152e 0xd600182d70aba 0x3600182d70019) (w 0xc1c3f28acf1019 0xa8200bc795002e 0x27ac3d8806b1956 0x1b8c36480170f32)) (q (w 0x15c434c89290e2a 0x157400184ad0f42 0x3601a800d05ae 0xbac19a80ed0af1) (w 0xd400680ff02be 0x3618f855d0006 0xb5c3cf80a50f45 0x3600681cd0f52)))) (q (q (q (w 0x14ec284837f04a9 0xc7c17981bf065e 0xc00682f10002 0x5e03b8e56801b) (w 0x203201ac2ed0019 0x1d7c0514037820a 0x1e8406782a30d82 0x63c3cc855d095a)) (q (w 0xc16b81bf1ad2 0x157401a800d04ba 0x97414e87988087 0x35a40c786990d92) (w 0x116006855d0006 0x38413f8af51271 0xc02180450312 0x3618f8035001a))) (q (q (w 0x2cc38d843b1705 0x101c4dc83a900be 0x2c419180031db6 0x52201ac04b05ae) (w 0x5f42098b17078e 0x11d41508d1c8087 0x15c434c87150d92 0x30bc20c856d0f42)) (q (w 0x28642a3854908d6 0x395c0c7856f0086 0x8141c5803515ea 0xa54149804b0bce) (w 0x25fc15f828f0b26 0x2f44d4818d065e 0xc8c00680031de6 0x2a5a01ac55d0162))))) (q (q (q (q (w 0x10e1ae8c47016e 0x11672b856f152d 0x179c02280b71ab9 0x90a023c32312fe) (w 0x2d243d8404d97ca 0x25bc02685290176 0x1363d084cb02fe 0x91468380fd0999)) (q (w 0xcf41de8be9009a 0xfb41c783a90782 0x2a5c1ad83410bbe 0x11c1198b9501da) (w 0xbac31d80430062 0xd405882d70096 0xe2c19181f5031a 0xc006855d045a))) (q (q (w 0x1362848a488063 0xb3a028c3850fcd 0x1da45ed405593ca 0x181419186030b42) (w 0x17e01a800d0f3a 0x20ec2d08b450ee9 0x1543ce805f1086 0x3402582d7006a)) (q (w 0x1f2c01b8006806b 0x156082894e806f 0x19e3f387eb0f8e 0x209441d80550fb5) (w 0xb5c018803500be 0x20341a188088063 0x15605e8722806b 0x34018805f82be)))) (q (q (q (w 0xbcc1bf804c8063 0xc0ee832f0f5a 0xc9427f8362809b 0x1ae16b87cb101a) (w 0x3417882d70099 0x3bc19f404d8062 0x2bd423589711372 0x5e411080fd0a3a)) (q (w 0x63430c82d101f6 0x359416b809f0126 0x2f44d480e3051e 0xc4001800d03ba) (w 0x103455f80c480fb 0x7042f08ef50206 0x1dc1a840838006 0x77413f818d0012))) (q (q (w 0x2ec43140778006 0x35940e280630672 0x2c3ce87990b42 0x97403b818b04ee) (w 0x1f416b80830382 0x157402680030062 0xdbc3f64077801a 0x63c1d187988107)) (q (w 0x265c1a88e5d00c6 0x1e8400181dd031a 0xcb419289b2812f 0x1b0435f875f0db2) (w 0x1e8204cc0cf0546 0x2643cc40838106 0x7bc081818f0466 0x97404b82770016)))))))) (q (q (q (q (q (q (q (w 0x1eb400181df0f42 0x1f94067806a812f 0x1afc12f8d6480d7 0x33c431829f00c6) (w 0x1e8404b803500a2 0x97403e82d700ee 0x17c018800d009a 0x1cf2006c31f001a)) (q (w 0x24d4542403189fe 0x196401887ea806b 0x7040d640318f2a 0x17e177800c809b) (w 0x9f449a89a717c9 0x1bbc06786890d16 0x1fac04187e480ef 0x1e844b780770fea))) (q (q (w 0x1f60ef800a80ef 0x48c092804d0015 0x157400681010006 0x46408e807c809b) (w 0x16dc27f861280fb 0x1e5432c87f10fd6 0x1eb425687a100fa 0x17c00681010006)) (q (w 0x255a03ec04d0aba 0x1e6408387a5057e 0x20e2b888e51ce2 0xdf43ca8b51000d) (w 0x7046b282330106 0xe5c0ac87a100c6 0x340808003111e 0x24a4026855d00be)))) (q (q (q (w 0x1a6437185710e3e 0x77c1ba407d80fa 0xd43e340838006 0x5641d186890fd6) (w 0x63c0318bc70f42 0x39746b2891706fa 0x20c00181df0202 0x2b1a01ac00d00be)) (q (w 0x25e49c83ef0ade 0x18c3d0885b00d5 0xdf403b840d012e 0xd411989a90bc2) (w 0x3408081df0106 0x1574001805f00fa 0x340308d64806b 0x1f6a030c03500be))) (q (q (w 0x194c41d8825129e 0x18c42d4007800e 0x1d40e089390796 0x1c08c811d0016) (w 0x13403082331352 0xc03e855d006a 0x1e02f800d0202 0x2c843d484ff1281)) (q (w 0x20c1be87950f46 0x17c00181df0f5a 0xdf43ec4035801a 0xc173837c809b) (w 0x103c51487a280c3 0x1c7c11b802d0202 0x1cc0cb40778ae2 0x157402f806100ee))))) (q (q (q (q (w 0xd60068007006a 0x157401a82e70099 0x154003800d0006 0x1e18f800702be) (w 0x1c0008aad0af1 0xac4418400d8006 0x1b74386886d08ee 0x11c119832d0db2)) (q (w 0x34416b804b0e46 0x2c0e380bb194a 0x15f41c183410052 0x298c2ba81e106d2) (w 0x15c19180b10aba 0x1c0068aad1762 0x2ec43040298006 0x18c11989230e46))) (q (q (w 0xa473c8e5d03ca 0x345568bb100ae 0x1e18f8003000e 0xa4c03d804f0599) (w 0xb0413b80450596 0x10c19181b7031a 0x1574001800705ae 0x216416587b0801b)) (q (w 0xb5c021800d00c6 0x1c19180030aba 0x1a643418050801b 0x15cc687848a8053) (w 0x15bc23d895c806b 0x29bc0508433006a 0x15cc6878c2e806b 0x10c2b7874c8087)))) (q (q (q (w 0xa4c01487a1006a 0x9dc058818f0596 0x6dc0c682c105ae 0x1c19180030aba) (w 0x2c40068017001a 0xb044f7400d8716 0xa6308806a802f 0xc8c0db80170319)) (q (w 0xc00680070aba 0x20dc2db85d4801b 0x14406789cb0842 0x15f41a086030eaa) (w 0x15ec16b87a10466 0x8b40e082050aea 0x5e2ae800300ea 0xbec65280ed03f1))) (q (q (w 0xe2c006802d01aa 0x15740db818d002e 0xbbc1918003000e 0x19444e380de801b) (w 0x444038800a802f 0x40df8357031a 0x96a01ac003001a 0x62c00581030582)) (q (w 0x1c00081bf006a 0x295201ac00d0006 0xc4c178835512f6 0x10e1ae8271031a) (w 0x52463b804118a5 0xbc412e80270402 0x1e842ae81bf06fe 0x39740c78262804f)))))) (q (q (q (q (q (w 0x301c3d881490402 0x24c01389eb0f32 0x6341bf82f104ba 0x10c2ae81bf0b2e) (w 0xb5c0068003000e 0x1a004c0350012 0x9e2ae8003199e 0xa2015c02b1ac9)) (q (w 0x1e84015823301ee 0x15740df818d004e 0xd400680030012 0x2413b80808013) (w 0xd5a004c00d006a 0x161c3d2402786fe 0x123c02c814909e2 0x1c2438b5f096e))) (q (q (w 0x2fc402840298626 0x63c34c86c9006b 0x24c01487a1194a 0xbc41aa825d12f6) (w 0x6fc013818d0626 0xb5c00680030aba 0x23ac30e40278012 0x25bc197832103fe)) (q (w 0x3a014c003000e 0x121c247853f12be 0xa4178835512f6 0x15740df802712de) (w 0x15c4472800d0006 0xda007c2d70012 0xbcc0c6830d0d2a 0x1b8c001855d037e)))) (q (q (q (w 0x25ec52040298d32 0x3c01482f106aa 0x2416b800d000e 0x7fc015400f804e) (w 0x6fc007818d05e2 0x9e00680030aba 0x9c014c25d0069 0x1b243d08ca5031e)) (q (w 0xc2ae8699001e 0xbc2004c00905ae 0x340048291051e 0x5a007c37d0013) (w 0xc43d04017978e 0x15741ba800f002e 0x3e00481010006 0x8cc07b8611006d))) (q (q (w 0x24a40ac80631aca 0x6fc1be818d0ae2 0x3c08080030aba 0x5e006800906ea) (w 0x223c06082c30f25 0x5c1be80670202 0x1c004800f06ea 0x24e40008c628013)) (q (w 0x17140dc400180ea 0x1c03780ff001f 0xdfc01482f0802f 0x8dc34c86c9031e) (w 0x6e412a8036804f 0xb5c00b8ca5004e 0x24016855d037e 0xc003800d0002))))) (q (q (q (q (w 0x28a40dc84a4804f 0x15c438f837d081e 0x9c0808375002e 0x40048237005a) (w 0xc7c0018007001a 0xd5404a89168003 0x28ec59f8b09027e 0x80c731809b06a2)) (q (w 0x15741178333031a 0x24da004c003063e 0x10343d0824312de 0x25da006c5ad028e) (w 0x90c390896f1712 0x4041be800d01e2 0x89c247828f05e2 0xa444bf8a610466))) (q (q (w 0xd0403a80090316 0xb5c5f1835b045e 0x418f85910aba 0x602000c003000e) (w 0x80423383650256 0xab41c182e903de 0x76c15e8057043e 0xb5c3158b3503c2)) (q (w 0xc7c72e855d12c6 0x1c55682b301ca 0xbc2004c0010006 0xaec00482a706fe) (w 0x26000800701ca 0xd9432b828d14f5 0x2ec10f81ef02f6 0x15f4004816d10c2)))) (q (q (q (w 0x76c0f08963166a 0x2ec402b831f0aba 0x39741198063057a 0x1c15980d301ca) (w 0x43d48003155a 0x2ec45bb83a08013 0x34c0048101057a 0x455680070566)) (q (w 0x39472e83cf0006 0x455682bb0566 0x1eb2000c003000e 0xe17987a90446) (w 0x1e84243848f10f5 0x36242f985f5075e 0xbc41aa825d12f6 0x1d8403c82d70006))) (q (q (w 0x1ee443840038f16 0x1e3c5866b053a 0xbcc3ca8d9113b1 0x1e62004c7a9061e) (w 0xbc412e82c9000e 0x1e400182d70012 0x260440940038002 0x9843858130800f)) (q (w 0x2444d1866717a6 0x4241ce80cb019e 0x22642c0858303aa 0xc0412c8199154e) (w 0x273432288971022 0x244e687e48013 0x36535875f0e9e 0x1ea200bc2970511))))))) (q (q (q (q (q (q (w 0xe0018001001a 0x8dc6eb8db30001 0x363c5866b0f32 0xde411d40038006) (w 0x1da434a86250c4e 0x98414e40278db2 0x19940ca81848053 0x32c0ea81cf0aae)) (q (w 0x225c42c851b073a 0x66401487610c8a 0x14ca015c78b0cd6 0xcf446583f305ae) (w 0x23940ba8c6d0432 0xc632288970ae2 0x2f7447e81f31c65 0x155c13481951346))) (q (q (w 0x1a403680310046 0x225c014802b00c6 0x1e2c3b0866b0c8a 0x391a011c0010332) (w 0x32c0de81d50cce 0x2164480851b073a 0x6642b2878b0ec2 0x1eb2018c645112e)) (q (w 0x301421440238046 0x16343a287490e0e 0x18944ed844706f2 0x1da40c8829b10d6) (w 0xd606586050c06 0x8744d181bd0c49 0xa601a80290436 0xbc2011c0230f4d)))) (q (q (q (w 0xec4d040359d5a 0x2f742d980150b7a 0xee42fe40158a36 0xe2414288db0c7a) (w 0x6c44c4037811e 0x56411480370336 0x1de42b8892910b2 0x158c3c587610be6)) (q (w 0x180c3b48645112e 0xa146f288da806f 0x8641c486670fda 0x18c03480651a8a) (w 0x17cc2b1808f006e 0xe9466f87f51b2a 0x225c3b080230fde 0x180c322878b0ed2))) (q (q (w 0xd3a01dc0030002 0x26fc2b283711bae 0x34d429940418332 0x1161f7804387e6) (w 0x102018c5570061 0x10633386f70aae 0xa8200ac9a30029 0x3ac444c837106ee)) (q (w 0xc403680650aae 0x225c30f85cb0332 0x43c5866b0c8a 0xee001803b0f4e) (w 0x6c1b881bd0b1d 0x11e44c80e70436 0x4ba01dc03b0f31 0x2044485816302ce))))) (q (q (q (q (w 0x1e6406789ae8097 0x43c5866b046e 0x1efc39d8848809b 0xc9c0c682c5058e) (w 0x180c3b4804d0096 0xec11b815f0006 0xbc413b80e28007 0xee1858aa7039a)) (q (w 0x65413480690029 0x213414b8af10056 0x191444b82830076 0xb043d3878b0ec2) (w 0xae1b88090802b 0x1e2c3b087510011 0x1e00380098c8a 0x187c00480171025))) (q (q (w 0x19144868199000e 0x21144598810800f 0x180c36c8015000e 0x1e00180010f32) (w 0x102004c0c70041 0x664004806900da 0x225c37689010072 0x1e9c3c5866b0c8a)) (q (w 0x22e43ce40158002 0x24018806900ca 0x1e2c33585cb0506 0x187c00a82c10332) (w 0x1e9c00380030046 0xc12003c7990002 0xafc16b805d1cee 0xb40af82c10e42)))) (q (q (q (w 0x15c438a8723046e 0xe00180070f32 0x9a003c00d000d 0xb6c3d640098c0a) (w 0x3ac40158898801b 0x1e9c0cc8645112e 0x223c105815900ca 0x434c86910202)) (q (w 0x12b200ac799000e 0x1bbc4c24017823e 0x8634c8691111e 0x400b8c630295) (w 0x8e01787a0802f 0x8f411c80091099 0x45a013c6030c22 0xca41cc8395148a))) (q (q (w 0x1f0425f848b0682 0x31c05d8611047a 0x1e4a015c0cb0182 0x1c04015879d0592) (w 0x2e5c3d081590dc6 0x216406085711252 0x2022015c0010d32 0x20843db89cd0592)) (q (w 0x442c80c10056 0x45a015c0011906 0x24a42828157007e 0xe9a018c5710e02) (w 0x2ccc0ea83dd09f6 0x210c3c38dbd1066 0x1c0401882d7020e 0x32c06386030ef2)))))) (q (q (q (q (q (w 0x15c4494815910b2 0x2d2c01440318002 0x1b243ce8031109a 0x157c01386030ed2) (w 0x32c06386990d5e 0x5645cb87a110b2 0xc600085711252 0x5cc0a280a70631)) (q (w 0x13c409b82f30f9a 0x20243db86130c7a 0xc475487f3104a 0x21640ac80c10202) (w 0x180c3bc85711252 0x320c000855f004e 0x9e00080150056 0x1b2440b86050051))) (q (q (w 0x1a6435786030ed2 0x872015c0cb018e 0x243d640319346 0x180c2af86110472) (w 0x123c3bd40098002 0x264c42183950b0e 0xb5c08382b11076 0xac779811b0afa)) (q (w 0x180c3b4855f0012 0x40ac81ab0b96 0x2e5c3d088590176 0x262ae85711252) (w 0x243f980291049 0x2e5c0ac80c70196 0x15c4494855f10b2 0x1da434c86c90d5e)))) (q (q (q (w 0x15740d585cb0c06 0x540138c830002 0x5c01140098002 0x27343ce40238aba) (w 0x275a013c7a90002 0x22ec2ea83f30422 0xa630187550b6e 0xb1c08d857d0f52)) (q (w 0x196c27d868e8057 0x9a459985890b7e 0x28c3d68b210f46 0x1a4032802905ae) (w 0x1e2c3b086030ef2 0x18c01081530056 0x9c011855d002e 0x1ea400080150012))) (q (q (w 0x2e2c0e181f0802f 0x8540064021988e 0x216416b879d0f46 0x1e8406780170356) (w 0x54004855d0042 0xd04022400d8002 0x2164012872700c6 0x1e8406781ab0c06)) (q (w 0x1e8a011c55d0042 0xb843ca838f0c92 0x8c024802f00c6 0x843d0800d05ae) (w 0x2400080170aba 0x2ec4004c799002a 0x564e68000801b 0x245d880178f52))))) (q (q (q (q (w 0x8e01b88cc8043 0x86c08081d10d59 0x8cc0fb8c8305e2 0x398c15482a5027e) (w 0xf8c0c782b3031a 0x242ae8c6f0576 0xc2013c0010042 0x8e4600869d033e)) (q (w 0xdc4588834e8053 0x84c44c8bd51c3e 0x1aca015c55700d2 0x63c0c982ad0c16) (w 0x2ec0428229008e 0x8e4015885902b2 0x15c44948557046a 0x1d8439f86990d5e))) (q (q (w 0x18e45ee402b8f16 0x17cc017c20f0a12 0x11c0c782ad04ba 0x2143d385570452) (w 0x184435787610176 0x1a643c587570416 0x172c5d8806d0c3e 0x24013879f0002)) (q (w 0x1a7401e40278042 0x8e46068c010cca 0x8742d585f28063 0x6c00c826d0652) (w 0x6660080290d6a 0x6200dc0270f59 0x1e2c3b085710e02 0x6603686990d5e)))) (q (q (q (w 0x21400d8d4d0c0a 0x1d5c10586110dc6 0x42af82990d32 0x6e3cf800d0012) (w 0xb6c046808b1365 0x1e2c3b0888f10b2 0x21c04489da8053 0x64c1818508806f)) (q (w 0xa041148235008e 0x1abc0368849075e 0x1d5c10580850d32 0x1a6400c82808073) (w 0x663ab820b010a 0x8e30285570045 0xe43028d4d0032 0x6634c86e300da))) (q (q (w 0x8c014803705b5 0x6440f88250fe6 0x4013801b001a 0x842e580090532) (w 0x1d1c0178e1e8033 0x1cfc30f860b0d26 0x184411c82350f16 0x73415280348037)) (q (w 0xa0410e81010466 0x63c2c886af02b2 0x2b1a013c55d18de 0xb5c01380630086) (w 0x1a6400080170b22 0x642b888e51252 0x1aca00bc00d0012 0x211414b81270036))))))))) (q (q (q (q (q (w 0x1d8442c89cd0176 0x16ec10b40278f16 0x233444c8bdd068a 0x6c10982110056) (w 0x5442282970c22 0x4013806500d2 0x56056861f07a2 0x33405f802b0f7d)) (q (w 0x14241818c0d0cca 0x49c1c88033057a 0x56414080bb010a 0x24a430f800110b2) (w 0x6e2e586990ae2 0x8442f385b50b61 0xfb41c786110466 0xb5c00d80630086))) (q (q (w 0x1d3c0068017002a 0x42b8888511ca 0x2400c80ad07a2 0x5640188610801b) (w 0xa406480cd05b6 0x353435785711252 0x256200ac6990dc6 0x15f43d6851f091e)) (q (w 0x4f200bc55d1716 0x20342108b0f1392 0x205c40582d704de 0x1c542af83d100ae) (w 0x6e00b85710e3e 0x6c3d680150f41 0x157c14c8001002e 0x64010800d0012)))) (q (q (q (w 0x106402d81d6802b 0x2c0f380dd0636 0x203a00bc1a3003a 0x17ca00dc0570e4a) (w 0xa403480370712 0x20f40118d4d0c0a 0x6c0dd80131502 0x1b8c14c800b0066)) (q (w 0x68c3c587610d32 0xba405a84e68017 0x12e4080812704e6 0x2a640ac8b3d14f2) (w 0x18c19e83c9079a 0x26ec465834d13e2 0x2054005840d0432 0x15c00081a3002e))) (q (q (w 0x1d842b889290042 0x6400680150f16 0x2454414400b8012 0x6ec0098a811066) (w 0x29444e9401386b2 0x10341a68c7918fa 0x2c1ac82d70026 0x640048021002a)) (q (w 0xb2403f4009801a 0x8dc1a187a28017 0x363cf800905ae 0x22009c7d90011) (w 0x60c00940159182 0x54009c00d0012 0x137c0318264802f 0x662b8871f0c02))))) (q (q (q (q (w 0x227c0028c631a71 0x941a0855d0272 0xb40058057001a 0x54000800905ae) (w 0x32009c013000b 0x62007c009001e 0x108408289cb0682 0x15c3cc80cf0f46)) (q (w 0x21ac4274015846e 0x1e5463a89eb091e 0x15c438a800f002a 0x3416b802d02be) (w 0x160048013000a 0x20dc41981611075 0x31ac073400f906a 0x3ac0fd883d10ba))) (q (q (w 0x1c54005800f0b3a 0x33c300802d0ae2 0x2e11b80570f32 0x1e8c2ce8ced134d) (w 0x1c06781010016 0x1c7c00b80570f32 0x416b80050ae2 0x6004823702be)) (q (w 0x57c016801f01ad 0x140808002800b 0x14c59587a30b4a 0x33c129848f09e2) (w 0x81c20688e30a9e 0x15c19380110f32 0x57c0068001002e 0x18f8009046e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h117 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1114 82),Z2028,(R Z2962 u123 123)⟩,⟨(R u1 Z411 1),(R Z1286 u81 81),Z2211,Z3439⟩,⟨Z618,(R u62 Z1510 62),(R u62 Z2341 62),Z3686⟩,⟨(R (R Z828 u72 72) u79 79),(R u98 Z1828 98),Z2653,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2076,Z3085⟩,⟨Z455,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2235,Z3505⟩,⟨Z654,(R Z1552 u126 126),(R Z2380 u126 126),Z3741⟩,⟨Z948,Z1882,(R Z2696 u114 114),(R (R Z3907 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,(R Z2115 u97 97),(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u15 Z518 15),(R u92 Z1433 92),Z2261,Z3574⟩,⟨Z718,Z1746,Z2459,Z3789⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1938 98),(R u62 Z2768 62),Z3936⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1239,(R u98 Z2157 98),Z3323⟩,⟨(R Z560 u79 79),(R (R Z1469 u31 31) u61 61),Z2307,Z3618⟩,⟨(R u15 Z778 15),Z1791,Z2598,Z3837⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4067,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2042,(R u62 Z2971 62)⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),(R Z2220 u123 123),Z3462⟩,⟨(R u15 Z630 15),(R u62 Z1520 62),(R u62 Z2349 62),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2664,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2086 u33 33),(R (R Z3096 u28 28) u59 59)⟩,⟨Z488,(R u92 Z1375 92),Z2241,Z3536⟩,⟨(R Z666 u79 79),(R (R Z1629 u28 28) u31 31),(R u63 Z2394 63),Z3759⟩,⟨Z961,(R (R Z1903 u97 97) u117 117),(R u53 Z2710 53),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,(R u34 Z2122 34),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u15 Z525 15),(R u92 Z1439 92),Z2268,Z3579⟩,⟨Z722,Z1764,Z2479,Z3799⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z1948 98),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3945⟩⟩,⟨⟨(R u15 Z317 15),Z1251,(R u98 Z2163 98),Z3328⟩,⟨Z565,(R u125 Z1480 125),(R u125 Z2312 125),Z3633⟩,⟨(R u15 Z784 15),(R Z1796 u97 97),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1132,Z2054,(R Z2989 u50 50)⟩,⟨(R u65 Z437 65),(R u92 (R u82 Z1325 82) 92),Z2224,Z3467⟩,⟨(R u15 Z634 15),Z1532,Z2359,Z3719⟩,⟨Z922,Z1854,Z2678,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4122,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R (R Z1181 u95 95) u119 119),Z2093,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z498,(R u92 Z1423 92),Z2252,Z3545⟩,⟨Z671,(R u92 Z1644 92),(R u63 (R u15 Z2401 15) 63),Z3763⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3923⟩⟩,⟨⟨(R u65 Z238 65),Z1223,(R u34 Z2134 34),(R u63 Z3270 63)⟩,⟨Z541,(R u92 Z1444 92),Z2276,Z3594⟩,⟨(R u15 Z729 15),(R Z1769 u33 33),(R (R Z2486 u111 111) u128 128),Z3806⟩,⟨(R u53 Z1032 53),Z1958,Z2878,Z3951⟩⟩,⟨⟨Z342,(R Z1260 u17 17),Z2179,Z3339⟩,⟨(R u92 Z597 92),(R Z1494 u95 95),Z2329,Z3641⟩,⟨Z796,(R u34 Z1802 34),Z2636,Z3863⟩,⟨(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u65 Z447 65),Z1341,Z2230,Z3495⟩,⟨Z650,(R Z1548 u126 126),Z2370,Z3733⟩,⟨Z935,(R u53 Z1868 53),Z2682,(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1187,Z2106,(R u62 Z3195 62)⟩,⟨(R Z511 u66 66),(R u92 Z1427 92),Z2256,Z3560⟩,⟨Z694,(R u98 Z1735 98),Z2448,Z3774⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R u53 Z2757 53),Z3929⟩⟩,⟨⟨Z293,(R Z1233 u72 72),(R u98 Z2148 98),(R u63 Z3274 63)⟩,⟨Z548,Z1452,(R Z2297 u61 61),Z3614⟩,⟨(R (R u15 Z748 15) u31 31),Z1779,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨(R Z1044 u17 17),Z1971,(R Z2884 u55 55),Z3958⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1273,(R Z2196 u59 59),Z3412⟩,⟨(R u92 Z607 92),Z1503,Z2333,Z3670⟩,⟨Z822,(R u34 Z1813 34),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u82 Z1107 82),Z2016,(R u125 Z2944 125),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1115 82),(R Z2033 u8 8),Z2965⟩,⟨(R u1 Z414 1),Z1288,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨(R u15 Z621 15),(R u62 Z1513 62),(R u62 Z2343 62),Z3688⟩,⟨(R u18 Z890 18),(R u98 Z1829 98),Z2654,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,Z2077,(R Z3092 u59 59)⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),Z2236,Z3506⟩,⟨Z663,Z1606,(R u63 Z2385 63),Z3745⟩,⟨Z950,Z1887,(R Z2697 u114 114),(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4139,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1205 u8 8),(R Z2116 u97 97),(R u63 Z3235 63)⟩,⟨(R u15 Z519 15),(R u92 Z1436 92),Z2262,Z3575⟩,⟨Z719,Z1751,Z2460,Z3792⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z2795,Z3937⟩⟩,⟨⟨Z300,Z1242,(R u98 Z2158 98),Z3324⟩,⟨(R Z561 u79 79),(R (R Z1470 u31 31) u61 61),(R u125 Z2308 125),Z3619⟩,⟨(R u15 Z780 15),Z1792,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R (R Z1072 u81 81) u117 117),Z1985,(R (R Z2907 u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4068,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1126,Z2043,(R u62 Z2972 62)⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨(R u15 Z631 15),Z1527,Z2351,Z3706⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2665,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1178 u119 119),(R Z2088 u33 33),(R u92 Z3117 92)⟩,⟨Z491,Z1381,Z2242,Z3540⟩,⟨(R Z667 u79 79),(R Z1630 u31 31),(R u63 Z2396 63),Z3760⟩,⟨Z962,Z1905,(R u53 Z2719 53),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1213,(R u34 Z2125 34),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u15 Z529 15),(R u92 Z1440 92),Z2270,Z3589⟩,⟨Z723,Z1765,(R (R Z2482 u111 111) u128 128),Z3800⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z1949 98),Z2859,Z3946⟩⟩,⟨⟨(R u15 Z318 15),Z1254,Z2166,Z3333⟩,⟨(R Z588 u28 28),(R u125 Z1482 125),(R u125 Z2319 125),Z3635⟩,⟨(R u15 Z787 15),Z1799,Z2623,Z3860⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),Z2912,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4075,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1135,(R Z2059 u72 72),Z2994⟩,⟨(R u65 Z440 65),(R u92 (R u82 Z1328 82) 92),Z2226,Z3488⟩,⟨Z637,Z1534,Z2362,Z3721⟩,⟨Z924,(R u53 Z1860 53),Z2679,(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,Z1182,Z2094,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z504,(R u92 Z1424 92),Z2253,Z3546⟩,⟨Z674,(R u92 Z1649 92),(R u63 (R u15 Z2402 15) 63),Z3764⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3924⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R u34 Z2135 34),(R u63 Z3271 63)⟩,⟨Z542,(R u92 Z1445 92),Z2283,Z3595⟩,⟨(R u15 Z735 15),(R Z1770 u33 33),(R Z2487 u128 128),Z3823⟩,⟨(R u53 Z1038 53),Z1962,(R Z2880 u55 55),Z3952⟩⟩,⟨⟨Z345,Z1262,(R Z2191 u59 59),Z3341⟩,⟨(R u92 Z601 92),Z1500,Z2330,Z3642⟩,⟨Z815,(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z2934 u59 59) u61 61),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1154 u31 31) u55 55),Z2065,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u65 Z449 65),Z1355,Z2231,Z3496⟩,⟨Z651,(R Z1549 u126 126),(R Z2376 u126 126),Z3735⟩,⟨Z936,(R u53 Z1872 53),Z2690,(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1189,(R Z2111 u97 97),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z512,(R u92 Z1429 92),Z2257,Z3561⟩,⟨Z695,(R u98 Z1736 98),Z2453,Z3784⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u62 (R u53 Z2761 53) 62),Z3930⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R Z1234 u72 72),(R u98 Z2151 98),Z3317⟩,⟨Z554,Z1453,(R Z2299 u61 61),Z3615⟩,⟨(R (R u15 Z749 15) u31 31),Z1780,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3832⟩,⟨Z1051,(R Z1979 u55 55),Z2897,Z3959⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1277,Z2198,Z3417⟩,⟨(R u92 Z608 92),(R u62 Z1504 62),(R u62 Z2335 62),Z3680⟩,⟨(R (R Z824 u72 72) u79 79),(R u34 Z1815 34),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u82 Z1108 82),Z2017,(R u125 Z2955 125),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),Z2039,(R u62 Z2966 62)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R Z2218 u111 111),Z3456⟩,⟨(R u15 Z622 15),(R u62 Z1515 62),(R u62 Z2345 62),Z3691⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),Z2655,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,Z2080,(R (R Z3093 u28 28) u59 59)⟩,⟨(R Z484 u2 2),(R u92 Z1369 92),Z2239,Z3517⟩,⟨Z664,Z1620,(R u63 Z2390 63),Z3756⟩,⟨Z952,Z1893,(R Z2699 u114 114),(R (R Z3909 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1208 u8 8),Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z522,(R u92 Z1437 92),Z2266,Z3577⟩,⟨Z720,Z1754,Z2472,Z3793⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1943 98),(R (R (R Z2800 u114 114) u117 117) u126 126),Z3938⟩⟩,⟨⟨(R u15 Z314 15),Z1247,(R u98 Z2160 98),Z3325⟩,⟨(R Z563 u79 79),(R (R Z1471 u31 31) u61 61),Z2309,Z3620⟩,⟨(R u15 Z781 15),(R Z1794 u97 97),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R (R Z1074 u81 81) u117 117),Z1991,(R Z2908 u119 119),Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4069,Z88,Z88⟩,Z1129,Z2045,(R u62 Z2977 62)⟩,⟨(R u1 Z424 1),(R Z1311 u28 28),(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨(R u15 Z632 15),Z1528,Z2356,Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,(R Z2670 u50 50),Z3884⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,(R (R Z1179 u95 95) u119 119),(R Z2089 u33 33),(R (R Z3118 u123 123) u128 128)⟩,⟨Z492,(R (R Z1393 u95 95) u123 123),Z2243,Z3542⟩,⟨(R Z668 u79 79),(R (R Z1631 u28 28) u31 31),(R u63 (R u15 Z2398 15) 63),Z3761⟩,⟨Z963,(R u34 Z1906 34),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,(R u34 Z2128 34),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u15 Z530 15),(R u92 Z1441 92),Z2273,Z3591⟩,⟨(R u15 Z725 15),Z1766,(R (R Z2484 u111 111) u128 128),Z3801⟩,⟨Z1023,(R u98 Z1950 98),Z2872,Z3949⟩⟩,⟨⟨(R u15 Z320 15),(R Z1256 u17 17),Z2170,Z3335⟩,⟨(R Z590 u28 28),(R u125 Z1491 125),(R u125 Z2321 125),Z3637⟩,⟨Z789,(R u34 Z1800 34),Z2624,Z3861⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2921,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4076,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1141,(R Z2060 u72 72),Z2995⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1329 82) 92),Z2228,Z3489⟩,⟨Z638,Z1538,Z2364,Z3722⟩,⟨Z926,(R u53 Z1866 53),Z2680,(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4127,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1184,Z2102,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R Z509 u66 66),(R u92 Z1425 92),Z2254,Z3553⟩,⟨Z675,(R (R Z1656 u95 95) u128 128),Z2435,Z3765⟩,⟨(R Z969 u81 81),(R u34 Z1917 34),Z2753,Z3925⟩⟩,⟨⟨Z244,(R Z1231 u72 72),(R u34 Z2137 34),(R u63 Z3272 63)⟩,⟨Z546,(R u92 Z1446 92),Z2285,Z3596⟩,⟨(R (R u15 Z745 15) u31 31),Z1777,Z2488,Z3826⟩,⟨(R u53 Z1039 53),Z1965,(R Z2881 u55 55),Z3955⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1265,(R Z2193 u59 59),Z3382⟩,⟨(R u92 Z603 92),Z1501,Z2331,Z3644⟩,⟨Z816,(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u18 Z1094 18),Z2013,(R (R Z2935 u59 59) u61 61),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1155 u31 31) u55 55),Z2067,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2232,Z3498⟩,⟨Z652,(R Z1550 u126 126),(R Z2378 u126 126),Z3738⟩,⟨(R Z940 u17 17),(R Z1874 u33 33),Z2691,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,(R Z2112 u97 97),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u15 Z513 15),(R u92 Z1430 92),Z2258,Z3563⟩,⟨Z699,(R u98 Z1739 98),Z2456,Z3786⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u62 (R u53 Z2762 53) 62),Z3931⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1235,(R u98 Z2152 98),Z3318⟩,⟨Z558,Z1455,(R Z2300 u61 61),Z3616⟩,⟨(R (R u15 Z750 15) u31 31),Z1789,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3833⟩,⟨Z1052,(R Z1982 u55 55),Z2898,Z4017⟩⟩,⟨⟨Z406,(R Z1282 u81 81),Z2200,Z3432⟩,⟨(R u92 Z610 92),(R u62 Z1507 62),(R u62 Z2337 62),Z3682⟩,⟨(R (R Z825 u72 72) u79 79),(R u98 Z1826 98),Z2647,Z3875⟩,⟨(R u82 Z1109 82),Z2019,(R u125 Z2956 125),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2040,Z2968⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨Z628,(R u62 Z1516 62),(R u62 Z2348 62),Z3697⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2656,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),Z2083,(R (R Z3094 u28 28) u59 59)⟩,⟨Z486,(R u92 Z1370 92),Z2240,Z3524⟩,⟨(R Z665 u79 79),(R (R Z1628 u28 28) u31 31),(R u63 (R u15 Z2392 15) 63),Z3758⟩,⟨Z960,(R (R Z1901 u97 97) u117 117),(R u53 Z2706 53),(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1210,(R u34 Z2119 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u15 Z524 15),(R u92 Z1438 92),Z2267,Z3578⟩,⟨Z721,Z1763,Z2476,Z3794⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R (R (R Z2801 u114 114) u117 117) u126 126),Z3944⟩⟩,⟨⟨(R u15 Z315 15),Z1248,(R u98 Z2161 98),Z3327⟩,⟨(R Z564 u79 79),(R (R Z1473 u31 31) u61 61),(R u125 Z2310 125),Z3632⟩,⟨(R u15 Z783 15),(R Z1795 u97 97),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R (R Z1075 u81 81) u117 117),Z1997,(R (R Z2909 u119 119) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1130,Z2051,(R u62 Z2978 62)⟩,⟨(R u1 Z426 1),(R u92 (R u82 Z1316 82) 92),Z2223,Z3465⟩,⟨(R u15 Z633 15),Z1529,Z2357,Z3718⟩,⟨Z917,Z1852,(R Z2673 u50 50),Z3885⟩⟩,⟨⟨⟨Z187,Z4121,Z187,Z187⟩,(R (R Z1180 u95 95) u119 119),Z2091,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z497,(R u92 Z1421 92),Z2250,Z3543⟩,⟨(R Z670 u79 79),(R u92 Z1643 92),(R u63 Z2399 63),Z3762⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1217,(R u34 Z2131 34),(R u63 Z3269 63)⟩,⟨(R u15 Z531 15),(R u92 Z1443 92),Z2275,Z3593⟩,⟨(R u15 Z726 15),(R Z1768 u33 33),(R (R Z2485 u111 111) u128 128),Z3803⟩,⟨(R u53 Z1027 53),Z1955,Z2875,Z3950⟩⟩,⟨⟨(R Z323 u8 8),(R Z1259 u17 17),Z2172,Z3337⟩,⟨(R u92 Z594 92),(R u125 Z1493 125),(R Z2324 u111 111),Z3639⟩,⟨Z793,(R u34 Z1801 34),Z2630,Z3862⟩,⟨(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z2922,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4077,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1151 u31 31) u55 55),(R Z2063 u72 72),Z3007⟩,⟨(R u65 Z446 65),(R u82 Z1331 82),Z2229,Z3493⟩,⟨Z643,Z1540,Z2368,Z3724⟩,⟨Z934,Z1867,Z2681,(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1186,Z2103,(R u62 Z3194 62)⟩,⟨(R Z510 u66 66),(R u92 Z1426 92),Z2255,Z3559⟩,⟨Z681,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2446,Z3773⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R u62 (R u53 Z2755 53) 62),Z3928⟩⟩,⟨⟨Z281,(R Z1232 u72 72),(R u98 Z2145 98),(R u63 Z3273 63)⟩,⟨Z547,Z1447,Z2294,Z3613⟩,⟨(R (R u15 Z747 15) u31 31),Z1778,(R u53 Z2499 53),Z3829⟩,⟨(R u53 Z1043 53),Z1969,(R Z2883 u55 55),Z3957⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1267,(R Z2195 u59 59),Z3385⟩,⟨(R u92 Z605 92),Z1502,(R u62 Z2332 62),Z3651⟩,⟨Z819,(R u34 Z1812 34),(R Z2643 u119 119),Z3868⟩,⟨(R u82 Z1103 82),Z2014,(R (R Z2938 u59 59) u61 61),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,Z2070,Z3071⟩,⟨(R u65 Z452 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2233,Z3500⟩,⟨Z653,(R Z1551 u126 126),(R Z2379 u126 126),Z3739⟩,⟨(R Z941 u17 17),Z1880,(R Z2695 u114 114),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4137,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R Z2114 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u15 Z517 15),(R u92 Z1432 92),Z2259,Z3572⟩,⟨Z716,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2458,Z3787⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R u62 Z2767 62),Z3934⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1236,(R u98 Z2154 98),Z3321⟩,⟨(R Z559 u79 79),Z1464,(R Z2302 u61 61),Z3617⟩,⟨Z777,Z1790,Z2594,Z3835⟩,⟨Z1063,(R Z1983 u55 55),Z2904,Z4022⟩⟩,⟨⟨(R u1 Z408 1),(R Z1285 u81 81),Z2205,Z3437⟩,⟨Z613,(R u62 Z1509 62),(R u62 Z2339 62),Z3684⟩,⟨(R (R Z827 u72 72) u79 79),(R u98 Z1827 98),Z2652,Z3876⟩,⟨(R u82 Z1113 82),Z2025,(R u125 Z2957 125),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

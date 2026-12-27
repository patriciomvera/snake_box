import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16846315755) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 16644571256) (lf 53328528777241) (lf 53328528777241)) (lf 1126003273486385306) (lf 66526963769369)) (node (node (lf 11476787339) (lf 12483493912) (lf 11476787339) (lf 11476787339)) (lf 129205167055019) (lf 1646787) (lf 128658297348290)) (node (node (lf 114908697059465) (lf 16107552880) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 1663051) (lf 1126029664987136170)) (node (node (lf 12282159251) (lf 1523802) (lf 12282159251) (lf 12282159251)) (lf 100617327796375) (lf 941365585509941392) (lf 138005018599603))) (node (node (node (lf 1597587) (lf 68727262249020) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 1597536) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187741) (lf 50583642390554)) (node (node (lf 5301739535) (lf 12215091228) (lf 5301739535) (lf 5301739535)) (lf 1941675) (lf 116561924391106) (lf 128108608413863)) (node (node (lf 10403111059) (lf 1523894) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 43985767317518) (lf 16175177963)) (node (node (lf 119309428072601) (lf 16107651184) (lf 119309428072601) (lf 119309428072601)) (lf 100617260679318) (lf 16309182611) (lf 1126033512673722546))) (node (node (node (lf 10134610055) (lf 2048222) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 16107044960) (lf 100617059360903) (lf 100617059360903)) (lf 106115490054320) (lf 68725718605853)) (node (node (lf 113811198713999) (lf 1491118) (lf 113811198713999) (lf 113811198713999)) (lf 1941693) (lf 8486430125394151096454) (lf 66528037642343)) (node (node (lf 14161240211) (lf 1491034) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 999913480378695822) (lf 62129655382064)) (node (node (lf 102814874558611) (lf 1597632) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 16443449557) (lf 16645005524))) (node (node (node (lf 109960827576454) (lf 12483428368) (lf 109960827576454) (lf 109960827576454)) (lf 12550791339) (lf 1630403) (lf 53332488618016)) (node (node (lf 927820697673220230) (lf 1425498) (lf 927820697673220230) (lf 927820697673220230)) (lf 96768768688294) (lf 13490512009) (lf 136355080093896)) (node (node (lf 100615582834835) (lf 1491068) (lf 100615582834835) (lf 100615582834835)) (lf 133053390676114) (lf 62127843434513) (lf 132506990543024)) (node (node (lf 2214830105) (lf 15436611686) (lf 2214830105) (lf 2214830105)) (lf 138001260109979) (lf 118761350283414) (lf 136905574121688)))) (node (node (node (node (lf 1204359) (lf 16846315707) (lf 1204359) (lf 1204359)) (node (lf 53328528744465) (lf 1572988) (lf 53328528744465) (lf 53328528744465)) (lf 1126002723126591642) (lf 16711884953)) (node (node (lf 13624270987) (lf 12886147096) (lf 13624270987) (lf 13624270987)) (lf 129204361715851) (lf 1679561) (lf 133056343859394)) (node (node (lf 114909770817679) (lf 16241770610) (lf 114909770817679) (lf 114909770817679)) (lf 12953460911) (lf 58829979639883) (lf 1126029664986939562)) (node (node (lf 12282159239) (lf 1523808) (lf 12282159239) (lf 12282159239)) (lf 101167352135846) (lf 1728595) (lf 1126034063570518194))) (node (node (node (lf 106662426919046) (lf 68727262117948) (lf 106662426919046) (lf 106662426919046)) (node (lf 88521156264080) (lf 16107724912) (lf 88521156264080) (lf 88521156264080)) (lf 12685107357) (lf 50033282596890)) (node (node (lf 96216999387275) (lf 12483526684) (lf 96216999387275) (lf 96216999387275)) (lf 1548465) (lf 1630279) (lf 127558852821158)) (node (node (lf 12013723795) (lf 1573046) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 114912858267791) (lf 16175177933)) (node (node (lf 7969822186296669536392) (lf 16241868914) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 1089987672217763986) (lf 2007157))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 133057014022256) (lf 127005875364007) (lf 127005875364007)) (lf 106115490054304) (lf 68725987057693)) (node (node (lf 113811198697611) (lf 1523886) (lf 113811198697611) (lf 113811198697611)) (lf 1062952877965000844) (lf 14027399367) (lf 136905372803303)) (node (node (lf 14161436819) (lf 1491040) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 1712209) (lf 132507057856721)) (node (node (lf 102814874558603) (lf 13825998926) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 14564253847) (lf 66528238960696))) (node (node (node (lf 109961364447366) (lf 12886081552) (lf 109961364447366) (lf 109961364447366)) (lf 11745452171) (lf 1663171) (lf 53332220182560)) (node (node (lf 927837190414786698) (lf 1425504) (lf 927837190414786698) (lf 927837190414786698)) (lf 96768768688270) (lf 15638077641) (lf 136355549880520)) (node (node (lf 10268893331) (lf 1573050) (lf 10268893331) (lf 10268893331)) (lf 101717107957927) (lf 62128917192721) (lf 132506722107568)) (node (node (lf 6509830173) (lf 15705047146) (lf 6509830173) (lf 6509830173)) (lf 846779546229620890) (lf 122060287819926) (lf 136905574121656)))) (node (node (node (node (lf 1597575) (lf 16846250171) (lf 1597575) (lf 1597575)) (node (lf 106113677893785) (lf 13826023502) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 1117012018828214424)) (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 1450155) (lf 1745097) (lf 133056612294850)) (node (node (lf 7674638256168252833928) (lf 16644423800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 1053954476615417994) (lf 1126029114627145898)) (node (node (lf 819738705199775878) (lf 15436562534) (lf 819738705199775878) (lf 819738705199775878)) (lf 101167352135830) (lf 14295916691) (lf 1126034063570387122))) (node (node (node (lf 9597689991) (lf 68726725247036) (lf 9597689991) (lf 9597689991)) (node (lf 105563922071704) (lf 1597564) (lf 105563922071704) (lf 105563922071704)) (lf 12953559197) (lf 68725987057755)) (node (node (lf 96216999387271) (lf 12886179868) (lf 96216999387271) (lf 96216999387271)) (lf 1941681) (lf 15503843527) (lf 127008761233574)) (node (node (lf 14161207443) (lf 1597622) (lf 14161207443) (lf 14161207443)) (lf 12953460881) (lf 999913480378728646) (lf 131957302051020)) (node (node (lf 1269787) (lf 16644522104) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 14564368595) (lf 68727597867123))) (node (node (node (lf 13355835527) (lf 11678122000) (lf 13355835527) (lf 13355835527)) (node (lf 126455515504774) (lf 136355548954736) (lf 126455515504774) (lf 126455515504774)) (lf 106115489988768) (lf 1827023)) (node (node (lf 113811198697607) (lf 1573038) (lf 113811198697607) (lf 113811198697607)) (lf 97318524477583) (lf 14564270279) (lf 136905372803273)) (node (node (lf 116558702747794) (lf 15704965226) (lf 116558702747794) (lf 116558702747794)) (lf 133603213631667) (lf 62128917192783) (lf 132506990739664)) (node (node (lf 17593931055118) (lf 1572954) (lf 17593931055118) (lf 17593931055118)) (lf 136351858475160) (lf 122060287918278) (lf 66528238829624))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 15772115115) (lf 1728707) (lf 1859683)) (node (node (lf 927837190414786694) (lf 15436464230) (lf 927837190414786694) (lf 927837190414786694)) (lf 96768768655502) (lf 14027399305) (lf 1925227)) (node (node (lf 100615582834823) (lf 1597626) (lf 100615582834823) (lf 100615582834823)) (lf 101717107957911) (lf 132505178595529) (lf 63779392733234)) (node (node (lf 6509830169) (lf 16107700336) (lf 6509830169) (lf 6509830169)) (lf 1126003273486450858) (lf 122059885166742) (lf 136905573990584)))) (node (node (node (node (lf 1204363) (lf 68727262249052) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 1597530) (lf 106113677893777) (lf 106113677893777)) (lf 12953559227) (lf 50583642456090)) (node (node (lf 13624369291) (lf 11678220316) (lf 13624369291) (lf 13624369291)) (lf 1548459) (lf 1745101) (lf 56631426072614)) (node (node (lf 12013707411) (lf 1425532) (lf 12013707411) (lf 12013707411)) (lf 16174686383) (lf 1695823) (lf 68727060930667)) (node (node (lf 101715631349911) (lf 15704997994) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 133604958691475) (lf 1099011914909499570))) (node (node (node (lf 13355786375) (lf 2056415) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 16107044954) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 53332555816989)) (node (node (lf 113809185431687) (lf 13087506460) (lf 113809185431687) (lf 113809185431687)) (lf 1548429) (lf 13893165191) (lf 1908841)) (node (node (lf 12013756563) (lf 13825917006) (lf 12013756563) (lf 12013756563)) (lf 16174817457) (lf 999913480378728590) (lf 62129655578672)) (node (node (lf 6107144219) (lf 1523836) (lf 6107144219) (lf 6107144219)) (lf 136902151184567) (lf 16443416787) (lf 16443654356))) (node (node (node (lf 11208417415) (lf 12214992912) (lf 11208417415) (lf 11208417415)) (node (lf 126456052375686) (lf 16107143280) (lf 126456052375686) (lf 126456052375686)) (lf 106115221553312) (lf 53332488683552)) (node (node (lf 783705509597364358) (lf 1597614) (lf 783705509597364358) (lf 783705509597364358)) (lf 792729753094504590) (lf 15638012103) (lf 131957033582792)) (node (node (lf 1237015) (lf 16107618416) (lf 1237015) (lf 1237015)) (lf 133053122240658) (lf 53331750412305) (lf 132506990739632)) (node (node (lf 1318945) (lf 1572960) (lf 1318945) (lf 1318945)) (lf 138001394393243) (lf 122060287918230) (lf 66527433523256))) (node (node (node (lf 10403045515) (lf 11678187544) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 1859779) (lf 63229100089443)) (node (node (lf 88520417992845) (lf 15704899690) (lf 88520417992845) (lf 88520417992845)) (lf 96218677297294) (lf 15638143177) (lf 138004481728683)) (node (node (lf 12282175639) (lf 13825949774) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 132505178595473) (lf 138005152948403)) (node (node (lf 6509830161) (lf 16241918066) (lf 6509830161) (lf 6509830161)) (lf 1126003273486450842) (lf 1777753) (lf 136904768684216)))))
set_option maxRecDepth 65536 in
private def p1319549 : Prog := (q (q (q (q (q (q (q (q (w 0xa5414881810449 0xa5605080be844b 0xa6602e809101cd 0x66a14dc1530335) (w 0x6e214ec15b0106 0x70a0d4c1370352 0x2a14fc0bb0046 0x9c4005428d851a)) (q (w 0xa8e144800a8543 0x45a152c25d0015 0xaa608982a78156 0x2a155c0930171) (w 0x26c05d42ad849a 0xabe06181148137 0x2c158c01f017d 0x40407e804f01b6))) (q (q (w 0x4740be42b38132 0x2840e142b58232 0x32c08842b7840a 0xaee04980be8573) (w 0xaf608c811f0359 0x83c04f82b10201 0x8de11b800a8563 0x2ea15ac2b50015)) (q (w 0x6e215fc033013e 0x4ee0ec81d70276 0x442160c1c7040d 0x64c10542c3814a) (w 0x9401381c4858b 0x29c05580ba858f 0xb2e0d781f68593 0x7ca0e8c1c703a1)))) (q (q (q (w 0x6e40ea41f38362 0x7e60f781f8859b 0x40a0e7c1b1039d 0x7ac10542cf81aa) (w 0xb4e0ad819a85a3 0x3e00781390035 0x62200dc0850225 0x75209cc14300de)) (q (w 0x7da0eac1db015a 0x6c60d881f78302 0x5f216ac2030421 0x52216bc195025a) (w 0x65a0a4c02902ae 0x6340cb42d9831e 0x55e0ab819a85b7 0x8420cdc193032d))) (q (q (w 0x5c04a42dd8402 0x39a16fc0e301ca 0x6dc0ff42e181de 0x8e60c6823883ff) (w 0x442171c18d0331 0x4b40ba42e5820a 0x7f2174c19505cf 0x47c0d142eb81de)) (q (w 0x11e02380548347 0x4c202ac11d02d5 0x46c0a241198232 0x47608f81a08237) (w 0x2a098c11f0015 0x8bc00541458516 0x2b40dc81da82d7 0x50c0c541a1859a))))) (q (q (q (q (w 0x78c0b781e88317 0x534011811a83d3 0x64409c411b82a2 0x5360b181e48273) (w 0x2a117c0ed043d 0x41c08a42cd8026 0x7ac0fe42ed819e 0x424076801a85df)) (q (w 0x6e11a82330462 0x152178c01502f9 0xbce0bd8175009a 0x1aa0cec19d03b9) (w 0x4dc0d54047808e 0x814108406b835a 0x41c04e810085eb 0xbde0c98198813b))) (q (q (w 0x44217cc1550331 0x6d409442fb81de 0xbf606980e8836b 0x44217fc0d501fd) (w 0x7b41054301820e 0x4a60b381288607 0x752089c0ef0225 0x48c100811b026e)) (q (w 0x5b402a415d82ba 0x5ec02682e682cf 0x852096c12d032a 0x63c0c441d585a6) (w 0x8060cd82268313 0x752173c0ef0461 0x8040eac077010e 0x33410a420180ee)))) (q (q (q (w 0x6c10f829d060b 0x6e08a824102fe 0x89c0c9807b032d 0x6e0bf801b053b) (w 0x6a14ec10d0539 0x91c120829d0402 0x8c200dc17f0476 0x8be03e8201845e)) (q (w 0x85414ec15b0331 0xc2603b8196860f 0xc12185c23b0552 0xc1603b819902b6) (w 0x60410f8089060d 0xc140884307848a 0x414177820a860b 0x9041858307060a))) (q (q (w 0x8ec00d82a900ee 0x8ec1238239048e 0x8be11781968037 0x8ba177c1070465) (w 0x20c0cc422f8472 0x33410f821502b6 0x3b4118408381e6 0x9140c0820081e7)) (q (w 0x45411c80828403 0x904117820105de 0x8ec00d83090107 0x7541134201848e) (w 0x20c12082010326 0x20e123823b0036 0x20c0c082e70489 0x8ec00d80f3043e)))))) (q (q (q (q (q (w 0x5c026800a8037 0x20e04f8100809b 0x9420eac18105a5 0x2c40ec4201831a) (w 0x89e06380ba842b 0x8be05e80a5017d 0x13e080804f01f9 0xbe097802f02a1)) (q (w 0x1360ba804d02f5 0x5ea097c0c70275 0x12c005415182ce 0x5dc09a811882cf) (w 0x6cc04b413582fa 0x6ce04980e682eb 0x5ea11cc0cf0601 0x6b209bc13f026e))) (q (q (w 0x5da169c013002a 0x6140bb42e780a6 0x7760cf81dc860b 0x35a183c0a70171) (w 0x3ec107820305ce 0x7c16642e78202 0x264166c0bb0172 0x83c0bb424d849a)) (q (w 0x264126804f00a2 0x454033806905ce 0x3cc07681070132 0x622033c0ed0492) (w 0x30c03340698286 0x3ec10180d680cf 0x19c11840d78202 0x13c166406781da)))) (q (q (q (w 0x5640e840f38202 0x6260ce82d282b3 0xaca0cec0c70599 0x7cc13c80bf0312) (w 0x9fc0f6819d04fa 0x40406880d501b6 0xa0413880eb01fa 0x8d412d809901e2)) (q (w 0x62603382830496 0x176048805d01d1 0x1cc1168191040d 0x9d407c805d0542) (w 0x71c101827f03da 0xa8202ec20504f6 0x56413980350066 0x2fc06080c50436))) (q (q (w 0x17407d80db0172 0x8d404c80f10502 0x81413d82830496 0x176033825b0312) (w 0x3e605c80db01f5 0x17413e80c7033a 0x8d412d809904e2 0x5f202ec0670496)) (q (w 0x9e40cf81a70256 0x9ec13f808f0126 0x814101805101d2 0x34c02780fb041e) (w 0x96c04c805d00b2 0x166033824b046a 0x9e409d81f304f9 0x2e413f809303da))))) (q (q (q (q (w 0x9f202ec2810406 0xa040f681f3025e 0x7a40f8408f84f2 0x474047827f03c6) (w 0x23e14180eb037a 0x9d40f2819105a1 0x70416681a300a2 0x36c081808f04f6)) (q (w 0x2e414182710126 0x42c058822d00ba 0xa0c02c81050156 0x92c078825b0132) (w 0x16603380eb046a 0x97a02ec15904f9 0x6c4134406782ae 0x884136826504c6))) (q (q (w 0x4ae04880e8811f 0x14e07d805301ad 0x48c09380550609 0x32414e821682af) (w 0x5f60ad82e282b3 0x92a0a6c1eb0299 0x6261258107022a 0x6220cfc1c70411)) (q (w 0x62612582310186 0x5e00880170179 0x69e07380e302ce 0x7ec0fe813f036d) (w 0x5c409281fe827f 0x5820b8c13f03de 0x2b405c4161824e 0xd40b341b18152)))) (q (q (q (w 0x2f407180e70066 0x7060778300837b 0x2e20f2c0ef01c5 0x12c06c41e98042) (w 0x45a0f8c0e701c6 0x28c14f41fb8186 0x7a60f480bc8147 0x3e6088809901f1)) (q (w 0x92208fc11f0349 0x81404e41a58312 0xbe0ca802e813b 0x572095c0630255) (w 0x401e415d841e 0x44178403b8076 0x2de05380b6807b 0x4ea0aec15d03c5))) (q (q (w 0x2ec05482c905f6 0x2520f1c0bd0126 0x5ea04ac0d90006 0xaac09740d98232) (w 0x4ea053c0b1014e 0x44073413b8126 0x7f6049813e82f7 0x1ac0dd41ff81ce)) (q (w 0x62c139406b8356 0x6ae04c804e8317 0x26407a81750171 0x2640ce80d681eb) (w 0x1a2002c0050006 0x28412a825100de 0x10c0af80bb049e 0x94c11482490116))))))) (q (q (q (q (q (q (w 0x1a603080cb00b6 0x3d40bac1070571 0x5c03481db00b6 0x16e03082490196) (w 0x16c084809901f5 0x12c02480610492 0x69407780a680b7 0x1a60658117022a)) (q (w 0x2e40f480990549 0x29e065801701be 0x1dc07ac2f704c5 0x85413781530456) (w 0xae40658107021a 0x29e034805b014e 0xa403a806f04a1 0x21412782170452))) (q (q (w 0xab403282bf0112 0x5c02d80a70492 0x1a403b80cb00ae 0x92402c81748053) (w 0x924083800480af 0x16e0af808a800b 0x942032c0990491 0x8a412782590272)) (q (w 0x1c00f80d680eb 0x14c16b40a78492 0x29c156803900e2 0x1a40848087012e) (w 0x2e400282490052 0x22a029c0cb0176 0x14c03a80a78062 0x32c12a80650176)))) (q (q (q (w 0x13a032c05700d2 0x1401582ad020e 0x19405080bb040a 0x14c04580cb0492) (w 0x1a412480650142 0x32c10a400580ae 0xacc107811a809f 0x6a409081230392)) (q (w 0x13c17d82b90372 0x24c04880cb03b2 0x3e400f803880a7 0x32c0e9804f00a6) (w 0x1c415a404f8122 0x3f401c820f00b6 0x3e402c80db003e 0x76c04880690572))) (q (q (w 0xa40e0813b009e 0x32c00280b90176 0x6841078136809f 0x36c02180fd03b6) (w 0x70408382b9009e 0x32c05c80bb0126 0x264002802900d2 0x8ac0a980f4809f)) (q (w 0xae4086821504de 0x13c03480770196 0x97c09c826080a7 0x9bc02c822b014e) (w 0x19c10c405784ce 0x574094405b8302 0x7ac0f6826b03ce 0xa940fa800904de))))) (q (q (q (q (w 0x98c0c0805b0066 0x72c08e8057010e 0x78c097826d0392 0x16407780db0442) (w 0x244049805301d6 0x1403480770196 0x7dc1314057809e 0x88405481d7035e)) (q (w 0x9b402980eb00b2 0x32c02b80b9009e 0xa4002805705c2 0xa606781c0800b) (w 0x13e00282330462 0x8ca029c05f01c9 0x76a02bc00505da 0x80c07e405b8596))) (q (q (w 0x60414d805a80cb 0x91407580770476 0x13c0028059043e 0x8cc1808057019e) (w 0x1aa002c0cf000a 0x30c180404f8126 0x16e0b781ee80af 0x19e14b81ed0525)) (q (w 0x62403b82010331 0x1412b821702b6 0x92c1148253010e 0x942034c2490312) (w 0xbe2034c0690322 0x95c124818900ee 0x94c034824b000a 0xab4096809680eb)))) (q (q (q (w 0x85c01880bd005e 0x6640bf815302b6 0x1dc0ac82bf032e 0x1412b82490312) (w 0x93c12980690496 0x14a017c23100ea 0xaec0d1406980b2 0x25e085810080eb)) (q (w 0x192053c1eb0589 0x1c407d406581aa 0x18407240a98212 0x33e03082fc817b) (w 0xb22009c01302f5 0x66a06bc103003e 0x24405f40818102 0x35e06b80fc81eb))) (q (q (w 0x2f207cc0ab03d1 0x7b40cf40bd81a6 0x42604980e28203 0x46e0c3814d0415) (w 0x6208ec1050605 0x2ca00cc13d0082 0x2e200ec021003a 0x6c2010c0fd01b6)) (q (w 0x27c06b40418126 0x4860a981d081af 0x29605280ad0385 0x7640ed81cb0369) (w 0x4a60f481a6815b 0x962011c0230149 0x31405d402f805e 0x63c17c40a58132)))))) (q (q (q (q (q (w 0x9a40f9826c825b 0x1fc109412f84ca 0x11c029407f80f6 0x1ec10e404780be) (w 0x604136405f80fa 0x1f60ca825e80f7 0x4c203dc07b0441 0x5c2098c06100c6)) (q (w 0xa9c089413b81de 0x2540f8411380ee 0x3400c409585be 0x660928160801b) (w 0x5601e801502a1 0x8aa01ec1c7039d 0x2a209ec2610322 0x40412340a981a6))) (q (q (w 0x90c1208245047e 0x546069800a829b 0x4520a9c10d055d 0x5660618093060e) (w 0x91c11e803d047d 0xf60608241048a 0x6a0a6c2e50299 0x4840a7415b80ae)) (q (w 0x2e406f82b48243 0x7201ac2bf006a 0x37c0ab8039039a 0x2a401a80b90122) (w 0x26405d81150116 0x4640c282f2803b 0x2cc0e68123024e 0x74018803f005a)))) (q (q (q (w 0x30c08a80990176 0xb5400d815b020e 0xf40a6401d85ea 0x74076805301aa) (w 0xbd400e80ed00ae 0x43409e820c803b 0x71c0618111020a 0x74119826f04ce)) (q (w 0x23a01ac01d04d2 0x7401a80ed01d6 0xf60be8218806b 0x474088403f8192) (w 0x64c1198261007e 0x8ac03b826304d6 0xb74154801d04d2 0xfe00e826f006a))) (q (q (w 0x3ac13581ed025d 0x74137803f003a 0x86201fc03505ba 0x14e110826303aa) (w 0x23e08680c30221 0x1dc043808500a5 0x14c0a9823280a7 0xa3a029c01d007e)) (q (w 0x214148822505b6 0x7ec04a408580ee 0x7d2042c01d010a 0x21407680eb044a) (w 0x9bc01f805300ce 0xd601a82dd003a 0x7601a801d04d9 0xbd408f804f0035))))) (q (q (q (q (w 0xfe1198035803a 0x6fc05c810f03e1 0x24c108804f023e 0xd600e80350466) (w 0xd4029c2d50465 0x38c0f0806a80cf 0x4c4074406b8126 0x43c02781e903c2)) (q (w 0x19c108809300d6 0xfa01ac01d006a 0x7401a815900a6 0x28c133401d800a) (w 0xfe08580fa806b 0x13e0c080690445 0xb3a029c15101fd 0x5b406c40678406))) (q (q (w 0x15609a8055024a 0x2fa029c08300a5 0xc00a40698132 0x56061809a8007) (w 0x522023c0f1008d 0x1e4111406b8286 0x940324079845a 0x184005402585fe)) (q (w 0x216074812b0107 0xac204ac01101e9 0x47c0d6409b81f2 0x2ce0d981708153) (w 0x6da056c14b0159 0xe416440d9826e 0x5dc10781950356 0xe405680d881c7)))) (q (q (q (w 0xb2405581f9009a 0x59408180fb041e 0x24c071816900a2 0x244005809901a6) (w 0x92c11a825b04e2 0x58c037818a809b 0x9d413d822d0062 0x81408582c902ee)) (q (w 0x34c08180fb041e 0x9c4048800b0132 0x134125823504b6 0x2bc09980448063) (w 0x654079808d0232 0x5e40bb800f041e 0x314018807100a2 0x1640498099009a))) (q (q (w 0x8d4048800b017a 0x3e12d824b04e2 0x3c140804f04ed 0x24400580d302fe) (w 0x96c1258271046a 0x42c040822c801f 0xa0c04c80fb04ee 0x2f402c822301a6)) (q (w 0x9c411a80910016 0xc6007825b0496 0x8b403c82d904ed 0x2f4038805904ea) (w 0x9c4005800f0062 0x92c11a809104b6 0x10403281a2801f 0x28415b81c50162)))))))) (q (q (q (q (q (q (w 0x83c0a0814304f6 0xb410d81490063 0x33c04d80bf0542 0x2640ca82730496) (w 0x292016c25b046a 0x3c0a4821b0056 0x92c11a825b0062 0xc6016819504e6)) (q (w 0x18407080d70015 0x9c401680910062 0x83c125823504b6 0x8b2016c27704ea) (w 0xc612d80730272 0x2fc07082c901f5 0x8d412d809f0496 0x304063805c8083))) (q (q (w 0x3ec07080b9008b 0x86c09c822d0216 0x9d401880410056 0x96c04f824b0506) (w 0x1cc01f4031846a 0x8c05f403f84b6 0x81404f80e10172 0x7c03a82c68047)) (q (w 0x9ec10280230206 0x96c04f824b0062 0x6cc02a4023846a 0x51c016824b0046) (w 0x8e11a80070002 0xa0c13a81910235 0x41401f806d045a 0x80c01280d50206)))) (q (q (q (w 0x8d412d809f0046 0x2f415040238496 0x92c11a825b0122 0x18c15040258046) (w 0xc6125825b017a 0x9407340238046 0xa02011c24b0046 0x9fc13e810102e2)) (q (w 0x842012c1050506 0x9c07d4041805a 0x96c13e80250242 0x10410180c70506) (w 0xaec07082f504f6 0xafc01980c1017e 0x8d412d8031013e 0x8c139802d0496))) (q (q (w 0xa040f681dc804b 0xbd413d828302e2 0x9fc07280d1044e 0x6cc13c802d05aa) (w 0x9cc019824b004a 0x8c11a825b013e 0x39404881508047 0x9c4012802301ce)) (q (w 0x8e125823504b6 0x3e125800f01d1 0x8c00780db00d1 0xc12d82350496) (w 0x3c06a80d30016 0xb4125825b04e2 0x9ec09c82748007 0x2ac058822d0146))))) (q (q (q (q (w 0x41388053012e 0x27c141803304e6 0xc00f824b046a 0x24c02a400b84b6) (w 0x81413d804503d2 0x86c03382830016 0xcc00f802b04e6 0x1c000802d0496)) (q (w 0x8d412d8003013e 0x4e409082728003 0xb2413e80fb004e 0x2ec060802d044e) (w 0x36c141803f045a 0x8c000824b017e 0x8d412d8003013e 0x36c06b400784ea))) (q (q (w 0x1c13d8205052a 0x8d412d80030002 0x2e2000c0230496 0x81405080fd0156) (w 0x37406f823504b6 0xe011824b0002 0xcc116813904e5 0x3741418235007e)) (q (w 0x1e011824b0002 0xa8402480ab01f5 0x2fc05c8275000e 0x37c11a825b012a) (w 0x8c125800101ba 0x212001c00304f6 0x96c1388003013e 0x406e80df046a)))) (q (q (q (w 0x5aa000c0230496 0xa141448287025a 0x2001c0090516 0x41c0104007820e) (w 0x83c02b80c30132 0x16c174813a8013 0x15c11c80cd0076 0x37406a82eb0602)) (q (w 0x5cc054813a8017 0x33401b801f013a 0x35418080570472 0x2c06e801101c2) (w 0x34c11b400b8002 0x18c00580e1045e 0x460148000801f 0x3c04f80e1017d))) (q (q (w 0x4400d400b8016 0x6a005c00b046a 0x26004800f800a 0x3b408b80c900fd) (w 0x1dc0a9805f00ee 0x1ac01a40118466 0x2c416482190072 0x65408b81110112)) (q (w 0x1ec03e80ed0532 0x65c00480c3041e 0x8cc008826f031a 0x4600482610012) (w 0x8ac00280a703f9 0x23c094810504de 0x97400880ef05f6 0x2413180c30012)))))) (q (q (q (q (w 0x9bc01e82608023 0x24119401f84d2 0x24c00d40098022 0x194107801d02e2) (w 0x3c000402181fa 0x9600882108047 0x1401080f70046 0x8607080df0002)) (q (w 0x740b8809305dd 0x19c08180fb041e 0x38400080050042 0x1c161402181be) (w 0x1e00080df0042 0x794004c0090039 0x2c00440218002 0x1c010400b8002))) (q (q (w 0x30c0de40078016 0x1c119825f04ba 0x2e000801d01de 0xb74133813d0581) (w 0x7ac047826f02e2 0x3bc005809303fa 0x8cc0028269003a 0x8cc0088001000e)) (q (w 0x1e0178001000e 0x80c00e80ef0165 0x1c0028025041e 0x40078001005e) (w 0x3940ef81708017 0x7407781ff0366 0x2c1198025041e 0x40028007005e)))) (q (q (q (w 0x1e0c18046800b 0xaf40b38013045d 0x3bc04981090366 0x30c00b400b8012) (w 0x2407780e70036 0x2405b82fa801f 0xe4043816a8027 0x45c009807705ee)) (q (w 0xa340a281550186 0x39c025800f0546 0x3bc002814703ca 0x20a007c01b0012) (w 0x23c0ef80e50006 0x84408b807702e2 0x2440028147016a 0x2c077800f027e))) (q (q (w 0xe004801b0022 0x2406182c905f5 0x98a001c0030036 0x24077815b003e) (w 0xc01580148017 0x3bc089801b0016 0xa400440038012 0x1c045400b8006)) (q (w 0x764021800d0032 0x51c04782c90162 0x32c08b82b9000a 0x24077800b0466) (w 0x802f0006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1319549 : (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) p1319549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3161 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R Z4077 u32 32),Z790,Z790⟩,(R Z1497 u95 95),Z2242⟩,⟨⟨(R u65 Z232 65),(R Z3924 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1064,(R u98 Z1730 98),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z386,(R Z4030 u23 23),Z386,Z386⟩,Z1182,Z1852,(R Z2748 u119 119)⟩,⟨⟨(R u107 Z554 107),(R (R Z4055 u29 29) u109 109),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1381,(R Z2059 u112 112),Z2956⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,(R Z4086 u112 112),Z820,Z820⟩,Z1529,(R (R (R Z2300 u47 47) u61 61) u173 173)⟩,⟨⟨(R u15 Z309 15),(R Z3944 u27 27),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u86 (R u82 Z1109 82) 86),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2630⟩,⟨⟨(R u65 Z443 65),(R (R Z4034 u27 27) u29 29),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R (R (R Z1982 u47 47) u55 55) u167 167),(R u86 Z2783 86)⟩,⟨⟨Z610,(R Z4061 u29 29),Z610,Z610⟩,(R (R Z1393 u95 95) u123 123),(R u107 Z2106 107),(R Z2964 u123 123)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z960,(R Z4137 u112 112),Z960,Z960⟩,(R (R Z1654 u95 95) u128 128),Z2339⟩,⟨⟨Z336,(R (R Z4017 u23 23) u27 27),Z336,Z336⟩,(R u86 (R u82 Z1120 82) 86),Z1795,Z2652⟩,⟨⟨(R u65 Z450 65),(R (R Z4040 u27 27) u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R Z2009 u119 119),(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z650,(R Z4066 u32 32),Z650,Z650⟩,Z1430,(R u98 Z2157 98),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z3902 u29 29),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1051 86),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z348 u79 79),(R (R Z4024 u23 23) u109 109),(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1829 98),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z541,(R (R Z4049 u27 27) u126 126),Z541,Z541⟩,(R (R Z1286 u81 81) u90 90),Z2021,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u15 Z778 15),(R Z4073 u32 32),(R u15 Z778 15),(R u15 Z778 15)⟩,Z1492,(R (R u107 Z2220 107) u123 123),(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3163 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R (R Z4078 u32 32) u126 126),Z795,Z795⟩,(R Z1499 u95 95),(R u107 Z2259 107)⟩,⟨⟨(R u65 Z233 65),(R Z3925 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1065,(R u98 Z1735 98),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z388,(R Z4031 u23 23),Z388,Z388⟩,(R u86 Z1210 86),Z1866,(R Z2750 u119 119)⟩,⟨⟨(R u107 Z558 107),(R (R Z4056 u29 29) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1389 u95 95) u123 123),Z2064,(R Z2960 u123 123)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z825 u79 79) u112 112),Z4096,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,(R u86 Z1534 86),(R (R (R Z2302 u47 47) u61 61) u173 173)⟩,⟨⟨Z329,(R Z3945 u29 29),Z329,Z329⟩,(R u86 (R u82 Z1113 82) 86),Z1746,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u65 Z446 65),(R (R Z4035 u27 27) u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z1991,(R u86 Z2795 86)⟩,⟨⟨Z615,(R Z4062 u29 29),Z615,Z615⟩,Z1394,(R Z2115 u109 109),Z2965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,Z4162,Z961,Z961⟩,(R (R Z1655 u95 95) u128 128),Z2345⟩,⟨⟨Z342,(R (R Z4018 u23 23) u29 29),Z342,Z342⟩,(R u86 Z1126 86),(R u98 Z1826 98),Z2678⟩,⟨⟨(R u65 Z452 65),(R (R Z4041 u27 27) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,Z2011,Z2897⟩,⟨⟨Z652,(R Z4067 u32 32),Z652,Z652⟩,Z1439,(R u107 Z2205 107),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z3903 u32 32),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 Z1052 86),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z350 u79 79),(R (R Z4025 u23 23) u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1837 98),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R u107 Z542 107),(R (R Z4050 u29 29) u32 32),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1369,Z2031,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u15 Z781 15),(R Z4074 u32 32),(R u15 Z781 15),(R u15 Z781 15)⟩,(R Z1494 u95 95),(R (R u107 Z2221 107) u123 123),(R (R Z3119 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3165 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z815,Z4080,Z815,Z815⟩,Z1500,(R Z2275 u112 112)⟩,⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u86 (R u82 Z1103 82) 86),(R u98 Z1736 98),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z405,(R Z4032 u23 23),Z405,Z405⟩,(R u86 Z1211 86),(R Z1903 u109 109),(R Z2752 u119 119)⟩,⟨⟨(R Z559 u79 79),(R Z4059 u29 29),(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1390 u95 95) u123 123),(R u107 Z2094 107),(R Z2961 u123 123)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z4102 u126 126),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,(R u86 Z1540 86),Z2332⟩,⟨⟨Z332,(R Z3946 u32 32),Z332,Z332⟩,(R u86 (R u82 Z1115 82) 86),(R u107 Z1789 107),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4037 u27 27),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u86 Z1222 86),(R Z2005 u119 119),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z618,(R Z4063 u29 29),Z618,Z618⟩,Z1426,(R u98 Z2145 98),Z2966⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4163,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R (R Z1656 u95 95) u128 128),(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨Z345,(R (R Z4019 u23 23) u32 32),Z345,Z345⟩,Z1161,(R u98 Z1827 98),Z2690⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4045 u27 27),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1274,Z2019,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R (R Z4069 u32 32) u109 109),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,(R (R Z1444 u84 84) u90 90),(R (R u107 Z2217 107) u123 123),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u86 Z1058 86),(R u98 (R u65 Z1694 65) 98),Z2488⟩,⟨⟨(R Z351 u79 79),(R Z4028 u23 23),(R Z351 u79 79),(R Z351 u79 79)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1838 98),Z2700⟩,⟨⟨Z546,(R Z4052 u29 29),Z546,Z546⟩,Z1370,Z2043,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R u15 Z784 15),(R Z4075 u32 32),(R u15 Z784 15),(R u15 Z784 15)⟩,(R Z1495 u95 95),(R (R u107 Z2222 107) u123 123),(R (R Z3120 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z817,(R Z4084 u109 109),Z817,Z817⟩,(R u86 Z1528 86),(R (R (R Z2299 u47 47) u61 61) u173 173)⟩,⟨⟨(R u65 Z238 65),(R Z3943 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u86 (R u82 Z1107 82) 86),(R u98 Z1739 98),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u65 Z440 65),(R (R Z4033 u23 23) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u86 Z1212 86),Z1958,Z2755⟩,⟨⟨Z597,(R Z4060 u29 29),Z597,Z597⟩,(R (R Z1392 u95 95) u123 123),Z2100,(R Z2962 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3255 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z917,(R Z4129 u109 109),Z917,Z917⟩,Z1649,Z2333⟩,⟨⟨Z333,Z3948,Z333,Z333⟩,(R u86 (R u82 Z1119 82) 86),(R u107 Z1790 107),Z2647⟩,⟨⟨(R u65 Z449 65),(R Z4038 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u86 Z1223 86),(R Z2008 u119 119),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R u15 Z622 15),(R (R Z4064 u29 29) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1427,(R u98 Z2151 98),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3901 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4164 u126 126),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R Z1657 u95 95) u128 128),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z347 u79 79),(R Z4021 u23 23),(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1176 u95 95),(R u98 Z1828 98),(R (R Z2696 u84 84) u114 114)⟩,⟨⟨Z512,(R Z4046 u27 27),Z512,Z512⟩,(R (R Z1285 u81 81) u90 90),Z2020,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z777,(R (R Z4070 u32 32) u112 112),Z777,Z777⟩,Z1483,(R (R u107 Z2219 107) u123 123),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3922 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,(R u98 (R u65 Z1695 65) 98),Z2499⟩,⟨⟨Z381,(R Z4029 u23 23),Z381,Z381⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z1839 98),Z2744⟩,⟨⟨(R u107 Z548 107),(R Z4053 u29 29),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1375,Z2047,Z2945⟩,⟨⟨(R u15 Z786 15),(R Z4076 u32 32),(R u15 Z786 15),(R u15 Z786 15)⟩,(R Z1496 u95 95),Z2223,(R (R Z3122 u123 123) u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1319549 ok1319549)

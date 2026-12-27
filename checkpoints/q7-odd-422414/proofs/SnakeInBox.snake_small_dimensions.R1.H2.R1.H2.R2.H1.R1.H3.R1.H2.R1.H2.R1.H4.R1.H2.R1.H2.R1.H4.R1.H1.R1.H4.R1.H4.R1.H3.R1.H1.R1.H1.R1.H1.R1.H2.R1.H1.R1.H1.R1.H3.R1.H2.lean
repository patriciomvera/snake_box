import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2456187 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 34638307680295) (lf 3579091739248066953248) (lf 827446)) (node (lf 97316511015053) (lf 106115490054320) (lf 16175194343) (lf 133056342933606)) (node (lf 12550627467) (lf 114912858300559) (lf 136905574121656) (lf 12550627467)) (node (lf 12550758539) (lf 4353854987594686316566) (lf 83572547584016) (lf 12550758539))) (node (node (lf 11208417415) (lf 136902151184537) (lf 1892455) (lf 136351925076026)) (node (lf 12013723795) (lf 56630151012359) (lf 132506789224625) (lf 12013723795)) (node (lf 10335993998) (lf 53331750395921) (lf 16846332093) (lf 10335993998)) (node (lf 16040468647) (lf 123709622509781) (lf 10939990040) (lf 16040468647))) (node (node (lf 9597722763) (lf 1126003273486450858) (lf 66528037642343) (lf 868419)) (node (lf 10268893331) (lf 15638012103) (lf 1126034063570387122) (lf 10268893331)) (node (lf 811043) (lf 123709085524113) (lf 1056863) (lf 811043)) (node (lf 12953460881) (lf 9150593986187843240136) (lf 102265050841116) (lf 12953460881))) (node (node (lf 43431850270731) (lf 106115557073053) (lf 1941613) (lf 133055269191766)) (node (lf 101715094446217) (lf 1679437) (lf 8121147479) (lf 101715094446217)) (node (lf 15503515783) (lf 133055269986450) (lf 8658034785) (lf 15503515783)) (node (lf 133603213598867) (lf 123709890928797) (lf 14362632278) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 4353710854812276670486) (lf 4722803382616941264928) (lf 16241279030)) (node (lf 792713258540826760) (lf 581699) (lf 1958119) (lf 16643981418)) (node (lf 103914386186389) (lf 131405532717255) (lf 2056315) (lf 103914386186389)) (node (lf 11611234445) (lf 118761685926086) (lf 102264245534736) (lf 11611234445))) (node (node (lf 40133852274697) (lf 1116994424494424216) (lf 131407277777123) (lf 12885639232)) (node (lf 14161436819) (lf 113812943986823) (lf 1085498367650955440) (lf 14161436819)) (node (lf 10335993998) (lf 132505178595533) (lf 16443613405) (lf 10335993998)) (node (lf 96768433111182) (lf 136904298930391) (lf 10201096216) (lf 96768433111182))) (node (node (lf 13624270987) (lf 1548349) (lf 132506789404841) (lf 13825163342)) (node (lf 118207768879239) (lf 14027399305) (lf 2007157) (lf 118207768879239)) (node (lf 1859747) (lf 8855378520966094717072) (lf 1007711) (lf 1859747)) (node (lf 132504104607917) (lf 50033349713947) (lf 10469720092) (lf 132504104607917))) (node (node (lf 9731956871) (lf 12684992669) (lf 16175177901) (lf 868442)) (node (lf 972861642219094152) (lf 14832771277) (lf 7986896951) (lf 972861642219094152)) (node (lf 15637749927) (lf 14295916693) (lf 8657838145) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 14832803997) (lf 15436374118) (lf 8929061900174174208146)))) (node (node (node (lf 1543626759) (lf 66524279136281) (lf 15101296848) (lf 113262180548666)) (node (lf 936845489248239752) (lf 1679561) (lf 4722875450107926020144) (lf 936845489248239752)) (node (lf 846763051944411276) (lf 936862535504150670) (lf 8255266907) (lf 846763051944411276)) (node (lf 15906250925) (lf 118761685827734) (lf 9664413712) (lf 15906250925))) (node (node (lf 110511187435657) (lf 4501284810151336165402) (lf 131407143297191) (lf 131954281152576)) (node (lf 99516339626131) (lf 118211393151111) (lf 4501537042520553046066) (lf 99516339626131)) (node (lf 35736342732817) (lf 114912858284177) (lf 137455329968348) (lf 35736342732817)) (node (lf 130853293572238) (lf 136903762043033) (lf 123155503644696) (lf 130853293572238))) (node (node (lf 86321394720907) (lf 106115557187741) (lf 136905372803241) (lf 131955220676686)) (node (lf 1253401) (lf 8560262142083443769480) (lf 16443662517) (lf 1253401)) (node (lf 1482915) (lf 63228026183699) (lf 974911) (lf 1482915)) (node (lf 132503030800529) (lf 4501428942383386017818) (lf 131951865233436) (lf 132503030800529))) (node (node (lf 1171595) (lf 4228341815) (lf 1957999) (lf 126458870415456)) (node (lf 1269787) (lf 14832738445) (lf 4722911483303528562744) (lf 1269787)) (node (lf 12416524425) (lf 16443482325) (lf 3178789) (lf 12416524425)) (node (lf 12685058227) (lf 6510338135) (lf 16644333688) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 136902151184565) (lf 63229100089443) (lf 126456320278586)) (node (lf 10403094675) (lf 1630279) (lf 132507192074449) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 1712209) (lf 2056379) (lf 8117414155484147122316)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 131951059927056) (lf 8707709976289488486540))) (node (node (lf 900812294115631238) (lf 138001394393259) (lf 1044962122311188646) (lf 14362001475)) (node (lf 954862087250813074) (lf 1035941177416278150) (lf 134706483585203) (lf 954862087250813074)) (node (lf 53328528744465) (lf 132506252353741) (lf 134156258083004) (lf 53328528744465)) (node (lf 11879686289) (lf 136904298930377) (lf 133051108442136) (lf 11879686289))) (node (node (lf 112711552966797) (lf 12685107373) (lf 1117020816129196200) (lf 123159664394326)) (node (lf 101715094462613) (lf 50033081278475) (lf 16443416757) (lf 101715094462613)) (node (lf 98967590600866) (lf 133605092909203) (lf 4722915986902753198142) (lf 98967590600866)) (node (lf 63225878470707) (lf 53332555816989) (lf 1335350) (lf 63225878470707))) (node (node (lf 13892706439) (lf 4722659250934311682080) (lf 7449960551) (lf 136354475212896)) (node (lf 12550643867) (lf 4058707078566841499662) (lf 136905641238713) (lf 12550643867)) (node (lf 58827831877675) (lf 1761367) (lf 3342675) (lf 58827831877675)) (node (lf 16443187381) (lf 6376054863) (lf 13825065014) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 4353710855362368127014) (lf 4722803383716721393696) (lf 15435874358)) (node (lf 97316511015049) (lf 12953551032) (lf 16175194319) (lf 136354877866086)) (node (lf 837755303000948874) (lf 131405666967751) (lf 136905573990584) (lf 837755303000948874)) (node (lf 837764100167843978) (lf 119311441748119) (lf 85771570872336) (lf 837764100167843978))) (node (node (lf 13355901063) (lf 136901614182553) (lf 4353927054535982596166) (lf 12885450816)) (node (lf 14161207443) (lf 98531217821732469624815622) (lf 1085498367919587536) (lf 14161207443)) (node (lf 1261718) (lf 53331750363153) (lf 16846266589) (lf 1261718)) (node (lf 16040468623) (lf 136903762043093) (lf 10200989720) (lf 16040468623))) (node (node (lf 10403029131) (lf 1126003273486450842) (lf 66528037642281) (lf 16107044931)) (node (lf 118207768879251) (lf 13490512009) (lf 1099011914909499570) (lf 118207768879251)) (node (lf 1368227) (lf 132505178546321) (lf 1056831) (lf 1368227)) (node (lf 16174817457) (lf 8265118743802991411352) (lf 105563585773596) (lf 16174817457))) (node (node (lf 43431850270727) (lf 12953559213) (lf 62129722712109) (lf 136353804124246)) (node (lf 119309428007061) (lf 14027432139) (lf 8121147447) (lf 119309428007061)) (node (lf 1035920284480454790) (lf 14564368595) (lf 8658034753) (lf 1035920284480454790)) (node (lf 837768498751226002) (lf 15101305037) (lf 737315) (lf 837768498751226002)))) (node (node (node (lf 1335435) (lf 1515577) (lf 123709890961617) (lf 16643981366)) (node (lf 936828446616682632) (lf 614467) (lf 1958095) (lf 133057014022256)) (node (lf 121506572230805) (lf 113813078204559) (lf 8255332459) (lf 121506572230805)) (node (lf 15906218155) (lf 972895731106496662) (lf 105562780467216) (lf 15906218155))) (node (node (lf 84122371432583) (lf 1531963) (lf 128108608643271) (lf 123158187999296)) (node (lf 15944596496403) (lf 127008023060679) (lf 1085497268139327664) (lf 15944596496403)) (node (lf 18143888220177) (lf 114912858316945) (lf 16443613373) (lf 18143888220177)) (node (lf 130853696258214) (lf 123709622509721) (lf 113259898847256) (lf 130853696258214))) (node (node (lf 11476885643) (lf 35738222026781) (lf 136904835915977) (lf 123159127523406)) (node (lf 14429642899) (lf 15638143177) (lf 16712114419) (lf 14429642899)) (node (lf 10773348927599370633250) (lf 1728595) (lf 1007679) (lf 10773348927599370633250)) (node (lf 132503030833297) (lf 4501428942933745877066) (lf 123155772080156) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 7084401006900703232156) (lf 132507057627309) (lf 16107044954)) (node (lf 972878684850667668) (lf 15906513101) (lf 7986798679) (lf 972878684850667668)) (node (lf 12416589993) (lf 14832836821) (lf 3162371) (lf 12416589993)) (node (lf 1089973376418857106) (lf 14832738461) (lf 1335402) (lf 1089973376418857106)))) (node (node (node (lf 4764852231) (lf 66524816023577) (lf 15101264080) (lf 117660227125306)) (node (lf 1204243) (lf 1745097) (lf 4722875450107657584688) (lf 1204243)) (node (lf 990878240020267148) (lf 1071971074416656526) (lf 8255266875) (lf 990878240020267148)) (node (lf 12684992653) (lf 118211594469526) (lf 123154966773776) (lf 12684992653))) (node (node (lf 110512261177481) (lf 4501284809600976371738) (lf 1071984270166999238) (lf 133053792796736)) (node (lf 99516339658901) (lf 127007486173319) (lf 4501537042520552914994) (lf 99516339658901)) (node (lf 53328528777233) (lf 132506252353743) (lf 137455329968316) (lf 53328528777233)) (node (lf 1450033) (lf 136904298930389) (lf 126454038577176) (lf 1450033))) (node (node (lf 95117487743115) (lf 12953559227) (lf 136904835670185) (lf 133054732320846)) (node (lf 48932092911641) (lf 1663051) (lf 16712114389) (lf 48932092911641)) (node (lf 1417385) (lf 102158438020455122562727954) (lf 909407) (lf 1417385)) (node (lf 132504104607889) (lf 1810525) (lf 133051376877596) (lf 132504104607889))) (node (node (lf 13892706443) (lf 1581121) (lf 7584211051) (lf 15033253984)) (node (lf 50031738724379) (lf 15906480269) (lf 4722911483303528431672) (lf 50031738724379)) (node (lf 15637881001) (lf 14832803989) (lf 3350935) (lf 15637881001)) (node (lf 16443154611) (lf 6510338127) (lf 12482723894) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 136901614280857) (lf 15436898466) (lf 12483117114)) (node (lf 12013707411) (lf 47834058006599) (lf 132507057856721) (lf 12013707411)) (node (lf 990895282651824268) (lf 62128917192783) (lf 16846315707) (lf 990895282651824268)) (node (lf 11879669903) (lf 66526426882073) (lf 133050571571216) (lf 11879669903))) (node (node (lf 900812294652502150) (lf 102816351084699) (lf 1071984270166769830) (lf 737347)) (node (lf 954862087519248530) (lf 1035945575462789254) (lf 133605898215603) (lf 954862087519248530)) (node (lf 53330676293657) (lf 123709085556881) (lf 1056891) (lf 53330676293657)) (node (lf 16174686381) (lf 123709622395033) (lf 136349643374616) (lf 16174686381))) (node (node (lf 918828891648401546) (lf 12685107357) (lf 1117024664621220008) (lf 126458199326806)) (node (lf 119307280507029) (lf 113813212455051) (lf 1117027414004367540) (lf 119307280507029)) (node (lf 1368103) (lf 133055269994707) (lf 2056431) (lf 1368103)) (node (lf 63225878437907) (lf 51133398294557) (lf 12483584058) (lf 63225878437907))) (node (node (lf 13892706439) (lf 4722659250934043246624) (lf 7449960527) (lf 868453)) (node (lf 102814874558611) (lf 4058707078566841466894) (lf 136905641107641) (lf 102814874558611)) (node (lf 58827831861259) (lf 4353854988144777773126) (lf 3178861) (lf 58827831861259)) (node (lf 12685058197) (lf 1843297) (lf 14362001462) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 4353710855362368126998) (lf 4722803383716721328160) (lf 868406)) (node (lf 114908697059465) (lf 12953551024) (lf 1974511) (lf 16107044970)) (node (lf 1286173) (lf 114912858267791) (lf 136904768684216) (lf 1286173)) (node (lf 11879686315) (lf 119311441649815) (lf 10939924496) (lf 11879686315))) (node (node (lf 13356032135) (lf 864792845361676440) (lf 4353927054535982596134) (lf 113262583201856)) (node (lf 12013756563) (lf 118211393167559) (lf 1085498367919587504) (lf 12013756563)) (node (lf 1261710) (lf 62128917192721) (lf 16846266557) (lf 1261710)) (node (lf 11476983951) (lf 119311441764505) (lf 102264782405656) (lf 11476983951))) (node (node (lf 10403045515) (lf 1126003273486385306) (lf 136905372803303) (lf 16643981379)) (node (lf 10268893319) (lf 14564335817) (lf 9224471048769685307570) (lf 10268893319)) (node (lf 1400995) (lf 132506252353681) (lf 1007735) (lf 1400995)) (node (lf 16174686353) (lf 9150562459341049888920) (lf 113260167282716) (lf 16174686353))) (node (node (lf 9731956875) (lf 12953559197) (lf 13429734148748914294828) (lf 15033172058)) (node (lf 119309428007049) (lf 14832738507) (lf 7986896999) (lf 119309428007049)) (node (lf 11879653543) (lf 14832804051) (lf 8657969249) (lf 11879653543)) (node (lf 1089973376486105250) (lf 123709890863261) (lf 1335386) (lf 1089973376486105250)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 123709823844560) (lf 105565599039546)) (node (lf 936845489248256140) (lf 680003) (lf 1974385) (lf 136355548954736)) (node (lf 103914386186381) (lf 131405532684431) (lf 8255332443) (lf 103914386186381)) (node (lf 12685025453) (lf 118761685926038) (lf 113259361976336) (lf 12685025453))) (node (node (lf 92919001325703) (lf 4501284810151336230954) (lf 128108608413863) (lf 126456722931776)) (node (lf 46731190542357) (lf 118210990497927) (lf 1990771) (lf 46731190542357)) (node (lf 35736342732825) (lf 123709085573321) (lf 16443482301) (lf 35736342732825)) (node (lf 130853696258190) (lf 136903762043081) (lf 117657945423896) (lf 130853696258190))) (node (node (lf 13624369291) (lf 106115557187765) (lf 136904835915945) (lf 126457662455886)) (node (lf 14429642887) (lf 14564270217) (lf 136905641320629) (lf 14429642887)) (node (lf 1384611) (lf 50033618231379) (lf 974959) (lf 1384611)) (node (lf 106114751733905) (lf 4501428942933745877018) (lf 126454307012636) (lf 106114751733905))) (node (node (lf 1187983) (lf 4362592315) (lf 15906480301) (lf 16241279066)) (node (lf 972878684850667656) (lf 14027432077) (lf 7986798647) (lf 972878684850667656)) (node (lf 11879653513) (lf 16443449557) (lf 3187075) (lf 11879653513)) (node (lf 1482805) (lf 1008927826794610844) (lf 16107462768) (lf 1482805)))) (node (node (node (lf 9597689991) (lf 66524279021593) (lf 123709823844560) (lf 12482986042)) (node (lf 5570224147) (lf 1745101) (lf 132507192107217) (lf 5570224147)) (node (lf 990895282651873428) (lf 1071971074416623758) (lf 8255135803) (lf 990895282651873428)) (node (lf 15906349229) (lf 1777753) (lf 126453501706256) (lf 15906349229))) (node (node (lf 110512261243017) (lf 103916399648923) (lf 1071984270166999206) (lf 136352327729216)) (node (lf 117108525703317) (lf 127008023044231) (lf 4501537041969656250418) (lf 117108525703317)) (node (lf 53330676293661) (lf 123709085573265) (lf 137455329837244) (lf 53330676293661)) (node (lf 62126769446929) (lf 123709622493337) (lf 10201415704) (lf 62126769446929))) (node (node (lf 112710479093899) (lf 103916399665309) (lf 1117024664621465768) (lf 136353267253326)) (node (lf 3246879176145877778452) (lf 50033081294923) (lf 16712114357) (lf 3246879176145877778452)) (node (lf 1482921) (lf 133605092925651) (lf 909375) (lf 1482921)) (node (lf 8855301943827363070096) (lf 53332555817045) (lf 136349911810076) (lf 8855301943827363070096))) (node (node (lf 13892706443) (lf 2398355985748246003744) (lf 7584211047) (lf 131956428636256)) (node (lf 10537361555) (lf 1695823) (lf 4722911483302723125304) (lf 10537361555)) (node (lf 15637749897) (lf 16443416725) (lf 3178821) (lf 15637749897)) (node (lf 12685090997) (lf 6376087639) (lf 12885426230) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 106115288604825) (lf 16242204834) (lf 131953878499386)) (node (lf 14161191059) (lf 56630687948871) (lf 132507057856689) (lf 14161191059)) (node (lf 10403111055) (lf 53331750412305) (lf 16846332141) (lf 10403111055)) (node (lf 16040468651) (lf 53332287234073) (lf 136349106503696) (lf 16040468651))) (node (node (lf 1138699) (lf 138001260044443) (lf 1071983720075411622) (lf 15033172035)) (node (lf 1237015) (lf 14027399367) (lf 1126034063570518226) (lf 1237015)) (node (lf 53330676293649) (lf 132505178579089) (lf 1056887) (lf 53330676293649)) (node (lf 12953460905) (lf 136904298930329) (lf 10940022812) (lf 12953460905))) (node (node (lf 918828892453707914) (lf 106115557138589) (lf 4501501009324950700106) (lf 14362165334)) (node (lf 101715094462601) (lf 13826097355) (lf 8121147507) (lf 101715094462601)) (node (lf 11342766215) (lf 117661972979858) (lf 2048238) (lf 11342766215)) (node (lf 102816485367955) (lf 53332555767837) (lf 12886237248) (lf 102816485367955))) (node (node (lf 1695887) (lf 106115557171377) (lf 7449927759) (lf 15435907174)) (node (lf 102814874558603) (lf 4058707078016750108686) (lf 136904835801273) (lf 102814874558603)) (node (lf 12550774955) (lf 4353854988144777773078) (lf 3162479) (lf 12550774955)) (node (lf 16443220149) (lf 70925010313249) (lf 737334) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 4353710855362368028694) (lf 4722803383716452892704) (lf 16107044918)) (node (lf 114910844559501) (lf 12953518256) (lf 16040911055) (lf 16241279082)) (node (lf 86322065875085) (lf 131405666967695) (lf 1121530463204868280) (lf 86322065875085)) (node (lf 12684992683) (lf 118211661586583) (lf 9664118800) (lf 12684992683))) (node (node (lf 13745036271623) (lf 1116998273120764072) (lf 4353927054535982366758) (lf 117660629778496)) (node (lf 14161240211) (lf 127007486189767) (lf 1085498367919390896) (lf 14161240211)) (node (lf 1228942) (lf 123709085573325) (lf 16846135485) (lf 1228942)) (node (lf 16040419471) (lf 123709622509769) (lf 105563317338136) (lf 16040419471))) (node (node (lf 11476787339) (lf 1126002723126591642) (lf 132506789404873) (lf 117661569302606)) (node (lf 14429659287) (lf 15638077641) (lf 1126033512673722546) (lf 14429659287)) (node (lf 1466531) (lf 8265082710607389065360) (lf 1007727) (lf 1466531)) (node (lf 106114751766673) (lf 9150593986187708924056) (lf 117658213859356) (lf 106114751766673))) (node (node (lf 9731956871) (lf 12685058205) (lf 16175177933) (lf 15435874394)) (node (lf 828746454143238280) (lf 15906480331) (lf 7986896983) (lf 828746454143238280)) (node (lf 12416524455) (lf 16443416787) (lf 8657969217) (lf 12416524455)) (node (lf 1089970077883973778) (lf 15101304989) (lf 15033720928) (lf 1089970077883973778)))) (node (node (node (lf 89070240874630) (lf 66524816023607) (lf 15101296856) (lf 12482797626)) (node (lf 936845489248256136) (lf 11953940565911115726914) (lf 62129856716849) (lf 136355683172466)) (node (lf 121508719730837) (lf 1071971074416656582) (lf 8255332411) (lf 121508719730837)) (node (lf 11879686285) (lf 972895731106496662) (lf 117657408552976) (lf 11879686285))) (node (node (lf 92919001391241) (lf 4501284810151336230938) (lf 131407143526599) (lf 12885770304)) (node (lf 86321931657363) (lf 127008023109831) (lf 4501537042520553046098) (lf 86321931657363)) (node (lf 53328528777241) (lf 132505178595529) (lf 15906611389) (lf 53328528777241)) (node (lf 130853696225422) (lf 119311441666201) (lf 10201284632) (lf 130853696225422))) (node (node (lf 13624500363) (lf 106115557187757) (lf 136905372803273) (lf 13825294414)) (node (lf 963853893275631750) (lf 15638012041) (lf 16443662549) (lf 963853893275631750)) (node (lf 1417379) (lf 63228026216531) (lf 974943) (lf 1417379)) (node (lf 132504104607913) (lf 4501428942933745811482) (lf 10469851164) (lf 132504104607913))) (node (node (lf 13892722831) (lf 4362592311) (lf 131957301805228) (lf 16643981402)) (node (lf 972878684850651272) (lf 15906611405) (lf 7986667575) (lf 972878684850651272)) (node (lf 15637815465) (lf 14564368533) (lf 3326211) (lf 15637815465)) (node (lf 12416622771) (lf 6510338139) (lf 16241680498) (lf 12416622771)))) (node (node (node (lf 10134560903) (lf 106115288703129) (lf 1859683) (lf 123157785346106)) (node (lf 10134659219) (lf 14228750536) (lf 132507192107185) (lf 10134659219)) (node (lf 990895282651873420) (lf 1071970524325265550) (lf 2056435) (lf 990895282651873420)) (node (lf 15906218125) (lf 66526963769431) (lf 9664544784) (lf 15906218125))) (node (node (lf 756688309946753158) (lf 103916399583387) (lf 8781695141208057757862) (lf 13825065027)) (node (lf 810733705035423890) (lf 963883583378350214) (lf 134706483716275) (lf 810733705035423890)) (node (lf 35736342700049) (lf 132505178595473) (lf 137454792966332) (lf 35736342700049)) (node (lf 12953460909) (lf 136903762026649) (lf 131951596797976) (lf 12953460909))) (node (node (lf 95118293082253) (lf 12685107381) (lf 1080992019110232232) (lf 14362034262)) (node (lf 3246879176145877778440) (lf 58829979639883) (lf 136905641074869) (lf 3246879176145877778440)) (node (lf 1482925) (lf 118211795902611) (lf 778303) (lf 1482925)) (node (lf 1466419) (lf 53332555817037) (lf 442403) (lf 1466419))) (node (node (lf 1171591) (lf 4722659250934311747616) (lf 7584211023) (lf 133055940280416)) (node (lf 10537361547) (lf 4058707078566841499718) (lf 136905641238745) (lf 10537361547)) (node (lf 1400875) (lf 9003002018649834406036) (lf 3162439) (lf 1400875)) (node (lf 12416622741) (lf 6376087631) (lf 548918) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 136902151184553) (lf 893029) (lf 133053390143546)) (node (lf 10403111059) (lf 47834057990151) (lf 132507057660081) (lf 10403111059)) (node (lf 10335993998) (lf 62127843434513) (lf 16846332125) (lf 10335993998)) (node (lf 11879637135) (lf 66526963769369) (lf 85772107743256) (lf 11879637135))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 1908841) (lf 15435874371)) (node (lf 47832447000599) (lf 14564270279) (lf 1126034063570518194) (lf 47832447000599)) (node (lf 319523) (lf 132506252353737) (lf 1056879) (lf 319523)) (node (lf 16174686377) (lf 136903761928345) (lf 10469425180) (lf 16174686377))) (node (node (lf 1171471) (lf 12953559221) (lf 4501501008774590709802) (lf 131955757547606)) (node (lf 119307280507017) (lf 13691871370) (lf 8121147495) (lf 119307280507017)) (node (lf 15503532199) (lf 133055135768722) (lf 8658034801) (lf 15503532199)) (node (lf 133603213615283) (lf 15101305045) (lf 13825761358) (lf 133603213615283))) (node (node (lf 1187857) (lf 106115490054320) (lf 13503521126143666995278) (lf 131956831289446)) (node (lf 12550627475) (lf 131405666967755) (lf 136905574121688) (lf 12550627475)) (node (lf 11611234443) (lf 4353854988144777674774) (lf 3187075) (lf 11611234443)) (node (lf 16443154581) (lf 4722803383716721393744) (lf 15033172022) (lf 16443154581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a4623a84770c99 0x4fe09f81410849 0xc4a0a0c2c5052d 0x108a349c317057a) (w 0x6d413d469589be 0xa5a34cc20d0d2f 0x14542ac469b875e 0x1a7e23a85588d3b)) (q (w 0x1a86137820f0405 0xc52351c16908b5 0xb8c0a046a58036 0xa5a354c3150d4f) (w 0x1742198c32b0662 0x49a355c66b07b2 0x4e420346ad818a 0x3241c846af864a))) (q (q (w 0x144428986148d63 0x9b413785f28d67 0x137c270865a8d6b 0x11cc23c867e8d6f) (w 0xfbc1f886568d73 0x1a0c27586628d77 0xfd433246b78d6e 0x182a35dc6bb0cb2)) (q (w 0x17ea35ec4e109de 0x1afe35e866309c6 0x180a354c6a9062d 0x1a0a360c4df09c6) (w 0x1b06360860b09da 0x1b0e0a381e1001d 0x1b16160842d08b1 0x1b1e15e82c50721)))) (q (q (q (w 0x137c23c8441084d 0x1b2622084f4884f 0x14ca365c1ef03c5 0x1a9a366c1870316) (w 0x132c26046cf86c6 0x1b4e10b81588da3 0x104a36ac3bb0825 0x113c27f46d78666)) (q (w 0x1b6e06381268db3 0x49236ec0c70245 0x178400746df80fa 0x17e2371c0710dc3) (w 0x1c400746e580fa 0x3a2374c5d90dcf 0x9e2375c0c7075e 0x73c14346ed84da))) (q (q (w 0x1bc619f84128ddf 0x185a379c2650235 0x18a237ac60d0ad2 0x3a37bc6650ad2) (w 0x177400745e58bca 0x1bee2f3800e8df3 0x3dc37ec5db001d 0xcb414b46ff81ea)) (q (w 0x1c0e1f183df0e03 0xc3a382c40f0826 0xc9c2084707855e 0xa5c385c3e30e13) (w 0x1c3638283bb076a 0x1c3e1f183df052d 0x98c29b81910509 0x1b4e10e86d28e23))))) (q (q (q (q (w 0x192234dc3a50d35 0xfe432b471380fa 0x1c34323471587ee 0x157238bc3f507ee) (w 0x122c31247198916 0x1c7619382968e37 0xbac298471f8c4a 0x1c8e14b84db0e43)) (q (w 0x1c9632a84e30bf1 0x6b2393c5d9001d 0x6dc142472982fe 0x198a396c2630e57) (w 0x1cbe31385fb041e 0x17fc2fd83970c15 0x1cce03981248e63 0x1c342fc47358202))) (q (q (w 0x1ce60db81588e6f 0x1b4a39dc07d0359 0x5622edc5db036e 0x15d414745e18bc2) (w 0x5140a382408e7b 0xa12369c5190da6 0xef435f473f84c6 0x1c409247418756)) (q (w 0x1be43a2c1010e87 0x30409147478c1a 0x1d1c3a5c0ff0e93 0x132c28147478c1a) (w 0x1d3e28c855c8e9b 0x90a39cc1bd0e71 0x1d2c007475184a6 0x1be22ecc5f30bb2)))) (q (q (q (w 0x3fc2f2475380e6 0x1c409447558202 0x1d4e3a986248eaf 0x3fc37c826f0e4d) (w 0x3fc00747598202 0x9bc2ff475b8202 0x1f4094475d8c56 0x17d427186348ebf)) (q (w 0x17fc27186788ec3 0x1d960e182808ec7 0x12fa3b3c4710ab9 0x32c37347698996) (w 0x1032373c123024a 0x113c38782970672 0x1dae281850509a6 0x13fa3b6c5630cc5))) (q (q (w 0x159c31a476f8996 0x159433c47718abe 0x158431a47738abe 0x158c33c47758c56) (w 0x10ea3bac7750ad2 0x1cfa3bbc15f0892 0x179e2f381590e72 0xa1239cc2e50821)) (q (w 0x1dee13187798392 0x7ec1b9810f0175 0x186c28a8668821f 0x25c08746b38d66) (w 0x26408480ba821f 0x1a041a786668213 0x174c125861e8efb 0x18a41a786328eff)))))) (q (q (q (q (q (w 0x189c1fa86288f03 0xdcc08580ba8f07 0x11f432d47858132 0x177c00747878c8e) (w 0x19c42b086828bbf 0x1e2e0c081ac8f13 0x4661f582690231 0x129c25282c708b1)) (q (w 0x11e423a86848f1b 0x19d42b0868c8f1f 0xb2c25447738ee6 0xacc18a4791858a) (w 0x54c0ab82288f27 0x1e5e0ec822e8f2b 0x1e660a98157044d 0x40a3cdc13504ed))) (q (q (w 0x32c007479d800a 0x764104479f819a 0x192c1fb86648f43 0x1e962bf856a8f47) (w 0x18ba3d3c36f0175 0x23d4c689041e 0xaea2b5c56d0ad6 0xe7c204456d857a)) (q (w 0x1eae01183148813 0x15b618b856d0625 0x9da3d6c1850305 0x6cc13d47af8e5e) (w 0x83410785ba8f63 0xfbc1f986488f67 0x84427947a38f46 0x1ede19782968f6b)))) (q (q (q (w 0xd1a3dcc079024d 0x1eee25284a7058e 0x1ef60ad81770361 0x136a3dfc1d90405) (w 0x76410247c186da 0x1f1605e82068f87 0x1f1e29b81fd0a61 0x1f260c3818d0359)) (q (w 0x58c3e5c1650359 0x14c40fe84da8f9b 0x73404447cf8a6e 0x1f4e24f846e8fa3) (w 0x9e23eac4470945 0xdc429b47d78492 0x1f6e199840c8fb3 0x1a5a3eec2cd0121))) (q (q (w 0x14d23efc5570a82 0x6cc24847e184a6 0x153c2a086c88fc7 0x1f9625186308d93) (w 0xa5a3f3c2110c69 0xe4c1c682a50742 0x1fae1fb86288fd3 0xfbc31447ed8c4a)) (q (w 0xc5a3f8c62b0fdf 0x1c1a3f9c487055e 0xcb438f4707890e 0x1104278471f8c4a) (w 0x1fd61d0840e89e3 0x1e0a3fbc04b0249 0x12c3e547f9871a 0xabc09281630ff7))))) (q (q (q (q (w 0x1c643a9855b0712 0x17743fc80cb0f3e 0xbd438f87830742 0x84012838a8ff3) (w 0x1e0c38f83a10ff2 0x941c947f985ea 0xdac14b47fd8042 0x1fe63fc87f08fff)) (q (w 0x200603e848b0625 0xc3a3fcc7ed0ff2 0x1c7c4004803854a 0x201631483f70c4a) (w 0x1d4e31280790ea5 0x1be40b187fb0251 0xc5c01282af070e 0x18a41fb86250ea6))) (q (q (w 0x17742ad880506ae 0x18923fcc7f90f06 0x1fe431483f70e32 0x1d6c0c147f98fe2) (w 0x6b4027879f0252 0x5943fc87830bba 0x1774157816302a6 0x5963f680250f06)) (q (w 0x18c428284270c69 0xb0424281670c5e 0x18b415c8163057e 0x17740b284310612) (w 0x9414c87f902b6 0x59418587ec82cb 0x1f431241658ff2 0xe2a184c62907ee)))) (q (q (q (w 0xc5438f83570742 0xfbc312862b0916 0x1e0c3cf862907ee 0x1774007830902ca) (w 0xc5419687f08617 0x5943f586250916 0x55c0ea44278612 0x116c28181ad044a)) (q (w 0xd9c20e843302d2 0x4a41c480c706aa 0xccc19a83a10f9a 0x177417a83150e3e) (w 0x13c18481650f06 0x1fbc3158427009a 0x189424587f90616 0x1b3c1c843098fd6))) (q (q (w 0x1fe43c187fd0617 0x109e184802102ca 0x169c31a82110d91 0x18ac1d583a90863) (w 0x18b431883950fde 0xc5424384830722 0x5942fa8783084e 0x5961848021003a)) (q (w 0x13d4364843f0fc9 0x5960b287ec8613 0x128c253816f08b1 0x1b261b68296884f) (w 0x1b3e1d083a7052d 0xe4a3e6c2110be9 0x104431547e58562 0xb7c1f782e505c6))))))) (q (q (q (q (q (q (w 0xa5a3fcc04d0c52 0x1fe409447fb8772 0xe423f6c7ed00fa 0x1fe618883270d9e) (w 0xeac1d484310be9 0x120c2068631072a 0x1c7c383830f0c5a 0x18ac3fc875306ae)) (q (w 0x1fb41fa862707de 0xe4c31483f70c4a 0x10c631483f50c4e 0x1b3a3fcc365052d) (w 0x1fbc31587fd87c6 0x10c63c184310722 0x48a3f7c1f104d5 0x15041844805814e))) (q (q (w 0x169c31a87cd0a9e 0x1b3c1d583a905de 0x1c1c3168413072a 0x10c4312830d0fda) (w 0xfd4313841107ee 0x6c2184c1270c52 0xc142ee800f0096 0xc240b284310606)) (q (w 0xac43f483570252 0xc9c21883050e3e 0x1fac3c183090c4a 0x76425943098fe2) (w 0x1f360f782248863 0x18a41f784130c55 0x1b3c16d83108fd7 0x18ac31287eb070a)))) (q (q (q (w 0x1d4c2ee879f07de 0xc2431480cb07ee 0x140c0b9845685b7 0xbfc0d847eb89fe) (w 0xc5a3f6c165009e 0x17743cf87ed0e36 0xb6c18480cb0ea6 0x1fb631483f70c4a)) (q (w 0x5ac3f8c16f0a09 0x6bc0d8817f03aa 0x6cc249480782ca 0x201c31a8441035e) (w 0x1d4c0b285530a82 0xccc31883350632 0xfbc31583f70c4a 0x1fb415783030c5a))) (q (q (w 0x32c16d871f0742 0xfbc312862b0f3e 0xc242ee862907ee 0xb6e20b845c82cb) (w 0x1c720b2c1650f05 0x1f418b4309865a 0xccc18745418916 0x168400745dd8906)) (q (w 0x1c7e1b283888b43 0x17941fb848b0bbd 0xc9c3fc47538196 0xc442078783865a) (w 0xe223cfc3870706 0xc42181c4130606 0xc0c1c283a10612 0x1cc092804d0f3e))))) (q (q (q (q (w 0x78c26387228f3f 0x106c298853703fa 0xa5c175855b0912 0xa1c0fa82848e47) (w 0x2c3ad87228fdb 0x2c065840b0dce 0xe9c3a983a10752 0x73401d808a8e47)) (q (w 0x15d2403c065011a 0xa3e14780010f4a 0x2b40558029004e 0x9e09580d501ae) (w 0x1c8c014c70f0821 0x122415c40ad874e 0x2b42098389057a 0xa0a056c7530f3e))) (q (q (w 0x35e36581e303e2 0x5622bac4890835 0xa0c3ca81f902d6 0x19ba391c52d050a) (w 0x12fa3cfc65507ee 0x1b9c2ba875b01ae 0xb1c3b787230ab6 0xd94174835f052e)) (q (w 0x2b41c18413081e 0x31c06587530016 0xe341b2840e815b 0x1c8e36782970dcf) (w 0x29c0a6c14d001d 0xa141c981f50452 0x12240d182b9050e 0x1c8c174840f0756)))) (q (q (q (w 0xc1e02283070d8e 0x1c8e2f283f70bbd 0x1d4e20983a70051 0x2b40938123060e) (w 0xc340538722860f 0xc1c1d48391071a 0x2b40938123008a 0xc1e0d18284815b)) (q (w 0xa14141816b0451 0x1d6e19f82968e47 0x46a3d2c0650249 0xfdc2fc480984c2) (w 0xfdc2d7480b8bfa 0x1dc093480d8b56 0x2b4408c0cd101f 0x104c174840e815b))) (q (q (w 0xa4414a83c51027 0x19241fa8646902b 0xbfc39c48178e2a 0x110424942ff85be) (w 0x2b424588168e73 0x206604f8126815b 0x634141481b824a 0xc7c39c481d850e)) (q (w 0x1044162840e8e73 0x20861b68530903f 0x156c19c8495052e 0x195c07985c69047) (w 0x114e22984fe904b 0x101a019c033052d 0x1a6c3584827864a 0x20a612586ec8d63)))))) (q (q (q (q (q (w 0x20ae2a5853b04ed 0x20b627f81730a05 0x1042417c5110cd5 0x13742ac48318676) (w 0x20d61a783cc9067 0xb6414748378a2a 0xaf421d428f85aa 0x158c13b42d5858e)) (q (w 0x20e62b3855885b3 0x20ee23b831b05f1 0x1f3a41ec4450951 0xed414b483f8ab6) (w 0xecc3fd48418776 0x1d6e19c875a8ff7 0xa5a22fc2d708bd 0x210e3c884a508d6))) (q (q (w 0x21160f981fd0481 0x211e220839f09e9 0x14c2424c51b0ab9 0x5401d484b8a2e) (w 0xe4a426c091011a 0x1f2c0d8484f855e 0xc4a428c48b0f97 0x49a429c04d008a)) (q (w 0x2fc1bf485580de 0x2166032811e90af 0x101a42dc39f0805 0x994141485d863a) (w 0x218614e837e90bf 0x222431c4410d29 0x126c27f40dd81ba 0x219e14e82f690cb)))) (q (q (q (w 0x21a61c480230719 0x21ae189801f061d 0xe223dac39b0f69 0xaea434c8690572) (w 0x1faa436c30f10d6 0xea4206486f8752 0x21ce14e837a90e3 0x21d617782eb0819)) (q (w 0xffa43bc8650819 0x59c28248798636 0xada43dc44d086a 0x21f62198435004a) (w 0x10f2159c2b30879 0x13fa351c4330d46 0x132c425487f888a 0x220e18c84109103))) (q (q (w 0x108a442c3950805 0x3cc1e74887853a 0xf7c42548898a2a 0x10441b584129117) (w 0x223e387884a911b 0x128a448c2af0711 0x1140934893888a 0x84c16c48958246)) (q (w 0x226614c82fa912f 0x106a44dc20d04f5 0x51c0f4441b8292 0x10760a4841c83d3) (w 0x60a0f3c14703cd 0x50c0b14183828a 0x7ae0a381ea82c7 0x78a0f2c14703c9))))) (q (q (q (q (w 0x51c36541e3828e 0x1eb60a287ac8d97 0xa8a2bac1490ae9 0x107c23242a38512) (w 0xd4e1468352883f 0x1aba08cc0590231 0x94c36944658aca 0x35e0a380d68d5f)) (q (w 0xa3a369c565104d 0x102c411428b8516 0x208e2b48402851f 0x211a413c3f3080d) (w 0xe6442b48478ac2 0x2276277855890af 0x52a000c56f0001 0x15f423f414b8ae2))) (q (q (w 0x15be2bf857688ff 0x223fc57f08fd 0x50c00740018ae6 0x5460a8800e8287) (w 0x3a0a4c149001d 0x51c0074145828a 0x53e0a7800e828f 0x3a2b8c5e9001d)) (q (w 0x17b400745738bde 0x15f62de800e8aef 0x3a2bfc5f1001d 0x161400745bd8bd6) (w 0x1e0038158801f 0x562005c00b02b1 0x5a4362400d801a 0x161617587d282b3)))) (q (q (q (w 0x20ea2f4c4e30d41 0xcfc14745eb87e6 0x17b61fa8836851f 0x215a2f7c4df108d) (w 0xb5c43345f189de 0x145c25e46a188f2 0x1f4e28b855c8d8b 0x51a41bc0a31009)) (q (w 0x156241dc00b000e 0xb5c1e548478a22 0x219e16b83d090af 0x131a44fc467084d) (w 0x211a450c4bf06ce 0x12042ae48a388f6 0xc3c02482de914b 0x121c2ae48a7862a))) (q (q (w 0x14d40ca846e9153 0x90a445c88b1157 0x10408948ad81f2 0xa12457c0f7024a) (w 0x28c1ae48b184c2 0x22d6054835c9167 0x45c04b81fb0171 0x20c245bc1230226)) (q (w 0x1ec425348b987ca 0x22f627185589177 0x14da16dc46105b5 0x144c2ac48bf84a6) (w 0x230e12482d89183 0x1572462c419095d 0x3cc1e648c78906 0x221e23c88869193)))))))) (q (q (q (q (q (q (q (w 0x12400182bb0629 0x21b4466c2df1197 0x23463578282919f 0x14d23f1c4610fc5) (w 0x11dc2ac48d384b6 0x235e00e814291ab 0x12ba419c50d1065 0xd3c43948d98992)) (q (w 0x236e033812690e7 0x156246ec41908b9 0xb5c17b48df8a16 0x49a471c47b11c3) (w 0x22ac29848e5817a 0x103a473c4d31157 0x14341e548e98766 0x48c06d811291d7))) (q (q (w 0x45c04c80b881b7 0x7c1c948ed8236 0x23c609a882291df 0xa8a479c34b10ad) (w 0xb5c46e40138026 0x23d6063838c8547 0x23de1f483eb052d 0x208247cc34b0795)) (q (w 0x23ee3e7882186d6 0xd7a47ec2650509 0x23fe1c883890146 0x111c21949018556) (w 0x241615584811207 0xf36078834b0799 0x128a483c1d30509 0x1292484c2c1057a)))) (q (q (q (w 0xe42485c4a7058e 0x4c17b490d818e 0x6cc376401385f2 0x133c1aa84bc921f) (w 0x134425f49118a2e 0xfc00880009227 0xd4c2bc82fb05ee 0x61bd837f012a)) (q (w 0x1572008c2ab0711 0xb0421a403f8a12 0xc6c2034095887a 0xd4e129824485ef) (w 0x79a2bcc2b50721 0x2456123824503e2 0x13d248bc75b0821 0x43c0774919872a))) (q (q (w 0x245a087c28301da 0xaf447f47f58fea 0xa4c480491b8526 0x3bc04b80ba9203) (w 0xb5c17c491d81da 0x24860e98286923f 0x1012491c0cd0af1 0x119c29849258636)) (q (w 0x24a62278296924f 0x24ae1d683a3052d 0x21f2496c44b0865 0xa5a43ec433057e) (w 0xa1a1dbc3bf076e 0xba40a0492f8442 0x95c29a414186d6 0x2940f3493189aa))))) (q (q (q (q (w 0x21ca499c241048a 0x4ec411487389ca 0x24de0e584aa926b 0xfb249cc1950a69) (w 0x132c440853304b6 0x11a4299493b8a2e 0x12f445a84be927b 0x24fe2768558916b)) (q (w 0x115a4a0c06f0249 0xabc219494382de 0xd3c1bd4945890e 0xc3c15f886c928f) (w 0x135e26b85029293 0x1a9615886a50721 0xa5a4a5c367052d 0x239c14b494d89a6))) (q (q (w 0x253e16384fe91cf 0x23fa4a8c1330809 0xc4a4a9c293054a 0xd2c1c94955808e) (w 0x256614983ec92af 0xa0a468c25311a1 0xb943ff495b8442 0x1c1c17384a292bb)) (q (w 0x257e1948483088a 0xc4a3dbc3290f6d 0xcbc401496180e6 0x258e1ac838c9007) (w 0xa5a4b2c0a10d95 0xa541e049679042 0x13409249698522 0xf0616583c092d7)))) (q (q (q (w 0x78a4b6c2a5114d 0xb943fc496f83e2 0x25ce22584fe92e3 0xd7a041c0830071) (w 0x28c448497586c6 0x1a8a4bbc2af0722 0x1f3a4bcc4330596 0x14123e7c29508ce)) (q (w 0x24b24bdc44d0446 0x78a496c487054e 0xa54237497d86b2 0x26061a7837c92ff) (w 0x482486c69b1219 0xafc453498381ea 0x261e2418291130b 0x17b24c4c4d50a05))) (q (q (w 0xee4387498b81e6 0x103a4c6c4130822 0x14a427f498f8e1e 0x264e26885349323) (w 0x1d6c4cac3df081d 0x253e265894e932f 0x266614b82ef0945 0x2522200c3d90801)) (q (w 0x1c224cdc2ef1126 0x1c261dc87fb0e1e 0x1fea4cec4450865 0x87c282499f864e) (w 0x14c427b84a29343 0x64429949a388ce 0x269e0fe8500934b 0x26a6165816f08b5)))))) (q (q (q (q (q (w 0x150c221821509e9 0x28c0a142158aa2 0x58420d44438042 0x144430249ab835e) (w 0x181423d85f8935b 0x1afc15786c0935f 0x26ce07a87269363 0x84c30549b5808a)) (q (w 0x26de06385a28427 0x26da4dcc04b0289 0xfec3058731073e 0x26ce07b89b28e63) (w 0x26de1f283e1052d 0x23c24ddc51b1149 0x2c39349bd87b2 0xc742c349bf801a))) (q (q (w 0x270e28b88a49383 0x6aa4e2c2e7114d 0x1b9418a49c78386 0x181423d85f908e2) (w 0x26fe00389be9393 0x272e1b683630979 0x6b2034c069035d 0x12840d749cd838a)) (q (w 0x27460dd81ac939f 0x1b942a0896b05bd 0x17e423986070652 0x27264e4860508f6) (w 0xe4c06680cb0e4d 0x27561b1835c93a7 0x18124ebc9470c11 0x275a4ecc60708e6)))) (q (q (q (w 0xabc2fd87670a2e 0x21440b181b08ecf 0x275e0f8853490a3 0x181423c87670c05) (w 0x154c2a683950bfa 0x6c22a9c9c90532 0x14da3b3c1af0f5a 0x57c21a49c98a32)) (q (w 0x154e2a989ae93b7 0xc524eec0f90249 0xd8c45949df80fa 0x278617182de9167) (w 0x1c9a4f1c81f0789 0x10424f2c10101fe 0x87414349e7866a 0xa0a4f5c1cd13d3))) (q (q (w 0x27be12e89ed842e 0x90a458c1c71161 0x97414149f183c2 0x98412e89be93e7) (w 0x45c04c811a93eb 0x5d4167884c93ef 0x5a40b141758122 0x27e60af81aa859f)) (q (w 0x27024fdc18d094d 0x26024e0c6e500da 0xc7c2c3498189ce 0xb5c1e749fd8c0e) (w 0x1c9a500c5f913ff 0x26fa501c09f10a6 0xe42502c217043a 0x51a221c3890886))))) (q (q (q (q (w 0x1e32503c0a10036 0x1e8a504c1530376 0x83413b4a0b80fa 0x25d64ba8390941b) (w 0x1bea507c2b10fca 0x2840a34a11819a 0x285606686ba9427 0x21440b181530305)) (q (w 0x7cc0f14a178ece 0x285a50cc4c7097a 0xc5250bc8510096 0x286e2a089e193c2) (w 0x1d9a50eca0b024d 0xc5250fc1b10096 0x1f942a0830b8616 0xabc42847e58562))) (q (q (w 0x2886026804b0a82 0x32c37d8a23824a 0x1e8c35d8a1d142a 0xafc15c46bb9416) (w 0x28561c9838d1417 0x1aee35d848b0f45 0x6b248ac1811229 0x50c0d84a25890a)) (q (w 0x3343f24a27828a 0x15023f2c48b00fa 0x59c0278163055e 0x122c03e81af035a) (w 0xabc02788509453 0x28ae24583150626 0x1792516c4a109fd 0x1f9450e80cb1446)))) (q (q (q (w 0x1e8c03e848b0cae 0x1aee35d83f107de 0x1e8e06680cb0bc9 0x49a50ec13b0b5d) (w 0x4c44144a23819a 0x1f7e09b87de945f 0x48a3c9c4870f25 0x32c2d04a318196)) (q (w 0xabc21e4a338b5a 0x14cc17783ec946b 0x12fc11a8a378a6a 0x1fcc185884e846b) (w 0xb041c8430b855e 0x7c505484f8596 0x10f2505c393071a 0x33a51cc01d003e))) (q (q (w 0x171a51dc0030012 0x111421a48299052 0x104c1f08308947b 0x30406285e4947f) (w 0x290e01486ba9483 0x1c12522c021024d 0x291e35d87098e12 0xc5a524c2a70e1d)) (q (w 0xb9416f4a4b85be 0x293e16082ba949b 0x49a0ccc1990015 0xafc15d4a519476) (w 0x205c38686ba94a7 0x295e07b812494ab 0x29442f280231435 0x49404f848b14aa))))))) (q (q (q (q (q (q (w 0xfd438a8713024e 0x10642584715902e 0x295622784a28963 0x159417b4a598906) (w 0x296e4e588b485ef 0x89252ec0f90245 0x146445f4a5f818e 0x2c0038572917f)) (q (w 0x6f40db800694c3 0x6f40db8a6094c7 0x6f40db883a94cb 0x29a60c3818294cf) (w 0x29ae00580070df9 0x26fc138800d0d5e 0x1792536c217043a 0x1bf2537c00b000e))) (q (q (w 0x3144074a7184e2 0x29c6538872694e7 0x29d630a82710bf9 0x6b40d4848902c5) (w 0x155c2a583ce94ef 0x29ee16b860494f3 0x1c0a281430355 0x1cfc5364a7d8016)) (q (w 0x29b61ec85fc8e7f 0x6b40d5804511ad 0x29fe0068a6a91af 0x2a0613881b71409) (w 0x2a042ed81b70d5d 0x146c0f345db8e7e 0x29f20f3c245047e 0xd941af46af801a)))) (q (q (q (w 0x2c00686f88e7f 0x12145044a7d800e 0x2a0603b86f89413 0x1d1a541c4850355) (w 0x176c2fa827114e6 0x30407f81288bb7 0x2a1620c845e8e8f 0x1be2540c0711501)) (q (w 0x189a543c0ff0202 0xada544c629069e 0x9c42fa4a8b812a 0x18b414e8626951b) (w 0x2a460fa8240951f 0x5ac549c1670355 0x2a5e12c8932952b 0x136a54cc36506b9))) (q (q (w 0x121423747d98fb2 0x1b3429a853305de 0x2a343064a9b8ab6 0x2a762348a08951b) (w 0x49254fc0770251 0x48c06280c10dd2 0x2a42550c5db04de 0x59c0d44a9183de)) (q (w 0x29cc4f24aa382d6 0x176c137826d0be6 0xc9432845db9542 0x3fc37d4aa1863a) (w 0x12fa552c6170202 0x167a553c55b0aea 0x16ba554c5d5073e 0x12a2555c66f073e))))) (q (q (q (q (w 0x150c42e4aad8eb6 0x185c1cf8aaf8aae 0x169430885890c42 0x2ace232861c9563) (w 0x29f242ec85d0c21 0x2a3255aca6b04da 0x1c45384a8d8d6a 0x2ae60938ab780ee)) (q (w 0x29ae5358271137d 0x5fc53880cd1571 0x2adc53581b70352 0x2ae65468219043e) (w 0x29c244848b1429 0x2400281290ece 0xf642e04abb8196 0x61c1424abd8c2e))) (q (q (w 0x2b0654681b7157f 0x6ac24488051415 0x6dc55d8ac100fa 0x87c55c80cb001a) (w 0x2aba402ca8d0432 0x17fc557c38d072a 0x16fc1c6812b0752 0x161c09189b5014e)) (q (w 0x32c53b806d0dca 0x29da4dac271000a 0x20144da8ab7148a 0x26fc0db85db0b46) (w 0x2a3410c821f04e2 0x9c44df81b7157e 0x26d65468219043e 0xe3455783a91549)))) (q (q (q (w 0x48c2e080a70256 0x1624065800d04c2 0x1b455b82850c22 0x2a3403b819f00fa) (w 0x6dc0bf8a76955f 0x32c0108a6b14e2 0x26d42d28aaf024e 0x86410f85db100a)) (q (w 0xb840134805951a 0x18042fb83950d9e 0x2402013c0bd0bae 0x204c20983490a2e) (w 0x161c2ae85bf004e 0x17fc1cf8464804f 0x58c0d087f3004e 0x161c303860b0aae))) (q (q (w 0x180c39c85f8804f 0x9c0d884890916 0x70c0e086070b0e 0x1345518a770366) (w 0x26cc538803d0096 0x49c09280cb019a 0x2a3410585550a86 0x201430585db0b46)) (q (w 0x22644e9402784e2 0xa140e18607063e 0x2a342ab855503ea 0x29c372807100be) (w 0x1dc37480cb0246 0x9c4013806d0b0e 0x6862448a14807b 0x6f40d081831525)))))) (q (q (q (q (q (w 0x48c053803d0452 0x1ba403e80710196 0x1e54546802700ee 0x9e13888050bb6) (w 0x6ac03b816702c5 0x1f442e403d835a 0x6861cf85570a86 0x59c0b180030305)) (q (w 0x1ce40d081ae8e73 0x18842ed85a50f2a 0x1ce603e8ab08343 0x5840c18a2910b9) (w 0x150c0d08739035e 0xfec03f87950aae 0x16944028621073e 0x6b20d0c5db004e))) (q (q (w 0xfec03f81a10e72 0x6862ed8027100a 0x155c0d081c31565 0x2014310839f151a) (w 0x6862ed80270b4a 0xcfc30c84410c39 0x103c209870f1202 0xbac0fa85388e73)) (q (w 0x1c3c0b384110452 0x10741d386cf086a 0x18842ae85170e72 0xf7c556485d887e) (w 0x1ce244cc1c30fea 0x15740fc85170f82 0x1874220861910ba 0x1ce6310843f1132)))) (q (q (q (w 0xa64308831f11c1 0x186c20e8433128a 0x15542ae851714ea 0x1fdc0d8485d8aae) (w 0x33455b8a710fef 0x12d41a583930196 0x109414c815b0402 0x152c30d84190d2a)) (q (w 0x187c2f985550aa2 0x226430e885d0c32 0x26a44804201951a 0xa140e1845508b6) (w 0x8040b9822903ea 0x18842ed87390fa6 0x8065468027100a 0x185a212c0f51461))) (q (q (w 0x9c0d082018402 0x68409c82008343 0x68601385db0b4a 0xf9420882ed0235) (w 0x115607a81108403 0x2a8c55381f90451 0x1bf4092804b0e7e 0x32c06686cb156e)) (q (w 0xd2415e86c70712 0x176c20788130826 0x122c242807f100a 0x60a03fc0270342) (w 0x1a560928aa30096 0x1fa39cc3591429 0x82c2a885431232 0x188424486190882))))) (q (q (q (q (w 0x684242861d100a 0x17bc30b407f804e 0x121430c861d00fe 0x169410581a10912) (w 0x9c40286210bb6 0x6865518a7680ff 0x32c06686fd0096 0x7040368127024a)) (q (w 0x2a34013807f0b12 0x1fe11b8284804f 0x3fc51844418342 0x1b4038800e8e7f) (w 0x69c2ae480580ee 0x18bc137860490bb 0x86410f80069133 0x2a0413786e891c3))) (q (q (w 0x3343ac46e980ee 0x1cfc3748127024a 0xa1411c855c8eb3 0x69e3ac81a70336) (w 0x8f403f819d0ab9 0x9c3ac81a7024a 0x284c2ad824080ff 0x40453b827d144e)) (q (w 0x49c0928aa3019a 0x1fe013873f00fe 0x68c0d3c2530509 0x9c03f874f0473) (w 0x27c203fc0270eb2 0x11c12249198a36 0x106a4dac101024a 0x146412049d38902)))) (q (q (q (w 0x494503824293e3 0x28a62658532940f 0x28c611f80a103cd 0x39a503c9b5140d) (w 0x31401680ed0f4e 0xa1411b81a8805b 0x2a4e12682828f4f 0x6c2551c48b1435)) (q (w 0x11ba557c55d047a 0x14d42998ab185de 0x298c55cc1f91567 0x1e9c14181c3036e) (w 0x49c2d3802104a6 0x146403b812514e6 0x29cc2d14abb84de 0x27940924abb9576))) (q (q (w 0x2afc03885d8957f 0x5b407345d98456 0x2aec2ec85a2957f 0x2b0608081248bb3) (w 0x1be4561c2530505 0x176c3a38ac59582 0x176c56186e88e8f 0x8fa3a3c7470e96)) (q (w 0x6f4006824d03ba 0x3fc0d3819b036e 0x1d1c2d380710b42 0x77655d85d904de) (w 0x168211fc0ff0249 0x176413787471582 0x77411f81dd1576 0x454178805a83bb))))))))) (q (q (q (q (q (q (q (q (w 0x1ba409245d98222 0x48a55dc0f90e8f 0x1dc561807f019e 0x3e455d81251583) (w 0x2b0255dc1dd01a2 0x2b0609281dd01a2 0x2b0e316826f0c05 0x2b1e53e826f137d)) (q (w 0x2b262df826f0b85 0x28023a3cac10e8d 0x4042ab854b1436 0x17f409388990046) (w 0x2802560c9e501e2 0x155c2a58ac10916 0x280607885fd1132 0x12242fc86a11585))) (q (q (w 0x104418c855d1546 0xf4c1ec875d0a32 0x49c01188991402 0x155c4f285fb0bfa) (w 0x1a823aec7590202 0xf6431584110632 0xb5c1e7855707a6 0x152c244871b1586)) (q (w 0x3c453c471b8aae 0x16142084a0185ae 0xf4c1ec862b0a6e 0x8f40be82371402) (w 0x286c0d781b10c4a 0x40409380230042 0x1d6431386290e36 0x2264078875d04de)))) (q (q (q (w 0x2b243ae826f0df2 0x1d1c0808abb0dd2 0x9345488282847b 0x6c40d4855b14c6) (w 0x6743d346e980ee 0x49c0108aae8e37 0x1ba23acc0770e8e 0x1d6409380210e36)) (q (w 0x1ba611e874700ee 0x49c562807f019d 0x9cc0ee80d10346 0x7763a786e9047a) (w 0x93c1268a950d5d 0xa1c1428239046e 0x8dc2208ac4846f 0x8f413986e903ba))) (q (q (w 0x8de11f81dd8e8e 0x8da050c0a10245 0x284123423790ba 0x14640ee80ff046e) (w 0x77610f82868143 0xa0a11bcab10a69 0x8e612685191572 0x28e411ec161035d)) (q (w 0x11061de840e847f 0x1ba619d8341052d 0x1c6e00d8021035d 0x23dc174870f07d9) (w 0xa541a3474786e2 0x6bc02381828eb3 0x59c0a98a950ebb 0xc407447a782d6))))) (q (q (q (q (w 0x2266129828090bb 0x14da3eac4810fa9 0x12923a3c5330e8e 0x2322500c4450902) (w 0x120422c48c98a2a 0x14ca53cc4a70956 0x2a5628c84d504ae 0x2ac61fd86bb1269)) (q (w 0x103255cc21f1131 0x2fc3e14abb8eb6 0x2b0e0fa85009583 0x14e2562c21f0a01) (w 0xa5a561c4d51586 0x1415c4ac98686 0x116a15cc35f11fe 0x113421a4acb8596))) (q (q (w 0x2b3e24184a8959b 0x21b415d82e5114d 0x9a429c4ad18ab6 0x145c3b44ad391ee) (w 0x2b562ed80ea8ed3 0x2b5e310839b0b49 0x2b66305839b0b45 0x26fc0db852d0509)) (q (w 0x141427f821f0432 0x2b6e209840f058e 0x13fc24c84890fd5 0x1f403683488933) (w 0xf43e4844515bb 0x6dc14281870932 0x13fc2818219137e 0x2b6c14b8371105a)))) (q (q (q (w 0x12664098413081e 0x7f40b7818d137d 0x140c2828283050e 0x17fc1cc85fb004e) (w 0x9b42fa83950932 0x116a24cc2710456 0x97c4df4adb858e 0xa0c14381bd031a)) (q (w 0x126456c85fb004e 0x9b411585f50b46 0xb5c32e402784e2 0xe5c1cd85b084db) (w 0x16ec1cc86788933 0xe7c2d644998932 0x2a40f44ad98cb2 0x28920f4c1f30972))) (q (q (w 0x289616384570942 0x2b7e14982950691 0x126624c8ad90cc5 0x21a256cc3d91191) (w 0x16d2570c3890582 0x19da571c6730732 0x1aba572c5b90732 0x11c0d54ae7832a)) (q (w 0xf7c237853895d3 0x140c3984aeb852a 0x26fc0fd81fd15aa 0x6f414183950bfe) (w 0x2a342ed8287036e 0x1cc601382710456 0x70456ac2c90071 0x103c143810f037a)))))) (q (q (q (q (q (w 0x176c5398a8d0826 0x9c11583950e62 0x1cc603a8a2a804f 0x1bc2515cae9035d) (w 0x6ba574c2911082 0x1a4a576c16f02d2 0x28a2577c29105be 0x1c43c54a298a2e)) (q (w 0x106c0af86ae8f17 0x9140c08a1295e3 0x9bc3134af38486 0x12242ae4af58bf6) (w 0x266e4ae899a95ef 0x2be60e781c9137d 0x2bee303831b0bf1 0x2bf60e381cd137d))) (q (q (w 0x156257fc6cf0825 0x4d413c4b018d7e 0x31439342798496 0x8ac3b34b038182) (w 0x1c561bc8714960b 0x1aea2c2c1910b09 0xe0c45940ad815a 0x24c628c89309167)) (q (w 0x1aea449c4811125 0x12043bb47178e2e 0x20ee006883a8eef 0x260252cc32f14b1) (w 0x12244fc498187ea 0x2c1e06288da93f3 0x29aa51ac4871469 0xfdc3504a6b801a)))) (q (q (q (w 0x246e162891a8d43 0x251a439c3f710e5 0xb144c3494789ce 0x10262b08408930f) (w 0x17c2492c5651249 0x122c42843f187e2 0x1cc600187308be3 0x1ed211cc1570471)) (q (w 0x55401647b589de 0x201e0018806805b 0xf42428c56511a9 0x15d44d543d187ea) (w 0x226e137889a91ab 0xdea4d5c4850ab9 0x15842034b0987f2 0x222e28b888a9617))) (q (q (w 0x22ea50bc48b142d 0x146411a48bb8ac6 0x200e2418802846b 0x251a1a9c51906a5) (w 0xfcc49243f587ea 0x251e1f789bc924b 0xc2a17bc3f305ed 0x2448a430b890e)) (q (w 0xb6002802c922b 0x228a1f9c3f310a1 0x1f450d485187ee 0x237e27388de9147) (w 0x21824dec18b08dd 0x122c30185f909d6 0x13416f4b0d8912 0x23be00d88ee961f))))) (q (q (q (q (w 0x6a2431c47510c5 0x33c51d802114d2 0xa1c14285db00fe 0x2a340938125013e) (w 0x29a612f82828353 0x3d42ec4b118bb6 0x2c6004825d0162 0x176617c8a7b0bf9)) (q (w 0x17c13885570aaa 0x118c3024b139036 0x15542a1814b0922 0x181c0d986010bae) (w 0x6f453581ed0386 0x8ac1388a8d036e 0x8644d382828297 0x124c10a843f0c16))) (q (q (w 0x6cc01385550a86 0x6f453581c30c0e 0x8ac5468271036e 0x175c2fb856b0296) (w 0x7042c3806100c6 0x186138822b151a 0x6f4535820b14d1 0x3541158a8d036e)) (q (w 0x9c40e085870256 0x2ac013822b151a 0x2adc09380bd00c2 0x1d9a030c22b1626) (w 0x33401085fb161a 0x9c2ab89b301ee 0x49c05e812504e2 0x28ec08140638456)))) (q (q (q (w 0x16fc03085d88157 0x15542ab8ab700c6 0x9c411585a31626 0x28ec0108b0480c3) (w 0x206c2458379019e 0x28845384063824e 0x206c03185fb019a 0x1b942458127024a)) (q (w 0x8ac13880610bf2 0x6dc0de8a6b1622 0xa2a030c22b151a 0xdf453a8063869a) (w 0x175c0138551017a 0x24c14f829b0c02 0x17c17d82f9156e 0x6a437285550aae))) (q (q (w 0x184143807f0bf6 0x9e138822b151a 0xa2c03183db1191 0x48c07a85bf0bfa) (w 0xa6c14f8093004e 0x2adc2fd82fb05f2 0x6a403f805f0dca 0x155c2aa8061050e)) (q (w 0x8ac30085d7151a 0xc3ce402784e2 0x13c3d640618252 0xc4c0d780638362) (w 0x27f2049c3190916 0x6a406ac1c10386 0x2a3404985f90297 0x24e01382710456))))))) (q (q (q (q (q (q (w 0x8ac546814b004d 0x10b4167414b84e2 0x280c09241a9804a 0x122c18a8025024e) (w 0x9c4049814b0bf2 0x2b9a049c0270632 0x121425384a902e6 0x181c14382850fda)) (q (w 0x1b406a8587063e 0x9c18c80930dca 0x9e138822b151a 0x60a049c2d308b9) (w 0x3560d58a2b0316 0xaea0a5c0a7098d 0x13c2b6418b95de 0x85609785c283db))) (q (q (w 0x116a138c04b11ad 0x218204ac435012a 0x295a145c5570aa2 0x1b4093429b80e2) (w 0xd941a4840c853f 0x22a15dc293052a 0x140217dc7a50086 0xc7c325434d888a)) (q (w 0x1ec3d543db8b26 0x289a248c48b08c7 0x6f4531800b001a 0x342bf4543836e) (w 0x10f22b6c0070016 0x145c48945d79516 0x1b961b3838c8bb3 0x1aba3cec4850e9d)))) (q (q (q (w 0x14da3d5c24f049a 0x1f6449e486188d2 0xf9436748d788d2 0x2c00681489227) (w 0x340a149a7800e 0x87c0de828093fb 0x288609a84049407 0x12fa538c5190a65)) (q (w 0x1f645384a7583f2 0xe4c15f87fe8fb3 0x8dc5384a8b871a 0x25fc26d42378a32) (w 0x7e411b85190fb2 0xb1c162850492ff 0x614e8000956f 0xa1c207816d021d))) (q (q (w 0x26762ad899c95cf 0x14045628219134d 0x9c05085a4958b 0x2c361d48412960b) (w 0x28ce1bc80cd1465 0x1c005800d0b41 0x2c00385bc9623 0x1c0a24b13801a)) (q (w 0x1c2ef4b15801a 0x8c258bc00d0016 0x12144e34231804e 0x2c0038143028a) (w 0x97c13189c7801a 0x132c2804b198506 0x185c20086149637 0x1992200c6bb0b82))))) (q (q (q (q (w 0x1e5a58ec64b05ae 0x73c0ee47978a1e 0x1d6a58ccb19163f 0x1c3c20a4b2189a6) (w 0x27c612989f09647 0x1aba592c25314e1 0x8644e34b27890a 0x28aa4e3cb19043e)) (q (w 0x2ca60a78b1982c6 0x186a4e3c77b138d 0x1a02595c50f0a16 0x13a41024b2d89da) (w 0x15842ac4b2f83b2 0x16942b0885a9663 0x1bea42dc6bb0c2e 0x2cce005800d000e))) (q (q (w 0x2cd62be8133001d 0x2cde005800d000e 0x2ce6099812f0b01 0x46c08a804300b5) (w 0x9c27487be80b7 0x1efe01387be9677 0xc00e81830359 0x17e259ec16702c6)) (q (w 0x3a48fc605123e 0x1aec1ff4b3f8016 0x2d061fd839f0ac2 0x2c00680070ae1) (w 0x29860068a609687 0xfec308831d0801 0x10062e085890266 0x8ba5a2c6bb0ab1)))) (q (q (q (w 0x4c413b4b47804e 0x17660ef85d89693 0x48a5a5c16b1665 0x11344d04b4d8036) (w 0x2d3e26a87749343 0x1982218c34f0861 0xe25a8c4e909de 0x662042c2c9010a)) (q (w 0x1a320ccc0470082 0xa125a9c5670ac6 0x88c58b4b558382 0x2843084b578436) (w 0x2b42ae4b59804e 0x273603689cc96b7 0xc525aec1c70509 0x1e4154831105fe))) (q (q (w 0x14541e742ff8612 0x5760ae81ae96bf 0x29cc5b0c0f70dc1 0x2d865b0812496c7) (w 0x3e4503ca070245 0x2d9e286865696cb 0xaca5b4c4730ab1 0x1b44ee42b382c2)) (q (w 0x10d4576809496d7 0x250607c894096db 0x1d2207dc0fb0dc1 0x1ac3c94b6f81ea) (w 0x1e4e036812480d7 0x1e925b8c0750359 0x9445b24b7381ee 0x2dde03b86e096eb)))))) (q (q (q (q (q (w 0xee422b8339094d 0x2de628085030ff6 0x2dee331872f05b1 0x9da566c15f1599) (w 0x9c2ac4b7d804e 0x2d160138b4496ff 0x1ba25c0c3350825 0xf86209840f07c2)) (q (w 0x1d7a5c1c2d708b9 0x944514b8581e2 0x2e1e0d885f10006 0x4c42d68b6f0b8d) (w 0x1c42c786e1026e 0x1b825c4c06d00ee 0x22841ae4b8b8096 0x3044c148a1898e))) (q (q (w 0x2e3640b85589307 0x1f0a5c7c0f1168d 0x1c6c5c547c3817a 0x171a5c5c09f035a) (w 0x4dc09885ad16c6 0x2e240938125013e 0x2e260e1828496c7 0xa1c130821d0bc1)) (q (w 0x27e25c8c9ef050a 0x17825c9c15f0eba 0x2e444f781bd036e 0x191c23d865c9723) (w 0x2e5e239865c972b 0x1aec33184991615 0x29440814b998cb2 0x1d9a528c1251036)))) (q (q (q (w 0x12642794b9b8042 0x2e5e5cb865e973b 0x2e525cfc825168d 0x13c2a04ba180fa) (w 0x24fe49f865a9747 0x2e6632c831d1731 0x1e1a5d2c3271081 0x16b25d3caf70e32)) (q (w 0x7bc2f04ba9941a 0xa1414181bd036e 0x191c5cc858e9757 0x99c13485e09733) (w 0x14dc48588f6975b 0x11c428b8b9708d2 0x11e40af865a972f 0x2ebe238865d01aa))) (q (q (w 0x197c23a8af70cb5 0x15a401387d69763 0xbbc1db47d78366 0x132c2818a290a6a) (w 0x1f5c13d820b0e5e 0x145c30980270366 0x1eda3ebc6270ad2 0x23dc3c3884b099e)) (q (w 0x129c252890b0892 0x145c5d88471175e 0x2c6c0b480d48f0f 0x74167484b8446) (w 0x2ec657880d4975f 0x57c32d84790cb9 0x1a76013869c9767 0x145c5d689930bc1))))) (q (q (q (q (w 0x14d42658b7a976b 0x1fbe0ca87ee96f7 0x2e5e5cb87871769 0x26e052809b0229) (w 0x26c50c41eb83d6 0x145c29a84b703d2 0x113c556409b83d6 0x2e5c3c38bac83d3)) (q (w 0x7643eb866083d7 0x12de32c86130bf6 0x2a9c3c3c84b1759 0x145c26588810a6a) (w 0x75c01381eb1602 0x184c2fd81d90cc2 0x103c3a085588faf 0x9c3eb84b7174e))) (q (q (w 0x17ec0ec86610a2e 0x195c38b86130a2a 0x132c553855c896f 0x2ec2425c5170faf) (w 0x14d4553826704d2 0x1afc26587691102 0x12dc5d44b018a2e 0x189c2fd8613004e)) (q (w 0x195c38b869c896f 0x184c313890f03d6 0x26c244878683d7 0x13b458088810cb6) (w 0x243c2fd81eb0d7e 0x45204dc6130c4e 0x2ecc3708bad015e 0x6b40d5807700e2)))) (q (q (q (w 0x8bc11680f102ee 0x11c432b8515004e 0x184c31384b7121e 0x49406086e283d7) (w 0x7ac2ac422d8246 0x145438b809b16a2 0x17ec30980270cae 0x17ec30980271752)) (q (w 0x23a448b409b8c4e 0x1964331865f03d7 0x8be2b485630ace 0x12de4c18a7316c1) (w 0x26c5b1858f00da 0x222a371c627045e 0x22e414b8345099e 0x4ec32c881f0822))) (q (q (w 0x2d8c2c786e30b5a 0x1b8e313822f0136 0x16b410687c3053d 0x1b8c3308b51096e) (w 0x26c5b1858f00da 0x8bc2fd8613004e 0x3d4370409b8c4e 0x29cc25b822d00e2)) (q (w 0x1b8e01387b0896f 0x1c5e2d6820d045e 0x1afc5ce89e3081d 0x132426584cf0cc6) (w 0x1efa3c3c5170a6a 0x2e5403e81af02b6 0x1e1c3308b5108e2 0x92438b85ad041a)))))))) (q (q (q (q (q (q (q (w 0x189c11784b70136 0x4923d8c6130bf6 0x2dda3dfc1271716 0x1f0e091812701ea) (w 0x452487c50f1689 0x1b843e180f5012e 0x2e323e1c07700e2 0x1ec43e187bf0916)) (q (w 0x1e1c3308b510a1e 0x12dc2d6820d0e2e 0x92411785fb004e 0x8be30986270136) (w 0x1ba4043836f0235 0x4ec32c840f0822 0x2d8c2c784b70b5a 0x156c1b68534810f))) (q (q (w 0x103c20887bf0dd2 0x12dc2d6813b0cb2 0x2d8c2c7806d010e 0x189c04d8249045e) (w 0x26e517858e810f 0x20a2117c0270f2d 0x6cc3138613010e 0x196422086628e2f)) (q (w 0x189c38b85690ac6 0x10441da86e88883 0x1e1e32c8717881e 0x11045b181350b1e) (w 0x110604385c70c4e 0x16b4106812d04e9 0x17ec01381b30882 0x184c04385c70496)))) (q (q (q (w 0x6d437642758c4e 0x212c3f788808883 0x1e5e03e87be8ddb 0x92c01386ed0f5d) (w 0x189c30980870b8e 0x29cc5c7822c8ddb 0x143c0ec8b9e845b 0x17ec37687af8cc2)) (q (w 0x184c04385c70496 0x145c5bd46ed8c4e 0x21c2e3824b004e 0x1bb637686270c26) (w 0x2df4106822d0b59 0x1bb4330850f03b2 0x21c2e3824b0bf6 0x9aa116c6270c26))) (q (q (w 0x2de40fa803d030e 0x14842528a0108a2 0xf624289ab0a4a 0x1bb628b84cb0a69) (w 0x1ec629c8b21094d 0x147423387fb10ed 0x121401e855d0f62 0x159c32c86630cbe)) (q (w 0x21c31385690ac6 0x1e1c2d6403d84ea 0x2d8c09681350b1e 0x171c313803d045a) (w 0x1b54055403d810e 0xa7c1a08125013e 0x21e036803d0e1e 0x2ae32e84ed1181))))) (q (q (q (q (w 0x157423884890cb6 0x8b62fd80270d76 0xf9c32c813b0dc5 0x141a13ac4b70b5a) (w 0x1264227887f167a 0x14a423480d50806 0xf4c24287911216 0x196409d86bb11ee)) (q (w 0x16b4106827507ce 0x189c01e85fb096e 0x11cc48742758c26 0x145c3308b510cba) (w 0x122449f44998aba 0x9d432f849908e2 0xf9c32b86bb0a2a 0xf42fd8613004e))) (q (q (w 0x27c429810284eb 0x1eba24cc127024a 0x9e432c44b78a2e 0x184c13a85c7004e) (w 0x26a13cc1b30c4e 0x171c0d98279010e 0x26e313861304ea 0x92c013879b0cb1)) (q (w 0x189c30982750b8e 0x2d242c742798e5e 0x9c3978279010e 0x184c13a85c70496) (w 0x92c25b42798c4e 0x9d42fd822d0b8e 0x197a116c6270c26 0x4c412581e90882)))) (q (q (q (w 0x205c05544418b8e 0x11c4244848b0cb6 0xf7c043858f0882 0x26c13c822d0e1e) (w 0x17ec309802704ea 0x1bc2043c03d0c4e 0x197c04dc70f0772 0x158c2b386590cc6)) (q (w 0xf431380870ad2 0x19742398b30807b 0x7e414140878a12 0x97c33180870a6a) (w 0x1022043c6590d76 0xc945c885ad0272 0x171a055c3d30b1e 0x21c1e980ab12a2))) (q (q (w 0x9c35d8659064a 0x163c0db81bd0bc2 0x70c32f855f0382 0x161429c40878cc6) (w 0x2da432e40ab8822 0x195c28a865f004e 0x1f41968498845b 0x1c3c11680ad102e)) (q (w 0xa0c0fc80ab07ce 0x17842af825f010e 0x70c0de81b70cbe 0x1afc331803d0c26) (w 0x8b624287a6810f 0xa1a13ac51316fd 0x98c2f08279845a 0x2e62204c03d0fda)))))) (q (q (q (q (q (w 0x1efc10e806d00fa 0x110613185e1050e 0x110424485ef0cb5 0x198c10884090cbe) (w 0x17844f485ad025e 0x21c2fd87ed04c6 0x196401e82650b8e 0x1026043803d050a)) (q (w 0x8b440a8add0d29 0x104413185e113d2 0x1fb41438285103e 0x1106043803d0812) (w 0x9c3df8ba10ab1 0x22d40ec86608933 0x17ec24c8575168e 0x126612486570a2a))) (q (q (w 0x12640568797102d 0xa1c116865f0abe 0x97c131852d0bc2 0x1afc331803d0a4e) (w 0x184c41283df010e 0xa14220840907ce 0xa0a043c03d010e 0x178412f84098432)) (q (w 0x1782220c1bd036e 0x1fb414281dd04c6 0xf6043803d0882 0xa5a043c3191125) (w 0x1106253879105de 0x1fea0bac1750955 0x1266208841307ca 0x12de240841d0869)))) (q (q (q (w 0x1eda2f7c467052d 0x1134562469589a6 0x1cbe05481e28dc7 0x10423c3c4cf0a69) (w 0xdac2204797868a 0x1e6e19984a88883 0x1ebe4c682c70e1d 0x8ba21cc41d0871)) (q (w 0x97c0f147b18492 0x1f0e16b8b5e8f7f 0x129c254846b1251 0x209619e8ac88fdf) (w 0x7d429947ef8fde 0x1374330482983f2 0x2c6c16589429097 0xb2c47b48538e9a))) (q (q (w 0x21de3a68b1b0dda 0x103a049c0931291 0x104419d88c18ff6 0x243c1a0870e921f) (w 0x37c045490f931a 0x24a61a086d481bf 0x19f249fc1310b8d 0x9da35cc6b90f1e)) (q (w 0x11ec329478f841e 0x139c34749438d0e 0xa341c0494989c2 0x1ec11e49518512) (w 0x278e4928684847b 0x28be0ca818d1401 0x19aa564c07b0361 0x11cc3284add88e6))))) (q (q (q (q (w 0xc6c2cc4b0188f6 0x180a550caa10b1a 0x12a2590c4ef09d6 0x74619b845103a2) (w 0x84e3d982130b45 0x1ece3d987e70b4d 0x1f9e2d5847b0b69 0x2c5259ec4450a09)) (q (w 0x86c2814b158016 0x132c45a4b4589aa 0x143428886869693 0x2da6288867296c7) (w 0x2dde327850b0ca5 0x2de632485110c9d 0x15ea442c3d31109 0x15a4313456b8ad6))) (q (q (w 0x9a4430457b8cb2 0x192407985c490c3 0x2e2e0798b4696f7 0x138c2ea4b8d8496) (w 0x142c3364b8f8b7e 0x3ea5b1cb630cd2 0x3459f40fb81fa 0x134c2814b3f800e)) (q (w 0x2e5628a86649723 0x2e5e09a813d0b05 0x212e4a4884b0cc5 0x17f2417c82f0d09) (w 0x19c08f4949935a 0x83c32a49ad818a 0x13b42fd4b998bf2 0x2492590cb210cb6)))) (q (q (q (w 0x342be4b9d87b2 0x21625cfc00b000e 0x342bb485981ee 0x17125d0c00b000e) (w 0x3dc2de4ba7826a 0x2eb605486ca9753 0x18a25d8c4bd097e 0xf642e14bb38a22)) (q (w 0x2ede2338892976b 0x2c525dcc1950949 0x13a42b94bbb830a 0x26fc003800b001a) (w 0x13a42728602977b 0x2efc5968608977f 0x187c2898686965b 0x2d9c3304bc19656))) (q (q (w 0x2f0e4e3868896cf 0x1b042ac4bc58d0a 0x98c12f89a6978f 0x19bc27185fc9793) (w 0x55c12f8ab29797 0x1a24288866e979b 0x19f42888666979f 0x2f4e41d88a097a3)) (q (w 0x2f562f985130c09 0x2cc25ebc25f13d9 0x2f662fc865509c6 0x2d725edc329094d) (w 0x4ec3184bdd849e 0x14542d24bdf8b6e 0x138c3464be18b5e 0x13b42d94be38c0e))))))) (q (q (q (q (q (q (w 0x269c5e94be58b46 0x345374bd3801a 0x27fe28889fe94df 0x163a5f3cb1513e1) (w 0x160a5f4c5ad0272 0x2ce659c859f0272 0x2fae588812f173d 0x7725f6c26316b9)) (q (w 0x24943354bef839a 0x16ac09785c497e3 0x16dc09785d097e7 0x2fde07c824497eb) (w 0x44408b83730171 0x2fee0e3827e97f3 0x18725fec83b0ed1 0x2fea5ffc6850a26))) (q (q (w 0x137c3404bfb84c2 0x13943474c0189ba 0x25e448086a29807 0xa644ab46a3855e) (w 0x300c3414957817a 0xd9c47f4c019802 0xe42601c2af1122 0x1c4fe4c05855e)) (q (w 0x269455949fd8016 0xabc24386a8934b 0x2af655e8614980f 0x1b963e086e509b5) (w 0x120c38389c514f1 0x2b8c32e49c5855e 0x1cce07b873295c7 0xe662cf83990b8d)))) (q (q (q (w 0xa12604c06512d5 0x40a5dcc1c91772 0x302e0918127008a 0x22404682c90075) (w 0x1de61308778981b 0x2c3a607c0f70245 0x540424b0f85ca 0x28ce0638a32810b)) (q (w 0x2732119c0270465 0xfdc47149cd890a 0xfbe1f78ad891c7 0x742564c48b1591) (w 0x122c45141d18906 0x2c60ab80b09147 0x222a56cc21d15cd 0x55c46b488b87be))) (q (q (w 0xaee1b182ba91af 0x1f62573c57515e1 0x143421847d98a32 0x7a614981e88863) (w 0x13ca443c4eb110d 0xa4c17f44f38ac2 0x2bc60a98b2885ff 0x277a000c3f90001)) (q (w 0x9c59743f98916 0x27fe1fb89fe93bf 0x10c2445c4cf1115 0x72c3f7443189de) (w 0xbfe00182fe8fdf 0x1d62000c4eb0001 0x20414244eb8526 0x23bc00f89748eb3))))) (q (q (q (q (w 0x16441ec858292eb 0x2cbe41d8be69653 0x11a446b855b094d 0x162409c85a497cf) (w 0x125e24b82849823 0x18650580611429 0xf16209888d0789 0x184a609c8150692)) (q (w 0xed448b4ad795ae 0x156260bc40f182b 0x1f040554c199782 0x26141e24c1b881e) (w 0x21321e2c8150826 0x16d23eec4130fba 0x185a426c65d0736 0x1942309c613072e))) (q (q (w 0x1a46348867f08fa 0x261634384790d01 0x2b562098ad501dd 0x1862395c2610e55) (w 0x173a60ec61b08f2 0x19a260fc5cd08f2 0x172a610c66708f2 0x66c1894aa99552)) (q (w 0x1a8e24386a29847 0x1b9a612c42f0725 0xcee19d86e90d9e 0x1932008c011052d) (w 0x1d740d546e788f6 0x29fc2878a608ebb 0x184e3098620984f 0x19ba614c1bd050d)))) (q (q (q (w 0x2e5430b4c2b87b2 0x30be07989fe985b 0x2c52618c70f0fe9 0x6246064c3382fa) (w 0x162a61ac1ad0313 0x4f44024c378272 0x4ec2d248059502 0x3fc0914c398c1a)) (q (w 0x2ece5d9862e9877 0x15f261ec25b16c9 0x40461fc0ff01f2 0x310e289862e9883) (w 0x1792622cc370b4d 0x13022f2c6fd0a2a 0x123c13d4c4786aa 0x142c319448f880e))) (q (q (w 0x310c3064c498c5e 0x2ed65da86289887 0x1892247c48f0ab1 0x219e317862910ce) (w 0x15fe07f81010afd 0x18ba625c29d0ca5 0x2552626c62d08f2 0x11e42de4955809e)) (q (w 0x312c3404c4f8ae2 0xa5a625c98106fe 0xb9c213489f913e 0x109e453830f0522) (w 0x314614a8329113d 0x314e31688c50c5d 0x18920f9c1f313ad 0x1b9c33e49d7951e)))))) (q (q (q (q (q (w 0xc3e3db830e8dcf 0x1b9c23c847d0c9d 0x296052814a8dcf 0x52e09e813b0b01) (w 0x2a1c0808135187d 0x170c099858a951f 0x122c3b34b97972e 0xfdc3264c3f80f6)) (q (w 0x145074c558cce 0x25d60028974941f 0x315e33583f70ca1 0x164262cc483084d) (w 0x1f45134c5b87ee 0x133c6234c5d8916 0x311e0248314899f 0x1ca62a187290015))) (q (q (w 0xc9c18483550fd1 0x317e1358ab28fd3 0x227a4a9c3a712a5 0xccc1d483a1074e) (w 0xfdc30a4c618906 0x52451a4c638c22 0x110e15789770886 0x23ea4bbcc5b0b19)) (q (w 0x23ee1d486cf05d6 0x160262dc2a50e1d 0x33446d45818262 0x319607a88b691b7) (w 0x1aea633c3f70cd1 0x319c3274c698e1e 0x4b409b858298cf 0x258e06589628b07)))) (q (q (q (w 0x1ee22c0c5810b3d 0xfdc3364c6b818a 0xe9c20943f78ca6 0x205c636c6bb1486) (w 0x1b5463683c498df 0x122c6378a430d76 0x63c02e43c598de 0x3a521c08b011e)) (q (w 0x1f3425f4c6d826e 0x28323e6c503105a 0x111443e4c6f8492 0xea4523881698e3) (w 0xf161e286bb0826 0x205c63487d31235 0x1f7c4064a47878a 0xaf462b8977121a))) (q (q (w 0x83c634833f0682 0x205c52380ad02ca 0xf1417486bb1016 0x253c48d40ad8f3e) (w 0x1aec20580ad18d2 0x1aea056c817078a 0x103a4a7c8170fea 0x230a406c80d0756)) (q (w 0xbac4bb8747026e 0x103c1d086cf0dd2 0x155c28b8b5b02ca 0x84435d8817078a) (w 0x2cea2abc79f1016 0x8443ef474782b6 0x26a44fc47df9016 0x1fb435748c395b6))))) (q (q (q (q (w 0x10d40cf815f148f 0x11439681831186 0x25e41c281270246 0x255c25a48c3878a) (w 0x315420c89df10c6 0x7643ef81651186 0x156c28c897718c6 0x103c1d088fb0dd2)) (q (w 0x8442ab841d07ee 0x205c1e285490a9e 0x253c62b879f1016 0x203435d8c67015a) (w 0x59605688170d76 0x5941fbc3a9081d 0x59605688170d76 0x594056881f0d75))) (q (q (w 0xd941b884c2815b 0xf1438186ba82cb 0x1b3c20744c3815a 0x1aec05683c5064e) (w 0xdb438244c38986 0xc9c1ef85191156 0x2b41848333007a 0x130c1e287150d76)) (q (w 0x3fc0808576815b 0x6d4098827a878b 0x130e3678704836b 0xd941b8889110dd) (w 0x6042f843718752 0x206c06781268a93 0x155e08087a48a9f 0x2ea35dc0730fe5)))) (q (q (q (w 0x1c0e07480ed03ee 0x160238ac91b0e1d 0x4b42e045818b06 0x138c302479f8b4a) (w 0x1f7e05688bc8f4b 0x17d2405c0ad0ab1 0xb9416e480d8f66 0x2c0423b868485bb)) (q (w 0x218e06a84a6902f 0x21be00f801b0721 0x193245ec4e310a1 0x215a461c65509be) (w 0x13b442848fb815a 0x164409e8628929f 0x25de09e859692af 0x18a24bcc25d0811))) (q (q (w 0x4ec2da4a1d943a 0x2b42014adb8c5e 0x1e963d2868896b7 0x164a4bbc9770ce5) (w 0x52e0a585b1026e 0x3156312847b0c5d 0x315e334847b0c91 0x18b2631c0ad16fd)) (q (w 0x19ca633c62508fa 0x161a634c64b13fe 0x17f24fac9f5120e 0x205c3274c7389da) (w 0x31d62ac8b019602 0x16f21a0c3410825 0x30bc2e84c7780ca 0x2dcc2de4c798d0a)))))))))) (q (q (q (q (q (q (w 0x31f615e841298f7 0x193632684ed0bf1 0x31fe33e84ed0c09 0x12f425f821912f9) (w 0x1fc40ee4c818a06 0x13b42c347f1843e 0x32160de81dc9907 0x31c50583cd0245)) (q (w 0x202a1e6c0ad0db6 0x8746144a0b89da 0x31ce63986669853 0x104a643c9631431) (w 0x9d2644c3df0eb6 0x2c043278af71186 0x23ec3d24275815a 0x1acc5bf48c39796))) (q (q (w 0x1acc46180ad0456 0xd2c13a8b010456 0x9d620982bd0712 0x230e36a82bd1219) (w 0x1c3c1e98c8904e9 0x158c32a42758a2e 0x3cc3e148fb8c4a 0x2b42b185d50d12)) (q (w 0x1f0c46485c28f87 0x158c31447c3815a 0xd2c6434b7f8cde 0xf4c452841b0f86) (w 0x18c23e1c22b07ce 0x1ac23b8c77116a6 0x1f0c3b842ad855a 0x145c13a88fb16fe)))) (q (q (q (w 0x1d8409a8b8e84eb 0x2aac20146b18ec6 0x16aa3b0c0ad0cca 0x2b6c33947c3926a) (w 0x2aae28b89aa926b 0x19cc2e58b1d1111 0x4d43324889815a 0x2f1a56dc6290b92)) (q (w 0x1acc013851715ee 0x2c0413a87750456 0x1d8a13ac0ad1556 0x1d8258ecbe3124a) (w 0x2fc43324761943a 0x192c23d8672943b 0x2bc06180e896a7 0x1a76056869c978f))) (q (q (w 0x25625bec24b16f9 0x4d42e449598522 0x1ebc27f4bf18c52 0x7d452f47af8996) (w 0x133c2158a370722 0x13fc3a686cb0ed2 0x297e4b184cb105a 0x297c20d86cb097d)) (q (w 0x8ac3a684cb12c6 0x297e28b82750f5e 0x2b8425f83590d95 0x297c47b844b0836) (w 0x13fc3a6822b0a2e 0x18c213ac2750996 0x18aa52fc5650ad2 0x17fa622c14b188a))))) (q (q (q (q (w 0x1efc51b4c8b89da 0xd6425f89110e1e 0x8ac4e1841b097a 0x25623dfc51704ea) (w 0x19423dfc7bf0de2 0x1a12646c6550abe 0x19aa647c6890abe 0x2a9a648c66f0abe)) (q (w 0x8ac4b187d303c6 0x25f425e4c93979a 0x2bdc3e9841b154e 0x46008841a992b) (w 0x145c13a87bf1925 0x99424b87d28f7f 0x9d41328533092f 0xa12649c5170f7e))) (q (q (w 0x1efc1328c97934a 0x1efe28b82751926 0x324e59985610ad9 0x258c60580c70e45) (w 0x134429682750456 0x446434c998f7e 0xb0c08580e88023 0x1c8c063890d0246)) (q (w 0x1992161c8f707d6 0x9d2643c66f0ac2 0x3264268852d0586 0x201c3d142c38f7e) (w 0xa5a3d1cc0b018e 0xbbc225842b0e3e 0x32045e48a290836 0xb0c26584ff105a)))) (q (q (q (w 0x9d6115851704ea 0x1892161c20f1175 0x1ac4201442b974e 0x214238fc0ad0eea) (w 0x1efe339864b004e 0x1d86332869b0ec1 0x9d43fe83d31111 0x18c409a85d0900f)) (q (w 0x2b4201842b07e6 0x9c1e988070e3e 0x1ff45558771072a 0x172238fc51504ea) (w 0x1c7c314866511e2 0x9d41ca83d30ffa 0x1d8c3df471f815a 0xf9c55587710ec7))) (q (q (w 0x1f0c31247bf8e3e 0x100c34d8bdf07e6 0x2f8a3e1c0ad072a 0x21e6056872510f2) (w 0x1f0c3b8839507a6 0x1dc413a802707a6 0x145438f83eb1556 0xf9c1f587610f7e)) (q (w 0xf4c55587710e3e 0x20a4391471f84ea 0x125e132885f092e 0x201c1f5869b0a2e) (w 0x1d8a3b0c71f04ea 0x9d43b087fd0ee6 0xd6461280a48ec3 0x31c3e98c0b0246)))))) (q (q (w 0xf1c28a83cd0456 0xdac28b83d312b2 0x2963b083fb04ea 0x1a6c28b871f092e) (w 0x29613a80a507d6 0x145401388790ab1 0x2b41fd87731602 0x9d41ca83d3014a)) (w 0xa58ec2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,619043469856193556496663543994),(9,6612337908430164117279736798462024),(19,516155),(20,15101198536),(22,828755250638954631),(25,954875282531164297),(30,14362820694),(31,1949819),(45,66498447197157976588845200),(48,69521167673662056581791894),(49,8781564512076563792014),(52,1071953479478681735),(53,1040445877024596103),(63,14429921343),(65,7379494858986439647366),(66,114910240563337),(67,1121528814205984849),(73,323987033015425018749485356989104517898338),(74,74962256325246109491724454),(77,136905372737757),(80,1531967),(82,74962366929140560647905339),(85,1099002018902016177),(86,95),(88,869294244422115472),(106,1071987015925760166),(107,106115355795602),(109,8117544759873340907660),(110,55919313100224310939861132),(111,65591900248762061748813964),(125,7896048723000072126550),(132,954867036932235413),(135,8154433764214355206280),(140,923333041904107668),(159,531485236149411875),(160,14832836817),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(165,1008889889078911009),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,136355079839911),(174,1071953479679983751),(177,126455112851590),(178,1094498969097773234),(186,72846488431829688402452620),(193,102266125508746),(196,435807186179695350994978324614),(197,589328979830607670111020073094),(204,71333560143779537324466315),(208,833262699496456326),(211,12953542832),(212,15637995687),(218,38689795484596856347140113),(232,1121528812259319953),(238,136902151110825),(241,102266662445202),(242,133053390684339),(243,6936818043812565958802),(244,9187564047074537840816),(245,136905372737756),(246,589328979830607654717857292422),(249,137453718905011),(256,1013422628717961364),(265,136349642924089),(266,7084252339176946802713),(278,132503634911401),(279,517946946456313882),(280,549472143847800858),(281,549471593488007194),(282,604188189753744407067167522971),(283,1099010263091732652),(284,131954348875957),(286,1071983718800162951),(287,1071983720075231367),(310,963820353808359499),(312,1071953478740492427),(314,8966113034102176858171),(316,1085473625552060585),(325,3800425643785434161174),(327,1085498916937081041),(333,1286283),(335,1228945),(337,302092130261716851470801526863),(342,968386083560824967),(345,1071983720075485319),(348,599232500218713724553526886600),(349,8855450582408893153424),(353,4888650045273050160951217225130016),(359,128108541042822),(362,1071983718934585510),(364,4464404833902378024992),(365,8744779075131332714570),(366,14832746699),(379,508960090113040416),(381,936828446616674440),(383,123708951306375),(385,8818557095911009960143),(387,131404593070223),(388,123709286916303),(389,1040449725315334286),(391,8892402616801443791046),(408,116562259992721),(413,1013428127685329041),(416,123709555286161),(422,1121530463808970936),(425,106115422830746),(440,616566683415326501548989210824),(460,7895909108658951888924),(475,136903761952921),(480,9150634522432981614804),(482,1080966725309087856),(488,4501415429385480650778),(493,8265069165717538734161),(496,123709554925713),(503,436899197137412125),(504,436896997308817433),(505,4501537040870077489214),(506,517963990832963654),(507,136904298954967),(508,13960339654),(512,62266542601589535667847226),(516,136902151209141),(525,1884387),(526,1982691),(527,1639371844329504812),(530,14429692051),(531,74962293218733705947373766),(533,7600923335265207566369),(536,4280162589091381600311),(540,1089998668676251814),(544,8892402621749917253808),(545,8523368657784717525126),(553,1121530462131003561),(554,846763051541749900),(559,36876296263881448235851818),(561,1071971074416238727),(562,4169401061505165893649),(575,14352071353534306369614),(583,174244844984060350260004697923757833388064),(584,114363102060679),(587,75567014405482096912212120),(588,136904298856605),(600,36876591452328371157786674),(603,1090003616545956006),(609,123709488226508),(615,1126033511935549618),(619,1121515068766748853),(629,1008923428546789520),(632,38690090871222506590363704),(633,4464643554371925901368),(672,13893189830),(673,1071962826267304078),(676,8486434621843127230598),(679,117657945882758),(681,14563532854),(683,12550545547),(693,13466420430076284846086),(694,1116991675178483832),(695,3187015),(696,1035908187906162790),(697,1089951383434608754),(698,1958115),(699,1080944184179867760),(700,1040450275608019079),(701,1008923977161121878),(702,702641815480746012),(703,1116995522328051832),(704,702645114417717281),(705,702640711069343769),(706,15906513073),(720,684627416971264024),(734,80273610948714),(747,71939609680763667063554182),(748,133605830910133),(749,12416393279),(750,1085491219147604166),(751,927821796849270862),(752,963869287847886934),(754,837749804301860987),(755,1008912431484043360),(756,544971292731129894),(757,508960089509019662),(758,4243165518152532975642),(759,132507057684680),(760,1035941725158359174),(777,9150593984536695742522),(806,126457662595150),(840,131956832059503),(841,1071970524325290126),(842,1121531013564604623),(843,38689795484596856347164689),(844,316946804609817446646217383953),(845,119311441690777),(846,576525630872182843),(847,38690127764709004070862910),(848,3948067152569081397327),(849,74962330121229603585056975),(850,8781623074816718921863),(851,119311240405195),(852,8781627576767011668110),(853,1080949679992873053),(854,10268819591),(855,1071955679173247144),(856,9150593972440054816801),(857,1523835),(858,12482781247),(859,136354878636151),(860,16108011631),(861,1040449725315760267),(862,16643973207),(863,16644751479),(864,16644882551),(865,1094477525801844870),(866,134156727894226),(867,118211527385238),(868,134704738697416),(869,102266997989522),(870,137455329452203),(871,123709622509772),(872,1126036812349456562),(873,4169401061505165950993),(874,123709018415257),(875,132506252411087),(876,1121530463808848073),(877,14429659278),(878,14429667481),(879,1695898),(880,963850593868234838),(881,75264635322574957832405161),(882,9150688575523980214422),(883,15436726383),(884,123709286916241),(885,968384431072116872),(886,136905506914492),(887,132504104665257),(888,132506252411081),(889,990898031430893708),(890,1008911882130563130),(891,123158188269658),(892,864771402066083904),(893,1008886590141939808),(894,837749804301860922),(895,837755852756664378),(896,1013426478418354380),(897,65289816381322892860866696),(898,15101264079),(899,1040449725382910154),(900,16711950543),(901,15101190349),(902,15101190297),(903,15101305032),(904,137453719003309),(905,9597304910),(906,1089994819714605265),(907,123709823328401),(908,2048207),(909,130853696102535),(910,1013426478418354376),(911,74962366929140560648732731),(912,1126034062026875085),(913,1116998823077904536),(914,136353267245134),(915,80273610948662),(916,8781519472781151027339),(917,12953428125),(918,1581229),(919,116010960453811),(920,118211460325515),(921,13892821131),(922,13893066891),(923,123705326420022),(924,73450730012249808406995078),(925,130855776682154),(926,14315123807345938333762),(927,14429937811),(928,123709622001783),(929,1261707),(930,1532043),(931,752164363649351735),(932,10336018579),(933,12550611091),(934,136905506881720),(935,1949883),(936,1126006022265520282),(937,15101255888),(938,102814740168794),(939,10335993995),(940,869298091907473549),(941,132506252378321),(942,1071958977708130470),(943,13892796566),(946,132504104698040),(947,1071958977036796042),(948,136905506963634),(949,1121528813467664568),(950,1117010363989803073),(951,136905507012824),(952,136355549544577),(953,136355549806721),(954,136354475802753),(955,132506654916777),(956,132504104575133),(957,16174817453),(958,1089997560506671187),(959,8929061886975671803965),(960,1089976668779077696),(961,1013431426354913487),(962,121508115734677),(963,1126033512271093948),(964,1117019166458519654),(965,130854434504843),(966,74962293218737005958398120),(967,38690090632502035968614432),(968,1085498366644265136),(969,1261713),(970,136351858401432),(971,132506252443793),(972,136352328261805),(973,8892402627797768069296),(974,1974459),(975,6862891440529069260833),(976,35667554709024130031992854),(977,35727221623151526879577948826534772826),(978,16643973226),(979,130854367469737),(980,1116998267818156087),(981,8781519477730228699304),(982,102266461053066),(983,1121529912979333336),(984,851243555451494426),(985,1116998270905163831),(986,4722911482202070376473),(987,132505379938511),(988,13892763783),(989,596759038729692485308101558416),(990,130851413516327),(992,1117027414004408500),(994,5571448169104933314598),(995,137454792966325),(996,130854568697998),(997,130853293596814),(998,619045284278066755054710816920),(999,9224489062619445690573),(1000,7121204400513036157064),(1001,1990894),(1002,1085497268072218825),(1003,137455665569970),(1004,9150675061424751337652),(1005,1085491220020134095),(1006,68009751991583457846370444),(1007,4722915988552020377655),(1008,1126034062026743995),(1009,8744553898448700424272),(1010,14430101639),(1011,113259899117592),(1012,8966131047950527881366),(1013,9187577558973267247304),(1014,12953493680),(1015,9187564047073665196177),(1016,136903694753961),(1017,1040449725315760270),(1018,132506252443863),(1019,130853024940171),(1020,121510196510920),(1021,136904298930380),(1022,123709890961623),(1023,121510599164104),(1024,13960339658),(1025,1085485721589465289),(1026,864771402401325089),(1028,8117436682278578323596),(1029,576527830432464958),(1030,1116998270905221177),(1031,1228935),(1032,1761415),(1033,15101264077),(1034,1117016417008984216),(1035,131955220668495),(1036,10403078286),(1037,1204366),(1038,12953518253),(1039,15101296841),(1040,137454792941781),(1041,3579091739248066830368),(1042,132505379938449),(1043,4722803380417381130272),(1045,553978492321464352),(1046,136905573990569),(1047,16107135088),(1048,123709823754385),(1049,38690090857708407898202174),(1050,36876480672772091640733722),(1051,1728659),(1052,36876591438814822623879230),(1053,98968060395688),(1054,9187564047074940551344),(1055,9150675063077240275156),(1056,123709622419609),(1057,72846562326914918312706221),(1058,1126034609567867050),(1059,38689980154724318236598334),(1060,16309403835),(1061,136355683942519),(1062,963853891262038105),(1063,128107534688406),(1064,4722897966455654572094),(1065,9187573055373639614641),(1066,13892763793),(1067,36876185524866912287866959),(1068,86321730297995),(1069,67706708771828323725033504),(1070,7969898747490334834833),(1071,12953518237),(1072,1126032412759138461),(1073,8892402614601011036326),(1074,9187577559523492823249),(1075,62266763809368544054345754),(1076,8486475169637500305608),(1077,1071971074416656519),(1078,71939572733229025648525512),(1079,118761685377159),(1080,1121520017039089872),(1081,4243215057748501389391),(1082,130307229155533),(1083,1121529910496002205),(1085,9187550532427432263849),(1086,71939646596776410427867342),(1087,1121530463808970968),(1088,136905507045596),(1089,15101296721),(1090,8154438232074015719456),(1091,3948071662766516789327),(1092,67707446659591926721503291),(1093,1094506665947603148),(1094,15101239504),(1095,1099011915580711112),(1096,1040450275608510671),(1097,1121528814205984976),(1098,1228939),(1099,4464404833902377828377),(1100,106115422945456),(1101,4722659247085215547417),(1102,38690127728669760617431095),(1103,74962293218733706215817416),(1104,9224466535823403532434),(1105,13893157002),(1106,16779190503),(1107,1071971074416672966),(1108,16779108559),(1109,1126034063369142476),(1110,1126003273486450845),(1111,120956816359563),(1112,106114483200145),(1113,14564352151),(1114,9224471048769685340372),(1115,8117522241875204046988),(1116,123708816728209),(1117,4888650045273050160951217225138208),(1118,38690090821669164511903799),(1119,129757137608891),(1120,136904298954956),(1121,1013428127350202521),(1122,36876591452328371157786706),(1123,16779190479),(1124,3468402267056396263453),(1125,589328979830612178112788103307),(1126,589328979830612178112855236808),(1127,71939572733229025648541896),(1128,106115422847129),(1129,1126034062026694813),(1130,124806382076039),(1131,9224489062619445428397),(1132,9039454100151123853394),(1133,14429593735),(1134,36876480744838482845556810),(1135,38689869474259875979255870),(1136,1121502422503882887),(1137,481935193277063238),(1138,1163287),(1139,9224493565118152016072),(1140,136904298954965),(1141,4243174525901812154442),(1142,66498742345067553988214924),(1143,118211594018951),(1145,63775338472162517446254671),(1146,118761685926041),(1147,14832697501),(1148,7785075489943191248970),(1149,1117005970171502670),(1150,12953452701),(1151,1089989871509602502),(1152,1089998117913944265),(1153,8892402627248079315142),(1154,1085494518957662409),(1155,132504104698001),(1156,1085498367919333575),(1157,1085498367919333552),(1158,118211191816345),(1159,16711950481),(1160,133605831139541),(1161,1013431426757615773),(1162,1126032960300204171),(1163,132506252443860),(1164,1094478076094660755),(1165,133055337078985),(1166,65289816507438526236926088),(1167,62263738417238016719765518),(1168,132504104665233),(1169,127008090284167),(1170,508960090381475872),(1171,1126034063436251341),(1172,123708548259985),(1173,136903762043084),(1174,1121523315976560841),(1175,136902151110809),(1176,136903963140277),(1177,9224462011331243311274),(1178,1008911879848673313),(1179,8892393620597372199057),(1180,1126034063167815853),(1181,75264598451603160558043323),(1182,1126034063435989165),(1183,7895909072372920229905),(1184,113812004118673),(1185,133054732320879),(1186,1044962122311327951),(1187,436899197540114461),(1188,1007670),(1189,134704336044232),(1190,136905641001160),(1191,38689574294820702134976567),(1192,531476438915244054),(1193,1089994819311886537),(1194,1071971074416402571),(1195,864770299802632225),(1196,123160135016604),(1197,136902151209113),(1198,121510599155912),(1199,9187564043225576104141),(1200,1071971074416656523),(1201,133605160050835),(1202,102266997989527),(1203,1126029663778996424),(1204,1117015867454570701),(1205,13624262795),(1206,8781618567368733720777),(1207,103916332540050),(1208,121510196502728),(1209,1121530463137759433),(1210,1089989317391147143),(1211,1008885488482263073),(1212,136902151151773),(1213,1121523315305160857),(1214,8966086009753687195827),(1215,614092315121305111339552153772),(1216,517963990832963606),(1217,86321931640974),(1218,133056342933615),(1219,132505715466441),(1220,136903694680245),(1221,4243165518152532975645),(1222,16711950544),(1223,15101264072),(1224,1121526614914212056),(1225,1126033512270889141),(1226,15101264085),(1227,132506252411089),(1228,72846562326917117336223944),(1229,41377110018846246454928697825976492232),(1230,9261387053816065310918),(1231,1121520016837714127),(1232,1121523315305357481),(1233,619045284167363769315849011405),(1234,1126034063368880305),(1235,124806650757288),(1236,1117024664621359281),(1237,2048241),(1238,84672664182919),(1239,13825335350),(1240,136353335009399),(1241,86322065752118),(1242,137451571470475),(1243,123709890822301),(1244,94018647244934),(1245,133606837903547),(1246,131957301805227),(1247,98967590600758),(1248,78621591609398),(1249,16309428455),(1250,5030634338627948937990485013037224),(1251,16712081601),(1252,129757137567931),(1253,1126033512673779925),(1254,16174629009),(1255,8892402628346449805454),(1256,1085498363691221134),(1257,16175194339),(1258,119311374639250),(1259,8486466157489234174016),(1260,16107036726),(1261,1071984270166999209),(1262,12550643854),(1263,517946396499173398),(1264,8781582535822331199626),(1265,8854914590273574658080),(1266,102814740168758),(1267,123709823770769),(1268,106114684625049),(1269,106114214731921),(1270,106115490029721),(1271,106115020071065),(1272,106115422896298),(1273,106115221594269),(1274,8892199930625599651856),(1275,990895282651816076),(1276,127005405561001),(1277,8892402629995650326701),(1278,98967590600871),(1279,481935743771074586),(1280,1121528814205984944),(1281,136902151209129),(1282,869296444452053046),(1283,137451571470490),(1284,1117025214578606253),(1285,4722915982504236662839),(1286,38688024583653881769361433),(1287,1089989321216409735),(1288,8265109701964690702432),(1289,98416425255046),(1290,8486470663288824971398),(1291,8486434621294243856518),(1292,9224466535823135162514),(1293,1071970524056371338),(1294,8855446012280691089440),(1295,1071958977036902542),(1296,38689205319407381120557085),(1297,14429569159),(1298,8597218681173321253006),(1299,1071936985193595014),(1300,136905507045564),(1301,130853696225419),(1302,9187577559522083479729),(1303,1121528813870096557),(1304,6936818043812565958807),(1305,118207634554904),(1306,1040455773166624934),(1307,9224471038323385139356),(1308,1071983720074961031),(1309,117657945956491),(1310,9187564047074940698790),(1311,1013431426690441373),(1312,84122774093914),(1313,62871669594184056575180936),(1314,11208343687),(1315,1071962825998827688),(1316,1040455223813464263),(1317,8781582536372087013514),(1318,14832722058),(1319,1049465171377447046),(1320,963872585308897422),(1321,1035947225669755014),(1322,9187564047075276095689),(1323,10537255051),(1324,1121528814205788361),(1325,9224471048769685364950),(1326,12550643862),(1327,131954281291873),(1328,1089970077414260850),(1329,106114953126023),(1330,8929093425371431452786),(1331,869293696142942354),(1332,12953518261),(1333,837768498281513023),(1334,53332555513885),(1335,98967590600794),(1336,134156257820859),(1337,1253511),(1338,9224466535821457399986),(1339,792727004181020806),(1340,74962293209714411527602344),(1341,50033081278518),(1342,864790096045736000),(1343,837768498281513018),(1344,105562915332160),(1345,132502963699878),(1346,302092130261712345671345496106),(1347,864793943195304000),(1348,963875881091752000),(1349,995413729243398294),(1350,12886425663),(1351,7084391982655930638369),(1352,1126002723596443818),(1353,106115422945461),(1354,136905036882101),(1355,9224462010781017677994),(1356,121510397894802),(1357,134156459147435),(1358,136355616964781),(1359,10335993991),(1360,1080977169931051089),(1361,113812742193290),(1362,1008891537675518010),(1363,134156728000690),(1364,9150593952648576835612),(1365,1990897),(1366,8892402627797768110256),(1367,1071959526792716430),(1368,436899747295928345),(1369,1126034063368880300),(1370,58035302341040122541260863),(1371,136903225057464),(1372,1121502422638133417),(1373,1085491220020134100),(1374,1008908581582118970),(1375,6789199049178161004692),(1376,292188609098676389906676637721),(1377,1121526065158389941),(1378,9187577554575019221164),(1379,864790096045735999),(1380,113810863341703),(1381,1117024664621359272),(1382,1121527164602957993),(1383,1085495067505451184),(1384,621515421110313504439887528070),(1385,1099008064873668765),(1386,557138306461838821665126088838),(1387,9150548933144977547322),(1388,1013428676367556761),(1389,1008911880116977697),(1390,131948845293658),(1391,1080981022584717456),(1392,8597218685024632193230),(1393,1008923974476578905),(1394,8929233021562488823895),(1395,1022416083272171687),(1396,132506252288153),(1397,9003092095590183960748),(1398,130857521455246),(1399,1071970524257697930),(1400,8781686103768676057222),(1401,9224218816399394660486),(1402,117660629778495),(1403,2048231),(1404,1085473625149415478),(1405,1080977166776803382),(1406,869293696008462390),(1407,123709488234700),(1408,16107815023),(1409,84122774093878),(1410,10201063448),(1411,10268844167),(1412,4353827965996922167366),(1413,4464548966684519170080),(1414,136904298914000),(1415,14832722075),(1416,810742502202212376),(1417,98967590600810),(1418,98967590625448),(1419,927840490828922958),(1420,8781686103768340455558),(1421,136905507012792),(1422,74962256262134133064065056),(1423,136905372475561),(1424,15436791927),(1425,123709555343560),(1426,134156257861819),(1427,1085466478055358632),(1428,702640713217318928),(1429,12483256435),(1430,16242229367),(1431,869297544500707496),(1432,36876702141797263219605566),(1433,1008905284121591904),(1434,47153494062834282639663137),(1435,54408008319310177917214753),(1436,702645114417979425),(1437,517946396499173414),(1438,1121528813870317752),(1439,810742502202146832),(1440,544988887400448025),(1441,1035926881885814886),(1442,136903694655641),(1443,549472143847866394),(1444,9224493566767822192852),(1445,8264974609920868843616),(1446,10335936647),(1447,1103505066894467201),(1448,133055269232695),(1449,123159127646304),(1450,12953550993),(1451,9187406391946964574286),(1452,13825065023),(1453,576514084792107040),(1454,106115489964177),(1455,3468402267055859392538),(1456,7895913608963064643670),(1457,1982587),(1458,137451571470493),(1459,133055269265494),(1460,123153557487707),(1461,12550643857),(1462,74962256325246109491708046),(1463,10537345171),(1464,1071970522580205707),(1465,10537279627),(1466,137451907014813),(1467,133054732394574),(1468,13825433678),(1469,927827290380263451),(1470,4722659249284775673885),(1471,136352327802970),(1472,123709555335313),(1473,36876296268389996135407695),(1474,13892763675),(1475,1071983169044299918),(1476,16174817468),(1477,4501415414540529975325),(1478,4501415417289309044765),(1479,136349911801884),(1480,136903694917816),(1481,8781690612866063106217),(1482,123153557487675),(1483,864776900026572833),(1484,1117005962520567865),(1485,8781487931639095967879),(1486,4169401059855294529565),(1487,810742502202245148),(1488,1080962878159519856),(1489,113812742430859),(1490,1013429227197423769),(1492,707150363447312490),(1493,963876435747299414),(1494,116010960494771),(1495,128108541042831),(1496,9224471048769685110969),(1497,12885909568),(1498,864776896872423488),(1499,1121528813870252237),(1500,1085498367650832557),(1501,98967926169768),(1502,1089970077414260855),(1503,15436013683),(1504,16241868923),(1505,132504104140906),(1506,106110926061674),(1507,7969961800084342595720),(1508,124807523311784),(1509,16643973210),(1510,1126034063368921269),(1511,16644006008),(1512,15436046438),(1513,9224466529224052015272),(1514,12483256374),(1515,12953493657),(1516,614080523666759773029227151422),(1517,8892402629995583348912),(1518,106115422855313),(1519,8855301930079440609313),(1520,102264782938136),(1522,126454038716440),(1523,74962330125720556278251693),(1524,7895891089862395871265),(1525,54408008319310178454085665),(1526,12953428113),(1527,136902151053457),(1528,864776896872398881),(1529,7600761203479598972961),(1530,8855139800492855271457),(1531,1126003273486385309),(1532,56826155056903920744022156),(1533,869295894763380881),(1534,9187573047673702678696),(1535,131953878589552),(1536,136355684073591),(1537,9039994594235594236111),(1538,1040450275608486038),(1539,8523373161384681005198),(1540,13624287371),(1541,102265051594898),(1542,53198934853679317580349574),(1543,10537320587),(1544,6862873421734660751393),(1545,614090803336724210853124178064),(1546,1085491220020142233),(1547,132506252443801),(1548,73146874852006115895132222),(1549,74962330053669559310123185),(1550,126456320352314),(1551,126454307086364),(1552,15435948122),(1553,8781587041621250547883),(1555,8929061900173704495227),(1556,12953395353),(1557,1116958684795871261),(1558,123157785567328),(1559,3948017612972643278877),(1560,132506252402888),(1561,102816418193576),(1562,589312657819234192349188964486),(1563,7084198295981418356761),(1564,7084387477404552478753),(1565,12550586515),(1566,16778748061),(1567,932347388588277895),(1568,102814740168732),(1569,105565599522880),(1570,1008911879848984609),(1571,8781587041621317828747),(1572,133053792870464),(1573,4908912638765809082664885018091542),(1574,126456723005504),(1575,1035908187906162799),(1576,74962293218733705880248520),(1577,569510451012153471174535954496),(1578,113262583472192),(1579,13825335386),(1580,9150670554527931424966),(1581,1013431426623332551),(1582,113809252499590),(1583,619043772972988578604921487516),(1584,8892366595151921602767),(1585,576527830432464955),(1586,8117522241875069788300),(1587,1035941176878686272),(1588,8265069139327850340378),(1589,13892788359),(1590,44131105699797613446176793),(1591,57126467636042162480873497),(1592,616566986126441793166587379918),(1593,15436013658),(1594,72543149811963949249970238),(1595,657605269786771562),(1596,72541305065482489770401851),(1597,707145415577878634),(1598,123709555286215),(1599,15436013674),(1601,79172823998480),(1602,16711688361),(1603,136354475286618),(1604,132506252452056),(1605,123153289109600),(1606,1117024662808698958),(1607,136355549028458),(1608,136355549028442),(1609,9150593965844059193473),(1610,9224471048768946913460),(1611,1126034063368921276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456187,get4 s2456187 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456187 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8c063835900c1 0x4cc33585911386 0xf4c5e5840307e6 0x50438f8395004e) (w 0x1acc33786650ac2 0xf1c2e486490456 0xdac1f682f112b2 0x2b413a80a50ffa)) (q (w 0xfcc24b866a80c3 0xfac34d86651796 0x9c28b86b300c2 0x1ff4324871f0456) (w 0x2222030c0a504ea 0x7c44be40a58752 0x106c178c769097a 0x132c51b822b1126))) (q (q (w 0xfb417782e90a2e 0x9d403083a906d6 0x10ac18d8bde879b 0x2b452f840307fe) (w 0x2941d88395079a 0xf361e9827500c2 0x10ae0568bf30805 0x100c1ff831b17e9)) (q (w 0x1942201c0ad0856 0x100e201856518f2 0x132c4e38bcd1929 0x125e371841a8857) (w 0x2941e689c70805 0x1841d8839507a6 0x208c31440a584ea 0x1724097839507a6)))) (q (q (q (w 0x29433283b10b5e 0x2b413a80610752 0x2c6c2268c72879b 0x19ac53783f3043e) (w 0xf344e38bcd04c6 0x28dc05286490cca 0xea41b580270a2e 0x1acc03084cb04ea)) (q (w 0x1841d688f70456 0x584034406184ea 0x186c45e85f280d3 0x9d63108611014b) (w 0x19cc338894f0bfd 0xf2e05683ca879b 0x10f2201cc8b0ce1 0x156624482b502c2))) (q (q (w 0x101238fc4891599 0x6040a24405815a 0xd941b588688ec3 0x1e8e492861c8ec7) (w 0x4430d86b311e5 0xf7c1f1861507a6 0x184428b80ad0ffa 0x2a3413a401180c2)) (q (w 0x253c30c42758dea 0x4d444247bf8c36 0x1f0e05686170b82 0x4d43e1887f0f45) (w 0x183430b83d30b82 0x25ca3d1c4cb0dea 0x1e8c1f588f71256 0x1bd413a84cb0f7e))))) (q (q (q (q (w 0x17cc3088615151a 0x285213ac0610022 0x28641e380050186 0x106c3b188f910d2) (w 0x1acc28b83d315ee 0x184430a861b05ae 0x2b4008895900c2 0x18842b080a4878f)) (q (w 0x29403f885e814b 0x18540088617078e 0x4613a80610c22 0x9d400885170855) (w 0x9bc4d58c748023 0x189447d87250bf2 0x296056851716f2 0x2bda13ac7fd1911))) (q (q (w 0x4b434b43c78a2e 0x173c34285b50b2e 0x19ac0da85908857 0x6d621588510b92) (w 0x10ae31488510c5d 0x230c3d98341036a 0x1ff4387877107c6 0xf1c36080a504ea)) (q (w 0x17f44238604814b 0x9d43b88b01014a 0x28405683c70d82 0x2b459840a58022) (w 0x9d64dd8010836b 0x2c043258b7917b1 0x24943394697815a 0x1dd41e988510d0a)))) (q (q (q (w 0x173c09a86728ec7 0x1d8e3ba876310a2 0x19ac332831b1441 0x1dd41e987630b92) (w 0x10ae3ba842b015a 0x1a5c21586b11639 0x9d613a80a507a6 0x2de432a87250369)) (q (w 0x2b4423442b8c96 0x173c09a862e8d2f 0x2564242889e8d63 0x106c48883ed05d2) (w 0xf321f6c275014a 0x21444f143cd8eea 0x28743608775079a 0x214435883cc8e4b))) (q (q (w 0x1c9456d86c10eea 0x9d437383ed0856 0x4405083d3014a 0x96c28b8b64814b) (w 0x1b6a052c011014a 0x17641298723060e 0x4405287d30aea 0x16d428885ae814b)) (q (w 0xc1e1d487ae84eb 0x8d43f588b30245 0x2bdc20d8911097a 0x256426580111356) (w 0x8d628b80a5060e 0x442183c9a717f9 0xab406c814701fa 0x1da43e681e1109e)))))) (q (q (q (q (q (w 0x21dc11b841b032e 0x24ac27f844b089e 0x23dc1f584cb04b6 0x24ac27f844f192e) (w 0xf9c12d893b11ee 0x132c11a83eb07d2 0x4628b8011014a 0x296056851110ad)) (q (w 0x3f627184e90d1d 0x3f430484dd0c15 0x195423d8688832f 0x26dc4898900846b) (w 0xdee056837a879b 0x11921f6c0ad080d 0x2b41e74407815a 0xffe05683fe879f))) (q (q (w 0xe021bfc0ad06fd 0x2b41be4381815a 0xbe605682f886fb 0x1b4a17ec0ad05f9) (w 0x2b444e442b815a 0x176605688ea88cb 0x20ca009c0ad0025 0x2b44644655815a)) (q (w 0x1c960568b0a8da7 0x247a3b1c0ad11bd 0x2b45af47a3815a 0x1f0e05689508f7f) (w 0x1a7a3f5c0ad1071 0x2b441a469f815a 0x208e0568c18900f 0x312a414c0ad10cd)))) (q (q (q (w 0x2b42474833815a 0x15944e3868a815b 0x20d6449886c891f 0x1b5c1d4899b0ff5) (w 0x6c236bc3330906 0x1b5c20848398352 0x26443ed46d78666 0x1b5c1dc8a55089e)) (q (w 0x298236bc4830666 0x13fc28284d502d6 0x7a452a844f0322 0x2fc30448478772) (w 0x16e4449866d1066 0xe543fd83bd08ce 0x1c3c43886611646 0x20ce36b853d108e))) (q (q (w 0x1de4423c97914c1 0x17c0d6484f963e 0x29840c3885785f2 0x14e433681f505ae) (w 0x20b428188650942 0x1c3c269868709fe 0xc6436b86530a7e 0x20cc3ad83b3067e)) (q (w 0x7600e8162867f 0x265a26bc21909ad 0xa3e19f898d051e 0x157219fc5ef1101) (w 0xdf236bc4bd13a6 0x2fc1be48338a7a 0x219e29e85a70bea 0xcfa43bc0bf06fd))))) (q (q (q (q (w 0xcfa43cc40f0772 0x2f4a36cc4cb0db2 0x13fc28284cd02d6 0x7a452a844f0322) (w 0xa3c474887883d3 0x21b40018a4c899b 0x7a243cc55b15a2 0x274c3ad870f0ff6)) (q (w 0x132c1ef83e3116a 0x113c38741e98a2e 0x132c0f483a909fe 0x2216409829683d3) (w 0x133614781e90999 0x1aba444c0bf1065 0x6b244ec21f0432 0x24ca45eca83175e))) (q (q (w 0x226428c82530432 0x8640be85e09187 0x232644c8ab91186 0x2ae446182191865) (w 0x271c07e48999132 0x237e00d89749187 0x121c507801b13c1 0xc5968b51055e)) (q (w 0xe8c35383f891d3 0x2cb45a882af01fa 0x124c0d98a7691d7 0x124027854d0a7a) (w 0x10744a2843f0e3e 0x3f4601887f0d16 0x23a422188a70632 0xabc47588ff052a)))) (q (q (q (w 0x124e596848716a2 0x1aee5a88b2d0d76 0x166a474c86f0885 0x16e4195868b080e) (w 0xec44958677061e 0x3f41ca83a90746 0x124c38382af090e 0x23a2187cb51165a)) (q (w 0x124c3f9830f0d76 0x2a5a187cb2d16a2 0x1c54209432b8a32 0x2bda249c40f080f) (w 0x6ec50046bb8a32 0x2ef414b846d11d3 0x3f443f84d509a6 0x1142b948eb965a))) (q (q (w 0x23d40938123014e 0xec45968923018e 0x892478c0fd16a2 0x32c2b948f383f2) (w 0x23e652b8127019a 0x2dcc3368b9d0ba5 0x49c06680cb0ae6 0x154429e8698923f)) (q (w 0xf641fb86768aa3 0x3f45a883d30cda 0x71c032808887ef 0x32c5de857300a6) (w 0xd2419d803b09ae 0x248c3f88901052e 0x2cb41d488130826 0x3f45a888f1061e))))))) (q (q (q (q (q (q (w 0xec49286768077 0xfdc246830f0ca6 0x87c3968bbc8677 0xcec2e9897910be) (w 0xea4249433b81fa 0x247a1fbcb5101fa 0x19dc2a8859b00da 0x2d4419d863307ee)) (q (w 0xc3c32988f10b72 0xea41e6840e8677 0x4ec09686770ba6 0x18cc246803a879b) (w 0x23c42dc833b079a 0xee07e8b51165a 0x25e45f788b11779 0x4e4097859b0ba6))) (q (q (w 0xf34319803b0cee 0x16e459680fd0676 0x1a2a01dcb5111e2 0x21a19dc03b1186) (w 0xe54495882708ce 0x241447580878a7a 0x4ec1878653083a 0x1a2c596833b0c66)) (q (w 0x16e45a880fd0076 0x21c43d43cd91e2 0x4ec1878653083a 0x2cb4240833b0c66) (w 0x2d4407e803b0d16 0x21e1e688f10b72 0x134c112816b1559 0x21fc59e81f9138e)))) (q (q (q (w 0x111404386770752 0x23c401d868b0902 0xee07e8b51165a 0xc22043c339176d) (w 0x10f207ec32d06e2 0x113c4a5430f883a 0x274219dc5050a06 0x120441e4371890a)) (q (w 0xfde23489fa879b 0xf32249c4d310fd 0x182226bc8930322 0x3d42b9403b8076) (w 0x216458385518246 0x19c03285728d33 0x4f434c859a80cf 0x4ec2dc81350ba6))) (q (q (w 0x209e01d880a8d33 0x3040628b730ae5 0x16e42e9859b0d32 0x1a6609d8135027a) (w 0x20f606280c10ae5 0x1a7c2ad830f0d01 0x241c0fc868b0a6a 0x2fb413288e10e46)) (q (w 0xec1e983fd10be 0xff62dc81390b36 0x1a0403583191681 0xfcc32985650d3e) (w 0x2d74423406b8076 0x1a2c035868f17de 0x9c5e085b9120e 0x1ae09280f90c3e))))) (q (q (q (q (w 0x97408687d114c1 0xff403587d184c2 0x3e430f8bc1004e 0x49401080170046) (w 0x1a6431980670ae6 0x20f42dc81390b36 0x1d64088406b8536 0x25c04f812504ca)) (q (w 0x16e409c859b00d6 0x1a64319829b107a 0x74c06e892080d7 0x2240178a7681bb) (w 0x49402580430382 0x166c062883d00ca 0x174c09781330b72 0xbe34c863300d6))) (q (q (w 0x2982035c1cd14c1 0x48a1fec21d042e 0x1dc2b94759805e 0x211e093804501ea) (w 0xff449083f30d15 0x187c5e0802717da 0x1bc033865301fe 0x211c2e981330b36)) (q (w 0x18cc01d8759024e 0x49a34cc02f0d32 0x1d6609180f500ce 0x4e4097859b0ba6) (w 0xbe01786990b72 0x22c44f9806b050d 0x20413e811080d7 0x474033809711fa)))) (q (q (q (w 0x157c405406b80d6 0x5c3e88b548103 0x1ac092881b0ae6 0x1042035cb730eb2) (w 0x1a66017867707ce 0x16c38d825d0a85 0x206c093836f019e 0x122c03e83270612)) (q (w 0x29823acc72b0282 0x1f463958979190a 0x1d6616287591825 0x1dc1768c650ae5) (w 0x23e436783a100e2 0xbc33b87d10eb2 0x1a640a0848d00d6 0xdbc132805a8d33))) (q (q (w 0x1de43fa8917102a 0x19dc34c868b109e 0x202a02dc06b005e 0xf9c02d406b88e2) (w 0x19da02dc02f0cee 0x187a34cc02f07ce 0x103a3acc0270142 0xbc33b805b0d32)) (q (w 0xec3ac880a80b7 0x18243ac84648d33 0x10443fe87d18cc2 0x205601786770826) (w 0xf7c20783a10fa1 0xbc33b88150dd2 0x16c2e9812b0b36 0x2f023e8c4770b72)))))) (q (q (q (q (q (w 0x103c1b6853504a6 0xbc33b86e907be 0x16e42e9812b0b36 0x22a40ac50900b6) (w 0x26d407f805d00ce 0xb345e08253140e 0x104c208870f07c6 0x2fb43e88509102a)) (q (w 0x4ac2cd802f0cee 0x194c2dc805b0ba6 0x157c487868e80cf 0x33a045c02f0cee) (w 0x49c38787fd05fe 0x1bc5c089e71036 0xbc33b808b00ce 0x16c2e9812b0b36))) (q (q (w 0x14bc25540678b72 0x1f72045c28702e6 0x1fb40458a610326 0x74c1a28797120e) (w 0x4ac2cd80670d16 0x19dc2dc805b0ba6 0x2ba4014405b805e 0x19e02d802f0cee)) (q (w 0x2652045c07106e1 0x19dc033875b076a 0x1a3a033c05b005e 0x1e1407442ff8102) (w 0x50460d4371881e 0x54c0ab808506e2 0x49c02d81230442 0xa23e8c02f0cee)))) (q (q (q (w 0x98c14287d10daa 0x1f4602d802f0cee 0x55c23880710e51 0x2d8c405472982a6) (w 0x1f4441e87290fbb 0x176c110868f0abe 0x19c345805b0076 0x11cc4054067903a)) (q (w 0xa1c12f8a648e53 0x30403383fd0506 0x21408747d180b6 0x2056207841315b2) (w 0x7ec07380150105 0x424073408394c2 0xed4041815502da 0x49c09188150776))) (q (q (w 0xff414382830fa2 0x16c017867700ce 0x4c41a0859a80b7 0xf9c38785d30776) (w 0x16c319802f0cee 0x20e107860880cf 0x19da084c00904e1 0x9c6033802f0e2e)) (q (w 0x4c42e982ed01b5 0x103c42082710b36 0x18cc017867700ce 0xbc33b841100b6) (w 0x29cc2b9406780ce 0x174c03380f501ee 0x18cc138859b0262 0x2dac30f406780b6))))) (q (q (q (q (w 0x1fac3454271804e 0x9c401d83e70f2e 0x4dc2cd802f0cee 0x19c2dc812d0ba6) (w 0x9c6238805b0c66 0x1e4c04f8b9b0ae5 0x9c4036829f16d6 0x4dc2cd812d0ba6)) (q (w 0x16c31980670b72 0x4b41f385d284e3 0x16c31980670b72 0x44a1fec02f0cee) (w 0x2f02028c05101ee 0x9c4284853504b6 0x1ba41b7836d00a2 0x174c1f083fd0822))) (q (q (w 0x16e409b812d0b36 0x19dc02d863300ce 0x9c413402f805e 0x16e206867680a3) (w 0x16a033c09f0ae5 0x1a3a02dc3190636 0x51a089c561091e 0xe02138cac900ea)) (q (w 0x5dc22f436f817a 0x9c050860c87c3 0x123e18f82f887fb 0x18ba2cdcaaf0251) (w 0xc423e8c3d3014a 0x32c37c4311961e 0x143440547eb819a 0xf2e1e983ca8a1b)))) (q (q (q (w 0x14d240ac34f07dd 0x64c048481b83ea 0x14ec2574827831a 0x24c42f048478a7a) (w 0x107443e484f807a 0x107e2b5841e9187 0x170a2b5c0bf0be9 0xc6447148eb8da6)) (q (w 0x29f42b48b3291e3 0x2d3c482c1bb11f3 0x1dac282850308a2 0xf8c4b6870e8ed7) (w 0x120c3ba83330fb6 0x7a44a9870e923f 0x2d3c47c41e98fb6 0x113c492c46909fe))) (q (q (w 0x1f43b3493b94b2 0x2a54398c1630e62 0x119c4af86a511f2 0x7a40b5893b052e) (w 0x247c3b587b70906 0x113c2f7476b8376 0x1edc3b58acf094e 0x18aa2f7c483123e)) (q (w 0x1dae52f86750ace 0xc2420687af11fd 0x103462d876b0ee2 0x17be2f7876b0612) (w 0x15723d7c7050ed5 0x252e3d784830a4e 0xddc06c8097016d 0xc140d64097871a)))))))) (q (q (q (q (q (q (q (w 0x8940648af0816f 0xd5c05b839111f2 0x6340c3894b012e 0x23e42348ad307ee) (w 0x7a4241829303ea 0x124c2698503105a 0x25e2f787af123e 0x23e43528b1902a1)) (q (w 0x14e4234849d0936 0x7a4241835706ca 0x124c269882d09fe 0x17d205bc7af123e) (w 0x17fa064c63313be 0x3242b4867713be 0x3243a786f48193 0x2f4281820b0906))) (q (q (w 0x244404b80b7071a 0x7a426984930836 0x25e2f787af123e 0x1f450b83850251) (w 0x1edc4af87e507f2 0xea43b583a31256 0x23e2064c22b012e 0x36654a8a7104b2)) (q (w 0x114406c80c90de9 0x1edc23384a309ee 0xe8c3b584831256 0xc3a064c0970752) (w 0x129c094c19f0fa6 0xa5c1578c0708ce 0xe841d38483113e 0x3243ba87710666)))) (q (q (q (w 0x158c3064097812e 0x1f5421340c98c42 0x120c199870f1212 0x7a63ba87710fb6) (w 0x89631985630d1d 0xc3e1a5834f098a 0x23ac2b186d30ba9 0x1f6c5bf83e707a6)) (q (w 0x18ca1abc7710eea 0x8ac01e834f116a 0x1752213cb7f0836 0x75c2138563171a) (w 0x8ac01e8357061e 0x2dfc1ef83e70a76 0xf8c45382a70836 0x1dd419987db0e1e))) (q (q (w 0x912153c7710906 0x2a1c122430f8afe 0xa9c064830f0ac6 0x148c2978529012e) (w 0xf8c0f488a70552 0x1dd419987db0e1e 0x2bba0f4c7710906 0x1e6c0f489550336)) (q (w 0xf8c38788a70582 0x1dc419987db0906 0xb7c61141e98eea 0xf8c38082a792aa) (w 0x134c27f430f87be 0x20d21abc4a10f6e 0xa9c148846705ca 0xa9e187876b06ae))))) (q (q (q (q (w 0x25543b5879d0305 0x141a187c185081a 0x66c576816b129a 0x1dac0ea832d064e) (w 0x122c153830f06ae 0x66e0f48097030a 0x7d441681871629 0xf7c4de85390a06)) (q (w 0xcb4193829709a6 0x262c2e542a78ed6 0x18ca187c5690cee 0x1bd418785c31316) (w 0x11a40c380d91452 0xc3e1e984d302a6 0x60c001807503d9 0xd5e22880d883db))) (q (q (w 0xc3c0f68865094a 0x25c2bd832f11ee 0x1edc24984d30dee 0xa9c0cd84830666) (w 0x15a4316430f83d2 0x61c29c44278ce2 0x1e740f644c588d2 0x134c249830f098a)) (q (w 0x25c15384830f6e 0xb7c43642a783d2 0x2b3c4aa8467089e 0xc3e24183cd094e) (w 0x14a634585670c65 0x19aa2bfc4ff03d1 0x2a242b3865f069e 0x1a14462867e8bdf)))) (q (q (q (w 0x314a380c53d0a76 0x13242f787010ace 0x293c3b785290afe 0x255445382df10d6) (w 0x10341f1853d0a76 0x66c153830f0ed6 0x2c522bfc09703d2 0x1b34559850303ea)) (q (w 0x106425784c908a6 0x14ec317862d0e1e 0x156c3b5840d0a7a 0x140c0fa8ba0895f) (w 0x156c22986cd1566 0x1a1433f841911b2 0x17bc2578567052e 0xf8c1ef853d0a76))) (q (q (w 0x14a2229c76b081a 0x15fc2ad84531692 0x1dac20683df0836 0x7a40cd82a7061e) (w 0x29244534453812e 0xf8c2298487095f 0xa9c187876b081a 0x66e0f480970336)) (q (w 0xa9e33985690c5d 0x28b4241819b0e75 0xcbc194829709a6 0x5ac567419b83d2) (w 0x113c467430f88a2 0x129c1e68acf08ce 0x7d447c44538906 0x21e429c457f87ee)))))) (q (q (q (q (q (w 0x111424e84f90a66 0x128a299c453089e 0x120c2bf8533124a 0x7a40cd830f012e) (w 0x296422789908d9b 0x7a436687db0e1e 0x1c0624e85048d9b 0x14dc3e383f711f1)) (q (w 0x140c26a89048f37 0x232c16f82e5081a 0x224c251886d08a2 0x114c366870114b2) (w 0x7a404b84830336 0x86c283419b8f5e 0x19dc2b4863283d3 0x1dc41dc876a8a0f))) (q (q (w 0x1a242b1862e8773 0x15b42b18a7c8d9b 0x120c187857e8e03 0x261c1dc47af8eea) (w 0x229443647db8336 0xccc3ed8483012e 0xfd431948358eea 0x158c1fa868e90cb)) (q (w 0x2dfc0cd839510ca 0xf43ba85dd0532 0x20d428b8519012e 0x21b404382968bbb) (w 0x20d624183330766 0x1ebc376819f096d 0xa5c1b6836b069a 0x114c222889308ce)))) (q (q (q (w 0x20d4241886d0626 0x25c0cd87db0bba 0x28bc0f88bd2896f 0x59c37685170982) (w 0x1114219843b083a 0xfd42834865869a 0xe5443282991386 0x1bdc04b857b0906)) (q (w 0x1edc1b1836d0282 0x63439d48658336 0x120c23484c50a72 0x1cea436c19b06da) (w 0x126c25080d903da 0x366241850108a2 0x5ac25285250ab9 0x6b243cc1f511f2))) (q (q (w 0x7b411680d5003a 0x14e429a849f0a32 0x21b406c84fd10f2 0x1edc1b681410906) (w 0x1f6c41a84b710ca 0x762ee80970336 0x26020f6c71d0ed5 0x7b44c644b7817e)) (q (w 0x743b8876b0766 0x211a00ec7db0336 0x1a140f6c34f0832 0x159c32f866b0cfe) (w 0x18b40f6862e8bbb 0x13242ee86270c52 0x14a417382e50a62 0x106c1d98b49052e))))) (q (q (q (q (w 0x156c24187710ed6 0x743ed819b012e 0x314419988cc83db 0x2e122eec7750ee2) (w 0xfe452983d10046 0x14a41e8c34f0a76 0x1fec1738881106b 0x189c169876b133e)) (q (w 0x744ae8629012e 0x1332423c7db0336 0x189c169833307a2 0x66c00e8629012e) (w 0xf4428348c5908e 0x232c16f8295067e 0x189c0f682d3119b 0x744ae8629012e))) (q (q (w 0x231442387db0336 0xc02785f0918b 0x2314194830105be 0x25c2ee801d108e) (w 0xc060f6801d0fb6 0x743ed80970bb9 0xb4c1e845dd83da 0x114c0dd81bf109e)) (q (w 0x1f6c0cd801d12ba 0xfe21e8c0970bba 0x1eb41e887131072 0x114c4d184a30a32) (w 0x7b446582f5099a 0xb9c3ed895d012e 0x742ee819b0ff6 0x197c41a866a87a3)))) (q (q (q (w 0x1fec173888107a2 0xb4c3ed809712ba 0x66c1808567003a 0x66c1d9871d0bba) (w 0x21e21e8c5dd0fb6 0x118429c80d909fa 0x141c436841908ba 0x1a9c1b683630d8a)) (q (w 0x7b4169853f0a76 0x109c04b876b0bba 0x1f6c0cd801d12ba 0xc042b486730836) (w 0x1bdc4ae88cd07a2 0x17741e8876b0af6 0x1f6c0cd809703da 0x25aa04bc01d05a6))) (q (q (w 0x119c06cc2df0092 0x1dd43b588651126 0x223204bc097003a 0x66c1d987710666) (w 0x159c33541ed812e 0x104404b43018c52 0x25c3ed871c87a3 0x25741e8409783da)) (q (w 0x66c3ed801d012e 0x16dc2b385a6803b 0x189c2b3865e812f 0x7b63ea89668337) (w 0x14fc29d892b0125 0x141c20c846708c2 0xa9c0f9841b0ed2 0x14d43d7834d084e))))))) (q (q (q (q (q (q (w 0x1e6c23488f9169e 0x743b581d10906 0x1ebc28184110eea 0x11a447c8b4f0a6a) (w 0x1dac24181d10f36 0x24e00e84110eea 0x7419b83350ed5 0xcd6463876a83e7)) (q (w 0xd021e8c76d0c4d 0xf8c46382970772 0x74049833507be 0x7cc4c6409383e6) (w 0x129a19ac76b0ee2 0x742918453838a 0xcd40f980930ab6 0x140c3d7853889fb))) (q (q (w 0x129c0e588f9169e 0x1dd40e880930ab6 0x740f984fd081a 0x2dc1bb45dd866a) (w 0x13fc281853303ee 0x149428e88f9052e 0x24ec2ee846908ce 0x13f4206877503a2)) (q (w 0xcd40f98093003a 0xa641fa857a816f 0x156c23388a71256 0x1bdc05b839503e6) (w 0x1dd404985170a0e 0x156c00e8453066a 0x1e5c19a81f30126 0x11020e8c335003a)))) (q (q (q (w 0xcd405b81d1038a 0x740f980930ab6 0x18942b4864a803b 0x14f42114093803a) (w 0x12d205bc4190a7e 0x14f429d835103b6 0x5ec0bc841e83a3 0x14fc29d81d108be)) (q (w 0x2dc14482a1027e 0x1dac246853f0a7a 0x10fc22e84190126 0x24ac17084670946) (w 0x14ec20c88730af6 0x1dd43b583950a7e 0x249a05bc09305ae 0x272c45a892b00c2))) (q (q (w 0x2dc28384cb0a2e 0x1dac3ba801d0dee 0x18621382a70836 0x1dd425184f706ad) (w 0x132c52d40b78ed6 0xe5437b88730a0e 0x24ac2bd80930eea 0x146420d80b708ce)) (q (w 0x1dd421380610dea 0x270c20e40618ed6 0x224c233892b10fa 0x1dd400e8061088a) (w 0x2eb436240618ed6 0x18205bc7750ed2 0x2e0a030c76b090a 0x4fe20c853f0a76))))) (q (q (q (q (w 0x12544398c71084d 0xe8c2bd8093072a 0x1b14283801d0dee 0x184412836306da) (w 0x109a0bcc7750ed6 0x5e414e8821133a 0x141c1a78b090532 0xdb41ca853d0d8a)) (q (w 0x1bdc3ba83a30af6 0x1dac030882506c6 0x270c20d41798126 0x5e63b58179083a) (w 0x280438f8ac31209 0x5ee3b58775088a 0x6ec0df8ac311f1 0x7463b587750942))) (q (q (w 0x76e242853f10ad 0x106437b82d707c2 0x5ec21381d1054e 0xcfc1758507083a) (w 0xb140bc84eb068e 0x24c03083190282 0x14fc29d87750ed6 0x14ec5424061803a)) (q (w 0x1fec36641798a7e 0x1fec47d41f380c2 0x76a150c061003a 0x5e616b817902ee) (w 0x1a0a0edc28f0449 0x18431685630ff6 0x5e43fd8b7e851f 0xc6428b81f303b6)))) (q (q (q (w 0xb8603083390542 0x1842058821122d 0x182c44485ba866b 0xf41a788670ac6) (w 0x11145bf86cf1082 0x145c17081db051e 0xe5425283350a32 0xb8624280610672)) (q (w 0x21f4584829d051d 0x2dfc0ed841d069e 0x1b3c28c8517007a 0x14f447d87010f8e) (w 0xce42058395003a 0x6ec0df87fb00c2 0x18419c82e10942 0xce43fd42e1890a))) (q (q (w 0x7645c5433580c2 0x7425688c2868f 0xd44555822486a3 0xcd4367849b090a) (w 0x896030833905c2 0x102c48b85171395 0xb86112841b00c2 0x76c1a8c87307a1)) (q (w 0x2dfc112828f05c2 0xe5415083350d9e 0x169a112c0610672 0x2fc30542a18ad6) (w 0xb8615085630b76 0xcd6112888d00c1 0x8ba109c2131019 0xb2c43e43578496)))))) (q (q (q (q (q (w 0x10421b1c2970d9e 0x18400e836307c6 0xdb6112855b066a 0xa441d38351051d) (w 0x10745bf836d113e 0xcd411283950ab6 0x7447d806103b6 0xf444398b7e86a3)) (q (w 0x1841ca86cf051e 0x1f3a147c01d11f6 0x158c2fa436d87c6 0x12041b143778c16) (w 0xd441b6828f083a 0x1840ed8335003a 0x76c112898c83b7 0x89420841db80c2))) (q (q (w 0x158c316428f80c2 0xb6c1b143518d06 0x14fc29d848103da 0xb5c28b8335044a) (w 0xa3c1f181f316fe 0x76c25684cd11f6 0xdfa0f6c01d00c2 0x7b41a8829d05c2)) (q (w 0x1c3c3fe83bb07a2 0x12b426688fb051e 0xe5400e853d03b6 0xb6c5a441db80c2) (w 0x14fc29d85171102 0xecc14b83e30752 0x1840ed83b90ee2 0x7ce2b3867e83db)))) (q (q (q (w 0x14a41a783951065 0xea40cd82d703da 0x7b60ed80610ee2 0xa820f9c1f30c59) (w 0x7b405f86070ace 0xef404b83a90336 0x1860ed80610ee2 0xc0204bc6e90821)) (q (w 0x1942030c1db00c2 0x7b600e86250ace 0x7b403085670d09 0xa844c0422583b6) (w 0x7b4030862e851f 0x103a030c22503b6 0x238c31741db87ce 0x162c14c831f044b))) (q (q (w 0xf7c008834111fe 0x1dac030801d0e1e 0x18420786290c62 0xd3c3e842db8ed6) (w 0x1dac030840f0c52 0xb8629482db0336 0xcd6030840f0ed5 0x18a400e89d70449)) (q (w 0x896318858b063e 0x1c3c4738875111d 0x1dbc26582250896 0x1dc403082e10a2e) (w 0x263a112c2db0ed6 0x1dac11282db8682 0x238c342422580c2 0xb8611285670602))))) (q (q (q (q (w 0x3a218fc0a50d09 0x17bc18f40bb8176 0x7cc225876f0a52 0xf4c3b882e1053a) (w 0x66c19a83010e1e 0x8942b380610ed6 0x105c21181f285c3 0x1dbc5a4843f0896)) (q (w 0x1dc429f853d0a2e 0xcd403083df0e1e 0xb5c2ec431f8ed6 0x159c18083d30d0a) (w 0xc7c29485ef044a 0x6401b4225866a 0x1414168843902e2 0xa740f9844b0ede))) (q (q (w 0xc6436a82250532 0x1dc403082db05c2 0x66c3b583350e1e 0x4448d898c806f) (w 0x1dac19a870f006e 0x26ac01bc01d0ee2 0x21fc57084fe8337 0x2aec0bd886883e7)) (q (w 0x134c28e851f1212 0xe242ad801d03e6 0x84c4ef417b80c2 0x2f40bd83770192) (w 0xf420e88f5071a 0xdc030819b0a32 0x3261a784ad0696 0x26aa0bdc6f1131d)))) (q (q (q (w 0x132c36b41f38a3e 0x89626685070a2e 0xb4601b806102f5 0xd2c06482250eea) (w 0xb4437b40c9806e 0x7cc27f40c98192 0x12920f9c77500c2 0x121425181d183a2)) (q (w 0xd6a0f9c03703e6 0x12840bc42b98572 0xcec29c857f0632 0xa9c15c829509a6) (w 0x113c37b8061003a 0x7cc222842708a2 0x1dd44408507006e 0xb4626982b882f3))) (q (q (w 0xb44298855b02f1 0x113c030801d1102 0x1dd401b81f3088a 0xb4628b82b882f3) (w 0x28a45a489d30afd 0xb4415c874d0022 0x5e41b2829705d2 0x7cc2278451088a)) (q (w 0x1dd401b8061003a 0x18405b874c82f3 0x237428340b78eea 0x134c1b28931016e) (w 0xa5c47c84270836 0x14ec2278451088a 0xb5c3ba80370a7e 0x4fc28340b7854e))))))))) (q (q (q (q (q (q (q (q (w 0x4fe3ba80610ede 0x10cc14b82ab06b5 0x4fc21384930902 0xa9c05b876f083a) (w 0x5e4230846908ce 0x1bdc3ba803700c2 0x21fc28e88a4816f 0x14140b58904827f)) (q (w 0x280443f84d5088a 0xdc0308775027e 0x2b84443857a827f 0x66c2ad84a3087e) (w 0xa9c20c8061003a 0x2dc112813f084e 0x15ea0bcc0370eea 0x18400e8ae10d42))) (q (q (w 0xdc2ad81d1084e 0x1bdc0bc89ab0632 0xdc05b813f054e 0x14ec15382d70796) (w 0xa9a00ec6f70192 0x109c00e84610546 0x1bdc05b8225027e 0xdc29f853b0eea)) (q (w 0x76030803702f6 0x21ea01bc44f0951 0x11443b78481083a 0x156c26987ee816f) (w 0x326234886115a6 0x74049817b03d9 0x11a4474401d80c2 0x21fc26a80b7162e)))) (q (q (q (w 0x119c496829680c3 0x1edc26b8893134e 0x124c05b84d500c2 0x2ad4405406190fe) (w 0x313c28584e50482 0x2c545898a611686 0x3400580071076 0x1474295830f09aa)) (q (w 0x128c28284ff08d2 0x24e241801d0ede 0x120c234849d0d5d 0x2ad209fc09308a2) (w 0x142c272880b0f3a 0x313c2de876914c2 0x2c003883b1686 0x114400e89a7001a))) (q (q (w 0x4fc25381bb0126 0x120c3a7400b8906 0x5e600e880a827f 0x114429986a50e61) (w 0x2c26a850303ea 0x18409f84830126 0x3cc16987be8017 0x6a40018a1a8127)) (q (w 0x13fc25081af059e 0x2c241807d0d2a 0x1b9c405400b80c2 0x9640f1413f8a12) (w 0x2d145ab80a9127a 0x132c3e684bd097e 0x1894137813f0e9a 0x18400585f90c9a))))) (q (q (q (q (w 0x9bc405413f803a 0x2c2fc864d0c4a 0x2c373801d00c2 0x4fc5bb419b80c2) (w 0x184005819b0836 0x135454885028017 0x4fe5cc862480c3 0x129a0cdc477091d)) (q (w 0x189a0e8c3370906 0x78e1268255127e 0x4ac31389ed0b59 0x27a43d541ed8262) (w 0x2c1c2ab86e083e7 0x4b42d6803d0e96 0x9360e087ec844b 0x9342f081cd034d))) (q (q (w 0x189a12ac03d17ba 0xf2112c255044a 0x89611285c716d6 0x4cc2e3898316c1) (w 0x89432c8be90b1e 0x94612881e684ab 0x1b840228047007a 0x171c5b789ef04aa)) (q (w 0x163c09e86270266 0x11e112865917d2 0x31409180f90079 0x2fa42e3804704ab) (w 0x8942c786590266 0x6441f188be808f 0x8741b885e11082 0x11c142828313da)))) (q (q (q (w 0x87401642a3807a 0xa8c0f1824f0bc2 0x49c0918015007a 0x171c0988627018a) (w 0x56112858f04aa 0xf407c8b4d13b9 0x542d6812b0b8e 0x22da00ac2250b1e)) (q (w 0x64451441e395be 0x14642f08bbb1266 0xf42af86630432 0x28c4091424f82d6) (w 0x2eec09585c701f2 0x163c11082190b5a 0xa0c0b5803d044a 0x4040f34255850a))) (q (q (w 0xf400a874b0dc2 0xa0c0b587231776 0x33a0f3c255050a 0x171c07d81230162) (w 0xa0c0f3821703da 0xf400a82250b1e 0x305a058c03d04a6 0x66a07dcae9136e)) (q (w 0x3ec32f865704da 0x1b8402f80730c8e 0x16b42e3874b13ba 0xf431381370262) (w 0x163c02380150162 0x6c0744015844a 0xac048808f020e 0x112424084a8808f)))))) (q (q (q (q (q (w 0xa4c16280ba8163 0x197427786048177 0x7e00f82b6820f 0x2d4428d8af71641) (w 0x14120cdc03d0bf6 0x2bda0f3c4ff11e6 0x202a0f6c03d0a36 0x92441542258336)) (q (w 0x195c34b865c84ab 0x1c5c494870e84db 0x196c23a826c8547 0x740cd866103da) (w 0x2d9c394426d95ea 0x2bd400e819b0cba 0x8920cdc26d095a 0x89632e850b08e6))) (q (q (w 0x94c464824f0505 0x93e01e855f0cc6 0x12b412780a10449 0xf2112c19b007a) (w 0x2eea127c19b04a6 0xa14120816b14ea 0x106c1278bab0506 0x894330851b03da)) (q (w 0x2aca0cdc19b007a 0x10da0f6c15709aa 0x8960d78acf060a 0xf40cd879d0cbd) (w 0xf7c2238aac8337 0x564451424f8e1e 0xc520acc07d035e 0xb5400f426d833e)))) (q (q (q (w 0x1abc5738777035e 0x2d8c3c08828803f 0x9c05085f2854f 0xa0c0b58bba856f) (w 0x1f2c0b142b9850a 0x9cc0bc41638362 0xb564d9812285a3 0x1cf2170c3110249)) (q (w 0x2572180c3210646 0xc4c18a8305857e 0x10441828412861f 0x8c2182c313062a) (w 0x83c30643138492 0x11a43c6431f8c42 0xe6c43b432182a6 0x255416789ce8647))) (q (q (w 0x166a19ac07d0006 0xfe452781830196 0xb3c0a281af0942 0x60a167c33500fa) (w 0xfe424881a90b36 0x6a4525433780fa 0xcdc19484a1035e 0xb3e03e8335059e)) (q (w 0x6c451281a907f1 0x55403e8445059e 0xec0bc42cf82ae 0xcde1cb8b5a866b) (w 0x16e434783b71679 0xcee105820d041e 0x250c405435184f6 0x244020805c86b7))))) (q (q (q (q (w 0x96c5fb405d811e 0xa0c0f782b8811f 0x3ac16687fe83df 0x96c456436381ce) (w 0xdde1ca82f686db 0x20ea1dcc1410881 0x139c01d43cb8376 0x23021f0c80b07a3)) (q (w 0x28f21fac9b71172 0x12c4334440b8902 0x2d8c259834f0cda 0x107e1e887dc882f) (w 0x19d2211c3b31721 0x30321edcaa107b6 0x202a029c00300a6 0x704143442789ba))) (q (q (w 0x110626f869e8873 0xff2223cc011015 0x1fcc067826f17ae 0x42402585430be2) (w 0x49c04f8023144e 0x122c13783fd0dbe 0x1bf2229c54100fa 0x1b7c093804d0042)) (q (w 0x122c031807d004e 0x206436f406380fa 0x18e031845f80fa 0x9c37e80251145) (w 0x18c0d6804f035e 0x28422f807d0916 0x18e15b8b5908a6 0x122c0e081090dbd)))) (q (q (q (w 0x123e1c28a5288a7 0xc52248c0631015 0x2692171c31705c6 0x15b218bc5170996) (w 0x1c3a249cba10abe 0xccc3828411130e 0x126e0e18286892b 0x18b43198c490961)) (q (w 0x55c195449d8c5e 0x15740ce88988657 0x133624284a88963 0x13f62a5853b0f1d) (w 0x13ca228c4510999 0x87413f44cd872e 0x14443584507839a 0x2da4332450b97e2))) (q (q (w 0x14241b6850a8a3b 0x14241b645258d66 0xa8c2cb45298d66 0x173c09681310b6a) (w 0x149428e862f0a52 0x9d415185908a53 0x18a42e4812d0262 0x1474294851106da)) (q (w 0xdb635985090a4a 0xa1415c81c30471 0x1acc1b6825313e2 0x149617a881686db) (w 0x1f82089c1130039 0x132c36245298a32 0x2e4e3800a8a67 0x23a2b1c48b0e75))))))) (q (q (q (q (q (q (w 0xa54445408f8a32 0x133e28b84ce8acf 0x22a034c48900d1 0x14645ba408b82fe) (w 0x8f6243823c8ad7 0xab22b6c48913b5 0x54c02942ad8522 0xa2e145806280a7)) (q (w 0x14322bdc4851179 0x13840da457f89ce 0x18628c8060836b 0x93a2c7c02705a1) (w 0x139c1bf424f8902 0x2ee16480ba8b37 0x218a167c485059d 0x15a405645c7890a))) (q (q (w 0x17660a98c34815b 0x20acc48b02b1 0x8ac411400188fa 0x123e011848e8bbb) (w 0xc8a220c55f0881 0x6e42ec44dd89ba 0x176601385dc8373 0x2712094c4890251)) (q (w 0x85c00340b18162 0x31454f45dd843a 0x15d62ba88a08bc3 0x2eca2f7c2771765) (w 0x94c4a48275141a 0x14ec28482430492 0x2c522f8c36d0a96 0x10ec26881af02de)))) (q (q (q (w 0x19f4260807702c2 0x17ee5b185090b7a 0x23540b784d117a5 0x10f421d80770982) (w 0x1444333875502c2 0x228c5bc829d0bf6 0xdfc1be82990696 0x5f43eb8bcf0736)) (q (w 0x3fc2ba81010a8a 0x2fc2848b6306f2 0x14442de437d9292 0x9046378bb286ff) (w 0x9d44a4837d13e2 0x152c29d85090be2 0xdfc3aa437d86da 0x48c539839b81fe))) (q (q (w 0xdfa21dc18106fa 0x10ec0608a41018a 0x29ba1bec37d0302 0x1dc3e58b130a22) (w 0xe6c12c82570aea 0x91c120810101fe 0xde41be8b630a12 0x1904289860e8483)) (q (w 0x90612086b2848f 0x95e12c8257134d 0xa5c29a82ef1451 0x132c226844b04ae) (w 0xdf6107894884af 0xdfe20d850915ed 0x10ee2a2853b09e1 0x142421d89ab105d))))) (q (q (q (q (w 0x132457b8bd106fa 0x2d8c284837f097e 0x173c28885c886fb 0x2a6c26882b886ff) (w 0x1acc1298b630e9e 0x1acc1be8bb313e2 0x92412985ee86fb 0x82c359854b0a76)) (q (w 0x1bb41f58a368877 0x2c6c49583a90876 0x132c20d82570ede 0xdf43598bcf0ed2) (w 0x9040cd84cf06da 0x11ba120cb630a12 0x172a12bc81d1356 0x11ac53c436d81e6))) (q (q (w 0x10ee12f899286fb 0x11360db87c90509 0x5d60c9819502e9 0x17420c9c04117f1) (w 0x1882235c5d50abe 0x1df225fc61d0abe 0x185a20bc4b3082e 0x122c5b844cf9872)) (q (w 0x10f4010838e89e3 0x5bc4fc438f856a 0x24e4298443d8ada 0x15d664185948a27) (w 0x1bb444081951075 0xc7c2f945ef8ed2 0x14dc3f18280863f 0x17cc27686188be3)))) (q (q (q (w 0x1bb40ca88808bf7 0x192e0b087668c8f 0x1c621e5c1bf0795 0x130c008464d8a36) (w 0xb6232bc3e30ca3 0x2ecc124825b0b06 0x1ba417588bf0a6e 0x14243fe86cf0822)) (q (w 0x9d410883a10a96 0x2f3c35989490756 0x195c5b142d98752 0x2f3a16cc2d9081e) (w 0x92428586d90f1e 0x14d446988ab1766 0x14241aa84b90a52 0x9044a4854b0a76))) (q (q (w 0xb6428e86b316c6 0x2ecc28584fc8a53 0x2524124825304b6 0x95c5d944fd8d66) (w 0x2524284820b041e 0x2f3c27e8537040a 0x152c28482c10ede 0x14744a481d70a8a)) (q (w 0xe241c680bd05b2 0x95e5b182410a52 0x244420d842f0fa5 0x14a41c48257052e) (w 0x13f45e7425796c6 0x14745b18881085f 0x20b421744fd85b2 0x96441d84fd0a56)))))) (q (q (q (q (q (w 0x1acc5b1824103be 0x21a2217c2d90a3a 0x13f65b186b30c9a 0x82c10785f11765) (w 0x1c1c5bc831b040a 0xe3441780bd09fa 0x12e417382eb08ce 0x1bb429a8537179e)) (q (w 0x142412b8291085e 0x15142a3854b0a76 0x2d8c120894903ae 0x142a102c2d90a3a) (w 0x95e359850916ca 0xb9e20d84bb1121 0x1acc285825b04ad 0x9c613881b084af))) (q (q (w 0x1b0c03d82b11545 0x9040f082710302 0x2eca0c0cb630d66 0xa5c10782ef164a) (w 0x1d3425c82a5179e 0x2f4105838d0722 0x15142a582090406 0x2444359894903ae)) (q (w 0x904102801105ce 0x122c0c0420396c6 0x814008820302b6 0x1214417837716c6) (w 0x6065bc82d90a3a 0x95c1298a670509 0x9040ef81e10302 0xb6428e8b630d66)))) (q (q (q (w 0xfe01f848b007e 0x6062f9850f0c11 0x7861b581411331 0x172c31581310b25) (w 0x6fc2284203972e 0x4ec5ca84ce840b 0x200a138cc4317c2 0x120c15287b7188e)) (q (w 0xac65b18426854b 0xb662ad85230945 0x3cc3af8af31839 0x308460f8b0f079e) (w 0xaa4484852f0a46 0xf9c1e982dd0e1e 0x1ae4169854708e2 0x1c3c03e86928553))) (q (q (w 0xb7615484710d22 0xb7415483331001 0xccc45342a98dce 0xaa423883e30dce) (w 0x1c3c19683f885bb 0xaa615482dd0d22 0xb7616384a108ad 0x9aa173c87508dd)) (q (w 0x7d428c81d507ea 0x13e429c853104fa 0x108c442416f82de 0x112c222870f02de) (w 0x1874239861a82df 0xf7c225829683ab 0xbbe207826b87c6 0x54c17782dd0825))))) (q (q (q (q (w 0xc6e47f866085df 0x192430884310bf1 0xf3c16b868686ef 0x28a438486528723) (w 0x3cc1c8818d0322 0x174c3368b6307a6 0x644514840f07ce 0xcac30f4391831a)) (q (w 0x64451481850722 0x6141954391831a 0xfd60c681911452 0x9c2fe8ac10b5d) (w 0x10c42df44239316 0x13fc26484230b92 0xf9c1e9820b0442 0x28a41e882ef081e))) (q (q (w 0xbbc282818d0322 0x1ac2ae44238722 0x103c27f851f16c6 0x6340c88a2907a2) (w 0x108c177801d004e 0xddc052861a80d7 0xf4c1a784c90e12 0x103c17783f509fe)) (q (w 0x2941958614814b 0x28a40c2839100d6 0x1ae0cd818d0322 0x1ac47f8c7d0e1d) (w 0xf7c0c681911452 0x1c34008406b881e 0x1ac2078795080e 0x111a052c18d0506)))) (q (q (q (w 0x1c3c5b189010552 0x103c03580a5003a 0x29620783e30ca2 0x3a607681f701d1) (w 0x1c8a076c47b0b9d 0x55c131828500d6 0x734019805c830b 0x176265882c8067)) (q (w 0x1892076c0ed0b89 0x12a20c8c5c50496 0x11242b681bf003e 0x7e0a981550dce) (w 0x1c8a177c55f0d1d 0x7c580437784ca 0x16bc1068628803f 0xc5402484428723))) (q (q (w 0x206a024c6a50e0e 0xa8c33c43d183f2 0x4c409a85bb0b3a 0x1439c43f5825a) (w 0x108e10c8a92880f 0x77e5b181df0481 0xf3650082eb0799 0xde14b87b7006d)) (q (w 0x1d3402e81f5060d 0xfa43c3405d8dda 0x2ec428144278a2e 0x111e5588214885f) (w 0x167c2d881350b4d 0x111c09d8bb488a3 0x12e609685ca888f 0x111e22884470c56)))))))) (q (q (q (q (q (q (w 0x6560fa81951665 0x104225dc07d170d 0x3044dc44f9936e 0xa7c3c989cd14e6) (w 0x176323805c89fb 0x141609180f50df1 0x1c92285c95b0b45 0xe5c1bd451f872e)) (q (w 0x105e5b1841686f7 0xb9617482e510d5 0x148e00e85611789 0x1d600180750a91) (w 0x2db2294c4751415 0x252295ca3902c2 0x173a04ac43502e6 0x2e94207452f88e6))) (q (q (w 0x4420745358822 0x13a41e3803a8a8b 0xf6a2a4c6c10a8f 0x3a2a5c31910e2) (w 0x32c0668a330272 0x12342a582f88b3b 0xbd400885490a9a 0x13a401d84ef0336)) (q (w 0x12040f0833e85f3 0x66c22283a3075a 0x1524274803b09de 0x1234222876e891b) (w 0x1236274803b0a92 0x11141e6892b0edd 0x27f44d3840a879b 0x28d4250826c8817)))) (q (q (q (w 0x9b624082af128a 0x14ca171c2e3052d 0x1b04274803b0836 0x24ac352454b891a) (w 0x25c44b042e585ca 0x1edc1728571054a 0x120c2a5835906aa 0xec277819b0022)) (q (w 0x123436084ed09d2 0x13a402e803a854b 0xb9624686c1054a 0x13a401d83a3067d) (w 0x13bc0cd82e5075a 0xa9624686c1054a 0xb96265851705e1 0x13a401d822b0836))) (q (q (w 0xbc636084ef0336 0xbc437688f7146d 0x13bc0cd83ad0746 0x13a401d84cb0a2e) (w 0x10ba178c3fb0d82 0x8ac178833f8836 0x13a401d84cb0a2e 0xea419f42f18d82)) (q (w 0x145c26582f10ce2 0x13a401d84ef0336 0xbc627686c10456 0xabc243807d0d51) (w 0x10be02c8808875b 0xbc2172c2e50dd9 0xf1e274803b078e 0x173a171c2af05c5))))) (q (q (q (q (w 0x284546448d87de 0x153605f828a8a97 0x15ee0c38a2f0af5 0xcd20f9c1f30509) (w 0x1f0219ac47b16c6 0x2ac14181f909f6 0xcd4207826511fa 0x3fc2b9433587ce)) (q (w 0x1dc03885728be3 0x192628c87508c8f 0x1f72326cb630d31 0x19463ac803b0226) (w 0x44215cc4090571 0xef456c440983ee 0xa6c41e85508caf 0x6fc112455194e6))) (q (q (w 0x1a2a112c44902be 0x11cc23184370942 0x1a1c20e8943130a 0x10de38d80210046) (w 0x27c32686490039 0x11263a28a130ae6 0x112423989ab0d15 0x10da224c6870a32)) (q (w 0x193421bc44908e2 0x7b4177868a88c7 0x6c38d85430386 0x12c40f6893285df) (w 0x1214345855f0d1e 0x118c28c825305de 0x2d8c21b81790892 0x2982177c7590076)))) (q (q (q (w 0x11cc34582250376 0x122420e86871286 0xc161998304844b 0x250c4c2842d07f1) (w 0x10b624284a90b8e 0xc2c2dc80bf0cc1 0xcec10380bd0aa2 0xca40d7815b0c12)) (q (w 0x10b44a1898500fa 0x1dfc24287590076 0x81c1428632840f 0x136429c42078492) (w 0xcee19787b711ee 0x250a1a8c3510c11 0x6ec530849f0676 0xb0c304433b837e))) (q (q (w 0x1d6429c84d50d1e 0x1f544c242c3890a 0x70c31982c311ee 0xb0e0df81bb14c2) (w 0xb0c23383511309 0x70c319877f0676 0x8c412482070366 0x14e2103c22b0eb2)) (q (w 0x81c028423191ee 0xc4c5c4801c80a3 0x5a43ae405180a2 0x2d8c028416982a6) (w 0x1a1c2398c6280a3 0x144345803b16c6 0x157c34e4207803a 0x86417f42c38d1e)))))) (q (q (q (q (q (w 0x97c3ac803b0506 0x81c0de81b714c2 0x1a2c343847316c6 0x157c2ec420780a2) (w 0x86c59e43138d1e 0xe5457283970d1e 0x6a418a433b87f6 0x251c33641a9835e)) (q (w 0x9b431986610676 0x11cc112868b0386 0x10743438943130a 0x226c31942258ca2) (w 0x11cc34581c30c12 0x1944089802f0d0e 0x174c2a885b90366 0x17c43af4113844a))) (q (q (w 0x12a2112c2ef0f16 0x3c436f41a98352 0x1a2c112861f00a2 0x1a1c4c28473047a) (w 0x11c4017856302ee 0x19444a181130ca2 0x1a3c1d48b3c80a3 0x14433b820b0106)) (q (w 0x70c00e863304f6 0x6cc330802f0eb2 0x1ac2c2816e8107 0x1a8c09483a9062a) (w 0x107424482af128a 0xb9c0b7845a8227 0x26a2052c0a51202 0xb0a052c0a50752)))) (q (q (q (w 0x14433b803b0752 0x10cc155870f081e 0x81c0bb843d014a 0x194c19a85d301e6) (w 0x187c239866d0226 0x1a2c35d841d0d0e 0x19dc01787590106 0xbe330848900a2)) (q (w 0xbfa02dc05b11c5 0xaac387805b0752 0x251421986530532 0x2d8c24487590076) (w 0x11cc330866d083a 0x14433b86870d16 0x2961d48aca8107 0xe2447f82db0575))) (q (q (w 0x1a1c329805b0532 0x2404387868b0cda 0xbc35d8169014a 0x19dc33080830912) (w 0x2e8c278405b80a2 0x29402d82af0886 0x198435d808302d2 0x14433b841d047e)) (q (w 0x1fd202dc02f0912 0x14433b805b049e 0x304a017c02f0cc2 0xec168405b903e) (w 0x42403340838eb2 0x12240d28127024a 0x158c1ad406782c2 0x2d8c3ac803b00ce))))) (q (q (w 0xd6a033c273003a 0xec03381af00fa 0x745b184890eb2 0xbbc61d406784e6) (w 0x28ac32381870306 0xa1424481af0356 0x2982052c0670c66 0x1fb4052815f0e5a)) (w 0x33c0670c66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,98967590600839),(5,136905372663886),(6,98967590600851),(7,657604719695413264),(8,133605495595214),(9,807170154837630486127003123784),(10,14362001441),(14,1572993),(15,1071974372884160623),(19,516155),(20,15101198536),(22,828755250638954631),(23,133056410042454),(25,524949448326762068645235622033),(27,75264524673627467569266864),(29,16241320050),(30,14362820694),(31,1761403),(35,534852967607865303783185719431),(36,71939609635728220680216774),(40,16241279073),(41,6494033120253912924299),(45,614090803336751236849337565328),(46,136905506914520),(48,1121515067021893802),(49,639039),(51,133056410550386),(52,127005405356167),(53,1121520016770343085),(58,126457730261131),(63,14429921343),(64,4501550554418812665918),(65,1089938187684266049),(66,114910240563337),(67,1121528813870391501),(69,16174653579),(71,12550750365),(73,914281307998478365),(74,74962256325246109491863718),(75,123709823811729),(77,136905372737757),(80,1531967),(85,1099002018902016177),(86,2474746159650508610282520186388512),(88,614091105789544548094541627568),(91,1121528813870317737),(93,63173790476715710720688274),(100,75264524592556074924744849),(106,1071987015925760166),(107,106115355795602),(108,1671371),(109,8117544759873340907660),(110,72844901764127625510502540),(111,65591900248762061748813964),(116,972877035583225992),(118,113260167553052),(125,132506251927705),(126,75264487721597473333584079),(131,14362271850),(132,130853696135307),(135,8154433764214355206280),(140,923333041904107668),(159,1117005970171084857),(160,14832836817),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(165,1008889889078911009),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,1117020814585495690),(174,1071953479679983751),(177,1071983166561042566),(178,1094498969097773234),(180,1071984816902504617),(186,72845455328593169156866193),(188,864758206584176702),(189,16175079640),(192,133053390217270),(193,102266125508746),(194,1013428676367589528),(196,435807186179695350994978324614),(197,589328979830607670111020073094),(200,7600923335263932358715),(201,465519862226156918735029526667),(202,8744765601171123798112),(203,16644980855),(204,71333560143779537324466315),(205,1753174),(208,833262699496456326),(211,12953542832),(212,8892402614602420322446),(218,4501550550019692224574),(220,8781429385393897324678),(232,1085497266461343889),(234,131953878491194),(237,15101264029),(238,136902151110825),(239,12550840443),(240,8892402627797499715784),(241,4868323061667661309640852731199628),(242,133053390684339),(243,9187523502581048737944),(244,9187577554574280925337),(245,136905372737756),(246,1126036812147949749),(247,106115490013355),(249,1071962826737057945),(256,1013422628717961364),(257,1008911880117420065),(258,136905372598441),(265,136352327991353),(266,7084252339176946802713),(278,132503634911401),(279,517946946456313882),(280,1099008064873791645),(281,549471593488007194),(282,136353267253359),(283,1099010263091732652),(284,131954348875957),(286,127007485984903),(288,1458299),(291,12483256387),(294,12953493649),(296,58337570689430827004280978),(298,851247953900666912),(299,105561371451425),(309,1121524415823880413),(312,8265006138415117197345),(314,10201554968),(316,1085473625552060585),(325,463919145969770518),(327,58034047669664598922551360),(333,1286283),(335,1228945),(336,864774697177841687),(337,15100747921),(338,16174211127),(339,8929151978757616566298),(340,126458938499183),(342,118210990121095),(344,8928800658955898306622),(345,1071983720075485319),(347,516150),(348,136902151209131),(359,1121528814004461749),(362,86321730207798),(364,1130536013192208592),(365,15101264017),(366,1049465171041722536),(368,995409880751325326),(369,71939609631222971718238350),(370,9187573047676387385530),(376,126451823632439),(379,508960090113040416),(380,43525720340166386731376654),(381,936828446616674440),(382,495439394686681102),(384,117269494288329120636485649),(385,8818557095911009960143),(386,1085498367181185166),(387,1121529909959033000),(388,123709286916303),(389,1040449725315334286),(391,8781645593914367402126),(392,8154397743114857177230),(393,74962329571726120031469627),(395,1121529913985695921),(397,8929197025756456042582),(399,1116998273186873401),(400,9150670558927454077101),(401,4464643538427195088921),(405,133053457735850),(408,116562259992721),(411,4722911471757045719072),(415,75567051303474945953824954),(416,123709555286161),(419,36876480659243698424832029),(422,1121530463808970936),(425,106115422830746),(427,4243043903368260198426),(433,8154379716068944035988),(438,8264843959346414444571),(439,680108420758126662),(440,68010047157495888950247560),(443,1116998822540845208),(445,4464643543925894299718),(446,614091104940949280307501441192),(447,10469990428),(448,531472590289027094),(455,71939609680764767179522183),(456,864774697379110967),(460,7895909108658951888924),(461,842258351731556475),(470,1040450825364340943),(475,136903761952921),(476,1085498366912831664),(480,9150634522432981614804),(482,1080966725309087856),(483,7986438199),(485,132503232209073),(486,9187573055923462791344),(487,549489738181591066),(488,137453718937781),(493,1080987069696835665),(496,8928800659505318387774),(502,576514084523606048),(503,436899197137412125),(504,436896997308817433),(505,4501537040870077489214),(506,1116958682647896093),(507,1085498366040187053),(508,13960339654),(510,12885426239),(511,576514084792107088),(512,62266542601589535667847226),(513,126458870554720),(514,576514084792041504),(515,8966153565948462940307),(516,6936809037162194616460),(517,9187564043223227007144),(523,73148498120447506885828658),(525,1884387),(526,1982691),(527,1089941485950525502),(529,136902151200949),(530,14429692051),(531,133604958503069),(533,508960090112655377),(535,8117490736470296862868),(536,4280162589091381600311),(540,12953518225),(541,1126033512270930101),(544,549505682576826430),(545,8523368657784717525126),(547,8265006121922442493985),(550,130854837133454),(552,8265006121922442043416),(553,113812406673547),(554,846763051541749900),(559,1695891),(562,4722915982503162921015),(565,1117024659453255708),(575,14352071353534306369614),(582,5755861585890302902331),(583,126458401448087),(584,576527830432464974),(585,9150666023438097121409),(586,16175079631),(587,9187577551823958278313),(588,136904298856605),(589,16174817464),(590,73148498453714978889793586),(599,71939609676263915861434572),(603,4243161012903638130713),(604,8264843959344669401113),(605,130857320439978),(607,1117024661466521658),(609,123709488226508),(610,1099010814994915499),(614,4464643554371925893176),(615,8265006138415116664865),(619,1121528813870252205),(622,4464630027628312977433),(629,1008923428546789520),(632,113811266027659),(633,4464643554371925901368),(636,123709018407069),(638,16174489745),(642,7084256871918599192640),(643,869298093518168209),(645,1121502422704242712),(646,4722897970854976249918),(649,137455329837229),(654,15033393248),(655,544988887064903712),(657,70926017052769),(658,16107036751),(660,4722915984153504104503),(661,9150666055327894225031),(663,85769491177500),(665,136905506963666),(666,123709823770777),(672,13893189830),(673,1071962826267304078),(674,1094498419006431438),(675,15503122487),(676,16643973175),(677,1572927),(678,3800425643784360353817),(679,117657945882758),(681,14563532854),(683,12550545547),(684,127008761372807),(689,13892976810),(691,133606770745557),(693,12953542813),(694,127558852821161),(695,3187015),(696,1035908187906162790),(698,126453501845520),(699,1080944184179867760),(700,1040450275608019079),(701,9187564044323342647469),(702,702641815480746012),(703,4722884457306039967806),(704,702645114417717281),(705,702640711069343769),(706,15906513073),(711,549504033107746875),(717,517962341498273814),(718,7932780074412939157537),(720,684627416971264024),(734,80273610948714),(747,71939609680763667063554182),(749,12416393279),(750,869296444452053127),(751,927821796849270862),(752,10336018567),(754,837749804301860987),(755,1008912431484043360),(756,544971292731129894),(757,508960089509019662),(758,4243165518152532975642),(759,9187573047676387098792),(765,126456320417850),(777,9150593984536695742522),(804,106115422896282),(805,8781690612863781126279),(806,133049497829486),(810,4722911481653858361406),(811,1121520015226773657),(840,131956832059503),(845,119311441690777),(846,576525630872182843),(848,3948067152569081397327),(849,74962330121229603585056975),(852,8781627576767011668110),(853,1080949679992873053),(854,10268819591),(855,1071955679173247144),(857,1523835),(858,12482781247),(859,136354878636151),(860,16108011631),(861,1892539),(862,16643973207),(863,16644751479),(864,16644882551),(865,1094477525801844870),(867,118211527385238),(868,134704738697416),(869,102266997989522),(871,123709622509772),(872,1126036812349456562),(873,414381199000559645),(874,123709018415257),(877,14429659278),(878,14429667481),(879,1695898),(881,75264635322574957832405161),(882,9150688575523980214422),(883,15436726383),(884,123709286916241),(885,968384431072116872),(887,132504104665257),(889,990898031430893708),(892,864771402066083904),(893,1008886590141939808),(894,837749804301860922),(895,837755852756664378),(897,65289816381322892860866696),(898,15101264079),(900,16711950543),(901,15101190349),(902,15101190297),(903,15101305032),(904,137453719003309),(906,1089994819714605265),(911,136904701657257),(912,1126034062026875085),(913,1116998823077904536),(915,80273610948662),(917,12953428125),(918,1581229),(919,116010960453811),(921,13892821131),(922,13893066891),(923,123705326420022),(926,14315123807345938333762),(927,14429937811),(928,123709622001783),(929,1261707),(931,752164363649351735),(932,10336018579),(933,12550611091),(935,1949883),(937,15101255888),(938,102814740168794),(939,10335993995),(940,16241279039),(941,132506252378321),(942,1071958977708130470),(943,13892796566),(944,102815814008966),(945,4722884457307113709630),(946,132504104698040),(948,136905506963634),(951,136905507012824),(953,136355549806721),(956,132504104575133),(957,16174817453),(961,1013431426354913487),(962,121508115734677),(964,1117019166458519654),(968,1085498366644265136),(969,1261713),(971,132506252443793),(972,136352328261805),(974,1974459),(975,6862891440529069260833),(976,35667554709024130031992854),(977,7600554004360494235662),(978,16643973226),(979,130854367469737),(980,1116998267818156087),(984,851243555451494426),(985,1116998270905163831),(986,4722911482202070376473),(987,132505379938511),(988,13892763783),(989,596759038729692485308101558416),(990,130851413516327),(992,1117027414004408500),(993,64877025058838),(994,5571448169104933314598),(996,130854568697998),(1001,1990894),(1003,137455665569970),(1004,9150675061424751337652),(1006,1089941486487584830),(1007,4722915988552020377655),(1010,14430101639),(1011,113259899117592),(1012,8966131047950527881366),(1013,968379483135492160),(1014,12953493680),(1016,136903694753961),(1017,1040449725315760270),(1018,132506252443863),(1019,130853024940171),(1020,121510196510920),(1021,136904298930380),(1022,123709890961623),(1024,13960339658),(1026,864771402401325089),(1027,4501523518525920698394),(1029,576527830432464958),(1031,1228935),(1032,1761415),(1033,15101264077),(1034,4243188036150669828125),(1038,12953518253),(1039,15101296841),(1042,132505379938449),(1043,936852637952909448),(1048,123709823754385),(1051,1728659),(1055,9150675063077240275156),(1056,123709622419609),(1057,72846562326914918312706221),(1058,1126034609567867050),(1060,16309403835),(1061,136355683942519),(1062,963853891262038105),(1064,4722897966455654572094),(1065,9187573055373639614641),(1066,13892763793),(1068,86321730297995),(1069,67706708771828323725033504),(1070,7969898747490334834833),(1071,12953518237),(1072,1126032412759138461),(1079,118761685377159),(1087,1121530463808970968),(1088,136905507045596),(1089,15101296721),(1096,1040450275608510671),(1098,1228939),(1099,4464404833902377828377),(1100,1121529361075757232),(1101,4722659247085215547417),(1102,9187550511533959545004),(1104,9224466535823403532434),(1105,13893157002),(1106,16779190503),(1108,16779108559),(1111,120956816359563),(1112,106114483200145),(1113,14564352151),(1115,8117522241875204046988),(1117,4888650045273050160951217225138208),(1123,16779190479),(1128,106115422847129),(1131,9224489062619445428397),(1133,14429593735),(1135,133055336538247),(1136,1121502422503882887),(1138,1163287),(1140,1121528814205984941),(1142,66498742345067553988214924),(1143,118211594018951),(1144,941311152100073542),(1146,118761685926041),(1147,14832697501),(1150,12953452701),(1151,1089989871509602502),(1153,8892402627248079315142),(1155,132504104698001),(1156,1085498367919333575),(1157,1085498367919333552),(1158,118211191816345),(1159,16711950481),(1161,1013431426757615773),(1162,1126032960300204171),(1163,132506252443860),(1164,1094478076094660755),(1165,133055337078985),(1166,65289816507438526236926088),(1168,132504104665233),(1169,127008090284167),(1173,136903762043084),(1174,1121523315976560841),(1175,136902151110809),(1178,1008911879848673313),(1179,8892393620597372199057),(1184,113812004118673),(1185,133054732320879),(1186,1044962122311327951),(1187,436899197540114461),(1188,1007670),(1195,864770299802632225),(1196,123160135016604),(1197,136902151209113),(1199,9187564043225576104141),(1201,133605160050835),(1202,102266997989527),(1204,1117015867454570701),(1205,13624262795),(1207,103916332540050),(1211,1008885488482263073),(1212,136902151151773),(1213,1121523315305160857),(1215,614092315121305111339552153772),(1216,517963990832963606),(1218,133056342933615),(1220,136903694680245),(1221,4243165518152532975645),(1222,16711950544),(1231,1121520016837714127),(1232,1121523315305357481),(1234,1126034063368880305),(1235,124806650757288),(1237,2048241),(1238,84672664182919),(1239,13825335350),(1240,136353335009399),(1241,86322065752118),(1243,123709890822301),(1247,98967590600758),(1248,78621591609398),(1249,16309428455),(1251,16712081601),(1252,129757137567931),(1254,16174629009),(1258,119311374639250),(1260,16107036726),(1263,517946396499173398),(1266,102814740168758),(1268,106114684625049),(1269,106114214731921),(1271,106115020071065),(1272,106115422896298),(1274,8892199930625599651856),(1275,990895282651816076),(1278,98967590600871),(1279,481935743771074586),(1280,1121528814205984944),(1281,136902151209129),(1282,869296444452053046),(1283,137451571470490),(1284,1117025214578606253),(1288,8265109701964690702432),(1289,98416425255046),(1291,8486434621294243856518),(1292,9224466535823135162514),(1295,1071958977036902542),(1297,14429569159),(1300,136905507045564),(1305,118207634554904),(1306,1040455773166624934),(1309,117657945956491),(1311,1013431426690441373),(1313,62871669594184056575180936),(1314,11208343687),(1315,1071962825998827688),(1320,963872585308897422),(1323,10537255051),(1324,1121528814205788361),(1326,12550643862),(1328,1089970077414260850),(1329,106114953126023),(1332,12953518261),(1333,837768498281513023),(1334,53332555513885),(1335,98967590600794),(1337,1253511),(1340,74962293209714411527602344),(1341,50033081278518),(1342,864790096045736000),(1343,837768498281513018),(1344,105562915332160),(1345,132502963699878),(1349,995413729243398294),(1350,12886425663),(1351,7084391982655930638369),(1356,121510397894802),(1358,136355616964781),(1361,113812742193290),(1362,1008891537675518010),(1363,134156728000690),(1364,9150593952648576835612),(1367,1071959526792716430),(1369,1126034063368880300),(1371,136903225057464),(1374,1008908581582118970),(1375,6789199049178161004692),(1377,1121526065158389941),(1378,9187577554575019221164),(1379,864790096045735999),(1385,1099008064873668765),(1386,557138306461838821665126088838),(1387,9150548933144977547322),(1390,131948845293658),(1393,1008923974476578905),(1396,132506252288153),(1397,9003092095590183960748),(1403,2048231),(1404,1085473625149415478),(1405,1080977166776803382),(1406,869293696008462390),(1407,123709488234700),(1408,16107815023),(1409,84122774093878),(1410,10201063448),(1411,10268844167),(1414,136904298914000),(1416,810742502202212376),(1417,98967590600810),(1418,98967590625448),(1419,927840490828922958),(1424,15436791927),(1427,1085466478055358632),(1428,702640713217318928),(1429,12483256435),(1431,869297544500707496),(1433,1008905284121591904),(1434,47153494062834282639663137),(1435,54408008319310177917214753),(1436,702645114417979425),(1437,517946396499173414),(1438,1121528813870317752),(1439,810742502202146832),(1441,1035926881885814886),(1443,549472143847866394),(1445,8264974609920868843616),(1449,123159127646304),(1450,12953550993),(1453,576514084792107040),(1457,1982587),(1463,10537345171),(1465,10537279627),(1468,13825433678),(1469,927827290380263451),(1470,4722659249284775673885),(1474,13892763675),(1476,16174817468),(1479,136349911801884),(1481,8781690612866063106217),(1485,8781487931639095967879),(1486,4169401059855294529565),(1487,810742502202245148),(1488,1080962878159519856),(1492,707150363447312490),(1497,12885909568),(1500,1085498367650832557),(1503,15436013683),(1505,132504104140906),(1507,7969961800084342595720),(1508,124807523311784),(1510,1126034063368921269),(1511,16644006008),(1512,15436046438),(1514,12483256374),(1515,12953493657),(1517,8892402629995583348912),(1518,106115422855313),(1520,102264782938136),(1522,126454038716440),(1523,74962330125720556278251693),(1525,54408008319310178454085665),(1526,12953428113),(1527,136902151053457),(1529,7600761203479598972961),(1532,56826155056903920744022156),(1533,869295894763380881),(1535,131953878589552),(1537,9039994594235594236111),(1538,1040450275608486038),(1539,8523373161384681005198),(1540,13624287371),(1541,102265051594898),(1542,53198934853679317580349574),(1543,10537320587),(1544,6862873421734660751393),(1545,614090803336724210853124178064),(1546,1085491220020142233),(1550,126456320352314),(1555,8929061900173704495227),(1556,12953395353),(1557,1116958684795871261),(1558,123157785567328),(1559,3948017612972643278877),(1560,132506252402888),(1563,7084198295981418356761),(1566,16778748061),(1567,932347388588277895),(1568,102814740168732),(1569,105565599522880),(1570,1008911879848984609),(1574,126456723005504),(1578,113262583472192),(1579,13825335386),(1580,9150670554527931424966),(1582,113809252499590),(1583,619043772972988578604921487516),(1584,8892366595151921602767),(1585,576527830432464955),(1587,1035941176878686272),(1588,8265069139327850340378),(1589,13892788359),(1590,44131105699797613446176793),(1595,657605269786771562),(1597,707145415577878634),(1599,15436013674),(1602,16711688361),(1603,136354475286618),(1606,1117024662808698958),(1607,136355549028458),(1608,136355549028442),(1609,9150593965844059193473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456187 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f40db8a6914c1 0x157c1f040a580ce 0x11cc05282190d1e 0x6f40db868b14c2) (w 0x2d8c01787590386 0xc12017c0670d0e 0x250c345806780fa 0x1d6401d880b08e6)) (q (w 0x2d8c24480510cee 0xbe017801d0d0e 0x272456183130c3d 0x115c530825f0e1e) (w 0x70c0de81b70d16 0xec2c280830c66 0x2d8c01780510cee 0x1a3c220868a8107))) (q (q (w 0x94c53081dd045a 0xbc34087590e5a 0x2d8c14387ed050a 0x1d6401d81790106) (w 0x12140d4403b96c6 0x19dc01d80288107 0x1a8418d402980a2 0xee01786810cda)) (q (w 0x1a2c24281c30f21 0x104c4c6868f0abe 0x2960288677003a 0xb1415e803b0ca5) (w 0x19340528319065a 0x19dc34380290526 0xa6017898500a2 0x170a017c1930249)))) (q (q (q (w 0x11e4248403b81e6 0x16dc2af84df0b6a 0xea42dd85ab18c2 0x2c2028c03f0b66) (w 0x10743518a35033e 0x301c1d483a7095a 0x16ac1d0830900a2 0x2c624387d2814b)) (q (w 0xa2089c7f50b6d 0x14405280b18162 0x14642d240518b56 0xa2052caf7004e) (w 0x11ec04041298562 0x16ec2d184e30226 0x29402885b50752 0xe9c38786bb17c2))) (q (q (w 0x29601f880a8103 0x137c02885b508f6 0xea42dd85b70abe 0x14658280810b66) (w 0x144040c3a71861 0x44e582880a80a3 0x5920b7c051081d 0x1440bd41658836)) (q (w 0x11cc274880a82f3 0x142428d85b50052 0x2c140bc85b715ee 0x2920c9c5a3003a) (w 0x16cc5f28475003a 0x2c140bc85b70326 0x64e2a28028814b 0x69602e826b0edd))))) (q (q (q (q (w 0x169a0d4c4730b69 0x1fcc2a241ab8b1e 0x8bc01481ab17ca 0x3dc5f0859f0496) (w 0x168c09280f1009a 0x6a405285a50b4e 0x1c402881790b6e 0x2945198122814b)) (q (w 0x1684053838c8357 0x2945198126840f 0x8944378206844b 0x1440528a330356) (w 0x94c11c8722814b 0x2cba0d5c0a502f2 0xae43f8818500c2 0x6ac052805104a6))) (q (q (w 0x616028854480c3 0x6ae174891b0691 0x5bc0d583410e1d 0x104c0bc8051030a) (w 0x144209416f80a2 0x694265833e830b 0x3f420741a58a2e 0x5e4028816f030a)) (q (w 0x16bc0d4869c81fb 0x16dc2af80610b4a 0x3f42dd84e302f2 0x12543f340618b46) (w 0x3e45cd85a081fb 0x1e4c0368127013e 0x5120b7c4710536 0x16820bcc0f701ea)))) (q (q (q (w 0xf5c39e418581ea 0x10942d0420787aa 0x9c2112cb7311b6 0x9cc2288509187a) (w 0x96c28c8a068473 0x11942d6423f81f2 0x15a458285a3044a 0x9cc228823902de)) (q (w 0x16da0b7c14b0b62 0x15842b285bb138e 0x93e4ff85b48473 0x58a089cbe50225) (w 0x494025811308e2 0x93c2d541138b42 0xf6411c81130fe6 0x3c460485b10b5e))) (q (q (w 0x194092810117c2 0x16d2089c8db0b42 0x1bc2d583cf05ae 0x16945f0812701e6) (w 0xf64089873f0196 0x16c40b785a70b3e 0x25fc11b41138b5e 0x2cbc2688ab282c7)) (q (w 0x69c0e181bd036e 0x161a0d3c2530a32 0x94c11b42398856 0x6743a742378386) (w 0x2cbc11b8519108a 0x26ac0b14237837a 0x146411b82811132 0xcaa0b1c1a704a6)))))) (q (q (q (q (q (w 0x58e0d3816302fa 0x199205dc0c50175 0x148a0bec66b0aca 0x2040bd41a78aca) (w 0x5ec3878c148103 0x2604537423795d2 0x146c014424f817e 0x181c2af860a84b7)) (q (w 0x69e0d3867284d7 0xca136c2850039 0x74374841107c6 0x106c37189a68067) (w 0x79405484cb0a66 0x1dcc129826312de 0xa20f2c1f1003a 0x134401442718fa6))) (q (q (w 0xb041978c588503 0x97c64942ab88b2 0x29ba158c01d04c6 0x172a15cc3d3185e) (w 0xa215dc5d10aca 0x159459942c1862e 0x3cc64842c39742 0x5f6079817c85a3)) (q (w 0x1da42658497060d 0x145c2688bcc85cf 0x98c12f849285d3 0x86416142ef803a) (w 0xc16368802885ff 0xbfe00e821f05fd 0xc4e00e8b890ee5 0x1d3c0ce88451349)))) (q (q (q (w 0x70c0de84930a32 0x67600e826d036e 0xb5c64683091001 0x11ac07983cf05a6) (w 0x2bac05583d307ce 0x124c29d828303f2 0x12fc18981b7037a 0x70c6488c8f033a)) (q (w 0x66a0cec01d04da 0x8644c442d39302 0xc4c0ed8b9e8627 0xc5600e819d1406) (w 0xa0a18dc72d0039 0x6744e3831b05fe 0x93c0cd42ff803a 0x93e4df83950752))) (q (q (w 0x3cc2f687150335 0x103c20983d314de 0x2cbc53f824f062a 0xc5c10c80291622) (w 0x256c18d826d0506 0x6744e38a0305fe 0x175c16e419d803a 0x27f453187090752)) (q (w 0x148420784110a02 0x2f24177827d0a4e 0x98c0e181bd0586 0x157400e819d04be) (w 0x9b6218819a849f 0x204c26483a914de 0x16141a4870f0a62 0x214c4c68029156e))))) (q (q (q (q (w 0x93c2ad84890916 0x70413e82ef0586 0x97c13181c3037a 0x1fea127c01d033a) (w 0x103c20884fb0e42 0x99415c8b9e84fb 0x97c2458b171626 0xae600e819d04c6)) (q (w 0x156c15c827d050d 0x98c357801d049e 0x93c00e819d04be 0xae63d8819c84fb) (w 0x7413e824f03b9 0x74127828684fb 0x98c59382ee8587 0xb7600e819d04be))) (q (q (w 0x207c60983831815 0x1b2c553852d081e 0x674132848b04a6 0x159c0198837003a) (w 0x98c161822d0f4e 0x27a40ce825304ca 0x74127827d05ba 0x2594203805a8587)) (q (w 0x131c50c80330a5a 0x1e9c2b3848b097a 0x94c1328263045a 0x7457b841b033a) (w 0x27a416182870a2e 0x93c00e827d05ba 0x11ac168822e8067 0x94c1328249045a)))) (q (q (q (w 0x9f416e801d033a 0xa1c0198029049e 0x321a019c24f003a 0xae422e84b50792) (w 0x14f429d81d90832 0x1e2423081a70a7e 0x5a425280d502be 0x741298773090a)) (q (w 0xcc0ce82b1049e 0xcc3b9848504e2 0xb9c3d8802880b7 0xcc4e381e504c6) (w 0x740ce825f00b6 0x16c4e382bb02fa 0x740ce82650066 0x6f412982788067))) (q (q (w 0x67412f8263137e 0x774135405b803a 0xcc4df81bd00b6 0x740ce825f04c6) (w 0x16e2448b928067 0x97c1318c8514fd 0x740ce82530066 0x35413c84be81ab)) (q (w 0x94c0198a7f037a 0x740ce826304be 0xce53d83ce803b 0x1a2206ac01d1015) (w 0x2d8a0b4c68308f2 0x2400282410d86 0x6761f184ae82fb 0x69e05f816f0541))))))) (q (q (q (q (q (q (w 0x16820f2c16f0b4d 0x74232424f8272 0x63c0c688ec84d7 0x9f600e849084f3) (w 0xa2150c01d0fbd 0x12b426d42b18982 0xaee36180288573 0x9ea161c4ad0839)) (q (w 0x12b41af427b803a 0xb7600e83ec85a3 0xa2173c01d16b5 0x132c01442ef8a2e) (w 0xc5600e84f485ff 0xd8218bc3550051 0xd64014431b895a 0xcb600e84048657))) (q (q (w 0x9da197c01d07fd 0x12b43e04277803a 0xcee4248028866b 0x20fa19fc8810051) (w 0x159c0144349895a 0xd5625688fe86a3 0x1ed21acc01d10a1 0x74631435b803a)) (q (w 0xd8600e865486bf 0x226a1e4c4ad1235 0x12b448a43cf803a 0xf8648c802887af) (w 0x1d8a1f6c7690051 0x12b446b43ff803a 0x101e5148028880b 0xa220cc4ad0fb1)))) (q (q (q (w 0x7434e441d9142 0x10b6256884a8857 0x1b9221bc4ad0d45 0x12b45f3443d895a) (w 0x11262568c028883 0x237a228c4ad184d 0x1fa40144457895a 0x65e256819688b3)) (q (w 0xa2008c0110051 0x742bf445b92c6 0x1186299802888bb 0x1432231c01d16f9) (w 0x7419b4465803a 0x11ae2568b62866f 0xa2248c4ad0939 0x12b415344938fae))) (q (q (w 0xc1e1838028854f 0xa221dc43b0051 0x12b40c044978bde 0x74256841e8303) (w 0x12764e18028883f 0xa2172c2e50051 0x742944427884e 0x105e2568416893f)) (q (w 0xa202ec05d0051 0x12b43ee43cd879a 0x7409444a1803a 0x594014401d895a) (w 0x59625681aa8253 0xa20d2c1a50051 0x4ec61b402985d2 0x5f60be86b28357))))) (q (q (q (q (w 0xc2a174c4e501a9 0x9bc1fe44ad80fa 0x12be615867884df 0x352258c6e701a9) (w 0x7bc32444b584de 0x9120f7c35304a6 0x91612d83e10ec2 0x3521a9c4e901a9)) (q (w 0x51c4f843e19602 0x7bc07f81010ec2 0x2b1c24f41479022 0x5341cd857113ca) (w 0x51c0a7879d078a 0x204407f810102a2 0x11ec06a41ef8d76 0x51c25ec26f093f))) (q (q (w 0x16f44088c5d0bbe 0x15c20a3c73f1022 0x13a412d873f15ee 0x51e408814709da) (w 0x20440a3873f0e4d 0x51e0f78743007e 0x192a0f7ca8d01a9 0x12fe24486f91502)) (q (w 0x158a260c3190659 0x1f43f98c5d009e 0x184423d861a809f 0x4243e28756898f) (w 0x9bc244827b0366 0x1e7a265c15b09d2 0x49c14d80c71676 0x56c03881470996)))) (q (q (q (w 0x132e03884890fee 0x1acc0a3827303dd 0x8342db8477028e 0x8342d58757018e) (w 0x1d5c06382730996 0x31c3d085a483df 0x49c274826f017a 0x132c21a820d02b6)) (q (w 0x51c139848900e2 0x28d402581ee89a3 0x1114104815b0362 0x169403884d103b2) (w 0x122410682130b42 0x31c06580bd0ab2 0x13a40a386b504e6 0x132c4ef86fc8363))) (q (q (w 0x32c05e85590362 0x4fa0d8c14704e6 0xd6430a413f893e 0x18ba0f7c61b0c22) (w 0xa9406a435986b2 0x13461ec83368997 0xd4a26ccadd0cd1 0x9c26c82ef0a12)) (q (w 0x136e2fe85190c2a 0x2b4a26fc6b901a9 0x4ec0b7446d88da 0x26fc23685be82df) (w 0x17d40ec849088db 0x154c06a4491977e 0x281421c44f5856e 0x168c2c3843997da)))))) (q (q (q (q (q (w 0x14362df812f0266 0x35228bc72b1409 0x4e44fa851b93b2 0x9c28485170b46) (w 0xa140b585190be6 0x1c9a290c2650506 0x161c2128b7311b6 0x2be428d45238272)) (q (w 0x168c28589ef032e 0x17cc01382ef0a12 0x148228dc2650a32 0x146c291803d09ce) (w 0x14642868265050a 0x2c0c16a450d85de 0x16fc16acb73160e 0x4f40b781350b0e))) (q (q (w 0x14361fd850d0bea 0x17f21b0c3610c15 0x121c247451b88ba 0xc3e08e830f0622) (w 0xb9a188c3e312d1 0xc7416e448f87b2 0xe5453682e68a43 0x168c1d485ff025e)) (q (w 0x17f2291c5bf0762 0x65c15b855308ca 0x65c1af44658a46 0x146a291c5f30302) (w 0x11940cd82b70aa6 0x146e151858688cb 0x22da293c74109e9 0xd82294c29705da)))) (q (q (q (w 0x17f415b85530766 0x2f406682d286c3 0x11942fe89b3101e 0x10441b08529072a) (w 0xf9c2938465103e 0xae2169c46b08ca 0x274381436186ea 0xaf416486eb0716)) (q (w 0x5040ed870f07be 0x4bc2ff409d818e 0xaf647b870f0b7e 0x16fc1c5c26516a9) (w 0x4e409785f50b0e 0x2f5406a43b38276 0x1ff435f81630823 0x161c48783410aa6))) (q (q (w 0x16fc096812b0bea 0xaf41d985ff07ce 0xca15ec2b70b46 0x1cdc2fe8bd501e6) (w 0x10e42c381330bfe 0xaf41e981630be6 0x4c428d85fe8067 0xcc2fa43b3826a)) (q (w 0x217a019c2bd0766 0xaf409e85f50a2e 0xcc2df83e70bfe 0x216415687268a2f) (w 0xc406383af178e 0x21740578726855b 0x2dcc58143af90b2 0x21721d7c8f7075e))))) (q (q (q (q (w 0xebc4d680c50216 0x6d4305410b91ee 0x2f540858553077e 0xf9c2ff82b7047e) (w 0x161c47b82ad0336 0xaf401985bf0a2e 0xecc21c85f48067 0xd42085c2d50b7e)) (q (w 0x1e5c16d809708ca 0xcc2df812f0bfe 0x11ba0dac10b0b46 0x7dc29c811b05e6) (w 0xa144838afd03f2 0x7de1328bed10be 0x25c3cb82d306a1 0x17d409d85ff03b6))) (q (q (w 0x42c2d1803303ee 0x38c1bb4097836a 0x2ac10084fb03f2 0xbba071c265081e) (w 0x281423687110572 0x4142d1850b13de 0xa54148816b04ca 0x4e407185fe820b)) (q (w 0x25c2c38033020a 0x38e132828510be 0x207c20786c90155 0x143438840ab84ca) (w 0x17fc09c85a3140a 0x217c14280e30156 0x25c2c3803304ca 0x154c3a084108157)))) (q (q (q (w 0x17fc2d181db047e 0x2ac2fa813d026e 0x2ae04b8587056e 0xbbc3888c29137d) (w 0x17d4207846517ae 0x4cc09885a30bfe 0x161c05585bf0256 0x242019c033012e)) (q (w 0x214356409781ca 0x104c08782c90072 0x2ae32b83bd0442 0x352071c1f5044d) (w 0xbd413e40e59292 0x28fa082c23f17aa 0x154c207410b8aa6 0xc5c184410b8216))) (q (q (w 0x12624383890092 0x1b3c1d3832709f1 0x1b040cb89b10092 0x12608581050d7e) (w 0x41627c811d0a51 0x1afc06689b30249 0xe9c4898393020a 0x1e8a082c6bf0742)) (q (w 0x13e4093831900be 0x12408288b30bfa 0x41635f83a70aa6 0x41414c855305f9) (w 0x12602485f905ae 0x17c085c9b30241 0x181402485fc8243 0x41415a83850242)))))))) (q (q (q (q (q (q (q (w 0x392024c6bf0d82 0x1260248553056e 0xbb406d80f90821 0x1d041dd83e509f2) (w 0x76c2a980491082 0xbac19f4049856e 0x12424c87fb0282 0xb4c0ed404983b6)) (q (w 0x28fc20740498092 0x315c1ec80ec81b7 0x3b65a980d481cb 0x131a082c343126d) (w 0x74406a8c570862 0x3bc00b80390396 0x9bc235819b01d6 0x5e0a98157044e))) (q (q (w 0x5c26781a713bd 0x6ec48540178336 0x9a44ac403988d2 0xe42ad8349080a) (w 0x11a400b80398526 0x5e0bd877b054a 0x29e201cc4690071 0x2b4c101833d0396)) (q (w 0x54c0ab82b9052e 0x1752090c77b08d2 0x80a0b5c63507ea 0x131456981b5939a) (w 0xe4090837306ea 0x5ec3bd8469002e 0x7d626289cc802f 0x2734034806d0311)))) (q (q (q (w 0x80c0e58a0909fa 0x1dec234815315a6 0xe400b84c902f6 0xb6429c401782f6) (w 0x9a416582c5080a 0x55c19a846915a6 0x12ac0c684048073 0xc4414b82cb05b2)) (q (w 0x626234814106d6 0x80a0fbc75b0781 0x3f20fac77b03ea 0xd144208c550b06) (w 0x7dc14a81f50666 0x63425283f701aa 0x62428985390ab6 0x55c00b83350072))) (q (q (w 0x9bc23582a508d2 0x96420c40178ef6 0x11a400b80fd82ae 0x62617789aa802f) (w 0xf8c14b4017802e 0x7de096827483eb 0x5d4413803114f1 0x18aa018c18d02a6)) (q (w 0x111c554839f025a 0xda447a417583ca 0x3ae063869b01d6 0x2092100c5e506bd) (w 0xcf40b5817501d6 0x9a423482030062 0x54c0ab8263044e 0x20400b40318102))))) (q (q (q (q (w 0x14dc241801081d7 0xd520bac2ef04e2 0x89e1f488f71212 0x89c29c83610235) (w 0x72c0c782030072 0x5d4202855b02ae 0x664029422788d2 0x55c47a80cb029e)) (q (w 0xe3c275805382a6 0xcd41b3843d0892 0xe320ccc1570a72 0xd94101838f00a6) (w 0x4840cc83e90772 0x110448583210586 0x5d4202855b044e 0xc4075877b08d2))) (q (q (w 0x22540a74017802e 0x5c27e87b28063 0xd8c08a40538ef6 0x80c05780f50232) (w 0x5c3d9820b00a6 0x29cc3d940538ef6 0x14c01880170ef6 0x304045814e8063)) (q (w 0x5c3d98031018a 0x1dec3d982370ef6 0x13f41014031802e 0x1ecc134823700a7) (w 0x5e018801704c6 0x18342e081350c2d 0x9a44e381b48063 0x7aa045c017030e)))) (q (q (q (w 0x5c045809b8136 0x101c23584b48117 0x72c0e88a010dce 0x5c4e3808b0406) (w 0x412075c469054a 0x23dc0644105889e 0x53a064c469020a 0x27dc08b80f714e6)) (q (w 0x16401b87ba820b 0x134c2ad8105031e 0x324234853910c2 0x105c1e4819a806f) (w 0x113c2038a010956 0x23d40cd40598992 0x1324259834b069e 0x23dc1db844f09fe))) (q (q (w 0x16240ec803707d6 0x11ac09e813b03ca 0x255c11f8469080e 0x3ac152808b0192) (w 0x16208ac017138e 0xedc22784ff0376 0x79402cc3eb11ee 0x45430681d90356)) (q (w 0xa9407580c9047e 0x11a40458407138e 0x63c5004117802e 0x14e42648491020a) (w 0x6ac30681e5022e 0x8fc2348407022a 0x271c04580eb0192 0x16401b4105802e)))))) (q (q (q (q (q (w 0x18ac30b814b03b2 0x3ac064823f020a 0x22c20389c7054a 0x5c04d801708d2) (w 0x13dc0dd8842802f 0x11a429c855b09a6 0xbd447484b0806f 0xa9443080370016)) (q (w 0x101c23589c704de 0x12c201bc26908d2 0x9a4234840708d6 0xa94474800b05ea) (w 0x1664e3826f08d2 0x135c47b8a590961 0x11ac01b80590282 0x11a44e3840704de))) (q (q (w 0xe401bc269054a 0x23dc48489028073 0x9a4202855b0586 0x277a02cc469006e) (w 0x224425a8c55041e 0x23c445d408b817a 0x183418f861b0c22 0x22e448826f0116)) (q (w 0x22440458c5701a9 0x22e137846b071a 0x3ec30b861309e5 0xd6c218831f0b4a) (w 0x13243bd80fd054a 0x9a402c8539006e 0x199204dc37908d2 0x18a410781db099a)))) (q (q (q (w 0xe43bd82a50136 0x9a402c85390992 0xa64045409b88d2 0xa9404d819b0712) (w 0x1dec2ad80fd002e 0xae41b38039080a 0x16429c803702ae 0x352045c46904d2)) (q (w 0x9b41378891046a 0xd9c045866f0c42 0x16429c84c90572 0x3f423582a502ae) (w 0xdc134877b08d2 0xe601b8a9d0072 0x127201bc0371539 0x186a01bc0370072))) (q (q (w 0xe62e7862f08c6 0x11ec07886df16f5 0x64202cc0d5045e 0x49406a847b00fa) (w 0x2a0a045c50904de 0x8cc0bb81bb0e8e 0xa9402c808b01e2 0x146401c850904de)) (q (w 0x76400b80370ef6 0x1663bd821305de 0x1dec13782a503dd 0xc52045c51900b2) (w 0x2af442d409b887e 0x164310808b092a 0x16628c8037002e 0x5c23484c1094d))))) (q (q (q (q (w 0x185c01b8abd0ab6 0x6ec28c8059046e 0x11ec0c8827680b3 0x10aa045c26f096a) (w 0x22a064c62918aa 0x5c15280c9027e 0x14243bd826f006e 0x5fc278405980b2)) (q (w 0x6ec252805902b2 0xe202cc55b08d2 0xdc00b80590f52 0xd5a00bc5190ef6) (w 0x18bc30d803981e6 0x1dec01b86690b9e 0x14e201bc2ef0a32 0x12f400584f70282))) (q (q (w 0x14243bd82a50af6 0x12942538037002e 0x5e0dd855b08d2 0x199201bc03b0c51) (w 0x3cc337403b86da 0x5e00b89aa80b3 0x186202cc0590ba9 0x15c2045c02702c6)) (q (w 0x4d42e6845f0536 0x32631684950ce2 0x19c409d8c6b0b65 0x32613980c9092a) (w 0x2d0a075c46717b5 0xc6410284a9059e 0x19c4301801705ba 0x32423880eb0ff6)))) (q (q (q (w 0x11ec00583950dce 0x83430140fd8cfa 0x9ec35c89c70c5a 0x6cc37380c90aaa) (w 0x1ae44e3862d01fa 0x173413382308193 0x19c42338667128e 0x16cc1de83bf076e)) (q (w 0x6ec5a184d50192 0x18b41ca80fd037e 0x11ec35c89c70016 0xac07740c98cfa) (w 0x2c1420f402b8bba 0xa140e185b70352 0x185a077c1e504ca 0xa0c10589df1822))) (q (q (w 0x2fc0b1826516aa 0x5407780150066 0x34c4c040fd87ce 0x540d389df0722) (w 0x5407784cf0066 0x34e11f83e701fa 0x10945b988db0df1 0xf9c0f2862b0356)) (q (w 0x167437d40ef81a6 0x416511812701fb 0x41454588ef01f9 0x109416883eb07ce) (w 0x3f6069838b07d2 0x295c0208409005d 0x109442f80fd01ee 0x284207ec26501a6))))))) (q (q (q (q (q (q (w 0x236c37d41158196 0x4ec08bc29b084a 0x3f40f280ef0296 0x12e2069c3e701a6) (w 0x85431540ef8276 0xd62077c1e501de 0x1bc17040fd87fa 0x1b3c21680fd0c4a)) (q (w 0xd0437487fb057e 0x1c3c314812b0b16 0xf8c1ef85c30b4e 0x290a07ec0d301de) (w 0x46614f806d1476 0x1ba403682fb1485 0x160407782db059a 0xf7c1f180fd0e1e))) (q (q (w 0x46207ec0d301de 0xb6c37482cd0d9e 0xf8c1ef80d30e1e 0x172409585ae8233) (w 0x262c2c441218b22 0x4fe095801502c6 0x4fc0acc3c915fd 0xf8c07e83d30e1e)) (q (w 0x56209fc0d30242 0x14020acc70f07c6 0xa0c2ea852d0896 0xaa44ef820b0422) (w 0x2fc2e0802706a6 0x1c3c0ac801502c6 0x3f42358033027e 0x169209fc0d30232)))) (q (q (q (w 0x540b1834f0da6 0x48409f80610b3e 0x3f406983d30232 0x486065829e8233) (w 0x4fe0448171050d 0x10c1268beb039a 0x4842be8065024a 0x4860978bed11b6)) (q (w 0x48400a8399096d 0x34c019812f0b92 0x262c332412181fa 0xf4c00a81630c2e) (w 0x4842e580fd02b3 0x31a20b8c0d30232 0x45442a812301e2 0x68414341758cca))) (q (q (w 0x194092804b0382 0x4840b888db02ea 0x48607e811907a6 0x58c2d2898b0b5d) (w 0x4842cf8113002a 0x3f4069811907a6 0x16c409585ca81fb 0x46407e8b390b26)) (q (w 0x5642e540d381a6 0x87410b85e681fb 0x2ccc3c28abe8233 0xa0c143826304be) (w 0x3f406381230232 0x8bc20040fd81a6 0x1e140738141061e 0xcba073c39501e2))))) (q (q (q (q (w 0x30459a807307b6 0xe540738123024a 0xb40b681cf021e 0x98c129825f166e) (w 0xf4c14182870492 0x80c07e803301a6 0x85c3968b36805b 0x80c07e802d043a)) (q (w 0x11cc589402d81a6 0x70c5358ba101aa 0x15245eb872d1852 0xb423580ab0066) (w 0xd1c53f40ab81a6 0x27a41248a6f173e 0x2f5c39680ab050a 0x2344069846b0066))) (q (q (w 0xf5a055c0d30e5a 0x2ec0a640e78202 0x3f61ef81f50daa 0x29f459f8131173d) (w 0x1d2c07380fc821f 0x43c01680d30a32 0x7c00e40e78156 0xdc4091401d8ab6)) (q (w 0x7462f401f8182 0x88c2ed816b0572 0x24740738705013a 0xeec36a8ae9006a) (w 0xf7c069810f03ea 0x2aca00ec0ab005a 0x2aca01ac15501c6 0x55401a8ad503f6)))) (q (q (q (w 0x7e40ff8ad4806b 0x2ba401a40e382aa 0xb2407480c501c6 0x2ac0fa83bb0daa) (w 0x34c016801d07be 0x136c580845c806b 0x543868ae9006a 0x7a4019826f013a)) (q (w 0xb2407480c501c6 0x7d41dd86d5058e 0xb400e83df0156 0x7c0a7401d81a6) (w 0x1405d401f82ae 0x1c40bf81a0806b 0xd400f879900d6 0xeec36a82c9123a))) (q (q (w 0x2ac00e815703ea 0x7601683df01a6 0x139c0cb892b0335 0x1c9a00fc46b09ea) (w 0x1194408829b084a 0x2704581810a805b 0xf0c16e829b14e6 0x11940198395005a)) (q (w 0xa5414882d30bfe 0x201437d401f803e 0x166a016c07100ee 0x11dc3034035817e) (w 0x1bec09e86f880d7 0xfbc2e8409d801e 0x7e420540ab8c3a 0x6fc0dd8b3d10fe)))))) (q (q (q (q (q (w 0x38e05b81e68177 0x3172073c4890565 0xeac47a40e988be 0x83c1cb80ac81fb) (w 0xbd403184de815b 0x43e17885fa8217 0x46629a87830825 0x28ec1ae829505bd)) (q (w 0x4c614a835c8243 0x42a090c0a30241 0x48401f88c71152 0xe0c1c3835505de) (w 0x13b42b8410b8242 0x25aa0a7c4430e4e 0x42c0a7807380e6 0x4841c180cd0146))) (q (q (w 0x42c14a80d88217 0x4c403982de81b3 0x1ce05180d9018e 0xa641c383810335) (w 0x1af206cc34b017a 0x2a6418d80d900ba 0x22cc05183870336 0x1aa2039c0730a82)) (q (w 0x17ca051c385074a 0x4206cc5fd0856 0x874377410b85a2 0x121439586ae8243) (w 0xa440e4837c8263 0x53c3db80ec829f 0x1fb449789e91666 0xa542ff82a5004e)))) (q (q (q (w 0x1e9c35740ed8386 0x1de40a7c7ed050e 0x3b41144159890a 0x1f4036857b0f76) (w 0x2ccc3e481951772 0x1e9c24287ed050a 0x70c6168617090a 0x352076c1c3050e)) (q (w 0x9c3398473185a 0x58c07686750c2e 0x5ae244827081db 0x3b42ff84e90806) (w 0x5b6288863a81db 0x18f20b8c4810e9d 0x271c199864506f6 0xa34144807d0106))) (q (q (w 0x3012041c2a50386 0x13a0bac89100e6 0x18e4027c4ad0196 0x20e0e1823d0106) (w 0xa94041849f0c6d 0x5c43078247004e 0x11ec12384ca8107 0x11ec04184b482e3)) (q (w 0x5de0b68637054a 0x257c0bfc92b02e9 0x138c27786450c72 0x5dc03e88e48323) (w 0x6460bb81910f86 0xccc0a583cf0b51 0xfe40d981c5018e 0xabc3f2804f095a))))) (q (q (q (q (w 0x20c31181910c72 0x27bc098404f82ee 0x1902041c1c31852 0x9c0b8404f809e) (w 0x4c6320879d0c1e 0x5c03d815d000d 0x11ac0ef82bb0796 0x18dc03a84850482)) (q (w 0x13b406a804f0262 0x13c31f864108f2 0x352003c13100c6 0x4c40318007048e) (w 0x18fc320847909da 0x5b43204007809e 0x18e28a80d4809f 0x1ee01380a10c1d))) (q (q (w 0x190c06a84730c81 0x1e027807b000e 0x1c27685470c7d 0x13e0df81ae800f) (w 0x17da03dc19d0819 0x57c0274007800e 0xa9c313404f8912 0x52e41886ce8263)) (q (w 0x1fb4143822d14d5 0x57605081c30ef6 0x97c0b6c1bd14d5 0x5c640e8283050e) (w 0x15320bbc0a100fe 0x6dc0b6419195ae 0x7743968a6a82db 0x8a20cac16302da)))) (q (q (q (w 0x54e0a9881d0bb6 0x2fc145805b0115 0x29ac4f485a515ae 0x66c0b6819502a6) (w 0x9c0bb81630be6 0x153a0a9c7ed00b7 0xb0c04a852b033e 0xa2c04581530912)) (q (w 0x66c2f985a5017e 0x9c0bb816315ae 0x2560b1817102ba 0x5c20a9c5db02e1) (w 0x16c0a980950432 0x6440cd405b82c6 0x16942f9817100fe 0x2bdc045802702a6))) (q (q (w 0x9e050805b05de 0x9c10c821f14d5 0x152c050872d02e2 0x1b9c02dc0d5004f) (w 0x22e1ca809a80ff 0xcba04ac1c10c61 0x1ae402d409b8632 0x13a41d8845a8143)) (q (w 0x2c0402d40d58a92 0x1c34207874102a7 0x2ffc1e986ab0cea 0x1d2407a8005078a) (w 0x3f4135865e82bb 0xf145ff80a71602 0x9c3038749000a 0x21542cc416d8e1a))))))))) (q (q (q (q (q (q (q (q (w 0x5c633a85d10266 0xcb418c80931001 0x141e2861d0cd6 0x30407a81710ba2) (w 0x1d240ae816d0cea 0x2ffc27783e08127 0x2ffc1f0415d804e 0x57432f80d5004e)) (q (w 0x181c3a48005078a 0x117c58040938126 0x576106846281ab 0xf1c01380630cd5) (w 0x1a32031c0d50c0e 0x24c2db8493112e 0x3fc28c82430492 0x128401380630c3a))) (q (q (w 0x18c20b6c02701aa 0x187407f816d0c92 0x128415d416d80c6 0x354004800502da) (w 0x35601380630c3a 0x35409681630c61 0x18c30e80930b6e 0x13bc30340938ba2)) (q (w 0x18c30e873f0cbe 0x35411f809281ab 0x9aa031c0630c3a 0x9c20f4093804e) (w 0x4b6177830481ab 0x9ea0b6c3eb0de5 0x9c1044171804e 0x64601383f282ef)))) (q (q (q (w 0x20cac02707fd 0x1c1804001800e 0x67601382a08333 0x81a0cfc0270941) (w 0x9c0564007800e 0x68601382e8815b 0x5ba013c02706a5 0xbbc21d416f87f6)) (q (w 0x42e0858a98834f 0xc8a0d0c4790341 0x13bc0bb41a989c2 0x55e0ab827882ef) (w 0x1ea056c4e10159 0x121c171407b890e 0xbe004802e8357 0x16a0dac47300b5))) (q (q (w 0x2cac02d41b7977e 0x6f6359805a8377 0x16ca0b8c1b302e1 0xb020e5c5950272) (w 0x3a0e8c265138e 0x1f42c641df849e 0x291462e41e980da 0x163422f873303d7)) (q (w 0x1fb459f41ef83d2 0x16640af81c30ef2 0x7bc23e84770396 0x3441fd8c451672) (w 0x5e409241cb8272 0xbd43f68c6700d2 0x1a60368471035a 0x5e617a813b18a9))))) (q (q (q (q (w 0x59c0af89210cfd 0x1abc3bc852482bf 0x11c4034817902be 0x11dc23e81cb0276) (w 0x2560e2809480d3 0x11dc04a80690b9d 0x72c09d812f08f6 0x21540108c5c80d3)) (q (w 0x2fcc22f845302bf 0x4ec09780d10b86 0x117c399815e82f3 0x47c086890682bf) (w 0x6401086910112 0x57c0e0806d02c2 0x59c44e82288033 0x640dc82870fda))) (q (q (w 0x6603684710382 0x1ccc4a084bf1899 0x5e400c862508be 0x4ec06881cb00d2) (w 0x25423989348033 0x11c403681af0382 0x1b7c07c8a1e80d3 0x4e423881e90b1a)) (q (w 0x4ec00c80691672 0x165a044c0d107f6 0x64034808908f6 0x4ec09c80d107f6) (w 0x3e40108c3e8033 0x117c36f812718ba 0x2c42034c73300fa 0x13c0e187790fda)))) (q (q (q (w 0x11f423b85b30b6e 0x20c58040898b56 0x11dc2bb40898112 0x1dc5b780958bbe) (w 0x1f9c041c08300e2 0x1a600c80690112 0x226130825d167d 0x165c23d81e90899)) (q (w 0x158c2e240d188e2 0x34409985cf08f6 0x2cdc0e48285030e 0x1a459c8121042e) (w 0x11cc2cb40d18936 0x174208fc0d10b32 0x47c099813b8a5e 0x3a2034c06901a2))) (q (q (w 0x3a068c73318d6 0x80c14d8a7316de 0xfec034801903ca 0x47e539850481d3) (w 0x1be20afc2030536 0x57c06280c10536 0x79410180e9027a 0x31600c83fb00d2)) (q (w 0x16a074c2010df9 0x1ef4119415f9642 0x6402d41618bd2 0x1c8c12985c082cf) (w 0x442e481a70a2a 0x4bc00c85d5033a 0x42c15841798066 0x35c213828107a2)))))) (q (q (q (q (q (w 0x217c2b5826506ee 0x67c1778179084a 0x42e01985490032 0x1724620842b0b81) (w 0x2ce403788db024a 0xcc2a4812f0032 0x236c07441798216 0x3a639984251282)) (q (w 0x61e007859d0f71 0x64212873301d2 0x5e401985490272 0x9c09640e98216) (w 0x215403980cb01ae 0x61a039c22b0d66 0x42e59c84250e66 0x49462086ff0b81))) (q (q (w 0x42c03788db00e6 0x4bc09c80190066 0x108c5f5406f81d2 0x1ce5f785c117ba) (w 0x2c5453f80f904a1 0x1cc4bc84251162 0x1ce0748bef025e 0xc1a085c4e9033d)) (q (w 0x22c40b3897909d2 0x8ac3598bef0066 0x59a096c0e900e6 0x1ce039822b0d66) (w 0x32c093805f0bd5 0x5e60e08c0c8197 0x15f403281250086 0x17442e782d70196)))) (q (q (q (w 0x2fcc2e48073054a 0xcc46d8bef025a 0x1ce03780e9025e 0x32e0938a570b39) (w 0xf343bc81cf0815 0x165c16b82f90b32 0x25e427485750b22 0xe8c08e838c825b)) (q (w 0x63c0ab8bf9062e 0x25e40448b3f050a 0x7440ee4089884a 0x640cf80110112) (w 0x1634065805f025a 0x3a40398b3900de 0x2ce200cc0330272 0xca02fc3fb0226))) (q (q (w 0x17c11280690216 0x11401740698032 0x21bc58881df04c2 0x89406584250fe2) (w 0x1be00c805f12f2 0x1ce399807903bd 0x48c141810d02d9 0x10bc0ef859d11c2)) (q (w 0xe8c49580b9115e 0x1a4008897900de 0x89421280cb00e6 0xdda037c01900be) (w 0x1e642f82ef07a2 0x1a4039801100de 0x17c21282250196 0x1842d840198032))))) (q (q (q (q (w 0x4543dc86fa80bf 0xba034c4250e66 0x49408a80410812 0xbe132885f0246) (w 0x70c160801100f1 0x1a4132828508ae 0x109407b86fb020a 0x640178019022e)) (q (w 0x164c0aa8178805f 0x6402f85cb0256 0xa145a5828280d3 0x10c46d806917da) (w 0x4ac2c98065024a 0x6402f802f0b96 0x71c12f8b3280d3 0x4fc606406f839a))) (q (q (w 0x494021806900de 0x4ac2c988db00ca 0x6402f802f0b96 0x1a408a829e80d3) (w 0xbc2e5812b0b26 0x52a00cc01900be 0x16a017c2db0ffa 0x244c45b405f8a92)) (q (w 0x13a40dd40698742 0x103c069801080df 0x285c36f40738032 0x5d43f2808980fa) (w 0x62039c14700e6 0x15240a940b98ea6 0x34e35981528197 0xcc1d48549028e)))) (q (q (q (w 0x1b3c05c83390e16 0x16a00cc01900e6 0x96c06b40738482 0xc0c06181290aba) (w 0x116418481750232 0xeac209840f0022 0xc2c05181748173 0x3c19583928147)) (q (w 0x31c36d8c6b061a 0x4cc1f5857c8187 0xe4c486832b0df6 0x114635830d0186) (w 0x2e413886dd0db6 0x30e0088019018e 0x3b40d188fd166d 0x30c38881a71852))) (q (q (w 0x1b6c17782710172 0x87455f40b98032 0x3604c800d13d2 0x40c03e808300b5) (w 0x1cb46148451001a 0xcc05c84e9028e 0x1b7436d8045018e 0x31c14f801917ae)) (q (w 0x4ac2e1400d8032 0x80a00cc5810b16 0x3407780c7053e 0x1faa04cc1170107) (w 0xa7c00680c702de 0x2660418b730132 0x3440884250139 0x3462280c7181e))))))) (q (q (q (q (q (q (w 0x26da041c0830132 0x36c20780110792 0x1b1c3fc40998d9e 0x18204ec0c701fa) (w 0x26404e80618032 0x266367840f001a 0xeac07b805500d1 0x15463686f880ab)) (q (w 0x109420a83ab00a2 0x156408800d07ca 0x341d5801900a1 0x14600680608033) (w 0x2bfa00cc0190825 0xdc200cc01900aa 0xeac36e86db010a 0x53409b80a51466))) (q (q (w 0x3437c800f02a2 0x78a006c4251022 0x262007c6dd0fea 0x295c020800f07ca) (w 0x6400680f70e66 0x40c05380fc801b 0x31c36d8123008a 0x36041800d00a2)) (q (w 0x3e0a289cd0129 0x36006802f0105 0x3200cc47900b5 0x514047400d828e) (w 0x2dcc52e80cd0e7e 0x14646d8c5c8083 0x440a8814d092d 0x524393854909d2)))) (q (q (q (w 0x1794028800f00b6 0x10446d842516e6 0x106621805a801f 0x95c028c1630d65) (w 0x48c0608c7a80ab 0x3dc07a85bc80c3 0x173c030cb0700c2 0x18bc49a8977026a)) (q (w 0x6c63b406987f6 0x193c0c886848037 0x2c4a041c331104a 0x1a412e826113d6) (w 0x85c0e0827e810b 0x21428380571626 0x6c06f405780d2 0xac5d4401b90aa))) (q (q (w 0x644327402b97f6 0x46c01581410036 0x74c05986850222 0x1545fd827f1626) (w 0x214283800d020e 0x25a00dc05700d2 0x1142de402b8282 0xac04d808d008e)) (q (w 0x15c088811b07a6 0x541108689072e 0x85c58981c7001a 0x1a404285070036) (w 0x38404180908057 0x2c4c0e3802b016a 0x41c02a801b042e 0x1a40428507001a))))) (q (q (q (q (w 0x2bc22a401b80ae 0x6e04280570036 0x15400d81670b69 0x16a00dc00d020e) (w 0x41c02a801b018a 0x114c327401b801a 0x41c02a86850322 0x1a40998597001a)) (q (w 0x10c06e801b0b9e 0x1a40328125024e 0x4bc2da81330b2e 0xa7a015c01b0b9e) (w 0x2c1c01585bd0182 0x4cc2cb812f0b6a 0x40a00dc01b0b9e 0xa7c0f981090182))) (q (q (w 0xae23887930382 0x19a421581630c35 0x1d2c2ab85bc8087 0xac0214047960e) (w 0x186c30283c700c2 0x5c589402b808e 0x1a14090860517ae 0x165c00d82dd064a)) (q (w 0x148432740438056 0x1fc40fe8b12808f 0x22202ac2830a06 0x16f202bc6e718d6) (w 0x15e4022c045014e 0x1b6c06388f50dba 0xa0c0c6805480c3 0x1a2402ac221125e)))) (q (q (q (w 0xe54030865d072e 0x10e115804300ae 0x23d436e886f0089 0x1a241cb865d0db6) (w 0x16a022c39500aa 0x10e11586b30086 0x1d2c2de8735008d 0x10c30d804514e6)) (q (w 0xae01585970036 0x41c3d283b100c1 0x16a015c02b18fe 0x394173404380a2) (w 0x10840b982aa808b 0x70c4e384a90eca 0xc940cc868508fe 0xf541328b550b2e))) (q (q (w 0x193c24586690cf6 0x10c00d82e70632 0x173a023c01b05ba 0x19a400d8047091e) (w 0xbd40228042808f 0x1d3c0ac801b008e 0xbdc34284850386 0x54a00dc01b008e)) (q (w 0x16d41cf8bc300a2 0x282021c01b0056 0xe7c5e1804302ea 0xfec00d839515c6) (w 0x6e028802b0b6a 0x122419d83c70c35 0x181400d84e918fe 0xae14c81a88037)))))) (q (q (q (q (q (w 0x2eca021c51d00b5 0x3540cd404580a2 0x98c1608284808f 0x15e056866a80ab) (w 0x66a030c98109b1 0x11d43014065902a 0x24c0cd40698c0e 0x5d404589448107)) (q (w 0xe540ba8612810b 0x22e0ba803c8113 0x16a046c395072e 0x6d4317408f93b2) (w 0x1ae03585f88123 0x1a32049c1950079 0x19ca04ac68908e6 0x181204bc669091a))) (q (q (w 0x16a00cc6030032 0x1acc0db40998d82 0x280423489be8137 0x2cf405d81e70436) (w 0x276222801f016e 0x6aa052c18100b5 0x19ca053c1750746 0x684301401b8036)) (q (w 0x1a6034805a815f 0x287a059c6b30141 0x1b7c03e845f03d6 0x2a406b40b58916) (w 0x2d2054c3ed08c2 0x122c36f84bb0096 0x5d414a83ac8097 0x1524277803d02fe)))) (q (q (q (w 0x2f5c06740b7821e 0x12c09385430fe6 0x1d0c0388109009a 0x11c405a80030012) (w 0xe35980b700b6 0x70c226804f148d 0x139c045400980fa 0x2f54047404d803e)) (q (w 0x1c620d80a8809f 0x9c2045cbbf0d82 0x13c0458487009a 0x665ea80188117) (w 0x2f5400d80af04e1 0x24001808b0906 0xe001808b0906 0x54a004c56f0025))) (q (q (w 0x4e23584e90006 0x6e23584e900fd 0x5c045c1c3029d 0x4c001801b0902) (w 0x217c10e80788027 0x1e635980ca8037 0x1c421480551589 0xbbc2ae80a905fe)) (q (w 0x154001807880ab 0x15240de40718026 0x229437389c700f3 0x4c001807105de) (w 0x1c64d780d88027 0xc4c4d0872d137d 0x7c0388bbf032e 0x26fa038c0030026))))) (q (q (q (q (w 0x1c445ce8b8f0036 0xf400885fd01a6 0xa402a860b0a3e 0x2bec30385f905de) (w 0x229404c401b8bfe 0x26bc5ea82ef138e 0xc00980710036 0x6e07385768007)) (q (w 0x1182014c29d0351 0x69202ac3ed0e5e 0xea4017840f02ca 0x43c0594071961a) (w 0x2a61d48192811f 0xc359849500fd 0x52047c08f021e 0x13bc0de4015801a))) (q (q (w 0xcc00140af802a 0x9c05840038026 0x2942009c08f00a2 0x2bc009405194ae) (w 0x9c05480828027 0xc03c86b30026 0x130c38680508027 0x2c04385807d016a)) (q (w 0x5da028c0030026 0x22a03cc0bd02b6 0x14400984710e5a 0x17f461785f88027) (w 0x119420783d30e0a 0x14630280490b7e 0x6600986c10031 0xc640cd86a10bf9)))) (q (q (q (w 0x1c244c685f900e2 0x181400c86030006 0x5ac00c89c70026 0xc00985f300a2) (w 0x58405e8b848007 0xc020401393be 0x1065b782028033 0x29cc08f80c10df1)) (q (w 0x162437f879280a3 0x133c018813d14e6 0xc600186170c1a 0x1c606d899f0931) (w 0x17a041c1b3079d 0x15c337408b8a1e 0x23e51d8c0e80af 0x175202bc0570cc9))) (q (q (w 0xd3c05583ef015a 0x15e0cd850f00ae 0x15c2e5803b06ad 0x14614d80508077) (w 0x1e4c51d809f0205 0x15e0068581053e 0x1663378059100d 0x2fc091880f0309)) (q (w 0x1832054c29b017a 0x62045c0030116 0x86c20540198a92 0x2ae1db8b3d12f6) (w 0x28659584e90141 0x13a400180910c61 0x2b433940919656 0x34404740ad88e6)))))))) (q (q (q (q (q (q (w 0x18c00d803b015f 0x2540ea8b2b015a 0x2c0416184370336 0x2fc030403b8142) (w 0x1860cd85b5109a 0x6c0ae808f0275 0x18423980630b6e 0x25421b803b0e1a)) (q (w 0x2c0404880a10586 0x29a01dc06f03aa 0xb0c580892d00fa 0x16d457184b680c3) (w 0xd3c580809701a2 0xfbc09d408f8336 0x18c00d80af03aa 0xd3c04784730cea))) (q (q (w 0x1224161855d09b6 0xec030819b1602 0x6e050806f03aa 0x1c426d80390275) (w 0x75401d801b0aba 0x284244806f1602 0x104622401b8122 0x287a016c06d005a)) (q (w 0x1f436f812700f2 0x1bc58081d503b2 0x284244801b002a 0x1540f881ec802b) (w 0x6e00a82ef07da 0xe635986b900bd 0xe400ac01502d5 0x6c00a841a8073)))) (q (q (q (w 0x287c3af40158072 0x1942e1401b80fa 0xe603e80510146 0x84c042828f0335) (w 0x315404686290072 0x18341528019189a 0x5424280030c6a 0x66001862b0586)) (q (w 0xbbc57b8c4d00b5 0x310c15280190073 0x4c200cc003002a 0x3ec38680370102) (w 0x66c14c84dc806f 0x3154042833307f2 0x84c2d3808b189a 0x5415282c3006e))) (q (q (w 0x6400186350c1a 0x310c00a82a50072 0x2cac02f40198006 0x66c2688614806f) (w 0x121406880a30b82 0x1f40188617002a 0xee0d884ac8073 0x12140c180830359)) (q (w 0x2bc55e4041802a 0x169401d804105ce 0x131c044807d0072 0x185c0188037183a) (w 0xb0c00c8015002e 0xac0cd40318c42 0x1c3401d83f90b4a 0xdc60e84c70666))))) (q (q (q (q (w 0x5400c86210062 0x764009402b8586 0x5a4373807d041e 0x5424280190027) (w 0xc601b802b1656 0x121400b87470eb9 0x64107802b002a 0xe600c820f02e2)) (q (w 0x3442ea84af00b1 0x2bc2ea40519656 0x84c2dd84630082 0x1f401d819b00a2) (w 0xc0188039046a 0xb0c00c8015002e 0x14a018c0370056 0x840a180cf0536))) (q (q (w 0x49c092809f143e 0xc018800d005a 0x4a006c015090a 0x4e5958015090a) (w 0x315c0cd80a91301 0x3ec0ed8081072a 0xa641ca80348043 0xfe403d85bb0336)) (q (w 0x8d4199870d0076 0x5401b80130072 0x3401582c30032 0xed400e89168027) (w 0x5ec01080570546 0x34009806700b6 0x121400c82a51656 0x62400a400d802a)))) (q (q (q (w 0x9c138400d801a 0x4e00a84850d66 0x135459d820b0699 0x1c7c21a840b02b6) (w 0x111424280170586 0x56c05e801a8033 0x1b9c60e8b3b13be 0x2c4a00dc47104e2)) (q (w 0xca40df84a3059e 0x16d41db846701d6 0x11e4005801b041a 0x313406486e708fa) (w 0x3400a80170006 0x1692005c01308e2 0x66c00c861707e2 0x78456184671256))) (q (q (w 0x21fc1a682bf0436 0x15b414c840b09aa 0x111400b82c30866 0x11c40b58015001a) (w 0x38a009c00b0026 0x111404387fb0156 0x5c00180130016 0x1a4005c00d002a)) (q (w 0x2c3608bd5001b 0x1acc5df800c8027 0x562458270801b 0x27640234017801a) (w 0x2c00b801f02ea 0x62c5514015802a 0xa641b740178916 0x2bc4d988a30ebe)))))) (q (q (q (q (q (w 0x17f41a783ef0b7e 0x5d401e804d0bfe 0x2c2f980e7003e 0x1ea00cc2c30096) (w 0x5400f80190666 0x122c138804b0016 0x275454c805c802b 0x5403580a48033)) (q (w 0x24003401b8016 0x1b742d1839d065a 0x2e7416b85bf1366 0xde400a85f90c02) (w 0x1e005801f1246 0x1c2df800f0471 0x139457b84db173a 0x18142fc801b177e))) (q (q (w 0x181c00a806b15f6 0x1ac30280930016 0x17fa003c0150016 0x13a003c0070016) (w 0x5ac36040098016 0xb92007c0070012 0x2bdc00a80110836 0x3e003800f05de)) (q (w 0x2f5402d816b1641 0x1c00a800b00d6 0x75c1f64007801e 0x16fc12586b3168e) (w 0xc2fa80070092 0x106c079800b0be6 0x17cc02485fd0b7e 0x4c00680070016)))) (q (q (q (w 0x240cb816a801b 0x594207400f801a 0xf2008c3a9161a 0x5400884e7005e) (w 0x3c00484e7007a 0xcc006816b000e 0xc04e40078016 0x148a001c0070016)) (q (w 0x2c4d740098016 0x26a004c009002a 0xc37380090006 0x1a001c009002a) (w 0x1182001c0030312 0x8ac00140078032 0x2e08080028013 0xa006c23b0005))) (q (q (w 0x3fc001400f81f2 0x4e3aa80028023 0xa004c0091549 0x1aec0014015955e) (w 0x6e1cd80028033 0xa00ec0750005 0x8fc001401f82c6 0x9e54780028043)) (q (w 0xa015c2450005 0x5f40034003828e 0x1d7a017c46b007e 0x5c0128023002a) (w 0x122c03e801d1146 0x9603f80158006 0xc6001846b0d6e 0x1420d800d0839))))) (q (q (q (q (w 0x1f400b80230ebe 0x122c25d88a30006 0x1601882ef003a 0x3600286e70131) (w 0xae2f082550055 0xf7418e85e30001 0x2c1c19b8b2907b2 0x3c005801b06fe)) (q (w 0xe5c0d482750056 0x2f445e7820f053a 0x34022894916f2 0x1401880030336) (w 0x1b9c00186b70086 0x9c0044001800a 0xb4077812514e6 0x6000801f0042))) (q (q (w 0x5a002c00302bd 0x743af88a30046 0x16a004c00300fa 0x2420d86e7005e) (w 0x260018b210002 0x360018b210049 0x34235841b000d 0xc00080090022)) (q (w 0x1e37380728003 0xc590846b0049 0xac01482748013 0x2f445bc8949041e) (w 0x66c0028bcf008a 0x5437380090006 0x1a841e98882800b 0x16f42ef857113fe)))) (q (w 0x66c0008a730026 0x4400580f10006 0xa453982748003 0x2f445bc801b1292) (w 0xc0cd800d179e 0x16002800b002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126457662890137),(1,215),(2,16644882464),(3,126457663078518),(6,1884282),(7,1286299),(10,1884367),(12,231),(18,15436038262),(23,16711958651),(34,1007680),(251,684614767687770141),(447,10469990428),(525,1884387),(879,1695898),(929,1261707),(1289,98416425255046),(1424,15436791927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456187 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x49403b8a13000d 0x2c8436f87430246 0x5400040078006 0x7dc1bf4001800e) (w 0x3c000800d008a 0x92000c005000e 0x2c84000841b005e 0x190006)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h80 h87 h91 h95 h97 h109 h111 h114 h117 h123 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2456187 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1352,(R Z2457 u176 176),(R Z4042 u91 91)⟩,⟨Z382,(R (R Z1654 u95 95) u128 128),(R u127 Z2837 127),Z4155⟩,⟨(R u79 Z658 79),Z1988,(R (R Z3119 u123 123) u128 128),(R u79 Z658 79)⟩,⟨(R u87 Z1063 87),(R Z2196 u171 171),Z3895,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1439,Z2594,Z4063⟩,⟨(R u65 Z446 65),Z1765,Z2904,(R u65 Z446 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2026,(R u126 Z3210 126),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u87 Z1162 87),Z2250,Z3921,(R u87 Z1162 87)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1495 u95 95),Z2652,(R Z4093 u117 117)⟩,⟨(R u79 Z539 79),(R u98 Z1828 98),(R Z2961 u123 123),(R u79 Z539 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,(R u63 Z3235 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u87 Z1216 87),Z2270,Z3945,(R u87 Z1216 87)⟩⟩,⟨⟨Z304,Z1540,Z2753,Z4121⟩,⟨Z605,Z1905,(R u63 Z3024 63),Z605⟩,⟨(R u87 Z962 87),(R (R Z2116 u97 97) u109 109),(R u63 Z3270 63),(R u87 Z962 87)⟩,⟨Z1280,Z2368,Z3996,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1367 u155 155),(R Z2461 u176 176),(R Z4047 u91 91)⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1663 1) 34),(R u127 (R u87 Z2850 87) 127),(R Z4160 u117 117)⟩,⟨Z703,Z1996,Z3124,Z703⟩,⟨(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3902,(R u82 Z1108 82)⟩⟩,⟨⟨Z159,(R Z1444 u91 91),Z2621,(R Z4069 u109 109)⟩,⟨(R u65 Z452 65),Z1779,(R Z2910 u128 128),(R u65 Z452 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2040,(R u126 Z3220 126),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R u87 Z1176 87) u95 95),Z2255,Z3926,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2680,(R Z4104 u109 109)⟩,⟨Z547,(R u98 Z1838 98),Z2965,Z547⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,(R u63 Z3239 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1223,Z2294,(R Z3951 u109 109),Z1223⟩⟩,⟨⟨(R u87 Z332 87),(R u126 Z1546 126),(R u126 Z2794 126),(R (R Z4128 u109 109) u117 117)⟩,⟨(R Z613 u80 80),(R u98 Z1942 98),(R u63 Z3031 63),(R Z613 u80 80)⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),(R u63 Z3274 63),(R u82 Z1000 82)⟩,⟨Z1286,(R u126 Z2374 126),Z4006,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1404,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4053⟩,⟨(R Z405 u80 80),(R u98 Z1735 98),(R Z2883 u184 184),(R Z405 u80 80)⟩,⟨(R Z718 u80 80),(R Z2006 u111 111),(R u63 Z3138 63),(R Z718 u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),(R Z3908 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨Z185,(R Z1471 u157 157),Z2639,Z4075⟩,⟨Z491,Z1790,(R Z2934 u185 185),Z491⟩,⟨Z791,Z2044,(R (R u126 Z3224 126) u128 128),Z791⟩,⟨(R (R u87 Z1181 87) u95 95),Z2259,Z3931,(R (R u87 Z1181 87) u95 95)⟩⟩,⟨⟨Z275,Z1529,Z2691,Z4110⟩,⟨Z565,Z1850,(R u126 Z2998 126),Z565⟩,⟨(R u82 Z903 82),Z2083,(R u63 Z3243 63),(R u82 Z903 82)⟩,⟨Z1227,(R Z2302 u173 173),Z3957,Z1227⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u63 Z1566 63),Z2806,Z4135⟩,⟨Z618,(R u98 Z1949 98),(R Z3093 u188 188),Z618⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3488,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2388 63),Z4014,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1433,Z2499,Z4059⟩,⟨(R u65 Z437 65),Z1746,Z2891,(R u65 Z437 65)⟩,⟨Z722,Z2011,(R u127 (R u126 Z3154 126) 127),Z722⟩,⟨Z1126,Z2230,Z3914,Z1126⟩⟩,⟨⟨(R Z190 u66 66),Z1482,(R Z2644 u123 123),Z4081⟩,⟨(R Z509 u66 66),(R Z1795 u97 97),Z2948,(R Z509 u66 66)⟩,⟨Z795,Z2051,(R (R u126 Z3229 126) u128 128),Z795⟩,⟨(R u87 Z1211 87),Z2266,Z3937,(R u87 Z1211 87)⟩⟩,⟨⟨Z293,(R u126 Z1535 126),(R Z2697 u114 114),Z4115⟩,⟨Z594,Z1867,(R u126 Z3010 126),Z594⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2106,(R (R u63 Z3247 63) u191 191),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1248,Z2333,(R Z3984 u91 91),Z1248⟩⟩,⟨⟨(R u79 Z344 79),(R Z1630 u160 160),(R u63 Z2817 63),Z4139⟩,⟨(R u79 Z647 79),(R Z1982 u167 167),Z3112,(R u79 Z647 79)⟩,⟨Z1032,Z2170,Z3706,Z1032⟩,⟨(R u82 Z1329 82),(R u63 Z2399 63),(R Z4038 u91 91),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1363 u155 155),(R Z2458 u176 176),(R Z4044 u91 91)⟩,⟨Z385,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 Z2840 127),Z4156⟩,⟨(R Z669 u109 109),Z1990,(R (R Z3120 u123 123) u128 128),(R Z669 u109 109)⟩,⟨(R Z1074 u117 117),Z2200,Z3896,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1440,(R Z2615 u179 179),Z4065⟩,⟨(R u65 Z447 65),Z1770,(R Z2906 u128 128),(R u65 Z447 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2029,(R u126 Z3211 126),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1165 87),Z2252,(R Z3923 u91 91),(R u87 Z1165 87)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1496 u95 95),Z2665,Z4095⟩,⟨Z542,(R u98 Z1829 98),(R Z2962 u123 123),Z542⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,(R u63 Z3236 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u87 Z1217 87),Z2271,Z3946,(R u87 Z1217 87)⟩⟩,⟨⟨Z307,(R u126 Z1541 126),Z2757,Z4122⟩,⟨Z607,(R u98 Z1932 98),(R u63 Z3025 63),Z607⟩,⟨(R Z967 u91 91),(R u98 Z2145 98),(R u63 Z3271 63),(R Z967 u91 91)⟩,⟨(R Z1282 u91 91),(R u126 Z2369 126),(R Z3997 u109 109),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1394,Z2472,(R Z4048 u91 91)⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1666 1) 34),(R u127 (R u87 Z2852 87) 127),Z4162⟩,⟨Z704,Z1997,(R u63 Z3135 63),Z704⟩,⟨(R u82 Z1109 82),(R Z2218 u111 111),Z3903,(R u82 Z1109 82)⟩⟩,⟨⟨Z172,Z1447,Z2623,Z4070⟩,⟨Z460,Z1780,(R Z2911 u128 128),Z460⟩,⟨Z788,Z2041,(R u126 Z3221 126),Z788⟩,⟨(R (R u87 Z1177 87) u95 95),Z2256,Z3928,(R (R u87 Z1177 87) u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1503,Z2681,Z4105⟩,⟨(R u79 Z551 79),(R u98 Z1839 98),(R u126 Z2992 126),(R u79 Z551 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,(R u63 Z3240 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1224,(R Z2297 u173 173),Z3952,Z1224⟩⟩,⟨⟨Z333,Z1547,Z2795,(R Z4129 u109 109)⟩,⟨(R Z614 u80 80),(R u98 Z1943 98),(R u63 Z3035 63),(R Z614 u80 80)⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3317,(R u82 Z1007 82)⟩,⟨(R Z1287 u91 91),(R u126 Z2375 126),(R Z4008 u117 117),(R Z1287 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1413,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4054⟩,⟨Z406,(R u98 Z1736 98),(R Z2884 u184 184),Z406⟩,⟨(R Z719 u80 80),(R Z2008 u111 111),(R u63 Z3139 63),(R Z719 u80 80)⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3909,(R u82 Z1119 82)⟩⟩,⟨⟨Z186,(R Z1473 u157 157),(R Z2641 u123 123),Z4076⟩,⟨Z497,Z1791,(R Z2935 u185 185),Z497⟩,⟨Z792,Z2045,(R (R u126 Z3225 126) u128 128),Z792⟩,⟨Z1182,Z2261,Z3934,Z1182⟩⟩,⟨⟨Z276,(R u126 Z1530 126),Z2693,Z4111⟩,⟨Z584,Z1852,(R u126 Z3003 126),Z584⟩,⟨(R u82 Z906 82),Z2089,(R u63 Z3244 63),(R u82 Z906 82)⟩,⟨Z1228,Z2329,Z3958,Z1228⟩⟩,⟨⟨(R u79 Z341 79),Z1606,(R u63 Z2808 63),(R Z4136 u117 117)⟩,⟨Z628,(R u98 Z1950 98),(R Z3094 u188 188),Z628⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3613,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2390 63),(R Z4034 u91 91),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1436,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z4060 u117 117)⟩,⟨(R u65 Z440 65),Z1751,Z2897,(R u65 Z440 65)⟩,⟨(R Z723 u80 80),Z2019,(R u127 Z3163 127),(R Z723 u80 80)⟩,⟨(R u87 Z1158 87),Z2233,Z3915,(R u87 Z1158 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1490,(R Z2645 u123 123),(R Z4083 u109 109)⟩,⟨(R Z510 u66 66),(R Z1796 u97 97),Z2958,(R Z510 u66 66)⟩,⟨Z796,Z2052,(R u63 Z3232 63),Z796⟩,⟨(R u87 Z1212 87),Z2267,Z3938,(R u87 Z1212 87)⟩⟩,⟨⟨(R Z296 u66 66),(R u126 Z1536 126),(R Z2699 u114 114),Z4118⟩,⟨Z595,Z1882,(R Z3015 u114 114),Z595⟩,⟨Z917,(R (R Z2111 u97 97) u109 109),(R u127 Z3254 127),Z917⟩,⟨Z1254,Z2336,Z3986,Z1254⟩⟩,⟨⟨(R u87 Z345 87),(R Z1631 u160 160),(R u63 Z2820 63),(R Z4143 u117 117)⟩,⟨Z650,(R Z1983 u167 167),Z3113,Z650⟩,⟨Z1043,(R Z2191 u171 171),Z3810,Z1043⟩,⟨(R u82 Z1331 82),Z2435,(R Z4039 u91 91),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1364 u155 155),(R Z2459 u176 176),(R (R Z4045 u91 91) u117 117)⟩,⟨Z386,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u87 Z2841 87) 127),(R Z4158 u117 117)⟩,⟨Z671,Z1991,(R (R Z3122 u123 123) u128 128),Z671⟩,⟨(R u82 Z1103 82),Z2205,Z3899,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1441 u91 91),(R Z2616 u179 179),Z4067⟩,⟨(R u65 Z449 65),Z1777,(R Z2907 u128 128),(R u65 Z449 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2031,(R u126 Z3212 126),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1167 87),Z2253,Z3924,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1497 u95 95),Z2678,Z4099⟩,⟨(R u79 Z543 79),(R u98 Z1836 98),Z2963,(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2057,(R u63 Z3237 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u87 Z1218 87),Z2273,Z3949,(R u87 Z1218 87)⟩⟩,⟨⟨(R u79 Z328 79),(R u126 Z1542 126),(R Z2779 u62 62),(R Z4124 u109 109)⟩,⟨Z611,(R u98 Z1936 98),(R u63 Z3029 63),Z611⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),(R u63 Z3272 63),(R u82 Z997 82)⟩,⟨(R Z1283 u91 91),Z2370,(R Z3998 u109 109),(R Z1283 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,(R (R Z2482 u111 111) u128 128),Z4050⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1668 1) 34),Z2859,Z4163⟩,⟨Z705,Z2003,(R u63 Z3136 63),Z705⟩,⟨(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3906,(R u82 Z1113 82)⟩⟩,⟨⟨Z175,(R Z1469 u157 157),Z2630,Z4073⟩,⟨Z472,Z1781,Z2912,Z472⟩,⟨Z789,Z2042,(R u126 Z3222 126),Z789⟩,⟨(R (R u87 Z1179 87) u95 95),Z2257,Z3929,(R (R u87 Z1179 87) u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1527,Z2682,Z4108⟩,⟨(R u79 Z556 79),(R u98 Z1840 98),Z2995,(R u79 Z556 79)⟩,⟨(R u82 Z901 82),Z2065,(R u63 Z3241 63),(R u82 Z901 82)⟩,⟨Z1225,(R Z2299 u173 173),Z3955,Z1225⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u63 Z1557 63),(R u126 Z2799 126),(R Z4130 u109 109)⟩,⟨(R Z616 u80 80),(R u98 Z1944 98),(R u63 Z3036 63),(R Z616 u80 80)⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3318,(R u82 Z1008 82)⟩,⟨Z1288,(R Z2377 u109 109),Z4010,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1414,(R (R Z2487 u80 80) u128 128),(R Z4055 u109 109)⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),Z2888,(R u1 Z421 1)⟩,⟨(R Z720 u80 80),(R Z2009 u111 111),(R u63 Z3140 63),(R Z720 u80 80)⟩,⟨(R u82 Z1120 82),Z2223,Z3912,(R u82 Z1120 82)⟩⟩,⟨⟨Z187,Z1479,(R Z2642 u123 123),Z4077⟩,⟨Z498,Z1792,(R Z2938 u185 185),Z498⟩,⟨Z793,Z2046,(R (R u126 Z3226 126) u128 128),Z793⟩,⟨Z1202,Z2262,(R Z3935 u117 117),Z1202⟩⟩,⟨⟨Z282,Z1532,(R Z2695 u114 114),Z4112⟩,⟨(R Z588 u140 140),Z1854,(R u126 Z3004 126),(R Z588 u140 140)⟩,⟨(R u82 Z907 82),Z2093,(R u63 Z3245 63),(R u82 Z907 82)⟩,⟨Z1234,Z2330,Z3959,Z1234⟩⟩,⟨⟨(R u87 Z342 87),(R Z1627 u160 160),(R u63 Z2811 63),Z4137⟩,⟨(R u79 Z645 79),Z1958,(R Z3096 u188 188),(R u79 Z645 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3632,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2394 63),(R Z4035 u91 91),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1437,(R (R (R Z2539 u97 97) u114 114) u117 117),Z4061⟩,⟨(R u65 Z441 65),Z1763,Z2898,(R u65 Z441 65)⟩,⟨(R u79 Z761 79),Z2020,(R u126 Z3208 126),(R u79 Z761 79)⟩,⟨(R u87 Z1159 87),Z2241,Z3916,(R u87 Z1159 87)⟩⟩,⟨⟨Z194,Z1493,(R Z2646 u123 123),Z4085⟩,⟨Z512,(R u98 Z1826 98),(R Z2959 u123 123),Z512⟩,⟨Z797,Z2053,(R u63 Z3233 63),Z797⟩,⟨(R u87 Z1213 87),Z2268,Z3942,(R u87 Z1213 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1538,(R Z2721 u181 181),(R Z4119 u117 117)⟩,⟨Z599,(R (R (R Z1899 u97 97) u109 109) u117 117),(R u63 Z3019 63),Z599⟩,⟨(R u87 Z949 87),(R (R Z2112 u97 97) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u87 Z949 87)⟩,⟨Z1267,Z2342,Z3988,Z1267⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z1643,(R u63 Z2823 63),(R Z4153 u117 117)⟩,⟨Z652,(R Z1984 u167 167),Z3117,Z652⟩,⟨(R u87 Z1051 87),(R Z2193 u171 171),Z3818,(R u87 Z1051 87)⟩,⟨(R u82 Z1332 82),Z2451,(R (R Z4040 u91 91) u109 109),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1366 u155 155),(R Z2460 u176 176),(R Z4046 u91 91)⟩,⟨Z395,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2849 127),(R Z4159 u117 117)⟩,⟨Z702,Z1994,(R Z3123 u128 128),Z702⟩,⟨(R u82 Z1107 82),Z2211,(R Z3901 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨Z146,(R Z1442 u91 91),(R Z2619 u179 179),Z4068⟩,⟨(R u65 Z450 65),Z1778,(R Z2909 u128 128),(R u65 Z450 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2039,(R u126 Z3213 126),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1171 87),Z2254,Z3925,(R u87 Z1171 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1499 u95 95),Z2679,Z4103⟩,⟨(R u79 Z545 79),(R u98 Z1837 98),(R Z2964 u123 123),(R u79 Z545 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2059,(R u63 Z3238 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1222,Z2275,Z3950,Z1222⟩⟩,⟨⟨(R u79 Z331 79),(R u126 Z1545 126),(R u126 Z2793 126),(R Z4127 u109 109)⟩,⟨(R Z612 u80 80),(R u98 Z1937 98),(R u63 Z3030 63),(R Z612 u80 80)⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),(R u63 Z3273 63),(R u82 Z998 82)⟩,⟨(R Z1285 u91 91),(R u126 Z2371 126),Z4000,(R Z1285 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1401,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4051⟩,⟨(R Z404 u80 80),(R u34 (R Z1729 u2 2) 34),Z2869,Z4165⟩,⟨Z716,(R Z2005 u111 111),(R u63 Z3137 63),Z716⟩,⟨(R u82 Z1114 82),(R Z2220 u123 123),Z3907,(R u82 Z1114 82)⟩⟩,⟨⟨Z184,(R Z1470 u157 157),Z2632,(R Z4074 u117 117)⟩,⟨Z486,Z1789,(R Z2933 u185 185),Z486⟩,⟨Z790,Z2043,(R u126 Z3223 126),Z790⟩,⟨(R (R u87 Z1180 87) u95 95),Z2258,(R Z3930 u109 109),(R (R u87 Z1180 87) u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1528,Z2690,(R Z4109 u117 117)⟩,⟨(R Z562 u91 91),(R u98 Z1841 98),(R u126 Z2997 126),(R Z562 u91 91)⟩,⟨(R u82 Z902 82),Z2076,(R u63 Z3242 63),(R u82 Z902 82)⟩,⟨Z1226,(R Z2300 u173 173),(R Z3956 u117 117),Z1226⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1560 63),(R (R Z2802 u114 114) u117 117),(R Z4131 u109 109)⟩,⟨(R Z617 u80 80),(R u98 Z1948 98),(R u63 Z3037 63),(R Z617 u80 80)⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3327,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2385 63),Z4012,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1432,Z2488,Z4056⟩,⟨(R u65 Z434 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2889,(R u65 Z434 65)⟩,⟨(R Z721 u80 80),(R Z2010 u111 111),(R u127 (R u126 Z3151 126) 127),(R Z721 u80 80)⟩,⟨(R u82 Z1121 82),Z2229,(R Z3913 u117 117),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1481,Z2643,Z4079⟩,⟨(R Z506 u66 66),(R Z1794 u97 97),Z2947,(R Z506 u66 66)⟩,⟨Z794,Z2047,(R (R u126 Z3227 126) u128 128),Z794⟩,⟨(R u87 Z1210 87),Z2265,Z3936,(R u87 Z1210 87)⟩⟩,⟨⟨Z287,(R u126 Z1533 126),(R Z2696 u114 114),(R Z4114 u109 109)⟩,⟨(R Z590 u140 140),Z1866,Z3007,(R Z590 u140 140)⟩,⟨(R u82 Z910 82),Z2094,(R u63 Z3246 63),(R u82 Z910 82)⟩,⟨Z1235,Z2331,(R Z3983 u91 91),Z1235⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z1629 u160 160),(R u63 Z2814 63),Z4138⟩,⟨(R u79 Z646 79),(R Z1979 u167 167),Z3111,(R u79 Z646 79)⟩,⟨Z1023,Z2166,Z3642,Z1023⟩,⟨(R u82 Z1328 82),(R u63 Z2396 63),(R Z4036 u91 91),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1438,(R u34 (R u18 Z2560 18) 34),Z4062⟩,⟨(R u65 Z443 65),Z1764,Z2901,(R u65 Z443 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2021,(R u126 Z3209 126),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u87 Z1161 87),Z2242,Z3918,(R u87 Z1161 87)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1494 u95 95),Z2647,Z4091⟩,⟨Z522,(R u98 Z1827 98),(R Z2960 u123 123),Z522⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,(R u63 Z3234 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u87 Z1215 87),Z2269,(R Z3944 u91 91),(R u87 Z1215 87)⟩⟩,⟨⟨Z300,(R u126 Z1539 126),(R Z2726 u181 181),Z4120⟩,⟨Z600,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3023 63),Z600⟩,⟨(R u87 Z950 87),(R (R Z2115 u97 97) u109 109),(R u63 Z3269 63),(R u87 Z950 87)⟩,⟨Z1268,(R u126 Z2367 126),Z3994,Z1268⟩⟩,⟨⟨Z353,(R (R Z1653 u80 80) u95 95),(R Z2829 u23 23),Z4154⟩,⟨(R u79 Z656 79),Z1987,(R (R Z3118 u123 123) u128 128),(R u79 Z656 79)⟩,⟨(R u87 Z1052 87),(R Z2195 u171 171),Z3866,(R u87 Z1052 87)⟩,⟨(R u82 Z1334 82),(R Z2456 u176 176),(R Z4041 u91 91),(R u82 Z1334 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

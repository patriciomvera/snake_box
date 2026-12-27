import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577391 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362312790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 58829174300683) (lf 68727329415253)) (node (lf 112710479093899) (lf 792729753094504590) (lf 14295916691) (lf 3244337)) (node (lf 17044108140563) (lf 1098981675319574676) (lf 14832787611) (lf 100066027552796)) (node (lf 103914386137229) (lf 4228341791) (lf 128108608643239) (lf 11677958190))) (node (node (node (lf 11208302727) (lf 16107044970) (lf 11208302727) (lf 11208302727)) (lf 8486322024707362447522) (lf 14832738445) (lf 1999064)) (node (lf 43433863667727) (lf 106114751783081) (lf 14832803989) (lf 3309923)) (node (lf 963853893275631750) (lf 35737953558553) (lf 68725718491165) (lf 12482723870)) (node (lf 1318945) (lf 811075) (lf 128108608430249) (lf 13087752250))) (node (node (lf 92919001325703) (lf 58827026571307) (lf 53331750412365) (lf 4722929499901061201980)) (node (lf 114910844690577) (lf 1466419) (lf 119311441649815) (lf 95667175669776)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 4722803383716721393744) (lf 12483584058)) (node (lf 53330676293661) (lf 56630687948871) (lf 132507057627309) (lf 131954281152576))) (node (node (lf 9597722763) (lf 12685025453) (lf 132506252353741) (lf 8657969249)) (node (lf 14161240211) (lf 133603213598867) (lf 119311441764505) (lf 95667712540696)) (node (lf 12550627475) (lf 106115557187765) (lf 106994141352965631956762658) (lf 16241279011)) (node (lf 1008894837687255184) (lf 5973352521) (lf 16175145137) (lf 16241942642)))) (node (node (node (node (lf 1597575) (lf 131956428636256) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 13758980235) (lf 16443416757)) (node (lf 112711552868493) (lf 35737416622121) (lf 16309182611) (lf 3309885)) (node (lf 47832447000599) (lf 65424767508503) (lf 120960373571738) (lf 113260167282716)) (node (lf 6936696433977169445004) (lf 1581121) (lf 15504007367) (lf 13087719478))) (node (node (node (lf 13355835527) (lf 16107143280) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 423382350740144142) (lf 8389615731)) (node (lf 113809185431687) (lf 132504104607919) (lf 65426915254343) (lf 3342697)) (node (lf 1253401) (lf 1531963) (lf 14832803997) (lf 13825064990)) (node (lf 53328528793629) (lf 1859779) (lf 1080992019110232232) (lf 126456320278586))) (node (node (lf 110512261177481) (lf 96218878664843) (lf 62127843434513) (lf 1056863)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 118761685926038) (lf 13087408144)) (node (lf 972865490711117960) (lf 35738222026805) (lf 123709890961617) (lf 13825064995)) (node (lf 53330676293649) (lf 113812943986823) (lf 1974479) (lf 13826023502))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 123709085524113) (lf 3187075)) (node (lf 15944596496403) (lf 1482805) (lf 14564384969) (lf 13087473688)) (node (lf 51131384569883) (lf 103916399599773) (lf 860261) (lf 102266258800686)) (node (lf 417827) (lf 14564270279) (lf 1990771) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 868453) (lf 1335443) (lf 1335443)) (lf 88859811120682653817520134) (lf 6241755211) (lf 7986896951)) (node (lf 918828892453732493) (lf 62125695688721) (lf 14564368595) (lf 3260741)) (node (lf 100615582834835) (lf 4353710855362368028694) (lf 14094516378) (lf 10469851164)) (node (lf 8117414155484147122316) (lf 106115557105825) (lf 1908841) (lf 12214640694))) (node (node (lf 7305658333200028598407) (lf 11879653543) (lf 14027448523) (lf 8255332411)) (node (lf 927837190414786698) (lf 132503030833297) (lf 4353854988144777773126) (lf 3252619)) (node (lf 3246879176145877778440) (lf 4501284810151336165402) (lf 1008927826794610844) (lf 15435874334)) (node (lf 35736342749201) (lf 1745091) (lf 549498535348355114) (lf 12483264570))) (node (node (lf 900812294652502150) (lf 783720904639398026) (lf 62128917192721) (lf 1007679)) (node (lf 3422740499) (lf 102816619602099) (lf 53332287348821) (lf 126453501706256)) (node (lf 32437673631771) (lf 68723570860077) (lf 123709823844560) (lf 15033172003)) (node (lf 106113677893777) (lf 118211393151111) (lf 1695919) (lf 15033983072))) (node (node (lf 13624369291) (lf 279249568330465294) (lf 8855378520966094717072) (lf 3293449)) (node (lf 86321931657363) (lf 7852204085) (lf 123709622493337) (lf 126454038577176)) (node (lf 3394471143134332141580) (lf 851282596235411612) (lf 65427989127267) (lf 113261375242286)) (node (lf 1466531) (lf 15638077641) (lf 4501537041969656250418) (lf 133054732320846)))) (node (node (node (node (lf 2617434119) (lf 15435907174) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 13758980237) (lf 13798700558169410289718)) (node (lf 43433863553039) (lf 91882494649641645356941328) (lf 14832836821) (lf 3178841)) (node (lf 118209782161559) (lf 12282380438) (lf 68725987057741) (lf 286750)) (node (lf 3468267126628559306774) (lf 106115489988768) (lf 13282160193960214593576) (lf 133053121708086))) (node (node (lf 9740205152083120300038) (lf 15637815465) (lf 13893198023) (lf 68727329235005)) (node (lf 97316511015053) (lf 132504104607889) (lf 4353854988144777674774) (lf 83572547584016)) (node (lf 88520954929289) (lf 103916399583387) (lf 6376054863) (lf 1015838)) (node (lf 35736342732825) (lf 116561924391106) (lf 62129722712141) (lf 123158187999296))) (node (node (lf 2885804043) (lf 11879686315) (lf 114912858284177) (lf 576527830432333886)) (node (lf 10403111059) (lf 133603213615283) (lf 53332287234073) (lf 9664692240)) (node (lf 10537361555) (lf 68723839311901) (lf 123709555343520) (lf 868387)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 576522881959002160) (lf 1597546))) (node (node (lf 24740957921293) (lf 11879702695) (lf 14430150867) (lf 3227941)) (node (lf 954848893111279762) (lf 16443154611) (lf 15101272217) (lf 10201563160)) (node (lf 121508719730843) (lf 4362592303) (lf 531481937547149350) (lf 126455514972206)) (node (lf 1417379) (lf 15638012041) (lf 134156727894194) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 98967590600866) (lf 12175328511995280900106) (lf 13724904574675183108148)) (node (lf 112711552835723) (lf 1450033) (lf 16309215443) (lf 3162419)) (node (lf 17044108140551) (lf 1499191) (lf 14832722075) (lf 102265050841116)) (node (lf 121506572181645) (lf 4228309039) (lf 15638257863) (lf 102266795671606))) (node (node (node (lf 13355786375) (lf 16241279082) (lf 13355786375) (lf 13355786375)) (lf 8486285992611741450374) (lf 8707854109071898132620) (lf 16376463576)) (node (lf 96216999387275) (lf 97318524493969) (lf 16443416725) (lf 3342691)) (node (lf 963870386017198226) (lf 35737953542169) (lf 15101305045) (lf 12885426206)) (node (lf 18144022470681) (lf 1630403) (lf 16175145161) (lf 113262180548666))) (node (node (lf 110511187370119) (lf 58827831894059) (lf 53331750412361) (lf 4722929499900524331068)) (node (lf 6493974569610265067656) (lf 32439284441139) (lf 118211661586583) (lf 100065222246416)) (node (lf 972865490711134356) (lf 103366643761306) (lf 4722803383716721393696) (lf 12885426211)) (node (lf 35736342700049) (lf 47834057990151) (lf 16108069036) (lf 133053792796736))) (node (node (lf 10403029131) (lf 11879686285) (lf 123709085556881) (lf 8657969217)) (node (lf 14161436819) (lf 6863008549520194945170) (lf 123709622509769) (lf 100065759117336)) (node (lf 12550627467) (lf 106115557187757) (lf 126459072495778) (lf 16241680498)) (node (lf 1008911880453062808) (lf 7047094345) (lf 16174948529) (lf 1015875)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 30239724199943) (lf 13893197963) (lf 134706416484532)) (node (lf 112711552966797) (lf 62125695688745) (lf 8929188018558074372242) (lf 3350935)) (node (lf 47830836371463) (lf 30239992635415) (lf 14765670554) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 4722659250934311747616) (lf 15504007335) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 16241361010) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 423382350740111374) (lf 8389615723)) (node (lf 113811198697611) (lf 132503030849681) (lf 65426915254295) (lf 3285391)) (node (lf 48932092846103) (lf 67624059232299) (lf 14832738461) (lf 14362001438)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 67627280850987) (lf 12483117114))) (node (node (lf 110512261243017) (lf 102815948431499) (lf 62128917192781) (lf 1056831)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 118761685827734) (lf 113259361976336)) (node (lf 1269787) (lf 35738222026781) (lf 123709890961569) (lf 13825761358)) (node (lf 88521223381137) (lf 127008023060679) (lf 1974447) (lf 14362001475))) (node (node (lf 11476787339) (lf 1433647) (lf 132506252353681) (lf 3293443)) (node (lf 46730922074131) (lf 3825639475) (lf 119311441666201) (lf 113259898847256)) (node (lf 51131384602653) (lf 106115557138589) (lf 893029) (lf 105564793733166)) (node (lf 811043) (lf 15638012103) (lf 4501537042520553046098) (lf 126457662455886)))) (node (node (node (node (lf 1597587) (lf 16107044965) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 14027432139) (lf 7986798679)) (node (lf 1171471) (lf 62126769446957) (lf 14832804051) (lf 3293509)) (node (lf 118207768879251) (lf 4353710854812276670486) (lf 1810525) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 62129454243913) (lf 126456051843126))) (node (node (lf 13745036271623) (lf 11342766217) (lf 114912858300559) (lf 8255266875)) (node (lf 927837190414786694) (lf 106114751733905) (lf 3468384250458863616022) (lf 3342711)) (node (lf 3246879176145877762056) (lf 4501284809600976371738) (lf 6510338135) (lf 868382)) (node (lf 53328528793617) (lf 1679561) (lf 549497984988561450) (lf 13087801408))) (node (node (lf 900812294652559497) (lf 837764100167843978) (lf 123709085573325) (lf 974943)) (node (lf 3422773267) (lf 100617462112403) (lf 53332287348809) (lf 9664544784)) (node (lf 32437673615379) (lf 68723570860061) (lf 1013430876934635680) (lf 15033720928)) (node (lf 123705863938193) (lf 127008023044231) (lf 131956832059566) (lf 15435874371))) (node (node (lf 13624500363) (lf 279249018239107086) (lf 8855446076609906966672) (lf 3162391)) (node (lf 117108257235091) (lf 7852236853) (lf 14564368537) (lf 10201415704)) (node (lf 88521223397525) (lf 864795044384964764) (lf 65427989127207) (lf 117659421818926)) (node (lf 1859747) (lf 14027399305) (lf 134706483716275) (lf 13825441870)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 14832771277) (lf 16443580633)) (node (lf 25840603750411) (lf 106114751783085) (lf 16443449557) (lf 3277145)) (node (lf 118209782145171) (lf 100617260679318) (lf 53332555702301) (lf 1335326)) (node (lf 3468267126628559306766) (lf 12953452704) (lf 16175145191) (lf 12214829110))) (node (node (lf 84122371432583) (lf 15637749897) (lf 113813078204559) (lf 68726792364093)) (node (lf 114910844559503) (lf 8855234388183685070992) (lf 4353854987594686316566) (lf 85771570872336)) (node (lf 119307817394327) (lf 102816351084699) (lf 6376054815) (lf 11678277678)) (node (lf 53328528777241) (lf 1630279) (lf 62129722712109) (lf 12885729344))) (node (node (lf 2885902347) (lf 12684992683) (lf 132506252353743) (lf 8658067569)) (node (lf 12013723795) (lf 102816619585683) (lf 12691760790363645214744) (lf 85772107743256)) (node (lf 102814874558603) (lf 68723570810909) (lf 1013430876934635680) (lf 1335402)) (node (lf 123708011454617) (lf 8486466154191170060422) (lf 576522881958805552) (lf 16107044931))) (node (node (lf 86321394720907) (lf 11879702671) (lf 133605092925651) (lf 3309861)) (node (lf 954862087250813074) (lf 12685058197) (lf 14564270233) (lf 10469228572)) (node (lf 121506840682645) (lf 4362592287) (lf 531481387455791142) (lf 11677810734)) (node (lf 1482915) (lf 8560262142083443769480) (lf 134156727763122) (lf 14362165334))))) (node (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 13893214411) (lf 16443662549)) (node (lf 95118293082253) (lf 35737416622125) (lf 14430134419) (lf 3309875)) (node (lf 30238650343447) (lf 31339772796967) (lf 14161633435) (lf 105563585773596)) (node (lf 121508719730837) (lf 4228309023) (lf 15638257831) (lf 105565330604086))) (node (node (node (lf 10134610055) (lf 1015914) (lf 10134610055) (lf 10134610055)) (lf 8486322021408760414342) (lf 1695823) (lf 1900760)) (node (lf 113809185431691) (lf 132503030849705) (lf 9003002018649834406036) (lf 3211625)) (node (lf 963870386017198214) (lf 35737953443865) (lf 15101305037) (lf 548894)) (node (lf 18144022470673) (lf 1663171) (lf 16175145129) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 58827026554891) (lf 62128917192783) (lf 1056891)) (node (lf 7674566190327676371080) (lf 63225610018867) (lf 118761685926086) (lf 102264245534736)) (node (lf 972861642219094152) (lf 102816283967642) (lf 4722803383716721328160) (lf 12886237248)) (node (lf 53328528744465) (lf 56630151012359) (lf 15906472108) (lf 12885917760))) (node (node (lf 11476770955) (lf 12684992653) (lf 132505178579089) (lf 8657838145)) (node (lf 7748434236364146507923) (lf 8929043885775664726162) (lf 15101272279) (lf 102264782405656)) (node (lf 837755303000948874) (lf 106115557187741) (lf 1089997568896155810) (lf 1335420)) (node (lf 319523) (lf 7047159881) (lf 132506789224625) (lf 1597564)))) (node (node (node (node (lf 1335435) (lf 15033401440) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 927853687049044106) (lf 7986896999)) (node (lf 918828891648401546) (lf 35737416622097) (lf 6241853525) (lf 3178821)) (node (lf 47832447049751) (lf 65424633258023) (lf 14765605018) (lf 123155772080156)) (node (lf 8117414157133615939732) (lf 4722659250934311682080) (lf 15503777959) (lf 117659958689846))) (node (node (lf 13355901063) (lf 7046832169) (lf 423381800648753166) (lf 8389615675)) (node (lf 783705509597364358) (lf 106114751766673) (lf 47834326425623) (lf 3309941)) (node (lf 3246771085906328846344) (lf 4501284810151336230954) (lf 123709890928797) (lf 15033171998)) (node (lf 35736342749209) (lf 1646787) (lf 549498535348551754) (lf 131953878499386))) (node (node (lf 900803498022609030) (lf 102816082649227) (lf 62128917192777) (lf 1007735)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 118211594469526) (lf 117657408552976)) (node (lf 17044376608787) (lf 68723839311931) (lf 123709890896033) (lf 14362001443)) (node (lf 106113677893785) (lf 118210990497927) (lf 1892559) (lf 14362894422))) (node (node (lf 13624270987) (lf 279249568330498086) (lf 8855446076609906966728) (lf 3326211)) (node (lf 29139004497941) (lf 7852171315) (lf 14564384921) (lf 117657945423896)) (node (lf 51131384569877) (lf 106115557073053) (lf 958565) (lf 11677491246)) (node (lf 1368227) (lf 13490512009) (lf 4501537042520553046066) (lf 13825294414)))) (node (node (node (node (lf 873787397950750854) (lf 16241279077) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218610196615) (lf 14832738507) (lf 7986798647)) (node (lf 25840603766799) (lf 62126769446953) (lf 16443416787) (lf 3342661)) (node (lf 100615582834823) (lf 100617327796375) (lf 68725987057749) (lf 133051376877596)) (node (lf 2287540397372235497486) (lf 12953551024) (lf 62129454243881) (lf 12214681654))) (node (node (lf 22541666230281) (lf 15637749927) (lf 14027448519) (lf 70926889492573)) (node (lf 927837190347636870) (lf 132504104607913) (lf 4353854988144777773078) (lf 3187075)) (node (lf 84122774184073) (lf 103916399648939) (lf 6510338127) (lf 16107044894)) (node (lf 53330676293663) (lf 1745097) (lf 1941613) (lf 113262583201856))) (node (node (lf 1138699) (lf 4094009387) (lf 114912858316945) (lf 974911)) (node (lf 10134659219) (lf 133602945179827) (lf 53332287348761) (lf 131951059927056)) (node (lf 32437673615371) (lf 68723839311925) (lf 123709823844512) (lf 15435874339)) (node (lf 123708011454621) (lf 8486466157489772093634) (lf 1974385) (lf 15436636262))) (node (node (lf 7453250302387237781643) (lf 97318524510375) (lf 8855446076609906933904) (lf 3178789)) (node (lf 99516339658901) (lf 12685058227) (lf 15101272265) (lf 131951596797976)) (node (lf 103914654638235) (lf 4362592315) (lf 531481937547378758) (lf 123156980039726)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 134706483585203) (lf 123159664394326)))) (node (node (node (node (lf 9597689991) (lf 133056342933606) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 14027432077) (lf 16376463576)) (node (lf 25840603750407) (lf 97318524526737) (lf 14564368533) (lf 3318163)) (node (lf 118209782145159) (lf 12282282134) (lf 68725987057693) (lf 11677319198)) (node (lf 3468267126628559273998) (lf 581699) (lf 15638257865) (lf 105565599039546))) (node (node (lf 92918464454791) (lf 1044931881915957384) (lf 936862535504150670) (lf 4722929499901061333084)) (node (lf 97316510998665) (lf 8855301943827497320592) (lf 119311441748167) (lf 9663922192)) (node (lf 119307280507017) (lf 846779546229620890) (lf 6375989279) (lf 12214255651)) (node (lf 35736342732817) (lf 47834058006599) (lf 68726792478765) (lf 126456722931776))) (node (node (lf 5033385995) (lf 11611234445) (lf 123709085573265) (lf 8658067553)) (node (lf 14161207443) (lf 133603213631667) (lf 123709622509781) (lf 10200793112)) (node (lf 10537361547) (lf 68723570745373) (lf 1859683) (lf 16107044899)) (node (lf 123708011454609) (lf 1646665) (lf 576522881690370096) (lf 16107724912))) (node (node (lf 95117487743115) (lf 11745452199) (lf 118211795902611) (lf 3326245)) (node (lf 954862087519248530) (lf 16443220149) (lf 8265118743802991411352) (lf 10940022812)) (node (lf 103914654638221) (lf 4228341815) (lf 15638257891) (lf 131953073193006)) (node (lf 1417385) (lf 1663051) (lf 133605831098546) (lf 131955757547606))))) (node (node (node (node (node (lf 1335431) (lf 15033253984) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 113813212455051) (lf 16443662517)) (node (lf 112710479126669) (lf 62125695688749) (lf 133605092909203) (lf 3211577)) (node (lf 47830836387863) (lf 65424767508519) (lf 14765670602) (lf 13087506460)) (node (lf 121508719730829) (lf 4228243487) (lf 128108608413863) (lf 12214362166))) (node (node (node (lf 11208351879) (lf 133057014022256) (lf 11208351879) (lf 11208351879)) (lf 8486322024707295297670) (lf 423382350740144198) (lf 16376463576)) (node (lf 96216999387271) (lf 106114751783057) (lf 1761367) (lf 3309929)) (node (lf 963870385950048390) (lf 11511025036863824265240) (lf 15101304989) (lf 1597470)) (node (lf 35736342749213) (lf 1728707) (lf 15638012073) (lf 123157785346106))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 53331750412305) (lf 1056887)) (node (lf 7674638247921714299016) (lf 32439284424723) (lf 972895731106496662) (lf 105562780467216)) (node (lf 972865490711134344) (lf 1548349) (lf 4722803383716452892704) (lf 1597603)) (node (lf 53330676293657) (lf 118211393167559) (lf 1974503) (lf 13825065027))) (node (node (lf 13624254603) (lf 15906349229) (lf 132506252353737) (lf 3162371)) (node (lf 1220629) (lf 8929061900174174208146) (lf 123709622509721) (lf 105563317338136)) (node (lf 1286173) (lf 103916399665309) (lf 827491) (lf 100067235512366)) (node (lf 352291) (lf 14027399367) (lf 1085497268139327664) (lf 117661569302606)))) (node (node (node (node (lf 1597579) (lf 15435874405) (lf 1597579) (lf 1597579)) (lf 56628003266567) (lf 1679437) (lf 7986896983)) (node (lf 918828892453707914) (lf 62126769446959) (lf 7852466261) (lf 3195205)) (node (lf 84023517546404981246148614) (lf 4353710855362368126998) (lf 120960373571738) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 4722659250934043246624) (lf 1044962122311188646) (lf 123157516910646))) (node (node (lf 13356032135) (lf 7046897705) (lf 114912858300615) (lf 8255332459)) (node (lf 927820697673220230) (lf 132504104607917) (lf 65426780905495) (lf 3162487)) (node (lf 3246879176145877778452) (lf 4501284810151336230938) (lf 123709890863261) (lf 827422)) (node (lf 53328528793625) (lf 1679555) (lf 549498535348551722) (lf 133053390143546))) (node (node (lf 900812294115631238) (lf 837765199746654370) (lf 62127843385361) (lf 1007711)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 1777753) (lf 123154966773776)) (node (lf 17044376608779) (lf 68723570860085) (lf 123709622460577) (lf 14362632278)) (node (lf 123705863938201) (lf 127008023109831) (lf 1892527) (lf 15033172035))) (node (node (lf 11476885643) (lf 279249568330498062) (lf 8265082710607389065360) (lf 3350935)) (node (lf 46731190542357) (lf 4094107701) (lf 15101272277) (lf 123155503644696)) (node (lf 3394471143134332141588) (lf 864795044787683500) (lf 1892455) (lf 13087653934)) (node (lf 1400995) (lf 14564335817) (lf 4501537042520552914994) (lf 131955220676686)))) (node (node (node (node (lf 1105927) (lf 1015909) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 15906480331) (lf 7986667575)) (node (lf 43432789811215) (lf 62126769446929) (lf 14295916693) (lf 3342667)) (node (lf 118207768879239) (lf 12282380454) (lf 53332555767837) (lf 10469998620)) (node (lf 3468132018089646800910) (lf 12953551008) (lf 13282128667113555558440) (lf 131953610063926))) (node (node (lf 40133852274697) (lf 11879653513) (lf 14027448463) (lf 70926889492541)) (node (lf 1187857) (lf 132503030800529) (lf 4353827965996922093590) (lf 3219847)) (node (lf 119307280507029) (lf 103916399648923) (lf 6510338079) (lf 16241279006)) (node (lf 18143888220177) (lf 1745101) (lf 68727060930667) (lf 117660629778496))) (node (node (lf 1812062219) (lf 4094042157) (lf 123709085573321) (lf 778303)) (node (lf 12013707411) (lf 102816485367955) (lf 53332287332377) (lf 133050571571216)) (node (lf 102814874558611) (lf 68723839311917) (lf 123709823778976) (lf 15436374118)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 576522881959002192) (lf 868419))) (node (node (lf 15944059559947) (lf 11879702699) (lf 1728595) (lf 3195173)) (node (lf 117108525703317) (lf 12148170901) (lf 123709622395033) (lf 133051108442136)) (node (lf 121506840682651) (lf 4362592311) (lf 531481937547378726) (lf 11677769774)) (node (lf 1384611) (lf 14564270217) (lf 134156727894226) (lf 14362124374)))) (node (node (node (node (lf 10134560903) (lf 15436054630) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 15906611405) (lf 1999080)) (node (lf 43432789794823) (lf 132503030849709) (lf 16443482325) (lf 3162467)) (node (lf 819738705199775878) (lf 100617260679318) (lf 68725718556701) (lf 12214255646)) (node (lf 3468267126078467915790) (lf 614467) (lf 15638257833) (lf 12482797626))) (node (node (lf 110510650499207) (lf 1400875) (lf 1712209) (lf 4722929499901061333052)) (node (lf 114910844559501) (lf 8855301943827497287824) (lf 119311441748119) (lf 10939924496)) (node (lf 720660063086346376) (lf 103366643826858) (lf 1843297) (lf 12215148598)) (node (lf 53328528777233) (lf 56630151028807) (lf 68727060930605) (lf 12885770304))) (node (node (lf 5033517067) (lf 15906218155) (lf 132505178595473) (lf 8658067521)) (node (lf 12013756563) (lf 133602945163411) (lf 14564384981) (lf 10939990040)) (node (lf 12550643867) (lf 95507501207548606221221916) (lf 63229100089443) (lf 16107462768)) (node (lf 864779649611399312) (lf 7047028807) (lf 16175145169) (lf 16241279043))) (node (node (lf 112709673787531) (lf 11745419407) (lf 16309199059) (lf 3326247)) (node (lf 1237015) (lf 16443154581) (lf 14832787659) (lf 95667980976156)) (node (lf 121508719763613) (lf 4228341807) (lf 128108608643271) (lf 133052584837166)) (node (lf 1482921) (lf 58829174317131) (lf 2007157) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd2416c4830989 0x1daa417c6cf0522 0x1b1a418c291052e 0x20c641886c1051e) (w 0x109e2228535084d 0x9ba419c3ef0771 0x8342bd4835812a 0x20e603580ac906f)) (q (w 0x151a41dc4eb0771 0x177241ec1b50a6e 0xdec0ce483f852e 0x210e0da85371083) (w 0x211640d84510da1 0x211e39a84510d79 0x52424c4131065 0xf1c1e883b9080e))) (q (q (w 0x115422c83b8880f 0x213621183b89097 0xc72427c20d04d9 0xe3a428c1150436) (w 0xd2c3894853851e 0x215e07f831890ab 0x216622881c50a8d 0x216e3c283850e45)) (q (w 0x9ba42ec1170995 0x1c74390885f8486 0x6d40d886ce90c3 0x7c4170801490c7) (w 0x1a0e35a868290cb 0x219e0fa82cd0cea 0x132a434c28f04d9 0x672435c3e707de)))) (q (q (q (w 0xd341c5486d820a 0x2122437c65d036a 0x142c2aa85570922 0x13b431248718a1a) (w 0x21d61bd838c90e7 0x156243bc4f70ab1 0x1d3c00a487988b6 0xdd41c6487b8f9a)) (q (w 0x21fe15a839a90fb 0x522440c4670ab1 0xdf4390488389f6 0x5640ae8014910b) (w 0x222632f880c910f 0x57c3d08741110d 0x1d943f280149117 0x1ecc3a28014911b))) (q (q (w 0x1d4c3e88014911f 0x1e843a080149123 0xe6c13083708e83 0x115c1dc4893872e) (w 0x101428648958a4a 0x20ee270883a912f 0x22663da85d10ed5 0x1ed444dc4530771)) (q (w 0x1ce429d8800913b 0x1ca429d87e6913f 0x3c00981649143 0x1c8c29d87b69147) (w 0x14f429c872a914b 0xe9c28348a19142 0xe0439148a7874a 0x185c3c248a986ea))))) (q (q (q (q (w 0x185c39548ab8f6e 0x1cfc00a48ad8e3e 0xa6c1cc473f8f12 0x22c610e831e915f) (w 0x80a459c4ed0c41 0x148c1dc48b5846a 0x22e614d8202916f 0x80a45dc6290c81)) (q (w 0x1a341d5474f8e9e 0x1d963b28202917b 0x19be0fa866f0cf9 0x1c7a33ec40b0a19) (w 0x14cc39648bf86ee 0x58c1a148c18a76 0x22e615088b89187 0xd8c1ca8259067d))) (q (q (w 0x189430388b4918b 0xcfa45ac1ed0c42 0x121426448c780de 0xe8c1d384cc9193) (w 0x1edc30787c29197 0x233e1548394919b 0x234640f859b1051 0x234e3c082a91051)) (q (w 0x23563fe859b0ff1 0x189417e82390405 0xe6246bc2610c42 0x196c37a48d9855e) (w 0x139431248db8df2 0x7b40f8831691bb 0xe6c27c88d711bf 0x3f246bc1db072e)))) (q (q (q (w 0x128617d84a1030a 0x1dca470c19d0e39 0xf6a471c71d0a76 0xbd418b43db8746) (w 0x35606a84a091cb 0x239e38e83810ed1 0x239c1c3837f0e41 0x23ae215872891d3)) (q (w 0x237c10e88e51171 0x1dc429e871c9173 0x23b6205850691bf 0x23be393853b0f99) (w 0x18b439b82dd0e41 0x1c5a478c7390c52 0x1962479c34d0696 0xd2c38748f58c52))) (q (q (w 0xde438e48f78f52 0xe1c3b548f98e46 0x23aa47cc8f906f6 0x1dbc00a48eb833a) (w 0x12e43db473b8e76 0x1f243a5801491f7 0x1fd429b872a8e97 0x14dc39848c19182)) (q (w 0x157c39948fd900a 0x157c40348ff8e6e 0x240647f85371016 0x1c6a481c2f701f9) (w 0x62a3a9c7530a6e 0xe1c13849058a56 0x138423e84c8920f 0x24260f6822289c3)))))) (q (q (q (q (q (w 0x242e309860d0ffd 0x1ea439881510e1d 0xd84168833e921b 0x244616d8318921f) (w 0x90c19849138222 0x11dc288491586a6 0x1ac061491787fa 0x16dc2d7491980ca)) (q (w 0x247623c84c69237 0x22ea48fc3d10061 0x18f245dc51d06b2 0xd4c19849218b6e) (w 0x24961a986429247 0x942493c24304e5 0x24a61a0834504b6 0x19d4495c6b50ccd))) (q (q (w 0x914496c1f50002 0x14dc399492f8482 0xa341374931900e 0x199c00049338cae) (w 0xb0418946678cd2 0x24d622885da8cd3 0x18fa49bc5b70c85 0x124c29849398bfe)) (q (w 0x8860f682209277 0xad449ec3710729 0x190249fc1fd03fe 0x36400a49418a3a) (w 0x7cc2b24943804a 0x251628e863c8acb 0x251e29a85370e51 0x251c3f4853d0e59)))) (q (q (q (w 0x252622885dc928f 0x252e3c785370e3d 0x9ba4a6c82f04dd 0x25343ba494f8522) (w 0x14dc393494d8cae 0x1d4e3a980151122 0x1cd24a8c20d04e1 0x14dc38e49538552)) (q (w 0x58428549558eea 0x256623b85f092af 0x14424adc4950915 0x22524aec3a5074e) (w 0x15542ac88958a46 0x258622d855092bf 0xd14494c1ef1251 0x259614185da92c7))) (q (q (w 0x259e3be828d0da9 0x259a4b4c26b051e 0x8fc2d849679062 0x17442e6822692d7) (w 0x25be20283b892db 0x13741dc497189c6 0x25ce26684c9078e 0x102c2028015090a)) (q (w 0x223a4bac7450f66 0x22944ba811b0816 0x25de29e872292eb 0x25d64ba89798f6a) (w 0x132a4bdc5370e45 0x25fe271897d878e 0x25d64bd89750f71 0x132c266849112e1))))) (q (q (q (q (w 0x25d401588a5005e 0x25ec3dc49718f66 0x25dc3da897112eb 0x21ac44e897492e3) (w 0x25c43d98425087a 0x132c2668491004e 0x25e401588a5005e 0x260e24185109303)) (q (w 0x22724c2c5b70bb5 0x261e3da87b308ae 0x12f41dc85250aa1 0xfea4c4c479078e) (w 0x8d411983b909c6 0x173428689090a4a 0x11e44c4843d0156 0x10f425e85509313))) (q (q (w 0x261c4c4850100d2 0x1ecc2428479111e 0xf1c1dc49898f6a 0x23b40348525087a) (w 0x14941dc498b8a22 0x13742918550931b 0x25cc2928506931f 0x263c4c580150236)) (q (w 0x221c0ef85549317 0x137429181190a12 0x114c22e898712e6 0x14dc3dc89891316) (w 0x26044bb87b50e46 0x22943a287b312e2 0x25c61a98704910f 0x10944c385230a0d)))) (q (q (q (w 0x262e24c83b89303 0x21ae20d886b0992 0x89a4c0c98112e9 0x173444387450ba2) (w 0x9c017843c9323 0x25e44c089911327 0x26464bf87b49303 0x26564c084791149)) (q (w 0x1ed44c389931311 0x25dc4ca8981114a 0x263c1dc498192ea 0x1c8c29b87b9080a) (w 0x22943d9842f078e 0x1ed24c0c9791302 0x221c391853d12da 0x13943dc48878e8a))) (q (q (w 0x25b645284cb12f6 0x221e443802b1302 0x248e32b864f1245 0x25ee26e84e30771) (w 0x247a4c0c3d10999 0xee444784cb07ee 0x1ecc23c8485080e 0x101e202840b0e8a)) (q (w 0x1ecc203897312e9 0x25dc3da8405110e 0x221e27a83b8880f 0x131a203c4071149) (w 0x1ecc27f88a512f6 0x10ee20284070876 0x10ec2a8897b1149 0x101c21987b3080a))))))) (q (q (q (q (q (q (w 0x1054285440792ea 0x101e20389788867 0x10ee2a88977130d 0x2642263c4e50995) (w 0xee439188a50a7a 0x247e3d985230a4a 0x2292491c2431245 0x247c2a88507097a)) (q (w 0x2632203c96d080e 0x7f415e491f8a46 0x96c14042bd857e 0x114c23c8972857f) (w 0x229429e87b5130e 0x25d420387b30e46 0x25b61068576880f 0x4641fd87850b22))) (q (q (w 0x5405281df0272 0x942ac87bf0abe 0x10f43e188990f7a 0x37427f84830b9a) (w 0x109422b83c7098a 0x149c20387450ca6 0x14944bd85230772 0xd124b9c7b312ea)) (q (w 0xb242f749778582 0x25e24c3c6530c9e 0x101421e497392e6 0x138c26e897b113a) (w 0x364447802d098a 0x1ed43a287b31286 0x1d1621784c489bb 0x1424202897b0aa2)))) (q (q (q (w 0x1c8c29e87b509ba 0x25cc4ba84070f66 0x22764b9850a89bb 0x137444e80710a0d) (w 0x11e421d44dd92e6 0x25d44b984dd097e 0x8e43124407880e 0x101e20388a48877)) (q (w 0x226a26ec5b70bad 0x195c42f445788ae 0x1ba436f80149137 0x227621a84c48dbf) (w 0xeac000892b0d19 0x3bc07480370066 0xce0db812f0262 0x158a01bc2f5072d))) (q (q (w 0xb1c49640ef8b9e 0x124c2aa412f8586 0x7dc00a41318992 0x1a3623383b883ef) (w 0x1552452c2dd063d 0xd12495c5590836 0x88c18b494385ba 0xd8c1a1422383fe)) (q (w 0xe6c130839692e7 0x9bc12187ec92eb 0x25d411c82ba92f3 0x1dca4c4c39b0c3e) (w 0x15624c7c7710a72 0xa343b8499187e2 0x26564b385c90d96 0xee24cbc2fd06e5))))) (q (q (q (q (w 0x19943e249998092 0xfa41eb499b8cba 0x2676228854687af 0x21724cfc4830991) (w 0x127c2fb485d9076 0x268e23f850b1343 0x1dea4d2c34b10f9 0x52c0cc49a78c5e)) (q (w 0x10ce21985109353 0x26ae29d81070331 0x155a4d6c2dd0bf9 0x19624d7c1dd08c6) (w 0x5444d549b18cba 0x141c038840c9367 0x74c23849b58a16 0xedc1da85510aaa))) (q (q (w 0x26e63318658936f 0x16b24ddc4450851 0x1422d6c62b0b6e 0xe5a4dec02307da) (w 0x13c41dc49bf839a 0x13bc44349c189ee 0x1a36230868c910f 0x270e17c82fd067d)) (q (w 0x6624e2c0970335 0x1b6a4e3c38102a2 0x1424e4c6b9034a 0x7606680c9003a) (w 0x17e24e5c3cf0999 0x11142eb49cd85ba 0x274604b819c939f 0x26aa4e9c3470685)))) (q (q (q (w 0x4340cc49d5835e 0xacc1cd49d7870a 0x276e2c8857493b3 0x24224eec4470a8d) (w 0xd1c31f49df8462 0x278e1e084b893c3 0x26aa4f2c51d0a85 0xd944df49e78296)) (q (w 0x1a5634a83aa93d3 0x4fa4f5c62d0cb1 0xe143b349ed8076 0x131401684c893df) (w 0x27ce0ed839693e3 0x131201ec03d018d 0x18f24fac9f107b2 0x11142ed49f78bfe))) (q (q (w 0x27ee267854093f3 0x175a4fec6130cb1 0x139431049ff8b22 0x280e27285509403) (w 0xc5c18c802b1211 0xe1416e8766940b 0x105c2834a0791d2 0x1254310441f883e)) (q (w 0x273e33089ce9413 0x2822505c1b30e39 0x175a506c3b9110e 0x11142a04a0f8892) (w 0x284e06e83189423 0x285630382d50bf1 0x187250bc59b0c39 0x11144fd4a19892a)))))) (q (q (q (q (q (w 0x286e082819893f7 0x16a250ec65b0f01 0x28863128a1f846a 0x288e30382d50bf5) (w 0x1dca349c6930755 0x13944fa4a2593fa 0x28a60da871c944f 0x1442515c4f30c41)) (q (w 0xf042ba4a2d82c6 0x281e503871c945f 0x15624f7c9ef0e39 0xd02518c5570932) (w 0x106c2834a3386ca 0x28de1e784c4946b 0xe3a51cc1dd11f1 0xea42b24a3b8642))) (q (q (w 0x240e06b89028acb 0xb9a2b1c1f30ac5 0x7b411342e783e2 0xf561d183d4844f) (w 0x93a172c1f105c9 0x7bc129424f83de 0x9460f7825084a7 0x892245c3a70915)) (q (w 0xe8c1ec422583da 0xb8e0f882e287b3 0x2122206c3a50819 0xe244b34849874a) (w 0x256e1d3895a92cf 0xf5a077c1f301dd 0xe2447c43d78746 0x20f6332883c947b)))) (q (q (q (w 0x165a201c39f0805 0x15a42cc45978ad2 0x180e2b686028b33 0xb32167c1e9059d) (w 0x79410842cd83d2 0x7ae0f585608423 0x2652270c11309c1 0x198442c45618712)) (q (w 0x2656330899c90b3 0x21aa433c1e910cd 0x18b448a486b9196 0x88e0fd8222922b) (w 0x21824cec52d136d 0xdec437486191d2 0x24be0f3892e90df 0x12e24dbc385061d))) (q (q (w 0xe044d945338a66 0x28fe33285429367 0x2712520c5350a8d 0x14dc0cc49c58a7a) (w 0x291633085d69487 0x2382523c6170cb1 0x101c47d4a4991be 0x238647188e091f7)) (q (w 0x2475c8a111d5 0x19b4000466b8cd6 0x19b633a81f48003 0x7d233ac67703e9) (w 0x19ec0fa46778cf2 0x19e634783aa83eb 0x18621d5c6910755 0x1abc30c467b8d66))))) (q (q (q (q (w 0x1a3e35a869e8c33 0x1862339c6b50ce5 0x1adc33a46198d6a 0x19e635b86788ceb) (w 0xeaa33bc6b10ced 0x1a7433843ab8d56 0x19ae34e866a8ce3 0x19fa348c69d0d25)) (q (w 0x1a2c000467f8d16 0x7b60f680148003 0x520fdc1fb0029 0x7bc00a41f383e6) (w 0x7c60f8801483df 0x520fcc1f90029 0x1d5c00a468b8e36 0x1a763b180148d27))) (q (q (w 0x5234fc75f0029 0x1d6c00a46ab8dfa 0x5635f80148d5f 0x80a003c0070405) (w 0x44101400d801a 0x80e3a382028023 0x7ae2b383a103d5 0x7ca2b3c3a90ac5)) (q (w 0x1c9c34541f38752 0x1a4e3ea86928d17 0x1a7a34ec7e10d39 0x1c1c355469f8fba) (w 0x1abe3ec86ae8d57 0x275a00ac6c90029 0xdfc48a46b18a76 0x1ace29a89ba86ff)))) (q (q (q (w 0x271235ac1a31365 0x10c42a846b78366 0x141c4da849b0d7f 0xee423f85230bee) (w 0x2422364c76f0ac6 0x1c0f846fd8042 0x114c2e9471b801a 0x1bc128474788c2)) (q (w 0x1d6e12d82508eaf 0x1d7e00580e112c5 0x15423b1c34d10f9 0x19ac34247478e8e) (w 0x263c31589fc8d0b 0x104c50187810ee6 0x17f42838a07080a 0x1dec3bc876f0ac6))) (q (q (w 0x14943a349158a4a 0x12d4083871c8e8f 0x1b8447189b38c26 0x1dcc3a384cf09f2) (w 0x1de448a84770906 0x28743be47478d92 0xad4003491588c2 0x1df43b585e7055e)) (q (w 0x1e040f88a1d0cbe 0x181c30d8409082e 0x17dc2fe850701be 0x1dc24ddc76f0866) (w 0x74c20286c1012e 0x271c0a586ff0a1a 0x149408389ab033a 0x11dc4d949d78342)))))))) (q (q (q (q (q (q (q (w 0x13e43b986e11376 0x24542a88a03099e 0x158c3bc87470c92 0x1b2636485250ede) (w 0xd141a084090eb5 0x124c4d047478a1a 0x17e424a85fc8eb7 0x148c21289b4922b)) (q (w 0x1dc24d0c76f0772 0x1b244d089b38b9a 0x26ee08389c69343 0x1dbc1dc847f1341) (w 0x292e1ab866e9343 0x1df250bc605142d 0x87c18e4a4d8b8e 0x7ac00086a2949f))) (q (q (w 0x118c0e985568d47 0x1ac1284a518a5e 0x29561ac838c94a7 0x3400880070e75) (w 0x29660d689aa94af 0x65a52dc2c10631 0x25c10f88a501fe 0x1c7439d86ff034a)) (q (w 0x23a40a5816302be 0x1dc44d786c113de 0x141c244850d0b9a 0xff42144a5d8a4a) (w 0x1c7404b844914ba 0x26bc36085cd0ee2 0x28f43b585c70efa 0x67251ec6c90a4a)))) (q (q (q (w 0x18ac32c4a5d821a 0x298603480ac94bf 0x17d4531c231062d 0xe6c4ba89890576) (w 0x16142fa83169313 0x26242a786250c42 0x141c32c86170ece 0x1dec315841308c2)) (q (w 0x26ca532c525135e 0x1b84083819d012e 0x155c0d081db0e3a 0x14944d786c114ca) (w 0x1df44b3898494cb 0x1dec21f846308c2 0x297c3c049678f02 0x279c2864a678ef6))) (q (q (w 0x6844f3843294d3 0xb74494894293cf 0x14144eb87691253 0x1c74534840913ce) (w 0x68453386170ece 0x13e437085250aae 0x29943b589670aa2 0x141a3b4c7810a4a)) (q (w 0x280c24189678826 0x1da43b949d78a4a 0x26843648a3d13ae 0x279e1e984cc8ed3) (w 0x120c283840511bd 0x26843b4852511c6 0x26862778a168ed3 0x293250bc45b0aad))))) (q (q (q (q (w 0x1b263b486c9143a 0x28ba3b4c9210ef5 0x1dbc45b49218abe 0x28761ac8640916f) (w 0x215a51ec0ff0995 0x17fc2f548578582 0x29a634886a694cb 0x1dec535c62f0cb1)) (q (w 0x364038873a94db 0x13244f885070a16 0x18c432c4a6f88f2 0x29ce2db863e94e3) (w 0xe6c1cb82610575 0xabc1b1839894eb 0x13bc45b855494ef 0x286253cc76f0772))) (q (q (w 0x11c44da8a7b8bbe 0x141a53ec4ef0aa2 0x29f4506c431141a 0x13bc45b8a390aa2) (w 0x28e653c876f0772 0x196253cc1070339 0x29fe3b98a7d8c1e 0x1de4540c60d0cb1)) (q (w 0xff40a5850c9507 0x183c51c8a6c950b 0x22dc2778a6f0ee6 0x1b243bf876f0772) (w 0x13bc50685509473 0x52c3584a0d8772 0x13bc537898e950f 0x1dbc506876f0772)))) (q (q (q (w 0x284a45bc8b71472 0xa4266498f81c6 0x28e611d8146941b 0x32544c1190995) (w 0x10640624a8b86d6 0x279e08e89e6951b 0x512354c66f0d51 0x11142a34a8f9206)) (q (w 0x2a4e315877a9523 0xd0a54ac3d30995 0x3842454a9782b6 0x1a342ab4a998a1a) (w 0x1d7e071875e9537 0x3540a44a9d8916 0x22da06ac397028e 0x2a7e2a8846708c2))) (q (q (w 0x384550c40d0a19 0x2a8e4da848b0016 0x1512552c2dd062d 0x14a41dc4aa78a3a) (w 0xae41cd4aa98a56 0x2ab622285449557 0x132a534ca690b2d 0x1882557c3cb09d2)) (q (w 0x137c1dc4ab1899e 0x47454a4ab389d2 0x13ec27983b8952b 0x126420d883289e7) (w 0x2ad62d186249067 0x189255bc1850291 0x182c3104ab98b3a 0x2a6654c85069577)))))) (q (q (q (q (q (w 0x176c1f2822d14d1 0x151c28a85190bae 0x15bc3b687770a8a 0xc72116c781088a) (w 0x46431284cb0b0e 0x8b40d786e1157b 0x183c3b986110ece 0x1dfc2e3877d0cb2)) (q (w 0x2afe0ac850a845b 0x171c3be85b70459 0x133c520422d8f02 0x1b842768a7e9583) (w 0x1df42228547035e 0x1dfc11684cf0b8e 0x1dd43bf8a830ef6 0x8b63bf89a70e3a))) (q (q (w 0x189253fc3f10c49 0x154421f8a8393fe 0x1df43c0877b0b6e 0x1dfa54fc22d153e) (w 0x22dc55c87791502 0x269c1168a9f0a4a 0x183c53649a78efe 0x8b44d384e50ee6)) (q (w 0xbf4305422d8efe 0x2a7e2cf8624934f 0x22da561c045028d 0x280a45bc3b5076e) (w 0x182a562c413082a 0x1372563c5a903fe 0x2b262cd877d088a 0x17f2565c6070c41)))) (q (q (q (w 0x16dc5224acd8912 0xac42f34a45888a 0x166c2b14acf8b82 0x186c52285f70efa) (w 0x2b463bd876f0b22 0x2b4e2fb85c70ac5 0x1b0415b8acf14ad 0x2b5621f84470bce)) (q (w 0x1df456986070a82 0x107c2678ad11422 0x8b4241876f1566 0x27ec5264a118f02) (w 0x28443b986130ef2 0x3fc52149fb8eea 0x158c2bf84cd1423 0x6bc3b7861b0bee))) (q (q (w 0x2b52568c4ed0dc2 0x11143be8ad30c0e 0x1c740d78ad11582 0x142c20f86e10296) (w 0x1dbc2418ab309da 0x1dd422289fe883f 0x293a4ffc77b0b6e 0x13f439d8ac1822a)) (q (w 0x142c1d9815d02b2 0x187c302876f136a 0x1de430b8767084a 0x1bfc20f87730c26) (w 0x8b44fd85130a3a 0x482568c9ff0eea 0x143420483b909f6 0xc5c10f873b02ba))))) (q (q (q (q (w 0x122430f85f50632 0x1d9c3b78ad10922 0x1dcc30987790c2e 0x144c28e86ff083e) (w 0x27fc3ba822d13f6 0x1dcc3098779149a 0x1dd41168781083e 0x27d220fc9fb0a26)) (q (w 0x1dbc2c883eb1592 0x13143c0877b084a 0x27fe4fb861c93f7 0x27ee24189fb0c49) (w 0x29363bc85911591 0x1892564c2dd0681 0x27ec3b98613149a 0x107c3bd8781045a))) (q (q (w 0x297c3bd441f8eea 0x107e20f8a6693f7 0xfac27a882d1449 0x107c364859d0ef2) (w 0xd8c1ca4a4d845a 0x2b4616e8a0494cf 0x29363c08a931499 0x18742ff87690f01)) (q (w 0x8b436484f5149a 0x1da63c08a93083e 0x29363b386150cb1 0x1da4549cab50ef9) (w 0x107c11686c909ea 0x144c53f85508ed3 0x8b436484f50ed2 0xc08f422d883e)))) (q (q (q (w 0x1da611c85a8883f 0x2a6253fc1af0e39 0x18243104ad3880a 0x2b5e24a83b895ab) (w 0x2b662d2859b1211 0x1dc430685cd0ef1 0x8b44d94adb845a 0x2b7e1f8861c95bb)) (q (w 0x2b8622881bf0a89 0x29b63bf8adb14d9 0x13a56dc2fd0681 0x1432571c39b046e) (w 0x7841cd4ae59552 0x3ce07980e495cf 0x19ba574c42f0a0d 0x1762575c293052a))) (q (q (w 0xe542c88aed8506 0x1ab43014aef8c3e 0x11448446038d22 0x132c18e814707a2) (w 0x1b8427681a10232 0x1de452686ad94fe 0x18ac11687710b9a 0x27f43bc4a4d8ef6)) (q (w 0x1b0452687730b9a 0x18ac2a1854108a2 0x8b43b887810ef6 0x262a2a0c77d0eea) (w 0x123c3014a4d882a 0x18142fb42f385e6 0x1322578c47b091f 0x1b843b581191312))))))) (q (q (q (q (q (q (w 0x68453f8a290d5a 0x190c179863c9313 0x26242a283e10896 0x1d9c3b9877b0b6e) (w 0x1ddc32686150c26 0x133c3be85e90eda 0x1e0456e89fb0ef2 0x29b43ba822d0ee2)) (q (w 0x17243b842f38a82 0xb8a179c2f3045a 0xb841a243e185ea 0x1dde3148a808a83) (w 0x1c7439d8a111301 0x23b4285814b02b2 0x147437f85130906 0x1e04536822d0ee2))) (q (q (w 0x2afa179c77505e6 0x184c4fd49898912 0xbcc3b98add0ef2 0x3644e542f38f02) (w 0x7ac2d949cb81c2 0x28464ca86c093f7 0x18543b986ad0ecd 0x173432c87790c26)) (q (w 0x282c360877b0c56 0xbcc11687710f02 0x41c47042f38eea 0x23862928ad28d5b) (w 0xbcc53684f50d91 0x120c1e384c49417 0x1b245058a251453 0x1dec3bc862b14da)))) (q (q (q (w 0x1dc417987810b9a 0x19743c0422d845a 0x1ab23bcc22d05e7 0x1b040d0871d012e) (w 0x26bc3b986e11536 0x139427c84ef0a4a 0x197c3be876b110e 0x1dd43c0876f0cb6)) (q (w 0x1ab611687710ef2 0x1e0432d85c90ef9 0x1ab6356822d0ef3 0x2a4a505c453110d) (w 0x14943c083b90cb6 0xbcc3ba85510a46 0xbce356822d0ede 0x1dcc38e81071491))) (q (q (w 0x1c74370809714de 0x1b042aa81a103b6 0x1dac346846b0a46 0x196c32f87750efa) (w 0x8b43b787810cba 0xbce17987710d5a 0xbca356c59f0ba5 0x269a116c22d0ef2)) (q (w 0x18841cb82f3893e 0x1de62288aa68edf 0x1bfa512c36511d1 0x126c3054a4993ca) (w 0x2842537c61f14db 0x192c52481a103a2 0x1dd41cb81a1045a 0x28941164a11899e))))) (q (q (q (q (w 0x1bfc28e86429493 0x192c3bd85b71492 0x28441a3822d0ca2 0x8c415d4a118eea) (w 0x1e04508877c9493 0x23620c808c9423 0x29fe28e8a250dfd 0x6a436084510a89)) (q (w 0xd9452b86ff0566 0x192c38e88e906c2 0xe5c53f839b04c2 0x150a53fc77d045a) (w 0x6841168a938c96 0x2afe3c0877514fe 0xc5c08e85cd1211 0x135416887730632))) (q (q (w 0x75c15686e114ae 0x111422887710d82 0x1d9c31282390a8a 0x192c38e88e9070a) (w 0x1b861ca81a1045a 0x190438ec5ff0c41 0x8b4569c6510c96 0x1df455f86e1068e)) (q (w 0x1e043ba8a1114fe 0x96421d82ba8dc3 0x23a41ca815f0686 0x147437f81d1144a) (w 0x1e041168a7f0dc2 0x1512370ca110eea 0x7b237fc451038a 0x132a508c02b01ba)))) (q (q (q (w 0x9341a14a2587a2 0x28fe28e8a3e94ff 0x24da55fc06f03dd 0xa3c1c649378c56) (w 0x54c0aa800095bb 0xa14144866c95e7 0x14bc29683b895eb 0xd24191838a95ef)) (q (w 0xa1414481f48693 0x29c63068a7095f3 0x2bee008800d0e7d 0x2bea57ec15f0685) (w 0x12442fb4afb800e 0x12644c64aff8936 0x10cc2068510931b 0x155a581c0dd1603))) (q (q (w 0x6d438f4b0588ba 0x2c260d4871e960f 0x1c7a585c36b072d 0xb841a04b0d835e) (w 0x32411b89bc961f 0xdac57d49bd818a 0xfe400e4b1186da 0x2b3200ec0cd0476)) (q (w 0x2b363c4873f10ca 0x2c4e16c86070bf1 0x202a58ac353126d 0x18b431487a705ba) (w 0x2c660348752962f 0x251c46084051565 0x1bea58dc5370e4e 0xc7c4a541bf837e)))))) (q (q (q (q (q (w 0x13344358ae8963b 0xd4c49b893090d7 0x1bec3a981630e42 0x2aa406c89f10e72) (w 0x141c28885130932 0x11e443587350c92 0x23044a387270772 0x10bc58d84c490d7)) (q (w 0x11e4396894710d6 0x117c46087270772 0x117e4a3845508b2 0x10f2435c0d90ea5) (w 0x2ba61e88981004a 0x52c0b089230e41 0x58c1bf87209247 0x24c40a589230ea6))) (q (q (w 0x141c55486fb0a22 0x1c9c39c85d112aa 0x23044a3845f15d2 0x29443585109247) (w 0x248c1e384cd087a 0x117c4a388c115d2 0x248e12185ae90d7 0x58c21187210b6a)) (q (w 0x1ce258dc64f0a02 0x2c6c03a823f1236 0x2554498890100fe 0x10f41e385d10772) (w 0x23f4393864f014a 0x1cd422f89470b9a 0x2304435848308f2 0xf44054843c9237)))) (q (q (q (w 0x2304242886a9637 0x1d4c2e4891a90d7 0x251c4608b1b10d6 0x17244a3445f88be) (w 0x246e102827090d7 0x1d4a58fcab30989 0x2c86460811b023a 0x1c9c06c8ab30991)) (q (w 0x24042d64b23890a 0xee459189a3164b 0xf1c47e85630ea6 0x1c9c46083cf07a2) (w 0x251c205840507fa 0x24c443587350e72 0x20b4592456388be 0xff439388c11566))) (q (q (w 0x117c4988947080a 0x158c39c886b0e6a 0x158e2e6894688bf 0x117e2b1845f11f9) (w 0x20cc21e8ae914c1 0x13142e885070a22 0x189456386208ac7 0x2554148898494c3)) (q (w 0x11444a386490ba2 0x1ce4396845f0d7a 0x117e43587351262 0x1872435c9770be1) (w 0x2844265497794ca 0x12642854a65898a 0x2c8e12185b2958f 0x1e9c0b181610ea5))))) (q (q (q (q (w 0x52c554870d06fe 0x10e42888507101a 0x23042668981078e 0x255422f85370fa2) (w 0x2c964a389310ba2 0x1d4c574883313e1 0x230428180d902c6 0x117c29b87d1128e)) (q (w 0x10e458f4b27964a 0x1f4446084330a22 0x2c7e22f8537128e 0x2ba4594c0a50ea5) (w 0x13044198563087a 0x14dc3e889471182 0x140c59280d908be 0xdfc4064503963e))) (q (q (w 0x13141e38aa90e1a 0x230459387a70a06 0x255422f85370fa2 0x52c4a389310ba2) (w 0x2acc4f84503963e 0x23b42838753080a 0x2c9458f80d90a06 0x14dc3e889471182)) (q (w 0x164430f450388be 0x8141068b1c8ac7 0x17444aa85cd11fa 0x17c41608577128e) (w 0x202c23b864f0ca6 0x120c480845f0a6e 0x173447e88c10a06 0x9042d74ae9928e)))) (q (q (q (w 0xbb430086950cde 0x16542c985f10bd6 0x103c40685b715d2 0x1f3c32786531566) (w 0x11dc3a888030fa2 0x12fc22f85371016 0x240449885d112aa 0x23f446085030906)) (q (w 0x2022176c9470b9a 0x251c17686018b92 0x1e9a176c45f0a6e 0x25da2dac5b51246) (w 0x11dc327865307e2 0x14dc28184831016 0x2c623a8c8c108be 0x1d44491c43d004a))) (q (q (w 0x12144a383c70996 0x248a3a8c8c10a06 0x140c24289470986 0x16d421149239182) (w 0xf443a9806302c6 0x121432789230996 0x24043a883b912aa 0x173447e89310906)) (q (w 0xbb44a385d10a1a 0x1f44460850308f2 0x6522dac45f0a6e 0x1e9c0af870d034a) (w 0x20bc07f80951136 0x10d422a84cb0d9e 0x24043a883b90b6a 0x23f44aa89310296))))))))) (q (q (q (q (q (q (q (q (w 0x17342e8850d1012 0x1f444a386570b92 0x11e4241845f0a6e 0x10d617688c10a06) (w 0x25b222ac9470862 0x164447e89551202 0x11541fd85cd0ba2 0x132c590801f1296)) (q (w 0x102c1dc8753078e 0x194c1768435080a 0x11e424287d1128e 0x14dc46085030906) (w 0x2a459442ed88be 0x23042818485128e 0x90c43587a6886b 0x193c329894d047e))) (q (q (w 0xbb4280880b08ee 0x117c29b89011262 0x23f446085030906 0x173421a809312aa) (w 0x90c4994435928e 0x251c21a860088ab 0x298221ac45f0a6e 0x10f41e384bd0b92)) (q (w 0x17342418479086a 0x140c17684ff128e 0x10d64a385d11182 0x11dc327865312ed) (w 0x24041f888331016 0xee42e688fd0906 0x11e417684350836 0x117c29b87d10a06)))) (q (q (q (w 0xee2176c9471182 0xbd41b94435958e 0xd1225ec26108bf 0x36c0f84503862a) (w 0x17dc17c82e28a6f 0xfa41ec45b58bfa 0x1214300c4cd0992 0x1d4e24185fc8ea3)) (q (w 0x120c2fb82f90bf9 0x226e12a892c90d7 0x120c43582e30bf9 0x10d621984349183) (w 0xc7247ec2970ec5 0x6f44d24901843a 0x24c61e583b89247 0x24240ff82e70631))) (q (q (w 0x8244964933863a 0xa3c43e4209841e 0x251e14886c4841f 0x252e31285910bb1) (w 0x299a4a6c28f1475 0xfac2654955855e 0x264138497787ea 0x28ee2c48566934b)) (q (w 0xc72563c2430659 0x10d2574c933004e 0x232c26684c90796 0x1df422a8820886b) (w 0x143222ac7ad0daa 0x2c66516848b0926 0x143258ec20504d9 0xff42d84b1f8a26))))) (q (q (q (q (w 0x2c96249848a9643 0xcb2593c20d1009 0xd3c1964b298582 0x115a161c37d0586) (w 0x15542ac837d8a5a 0x2cb622b85589657 0x155a597c09304e1 0x2cc617685551416)) (q (w 0x24b2599c3e907b5 0x17b203bc07700f2 0x112441f40798abe 0x196c4f5483f8cc6) (w 0x26405086bc925b 0x1ca404a86ca966b 0x13944504b35966a 0x11242ee4b3785da))) (q (q (w 0xe1c1c1871e9673 0x2cf6050819c9677 0x2c9c3c74b3f820a 0x2d063308a90964f) (w 0x2d0e08686170969 0x1ee439181b30d8d 0x2d1e292850c968b 0x1e8c39481510e11)) (q (w 0x1cd40a887129693 0x27943844b4b8f5a 0x198c4144b4d8fe6 0x2d4632d85d6969f) (w 0x1c8a5a9c4830bed 0x1f0a5aac7b50142 0x1a725abc6d7054e 0x1a5acc00d000e)))) (q (q (q (w 0x2d625adc2a10536 0x1c6a5aec2a10536 0x94a5afc2a10536 0x1c3a04b6184b6) (w 0x1c3454b63801a 0xe145b2c011001a 0x221438f4b6795f6 0xa042e78224910b)) (q (w 0x195c3258544844b 0x2dae2e889b496d3 0x22141c283810f05 0x2d8e0088b6296db) (w 0x22fa4f7cb3b13dd 0x261242dc85b06f6 0x2cee32588bf8892 0x2dbe3de83c10f6d))) (q (q (w 0x1fba5b8c0430281 0x10aa5b9c44708a2 0x195c4ca4b758cae 0x2de607785f896ef) (w 0x1802426c4751099 0x86c18f4b7b890e 0x2dfe2e3856696fb 0x2a4a5c0c3c10f15)) (q (w 0xd841cb4a938cae 0x80a5c2cb651707 0x13545494b878542 0x1cb41c2878e9713) (w 0x1e5c1c287349717 0x2e3e2db8732971b 0xa6c1508b8316cd 0x47a5b3c9ef10b6)))))) (q (q (q (q (q (w 0x283a5c8c4c913e2 0x2d9c1cd4a0f8b6e 0xdcc1a14b6790b6 0x8cc061807b00c6) (w 0x7f40ff80a30502 0x29c1404b938546 0x2e4a10ac2a3042a 0x854151868b0736)) (q (w 0x118c23483b89727 0xa9414f8b64972b 0x2e661fa8a1e972f 0x28825cdc61f0c42) (w 0x2e6c305849b076a 0x2e7e0ae850c973b 0x11d22f7c5ef0e6d 0x1cca239c4730766))) (q (q (w 0x2a4345447594be 0x1c9c48f40a9814a 0x2e86023814094bf 0x18925d1c07102c9) (w 0x1a342a84ba58b4a 0x1cdc5358732974f 0x2eae47f85ec9753 0x2eb616888cf13dd)) (q (w 0x15d25d7c15f0a15 0x196c26e45758c1a 0x4cc11785d889bb 0x18ec39a865b006a) (w 0x1cca01ac16d02d6 0x19bc34a844f130a 0xd6c27c86dd006a 0x1c64290851f06ba)))) (q (q (q (w 0x1cd432d872f0e4a 0x18b439c4035899e 0x133c31241338e42 0xab411c8b6482d7) (w 0xd6e32d8a7282db 0x113e4cd88890f71 0x22262e485cd0b51 0x2d924cdc32916d9)) (q (w 0xe5c1cd82fd04c2 0x2ec61c084cf0c42 0x2ec45d9c2a10735 0x38c1734bb19152) (w 0x16a25dac2f90bea 0x11c25dbc3f10b96 0x1f9a5dcc3b5076e 0xc5a5ddc6eb09aa))) (q (q (w 0x2ed418c4bbd85f2 0x2f063108bbf8992 0x287c5db83f9018d 0xa042e585cf0426) (w 0x18c03481e1054e 0x46c345815d00de 0x18943108bbf023a 0x1cb426784d50e56)) (q (w 0x283c3994bbf8dba 0x174439a87390e52 0x133c31285910b96 0xca45df81dd0d7a) (w 0x2ec44cd83810c96 0x46c3454bb19152 0xc725dfc4c913e2 0x1a2c5e1c21b023a))))) (q (q (q (q (w 0x17aa5dfcbbf090a 0x102428445eb91fe 0x173c5134bc58a4a 0x148c2a88509085e) (w 0x13145e283eb0772 0x9e41ca4bc58c4a 0x2ed418b89a7178f 0x2efc5e2848308f2)) (q (w 0x4825dfc6210e4e 0xc6418b80dd0436 0x17443944bc5976a 0x1cc42bc83c11793) (w 0xe0432a8205043a 0xc2e8840c8af3 0x36c09085110866 0x2f142bc831d062e))) (q (q (w 0xe041948bbf0e56 0x15e631285910c42 0x2efe26283eb13e9 0x11dc24185eb0e6d) (w 0x17442e78731177e 0x135439585ff0e4e 0x188431285790e5a 0x195432884cf0dba)) (q (w 0x2ec4454899b0702 0x201c26a86f28af3 0x1bdc26a880a8bd7 0xe4415f83709763) (w 0xa6c1018b5e857f 0xbe415f83950542 0x252435e42bf862a 0x1cd414182a71293)))) (q (q (q (w 0xb9a5e2c8cf072a 0x2f2e18e831701b6 0x15e6194857911d1 0x45402783f30ab1) (w 0x2d9417d81430292 0xe6c150829b054e 0x18925e6c1db072e 0x52408a804f07f2)) (q (w 0xa9c5b282fb0286 0xe5c1cd82a10536 0x250439c42fb899e 0x18845e285ff068e) (w 0x73437d816b0b22 0x133c5e6872d05f6 0x22142bc86510c96 0x23a41ba83810e46))) (q (q (w 0x1de437d42fb8652 0x6840eb81cd0d7a 0x2d9411c816a8af3 0xe5c1cd836d06d6) (w 0xdb41b58b648ef3 0xecc4e08880910b 0xad41578b64978b 0x2f3e14b85da979b)) (q (w 0x286a5e8c3850e65 0xfac3124a1b8346 0x93429b4bd3898a 0x142a5eac3410686) (w 0xef45344bd78a26 0xe5a1dec569073a 0x7243964a6986ca 0x2bea431c8630d7a))))))) (q (q (q (q (q (q (w 0x1e2a5ecc2b5055e 0x23a5edc797088a 0xacc57d4bdd80ce 0x149c4384bdf855a) (w 0x2f8e4bd855897c3 0xcba5f2c15106fd 0x1e2a5f3c35302a2 0x17fc1804be98142)) (q (w 0xcbc32080e70582 0x39e316835302de 0x26325f5c1510a3a 0xea40774bed89c6) (w 0x28461d38a1081df 0x2d12046c0670119 0x7345854b4590c6 0x2fc60eb89d897df))) (q (q (w 0x1d8a526c3a51499 0x119456747638cbe 0x2fce32d8984959f 0xb0a38dc0110e35) (w 0x196c49b42c38c5a 0x2d0e29d8b42926f 0x1b825bec11d16f9 0xdd41a446e185da)) (q (w 0x297629d8a5c8693 0x2f4a556c6611559 0x2442e4bd389d2 0x2fd645389b490bb) (w 0x23f22b6c56d0c05 0xddc4a646038cc6 0x25360e08a3e91fb 0x19021dec3c10779)))) (q (q (q (w 0x196c2ee4a3f8cbe 0x2fe61bc826e97ef 0x8221bac37513d5 0x14ec53c420983ca) (w 0x2a8e4538aa294f3 0x15e2429c37910a5 0x196c4a545798cc2 0x2c400180b29297)) (q (w 0x48c00281248163 0x48e101871a8167 0x2ab2092c38514b9 0x14d45a0471b8a6a) (w 0x23f633188fc8a6b 0x2a9a556c2f51759 0x197c1ba4aa78cba 0x2d063068a6a86eb))) (q (q (w 0x29aa429c66310a5 0x6a438b4a6b8c1e 0x945064bad901a 0xc0028164941b) (w 0x2ff61ac8a3e97f7 0x2ffe1f583e90c49 0x18825b0cb610501 0x2a9c4004c01910e)) (q (w 0x2422601c70b0fea 0x207a602c2e7000a 0xc62603c7f30782 0x9418e4c0985ea) (w 0xca42e588e89817 0x19443258940981b 0x303e10e8b9a9283 0x29ce2ff8a730e71))))) (q (q (q (q (w 0x30461c086510c96 0x4ec609c4bf0241 0xb9c60886210bee 0x36c17a87350e66) (w 0x9fc18e83171816 0x266c1c0832901de 0x9fe19488e9068e 0x3046006820303d9)) (q (w 0xb9c0018c130bed 0x36c17a825b04a6 0x303c09d83170502 0x94e1cd83950c42) (w 0x5fc5e985c31099 0x1cc30281d503a2 0xafc5da825b00ca 0xe6c18b82811796))) (q (q (w 0x3c08d839505fa 0xc543a98b9c857f 0x46c08e868b057e 0xbf41c085d10b9e) (w 0x9fc47480ef04a6 0xe541948c0d0736 0x278c39542539336 0x195c32a80ff04a6)) (q (w 0x1ca42e7873105f6 0xe0419488e90ba2 0xc745398c0e84a7 0x23a439a873304a6) (w 0x19443258395068e 0x266c60683810652 0x9fe607831c84a7 0x22a215fc4451481)))) (q (q (q (w 0x77435e425384a6 0x111422482fb8e5a 0x278e1328398909b 0x165a539c32911d1) (w 0x162c2fc46a98d52 0x305617e861e981b 0x305e36784490fd1 0xa9c35e84491791)) (q (w 0x29cc12983811152 0x187c17c83189793 0x306e44283969833 0x158c17c8279062d) (w 0x29cc150829b16ca 0x22a41c0899b04a6 0x2f24141864b0bba 0x44349456384a6))) (q (q (w 0xa8414d8b5b001a 0x24621080909337 0x29cc2b189531151 0x142129c38104a6) (w 0x1a41a1438187f2 0x187c24d89a68ac7 0xad42d283950c4a 0x255455682dd0246)) (q (w 0x22a62e588e913de 0x2dfc4d6875f1825 0x187c24d813b0c16 0xe541b0839b0c4a) (w 0x29ce06c834092a7 0x254c15a85c71211 0xc6418b802b15b2 0x172c4f788e91152)))))) (q (q (q (q (q (w 0x254e1c3868a9153 0x243c3abc7570681 0x1cea556c3610402 0x46418c495392a6) (w 0x25064a0872c9793 0x1e0639c83870f01 0x2fca609c48b0865 0x8c45524c1d8892)) (q (w 0x16dc2ec4c1f95a2 0x3400881f29843 0xb440914c23800e 0x309e00881ec984b) (w 0x299a614c203001a 0x12543054c2b8536 0x30be13a8394985b 0x1e52618c361121e))) (q (q (w 0xe143804bd197a2 0x24d435e4c338df6 0x7444548b8d0c96 0x2d9c42d81d51716) (w 0x24d43614c3596da 0x7545c58c35070a 0x16fc1ae8c3303a2 0x2db45b3864b04ae)) (q (w 0x95e42d88a9171a 0x120c1af82e905c9 0x2ebc344834101c6 0x14643c6869102be) (w 0x135426c84d70a26 0x195c32588590a8a 0xd1c5b381a104a6 0x1b8c22887910f0e)))) (q (q (q (w 0x22a45c683890d86 0x2e2c0e681d104ae 0x2d9c42d8c3303aa 0x6845b4425796da) (w 0x95c1c286bd08a2 0x30cc0ea8b8b03a2 0x22a45c68b6d16ce 0x125c5b5425790b6)) (q (w 0xbdc06b80fb076e 0x14341d2808d0322 0x57c1a18341048e 0x7440e682570a26) (w 0x2d9c4f7885b1866 0x2c82046c34716da 0x19441a1850d047e 0xf0425d419196da))) (q (q (w 0x1cc42e881090e52 0x195424185cf0e56 0x76c36e89ef0cae 0x2d9c23b871f10b6) (w 0x2db4046851d1716 0x195432882c10bde 0x27ba12bc4770c72 0x95c19f839504ee)) (q (w 0x95e5b6834710b6 0xd7631d865112d5 0x129420984570819 0xd417c82f70aa2) (w 0xe54289828316be 0x141c1fe835d067e 0x22a44f786bd04ae 0x584453885b03ba))))) (q (q (q (q (w 0x2d9c5e8819102c6 0x144c31d851d1716 0xd60468b6d068e 0x157c046c5cf0f25) (w 0x2d7c16c87990bda 0x194419f82c1072a 0x5844538bd10caa 0x221c2a84257870a)) (q (w 0x9dc1ca42f7880a 0x64401a825706bb 0x18e4289834713de 0x2db45e8885b0c76) (w 0x6462e889ee806b 0x1ca212bc2a10729 0x29821afc78b070a 0xe1436144a5893e))) (q (q (w 0x2db45b3884d0892 0x16fe42d88a9171a 0x2bba2f7c5b717a1 0x216c4548b8d0c96) (w 0x192c4b283948c73 0xd1c4548b8d0bde 0x2db45b381dd0b7e 0x27bc2e8835f10b6)) (q (w 0x1cc41c287928c77 0x2d9c0d0871a8d13 0x216c4548b8d16da 0xd631d8b8b006a) (w 0x27bc01a85d106bd 0x22a42f78b8c806b 0x7745c545ef90b6 0x2db45b384450b7e)))) (q (q (q (w 0x16fe42d88a9171a 0x2e345e88035126d 0x2bf231dc85b1152 0x24d642d8b6d06ca) (w 0x5bc07480ed00ed 0x192c2eb407782e2 0x17bc42d88a9171a 0x3a60c8835f0b7e)) (q (w 0x1cac08483bd0971 0x195407485951406 0xd7c4548b8d0cae 0x1484289871f0322) (w 0x2e2c0ed86dd0a3e 0x24d4619863b0a3a 0x3a65b68b6710b6 0x133c07485cf0e61))) (q (q (w 0x14745c589ef0aa2 0x24d4619863b0a26 0x192c49c862081d3 0x153c2f780350ca2) (w 0x18ec28e8b8b01d2 0x2db45b389351866 0x3b624189f081d3 0xe14361809716e9)) (q (w 0x5bc1e0808c82df 0x7742df89ef0f1a 0xd7c42d8b6d16ce 0x23607483850322) (w 0x5360a7814d0001 0x5340cb80ff098d 0xeec1df83c50d2a 0x1e4439e81a10cae)))))))) (q (q (q (q (q (q (q (w 0x2d9c0ee86c3012e 0x14840c8835f16da 0x2342e786890a3e 0x1e1c42d89351866) (w 0x10ac4f780e9070a 0x1b0c04b85bf0cae 0xd7c5b68b6703ba 0x3a41c2885b0322)) (q (w 0x216c4548b8d126e 0x1c6a046cbd1006a 0x2345c580e98a3a 0x6441af89351866) (w 0x2e345b68b670342 0x221a046c85b1152 0x40c000414f880a 0x5c60af850c82df))) (q (q (w 0x143419c85ef0c71 0x144c2ff808d16da 0x16c449b863f07fa 0x22a45c686510c96) (w 0x8fc2f7803510b6 0x2ab201ac08d17a2 0xacc1568b65184a 0x192c570408d854e)) (q (w 0xab45c241918cae 0x15e40cbc39b0566 0xd7e12987210cae 0x1c8c1dec359126d) (w 0xd7e0c886bd06be 0x1cca1dfc1630689 0xd7e39686dd06be 0x22a439181c11525)))) (q (q (q (w 0x131e2678ad2878b 0x1c8c1ac872d078a 0x214434543c59152 0xf1439a451f9226) (w 0x1c6c39a435f86be 0x30941b48342878b 0x56c4e984c68a43 0x131e1298721049a)) (q (w 0x1bea2bcc9370e65 0x1de2263c35f098e 0x1b7426388f9039a 0x1c82263c35f0df6) (w 0x26522cac25313d2 0x1cb432b86bd168a 0x14841a245bf8e6a 0x56c0058b930a43))) (q (q (w 0x172c2df45ef849a 0x72c2f745bf91f2 0x131c2ca88f90b7e 0x1b741298721006a) (w 0xd2263c35f0df6 0x1b7412987210a3e 0x27a447c44c7898e 0x1b741af86fb098e)) (q (w 0x1bfa1afc2530e42 0x22a439a86570c96 0xacc61244c791f2 0x7441c9851f855a) (w 0x23e41b284c70d7a 0x16561298721006a 0x4742dfcb890e55 0xd8c6128217063a))))) (q (q (q (q (w 0x1c8401a851f072a 0x1cb437d81bb04a6 0x64435e45ef86be 0x165437d85ef0323) (w 0x22a439a835f0e5a 0x85c18b459591f2 0xcfc1b08363000e 0x1a2c1298721006a)) (q (w 0x165647c868b0b2a 0xcf428f84c70d79 0x1c8401a836502b6 0x642263c8f904a6) (w 0x94c39080350a3e 0xcf22f7c8a90e6a 0x94c39085ef02c6 0x165426386fb11f2))) (q (q (w 0x6422f7c35f0e5a 0x1bec2f78391032e 0x1cb41298721098e 0x23e4454873506be) (w 0x2e3c39a41918b2a 0x190c47c88a9098f 0x1656328864b068e 0xe522f7c2dd067d)) (q (w 0x6460c888f90b2a 0x16561b281570679 0x6ec18c811b0b7d 0x64416d85950df6) (w 0x1cb41298721006a 0x1bea0c8c8f906be 0x1c840d081bb14d2 0x24da2cac8f904a6)))) (q (q (q (w 0x8c41ca85bf868e 0xc5c55688c516ca 0x1cd41298721006a 0x18e639988f91152) (w 0x1af411c816b16ed 0xe5412c808d184a 0x94c3908035066a 0x23e431c88a90e6a)) (q (w 0x1cb41af81910b2a 0x2a940158318811b 0x309418c419185ba 0x1656015821706bf) (w 0x4dc07c81d10575 0xe5c1ca8a73093a 0x1c845b283610602 0x48207cc8a904a6))) (q (q (w 0x265406c872d09ca 0x1af40d0813b067a 0x299c0b6839704b2 0xc6407c820106c6) (w 0x1cd412987210cae 0x187c11a8621099e 0x3e64548b9b043e 0x3e46128aed14cd)) (q (w 0x94c390864b046a 0x187c2c888a90e6a 0x192c610873281f3 0x23e20b6c2830b22) (w 0x1cd2180c8a9172e 0xb4439c830102da 0xe5418b82530e42 0x94c39088f906c6)))))) (q (q (q (q (q (w 0x16a41fa862082db 0x5b60fe816d0b9e 0x262a19ecbf30e71 0x132426688cb07d2) (w 0x192c4f085ee893b 0x16dc12987210ca2 0x18e62e587350e66 0x1a2a31dc0350e71)) (q (w 0x302a321c009001e 0xfbc3124689804e 0x273c39646ff87e2 0x139427c81208ef3) (w 0x1bec1b28a9690a3 0x1c84396808d0a3a 0x29b249ac8f904a6 0x48418c8c1905ba))) (q (q (w 0x24d427284f912cb 0x18ec12987210c3e 0x187a4b5c68b0e72 0x259627284f912ca) (w 0x273e16e82d10c15 0x17fc39c863914d9 0x25ac30f89c30c76 0xc5a4b5c2530e42)) (q (w 0x29b44e782010b2a 0x25ac0c8861f0936 0x25ae31d82530e42 0x87c5cd88a911f1) (w 0x152c28549d38436 0x2324f0c48b09fa 0x2784277872d0a3a 0xe6c19b83650df6)))) (q (q (q (w 0x5b45b28239072a 0x6441fa88f91152 0xb4418e8115023a 0x18ec30d89d3062e) (w 0x1da2046c2530e42 0x2342e782810602 0x1a244e9831705a2 0x1ce431d82530e42)) (q (w 0x2364b583f50c36 0x28c3998a0f0d79 0x192c2d482390502 0xc0639a83f50b22) (w 0x5b4180859f16c9 0x1ce42e887290b96 0x234345896b0c36 0x1c8431d831705a2))) (q (q (w 0x214449a416d84a6 0x1ce431d831d02da 0x3e20b6c08d0d16 0x23e456c8735171e) (w 0x23430d87390c76 0x1bea046c96b02da 0x172c60740f993ca 0x18ec4b5808d0c36)) (q (w 0x18e4305408d82da 0x16a42ff89c3076a 0x1c842e786250c42 0x172c39c863b04a6) (w 0x17fc5d5416d811a 0xb042e786210e62 0x84c55283170e6e 0x1c8432a865102da))))) (q (q (q (q (w 0x5b6046863b04a6 0xc0617984950a15 0xc5c1ca860b066e 0x8d411c8aa50c73) (w 0x1884129872103fe 0x18ec0b688f90c4a 0x58c3454769811a 0x1ca459d8732926b)) (q (w 0x273c35e83b51112 0x299c46282ad0506 0x1cd43b4890f16ca 0x23e445486210c4a) (w 0x94c390808d02da 0x2d92046c7390c76 0xd8c1b08b9d0432 0x18ec12987211152))) (q (q (w 0x1da606c834482db 0x1c8404682db0632 0xcfa046c63b04a6 0x46436e496b85b6) (w 0x27861488b3893a7 0x1a2a507c2910d79 0xc5c18c802b01b2 0x94c390806f0676)) (q (w 0x2502549c08d0c76 0x17e445a85ff12ca 0xc64015856702da 0xd9437d8739068e) (w 0xd845b282350432 0xd0412d827d11f2 0x23454982530e42 0x9420b6c63b062e)))) (q (q (q (w 0x9f412d816d0016 0x94c39083170682 0x5b6549808d0c76 0xe5412c851f1491) (w 0xcd413e88f91152 0x2506537862484fb 0x147c15d89658472 0x22a41ca825916be)) (q (w 0x190c19a82d105ba 0x1c84046816d05b6 0x276a524c63b04a6 0x23fc395823d0782) (w 0x1cc4394811d003e 0x173c2e88bd5184a 0x292447c824704ee 0xcd4321827d063a))) (q (q (w 0x2a4c0b682dd05b6 0x18ec12987210caa 0x46c18c408d811a 0xc7410c8c2482db) (w 0xcd41ca427d8632 0x276e5f9873291ff 0x159c524c4bf1359 0x29b4128800b0242)) (q (w 0x85c312861f0276 0xc6410c82350426 0xd845b282310736 0x36449a4a9386c6) (w 0x85c18c8a93068a 0xc5c1b1836116ca 0x2a4e2d28940926b 0xb743108301139d))))))) (q (q (q (q (q (q (w 0x304a180c935066e 0xc0444384ef09ca 0xb7416d83370c86 0x29bc54f4301926a) (w 0x183439886438b3e 0x1cdc39c808d1362 0x23c41b1836116ca 0xc04176872d05ba)) (q (w 0xf043944301926a 0x1cc430a8474926b 0xc0438f808d0b8e 0x1ce4396865d05da) (w 0x11d647a87368603 0xc0439a851d0af1 0xd9437d83470e5a 0x8dc06a43018e72))) (q (q (w 0x3560ed839b0aaa 0x27c22bcc1db0735 0x27c6536860b092a 0x260a54bcadb1399) (w 0x1b72569c06f00e6 0x1b6a56dc6ed0a76 0x4436f4ae18a4e 0x672576c007001a)) (q (w 0x1aba257c655095e 0x2bbe008800d000e 0x2bf6008800703dd 0x4400680070e95) (w 0x1fac106878a9643 0x2dae129833096d3 0x25b62af861512d9 0x8b25b6c2d3062d)))) (q (q (q (w 0x94c42f48e791ce 0x2dde04a890696eb 0xcc25c2c8491531 0x11941dc4b898c66) (w 0x18bc3d544658dfe 0x185440e4b8b8c62 0x43408286ec971f 0x4400388909727)) (q (w 0x41c3d24b97801a 0x1e325d5c6e50e42 0x2f465c986e3020e 0x2f560d581af0d9d) (w 0x1a4a605c00d0029 0x304e0068011000e 0x241a5acc01116b1 0x1c8404a8c33841a))) (q (q (w 0x1cca61ac6c50f52 0x30de12186d3012a 0x142a61cc09510bd 0x30ee2418433093a) (w 0x30f61f583f51059 0x30fe1f383ef1059 0x36c0f8840b177d 0x3b441685fb0afe)) (q (w 0xee4526849f0eb6 0x257461d8983187a 0x2936241850b0866 0x24b2216c53d0859) (w 0x16444d492d84a6 0xcba02cc27104da 0x6b41c5489b84a6 0x8ac2cb4c418642))))) (q (q (q (q (w 0x2843f4422b8ae6 0x310e05089068b2f 0x232622c0951081 0xe1c046437b86f6) (w 0x184430b87fe988f 0x2ac62ff8ab09893 0x20c64b488310f81 0x217c3ca820d1031)) (q (w 0x92c2f7496984e2 0x3bc1284c4b86c6 0x313e1568398989b 0x1caa628c3c10855) (w 0x14543484c53812a 0xd561aa8a4a98ab 0x23d63ff890b11e9 0x15b22b8c5710bb1))) (q (q (w 0xe2c28c851505e2 0x16dc31589370c7e 0x146428a869485e3 0x15b628c8c548a2b) (w 0x17f2525c7630f49 0x16ca509c2df1426 0x199a2d9c331150a 0x166c30f4a8582aa)) (q (w 0x315e27c862098ab 0xd3432f82530715 0x316e0a8870a98b3 0x18b462ec2530cb1) (w 0x318622e855898bf 0x2e52631c5d11141 0x31962ac85550a5a 0x180a633ca511382)))) (q (q (q (w 0x319c3854c698362 0x6c40d387f50d9a 0x1bb43e681a1036a 0x52c44d4c6b835a) (w 0x31be1b6874e98db 0x1c2c29381d510e1 0x31c63e6814b02a2 0x173c3fc861518bd)) (q (w 0x172c3fe4c738f1a 0xe6a639cc730cb6 0x31cc3d24c75839a 0x7545984c6398c6) (w 0xbf41b84c738a4e 0xa8414d874e98ef 0x238263acc7517de 0xdac63748e1876e))) (q (q (w 0x31e60ea839698df 0x156263dc353126d 0x114c4e04c7d972a 0x2f9e1298be698ff) (w 0x115c2a84c818c5a 0x318e63188009907 0x321654d84ef0aa9 0x15542ab84f11729)) (q (w 0x5441298a1a990f 0x322e14787629913 0x9b4646c30d0659 0x1fe42e387fc991f) (w 0x323a649cc8b1923 0x18546494c8f84a6 0x1edc635878d06ea 0x1e943b988010e56)))))) (q (q (q (q (q (w 0x31ac3b14c9398c6 0x325e2e487fc992b 0x324c4508c95051e 0x318c3b987a50e56) (w 0x1662649c7b71002 0xf7e2bb857b07be 0xcb22bbc62d191d 0x317c3d2457b84a6)) (q (w 0x9ca2ccc8010cba 0x20043168253191a 0xa2c097832c98bf 0x1fdc3e58c97050e) (w 0x1f9c31682530e9a 0x26c04e80a10aee 0x2004631877318be 0xa1e3c685990f4a))) (q (q (w 0x2a12145c1d10d99 0x19b4199857782a6 0x82c186c30d040e 0x1f2c199c27304a6) (w 0x1dcc129874d0fee 0xd3c1a8878d0c5a 0x9b41418392950b 0x1f2c1864c5f84a6)) (q (w 0x18b4129874d0fee 0x1b340e88c5f013a 0xd3c3858a85012a 0xa1c1a3835306a2) (w 0x318c3b9878d0b32 0xa1e64987a51002 0xa1c186c2430ff5 0xbb463187730f4a)))) (q (q (q (w 0x3242143c72b0fea 0x196c2ccc273041a 0x221a542c78d0cb2 0x1b3462fcc6114a2) (w 0x2a1405080950fce 0xcc41a9870b03aa 0x31c431682530f9a 0xd3c19943318e56)) (q (w 0x18b41298b6b06a2 0xd3e20a88868667 0xccc05085cd0fcd 0x1f2c19886150ff2) (w 0x31c43c6874d0fee 0x149444343318e56 0x7746308b310667 0x9bc148859886a3))) (q (q (w 0x22841a886cd012a 0x1e3412987cd0662 0x20043b9830d0e56 0x1e946318c93050e) (w 0xc364438880850f 0x14bc22b88870ab1 0x14bc44343318a5a 0x2a6a2ccc5570ab2)) (q (w 0xa343fe86cd03a6 0x1caa542c7cd051e 0x322c3fe4c6397a2 0x175c2c982f098e3) (w 0x1ff43fd84450b6e 0x1f2c2e785cb0ff2 0x20041a6866504a6 0x1fd40da85e90f4a))))) (q (q (w 0xbc639585d10fce 0x219c104828904d9 0x2e24175815502a6 0xd343168253065a) (w 0x172463841538486 0x1cac0da87a51002 0x82617887730fea 0x171c3fc815310dd)) (q (w 0x1fec1218bf9050a 0x1f9c05087f70f96 0x1cac17887730412 0xc0c3fa88010bd2) (w 0x1ff20a9c7a5050e 0xbc43b98153041e 0x20041a6872b036a 0x54e3d287f50cca))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(14,70427603630808318149271692),(25,136127569817955574348880391086603411529738),(26,12214837311),(27,106115020251296),(30,62870636635062723996123271),(44,1115127104774152607910333941118177508008804358),(59,1115162494804906071278595680189183790239850502),(60,36876591452328371157786674),(70,516126),(72,995390086119030925),(84,932325396946477086),(88,113261375783055),(89,117659959230615),(106,1013428676367556761),(115,31240529334034216348986673082151444506),(116,4612194978516896579613),(118,133605160050823),(119,1859759),(121,64383048328715367900954771),(124,386275982495389233176312545310),(145,98968060395688),(146,391843406298734606),(151,16616688732438838669006218255830958086),(152,8302007728900605739158),(153,12483256350),(166,123615100178952994481725446),(167,1013429227063173314),(169,8966126543799600201793),(181,1900633),(182,118209782366355),(183,1012654900665982928595003260938),(184,120959836577949),(200,133603213631623),(203,869297543158308894),(223,702614870398582801),(245,194621209362531),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(257,107214464712872),(263,38689795484595757036986400),(264,10847144912192706764806),(266,788223404620783751),(272,1035927981531660455),(273,8486326532155951661190),(274,55012618834602977764950150),(275,1035927981531652230),(277,1621361293842251815),(278,95663820357678),(295,102266259734699),(296,95669055742090),(297,516155),(299,106115489980585),(318,1040434330542112918),(319,1099010262756090006),(323,117660227911766),(325,7896075746796993429520),(350,1080969475564880016),(351,4722875442959758254112),(353,562982392705753130),(358,11289920813158069854226),(359,11289920815357093109778),(369,837769598330101906),(370,1089971177462849682),(371,1089973376486105234),(374,1835103),(377,134706416558269),(379,8302025739450422223042),(381,869283245211238416),(384,1008912432088178718),(390,8892344065607838744736),(408,8302030242499421012125),(409,123709890961602),(414,508965587134054430),(420,4722659249284574347289),(423,1013431426757517506),(424,8301967184957745012831),(426,123617277192009961460531234),(429,4612235521361185693756),(430,106115489980587),(431,842273747176325270),(442,563014830916116539),(445,532543),(446,8302030243599805333661),(447,4612167936026263920666),(448,1049431082355728518),(469,14794739153262386675778),(478,4612194984015327404061),(479,102816283967627),(482,8854874055127276453918),(490,1035945575865450695),(491,977398780709625990),(492,1035941177416278150),(493,1035945575462789254),(495,108807677701377810869059622),(496,851282596369686674),(513,1486246156249423882),(515,12885680192),(518,113263389532298),(527,819738705199775883),(531,508960089509019718),(534,355825057190371342),(537,14094540954),(538,1040449725516693654),(541,14496964777),(551,15033958529),(554,594267440327710129784495808526),(555,1013426478418354370),(559,864795044317855900),(562,1085484072456175761),(569,1080987069898670224),(570,73144735016182765631029278),(581,1089988771796639890),(583,133605831123154),(590,995413729243398294),(592,121508719665298),(594,74055635756518081612677320),(599,35969011513273277734969358),(606,864795044317896860),(611,131949784834078),(622,563012083009781840),(624,118211795427475),(633,119310703411353),(641,6899906535768877908119),(650,123315045737123898500644930),(655,7121285486199533084817),(656,6899906535768945041562),(665,4353868498943659786262),(666,508960090113040416),(667,873796744135131270),(672,1094477525197996179),(688,783705505234690097),(689,846779545692528779),(690,16242229475),(691,1884387),(694,122408351372412926619615298),(696,38690017061723814897672240),(698,517971138665267270),(699,117570471193471488694116358),(700,123708011577497),(701,549472143847866410),(714,842273747176317063),(715,8265069139324829949967),(716,1013424278388080797),(726,563012083009732682),(729,544730493471110185771657027626),(730,8966135548799832473746),(735,851249056633938012),(757,1008889886528970839),(759,1094478076094898346),(768,8486470663288824971398),(769,4612194960923368357905),(780,14352102880380696838198),(796,606663766383208505965240778918),(797,12214329374),(801,133056410583209),(819,14351864145614343323654),(820,6604465837232600956950),(821,14942159955973048975366),(822,14315123789751604543522),(823,15089887040847405711394),(824,3318025),(825,3186967),(826,14499591230488700059682),(827,14647165183078376472610),(828,14499591248083033849922),(829,15053079155181659799606),(830,120960171851915),(831,3350823),(833,3186995),(834,11326598117525976858630),(836,12282093703),(837,80273610948638),(838,1085491219483205826),(839,3187043),(840,14942313105852063088706),(841,1035908187906162790),(842,15052993570294320398402),(846,1089951383434608754),(847,1080944184179867760),(849,282281160218219458583758716934),(852,259998239548003133278107533346),(853,702641815480746012),(854,1080992017499406505),(855,80273610948714),(856,391843406298734618),(857,508960089509019662),(858,391845605254864921),(859,3579024168757156331537),(863,1013430876934627531),(868,1094498417932353582),(879,684627416971264024),(880,1080987068824666158),(894,1035923583082487945),(895,1712329),(909,508960090381475872),(910,1769589),(925,783706608773414958),(927,819735405792378934),(928,837749804301860922),(930,7969961829225159319755),(931,8117490733172097663130),(933,927821796849270862),(935,963869287847886934),(936,8486470661086043594886),(937,133605831139506),(939,6936818042713322913963),(941,133605831188693),(943,116011027513491),(945,562985691509030944),(946,98967590600828),(948,842270998262898835),(951,1089992620355625120),(955,4722929496051898105918),(956,8264650311160379858974),(960,11677958207),(1046,133605160050886),(1047,8264925050529462878257),(1048,8855301942176215605295),(1049,121510599205058),(1050,2287612463763440263185),(1051,4353895526037841174575),(1052,783720353071489158),(1053,977399330331181209),(1054,436897547735801887),(1055,508963937799643153),(1056,3468280637427441385486),(1057,436884900063395854),(1058,8855473062466563088465),(1059,1080943081916342302),(1060,119311240405195),(1061,954878033860771985),(1062,7121168354119737008158),(1063,3800308532600855978026),(1064,1013429223304609926),(1065,508942495779250208),(1066,8855139778499468304443),(1067,12281339927),(1068,4169401061505165893649),(1069,12886392895),(1070,968386083359498375),(1071,3947882487389555646478),(1072,6862972480582209224718),(1073,123154966519841),(1074,8965991420966902775942),(1076,4169256928722152669222),(1077,133605831139509),(1078,28412044404924499361996814),(1080,1013430875457847450),(1081,15571017881),(1082,4722659249833994616863),(1083,1013424278857842841),(1084,1085491219751624864),(1085,963850593868234838),(1086,4722659249834732945440),(1087,132504104542368),(1088,1085491219751575712),(1089,905311496300560520),(1090,869298643206905886),(1091,123709622419650),(1092,128106997809320),(1093,86322065752122),(1094,80273610948732),(1095,864771402066083904),(1096,1008886590141939808),(1097,869296994744795292),(1098,1013431426220679362),(1099,120960172269722),(1100,105558351282222),(1101,549472143847866394),(1102,972895731106586831),(1103,14362312799),(1104,14362984543),(1105,107214867234971),(1106,1094477526070509718),(1107,1802435),(1108,16174817343),(1109,963875885588340800),(1110,117659958960158),(1111,869298093920985248),(1112,1040432131183337622),(1113,16376324249),(1114,133605159698599),(1115,1013427025824710702),(1116,8523265060698026549423),(1117,38690238436167346182168605),(1118,14315123807345938333762),(1119,38690238422652148045447185),(1120,8966135551548611543186),(1121,103366643761291),(1122,106115422896301),(1123,846779546229497995),(1124,118761685434515),(1125,14430003350),(1126,1089988770453708864),(1127,132504104698031),(1128,128101427052646),(1129,869292043183980590),(1130,1049456368438526038),(1131,123708011634841),(1132,1085473625686253728),(1133,131951596937240),(1134,15571099863),(1135,113261375381550),(1136,1089994819244777677),(1137,117659421892654),(1138,103916131229862),(1139,102266259095598),(1140,12483674175),(1141,529900599445647248913774854158),(1142,120960373612683),(1143,14362894431),(1144,100617327435806),(1145,85766269542459),(1146,599227661268402925166247198782),(1147,8486340029205837258813),(1148,12886327359),(1149,64684615430580104554086422),(1150,4169256924873861890073),(1151,869297544433631403),(1152,127005875363990),(1153,116560246309013),(1154,7563885732483294199948),(1155,216198623187427342),(1156,1035923583082487942),(1157,133055269232743),(1158,1035930179346415643),(1159,869297544702107818),(1160,102816619348115),(1161,102816619372691),(1162,133605831123122),(1163,10335445067),(1164,6494024117452704669832),(1165,752135225852944398),(1166,972895731307823254),(1167,123709890822338),(1168,35667554911710855496917071),(1169,4722659249284238778385),(1170,38690238463185095320100893),(1171,3947882487389488463886),(1172,8965959893570152513674),(1173,123709555318944),(1174,563014832191422523),(1175,2170465435547780508135207559380998),(1176,8523364152535621886146),(1177,599232499111764944048062873734),(1178,927798153926205470),(1179,563012083009683516),(1180,9039481125597648617532),(1181,1008927826727501980),(1182,7121280980950436905116),(1183,1085473625552003228),(1184,16242245812),(1185,1094477526070542490),(1186,38690238463189494440665117),(1187,6862837375892594237487),(1188,43526052381573458942099486),(1189,972846246572949552),(1190,4612122919274195460125),(1191,4169243409676597600270),(1192,3800308532600855977998),(1193,783706608773414975),(1194,132504104689837),(1195,120960373448851),(1196,7785075503138874343474),(1197,1103514963975757970),(1198,1597594),(1199,1013428677307285664),(1200,1085491220020134095),(1201,842270998531358858),(1202,133052988006569),(1203,120960373629133),(1204,69519949521939623533993998),(1205,846779546565165203),(1206,4243233079294842822703),(1207,954876934080757954),(1208,7084252354570109820987),(1209,869297544030929050),(1210,12953428128),(1211,128107534688406),(1212,62262557681484516899020814),(1213,1013429227600052418),(1214,972895730905194646),(1215,1013428127551529110),(1216,968389382498336903),(1217,133605092835482),(1218,4722929494952654798896),(1219,4280162591290069311543),(1220,133605428011155),(1221,995414828352340162),(1222,1013431426757492930),(1223,14161469587),(1224,1049462422732611744),(1225,936862535503896711),(1226,4169401061505165950993),(1227,1103487474507022492),(1228,7822338328240803946633),(1229,8486371567602402451558),(1230,8855450584058294812829),(1231,133605160050838),(1232,1094507216106168533),(1233,133605831123098),(1234,2914864813214439620625),(1235,134706416484541),(1236,5718914035301942026262),(1237,3210012709596625584153),(1238,1094498968359362743),(1239,1013430876196315281),(1240,4612235522459623473214),(1241,127005270589486),(1242,990907380568522946),(1243,4353683833214512390166),(1244,4501537040869876047934),(1245,28412966760142583349092377),(1246,62871485144761566481203340),(1247,106115489833113),(1248,1013429226861772953),(1249,134702725243050),(1250,2914864804417272758289),(1251,3468253615829677219862),(1252,5756068777307792465944),(1253,1040449725315375251),(1254,1099011914909311159),(1255,1103498469489172659),(1256,28412671625748202878320657),(1257,968374535332282392),(1258,3579060197554175295513),(1259,133605764030669),(1260,106114214789265),(1261,563012081197383710),(1262,38689205319405182029922321),(1263,1035925232752582790),(1264,4722875446807444709393),(1265,869291496716894349),(1266,38690238350587407785787421),(1267,1040449725516931207),(1268,106115422724249),(1269,4722929497700561305659),(1270,5903647236803349586055),(1271,12215238719),(1272,1103514964042612871),(1273,123708011675801),(1274,69521204589670402503540930),(1275,9039481125597648617564),(1276,4722875449007676186672),(1277,106994436554917855330123818),(1278,4722915978655342190654),(1279,70125667107617814627582044),(1280,16376406231),(1281,123709823836368),(1282,1035928531555958952),(1283,1094473127419174958),(1284,14497259731),(1285,1013429227197423810),(1286,118211594018951),(1287,648580472037040158),(1288,116009685147786),(1289,133605830877331),(1290,133605830877365),(1291,1085491220020060320),(1292,127557846081747),(1293,28412044404923949471973401),(1294,38690238463189493366661149),(1295,1080992019110232231),(1296,1080990368903266471),(1297,133604757135541),(1298,972895730904776839),(1299,69521536631063729275470018),(1300,1094493471136932041),(1301,16376307865),(1302,115462278439051),(1303,4353900032388126924879),(1304,123709354016928),(1305,869297544366366874),(1306,115462748348618),(1307,1040450275608510671),(1308,8597155608787634299030),(1309,1859783),(1310,118761685827607),(1311,4612235521359776063548),(1312,4722803380417381130272),(1313,3578947591070816616470),(1314,4612194984016132972623),(1315,4722915973707069898807),(1316,73450582447309368270971031),(1317,64684394101175317583757344),(1318,133606300901530),(1319,127005875159175),(1320,123708816728209),(1321,95669055742095),(1322,38690238206454624839532573),(1323,810743601982406702),(1324,3210026236888182112281),(1325,12282150963),(1326,3210012722241076453390),(1327,123709890822174),(1328,8929305122044326346952),(1329,100617260769449),(1330,7969961822627082592394),(1331,106115422879917),(1332,106115422748829),(1333,4722884455656973852734),(1334,134706416525492),(1335,133056477995188),(1336,4722884453457950392379),(1337,846779546229465235),(1338,8855306445777454497936),(1339,1085473625619144864),(1340,3210012709596625575950),(1341,1085486271748006097),(1342,4722915985252411957310),(1343,846779546028163211),(1344,4722915985253015994430),(1345,972847895840391248),(1346,4564086919124264888691425710317615),(1347,698105774689484831),(1348,972895730301067417),(1349,7121294487350735511691),(1350,62871706699349633019265160),(1351,65289816484907333759189128),(1352,38689795628729638756933664),(1353,133057081671849),(1354,1040450275608289415),(1355,73450582312183786861117594),(1356,1089992070465749194),(1357,8892344074404669964448),(1358,8929188018558074314926),(1359,15503917225),(1360,990905181410640010),(1361,8929215041255417430220),(1362,133603213631654),(1363,4612122919273658318877),(1364,121509458231453),(1365,132504104468625),(1366,7121285486199667310766),(1367,127008023060630),(1368,958553),(1369,119311441690818),(1370,16175005897),(1371,66801121378416405469405320),(1372,15503917257),(1373,133055404212404),(1374,1040450275608289433),(1375,873792346357121158),(1376,127005875183751),(1377,7969754636150751019153),(1378,123709488210123),(1379,36876185380734129878220847),(1380,1094478076094898330),(1381,16309223605),(1382,73450582312183234219262006),(1383,1085495067303846033),(1384,8966153550553756844200),(1385,133605092581515),(1386,14497259701),(1387,1103497920874348738),(1388,1085495614979235974),(1389,117657945497624),(1390,38689795484596856615723040),(1391,134154915815625),(1392,1013431422394007576),(1393,7379566912182498173062),(1394,909837088912023706),(1395,8265010636517455102096),(1396,599232499111764944048062873743),(1397,123616834470152191827386402),(1398,810742502202212376),(1399,98967590600810),(1400,133605831139541),(1401,123615100291544634567647238),(1402,117269494144196338226946082),(1403,1013431425616593053),(1404,122105197422654854925770786),(1405,819754099772031030),(1406,7158147443101709697162),(1407,133605831155925),(1408,115462546604170),(1409,927826195768303754),(1410,1013430876330262673),(1411,819708462857895969),(1412,819708462119526429),(1413,106115020095645),(1414,819708462119526425),(1415,1094478076094660755),(1416,7121294492848293650486),(1417,133605830910133),(1418,38690238422652148917952541),(1419,8264965602168368226400),(1420,73147908202978552159813771),(1421,7933036814230610911367),(1422,752135225852944426),(1423,13557252189),(1424,927840490828922958),(1425,4501487493026295537711),(1426,1089992620221554834),(1427,8486511180284925698087),(1428,6604483851631446155306),(1429,8302007724501284159645),(1430,8302007727250935922848),(1431,644048834796052518),(1432,990905730495414367),(1433,1035947225669755014),(1434,113259361722383),(1435,14564311135),(1436,4722875446807444717585),(1437,37783101309046415134425105),(1438,28412671625756449282711574),(1439,232756605958232869567396569113),(1440,4722884455657577889854),(1441,396364601467789343),(1442,123158188392481),(1443,123708817096858),(1444,927843788289327131),(1445,1080966175620202523),(1446,510078449015345027512705597472),(1447,131950053392449),(1448,563012083076890704),(1449,134156727894231),(1450,927847080649941007),(1451,8929021365024385925136),(1452,1089970077414260850),(1453,869293696008708231),(1454,73147133340642768407642226),(1455,58640023505268317957251218),(1456,57128607958316401283940490),(1457,837768498281513018),(1458,98967590600734),(1459,102816552321087),(1460,8486430115490425069607),(1461,549472143847800858),(1462,100617462005907),(1463,8486466149785069477952),(1464,65289410570967669760229511),(1465,1080977166776803345),(1466,481917598943272974),(1467,216198623187427345),(1468,1099011912761753775),(1469,73450730012249808406995078),(1470,968374537145409671),(1471,1974499),(1472,7600878270131204579382),(1473,106115422920864),(1474,8929215042904819138769),(1475,7195099482442733838508),(1476,3947882487940049616922),(1477,12483256435),(1478,131953610063935),(1479,1089997561647743031),(1480,7969961829223346929810),(1481,963853886832238615),(1482,1013426478418247825),(1483,1008905284121591904),(1484,1080992019110371495),(1485,134156526600359),(1486,1090003066655506599),(1487,120959836332171),(1488,65289410570967669760229521),(1489,914332989407846546),(1490,16175005865),(1491,8892344074404938547394),(1492,8928800657305221185566),(1493,963872585039691799),(1494,1008892086759727135),(1495,120960373448861),(1496,8929233021562488823895),(1497,106114617516192),(1498,134704335896755),(1499,1049465171041706152),(1500,1080981022584717456),(1501,7896134288640320413774),(1502,134702456807590),(1503,70428415467721786926940354),(1504,972895729495761046),(1505,118209782341767),(1506,8892344063958101262489),(1507,106115489980583),(1508,118209782366361),(1509,1089973376687440038),(1510,1085473625149415454),(1511,4722875449006535221265),(1512,963870386016215063),(1513,14430126281),(1514,1008885483583037465),(1515,14094123101),(1516,8892199938323725557814),(1517,8855364996965891448886),(1518,918845935957803149),(1519,7121262966551994310710),(1520,1013416579524960410),(1521,8302003221452083970208),(1522,4612167936026263937053),(1523,4612235490020875821085),(1524,7600878243190485016591),(1525,31240529334034216533454113819246977053),(1526,1013431426757615810),(1527,106115020071065),(1528,106114214731921),(1529,563012083009585200),(1530,120960373604556),(1531,563012082808258608),(1532,292760367212609550),(1533,102265051635847),(1534,4612235521359776063517),(1535,1646791),(1536,134155519754434),(1537,67707741807496006159958048),(1538,599232499111751435999570624679),(1539,1035941172315086919),(1540,103916131229846),(1541,54408008319304680359378960),(1542,1099011915244781735),(1543,1099010262756090023),(1544,6641602578041531416710),(1545,1035926881885814886),(1546,15570804917),(1547,8265069165717538734161),(1548,127555631227030),(1549,869287097797943326),(1550,4612194984014454849553),(1551,8966153550553756868782),(1552,4722929494952654995504),(1553,124806650757288),(1554,842273747646120104),(1555,58639543853887556504600710),(1556,810742502202335366),(1557,106115422871725),(1558,134706416476340),(1559,869298093920968871),(1560,7121285486199667286183),(1561,3800277003555106447374),(1562,69520097465186833368743983),(1563,648550785088839695),(1564,32341053336695239856087057),(1565,133605092442262),(1566,133606300901577),(1567,133605092892873),(1568,38688024583653881769353241),(1569,355810761995763743),(1570,28412155049360144600317969),(1571,516143),(1572,133055269232695),(1573,8965986917367544127627),(1574,124806113878154),(1575,869298093786661009),(1576,3800452665383265624078),(1577,963817602411536399),(1578,16376537319),(1579,16376406169),(1580,562985691509096480),(1581,7895909072372517560347),(1582,576527830432333883),(1583,8301967184955530518673),(1584,1013428677307007121),(1585,963870386016665623),(1586,8302007717352176853137),(1587,8301908619468475670673),(1588,4612194960923368349713),(1589,963817603619627039),(1590,698125016478736434),(1591,7896075762190894997590),(1593,8301967184957745111135),(1594,7896075754493575372886),(1595,1103485825038254236),(1596,123708011675805),(1597,4612194984015327354909),(1598,8302007727250063229073),(1599,8302012229201295851673),(1600,562982392370028573),(1601,8302025743848804311234),(1602,1085491220019953824),(1603,8302025731750686302353),(1604,3468253628474060939289),(1605,4612194960923368480800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577391,get4 s2577391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe2104cc8b0ee5 0x94c53842f194e2 0xbc22c9c665065b 0x199417682530b9e) (w 0x1fe2178c7ff0fea 0xbb43fe85c70b26 0x1dcc64587ff0fea 0x54c40087a505e2)) (q (w 0xbe45ce41538f6e 0x6d439542f19736 0x54e3fa87b702a6 0x18922c9c11110f5) (w 0x1c6a2ebc59d09f6 0x292c3db46658a26 0x2a1461c47cb9002 0x142c0e9847f0d9a))) (q (q (w 0x544385852710e2 0x94c3e68b890296 0x84c5e548678486 0x21c62e488a090df) (w 0x82645085d10411 0x23d2525c8870aa9 0xd3432f825310ce 0x1dcc3fc87fb0e56)) (q (w 0x20040a985cb0b8e 0x1562433c7a50f6e 0x155247ac5570666 0x118c5ca88870a46) (w 0x1a0c16648f591ea 0x271c336832f01a2 0x1bb4385834902a2 0x1d343fb81d903a6)))) (q (q (q (w 0x54c143830304a6 0x1e941a6865f0c5a 0x1e941ba860d0f6e 0x1fe414982951002) (w 0x23d414787730b9e 0x1f2c14b86cd0f9a 0x54c43387fd0f6e 0x8243fe40d18e56)) (q (w 0x1e9440080d110e2 0x76464340d18f6e 0x82604c8bf882a7 0xa4e296868d0b31) (w 0xa563db8c6b0e55 0xacc63740d181a2 0xb3606883970736 0xcbe2cd82a91409))) (q (q (w 0x492167c685059d 0x56c2904349812a 0x14b60af852086eb 0xd041a2825b06e5) (w 0x7a406982ce8d07 0xb3e146887481a7 0x1a162a384ab0339 0x1f2e31586291045)) (q (w 0x28fa3fbc3590e11 0x103c1dc48678bfe 0x23d62d3862490e3 0x49251fc0950339) (w 0x11444c24a858126 0x31ae1fc804e930b 0x2dcc36584450da9 0x18ec1c2879a96e7))))) (q (q (q (q (w 0x9644b94035806a 0x18ac403463b94ce 0x321e315879a98e3 0x1882646c49f139d) (w 0x196c4044c8f85e6 0x185c30987929923 0x12641fa84fc9927 0x1c7a64ac6210c3e)) (q (w 0x42436e4be997d2 0xc7264bc4a717a2 0xc940fa4c998242 0x32760838b3c9937) (w 0x2bf6101800d15f9 0xd263c283490d8d 0x51264fc0450289 0xadc0914ca181fa))) (q (q (w 0x1d5c19f42b18562 0x1d5e5488734856f 0x151a548c28f13f1 0xa341044ca396e6) (w 0x7b60f683168413 0x21d2652c28f16a9 0x145c34a4ca786b2 0x5440cd45178a36)) (q (w 0x183c38a451b8142 0x32ae10c8bca9953 0x1892656c91b0639 0x8fc5fc4caf8b36) (w 0x32ce10c8aa49963 0x281265ac24b0685 0x446054cb7984a 0x147438a4c0b800e)))) (q (q (q (w 0xebc298850e9973 0xebe1d383b1074a 0x62a287c0870315 0x7b265dc52901ee) (w 0xc1c6214cbd83e2 0x32fe03d80c4860f 0x1882107c663041d 0x18bc39b4cc1939e)) (q (w 0x331621080c49987 0x2082663c1110d15 0xd02664c8290c56 0x4c3494ccb85b2) (w 0x16dc3f74ccd801e 0x3dc0a44ccf8fda 0x1fe430a878c99a3 0x443554cd39926))) (q (q (w 0x207266ac00d000e 0x242e48587f90c1e 0xe32654cca90e15 0x4434f4cd786f2) (w 0x32fa66cc00d000e 0x8cc37e4cdb808e 0xdbc132818a8dfb 0x13cc03f80c299bb)) (q (w 0x2c7418e407f827a 0x2c76303861e827b 0x1c1266fc5f30c3d 0x96457e4ce18352) (w 0x44308869c99c7 0x2bee57d8007001a 0x339639b86110e3d 0x339e308860d0f25)))))) (q (q (q (q (q (w 0x2e3e6738b8f0f31 0x208a674c1a90e05 0x33ae5c587af0c66 0x33b63ff862f0ff5) (w 0x1aea677c62f1049 0x1cd2678c1a90366 0xbf42fc4a0f941e 0x33d631687aa99e7)) (q (w 0x33de319862b0f61 0x33e6330865d1051 0x1ce24bcc9790f45 0x90c4104bad975a) (w 0x18ac39c4cfb8f5a 0x2a3c5e44cfd8e66 0x80415d4a8f8232 0x90c5944bc983fe))) (q (q (w 0x33c40df86bc9653 0x33c62228bf2837f 0x33fe3d180a10e41 0x1f9a4a3c9470f59) (w 0x183440c4d0181d2 0x1fbc14886ca9a07 0x341e0d489c69a0b 0x1b5439a8b4b1389)) (q (w 0x342e0d2870c9a13 0x343639680a104e1 0xa4436281510d75 0x316c3d24d0f9696) (w 0x34461b18c4e98b7 0x1b9a689cca90cb1 0x1b7268ac1b5035e 0x1bc20e3c1b5038e)))) (q (q (q (w 0x1b5a68bc6e30c2a 0x1354307882710b2 0x28fe51f86cc9a33 0x6bc35c82ad15d9) (w 0x6a436d4d1b8366 0x6ec37d4d1d835e 0x1b9268fcd1d0dba 0x146e36d86eb0a36)) (q (w 0x29e2690cb3d0fdd 0x330c3994d238142 0x34960e88b729987 0x349e35e89950e69) (w 0x34a60ce80950d89 0x1fca695cb350339 0x3274696c7090a3a 0x2d3228dc5430a36))) (q (q (w 0x228c1d74bbb9776 0x34be0e8839a875f 0x2a944a04d318566 0x34ce0ff82310472) (w 0x7160d981c50db9 0x71435e81af0d71 0x2004309881e9a6b 0x34e666787f29a6f)) (q (w 0x39a69dc8e51795 0xdac59040e782a2 0x2dcc0e8839712ea 0x2eee5dd87eb0b8e) (w 0x2dfc5028a150245 0x7445854d3d8b8e 0x1cd428d8b7319b2 0x151c623826b1a7a))))) (q (q (q (q (w 0x1c3c1b683949a7b 0x146a69fc5c7055e 0x25d469f87351a4a 0x2eec2228c471a7a) (w 0x146e2a384a70c26 0x146c48585c7104d 0x183c3098bbb088a 0x48228dc547094e)) (q (w 0x281418b8319043e 0x1c0c67b8c5c9777 0x34961ca836d0e22 0x27ae62389eb0f45) (w 0x34f66238c9d0d79 0x34fe6238c9d0df5 0x2aac6238c9d0e69 0x111469e8d3f03a2))) (q (q (w 0x4a428d89eb088e 0x211228dc5470a3a 0x21161ca85cd055a 0x21124f5c1d1189d) (w 0x2eec16a812306da 0xdac5ac48459312 0x34640e8839706da 0x4a4253826b108a)) (q (w 0x1c3a422c6130c1e 0x184c2e488450b9a 0x33dc67a48458a26 0x21146238659189f) (w 0x29e228dc51b0a3a 0x7445554845812a 0x3466623865899eb 0x306a28dc51b0a8d)))) (q (q (q (w 0x306e0d08d1f035e 0x306c2a181290a36 0x32743f9451b8252 0x6bc309881f0b9a) (w 0x196467b88249837 0x311c28d87391836 0x1b4422386848a37 0x33d42e38b350fd6)) (q (w 0x311c15a839506e2 0x306e0fe81ff0c26 0xacc69ecd311279 0x7fc60d8ca31a7f) (w 0x26543684c1b83fa 0x13540d785cd1036 0x7f40ff8d3f0c26 0x146c0d78c1b0b92))) (q (q (w 0x32743f8451b89aa 0x28540084c1b835e 0x2b444628bbb0b16 0x306c5ddc2dd154a) (w 0x129c0948c4704d6 0x242a60dc51b0c1e 0x9ac5dd8c9d8b9a 0x306c28d84a70252)) (q (w 0x2c06c89289837 0xb740c883190242 0x34fc321890a9a7f 0x9ac28d8c1b03fe) (w 0x229228dc4a70252 0x33bc4154c1b804a 0x33be32c87cb8f96 0x33de67b8c4f1049))))))) (q (q (q (q (q (q (w 0x350628d8c470cb2 0x17f410b84890241 0x34fa6a1c3170632 0x3504253812904d6) (w 0x146e28d8c4719de 0x32041ca836d0e15 0x1d3c40087a5055e 0xee430d8ace99df)) (q (w 0x7845e98af113ea 0x25d41ca836d075e 0x2d4c2418123055e 0x281416082d519de) (w 0x35062e385670a7e 0xc74266802f0c01 0xa0c63783949a8b 0x1ff42228bf31806))) (q (q (w 0x14fc40087e70ff6 0xc5c2c585fc9a8f 0x15f62be8cde9a93 0x337e31285831059) (w 0x163618e858d0999 0x186c18a84c10b1d 0x35242be8b5319be 0x16362c6857d8906)) (q (w 0x9ac2e98d470906 0x6640508b4899bf 0x350466f4b49833a 0x9ac09481af0a36) (w 0x350c6278b2899bf 0x120c40087a50ff6 0xdc40ba817f0a16 0xe6c1ca8567068e)))) (q (q (q (w 0x7fc62382b50b8e 0xa2c1cd4b2983fa 0x2fcc60182830522 0x1f9c3fe84450ff6) (w 0x2ca40d7853f1002 0xa2e094851b19be 0x120c135858d0ba5 0x4a466f8b290516)) (q (w 0x11445f9428b8a36 0xe5436682830b1b 0x25d43858c6f03a2 0xb0416a81231902) (w 0x2fca601c26b140a 0xb32627c4510522 0x313c36682cd83a2 0x350c1608c810e16))) (q (q (w 0x17343fd85671806 0x172440087a50ffa 0x14415680c69807 0x784419806300d2) (w 0x5dc1d7816517f6 0x59624189830a0e 0x5941d7c3a512dd 0x2f4c57888890c4a)) (q (w 0x1d4c091897505be 0x141a0b2c86b0906 0x2bfc3ad882d0872 0x159c0b244398906) (w 0x7820b2c53f0b9a 0xdc41cb83950566 0xe5a4b7c1fd03fe 0x260c283817702f2))))) (q (q (q (q (w 0x2f4c4b783af0906 0x120c2e685670872 0x14fc1458c0302ca 0x16a20b2c51b0252) (w 0x5de310861f09d2 0x25ba0bcc36d13d5 0x3042145c2b31a5e 0x5e40e8839706d6)) (q (w 0x2eec2be8a04875f 0xb7418c443985ba 0x7ca21cc4390afb 0x34fa4b7c11b023a) (w 0x8642b389ad0906 0x59416e8439062e 0xe520b2c12904d6 0x29d415d81e106d6))) (q (q (w 0x39c38444398402 0x310c3d187f31a5a 0xbf41d783950506 0x250430f816d0872) (w 0x17342e385851a8e 0x9ac5028c470a7e 0x1aaa073c317040a 0x1d0444686af17ca)) (q (w 0xc5c01580e693d7 0x59428d81af0252 0x1c2c0e88a3e81cf 0x311c40087a51902) (w 0x2acc4d48432947f 0x10e40e889eb001e 0x311c29f826b18aa 0x5da21cc621072e)))) (q (q (q (w 0x47425f84390bc2 0xe5c310861f147e 0xb9c17a82f9072a 0x4a407382c101b6) (w 0x3fc0b2851b035e 0x5de1b68a8a81cf 0x142221ccc471691 0x30644a049a982ba)) (q (w 0x1fc422386d693d7 0xbd42f08394947f 0x9ac56c800505ce 0xb9c2c282f085cf) (w 0x2a2e18c831d13d6 0x150c2a384451a59 0x1ec412188249693 0x5940738a8a9777))) (q (q (w 0xc74017893281cf 0x2a2e26484cb131e 0x672601c1ff1955 0x1f9a608c1af188e) (w 0x263c6a286cd13ba 0x2cd460880ff1266 0x300c28d81af04d6 0x85c29f81290516)) (q (w 0x59407381ff1796 0x2f2c6018b9d0b92 0x146e073816503fe 0x133c5e582350c49) (w 0x59407381ff0a36 0x146e4aa8cb681cf 0x277613580e70b8e 0x299a556c2d11559)))))) (q (q (q (q (q (w 0x2502608cc250a3e 0xc5c655caad0b0a 0x17341358ca31822 0x6bc0b280e713ba) (w 0x30466088316996f 0x16a41da83f51575 0x2aee50282d11282 0x5944ee8cb704d6)) (q (w 0x7fc5494cb781ce 0xd9459e8b4c99bf 0x311c65182b3072a 0x7f413e80ff0b9a) (w 0x328e306881a969b 0x18343f84d2f904e 0x2d246904d438fd6 0x102c0474b4981fe))) (q (q (w 0x144c063850d0832 0x151c2a18093087e 0x3fc0f08b49033a 0xc7418b8365066e) (w 0x2e741ca839b0476 0x311c29f8d331282 0x337c5a681fd03fe 0x6bc0b280e7196e)) (q (w 0x30446954b498252 0x3fc623826b1956 0x2d34655831c969b 0x39c0b281af04d6) (w 0xf3e1e784ca969b 0x277455d85cd1699 0x2776073816504d6 0x2d364ee816519bd)))) (q (q (q (w 0x208a608c4cf153d 0x183440f4cab9a06 0x18845ce8638996f 0x30440ff84cf1a66) (w 0x39c5a489dd169a 0x48c18c40e782ca 0x80c0038c2682cb 0x9ac2e94639801a)) (q (w 0x2814118839493bb 0x33d437d4b49862e 0x150c223851d0d7a 0x39c39487390a8e) (w 0x1d5e07387290eae 0x2d361cb8d311109 0x14fc1cb828b1109 0x71435e80e70252))) (q (q (w 0x4a43ab81a11a3e 0x2ed44fa475781ce 0x16942d1859b140a 0x189431083c51823) (w 0x1d5c26784d50e56 0x39c394826b0e4e 0x309e0e88b4c878b 0x1bec6138a0f0bb9)) (q (w 0x164439c83c50a3a 0x18846088735088a 0x133c26a872b0c4a 0x1ca413587270eae) (w 0x309c35e43c581ce 0xf140e2cd1f038a 0x17241e2c0e70252 0x30460738d268eaf))))) (q (q (q (q (w 0x304407ccc2701f1 0x1d5e07387570e72 0x18942c88a0f1291 0x1d5c26785c90e6a) (w 0x39c09483c5038a 0x16a45da8bd29293 0x17344a4828b140a 0x1894310872b0b92)) (q (w 0x7143ab84cf09aa 0x39c094853f04d6 0x29c439b41c5878a 0xc6406c8abe878b) (w 0x6441808341067e 0x349a3abc72705ba 0x39c39c85c701f2 0x2ab423c860a81f3))) (q (q (w 0x251428986fb175e 0x1ce439b86290c7a 0x166c39a85b70bfe 0x135439586250c42) (w 0x9ac39980f9099e 0x39c0e287570e72 0x29a468f40f98a7e 0x71409480f90342)) (q (w 0x14fc3ab847481f3 0x251666f851a88eb 0x3e4398860d08e9 0x311c29f87570e6e) (w 0x39e0738739038a 0x7445768beb0db5 0x3e61ca8397055a 0x1b6c0bc836b15d9)))) (q (q (q (w 0x313c35c80f917ca 0x1b9437c86f30dea 0x1b5207cc0e7188e 0x311c3d688211872) (w 0x11d64ca86d2838b 0x26543628be50d75 0x25244ca86d89293 0x75c0e2847514e3)) (q (w 0x26fc1ca83970506 0x2fbc1b68cd8838b 0x2d2c1bf871288eb 0x20a43d6882108ea) (w 0x2fbc1b68aee88eb 0x2afc4f28710957f 0x440f64abf904a 0x341018123000e))) (q (q (w 0x2fae5f7836d03db 0x2394608c5850c3d 0xa4442f4c278c0e 0x25243d886d9012a) (w 0xdc4130839b03ae 0x11d455f8beb184e 0x311c2e380f9038a 0xb426083d681f3)) (q (w 0x17cc2e6858f07af 0x167c18e83170c3e 0x347a260c219153e 0xdc242fcaed06d6) (w 0x98442f8beb184e 0x13040d083970736 0x39c26080f910bf 0x13061b8839281f3)))))))) (q (q (q (q (q (q (q (w 0x27ac17e813b072d 0x166c62a86251282 0x7445858aec8b37 0x1ae44a4c6db02f2) (w 0x1bd43798c4f17ca 0x26fa613c6e50df2 0xbf46084beb97d6 0xe6c156837111ca)) (q (w 0x2afc23a8a7103ae 0x171c6138beb038a 0x71607c8c0301ce 0xa0c4a584ed1a25) (w 0xe6c38987110b6e 0x7140d081a9175a 0x309c675853f17d6 0x39c07c8c030b8e))) (q (q (w 0xbf41ca40f9988e 0x98463b41c59792 0x11d60eb839b072e 0x2cd45b986851a31) (w 0x171c67b8c470b9a 0x200242fc0e710be 0x1fec3668a71989e 0x18942b7885f11aa)) (q (w 0x171c54f8c27157a 0x217e07c84cf01ce 0xe6c1cb82ad06e1 0x2fac565885f03ae) (w 0x3e42678a9f184e 0x2f2a42fc0e70b8e 0x188413581c50b0a 0x171c07c84cf0c4a)))) (q (q (q (w 0x309c5f5847510be 0x133c0738a9f0c42 0x1ae207cc5c701f2 0x1be437a86f3189e) (w 0x1b3453887fc88eb 0x8e449e485f8ff6 0x2e745e5493d83fa 0xb04640894894e3)) (q (w 0x1b9437c828b140a 0xf44484428b8a7e 0x4646a284cd063a 0x2afe01789089293) (w 0x2a3a601c4cb063a 0x132418e847b0466 0xb5457642338232 0x215c6834a8f940a))) (q (q (w 0x130242bc6db1902 0x13060ff81fd0566 0x30165028c051795 0x350415786131a49) (w 0x3e4378826b151e 0x2a3e07384750b92 0x11d454789fd1651 0x39c3788cf7188e)) (q (w 0x9ac0b3828b01f2 0x1bda145c0f901ce 0x1bc442b828b1502 0x39c62386e50df2) (w 0x1b42145c0f919ee 0x206c40f8819189e 0x4644fe885e88eb 0xad41188475063a))))) (q (q (q (q (w 0x73467b839b08eb 0xacc5f5485797d6 0x2a3e0e68a818736 0x2814594c2d50245) (w 0x2a3c42b4beb84d6 0x215e14580f9188e 0x1ea440f8c810e1d 0x25245da8620951f)) (q (w 0x217a4a4ca0509da 0x311c4a489fd19de 0x2a3c16a828b19ee 0x215c1358a050582) (w 0x11d41ca485f81f2 0x7fc0fe837119ee 0x3e4623885f08eb 0x2faa42fc8570516))) (q (q (w 0x75c1cb839b04c2 0xa2c42f81d70982 0xc7242fc0f910ae 0xe5c09d82bb05ce) (w 0xbd4310861f072a 0x281460282f90402 0x3e4623826b08ea 0xaee42b885f0516)) (q (w 0x130450280371809 0x217c42b82bb03ae 0xde07c826b0516 0xacc39a858d0d79) (w 0xe6c4428283179a 0x1b740e68bef137e 0xdc399873901ce 0x171c49b873481f3)))) (q (q (q (w 0x3e437d851d06a6 0xdc39087390e66 0xaee2768abc8517 0xb9e15d8a7d0e55) (w 0x8ce27682331291 0x18b411989fd0e55 0x9ac07c87210e62 0x1ce407386dd188e)) (q (w 0x1cc41e280370516 0x311c01b87210516 0x3e61598cd4806f 0x1fc405084450d09) (w 0x1ae2119c60f104e 0xe540e88283130a 0x171c37a8365072e 0x39c37c80370de6))) (q (q (w 0x150c558863c8517 0x16dc14586db0a3a 0x1bcc31585c70dea 0x22d2145c0e70df2) (w 0xc6469f85671492 0xd4e16e8aa5118a 0x1bc41a987770ded 0x311c13586f90516)) (q (w 0x2842145c03701ce 0x23145568d49001a 0x2a9410c82dd0632 0xf16135859b06a7) (w 0x8cc4008d010ff9 0xdc4f48ca9188e 0x311c32c85cd0576 0xa2c1a983c50f96)))))) (q (q (q (q (q (w 0x1892119c26b006e 0xc6411a839b0276 0xb745528ad1183e 0xdc145823304d6) (w 0x256c646850a8577 0xcdc09d81190c42 0xe541cd8317063a 0x2aec0ff8d33173a)) (q (w 0xdc13589451226 0x8ce119828b0576 0xa2e0d08a691a39 0xd841b18d3319a9) (w 0xa2c4f483970736 0xdc11981a10352 0xa2e1b083948467 0xaee286893b0a21))) (q (q (w 0xd4e1b281cd0725 0xe6c1b0836301f1 0x1caa07cc9e9072e 0x18bc17343c58c1e) (w 0x1d5c39b8c470e66 0xdc07386dd0a7e 0x18345d440e78466 0x1d5c39b80e70e62)) (q (w 0x14fc62380370466 0x206430987fa806f 0xe942058cbc81cf 0xb9e2f587fa8467) (w 0x11d640d86130ff9 0xe02260c36d11b1 0x311c50343818476 0x166e2e589ee8b1b)))) (q (q (q (w 0x325a2f5c26b1061 0xb3406846858606 0x1d5e1298b88859b 0x29ca29cc53918a1) (w 0xe1450d477781b6 0x215e1d68bc49063 0x2a5a321c1ff0c85 0xddc620485f85a2)) (q (w 0x12be32984ae86ef 0x3452197c5a5065d 0x18cc56348859a36 0x244e316892491b3) (w 0x31722b4c5690d51 0x72c63346a98c66 0x24ee1c18950924b 0x3112167c1b1059d))) (q (q (w 0x343c50749498362 0x3e60eb80f892a3 0x28ba4c2c95d15c9 0x94c4b449fd8c26) (w 0x281e63982ec92d3 0x4ba1a8c35105d9 0x14f459e412f83d2 0x286e1c1831283d3)) (q (w 0x1da03fc00f00fd 0x18cc2d94077836e 0x236612988d88b67 0x348a517c6631521) (w 0xe1c0f44a49870e 0x1fe09d807e94e7 0x2c622d9c2530b65 0xedc5504a7d80da))))) (q (q (q (q (w 0x2a3e580848b0926 0x143212fc25f15f9 0x16dc4034a918466 0x2a8659a8a78952f) (w 0x2032519c15f1465 0x24d43984ab198e2 0x1be431586f2926b 0x1b6431586d2958f)) (q (w 0x2cf61488c1c95cb 0x201a5c4c0990a71 0x7145384ba98c5e 0xe9c2fb4bc59802) (w 0x1cac307873697d7 0x309e14889069823 0x90c67d82910da5 0x31060d586ba9873))) (q (q (w 0x1c4a4e4c9c90db9 0x2d62622c7350346 0x155a627c36306c2 0x68c4e34b85970a) (w 0x319e4e0855898a3 0x31064e481a31881 0x31c62aa84f11535 0x9841b08d3303d9)) (q (w 0x25960ff896498e7 0xbd417e832f0c3d 0x31de451895c865f 0x1eaa64bc4490a71) (w 0x1c4a654c7b1126e 0x33be37a87351376 0x239c1b0836314ad 0x340604b8a7899eb)))) (q (q (q (w 0x1ce436c86f90fe6 0x342c3964d079002 0x1cc20dfc1bf0d9e 0x1ea4378870f1376) (w 0x33bc3d649bb8ff2 0x17443d14cef8ffa 0x22be1b688ae9a17 0x20a2622cc450de9)) (q (w 0x1c32687c8270c52 0xa443684d138346 0x2c7c49b4d1b9036 0x25664ac8a2c963f) (w 0x28f268ec0a30501 0xdac63c4a3d8776 0x6840ee8d0898f3 0x21be0ff886e9a13))) (q (q (w 0x34861b6829b0729 0x141a692cc1d0e51 0xa4441a4d278906 0x1bdc0d187149a57) (w 0x34fe0508b749a67 0x232c5ca897b0261 0x3fc539413188c6 0x1ebc5f288229a83)) (q (w 0xa0c5ba4be58e2a 0x218643087329a8f 0x1af2531ca631409 0x31044e486fb036e) (w 0x310631887ac9393 0x35263d38633100d 0x1eb412981d51a11 0x34a669487209a13))))))) (q (q (q (q (q (q (w 0x352e39889c70e1d 0x23226a6c2db02d9 0x71c39148c98236 0x1ec0f14d159a2a) (w 0x9ca6a7c0cb018e 0x2612652c26d194a 0x9341df4d5182ba 0x116622c843c9aa7)) (q (w 0x7ba658ccb10689 0x35561a1834105b6 0x1a7a2c9c1190b25 0x35660b18d5782c2) (w 0x4fa6adc6330f7d 0x1c8a6aec0f10396 0x356c3ce4ce199c2 0x357e0e581889ab7))) (q (q (w 0x358634e862f0d5d 0x33840e081b50df5 0x33860da868a8383 0x358e3de81b50e61) (w 0x2c62670cce1111d 0x35526b2c0730016 0x35941a14a7f94fe 0x1ed26aac95d1aaa)) (q (w 0x18bc37b4d6596de 0x14743824d678de6 0x3842fe4d698f8a 0xfb41ed40e181be) (w 0x35b608d8c3a9ad7 0x2a5252dca5b1135 0x22826b7c2ed09ca 0x1ce26b7cd6f0b9a)))) (q (q (q (w 0x1af414681a10ec6 0xbb42938b3103a6 0x238c0048a07080e 0x264a6b8c72117f6) (w 0xc7c48a850508ae 0xbb42b380090bfa 0x192452a431f9ade 0x14ec0684a558cae)) (q (w 0x17445fd8d71140e 0x10f2503c8a10012 0x1414012802d08ae 0xb744d6831f122a) (w 0x228417685670012 0x295218fcd6f140e 0x1bec39a8a55851e 0x1c2c52a87fc9ae3))) (q (q (w 0xbb26b8cd710a76 0xcdc1ca495f92be 0x2aec5ce8965062e 0x6846b88407155a) (w 0x2384443889f12be 0x174447185c9063e 0x24503815f1142 0xc7218fcd6f05da)) (q (w 0x47427284cb005e 0x1fea18fc2ed063e 0x1432503c7330a76 0x1c2a17bc2ed05ee) (w 0x14ec62d87a506fe 0x1c8463d87349adf 0x149c44f8d6f0df6 0x268c22b82f70a26))))) (q (q (q (q (w 0xbde45082ed0012 0xd4617683511789 0x149c35fc6bf0a19 0x6841a884071ae2) (w 0x2384443895f113e 0x159c2e48a0705ee 0x1744471831f0012 0x22842e682ed1142)) (q (w 0x1cd430186bc85ef 0x35c429d81d30e42 0x238c1a8840701a2 0x221c4af81a1113e) (w 0xbb25e2c2ed1142 0x169c55d46bf8d7e 0x1afc29186250772 0x172449488e1110e))) (q (q (w 0xbdc45085cd0ba2 0xc7c17680090006 0xee45628b4685ef 0x13242658479079a) (w 0x2417b811d09ca 0x115a17bc31f05da 0xbb44af855715fe 0x1cd429e87ee863f)) (q (w 0x263409d831e8d7f 0x1bea18fc2ed09ee 0x14ec35e87211246 0x76420380d10bd6) (w 0xbb432481cf03b6 0x24a418f895e9253 0xbdc09088ef154a 0x8d418f86249253)))) (q (q (q (w 0x284c09089291212 0x174447188ef05ee 0x2ccc2a8431f8ace 0x11fc0348457087a) (w 0x23bc17688ed0a1a 0x2c5437d49298816 0x227c6b787350e42 0x7c449485130a4e)) (q (w 0x238c2be8a130632 0x23bc17b82ed0c92 0xc7c2b38a070ba2 0x2f4c1dc431f9142) (w 0x148c29388a31253 0x8cc4c185070a4a 0x26b450982f705da 0x14f43a542338906))) (q (q (w 0x25ec3124ac58d16 0x120c1768a4d0866 0x14942918928962b 0x2c5403885071253) (w 0x284c1198ac5001e 0x8ce24182f705da 0x2c5639c853d0fe5 0xc7e18f85670465)) (q (w 0x9425a3c6051401 0x31ee6aa834506c6 0x228447088ef110d 0x14ec3454d5585da) (w 0x14ec3984d6f90f6 0x14ec39a4d738ff2 0x31ec2034d758ffa 0x257c0d08bc51ae2)))))) (q (q (q (q (q (w 0x23bc29b88a111c2 0x227c293831f1aaa 0x35bc06c80dd0a16 0x174447182ed05ee) (w 0x24445e24c7b9142 0xc7c45088e111de 0x31ec45085d105da 0x2c6263dc2f71ade)) (q (w 0x24ca6aac00b02c6 0x23bc5e24d6f8ba2 0x17446aa82ed11c2 0x228463d831f0816) (w 0x11e425f8c82978b 0x31ee17688a70a0e 0x11e43a2c7450a0d 0x13944538a0308ae))) (q (q (w 0x7c418b4d7185da 0x29841f583ad14ca 0x13946b885230c4a 0xc7c17b82ed158a) (w 0x13944644a65978a 0x29965e282ed14ca 0x31ec28681631add 0x2c5e2831f05ee)) (q (w 0x65263dca650816 0x1ec439c871702a2 0x77c55d8350832b 0x169c21e80ab014a) (w 0xee4312895f078e 0x3c18f84e508ae 0x148c2928a650816 0x4641768c7b0a4e)))) (q (q (q (w 0x25fc1dc4351978a 0x31ec292852306a2 0x29940078bc505da 0x257e204850686a3) (w 0x3c17684bf12f6 0x1ccc29e87ec98f7 0x35de23c89f49adf 0xbb42a886ff14c2)) (q (w 0x35e427282ec9af3 0xc7c532800f178a 0x192431e431f86a2 0x16dc38e8d798c9e) (w 0x2994007852512f6 0x35bc18f851305da 0xd445e286bf162a 0xd4632485d8863f))) (q (q (w 0xe8e1d383a30989 0x11c238ec24317f1 0xd1c66b4a658dfe 0x35ee2e4831e978b) (w 0x46c3a84d7d9142 0x10240b1850c8ea3 0x31ec4bd89331aff 0x2b1400782ed0aa2)) (q (w 0x8cc2e582f70ea2 0x35f46bd831f16fe 0x25ec55a83b88467 0xc7c11985250a46) (w 0x1d44562800f05da 0x8ce17b8d7b1afa 0x35da18dc9030635 0x2b14007868d12f6))))) (q (q (q (q (w 0x35f46bd82f70ea2 0xc7c119846108ce 0xc7e2e6823385da 0xe940a749039142) (w 0x31ee2428956829f 0x35de00780131589 0xee24afc95f17e9 0xe8c29285231572)) (q (w 0x8cc17684e51406 0x171c11949039206 0x1b2c29e86bc9573 0x35ee23c8bf48a7b) (w 0x17746bec5910c49 0xa4421f86491b03 0x257c23c8b950a7a 0x240c2a788c9158a))) (q (q (w 0x2ae435f82f71aee 0x228417685cf11be 0x13942aa42338466 0x228417682330a7b) (w 0x148c37f83b88467 0xbb46bb82330a4a 0x1b32119c90305ee 0x35d41488a0f0a76)) (q (w 0x8ce18f823285ef 0x101a18fc0091aed 0x280c17648df83ba 0x26d255cc8a11207) (w 0x2cdc541496792ce 0x35bc21f86490b6e 0x259c23c868d0d7e 0xbb418f8ab91142)))) (q (q (q (w 0x157c2ba49b5962a 0x1c7c29d878c8aeb 0x229c4434a838466 0xbb44da890311c2) (w 0x26d2470c2ed0aa2 0x102c6aa49039ae2 0x1b3429d86bc9573 0x238421885068a77)) (q (w 0x256c3104ac5936a 0x282c22b8ac50902 0x240c4da88a711c2 0x1a14631448185da) (w 0x280c3a2896691c3 0x229c176848309ca 0x1cac34284b68e8b 0x194c32b8271012a))) (q (q (w 0x238c10684771506 0x2cbc21e44b79506 0x14ec17b84b70776 0x195c190840703ba) (w 0x238c10688a105da 0x195c1888adb1506 0x2384471820d0ca6 0x17446b982331506)) (q (w 0x13e428385c90b9a 0x2cc42a884cf029e 0x12043a288a71142 0x1814310414f85da) (w 0x53c22b8a0b096f 0x229c17687451142 0x16dc6bc414f8902 0x2ad431086bf0bfe))))))))) (q (q (q (q (q (q (q (q (w 0xee46b78b150a26 0x149418f897b0a46 0x1d9a240c14f05da 0x1e5c3cd870114aa) (w 0x261c3d5453b8466 0x6541a885b71046 0x17fc4d3834308aa 0x15842c8853b0c42)) (q (w 0x4e441c840707f6 0x9408f81d903b6 0x14042e8843d0126 0x3fc23b848509fe) (w 0xee41e3897f098a 0x8cc32b85c90746 0x68424084250a4e 0x149429184e50ab2))) (q (q (w 0x24a209cc2ed029e 0xbb40a781958906 0xee2119c139063e 0xe8a18fc97b1452) (w 0x8cc18f840789ca 0x53c29185250272 0xe8c44a413985da 0x53c24082ed0a92)) (q (w 0x19244ff41398272 0x221c44f85130c9e 0xbb4477814f0a4a 0xa3c46f42338272) (w 0x2254443855905ee 0x149447785c91aea 0x174447182ed029e 0x10f20a7c1391142)))) (q (q (q (w 0x53c1a842ed89fe 0x35d42db82330b22 0x228444f8a070b92 0x129431041398272) (w 0x8ce2db89f6829f 0xbde1db847f17e9 0x24c218fc263011d 0x13121a8c82d0746)) (q (w 0x139c2aa42ed85da 0x120624f8a0088ab 0x10321f3c3e70989 0x1f741dc440d8826) (w 0x13fe1218b6a894b 0xea41d380130b69 0x152609c86588a77 0xa601480250995))) (q (q (w 0x15860d881a70d75 0x1b62324c6030e45 0x18543de464f812e 0x2f5439646538f0a) (w 0x1efa32bcd350dde 0x1ccc32cc807036a 0x1b9c0d187228d0b 0x6b436d46bf8e0a)) (q (w 0x20e609c892c8e8b 0x1eca2a1c1390a85 0x4e462e489f835a 0x237e09c89b09143) (w 0x24ea471c4690ab1 0x18543c548ef8522 0x18543ca49038fd6 0x197c3e049299032))))) (q (q (q (q (w 0x15fc2fb492d8cb6 0x6bc38d49318c3a 0x259e0ea859892b7 0x261e40d86150f2d) (w 0x1b0a21dc43b0735 0x69c3a249b18c2a 0x26d654b88088e8b 0x15624fbc6150f35)) (q (w 0x21724ffc46903b2 0x69c3964a07879a 0x7060e087b90e1a 0x13242da80db0bf9) (w 0x66609c819894ab 0x2a0e07881130281 0x2a5e39484450e69 0x179a562c6150f1d))) (q (q (w 0x7744714adb855e 0x215642a87c091c7 0x2c562f58c1d0d8d 0x1d1436e81b90df5) (w 0x1fdc3f946bf8d7e 0x2cd42f5826e8e8b 0x2b761bc8adc8fef 0x2cbe31285a50a35)) (q (w 0x2cc62db865b0c79 0x258a0cdc1390335 0x4744524b3790ca 0x2b144024bd5843e) (w 0x1fa432e87f2958b 0x26d64da880c98bb 0x1512631c00b12c5 0x2cfc37a45458272)))) (q (q (q (w 0x2cfe09c87970e6a 0x1f1269ac14b0335 0x7ba496c92d169e 0x12644fa4b4f849a) (w 0x324440644998926 0x4e44184c9199f2 0x21b609c886c9063 0x1af26b7c10503d1)) (q (w 0x7a26b8c6fb037a 0x1e3a6b9c4cb01fe 0xa840914b07960e 0x2b2403785ee9aeb) (w 0x15862b08d7080df 0x12c20cec1390339 0x4e42a344b18272 0x67e09c819e8a8f))) (q (q (w 0x12e242cc13910b1 0x4e425d44b98272 0x12d609c84b48977 0x10a2259c1390965) (w 0x4e421544298272 0x210609c88408857 0x271a4cac1391329 0x4e452349c78272)) (q (w 0x2a9e09c8aa6948f 0x8b2196c1390659 0x4e44a6422d8272 0x2d0609c8b40929b) (w 0x239a535c13914d5 0x4e464448e78272 0x1aa609c86a89913 0x27424a4c1391291)))))) (q (q (q (q (q (w 0x4e44dc49d18272 0xde09c80369373 0x26ea677c13919dd 0x4e462849bb8272) (w 0x279609c89e498a3 0x346267ac13919e9 0x4e421c4d198272 0x34a609c8d288873)) (q (w 0x20aa09cc1391a95 0x2ad448f4d4b8cba 0x1f843ff84e51406 0x13045858b589ae3) (w 0x5440cd44c190fe 0x146c6b787989aef 0x35be66f877f0c96 0x35bc0d084c11a65))) (q (q (w 0x1fc462789f30dee 0x337c2e585c70b92 0x35be3b785549a67 0x2f926bcc1db09f2) (w 0x20ac2e5877f0982 0x7545f244c19a66 0x172c3bf8d330982 0xbcc30f44c19056)) (q (w 0x1306260873697cb 0x13043e1865f1055 0x2fae1d48bea8983 0x1c7a699cb7f0bed) (w 0x1eda470cbd111c2 0x1be26c1c8010cbe 0xb8a6c2c6e70cbe 0xe5417a812306c6)))) (q (q (q (w 0x207c32f87bc85c7 0x362632384b09b0f 0x3624603865f1ac9 0x17841718d659b06) (w 0x1394267861f0b4a 0xf043f642e38b92 0xc7410289271032 0x362425a80ff1756)) (q (w 0x1fea6c4c64b0c8e 0xd1c6c487a511b2 0x17844d78395166a 0x27346b2861f110e) (w 0x17242e586c905c6 0x17e416080e30b8e 0x2fac699847716fe 0x13d427c84e5099e))) (q (q (w 0xb8e61a878281c7 0x27363f2865f0f65 0x30d632381090971 0xe6a699c20d1435) (w 0x1c9a2f1c5e30a9e 0x155c0d081dd1542 0x1f3437489cd0bc6 0x4822f1c5c90c96)) (q (w 0x8f4113857d1426 0x238425c404d809a 0xdc45b2804d0322 0x2f342f383950b82) (w 0x159c325864714f2 0x170456d4aa1966a 0x1b7449a8aa095b7 0x105c69a850c979b))))) (q (q (q (q (w 0x2a826b2c64b0bce 0x2bb45908c130782 0x181c5e68d65056a 0x2b6c2e48b350b96) (w 0x2f36470819c9543 0xad449f804d0322 0x2b6c550874f0e56 0x192c4d781d5166a)) (q (w 0x1b242e485670c0e 0x1ce2026c1a10b96 0x24fe32587f31a46 0x197c3918b5514f1) (w 0x1346c18d85127e 0x1a344438a9b0342 0x17242e586c90bc6 0x1394267864b0b8e))) (q (q (w 0x38c30d84f509f2 0x1344538ba6809b 0x1fcc32f87b4809b 0x1ce432f872281c7) (w 0x13427785508bc7 0x186c2ef861c8c37 0x130402684ef0c0a 0x186e32f8824809b)) (q (w 0x672364c3c10975 0x13d455a4a9b81fe 0x2a8602689cd123e 0x257410189551145) (w 0x2b2c5d28527123e 0x13040268aa1156a 0x181c4ba81229a47 0x26341d38beb0bfa)))) (q (q (q (w 0x2dfc43f854b09ea 0x1345508d230a96 0x17845f2404d8982 0x17a42a5839b072e) (w 0x248466644c1809a 0xe8c3e687c90fb2 0x2ad448f85910012 0x172432384c10c4a)) (q (w 0x2fd2260c04d0b8e 0x15441db85df1432 0x248645385c9174e 0x270c5a4896905c5) (w 0xe4430f8a6d05f2 0x2b6c2f382510506 0xb8e325822d166a 0x2384256851b1b11))) (q (q (w 0x24d40ce864b045a 0x12b632585e919be 0x30124b4c6470971 0x146e28d8a0505ea) (w 0x146c47084ad12d1 0x255a256c5e919be 0x12b443d8287153a 0x146c11080b30062)) (q (w 0x2cd417185e1072a 0x2e1402981a10162 0x105c2048461135e 0x13d454c83d51546) (w 0x248426784ef09ca 0x337c6bc822d0982 0x192c2e485c70b96 0x10a2018c04d0bd2))))))) (q (q (q (q (q (q (w 0x1ad43d4405387fa 0x886378870f0e62 0x1542171c3c11869 0x2540ce43d5991e) (w 0x1dda256c22d082f 0x1654090801106c2 0x337c6128319062e 0x314c36644c192aa)) (q (w 0x2486325826e8a37 0x255e66c865b0ec9 0x1fcc36c89d10e71 0x76c47085d10cb6) (w 0x25a632581a103ba 0x1cd436a89d10fdd 0x68432585d112d2 0x76c470803103ba))) (q (q (w 0x2a662e785a892d3 0x2a7618185cd171d 0x1bdc54e895b0fe1 0x7740eb880b19ca) (w 0x814483495b8606 0x25d417e8afa9547 0x2e3c54f83970c42 0x2b6e62484ed0606)) (q (w 0x28449588431015 0x3fc24a8ce50772 0x16742c184cb098a 0x1fc43f086210c4a) (w 0x1dfc62484ed153a 0x1f0c1818b8f0b9e 0x249438a484395b6 0x2e164398c4895b7)))) (q (q (q (w 0x2f96147830710a5 0x33945c285831ae5 0x173c3bf88430342 0x1fc41818b8f0caa) (w 0x160e62484ed153a 0x10fc22285591015 0x2e1632385dc9087 0x21d251eca3d0855)) (q (w 0x173c5c74c05852e 0x2844204c358606 0x1fc461a877f18a7 0x1bdc0d68105153a) (w 0x136434a4c358b06 0x191c2a34c8f89ae 0x1954323838e9a47 0xc0c61a8ce49acb))) (q (q (w 0x25c0d5819c986b 0xc0c2e38b8e9ae7 0x362648f85549af3 0x2a743f0846d03ba) (w 0x362e61a87c31af2 0x36360d786550339 0x256e0e88cb912b5 0x28465cc5cf0459)) (q (w 0x118c4058d8d1b1f 0x1fc432a86ff1b16 0x160c37b8105153a 0xc0c5c786d719ca) (w 0x363600e86249b17 0x2b5431089a70725 0x160c6c689e315f6 0x278e1818b8f153e))))) (q (q (q (q (w 0xa0c31285911709 0x35e4413884313c6 0x1f0c36b8a9d0fe2 0x7744ad880a9087) (w 0x209c4158d8b1086 0x1b5c61a87c31af2 0x202c0d782be9087 0x191c42184cf09ca)) (q (w 0x1bdc54e87f11892 0x33946bc88270b06 0x1fc432a8d730606 0xc0c6728105153a) (w 0x15522c1c5830dee 0x11e451348438a4e 0x2ad43f0845b0d1a 0x256e2e3890b09ca))) (q (q (w 0x35c24f1c91f1405 0x171c40e861312b6 0x7fc11d8ca092b7 0x315c43985a9092a) (w 0x464005897f0992 0x139401481df015a 0x2b56464869c953b 0xa42c18799014a)) (q (w 0x10dc1ea4afb89ca 0x18942d48239072a 0x2e141da860a970b 0x139454e8621038a) (w 0x7140558ad4838b 0x256c2c1879915f6 0xa62e684e50052 0x115c50084951139)))) (q (q (q (w 0xbb20e2c4e50fc2 0x1394501814f078e 0x256c01485cd038a 0x10bc4d4869c8053) (w 0x27c426484c50236 0x15345008609092a 0x160c3cc87e108ae 0x149c50141c589ca)) (q (w 0xa601481c505db 0x15542ac848108ad 0xa63f084e50052 0x1dfa0e2c2911971) (w 0x173c6278d3b1236 0x160c3cc8655072a 0x1206049819c885f 0x3272304cadd1971))) (q (q (w 0x12bc21540298052 0x18942c8883e9353 0x292437b84f9107f 0x1fc44ad88270dae) (w 0x1bda4f8c7370052 0x6844f881d91492 0x1ffc39b80290fe2 0x128c17f860a953b)) (q (w 0x315c0f480ff0286 0x195452486f709f2 0x1ffc39b80290fe2 0x2b6c37b42ff953a) (w 0x1f8417f81ad034e 0x6c44f842ff8e6e 0x1cdc3ff82ff0dae 0x1554293871485ff)))))) (q (q (q (q (q (w 0x1c52251c1a1034e 0x15544158527194e 0x256c413828f0c8e 0x1cdc17f84e50946) (w 0x10b402f826e8c17 0x40426580010776 0x195442080ff0206 0x175c48f405f8142)) (q (w 0x1f7c3f0805f0dee 0xa3c01487f10ec2 0x129c33d895b104e 0x1394251856f0b06) (w 0x5124f8c73705fe 0x13c5dc85870636 0x4640ec88730996 0x1f7c02f86f70bae))) (q (q (w 0xa3c01487f10ec2 0x129c33d895b104e 0x1e6454f8a950ade 0x1cdc27284a30b06) (w 0xbfc4f88a030c16 0x74c41f86d6809f 0xbfc272860b009e 0xa43f8895b104e)) (q (w 0x17e5de8620809f 0x13e32a804f1971 0x2dc0e28bc9085d 0xbfe0ff88270caa) (w 0x239414182051885 0x1b5c0ee83970736 0x173c3bf80a105fe 0x13c2c187990f86)))) (q (q (q (w 0x1cdc01487f112b6 0xe6c1308b5885ff 0xc6e0ee89d9072e 0x71459c85911281) (w 0x1f0c17f831b0dae 0x209c32a8647009e 0x13e01487f112b6 0x17a17fc9a70c41)) (q (w 0xbfc1ca8b5d04f2 0x13943108495131e 0xbfe2c187991216 0x7741418b390dad) (w 0x209c3238397072a 0x18942c887f112b6 0x13c48584e50052 0xc6c4f086d6885f))) (q (q (w 0xbfc3bf842f05fa 0x18943108591177e 0x256c41386470fc2 0x242c27280290fe2) (w 0x1bfc53042ff809e 0x20ac50e87148637 0xc6c50185130a4e 0x18942ff8bbf092a)) (q (w 0x193432387e10c42 0x242c272802912b6 0xa617f87c3009e 0x13e32a8a3d0339) (w 0x1f0a0b6c2d302d9 0x1e643238037051e 0xb4e014880b0b06 0x18c1ca82f30a19))))) (q (q (q (q (w 0x4640638d4f00ce 0x18842d4897707f2 0xa42c187990c4a 0x21bc126828080c7) (w 0x160c3cc80630426 0xbfe0d9819c80c7 0x1b5c17f80951971 0x242c014880b0caa)) (q (w 0x19546c787f085ff 0x129c64e431b9216 0x1f0c5408714885f 0x202c0d081b50352) (w 0x6742c187990052 0x10bc18d44a38caa 0x12ac39b82ff0946 0xbfe0148bb1094e))) (q (q (w 0x66c00c80cf021d 0x16a218dc19d04e2 0x125424b8623193e 0x1b5c3f883c70772) (w 0x103c18d80950142 0x19cc30c83ab0ade 0x132426586990d36 0x1f84094811909b6)) (q (w 0x133c32a87df102a 0x1f0c0da82ff0ffe 0x160c3cc8647006e 0x1754014880b0e6e) (w 0x10be08e8a248637 0x1e64251ca210639 0x132c1e385cd0b06 0x182e39b80a10fe2)))) (q (q (q (w 0x9b42b98bf71055 0x102c2258075047e 0x1c5445e867b00f6 0x2054628857715e6) (w 0x27404987610fbe 0x2843f880950dae 0x195407f81990296 0x191c01b87c3036a)) (q (w 0xa440585830f32 0x176c2dc88228c33 0xa440586470896 0x261426184588cf7) (w 0x53438a840b145a 0x18643d7867b0d2a 0x46c0cc869d0296 0x1f7c40a860b01fe))) (q (q (w 0x1f0c0da86550ec2 0xa44058647006e 0x27404986f70baa 0x1fc421780950dae) (w 0x1e643ff87370142 0x4ac1c7414d8b06 0x1bdc0a6819d0257 0xbfc26786550636)) (q (w 0x191c01b87c3036a 0x202c39b85830f32 0x21c41d5414d8052 0x13242d1869b092a) (w 0x46443984db0c42 0x2b5a18dc4cf0252 0x103c31286210b46 0x10aa22cc4c90fc2)))))))) (q (q (q (q (q (q (q (w 0xd5441544958142 0x20541c7838d064a 0x1a5432a86470ec2 0xdc3e181b508b2) (w 0x133c40587370c8e 0x534413831b0dee 0x1e6401482ff0ffe 0x1f8440a87df0b06)) (q (w 0x2842e487f08637 0xdc3e181b51082 0xa440587370c8e 0xc6c07f85830f32) (w 0x8b20a6c14d104e 0x19540a6831b8b96 0x4ac0da819c88b3 0xa440581b50c8e))) (q (q (w 0xee2095c7370caa 0x132c1e385a91432 0x6c21587f10992 0x6740cd80cf021e) (w 0x19cc1d5840f0896 0x46434c869b1202 0x6d409586f709b6 0x1e643ef88150fc2)) (q (w 0x133c014880b0b06 0x209c17f87ff0e6e 0x19540a6822d08b2 0x43e17883188037) (w 0x32e2095c5cf1215 0xa44058647006e 0x160c3cc87c30caa 0xe5442c8b568757)))) (q (q (q (w 0x1f0c01b822d05fa 0x19542c187990c8e 0x13b437b80291016 0x29b426783ab1216) (w 0x242c27485a90c3e 0x2efa225c5d50756 0x8b43f08c2d0ba2 0xa44058647006e)) (q (w 0x1e6431286210caa 0xdc11685cf0b06 0x1954014880b0c8e 0x2f1a22cc5830f32) (w 0x116402f84db85fa 0x202c3238037045a 0x1f0c31086550052 0x8b409585830f32))) (q (q (w 0xa44058647006e 0x160c3cc87c30caa 0xcd468e81e08257 0x4ec1b2811d0a6e) (w 0x95c485831d062e 0x84c150839b10de 0x1f84095844b0756 0x191c3e18037045a)) (q (w 0xa440585830f32 0x172c413412b8caa 0x1f0c01b822d0256 0x160c3cc86550c8e) (w 0x2a6a095c0291016 0x12021d5c7370caa 0x25c00d444b8caa 0x6e39b812b052e))))) (q (q (q (q (w 0x209c22cc4451079 0x1cdc2e887f10b96 0x182e014880b0256 0x9340b185030501) (w 0x1b5c37f80628a07 0x140c437801b0b52 0x133c26c84d70c4a 0x112c2e887f10c16)) (q (w 0x1cdc37b8d150d3a 0x3fc08c811d0236 0x4ac1c480291016 0x160c3cc85cf1216) (w 0xbc200dc5cb104e 0xc742e783190b96 0x6e2c187990036 0x111422c84cf1b01))) (q (q (w 0x1cdc00d82830c8e 0x1fc4014880b0256 0x25c1d540638ba2 0x18c41382ab0dae) (w 0x6d400d85d10fe2 0xa4405812b0e6e 0x4ac3b1882a80c7 0xa0c14f8c250f5e)) (q (w 0x202c0958737036a 0xc7410983190052 0x160c3cc80630036 0x6c087831c8037) (w 0x160c3cc80631202 0x18e4bb85a88037 0x3152087c1b50e6d 0x2c090429f977a)))) (q (q (q (w 0x43c40542ab8006 0x1fc21d5c12b0052 0x3fc0f4844b8b9a 0x1cdc32a801b0efe) (w 0x53222cc90b0756 0xa440584d909ae 0x16ba0a6c01b0efe 0x191c12085bb0ae2)) (q (w 0x15b441544d78c9a 0x326a26cc7df102a 0x205426c88530646 0x191c2a1812b0ec2) (w 0x6c3bf82d3029a 0x1e6422c81190dee 0xeac014880b0b06 0x534691844d09ae))) (q (q (w 0xeac014880b05a6 0x116441181190dee 0x6c3bf85830f32 0x5342e48826829b) (w 0x1dfc05087f1103a 0x1fc42e687370036 0x1cdc00d877f0142 0xeac07f8655033a)) (q (w 0x404193414d8e6e 0x19b433a86670d0e 0x160c3b087df102a 0x195412a813c864f) (w 0x6c3bf85830f32 0x348c405413d829a 0x22442e42558052 0xba41918b590dee)))))) (q (q (q (q (q (w 0xc743cc40898256 0x1652174c14d0b06 0x145c3d78715010a 0x22457a866f0aee) (w 0x8400b8027018e 0x20541748abf1212 0x160c3cc87610fbe 0xa1414480291016)) (q (w 0x242c095801b0efe 0x2262d282830b8e 0x31c0438ab30995 0x2afc4848021004e) (w 0x242c0a6801b0fc2 0xe2c0b4871505d2 0x195432385a50112 0x8614185c70256))) (q (q (w 0x99c55983431515 0x1f8412f8165159e 0x1e6460c890b0036 0x2e92044c14d0b06) (w 0x179c60c808914de 0x160c3cc85c70042 0x150c0a58283029a 0x110c51f843f0c8e)) (q (w 0xa440582550fe2 0x1dfc05086550336 0x2010c7f10036 0x9bc067801900b6) (w 0x2840f4819b04e2 0x205441585150003 0x1dfc32a87610fbe 0x9543f884430036)))) (q (q (q (w 0x150c01080291016 0x1724014880b0c8e 0x53460140198e6e 0x6c2c18799174a) (w 0x6426782ff0ffe 0x133c02740198b8e 0x1dfc05082ff0ffe 0x1ffa010c7370036)) (q (w 0x15a2027c2ff079e 0x1114225405b845e 0x209c014880b04aa 0x111401040898032) (w 0x6441380291016 0x13c3f840218112 0x53404484cf0042 0x132c1e384a28043))) (q (q (w 0x160c3cc84cf009f 0x844858019029a 0x160c02787988113 0x844858019029a) (w 0xe4075812c819f 0x19c4691844d0d2a 0x16433781f5064e 0xc9418e8205027a)) (q (w 0x20541c7838d0646 0x195432387610fbe 0x53409585830f32 0x216404d809d081e) (w 0x209c16980890dee 0x202c00d877f0032 0x1f840678ab30052 0xe639b80211216))))) (q (q (q (q (w 0xb4c39b8aa30639 0x1dfc0a68019104e 0xe42c187990036 0x6c276804e8037) (w 0x640a685830f32 0xc7200dc0211216 0x132c31283eb143e 0x53400c80211216)) (q (w 0x151a010c5830f32 0x1fc42228021099e 0x191c00c88270036 0x4ac08780291016) (w 0x64a00cc0291016 0x247c2ab401b817e 0xa61bc89b88043 0x10b201cc3f700a1))) (q (q (w 0xd6456e404f8142 0x1666238d2a80a3 0x172c3de8c970f81 0xb6c3b440898b9e) (w 0x33e2e78b6e8137 0x2a3a075c5d111f1 0x2c0a087c2db0676 0x43c18b412b82c2)) (q (w 0x84c552824d01d6 0x94c3ce885b11f2 0x8e40b588fa825b 0x84c32a80250502) (w 0x216c07587b5019e 0x222067c0ff11f2 0xa8c044c6c7012e 0x223c0b18a7d0502)))) (q (q (q (w 0x2a94391809b019e 0x94c3ce87b70426 0x216c09680eb0f6a 0x23e4109831d11f2) (w 0x112421540cf90b6 0x1d40c3809081d7 0xff40b1850d14fe 0x1b1c04b84490852)) (q (w 0x1c8c3d9827b0546 0x1f042e887b503fa 0x94c3ce824d0b96 0x2562048c8f910b6) (w 0x1ef42af86550ca2 0x244140806d0b9e 0x353444787bf049a 0x2a943e183170582))) (q (q (w 0xc7408e82530f3a 0x216c06788f90426 0x1f040368b1e8123 0x12f41a385cb0502) (w 0xd1453f83150f8a 0x216c3d981630a5a 0x1e7412680030122 0x33e3df88f904a6)) (q (w 0x4b612983bf0f39 0x4f612981630f39 0x29f42e58c0f0501 0x17b423b85ff1a8a) (w 0x12f43df855f0be2 0x1ecc09e852114fe 0xc21286550ca2 0xb0448087bd0016))))))) (q (q (q (w 0x9343e180cf025a 0x1e74048885b11f2 0xb741df40cf84a6 0x1e7412680cf025b) (w 0x33e42d88f904a6 0x87450885671359 0x474447413d954a 0x536129879d1a9a)) (q (w 0x223a0b2c31d10b5 0x33c0b2821b1222 0x216c47c82530f3a 0xa0414e808882cb) (w 0x1edc3918c25021e 0x4ac447821b004a 0x1e7447c885b084a 0x223c10d831704a6))) (w 0x59409e814d0256 0x94c3ce8425019e 0x2264048885b11f2 0x89988e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8295701142369303929583004123660319),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,16241320050),(13,544756790596415182150296567953),(14,70427603630808318149271692),(16,1013424278791012512),(20,549504033309073455),(24,132506252222593),(25,136127569817955574348880391086603411529738),(26,1491007),(27,869295341987176495),(28,977373488317800582),(30,62870636635062723996123271),(38,132506251698290),(39,355825057190502431),(40,38690238422629056153649181),(41,111605799575566),(44,508932599234945041),(45,31738066224965565326655522),(47,118759538204838),(49,8855486620552029077654),(55,1094478076094898315),(59,136128234229114510654125435729395507666950),(60,36876591452328371157786674),(63,65590719657141344337510539),(68,12885426239),(70,516126),(77,842273747041968275),(84,932325396946477086),(88,113261375783055),(89,117659959230615),(104,117660630597718),(105,282270278373146871828672757766),(106,1013428676367556761),(112,133605830647955),(113,113262583619662),(115,126458199466090),(116,4612194978516896579613),(117,508950193299922958),(118,133605160050823),(119,1859759),(121,64383048328715367900954771),(124,869297542688546844),(135,599227664146374267828004282506),(145,98968060395688),(146,391843406298734606),(149,927844337710162058),(150,1094477526070542475),(151,2028404386284037923462673126735878),(152,8302003221998886633617),(153,12483256350),(156,8486204891527316242454),(158,8965959893570219597962),(167,8929305122044661924040),(169,1013430875457790097),(181,1900633),(182,118209782390931),(183,1012654900665982928595003260938),(184,120959836577949),(187,869298643206905995),(188,106114483200145),(200,133603213631623),(202,1094498419341975746),(203,869297543158308894),(204,279240771163602966),(205,279240771163602958),(206,279240771163570190),(207,279240221072211982),(223,123155772473377),(224,123158188490785),(226,1040393640490704913),(227,83569393803297),(244,2914864812663677116438),(245,194621209362531),(246,100617394946216),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(257,107214464712872),(260,355820107844632593),(263,4169256927623446388768),(264,10847144912192706764806),(266,788223404620783751),(272,8486340029209193005143),(273,8486326532155951661190),(274,55012618834602977764950150),(275,1035927981531652230),(277,1621361293842251815),(278,11677450286),(281,74051429380895937810751580),(295,102266259734699),(296,95669055742090),(297,516155),(299,106115489980585),(318,1040434330542112918),(319,1099010262756090006),(323,117660227911766),(325,106115422920880),(329,8892344074953217540253),(330,117660629778465),(335,1085494516071702694),(341,117657945956491),(344,1085466478256726161),(347,846779546229653676),(349,1008918480274292890),(350,1080969475564880016),(351,4722875442959758254112),(353,562982392705753130),(358,963872585375948886),(359,4722659249833927499793),(369,38991658108215576318369817),(370,1089971177462849682),(371,1008923974476578905),(374,123709488234653),(376,1090003066655498407),(377,134706416558269),(379,133605428469966),(381,869283245211238416),(384,1008912432088178718),(387,35968457975834282608156703),(390,8892344065607838744736),(397,16173744174),(399,918831641232777354),(406,70376462540859),(407,8892199942172217614513),(408,8302030242499421012125),(409,123709890961602),(414,508965587134054430),(420,475423986523432632772171399199),(423,1013431426757517506),(424,8966158070098450612428),(425,869297544232149145),(426,123617277192009961460531234),(429,4612235521361185693756),(430,106115489980587),(431,842273747176325270),(442,6899906535768945041547),(443,4722659249834464370713),(445,532543),(446,8302030243599805333661),(447,4612167936026263920666),(448,128103306305670),(465,14497276099),(471,58336869654602083321651334),(478,4612194984015327404061),(482,117655731068958),(487,1040450275608486038),(490,1089994819379003581),(491,119310837670039),(492,1035941177416278150),(493,1035945575462789254),(495,108807677701377810869059622),(496,851282596369686674),(499,972895731106586825),(513,1486246156249423882),(515,15101255875),(518,114912791191690),(523,2287607951916737413137),(527,819738705199775883),(531,508960089509019718),(533,43985767284750),(535,972895730905047175),(537,14094540954),(538,1040449725516693654),(540,62266542601536204991356950),(541,118760209195168),(551,15033958529),(554,1013430876867133593),(555,1013426478418354370),(559,864795044317855900),(562,1085484072456175761),(569,1080987069898670224),(570,1080990368768385136),(576,644048833722179606),(581,1089988771796639890),(583,133605831123154),(586,360331405596942367),(588,69521389057112788866498754),(590,995413729243398294),(592,121508719665298),(594,1080980472493310064),(598,6419746178422087532561),(599,4390716941745265041422),(600,531473140380483654),(601,396364601467912214),(602,531473140380483606),(603,16309223637),(604,531473140380385302),(605,531472590289027094),(606,864795044317896860),(608,73148904381205028753825944),(611,131949784834078),(621,1103488023725990055),(622,563012083009781840),(624,118211795427475),(633,119310703411353),(639,4501487472134567878682),(641,56524034368044643432644747),(647,66498483964537087903039633),(650,123315045737123898500644930),(653,963849490866233359),(655,7121285486199533084817),(656,6899906535768945041562),(662,842273747042107549),(665,4353868498943659786262),(666,508960090113040416),(667,873796744135131270),(668,463918595744325646),(669,133603750527158),(670,123709823836320),(672,1094477525197996179),(673,576514084792107040),(674,576514084792041504),(675,576514084523606048),(676,70376932425790),(688,85771571175457),(689,846779545692528779),(690,16242229475),(691,1884387),(694,122408351372412926619615298),(698,517972787999858758),(700,123708011577497),(701,549472143847866410),(702,133603213631638),(705,133048893849655),(710,133602676686911),(713,6752197464743073595478),(714,842273747176317063),(715,8265069139324829949967),(716,1013424278388080797),(717,16174727231),(726,563012083009732682),(729,8117049331472428130346),(730,8966135548799832473746),(735,851249056633938012),(747,15503794329),(753,12885958686),(757,1080969473349263407),(759,1094478076094898346),(768,8486470663288824971398),(769,4612194960923368357905),(772,69820188958170200666505248),(781,8657911873),(796,98967590600871),(797,106115422855322),(801,16242237609),(804,58033051536459823407415313),(807,648586521364127759),(809,1035933479626268736),(811,123155504037921),(812,1008911876761067551),(818,995357646566055968),(820,6604465837232600956950),(821,14942159955973048975366),(822,14315123789751604543522),(823,15089887040847405711394),(826,14499591230488700059682),(827,14647165183078376472610),(828,14499591248083033849922),(830,120960171851915),(831,3350823),(833,7084391996402779259034),(834,123158188081185),(836,12282093703),(837,80273610948638),(838,1085491219483205826),(839,3187043),(840,14942313105852063088706),(841,1035908187906162790),(842,15052993570294320398402),(846,1089951383434608754),(847,1080944184179867760),(849,282281160218219458583758716934),(852,70376663900219),(853,702641815480746012),(854,1080992017499406505),(855,80273610948714),(856,391843406298734618),(857,508960089509019662),(858,391845605254864921),(859,3579024168757156331537),(863,105563586494497),(868,4353895519991332724758),(879,684627416971264024),(880,1080987068824666158),(894,126455515504777),(895,1712329),(909,508960090381475872),(910,3947895998188437757966),(925,783706608773414958),(927,819735405792378934),(928,837749804301860922),(930,927827290380312637),(931,8117490733172097663130),(933,927821796849270862),(935,963869287847886934),(936,8486470661088258187398),(937,133605831139506),(939,481918149437243418),(941,133605831188693),(943,116011027513491),(945,562985691509030944),(946,98967590600828),(951,1089992620355625120),(955,103366643605651),(956,8264650311160379858974),(960,11677958207),(997,1982587),(1019,72543150100206416271106090),(1046,133605160050886),(1047,8264925050529462878257),(1048,247715023881977881),(1049,121510599205058),(1050,2287612463763440263185),(1051,4353895526037841174575),(1052,68727396507707),(1053,977399330331181209),(1054,436897547735801887),(1056,292751570045681678),(1057,123709554950301),(1058,26296424184570101287297041),(1059,1080943081916342302),(1060,119311240405195),(1061,954878033860771985),(1062,7121168354119737008158),(1063,3800308532600855978026),(1064,1013429223304609926),(1065,508942495779250208),(1066,8855301932278463569979),(1067,1085491218744606873),(1071,8966135536155247419546),(1072,837765191424000014),(1073,123154966519841),(1074,8965991420966902775942),(1075,9039467613147485446204),(1076,4169256928722152669222),(1077,133605831139509),(1078,2287643980713756401678),(1079,1089973376687399081),(1081,15571017881),(1082,4722659249833994616863),(1083,1013424278857842841),(1084,1085491219751624864),(1085,963850593868234838),(1086,4722659249834732945440),(1087,132504104542368),(1088,1085491219751575712),(1089,905311496300560520),(1090,54408192786748712834834463),(1091,123709622419650),(1092,128106997809320),(1093,86322065752122),(1094,80273610948732),(1095,864771402066083904),(1096,1008886590141939808),(1097,869296994744795292),(1098,1013431426220679362),(1099,120960172269722),(1100,105558351282222),(1101,549472143847866394),(1102,972895731106586831),(1103,878307482668359705),(1104,70376932425787),(1105,107214867234971),(1106,1094477526070509718),(1107,1802435),(1108,16174817343),(1109,963875885588340800),(1110,117659958960158),(1111,869290946961080477),(1112,1040432131183337622),(1113,16376324249),(1114,133605159698599),(1115,1013427025824710702),(1116,8523265060698026549423),(1117,38690238436167346182168605),(1119,38690238422652148045447185),(1120,8966135551548611543186),(1121,103366643761291),(1122,106115422896301),(1123,846779546229497995),(1124,118761685704851),(1125,14430003350),(1126,1089988770453708864),(1127,132504104698031),(1128,128101427052646),(1129,869292043183980590),(1130,1049456368438526038),(1131,123708011634841),(1132,481918149437308975),(1133,131951596937240),(1134,15571099863),(1135,563017031550246974),(1136,117659959230487),(1137,1013428676904624273),(1138,103916131229862),(1139,12483674158),(1140,12483674175),(1141,529900599445647248913774854158),(1142,120960373612683),(1143,4169428061659701846030),(1144,100617327435806),(1145,85766269542459),(1146,14497161385),(1147,8486340029205837258813),(1148,12886327359),(1150,4169256924873861890073),(1151,869297544433631403),(1152,127005875363990),(1153,1035941176207663182),(1154,7563885732483294199948),(1155,216198623187427342),(1156,1035923583082487942),(1157,133056343752823),(1158,1035930179346415643),(1159,869297544702107818),(1161,4722929492202868924445),(1162,133605831123122),(1163,10335445067),(1164,6494024117452704669832),(1165,752135225852944398),(1166,972895731307823254),(1167,123709890822338),(1168,580990743364321294),(1169,4722659249284238778385),(1170,1013416579323601041),(1171,3947882487389488463886),(1172,126456051982442),(1173,123709555318944),(1174,16107700353),(1175,2170465435547780508135207559380998),(1176,9003105609687802462407),(1177,599232499111764944048062873734),(1178,1035941169831927838),(1179,563012083009683516),(1180,9039481125597648617532),(1181,463901001410535438),(1182,8597052035343395922076),(1183,62264439528618605265813529),(1184,16242245812),(1185,1094477526070542490),(1186,73148904453262622791753902),(1187,8855274904080005603375),(1188,292759816382890001),(1189,972846246572949552),(1190,563003285641371677),(1191,4169243409676597600270),(1192,72542412068313880431288347),(1193,783706608773414975),(1194,132504104689837),(1195,1080962878159519873),(1198,1597594),(1199,120960373604491),(1200,1085491220020134095),(1201,842270998531358858),(1202,16241795241),(1203,1013424278388351133),(1204,68009973429081234151317633),(1205,846779546565165203),(1206,4243233079294842822703),(1207,1022435325195247754),(1208,7084252354570109820987),(1209,869297544030929050),(1210,12953428128),(1211,128107534688406),(1212,62266542250263681467539470),(1213,1013429227600052418),(1214,972895730905194646),(1215,1013428127551529110),(1216,968389382498336903),(1217,133605092835482),(1218,111064097464474),(1219,1080990366620901488),(1220,133605428011155),(1221,995414828352340162),(1222,1013431426757492930),(1223,14161469587),(1224,1049462422732611744),(1225,936862535503896711),(1226,508960090112655377),(1227,1103487474507022492),(1228,7822338328240803946633),(1229,8486371567602402451558),(1230,8855450584058294812829),(1231,133605160050838),(1232,1094507216106168533),(1233,133605831123098),(1234,2914864813214439620625),(1235,134706416484541),(1236,35968753227335446456164366),(1237,3210012709596625584153),(1238,1094498968359362743),(1239,1013430876196315281),(1240,819734305005428752),(1241,127005270589486),(1242,131956428611680),(1243,4353683833214512390166),(1245,69521130672060028032958496),(1246,62871485144761566481203340),(1247,106115489833113),(1248,1013429226861772953),(1249,134702725243050),(1250,2914864804417272758289),(1251,265729972281516054),(1252,85772108693537),(1253,1040449725315375251),(1254,13087801473),(1255,1103498469489172659),(1256,2914864804417272725521),(1257,968374535332282392),(1258,3579060197554175295513),(1259,133605764030669),(1260,106114214789265),(1261,563012081197383710),(1262,131956832059439),(1263,1035925232752582790),(1265,1013428127618629826),(1266,4722929486155286315037),(1267,1040449725516931207),(1268,106115422724249),(1269,133056477716630),(1270,5903647236803349586055),(1271,12215238719),(1273,123708011675801),(1274,69521204589670402503540930),(1275,100063880601703),(1276,4722875449007676186672),(1277,106994436554917855330123818),(1278,468430992672743503),(1279,1013428676904296593),(1280,16376406231),(1281,123709823836368),(1282,1035928531555958952),(1283,968386083560824967),(1284,14497259731),(1285,1013429227197423810),(1286,118211594018951),(1287,1080943078694838302),(1288,116009685147786),(1289,133605830877331),(1290,133605830877365),(1291,1085491220020060320),(1293,4353679326865904680982),(1295,1080992019110232231),(1297,133604757135541),(1299,69521536631063729275470018),(1300,1094493471136932041),(1301,16376307865),(1302,115462278439051),(1303,4169450602749730758703),(1304,123709354016928),(1305,106115422896285),(1306,115462748348618),(1307,1040450275608510671),(1308,8597155608787634299030),(1309,1859783),(1310,7969961757748177854478),(1312,4722803380417381130272),(1313,3578947591070816616470),(1314,4612194984016132972623),(1315,576527828351696951),(1316,3210089279036695240729),(1317,1013430876129214624),(1318,133606300901530),(1319,127005875159175),(1320,123708816728209),(1321,95669055742095),(1322,73450582442805770187129014),(1323,810743601982406702),(1324,3210026236888182112281),(1325,6752183937996037775386),(1326,3210012722241076453390),(1327,123709890822174),(1328,8929305122044326346952),(1329,1035928531555983534),(1330,1080978823360118928),(1331,106115422879917),(1332,106115422748829),(1333,576523981403381822),(1334,134706416525492),(1336,8929305122042312843444),(1337,355810211233259542),(1338,8855306445777454497936),(1339,1085473625619144864),(1340,3210012709596625575950),(1341,1085486271748006097),(1343,58639839069354977142194310),(1345,65289927079803932852248712),(1346,644062579161038879),(1347,698105774689484831),(1348,972895730301067417),(1350,62871706699349633019265160),(1351,8929188015255713890442),(1352,8117499738170718306438),(1353,133057081671849),(1354,1040450275608289415),(1355,1080977166776803358),(1356,1080992017096761512),(1357,680077630741143566),(1359,15503917225),(1360,1085491218140373106),(1362,133603213631654),(1363,563003285104230429),(1364,121509458231453),(1365,132504104468625),(1366,869297544702107822),(1367,127008023060630),(1368,15033393248),(1369,119311441690818),(1370,16175005897),(1371,66801121378416405469405320),(1372,1089988771460898955),(1373,73148867559771176569258152),(1374,1040450275608289433),(1375,1035937327380496551),(1376,127005875183751),(1377,7969754636150751019153),(1378,1035951071812313184),(1379,10201554968),(1380,1094478076094898330),(1381,16309223605),(1382,73450582312183234219262006),(1384,8966153550553756844200),(1385,133605092581515),(1388,1085495614979235974),(1390,4722875425365692899360),(1391,134154915815625),(1392,1013431422394007576),(1393,7379566912182498173062),(1394,9664684048),(1395,8265010636517455102096),(1396,599232499111764944048062873743),(1397,123616834470152191827386402),(1398,810742502202212376),(1399,98967590600810),(1400,133605831139541),(1401,123615100291544634567647238),(1403,1013431425616593053),(1404,122105197422654854925770786),(1406,98967590625448),(1407,133605831155925),(1408,115462546604170),(1410,1013430876330262673),(1411,1008906376451637281),(1412,819708462119526429),(1413,106115020095645),(1414,819708462119526425),(1415,1094478076094660755),(1416,7121294492848293650486),(1417,133605830910133),(1418,4868253717377428188883566316748847),(1419,8264965602168368226400),(1420,73147908202978552159813771),(1421,7933036814230610911367),(1422,16309354677),(1424,927840490828922958),(1425,4501487493026295537711),(1426,1089992620221554834),(1427,8486511180284925698087),(1428,1094475326778867880),(1429,8302007724501284159645),(1430,8302007727250935922848),(1431,72846267106938949104754862),(1432,4612235521361185693788),(1433,1035947225669755014),(1434,113259361722383),(1435,73449401720558119835222150),(1436,4722875446807444717585),(1437,37783101309046415134425105),(1438,4612194984014454841361),(1439,594266230590089642579868377120),(1440,576523981403512894),(1441,396364601467789343),(1442,123158188392481),(1443,133605764030677),(1444,8486371572000851640494),(1445,1080966175620202523),(1446,869282699550007326),(1447,7158178969948368552070),(1448,563012083076890704),(1449,134156727894231),(1450,927847080649941007),(1453,869293696008708231),(1455,58640023505268317957251218),(1456,57128607958316401283940490),(1457,837768498281513018),(1458,98967590600734),(1459,102816552321087),(1460,8486430115490425069607),(1461,549472143847800858),(1462,100617462005907),(1464,65289410570967669760229511),(1465,1080977169931051089),(1466,481917598943272974),(1467,216198623187427345),(1468,1099011912761753775),(1469,73450730012249808406995078),(1470,968374537145409671),(1471,1974499),(1472,7600878270131204579382),(1473,106115422920864),(1475,7195099482442733838508),(1476,3800421136337515962385),(1477,12483256435),(1478,131953610063935),(1479,133056343490679),(1480,7969961829223346929810),(1481,963853886832238615),(1482,1013426478418247825),(1483,1008905284121591904),(1484,1080992019110371495),(1485,134156526600359),(1486,1090003066655506599),(1487,120959836332171),(1488,65289410570967669760229521),(1489,914332989407846546),(1490,16175005865),(1491,8892344074404938547394),(1492,123153557643360),(1493,963872585039691799),(1494,123155772309537),(1495,120960373448861),(1497,106114617516192),(1498,134704335896755),(1499,1049465171041706152),(1500,1080981022584717456),(1501,102262903267371),(1503,70428415467721786926940354),(1504,972895729495761046),(1505,118209782341767),(1506,6973445756351863447584),(1508,1080963428250927248),(1509,1089973376687440038),(1510,64684246648806721492082702),(1511,4722875449006535221265),(1512,963870386016215063),(1513,14430126281),(1514,8966158069546815512711),(1515,14094123101),(1516,8892199938323725557814),(1517,8855364996965891448886),(1518,918845935957803149),(1519,7121262966551994310710),(1520,1013416579524960410),(1521,8302003221452083970208),(1522,294663884419202946561789394975),(1523,4612235490020875821085),(1524,927841582420713487),(1525,16376553667),(1526,1013431426757615810),(1527,106115020071065),(1528,106114214731921),(1529,563012083009585200),(1530,120960373604556),(1532,292760367212609550),(1533,102265051635847),(1534,4612235521359776063517),(1535,1646791),(1536,134155519754434),(1538,38689795484595755224915985),(1539,1035941172315086919),(1540,103916131229846),(1541,810742502202146832),(1542,1099011915244781735),(1543,1099010262756090023),(1544,133055269232670),(1545,1035926881885814886),(1546,15570804917),(1547,8265069165717538734161),(1548,127555631227030),(1549,8965959893569615552647),(1550,4612194984014454849553),(1551,8966153550553756868782),(1552,4722929494952654995504),(1553,124806650757288),(1554,842273747646120104),(1555,4169175850733646520334),(1556,810742502202335366),(1557,106115422871725),(1558,134706416476340),(1559,869298093920968871),(1560,7121285486199667286183),(1561,3800277003555106447374),(1563,648550785088839695),(1564,72542412014223955658661931),(1565,133605092442262),(1566,133606300901577),(1567,133605092892873),(1568,1080966173405634672),(1569,355810761995763743),(1570,1080949682677350433),(1571,516143),(1573,8965986917367544127627),(1574,124806113878154),(1576,265729422391451670),(1577,2914878323462559227926),(1578,16376537319),(1579,16376406169),(1580,562985691509096480),(1581,7896044218846057586715),(1582,123159127793742),(1583,8301967184955530518673),(1584,1013428677307007121),(1585,842270998531358867),(1586,8302007717352176853137),(1587,8301971694054997754009),(1588,4612194960923368349713),(1589,1049431081818857606),(1590,698125016478736434),(1591,7896075762190894997590),(1592,8892344074403461726361),(1593,869298644482187441),(1594,7896075754493575372886),(1595,13087752348),(1596,123708011618461),(1597,120960708993171),(1598,8302007727250063229073),(1599,8302012229201295851673),(1600,562982392370028573),(1601,8302025743848804311234),(1602,1085491220019953824),(1603,100063813394486),(1604,265742616665235481),(1605,4612194960923368480800),(1606,1103503417291497651),(1607,123314123386405014953541657),(1608,16107962497),(1609,126456051982423),(1610,1099001469213524120),(1611,4169428079254035374094),(1612,7896030713549163741318),(1617,1080990362393010288),(1618,62266763768818552872976422),(1620,837731659272388666),(1621,133056342974570),(1622,6752183905009883537422),(1623,16175128792),(1624,56523849801464234482458638),(1625,1094501715594895529),(1626,846779545893945483),(1627,126452159668339),(1628,15502655534),(1629,7859033637662647066764),(1630,873798942822842502),(1631,62870046285209169762017416),(1632,972894080295428275),(1633,16241352734),(1634,66800826302568819349110920),(1635,6752197464743073595422),(1636,16107135088),(1637,1094478076094881946),(1638,126456924520550),(1639,1080977168656080974),(1640,7969952794534623781000),(1641,126458199982199),(1642,810742502202245148),(1643,4722659249833994739744),(1644,1080962878159519856),(1645,515043810768819082324989821067),(1646,4462605538907061055616509398958228),(1647,16242319529),(1648,7084207325725359611937),(1649,98967926169768),(1651,126456051982451),(1652,6862891410292029530143),(1653,16241868923),(1654,133055269265494),(1655,72543445221096600969805856),(1656,4612194984015663063088),(1657,1094498966950027442),(1658,869298643609649198),(1659,1523835),(1660,16107184225),(1661,1080966172666880043),(1662,1007646),(1663,927843781712404495),(1664,26297051441422601822609425),(1665,126451824091242),(1666,8855364976073895190575),(1667,64685132092567345701568544),(1668,72543851081007913249931343),(1669,102266326073402),(1670,67703388029099844661796902),(1671,133057014095984),(1672,869297544030847121),(1673,8264843959342521901081),(1674,105563317608481),(1675,1035927980054863896),(1676,70376932425775),(1677,8855473062466562695215),(1679,85772108308513),(1680,106114617548957),(1682,62264291905137414871695377),(1683,133605428486346),(1684,56220363553628550863257622),(1686,927827291655610446),(1687,1090003066655006832),(1688,106114214764689),(1689,4353895502396998934550),(1690,698092029250625550),(1691,126458199507063),(1692,131955220652110),(1693,1089975026156232870),(1694,58337533795945979126816913),(1695,3947959048583220944927),(1696,680086977596620831),(1697,1089997567486255182),(1698,8486470663288825241750),(1699,797195961876471822),(1700,123157785567328),(1701,133049564938337),(1702,118210050842771),(1703,4543774792309250173201555955736712),(1704,111064097464459),(1705,102816284008587),(1706,1089988771125354635),(1707,8855279413732316332144),(1708,1080966725309087856),(1709,105565599522880),(1710,5792966772361025167496),(1711,56825306493165181198278796),(1712,1089951383434608763),(1713,1035933474257379361),(1714,535964093543481376),(1715,133051108515864),(1716,864776896872423488),(1717,1035945575395172486),(1718,1094492919233200275),(1719,1089994819378880672),(1721,2914864803867114258449),(1722,7121253958802984001708),(1723,2287661995112265916430),(1725,990910129817370828),(1726,1769577),(1727,120960037904523),(1729,117660630130774),(1730,105563317870616),(1731,126456723152998),(1732,1013428676837523616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577391 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc048c17f0a19 0x135429a40cf9592 0x59626a89e4829b 0x117c25e81fd0449) (w 0x13943258d0682d3 0x29440d085c909f2 0x273444384610b32 0x24b20fac44f125a)) (q (w 0x24fc11642258b92 0x1c5c0dc864b0b96 0x1f1427c8d8503ea 0x113c2728d83125a) (w 0x172c3b541f5844a 0x7d432f8a790142 0x155c0d085c901c6 0x361423084f5123e))) (q (q (w 0x221c2728d8309f2 0x192c227892d139a 0x186c3df41f58bc6 0x97e0fa862484ab) (w 0x157c12f859113f9 0x38c2e38d8704aa 0x24b45508d83044a 0x29ec2a840e3889e)) (q (w 0x171c4fa891f174e 0x38c55a82258b92 0x113c49689cd03ea 0x7d60d68a4881c7) (w 0x5212ac3a30f99 0x1ee212fc00f0026 0x66a13dcd15035a 0x38c2a442d3812a)))) (q (q (q (w 0xbfe317854885d3 0x222193c6130a91 0x2ea4405437b86f6 0x94c3188548871f) (w 0xefe47a83b88757 0x16a2207c65b0fe5 0x196c2a4442989ea 0x38c1bd8548885b)) (q (w 0x113648585488897 0x76c35d8d010db5 0x1bb2227c1a103ba 0x6a40d187f511ae) (w 0xb34395870b050e 0x11660d08b83059b 0x344422c89d90e9d 0x143a166c1a1059a))) (q (q (w 0xb3414a44598a5e 0xb361b28342852b 0x1b343fa81b30e55 0x210c27c845f852a) (w 0x1caa22fc45f0342 0x1b3422f870b034a 0x6ac395445f852a 0xa54366845f0dda)) (q (w 0x215c57b8c70852b 0xdc46b87f488bf 0x21fc40087fd0cb6 0x7344df877318de) (w 0x1186068828718ea 0x1e52251c5130a85 0x359226bc7fb0c2e 0x16dc40043098612))))) (q (q (q (q (w 0xc1e1838d6489b3 0x1762287c4510a89 0x145e2c888d509b2 0x13e42b4c8e103d1) (w 0x13644fc45718fea 0xa542e387fd0ae2 0x17343f386550c8e 0x173c32a822d19a6)) (q (w 0x145c395862519a6 0x1fec3c686150c8e 0x75c2b4830089b3 0x1b341cd839503ba) (w 0xa3c14887e70f6e 0x8b42e387fd0b9a 0xa0c1438655052a 0x334c2e78cd309b2))) (q (q (w 0x13663158548850f 0x10b225bcaff096d 0x15a640085178c56 0x27fa2b8c6290a91) (w 0xe14395457789ee 0xa1c2b445bb8f1a 0x117a2b4c5bb0ff6 0x29b4657445f839e)) (q (w 0xc43fa45bb98aa 0x1fea2f1c0e30cba 0x20042f1828709b2 0x1ff42cd85690ffa) (w 0x33cc15b42878ad2 0x15a616c820116fe 0x166e1298b670f05 0x9c41398c39128d)))) (q (q (q (w 0x134426986948bc7 0x121424182e489a3 0x134e32e89e485cb 0x10740c545ed8f36) (w 0x182e3ee891e8be3 0x25c3be85d10fdd 0x77439a86d5012a 0x108427c89bc8c33)) (q (w 0x10863ee83e90772 0x1b54210834f0879 0x1f742e8877d012a 0x28c42ac85570126) (w 0xe6a1a7c0e30c32 0x1b543be8421854e 0xd3c3f780970142 0x10fc39a80e30c32))) (q (q (w 0x186e3ee8598869f 0x155c2ac87dd0665 0x192c0838d728cbf 0x19c64ba80e28ccf) (w 0x197e404843f0cbd 0x142a339cb4b0335 0x29e233dc5071746 0x192c0ed86f50342)) (q (w 0x202432f8735069e 0x25dc312468781c6 0x280c272891f1536 0x10fc3ee86870ffa) (w 0x1cd40d0834f0c96 0xa021a7c8090cbe 0x58c34f468780d2 0xd7e109835e8d2b)))))) (q (q (q (q (q (w 0x152234cc3370631 0x250c1bd8d0f1a5e 0xd8c12d80e30d32 0x29fa1afc21d06be) (w 0x1a661af821b0fba 0x86c34c80df0d29 0x1a561af8247067e 0x1a5461288c71aad)) (q (w 0x86c34c835f0426 0x1a56617896a86bf 0x6721afc35f0639 0x2d7c2254699835a) (w 0xcfc3ee80690502 0x93409e469b8686 0x4f404d869e827b 0x209a36bc35f0322))) (q (q (w 0x1bb641086d705fe 0x1bde08d811d0d3d 0x183c071837b0dd9 0x209c1af86f70ffa) (w 0xbf466c46d78dae 0xc5c1098c0f0d2a 0xd7c3ee85370d3e 0xcd414046959856)) (q (w 0xb446128b5f04ae 0x140158025062e 0xd7c3ee8c2b0d2a 0x18bc03c46958dae) (w 0x209c40d8d2f1042 0x2a942ff83170582 0xdec0d8819c80f3 0x78236bc7350f82)))) (q (q (q (w 0xe6c09d82ab1402 0x28c36a86d706ca 0x187c11c82810126 0x3fc2e780790c42) (w 0x1e634a824d06be 0xdec14081a70901 0x30ac13087130f82 0xcdc03c8c250a42)) (q (w 0x1a54126835f01fe 0x1a6a03cc3170e6a 0x18bc126800b1a5e 0x1e42e788271042) (w 0xc5c1688aa50d2a 0x12060d3819880f3 0xd140a5815b0e26 0x1cd434a824d01fe))) (q (q (w 0x1f0403c835f062a 0x270c66c435f86f6 0x84c1af8c2b181e 0x1e634a824d00f2) (w 0x31840a985771319 0x14862418b8e86bf 0x18be1cb8c730735 0x16a234ac60d0031)) (q (w 0x254477469b87ea 0x26641f780c68daf 0x13441346ed8772 0xcac43e47158cb6) (w 0xcae32280a104de 0xcaa39bc3850119 0x2a32195c253051e 0x1d7c580474f8826))))) (q (q (q (q (w 0x5123afc00b02c2 0x72c5d041458086 0x11b64ce846c8ec3 0xfea3b4c1150b25) (w 0xfdc4c545a18b42 0x6223bfc13f0286 0x34d4658478d82ae 0x6a3d7c28f0ca2)) (q (w 0x133c29a401b8182 0x1f0e0eb80cc8183 0x84c0e68aa506e1 0x31a3efc7651766) (w 0xefa1c0c381176e 0x48403684231566 0x2bc2e184b708e6 0xa0407785d1004a))) (q (q (w 0x1f7c0be81d502fe 0x2f2c6988bb316be 0x36c2e5837106de 0x1f940918213063a) (w 0x198c0d88c0482fb 0x144425f814e86df 0x25042d38b190a1a 0x36c012853700da)) (q (w 0xa0419b82dd0fca 0x5f416e89410472 0x48c109831d0b96 0x139462b812082fb) (w 0x131c3bc8728877f 0x108e1bd8b45033a 0x1a2c44881b5057d 0x108c051874b111e)))) (q (q (q (w 0x24c32d80ff077e 0x224215fc4cf004a 0x28c3a586af148a 0xd9409d83bf03c2) (w 0x164453682bf1766 0xc7401285a500f2 0x19020f0c941046a 0xd1c03c865b17ae)) (q (w 0x108e1c3819c857f 0x280a180c3010dc2 0x77409080b1086e 0x3fc180802503b6) (w 0x5f221bc1a10126 0xcdc3e58437057e 0xe540a78c2d066a 0x2a7c21d82390b4e))) (q (q (w 0xb6c16e81fd19be 0x18842ff862505a2 0x147c2b180ac829f 0x299c615836304b2) (w 0xb440a780ad8246 0xb44056414f804a 0xefc18040ad804a 0x259453681a1072a)) (q (w 0x24c07f82d10c5e 0x940a780ad19be 0x78212cc2dd05b6 0x95c19a817d0ba2) (w 0x2b40fe864304b2 0xb4416d82dd029e 0x53e0ce868a815b 0x174453f81e102f9))))))) (q (q (q (q (q (q (w 0xb6c007824d00d2 0x173c16881fd004a 0x2ee41ea417d85ba 0x169c0be8a7f14c2) (w 0x9416882dd1282 0x17440518069001e 0x1a542a4417d8b96 0x38c0ce873103c3)) (q (w 0x3fc16e87cb06f6 0x2b40518b450126 0xfd466042598b9e 0xb744a085a9076a) (w 0x173c2e582bf85a2 0xc042e7817c8603 0xdec17f417d84b2 0x315c36f425981c6))) (q (q (w 0x1a2c67081ad0fa2 0x2b41bd814f111e 0x24c16d81f101fe 0xb6c0f883b1139e) (w 0x235c2038120829f 0xdc32e87e485ff 0x152217fc2ff1122 0x1cec17f80e312a6)) (q (w 0x257217fc2db03e2 0x35d2180c1f10676 0xc0414082591856 0xc5416882ff0d5e) (w 0x53c16d82dd0d3a 0x1cec0d781e8829f 0x13943a585cf1122 0x164c12a85cd0dbe)))) (q (q (q (w 0x1a543078ccd10f6 0x1a2c6b0814f0caa 0x7c416e869d01fe 0x330c2a4414f85b6) (w 0x7a61bd80e31216 0x1fda12cc90b0895 0x30442a442ff86f6 0x10de28f839a8603)) (q (w 0x3454377827b0e59 0x68432b843704f7 0x12de6468c94886f 0x158e2a481991821) (w 0x164e3968a730fd1 0x30b424584910c41 0x1ce40b286fa8923 0x32440cc86dd0e56))) (q (q (w 0x2ebc21b8c4701fe 0xb44248850b0296 0x47425b82dd05b6 0xba20b2c14f022a) (w 0x171c260890b0f96 0x311c08e82dd02ca 0x142a0b2c14f022a 0xa3c5f944378946)) (q (w 0x12de30780188947 0x311c0718a6b100d 0x5943fa82dd1016 0x15c22e1c14f023a) (w 0x170c260880d1922 0x59440587f50c1e 0x47408a82dd188e 0x43c1404165829e))))) (q (q (q (q (w 0xb6c16e8b5f0ba2 0xb7426086e105a2 0x4543448009062a 0x43e0b2814f023a) (w 0x33b46b389d5071d 0x242c0f4814b0a92 0xb742e885cf151e 0x38c08e811505b6)) (q (w 0x594087837b045a 0x12dc2a4410f829e 0x2d7c47f828082cb 0x1dc445f877a83d3) (w 0x1e044b282bf0b9a 0xa0c3be864b05ba 0x1304623851f0d82 0x2434481e9022a))) (q (q (w 0x47416e82d1062a 0x30021c7c2db029e 0xe544e783370866 0x311c45b848b071e) (w 0x7a408e82dd0c96 0x53c0048689021e 0xe3e16d82d1062a 0xcdc2d3891f0a15)) (q (w 0xe5409189410922 0xb44004811d14ce 0xb740a7810f05b6 0x1af469287328917) (w 0x52c0cc87350e72 0x1c15f863b0b9a 0x47426080ff12ca 0x53c168838f022a)))) (q (q (q (w 0x68428f828305ba 0xe3e2458c73072e 0x2bdc52881d31495 0x122c35f85628917) (w 0x173c15e83430296 0xafc67182610b3a 0x2407f8239000e 0xdec071811d022a)) (q (w 0x25043e5814f071e 0xaf6168810f05ba 0x38c2db81650ff5 0x130607185d906f6) (w 0x12dc14785cf0ee5 0x13042a488cd1216 0x2f72260c37b01c6 0x10f40fe81d30832))) (q (q (w 0x117415f80c70196 0x2543f786d50b9a 0x1f040d6819d14e6 0x3fc03c877d0dea) (w 0xb400f81150d12 0x53c1c7837b021e 0x13040b28800821f 0xe3c1bd80e3021e)) (q (w 0x16443e5814f023a 0xaf416882dd1282 0xdec071811d0602 0xb743e5814f071e) (w 0x1f2c2dd8258821f 0xe3c08e82d105ba 0xba2087c10f029e 0x1cc4091869512aa)))))) (q (q (q (q (q (w 0x25042dd88f10b4a 0x53e16e808d05a2 0x96655984f30241 0x78c00e8b350339) (w 0x7041bd822d01fe 0x124421b8592803b 0xda40e0801d0232 0x38c0a780ff066e)) (q (w 0x16ec4a2837b045a 0x20c53683bf099e 0x177c2e485a50246 0x172c00782590bc2) (w 0x250416d810f0006 0x9a200ec2d105ba 0x20c2f0801d0b82 0x3c00182db04b2))) (q (q (w 0x25042d281230496 0x7608782d105ba 0x38c4b08a270899 0x22ec387408386f6) (w 0x643de881f100a 0x168c041844b0d2a 0x17fc3e5894501c6 0x30b464683750c42)) (q (w 0x92c007801d0c42 0x16ec4a085a50246 0x43c2e582dd05a2 0x20e1bc8088803b) (w 0x43a044c0e30a92 0xbcc6bf414f82fa 0x8e4312861f04b2 0x53c28182610246)))) (q (q (q (w 0xb6c16e816314fe 0x43c007800305a2 0x273c45b86e0829f 0x1b84500822d0c96) (w 0x48411688f9003a 0x53c16d810f0006 0x235c0f486e082fb 0xc5416882db015a)) (q (w 0x5f400e810f001e 0xdec0a7822c82fb 0x12fc516417d82fa 0x5f413586ac83c7) (w 0xb741688941003a 0x48c12588c282fb 0x5f608782d102fa 0x9a6414828f0f89))) (q (q (w 0x96420a81e31aa9 0x3c00182f30c42 0x964616862083c7 0x3c0018d7f0a16) (w 0x5f419b81e305a2 0x5f616e82db021e 0x20220f1c3bf0c41 0x48215ecb73182e)) (q (w 0x235c1ea8c2d113a 0x782174c1e310a2 0x311c4068805162e 0xba464886e1006e) (w 0xc1b181230c86 0x2b40f4817d003a 0xb6c18a810f001e 0xafa056c2d105ba))))) (q (q (q (q (w 0x2b41ca82390b9a 0x5f400e82dd1282 0x78440240ad85a2 0xc0b18a90821f) (w 0x1cc416786d083c3 0x30820f4c0e30f7a 0x32ac3de881f051e 0x152407186951a5e)) (q (w 0xb444a0859101c6 0x1f2c056837b045a 0x173400e814f05ba 0x9f417840ad82fa) (w 0xb740918a93063a 0x8b20a7c0ad05a2 0x10aa0bec6e11152 0x35dc39c427d8952))) (q (q (w 0x1c32168c7b10e2e 0x320440642e9938e 0x1b3c4178b7686eb 0xefe59a8906871f) (w 0x16a21bc65d0e71 0x74c62f405b87c6 0x113621f84a287c7 0x1892248c4170d89)) (q (w 0x77421044a989f2 0x130639b819e8843 0x1892281c5e91571 0x30c4590451f910e) (w 0xe1c3b882131856 0xdea2b1c08d06f6 0x8d446e4571921e 0x1cec52b88d70556)))) (q (q (q (w 0xdec45483870dc2 0x17442c9c02b011a 0x3642b8833f06c6 0xd1418a856306f6) (w 0x318c2c9433f862a 0xcfc1b18339062a 0x2e722b1c37b06c2 0xd842b1821d027a)) (q (w 0x158e19f837b1152 0xe5413a89b313bd 0xe1c015833f0ac6 0x2b418b808d06f6) (w 0x23a41298d0a84eb 0x17443c5427584ea 0xe1c1c282750ece 0x17443b34275811a))) (q (q (w 0xe143c58385070e 0x84c612433f811a 0x9d418e83191856 0x2aea2b1c37b067e) (w 0x16340a781fd0b9a 0xe1c2b187710632 0xdec19f82751152 0x342c4744275811a)) (q (w 0x10b213ac25304ea 0x18043f987e70c26 0x33dc2e887ef0fd6 0x9fc480821b176a) (w 0x9fe13a831d0632 0xcfe1608be70e51 0xcfc18b8939181d 0x1fcc3848347199e)))))))) (q (q (q (q (q (q (q (w 0xa6c690839519ee 0x9d42a4433f8f46 0x181c67b86950ac7 0x84c60787eb1642) (w 0x2a622b8c33f043a 0x17c17c861f07ea 0x36c3e482a116be 0xc9c3f343f5862e)) (q (w 0x5d40bf850b0906 0x34ec13a8cf706e2 0x173c1ca87eb11ca 0xcfc2b883f50736) (w 0xdc20bac5d104fe 0x1fd213fc1fd1a62 0xe3c396433f8c26 0xdc21fac22d1012))) (q (q (w 0x9fc1fa857183aa 0x277c502839b03fa 0xdc2e682231692 0xc540158205045a) (w 0x20bc483872c8447 0x984614427f9012 0x2ca21fac9d90736 0xe5c1cd8d3b04c2)) (q (w 0x201a2c6c31713b2 0x164e3d3834711b2 0x74417d82e90f4d 0x2dc2c681a103ba) (w 0x1cb22ddc0ff006e 0x68401b86cf082e 0x19ec2a5894a8b83 0x1aea2e1c735098e)))) (q (q (q (w 0x6842e189c7082e 0x17860d08d290b87 0x18ee36c84170e71 0x30042a58bfb112d) (w 0xe9c5da862103c6 0x75406d80ff0bc2 0xa0c2e081e38c76 0x16ec18b80ff072a)) (q (w 0x17060d0822d0446 0x78c50789510331 0x164c0ea81a101fe 0xc5c16080370b82) (w 0x78e11682230b76 0xc5c16080370b25 0x1f742db87d88b27 0x18fc28985571416))) (q (q (w 0x184c35445c18c82 0x1ec4412881f1002 0x17342c984e50b82 0x8e430f85ff19ee) (w 0xe6c53a843b068e 0x88c2dd81e3072e 0x30e42bd41e3845a 0x30dc2f14223928e)) (q (w 0x2ddc390426d84da 0x88c136c26d0d8a 0x984091422383ba 0x88c1cd82310b27) (w 0x33dc1608205068e 0x16ee2728bc08447 0x1aec36d88450e15 0x77413645c18df6))))) (q (q (q (q (w 0x9b61ca83970506 0x8b413682f50445 0x78c18c831d040a 0xe6c1188a748447) (w 0x276417a859284db 0xdd22c9c3970736 0x1cb438683190582 0xc642c981d10f4e)) (q (w 0x8b401b822303c6 0x88c404872d071e 0xdc0f1831d040a 0x2cd46bb41e3845a) (w 0x88e0ea87090e52 0x1fa43d183758342 0x5d411681e3006e 0x52c0c545e184ea))) (q (q (w 0x18b44b3841d1136 0x3ec3f9837115ee 0xb7c27784f5110e 0xd1c69d82610876) (w 0x17841cb8a7504da 0x1fa446b87a30f92 0x5d4116803703c6 0xe6a07dc2c104ea)) (q (w 0xdd63d1827506ea 0x1fa41ba8bc901f5 0x5d411681e3006e 0xefc39440fb84ea) (w 0x3ec18b820506eb 0x5d411681e31a0a 0x14944d740fb84ea 0x98459082fd1802)))) (q (q (q (w 0x7741cb839b13b2 0x78c3e487e901f6 0x9d40ba822d006e 0x5d620787ee81f7) (w 0x7741cd85cd14c5 0x3ec0ba8c910842 0x164c0ee8c9083c7 0xdd20f1c0fb03c6)) (q (w 0x15c41ca43759a0a 0x7fc109823104da 0x170c3d6426d83fa 0x684648863b0cb6) (w 0x8e4116861f176a 0xdc41ca82570506 0x7fc0fe827503aa 0xc7418b80db01fe))) (q (q (w 0x78c07d8c9104da 0x1f7422b861a84db 0x1f9422b8966877f 0x13bc0ba83bf0cb6) (w 0x3244136843b1126 0x271a136c1ff01f6 0x103e18e83bf81fe 0x75430c86730e69)) (q (w 0x174453a81a11922 0x78c07d82750fde 0x2e6418b457184da 0xb5616a8acb163a) (w 0x75439c809505a1 0x17441168a750342 0x196c64881750db2 0x3ec0f1826d0ae2)))))) (q (q (q (q (q (w 0x23941cb40fb84ea 0x9b66bb85c083c7 0x20aa2b8c5c901f5 0x9b45d545938e2a) (w 0x774111426d833a 0xabc59042238342 0x21fc1cb839b065e 0x9d411680fb0446)) (q (w 0xda111c5710f46 0x15c411187e918ba 0x3ec2e58275045a 0x307c4b282be81f7) (w 0xcfa111c3951692 0x18944d6842d097e 0xc6418b8235173a 0x88c1b18b97029e))) (q (q (w 0x173455688050ace 0x2034403862b1012 0x1fa4648822d006e 0x324413a822d006e) (w 0x30c4614433f81f6 0xc5c216c2130436 0xcfc2b8cc2b029e 0x15c407d433f81f6)) (q (w 0x170e2c38a1e8b83 0x178618b80ad0639 0x178e178858513d5 0xdd42e68aad1739) (w 0x77413a85c1045a 0x1784102833f0c5e 0x3644b1437581f6 0x22d427288510556)))) (q (q (q (w 0xb740c888c50632 0x170446b85e106ea 0xc9a19fc0fb067e 0x18ac42887e718ba) (w 0x1fb43f58a13097e 0x2dfc2e387f3135a 0xc642ca82750b92 0x25542f088b5029e)) (q (w 0x2ab21bac0fb067e 0x337c6148361119e 0x17844aa859506ea 0x281207dc33f01f6) (w 0x171c2e582dd03fa 0x2e9425f8318867f 0xdd63f586130fce 0xdd42e0c0e30ac5))) (q (q (w 0x172c2b4833f1642 0xb742e38b7f135a 0x1fca19fc5c901f6 0x17243f6833f0c56) (w 0xbc01688a4867f 0x9e0138c1a805f 0xdd604d825b0eed 0x120638484810e51)) (q (w 0x7bc0f983a71359 0x18662f7877703df 0x3741ba8c4d1359 0x186e2be800b0136) (w 0x1aec26ac4d51299 0x1b3c36386b90db2 0x33f4309844a8c77 0x146c31d80950e62))))) (q (q (q (q (w 0x9d424087b48a37 0xb741b486830296 0x1caa240c0fb0402 0x1bec39686dd09aa) (w 0x135635f81990e46 0x13543e288410e71 0x10f442584570a36 0xbc013811d0a0a)) (q (w 0xb7448a814b01fe 0x1afc2b389ad074e 0x17442e68a04805f 0xb740fe80ff0902) (w 0x2de460689088903 0x7fc17e88e517d6 0xa3c0d3887489ab 0x17440af822d0d56))) (q (q (w 0x223c34f868b0e96 0x186c07d80e304ea 0x141619f834702c6 0xe3439184170d8d) (w 0x212c22b85eb0cae 0x38c09084c3087a 0x9640a4451b81fe 0x1bf44cb84a10a56)) (q (w 0x146c0678aa503c2 0x174c4d685f9122a 0x3c1268567045a 0x250c0f7806b00e6) (w 0x186c07d82750a0a 0xcfc2be8481068e 0x2c82067c2dd09aa 0x135406785cd1966)))) (q (q (q (w 0x6442be848105ba 0x1bac52c87e6819f 0x174444c81e18e52 0x52c07d827504d6) (w 0x186408e81151592 0x7be2be80cf00de 0x4542e6815f005d 0xbc0f087b4805f)) (q (w 0x45408e81ef045a 0x2b24037814b0c32 0x3ec13a857d019e 0x33e2798144805f) (w 0x14e20a2c5a71409 0x85c2f041e1887e 0xadc09e831883df 0xade10087cb0bde))) (q (q (w 0x1f2c15b819109a9 0x1f2c2418120856f 0x96c6598aee8903 0x12c44144d58f96) (w 0x614554817f0902 0x159c2fc850d132e 0x1f2c2be87d909aa 0xc12d82b715de)) (q (w 0xce44b180730016 0x26b465985668097 0x96c57787cb0096 0x152c317404b856e) (w 0xc5c40388b50a1a 0x258c039804b006e 0x1f2c322833904b6 0x1aba025c651045a))))))) (q (q (q (q (q (q (w 0x250c0b181610322 0x1aba025c7cb0096 0xc6404d82b782c6 0x135619c87cb0322) (w 0x13542be813d1285 0xc62025c7cb0096 0x12c03781910c32 0x1bc30c404b8f96)) (q (w 0x26c1ba825089ab 0x26b42b381f3043a 0x2bf204dc7cb1422 0x2a9410c858b10be) (w 0xc6426a825b0672 0x14321bac7cb0322 0xe6c40686250a96 0x19441168645006e))) (q (q (w 0x2aa427d8ab68a0b 0xdcc240850d02fe 0x1bf412d800b001e 0x8d4282885f135a) (w 0xdd4531856715a2 0x2a9404d824d00e6 0xc640c884d50672 0x4b4025862b0f96)) (q (w 0x64455283190136 0x133c25a404b8f96 0x12e0258cf68137 0x1c1439181a50d8d) (w 0x6841cb412d8ac2 0x1b4c0d28cfc86eb 0x12063888aef0566 0xacc36c81a50e71)))) (q (q (q (w 0x120431587170eca 0xd841b183650736 0x12061ba8cf70342 0x1b62282c1a70e71) (w 0x6c440686f9124a 0x1c5c67e81b5035a 0x12043f287c50a0a 0x33f45f086588a0b)) (q (w 0x1f6467b81a102be 0x146e24085050c56 0x146c38881a719f9 0x1204282862b0f7e) (w 0x1abc315888c8903 0x1f140da880c8a0b 0xdea28dc6590c56 0x174e5c6858b9152))) (q (q (w 0x331a2c1c6110b05 0xc40714619822a 0x15a62e585688063 0x2b7231dc0050ea1) (w 0xe0c42746438cc6 0x143e330850e8707 0x35da22cc1d308b1 0x94c493465584a6)) (q (w 0x19ce476895e8cb3 0x14234ec3b3140d 0x2c09540518cc6 0xd7e0ec835e8257) (w 0x16321bcc37910d1 0xe8c4fa458d8c5e 0x1ab61d18bbe8d53 0x25e2360cb3b04e9))))) (q (q (q (q (w 0xe1c137471584ea 0x1cee6228cee84df 0x2cba3a5c65d0c81 0xe140cc4751995e) (w 0x12661da8498870b 0x38a3b8c387082d 0x1854699477392d2 0x5162ce81448eef)) (q (w 0x2cfa041c0831949 0x198c30445d38ba6 0x11b61da846c8c13 0x247a067c3ad019d) (w 0x38c1c646638746 0xf5c31247798712 0x8642e6831d0b1e 0xec424c43d78b3e))) (q (q (w 0x11b61db846c8763 0x2067c115019d 0x139c0764001870e 0x13341e985668933) (w 0xa1c07f84830ea6 0x1f2c32886b10332 0x3b23efc4810096 0x1f7c3ca47e189da)) (q (w 0x584282814b0096 0x1e6a3f8ccf702c6 0x12c3f8862b0fbe 0x58c0b085050296) (w 0x52c3ef47f199ee 0x1f7e0b181610a0a 0x258a3fbcc870f29 0x205667b87ff8b9e)))) (q (q (q (w 0x205403980911231 0x24667b83450682 0x1cc04880491309 0x24667b8345102a) (w 0x75c0ee83b309f9 0x1a0c54f839b0dda 0x96c3f287650122 0x124c032806b0682)) (q (w 0x205403985110a1a 0x1fca048ccf7068a 0x1ebc376c0a10b9a 0x332404883610f8a) (w 0x2054126822d0b8e 0xd0425384810ca2 0x24667b87f1068a 0x12b632885cf0959))) (q (q (w 0x1b621b7c36f1991 0x4342408091095a 0x1f12048c04b0fee 0x19443228361071a) (w 0xe36141834719ee 0xa943e2836f0db1 0x108a152c2a10546 0x1204328822d0dda)) (q (w 0xdbe02587f7021a 0xd1c1c682a50ec9 0x1204048836f04b6 0x33dc3f883450682) (w 0x1fc413b83448123 0xacc3e242a599ee 0x8b43b88cd70db2 0x19443228283054a)))))) (q (q (q (q (q (w 0x1d941a3810d0902 0x1f2c04885671626 0x1fc41a2834104b6 0xa9667b804b0fee) (w 0x212c21e8d6b018d 0x28404a87f30db2 0xc03280730846 0x1944116896314a6)) (q (w 0x1f9408684a70902 0x33dc1a2834104b6 0x1fc404885671346 0xa943e5804b0fee) (w 0x12ec2e88c06854b 0x159c2fe8477054a 0x1f2c086864d0122 0xd02048c04b0fee))) (q (q (w 0x33dc2408645178a 0x29cc3f642a58fe2 0x1fdc08684810b92 0x3324048862b0096) (w 0x18ac3df82a5051e 0x1241ed42a58122 0x11fc42580c7087a 0x2843f685110b9a)) (q (w 0x1cc00682b314ba 0xd84001806b00ca 0xd041a2896306c6 0x12043e58651054a) (w 0x1fdc3f884a719ee 0x24431587d90096 0x105c369404984d6 0x434048862b0092)))) (q (q (q (w 0x1204328804b0fee 0xa963288cb90093 0x19342e886c90fd9 0x20643e585fd08ee) (w 0x18ac08682a50ace 0x8b402587f70122 0x1d4a024c6510092 0x258a048c7cb01de)) (q (w 0x1f2c4c1834500e6 0x33dc3ef809119ee 0x12c02482870fee 0x18cc3cf404999fa) (w 0x5cc07e404b8fae 0x3f604a826e8123 0x234a0b9c0a10ca9 0x1952137c28316ea))) (q (q (w 0x75416842a5812e 0x113c38542d18342 0xdbe08387708683 0x1b621c6cc270459) (w 0x77437c87390cce 0x198407d880d11ae 0x2e6c0f1444f8cb6 0x18bc1cb889305fa)) (q (w 0x113e0b3856f089e 0x22e40f1891b0459 0xe5c1cd88930506 0x12060b3864b0c5e) (w 0x12040d08a790e71 0x203440f88d70df2 0x113c32d86610c96 0x192c2b8838c889f))))) (q (q (q (q (w 0x170a1c6c5e1040a 0xe3439c43eb87d6 0x77436c438d8cb6 0xe3632d838d1922) (w 0x19843d386550e59 0xe34168838d0342 0x1882168c65b0c96 0x224c272838d85fa)) (q (w 0xe5c317880d1002 0x19840b3844f05a2 0x193c39c42d18cb6 0x120640681dd089f) (w 0x28439c44ad81f6 0xbf4607822d0b87 0x12b41cb889303c6 0x196c330864b01f6))) (q (q (w 0x12b4240862e895b 0x3ec330865b05a2 0x15f42f142d182ce 0x6742f080ff0632) (w 0x1b5404b81a11a12 0x324439a80fb03ba 0x9c2240c2d10c96 0x28439a44ad8c96)) (q (w 0x814607822d095a 0xa0c44981e305fa 0x120431783970736 0x192c07d816705a2) (w 0x1c5c32d871282cf 0x7b46488c7905a3 0x59c1cd86710462 0x59c0ea87168903)))) (q (q (q (w 0x12b6648865b0902 0x12b438981d51921 0x325a240c1670902 0x200440f84ad8132) (w 0x206a2f1c65b0db2 0x1b5432f87fd1712 0x13942f983d70bc6 0x2ecc21d861f045a)) (q (w 0xc5c32580fb0472 0x7542c6839b0a7e 0x59c1688c791796 0x120624085e11922) (w 0x31e4240867103d9 0x59c64882d103aa 0x59c050830082cf 0x303c67a84e501f6))) (q (q (w 0x78c5cd8581142a 0x7b417e8621182a 0x9c41cb839b04c2 0x2e6c2c08a1519d6) (w 0x305417e8c0f19ea 0x9840f681e3040a 0x18bc1cd8283072e 0xc0431788e88603)) (q (w 0x7b40f182fd181e 0xc061cb839b04c2 0x206c129862d064d 0x12063d688290ffa) (w 0x207c3688b3d1031 0x1fea2c0c0fb064e 0x160440086cd167a 0x2ecc47389d919ee))))))))) (q (q (q (q (q (q (q (q (w 0x187c2f983d70902 0x8c44b283170472 0xc0421d84e50736 0x160607d81670c5e) (w 0x1b143d484ad0f49 0x12b41298580895b 0x187c2f983d70902 0x8e447384e5062e)) (q (w 0x2ecc21d823112ca 0x18bc1cd830113b2 0x1caa118c16701f6 0x4e4193870b138e) (w 0x6840b38cf70603 0xf5e11884e503aa 0x2e6c16f85f50cf5 0x3fc18c831d05e2))) (q (q (w 0x8c40ea854b07ae 0x16a416a893c87af 0x10945dc83f114c2 0x26ea240c62501f6) (w 0x235c67b85490c26 0x59c25381d50342 0x271439844ad8462 0x3ea2a5c6d1121a)) (q (w 0x2a6c2dd4581938a 0x7540d08c5b0b77 0x68407d8097138a 0x287c61e86948bc7) (w 0x1aec366840f0a92 0x12b42a586250bc6 0x6840ee81d507ae 0x152e07d81670462)))) (q (q (q (w 0x213439c84c716a1 0xf5c31285910a96 0x278a2a5c0fb0462 0x18b463b8801187a) (w 0x1204256854b19d6 0x7540ee83d70c4a 0x6842dd43d78462 0x2eac4e844818462)) (q (w 0x1b1439080970902 0x68446b80fb07ae 0x1ea21ebc23103ba 0x94c3628097192e) (w 0xf5c04680fb03ba 0x16dc3d544ad8462 0x1394312859116a2 0x1b1422484ad0f4a))) (q (q (w 0x7741eb82530f62 0x11d21ebc0fb0462 0x25c31685490902 0x1b54414873504a6) (w 0x59c07d83d70f5a 0x3ea1ebc23103ba 0x2ce2240c2311a12 0x139431281c50b22)) (q (w 0x12041eb816701f6 0x1ce40e289da895b 0x3ec240844907ae 0xd0415280fa8a97) (w 0xa9607d81d50342 0x152a1a0ca9b1201 0xa9611884ad054a 0x164431284e504d9))))) (q (q (q (q (w 0x235c0b388e71672 0x7140ea81dd0342 0x1c8404b83d70902 0x25c1a080fb0462) (w 0x8c40d082a50e42 0x23a20e2c0fb07ae 0x2cd432a42a58b9e 0xbec207821d11ce)) (q (w 0xa940e286bb0d8a 0x14fc07d842507ae 0x8c40ea81dd0342 0x7b46258940838b) (w 0x1d7c55680150b0a 0x87c10c80fb084a 0x8c40ee85e1043a 0x2cd448d42a5838a))) (q (q (w 0x7142f0821d045a 0x3ec212823103ba 0xe541b081ec8683 0x1b043bd43d794ce) (w 0xd0462387810efa 0x87415283d70506 0xa960e285e10432 0xa940e285710445)) (q (w 0xc6430d88508447 0x53c5ce82350c4a 0xd8c1b083d70b2a 0x178415282230722) (w 0x18920e2c231038a 0x20bc4d242238b0a 0x184c41c42318d9e 0x8d626687a70fea)))) (q (q (q (w 0x2e7444885671425 0x85e0e281ff042e 0xc5415f8bb50469 0x2e6c10b8a05157e) (w 0xdc402880d1012 0x85e0b381c50dc2 0x29cc0d0858d0cad 0x3fc29b872d022a)) (q (w 0x3ec10b8317063a 0x59c37080370fa2 0x7442c64217838a 0x1c344038b3d0d9e) (w 0xb043d3872d1902 0x202407d83170bc2 0x59c3708037101a 0x12dc41c4235838a))) (q (q (w 0x1e9c1f584cd0fea 0xc5416f82db13d6 0x1b8401b880d1012 0xa964c781c502ce) (w 0xe5c386836b07e9 0xe3c0ce81a10346 0x1bbc623872d0142 0xa9418c80ff0222)) (q (w 0x8d4102821f1122 0x1b8401b8809042e 0x85e0e2816701f6 0xbe402f869b0c3d) (w 0x85c2e78a7110de 0xe52152c5e1062e 0x1a245ad82bf96c2 0x173c15282d50bc2)))))) (q (q (q (q (q (w 0x178415f42df842e 0xd0614d8b86857f 0x2a9c05781d10d55 0xd041cd82bf0342) (w 0x2244446869f088a 0xa9416a82df197a 0x109418b831d01b6 0x85c0e285cf01f6)) (q (w 0x1a7c07486aa815f 0x6845098891111a 0x7b46908c2b1126 0x86c10980fb05aa) (w 0x7142e78567015e 0x136c5cd42a5842e 0x85c2e782a5173a 0x2ed45cd40af815e))) (q (q (w 0x3fc0318c18842f 0xa9653881ff033a 0x1fd42c0814b1499 0x202404b8253192e) (w 0x1a1a15fc1c501f6 0x1804219831516be 0x2acc2418ad30ea6 0x2cf43ba82bf0c4a)) (q (w 0xa9416a8567100e 0x25c1298c970fea 0x1b3c3d388050e5a 0xc0e28809101a) (w 0x1094057800b001e 0x14ac57342bf81f6 0x19cc5af81190772 0x1d4c578860117a6)))) (q (q (q (w 0x3ec21282d50906 0x2c0078003038a 0xa9416fc567015e 0xafc01b86e1054b) (w 0x25c12981c502ce 0x41c378434181f6 0x1fe45388bef033a 0x84c0e68c98820f)) (q (w 0xb544cd81ed0736 0x2a9c3878d21020e 0x2bc0058003103e 0x7140b380370dc2) (w 0x22d45ce410784a6 0x188418c831d05f2 0x118469084cf0242 0x2004553870b0a8e))) (q (q (w 0xc1a08107192e 0x10945b980af0016 0x59c15f80370dc2 0x41e07d8097038a) (w 0x41c15284750a91 0x1b8407d8cf7012e 0x7140b382bf006e 0x16440b5410784a6)) (q (w 0x1b4c26e8547054b 0xafc07d842516e6 0x41c36c86d502ce 0x184c16f872a820f) (w 0x59c01b86e10d2a 0x41c2a48731038a 0xafc67b816704a6 0xb5635980fa820f))))) (q (q (q (q (w 0x1474286888b0e05 0xb541fe85450a26 0x1ec43628721012e 0xafc5b981070f5a) (w 0xc0b380fb084a 0x2cd413f4107815e 0x3ec21286e1006e 0x178410281c502ce)) (q (w 0x30ac21642bf820e 0x41e08385e1057e 0xbec5ce8d410af9 0x1b84484803703fe) (w 0x2bc001816701f6 0x18bc0e285e1016e 0xa9c1eb42bf820e 0x41c2f082bf0426))) (q (q (w 0x212469384fc857f 0xe406383ef1066 0x181403e83810c4a 0x84c17e8a7103da) (w 0x3c00181c51736 0xe5405780a3057e 0x41c153839b03ae 0xa0412483708073)) (q (w 0xe6c0e8803911ca 0x2bc15380a3072a 0xbea01cc2bf020e 0x163407f81d105d2) (w 0x1f63d380b7063a 0x277c0ff81fd1a79 0x1b8401b807d1212 0x59c08382bf0072)))) (q (q (q (w 0xe60578003038a 0x41e001827913bd 0x325c32b84ed0fe9 0x202436788050132) (w 0x7b4370843b006e 0xc5c2c681e316be 0xe5c1cd8261020e 0x59c07d80390342)) (q (w 0x2bc005800f038a 0x16340d0807c8073 0x173c11a407d8bc2 0x81411841078072) (w 0x1e9c129880901f6 0x41c10e86e1006e 0x78e0e281670072 0x5ce0d081730e59))) (q (q (w 0x94c0508151033d 0xe5c60480ff0e5a 0x8641d7870d02e6 0x78c057800b0006) (w 0x1b840b380370f4e 0x7140838039043a 0x3ec0b9889301f6 0x78c1d7870d0f4e)) (q (w 0x2bc00580030432 0x41c10e86e1006e 0x2be0b381c50072 0xf5c1418c471a19) (w 0x8743708037015e 0xe408382050432 0xe607d8167038a 0x171c2e28a630bcd))))))) (q (q (q (q (q (q (w 0x2be01c83b30dfe 0xe544d38b7f0bf9 0x1cb4083cc430506 0x126c05784fd097e) (w 0x1d4456c813b0c3e 0x8142ca80fb04d6 0x53c18c862f0bc2 0x1ce20b3c03912aa)) (q (w 0x59c01b865d020e 0x126c27e84bf02fa 0x2b6409d861f015e 0x53c18c85710ea2) (w 0x25543178595040a 0x2be01c80fb0bc2 0x1ec42e186591049 0x1962083c0fb015e))) (q (q (w 0x59e39687a70142 0x201a01bc65d006d 0x41c01b80fb02ce 0x298a083c0af040a) (w 0x9ba0b3c0390b8e 0x175469d83950b86 0xdc41287b101f6 0xad459441738072)) (q (w 0x23620bec039055e 0x67e0be8395068e 0xdc3d8882502e6 0x41c18b82c1015e) (w 0xc5c160819e806f 0xdc08380af0f4e 0x34ec6a3839482e7 0x26405787a702e6)))) (q (q (q (w 0xdc083807d0d9e 0xde01b880701f6 0x2bc01b85cb11cd 0x172c01c40378072) (w 0x2be0ee8aaa80fb 0xe6c130832f03d9 0x41e01c839710fe 0x59e01c82a902cd)) (q (w 0x13941808a730e41 0xc5414f805f19d6 0x68407d80ff003a 0xabc0f681d50062) (w 0x162c154822d056a 0x5f401c8037020e 0x8b459a8cad02ce 0x3ec21282830552))) (q (q (w 0xe401b858b015e 0x17e2c58548803b 0x9b40b3c6130e55 0x59c39841739376) (w 0x162c0b9805e82cf 0x8b467b8425166a 0x2bc46b80fb00fa 0x162c0ea80310342)) (q (w 0x17e01c8037020e 0x3ee01c8955029d 0x17c27286631405 0xdc413385e70b46) (w 0xe5417a81d501f6 0xe401b8107003a 0x153c2ef862480bf 0xe401b810700be))))) (q (q (q (q (w 0xdc202fc0390b8e 0x30544a088510c36 0xdc08381d50c4a 0xc5c015801d072a) (w 0x2b6200ec05f0632 0xac01c801d0b96 0x7602f8319062e 0x740fe807d1409)) (q (w 0x7601c805f0b8e 0xae3f581f50de1 0x1bba01bc6051261 0x63201ccd1f1a26) (w 0x734457405f99ba 0x3ee4d886d080fb 0x41e24382e10bf9 0x29ca0b9c4370e59))) (q (q (w 0x27dc40f417d820a 0xdec00e8034833f 0x1e0c30a87a8838b 0x1cd414b86bc83c7) (w 0x44c6ae41ed8e46 0x7f641d8a8283eb 0x10aa0ffc5970e59 0x2843f7421d888a)) (q (w 0x44c07242318e6a 0x1c0c1ac87b081cb 0x111469c423591e6 0x1442124c5dd0bb2) (w 0x6fa129c50d164a 0x9b632b826797de 0x1cc2137c40b1aa1 0x1e6213cc793021a)))) (q (q (q (w 0x292214fc7830c62 0x238453942a9835e 0x34400e8286857f 0x1f0422287b481a3) (w 0x1f9431687a085ab 0xba622287ac85bf 0xc06362862d0db1 0x4540218091028d)) (q (w 0x18141dc4091819e 0x2d0c5c08278862b 0x12c449a84b50962 0x151c221851484f3) (w 0x57c5f0432f8a86 0x23428b87328683 0xef437d408d8e6a 0xe3e2bb891e8703))) (q (q (w 0xf5e39383af82a6 0xfbe2cc84690915 0x821fac7cb0a91 0x3c43c640218aee) (w 0x2e54235846c881f 0x29445f1897b08ba 0x745fe87228857 0x185430e871f0bfe)) (q (w 0x30f41a886fb0e62 0x148c293873909c6 0x144c393891f0a4a 0x8cc39c442d8c9a) (w 0x191c289859d0c3a 0x1ce2119c7330c9a 0x144c3938af70702 0x8ca1c0c01d0e46)))))) (q (q (q (q (q (w 0x22b4399838109ea 0x8ce39a842d02ce 0x1afc1c0c4f918c1 0x16a2216c1a10ac2) (w 0x80a21bc3f10bca 0x434260420397e2 0x1c241a587b48887 0x1c1c0d387b28697)) (q (w 0x1e140d886c288c3 0x1cd40d3871288d3 0x11b601882d088d7 0x2dea240cb150f81) (w 0xb640244487800a 0xf942ee448b8f96 0x12c632e863c895b 0x154a25ac4831419))) (q (q (w 0xd8466541e183c2 0x1bc41c786d0896f 0x6e63ea81b9037a 0x20642e489371035) (w 0x1c3c40f83590a26 0x207c0dc8050837b 0x206a0dcc5270e1e 0x247c44381b9156a)) (q (w 0x31aa0dcc7d50a4a 0x6c439a423b8476 0x1c7a1c7c7c10daa 0x17343de446988d2) (w 0x7426dc6130983 0x9ea27ec01d0f6e 0x9d41fa4523803a 0x7427e80e3084a)))) (q (q (q (w 0xbc6ad85488a6f 0x74071842504ea 0x170227ec4fd0a6e 0x170229bc01d084a) (w 0xc722a5c7cb003a 0x10f4016854f9326 0x1734485854a8aa7 0x153a2a5c425005e)) (q (w 0x1cd22a7c553004a 0x51a2a9c6d5012a 0x14c41fc80cf02f6 0x2427981150772) (w 0x5ee08a831c819f 0x10c437f8a350771 0x10142a743f98012 0xbe45ce860507f2))) (q (q (w 0x87c2e48b9b176a 0x152c0bd81150632 0x244067850a87f3 0xfe427983b90c4a) (w 0x2ed417c8b9d0c0a 0x87c2e483191736 0x14004811502f6 0x322c40f40918a96)) (q (w 0x11d430980cf8f52 0x322c406417b81a2 0x14da10fc7a71012 0x10ba1fcc54b19ee) (w 0xf8c110443189ca 0x6e407e86d102a6 0x17441168243051e 0x59c23a80e70f52))))) (q (q (q (q (w 0x34421282750c26 0x173400484fd0a92 0x109413a801d01c6 0x1724218854b19ee) (w 0x3f6212802e81cf 0x260418e82170631 0x85e2e485cd023a 0x17340f781911575)) (q (w 0x5ec1fc42218b92 0x17341358221042e 0x9d42e8822d0b92 0x2c6c3634217884a) (w 0x151c202843f08a2 0x1ee42e487c101c6 0x10bc55984cf01ce 0x85c27e8009003a))) (q (q (w 0x244276842e842f 0x24607382170a46 0x39e1e4804307f5 0x3f667b80fd0f95) (w 0x132a10bc65d1049 0x4c42ac4221957e 0x1afc273812d0342 0x7435f81190382)) (q (w 0x1afc2bb81c08263 0x4c48f801d025a 0x4c0a9801d0382 0x7409681c10d7e) (w 0xf8e0d386aa8793 0x241af43f989fa 0xfe4007835e8863 0x1afc0e083c90862)))) (q (q (q (w 0x4c6098801d025a 0x36221e4c3e3111d 0x31fc2aa43e38aee 0x192439a43f98aae) (w 0x10fc50182bc8863 0x18540d4873089fb 0x14de2b38a548a47 0x14da2a5c4e50ab1)) (q (w 0x36c243454f8906 0x120c2b385b50bfa 0x184400c8617050e 0x1aa22b0c3030652) (w 0x1a34233857188f6 0x137c2b8446789ca 0xf9c3544571876a 0x1c3c29184d287cf))) (q (q (w 0x101440f8d271552 0x153c26784e91566 0xa1c3ea83290ac2 0x184400c83030c2e) (w 0x14da291c615100a 0xa1c241852309ca 0xca430880190c2e 0x322c44745238606)) (q (w 0x148a29bc88d0d3e 0xdb4008454f8b9e 0xdc262456186d6 0x10aa01bcab30772) (w 0x164c2a4442b83a6 0x7439b87988aef 0x352c1fa458186f6 0xe6a1fac5810032)))))))) (q (q (q (q (q (q (w 0xfdc5714237846e 0x221a1fbc13f0286 0x21b22c2c555135e 0x247c638458b812a) (w 0x1f2c2bb458d90ae 0x642c083f51016 0x1494186891e8033 0x60c0a4430d990a)) (q (w 0x34d402985108307 0xfd60ed83f880a7 0xdde1c480e306ed 0x18722bbc1db18cd) (w 0x18fc2ff84dd0b22 0x16dc315838901c6 0x173c3b544dd86b2 0x46c4474581803a))) (q (q (w 0x13fa2c9c01d023a 0x34fa27fc14b069a 0x741bd4597851e 0x15222d1c7370dc6) (w 0x11ec1f345b59ace 0x11ee4b08551174e 0x280c5d3847907cd 0x198a2ddc4e50dd2)) (q (w 0x172427285bb156a 0x260c00c45bb8b8e 0x68442186be8b83 0x24dc37945c389ca) (w 0x1be428985bb0dea 0x17141ac8ae08b8b 0x1b6a2e2c6e70df2 0x1bd4374842b09ba)))) (q (q (q (w 0x10fc37c86e70b76 0x1bcc27285c50aa2 0x13745e786b889bb 0x16ec37a86f30b6e) (w 0x10fc37c86e701c6 0x137627285c50aa2 0x7437185830b69 0x1bd437c865b0b46)) (q (w 0x6522c1c4dd0b76 0x27420cac5830dd2 0x115a2d1c097147a 0x120c1f345b5968e) (w 0x17144eb83508b8b 0x7742c185b51772 0x1ba40ca85550aa2 0x65626e85bb09ca))) (q (q (w 0x247a2c1c41b14c9 0xe2404445b591c6 0x71e0e386ee8b77 0x14ac2948ab306a1) (w 0x17163a980188a53 0xdd60e383750dcd 0xdb41b58d3115d9 0x195c0e386e706ea)) (q (w 0x1e2a0e3c6ef1a3e 0x1e5a1bac6c3012e 0x9fa2efc6f50212 0x9fe59386cf012a) (w 0x208410b8031100d 0x178c32d88248bc7 0x1e9c32e8bba8bc7 0x38a2f2c5e30486))))) (q (q (q (q (w 0x196c30545e79706 0x1f9448f45f389ea 0x17ce27a80310be6 0x282c252865b0fc9) (w 0x13d40ba855708a6 0x29cc39c445389de 0x1be436c8109036e 0x38c00e865b0f36)) (q (w 0x38c00e85d2894b 0x129437a86d5036e 0x255c16882b308a6 0x13e4071801d050e) (w 0xb8c50b8b2088a7 0x2f6457685c71826 0x133c27c845310fe 0x139414385f30bce))) (q (q (w 0xd941cd8671003a 0x38a171c0e3072e 0x10dc2ac445390fe 0xe5c1cd82f30c4e) (w 0x2640f082f381c6 0x2bc1b08c0b1826 0x17a40718a77072e 0x2e0c590404d809a)) (q (w 0x29dc22985c7009a 0x136171887901c6 0xa1c2aa88810cc5 0xb8c071801d009a) (w 0x1b6432d86d4809b 0xb2c162892e8133 0xc4418782070416 0x1e5a057c64b0c8e)))) (q (q (q (w 0x38c00e879b0cb6 0xb166b780e283c3 0x2b2c21d867112ad 0x38c171804d058a) (w 0x196c18687ac809b 0x90c02687a11776 0x19743b2404d8bc6 0x21fc5c182c5972e)) (q (w 0x179464880e314ee 0x196c3ee404d809a 0x154c43642cb8fca 0x192c32d86f50e6a) (w 0x1ce42c586f885c7 0x2640f0864b05c6 0x204c32d881685c7 0x105e3258416861f))) (q (q (w 0x114e39c865b0e69 0x2384252c1050329 0x207c1488c3289df 0xb8a2a9c0951052) (w 0x32440ee81db0342 0x1242171c04d01c6 0x38c32585e503ba 0x1340d085e30486)) (q (w 0x201432e881e8923 0x1f8c32e87ce8b17 0x197440145d38062 0xbac33a45e7902e) (w 0xc4c11783df0d4a 0x207c106896d0abe 0x191c00c80af0b8e 0x178c12081e70c96)))))) (q (q (q (q (w 0xb8c01885e70baa 0x8be0ed8194815f 0xf7e02681a1082d 0x105e10685c70b15) (w 0x1974367455f85c6 0x2c4c1ca80af0572 0xb8c2e980e306c2 0xa646218c5c815f)) (q (w 0x8a433b86810b92 0x171c2b380af058a 0x157c188831305d6 0xe24325864712aa) (w 0x178c12081e701c6 0x12441ef85e70baa 0x2be171803105c6 0x79e3c7865d0f35))) (q (q (w 0x8a6071801d0062 0xeec58985750031 0x132c2b38241858a 0x171c2c885a511a2) (w 0x1be443984ed12aa 0x162a14cc5d501c6 0x169426585670482 0x13b44aa85c70b22)) (q (w 0xa6432e86ef10e6 0x3fc117824181c6 0x2bc0868287020a 0x178c02682e30452) (w 0x1b92117c0e3003a 0x41411785e503b6 0xb8c11480e3015e 0x1362f18243009a)))) (q (q (w 0x5ca057c03105c5 0x201a026c0af009a 0x740f340af842e 0x162c1c181e781c6) (w 0xa0c16282f918aa 0x13407182af056a 0x8a61418920842f 0x26210bc031042d)) (w 0xe5c071422f906a 0x77411784528533 0x38c3258c910532 0x85e10b8283009a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1012658830855564870146263875615),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,1982578),(13,66498631664601462463430801),(14,1581239),(16,8301971688555157856401),(19,1094477526070321287),(20,549504033309073455),(21,569514683359254693258908262431),(23,133603213631566),(24,16175079553),(25,136127569817955574348880391086603411529738),(26,1491007),(27,73450766905740158473666754),(28,1008892088638775327),(30,62870636635062723996123271),(36,1458299),(37,12483256387),(38,8657428523),(39,355825057190502431),(40,4612194960922563051549),(41,63471557364638282770800654),(44,508932599234945041),(45,31738066265497961972989986),(47,544751652587908354480348020884),(49,8855486620552029077654),(55,1094478076094898315),(59,136128234229114510654125435729395507666950),(60,1080966727188471920),(62,869290946961055897),(63,65590719657141344337510539),(65,7600923311622351831078),(68,105561304514607),(70,131949784907806),(72,13893034119),(76,131951060066320),(77,977345996164579350),(84,932325396946477086),(86,102816619585687),(87,15033442410),(88,113261375783055),(89,117659959230615),(96,977343248056573984),(103,69520097325599434847150112),(104,14362820694),(105,282270278373146871828672757766),(106,1013428676367556761),(112,133605830647955),(113,1572993),(114,64987511238522682488291475),(115,70125667467950870095929479),(116,4612194978516896579613),(117,508950193299922958),(118,133605160050823),(119,1859759),(121,64383048328715367900954771),(124,869297542688546844),(125,1035927979517992976),(126,13893034107),(131,1094498968694907027),(135,73148498597835664926703678),(145,98968060395688),(146,391843406298734606),(149,113262248255635),(150,105563586428961),(151,2028404386284037923462673126735878),(152,932345738648887327),(153,12483256350),(156,8486204891527316242454),(158,8965959893570219761815),(162,1049449226378297518),(166,4169401057656271274009),(167,102816619585708),(169,1013430875457790097),(178,1089941486755831870),(179,126458199466014),(180,3894690640248700110209203332825222),(181,1900633),(182,118209782390931),(183,1012654900665982928595003260938),(184,120959836577949),(185,15033442334),(186,131955220815950),(187,869298643206905995),(188,106114483200145),(189,594280739987654571632808550432),(190,2914833287466285522969),(193,66801121247810366739685512),(200,133603213631623),(202,123709487775768),(203,869297543158308894),(204,279240771163602966),(205,279240771163602958),(206,279240771163570190),(207,126456052023415),(220,8486515705325432610863),(222,8486497683233965916225),(223,123155772473377),(224,123158188490785),(226,63),(227,123155503128600),(240,16107184182),(241,1035930181091385402),(243,15033442358),(244,8486367044206531674159),(245,194621209362531),(246,1080969473349263390),(247,102816619503751),(248,873796743799586950),(249,124804368777350),(250,7932807100959110078600),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(254,532375879267571227156150378632),(255,1008919572671488015),(257,7195099482442398113937),(260,355820107844632593),(263,4169256927623446388768),(264,10847144912192706764806),(266,788223404620783751),(267,846775148115664943),(270,508960089508986894),(271,72543814155945083973001248),(272,69521204589650608743833750),(273,15503917223),(274,8892344072205848084674),(275,1035927981531652230),(276,797208055699030030),(277,1621361293842251815),(278,11677450286),(280,1080977167783157775),(281,8966198607443301163038),(282,102265050898493),(283,106114214789257),(285,128102769434758),(288,596754806714393919032616902680),(292,72543149811959000508145712),(295,102266259734699),(296,95669055742090),(297,1089988771125084306),(298,14497112150),(299,106115489980585),(300,8006805768976691511430),(303,107212048482320),(307,8265010639266032779297),(308,1080969472007086127),(310,1008912431550955553),(311,113812876533899),(314,639039),(316,69520835506119555154632786),(317,123158188458017),(318,4390725957743834423310),(319,4868347825001033473641364408623135),(323,14362787926),(325,106115422920880),(329,8892344074953217540253),(330,14362001441),(335,1089973376619864118),(338,860249),(340,3579060206901097914393),(341,117657945956491),(344,1085466478256726161),(347,842258352268427370),(349,1008918480274292890),(350,1080987069696835665),(351,64684246648816068347559967),(353,562982392705753130),(357,16107724929),(358,869297543829495962),(359,4722659249833927499793),(360,131951865372700),(361,2287607951916737445905),(362,8855365002463449587776),(367,13087752315),(370,968389930576674995),(371,1008923974476578905),(372,8855274878243026100282),(374,123709488234653),(376,1090003066655498407),(377,599232500550782141674200236161),(379,133605428469966),(381,869283245211238416),(383,8855365002466603425834),(384,102264246067216),(387,294653608033182348305372545055),(388,4390617853758443618327),(390,132506252230816),(391,16107184229),(394,1103515513060393154),(397,16173744174),(399,918831641232777354),(403,576527829425643582),(405,304567404733485990960005644319),(406,70376462540859),(407,8275540068722560238990303989088288),(408,8302030242499421012125),(409,123709890961602),(414,508965587134054430),(415,1094507213153034318),(416,1013416581336924317),(420,475423986523432632772171399199),(421,7600923335263932358715),(423,1080934836585889873),(424,8966158070098450612428),(425,869297544232149145),(426,123617277192009961460531234),(429,4612235521361185693756),(430,106115489980587),(431,1013423728632209553),(439,3209945155602215018513),(442,7600878292668978028559),(443,292766964819157017),(444,508942495175229478),(445,1572927),(446,8302030243599805333661),(447,4612167936026263920666),(448,1013423726350508177),(450,247715573772009494),(454,14497063093),(455,1080969473349779489),(465,14497276099),(469,70376663965755),(471,123708078497937),(472,1035949424760234190),(478,4612194984015327404061),(479,680075981473701917),(482,117655731068958),(484,58034195383254618657267743),(487,1040450275608486038),(490,1089994819379003581),(491,123705326968862),(492,1035941177416278150),(493,1035945575462789254),(496,851282596369686674),(497,8302007717352176820369),(499,8486475169637500330190),(501,131957033328807),(503,1013416579524960401),(506,8302025738899793911961),(507,58336574443642661029150854),(508,8302025738899793641625),(513,1486246156249423882),(515,15101255875),(518,114912791191690),(519,56826413324833400894414988),(523,8892339520766726234151),(527,819738705199775883),(528,123708011569297),(529,211686776753012750),(531,508960089509019718),(532,8855486620552700567720),(533,1013428126678753425),(534,8301967183855749701665),(535,972895730905047175),(536,72542633289584446112251921),(537,14094540954),(538,1040449725516693654),(539,1049465171041722536),(540,62266542601536204991356950),(541,118760209195168),(545,391843406231584782),(549,12885901430),(550,7711302034893602037807),(551,79173159346191),(553,16107184158),(554,1013430876867133593),(555,1013426478418354370),(556,8301958157414907936913),(559,1085491218274820249),(560,878307490922766367),(562,1085484072456175761),(563,601711705359842297042829951170),(564,864791193677381665),(565,1080949679992610849),(566,123705528164380),(569,1080987069898670224),(570,1080990368768385136),(573,601711705359842299792078856386),(576,594269252609549336162911911983),(579,8966153565948462940307),(581,12550840443),(583,133605831123154),(586,360331405596942367),(588,1094498418938814599),(590,995413729243398294),(592,121508719665298),(593,4612194984014522097711),(594,8302003190655757836311),(596,15571099801),(598,4722875438561174822960),(599,4390716941745265041422),(600,4612235521360850067548),(601,396364601467912214),(602,133605092352135),(603,1094480824873951386),(604,531473140380385302),(605,531472590289027094),(606,864795044317896860),(608,113812339212352),(611,131949784834078),(616,123314123386405015691821122),(617,563003285641101341),(618,8965964399369407094918),(619,117659958960234),(620,576529479699882046),(621,932350683968626752),(622,1013428126544494616),(624,118211795427475),(631,8301854571868054609943),(633,119310703411353),(638,8855428065509931876433),(639,46850487745583290681614383),(641,963884132261257331),(642,80273610948731),(647,508960090381090833),(650,123315045737123898500644930),(651,563014832191529022),(653,1008911877901918239),(655,127558449987778),(656,1035946125956661367),(657,126451823632439),(660,8966158072847229534365),(662,842273747042107549),(665,4353868498943659786262),(666,508960090113040416),(667,594269252683394874094970593312),(668,463918595744325646),(669,133603750527158),(670,123709823836320),(672,1094477525197996179),(673,576514084792107040),(674,576514084792041504),(675,576514084523606048),(676,70376932425790),(677,123709488234656),(679,96215253868599),(681,72544035237628250394189841),(688,869298643206906003),(689,70376932425806),(690,16242229475),(691,1884387),(692,133606837543093),(694,122408351372412926619615298),(696,1094501167718375630),(699,8301971694054998024345),(700,123708011577497),(701,549472143847866410),(702,133603213631638),(704,127005874454574),(705,1080985420631228560),(706,8302025731752900952209),(709,126458870636646),(710,1085491218274844825),(713,968374535333167168),(714,842273747176317063),(715,34156102363165156679475231),(716,1013424278388080797),(717,100066296062006),(720,69823436013043914066174088),(721,534855079685923435325660848145),(726,563012083009732682),(729,8117049331472428130346),(730,8302030247447223607441),(733,67078128672815),(735,851249056633938012),(736,118211057238130),(737,1013428126544494625),(738,124259243802738),(747,15503794329),(751,8855256894083166822423),(752,12550856870),(757,1080969473349263407),(758,6715051740376267489309),(759,1094478076094898346),(760,66498631741153310279942292),(769,4612194960923368357905),(772,8522904704549994856480),(780,824242854582894622),(781,133603213631635),(796,98967590600871),(797,1035946125621125267),(801,508942496047685664),(809,1035933479626268736),(810,265729972281516046),(811,123155504037921),(812,481917598876090382),(817,1013431426690506952),(818,995357646566055968),(820,6604465837232600956950),(821,14942159955973048975366),(822,14315123789751604543522),(823,15089887040847405711394),(825,14765670539),(828,14499591248083033849922),(829,990907379225952402),(830,120960171851915),(831,3350823),(833,7084391996402779259034),(834,123158188081185),(837,80273610948638),(838,1085491219483205826),(839,3187043),(840,14942313105852063088706),(841,1035908187906162790),(844,2398355969803246813198),(846,118210990121095),(847,1080944184179867760),(849,282281160218219458583758716934),(852,8486475169637500305608),(853,702641815480746012),(854,8597218685024632193230),(855,80273610948714),(856,391843406298734618),(857,508960089509019662),(858,391845605254864921),(859,3579024168757156331537),(863,105563586494497),(875,4169428061659701960721),(879,684627416971264024),(891,8855405529915917942896),(894,126455515504777),(895,1712329),(906,7600896270783201271822),(909,508960090381475872),(910,3947895998188437757966),(923,516151),(925,8855401027965893673072),(927,819735405792378934),(928,837749804301860922),(930,927827290380312637),(931,8117490733172097663130),(933,4612235521360111829052),(935,7564079388915934544008),(939,481918149437243418),(941,133605831188693),(943,113262248444051),(944,65289410557456870878118033),(945,562985691509030944),(946,98967590600828),(948,824242854582894678),(951,1089992620355625120),(953,8301998703556859011201),(955,463901001544753174),(956,292768064666468384),(959,66800678679076634308558996),(993,62871263855890825760309384),(997,1982587),(1008,133605092434055),(1019,12214820918),(1023,1040434330206421130),(1046,133605160050886),(1048,247715023881977881),(1049,121510599205058),(1051,4353895526037841174575),(1052,68727396507707),(1053,977399330331181209),(1054,436897547735801887),(1056,292751570045681678),(1057,123709554950301),(1059,1080943081916342302),(1060,119311240405195),(1061,954878033860771985),(1065,508942495779250208),(1066,8855301932278463569979),(1072,837765191424000014),(1073,123154966519841),(1074,8965991420966902775942),(1075,9039467613147485446204),(1077,133605831139509),(1079,1089973376687399081),(1081,15571017881),(1083,1013424278857842841),(1085,963850593868234838),(1087,132504104542368),(1090,54408192786748712834834463),(1091,123709622419650),(1092,128106997809320),(1093,86322065752122),(1094,80273610948732),(1095,864771402066083904),(1096,1008886590141939808),(1097,869296994744795292),(1098,1013431426220679362),(1101,549472143847866394),(1103,878307482668359705),(1104,70376932425787),(1105,107214867234971),(1107,1802435),(1109,963875885588340800),(1110,117659958960158),(1112,1040432131183337622),(1113,16376324249),(1114,133605159698599),(1120,8966135551548611543186),(1124,118761685704851),(1125,14430003350),(1126,1089988770453708864),(1133,131951596937240),(1135,563017031550246974),(1136,117659959230487),(1137,1013428676904624273),(1139,12483674158),(1141,529900599445647248913774854158),(1146,14497161385),(1147,8486340029205837258813),(1150,4169256924873861890073),(1152,127005875363990),(1153,1035941176207663182),(1154,7563885732483294199948),(1155,216198623187427342),(1157,133056343752823),(1158,1035930179346415643),(1161,4722929492202868924445),(1163,10335445067),(1166,972895731307823254),(1167,123709890822338),(1169,4722659249284238778385),(1170,1013416579323601041),(1172,126456051982442),(1173,123709555318944),(1177,599232499111764944048062873734),(1179,563012083009683516),(1181,463901001410535438),(1185,1094477526070542490),(1188,292759816382890001),(1190,563003285641371677),(1191,4169243409676597600270),(1194,132504104689837),(1195,1080962878159519873),(1198,1597594),(1201,842270998531358858),(1203,1013424278388351133),(1207,1022435325195247754),(1208,7084252354570109820987),(1209,869297544030929050),(1210,12953428128),(1213,1013429227600052418),(1214,972895730905194646),(1215,1013428127551529110),(1216,968389382498336903),(1218,111064097464474),(1219,1080990366620901488),(1220,133605428011155),(1224,1049462422732611744),(1226,508960090112655377),(1231,133605160050838),(1232,1094507216106168533),(1233,133605831123098),(1235,134706416484541),(1236,35968753227335446456164366),(1237,3210012709596625584153),(1238,1094498968359362743),(1239,1013430876196315281),(1242,131956428611680),(1243,4353683833214512390166),(1245,69521130672060028032958496),(1247,106115489833113),(1248,1013429226861772953),(1249,134702725243050),(1250,2914864804417272758289),(1252,85772108693537),(1253,1040449725315375251),(1256,2914864804417272725521),(1257,968374535332282392),(1259,133605764030669),(1260,106114214789265),(1262,131956832059439),(1265,1013428127618629826),(1267,1040449725516931207),(1268,106115422724249),(1270,5903647236803349586055),(1271,12215238719),(1273,123708011675801),(1277,106994436554917855330123818),(1281,123709823836368),(1284,14497259731),(1285,1013429227197423810),(1287,1080943078694838302),(1289,133605830877331),(1290,133605830877365),(1293,4353679326865904680982),(1295,1080992019110232231),(1297,133604757135541),(1300,1094493471136932041),(1301,16376307865),(1302,115462278439051),(1303,4169450602749730758703),(1305,106115422896285),(1307,1040450275608510671),(1308,8597155608787634299030),(1309,1859783),(1312,4722803380417381130272),(1313,3578947591070816616470),(1315,576527828351696951),(1316,3210089279036695240729),(1318,133606300901530),(1319,127005875159175),(1325,6752183937996037775386),(1327,123709890822174),(1332,106115422748829),(1333,576523981403381822),(1337,355810211233259542),(1340,3210012709596625575950),(1343,58639839069354977142194310),(1346,644062579161038879),(1347,698105774689484831),(1348,972895730301067417),(1351,8929188015255713890442),(1354,1040450275608289415),(1355,1080977166776803358),(1359,15503917225),(1363,563003285104230429),(1364,121509458231453),(1367,127008023060630),(1368,15033393248),(1369,119311441690818),(1370,16175005897),(1374,1040450275608289433),(1376,127005875183751),(1377,7969754636150751019153),(1378,1035951071812313184),(1379,10201554968),(1381,16309223605),(1382,73450582312183234219262006),(1385,133605092581515),(1388,1085495614979235974),(1391,134154915815625),(1394,9664684048),(1396,599232499111764944048062873743),(1397,123616834470152191827386402),(1399,98967590600810),(1400,133605831139541),(1401,123615100291544634567647238),(1403,1013431425616593053),(1404,122105197422654854925770786),(1406,98967590625448),(1407,133605831155925),(1408,115462546604170),(1410,1013430876330262673),(1411,1008906376451637281),(1412,819708462119526429),(1413,106115020095645),(1414,819708462119526425),(1415,1094478076094660755),(1416,7121294492848293650486),(1417,133605830910133),(1422,16309354677),(1424,927840490828922958),(1425,4501487493026295537711),(1429,8302007724501284159645),(1430,8302007727250935922848),(1432,4612235521361185693788),(1433,1035947225669755014),(1434,113259361722383),(1435,73449401720558119835222150),(1438,4612194984014454841361),(1440,576523981403512894),(1442,123158188392481),(1443,133605764030677),(1445,1080966175620202523),(1446,869282699550007326),(1447,7158178969948368552070),(1449,134156727894231),(1450,927847080649941007),(1455,58640023505268317957251218),(1457,837768498281513018),(1458,98967590600734),(1460,8486430115490425069607),(1461,549472143847800858),(1462,100617462005907),(1464,65289410570967669760229511),(1466,481917598943272974),(1470,968374537145409671),(1471,1974499),(1473,106115422920864),(1477,12483256435),(1480,7969961829223346929810),(1481,963853886832238615),(1482,1013426478418247825),(1483,1008905284121591904),(1485,134156526600359),(1487,120959836332171),(1490,16175005865),(1491,8892344074404938547394),(1494,123155772309537),(1495,120960373448861),(1497,106114617516192),(1498,134704335896755),(1500,1080981022584717456),(1501,102262903267371),(1505,118209782341767),(1510,64684246648806721492082702),(1512,963870386016215063),(1513,14430126281),(1514,8966158069546815512711),(1517,8855364996965891448886),(1519,7121262966551994310710),(1522,294663884419202946561789394975),(1524,927841582420713487),(1526,1013431426757615810),(1527,106115020071065),(1528,106114214731921),(1529,563012083009585200),(1530,120960373604556),(1532,292760367212609550),(1535,1646791),(1539,1035941172315086919),(1541,810742502202146832),(1546,15570804917),(1550,4612194984014454849553),(1553,124806650757288),(1554,842273747646120104),(1565,133605092442262),(1566,133606300901577),(1567,133605092892873),(1568,1080966173405634672),(1570,1080949682677350433),(1576,265729422391451670),(1577,2914878323462559227926),(1579,16376406169),(1580,562985691509096480),(1582,123159127793742),(1586,8302007717352176853137),(1588,4612194960923368349713),(1590,698125016478736434),(1596,123708011618461),(1597,120960708993171),(1598,8302007727250063229073),(1601,8302025743848804311234),(1602,1085491220019953824),(1604,265742616665235481),(1605,4612194960923368480800),(1607,123314123386405014953541657),(1608,16107962497),(1609,126456051982423),(1611,4169428079254035374094),(1617,1080990362393010288),(1620,837731659272388666),(1623,16175128792),(1625,1094501715594895529),(1626,846779545893945483),(1627,126452159668339),(1628,15502655534),(1629,7859033637662647066764),(1630,873798942822842502),(1631,62870046285209169762017416),(1634,66800826302568819349110920),(1636,16107135088),(1639,1080977168656080974),(1640,7969952794534623781000),(1641,126458199982199),(1642,810742502202245148),(1643,4722659249833994739744),(1644,1080962878159519856),(1645,515043810768819082324989821067),(1648,7084207325725359611937),(1649,98967926169768),(1651,126456051982451),(1652,6862891410292029530143),(1656,4612194984015663063088),(1659,1523835),(1660,16107184225),(1661,1080966172666880043),(1662,1007646),(1663,927843781712404495),(1665,126451824091242),(1675,1035927980054863896),(1676,70376932425775),(1677,8855473062466562695215),(1679,85772108308513),(1683,133605428486346),(1686,927827291655610446),(1689,4353895502396998934550),(1691,126458199507063),(1692,131955220652110),(1696,680086977596620831),(1697,1089997567486255182),(1698,8486470663288825241750),(1700,123157785567328),(1702,118210050842771),(1703,4543774792309250173201555955736712),(1705,102816284008587),(1708,1080966725309087856),(1711,56825306493165181198278796),(1713,1035933474257379361),(1716,864776896872423488),(1718,1094492919233200275),(1721,2914864803867114258449),(1725,990910129817370828),(1726,1769577),(1727,120960037904523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577391 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c117c39501c5 0x76c2778422842f 0x784071801d0342 0x17c41dc429988a6) (w 0xabe2cc86ff15ee 0xb1640f865b1035 0x28407182990735 0xa662e6817508a6)) (q (w 0x191c2bc84ef1435 0x114c0f080e3003a 0x78414c82c5041a 0xedc28f42998582) (w 0x224c06f80d7055e 0xbd4071801d07c2 0x6945e8842281af 0x114c071801d012a))) (q (q (w 0x38c21d84e509f2 0x35c1b282d10132 0xb2c4ab82b30472 0x38c14c839104c2) (w 0x35e018821705ea 0x5cc05085c918b9 0x196214cc0d7042f 0x1ec2157c1e7082e)) (q (w 0xa1a171c7a70cba 0x3fc082810d0482 0x742e3858b0eee 0x79c05782c101c6) (w 0xabc171424181ae 0x2bc14c81730482 0x2be06b8c9101ae 0x162c106821704e5)))) (q (q (q (w 0x13432581e70b8e 0x17f400c40318062 0x5ce026822881af 0x196c41041e7845e) (w 0x18dc03b4217904a 0x133c01940778c6a 0xd9466c82d1153e 0xc3c071836306c2)) (q (w 0x100437a87db0132 0xb1c351403387fe 0xc2c01987ad0592 0xb1410581e5060a) (w 0x10043ed81e1041a 0xeec2ef88ea8067 0x6dc272858f050e 0x33641688a9f0b3e))) (q (q (w 0x1eb41b1836106ca 0x16bc2ae80330af6 0x7432586450b62 0x32441a3804d01c6) (w 0x8341628205042e 0x1bd404c817503c2 0xce0188cf9069e 0x221c0a5891f0e8d)) (q (w 0xb4454f807709ea 0xd8c1b0836519b2 0xb2c057826b01c6 0x82c10381e5061e) (w 0x32440f0820d058a 0x20a437a87db0132 0x1744fd40778062 0x19b409782c90d1e))))) (q (q (q (q (w 0x1eb41618b6b0af6 0x20a401985bd00ee 0xd1c02686450fb6 0x79410b830f03ce) (w 0xb142e6820b040e 0x253c01881e1041a 0xc404c804d0c96 0x7740b9839a8067)) (q (w 0xc464880e30066 0x24ac18a876e8067 0x17607186210aaa 0x134325803304e5) (w 0x18944c8805c8067 0x324401981db09f2 0xce01880e30596 0x13622980950131))) (q (q (w 0x38c01980310566 0x1de0ee804c80bb 0xc4071805d0736 0x1dc071405d8066) (w 0x222203bc0330062 0x30540ba862109ea 0x255c1cb80a105fa 0xcc01880e308a6)) (q (w 0xe6a02ec07700ba 0x1340ee8077855a 0xcc018805d01c6 0x1ec2018c0311922) (w 0x1aa2019c7ad0cb6 0xe9c1d6804d89ca 0x2be61e891e80bb 0x2e4a097c28b01c5)))) (q (q (q (w 0x25c64b4173894a 0x192c0188cb8836f 0x38c1c6839683cb 0x8b42e5845283cf) (w 0xc6a103c64b0062 0xca105c64b0062 0xe6c07142179912 0x17446b981748453)) (q (w 0x236c3258031045a 0x78410381db02e6 0x38c11481dd0132 0x324204cc20b1922) (w 0x82c14d895718f2 0x8b407180990542 0x2b2a0bac64b0062 0x255c6488b1d0852))) (q (q (w 0x264150820b0536 0x192c018822d01c6 0x30544ab422983ca 0x324427a85a90536) (w 0x8b407180990542 0x82c0f2864b0062 0x8bc3b98396845f 0x38c648801d09ca)) (q (w 0x82c3258031045a 0xb42120c625045f 0x5cc46d817518a2 0x82c0f082071922) (w 0xcc4e1862082e7 0x255c64889f302e6 0x264150822f0536 0x192c018822d01c6)))))) (q (q (q (q (q (w 0xbcc2ad40338416 0x90421b80330722 0xa840f28229045e 0x8b41058c910132) (w 0xce071864b0062 0x85a04cc5551921 0x269a097c1e1025e 0x18843128bb9149a)) (q (w 0xce43b98a030ba2 0x236c229812f06e2 0xe440ed81d508da 0x96c210801d0132) (w 0xc41168c910066 0xf5204cc0e30c96 0x15343b98625015e 0x192c018822d003a))) (q (q (w 0x2641658c9101c6 0xa840f38ce28133 0xc411680990736 0x26601980e30c96) (w 0x8b404c835d0065 0x172c071864b0062 0x8bc3258031045a 0x1f2a019c5490063)) (q (w 0x2c002804910ca 0x38e2a080188133 0xf8a097c4870031 0x5d60d0817389f2) (w 0x70435f812d0f66 0x1afc0ba812c83c3 0xf8a0f2c1c102eb 0x11841f141e789ce)))) (q (q (q (w 0x68409686bf0382 0x81c39383e2840f 0x70435f812d0342 0x82e5ca8020840f) (w 0x13c409681a10e4e 0x85e35f81c1040e 0x13c410b84610415 0x1afc09681a1040e)) (q (w 0x18ac3f642078382 0x85e539820b8fe6 0x301c114c62b1031 0x291a117c20b0782) (w 0x70c21842418062 0x1c8c39c86bd0e42 0x6b435c428b8dba 0x6c436e42998d7a))) (q (q (w 0x2a9a0e1c2990386 0xdfc40c42998352 0x11e440f8a2d0f52 0xa6440f42af8816) (w 0x10fc22e88050e62 0xed415783db087a 0x8b420580a50006 0x58c3d442998ba2)) (q (w 0x1c3c40f82bb06fe 0xecc40c85d1045a 0x212c21e800307b6 0x102c3ea870f0532) (w 0x1ef2157c7eb014a 0xabc4718c83037a 0x10f400183db1666 0x1f5438782991096))))) (q (q (q (q (w 0x6f63f580a50816 0xa6659080a116c9 0x1f22157c0310755 0x158a15dc7270142) (w 0x120c00c42c38062 0xb1e16c8018858b 0x62164c6070031 0x17dc00c42cb8bf2)) (q (w 0xb662fd801885a3 0x151a171c8650031 0xc42a142f38062 0xc1623f801885f3) (w 0x62185c4890031 0xc42ed430f8bea 0xc6e01885d8862b 0x151219cc0310c7d))) (q (q (w 0xc4320434f8062 0xb7616e801886bb 0x621b0c6050031 0xc41c542e185c2) (w 0xdc601885dc86c7 0x23321c1c8b50031 0x17a42b243898bd2 0xe364d680188717)) (q (w 0x29021c8c9a30031 0x288c00c43ab8062 0xf064eb8018876f 0x22821eac9a10031) (w 0x1d6c00c43df8062 0xffe578801887c3 0xcb2200c82d0031 0x2bfc00c432d8062)))) (q (q (q (w 0x10865148018882f 0x62214c9890031 0x17a449944319182 0x10ee4358018886f) (w 0x248a229cb130031 0x17a4574445d8062 0x11fe566801888db 0x62241c0311681)) (q (w 0xc45354487961e 0x3b607680188913 0x62248cb530031 0x17bc00c41918322) (w 0x13c65698018894b 0x6227aca4d0031 0x30ec00c4541987e 0x151650a80188a87))) (q (q (w 0xb3a178c5e905e1 0xc466b42cf8062 0x15262f4890a8a8f 0x244a2a6c5e91a85) (w 0xc468c455d8062 0x158e2f4886e8abf 0x622b2cb470031 0x35b400c45759426)) (q (w 0x38607080188af3 0x622bdcbd50031 0x349c00c42f785ee 0x1be03780188b17) (w 0x621a8c3510031 0x2cdc00c453b8a76 0x167e4a180188b1f 0x622d4c5e9151d))))))) (q (q (q (q (q (q (w 0xc4193413d827a 0x16be58e8018864f 0x13622b4c5690031 0xc408744d98062) (w 0xc40b2410f8bd2 0xbc00c41658bd2 0xcfe19f8018805f 0x622d8ccb30031)) (q (w 0x135400c457d8afa 0x16f62f487ca89ab 0x622e9c7e10031 0x9c00c45d58c36) (w 0x123e2478018804f 0x62129c5e904a5 0x17a414f42338466 0xcbe018832e853f))) (q (q (w 0x922083c1070031 0xc425642498062 0x12b625b80188063 0x6201bc0370031) (w 0x126400c446788ce 0x12de4cf80188933 0x622b8c5710031 0x11ec00c44b5896a)) (q (w 0x14a6294801888f7 0x62057c0af0031 0x21543d640199596 0x87e10f87b88bb3) (w 0xd0a2edc60d0065 0xca243c487169e 0x184401945dd8b7a 0x178e67380328bbf)))) (q (q (q (w 0x322f2c2c51601 0x1ea214ec2a3053a 0xc6a151c7ab0906 0xbe202dc31500b6) (w 0x6a439944838a26 0x133c17c45e78e22 0x17be17c878e8bd3 0x1b8c3c781bb0bd9)) (q (w 0x1c0426784ed09ca 0x17760e285dc8377 0x17722f8c7891565 0x6ec14385f38c1e) (w 0x17d60ed88e08377 0x16f42728165050d 0x17a43c74035806a 0x1e122f4c513006a))) (q (q (w 0x1f0a2fbc1b5072e 0xdac5888bdf008a 0x1b8c3c286c3030e 0x6bc0da81b30bee) (w 0xd43c781bb0bd2 0x61e3c488330e3e 0x1b0a0ddcb090f1d 0x694371878f02a6)) (q (w 0x1e2438f81a30352 0x6ec38041538e02 0x1e2441983e28377 0x1b8c0d286c30342) (w 0x1b0c0a980210346 0x1c7c0d186e3034a 0x6840dd87890e02 0x27040c1855a8043))))) (q (q (q (q (w 0x1e145f78bde82a7 0x1e120c1c021160e 0x3d45ef81bb960e 0x21c0a9818287c7) (w 0x6843c480c50196 0xe4c0dd41838042 0x156e01081a10302 0x684583839b0f09)) (q (w 0x33445ca40bf817e 0x1e2420e80bf1382 0x2f7a05fc0210342 0x6c0dd841d86d6) (w 0x6843c481491066 0x30c49283e30042 0x6843c48183017e 0x2fc4588401b8042))) (q (q (w 0x2ec58387850726 0x68401089250036 0x11644e040bb8f12 0x33420e8d5e817f) (w 0x15820c1c0210342 0x60c05c839317e2 0x36405f8b070f0a 0x2ec01087890e7e)) (q (w 0x68409f80250292 0x61c2e040b98036 0x1b403481270316 0x9405c800b00f6) (w 0x840d08149027e 0x2494583401b8036 0x843c48bdf0f0a 0x21c0a9855a8173)))) (q (q (q (w 0x840d08789019a 0x2e205dc01b0176 0x6c05d802101ea 0x6843c483ee8037) (w 0x2c440dd40b98042 0x843c489248177 0x11405d8020817f 0x8205dc0bf0036)) (q (w 0x1e2400d80471552 0x3d45ef839282a7 0xe4a0c1c0210342 0x60c0a98193017a) (w 0x2fc05d8b070f0a 0x6e01081a10036 0x1e5c3c58b3d0f29 0x6cc3c7845f07ea))) (q (q (w 0x2c445d987670e3e 0x1e6c0d08789072e 0x2ee00d86c30042 0x10fc14b8bf30f29) (w 0x1e3c22f85570f2e 0x1e2405d87850392 0x1b0c010879b0342 0x149c3c740bb8036)) (q (w 0x1b0c01087850392 0x52205ec0bb0036 0x68423880bf87e6 0x106c3c488330036) (w 0x2fc23741538176 0x840d0815308be 0x106c3c488330036 0x6cc38f40bf8176)))))) (q (q (q (q (q (w 0xdf436181538f1e 0x6c0108789017e 0x14bc2bb40bf8176 0x2ec05e80bf02a6) (w 0x6c36180210f12 0xa0c60e87948177 0x11a43cd81a10736 0x6cc3c7845f0f2e)) (q (w 0x8400d86c30e3e 0x155a05ec78b0f12 0x1e2422b80bf8342 0x2f401080bb01ee) (w 0x60c43b8af68307 0x3dc0d0878908ae 0x54c05e80210176 0x1c7a00dc01b0d86))) (q (q (w 0x6c37186c30356 0x2c343c740218172 0x6e00d86e30042 0xfba010c1d318c9) (w 0x2ee3c480b983a6 0xdea05ec4250585 0x178c0a9c59b03aa 0x54c01941838b7a)) (q (w 0x282464141878b7a 0x1e2a0ddc789146e 0x1b0c21f81bb0b46 0xa1c05d85271406) (w 0x1c7c00d81870c1e 0x60e0c1803502a6 0x1c7a0c3c8e113a1 0x2ec36181bb98d2)))) (q (q (q (w 0x282c59541c98f2e 0x1e6a14bc1d512ce 0x1e2414b87850392 0x6ec3cd41c98f06) (w 0x61a0ddc0bb0d86 0x6c2aa84f909ca 0x1e140ea86c302a6 0x1e2c38f80bb0376)) (q (w 0x1e0c3cb81c90a4e 0x1e2422f8bcc8377 0xdd40dd81530036 0x11ea0e4c71f0176) (w 0x13942938ba707aa 0x60c3c481c90587 0x6ee0dd85c90376 0xfe459584f715ed))) (q (q (w 0x6ec3c483408393 0x1e2c161818686fb 0x54c38f801b0f12 0xdf40e780bb0d86) (w 0x320a161c5c90306 0xf563c484e50aca 0x149c1ea88e11291 0x60c38f85d10ece)) (q (w 0x7543c280bb0d86 0x168a0eac37d039e 0x54c38f801b09ca 0x1e5c0ea878b0892) (w 0x61c05d86c30586 0xdf40e781d50f16 0x1c7c00d80bb0d86 0x74453440bb82a6))))) (q (q (q (q (w 0x61e2728cd282a7 0x20120eac4cf05e5 0x9b45a242c39ac6 0x3c67087d084db) (w 0x4c0fe437d8012 0x22440d486aa83fb 0x22440d9801487ab 0xfe668f872c87c7)) (q (w 0x150a20ec6310bbd 0x36e2e280e101b6 0x10cc2f844318862 0xac40634459858a) (w 0x111422387970d86 0x11a600d834f0563 0x19c234851f0f1d 0x1cfc1f6878b00da))) (q (q (w 0x116407684010842 0x10cc1dc85130a82 0x13d41c8850b0b82 0xb8421d82c50f12) (w 0x19e2b384310b8a 0x6c5d785ed0e01 0x13943c784cf058a 0x19a1c8c4310802)) (q (w 0x1e242198ab306a2 0x13942f74067858a 0x58c23f80ed099e 0x116628984310036) (w 0x19e22c83e100cd 0x1e3c20c82b10755 0x139442483b90f16 0xf4401184cf082e)))) (q (q (q (w 0x11fc25a80ed079a 0x162c285839102c6 0x171421d843100ce 0x19e16287890036) (w 0x27ba158c01b0331 0x133407f82b10b9e 0x52c033856707a6 0xac6162871f0a16)) (q (w 0xee4202858907b1 0x12dc16c83e90936 0x1cfc06c80df099a 0x162c28580710562) (w 0x1c603382c50f12 0x6c3c48bed0bdd 0x1c60388513099e 0x1002158c51306b9))) (q (q (w 0x19e03380711476 0x1e2c22285c70f2d 0x6c17985cd00e3 0x339c01a878f099e) (w 0xb660e285bd0066 0x1f12020c041027d 0x2eba09fc23512e2 0xd941cc435d8a4e)) (q (w 0x228c29388a68723 0xeae0e988428733 0x2941e6cce11121 0x7b419e43d9968a) (w 0x140c01741ed8e6a 0x3f4019433d884a 0x59c1f0c42504ea 0x486048812087d3)))))))) (q (q (q (q (q (q (q (w 0xfa220bc28f0635 0x106623c83e98b9a 0x12fc217840b0d15 0xa2a21dc3e901ba) (w 0x112a145c01d005e 0x1734398828b0c1a 0x742e4811901fa 0x10f2145c42507d2)) (q (w 0xa2c225c0a51096 0x130c34584190876 0xe9c1f484bf085e 0x2824425428b81ba) (w 0x1b7a1f4c3a7087a 0x24c052888f0d32 0x3fc212827507d2 0x12fc217801d01ba))) (q (q (w 0x2cb45a243e98232 0x174411684230342 0xe9c07f842504ea 0xa2c1f484bf003a) (w 0x62c09644198126 0x1a4030819d0342 0x7407f842504ea 0x125c049828b07d2)) (q (w 0x2102030c4190926 0x24c030888f0386 0x10bc00e80dd01fe 0xa2c1f48119097e) (w 0xc5c2f08bb480c3 0x188437f8625143e 0x172421e84bf0b9a 0xc3c0a2406180c2)))) (q (q (q (w 0x182034c6210c4a 0x12fc2178cbd0816 0x1a4a030c0dd074e 0x37408a8769064e) (w 0x3f421282750242 0x4862e6806101ba 0x17343de88f703d1 0x109413a85d1045a)) (q (w 0x109413a80330c26 0x1a20a2c40b0896 0x51413784fb0ba2 0x3f400e83a7060a) (w 0x18419e80d10556 0x183c05e41458242 0xcf406880fd028a 0x1a2030c0610242))) (q (q (w 0x17442e683db1666 0x1a430784ba80d3 0x11dc07f833d01a2 0x184261802d0776) (w 0x1a41d38cbc80d3 0x18606e8061005a 0x1b62034ccfd0065 0x1b5c41040bd8aa6)) (q (w 0x4863ca86d31032 0x1e720a2c0490065 0x52209fc13f046a 0x8e4073409b8136) (w 0x98c1dc80f5000e 0x3140658405063e 0x125c09b884b087a 0x7c0168003074e))))) (q (q (q (q (w 0x11dc07f809b004a 0x49c00f80b3050e 0x1842e68cd301ba 0x961878620803f) (w 0x26e2de802d8092 0xca065c265018d 0x334c21282750136 0x2cc00f813b0b9a)) (q (w 0x2f43fb401f80c2 0x172409080330c56 0x109413a85d1045a 0x12204dc5cd19a6) (w 0x1cc410680330cd2 0x334c00f809b0e3e 0x9d42e885cd045a 0x7e03080ff084a))) (q (q (w 0x178a04dc3e30d15 0x18421282750b9a 0x7e00f82c50b7a 0x24ea030cb310e71) (w 0x2ac054822d141e 0x2a621282750126 0x1f12055c52303c5 0x2ce38287b9154e)) (q (w 0xa1a05ec52119a5 0x57428840dd8482 0x2412073c01f0816 0x3c41d8081039a) (w 0x47c093813702ba 0x8da040c01d0006 0x74001811f039a 0x4de0bb89be8243)))) (q (q (q (w 0x74001811f0242 0xc08f81cd0292 0x47a090c081003a 0x4ee00e8003137e) (w 0x8e41fd84c30a15 0x62c2d3823c8317 0x5dc001801d044e 0x62e0e6855508e6)) (q (w 0x5dc0c583cb0b41 0x62e0e6855508e6 0xee4204824f00e9 0xdb400780b10316) (w 0x3dc0c08bb306ca 0x49c0738081026a 0xc08f81cd02ee 0x4ec00e8121030a))) (q (q (w 0x47c09d817717e2 0x1d60ae801d0006 0x21fa040c5a510e5 0x47c03a8137039a) (w 0x7e203ac01d0006 0x372058c1170746 0x159c2e240dd8e6e 0x8042ca85e081cf)) (q (w 0x8ac2d580328243 0x19e4352827100b2 0xc541b8856b0b72 0xd3c1488031091a) (w 0x16b43f14031932a 0xc402cc3a1073e 0x239a018c093070e 0x12c1d0839f1646)))))) (q (q (q (q (q (w 0x7c1e7404b8f3e 0x5640c64135946e 0xe7441b41379552 0x4ee3e986150742) (w 0xe7c1ce804f0e49 0x1f1c2e6813a809f 0x1f8a09dc76d009e 0x5de01987d70c56)) (q (w 0x173c3e941818e6e 0x4ee09d81810c2a 0x171c3f185ad0fb5 0x6063eb83a1073e) (w 0x1663ed80590fad 0x13c19f41858b96 0x1db409d87870096 0x12e02c87d7030a))) (q (q (w 0x12c3e9860d02ed 0x4ec3c3801d06f6 0x75c1cd404b8302 0x4840f78afc809f) (w 0x4862988bf480b3 0x4ee025810102dd 0x2e520b7c4790771 0x11f4079417788f2)) (q (w 0x1b1c0d5872281e7 0x1ba20c0c1c30dce 0xdf20c2c727113e 0x26bc4bd418b8026) (w 0x7c40b18cf68357 0x150c26680df07a6 0x70e4658049058a 0xa1a0f4c4ed0de9)))) (q (q (q (w 0x714193414d829a 0x8060e2803283df 0x89e0e2890d0335 0x714019827d05e5) (w 0x8de2768134846b 0x3c427381cf0285 0x1e5c458822c8287 0x195441889cb0462)) (q (w 0x4a43d687130e76 0x58406f81c50e6a 0x1ff2094c1590296 0x33ec3ab42398d62) (w 0x17643d6814b1042 0x714116815902c2 0x37c06c8318847b 0x98e6208032849f))) (q (q (w 0x714127898702c2 0x8e406f80e684cb 0x93c3cb87350296 0xebc36a40e784ca) (w 0x31140d481a51012 0x39c0d2c7130e6a 0x98a073c01302b2 0x37c0a242398c22)) (q (w 0x7a425b40df838a 0x37c30b87fd0252 0x5640d280e701b2 0x8e400e87970026) (w 0x7140b0801d0f2e 0x37e27684b681b3 0x39c06c85cf0479 0x121437b843481b3))))) (q (q (q (q (w 0x328c2bc40e78ffa 0x4a606c8475130e 0x184430780e70f2d 0x39e09480d90016) (w 0x2c18585cd1601 0x39e073812901b2 0x6940d785271011 0x39c01941298e6a)) (q (w 0x159a019c1c519ee 0x1417180d70ffe 0x36418580330026 0x7140b240058016) (w 0x1407385dc8067 0x36632a8712800b 0x802073c1130939 0xd341bb41459946))) (q (q (w 0x71412041658f5a 0x73e0e781c883d3 0xd845ca845708e1 0x315c2ac892b0dfe) (w 0x66211cc1db09f2 0x44c2644199838a 0x9060e28270847b 0x1de2127c1c504e5)) (q (w 0x7140ce4263838a 0x66e0e2819a833b 0xd8a132c1c50621 0x7141894271838a) (w 0x9d60e289aa84e7 0x290a13ec1c50d6d 0x12c335428b838a 0xc4602586908523)))) (q (q (q (w 0x8b2189c1c51389 0x12c579422d838a 0xc7e0e28a78862b 0x15b2193c1c50911) (w 0x12c28a433d8096 0x34e02580d2867f 0x18221b1c1c513a1 0x12c647437b838a)) (q (w 0x60258000870f 0x145a169c1c505a5 0x12c268439d838a 0xe860e284d8873f) (w 0x43a1e7c1c511bd 0x12c197410f838a 0x14e0e280528097 0x168a0dec1c50379))) (q (q (w 0x7146b9432f838a 0xfa60e285da87b7 0x1a21fdc1c50bbd 0x7141514069838a) (w 0x7160e2841c8547 0x167a20cca730459 0x1024516441d82be 0xffc1dc82c5085f)) (q (w 0xf4c0f883cb0b12 0x10ba1e5c7dd05c2 0xf4e3ee883b097e 0x356427883cb0689) (w 0x47c1e982c5098a 0x1a7a1e5c01d0016 0xf2e1e583d3800a 0xf4c6ac84f10689))))))) (q (q (q (q (q (q (w 0x20ec06a8cd887ff 0x25cc20583b10a62 0x28b42858433023e 0x1d41628d5909e2) (w 0xffc1e982c705c2 0x35600e87dd0796 0x354170cd590a85 0x162c20d8cc481ab)) (q (w 0x9f436a81d70e9e 0x1f7424c883b1012 0x26043f780ed096a 0x9f616284cd0046) (w 0x1e5c13e88310de9 0x66213ec0d5003a 0x1c4c0d2827d01fe 0x1cd40af814b0fba))) (q (q (w 0x202409482f8834b 0x45c2898bed0dea 0x3b42a1850b099e 0x1f7406a81a5058a) (w 0xb14241850a81ab 0x4a60da80ed099e 0x57c389894d1051 0x202406a87c10252)) (q (w 0x4a639a80ed099e 0x13c42cf8873023d 0x3564170869f09ea 0x121a094c0050252) (w 0x8b42cf8d5302d2 0x1fbc53984f100da 0x247c07684210d3e 0x1f74288850b17da)))) (q (q (q (w 0xd7438981a7000a 0x3543e082c50252 0x9f60a58198834b 0x3543e081a7034a) (w 0xb14094835d0e26 0x12da06ac73501fe 0x4a406a81a589ca 0x2ae18180aa81ab)) (q (w 0x1d2094c01d17bd 0xe41fc40758016 0x69e00e85f48073 0x9ca170c05d13c5) (w 0xa4c642435d8c2e 0x9e664982788527 0x8021d8c45b08cd 0x117436843cb88ea))) (q (q (w 0x1ef438781bd1a36 0x52c00e84250f52 0x17342e8822d02ba 0x109401780d10c26) (w 0x172407e8201058a 0xfe632a8704837b 0xf821ffc1670401 0x102c2e080d109b6)) (q (w 0x106e00e8425005e 0x9ec1ec884b19b5 0x81c137852710c6 0x2c00780030342) (w 0x8b40bd820084df 0x170407e85cd0ba2 0x7420d826f0b92 0x102c28883050a1a))))) (q (q (q (q (w 0x1eb20bdc425005e 0x35c160889b1952 0x52c07e85670b92 0x4fc005867b0a26) (w 0x1094017801d037a 0x5ee2e6817b02ba 0x18342e680cf1945 0x17240bd80fd0402)) (q (w 0x13020dec5d1045a 0x1e743e288390c1a 0x17240bd81bd0f82 0xd7c35f41bd803a) (w 0x3c0de81c1025a 0xcc06841bd803a 0x144400f843684df 0x5ec205800b0006))) (q (q (w 0x1524100435f82ba 0x17442e6835e8837 0x24dc65b41bd837a 0x8021afc1450402) (w 0x53a1afc35f1a06 0xd7c1a383430496 0x7c18c851301fa 0x25fc48f40fd8b9a)) (q (w 0x28b42e480fc829f 0x6f40b1840b0a1a 0x14437d40fd82f6 0x8020bdc7230e72) (w 0x339c2ee41bd8fee 0xd7e2e685c10497 0x3f42e680bd0bb9 0x10f2210c40b0a22)))) (q (q (q (w 0x1cb2217cb331066 0x80213fc22d04fe 0x1084162842f005a 0x173405e850d0006) (w 0x102c28880fd001e 0x108667b8200805b 0x3522217c3fb0035 0x80418081330366)) (q (w 0xa1c30b806b059a 0xc1ec80fd0036 0xb405281bf0016 0x72414b8180859b) (w 0x68401680a5001e 0x14942bb41c9859a 0x4b44e483f5112a 0x29400782cd0392))) (q (q (w 0x18442ee41c9805a 0x102c0e485c1052f 0x6f20e4c0fd0036 0x334c143819d021a) (w 0x1c7c0548730859b 0x3f400585c9059a 0xb42e681c90126 0x144400f814e8017)) (q (w 0x102c007867d0016 0x3f4205835e8017 0x1e5422880308153 0x1af2018c6c30f2e) (w 0xc20a7c7350a1e 0x173413f814f150a 0x2942e8822d0b92 0xa1c00581c9005a)))))) (q (q (q (q (q (w 0x143428980a901fa 0x2e2c100400b8816 0x2c0b18420805b 0x339c2188cd28063) (w 0x58c2b38031014b 0xf7a005c0fd0016 0x2a018c7210266 0xb14285400b8b9a)) (q (w 0x3f608384308153 0x41e1b885730481 0xfba0a7c14b0335 0x6c440686d90fca) (w 0x1f140d081b5040e 0x17243f941c9803a 0x151c21182690142 0xb741a3831901fe))) (q (q (w 0x9a6116801d0f8a 0xb740c884d50631 0x167a134c2690323 0xc6407f813d04fa) (w 0x4f639c826905ba 0x4f609e81c90e71 0x111c05b844f0a71 0xc4435341c99002)) (q (w 0x9fe0a5828a84d3 0x1f0439181b70d8d 0x165c11641b78f7a 0x202449286f4859b) (w 0x11ac1c781b5035a 0xc063e087350fba 0xc463ce81b50e41 0x6d639c81b50f89)))) (q (q (q (w 0x9ca0a4c4f30291 0x1114029435f821a 0x47a1ecc0a1071f 0xe8e46583a309ce) (w 0x8021efc60d0bb9 0x13443d42df85be 0x1a4c1d383ad0c26 0xfd66698200875b)) (q (w 0x2572211c6150401 0x173c11643998732 0x10de1478370886b 0x347a21dcce90e41) (w 0xce2223c657169a 0x6bc22343398bfe 0x6a223c53f0342 0x71a225c01d038a))) (q (q (w 0x1bba0e3c53f088e 0x2b141004195832a 0x113e308802c888f 0xe6a228c6ff0cc5) (w 0x4c1d144578342 0xe8e00e842b0012 0x16bc2c889b50635 0xe8c5cb82971012)) (q (w 0xa0c15c82b3055a 0x71c00e801b08ae 0x25ec52f89ae8567 0x297a18dc72709c6) (w 0xc6e18d855511c6 0xc6c0d18707123d 0x71c0ca81a10072 0x138c47143a38566))))) (q (q (q (q (w 0xe8c0d5855488af 0x68418d81a30e0e 0x654159803908ae 0x149c4e44195838e) (w 0x195c29e81950cae 0x15620cac1a1032a 0x654273855508a2 0x5e410141a38342)) (q (w 0x1d40fb41ab97de 0x6844ec41c7822e 0x13e027819483ef 0x28ca101c11713d9) (w 0x7dc0d08b0b0246 0x4da159c04f055a 0x4de07a81f5008e 0x7ec03d815d0311))) (q (q (w 0x4de07a8203026e 0x7400d81c50861 0x4dc0fdcc2316c6 0x6840ca81ab0566) (w 0x4de02782ad03ee 0x4dc1b2836b03f5 0x4de0fb804f055a 0x33545b281a9172d)) (q (w 0x6ae0d080768353 0x6a20fbc5e7100d 0x68c0ca81ab17e2 0xdfc0fb41ab826e) (w 0x6520fdcbad0e1a 0x112c16442039166 0x4dc21d82038406 0x5440fd42b38356)))) (q (q (q (w 0x4dc159870d0f4e 0x13c153822d0346 0x13c1018720809f 0x6840d58b830356) (w 0x6540d18267009f 0x4c1f18726826f 0x1a0d5c009001e 0x26a020c1170082)) (q (w 0x6fc0ca811300ea 0x26a0fdc1a3009e 0x80e0df815d02b2 0xdb402081fb07ed) (w 0x13c0df81950342 0xee2133c1370346 0x5040218023123a 0x45c020808b1076))) (q (q (w 0x99c0c681930406 0x6ac0df81950342 0x10609b81a3009e 0x10e275811716e1) (w 0x14ac02181fb0efd 0x6fc0ca81a11552 0x1040d1804f0356 0x1c006809a8083)) (q (w 0x18940e38a38800f 0x8c11d404389da 0x2c2011c1470996 0x10c003802300ea) (w 0x6ac0d084ed0c4a 0x65402080f1026e 0x8e0d1804f037e 0x802020c4091309))))))))) (q (q (q (q (q (q (q (q (w 0x1a7455440438156 0x24011827b0382 0x13c5f68558809f 0x13e05f80090342) (w 0x1d601184ed04f5 0x45c01d8147009e 0x684027827b168a 0xc443d3404f8046)) (q (w 0x26e21581808117 0x2bdc2aa40b18d7e 0x6045a2812d09ce 0xfcc00480230342) (w 0x10ac35f404f809e 0x8c027803b04f6 0x8c058404f8012 0x139c0a340b18012))) (q (q (w 0x13c0d080b1022e 0x13c08b81468163 0x2c40d0802304f6 0x2c4011827b09da) (w 0x12140ac8508809f 0x2c45cf83cc8163 0x2c601181c1009e 0x170401182af0115)) (q (w 0x70402783cd02ba 0x46455740bf8046 0x183430882c30036 0x2aa40ae85c1017e) (w 0x9ec027837d079a 0x2fe05880230382 0x3c4554883b0ec1 0x14ac05f80130226)))) (q (q (q (w 0x2d140e0827b0162 0x6d440640b18046 0xc0209bc023017f 0x10fc232828317e6) (w 0xee402380c50186 0x1b42048cbb0d0a 0x70413d81a100f6 0x30e1d28023168a)) (q (w 0x14ac554804703f9 0x63417a805e818b 0x3c424280e5018a 0x13c0d080c3079a) (w 0x8c5a281c104f6 0x5641e6405f874a 0x2c409b805f02ba 0x17e02780230382))) (q (q (w 0x5426e84e70755 0x223c34581b1035a 0x1152058c04f0046 0x26c02f85270342) (w 0x17c01180b1001e 0x4b400783ae8137 0x1a2a058c0230d7e 0x8c04d80b10792)) (q (w 0x5d204dc05f009e 0x602058c0130046 0x149c215855509ce 0x17c04d80130162) (w 0x10aa02fc0230342 0x44c0a1409b801e 0x540d8888e8163 0xa0411640158d16))))) (q (q (q (q (w 0x7e00f84c48187 0x2a2431283eb0639 0x1b465f40c58232 0x2aa41e680470a82) (w 0x2a42e0843301ce 0x13c0d0815f058a 0x62c5a281c104f6 0x622023c05f0046)) (q (w 0x32d2072c0f506ce 0xda420783cd02b6 0x17c02781a1010a 0x8c5a281c104f6) (w 0x10bc08c8ac2810b 0x11c5a285bd00ea 0x7040ad80e5001a 0x68402f802304f6))) (q (q (w 0x1140fa400d810a 0xf340ab80e50022 0x17c02781a1001a 0x8c5a281c104f6) (w 0xb5c079400d810a 0x1d8402283b90022 0x7f40ab811301e2 0x1ec04383cd1076)) (q (w 0x2d140c58085001a 0x8c0d0827b0382 0x1c9a006c05f009e 0x138463e404788c2) (w 0x139c25382550342 0x1a2c01083c880eb 0x8c253825500ea 0x8600684e7009e)))) (q (q (q (w 0x8409680b10029 0x170c006804f0046 0x26c010c00d0046 0x13e0118207001a) (w 0x3402783410259 0x68402f8021001e 0xc84132400d8046 0x2fbc5f88aee8043)) (q (w 0x6bc36986f302f2 0x14fc39981f70366 0x1b4a011c53f0d0a 0x11144ba81d7065e) (w 0x32bc57787ed1042 0x13b454f8019026a 0x8c308892909ae 0x13e399801d0f2a))) (q (q (w 0xb14369809700a5 0x2084222897503ae 0x4d46578aef0fda 0x643998023153e) (w 0x3f415b401989da 0x159c2e984f50862 0x13b4312801d0032 0x80200cc04f0bba)) (q (w 0x172c116405f809e 0x1ee08b898080eb 0xbe2042c5bd00bd 0xa841a9409b8046) (w 0x9740328aef04a2 0x57c1638343031e 0x1960e68a3306ca 0x2bba058c2a10725)))))) (q (q (q (q (q (w 0x1f60e680b100fa 0xf7419f83150d61 0x101435783b9002e 0x14343f680178816) (w 0x3c403e822d14e6 0x1d640c680f501ee 0x43401187d91022 0x743ca80190ff6)) (q (w 0x1943d581cd0e66 0x214289851d0e22 0x1fb4182801680fb 0x29cc214850b0a1a) (w 0x1f644088759045a 0x144c3fd810d0046 0x2bbc5d9851d0e22 0x1e5403e836d06d6))) (q (q (w 0x73400c8733003a 0x147438880650f56 0x8c13f80850a26 0x1e5400c87fb021a) (w 0x5e4128733003a 0x142a027c04f0841 0x17c024830f04fe 0x743ca810d0046)) (q (w 0x1fec04286210e66 0x8c17c84cf0032 0x5c04d4065802e 0xc3c5438432802f) (w 0x27a4298805f0092 0x1e54011853f009e 0x188424f8733003a 0x133c04280190ff6)))) (q (q (q (w 0x47a00bc065002e 0x177425b80ed01fa 0x742e780ef1252 0x5c29f82e7099e) (w 0x14d42e588208033 0x17443f680190046 0x173449482008033 0xb944c0404f803a)) (q (w 0x1e5407f81090ff6 0x16f400582e304e6 0x1bcc67b848b0fb2 0x8b440c820d002e) (w 0x173449487950032 0x13c02482c1003a 0x8c0be8732809f 0x8b4379801d0f2a))) (q (q (w 0x5c02787ed0032 0xdc1da8350802f 0x41414540199566 0x17e123822c809f) (w 0x123a032c5370459 0xd341bd407d860a 0x26e00b8806810b 0x296a003c011000d)) (q (w 0x342008c28b01fe 0xd1c13140b183d2 0x39e0f782c281cb 0x3c630b83630d85) (w 0x3c4079c4ab05e5 0xa52078c6170f16 0x240411640f583d2 0x110428c834e81ef))))) (q (q (q (q (w 0x44e1c3804a8213 0x45e08483230cde 0x31641918af90a8d 0x4de1a681030522) (w 0x574285804102dd 0x50e1cf804a8283 0x6720abc3bf1201 0x111406c41598956)) (q (w 0x1fba029c0a100a6 0x14e029834b041e 0x6840e78b050301 0x5d60e486d882b7) (w 0x5e606b867303e1 0x1d2a053c0a70459 0x25f41dc41898bfe 0x7bc068418d9076))) (q (q (w 0x142c2938704831f 0x1e0a0c9c14b02a2 0x1fca0caccf707f6 0xba43d14085810a) (w 0x6ae1bb86ea8347 0x4ba0d6c54d0401 0x41c100411b8236 0x1eb467f8107851e)) (q (w 0x41e0508106825f 0xa3c41e82a506e1 0x68c3d685cf045a 0x2d2c0cd41a38b8e) (w 0x6ce2748624835f 0x293a0dacaa9035d 0x4da0e3c3d30dee 0x5040e341018202)))) (q (q (q (w 0x2842ce81b5035e 0x4de2e385cf045a 0x8b409b8445086d 0x29ca09bc5910b9e) (w 0x71c37a80550202 0x4063ae88131052 0x21cc080816b0a69 0x192080c5cf045a)) (q (w 0x3c00980658b9e 0x68c08081370012 0x40667b826f0b8e 0x1fba09bc59d0365) (w 0x171c0808085810a 0x55c11641018346 0x14a4332871300a6 0x13a41a84053858a))) (q (q (w 0x10d20abc3b3076a 0x19cc1e9838f0142 0xb144f385c700a6 0x4c2e3806480a7) (w 0x279c0298065801e 0x19940da4053858a 0x1060ae804082d7 0x334064803b016a)) (q (w 0x10fc52486f50396 0x1b541418087046a 0x33ec0d7820917f2 0x8d201dc22d0142) (w 0xee401d80b5888a 0x8b4050816b05ee 0x171c0688cf70b9e 0xee0d1810100a6))))))) (q (q (q (q (q (q (w 0x284100815905f1 0x1a840f585b28193 0x20a467d834d067a 0x32428988131042) (w 0x173c11680a1016a 0x33dc2e3803b07ba 0x40402980d10ade 0x24032403b8346)) (q (w 0xec2e3808480a7 0x1aa201dc1a300a6 0x2ad2029c47909be 0x1bf4063406589d2) (w 0x1a4c08e846d063a 0x21c2328aa90282 0x2fe436882830772 0x340c12182270412))) (q (q (w 0x194029863b0c1a 0x172c100822d0142 0x14e01d82a319ee 0x2164078143103d) (w 0xec67b80530835 0x1bc4191827080a7 0x13a419f80c515d6 0x1c3c289814107ba)) (q (w 0xd34553871b04c6 0xa8c5e18693103e 0x18343aa880f0c76 0x14c01d8ca3088a) (w 0x5542088402810f 0x2dd435986970e36 0x28414780010336 0x328c3aa8087045a)))) (q (q (q (w 0xec02982a30c1a 0x33dc20d8cf70402 0xcb43d140538076 0x14e01d80530fd6) (w 0x1f54043c60d0841 0x353a029c03b00a6 0x10041f3829d07da 0x46412c85e50772)) (q (w 0x46c2a18433023a 0x2d616283b70ae2 0x52c14580ff1a89 0x25c36280b5018f) (w 0x344162838f0126 0x172c3d487ad0c26 0x14c45e98aa8812f 0xb142b8850b0866))) (q (q (w 0x14c16280c7016b 0x3cc0ce40c78076 0x142c1608c6c8193 0xe7c17940cd81ae) (w 0x4404fc09f062a 0x34dc1a6871b0a32 0x111440787550192 0x31c06884750c26)) (q (w 0x172c01d8cf7012e 0x4667b820100a6 0x4445386650fb9 0x96431240118b96) (w 0x150c27a8433023a 0x63c08d814f058a 0x25e0508cf70f52 0x31e0a78d410a85))))) (q (q (q (q (w 0x62416840f38142 0x4061a6851316fe 0x284080814f0a15 0xf0c08584b28203) (w 0x1d540ac8085062a 0x184c05080c90882 0x34dc08084770336 0x33dc064844508ea)) (q (w 0x3cc06880970142 0x2232042ccf70402 0x1e844ae86af09fe 0x214004800f0026) (w 0xec67b8011045a 0x17fc158401180a6 0xb142b38491019a 0x33dc3f9834d0fe6))) (q (q (w 0x443f5818f0f46 0x4667b803b00a6 0x7fc147871d100d 0x171c40485cf045a) (w 0x14e008803b8f4e 0x1e9c029832d1009 0x31c3f440538022 0x14c2e5822d03fe)) (q (w 0x201467b818f0022 0x1242042c0110076 0x33dc2b389b50672 0xec3d3880d069a) (w 0xec4028085031e 0xee67b801100a6 0x14e1c580a50401 0x21601d8cf70b8e)))) (q (q (q (w 0xb3204bc03b0329 0x1e2c3cb87950b9e 0x33dc04b82010c22 0x33dc02980850076) (w 0x16741dc40538076 0xd4413f8432810b 0x3fc2bf862306c2 0x25e16284b70802)) (q (w 0x41413f40f38862 0x13b455986e50866 0x19c162853b01e6 0x188c289886681e7) (w 0x10040f9857f0ce6 0x141628cf701da 0x1bd2080c829069a 0xd3408084ed06ee))) (q (q (w 0x30404b41019052 0xce431141018202 0xd3467b84010afe 0x42c27681aa8217) (w 0x4043f9834d199e 0x19c21885c701e6 0x14d2079c0530076 0x146404f828b0956)) (q (w 0x1e6c39e87910e36 0x34406487830f2e 0x33dc100878b17b6 0x3cc06885c703d2) (w 0xfd204fc03b19ee 0x1552079ccf700ce 0x62080c1dd0b6a 0x195200cc2c50782)))))) (q (q (q (q (q (w 0x1e0c085c70117d2 0x6406881e90376 0x742e78399045a 0x506227811d99ee) (w 0x4040a883130d85 0x1e243c587830e02 0x4740a08183006a 0x740384035803a)) (q (w 0x5e00b8d4880e3 0x171c377821d0de9 0x12dc26684ed0776 0x43408280d1058a) (w 0x8b4050803501fe 0x2840ce844f0b9e 0x1baa08ec5cf045a 0x43408280d101be))) (q (q (w 0x9f421940df81fe 0x14ec1628157006e 0x47406f80b1003a 0x8b201bccf7089e) (w 0x132c1dd85cf092a 0x9bc038801d0f16 0x1e3c16c829f01fe 0x2c601b801d006a)) (q (w 0x743c585cf0831 0x802058c0b1006e 0x173c1168be90192 0x19c0688cf700e2) (w 0xd401b878f0162 0xd845154035803a 0xd62e68034806f 0x3d2038c1db0b19)))) (q (q (q (w 0xd601a801b001a 0xa9c14d826d000d 0x1e0d0839b0542 0x2c608083330b09) (w 0x5a011c023100d 0x33dc01a40178c66 0xbac0694035803a 0x83404e827304ca)) (q (w 0x7c0c6405780ae 0x7e1dc83c71076 0x742b380a50841 0x149c2844035806a) (w 0xe9c0a581510e0e 0xd4099409d874a 0x8042e680aa814b 0xd438f40a5814a))) (q (q (w 0x37e00e80a501a7 0x1c8207ac4850479 0x63a08ec035038a 0x173c07787310862) (w 0x2d3435e8b3d045a 0x2a5c39c8aa70df6 0xd400e87290e6a 0x33dc04d811d01be)) (q (w 0xffa06fc0350e5a 0x7421880350266 0x1cb20a0c5c70ace 0x50406f4143806a) (w 0x37e00e80d3023a 0x157208ec5d10459 0x50639a85b70a3a 0x1ca40a7cb3d0869))))) (q (q (q (q (w 0x1af439c8735026a 0x1bec0e8884703aa 0x1ce410088ad0282 0x33dc01a801d0e42) (w 0x5562c484008283 0x26c06f81410085 0x10a06fc14319ee 0xd4018414199ee)) (q (w 0x37c018c5c70156 0x283c59a886081bf 0x84c1164143845a 0x56610d822c82af) (w 0x8b20b5c24d0459 0x9dc11640a38146 0x3be077822c8307 0x8b20c4cb5f0459))) (q (q (w 0x2df4116418d842a 0x68e12b822c832b 0x21820d5c26b15b1 0x29fc11641af84d6) (w 0x6d613589628367 0x8b20ddc26b0b1d 0x1e4116416982d2 0x716135875e80f3)) (q (w 0x8b20e3cd530459 0x9ac11041c98a9e 0x7365a7822c8397 0x8b20e7c4870459) (w 0x1c11641d18ac6 0x7565d9822c800f 0xa520a1c26b0285 0x5c10041db801a)))) (q (q (q (w 0x76c30b80350e42 0x5e00e80d301be 0x34e20381e90f99 0x1ccc058814f0d79) (w 0xbea06fc7390e6a 0x1cd439c80df029e 0x14fc01a87330e52 0xc400b8141014a)) (q (w 0x5e00b8cf701a6 0x1e0a018c20506b9 0x1c7a052c793065a 0x5e00e8035002e) (w 0x56a01ac32d0e41 0x1c82069c1a10662 0x37e00b879d00a6 0x5c3d980d303c1))) (q (q (w 0x1e7404f87a6829f 0x13b407a415b802e 0x133c1dd84ca81eb 0x16dc1ab805a83c3) (w 0x108421a81e280b7 0x17340ad41e38606 0x10e3908cf70086 0x1e7467b80ab0051)) (q (w 0x641434029802e 0x33dc01482010c2e 0x113c18181e30086 0x1082014c7ad0f42) (w 0xa4021c1db0c2e 0x2ae02786e68053 0x2aa0adc017013d 0x25c05484ed0296)))))))) (q (q (q (q (q (q (q (w 0x1ecc18184310a52 0x25e16a80b3002e 0x34055c8ab0401 0x22ac2e6809683c7) (w 0x33dc3dc81410402 0x1c8c00b8303089e 0xc0c00b81e3002e 0x724210409799ee)) (q (w 0x9a411541c98052 0x16e41f2848d06f2 0x92451785350e36 0x205c5dd85cd0fe6) (w 0x25c1478141104a 0xa3c3b184210392 0x78e0e480970052 0x8dc37a81650e69))) (q (q (w 0x1cd20b2c829012e 0x185c143816502b6 0x5c0a081e30112 0x72404b8cf70606) (w 0x10c00b81c9043e 0x23604687388087 0x148c14384070031 0x113c18184210c2e)) (q (w 0x502014c0430052 0x294014c0290b8e 0x25e1d087c48087 0x1e1464580290f35) (w 0x1e5c00b801b0f06 0x2962e4811d0052 0x5c0a0c3e90f79 0xcb43de415b99ee)))) (q (q (q (w 0x108430680ce82cb 0x2441e9811d02b6 0x1d02067c00b014a 0x5c00585750a6e) (w 0x159c0528091023a 0xbbc02d40cf819e 0x56e09f864280b7 0x76a067c5cd019d)) (q (w 0x39c0ed40338066 0x33dc00b85cd0393 0xe0412f41e3819e 0x53c06981b1030a) (w 0x24400b813103c6 0x29606781a1014a 0x1c9c0f180d30859 0x5c06780a50e46))) (q (q (w 0xe743e240a58b92 0x1c7a067c7c10f7e 0xa400b878500a6 0x27c07940d3814a) (w 0x5c3c2871f0f1e 0xe3a04fc0a50052 0x3240688131858a 0x16040b240c98402)) (q (w 0x4ec0ce414f802e 0x594084838682cb 0x2a5429b86e700aa 0x14d426788c9157a) (w 0x18341c487bd0f8a 0x1ee40a78b550402 0x1eec3e087230f6a 0x34c5c580170e86))))) (q (q (q (q (w 0x1cc202ac0a501be 0xec016860d086a 0x34c00b80a500aa 0x53e6458738805b) (w 0x15401d8735005a 0x29400b80d301be 0x29401d80ce805b 0x156016809f002e)) (q (w 0x223c2c981590639 0x46c3d980b502ba 0x29400b803b0b02 0x2cc02a861301a2) (w 0x1ee416a85810f7a 0x27c05280170076 0x3dc2b34055805a 0xb1433980cd12de))) (q (q (w 0x10d40b340b3869a 0x1ce438d85130166 0x1cd439681330402 0x15439087230e52) (w 0xb404f80a5002e 0xb545aa80c880ab 0x33dc3e087b50f72 0x27c05280170076)) (q (w 0x1cd2016c055005a 0xb43908723029e 0x1892016c01700aa 0x4e202ac4e500c6) (w 0x2943d4805d0856 0xf6c368405d805a 0x21c39887eb00ba 0x31426e805501fe)))) (q (q (q (w 0x10c27281d1002e 0x1ba2021c02d014a 0x13e4393809d04ea 0x1760e983ab07de) (w 0x34402e83af1375 0x106a02ec7a90faa 0x147a021ccf70086 0x139416283c10d5a)) (q (w 0x10c1cc818f00c7 0x21e67b802d014a 0x1743688603103d 0x21c3de87a900c6) (w 0x10c1cc80a5002e 0x18c1e5405d805a 0xb41cc805d19ee 0xfe2021c043014a))) (q (q (w 0x5c3ce872316aa 0xcbc368405d814a 0xf9c21f8479172a 0x1ef40dc84e51406) (w 0x18342a4854d0e62 0x29401680170842 0x64c0cd40638086 0x1ef430980d1058a)) (q (w 0x5c3ce872316aa 0x11240974087814a 0x1eb43d187a90d8a 0x280a04ec043014a) (w 0x1394162809f87ce 0x184c3b1881e8167 0x17ac04e80b301a2 0x193400b85270172)))))) (q (q (q (q (q (w 0x10c0318421010e 0x100204ec02d014a 0x34417084e517fe 0x1ea40838613087e) (w 0x19343d687210f46 0x10c0318421010e 0x56a05ac02d014a 0x8c406c40c5802e)) (q (w 0x2d404e8043014a 0x18c2108087018a 0x21e04e802d0086 0x21c11980b302cd) (w 0xb405280630842 0xeb4195820080c7 0x1e843ee87270f92 0x2400780130f66))) (q (q (w 0xb4052801700c6 0x18e21a80438086 0x1e0c05d810b0e3d 0x35ea043c0a50052) (w 0x247c5018b9508c6 0x10c09b802d014a 0x276210860f01a2 0x1e8c3628449065d)) (q (w 0x29430780d10e42 0x152c2c18554816b 0xcbc3f640c589ca 0x13f45ba87330da6) (w 0x2d406281df0a4e 0x2af404e85eb166a 0x5c30780d109ca 0x21c2108043014a)))) (q (q (q (w 0x10a043c02d00c6 0x21e043802d0032 0x1c8c37386b50e09 0x4fc32180170f3a) (w 0x18c04380d1002e 0x27601680b9075e 0x3440a189a90e29 0x2cd400b85eb010e)) (q (w 0x1084031809d014a 0x247c2eb81de816b 0x10fc2ac85510a4e 0xb40218017016a) (w 0xdbc36540b5813a 0x1ae2062c0a50dd6 0x3142578a4901d6 0x13e40d780a5166a))) (q (q (w 0x2742f58b35016a 0x34421080a5002e 0x21e0168063010e 0x2e45a585d916d5) (w 0x1eb4326802d002e 0x18c0438cfb0842 0x18c00b8cfb05fe 0x1f92016c0a5010e)) (q (w 0x1f7421a8643069a 0x10c01687b30f42 0x5c073402d802e 0x10e67b802d03b6) (w 0x18e1f781730d7d 0xb40d080170086 0x1bfc49583b88087 0x6042cc84f91772))))) (q (q (q (q (w 0x29400b8b45025a 0x10a043c02d0342 0xca04ec087086a 0xee2019c02d19ee) (w 0x7c42eb80370082 0x2b0418e83170222 0x21c02181c10066 0x5c014801b04f6)) (q (w 0x8140414033805a 0x22c34282430066 0x5c180809d014a 0x5c0438063005a) (w 0xeaa019c02d0342 0x11c0c2801509f2 0x3c01680170316 0x5601980090026))) (q (q (w 0x3ca016c2050481 0xa400b803b00a6 0x1d400a4033814a 0x1060e5831c8077) (w 0x464021c4ed0102 0x1ef4210861301a2 0xa400b80330f0a 0x4640204047802a)) (q (w 0x334c0ec81e68083 0x54416982010d86 0x33dc01487830e02 0x157a029c01508be) (w 0xdc5d3406399ee 0x3442a486130372 0x14c5d284210082 0x11c22f84f900ba)))) (q (q (q (w 0x22201bc0150076 0x31c3da4041802e 0x33dc020860d16aa 0xec01980170f7a) (w 0xc7c0684041814a 0xcc5aa86e70082 0x29401d8037002e 0x1a3455a82e08067)) (q (w 0x139400a80a508f2 0x1040dc809e8083 0x5c3de84e5014a 0x3fc21c40418c1a) (w 0x1041d882ed096e 0xec00a84e50842 0x1ef2019c033014a 0x29403186130056))) (q (q (w 0xcc06880370076 0x274c021402b802e 0xa143b140338dba 0x1c6462c8325022e) (w 0x1c8439687390e5e 0x29439480170e46 0xa438f803b0066 0x1cc2019c0150056)) (q (w 0x2bc3124035806a 0xcc272803508f6 0xac1ff802b002a 0x171c00a402b99ee) (w 0xd608481128067 0x39a015c0330055 0x76c10382930b8e 0x5c67b802b0342))))))) (q (q (w 0x134c3f9402b802a 0x207a019c7e90e12 0x44393403782ea 0xa43c480a50316) (w 0xac3e880170f66 0x441d682de8023 0x3c0098009014a 0x4600a85c70056)) (w 0xd9c00840158652 0xa61718010802f 0x15c1630021 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123615579857358102141861919),(2,16107331696),(3,123158254698529),(5,1695883),(6,1761313),(8,186),(10,59),(11,12685058205),(12,1040455223410704498),(13,12214255649),(14,1581239),(15,7933054828629255012505),(16,4353724365610353369110),(17,15033253921),(18,118761417236594),(19,842273745229897842),(20,873796743262683250),(21,1269899),(22,91812442529806),(23,102816619053134),(24,752148970218078230),(25,8265069172312930631712),(26,123315045737123897560793113),(27,8486466123399810523215),(28,123155772538913),(30,62870636635062723996123271),(33,72846267102429849637273647),(36,1458299),(37,123315045737123898165157920),(38,8486515702034146640072),(39,3578916065873425023001),(40,4612194960922563051549),(42,8855473107004367896726),(43,19608425387555504962285767212813959183),(44,842273747176349831),(45,2535581007247866402185415494074402),(47,102815948431406),(48,4501528033671493943326),(50,16174997705),(51,118209714733110),(52,966686),(55,846779546564911218),(56,1085491218275115161),(58,1974318),(59,106114483224721),(60,1080966727187955758),(61,968389382498361479),(62,15168348274),(63,65590719657141344337510539),(66,1049465720999084226),(70,16107094046),(72,13893034119),(75,105561035989056),(76,106665178456187),(77,15033966698),(81,79724190720046),(83,79724190687278),(84,120960708722802),(85,963875885588365376),(86,102816619585687),(88,1013416581739577489),(89,8486515704783261253746),(92,123708078530705),(93,123707273224246),(94,126457998655607),(95,123158188228641),(96,977343248056573984),(97,792727004046802990),(101,62871116281949231200190600),(106,1080982120619196528),(107,124258908258418),(109,124259243548786),(110,117659958984759),(112,124255217016946),(113,842266599142613106),(114,103908211294240),(116,4612194978516896579613),(118,118761685311602),(119,1859630),(120,4178627032052264253866388188561439),(122,14429659283),(124,869297542688546844),(125,1035927979517992976),(126,1017931725500735602),(128,1013428676434862225),(132,563003285037490208),(135,1035951067785748576),(139,170157800778005888907665418252958143086617),(142,1695790),(144,8265096223605428682908),(145,98968060395688),(146,391843406298734606),(148,869293696008462390),(149,113262248255635),(152,532348675447973588393173180430),(154,127008090284239),(155,15503909065),(157,15089589791725851959306),(158,102816619135090),(160,1035933475599704128),(162,1080990362594336880),(164,7527145368372406026376),(166,64684246473185580632244249),(169,106115422724241),(170,1040456322989613170),(171,100616656707630),(172,100616522227758),(179,126458199466014),(180,3894690640248700087683507674988590),(181,102815813951534),(182,118209782390931),(183,968389932053233858),(184,120959836577949),(187,8302003223101686956177),(188,68312426321481564748300402),(189,7084252347971898966046),(190,2914833287466285522969),(192,105563317993505),(193,11879669806),(195,1035951623917453431),(196,58640023505268317957013550),(198,765704855117422638),(200,103366643867762),(202,968374537145081902),(203,869297543158308894),(204,17594266632214),(205,17594266632206),(206,17594266599438),(207,126456052023415),(209,106115489931310),(210,123709487759474),(211,1013427576855863319),(212,8264952087524081369121),(213,1085495614509203503),(214,1035941172181098574),(217,58639839069354975732744238),(218,842270997189050415),(219,72544035543921956007567424),(221,58639802027223300256448559),(222,12214779958),(223,123155772473377),(225,1040449721489907826),(226,113262248222767),(227,102816283713582),(228,1035951072483426337),(230,7158178967747667476526),(231,58639839069339031471800366),(234,106114214789166),(237,704545),(240,118207567044679),(242,106665514074145),(244,8187994167),(246,8855301925681058414622),(247,8188125271),(249,124804368777350),(252,873793445264703622),(256,999542),(259,12886179873),(260,355820107844632593),(261,13825433678),(264,10847144912192706764806),(267,7600612526963172827158),(273,15503917223),(274,8892344072205848084674),(276,126452226809958),(279,1035941172247978055),(281,8855450586800764895262),(283,127008023109785),(284,8855450571962324295794),(293,15436529779),(295,25841342136334),(297,963881381267652723),(305,35738154827808),(312,35738154893344),(316,8486430115491096485970),(317,123158188458017),(318,85214298890262),(323,14362787926),(331,942135),(332,7600869300870536617999),(340,3579060206901097914393),(341,117657945956491),(349,113262784274447),(350,1080987069696835665),(351,64684246648816068347559967),(353,1035951072483262497),(354,14430134386),(357,134155586650226),(359,292766964282286097),(360,134155586912370),(364,119309226369078),(366,102816619585650),(376,1080990366419968115),(384,131954281152545),(387,294653608033182348305372545055),(388,4390617853758443618327),(389,14161174642),(390,132506252230816),(391,134704335839346),(403,7718395991),(407,65289926719473073588002833),(416,1013416581336924317),(420,475423986523432632772171399199),(426,123617277192009961460531234),(429,4612235521361185693756),(431,4353823444802960932895),(432,16443416690),(442,7600878292668978028559),(449,118758799892594),(450,247715573772009494),(451,15052993577442018426905),(452,963875881360449600),(454,1017928977057505394),(455,63472774930821286742712334),(456,869297544232173725),(464,8389574763),(471,123708078497937),(478,4612194984015327404061),(480,123709488210034),(482,117655731068958),(487,68727664984161),(490,67705601940171652054917151),(491,123705326968862),(492,63472774930821287749353503),(495,942183),(496,13893034102),(506,126458199982202),(511,126458199490590),(512,118761685827698),(515,15101255875),(518,114912791191690),(523,508966138500620335),(525,126458199490675),(526,842273747042017394),(527,819738705199775883),(529,8188125239),(531,508960089509019718),(537,14094540954),(538,1892398),(545,391843406231584782),(547,1035951071812337760),(550,7711302034893602037807),(553,124257364779122),(559,1085491218274820249),(576,594269252609549336162911911983),(584,134155586953330),(586,360331405596942367),(592,121508719665298),(593,4612194984014522097711),(594,846779546565165170),(596,15571099801),(598,869297544567668850),(600,4612235521360850067548),(602,118207097659506),(604,531473140380385302),(605,531472590289027094),(606,864795044317896860),(611,131949784834078),(618,6936818045460558168178),(631,8301854571868054609943),(632,118208976740466),(633,119310703411353),(638,8855428065509931876433),(642,80273610948731),(653,1008911877901918239),(660,8523391175781982118002),(662,842273747042107549),(665,4353868498943659786262),(666,508960090113040416),(673,118207835979890),(674,124257096343666),(675,292766964349526048),(676,126458199466099),(678,1035941171979771982),(691,1884387),(692,132503701987442),(698,124257096065138),(701,8523364138790316728434),(702,102816619348082),(709,120960709116018),(719,842273747041992818),(724,7896134289743120777331),(728,1040434330542088306),(733,67078128672815),(734,1007731),(735,851249056633938012),(738,124259243802738),(745,118207768748146),(746,102816619323506),(750,966771),(752,12550856870),(754,968387179918213234),(761,942167),(780,824242854582894622),(796,98967590600871),(809,1035933479626268736),(811,123155504037921),(825,14765670539),(831,3350823),(833,7084391996402779259034),(837,80273610948638),(841,1035908187906162790),(847,1080944184179867760),(855,80273610948714),(856,391843406298734618),(857,508960089509019662),(863,105563586494497),(875,4169428061659701960721),(909,508960090381475872),(930,927827290380312637),(946,98967590600828),(1019,12214820918),(1049,121510599205058),(1056,292751570045681678),(1065,508942495779250208),(1081,15571017881),(1090,54408192786748712834834463),(1091,123709622419650),(1093,86322065752122),(1094,80273610948732),(1095,864771402066083904),(1107,1802435),(1109,963875885588340800),(1110,117659958960158),(1136,117659959230487),(1146,14497161385),(1150,4169256924873861890073),(1153,1035941176207663182),(1155,216198623187427342),(1163,10335445067),(1167,123709890822338),(1172,126456051982442),(1179,563012083009683516),(1194,132504104689837),(1209,869297544030929050),(1219,1080990366620901488),(1243,4353683833214512390166),(1252,85772108693537),(1260,106114214789265),(1262,131956832059439),(1268,106115422724249),(1281,123709823836368),(1287,1080943078694838302),(1302,115462278439051),(1303,4169450602749730758703),(1337,355810211233259542),(1347,698105774689484831),(1354,1040450275608289415),(1355,1080977166776803358),(1368,15033393248),(1369,119311441690818),(1376,127005875183751),(1379,10201554968),(1391,134154915815625),(1394,9664684048),(1406,98967590625448),(1408,115462546604170),(1442,123158188392481),(1446,869282699550007326),(1460,8486430115490425069607),(1462,100617462005907),(1471,1974499),(1473,106115422920864),(1480,7969961829223346929810),(1482,1013426478418247825),(1483,1008905284121591904),(1485,134156526600359),(1513,14430126281),(1517,8855364996965891448886),(1522,294663884419202946561789394975),(1524,927841582420713487),(1529,563012083009585200),(1541,810742502202146832),(1550,4612194984014454849553),(1554,842273747646120104),(1577,2914878323462559227926),(1579,16376406169),(1597,120960708993171),(1636,16107135088),(1641,126458199982199),(1644,1080962878159519856),(1656,4612194984015663063088),(1662,1007646),(1665,126451824091242),(1675,1035927980054863896),(1686,927827291655610446),(1689,4353895502396998934550),(1692,131955220652110),(1696,680086977596620831),(1702,118210050842771),(1716,864776896872423488),(1726,1769577),(1727,120960037904523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577391 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4201dc1610021 0xcec008404182be 0x14e19b8010808f 0x4202ec3430021) (w 0xb740084063868a 0x17e02f80108103 0x42041c16b0021 0xcd4008408785b6)) (q (w 0x22e1b480108113 0x4204ec0151115 0x25cc008409f871a 0x2be0718010814b) (w 0x4205aca2d0021 0x309400840c588a6 0x3264f48010818f 0x42066c4a50021))) (q (q (w 0x65c00840cf92aa 0x34e07c801081a3 0x4206ccd4d0021 0x35fc00840df8366) (w 0x39e2bd801081c7 0x42037c06f0021 0x6d400840eb8d06 0x3de0dd801081e7)) (q (w 0x4207cc1710021 0x4ac00841078b3e 0x44629680108217 0x4203cc0790021) (w 0x15a40084113838a 0x4ae63d80108237 0x42017c02f0021 0x16c4008412d838e)))) (q (q (q (w 0x4ce2f08010825f 0x42056c0ad0021 0x135400841398afa 0x9e0138010827f) (w 0x420a1c3410021 0x264008414f895a 0x5465c180108133 0x420adc1cd0021)) (q (w 0xe44008415d839e 0x16602c801082bf 0x420b0c41d0021 0x4f400841638baa) (w 0x35606a8010827b 0x420b2c1910021 0x5402b401182a6 0xa418580d6802b))) (q (q (w 0x11c2f2405782b6 0x20c1fa81538b8a 0x133c012416b8ace 0x43402385331602) (w 0x2ac467e8049045e 0xa1c669816b0fee 0x159c041811d02a6 0xfb40a440258496)) (q (w 0x2acc1dc817f0802 0xc08f84a10242 0x17942a180a90866 0xca023c2c500ba) (w 0x33f2019c4470a6a 0xcc5638ab1009e 0xa407685d3099e 0x11c0a580410056))))) (q (q (q (q (w 0x19c07e85c500fa 0x94125856701aa 0xce1fa8025823a 0x43421389170975) (w 0x82c67e822f150e 0xcc3fb8cc91562 0x474012828719a6 0x7541d080be804b)) (q (w 0x8c0d0805f15fa 0x13cc0a34033818a 0x144c014812701c6 0x48c49b8045031a) (w 0x18c05783470116 0xc0402080bf00ba 0x1c103827b168a 0x8c66980c50066))) (q (q (w 0x92c01281a1001a 0x20402440078ace 0x55c09940238b7a 0x2db417e8b9a804b) (w 0x56c01d80df15fa 0x1c012805f00b2 0x11601182008067 0x3a440f404f800e)) (q (w 0x13c306854d0e1e 0x474012811100f2 0x8c08780070066 0x9c061404f800e) (w 0xdcc0fc826102b2 0x3342a28027825a 0x44402780810aea 0x742b380250066)))) (q (q (q (w 0x8c00e81c9000e 0xdc3f94007800e 0x1d40034033901a 0xde2118730800f) (w 0x13e02f805902b5 0x154202bc08300ad 0x98a02cc50d081a 0x2ec380879b06b2)) (q (w 0x1ac43fb40798f0a 0x1ac41ba40bf8402 0x18ac3e240df8336 0x24a41ad819e81d3) (w 0xb2c2ff8201130e 0x68c1a380890092 0x1d40a7805f15fa 0x150c0d3408981de))) (q (q (w 0x2f4c02640fd81fe 0x1b4061404d858a 0x11dc1c185111602 0x8bc25c84bb099e) (w 0xa1c66980a50402 0xe6c08e80fd009a 0x22405780630312 0x226003824b029e)) (q (w 0x29607f81a511c1 0xe52057c4e501d9 0x80402480530312 0x22407780e1018a) (w 0x2f45c840ed8496 0x8e40768cd3030e 0x1c07780e100ea 0xa1a044c24b0112)))))) (q (q (q (q (q (w 0x2f626784e504f2 0x4b4238830f15bd 0x142c28680590826 0x57202cc11d00ea) (w 0xc041806d02d2 0x187418785111602 0x149c48f80eb07e2 0x31408e8b9500b2)) (q (w 0xf2001c0ef00fa 0x15c0c18afd011e 0xf6077805f0106 0xdcc25e803f0195) (w 0x3ac01e805d02d2 0x28c0538028807b 0x2bf201ec0eb007a 0x30a01fc05f11ea))) (q (q (w 0x17425e82c10062 0x24c42081b68063 0x82c3fb810d0062 0xf401f808d0402) (w 0x149c292891f01d6 0x1d404480030aa2 0x1346698287018a 0x1c125811d01de)) (q (w 0x10cc23b80bc8007 0x1c08e8003110e 0x37c0f687328007 0x1544143843f172a) (w 0x2fc14340318166 0x35c01480af19a6 0x1f40a580310a02 0x3bc0448075023a)))) (q (q (q (w 0x1c12580030056 0x33f40308734807b 0xb442ff803d0e66 0x22401885130a02) (w 0x3bc03e811d00ea 0xc0a580070496 0x1cc467e81ee8063 0x13e414380a50332)) (q (w 0xc0a5803109ca 0x2722001c0070496 0x50c10380b10472 0x2e40c040318342) (w 0x92c018403d8d7e 0xe003800300ea 0x2bf40b1816d0835 0x94011805f009e))) (q (q (w 0xbc4061403f8006 0x15412985a900da 0x21c05680c704c2 0x41c012805d00c6) (w 0x13e1788132804b 0xc003803f0049 0xa003c075023a 0xac3494025808a)) (q (w 0x152430681950076 0x960038003004a 0x3140b080e1004d 0x159c00e8025019a) (w 0x1e01f8003000e 0x1c001804f0101 0x5c31c400380ea 0x3fc4db40078116))))) (q (q (q (q (w 0xe21a8002802f 0x185c45680f10f1d 0xad460540258402 0x9e067839b0572) (w 0x307201fca730005 0x13e39a86bd141e 0xff428980f90e01 0x1e2c359871b0a3a)) (q (w 0xcbc36140558f2e 0x10fc02887850202 0xa1c09b891f1406 0x2ec38082010c1e) (w 0x18a416c80550f1e 0x1e6c3cb80030f16 0x92c0018be90b8e 0x1e52028c2970e3e))) (q (q (w 0x14409a8287064e 0x146125829705b2 0x14d424a80ff03c1 0x4ca02ac44514e6) (w 0x864099402d805a 0x1ed402a87b880af 0xe2410040558f82 0x444039888e80b3)) (q (w 0x144c6b4812b01f2 0x14d42678a950e36 0xb202ec01d0f72 0x214a016c28f0142) (w 0x16e147854700b6 0xb602b802d00b9 0x1fec3fa8cf11001 0x16414782010c1e)))) (q (q (q (w 0xb62de801d005a 0x743da805b0fd9 0xc2b787490fe6 0xb60018051005a) (w 0x207a02ac05500b1 0x340c306875500b6 0xb402a85bd0402 0x16f40018051003a)) (q (w 0x21cc2c38132805b 0xe1c26786f50996 0x15640488130096 0x15e00e82710f81) (w 0xe1c02a81190de9 0x202408488130096 0x12c1aa80568097 0xa24414875d1026))) (q (q (w 0x1fbc001801d0f82 0x4642c384ca80ab 0x1bd202bc4ed10e6 0x1540998057022e) (w 0x204c00182850512 0x1f0441487ef0eba 0x12a02ac809003a 0x1d7400180550002)) (q (w 0x1ff2025c8290fde 0x51202ac821064e 0xb402a85bd0096 0x5dc339402d80a2) (w 0x44c48f888f1406 0x4dc54a84810006 0x1efc00187c509ca 0x16f400e8059003a))))))) (q (q (q (q (q (q (w 0x5ba025c051005a 0x15648f867301c6 0x11343574057911a 0xc48f80551406) (w 0x1766be841680b3 0x36454a805900ad 0x16a02bc4e5026e 0x15c3fd88010e9a)) (q (w 0x16f402582010c1e 0xc028802d0ade 0x15e272805c8097 0x34e4100860f0fce) (w 0xc00e804b0f6a 0x2774028802d0b7a 0x15434f404b8006 0x1ff42728137152a))) (q (q (w 0x142de82010c1e 0x144016804b028a 0x128c39c40058b7a 0x1c8c399872d152e) (w 0x1439a8051003a 0x15c1e2402d8006 0x16f439c82010b6e 0x1cd400e87230e66)) (q (w 0xb40288003000a 0xb61ef8730800b 0x502025c5c70009 0x93a02ac5bd003a) (w 0x19fc09d8211048a 0x29cc14480350206 0x401a40578142 0x350402186f100ae)))) (q (q (q (w 0x1d54407881f100a 0x17742a48d030c1a 0x16f402a81ad0606 0x19427282248003) (w 0x12c00085dd0a92 0x600280510006 0x6000804b0059 0x2002c05107c2)) (q (w 0x2c349402d8b9a 0x1834016854901b2 0x1440008091000a 0x6fc03b81a88003) (w 0x22145cb40058342 0x3240af8657055a 0xb60d08151000a 0x600085f303b5))) (q (q (w 0xb201ac04103c9 0x195a016c1a113b2 0xb40df80438192 0x6fc4ec8004805b) (w 0x10a002c1a102a2 0x160d08005169a 0x865b480210dd5 0x1c8c3c2817d0f69)) (q (w 0x3fc09c40438dce 0x4017800314e6 0x9ec02180028097 0xb0400b80668087) (w 0x67200bc0490386 0x5a028c61717d2 0x8043fb8ac70642 0x82c10040178002))))) (q (q (q (q (w 0x1e3c5ed8bf280ab 0xa3c5f287950f36 0x171c001800101aa 0x42c20f4017802e) (w 0x35202bc5430bca 0x9ec000800311fa 0x171c3c586eb0086 0x5e021827b002e)) (q (w 0xc539820b0b75 0xa1c470805100b3 0x10c13d8003002e 0xe140a58056802f) (w 0x176563820080b7 0x6f40018c53020a 0x19c0828c5280bf 0x4001805f1a2e))) (q (q (w 0x156481805480bf 0x5c021827b00be 0x186470803e80bf 0x334c03080210f15) (w 0xc00b805f11c2 0x1a400bc04304f6 0x131c51780d48043 0x171c02fc0010006)) (q (w 0x8430a87310e72 0x10c38f872d0e52 0x22b40344021802e 0xfa00bc0170042) (w 0x1e143da802189de 0x840334043802e 0x13bc02d40218002 0x5c00080210f16)))) (q (q (q (w 0x16e2778a728043 0x8447080590085 0x8414388e100a2 0x8600b803d0006) (w 0x22b430a80190e61 0x8438f800100d2 0x860228017802e 0x10e13d804b002d)) (q (w 0x116000805f005d 0x1460408b7f0b89 0x409e872d008a 0x131c5178734808b) (w 0x1cb402281670b8e 0x8409e80430e46 0x400b802f0006 0x5c006804a8043))) (q (q (w 0x11600080508087 0x1ba021c0430e45 0x2774073868b01ca 0x354025828f02c6) (w 0xc0068001008a 0x3ca006c0170086 0x20400181390556 0xd402540438002)) (q (w 0xd600b800d0086 0xc39a804102f5 0x1142e383fe808b 0x10c0108023007a) (w 0x360068035002e 0x5e3c78ab103d1 0x1ef2010c5cd0019 0xbc01ac7850846)))))) (q (q (q (q (q (w 0x10e000800d084a 0xc47e8cc90b75 0x11630b805d0c2e 0x188431283610109) (w 0x20cc2c540518002 0xf4425a8405087a 0x17145c880291566 0x109401782c501b6)) (q (w 0x10a02cc00b0002 0x6f2021c7bf01d2 0xa1c6698043008a 0x1094017856700b2) (w 0x17240108001001a 0xf413d400d801a 0x41401f400d801a 0x413e80568043))) (q (q (w 0x7406e800d003a 0x841058105001a 0x28400081308043 0x3400e80dd0006) (w 0xf402d86ee807b 0x843758ac70dea 0x342e38003003a 0xb140608b908043)) (q (w 0xc006801d0226 0x740a687290002 0xf639486dd001a 0x1cb402781dd01a1) (w 0x1ccc39c8735007a 0x342e380030e52 0xaa40338286807b 0x29ca021c0010006)))) (q (q (q (w 0x1b8c021878f014a 0x7401e80210f16 0x86000800d0006 0x33c1ca82b50245) (w 0x7402b85c500a6 0x159c00089dd0236 0xafc00680030042 0xf6001800d003a)) (q (w 0x152021c229103d 0x84006801d007a 0x1cc467e8422807b 0x8401e871f008b) (w 0x1734010c00d003a 0xb046998042807b 0x33f40248ac7020a 0x80401e80030c9a))) (q (q (w 0x14e02c8cd2809f 0x842b3801d009e 0x740de803d001a 0x742b38053001a) (w 0x8601e8021001a 0x195a002c02d0009 0x3401080390022 0x840d0830d001b)) (q (w 0x3401080010062 0x1ed46b4871a801b 0x86086803e8023 0x400180150d61) (w 0x561478907021a 0x2aa008c0110f81 0x1f143158011046e 0x462e387bf001a))))) (q (q (q (q (w 0x10400085290151 0x22ac04b87be805b 0x463dc8011005a 0x1efc3e2862b079d) (w 0x150c14340398ca6 0xe201ec0ff021a 0xa008c7b90022 0x24dc3f9403987b2)) (q (w 0xe43f687451a5a 0x411b82c501aa 0x43410b4039801a 0x185c10080030b9a) (w 0x1fa201cc039050e 0x5c1838287046e 0x2ac44048201051e 0x5e00680030072))) (q (q (w 0xe630b85bb0005 0x82a00bc5c7002d 0x8040018a730b9a 0x4020803d0c2e) (w 0x5e00b802d050e 0x5e405a84150a61 0x174c1628505005b 0x264000807d001a)) (q (w 0x13e1af8286807f 0x10c160820d007e 0xc2b3864d0092 0xb4014403f802e) (w 0x174c16280f50b8a 0xb6000807d001a 0x5c2b3803f07ea 0x82c25887f2807f)))) (q (q (q (w 0x7c53987e91a72 0x2a421985ff0a26 0xc00682c50922 0x14e000856700fa) (w 0x10c664820d0029 0xa1c66982010006 0xfc020803d00a6 0x11a00ac0170002)) (q (w 0x274014800b09e2 0x174c07a85c5005a 0x42b3807d001a 0x804010820a807f) (w 0xfc1438cd30b92 0x460088017002a 0x1e6c25185cd17b5 0x171c00187950f2e))) (q (q (w 0x334c0de40158f0a 0x443c78067002a 0xc2442040118002 0x8dc5178728802b) (w 0x1ce410084c7115a 0xc006873519fa 0x171c008872d0e46 0x46008871f008a)) (q (w 0x1fc1c140178096 0x8242a386bd0506 0x411f806b04b6 0x861a38003001a) (w 0x594010802b020d 0x3418c81330c32 0x1c8c000802f0102 0x146c008c011002e)))))))) (q (q (q (q (q (w 0x76c00d86170402 0x6c30b80690022 0x4ba00bc01103b6 0x5c01181c90002) (w 0x1c09f401b8022 0xb0c18c81331582 0x81c0ed800d0c26 0x400b80810022)) (q (w 0x5c01182010036 0x141c2098550800f 0x315c028830f0a4a 0x1c000800d09f2) (w 0x7c02640118092 0x159c03e800d0782 0x1934003804f0002 0x10c10680490582))) (q (q (w 0x33f400187f70022 0x5e1a482868023 0x1c043cd8359059d 0x5c01c80bb0d86) (w 0xc00c83af050e 0x1c00680010022 0x1c1d7800c802f 0x5c00880348033)) (q (w 0xa3400a80788037 0x6c10080fb012a 0x5c00880070032 0x13f45f940158006) (w 0x8044568233046e 0xa3400085c70e6a 0xc00683d70d7a 0x1c7c3998739006e)))) (q (q (q (w 0x1c00880150e46 0x81c22f80308023 0x40088007001a 0x6ac11189dc8023) (w 0xc6409984a9022a 0x204006800309f2 0x44000802f084a 0x5540164007800e)) (q (w 0x3400080c909da 0xa640924011800e 0x276403b80d10252 0xc00281510736) (w 0xa1c006800703ae 0x56003801d0022 0x1c00e80df19f9 0x7414382bd004a))) (q (q (w 0xf45394017800e 0xc67e820b0fee 0x94003801d0002 0x4414380170296) (w 0x5415e801d000a 0x2772002c0070b8e 0x1c0018151004e 0x1c00680b703ae)) (q (w 0x334c1d04011800a 0x34064802d0066 0x142b38011003a 0x16fa002c0070136) (w 0x33645cb87650a3a 0x1dc06983970136 0x1c0eb89d902a2 0xec0f94011801a))))) (q (q (q (q (w 0xc01480f70b8a 0x4162807b0002 0x1fda005c00b001a 0x33f40218cc90dae) (w 0x1c00e800315ca 0x442e68cd30402 0x1c00e80050016 0xc2e480048007)) (q (w 0x403882388007 0x600680070006 0x2400040038752 0x1e1d38000800b) (w 0x2004c00f0001 0xe94000400b8026 0x1f441ea838e801b 0x1400385110082))) (q (q (w 0x3400080090016 0x420387cc801f 0x14440a587270886 0x46000800d000e) (w 0x1e2400e83bd0f65 0x3c3f287d90022 0x1c9c34f87c90576 0x10438388a70a26)) (q (w 0x24002800b0a22 0x10d400680070002 0x185404f8788801b 0x400180070c1a) (w 0x2c00285048007 0xc10080058012 0x400680078faa 0x1f5400182008013)))) (q (w 0x400280090b8e 0x42e680068007 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h92 h95 h109 h111 h114 h117 h123 h124 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577391 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4123 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z1868,Z2971⟩,⟨Z282,(R Z1176 u95 95),(R u109 Z2097 109),Z3547⟩,⟨Z513,(R Z1337 u92 92),(R u109 Z2309 109),Z3944⟩,⟨Z714,(R u63 Z1569 63),Z2624,(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4158 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z965,(R u98 Z1949 98),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨Z320,Z1213,(R u98 Z2161 98),Z3773⟩,⟨(R Z560 u79 79),Z1400,Z2349,(R Z3965 u79 79)⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2683,Z4052⟩⟩,⟨⟨Z175,Z1027,Z2013,(R Z3200 u190 190)⟩,⟨Z399,Z1235,Z2205,Z3900⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R Z2456 u176 176),Z3986⟩,⟨Z793,Z1763,Z2795,Z4075⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1113 82),Z2051,(R u63 Z3272 63)⟩,⟨(R u65 Z450 65),Z1280,Z2253,Z3922⟩,⟨(R u109 Z663 109),Z1527,Z2512,Z4011⟩,⟨(R Z825 u79 79),(R u34 Z1810 34),(R u119 Z2892 119),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4137,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R u109 Z1887 109),(R u124 Z3007 124)⟩,⟨Z289,Z1187,(R u109 Z2109 109),Z3603⟩,⟨Z522,Z1351,(R (R u109 Z2324 109) u111 111),Z3949⟩,⟨Z718,Z1606,(R u119 Z2632 119),Z4037⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4164 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R (R Z1982 u55 55) u167 167),(R u63 Z3125 63)⟩,⟨Z333,Z1217,Z2178,Z3800⟩,⟨Z565,Z1447,(R u109 Z2362 109),(R Z3969 u79 79)⟩,⟨Z781,(R u98 (R u65 Z1695 65) 98),(R Z2696 u114 114),Z4059⟩⟩,⟨⟨Z186,Z1052,Z2021,(R u63 Z3235 63)⟩,⟨Z403,Z1248,(R (R Z2219 u111 111) u123 123),Z3905⟩,⟨(R Z617 u92 92),Z1501,Z2472,Z3993⟩,⟨Z797,Z1779,(R u127 (R u119 Z2840 119) 127),Z4080⟩⟩,⟨⟨(R u65 Z231 65),Z1126,Z2055,Z3318⟩,⟨Z460,Z1288,(R u124 Z2257 124),Z3927⟩,⟨Z681,Z1534,(R u34 (R u18 Z2557 18) 34),Z4018⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2912,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4143 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z941,(R u34 Z1910 34),(R u63 Z3031 63)⟩,⟨(R Z299 u66 66),Z1192,(R u98 Z2145 98),Z3637⟩,⟨Z541,(R Z1366 u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3956 u117 117)⟩,⟨Z722,Z1646,Z2647,Z4042⟩⟩,⟨⟨Z139,(R u82 Z997 82),(R u119 Z1987 119),(R u63 Z3137 63)⟩,⟨(R Z350 u79 79),Z1224,(R Z2191 u171 171),Z3854⟩,⟨(R Z590 u140 140),(R Z1471 u157 157),(R Z2381 u126 126),(R Z3975 u79 79)⟩,⟨Z785,(R u98 Z1732 98),(R (R Z2724 u55 55) u181 181),(R Z4064 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1072 u117 117),Z2031,(R u63 Z3240 63)⟩,⟨(R u1 Z420 1),Z1262,Z2224,Z3912⟩,⟨Z621,Z1509,(R (R Z2482 u111 111) u128 128),Z3999⟩,⟨Z817,Z1790,(R u127 (R u119 Z2852 119) 127),Z4086⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1154 u55 55) u151 151),Z2060,Z3357⟩,⟨Z486,(R u18 Z1303 18),Z2262,Z3934⟩,⟨(R Z695 u142 142),(R Z1551 u126 126),Z2596,Z4022⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R Z2938 u185 185),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4153 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,(R u98 Z1938 98),(R Z3042 u60 60)⟩,⟨Z310,Z1208,(R u98 Z2154 98),Z3725⟩,⟨Z548,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2343,(R Z3961 u79 79)⟩,⟨(R Z747 u143 143),(R (R Z1656 u95 95) u128 128),(R Z2673 u60 60),Z4047⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1009 82),(R u119 Z1996 119),Z3196⟩,⟨Z382,Z1228,(R Z2195 u171 171),Z3895⟩,⟨Z596,Z1481,(R u63 Z2399 63),(R (R Z3980 u79 79) u126 126)⟩,⟨Z789,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2756,Z4070⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1103 82),Z2044,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨(R u65 Z443 65),Z1268,Z2241,(R Z3917 u126 126)⟩,⟨(R u109 Z651 109),Z1516,(R (R Z2486 u111 111) u128 128),(R Z4007 u117 117)⟩,⟨Z821,Z1795,(R (R Z2881 u55 55) u184 184),(R Z4094 u117 117)⟩⟩,⟨⟨Z261,(R u119 Z1162 119),(R u109 Z2091 109),Z3491⟩,⟨(R Z507 u66 66),(R u82 Z1323 82),(R u124 Z2268 124),(R Z3939 u126 126)⟩,⟨Z707,(R u63 Z1562 63),(R (R Z2619 u55 55) u179 179),Z4028⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1877 u45 45),(R Z2989 u60 60)⟩,⟨Z283,Z1182,(R u109 Z2102 109),Z3553⟩,⟨Z517,Z1341,(R u109 Z2311 109),Z3945⟩,⟨Z715,(R u63 Z1571 63),(R u119 Z2626 119),Z4034⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4159 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z966,Z1955,(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨Z329,Z1214,(R u98 Z2163 98),Z3774⟩,⟨(R Z561 u79 79),Z1406,(R u109 Z2356 109),(R Z3966 u79 79)⟩,⟨Z778,(R u98 (R u65 Z1689 65) 98),(R u124 Z2690 124),Z4053⟩⟩,⟨⟨Z176,Z1038,Z2016,(R Z3201 u190 190)⟩,⟨Z400,Z1236,Z2211,Z3901⟩,⟨(R Z614 u92 92),(R (R Z1497 u95 95) u125 125),(R Z2458 u176 176),Z3987⟩,⟨Z794,Z1764,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4076⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1114 82),Z2052,(R u63 Z3273 63)⟩,⟨(R u65 Z452 65),Z1282,Z2254,Z3923⟩,⟨(R u109 Z664 109),Z1528,(R (R Z2537 u114 114) u117 117),Z4012⟩,⟨(R Z826 u79 79),(R u34 Z1811 34),(R u119 Z2895 119),(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,Z934,(R u109 Z1893 109),(R (R Z3016 u114 114) u126 126)⟩,⟨Z293,Z1189,Z2114,Z3613⟩,⟨Z530,Z1355,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3950⟩,⟨Z719,(R Z1629 u160 160),(R u119 Z2633 119),Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4166 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),(R (R Z1983 u55 55) u167 167),(R u63 Z3126 63)⟩,⟨Z342,Z1218,Z2180,Z3823⟩,⟨Z575,Z1456,(R u109 Z2364 109),(R Z3970 u79 79)⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2709,(R Z4060 u117 117)⟩⟩,⟨⟨Z187,Z1057,Z2025,(R u63 Z3236 63)⟩,⟨Z404,Z1251,(R (R Z2221 u111 111) u123 123),Z3906⟩,⟨Z618,Z1503,Z2474,Z3994⟩,⟨Z814,Z1780,(R u127 (R u119 Z2841 119) 127),Z4081⟩⟩,⟨⟨(R u65 Z232 65),Z1129,Z2057,Z3325⟩,⟨Z463,(R u18 Z1290 18),Z2258,Z3928⟩,⟨Z687,Z1538,(R u34 (R u18 Z2560 18) 34),Z4019⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z2933 u185 185),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u98 Z1932 98),(R u63 Z3035 63)⟩,⟨Z300,Z1197,(R u98 Z2148 98),Z3639⟩,⟨Z542,(R Z1367 u155 155),Z2329,Z3957⟩,⟨Z723,(R (R Z1653 u92 92) u95 95),Z2653,Z4044⟩⟩,⟨⟨Z146,(R u82 Z999 82),Z1988,(R u63 Z3139 63)⟩,⟨(R Z351 u79 79),Z1225,(R Z2192 u171 171),Z3857⟩,⟨(R Z591 u140 140),(R Z1473 u157 157),(R u63 Z2388 63),(R (R Z3976 u79 79) u117 117)⟩,⟨Z786,(R u98 Z1735 98),(R (R Z2726 u55 55) u181 181),Z4066⟩⟩,⟨⟨(R Z193 u66 66),(R Z1074 u117 117),Z2039,(R u63 Z3242 63)⟩,⟨(R u1 Z423 1),Z1264,Z2228,(R Z3913 u117 117)⟩,⟨Z630,Z1510,(R Z2483 u111 111),Z4000⟩,⟨Z818,Z1792,(R u119 (R Z2855 u117 117) 119),Z4091⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u55 55) u151 151),Z2061,Z3422⟩,⟨Z489,(R u18 Z1306 18),(R u124 Z2265 124),(R Z3935 u117 117)⟩,⟨Z698,(R Z1552 u126 126),Z2603,Z4023⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2947,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,(R u98 Z1942 98),(R u124 Z3111 124)⟩,⟨Z314,Z1210,(R u98 Z2157 98),Z3729⟩,⟨Z554,(R (R Z1391 u92 92) u123 123),Z2344,(R Z3962 u79 79)⟩,⟨(R Z748 u143 143),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u124 Z2678 124),(R Z4049 u126 126)⟩⟩,⟨⟨Z172,(R u82 Z1012 82),Z1997,Z3197⟩,⟨Z389,Z1231,(R Z2196 u171 171),Z3896⟩,⟨Z598,Z1490,(R u63 Z2401 63),Z3982⟩,⟨Z790,Z1746,Z2757,Z4071⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1107 82),Z2045,(R u63 Z3266 63)⟩,⟨(R u65 Z446 65),Z1273,(R Z2247 u60 60),Z3918⟩,⟨Z652,Z1519,(R Z2487 u128 128),(R Z4008 u117 117)⟩,⟨Z822,Z1796,(R (R Z2883 u55 55) u184 184),Z4095⟩⟩,⟨⟨Z275,(R u119 Z1165 119),Z2093,Z3495⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),(R u124 Z2269 124),(R Z3940 u79 79)⟩,⟨Z710,(R u63 Z1563 63),(R (R Z2620 u55 55) u179 179),(R Z4029 u117 117)⟩,⟨(R u82 Z903 82),Z1850,(R (R Z2961 u123 123) u125 125),(R Z4119 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u109 Z1880 109),(R u124 Z2994 124)⟩,⟨Z287,Z1184,(R u109 Z2103 109),Z3560⟩,⟨Z518,Z1343,(R u109 Z2320 109),Z3946⟩,⟨Z716,(R u63 Z1572 63),(R u119 Z2627 119),Z4035⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4161 u117 117) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,Z1958,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨Z330,Z1215,Z2166,Z3794⟩,⟨(R Z563 u79 79),Z1411,(R u109 Z2357 109),(R Z3967 u79 79)⟩,⟨Z779,(R u98 (R u65 Z1692 65) 98),(R u124 Z2691 124),Z4054⟩⟩,⟨⟨Z184,Z1039,Z2019,(R u63 Z3232 63)⟩,⟨Z401,Z1239,(R (R Z2217 u111 111) u123 123),Z3902⟩,⟨(R Z615 u92 92),(R (R Z1499 u95 95) u125 125),(R Z2459 u176 176),Z3988⟩,⟨Z795,Z1765,(R (R (R Z2804 u114 114) u117 117) u126 126),(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1119 82),Z2053,(R u63 Z3274 63)⟩,⟨Z455,Z1285,(R u124 Z2255 124),Z3924⟩,⟨(R Z665 u79 79),Z1529,(R Z2538 u114 114),(R Z4016 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2904,(R Z4102 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4140 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R Z1901 u117 117),(R u63 Z3029 63)⟩,⟨(R Z296 u66 66),Z1190,(R u34 Z2128 34),Z3632⟩,⟨Z531,Z1356,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3952⟩,⟨Z720,(R Z1630 u160 160),(R u119 Z2639 119),Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z983 18),(R (R Z1984 u55 55) u167 167),(R u63 Z3128 63)⟩,⟨(R Z347 u79 79),Z1222,Z2185,Z3848⟩,⟨(R Z587 u140 140),(R Z1469 u157 157),Z2368,(R Z3972 u79 79)⟩,⟨Z783,(R u98 Z1730 98),(R (R Z2721 u55 55) u181 181),Z4061⟩⟩,⟨⟨(R Z189 u66 66),Z1063,Z2028,(R u63 Z3237 63)⟩,⟨Z405,Z1259,(R (R Z2222 u111 111) u123 123),Z3907⟩,⟨Z619,Z1504,Z2476,Z3995⟩,⟨Z815,Z1781,(R u127 (R u119 Z2849 119) 127),Z4082⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1151 u55 55) u151 151),Z2058,Z3327⟩,⟨Z471,(R u18 Z1297 18),(R u124 Z2259 124),Z3929⟩,⟨Z690,Z1540,(R u34 (R u18 Z2561 18) 34),Z4020⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R Z2934 u185 185),(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4147,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z949,(R u98 Z1936 98),(R u63 Z3036 63)⟩,⟨Z308,Z1200,(R u98 Z2151 98),Z3641⟩,⟨Z546,Z1381,Z2341,Z3958⟩,⟨(R Z745 u143 143),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2654,(R Z4045 u117 117)⟩⟩,⟨⟨Z158,(R u82 Z1000 82),(R u119 Z1990 119),Z3191⟩,⟨(R Z352 u79 79),Z1226,(R Z2193 u171 171),Z3866⟩,⟨Z593,Z1478,(R u63 Z2390 63),(R Z3977 u79 79)⟩,⟨Z787,(R u98 Z1736 98),Z2753,Z4067⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2041,(R u63 Z3243 63)⟩,⟨(R u65 Z434 65),Z1265,Z2230,Z3914⟩,⟨Z632,Z1513,(R (R Z2484 u111 111) u128 128),Z4005⟩,⟨Z819,Z1793,Z2859,Z4092⟩⟩,⟨⟨Z244,Z1156,Z2062,Z3488⟩,⟨Z497,(R u82 Z1319 82),(R u124 Z2266 124),Z3936⟩,⟨Z700,(R u63 Z1557 63),(R (R Z2615 u55 55) u179 179),Z4025⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2948,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4155,(R u65 Z115 65),(R u65 Z115 65)⟩,Z961,(R u98 Z1944 98),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z317,Z1211,(R u98 Z2158 98),Z3756⟩,⟨Z558,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2345,(R Z3963 u79 79)⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1663 1) 34),(R u124 Z2681 124),Z4050⟩⟩,⟨⟨Z173,(R Z1021 u92 92),(R Z2006 u111 111),(R Z3198 u190 190)⟩,⟨Z391,Z1232,Z2198,(R Z3897 u79 79)⟩,⟨Z600,(R Z1494 u95 95),(R u63 Z2402 63),Z3983⟩,⟨Z791,Z1751,Z2762,Z4073⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1108 82),Z2046,(R u63 Z3267 63)⟩,⟨(R u65 Z447 65),Z1274,Z2250,(R Z3919 u79 79)⟩,⟨(R u109 Z653 109),Z1520,Z2488,Z4009⟩,⟨Z823,Z1799,(R (R Z2884 u55 55) u184 184),Z4096⟩⟩,⟨⟨Z276,(R u119 Z1168 119),Z2094,Z3496⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),Z2271,Z3942⟩,⟨Z711,(R u63 Z1566 63),(R u119 Z2621 119),Z4030⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2964 u123 123) u125 125),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4136 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1882,(R u124 Z2995 124)⟩,⟨Z288,Z1186,Z2106,Z3582⟩,⟨Z519,Z1350,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3948⟩,⟨Z717,(R u63 Z1573 63),Z2630,Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,(R (R Z1979 u55 55) u167 167),(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩,⟨Z332,Z1216,Z2170,Z3799⟩,⟨(R Z564 u79 79),(R Z1418 u60 60),(R u109 Z2359 109),(R Z3968 u79 79)⟩,⟨Z780,(R u98 (R u65 Z1694 65) 98),(R u124 Z2693 124),Z4056⟩⟩,⟨⟨Z185,Z1051,Z2020,(R u63 Z3233 63)⟩,⟨Z402,Z1247,(R Z2218 u111 111),Z3903⟩,⟨(R Z616 u92 92),Z1500,(R Z2460 u176 176),Z3992⟩,⟨Z796,Z1777,(R u127 (R u119 Z2837 119) 127),Z4079⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1120 82),Z2054,Z3317⟩,⟨Z459,Z1286,Z2256,Z3925⟩,⟨Z671,Z1532,(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R Z2911 u128 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4141,(R u65 Z30 65),(R u65 Z30 65)⟩,Z936,Z1905,(R u63 Z3030 63)⟩,⟨(R Z298 u66 66),Z1191,(R u34 Z2131 34),Z3633⟩,⟨Z536,(R Z1364 u155 155),(R (R u109 Z2327 109) u125 125),Z3955⟩,⟨Z721,(R Z1631 u160 160),(R Z2644 u123 123),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z985 18),Z1985,(R u63 Z3135 63)⟩,⟨(R Z348 u79 79),Z1223,Z2190,Z3850⟩,⟨(R Z588 u140 140),(R Z1470 u157 157),Z2370,(R Z3973 u79 79)⟩,⟨Z784,(R u98 Z1731 98),(R (R Z2722 u55 55) u181 181),Z4062⟩⟩,⟨⟨(R Z190 u66 66),(R Z1071 u117 117),Z2030,(R u63 Z3239 63)⟩,⟨(R u1 Z417 1),Z1260,Z2223,Z3909⟩,⟨Z620,Z1507,Z2479,Z3996⟩,⟨Z816,Z1789,(R u127 (R u119 Z2850 119) 127),Z4085⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1153 u55 55) u151 151),Z2059,Z3328⟩,⟨Z472,(R u18 Z1299 18),(R u124 Z2261 124),Z3931⟩,⟨(R Z694 u142 142),(R Z1548 u126 126),Z2594,Z4021⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R Z2935 u185 185),Z4110⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4151 u126 126),Z88,Z88⟩,Z951,(R u98 Z1937 98),(R u63 Z3037 63)⟩,⟨Z309,Z1202,(R u98 Z2152 98),Z3670⟩,⟨Z547,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2342,(R Z3960 u126 126)⟩,⟨(R Z746 u143 143),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2671 u60 60),Z4046⟩⟩,⟨⟨Z159,(R u82 Z1008 82),(R u119 Z1994 119),Z3192⟩,⟨Z353,Z1227,(R Z2194 u171 171),Z3868⟩,⟨Z595,Z1479,(R u63 Z2392 63),(R Z3978 u79 79)⟩,⟨Z788,(R u98 Z1739 98),Z2755,Z4068⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1087 18),Z2042,(R u63 Z3246 63)⟩,⟨(R u65 Z440 65),Z1267,Z2236,Z3915⟩,⟨Z650,Z1515,(R (R Z2485 u111 111) u128 128),Z4006⟩,⟨Z820,Z1794,(R (R Z2880 u55 55) u184 184),(R Z4093 u117 117)⟩⟩,⟨⟨Z249,(R u119 Z1159 119),Z2064,Z3489⟩,⟨Z498,(R u82 Z1322 82),Z2267,Z3937⟩,⟨Z701,(R u63 Z1560 63),(R (R Z2616 u55 55) u179 179),Z4026⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4157 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,(R u98 Z1948 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨Z318,Z1212,(R u98 Z2160 98),Z3765⟩,⟨(R Z559 u79 79),(R (R Z1393 u95 95) u123 123),Z2348,(R Z3964 u79 79)⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1666 1) 34),(R u124 Z2682 124),Z4051⟩⟩,⟨⟨Z174,Z1023,Z2011,(R Z3199 u190 190)⟩,⟨Z395,Z1233,Z2200,Z3899⟩,⟨(R Z612 u92 92),(R (R Z1495 u95 95) u125 125),Z2435,Z3984⟩,⟨Z792,Z1752,Z2768,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1109 82),Z2047,(R u63 Z3268 63)⟩,⟨(R u65 Z449 65),Z1277,(R u124 Z2252 124),Z3921⟩,⟨(R u109 Z654 109),Z1521,Z2499,Z4010⟩,⟨(R Z824 u79 79),(R u34 Z1802 34),(R u119 Z2891 119),Z4097⟩⟩,⟨⟨Z277,(R u119 Z1174 119),(R u109 Z2096 109),Z3506⟩,⟨Z512,(R u82 Z1334 82),(R u109 Z2307 109),Z3943⟩,⟨Z713,(R u63 Z1568 63),Z2623,Z4031⟩,⟨(R u82 Z907 82),Z1855,Z2965,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
